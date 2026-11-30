#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>
#include <stdbool.h>
#define TABLE_SIZE 2053
#define PRIME 2039
#define UNASSIGNED -1
#define TRUE 1
#define FALSE 0

//------------------- READ MENU ----------------------

typedef struct Dish {
	char name[50];
	int id;
} Dish;

Dish *table;
int tot_dishes;

uint32_t hash1(const char *str) {
	uint32_t hash = 5381;
	int c;
	while ((c = *str++))
		hash = ((hash << 5) + hash) + c; // same as hash * 33 + c
	return hash;
}

uint32_t hash2(const char *str) {
	uint32_t hash = 2166136261u;
	int c;
	while ((c = *str++)) {
		hash ^= (uint8_t)c;
		hash *= 16777619;
	}
	return hash;
}

int get_hash(char *dish) {
	uint32_t index = hash1(dish) % TABLE_SIZE;
	uint32_t step = PRIME - (hash2(dish) % PRIME);
	for (int i = 0; i < TABLE_SIZE; i++){
		if (table[index].name[0] == '\0') {
			return index;
		}
		if (strcmp(table[index].name, dish) == 0) {
			return index;
		}
		index = (index + step) % TABLE_SIZE;
	}
	return -1;
}

char *input;
int input_pos, input_len;

void read_all() {
	input = malloc(1 << 20);
	input_len = fread(input, 1, 1 << 20, stdin);
	input[input_len] = '\0';
	input_pos = 0;
}

// returns the separator after the word (' ', '\n', or '\0' at end of input)
char next_word(char *out) {
	while (input_pos < input_len && input[input_pos] == ' ')
		input_pos++;
	int i = 0;
	while (input_pos < input_len && input[input_pos] != ' ' && input[input_pos] != '\n')
		out[i++] = input[input_pos++];
	out[i] = '\0';
	char sep = (input_pos < input_len) ? input[input_pos] : '\0';
	if (input_pos < input_len) input_pos++;
	return sep;
}

int read_menu(){
	read_all();
	int count = 0;
	char c = ' ';
	int idx;
	char dish[50];
	while(c != '\n'){
		c = next_word(dish);
		if (dish[0] == '\0') break;
		idx = get_hash(dish);
		strcpy(table[idx].name, dish);
		table[idx].id = count;
		count++;
	}
	return count;
}

//----------------- WATCH LISTS -------------

typedef struct { 
	int ci; 
	int ow_dish; 
} WEntry;

typedef struct {
	WEntry *data;
	int size;
	int cap;
} WList;

void wl_init(WList *v) { 
	v->data = NULL; 
	v->size = 0; 
	v->cap = 0; 
}

static inline void wl_add(WList *v, int ci, int ow_dish) {
	if (v->size == v->cap) {
		v->cap = v->cap ? v->cap * 2 : 16;
		v->data = realloc(v->data, v->cap * sizeof(WEntry));
	}
	v->data[v->size].ci = ci;
	v->data[v->size].ow_dish = ow_dish;
	v->size++;
}

void wl_clear(WList *v) { 
	v->size = 0; 
}

//------------------- CLAUSES ----------------------

typedef struct {
	int *dishes;
	int size;
	int watch[2];
} Employee;

Employee *employees;
int num_employees, num_original, employees_cap;

static inline int get_dish_wl_id(int var, int neg) { 
	return var * 2 + neg; 
}
static inline int dish_id(int l) { 
	return l >> 1; 
}
static inline int dish_pol(int l) { 
	return l & 1; 
}

//------------------ READ CONSTRAINTS --------------------

int read_employees(){
	char dish[50];
	char c;
	int count = 0, n = 0;
	int buf[2048];

	while(1){
		c = next_word(dish);
		if (dish[0] == '\0') break;
		int neg = 0;
		char *name = dish;
		if (dish[0] == '-'){
			neg = 1;
			name = dish + 1;
		}
		int idx = get_hash(name);
		int var = table[idx].id;
		buf[count] = get_dish_wl_id(var, neg);
		count++;

		if (c == '\n' || c == '\0'){
			if (n == employees_cap){
				employees_cap *= 2;
				employees = realloc(employees, employees_cap * sizeof(Employee));
			}
			employees[n].size = count;
			employees[n].dishes = malloc(count * sizeof(int));
			memcpy(employees[n].dishes, buf, count * sizeof(int));
			n++;
			count = 0;
		}
	}
	return n;
}

//------------------ HEAP -------------------------

double *activity;
double var_inc = 1.0;

int *heap;
int *heap_pos;
int heap_size;

static inline void heap_swap(int i, int j) {
	int vi = heap[i], vj = heap[j];
	heap[i] = vj; heap[j] = vi;
	heap_pos[vi] = j; heap_pos[vj] = i;
}

static inline void bubble_up(int i) {
	while (i > 0) {
		int parent = (i - 1) / 2;
		if (activity[heap[parent]] < activity[heap[i]]) {
			heap_swap(parent, i);
			i = parent;
		} else break;
	}
}

static inline void heapify_down(int i) {
	while (1) {
		int left = 2*i+1, right = 2*i+2, largest = i;
		if (left < heap_size && activity[heap[left]] > activity[heap[largest]])
			largest = left;
		if (right < heap_size && activity[heap[right]] > activity[heap[largest]])
			largest = right;
		if (largest == i) break;
		heap_swap(i, largest);
		i = largest;
	}
}

static inline void heap_insert(int var) {
	int i = heap_size++;
	heap[i] = var;
	heap_pos[var] = i;
	bubble_up(i);
}

static inline void heap_update(int var) {
	if (heap_pos[var] != -1) bubble_up(heap_pos[var]);
}

static inline int heap_pop(void) {
	if (heap_size == 0) return -1;
	int top = heap[0];
	heap_size--;
	if (heap_size > 0) {
		heap[0] = heap[heap_size];
		heap_pos[heap[0]] = 0;
		heapify_down(0);
	}
	heap_pos[top] = -1;
	return top;
}

//---------------- SOLVER STATE ---------------------

int8_t *val;
int *var_level;     // decision level at which the variable was assigned
int *var_reason;    // clause that forced the assignment (-1 for a decision)
WList *wlist;

typedef struct { 
	int var, v; 
} H_Step;

H_Step *history;
int history_size;
int *dec_start;
int dlevel;

// for conflict analysis
char *seen;
int *learnt_buf;

static inline int is_true(int l) {
	int v = val[dish_id(l)];
	if (v == UNASSIGNED) return 0;
	return dish_pol(l) ? (v == FALSE) : (v == TRUE);
}

static inline int is_false(int l) {
	int v = val[dish_id(l)];
	if (v == UNASSIGNED) return 0;
	return dish_pol(l) ? (v == TRUE) : (v == FALSE);
}

static inline void add_dish(int var, int value, int reason) {
	val[var] = value;
	var_level[var] = dlevel;
	var_reason[var] = reason;
	history[history_size].var = var;
	history[history_size].v = value;
	history_size++;
}

//----------- RESET ----------------------

int reset(int k) {
	// reset assignments and heap
	for (int i = 0; i < tot_dishes; i++) {
		val[i] = UNASSIGNED;
		var_level[i] = -1;
		var_reason[i] = -1;
		heap[i] = i;
		heap_pos[i] = i;
	}
	heap_size = tot_dishes;
	for (int i = tot_dishes / 2 - 1; i >= 0; i--) heapify_down(i);

	for (int l = 0; l < 2 * tot_dishes; l++) wl_clear(&wlist[l]);
	history_size = 0;
	dlevel = 0;

	// first k original clauses
	for (int i = 0; i < k; i++) {
		Employee *c = &employees[i];
		if (c->size == 1) {
			int l = c->dishes[0];
			int var = dish_id(l);
			int v = dish_pol(l) ? FALSE : TRUE;
			if (val[var] == UNASSIGNED) {
				add_dish(var, v, i);
			} else if (val[var] != v) {
				return 0;
			}
		} else {
			c->watch[0] = 0;
			c->watch[1] = 1;
			wl_add(&wlist[c->dishes[0]], i, c->dishes[1]);
			wl_add(&wlist[c->dishes[1]], i, c->dishes[0]);
		}
	}
	// learned clauses
	for (int i = num_original; i < num_employees; i++) {
		Employee *c = &employees[i];
		if (c->size == 1) {
			int l = c->dishes[0];
			int var = dish_id(l);
			int v = dish_pol(l) ? FALSE : TRUE;
			if (val[var] == UNASSIGNED) {
				add_dish(var, v, i);
			} else if (val[var] != v) {
				return 0;
			}
		} else {
			c->watch[0] = 0;
			c->watch[1] = 1;
			wl_add(&wlist[c->dishes[0]], i, c->dishes[1]);
			wl_add(&wlist[c->dishes[1]], i, c->dishes[0]);
		}
	}
	return 1;
}

//---------- UNIT PROPAGATION ----------------
// returns the index of a conflicting clause, or -1 if there is none

int force_dishes(int *q) {
	while (*q < history_size) {
		int pvar = history[*q].var;
		int pval = history[*q].v;
		(*q)++;
		int flit = get_dish_wl_id(pvar, pval == TRUE ? 1 : 0);
		WList *wl = &wlist[flit];

		int i = 0;
		while (i < wl->size) {
			if (is_true(wl->data[i].ow_dish)) { i++; continue; }

			int ci = wl->data[i].ci;
			Employee *c = &employees[ci];
			int slot = (c->dishes[c->watch[0]] == flit) ? 0 : 1;
			int other = 1 - slot;
			int olit = c->dishes[c->watch[other]];

			if (is_true(olit)) {
				wl->data[i].ow_dish = olit;
				i++;
				continue;
			}

			int found = -1;
			for (int p = 0; p < c->size; p++) {
				if (p == c->watch[0] || p == c->watch[1]) continue;
				if (!is_false(c->dishes[p])) { found = p; break; }
			}

			if (found != -1) {
				c->watch[slot] = found;
				wl->data[i] = wl->data[wl->size - 1];
				wl->size--;
				wl_add(&wlist[c->dishes[found]], ci, olit);
				continue;
			}

			if (is_false(olit)) return ci; // conflict

			add_dish(dish_id(olit), dish_pol(olit) ? FALSE : TRUE, ci);
			i++;
		}
	}
	return -1;
}

//----------- CONFLICT ANALYSIS ----------------

static inline void dish_confl(int var) {
	activity[var] += var_inc;
	heap_update(var);
}

int analyze(int confl, int *learnt, int *bt_level) {
	int counter = 0;
	int lsize = 0;
	*bt_level = 0;

	// start from the conflicting clause
	Employee *c = &employees[confl];
	for (int j = 0; j < c->size; j++) {
		int var = dish_id(c->dishes[j]);
		if (!seen[var] && var_level[var] > 0) {
			seen[var] = 1;
			dish_confl(var);
			if (var_level[var] == dlevel) counter++;
			else {
				learnt[lsize++] = c->dishes[j];
				if (var_level[var] > *bt_level) *bt_level = var_level[var];
			}
		}
	}

	// walk back along the trail until only one current-level literal is left (first UIP)
	int idx = history_size - 1;
	while (counter > 1) {
		while (!seen[history[idx].var]) idx--;
		int var = history[idx].var;
		seen[var] = 0;
		counter--;

		int reason = var_reason[var];
		if (reason != -1) {
			Employee *r = &employees[reason];
			for (int j = 0; j < r->size; j++) {
				int v = dish_id(r->dishes[j]);
				if (v == var) continue;
				if (!seen[v] && var_level[v] > 0) {
					seen[v] = 1;
					dish_confl(v);
					if (var_level[v] == dlevel) counter++;
					else {
						learnt[lsize++] = r->dishes[j];
						if (var_level[v] > *bt_level) *bt_level = var_level[v];
					}
				}
			}
		}
		idx--;
	}

	// find the last marked variable on the trail
	while (!seen[history[idx].var]) idx--;
	int free_dec_dish = history[idx].var;

	// the learned literal is the NEGATION of the current assignment
	int free_dec_id = get_dish_wl_id(free_dec_dish, history[idx].v == TRUE ? 1 : 0);
	learnt[lsize++] = free_dec_id;

	// clear the seen marks
	for (int i = 0; i < lsize; i++) seen[dish_id(learnt[i])] = 0;

	int tmp = learnt[0];
	learnt[0] = learnt[lsize - 1];
	learnt[lsize - 1] = tmp;

	// the literal with the highest level goes to position 1 (second watch)
	if (lsize > 2) {
		int max_lvl = -1, max_idx = 1;
		for (int i = 1; i < lsize; i++) {
			int lv = var_level[dish_id(learnt[i])];
			if (lv > max_lvl) { max_lvl = lv; max_idx = i; }
		}
		if (max_idx != 1) {
			tmp = learnt[1];
			learnt[1] = learnt[max_idx];
			learnt[max_idx] = tmp;
		}
	}

	// activity decay
	var_inc *= (1.0 / 0.95);
	if (var_inc > 1e100) {
		for (int i = 0; i < tot_dishes; i++) activity[i] *= 1e-100;
		var_inc *= 1e-100;
	}

	return lsize;
}

//----------- BACKJUMP ----------------

// like backtracking, but undoes several decision levels at once
void backjump(int bt_level, int *q) {
	int target = dec_start[bt_level];
	for (int i = history_size - 1; i >= target; i--) {
		int var = history[i].var;
		val[var] = UNASSIGNED;
		var_level[var] = -1;
		var_reason[var] = -1;
		if (heap_pos[var] == -1) heap_insert(var);
	}
	history_size = target;
	dlevel = bt_level;
	*q = target;
}

//----------- LEARNED CLAUSE ----------------

void add_learnt_dish(int *dishes, int size) {
	if (num_employees == employees_cap) {
		employees_cap *= 2;
		employees = realloc(employees, employees_cap * sizeof(Employee));
	}
	int ci = num_employees++;
	employees[ci].dishes = malloc(size * sizeof(int));
	memcpy(employees[ci].dishes, dishes, size * sizeof(int));
	employees[ci].size = size;

	if (size == 1) {
		add_dish(dish_id(dishes[0]), dish_pol(dishes[0]) ? FALSE : TRUE, ci);
	} else {
		employees[ci].watch[0] = 0;
		employees[ci].watch[1] = 1;
		wl_add(&wlist[dishes[0]], ci, dishes[1]);
		wl_add(&wlist[dishes[1]], ci, dishes[0]);
		add_dish(dish_id(dishes[0]), dish_pol(dishes[0]) ? FALSE : TRUE, ci);
	}
}

//----------- BRANCHING ----------------

int choose_dish() {
	while (heap_size > 0) {
		int v = heap_pop();
		if (val[v] == UNASSIGNED) return v;
	}
	return -1;
}

//----------------- SOLVER AND RESTARTS ---------------------

static int luby(int i) {
	int k = 1;
	while (k < i + 1) k <<= 1;
	if (k == i + 1) return k >> 1;
	return luby(i - (k >> 1) + 1);
}

int solve(int k) {
	// free the clauses learned by previous solve() calls
	for (int i = num_original; i < num_employees; i++) free(employees[i].dishes);
	num_employees = num_original;

	int base = 100;
	for (int restart = 1; ; restart++) {
		if (!reset(k)) return 0;
		int q = 0;
		int limit = base * luby(restart);
		int conflicts = 0;

		int confl = force_dishes(&q);

		while (1) {
			if (confl != -1) {
				if (dlevel == 0) return 0; // unsatisfiable
				conflicts++;

				int bt_level;
				int lsize = analyze(confl, learnt_buf, &bt_level);
				backjump(bt_level, &q);
				add_learnt_dish(learnt_buf, lsize);

				if (conflicts >= limit) break; // restart

				confl = force_dishes(&q);
				continue;
			}
			int v = choose_dish();
			if (v == -1) return 1; // satisfied
			dec_start[dlevel++] = history_size;
			add_dish(v, TRUE, -1);
			confl = force_dishes(&q);
		}
	}
}

//---------------MAIN------------------------

int main(void) {
	table = calloc(TABLE_SIZE, sizeof(Dish));
	tot_dishes = read_menu();

	employees_cap = 64;
	employees = malloc(employees_cap * sizeof(Employee));
	num_original = read_employees();
	num_employees = num_original;

	// allocate solver structures
	val = malloc(tot_dishes * sizeof(int8_t));
	var_level = malloc(tot_dishes * sizeof(int));
	var_reason = malloc(tot_dishes * sizeof(int));
	wlist = malloc(2 * tot_dishes * sizeof(WList));
	for (int i = 0; i < 2 * tot_dishes; i++) wl_init(&wlist[i]);
	history = malloc(tot_dishes * sizeof(H_Step));
	dec_start = malloc((tot_dishes + 1) * sizeof(int));

	// heap and branching priorities
	activity = calloc(tot_dishes, sizeof(double));
	heap = malloc(tot_dishes * sizeof(int));
	heap_pos = malloc(tot_dishes * sizeof(int));

	// conflict analysis
	seen = calloc(tot_dishes, sizeof(char));
	learnt_buf = malloc(tot_dishes * sizeof(int));

	// initial activity = literal frequency
	for (int i = 0; i < num_original; i++)
		for (int j = 0; j < employees[i].size; j++)
			activity[dish_id(employees[i].dishes[j])] += 1.0;

	int n = num_original;

	if (solve(n)) {
		printf("OK\n");
	} else {
		int lo = 0, hi = n;
		while (lo < hi) {
			int mid = (lo + hi) / 2;
			if (solve(n - mid)) hi = mid;
			else lo = mid + 1;
		}
		int j = lo;
		printf("KO\n");
		for (int i = 1; i <= j; i++) printf("-%d\n", i);
		printf("OK\n");
	}

	free(table);
	return 0;
}
