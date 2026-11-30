# Impossible Catering: a CDCL SAT solver in C

Final project for *Algoritmi e Principi dell'Informatica / Algoritmi e Strutture Dati* at Politecnico di Milano (A.Y. 2025/26). Grade: **30/30 cum laude**.

## Problem

A company caterer offers a menu of dishes. Each employee states a preference as a disjunction of dishes to include or exclude (for example, "pasta OR NOT fish"). The task is to decide whether one menu can satisfy every employee at once. This is Boolean satisfiability (CNF-SAT).

If no such menu exists, employees are removed starting from the bottom of the company hierarchy until the remaining preferences become satisfiable. The program reports how many employees have to be removed.

Solutions are graded against automated tests on correctness, running time and memory use.

## Approach

The program is a **conflict-driven clause learning (CDCL)** SAT solver written from scratch in C, with no external libraries.

| Component | Implementation |
|---|---|
| Parsing | The whole input is read with a single `fread` and split by a hand-written tokenizer. |
| Dish lookup | Open-addressing hash table with double hashing (djb2 for the start index, FNV-1a for the step) and a prime table size. |
| Literal encoding | `2 * var + negated`, so a literal and its negation are adjacent and can be checked with a bit test. |
| Unit propagation | Two watched literals per clause, with a cached "blocker" literal that skips clauses already satisfied. |
| Conflict analysis | First-UIP clause learning, followed by non-chronological backjumping to the second-highest decision level. |
| Branching | VSIDS-style activity scores stored in a binary max-heap. Scores start from literal frequency, bumped variables gain more weight over time (factor 1/0.95), and all scores are rescaled before they overflow. |
| Restarts | Luby sequence scaled by 100 conflicts. Learned clauses are kept across restarts. |
| Hierarchy removal | Binary search on the number of removed employees, so only O(log n) solver calls are needed. Learned clauses are cleared between calls because they depend on the active clause set. |

## Build and run

```bash
gcc -O2 -o catering project.c
./catering < input.txt
```

**Input format**
- First line: the menu, as dish names separated by spaces.
- Each following line: one employee's clause. Dish names are separated by spaces, and a leading `-` negates a dish.

**Output**
- `OK` if all preferences can be satisfied together.
- Otherwise `KO`, followed by the removal steps, and then `OK`.

## Limits

- Dish names have at most 49 characters.
- Each clause has at most 2048 literals.
- The input file is at most 1 MB.
- The menu has at most 2053 dishes (the hash table size).
