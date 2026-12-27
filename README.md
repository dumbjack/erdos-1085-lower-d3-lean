# Erdős Problem 1085 — 3D Unit Distance Lower Bound in Lean 4

This repository contains a complete, self-contained Lean 4 formalization **by Gemini Neon** of `Erdos1085.erdos_1085.variants.lower_d3` from [`google-deepmind/formal-conjectures`](https://github.com/google-deepmind/formal-conjectures/blob/d3dbc6f0a6e87ee69238d653b045db30ca5a6c63/FormalConjectures/ErdosProblems/1085.lean), proving Erdős's (1960) lower bound on the maximum number of unit-distance pairs among $n$ points in $\mathbb{R}^3$:

$$f_3(n) = \Omega\!\left(n^{4/3} \log\log n\right).$$

## Attribution & Maintenance

- **Formalized by**: Gemini Neon
- **Author / Maintainer**: 洪浩淼 (Hong Haomiao) (`@dumbjack`)
- **Original Mathematical Result**: Paul Erdős, *On sets of distances of $n$ points in Euclidean space*, Magyar Tud. Akad. Mat. Kutató Int. Közl. 5 (1960), 165–169.
- **Target Statement Source**: [`google-deepmind/formal-conjectures`](https://github.com/google-deepmind/formal-conjectures) (`FormalConjectures/ErdosProblems/1085.lean`, reference commit `d3dbc6f0a6e87ee69238d653b045db30ca5a6c63`).

## Proof Overview

The proof in `Solution.lean` is completely elementary and self-contained (zero `sorry`, standard axioms `[propext, Classical.choice, Quot.sound]` only):

1. **Local solution count modulo odd primes $p$**: For every odd prime $p$, the congruence $a^2 + b^2 + c^2 \equiv -1 \pmod{p}$ has exactly $p^2 + p$ solutions in $(\mathbb{Z}/p\mathbb{Z})^3$.
2. **Chinese Remainder Theorem**: Setting $Q = \prod_{3 \le p \le y} p$, the congruence $a^2 + b^2 + c^2 \equiv -1 \pmod{Q}$ has $\prod_{3 \le p \le y} (p^2 + p) = Q^2 \prod_{3 \le p \le y}(1 + 1/p)$ solutions in $(\mathbb{Z}/Q\mathbb{Z})^3$.
3. **Elementary primorial & Euler-product bounds**: Using Erdős's central binomial coefficient bound $\prod_{p \le y} p \le 4^y$ and an elementary lower bound $\prod_{3 \le p \le y}(1 + 1/p) \ge c \log y$, we choose $y \asymp \log n$ so that $Q \le \lfloor n^{1/3} / 8 \rfloor$.
4. **Pigeonhole on $r_3^+(R)$**: Averaging over $\{0, \dots, qQ - 1\}^3$ yields an integer $R \in [1, 3(qQ)^2]$ with $R \equiv -1 \pmod Q$ having $\gg n^{1/3} \log\log n$ representations $R = a^2 + b^2 + c^2$ with $0 \le a, b, c < \lfloor k/2 \rfloor$.
5. **3D Lattice Embedding**: Rescaling $\{0, \dots, k-1\}^3 \subset \mathbb{Z}^3$ by $1/\sqrt{R}$ (and padding to $n$ points) produces a configuration in $\mathbb{R}^3$ with $\gg k^3 \cdot k \log\log k \gg n^{4/3} \log\log n$ unit-distance pairs.

## Build & Verification

- **Lean toolchain**: `leanprover/lean4:v4.36.0`
- **Mathlib revision**: `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`

```bash
lake build Challenge Solution
```
