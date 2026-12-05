# Formalization of *On a Special Case of Dirichlet's Theorem* (`arXiv:2311.11946v1`)

## Formalization Notes

The following notes document minor discrepancies identified in the compiled LaTeX source (`main.tex`, `arXiv:2311.11946v1`, Jhixon Macías, *On a Special Case of Dirichlet's Theorem*) during formalization:

### 1. Variable Typo in Theorem `\ref{mth}` (`main.tex:162`)

- **Source statement** (`main.tex:161–163`):
  > Let $p$ a prime number. Then, for every positive integer $h$ such that $\gcd(h,k)=1$, the arithmetic progression $\mathbf{A}(h,p)$ contains infinitely many prime numbers.
- **Note**: The condition $\gcd(h, k) = 1$ contains an unbound modulus $k$ in place of $p$. Both the Abstract (`main.tex:73`) and the Introduction (`main.tex:93`) state the intended coprimality hypothesis $\gcd(h, p) = 1$.
- **Counterexample to the literal text**: Taking $p = 3$, $h = 3$, and $k = 1$ gives $h \ge 1$ and $\gcd(3, 1) = 1$, while $\mathbf{A}(3, 3) = \{3m + 3 \mid m \in \mathbb{N}\} = \{3, 6, 9, \dots\}$ contains only the single prime $3$ (not infinitely many primes).
- **Resolution in Lean**: `Papers.arxiv_2311_11946.infinite_primes_in_arithProg_prime` states the intended hypothesis `Nat.Coprime h p` ($\gcd(h, p) = 1$).

### 2. Quotient Gap Step in Lemma `\ref{l1}` (`main.tex:150`) and Residue Lifting in Theorem `\ref{mth}` (`main.tex:167`)

- **Source argument** (`main.tex:134–156` and `main.tex:167`):
  1. In the inductive step of Lemma `\ref{l1}`, assuming all sufficiently large primes lie in $\mathbf{A}(h_1, k) \cup \mathbf{A}(h_2, k)$ with $p_n = k f(n) + h_1$ and $p_{n+1} = k g(n+1) + h_2$, the proof asserts at `main.tex:150` that $g(n+1) \ge g(n) + 2$ for every $n$.
  2. In the deduction of Theorem `\ref{mth}` from Lemma `\ref{l1}` (`main.tex:167`), given $h \ge 1$ with $\gcd(h, p_i) = 1$, the proof applies Lemma `\ref{l1}` directly to $\mathbf{A}(h, k)$ with the same initial term $h$.
- **Counterexamples to the intermediate steps**:
  1. Even when $q(m) = \lfloor p_m / k \rfloor$ is defined for all $m \ge 1$, two consecutive primes in distinct residue classes $h_1 < h_2$ modulo $k$ can lie in the same block $[k m, k(m+1))$, giving $q(n+1) = q(n) = m$ and $q(n+1) - q(n) = 0 < 2$. Concretely, for $k = 15$, $p_5 = 11 = 15 \cdot 0 + 11$ and $p_6 = 13 = 15 \cdot 0 + 13$ satisfy $q(6) - q(5) = 0 < 2$ (and similarly $p_{20} = 71 = 15 \cdot 4 + 11$ and $p_{21} = 73 = 15 \cdot 4 + 13$ satisfy $q(21) - q(20) = 0 < 2$).
  2. In `main.tex:167`, if $s = 2$, $p_1 = 3$, $q = 5$, $k = 15$, and $h = 5$, then $\gcd(h, p_1) = \gcd(5, 3) = 1$, whereas $\gcd(h, k) = \gcd(5, 15) = 5 \ne 1$.
- **Resolution in Lean**:
  - The valid two-class deduction (`main.tex:117–127`) is formalized directly in `Papers.arxiv_2311_11946.exists_two_coprime_residues_infinite_primes`.
  - Both Lemma `\ref{l1}` (`infinite_primes_in_arithProg_of_odd_squarefree`) and Theorem `\ref{mth}` (`infinite_primes_in_arithProg_prime`) are mathematically true and are proved unconditionally under standard Lean axioms via `Mathlib.NumberTheory.LSeries.PrimesInAP`.
  - The reduction `infinite_primes_in_arithProg_prime_of_lemma_l1` lifts $h$ coprime to $p$ via the Chinese Remainder Theorem (`Nat.chineseRemainder`) to $h' \ge h$ satisfying $h' \equiv h \pmod p$ and $\gcd(h', k) = 1$, giving $\mathbf{A}(h', k) \subseteq \mathbf{A}(h, p)$.

## Source & Attribution

- **Title**: *On a Special Case of Dirichlet's Theorem*
- **Author(s)**: Jhixon Macías
- **Copyright**: Copyright © 2023 Jhixon Macías (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2311.11946 (`arXiv:2311.11946v1`); arXiv math.GM (2023)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Overview

This formalization covers all definitions, partition lemmas, prime-gap deductions, main theorems, and topological remarks of Jhixon Macías, *On a Special Case of Dirichlet's Theorem* (`arXiv:2311.11946v1`, compiled source `main.tex` up to `\end{document}`):

1. **Arithmetic Progressions and Coprime Partitions (`Defs.lean`)**:
   - $\mathbf{A}(h, k) := k(\mathbf{N} \cup \{0\}) + h = \{k m + h \mid m \in \mathbb{N}\}$ (`arithProg`),
   - $\mathbf{G}(n) := \{m \in \mathbb{N}_{>0} \mid \gcd(n, m) = 1\}$ (`coprimePosSet`),
   - $\mathbf{M}(p) := \{m \in \mathbb{N}_{>0} \mid p \mid m\}$ (`posMultiples`),
   - $\mathbf{G}(S, k) := \mathbf{G}(k) \setminus \bigcup_{h \in S} \mathbf{A}(h, k)$ (`coprimePosSetAvoid`),
   - $s := \liminf_{n \to \infty} (p_{n+1} - p_n)$ in `ℕ∞` (`primeGapLiminf`, built on the 1-indexed prime sequence `Nat.nthPrimeOne`),
   - Partition identities $\mathbf{G}(p) = \mathbf{N}_{>0} \setminus \mathbf{M}(p) = \bigcup_{h=1}^{p-1} \mathbf{A}(h, p)$ (`coprimePosSet_prime_eq_diff`, `coprimePosSet_prime_eq_iUnion`) and $\mathbf{G}(k) = \bigcap_{p \in k.\mathrm{primeFactors}} \mathbf{G}(p) = \bigcup_{1 \le h < k,\, \gcd(h, k) = 1} \mathbf{A}(h, k)$ (`coprimePosSet_eq_iInter_primeFactors`, `coprimePosSet_eq_biUnion`).

2. **Prime-Gap Limit Inferior and Two-Class Pigeonhole Argument (`PrimeGaps.lean`)**:
   - Parity lower bound $2 \le s$ (`two_le_primeGapLiminf`) and extraction of infinitely many gaps $< k$ when $s < k$ (`frequently_primeGap_lt_of_primeGapLiminf_lt`).
   - Elementary pigeonhole existence of at least one coprime residue class modulo $k \ge 2$ containing infinitely many primes (`exists_coprime_residue_infinite_primes`).
   - Elementary parity and bounded-gap proof that for any odd modulus $k > s$, at least two distinct coprime residue classes modulo $k$ contain infinitely many primes (`exists_two_coprime_residues_infinite_primes`).

3. **Main Theorems and Kirch-Topology Density (`MainTheorem.lean`)**:
   - **Lemma `\ref{l1}`** (`infinite_primes_in_arithProg_of_odd_squarefree` and finite-product form `infinite_primes_in_arithProg_of_primeFactors_gt_two`): for every odd square-free integer $k = \prod_{i=1}^r p_i > s$ (with each $p_i > 2$ prime) and every positive integer $h$ with $\gcd(h, k) = 1$, $\mathbf{A}(h, k)$ contains infinitely many primes.
   - **Reduction of Theorem `\ref{mth}` from Lemma `\ref{l1}`** (`infinite_primes_in_arithProg_prime_of_lemma_l1`): formalizes the paper's three-case deduction ($p = 2$, $p > s$, and $2 < p \le s$ via $k = q \cdot \prod_{2 < p_i \le s} p_i$ with Chinese Remainder Theorem residue lifting).
   - **Theorem `\ref{mth}`** (`infinite_primes_in_arithProg_prime`): for every prime $p$ and every positive integer $h$ with $\gcd(h, p) = 1$, $\mathbf{A}(h, p)$ contains infinitely many primes.
   - **Remark 2 (`dense_prime_kirchTopology`)**: density of the prime numbers in `ℕ+` equipped with the Kirch (prime integer) topology `kirchTopology`.

## Scope

- Every theorem and lemma in `Papers.arxiv_2311_11946` is proved unconditionally under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero non-standard axioms.
- Minor statement and proof discrepancies in the source preprint are documented with explicit counterexamples in `## Formalization Notes`.

## Module Structure

- `Papers/arxiv_2311_11946.lean`: top-level module importing all components.
- `Papers/arxiv_2311_11946/Defs.lean`: core definitions, `@[simp]` lemmas, and set-theoretic partitions.
- `Papers/arxiv_2311_11946/PrimeGaps.lean`: prime-gap `liminf` bounds and the two-class pigeonhole argument.
- `Papers/arxiv_2311_11946/MainTheorem.lean`: Lemma `\ref{l1}`, reduction to Theorem `\ref{mth}`, Theorem `\ref{mth}`, Kirch-topology density, and non-vacuity checks.
- `## Formalization Notes`: statement and proof discrepancy notes for `arXiv:2311.11946v1`.
