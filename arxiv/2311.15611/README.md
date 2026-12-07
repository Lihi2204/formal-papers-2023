# Formalization of `arxiv-2311.15611`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`, `module` system) formalization under standard Lean axioms of Jitender Singh and Rishu Garg, *Some factorization results on polynomials having integer coefficients* (`arXiv:2311.15611v1`, `JSRG-2023v1.tex`).

## Formalization Notes

Source file: `JSRG-2023v1.tex` (`arXiv:2311.15611v1`, Jitender Singh & Rishu Garg, *Some factorization results on polynomials having integer coefficients*).

All statement discrepancies below are accompanied by compiling Lean 4 counterexamples satisfying every stated hypothesis of the source claim, together with sharp amended theorems proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). All cited Lean declarations live in `namespace Papers.arxiv_2311_15611`.

---

### Note 1: `Example 2` ($k = 1$, missing primitivity hypothesis)

1. **Source location**: `JSRG-2023v1.tex:206` (`Example 2`, lines 192–209, `arXiv:2311.15611v1`).
2. **Mathematical issue & counterexample**:
   The source considers $P_2 = \pm p^k d + a_1 z + \cdots + a_m z^m \in \mathbb{Z}[z]$ with $p$ prime, $k, d \ge 1$, $m \ge 2$, $p \nmid d$, and
   $$p^k > m \max\{|a_1|, |a_2| d, \ldots, |a_m| d^{m - 1}\},$$
   and concludes on line 206 that if $k = 1$, then $P_2$ is irreducible in $\mathbb{Z}[z]$.
   Because primitivity is omitted, any integer $c > 1$ dividing $\gcd(d, a_1, \ldots, a_m)$ divides $P_2$ in $\mathbb{Z}[z]$ without violating any stated hypothesis. For instance, with $p = 19$, $k = 1$, $d = 3$, $m = 2$,
   $$f(X) = 57 + 3 X + 3 X^2 = 3 (19 + X + X^2)$$
   has $f_0 = 19^1 \cdot 3$, $19 \nmid 3$, $2 \max\{|3|, |3| \cdot 3\} = 18 < 19$, and all complex zeros satisfying $|z| > 3$, yet $f$ is reducible in $\mathbb{Z}[X]$ (as $C\, 3 \cdot (19 + X + X^2)$).
3. **Lean 4 counterexample and formalization**:
   `Papers.arxiv_2311_15611.example2_counterexample_not_irreducible_k_one` (`Papers/arxiv_2311_15611/DiskExamples.lean:136`).
4. **Sharp amended theorem**:
   `Papers.arxiv_2311_15611.example2_irreducible_of_k_eq_one` (`Papers/arxiv_2311_15611/DiskExamples.lean:284`), adding `(hf_prim : f.IsPrimitive)` (from which an index $j \in \{1, \ldots, m\}$ with $p \nmid f_j$ is deduced automatically, yielding `Irreducible f`).

---

### Note 2: `Example 2` ($k \ge 2$ and $p \nmid a_1$, missing primitivity hypothesis)

1. **Source location**: `JSRG-2023v1.tex:208` (`Example 2`, first sentence, `arXiv:2311.15611v1`).
2. **Mathematical issue & counterexample**:
   The source states that if $k \ge 2$ and $p \nmid a_1$, then $P_2$ is irreducible in $\mathbb{Z}[z]$. Even with $p \nmid a_1$, primitivity is still needed: a common divisor $c > 1$ of $d, a_1, \ldots, a_m$ (coprime to $p$) can factor out of $P_2$. Explicitly, with $p = 2$, $k = 5$, $d = 3$, $m = 2$,
   $$f(X) = 96 + 3 X + 3 X^2 = 3 (32 + X + X^2)$$
   has $f_0 = 2^5 \cdot 3$, $2 \nmid 3$, $2 \nmid a_1 = 3$, $2 \max\{|3|, |3| \cdot 3\} = 18 < 32 = 2^5$, and all complex zeros satisfying $|z| > 3$, yet $f$ is reducible in $\mathbb{Z}[X]$.
3. **Lean 4 counterexample and formalization**:
   `Papers.arxiv_2311_15611.example2_counterexample_not_irreducible_k_ge_two` (`Papers/arxiv_2311_15611/DiskExamples.lean:180`).
4. **Sharp amended theorem**:
   `Papers.arxiv_2311_15611.example2_irredFactorCount_le` (`Papers/arxiv_2311_15611/DiskExamples.lean:318`, $j = 1$ branch), adding `(hf_prim : f.IsPrimitive)`, which yields `Irreducible f` whenever $k = 1$ or $j = 1$ (instantiated by `Papers.arxiv_2311_15611.example2_witness_irreducible` at `DiskExamples.lean:331` for $4 + X + X^2$).

---

### Note 3: `Example 2` ($\min\{2, j\} = 2$ misprint for $\min\{k, j\}$)

1. **Source location**: `JSRG-2023v1.tex:208` (`Example 2`, second sentence, `arXiv:2311.15611v1`).
2. **Mathematical issue & counterexample**:
   The source states that if $k \ge 2$ and $p \nmid a_j$ with $j \ge 2$, then $P_2$ is a product of at most $\min\{2, j\} = 2$ irreducible factors in $\mathbb{Z}[z]$. The constant `2` is a typographical substitution for `k` when invoking `Theorem 2`. Even when $P_2$ is monic (hence primitive), taking $p = 2$, $k = 12$, $d = 1$, $m = 3$, $j = 3$ with
   $$f(X) = (X - 16)^3 = -4096 + 768 X - 48 X^2 + X^3$$
   gives $f_0 = -2^{12} \cdot 1$, $3 \max\{768, 48, 1\} = 2304 < 4096 = 2^{12}$, $2 \nmid a_3 = 1$, and all complex zeros equal to $16$ outside $|z| \le 1$, yet $f$ has `irredFactorCount = 3 > 2 = \min(2, 3)` (matching the bound $\min(12, 3) = 3$).
3. **Lean 4 counterexample and formalization**:
   `Papers.arxiv_2311_15611.example2_counterexample_irredFactorCount_gt_two` (`Papers/arxiv_2311_15611/DiskExamples.lean:224`).
4. **Sharp amended theorem**:
   `Papers.arxiv_2311_15611.example2_irredFactorCount_le` (`Papers/arxiv_2311_15611/DiskExamples.lean:318`), proving `f.irredFactorCount ≤ min k j` (plus irreducibility when `k = 1 ∨ j = 1`) for primitive $P_2$.

---

### Note 4: `Lemma 8` (missing primitivity hypothesis)

1. **Source location**: `JSRG-2023v1.tex:283–287` (`Lemma 8`, `arXiv:2311.15611v1`).
2. **Mathematical issue & counterexample**:
   The lemma states that if $g = a_0 + a_1 z + \cdots + a_m z^m \in \mathbb{Z}[z]$ has $j \in \{0, \ldots, m - 1\}$ zeros in $|z| < 1 / |a_m|$ and $m - j$ zeros in $|z| > 1$, then $g$ is a product of at most $m - j$ irreducible factors in $\mathbb{Z}[z]$ (also writing $f$ in place of $g$, and implicitly assuming $a_m \neq 0$). Without primitivity, nontrivial integer content adds irreducible constant factors in $\mathbb{Z}[z]$ without changing the complex zeros. For $m = 1$, $j = 0$, the non-primitive polynomial
   $$g(X) = 2 (X - 2) = -4 + 2 X \in \mathbb{Z}[X]$$
   has $g(0) = -4 \neq 0$, $g_1 = 2 \neq 0$, $0$ zeros in $\{|z| < 1 / 2\}$, and $1 = 1 - 0$ zero ($z = 2$) in $\{|z| > 1\}$, yet `irredFactorCount = 2 > 1 = 1 - 0`.
3. **Lean 4 counterexample and formalization**:
   `Papers.arxiv_2311_15611.lemma2_counterexample_nonprimitive` (`Papers/arxiv_2311_15611/PelletFactorization.lean:136`).
4. **Sharp amended theorem**:
   `Papers.arxiv_2311_15611.irredFactorCount_le_of_pellet_separation` (`Papers/arxiv_2311_15611/PelletFactorization.lean:232`), combined with Note 5 below.

---

### Note 5: `Lemma 8` (missing $a_0 \neq 0$ hypothesis)

1. **Source location**: `JSRG-2023v1.tex:283–287` (`Lemma 8`, `arXiv:2311.15611v1`).
2. **Mathematical issue & counterexample**:
   Even when $g \in \mathbb{Z}[z]$ is primitive with $a_m \neq 0$, the lemma requires $a_0 \neq 0$ (used in line 286 via $1 \le |a_0|$). Without $a_0 \neq 0$, the factor $z$ produces a zero at $0$ inside $|z| < 1 / |a_m|$ together with a separate irreducible factor $z \in \mathbb{Z}[z]$ contributing to the factor count. Taking $m = 2$, $j = 1$,
   $$g(X) = X (X - 2) = -2 X + X^2 \in \mathbb{Z}[X]$$
   is monic (hence primitive) with $g_2 = 1 \neq 0$, $1$ zero ($z = 0$) in $\{|z| < 1\}$, and $1 = 2 - 1$ zero ($z = 2$) in $\{|z| > 1\}$, yet `irredFactorCount = 2 > 1 = 2 - 1`.
3. **Lean 4 counterexample and formalization**:
   `Papers.arxiv_2311_15611.lemma2_counterexample_coeff_zero` (`Papers/arxiv_2311_15611/PelletFactorization.lean:181`).
4. **Sharp amended theorem**:
   `Papers.arxiv_2311_15611.irredFactorCount_le_of_pellet_separation` (`Papers/arxiv_2311_15611/PelletFactorization.lean:232`), requiring `hg_prim : g.IsPrimitive`, `hg0 : g.coeff 0 ≠ 0`, `hgm : g.coeff m ≠ 0`, `hjm : j < m`, `hdeg : g.natDegree ≤ m`, and the disk root counts, proving `g.irredFactorCount ≤ m - j`.

---

### Harmless Typos, Redundant Hypotheses, and Proof Notes (Statements True as Stated)

- **`Theorem A` (`JSRG-2023v1.tex:92`)**: Prints $a_n z^m$ for $a_m z^m$; formalized with `f.natDegree ≤ m` and `f.coeff m`.
- **`Lemma C` (`JSRG-2023v1.tex:233–236`)**: Formalized without the redundant $k \ge 2$ (implied by $p \mid g(0)$, $p \mid h(0)$, $p^{k+1} \nmid f(0)$), nonconstancy of $g, h$, or ambient $m$.
- **`Theorem 2` (`JSRG-2023v1.tex:136–138`)**: Formalized without redundant $1 \le k$ and $j \le m$ hypotheses.
- **`Theorem 4` & `Corollary 5` statements (`JSRG-2023v1.tex:144–159`)**: Both print $a_n z^n$ in lines 144 and 154 (and proof lines 305–307 print $j < i \le n$) for $a_m z^m$. Moreover, `Theorem 4` assumes $1/b \le \delta \le 1$, whereas $\delta \le 1$ is unused in the proof and would obstruct deriving `Corollary 5` when $\gamma > |a_m|$; Lean omits $\delta \le 1$ and $m \ge 2$ (yielding a strictly stronger theorem).
- **`Theorem 4` proof (`JSRG-2023v1.tex:293`)**: States that $g(z) = b^{m - 1} f(z / b)$ and $f$ have the same number of irreducible factors in $\mathbb{Z}[z]$. When $b < |a_m|$ and $g$ is non-primitive, this fails (`Papers.arxiv_2311_15611.th4_nonprimitive_rescaled_witness` in `PelletFactorization.lean:357` gives $f = 1 + 8 X + 4 X^2$, $b = 2$, $g = 2 + 8 X + 2 X^2$ with content $2$). Passing to `g.primPart` preserves `irredFactorCount` (`Papers.arxiv_2311_15611.irredFactorCount_primPart_rescaledDiv_eq_of_isPrimitive`, `FactorCountHelpers.lean:391`) and completes the proof cleanly.
- **`Example 4` (`JSRG-2023v1.tex:221–230`)**: The stated claim holds as stated (and generalizes cleanly from $m \ge 3$ to $1 \le j \le m - 1$). Minor display typos on lines 225–227 ($a_i = a^i$ for $i = 0, \ldots, j$ instead of $|a_i| = a^i$ for $0 \le i < j$, and $\sum_{0 \le i < j - 1}$ instead of $\sum_{0 \le i < j}$) affect only the inline display sketch.

## Source & Attribution

- **Title**: *Some factorization results on polynomials having integer coefficients*
- **Author(s)**: Jitender Singh, Rishu Garg
- **Copyright**: Copyright © 2023 Jitender Singh, Rishu Garg (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2311.15611 (`arXiv:2311.15611v1`); DOI: https://doi.org/10.1080/00927872.2023.2301530; Communications in Algebra (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Canonical Carriers

- **Canonical carriers & upstream reuse**: Every theorem is stated on canonical `ℤ[X]`, `ℚ[X]`, `ℂ[X]`, `Polynomial.IsPrimitive`, `Polynomial.primPart`, `Polynomial.irredFactorCount` (`PaperLib.Dynamics.Polynomial.EventualStability`), and the Rouché/Pellet/Perron root-location infrastructure (`PaperLib.Analysis.Polynomial.RootLocation`).
- **Scope**: Formalizes all main theorems (`Theorem A`, `Theorem B`, `Theorem 1`–`Theorem 4`), corollaries (`Corollary 5`–`Corollary 7`), lemmas (`Lemma C`, `Lemma 8`), and examples (`Example 1`–`Example 4`) of `arXiv:2311.15611v1`. Statements in `Example 2` and `Lemma 8` that omit necessary hypotheses or contain misprints in the source preprint are shown not to hold as stated by compiling Lean counterexamples and formalized in amended form (see `## Formalization Notes`).

## Modules

- [`Papers.arxiv_2311_15611`](Papers/arxiv_2311_15611/): umbrella `module` re-exporting all six submodules.
- [`FactorCountHelpers.lean`](Papers/arxiv_2311_15611/FactorCountHelpers.lean): primitive integer polynomial unit/degree/factor-count helpers, integral rescaling `rescaledDiv` ($b^{m - 1} f(X / b)$) with `Polynomial.primPart` invariance, complex root-norm product bounds, Weintraub's criterion (`Theorem A`), and non-monic Perron (`Theorem B`).
- [`EisensteinGeneralizations.lean`](Papers/arxiv_2311_15611/EisensteinGeneralizations.lean): generalized Eisenstein divisibility lemma (`Lemma C`), factorization and irreducibility criterion (`Theorem 1`), and the cyclotomic-quotient polynomial family (`Example 1`).
- [`DiskFactorization.lean`](Papers/arxiv_2311_15611/DiskFactorization.lean): prime-power constant-term and leading-coefficient disk factorization theorems (`Theorem 2`, `Theorem 3`).
- [`DiskExamples.lean`](Papers/arxiv_2311_15611/DiskExamples.lean): root-exclusion bounds, compiling disproofs and adjusted formulations for `Example 2`, and leading-coefficient dominated factorization with automatic primitivity (`Example 3`).
- [`PelletFactorization.lean`](Papers/arxiv_2311_15611/PelletFactorization.lean): compiling disproofs and adjusted formulation for Pellet root-separation (`Lemma 8`), and dominant-coefficient factorization via rescaling and `Polynomial.primPart` (`Theorem 4`).
- [`DominantCorollaries.lean`](Papers/arxiv_2311_15611/DominantCorollaries.lean): scaling-parameter, leading-coefficient, and prime-power dominant-coefficient corollaries (`Corollary 5`, `Corollary 6`, `Corollary 7`), concrete irreducible cubic witnesses, and the alternating geometric-series polynomial family (`Example 4`).

## Source Correspondence Table

All public declarations below live in `namespace Papers.arxiv_2311_15611`.

| Source label (`JSRG-2023v1.tex`, `arXiv:2311.15611v1`) | Lean declaration(s) | Status | Non-vacuity witness / note |
|:--- |:--- |:--- |:--- |
| `Theorem A` (L91–93) | `weintraub_factor_natDegree_le` | Faithful | `weintraub_witness_irreducible_k_one` ($4 + 2X + X^2$) |
| `Theorem B` (L100–117) | `irreducible_of_nonmonic_perron` | Faithful | `nonmonic_perron_witness_irreducible` ($1 + 4X + 2X^2$) |
| `Lemma C` (L233–236) | `dvd_coeff_of_mul_of_prime_pow_dvd_coeff` | Generalizes | Drops redundant $k \ge 2$, $m$, nonconstancy |
| `Theorem 1` (L130–132) | `exists_factor_natDegree_le_of_prime_pow_dvd_coeff` | Faithful | `th1_witness_irreducible_j_eq_m`, `th1_witness_irreducible_j_eq_m_sub_one` |
| `Example 1` (L185–191) | `example1Poly`, `mul_X_sub_one_example1Poly`, `irreducible_example1Poly` | Faithful | Instantiated by $4 + 4X + X^3$ |
| `Theorem 2` (L136–138) | `irredFactorCount_le_of_coeff_zero_prime_pow` | Generalizes | Drops redundant $1 \le k$ and $j \le m$ |
| `Theorem 3` (L140–142) | `irredFactorCount_le_of_leadingCoeff_prime_pow` | Faithful | Instantiated via `example3_witness_irreducible` |
| `Example 2` (L192–209) | `example2_norm_gt_of_aeval_eq_zero`, `example2_counterexample_not_irreducible_k_one`, `example2_counterexample_not_irreducible_k_ge_two`, `example2_counterexample_irredFactorCount_gt_two`, `example2_irreducible_of_k_eq_one`, `example2_irredFactorCount_le` | Formalization notes repaired (`## Formalization Notes`) | `example2_witness_irreducible` ($4 + X + X^2$) |
| `Example 3` (L210–220) | `example3_norm_gt_of_aeval_eq_zero`, `example3_irredFactorCount_le` | Generalizes | `example3_witness_irreducible` ($9 + X + 4X^2$) |
| `Lemma 8` (L283–287) | `lemma2_counterexample_nonprimitive`, `lemma2_counterexample_coeff_zero`, `irredFactorCount_le_of_pellet_separation` | Formalization notes repaired (`## Formalization Notes`) | Adds `IsPrimitive`, $a_0 \neq 0$, $a_m \neq 0$ |
| `Theorem 4` (L144–150) | `irredFactorCount_le_of_dominant_coeff_div` | Generalizes | Drops redundant $\delta \le 1, m \ge 2$; `th4_nonprimitive_rescaled_witness` motivates `primPart` |
| `Corollary 5` (L153–159) | `irredFactorCount_le_of_dominant_coeff_gamma` | Generalizes | Drops redundant $m \ge 2$; `cor0_witness_irreducible` ($1 + X + 47X^2 + 2X^3$) |
| `Corollary 6` (L169–175) | `irredFactorCount_le_of_dominant_coeff_leading` | Generalizes | Drops redundant $m \ge 2$; `cor1_witness_irreducible` ($1 + X + 11X^2 + 2X^3$) |
| `Corollary 7` (L177–183) | `irredFactorCount_le_of_dominant_coeff_prime_pow` | Generalizes | Drops redundant $N \ge 1, c_0 c_1 \neq 0, p \nmid c_0 c_1$; `cor2_witness_irreducible` ($1 + 2X + 48X^2 + 2X^3$) |
| `Example 4` (L221–230) | `example4Poly`, `example4_irredFactorCount_le` | Generalizes | `example4_witness_irreducible` ($1 + 3X + 9X^2 + X^3$) |

## Reproducible Verification Commands

```bash
lake build
lake exe runLinter --no-build
lake exe module-system Papers.arxiv_2311_15611
lake exe axioms --module Papers.arxiv_2311_15611
```
