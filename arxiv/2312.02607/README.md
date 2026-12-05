# Projective Space Stern Decoding and Application to SDitH (`arXiv:2312.02607v1`)

## Source & Attribution

- **Title**: *Projective Space Stern Decoding and Application to SDitH*
- **Author(s)**: Kevin Carrier, Valérian Hatey, Jean-Pierre Tillich
- **Copyright**: Copyright © 2023 Kevin Carrier, Valérian Hatey, Jean-Pierre Tillich (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2312.02607 (`arXiv:2312.02607v1`); arXiv cs.IT (2023)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

---

## Overview & Scope

This formalization covers all definitions, algorithms, lemmas, and theorems of `arXiv:2312.02607v1` (Sections 1–7 and Appendix A) inside `namespace Papers.«arxiv-2312.02607»`, built on canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers (`TauCeti.LinearCode`, `Matrix.checkedBy`, `Matrix.generatedBy`, `TauCeti.IsInformationSet`, `hammingNorm`, `TauCeti.weightShell`, `TauCeti.hammingSphereVolume`, `Projectivization`, `GaloisField 2 8`, and `ZMod 251`). All declarations are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero custom axioms.

Empirical runtime and numerical security bit-estimate tables (Tables 7.2 and 7.4) are omitted as numerical benchmark evaluations; all twelve SDitH v1.0 and v1.1 code and $d$-split parameter sets $(q, n, k, t, d)$ from Tables 7.1 and 7.3 are formalized and validated in `DSplit.lean`. Four formalization notes (two explicit boundary/domain hypotheses and two minor algebraic/indexing discrepancies in the compiled source) are documented in `## Formalization Notes` below. All theorem, lemma, definition, notation, problem, table, and equation numbers follow the compiled `llncs` `[runningheads, envcountsame, envcountsect]` layout (`\counterwithin{equation}{section}`, `\counterwithin{table}{section}`).

---

## Module Structure

| Module | Paper Coverage | Key Formalized Results |
|:--- |:--- |:--- |
| [`Papers/arxiv-2312.02607.lean`](Papers/arxiv_2312_02607/) | Root export | Re-exports all five formalization submodules. |
| [`Defs.lean`](Papers/arxiv_2312_02607/Defs.lean) | Sections 1–3 (`Problem 1.1`, `Eqs. (2.1)–(2.3)`, `Eqs. (3.1)–(3.8)`) | `IsSyndromeSolution`, `gilbertVarshamovDistance`, `expectedSyndromeSolutions`, `avg_card_syndromeSolutionSet_eq`, `sternPartProb`, `sternSuccessProb`, `sternIterCost`. |
| [`Reduction.lean`](Papers/arxiv_2312_02607/Reduction.lean) | Section 4 (`Theorem 4.1`, `Eqs. (4.1)–(4.3)`) | `systematicParityCheck`, `augmentedCode`, `generatedBy_systematicAugmentedGen`, `augmentedCode_eq_of_mulVec_eq`, `card_codeWeightShell_augmentedCode`, `sphereVolume_add_pow_le`, `reduction_success_prob_ge`, `reduction_expected_calls_le`. |
| [`ProjectiveStern.lean`](Papers/arxiv_2312_02607/ProjectiveStern.lean) | Sections 5.1 & 5.3 (`Definition 5.2`, `Lemma 5.3`, `Algorithm 2`, `Eqs. (5.1)–(5.7)` & `(5.38)–(5.41)`) | `ProjQuot`, `card_projQuot`, `particularRepr`, `mulVec_projClass_eq_iff`, `projectiveSternCandidate`, `projectiveStern_sound`, `projectiveStern_complete`, `leadingOneRepr`, `projectiveCollisionCount_identity`. |
| [`Complexity.lean`](Papers/arxiv_2312_02607/Complexity.lean) | Sections 5.2–5.3 (`Theorem 5.4`, `Eqs. (5.8)–(5.42)`) | `projInnerPartProb`, `projInnerSuccessProb`, `projGaussCost`, `ChainState`, `initialChainDist`, `markovTransition`, `fundamentalMatrix`, `expectedOuterTemp`, `projSternComplexity`. |
| [`DSplit.lean`](Papers/arxiv_2312_02607/DSplit.lean) | Sections 6–7 & Appendix A (`Notation 6.1`, `Problem 6.2`, `Theorems 6.3–6.4`, `Eqs. (6.1)–(6.6)`, `Tables 7.1 & 7.3`, `Eqs. (A.1)–(A.6)`) | `IsDSplitError`, `card_dSplitWeightShell`, `card_perms_isDSplitError_eq`, `dsplit_particular_reduction_prob`, `dsplit_multi_solution_bound`, `twoSplitInnerPartProb`, `twoSplitGaussCost`, `SDitHParams`, `sdith_params_valid`. |

---

## Formalization Notes

The notes below document clarified boundary/domain hypotheses and factual mathematical discrepancies identified in the compiled LaTeX source (`arXiv.tex`, `arXiv:2312.02607v1`, *"Projective Space Stern Decoding and Application to SDitH"* by Kevin Carrier, Valérian Hatey, and Jean-Pierre Tillich) during Lean 4 formalization, together with concrete witnesses and the statements formalized in `Papers/arxiv-2312.02607/`.

### 1. Boundary and Zero-Syndrome Event Hypotheses in Theorem 4.1 (Section 4, Theorem 4.1)

#### Source Location
`arXiv:2312.02607v1` (`arXiv.tex`), Section 4 (*"Reducing the decoding problem to the low weight codeword search"*), Theorem 4.1 and its proof (lines 590–649).

#### Note
Theorem 4.1 states that for any $t \in \llbracket 0, n \rrbracket$, a uniformly random parity-check matrix $\mathbf{H} \in \mathbb{F}_q^{(n-k) \times n}$ with right kernel $\mathcal{C}$, and $\mathbf{s} = \mathbf{H}\widetilde{\mathbf{e}}$ with $|\widetilde{\mathbf{e}}| = t$, augmenting to $\mathcal{C}' = \langle \mathcal{C}, \mathbf{z} \rangle = \langle \mathcal{C}, \widetilde{\mathbf{e}} \rangle$ yields success probability $1 - \mathbb{E}_{\mathbf{H}}[|\mathcal{C}(t)|]/\mathbb{E}_{\mathbf{H}}[|\mathcal{C}'(t)|] \ge \frac{q - 1}{q}$ and expected calls $\le \frac{q}{q - 1}$. Its proof writes $\mathcal{C}'$ as the disjoint union of the $q$ cosets $\mathcal{C} + \alpha \widetilde{\mathbf{e}}$ ($\alpha \in \mathbb{F}_q$), concluding $\mathbb{E}_{\mathbf{H}}[|\mathcal{C}'(t)|] = q\,\mathbb{E}_{\mathbf{H}}[|\mathcal{C}(t)|] + (q - 1)(1 - q^{-(n-k)})$.

Two boundary/event conditions are implicit in that derivation and made explicit in the formalization:

1. **Nonzero weight ($1 \le t$):** When $t = 0$, the unique weight-$0$ error is $\widetilde{\mathbf{e}} = \mathbf{0} \in \mathcal{C}$, so $\mathcal{C}' = \mathcal{C}$ for every $\mathbf{H}$ and $|\mathcal{C}(0)| = |\mathcal{C}'(0)| = 1$ (violating $q\,\mathbb{E}_{\mathbf{H}}[|\mathcal{C}(0)|] \le \mathbb{E}_{\mathbf{H}}[|\mathcal{C}'(0)|]$ for all $q \ge 2$).
2. **Coset collapse on the event $\mathbf{H}\widetilde{\mathbf{e}} = \mathbf{0}$:** Even for $t \ge 1$, over uniform $\mathbf{H} \in \mathbb{F}_q^{(n-k) \times n}$, the event $\mathbf{H}\widetilde{\mathbf{e}} = \mathbf{0}$ ($\widetilde{\mathbf{e}} \in \mathcal{C}$) occurs with probability $q^{-(n-k)}$. On this event all cosets $\mathcal{C} + \alpha \widetilde{\mathbf{e}}$ coincide with $\mathcal{C}$, so $|\mathcal{C}'(t)| = |\mathcal{C}(t)|$ rather than $|\mathcal{C}(t)| + (q - 1)|\mathcal{C}'_1(t)|$. Accounting exactly for this event (with $V \coloneqq \binom{n}{t}(q - 1)^t$) gives the unconditional expectation
   $$\mathbb{E}_{\mathbf{H}}[|\mathcal{C}'(t)|] = q\,\mathbb{E}_{\mathbf{H}}[|\mathcal{C}(t)|] + (q - 1)\!\left(1 - \frac{q}{q^{n-k}} - \frac{V - (q - 1)}{q^{2(n-k)}}\right),$$
   while conditioning on $\mathbf{H}\widetilde{\mathbf{e}} \neq \mathbf{0}$ recovers the disjoint coset sum verbatim (`sum_card_codeWeightShell_augmented_ne_zero_eq`).

Consequently, the unconditional inequality $q\,\mathbb{E}_{\mathbf{H}}[|\mathcal{C}(t)|] \le \mathbb{E}_{\mathbf{H}}[|\mathcal{C}'(t)|]$ — and hence the Theorem 4.1 bounds $\ge \frac{q - 1}{q}$ and $\le \frac{q}{q - 1}$ — holds if and only if
$$\binom{n}{t}(q - 1)^t + q^{n - k + 1} \le q^{2(n - k)} + (q - 1).$$
This bound holds automatically whenever $q \ge 2$, $n - k \ge 2$, and $V \le q^{n-k}$ ($t \le d_{\mathsf{GV}}(n, k)$), as proved in `sphereVolume_add_pow_le`, and holds across all twelve SDitH v1.0 and v1.1 parameter sets in Tables 7.1 and 7.3 (including v1.0 where $V > q^{n-k}$). By contrast, at codimension $n - k = 1$ — for example $(q, n, k, t) = (2, 2, 1, 1)$ where $V = 2 = q^{n-k}$ — direct enumeration over all four matrices $\mathbf{H} \in \mathbb{F}_2^{1 \times 2}$ for $\widetilde{\mathbf{e}} = (1, 0)$ gives $\mathbb{E}_{\mathbf{H}}[|\mathcal{C}(1)|] = 1$ and $\mathbb{E}_{\mathbf{H}}[|\mathcal{C}'(1)|] = 7/4$, so the unconditional ratio yields success probability $1 - 4/7 = 3/7 < 1/2 = (q - 1)/q$ and expected calls $7/3 > 2 = q/(q - 1)$.

#### Statement Formalized
In `Papers/arxiv-2312.02607/Reduction.lean`:
- `avg_card_codeWeightShell_augmented_eq` proves the exact unconditional expectation identity for all $1 \le t$ and $k \le n$, and `sum_card_codeWeightShell_augmented_ne_zero_eq` proves the disjoint-coset identity conditioned on $\mathbf{H}\widetilde{\mathbf{e}} \neq \mathbf{0}$.
- `reduction_success_prob_ge` and `reduction_expected_calls_le` prove the Theorem 4.1 bounds under `hk : k < n`, `ht : 1 ≤ t`, and `hbound : hammingSphereVolume (Fintype.card F) n t + (Fintype.card F) ^ (n - k + 1) ≤ (Fintype.card F) ^ (2 * (n - k)) + (Fintype.card F - 1)`, with `sphereVolume_add_pow_le` discharging `hbound` automatically whenever `2 ≤ q`, `2 ≤ n - k`, and `hammingSphereVolume q n t ≤ q ^ (n - k)`.

---

### 2. Transposed Indices of the Fundamental Matrix in $N_{\mathrm{out}}^{\mathrm{tmp}}$ (Section 5.2, Eq. (5.25))

#### Source Location
`arXiv:2312.02607v1` (`arXiv.tex`), Section 5.2 (*"Reusing pivots in the Gaussian elimination"*), lines 854–893, Eq. (5.25).

#### Note
In Eq. (5.18), the transition matrix $\mathbf{\Pi}$ of the $(t+2)$-state absorbing Markov chain is defined row-indexed by the current state $u$ and column-indexed by the next state $v$:
$$\mathbf{\Pi}[u, v] \coloneqq \mathbb{P}(X_{i+1} = v \mid X_i = u).$$
With $\mathbf{\Pi}'$ denoting the $(t+1) \times (t+1)$ transient submatrix indexed by $(u, v) \in \{0, \dots, t\}^2$ (Eq. (5.24)) and $\mathbf{F} \coloneqq (\mathbf{I}_{t+1} - \mathbf{\Pi}')^{-1} = \sum_{m=0}^{\infty} (\mathbf{\Pi}')^m$ (Eq. (5.23)), the entry $\mathbf{F}[v, u]$ equals the expected number of visits to transient state $u$ starting from initial transient state $v$. Weighting by the initial distribution $\mathbb{P}(X_0 = v)$ (Eq. (5.17)), the expected number of transient outer-loop iterations before absorption is
$$N_{\mathrm{out}}^{\mathrm{tmp}} = \sum_{v=0}^{t} \sum_{u=0}^{t} \mathbb{P}(X_0 = v)\, \mathbf{F}[v, u] = \mathbf{x}_0^{\top} \mathbf{F} \mathbf{1}.$$
In Eq. (5.25), the source writes $\sum_{u=0}^{t} \sum_{v=0}^{t} \mathbb{P}(X_0 = v)\, \mathbf{F}[u, v]$ with transposed matrix indices $\mathbf{F}[u, v]$. Whenever $\mathbf{\Pi}'$ is asymmetric (in particular, whenever $p_{\mathrm{in}} > 0$ makes row $2p$ non-symmetric and $\mathbf{x}_0$ is non-symmetric), $\mathbf{F}[u, v] \neq \mathbf{F}[v, u]$ and the transposed sum differs from the expected absorption time.

#### Counterexample (Lean 4)
Take genuine coding parameters $(n, k, t, p, c, p_{\mathrm{in}}) = (5, 1, 2, 1, 1, 1)$ over any finite field (valid parameters: $0 < k + 1 = 2 < n = 5$, $2p = 2 = t$, $c = 1 \le \min(k + 1, n - k - 1) = 2$, $p_{\mathrm{in}} = 1 \in (0, 1]$). Here $X_0 \in \{0, 1, 2\}$ with $\mathbb{P}(X_0 = 0) = 3/10$, $\mathbb{P}(X_0 = 1) = 6/10$, $\mathbb{P}(X_0 = 2) = 1/10$, and
$$\mathbf{\Pi}' = \begin{pmatrix} 1/3 & 2/3 & 0 \\ 1/3 & 1/2 & 1/6 \\ 0 & 0 & 0 \end{pmatrix}, \qquad \mathbf{F} = (\mathbf{I}_3 - \mathbf{\Pi}')^{-1} = \begin{pmatrix} 9/2 & 6 & 1 \\ 3 & 6 & 1 \\ 0 & 0 & 1 \end{pmatrix}.$$
The source's transposed sum $\sum_{u=0}^{2} \sum_{v=0}^{2} \mathbb{P}(X_0 = v)\,\mathbf{F}[u, v]$ evaluates to $\frac{39}{4}$, whereas the true expected absorption time `expectedOuterTemp 5 1 2 1 1 1` evaluates to $\frac{191}{20}$:

```lean
import Papers.«arxiv-2312.02607».Complexity

open Papers.«arxiv-2312.02607»

example :
    (∑ u : Fin 3, ∑ v : Fin 3,
      initialChainDist 5 1 2 (some v) * fundamentalMatrix 5 1 2 1 1 1 u v) = 39 / 4 ∧
    expectedOuterTemp 5 1 2 1 1 1 = 191 / 20 ∧
    (∑ u : Fin 3, ∑ v : Fin 3,
      initialChainDist 5 1 2 (some v) * fundamentalMatrix 5 1 2 1 1 1 u v) ≠
    expectedOuterTemp 5 1 2 1 1 1 := by
  let F₀ : Matrix (Fin 3) (Fin 3) ℝ := !![9 / 2, 6, 1; 3, 6, 1; 0, 0, 1]
  have hmul : (1 - transientSubmatrix 5 1 2 1 1 1) * F₀ = 1 := by
    ext i j
    simp only [Matrix.mul_apply, Matrix.sub_apply, Matrix.one_apply]
    rw [Fin.sum_univ_three]
    fin_cases i <;> fin_cases j <;>
      norm_num [F₀, transientSubmatrix, markovTransition, hypergeomStep, Finset.sum_range_succ,
        Nat.choose]
  have hF : fundamentalMatrix 5 1 2 1 1 1 = F₀ := Matrix.inv_eq_right_inv hmul
  have hL : (∑ u : Fin 3, ∑ v : Fin 3,
      initialChainDist 5 1 2 (some v) * fundamentalMatrix 5 1 2 1 1 1 u v) = 39 / 4 := by
    rw [hF]
    simp only [Fin.sum_univ_three]
    norm_num [F₀, initialChainDist, Nat.choose]
  have hR : expectedOuterTemp 5 1 2 1 1 1 = 191 / 20 := by
    rw [expectedOuterTemp_def, hF, Fin.sum_univ_three, Fin.sum_univ_three, Fin.sum_univ_three,
      Fin.sum_univ_three]
    norm_num [F₀, initialChainDist, Nat.choose]
  exact ⟨hL, hR, by linarith⟩
```

#### Amended Statement Formalized
In `Papers/arxiv-2312.02607/Complexity.lean`, `expectedOuterTemp` is defined with the row-stochastic index order
$$N_{\mathrm{out}}^{\mathrm{tmp}} = \sum_{v=0}^{t} \sum_{u=0}^{t} \mathbb{P}(X_0 = v)\, \mathbf{F}[v, u].$$

---

### 3. Base-Nonnegativity Hypothesis $\varepsilon_1 \le r$ in Theorem 6.4 (Section 6, Theorem 6.4, Eq. (6.3))

#### Source Location
`arXiv:2312.02607v1` (`arXiv.tex`), Section 6 (*"The $d$-split decoding problem"*), Theorem 6.4 (Eq. (6.3)) and its proof (lines 997–1018).

#### Note
Theorem 6.4 deduces the multi-solution inequality (Eq. (6.3))
$$p_d \le 1 - \left(1 - r^{-1}\bigl(1 - (1 - p_1)^{1/N_1}\bigr)\right)^{N_d}, \qquad r \coloneqq \frac{\binom{n/d}{t/d}^d}{\binom{n}{t}},$$
from the Theorem 6.3 single-solution bound $\varepsilon_1 \ge r \varepsilon_d$ (Eq. (6.2)) and the multi-solution relations $p_d = 1 - (1 - \varepsilon_d)^{N_d}$ and $p_1 = 1 - (1 - \varepsilon_1)^{N_1}$, by passing from $1 - r^{-1}\varepsilon_1 \le 1 - \varepsilon_d$ to $(1 - r^{-1}\varepsilon_1)^{N_d} \le (1 - \varepsilon_d)^{N_d}$.

Raising both sides to $N_d > 1$ (and defining real powers over $\mathbb{R}$ for general $N_d \ge 0$) preserves the inequality only when the base is nonnegative: $1 - r^{-1}\varepsilon_1 \ge 0$, i.e., $\varepsilon_1 \le r$. For the permutation-wrapper algorithm constructed in Theorem 6.3 (`dsplit_particular_reduction_prob`), this holds automatically because the wrapper achieves the exact probability $\varepsilon_1 = r \cdot \varepsilon_d \le r$. However, if one assumes only the standalone inequality $r \varepsilon_d \le \varepsilon_1$ with $\varepsilon_1, \varepsilon_d \in [0, 1]$, the bound fails whenever $r < 1$ and $\varepsilon_1 > r$: for $d = m = t = 2$ ($r = \binom{2}{1}^2 / \binom{4}{2} = 2/3$), $N_1 = 1$, $N_d = 2$, and $\varepsilon_d = \varepsilon_1 = 1$, we have $r \varepsilon_d = 2/3 \le 1 = \varepsilon_1$ and $p_d = p_1 = 1$, whereas the right-hand side of Eq. (6.3) evaluates to
$$1 - \left(1 - \frac{3}{2} \cdot 1\right)^2 = 1 - \left(-\frac{1}{2}\right)^2 = \frac{3}{4} < 1 = p_d.$$
(Separately, Theorems 6.3 and 6.4 write the syndrome vector as $\mathbf{s} \in \mathbb{F}_q^n$ rather than $\mathbf{s} \in \mathbb{F}_q^{n-k}$ as in Problems 1.1 and 6.2; the formalization types `s : ρ → F` matching the row index `ρ` of `H`.)

#### Statement Formalized
In `Papers/arxiv-2312.02607/DSplit.lean`, `dsplit_multi_solution_bound` proves Eq. (6.3) with the explicit domain hypothesis `hε1_le_r : ε₁ ≤ dSplitDensityRatio d m t` alongside `ε₁ ≤ 1`, `0 < N₁`, `0 ≤ Nd`, and `0 < dSplitDensityRatio d m t` (which is discharged automatically for the Theorem 6.3 permutation wrapper $\varepsilon_1 = r \cdot \varepsilon_d$).

---

### 4. Extraneous Exponent $d$ in the Formula for $N_1$ (Section 6, Eq. (6.5))

#### Source Location
`arXiv:2312.02607v1` (`arXiv.tex`), Section 6 (*"The $d$-split decoding problem"*), Eqs. (6.4)–(6.5) (lines 1023–1030).

#### Note
When comparing $d$-split syndrome decoding $\mathrm{SD}(d, \mathbf{H}, \mathbf{s}, t)$ against standard syndrome decoding $\mathrm{SD}(1, \mathbf{H}, \mathbf{s}, t)$ for an injected weight-$t$ error vector, the expected number of $d$-split solutions is stated in Eq. (6.4) as
$$N_d = 1 + \frac{\binom{n/d}{t/d}^d (q - 1)^t - 1}{q^{n-k}},$$
and immediately afterward in Eq. (6.5) the expected number of standard (unconstrained weight-$t$) solutions is written as
$$N_1 = 1 + \frac{\binom{n}{t}^d (q - 1)^t - 1}{q^{n-k}},$$
carrying an extraneous exponent $d$ on $\binom{n}{t}$. For standard syndrome decoding ($d = 1$ block of length $n$), the weight-$t$ Hamming sphere in $\mathbb{F}_q^n$ has size $\binom{n}{t}(q - 1)^t$ (as in Section 2, Eq. (2.3), Section 3, Eq. (3.6), and Section 4, Theorem 4.1), so the true expected number of solutions is
$$N_1 = 1 + \frac{\binom{n}{t}(q - 1)^t - 1}{q^{n-k}}.$$

#### Counterexample (Lean 4)
For any parameters with $q > 1$, $0 < t < n$, and $d > 1$ — and in particular for the SDitH v1.0 Category III parameters $(q, n, k, t, d) = (256, 352, 193, 120, 2)$ from Table 7.1 of `arXiv:2312.02607v1` — the formula with $\binom{n}{t}^d$ differs strictly from the true expected number of standard syndrome decoding solutions (`expectedSyndromeSolutions q n k t`):

```lean
import Papers.«arxiv-2312.02607».Defs

open Papers.«arxiv-2312.02607»

theorem n1_exponent_counterexample {q n k t d : ℕ}
    (hq : 1 < q) (ht0 : 0 < t) (htn : t < n) (hd : 1 < d) :
    (1 + (((n.choose t) ^ d * (q - 1) ^ t - 1 : ℕ) : ℝ) / (q : ℝ) ^ (n - k)) ≠
      expectedSyndromeSolutions q n k t := by
  rw [expectedSyndromeSolutions_def, TauCeti.hammingSphereVolume_def]
  have ha : 1 < n.choose t := by
    have h1 : (t + 1).choose t ≤ n.choose t := Nat.choose_le_choose t htn
    rw [Nat.choose_succ_self_right] at h1
    omega
  have hb : 0 < (q - 1) ^ t := Nat.pow_pos (by omega)
  have hc : (0 : ℝ) < (q : ℝ) ^ (n - k) := pow_pos (by exact_mod_cast (by omega : 0 < q)) _
  have hge1 : 1 ≤ n.choose t * (q - 1) ^ t := Nat.mul_pos (by omega) hb
  have hpow_lt : n.choose t < (n.choose t) ^ d := by
    simpa using Nat.pow_lt_pow_right ha hd
  have hnum : n.choose t * (q - 1) ^ t - 1 < (n.choose t) ^ d * (q - 1) ^ t - 1 := by
    have hmul : n.choose t * (q - 1) ^ t < (n.choose t) ^ d * (q - 1) ^ t :=
      Nat.mul_lt_mul_of_pos_right hpow_lt hb
    omega
  have hcast : ((n.choose t * (q - 1) ^ t - 1 : ℕ) : ℝ) =
      ((n.choose t * (q - 1) ^ t : ℕ) : ℝ) - 1 := by
    rw [Nat.cast_sub hge1, Nat.cast_one]
  have hreal : ((n.choose t * (q - 1) ^ t - 1 : ℕ) : ℝ) <
      (((n.choose t) ^ d * (q - 1) ^ t - 1 : ℕ) : ℝ) := by
    exact_mod_cast hnum
  have hdiv : ((n.choose t * (q - 1) ^ t - 1 : ℕ) : ℝ) / (q : ℝ) ^ (n - k) <
      (((n.choose t) ^ d * (q - 1) ^ t - 1 : ℕ) : ℝ) / (q : ℝ) ^ (n - k) :=
    div_lt_div_of_pos_right hreal hc
  rw [hcast] at hdiv
  linarith

example :
    (1 + (((Nat.choose 352 120) ^ 2 * (256 - 1) ^ 120 - 1 : ℕ) : ℝ) /
      (256 : ℝ) ^ (352 - 193)) ≠
      expectedSyndromeSolutions 256 352 193 120 :=
  n1_exponent_counterexample (by decide) (by decide) (by decide) (by decide)
```

#### Amended Statement Formalized
In `Papers/arxiv-2312.02607/Defs.lean`, `expectedSyndromeSolutions` formalizes $N_1 = 1 + \frac{\binom{n}{t}(q - 1)^t - 1}{q^{n-k}}$ (and in `Papers/arxiv-2312.02607/DSplit.lean`, `expectedDSplitSolutions q 1 n k t` coincides with `expectedSyndromeSolutions q n k t`).
