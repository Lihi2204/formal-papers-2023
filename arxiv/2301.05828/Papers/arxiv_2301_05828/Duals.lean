module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Diptimayee Jena and Salila Dutta,
"Fractional ordered Euler Riesz difference sequence spaces" (listed in source metadata as
"Fractional ordered Euler Riesz sequence space"), arXiv:2301.05828,
https://arxiv.org/abs/2301.05828v1. Original paper copyright (c) 2023 Diptimayee Jena and Salila
Dutta, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors or copyright holders is implied. See README.md. -/

public import Papers.arxiv_2301_05828.Topology
public import PaperLib.Analysis.SequenceSpace.MaddoxSequence.SummableMatrixClass

/-!
# $\alpha$-, $\beta$-, and $\gamma$-Duals of Fractional Ordered Euler-Riesz Difference Spaces

This module formalizes Section 5 (Theorem 5.1, `main.tex` lines 264–370) of Jena and Dutta
(arXiv:2301.05828), determining the $\alpha$-, $\beta$-, and $\gamma$-duals of all three
fractional ordered Euler-Riesz difference sequence spaces $[\ell_\infty, \Delta^{(\tau)}, p]_{er}$,
$[c_0, \Delta^{(\tau)}, p]_{er}$, and $[c, \Delta^{(\tau)}, p]_{er}$ ($D_1^{(\tau)}(p)$ through
$D_9^{(\tau)}(p)$) via the triangular matrix-domain dual matrices $U^{(a)}$ and $V^{(a)}$
(`domainAlphaMatrix` and `domainBetaMatrix` applied to $S = (\tilde{B}^{(\tau)})^{-1}$) and
Grosse-Erdmann's matrix-class characterizations, together with concrete counterexamples refuting
the misprinted dual formulas in `main.tex` lines 334–348.

## Main declarations

* **Dual-transform matrices `U^{(a)}` and `V^{(a)}` for `(B̃^(τ))⁻¹`**:
  `eulerRieszAlphaMatrix`, `eulerRieszBetaMatrix`, `eulerRieszAlphaMatrix_apply_of_le`,
  `eulerRieszAlphaMatrix_eq_gammaQuotient`, `eulerRieszBetaMatrix_apply_of_le`,
  `eulerRieszBetaMatrix_eq_gammaQuotient`.
* **Grosse-Erdmann matrix-class characterizations**:
  `grosseErdmann_lInfty_maddoxL`, `grosseErdmann_lInfty_maddoxLInfty`,
  `grosseErdmann_lInfty_maddoxC`, `grosseErdmann_lInfty_maddoxC0`,
  `grosseErdmann_c0_maddoxLInfty`, `grosseErdmann_c0_maddoxC`, `grosseErdmann_c0_maddoxC0`,
  `grosseErdmann_c_maddoxLInfty`, `grosseErdmann_c_maddoxC`, `grosseErdmann_c_maddoxC0`.
* **Dual sets $D_1^{(\tau)}(p)$ through $D_9^{(\tau)}(p)$**:
  `eulerRieszLInftyAlphaDualSet` ($D_1^{(\tau)}(p)$),
  `eulerRieszLInftyBetaDualSet` ($D_2^{(\tau)}(p)$),
  `eulerRieszLInftyGammaDualSet` ($D_3^{(\tau)}(p)$),
  `eulerRieszC0AlphaDualSet` ($D_4^{(\tau)}(p)$),
  `eulerRieszC0BetaDualSet` ($D_5^{(\tau)}(p)$),
  `eulerRieszC0GammaDualSet` ($D_6^{(\tau)}(p)$),
  `eulerRieszCAlphaDualSet` ($D_7^{(\tau)}(p)$),
  `eulerRieszCBetaDualSet` ($D_8^{(\tau)}(p)$),
  `eulerRieszCGammaDualSet` ($D_9^{(\tau)}(p)$).
* **Complete dual characterizations (Theorem 5.1)**:
  `alphaDual_eulerRieszLInftySet`, `betaDual_eulerRieszLInftySet`, `gammaDual_eulerRieszLInftySet`,
  `alphaDual_eulerRieszC0Set`, `betaDual_eulerRieszC0Set`, `gammaDual_eulerRieszC0Set`,
  `alphaDual_eulerRieszCSet`, `betaDual_eulerRieszCSet`, `gammaDual_eulerRieszCSet`.
* **Counterexamples and intended-domain non-triviality**:
  `not_misprinted_D2_singleIndex_eq_betaDual`,
  `not_misprinted_D2_singleIndex_eq_betaDual_neg`, `unitSeq_zero_mem_all_duals`.

## Source correspondence

* `main.tex` (Section 5, lines 264–370):
  - `main.tex` lines 268–270: multiplier spaces `S(X, Y)` and `α`-, `β`-, `γ`-duals (`alphaDual`,
    `betaDual`, `gammaDual` from `PaperLib.Analysis.MaddoxSequence.Basic`).
  - `\label{lm5}`, `\label{lm4}`: Grosse-Erdmann matrix-class theorems
    (`grosseErdmann_lInfty_*`, `grosseErdmann_c0_*`, `grosseErdmann_c_*`, recalling
    `memMatrixClass_maddoxLInfty_*`, `memMatrixClass_maddoxC0_*`, `memMatrixClass_maddoxC_*` from
    `PaperLib.Analysis.MaddoxSequence.{MatrixClass,NullMatrixClass,SummableMatrixClass}`).
  - Theorem 5.1 (`main.tex` lines 329–370, matrices $U$ and $V$ in lines 353–366 and sets
    $D_1^{(\tau)}(p) \dots D_6^{(\tau)}(p)$ plus the remaining three duals mentioned on line 369):
    `eulerRieszAlphaMatrix`, `eulerRieszBetaMatrix`, `alphaDual_eulerRiesz*`,
    `betaDual_eulerRiesz*`, `gammaDual_eulerRiesz*`.

## Formalization notes

* In `main.tex` lines 334–348, Theorem 5.1 contains multiple typographical discrepancies:
  1. In $D_1^{(\tau)}(p)$ and $D_4^{(\tau)}(p)$ (lines 334, 340), the factor $M^{1 / p_k}$ /
     $M^{-1 / p_k}$ is written outside the inner sum over $k \in K$ instead of inside it, and
     the supremum is written over $k \in \tau$ instead of finite subsets $K \subseteq \mathbb{N}$
     (for $D_4^{(\tau)}(p)$ and $D_7^{(\tau)}(p)$, the paper's standing assumption
     $0 < p_k \le H < \infty$ suffices directly via a Baire Category argument on `MaddoxC0`
     without assuming $\inf_k p_k > 0$).
  2. In $D_2^{(\tau)}(p)$, $D_3^{(\tau)}(p)$, and $D_6^{(\tau)}(p)$ (lines 336, 338, 344), the
     double-indexed matrix $V^{(a)}_{n, k}$ (lines 363–366) is misprinted as a single-indexed
     expression $\tilde{B}^{(\tau)}(a_k / q_k) Q_k$ (with reversed indices $(j - i)!$ in line
     347), omitting the outer index $n$ and the row-convergence condition in $D_2^{(\tau)}(p)$.
  3. In $D_5^{(\tau)}(p)$ (line 342), the factor $M^{-1 / p_k}$ is omitted entirely from the
     summand, and the column-limit sequence $\alpha_k = \lim_{n \to \infty} V^{(a)}_{n, k}$ is
     omitted.
  4. In lines 355 and 365, the $k = n$ diagonal branch is duplicated (`\frac{2^n Q_n}{q_n}`,
     missing $a_n$ in line 355), and in line 355 $a_n$ is placed in the denominator instead of the
     numerator.
  The counterexamples `not_misprinted_D2_singleIndex_eq_betaDual` and
  `not_misprinted_D2_singleIndex_eq_betaDual_neg` formally refute the misprinted single-indexed
  $D_2$ and $D_3$ conditions in both directions at $\tau = 0$, $q \equiv 1$, $p \equiv 1$.
-/

@[expose] public section

namespace Papers.arxiv_2301_05828

open Filter Topology SequenceSpace PaperLib.SequenceSpace
open scoped BigOperators Nat

/-! ### Section 1: Triangular dual matrices `U^{(a)}` and `V^{(a)}` for `(B̃^(τ))⁻¹` -/

section DualMatrices

/-- The lower-triangular `α`-dual matrix `U^{(a)}_{n, k} = a_n ((B̃^(τ))⁻¹)_{n, k}` (`k ≤ n`)
and `0` (`k > n`). -/
noncomputable def eulerRieszAlphaMatrix (τ : ℝ) (q Q a : ℕ → ℝ) (n k : ℕ) : ℝ :=
  domainAlphaMatrix (eulerRieszFracInvMatrix τ q Q) a n k

theorem eulerRieszAlphaMatrix_def (τ : ℝ) (q Q a : ℕ → ℝ) (n k : ℕ) :
    eulerRieszAlphaMatrix τ q Q a n k =
      domainAlphaMatrix (eulerRieszFracInvMatrix τ q Q) a n k := (rfl)

/-- Explicit sum formula for `U^{(a)}_{n, k}` when `k ≤ n`. -/
theorem eulerRieszAlphaMatrix_apply_of_le (τ : ℝ) (q Q a : ℕ → ℝ) {n k : ℕ} (h : k ≤ n) :
    eulerRieszAlphaMatrix τ q Q a n k =
      a n * ∑ j ∈ Finset.Icc k n,
        (-1 : ℝ) ^ (n - k) * (j.choose k : ℝ) * Ring.choose (-τ) (n - j) *
          (2 ^ k * Q k / q j) := by
  rw [eulerRieszAlphaMatrix_def, domainAlphaMatrix_apply_of_le _ _ h,
    eulerRieszFracInvMatrix_apply_of_le τ q Q h]

@[simp]
theorem eulerRieszAlphaMatrix_apply_of_gt (τ : ℝ) (q Q a : ℕ → ℝ) {n k : ℕ} (h : n < k) :
    eulerRieszAlphaMatrix τ q Q a n k = 0 :=
  domainAlphaMatrix_apply_of_gt _ _ h

/-- Gamma-quotient formula for `U^{(a)}_{n, k}` when `k ≤ n` and `-τ` avoids `-1, -2, …`. -/
theorem eulerRieszAlphaMatrix_eq_gammaQuotient {τ : ℝ} (hτ : ¬ ∃ m : ℕ, -τ = -((m : ℝ) + 1))
    (q Q a : ℕ → ℝ) {n k : ℕ} (h : k ≤ n) :
    eulerRieszAlphaMatrix τ q Q a n k =
      a n * ∑ j ∈ Finset.Icc k n,
        (-1 : ℝ) ^ (n - k) * (j.choose k : ℝ) *
          (Real.Gamma (-τ + 1) / (((n - j)! : ℝ) * Real.Gamma (-τ - (n - j : ℕ) + 1))) *
          (2 ^ k * Q k / q j) := by
  rw [eulerRieszAlphaMatrix_def, domainAlphaMatrix_apply_of_le _ _ h,
    eulerRieszFracInvMatrix_eq_gammaQuotient hτ q Q n k, ite_eq_left h]

/-- The lower-triangular `β`/`γ`-dual matrix `V^{(a)}_{n, k} = ∑_{m=k}^n a_m ((B̃^(τ))⁻¹)_{m, k}`
(`k ≤ n`) and `0` (`k > n`). -/
noncomputable def eulerRieszBetaMatrix (τ : ℝ) (q Q a : ℕ → ℝ) (n k : ℕ) : ℝ :=
  domainBetaMatrix (eulerRieszFracInvMatrix τ q Q) a n k

theorem eulerRieszBetaMatrix_def (τ : ℝ) (q Q a : ℕ → ℝ) (n k : ℕ) :
    eulerRieszBetaMatrix τ q Q a n k =
      domainBetaMatrix (eulerRieszFracInvMatrix τ q Q) a n k := (rfl)

/-- Explicit double-sum formula for `V^{(a)}_{n, k}` when `k ≤ n`. -/
theorem eulerRieszBetaMatrix_apply_of_le (τ : ℝ) (q Q a : ℕ → ℝ) {n k : ℕ} (h : k ≤ n) :
    eulerRieszBetaMatrix τ q Q a n k =
      ∑ m ∈ Finset.Icc k n, a m *
        ∑ j ∈ Finset.Icc k m,
          (-1 : ℝ) ^ (m - k) * (j.choose k : ℝ) * Ring.choose (-τ) (m - j) *
            (2 ^ k * Q k / q j) := by
  rw [eulerRieszBetaMatrix_def, domainBetaMatrix_apply_of_le _ _ h]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  rw [eulerRieszFracInvMatrix_apply_of_le τ q Q (Finset.mem_Icc.1 hm).1]

@[simp]
theorem eulerRieszBetaMatrix_apply_of_gt (τ : ℝ) (q Q a : ℕ → ℝ) {n k : ℕ} (h : n < k) :
    eulerRieszBetaMatrix τ q Q a n k = 0 :=
  domainBetaMatrix_apply_of_gt _ _ h

/-- Gamma-quotient formula for `V^{(a)}_{n, k}` when `k ≤ n` and `-τ` avoids `-1, -2, …`. -/
theorem eulerRieszBetaMatrix_eq_gammaQuotient {τ : ℝ} (hτ : ¬ ∃ m : ℕ, -τ = -((m : ℝ) + 1))
    (q Q a : ℕ → ℝ) {n k : ℕ} (h : k ≤ n) :
    eulerRieszBetaMatrix τ q Q a n k =
      ∑ m ∈ Finset.Icc k n, a m *
        ∑ j ∈ Finset.Icc k m,
          (-1 : ℝ) ^ (m - k) * (j.choose k : ℝ) *
            (Real.Gamma (-τ + 1) / (((m - j)! : ℝ) * Real.Gamma (-τ - (m - j : ℕ) + 1))) *
            (2 ^ k * Q k / q j) := by
  rw [eulerRieszBetaMatrix_def, domainBetaMatrix_apply_of_le _ _ h]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  rw [eulerRieszFracInvMatrix_eq_gammaQuotient hτ q Q m k,
    ite_eq_left (Finset.mem_Icc.1 hm).1]

end DualMatrices

/-! ### Section 2: Dual sets `D_1^{(τ)}(p)` through `D_9^{(τ)}(p)` -/

section DualSets

/-- `D_1^{(τ)}(p) = ([ℓ_∞, Δ^(τ), p]_{er})^α`. -/
noncomputable def eulerRieszLInftyAlphaDualSet (τ : ℝ) (q Q p : ℕ → ℝ) : Set (ℕ → ℝ) :=
  {a | ∀ M : ℕ, 2 ≤ M →
    (∀ K : Finset ℕ, Summable fun n ↦
      |∑ k ∈ K, eulerRieszAlphaMatrix τ q Q a n k * (M : ℝ) ^ (1 / p k)|) ∧
    BddAbove (Set.range fun K : Finset ℕ ↦
      ∑' n, |∑ k ∈ K, eulerRieszAlphaMatrix τ q Q a n k * (M : ℝ) ^ (1 / p k)|)}

/-- `D_2^{(τ)}(p) = ([ℓ_∞, Δ^(τ), p]_{er})^β`. -/
noncomputable def eulerRieszLInftyBetaDualSet (τ : ℝ) (q Q p : ℕ → ℝ) : Set (ℕ → ℝ) :=
  {a | (∀ M : ℕ, 2 ≤ M →
      ∀ n, Summable fun k ↦ |eulerRieszBetaMatrix τ q Q a n k| * (M : ℝ) ^ (1 / p k)) ∧
    ∃ α : ℕ → ℝ, ∀ M : ℕ, 2 ≤ M →
      (∀ n, Summable fun k ↦ |eulerRieszBetaMatrix τ q Q a n k - α k| * (M : ℝ) ^ (1 / p k)) ∧
      Tendsto (fun n ↦ ∑' k, |eulerRieszBetaMatrix τ q Q a n k - α k| * (M : ℝ) ^ (1 / p k))
        atTop (𝓝 0)}

/-- `D_3^{(τ)}(p) = ([ℓ_∞, Δ^(τ), p]_{er})^γ`. -/
noncomputable def eulerRieszLInftyGammaDualSet (τ : ℝ) (q Q p : ℕ → ℝ) : Set (ℕ → ℝ) :=
  {a | ∀ M : ℕ, 2 ≤ M →
    (∀ n, Summable fun k ↦ |eulerRieszBetaMatrix τ q Q a n k| * (M : ℝ) ^ (1 / p k)) ∧
    BddAbove (Set.range fun n ↦ ∑' k, |eulerRieszBetaMatrix τ q Q a n k| * (M : ℝ) ^ (1 / p k))}

/-- `D_4^{(τ)}(p) = ([c₀, Δ^(τ), p]_{er})^α`. -/
noncomputable def eulerRieszC0AlphaDualSet (τ : ℝ) (q Q p : ℕ → ℝ) : Set (ℕ → ℝ) :=
  {a | ∃ M : ℕ, 2 ≤ M ∧
    (∀ K : Finset ℕ, Summable fun n ↦
      |∑ k ∈ K, eulerRieszAlphaMatrix τ q Q a n k * (M : ℝ) ^ (-(1 / p k))|) ∧
    BddAbove (Set.range fun K : Finset ℕ ↦
      ∑' n, |∑ k ∈ K, eulerRieszAlphaMatrix τ q Q a n k * (M : ℝ) ^ (-(1 / p k))|)}

/-- `D_5^{(τ)}(p) = ([c₀, Δ^(τ), p]_{er})^β`. -/
noncomputable def eulerRieszC0BetaDualSet (τ : ℝ) (q Q p : ℕ → ℝ) : Set (ℕ → ℝ) :=
  {a | (∃ α : ℕ → ℝ,
      (∀ k, Tendsto (fun n ↦ eulerRieszBetaMatrix τ q Q a n k) atTop (𝓝 (α k))) ∧
      ∃ M : ℕ, 2 ≤ M ∧
        (∀ n, Summable fun k ↦
          |eulerRieszBetaMatrix τ q Q a n k - α k| * (M : ℝ) ^ (-(1 / p k))) ∧
        BddAbove (Set.range fun n ↦
          ∑' k, |eulerRieszBetaMatrix τ q Q a n k - α k| * (M : ℝ) ^ (-(1 / p k)))) ∧
    ∃ M : ℕ, 2 ≤ M ∧
      (∀ n, Summable fun k ↦ |eulerRieszBetaMatrix τ q Q a n k| * (M : ℝ) ^ (-(1 / p k))) ∧
      BddAbove (Set.range fun n ↦
        ∑' k, |eulerRieszBetaMatrix τ q Q a n k| * (M : ℝ) ^ (-(1 / p k)))}

/-- `D_6^{(τ)}(p) = ([c₀, Δ^(τ), p]_{er})^γ`. -/
noncomputable def eulerRieszC0GammaDualSet (τ : ℝ) (q Q p : ℕ → ℝ) : Set (ℕ → ℝ) :=
  {a | ∃ M : ℕ, 2 ≤ M ∧
    (∀ n, Summable fun k ↦ |eulerRieszBetaMatrix τ q Q a n k| * (M : ℝ) ^ (-(1 / p k))) ∧
    BddAbove (Set.range fun n ↦
      ∑' k, |eulerRieszBetaMatrix τ q Q a n k| * (M : ℝ) ^ (-(1 / p k)))}

/-- `D_7^{(τ)}(p) = ([c, Δ^(τ), p]_{er})^α`. -/
noncomputable def eulerRieszCAlphaDualSet (τ : ℝ) (q Q p : ℕ → ℝ) : Set (ℕ → ℝ) :=
  {a | a ∈ eulerRieszC0AlphaDualSet τ q Q p ∧
    (∀ n, MemCSSeq (eulerRieszAlphaMatrix τ q Q a n)) ∧
    MemL1Seq fun n ↦ seriesLim (eulerRieszAlphaMatrix τ q Q a n)}

/-- `D_8^{(τ)}(p) = ([c, Δ^(τ), p]_{er})^β`. -/
noncomputable def eulerRieszCBetaDualSet (τ : ℝ) (q Q p : ℕ → ℝ) : Set (ℕ → ℝ) :=
  {a | a ∈ eulerRieszC0BetaDualSet τ q Q p ∧
    (∀ n, MemCSSeq (eulerRieszBetaMatrix τ q Q a n)) ∧
    ∃ l : ℝ, Tendsto (fun n ↦ seriesLim (eulerRieszBetaMatrix τ q Q a n)) atTop (𝓝 l)}

/-- `D_9^{(τ)}(p) = ([c, Δ^(τ), p]_{er})^γ`. -/
noncomputable def eulerRieszCGammaDualSet (τ : ℝ) (q Q p : ℕ → ℝ) : Set (ℕ → ℝ) :=
  {a | a ∈ eulerRieszC0GammaDualSet τ q Q p ∧
    (∀ n, MemCSSeq (eulerRieszBetaMatrix τ q Q a n)) ∧
    BddAbove (Set.range fun n ↦ |seriesLim (eulerRieszBetaMatrix τ q Q a n)|)}

end DualSets

/-! ### Section 3: Grosse-Erdmann matrix-class characterizations -/

section GrosseErdmannLemmas

/-- Characterization of matrix transformations from `ℓ_∞(p)` into `ℓ(q)` for `p_k > 0` and
`1 ≤ q_n ≤ Q < ∞`. -/
theorem grosseErdmann_lInfty_maddoxL {𝕜 : Type*} [RCLike 𝕜] {p q : ℕ → ℝ}
    (hp : ∀ k, 0 < p k) (hq1 : ∀ n, 1 ≤ q n) (hq_bdd : BddAbove (Set.range q))
    (A : ℕ → ℕ → 𝕜) :
    MemMatrixClass A {x | MemMaddoxLInfty p x} {y | MemMaddoxL q y} ↔
      ∀ N : ℕ, 2 ≤ N →
        (∀ K : Finset ℕ, Summable fun n ↦
          ‖∑ k ∈ K, A n k * (((N : ℝ) ^ (1 / p k) : ℝ) : 𝕜)‖ ^ q n) ∧
        BddAbove (Set.range fun K : Finset ℕ ↦
          ∑' n, ‖∑ k ∈ K, A n k * (((N : ℝ) ^ (1 / p k) : ℝ) : 𝕜)‖ ^ q n) :=
  memMatrixClass_maddoxLInfty_maddoxL_iff hp hq1 hq_bdd A

/-- Characterization of matrix transformations from `ℓ_∞(p)` into `ℓ_∞(q)` for `p_k > 0` and
`0 < q_n ≤ Q < ∞`. -/
theorem grosseErdmann_lInfty_maddoxLInfty {𝕜 : Type*} [RCLike 𝕜] {p q : ℕ → ℝ}
    (hp : ∀ k, 0 < p k) (hq_pos : ∀ n, 0 < q n) (hq_bdd : BddAbove (Set.range q))
    (A : ℕ → ℕ → 𝕜) :
    MemMatrixClass A {x | MemMaddoxLInfty p x} {y | MemMaddoxLInfty q y} ↔
      ∀ N : ℕ, 2 ≤ N → (∀ n, Summable fun k ↦ ‖A n k‖ * (N : ℝ) ^ (1 / p k)) ∧
        BddAbove (Set.range fun n ↦ (∑' k, ‖A n k‖ * (N : ℝ) ^ (1 / p k)) ^ q n) :=
  memMatrixClass_maddoxLInfty_maddoxLInfty_iff hp hq_pos hq_bdd A

/-- Characterization of matrix transformations from `ℓ_∞(p)` into `c(q)` for `p_k > 0` and
`0 < q_n ≤ Q < ∞`. -/
theorem grosseErdmann_lInfty_maddoxC {𝕜 : Type*} [RCLike 𝕜] {p q : ℕ → ℝ}
    (hp : ∀ k, 0 < p k) (hq_pos : ∀ n, 0 < q n) (hq_bdd : BddAbove (Set.range q))
    (A : ℕ → ℕ → 𝕜) :
    MemMatrixClass A {x | MemMaddoxLInfty p x} {y | MemMaddoxC q y} ↔
      (∀ N : ℕ, 2 ≤ N → ∀ n, Summable fun k ↦ ‖A n k‖ * (N : ℝ) ^ (1 / p k)) ∧
      ∃ α : ℕ → 𝕜, ∀ N : ℕ, 2 ≤ N →
        (∀ n, Summable fun k ↦ ‖A n k - α k‖ * (N : ℝ) ^ (1 / p k)) ∧
        Tendsto (fun n ↦ (∑' k, ‖A n k - α k‖ * (N : ℝ) ^ (1 / p k)) ^ q n) atTop (𝓝 0) :=
  memMatrixClass_maddoxLInfty_maddoxC_iff hp hq_pos hq_bdd A

/-- Characterization of matrix transformations from `ℓ_∞(p)` into `c₀(q)` for `p_k > 0` and
`0 < q_n ≤ Q < ∞`. -/
theorem grosseErdmann_lInfty_maddoxC0 {𝕜 : Type*} [RCLike 𝕜] {p q : ℕ → ℝ}
    (hp : ∀ k, 0 < p k) (hq_pos : ∀ n, 0 < q n) (hq_bdd : BddAbove (Set.range q))
    (A : ℕ → ℕ → 𝕜) :
    MemMatrixClass A {x | MemMaddoxLInfty p x} {y | MemMaddoxC0 q y} ↔
      ∀ N : ℕ, 2 ≤ N → (∀ n, Summable fun k ↦ ‖A n k‖ * (N : ℝ) ^ (1 / p k)) ∧
        Tendsto (fun n ↦ (∑' k, ‖A n k‖ * (N : ℝ) ^ (1 / p k)) ^ q n) atTop (𝓝 0) :=
  memMatrixClass_maddoxLInfty_maddoxC0_iff hp hq_pos hq_bdd A

/-- Characterization of matrix transformations from `c₀(p)` into `ℓ_∞(q)` for `p_k > 0` and
`0 < q_n ≤ Q < ∞`. -/
theorem grosseErdmann_c0_maddoxLInfty {𝕜 : Type*} [RCLike 𝕜] {p q : ℕ → ℝ}
    (hp : ∀ k, 0 < p k) (hq_pos : ∀ n, 0 < q n) (hq_bdd : BddAbove (Set.range q))
    (A : ℕ → ℕ → 𝕜) :
    MemMatrixClass A {x | MemMaddoxC0 p x} {y | MemMaddoxLInfty q y} ↔
      ∃ N : ℕ, 2 ≤ N ∧ (∀ n, Summable fun k ↦ ‖A n k‖ * (N : ℝ) ^ (-(1 / p k))) ∧
        BddAbove (Set.range fun n ↦ (∑' k, ‖A n k‖ * (N : ℝ) ^ (-(1 / p k))) ^ q n) :=
  memMatrixClass_maddoxC0_maddoxLInfty_iff hp hq_pos hq_bdd A

/-- Characterization of matrix transformations from `c₀(p)` into `c(q)` for `0 < p_k ≤ P < ∞` and
`0 < q_n ≤ Q < ∞`. -/
theorem grosseErdmann_c0_maddoxC {𝕜 : Type*} [RCLike 𝕜] {p q : ℕ → ℝ}
    (hp : ∀ k, 0 < p k) (hp_bdd : BddAbove (Set.range p))
    (hq_pos : ∀ n, 0 < q n) (hq_bdd : BddAbove (Set.range q)) (A : ℕ → ℕ → 𝕜) :
    MemMatrixClass A {x | MemMaddoxC0 p x} {y | MemMaddoxC q y} ↔
      (∃ α : ℕ → 𝕜,
        (∀ k, Tendsto (fun n ↦ ‖A n k - α k‖ ^ q n) atTop (𝓝 0)) ∧
        ∀ M : ℕ, 2 ≤ M → ∃ N : ℕ, 2 ≤ N ∧
          (∀ n, Summable fun k ↦ ‖A n k - α k‖ * (N : ℝ) ^ (-(1 / p k))) ∧
          BddAbove (Set.range fun n ↦
            (∑' k, ‖A n k - α k‖ * (N : ℝ) ^ (-(1 / p k))) * (M : ℝ) ^ (1 / q n))) ∧
      ∃ N : ℕ, 2 ≤ N ∧ (∀ n, Summable fun k ↦ ‖A n k‖ * (N : ℝ) ^ (-(1 / p k))) ∧
        BddAbove (Set.range fun n ↦ (∑' k, ‖A n k‖ * (N : ℝ) ^ (-(1 / p k))) ^ q n) :=
  memMatrixClass_maddoxC0_maddoxC_iff hp hp_bdd hq_pos hq_bdd A

/-- Characterization of matrix transformations from `c₀(p)` into `c₀(q)` for `0 < p_k ≤ P < ∞`
and `0 < q_n ≤ Q < ∞`. -/
theorem grosseErdmann_c0_maddoxC0 {𝕜 : Type*} [RCLike 𝕜] {p q : ℕ → ℝ}
    (hp : ∀ k, 0 < p k) (hp_bdd : BddAbove (Set.range p))
    (hq_pos : ∀ n, 0 < q n) (hq_bdd : BddAbove (Set.range q)) (A : ℕ → ℕ → 𝕜) :
    MemMatrixClass A {x | MemMaddoxC0 p x} {y | MemMaddoxC0 q y} ↔
      (∀ k, Tendsto (fun n ↦ ‖A n k‖ ^ q n) atTop (𝓝 0)) ∧
      ∀ M : ℕ, 2 ≤ M → ∃ N : ℕ, 2 ≤ N ∧
        (∀ n, Summable fun k ↦ ‖A n k‖ * (N : ℝ) ^ (-(1 / p k))) ∧
        BddAbove (Set.range fun n ↦
          (∑' k, ‖A n k‖ * (N : ℝ) ^ (-(1 / p k))) * (M : ℝ) ^ (1 / q n)) :=
  memMatrixClass_maddoxC0_maddoxC0_iff hp hp_bdd hq_pos hq_bdd A

/-- Characterization of matrix transformations from `c(p)` into `ℓ_∞(q)` for `p_k > 0` and
`0 < q_n ≤ Q < ∞`. -/
theorem grosseErdmann_c_maddoxLInfty {𝕜 : Type*} [RCLike 𝕜] {p q : ℕ → ℝ}
    (hp : ∀ k, 0 < p k) (hq_pos : ∀ n, 0 < q n) (hq_bdd : BddAbove (Set.range q))
    (A : ℕ → ℕ → 𝕜) :
    MemMatrixClass A {x | MemMaddoxC p x} {y | MemMaddoxLInfty q y} ↔
      MemMatrixClass A {x | MemMaddoxC0 p x} {y | MemMaddoxLInfty q y} ∧
      (∀ n, MemCSSeq (A n)) ∧
      BddAbove (Set.range fun n ↦ ‖seriesLim (A n)‖ ^ q n) :=
  memMatrixClass_maddoxC_maddoxLInfty_iff hp hq_pos hq_bdd A

/-- Characterization of matrix transformations from `c(p)` into `c(q)` for `p_k > 0` and
`0 < q_n ≤ Q < ∞`. -/
theorem grosseErdmann_c_maddoxC {𝕜 : Type*} [RCLike 𝕜] {p q : ℕ → ℝ}
    (hp : ∀ k, 0 < p k) (hq_pos : ∀ n, 0 < q n) (hq_bdd : BddAbove (Set.range q))
    (A : ℕ → ℕ → 𝕜) :
    MemMatrixClass A {x | MemMaddoxC p x} {y | MemMaddoxC q y} ↔
      MemMatrixClass A {x | MemMaddoxC0 p x} {y | MemMaddoxC q y} ∧
      (∀ n, MemCSSeq (A n)) ∧
      ∃ l : 𝕜, Tendsto (fun n ↦ ‖seriesLim (A n) - l‖ ^ q n) atTop (𝓝 0) :=
  memMatrixClass_maddoxC_maddoxC_iff hp hq_pos hq_bdd A

/-- Characterization of matrix transformations from `c(p)` into `c₀(q)` for `p_k > 0` and
`0 < q_n ≤ Q < ∞`. -/
theorem grosseErdmann_c_maddoxC0 {𝕜 : Type*} [RCLike 𝕜] {p q : ℕ → ℝ}
    (hp : ∀ k, 0 < p k) (hq_pos : ∀ n, 0 < q n) (hq_bdd : BddAbove (Set.range q))
    (A : ℕ → ℕ → 𝕜) :
    MemMatrixClass A {x | MemMaddoxC p x} {y | MemMaddoxC0 q y} ↔
      MemMatrixClass A {x | MemMaddoxC0 p x} {y | MemMaddoxC0 q y} ∧
      (∀ n, MemCSSeq (A n)) ∧
      Tendsto (fun n ↦ ‖seriesLim (A n)‖ ^ q n) atTop (𝓝 0) :=
  memMatrixClass_maddoxC_maddoxC0_iff hp hq_pos hq_bdd A

end GrosseErdmannLemmas

/-! ### Section 4: Theorem 5.1 — Complete dual characterizations -/

private lemma mem_maddoxC0_mul_rpow_bound {p : ℕ → ℝ} (hp : ∀ k, 0 < p k) {x : ℕ → ℝ}
    (hx : MemMaddoxC0 p x) {N : ℕ} (hN : 2 ≤ N) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ k, |x k| ≤ C * (N : ℝ) ^ (-(1 / p k)) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hev : ∀ᶠ k in atTop, |x k| ≤ (N : ℝ) ^ (-(1 / p k)) := by
    rw [memMaddoxC0_def] at hx
    refine (hx.eventually (Iic_mem_nhds (inv_pos.2 hNpos))).mono fun k hk ↦ ?_
    rw [Real.norm_eq_abs] at hk
    have hr := Real.rpow_le_rpow (Real.rpow_nonneg (abs_nonneg _) _) hk (one_div_pos.2 (hp k)).le
    rwa [← Real.rpow_mul (abs_nonneg _), mul_one_div_cancel (hp k).ne', Real.rpow_one,
      ← Real.rpow_neg_one, ← Real.rpow_mul hNpos.le, neg_one_mul] at hr
  obtain ⟨K₀, hK₀⟩ := Filter.eventually_atTop.1 hev
  let C₀ : ℝ :=
    (Finset.range (K₀ + 1)).sup' (by simp) fun j ↦ |x j| * (N : ℝ) ^ (1 / p j) + 1
  refine ⟨max 1 C₀, le_max_left 1 C₀, fun k ↦ ?_⟩
  by_cases hk : K₀ ≤ k
  · exact (hK₀ k hk).trans
      (le_mul_of_one_le_left (Real.rpow_nonneg hNpos.le _) (le_max_left 1 C₀))
  · push Not at hk
    have hs := Finset.le_sup' (fun j ↦ |x j| * (N : ℝ) ^ (1 / p j) + 1)
      (Finset.mem_range.2 (Nat.lt_succ_of_lt hk))
    have hle : |x k| * (N : ℝ) ^ (1 / p k) ≤ max 1 C₀ :=
      (by linarith : |x k| * (N : ℝ) ^ (1 / p k) ≤ C₀).trans (le_max_right 1 C₀)
    rwa [Real.rpow_neg hNpos.le, ← div_eq_mul_inv, le_div_iff₀ (Real.rpow_pos_of_pos hNpos _)]

private lemma tsum_abs_le_of_finset_sum_le {u : ℕ → ℝ} {C : ℝ}
    (hfin : ∀ K : Finset ℕ, |∑ k ∈ K, u k| ≤ C) :
    Summable (fun k ↦ |u k|) ∧ ∑' k, |u k| ≤ 2 * C := by
  have hfin_abs (K : Finset ℕ) : ∑ k ∈ K, |u k| ≤ 2 * C := by
    have h1 : ∑ k ∈ K with 0 ≤ u k, |u k| ≤ C := by
      calc ∑ k ∈ K with 0 ≤ u k, |u k| = ∑ k ∈ K with 0 ≤ u k, u k :=
            Finset.sum_congr rfl fun k hk ↦ abs_of_nonneg (Finset.mem_filter.1 hk).2
        _ ≤ |∑ k ∈ K with 0 ≤ u k, u k| := le_abs_self _
        _ ≤ C := hfin _
    have h2 : ∑ k ∈ K with ¬ 0 ≤ u k, |u k| ≤ C := by
      calc ∑ k ∈ K with ¬ 0 ≤ u k, |u k| = ∑ k ∈ K with ¬ 0 ≤ u k, (-u k) :=
            Finset.sum_congr rfl fun k hk ↦ abs_of_neg (not_le.1 (Finset.mem_filter.1 hk).2)
        _ = -(∑ k ∈ K with ¬ 0 ≤ u k, u k) := by rw [Finset.sum_neg_distrib]
        _ ≤ |∑ k ∈ K with ¬ 0 ≤ u k, u k| := neg_le_abs _
        _ ≤ C := hfin _
    linarith [Finset.sum_filter_add_sum_filter_not K (fun k ↦ 0 ≤ u k) (fun k ↦ |u k|)]
  have hsum : Summable fun k ↦ |u k| := summable_of_sum_le (fun _ ↦ abs_nonneg _) hfin_abs
  exact ⟨hsum, le_of_tendsto hsum.hasSum.tendsto_sum_nat
    (Eventually.of_forall fun m ↦ hfin_abs (Finset.range m))⟩

private lemma exists_finset_col_sum_bound_c0 {p : ℕ → ℝ} (hp : ∀ k, 0 < p k)
    (hp_bdd : BddAbove (Set.range p)) {A : ℕ → ℕ → ℝ}
    (hA : MemMatrixClass A {x | MemMaddoxC0 p x} {y | MemL1Seq y})
    {N : ℕ} (hN : 2 ≤ N) (hsum : ∀ n, Summable fun k ↦ |A n k| * (N : ℝ) ^ (-(1 / p k))) :
    ∃ B : ℕ, 2 ≤ B ∧
      (∀ K : Finset ℕ, Summable fun n ↦ |∑ k ∈ K, A n k * (B : ℝ) ^ (-(1 / p k))|) ∧
      BddAbove (Set.range fun K : Finset ℕ ↦
        ∑' n, |∑ k ∈ K, A n k * (B : ℝ) ^ (-(1 / p k))|) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  let cN : ℕ → ℝ := fun k ↦ (N : ℝ) ^ (-(1 / p k))
  let b : ℕ → ℕ → ℝ := fun n k ↦ A n k * cN k
  have hcN_pos (k : ℕ) : 0 < cN k := Real.rpow_pos_of_pos hNpos _
  have hb_abs (n k : ℕ) : |b n k| = |A n k| * (N : ℝ) ^ (-(1 / p k)) := by
    dsimp only [b, cN]; rw [abs_mul, abs_of_nonneg (hcN_pos k).le]
  have hb_sum (n : ℕ) : Summable fun k ↦ |b n k| := by simpa only [hb_abs] using hsum n
  let E := MaddoxC0 ℝ p hp hp_bdd
  let f : ℕ → E → ℝ := fun n x ↦ ∑' k, A n k * (x : ℕ → ℝ) k
  have hf_sum (n : ℕ) (x : E) : Summable fun k ↦ A n k * (x : ℕ → ℝ) k := by
    obtain ⟨C, _, hC⟩ := mem_maddoxC0_mul_rpow_bound hp x.toSeq.2 hN
    exact Summable.of_norm (Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun k ↦ by
      rw [Real.norm_eq_abs, abs_mul]
      exact (mul_le_mul_of_nonneg_left (hC k) (abs_nonneg _)).trans_eq (by ring))
      ((hsum n).mul_left C))
  have hf_cont (n : ℕ) : Continuous (f n) := by
    rw [Metric.continuous_iff]
    intro x ε hε
    let Mexp : ℝ := maddoxExpBound p
    let S_row : ℝ := (∑' k, |b n k|) + 1
    have hS_pos : 0 < S_row := by
      have hts : (0 : ℝ) ≤ ∑' k, |b n k| := tsum_nonneg fun _ ↦ abs_nonneg _
      linarith
    let δ₀ : ℝ := (min 1 (ε / S_row)) * (N : ℝ) ^ (-(1 / Mexp))
    refine ⟨δ₀, by positivity, fun y hy ↦ ?_⟩
    have hdist : maddoxParanorm p ((y : ℕ → ℝ) - (x : ℕ → ℝ)) < δ₀ := by
      rw [MaddoxC0.dist_def] at hy
      exact hy
    have hk_le (k : ℕ) : |(y : ℕ → ℝ) k - (x : ℕ → ℝ) k| ≤ (ε / S_row) * cN k := by
      have hdiff_mem : MemMaddoxLInfty p ((y : ℕ → ℝ) - (x : ℕ → ℝ)) :=
        ((y - x).toSeq.2.memMaddoxC).memMaddoxLInfty hp hp_bdd
      have hrpow_lt : |(y : ℕ → ℝ) k - (x : ℕ → ℝ) k| ^ (p k / Mexp) < δ₀ := by
        have hle := rpow_div_maddoxExpBound_le_maddoxParanorm hdiff_mem k
        rw [Real.norm_eq_abs, Pi.sub_apply] at hle
        exact hle.trans_lt hdist
      have hpk_le : p k / Mexp ≤ 1 := div_maddoxExpBound_le_one hp_bdd k
      have hpk_pos : 0 < p k / Mexp := div_maddoxExpBound_pos hp k
      have hu_rpow_lt :
          (|(y : ℕ → ℝ) k - (x : ℕ → ℝ) k| * (N : ℝ) ^ (1 / p k)) ^ (p k / Mexp) ≤
            min 1 (ε / S_row) := by
        rw [Real.mul_rpow (abs_nonneg _) (Real.rpow_nonneg hNpos.le _), ← Real.rpow_mul hNpos.le]
        have hdiv_eq : (1 / p k) * (p k / Mexp) = 1 / Mexp := by
          have hpne : p k ≠ 0 := (hp k).ne'
          field_simp [hpne]
        rw [hdiv_eq]
        calc |(y : ℕ → ℝ) k - (x : ℕ → ℝ) k| ^ (p k / Mexp) * (N : ℝ) ^ (1 / Mexp)
            ≤ δ₀ * (N : ℝ) ^ (1 / Mexp) :=
              mul_le_mul_of_nonneg_right hrpow_lt.le (Real.rpow_nonneg hNpos.le _)
          _ = min 1 (ε / S_row) * ((N : ℝ) ^ (-(1 / Mexp)) * (N : ℝ) ^ (1 / Mexp)) := by
              dsimp only [δ₀]; ring
          _ = min 1 (ε / S_row) := by
              rw [← Real.rpow_add hNpos, neg_add_cancel, Real.rpow_zero, mul_one]
      have hu_le1 : |(y : ℕ → ℝ) k - (x : ℕ → ℝ) k| * (N : ℝ) ^ (1 / p k) ≤ 1 := by
        have hr2 := Real.rpow_le_rpow (Real.rpow_nonneg (by positivity) _)
          (hu_rpow_lt.trans (min_le_left _ _)) (one_div_pos.2 hpk_pos).le
        rwa [← Real.rpow_mul (by positivity), mul_one_div_cancel hpk_pos.ne', Real.rpow_one,
          Real.one_rpow] at hr2
      have hu_le :
          |(y : ℕ → ℝ) k - (x : ℕ → ℝ) k| * (N : ℝ) ^ (1 / p k) ≤
            (|(y : ℕ → ℝ) k - (x : ℕ → ℝ) k| * (N : ℝ) ^ (1 / p k)) ^ (p k / Mexp) := by
        simpa only [Real.rpow_one] using
          Real.rpow_le_rpow_of_exponent_ge' (by positivity) hu_le1 hpk_pos.le hpk_le
      have hmul := mul_le_mul_of_nonneg_right
        (hu_le.trans (hu_rpow_lt.trans (min_le_right _ _))) (hcN_pos k).le
      dsimp only [cN] at hmul ⊢
      rwa [mul_assoc, ← Real.rpow_add hNpos, add_neg_cancel, Real.rpow_zero, mul_one] at hmul
    have hdiff_abs : Summable fun k ↦ |A n k * ((y : ℕ → ℝ) k - (x : ℕ → ℝ) k)| :=
      (((hf_sum n y).sub (hf_sum n x)).congr fun k ↦ by ring).abs
    have heq : f n y - f n x = ∑' k, A n k * ((y : ℕ → ℝ) k - (x : ℕ → ℝ) k) := by
      dsimp only [f]; rw [← (hf_sum n y).tsum_sub (hf_sum n x)]
      exact tsum_congr fun k ↦ by ring
    rw [Real.dist_eq, heq]
    calc |∑' k, A n k * ((y : ℕ → ℝ) k - (x : ℕ → ℝ) k)|
        ≤ ∑' k, |A n k * ((y : ℕ → ℝ) k - (x : ℕ → ℝ) k)| := by
          have hnorm := norm_tsum_le_tsum_norm
            (f := fun k ↦ A n k * ((y : ℕ → ℝ) k - (x : ℕ → ℝ) k))
            (by simpa only [Real.norm_eq_abs] using hdiff_abs)
          simpa only [Real.norm_eq_abs] using hnorm
      _ ≤ ∑' k, (ε / S_row) * |b n k| := by
          refine hdiff_abs.tsum_le_tsum (fun k ↦ ?_) ((hb_sum n).mul_left (ε / S_row))
          rw [abs_mul, hb_abs]
          exact (mul_le_mul_of_nonneg_left (hk_le k) (abs_nonneg _)).trans_eq
            (by dsimp only [cN]; ring)
      _ = (ε / S_row) * ∑' k, |b n k| := tsum_mul_left
      _ < (ε / S_row) * S_row :=
          mul_lt_mul_of_pos_left (by dsimp only [S_row]; linarith) (div_pos hε hS_pos)
      _ = ε := div_mul_cancel₀ _ hS_pos.ne'
  let F : ℕ → Set E := fun m ↦ {x | ∀ J : Finset ℕ, ∑ n ∈ J, |f n x| ≤ (m + 1 : ℝ)}
  have hF_closed (m : ℕ) : IsClosed (F m) := by
    have heq : F m = ⋂ J : Finset ℕ, {x : E | ∑ n ∈ J, |f n x| ≤ (m + 1 : ℝ)} := by
      ext x; simp [F]
    rw [heq]
    refine isClosed_iInter fun J ↦ isClosed_le ?_ continuous_const
    induction J using Finset.induction_on with
    | empty => simpa using continuous_const
    | insert a s ha ih => simp_rw [Finset.sum_insert ha]; exact (hf_cont a).abs.add ih
  have hF_cover : (⋃ m : ℕ, F m) = Set.univ := by
    ext x; simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
    have hAx := (memL1Seq_def _).1 ((memMatrixClass_iff.1 hA).2 (x : ℕ → ℝ) x.toSeq.2)
    have hfn_eq (n : ℕ) : f n x = matrixTransform A (x : ℕ → ℝ) n := by
      rw [matrixTransform_apply, seriesLim_eq_tsum_of_summable (hf_sum n x)]
    obtain ⟨m, hm⟩ := exists_nat_gt (∑' n, |matrixTransform A (x : ℕ → ℝ) n|)
    refine ⟨m, fun J ↦ ?_⟩
    simp_rw [hfn_eq]
    have hAx_abs : Summable fun n ↦ |matrixTransform A (x : ℕ → ℝ) n| := by
      simpa only [Real.norm_eq_abs] using hAx
    exact ((hAx_abs.sum_le_tsum J fun _ _ ↦ abs_nonneg _).trans hm.le).trans (by linarith)
  obtain ⟨m₀, x₀, hx₀_int⟩ := nonempty_interior_of_iUnion_of_closed hF_closed hF_cover
  rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff] at hx₀_int
  obtain ⟨r, hr_pos, hr_sub⟩ := hx₀_int
  let Mexp : ℝ := maddoxExpBound p
  have hMexp_pos : 0 < Mexp := maddoxExpBound_pos p
  obtain ⟨B₀, hB₀⟩ := exists_nat_gt ((1 / r) ^ Mexp)
  let B : ℕ := max 2 B₀
  have hB2 : 2 ≤ B := le_max_left 2 B₀
  have hBpos : (0 : ℝ) < (B : ℝ) := by exact_mod_cast (by omega : 0 < B)
  have hB_rpow_lt : (B : ℝ) ^ (-(1 / Mexp)) < r := by
    have hB_gt : r⁻¹ ^ Mexp < (B : ℝ) := by
      simpa only [one_div] using hB₀.trans_le (by exact_mod_cast le_max_right 2 B₀)
    have hrpow := Real.rpow_lt_rpow (by positivity) hB_gt (one_div_pos.2 hMexp_pos)
    rw [← Real.rpow_mul (by positivity), mul_one_div_cancel hMexp_pos.ne', Real.rpow_one] at hrpow
    rwa [Real.rpow_neg hBpos.le, inv_lt_comm₀ (Real.rpow_pos_of_pos hBpos _) hr_pos]
  have hx₀_mem : x₀ ∈ F m₀ := hr_sub (Metric.mem_ball_self hr_pos)
  let sK (K : Finset ℕ) : E :=
    ⟨fun k ↦ if k ∈ K then (B : ℝ) ^ (-(1 / p k)) else 0, by
      rw [memMaddoxC0_def]
      refine tendsto_atTop_of_eventually_const (i₀ := K.sup (fun i ↦ i) + 1) fun k hk ↦ ?_
      have hnot : k ∉ K := fun hmem ↦ by have := Finset.le_sup (f := fun i ↦ i) hmem; omega
      simp [hnot, (hp k).ne']⟩
  have hsK_dist (K : Finset ℕ) : dist (x₀ + sK K) x₀ < r := by
    rw [MaddoxC0.dist_def]
    have hsub : ((x₀ + sK K).toSeq.1 - x₀.toSeq.1) = (sK K : ℕ → ℝ) := by
      ext k; change (x₀ + sK K) k - x₀ k = sK K k; rw [MaddoxC0.add_apply]; ring
    rw [hsub]
    refine (maddoxParanorm_le fun k ↦ ?_).trans_lt hB_rpow_lt
    rw [Real.norm_eq_abs]
    change |if k ∈ K then (B : ℝ) ^ (-(1 / p k)) else 0| ^ (p k / Mexp) ≤ (B : ℝ) ^ (-(1 / Mexp))
    by_cases hk : k ∈ K
    · simp only [hk, ↓reduceIte, abs_of_nonneg (Real.rpow_nonneg hBpos.le _)]
      rw [← Real.rpow_mul hBpos.le]
      have hdiv : -(1 / p k) * (p k / Mexp) = -(1 / Mexp) := by
        have hpne : p k ≠ 0 := (hp k).ne'; field_simp [hpne]
      rw [hdiv]
    · simp only [hk, ↓reduceIte, abs_zero]
      rw [Real.zero_rpow (div_pos (hp k) hMexp_pos).ne']
      exact Real.rpow_nonneg hBpos.le _
  have hK_bound (K : Finset ℕ) :
      (Summable fun n ↦ |∑ k ∈ K, A n k * (B : ℝ) ^ (-(1 / p k))|) ∧
      ∑' n, |∑ k ∈ K, A n k * (B : ℝ) ^ (-(1 / p k))| ≤ 2 * (m₀ + 1 : ℝ) := by
    have hy_mem : x₀ + sK K ∈ F m₀ := hr_sub (hsK_dist K)
    have hfin_J (J : Finset ℕ) :
        ∑ n ∈ J, |∑ k ∈ K, A n k * (B : ℝ) ^ (-(1 / p k))| ≤ 2 * (m₀ + 1 : ℝ) := by
      have hterm (n : ℕ) :
          |∑ k ∈ K, A n k * (B : ℝ) ^ (-(1 / p k))| ≤ |f n (x₀ + sK K)| + |f n x₀| := by
        have hsK_eq : f n (sK K) = ∑ k ∈ K, A n k * (B : ℝ) ^ (-(1 / p k)) := by
          dsimp only [f]
          have hval (k : ℕ) :
              (sK K : ℕ → ℝ) k = if k ∈ K then (B : ℝ) ^ (-(1 / p k)) else 0 := rfl
          simp_rw [hval]
          rw [tsum_eq_sum (s := K) fun k hk ↦ by simp [hk]]
          exact Finset.sum_congr rfl fun k hk ↦ by simp [hk]
        have hadd : f n (x₀ + sK K) = f n x₀ + f n (sK K) := by
          dsimp only [f]; rw [← (hf_sum n x₀).tsum_add (hf_sum n (sK K))]
          exact tsum_congr fun k ↦ by rw [MaddoxC0.add_apply, mul_add]
        rw [← hsK_eq, show f n (sK K) = f n (x₀ + sK K) - f n x₀ by linarith]
        exact abs_sub _ _
      calc ∑ n ∈ J, |∑ k ∈ K, A n k * (B : ℝ) ^ (-(1 / p k))|
          ≤ ∑ n ∈ J, (|f n (x₀ + sK K)| + |f n x₀|) := Finset.sum_le_sum fun n _ ↦ hterm n
        _ = (∑ n ∈ J, |f n (x₀ + sK K)|) + ∑ n ∈ J, |f n x₀| := Finset.sum_add_distrib
        _ ≤ (m₀ + 1 : ℝ) + (m₀ + 1 : ℝ) := add_le_add (hy_mem J) (hx₀_mem J)
        _ = 2 * (m₀ + 1 : ℝ) := by ring
    have hsum_K : Summable fun n ↦ |∑ k ∈ K, A n k * (B : ℝ) ^ (-(1 / p k))| :=
      summable_of_sum_le (fun _ ↦ abs_nonneg _) hfin_J
    exact ⟨hsum_K, le_of_tendsto hsum_K.hasSum.tendsto_sum_nat
      (Eventually.of_forall fun m ↦ hfin_J (Finset.range m))⟩
  exact ⟨B, hB2, fun K ↦ (hK_bound K).1, 2 * (m₀ + 1 : ℝ),
    Set.forall_mem_range.2 fun K ↦ (hK_bound K).2⟩

private lemma memMatrixClass_maddoxC0_l1_iff_of_bddAbove {p : ℕ → ℝ} (hp : ∀ k, 0 < p k)
    (hp_bdd : BddAbove (Set.range p)) (A : ℕ → ℕ → ℝ) :
    MemMatrixClass A {x | MemMaddoxC0 p x} {y | MemL1Seq y} ↔
      ∃ N : ℕ, 2 ≤ N ∧
        (∀ K : Finset ℕ, Summable fun n ↦ |∑ k ∈ K, A n k * (N : ℝ) ^ (-(1 / p k))|) ∧
        BddAbove (Set.range fun K : Finset ℕ ↦
          ∑' n, |∑ k ∈ K, A n k * (N : ℝ) ^ (-(1 / p k))|) := by
  constructor
  · intro hA
    have hA' := memMatrixClass_iff.1 hA
    have hlinf : MemMatrixClass A {x | MemMaddoxC0 p x}
        {y | MemMaddoxLInfty (fun _ : ℕ ↦ (1 : ℝ)) y} := by
      refine memMatrixClass_iff.2 ⟨hA'.1, fun x hx ↦ ?_⟩
      have hs : Summable fun n ↦ |matrixTransform A x n| := by
        simpa only [Real.norm_eq_abs] using (memL1Seq_def _).1 (hA'.2 x hx)
      rw [Set.mem_ofPred_eq, memMaddoxLInfty_one_iff, memLInftySeq_def]
      exact ⟨∑' n, |matrixTransform A x n|, Set.forall_mem_range.2 fun n ↦ by
        rw [Real.norm_eq_abs]; exact hs.le_tsum n fun _ _ ↦ abs_nonneg _⟩
    obtain ⟨N, hN, hsum, _⟩ := (memMatrixClass_maddoxC0_maddoxLInfty_iff hp
      (fun _ ↦ zero_lt_one) ⟨1, Set.forall_mem_range.2 fun _ ↦ le_rfl⟩ A).1 hlinf
    exact exists_finset_col_sum_bound_c0 hp hp_bdd hA hN
      (fun n ↦ by simpa only [Real.norm_eq_abs] using hsum n)
  · rintro ⟨N, hN, hsum_K, C, hC⟩
    have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
    let cN : ℕ → ℝ := fun k ↦ (N : ℝ) ^ (-(1 / p k))
    have hrow_sum (n : ℕ) : Summable fun k ↦ |A n k| * (N : ℝ) ^ (-(1 / p k)) := by
      have hfin (K : Finset ℕ) : |∑ k ∈ K, A n k * cN k| ≤ C :=
        ((hsum_K K).le_tsum n fun _ _ ↦ abs_nonneg _).trans (hC ⟨K, rfl⟩)
      simpa only [cN, abs_mul, abs_of_nonneg (Real.rpow_nonneg hNpos.le _)] using
        (tsum_abs_le_of_finset_sum_le hfin).1
    refine memMatrixClass_iff.2 ⟨fun n ↦ ?_, fun x hx ↦ ?_⟩
    · rw [betaDual_maddoxC0 (𝕜 := ℝ) hp]
      exact mem_maddoxDualZero_iff.2 ⟨N, hN, by simpa only [Real.norm_eq_abs] using hrow_sum n⟩
    · obtain ⟨Cx, hCx_ge1, hCx_bound⟩ := mem_maddoxC0_mul_rpow_bound hp hx hN
      have hCx_pos : 0 < Cx := zero_lt_one.trans_le hCx_ge1
      let z : ℕ → ℝ := fun k ↦ Cx⁻¹ * (N : ℝ) ^ (1 / p k) * x k
      have hz_norm (k : ℕ) : ‖z k‖ ≤ 1 := by
        rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (inv_nonneg.2 hCx_pos.le),
          abs_of_nonneg (Real.rpow_nonneg hNpos.le _), mul_assoc, inv_mul_le_iff₀ hCx_pos,
          mul_one, mul_comm]
        have hk := hCx_bound k
        rwa [Real.rpow_neg hNpos.le, ← div_eq_mul_inv,
          le_div_iff₀ (Real.rpow_pos_of_pos hNpos _)] at hk
      let b : ℕ → ℕ → ℝ := fun n k ↦ A n k * cN k
      have hb_sum (n : ℕ) : Summable fun k ↦ ‖b n k‖ := by
        simpa only [b, cN, Real.norm_eq_abs, abs_mul,
          abs_of_nonneg (Real.rpow_nonneg hNpos.le _)] using hrow_sum n
      have hcube := tsum_rpow_sum_mul_le_cube (q := fun _ ↦ (1 : ℝ)) (Q := 1)
        (fun _ ↦ le_rfl) (fun _ ↦ le_rfl) hb_sum
        (fun K ↦ by simpa only [Real.norm_eq_abs, Real.rpow_one] using hsum_K K)
        (fun K ↦ by simpa only [Real.norm_eq_abs, Real.rpow_one] using hC ⟨K, rfl⟩) hz_norm
      rw [Set.mem_ofPred_eq, memL1Seq_def]
      have hAx_s (n : ℕ) : Summable fun k ↦ A n k * x k :=
        Summable.of_norm (Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun k ↦ by
          rw [Real.norm_eq_abs, abs_mul]
          exact (mul_le_mul_of_nonneg_left (hCx_bound k) (abs_nonneg _)).trans_eq (by ring))
          ((hrow_sum n).mul_left Cx))
      have hAx_eq (n : ℕ) : matrixTransform A x n = Cx * ∑' k, b n k * z k := by
        rw [matrixTransform_apply, seriesLim_eq_tsum_of_summable (hAx_s n), ← tsum_mul_left]
        refine tsum_congr fun k ↦ ?_
        dsimp only [b, z, cN]
        have hmul : (N : ℝ) ^ (-(1 / p k)) * (N : ℝ) ^ (1 / p k) = 1 := by
          rw [← Real.rpow_add hNpos, neg_add_cancel, Real.rpow_zero]
        calc A n k * x k = (Cx * Cx⁻¹) * ((N : ℝ) ^ (-(1 / p k)) * (N : ℝ) ^ (1 / p k)) *
              (A n k * x k) := by rw [mul_inv_cancel₀ hCx_pos.ne', hmul]; ring
          _ = Cx * (A n k * (N : ℝ) ^ (-(1 / p k)) * (Cx⁻¹ * (N : ℝ) ^ (1 / p k) * x k)) := by
              ring
      have hcube_abs : Summable fun n ↦ |∑' k, b n k * z k| := by
        simpa only [Real.norm_eq_abs, Real.rpow_one] using hcube.1
      refine (hcube_abs.mul_left Cx).of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun n ↦ ?_
      rw [Real.norm_eq_abs, hAx_eq n, abs_mul, abs_of_nonneg hCx_pos.le]

section DualTheorems

variable (τ : ℝ) {q Q : ℕ → ℝ} (hq : ∀ k, q k ≠ 0) (hQ : ∀ k, Q k ≠ 0)
include hq hQ

/-- **Theorem 5.1 (part 1)**: `([ℓ_∞, Δ^(τ), p]_{er})^α = D_1^{(τ)}(p)` for all `p_k > 0`. -/
theorem alphaDual_eulerRieszLInftySet {p : ℕ → ℝ} (hp : ∀ k, 0 < p k) :
    alphaDual (eulerRieszLInftySet τ q Q p) = eulerRieszLInftyAlphaDualSet τ q Q p := by
  ext a
  rw [eulerRieszLInftySet_def,
    mem_alphaDual_matrixDomain_iff (isTriangleMatrix_eulerRieszFracMatrix τ hq hQ),
    triMatrixInv_eulerRieszFracMatrix τ hq hQ,
    memMatrixClass_maddoxLInfty_l1_iff hp]
  simp only [Real.norm_eq_abs, RCLike.ofReal_real_eq_id, id_eq,
    eulerRieszLInftyAlphaDualSet, eulerRieszAlphaMatrix_def, Set.mem_ofPred_eq]

/-- **Theorem 5.1 (part 2)**: `([ℓ_∞, Δ^(τ), p]_{er})^β = D_2^{(τ)}(p)` for all `p_k > 0`. -/
theorem betaDual_eulerRieszLInftySet {p : ℕ → ℝ} (hp : ∀ k, 0 < p k) :
    betaDual (eulerRieszLInftySet τ q Q p) = eulerRieszLInftyBetaDualSet τ q Q p := by
  ext a
  rw [eulerRieszLInftySet_def,
    mem_betaDual_matrixDomain_iff (isTriangleMatrix_eulerRieszFracMatrix τ hq hQ),
    triMatrixInv_eulerRieszFracMatrix τ hq hQ,
    memMatrixClass_maddoxLInfty_c_iff hp]
  simp only [Real.norm_eq_abs, eulerRieszLInftyBetaDualSet, eulerRieszBetaMatrix_def,
    Set.mem_ofPred_eq]

/-- **Theorem 5.1 (part 3)**: `([ℓ_∞, Δ^(τ), p]_{er})^γ = D_3^{(τ)}(p)` for all `p_k > 0`. -/
theorem gammaDual_eulerRieszLInftySet {p : ℕ → ℝ} (hp : ∀ k, 0 < p k) :
    gammaDual (eulerRieszLInftySet τ q Q p) = eulerRieszLInftyGammaDualSet τ q Q p := by
  ext a
  rw [eulerRieszLInftySet_def,
    mem_gammaDual_matrixDomain_iff (isTriangleMatrix_eulerRieszFracMatrix τ hq hQ),
    triMatrixInv_eulerRieszFracMatrix τ hq hQ,
    memMatrixClass_maddoxLInfty_lInfty_iff hp]
  simp only [Real.norm_eq_abs, eulerRieszLInftyGammaDualSet, eulerRieszBetaMatrix_def,
    Set.mem_ofPred_eq]

/-- **Theorem 5.1 (part 4)**: `([c₀, Δ^(τ), p]_{er})^α = D_4^{(τ)}(p)` for `0 < p_k ≤ H < ∞`. -/
theorem alphaDual_eulerRieszC0Set {p : ℕ → ℝ} (hp : ∀ k, 0 < p k)
    (hp_bdd : BddAbove (Set.range p)) :
    alphaDual (eulerRieszC0Set τ q Q p) = eulerRieszC0AlphaDualSet τ q Q p := by
  ext a
  rw [eulerRieszC0Set_def,
    mem_alphaDual_matrixDomain_iff (isTriangleMatrix_eulerRieszFracMatrix τ hq hQ),
    triMatrixInv_eulerRieszFracMatrix τ hq hQ,
    memMatrixClass_maddoxC0_l1_iff_of_bddAbove hp hp_bdd]
  simp only [eulerRieszC0AlphaDualSet, eulerRieszAlphaMatrix_def, Set.mem_ofPred_eq]

/-- **Theorem 5.1 (part 5)**: `([c₀, Δ^(τ), p]_{er})^β = D_5^{(τ)}(p)` for `0 < p_k ≤ H < ∞`. -/
theorem betaDual_eulerRieszC0Set {p : ℕ → ℝ} (hp : ∀ k, 0 < p k)
    (hp_bdd : BddAbove (Set.range p)) :
    betaDual (eulerRieszC0Set τ q Q p) = eulerRieszC0BetaDualSet τ q Q p := by
  ext a
  rw [eulerRieszC0Set_def,
    mem_betaDual_matrixDomain_iff (isTriangleMatrix_eulerRieszFracMatrix τ hq hQ),
    triMatrixInv_eulerRieszFracMatrix τ hq hQ,
    memMatrixClass_maddoxC0_c_iff hp hp_bdd]
  simp only [Real.norm_eq_abs, eulerRieszC0BetaDualSet, eulerRieszBetaMatrix_def,
    Set.mem_ofPred_eq]

/-- **Theorem 5.1 (part 6)**: `([c₀, Δ^(τ), p]_{er})^γ = D_6^{(τ)}(p)` for all `p_k > 0`. -/
theorem gammaDual_eulerRieszC0Set {p : ℕ → ℝ} (hp : ∀ k, 0 < p k) :
    gammaDual (eulerRieszC0Set τ q Q p) = eulerRieszC0GammaDualSet τ q Q p := by
  ext a
  rw [eulerRieszC0Set_def,
    mem_gammaDual_matrixDomain_iff (isTriangleMatrix_eulerRieszFracMatrix τ hq hQ),
    triMatrixInv_eulerRieszFracMatrix τ hq hQ,
    memMatrixClass_maddoxC0_lInfty_iff hp]
  simp only [Real.norm_eq_abs, eulerRieszC0GammaDualSet, eulerRieszBetaMatrix_def,
    Set.mem_ofPred_eq]

/-- **Theorem 5.1 (part 7)**: `([c, Δ^(τ), p]_{er})^α = D_7^{(τ)}(p)` for `0 < p_k ≤ H < ∞`. -/
theorem alphaDual_eulerRieszCSet {p : ℕ → ℝ} (hp : ∀ k, 0 < p k)
    (hp_bdd : BddAbove (Set.range p)) :
    alphaDual (eulerRieszCSet τ q Q p) = eulerRieszCAlphaDualSet τ q Q p := by
  ext a
  rw [eulerRieszCSet_def,
    mem_alphaDual_matrixDomain_iff (isTriangleMatrix_eulerRieszFracMatrix τ hq hQ),
    triMatrixInv_eulerRieszFracMatrix τ hq hQ,
    memMatrixClass_maddoxC_l1_iff hp]
  have h0 : MemMatrixClass (domainAlphaMatrix (eulerRieszFracInvMatrix τ q Q) a)
      {x | MemMaddoxC0 p x} {y | MemL1Seq y} ↔ a ∈ eulerRieszC0AlphaDualSet τ q Q p := by
    rw [← triMatrixInv_eulerRieszFracMatrix τ hq hQ,
      ← mem_alphaDual_matrixDomain_iff (isTriangleMatrix_eulerRieszFracMatrix τ hq hQ),
      ← eulerRieszC0Set_def, alphaDual_eulerRieszC0Set τ hq hQ hp hp_bdd]
  rw [h0]
  rfl

/-- **Theorem 5.1 (part 8)**: `([c, Δ^(τ), p]_{er})^β = D_8^{(τ)}(p)` for `0 < p_k ≤ H < ∞`. -/
theorem betaDual_eulerRieszCSet {p : ℕ → ℝ} (hp : ∀ k, 0 < p k)
    (hp_bdd : BddAbove (Set.range p)) :
    betaDual (eulerRieszCSet τ q Q p) = eulerRieszCBetaDualSet τ q Q p := by
  ext a
  rw [eulerRieszCSet_def,
    mem_betaDual_matrixDomain_iff (isTriangleMatrix_eulerRieszFracMatrix τ hq hQ),
    triMatrixInv_eulerRieszFracMatrix τ hq hQ,
    memMatrixClass_maddoxC_c_iff hp]
  have h0 : MemMatrixClass (domainBetaMatrix (eulerRieszFracInvMatrix τ q Q) a)
      {x | MemMaddoxC0 p x} {y | MemConvergentSeq y} ↔ a ∈ eulerRieszC0BetaDualSet τ q Q p := by
    rw [← triMatrixInv_eulerRieszFracMatrix τ hq hQ,
      ← mem_betaDual_matrixDomain_iff (isTriangleMatrix_eulerRieszFracMatrix τ hq hQ),
      ← eulerRieszC0Set_def, betaDual_eulerRieszC0Set τ hq hQ hp hp_bdd]
  rw [h0]
  rfl

/-- **Theorem 5.1 (part 9)**: `([c, Δ^(τ), p]_{er})^γ = D_9^{(τ)}(p)` for all `p_k > 0`. -/
theorem gammaDual_eulerRieszCSet {p : ℕ → ℝ} (hp : ∀ k, 0 < p k) :
    gammaDual (eulerRieszCSet τ q Q p) = eulerRieszCGammaDualSet τ q Q p := by
  ext a
  rw [eulerRieszCSet_def,
    mem_gammaDual_matrixDomain_iff (isTriangleMatrix_eulerRieszFracMatrix τ hq hQ),
    triMatrixInv_eulerRieszFracMatrix τ hq hQ,
    memMatrixClass_maddoxC_lInfty_iff hp]
  have h0 : MemMatrixClass (domainBetaMatrix (eulerRieszFracInvMatrix τ q Q) a)
      {x | MemMaddoxC0 p x} {y | MemLInftySeq y} ↔ a ∈ eulerRieszC0GammaDualSet τ q Q p := by
    rw [← triMatrixInv_eulerRieszFracMatrix τ hq hQ,
      ← mem_gammaDual_matrixDomain_iff (isTriangleMatrix_eulerRieszFracMatrix τ hq hQ),
      ← eulerRieszC0Set_def, gammaDual_eulerRieszC0Set τ hq hQ hp]
  rw [h0]
  rfl

end DualTheorems

/-! ### Section 4: Counterexamples for single-indexed `D_2` and `D_3` in Theorem 5.1 -/

section DualCounterexamples

/-- **Counterexample for `D_2^{(0)}(1)` (`main.tex` line 336)**:
At `τ = 0`, `q _ = 1`, `Q_n = n + 1`, `p _ = 1`, consider `a_0 = 1`, `a_1 = -1 / 4`, and
`a_m = 0` for `m ≥ 2`. Then `x_0 = y_0` and `x_1 = 4 y_1 - y_0`, so
`a_0 x_0 + a_1 x_1 = (5 / 4) y_0 - y_1` and `∑_{m=0}^n a_m x_m = (5 / 4) y_0 - y_1` for all
`n ≥ 1`. Hence `a ∈ ([ℓ_∞, Δ^(0), 1]_{er})^β` (and `^γ`), whereas the single-indexed `D_2`
condition printed in `main.tex` line 336 omits the convergence in `n` of `V^{(a)}_{n, k}` and
replaces `V^{(a)}_{n, k}` by a single `n`-independent sequence (dropping the `1 / 4` coupling from
`a_1 S_{1, 0}`). -/
theorem not_misprinted_D2_singleIndex_eq_betaDual :
    let q : ℕ → ℝ := fun _ ↦ 1
    let Q : ℕ → ℝ := rieszPartialSum q
    let p : ℕ → ℝ := fun _ ↦ 1
    let a : ℕ → ℝ := fun m ↦ if m = 0 then 1 else if m = 1 then -(1 / 4) else 0
    a ∈ betaDual (eulerRieszLInftySet 0 q Q p) ∧
      (∀ n : ℕ, 1 ≤ n → eulerRieszBetaMatrix 0 q Q a n 0 = 5 / 4) ∧
      eulerRieszBetaMatrix 0 q Q a 0 0 = 1 := by
  intro q Q p a
  have hS00 : eulerRieszFracInvMatrix 0 q Q 0 0 = 1 := by
    dsimp only [q, Q]
    rw [eulerRieszFracInvMatrix_diag, rieszPartialSum_constOne]
    norm_num
  have hS10 : eulerRieszFracInvMatrix 0 q Q 1 0 = -1 := by
    dsimp only [q, Q]
    rw [eulerRieszFracInvMatrix_apply_of_le 0 _ _ (by decide)]
    rw [show Finset.Icc 0 1 = {0, 1} by decide]
    rw [Finset.sum_pair (by decide), rieszPartialSum_constOne]
    have hc1 : Ring.choose (-(0 : ℝ)) 1 = 0 := by
      rw [neg_zero, Ring.choose_one_right]
    rw [hc1, Ring.choose_zero_right]
    norm_num
  have hS11 : eulerRieszFracInvMatrix 0 q Q 1 1 = 4 := by
    dsimp only [q, Q]
    rw [eulerRieszFracInvMatrix_diag, rieszPartialSum_constOne]
    norm_num
  have hV00 : eulerRieszBetaMatrix 0 q Q a 0 0 = 1 := by
    rw [eulerRieszBetaMatrix_def, domainBetaMatrix_apply_of_le _ _ le_rfl]
    simp [a, Q, q]
  have hVn0 : ∀ n : ℕ, 1 ≤ n → eulerRieszBetaMatrix 0 q Q a n 0 = 5 / 4 := by
    intro n hn
    rw [eulerRieszBetaMatrix_def, domainBetaMatrix_apply_of_le _ _ (Nat.zero_le n)]
    have hsplit : Finset.Icc 0 n = insert 0 (insert 1 (Finset.Icc 2 n)) := by
      ext m; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have h0_not : (0 : ℕ) ∉ insert 1 (Finset.Icc 2 n) := by simp
    have h1_not : (1 : ℕ) ∉ Finset.Icc 2 n := by simp
    rw [hsplit, Finset.sum_insert h0_not, Finset.sum_insert h1_not]
    have hrest : ∑ m ∈ Finset.Icc 2 n, a m * eulerRieszFracInvMatrix 0 q Q m 0 = 0 := by
      refine Finset.sum_eq_zero fun m hm ↦ ?_
      have hm2 : 2 ≤ m := (Finset.mem_Icc.1 hm).1
      simp [a, show m ≠ 0 by omega, show m ≠ 1 by omega]
    rw [hrest, add_zero]
    simp only [a, ↓reduceIte, one_ne_zero, hS00, hS10]
    norm_num
  have hVn1 : ∀ n : ℕ, 1 ≤ n → eulerRieszBetaMatrix 0 q Q a n 1 = -1 := by
    intro n hn
    rw [eulerRieszBetaMatrix_def, domainBetaMatrix_apply_of_le _ _ hn]
    have hsplit : Finset.Icc 1 n = insert 1 (Finset.Icc 2 n) := by
      ext m; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have h1_not : (1 : ℕ) ∉ Finset.Icc 2 n := by simp
    rw [hsplit, Finset.sum_insert h1_not]
    have hrest : ∑ m ∈ Finset.Icc 2 n, a m * eulerRieszFracInvMatrix 0 q Q m 1 = 0 := by
      refine Finset.sum_eq_zero fun m hm ↦ ?_
      have hm2 : 2 ≤ m := (Finset.mem_Icc.1 hm).1
      simp [a, show m ≠ 0 by omega, show m ≠ 1 by omega]
    rw [hrest, add_zero]
    simp only [a, one_ne_zero, ↓reduceIte, hS11]
    norm_num
  have hVnk : ∀ n k : ℕ, 2 ≤ k → eulerRieszBetaMatrix 0 q Q a n k = 0 := by
    intro n k hk
    by_cases hkn : k ≤ n
    · rw [eulerRieszBetaMatrix_def, domainBetaMatrix_apply_of_le _ _ hkn]
      refine Finset.sum_eq_zero fun m hm ↦ ?_
      have hm2 : 2 ≤ m := hk.trans (Finset.mem_Icc.1 hm).1
      simp [a, show m ≠ 0 by omega, show m ≠ 1 by omega]
    · exact eulerRieszBetaMatrix_apply_of_gt 0 q Q a (not_le.1 hkn)
  refine ⟨?_, hVn0, hV00⟩
  rw [betaDual_eulerRieszLInftySet 0 (fun _ ↦ one_ne_zero)
      (rieszPartialSum_ne_zero fun _ ↦ zero_lt_one) (fun _ ↦ zero_lt_one),
    eulerRieszLInftyBetaDualSet, Set.mem_ofPred_eq]
  refine ⟨fun M _ n ↦ ?_, fun k ↦ if k = 0 then 5 / 4 else if k = 1 then -1 else 0,
    fun M _ ↦ ⟨fun n ↦ ?_, ?_⟩⟩
  · refine summable_of_ne_finset_zero (s := Finset.range (n + 1)) fun k hk ↦ ?_
    rw [Finset.mem_range, not_lt] at hk
    rw [eulerRieszBetaMatrix_apply_of_gt 0 q Q a (Nat.lt_of_succ_le hk), abs_zero, zero_mul]
  · refine summable_of_ne_finset_zero (s := {0, 1}) fun k hk ↦ ?_
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
    have hk2 : 2 ≤ k := by omega
    rw [hVnk n k hk2]
    simp [hk.1, hk.2]
  · refine tendsto_atTop_of_eventually_const (i₀ := 1) fun n hn ↦ ?_
    rw [tsum_eq_sum (s := {0, 1}) fun k hk ↦ ?_]
    · rw [Finset.sum_pair (by decide)]
      dsimp only [q, Q] at hVn0 hVn1 ⊢
      simp only [↓reduceIte, one_ne_zero, hVn0 n hn, hVn1 n hn]
      norm_num
    · simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
      have hk2 : 2 ≤ k := by omega
      rw [hVnk n k hk2]
      simp [hk.1, hk.2]

private lemma summable_inv_nat_succ_sq :
    Summable fun k : ℕ ↦ (1 : ℝ) / ((k : ℝ) + 1) ^ 2 := by
  refine summable_of_sum_le (c := 2) (fun _ ↦ by positivity) fun s ↦ ?_
  let n : ℕ := s.sup id + 1
  have hs_sub : s ⊆ Finset.range n := fun k hk ↦
    Finset.mem_range.2 (Nat.lt_succ_of_le (Finset.le_sup (f := id) hk))
  have hle : ∀ k : ℕ,
      (1 : ℝ) / ((k : ℝ) + 1) ^ 2 ≤ 2 * (1 / ((k : ℝ) + 1) - 1 / ((k : ℝ) + 2)) := by
    intro k
    have hk1 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    have hk2 : (0 : ℝ) < (k : ℝ) + 2 := by positivity
    have hsub :
        (1 : ℝ) / ((k : ℝ) + 1) - 1 / ((k : ℝ) + 2) =
          1 / (((k : ℝ) + 1) * ((k : ℝ) + 2)) := by
      field_simp
      ring
    rw [hsub, mul_one_div, div_le_div_iff₀ (sq_pos_of_pos hk1) (mul_pos hk1 hk2)]
    nlinarith
  have htele : ∑ k ∈ Finset.range n, (1 / ((k : ℝ) + 1) - 1 / ((k : ℝ) + 2)) =
      1 - 1 / ((n : ℝ) + 1) := by
    have hsub := Finset.sum_range_sub' (fun k : ℕ ↦ (1 : ℝ) / ((k : ℝ) + 1)) n
    have hcongr : ∑ k ∈ Finset.range n, (1 / ((k : ℝ) + 1) - 1 / ((k : ℝ) + 2)) =
        ∑ k ∈ Finset.range n,
          ((1 : ℝ) / ((k : ℝ) + 1) - 1 / (((k + 1 : ℕ) : ℝ) + 1)) := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      push_cast
      ring_nf
    rw [hcongr, hsub]
    simp
  calc ∑ k ∈ s, (1 : ℝ) / ((k : ℝ) + 1) ^ 2
      ≤ ∑ k ∈ Finset.range n, (1 : ℝ) / ((k : ℝ) + 1) ^ 2 :=
        Finset.sum_le_sum_of_subset_of_nonneg hs_sub fun _ _ _ ↦ by positivity
    _ ≤ ∑ k ∈ Finset.range n, 2 * (1 / ((k : ℝ) + 1) - 1 / ((k : ℝ) + 2)) :=
        Finset.sum_le_sum fun k _ ↦ hle k
    _ = 2 * ∑ k ∈ Finset.range n, (1 / ((k : ℝ) + 1) - 1 / ((k : ℝ) + 2)) :=
        (Finset.mul_sum _ _ _).symm
    _ = 2 * (1 - 1 / ((n : ℝ) + 1)) := by rw [htele]
    _ ≤ 2 := by linarith [show (0 : ℝ) ≤ 1 / ((n : ℝ) + 1) by positivity]

private lemma neg_prod_eq (m : ℕ) :
    let q : ℕ → ℝ := fun _ ↦ 1
    let Q : ℕ → ℝ := rieszPartialSum q
    let a : ℕ → ℝ := fun k ↦ (-1 : ℝ) ^ k / (((k : ℝ) + 1) ^ 3 * 2 ^ k)
    let x : ℕ → ℝ := matrixTransform (eulerRieszFracInvMatrix 0 q Q) (fun n : ℕ ↦ (-1 : ℝ) ^ n)
    a m * x m =
      (∑ k ∈ Finset.range (m + 1), (m.choose k : ℝ) * ((k : ℝ) + 1) * 2 ^ k) /
        (((m : ℝ) + 1) ^ 3 * 2 ^ m) := by
  intro q Q a x
  have hx_sum :
      x m = (-1 : ℝ) ^ m *
        ∑ k ∈ Finset.range (m + 1), (m.choose k : ℝ) * ((k : ℝ) + 1) * 2 ^ k := by
    dsimp only [x]
    rw [(isLowerTriangularMatrix_eulerRieszFracInvMatrix 0 q Q).matrixTransform_apply,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hkm : k ≤ m := Nat.le_of_lt_succ (Finset.mem_range.1 hk)
    rw [eulerRieszFracInvMatrix_zero q Q, eulerRieszInvMatrix_apply_of_le q Q hkm]
    dsimp only [q, Q]
    rw [rieszPartialSum_constOne k, div_one]
    have hsign : (-1 : ℝ) ^ (m - k) * (-1 : ℝ) ^ k = (-1 : ℝ) ^ m := by
      rw [← pow_add, Nat.sub_add_cancel hkm]
    calc (-1 : ℝ) ^ (m - k) * (m.choose k : ℝ) * (((k : ℝ) + 1) * 2 ^ k) * (-1 : ℝ) ^ k
        = ((-1 : ℝ) ^ (m - k) * (-1 : ℝ) ^ k) * ((m.choose k : ℝ) * ((k : ℝ) + 1) * 2 ^ k) := by
          ring
      _ = (-1 : ℝ) ^ m * ((m.choose k : ℝ) * ((k : ℝ) + 1) * 2 ^ k) := by rw [hsign]
  rw [hx_sum]
  dsimp only [a]
  have hsq : (-1 : ℝ) ^ m * (-1 : ℝ) ^ m = 1 := by
    rw [← mul_pow]
    norm_num
  calc ((-1 : ℝ) ^ m / (((m : ℝ) + 1) ^ 3 * 2 ^ m)) *
        ((-1 : ℝ) ^ m * ∑ k ∈ Finset.range (m + 1), (m.choose k : ℝ) * ((k : ℝ) + 1) * 2 ^ k)
      = ((-1 : ℝ) ^ m * (-1 : ℝ) ^ m) *
          (∑ k ∈ Finset.range (m + 1), (m.choose k : ℝ) * ((k : ℝ) + 1) * 2 ^ k) /
          (((m : ℝ) + 1) ^ 3 * 2 ^ m) := by ring
    _ = (∑ k ∈ Finset.range (m + 1), (m.choose k : ℝ) * ((k : ℝ) + 1) * 2 ^ k) /
          (((m : ℝ) + 1) ^ 3 * 2 ^ m) := by rw [hsq, one_mul]

private lemma neg_prod_nonneg (m : ℕ) :
    let q : ℕ → ℝ := fun _ ↦ 1
    let Q : ℕ → ℝ := rieszPartialSum q
    let a : ℕ → ℝ := fun k ↦ (-1 : ℝ) ^ k / (((k : ℝ) + 1) ^ 3 * 2 ^ k)
    let x : ℕ → ℝ := matrixTransform (eulerRieszFracInvMatrix 0 q Q) (fun n : ℕ ↦ (-1 : ℝ) ^ n)
    0 ≤ a m * x m := by
  intro q Q a x
  rw [neg_prod_eq m]
  exact div_nonneg (Finset.sum_nonneg fun k _ ↦ by positivity) (by positivity)

private lemma neg_prod_large {K : ℕ} (hK : 1 ≤ K) :
    let q : ℕ → ℝ := fun _ ↦ 1
    let Q : ℕ → ℝ := rieszPartialSum q
    let a : ℕ → ℝ := fun k ↦ (-1 : ℝ) ^ k / (((k : ℝ) + 1) ^ 3 * 2 ^ k)
    let x : ℕ → ℝ := matrixTransform (eulerRieszFracInvMatrix 0 q Q) (fun n : ℕ ↦ (-1 : ℝ) ^ n)
    (K : ℝ) ≤ a (512 * K) * x (512 * K) := by
  intro q Q a x
  set m : ℕ := 512 * K
  rw [neg_prod_eq m]
  have h3m : (3 : ℝ) ^ m ≤
      ∑ k ∈ Finset.range (m + 1), (m.choose k : ℝ) * ((k : ℝ) + 1) * 2 ^ k := by
    calc (3 : ℝ) ^ m = (2 + 1 : ℝ) ^ m := by norm_num
      _ = ∑ k ∈ Finset.range (m + 1), (2 : ℝ) ^ k * (1 : ℝ) ^ (m - k) * (m.choose k : ℝ) :=
          add_pow (2 : ℝ) (1 : ℝ) m
      _ ≤ ∑ k ∈ Finset.range (m + 1), (m.choose k : ℝ) * ((k : ℝ) + 1) * 2 ^ k := by
          refine Finset.sum_le_sum fun k _ ↦ ?_
          rw [one_pow, mul_one]
          have hk1 : (1 : ℝ) ≤ (k : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) k]
          nlinarith [show (0 : ℝ) ≤ (m.choose k : ℝ) * (2 : ℝ) ^ k by positivity]
  have hm4 : 4 ∈ Finset.range (m + 1) := Finset.mem_range.2 (by omega)
  have hbin : (m.choose 4 : ℝ) * (1 / 16 : ℝ) ≤ (3 / 2 : ℝ) ^ m := by
    have hpow : (3 / 2 : ℝ) ^ m = (1 / 2 + 1 : ℝ) ^ m := by norm_num
    rw [hpow, add_pow (1 / 2 : ℝ) (1 : ℝ) m]
    have hterm :
        (m.choose 4 : ℝ) * (1 / 16 : ℝ) =
          (1 / 2 : ℝ) ^ 4 * (1 : ℝ) ^ (m - 4) * (m.choose 4 : ℝ) := by
      norm_num
      ring
    rw [hterm]
    exact Finset.single_le_sum
      (f := fun j ↦ (1 / 2 : ℝ) ^ j * (1 : ℝ) ^ (m - j) * (m.choose j : ℝ))
      (fun j _ ↦ by positivity) hm4
  have hdesc_nat : (500 * K) ^ 4 ≤ 24 * m.choose 4 := by
    have h4 : 4 ! = 24 := by decide
    have h24 : 24 * m.choose 4 = m.descFactorial 4 := by
      rw [← h4, ← Nat.descFactorial_eq_factorial_mul_choose]
    have hprod : m.descFactorial 4 = m * (m - 1) * (m - 2) * (m - 3) := by
      simp [Nat.descFactorial_succ, Nat.descFactorial_zero]
      ring
    rw [h24, hprod]
    have h0 : 500 * K ≤ m := by omega
    have h1 : 500 * K ≤ m - 1 := by omega
    have h2 : 500 * K ≤ m - 2 := by omega
    have h3 : 500 * K ≤ m - 3 := by omega
    calc (500 * K) ^ 4
        = (500 * K) * (500 * K) * (500 * K) * (500 * K) := by ring
      _ ≤ m * (m - 1) * (m - 2) * (m - 3) :=
          Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul h0 h1) h2) h3
  have hdesc : (500 : ℝ) ^ 4 * (K : ℝ) ^ 4 ≤ 24 * (m.choose 4 : ℝ) := by
    have h : ((500 * K) ^ 4 : ℝ) ≤ (24 * m.choose 4 : ℝ) := by exact_mod_cast hdesc_nat
    calc (500 : ℝ) ^ 4 * (K : ℝ) ^ 4 = (500 * (K : ℝ)) ^ 4 := by ring
      _ ≤ 24 * (m.choose 4 : ℝ) := h
  have hK1 : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK
  have hm1_le : (m : ℝ) + 1 ≤ 520 * (K : ℝ) := by
    have hm_cast : (m : ℝ) = 512 * (K : ℝ) := by exact_mod_cast (rfl : m = 512 * K)
    linarith
  have hm1_cube : ((m : ℝ) + 1) ^ 3 ≤ 520 ^ 3 * (K : ℝ) ^ 3 := by
    calc ((m : ℝ) + 1) ^ 3 ≤ (520 * (K : ℝ)) ^ 3 :=
          pow_le_pow_left₀ (by positivity) hm1_le 3
      _ = 520 ^ 3 * (K : ℝ) ^ 3 := by ring
  have hK3 : (K : ℝ) ^ 3 ≤ (K : ℝ) ^ 4 := by
    calc (K : ℝ) ^ 3 = (K : ℝ) ^ 3 * 1 := (mul_one _).symm
      _ ≤ (K : ℝ) ^ 3 * (K : ℝ) := mul_le_mul_of_nonneg_left hK1 (by positivity)
      _ = (K : ℝ) ^ 4 := by ring
  have hK_32 : (K : ℝ) * ((m : ℝ) + 1) ^ 3 ≤ (3 / 2 : ℝ) ^ m := by
    have hnum : (K : ℝ) * (520 ^ 3 * (K : ℝ) ^ 3) ≤ (500 : ℝ) ^ 4 * (K : ℝ) ^ 4 / 384 := by
      have hconst : (520 : ℝ) ^ 3 ≤ (500 : ℝ) ^ 4 / 384 := by norm_num
      calc (K : ℝ) * (520 ^ 3 * (K : ℝ) ^ 3)
          = (520 : ℝ) ^ 3 * (K : ℝ) ^ 4 := by ring
        _ ≤ ((500 : ℝ) ^ 4 / 384) * (K : ℝ) ^ 4 :=
            mul_le_mul_of_nonneg_right hconst (by positivity)
        _ = (500 : ℝ) ^ 4 * (K : ℝ) ^ 4 / 384 := by ring
    calc (K : ℝ) * ((m : ℝ) + 1) ^ 3
        ≤ (K : ℝ) * (520 ^ 3 * (K : ℝ) ^ 3) :=
          mul_le_mul_of_nonneg_left hm1_cube (by positivity)
      _ ≤ (500 : ℝ) ^ 4 * (K : ℝ) ^ 4 / 384 := hnum
      _ ≤ (24 * (m.choose 4 : ℝ)) / 384 :=
          div_le_div_of_nonneg_right hdesc (by norm_num)
      _ = (m.choose 4 : ℝ) * (1 / 16 : ℝ) := by ring
      _ ≤ (3 / 2 : ℝ) ^ m := hbin
  have hden : (0 : ℝ) < ((m : ℝ) + 1) ^ 3 * 2 ^ m := by positivity
  rw [le_div_iff₀ hden]
  have h32_eq : (3 / 2 : ℝ) ^ m * (2 : ℝ) ^ m = (3 : ℝ) ^ m := by
    rw [← mul_pow]
    norm_num
  calc (K : ℝ) * (((m : ℝ) + 1) ^ 3 * 2 ^ m)
      = ((K : ℝ) * ((m : ℝ) + 1) ^ 3) * (2 : ℝ) ^ m := by ring
    _ ≤ (3 / 2 : ℝ) ^ m * (2 : ℝ) ^ m := mul_le_mul_of_nonneg_right hK_32 (by positivity)
    _ = (3 : ℝ) ^ m := h32_eq
    _ ≤ ∑ k ∈ Finset.range (m + 1), (m.choose k : ℝ) * ((k : ℝ) + 1) * 2 ^ k := h3m

/-- **Converse counterexample for `D_2^{(0)}(1)` and `D_3^{(0)}(1)` (`main.tex` lines 336, 338,
347)**: at `τ = 0`, `q _ = 1`, `Q = rieszPartialSum q`, `p _ = 1`, the sequence
`a m = (-1)^m / ((m + 1)^3 * 2^m)` satisfies both the `n = k` truncation of `main.tex:347`
(`2^k a_k / q_k * Q_k`) and the literal transform `B̃^(0)(a/q)_k * Q_k` in the misprinted
single-indexed `D_2` and `D_3` conditions for every integer `M ≥ 2`, yet `a` lies outside both
`([ℓ_∞, Δ^(0), 1]_{er})^β` and `([ℓ_∞, Δ^(0), 1]_{er})^γ` (witnessed on
`x = (B̃^(0))⁻¹ ((-1)^n)`). -/
theorem not_misprinted_D2_singleIndex_eq_betaDual_neg :
    let q : ℕ → ℝ := fun _ ↦ 1
    let Q : ℕ → ℝ := rieszPartialSum q
    let p : ℕ → ℝ := fun _ ↦ 1
    let a : ℕ → ℝ := fun m ↦ (-1 : ℝ) ^ m / (((m : ℝ) + 1) ^ 3 * 2 ^ m)
    (∀ M : ℕ, 2 ≤ M →
      (Summable fun k ↦ |2 ^ k * a k / q k * Q k| * (M : ℝ) ^ (1 / p k)) ∧
      (Summable fun k ↦
        |matrixTransform (eulerRieszFracMatrix 0 q Q) (fun j ↦ a j / q j) k * Q k| *
          (M : ℝ) ^ (1 / p k)) ∧
      Tendsto (fun k ↦ a k / q k * Q k * (M : ℝ) ^ (1 / p k)) atTop (𝓝 0)) ∧
      a ∉ betaDual (eulerRieszLInftySet 0 q Q p) ∧
      a ∉ gammaDual (eulerRieszLInftySet 0 q Q p) := by
  intro q Q p a
  have hsingle : ∀ M : ℕ, 2 ≤ M →
      (Summable fun k ↦ |2 ^ k * a k / q k * Q k| * (M : ℝ) ^ (1 / p k)) ∧
      (Summable fun k ↦
        |matrixTransform (eulerRieszFracMatrix 0 q Q) (fun j ↦ a j / q j) k * Q k| *
          (M : ℝ) ^ (1 / p k)) ∧
      Tendsto (fun k ↦ a k / q k * Q k * (M : ℝ) ^ (1 / p k)) atTop (𝓝 0) := by
    intro M _
    have hsum : Summable fun k ↦ |2 ^ k * a k / q k * Q k| * (M : ℝ) ^ (1 / p k) := by
      have hcongr :
          (fun k ↦ |2 ^ k * a k / q k * Q k| * (M : ℝ) ^ (1 / p k)) =
            fun k : ℕ ↦ ((1 : ℝ) / ((k : ℝ) + 1) ^ 2) * (M : ℝ) := by
        ext k
        dsimp only [a, q, Q, p]
        rw [rieszPartialSum_constOne k, div_one, div_self one_ne_zero, Real.rpow_one]
        have hk1 : (k : ℝ) + 1 ≠ 0 := by positivity
        have h2k : (2 : ℝ) ^ k ≠ 0 := pow_ne_zero k two_ne_zero
        have hterm :
            2 ^ k * ((-1 : ℝ) ^ k / (((k : ℝ) + 1) ^ 3 * 2 ^ k)) * ((k : ℝ) + 1) =
              (-1 : ℝ) ^ k / ((k : ℝ) + 1) ^ 2 := by
          field_simp
        rw [hterm, abs_div, abs_pow, abs_neg, abs_one, one_pow,
          abs_of_nonneg (by positivity)]
      rw [hcongr]
      exact summable_inv_nat_succ_sq.mul_right (M : ℝ)
    have hgeom : Summable fun k : ℕ ↦ (3 / 4 : ℝ) ^ k * (M : ℝ) :=
      (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_right (M : ℝ)
    have hsum_op :
        Summable fun k ↦
          |matrixTransform (eulerRieszFracMatrix 0 q Q) (fun j ↦ a j / q j) k * Q k| *
            (M : ℝ) ^ (1 / p k) := by
      refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun k ↦ ?_) hgeom
      have hterm :
          matrixTransform (eulerRieszFracMatrix 0 q Q) (fun j ↦ a j / q j) k * Q k =
            (∑ j ∈ Finset.range (k + 1), (k.choose j : ℝ) * a j) / (2 : ℝ) ^ k := by
        rw [(isLowerTriangularMatrix_eulerRieszFracMatrix 0 q Q).matrixTransform_apply]
        have hsum_eq :
            ∑ j ∈ Finset.range (k + 1), eulerRieszFracMatrix 0 q Q k j * (a j / q j) =
              (∑ j ∈ Finset.range (k + 1), (k.choose j : ℝ) * a j) / (2 ^ k * Q k) := by
          rw [Finset.sum_div]
          refine Finset.sum_congr rfl fun j hj ↦ ?_
          have hjk : j ≤ k := Nat.le_of_lt_succ (Finset.mem_range.1 hj)
          rw [eulerRieszFracMatrix_zero, eulerRieszMatrix_apply_of_le q Q hjk]
          dsimp only [q]
          ring
        have hQk_ne : Q k ≠ 0 := rieszPartialSum_ne_zero (fun _ ↦ zero_lt_one) k
        rw [hsum_eq]
        field_simp [hQk_ne]
      have hsum_abs :
          |∑ j ∈ Finset.range (k + 1), (k.choose j : ℝ) * a j| ≤
            ∑ j ∈ Finset.range (k + 1), (k.choose j : ℝ) * (1 / 2 : ℝ) ^ j := by
        calc |∑ j ∈ Finset.range (k + 1), (k.choose j : ℝ) * a j|
            ≤ ∑ j ∈ Finset.range (k + 1), |(k.choose j : ℝ) * a j| :=
              Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ j ∈ Finset.range (k + 1), (k.choose j : ℝ) * (1 / 2 : ℝ) ^ j := by
              refine Finset.sum_le_sum fun j _ ↦ ?_
              have ha_le : |a j| ≤ (1 / 2 : ℝ) ^ j := by
                dsimp only [a]
                rw [abs_div, abs_pow, abs_neg, abs_one, one_pow,
                  abs_of_nonneg (by positivity)]
                simp only [one_div, inv_pow]
                have hden1 : (1 : ℝ) ≤ ((j : ℝ) + 1) ^ 3 :=
                  one_le_pow₀ (by linarith [Nat.cast_nonneg (α := ℝ) j])
                have h2j : (0 : ℝ) < (2 : ℝ) ^ j := by positivity
                rw [inv_le_inv₀ (by positivity) h2j]
                exact le_mul_of_one_le_left (by positivity) hden1
              rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
              exact mul_le_mul_of_nonneg_left ha_le (Nat.cast_nonneg _)
      have hbin32 :
          ∑ j ∈ Finset.range (k + 1), (k.choose j : ℝ) * (1 / 2 : ℝ) ^ j = (3 / 2 : ℝ) ^ k := by
        have h := add_pow (1 / 2 : ℝ) (1 : ℝ) k
        rw [show (1 / 2 + 1 : ℝ) = 3 / 2 by norm_num] at h
        rw [h]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [one_pow, mul_one, mul_comm]
      have hMp1 : (M : ℝ) ^ (1 / p k) = (M : ℝ) := by
        dsimp only [p]
        rw [div_self one_ne_zero, Real.rpow_one]
      have hnorm_sum :
          |matrixTransform (eulerRieszFracMatrix 0 q Q) (fun j ↦ a j / q j) k * Q k| *
            (M : ℝ) ^ (1 / p k) ≤
            ((3 / 2 : ℝ) ^ k / (2 : ℝ) ^ k) * (M : ℝ) := by
        rw [hterm, abs_div, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ k), hMp1]
        refine mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg M)
        exact div_le_div_of_nonneg_right (hsum_abs.trans_eq hbin32) (by positivity)
      have h34_le : (3 / 2 : ℝ) ^ k / (2 : ℝ) ^ k ≤ (3 / 4 : ℝ) ^ k := by
        rw [← div_pow]
        norm_num
      exact hnorm_sum.trans (mul_le_mul_of_nonneg_right h34_le (Nat.cast_nonneg M))
    refine ⟨hsum, hsum_op, ?_⟩
    rw [tendsto_zero_iff_abs_tendsto_zero]
    refine squeeze_zero (fun _ ↦ abs_nonneg _) (fun k ↦ ?_) hsum.tendsto_atTop_zero
    dsimp only [Function.comp_apply]
    have hMp : 0 ≤ (M : ℝ) ^ (1 / p k) := Real.rpow_nonneg (Nat.cast_nonneg M) _
    have h2k_ge : (1 : ℝ) ≤ (2 : ℝ) ^ k := one_le_pow₀ one_le_two
    have heq :
        |a k / q k * Q k * (M : ℝ) ^ (1 / p k)| =
          (|2 ^ k * a k / q k * Q k| * (M : ℝ) ^ (1 / p k)) / (2 : ℝ) ^ k := by
      have h2k_pos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
      rw [show (2 : ℝ) ^ k * a k / q k * Q k = (2 : ℝ) ^ k * (a k / q k * Q k) by ring,
        abs_mul, abs_mul, abs_mul, abs_of_nonneg hMp, abs_of_pos h2k_pos]
      field_simp
      rw [← abs_mul]
      congr 1
      ring
    rw [heq]
    exact div_le_self (by positivity) h2k_ge
  have hnot_gamma : a ∉ gammaDual (eulerRieszLInftySet 0 q Q p) := by
    intro hmem
    rw [mem_gammaDual_iff] at hmem
    let y : ℕ → ℝ := fun n ↦ (-1 : ℝ) ^ n
    let x : ℕ → ℝ := matrixTransform (eulerRieszFracInvMatrix 0 q Q) y
    have hq : ∀ k, q k ≠ 0 := fun _ ↦ one_ne_zero
    have hQ : ∀ k, Q k ≠ 0 := rieszPartialSum_ne_zero fun _ ↦ zero_lt_one
    have hx_mem : x ∈ eulerRieszLInftySet 0 q Q p := by
      rw [mem_eulerRieszLInftySet_iff_memMaddoxLInfty]
      have htrans : matrixTransform (eulerRieszFracMatrix 0 q Q) x = y :=
        matrixTransform_eulerRieszFracMatrix_right 0 hq hQ y
      rw [htrans, memMaddoxLInfty_def]
      refine ⟨1, Set.forall_mem_range.2 fun n ↦ ?_⟩
      dsimp only [y, p]
      rw [Real.norm_eq_abs, abs_pow, abs_neg, abs_one, one_pow, Real.one_rpow]
    obtain ⟨B, hB⟩ := (memBSSeq_def _).1 (hmem x hx_mem)
    obtain ⟨K₀, hK₀⟩ := exists_nat_gt B
    set K : ℕ := max 1 K₀
    have hK1 : 1 ≤ K := le_max_left 1 K₀
    have hBK : B < (K : ℝ) := lt_of_lt_of_le hK₀ (by exact_mod_cast le_max_right 1 K₀)
    have hle_sum : a (512 * K) * x (512 * K) ≤
        ∑ m ∈ Finset.range (512 * K + 1), a m * x m :=
      Finset.single_le_sum (fun m _ ↦ neg_prod_nonneg m)
        (Finset.mem_range.2 (Nat.lt_succ_self (512 * K)))
    have hle_norm :
        ∑ m ∈ Finset.range (512 * K + 1), a m * x m ≤
          ‖∑ m ∈ Finset.range (512 * K + 1), a m * x m‖ :=
      Real.le_norm_self _
    have hbound := hB ⟨512 * K, rfl⟩
    linarith [neg_prod_large hK1]
  exact ⟨hsingle, fun hbeta ↦ hnot_gamma (betaDual_subset_gammaDual _ hbeta), hnot_gamma⟩

private lemma unitSeq_zero_alphaMatrix_eq (τ : ℝ) {q Q : ℕ → ℝ} (hq0 : q 0 = 1) (hQ0 : Q 0 = 1)
    (n k : ℕ) :
    eulerRieszAlphaMatrix τ q Q (unitSeq 0) n k = if n = 0 ∧ k = 0 then 1 else 0 := by
  rcases n with _ | n
  · rcases k with _ | k
    · rw [eulerRieszAlphaMatrix_def, domainAlphaMatrix_apply_of_le _ _ le_rfl,
        eulerRieszFracInvMatrix_diag, unitSeq_self, hq0, hQ0]
      norm_num
    · rw [eulerRieszAlphaMatrix_apply_of_gt _ _ _ _ (Nat.zero_lt_succ k)]
      simp
  · by_cases hkn : k ≤ n + 1
    · rw [eulerRieszAlphaMatrix_def, domainAlphaMatrix_apply_of_le _ _ hkn,
        unitSeq_ne (Nat.succ_ne_zero n), zero_mul]
      simp
    · rw [eulerRieszAlphaMatrix_apply_of_gt _ _ _ _ (not_le.1 hkn)]
      simp

private lemma unitSeq_zero_betaMatrix_eq (τ : ℝ) {q Q : ℕ → ℝ} (hq0 : q 0 = 1) (hQ0 : Q 0 = 1)
    (n k : ℕ) :
    eulerRieszBetaMatrix τ q Q (unitSeq 0) n k = unitSeq 0 k := by
  by_cases hkn : k ≤ n
  · rw [eulerRieszBetaMatrix_def, domainBetaMatrix_apply_of_le _ _ hkn]
    rcases eq_or_ne k 0 with rfl | hk
    · have hsplit : Finset.Icc 0 n = insert 0 (Finset.Icc 1 n) := by
        ext m
        simp only [Finset.mem_Icc, Finset.mem_insert]
        omega
      have h0_not : (0 : ℕ) ∉ Finset.Icc 1 n := by simp
      rw [hsplit, Finset.sum_insert h0_not]
      have hrest :
          ∑ m ∈ Finset.Icc 1 n, (unitSeq 0 : ℕ → ℝ) m * eulerRieszFracInvMatrix τ q Q m 0 = 0 := by
        refine Finset.sum_eq_zero fun m hm ↦ ?_
        have hm0 : m ≠ 0 := by have := (Finset.mem_Icc.1 hm).1; omega
        rw [unitSeq_ne hm0, zero_mul]
      rw [hrest, add_zero, eulerRieszFracInvMatrix_diag, unitSeq_self, hq0, hQ0]
      norm_num
    · rw [unitSeq_ne hk]
      refine Finset.sum_eq_zero fun m hm ↦ ?_
      have hm0 : m ≠ 0 := by have := (Finset.mem_Icc.1 hm).1; omega
      rw [unitSeq_ne hm0, zero_mul]
  · rw [eulerRieszBetaMatrix_apply_of_gt _ _ _ _ (not_le.1 hkn), unitSeq_ne (by omega)]

private lemma unitSeq_zero_alphaDual_aux (τ : ℝ) {q Q : ℕ → ℝ} (hq0 : q 0 = 1) (hQ0 : Q 0 = 1)
    (w : ℕ → ℝ) :
    (∀ K : Finset ℕ, Summable fun n ↦
      |∑ k ∈ K, eulerRieszAlphaMatrix τ q Q (unitSeq 0) n k * w k|) ∧
    BddAbove (Set.range fun K : Finset ℕ ↦
      ∑' n, |∑ k ∈ K, eulerRieszAlphaMatrix τ q Q (unitSeq 0) n k * w k|) := by
  have hzero : ∀ K : Finset ℕ, ∀ n ∉ ({0} : Finset ℕ),
      |∑ k ∈ K, eulerRieszAlphaMatrix τ q Q (unitSeq 0) n k * w k| = 0 := by
    intro K n hn
    have hn0 : n ≠ 0 := Finset.notMem_singleton.1 hn
    have hsum0 : ∑ k ∈ K, eulerRieszAlphaMatrix τ q Q (unitSeq 0) n k * w k = 0 :=
      Finset.sum_eq_zero fun k _ ↦ by
        rw [unitSeq_zero_alphaMatrix_eq τ hq0 hQ0 n k, ite_eq_right (by tauto), zero_mul]
    rw [hsum0, abs_zero]
  refine ⟨fun K ↦ summable_of_ne_finset_zero (s := {0}) (hzero K),
    ⟨|w 0|, Set.forall_mem_range.2 fun K ↦ ?_⟩⟩
  rw [tsum_eq_single 0 fun n hn ↦ hzero K n (Finset.notMem_singleton.2 hn)]
  by_cases h0K : 0 ∈ K
  · have hsum : ∑ k ∈ K, eulerRieszAlphaMatrix τ q Q (unitSeq 0) 0 k * w k = w 0 := by
      trans eulerRieszAlphaMatrix τ q Q (unitSeq 0) 0 0 * w 0
      · exact Finset.sum_eq_single (M := ℝ) 0
          (fun k _ hk ↦ by
            rw [unitSeq_zero_alphaMatrix_eq τ hq0 hQ0 0 k, ite_eq_right (by tauto), zero_mul])
          (fun h ↦ False.elim (h h0K))
      · rw [unitSeq_zero_alphaMatrix_eq τ hq0 hQ0 0 0, ite_eq_left ⟨rfl, rfl⟩, one_mul]
    rw [hsum]
  · have hsum : ∑ k ∈ K, eulerRieszAlphaMatrix τ q Q (unitSeq 0) 0 k * w k = 0 := by
      refine Finset.sum_eq_zero fun k hk ↦ ?_
      have hk0 : k ≠ 0 := fun h ↦ h0K (h ▸ hk)
      rw [unitSeq_zero_alphaMatrix_eq τ hq0 hQ0 0 k, ite_eq_right (by tauto), zero_mul]
    rw [hsum, abs_zero]
    exact abs_nonneg (w 0)

private lemma unitSeq_zero_gammaDual_aux (τ : ℝ) {q Q : ℕ → ℝ} (hq0 : q 0 = 1) (hQ0 : Q 0 = 1)
    (w : ℕ → ℝ) :
    (∀ n, Summable fun k ↦ |eulerRieszBetaMatrix τ q Q (unitSeq 0) n k| * w k) ∧
    BddAbove (Set.range fun n ↦
      ∑' k, |eulerRieszBetaMatrix τ q Q (unitSeq 0) n k| * w k) := by
  have hzero : ∀ n k : ℕ, k ∉ ({0} : Finset ℕ) →
      |eulerRieszBetaMatrix τ q Q (unitSeq 0) n k| * w k = 0 := by
    intro n k hk
    rw [unitSeq_zero_betaMatrix_eq τ hq0 hQ0 n k, unitSeq_ne (Finset.notMem_singleton.1 hk),
      abs_zero, zero_mul]
  refine ⟨fun n ↦ summable_of_ne_finset_zero (s := {0}) (hzero n),
    ⟨w 0, Set.forall_mem_range.2 fun n ↦ ?_⟩⟩
  rw [tsum_eq_single 0 fun k hk ↦ hzero n k (Finset.notMem_singleton.2 hk),
    unitSeq_zero_betaMatrix_eq τ hq0 hQ0 n 0, unitSeq_self, abs_one, one_mul]

/-- Non-emptiness / non-triviality of all 9 dual sets `D_1^{(1/2)}(p)` through `D_9^{(1/2)}(p)`
on `unitSeq 0` at the non-constant intended-domain witness `τ = 1 / 2`, `q _ = 1`,
`Q = rieszPartialSum q`, and `p k = 1 + 1 / (k + 2)`. -/
theorem unitSeq_zero_mem_all_duals :
    let τ : ℝ := 1 / 2
    let q : ℕ → ℝ := fun _ ↦ 1
    let Q : ℕ → ℝ := rieszPartialSum q
    let p : ℕ → ℝ := fun k ↦ 1 + 1 / ((k : ℝ) + 2)
    unitSeq 0 ∈ eulerRieszLInftyAlphaDualSet τ q Q p ∧
      unitSeq 0 ∈ eulerRieszLInftyBetaDualSet τ q Q p ∧
      unitSeq 0 ∈ eulerRieszLInftyGammaDualSet τ q Q p ∧
      unitSeq 0 ∈ eulerRieszC0AlphaDualSet τ q Q p ∧
      unitSeq 0 ∈ eulerRieszC0BetaDualSet τ q Q p ∧
      unitSeq 0 ∈ eulerRieszC0GammaDualSet τ q Q p ∧
      unitSeq 0 ∈ eulerRieszCAlphaDualSet τ q Q p ∧
      unitSeq 0 ∈ eulerRieszCBetaDualSet τ q Q p ∧
      unitSeq 0 ∈ eulerRieszCGammaDualSet τ q Q p := by
  intro τ q Q p
  have hq0 : q 0 = 1 := rfl
  have hQ0 : Q 0 = 1 := by simp [Q, q]
  have hU := unitSeq_zero_alphaMatrix_eq τ hq0 hQ0
  have hV := unitSeq_zero_betaMatrix_eq τ hq0 hQ0
  have hD1 : unitSeq 0 ∈ eulerRieszLInftyAlphaDualSet τ q Q p :=
    fun M _ ↦ unitSeq_zero_alphaDual_aux τ hq0 hQ0 fun k ↦ (M : ℝ) ^ (1 / p k)
  have hD2 : unitSeq 0 ∈ eulerRieszLInftyBetaDualSet τ q Q p := by
    refine ⟨fun M _ ↦ (unitSeq_zero_gammaDual_aux τ hq0 hQ0 fun k ↦ (M : ℝ) ^ (1 / p k)).1,
      unitSeq 0, fun M _ ↦ ⟨fun n ↦ ?_, ?_⟩⟩
    · simp_rw [hV, sub_self, abs_zero, zero_mul, summable_zero]
    · simp_rw [hV, sub_self, abs_zero, zero_mul, tsum_zero]
      exact tendsto_const_nhds
  have hD3 : unitSeq 0 ∈ eulerRieszLInftyGammaDualSet τ q Q p :=
    fun M _ ↦ unitSeq_zero_gammaDual_aux τ hq0 hQ0 fun k ↦ (M : ℝ) ^ (1 / p k)
  have hD4 : unitSeq 0 ∈ eulerRieszC0AlphaDualSet τ q Q p :=
    ⟨2, le_rfl, unitSeq_zero_alphaDual_aux τ hq0 hQ0 fun k ↦ (2 : ℝ) ^ (-(1 / p k))⟩
  have hD5 : unitSeq 0 ∈ eulerRieszC0BetaDualSet τ q Q p := by
    refine ⟨⟨unitSeq 0, fun k ↦ ?_, 2, le_rfl, fun n ↦ ?_, ?_⟩,
      2, le_rfl, unitSeq_zero_gammaDual_aux τ hq0 hQ0 fun k ↦ (2 : ℝ) ^ (-(1 / p k))⟩
    · simp_rw [hV]
      exact tendsto_const_nhds
    · simp_rw [hV, sub_self, abs_zero, zero_mul, summable_zero]
    · simp_rw [hV, sub_self, abs_zero, zero_mul, tsum_zero]
      exact ⟨0, Set.forall_mem_range.2 fun _ ↦ le_rfl⟩
  have hD6 : unitSeq 0 ∈ eulerRieszC0GammaDualSet τ q Q p :=
    ⟨2, le_rfl, unitSeq_zero_gammaDual_aux τ hq0 hQ0 fun k ↦ (2 : ℝ) ^ (-(1 / p k))⟩
  have hU_tend : ∀ n,
      Tendsto (fun N ↦ ∑ k ∈ Finset.range (N + 1),
        eulerRieszAlphaMatrix τ q Q (unitSeq 0) n k) atTop
        (𝓝 (eulerRieszAlphaMatrix τ q Q (unitSeq 0) n 0)) := by
    intro n
    refine tendsto_const_nhds.congr fun N ↦ ?_
    symm
    exact Finset.sum_eq_single (M := ℝ) 0 (fun k _ hk ↦ by rw [hU n k, ite_eq_right (by tauto)])
      (fun h ↦ False.elim (h (Finset.mem_range.2 (Nat.zero_lt_succ N))))
  have hU_cs : ∀ n, MemCSSeq (eulerRieszAlphaMatrix τ q Q (unitSeq 0) n) :=
    fun n ↦ (memCSSeq_def _).2 ⟨_, hU_tend n⟩
  have hU_lim : ∀ n, seriesLim (eulerRieszAlphaMatrix τ q Q (unitSeq 0) n) =
      eulerRieszAlphaMatrix τ q Q (unitSeq 0) n 0 := by
    intro n
    rw [seriesLim_def]
    exact (hU_tend n).limUnder_eq
  have hD7 : unitSeq 0 ∈ eulerRieszCAlphaDualSet τ q Q p := by
    refine ⟨hD4, hU_cs, ?_⟩
    rw [memL1Seq_def]
    refine summable_of_ne_finset_zero (s := {0}) fun n hn ↦ ?_
    have hn0 : n ≠ 0 := Finset.notMem_singleton.1 hn
    rw [hU_lim n, hU n 0, ite_eq_right (by tauto), norm_zero]
  have hV_tend : ∀ n,
      Tendsto (fun N ↦ ∑ k ∈ Finset.range (N + 1),
        eulerRieszBetaMatrix τ q Q (unitSeq 0) n k) atTop (𝓝 1) := by
    intro n
    refine tendsto_const_nhds.congr fun N ↦ ?_
    symm
    trans eulerRieszBetaMatrix τ q Q (unitSeq 0) n 0
    · exact Finset.sum_eq_single (M := ℝ) 0 (fun k _ hk ↦ by rw [hV n k, unitSeq_ne hk])
        (fun h ↦ False.elim (h (Finset.mem_range.2 (Nat.zero_lt_succ N))))
    · rw [hV n 0, unitSeq_self]
  have hV_cs : ∀ n, MemCSSeq (eulerRieszBetaMatrix τ q Q (unitSeq 0) n) :=
    fun n ↦ (memCSSeq_def _).2 ⟨1, hV_tend n⟩
  have hV_lim : ∀ n, seriesLim (eulerRieszBetaMatrix τ q Q (unitSeq 0) n) = 1 := by
    intro n
    rw [seriesLim_def]
    exact (hV_tend n).limUnder_eq
  have hD8 : unitSeq 0 ∈ eulerRieszCBetaDualSet τ q Q p :=
    ⟨hD5, hV_cs, ⟨1, tendsto_const_nhds.congr fun n ↦ (hV_lim n).symm⟩⟩
  have hD9 : unitSeq 0 ∈ eulerRieszCGammaDualSet τ q Q p :=
    ⟨hD6, hV_cs, ⟨1, Set.forall_mem_range.2 fun n ↦ by rw [hV_lim n, abs_one]⟩⟩
  exact ⟨hD1, hD2, hD3, hD4, hD5, hD6, hD7, hD8, hD9⟩

end DualCounterexamples

end Papers.arxiv_2301_05828
