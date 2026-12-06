module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Hui Ouyang,
"Alternating Subgradient Methods for Convex-Concave Saddle-Point Problems",
arXiv:2305.15653 (v1), https://arxiv.org/abs/2305.15653.
Original paper copyright (c) 2023 Hui Ouyang, licensed under Creative Commons Attribution 4.0
International (CC BY 4.0, https://creativecommons.org/licenses/by/4.0/), provided without
warranties (Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original author is implied. See README.md.
-/

public import PaperLib.Optimization.Minimax.SaddleSubdiff
public import Papers.arxiv_2305_15653.AlternatingSubgradient

import Papers.arxiv_2305_15653.Preliminaries
import Mathlib.Analysis.RCLike.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Topology.Algebra.InfiniteSum.Order

/-!
# Step-Size Schedules, Matrix Games, and Robust Markowitz Saddle Problems (`arXiv:2305.15653v1`)

Lean 4 formalization (under standard Lean axioms) of the mathematical models and analytical
claims in Section 4 of Hui Ouyang, *Alternating
Subgradient Methods for Convex-Concave Saddle-Point Problems*
(`ccspp_subgradient.tex`, `arXiv:2305.15653v1`):

1. **Descending-prefix non-summable, square-summable step sizes**
   (`ccspp_subgradient.tex:1198-1215`): `t_k = 1 / (K + 1 - k)` for `1 ≤ k ≤ K` (extended by
   `t_0 = 1 / (K + 1)` and `t_k = 1 / k` for `k > K`) satisfies `t_i ≥ 0`, `t_0 > 0`,
   `∑_{j=0}^∞ t_j = ∞`, and `∑_{j=0}^∞ t_j^2 < ∞`.
2. **Matrix game saddle-point problem** (Subsection 4.4,
   `ccspp_subgradient.tex:1455-1485`): bilinear payoff kernel `f(x, y) = xᵀ C y` on convex sets
   `X × Y`, and exact saddle-point verification `(x*, y*) = ((2/3, 1/3), (1/3, 2/3))` with saddle
   value `5 / 3` for the `2 × 2` payoff matrix `C = [[1, 2], [3, 1]]` over probability simplices.
3. **Robust Markowitz portfolio construction problem** (Subsection 4.5,
   `ccspp_subgradient.tex:1519-1556`): box-perturbed return set `𝓜`, positive-semidefinite
   box-perturbed covariance set `𝓢`, convexity of `𝓜` and `𝓢`, and convexity-concavity of
   `f((μ, Σ), w) = μᵀ w - γ wᵀ Σ w` on `(𝓜 × 𝓢) × 𝓦` for `γ > 0`.

## Main declarations

- **Descending-prefix step-size schedule**:
  `Papers.arxiv_2305_15653.descendingPrefixStepSize`,
  `Papers.arxiv_2305_15653.descendingPrefixStepSize_pos`,
  `Papers.arxiv_2305_15653.tendsto_asmStepSum_descendingPrefixStepSize`,
  `Papers.arxiv_2305_15653.summable_sq_descendingPrefixStepSize`.
- **Matrix game**:
  `Papers.arxiv_2305_15653.matrixGameKernel`,
  `Papers.arxiv_2305_15653.convexOn_matrixGameKernel_left`,
  `Papers.arxiv_2305_15653.concaveOn_matrixGameKernel_right`,
  `Papers.arxiv_2305_15653.probSimplex2`,
  `Papers.arxiv_2305_15653.twoByTwoGameMatrix`,
  `Papers.arxiv_2305_15653.isSaddlePointOn_twoByTwoGame`,
  `Papers.arxiv_2305_15653.minimax_twoByTwoGame`.
- **Robust Markowitz portfolio construction**:
  `Papers.arxiv_2305_15653.markowitzMeanUncertaintySet`,
  `Papers.arxiv_2305_15653.markowitzCovUncertaintySet`,
  `Papers.arxiv_2305_15653.convex_markowitzMeanUncertaintySet`,
  `Papers.arxiv_2305_15653.convex_markowitzCovUncertaintySet`,
  `Papers.arxiv_2305_15653.robustMarkowitzKernel`,
  `Papers.arxiv_2305_15653.convexOn_robustMarkowitzKernel_left`,
  `Papers.arxiv_2305_15653.concaveOn_robustMarkowitzKernel_right`.

## Source correspondence

Anchored to `ccspp_subgradient.tex` (`arXiv:2305.15653v1`):
- Section 4 step sizes (`ccspp_subgradient.tex:1198-1215`): `descendingPrefixStepSize`,
  `descendingPrefixStepSize_pos`, `tendsto_asmStepSum_descendingPrefixStepSize`,
  `summable_sq_descendingPrefixStepSize`.
- Subsection 4.4: `matrixGameKernel`,
  `convexOn_matrixGameKernel_left`, `concaveOn_matrixGameKernel_right`, `probSimplex2`,
  `twoByTwoGameMatrix`, `isSaddlePointOn_twoByTwoGame`, `minimax_twoByTwoGame`.
- Subsection 4.5: `markowitzMeanUncertaintySet`,
  `markowitzCovUncertaintySet`, `convex_markowitzMeanUncertaintySet`,
  `convex_markowitzCovUncertaintySet`, `robustMarkowitzKernel`,
  `convexOn_robustMarkowitzKernel_left`, `concaveOn_robustMarkowitzKernel_right`.

## Formalization Notes

- **Incomplete specification of the Section 4 step-size schedule** (`arXiv:2305.15653v1`,
  `ccspp_subgradient.tex`, lines 1198–1215): Section 4 defines `t_k = 1 / (K + 1 - k)` only for
  `1 ≤ k ≤ K` while asserting infinite-series properties over `ℕ` (`t_0 > 0`, `t_i ≥ 0` for
  `i ≥ 1`, `∑_{j=0}^∞ t_j = ∞`, and `∑_{j=0}^∞ t_j^2 < ∞`). `descendingPrefixStepSize` agrees
  with `1 / (K + 1 - k)` on `1 ≤ k ≤ K` and extends the sequence canonically to `ℕ` via
  `t_0 = 1 / (K + 1)` and `t_k = 1 / k` for `k > K`.
- **Dimension-swap typo in Subsection 4.4** (`arXiv:2305.15653v1`, `ccspp_subgradient.tex`,
  lines 1459–1469): Subsection 4.4 writes `C ∈ ℝ^{m×n}`, `X ⊆ ℝ^n`, `Y ⊆ ℝ^m`, and
  `f(x, y) = xᵀ C y`, which is ill-typed when `m ≠ n`. `matrixGameKernel` assigns `x ∈ ℝ^m` and
  `y ∈ ℝ^n` so `xᵀ C y` is well-typed.
-/

public section

open Set BigOperators Filter Optimization
open scoped InnerProductSpace Matrix Topology

namespace Papers.arxiv_2305_15653

/-! ### 1. Descending-prefix non-summable, square-summable step sizes -/

section DescendingPrefixStepSize

/-- Descending-prefix step-size sequence (`ccspp_subgradient.tex:1198-1215`, extending the
finite-horizon formula `t_k = 1 / (K + 1 - k)` for `1 ≤ k ≤ K` to `ℕ` via `t_0 = 1 / (K + 1)`
and `t_k = 1 / k` for `k > K`). -/
@[nolint defsWithUnderscore]
noncomputable def descendingPrefixStepSize (K k : ℕ) : ℝ :=
  if k = 0 then 1 / ((K : ℝ) + 1)
  else if k ≤ K then 1 / ((K + 1 - k : ℕ) : ℝ)
  else 1 / (k : ℝ)

/-- Definitional unfolding of `descendingPrefixStepSize`. -/
theorem descendingPrefixStepSize_def (K k : ℕ) :
    descendingPrefixStepSize K k =
      if k = 0 then 1 / ((K : ℝ) + 1)
      else if k ≤ K then 1 / ((K + 1 - k : ℕ) : ℝ)
      else 1 / (k : ℝ) := by rfl

/-- On `1 ≤ k ≤ K`, `descendingPrefixStepSize K k = 1 / ((K + 1 - k : ℕ) : ℝ)`. -/
theorem descendingPrefixStepSize_eq_of_mem_Icc {K k : ℕ} (hk1 : 1 ≤ k) (hkK : k ≤ K) :
    descendingPrefixStepSize K k = 1 / ((K + 1 - k : ℕ) : ℝ) := by
  have hk0 : k ≠ 0 := by omega
  simp [descendingPrefixStepSize_def, hk0, hkK]

/-- Every entry `descendingPrefixStepSize K k` is strictly positive. -/
theorem descendingPrefixStepSize_pos (K k : ℕ) : 0 < descendingPrefixStepSize K k := by
  rw [descendingPrefixStepSize_def]
  split_ifs with hk0 hkK
  · positivity
  · have hpos : 0 < K + 1 - k := by omega
    positivity
  · have hpos : 0 < k := by omega
    positivity

/-- For `k > K`, `descendingPrefixStepSize K k = 1 / (k : ℝ)`. -/
theorem descendingPrefixStepSize_eq_of_gt {K k : ℕ} (hk : K < k) :
    descendingPrefixStepSize K k = 1 / (k : ℝ) := by
  have hk0 : k ≠ 0 := by omega
  have hnot : ¬ k ≤ K := by omega
  simp [descendingPrefixStepSize_def, hk0, hnot]

private lemma one_div_add_le_descendingPrefixStepSize (K j : ℕ) :
    1 / ((j : ℝ) + (K : ℝ) + 1) ≤ descendingPrefixStepSize K j := by
  rw [descendingPrefixStepSize_def]
  split_ifs with hj0 hjK
  · subst hj0; simp
  · have hpos : (0 : ℝ) < ((K + 1 - j : ℕ) : ℝ) := by
      have : 0 < K + 1 - j := by omega
      positivity
    refine one_div_le_one_div_of_le hpos ?_
    have hle : K + 1 - j ≤ j + K + 1 := by omega
    exact_mod_cast hle
  · have hpos : (0 : ℝ) < (j : ℝ) := by
      have : 0 < j := by omega
      positivity
    refine one_div_le_one_div_of_le hpos ?_
    have hle : j ≤ j + K + 1 := by omega
    exact_mod_cast hle

private lemma shifted_harmonic_sum_ge_log (K k : ℕ) :
    Real.log (((k : ℝ) + (K : ℝ) + 2) / ((K : ℝ) + 1)) ≤
      ∑ j ∈ Finset.range (k + 1), 1 / ((j : ℝ) + (K : ℝ) + 1) := by
  induction k with
  | zero =>
    rw [Finset.sum_range_one]
    have hK1 : (0 : ℝ) < (K : ℝ) + 1 := by positivity
    have h1 : Real.log (((0 : ℝ) + (K : ℝ) + 2) / ((K : ℝ) + 1)) ≤
        ((0 : ℝ) + (K : ℝ) + 2) / ((K : ℝ) + 1) - 1 :=
      Real.log_le_sub_one_of_pos (div_pos (by positivity) hK1)
    have h2 : ((0 : ℝ) + (K : ℝ) + 2) / ((K : ℝ) + 1) - 1 =
        1 / ((0 : ℝ) + (K : ℝ) + 1) := by
      field_simp [hK1.ne']; ring
    linarith
  | succ k ih =>
    rw [Finset.sum_range_succ]
    have hK1 : (0 : ℝ) < (K : ℝ) + 1 := by positivity
    have hnum1 : (0 : ℝ) < (k : ℝ) + (K : ℝ) + 2 := by positivity
    have hnum2 : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) + (K : ℝ) + 2 := by positivity
    have hdiff :
        Real.log ((((k + 1 : ℕ) : ℝ) + (K : ℝ) + 2) / ((K : ℝ) + 1)) -
          Real.log (((k : ℝ) + (K : ℝ) + 2) / ((K : ℝ) + 1)) =
        Real.log ((((k + 1 : ℕ) : ℝ) + (K : ℝ) + 2) / ((k : ℝ) + (K : ℝ) + 2)) := by
      rw [← Real.log_div (div_pos hnum2 hK1).ne' (div_pos hnum1 hK1).ne']
      congr 1
      field_simp [hK1.ne', hnum1.ne']
    have hstep :
        Real.log ((((k + 1 : ℕ) : ℝ) + (K : ℝ) + 2) / ((k : ℝ) + (K : ℝ) + 2)) ≤
          (((k + 1 : ℕ) : ℝ) + (K : ℝ) + 2) / ((k : ℝ) + (K : ℝ) + 2) - 1 :=
      Real.log_le_sub_one_of_pos (div_pos hnum2 hnum1)
    have hfrac :
        (((k + 1 : ℕ) : ℝ) + (K : ℝ) + 2) / ((k : ℝ) + (K : ℝ) + 2) - 1 =
          1 / (((k + 1 : ℕ) : ℝ) + (K : ℝ) + 1) := by
      push_cast
      field_simp [hnum1.ne']
      ring
    linarith

/-- The cumulative step-size sum `asmStepSum (descendingPrefixStepSize K) n` diverges to `+∞`. -/
theorem tendsto_asmStepSum_descendingPrefixStepSize (K : ℕ) :
    Tendsto (asmStepSum (descendingPrefixStepSize K)) atTop atTop := by
  have hK1 : (0 : ℝ) < (K : ℝ) + 1 := by positivity
  have hlin : Tendsto (fun k : ℕ ↦ ((k : ℝ) + (K : ℝ) + 2) / ((K : ℝ) + 1)) atTop atTop := by
    have hadd : Tendsto (fun k : ℕ ↦ (k : ℝ) + ((K : ℝ) + 2)) atTop atTop :=
      tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
    simpa [add_assoc] using Tendsto.atTop_div_const hK1 hadd
  have hlog : Tendsto (fun k : ℕ ↦ Real.log (((k : ℝ) + (K : ℝ) + 2) / ((K : ℝ) + 1)))
      atTop atTop :=
    Real.tendsto_log_atTop.comp hlin
  refine tendsto_atTop_mono (fun k ↦ ?_) hlog
  refine (shifted_harmonic_sum_ge_log K k).trans ?_
  rw [asmStepSum_def]
  exact Finset.sum_le_sum fun j _ ↦ one_div_add_le_descendingPrefixStepSize K j

/-- The sequence `descendingPrefixStepSize K` is square-summable (`∑_{j=0}^∞ t_j^2 < ∞`). -/
theorem summable_sq_descendingPrefixStepSize (K : ℕ) :
    Summable (fun j : ℕ ↦ (descendingPrefixStepSize K j) ^ 2) := by
  rw [← summable_nat_add_iff (K + 2)]
  have hshift : Summable (fun j : ℕ ↦ 1 / (((j : ℝ) + (K : ℝ) + 2)) ^ 2) := by
    refine summable_of_sum_range_le (fun j ↦ by positivity) (c := 1) fun n ↦ ?_
    have htele : ∑ j ∈ Finset.range n, 1 / (((j : ℝ) + (K : ℝ) + 2)) ^ 2 ≤
        ∑ j ∈ Finset.range n,
          (1 / ((j : ℝ) + (K : ℝ) + 1) - 1 / ((j : ℝ) + (K : ℝ) + 2)) := by
      refine Finset.sum_le_sum fun j _ ↦ ?_
      have hj1 : (0 : ℝ) < (j : ℝ) + (K : ℝ) + 1 := by positivity
      have hj2 : (0 : ℝ) < (j : ℝ) + (K : ℝ) + 2 := by positivity
      have hdiff : 1 / ((j : ℝ) + (K : ℝ) + 1) - 1 / ((j : ℝ) + (K : ℝ) + 2) =
          1 / (((j : ℝ) + (K : ℝ) + 1) * ((j : ℝ) + (K : ℝ) + 2)) := by
        field_simp [hj1.ne', hj2.ne']; ring
      rw [hdiff]
      refine one_div_le_one_div_of_le (mul_pos hj1 hj2) ?_
      nlinarith
    have hsub := Finset.sum_range_sub' (fun j : ℕ ↦ 1 / ((j : ℝ) + (K : ℝ) + 1)) n
    simp only [Nat.cast_zero, zero_add] at hsub
    have hsub' : ∑ j ∈ Finset.range n,
        (1 / ((j : ℝ) + (K : ℝ) + 1) - 1 / ((j : ℝ) + (K : ℝ) + 2)) =
        1 / ((K : ℝ) + 1) - 1 / ((n : ℝ) + (K : ℝ) + 1) := by
      refine (Finset.sum_congr rfl fun j _ ↦ ?_).trans hsub
      push_cast; ring
    have hK1 : 1 / ((K : ℝ) + 1) ≤ 1 := div_le_one_of_le₀
      (by linarith [Nat.cast_nonneg (α := ℝ) K]) (by positivity)
    have hn1 : (0 : ℝ) ≤ 1 / ((n : ℝ) + (K : ℝ) + 1) := by positivity
    linarith
  refine hshift.congr fun j ↦ ?_
  rw [descendingPrefixStepSize_eq_of_gt (by omega)]
  push_cast
  rw [one_div_pow]
  congr 1; ring

end DescendingPrefixStepSize

/-! ### 2. Matrix game saddle-point problem (Subsection 4.4) -/

section MatrixGame

/-- Bilinear matrix-game payoff kernel `matrixGameKernel C x y = x ⬝ᵥ (C *ᵥ y)`
(`ccspp_subgradient.tex:1459-1469`, with domain dimensions repaired to `x ∈ ℝ^m`, `y ∈ ℝ^n` so
`xᵀ C y` is well-typed for `C ∈ ℝ^{m×n}`). -/
@[nolint defsWithUnderscore]
def matrixGameKernel {m n : ℕ} (C : Matrix (Fin m) (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin m)) (y : EuclideanSpace ℝ (Fin n)) : ℝ :=
  x.ofLp ⬝ᵥ (C *ᵥ y.ofLp)

/-- Definitional unfolding of `matrixGameKernel`. -/
theorem matrixGameKernel_def {m n : ℕ} (C : Matrix (Fin m) (Fin n) ℝ) :
    matrixGameKernel C = fun x y ↦ x.ofLp ⬝ᵥ (C *ᵥ y.ofLp) := by rfl

@[simp, grind =] theorem matrixGameKernel_apply {m n : ℕ} (C : Matrix (Fin m) (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin m)) (y : EuclideanSpace ℝ (Fin n)) :
    matrixGameKernel C x y = x.ofLp ⬝ᵥ (C *ᵥ y.ofLp) := by rfl

/-- For any convex `X` and `y`, `x ↦ matrixGameKernel C x y` is convex on `X`. -/
theorem convexOn_matrixGameKernel_left {m n : ℕ} (C : Matrix (Fin m) (Fin n) ℝ)
    {X : Set (EuclideanSpace ℝ (Fin m))} (hX : Convex ℝ X) (y : EuclideanSpace ℝ (Fin n)) :
    ConvexOn ℝ X (fun x ↦ matrixGameKernel C x y) := by
  refine ⟨hX, fun x₁ _ x₂ _ a b _ _ hab ↦ ?_⟩
  simp only [matrixGameKernel_apply, WithLp.ofLp_add, WithLp.ofLp_smul, add_dotProduct,
    smul_dotProduct, smul_eq_mul]
  have hb' : b = 1 - a := by linarith
  rw [hb']

/-- For any convex `Y` and `x`, `y ↦ matrixGameKernel C x y` is concave on `Y`. -/
theorem concaveOn_matrixGameKernel_right {m n : ℕ} (C : Matrix (Fin m) (Fin n) ℝ)
    {Y : Set (EuclideanSpace ℝ (Fin n))} (hY : Convex ℝ Y) (x : EuclideanSpace ℝ (Fin m)) :
    ConcaveOn ℝ Y (fun y ↦ matrixGameKernel C x y) := by
  refine ⟨hY, fun y₁ _ y₂ _ a b _ _ hab ↦ ?_⟩
  simp only [matrixGameKernel_apply, WithLp.ofLp_add, WithLp.ofLp_smul, Matrix.mulVec_add,
    Matrix.mulVec_smul, dotProduct_add, dotProduct_smul, smul_eq_mul]
  have hb' : b = 1 - a := by linarith
  rw [hb']

/-- Standard 2-dimensional probability simplex `{x ∈ ℝ^2 | 0 ≤ x 0 ∧ 0 ≤ x 1 ∧ x 0 + x 1 = 1}`. -/
@[nolint defsWithUnderscore]
def probSimplex2 : Set (EuclideanSpace ℝ (Fin 2)) :=
  {x | (∀ i : Fin 2, 0 ≤ x i) ∧ ∑ i : Fin 2, x i = 1}

/-- Definitional unfolding of `probSimplex2`. -/
theorem probSimplex2_def :
    probSimplex2 =
      {x : EuclideanSpace ℝ (Fin 2) | (∀ i : Fin 2, 0 ≤ x i) ∧ ∑ i : Fin 2, x i = 1} := by
  rfl

@[grind =] theorem mem_probSimplex2_iff {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ probSimplex2 ↔ (∀ i : Fin 2, 0 ≤ x i) ∧ ∑ i : Fin 2, x i = 1 := by exact Iff.rfl

/-- Convexity of `probSimplex2`. -/
theorem convex_probSimplex2 : Convex ℝ probSimplex2 := by
  intro x₁ hx₁ x₂ hx₂ a b ha hb hab
  simp only [mem_probSimplex2_iff, Fin.sum_univ_two] at hx₁ hx₂
  refine ⟨fun i ↦ add_nonneg (mul_nonneg ha (hx₁.1 i)) (mul_nonneg hb (hx₂.1 i)), ?_⟩
  simp only [Fin.sum_univ_two, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  calc a * x₁.ofLp 0 + b * x₂.ofLp 0 + (a * x₁.ofLp 1 + b * x₂.ofLp 1)
      = a * (x₁.ofLp 0 + x₁.ofLp 1) + b * (x₂.ofLp 0 + x₂.ofLp 1) := by ring
    _ = a * 1 + b * 1 := by rw [hx₁.2, hx₂.2]
    _ = 1 := by linarith

/-- `2 × 2` payoff matrix `C = [[1, 2], [3, 1]]` from Subsection 4.4. -/
@[nolint defsWithUnderscore]
def twoByTwoGameMatrix : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ match i, j with
    | 0, 0 => 1
    | 0, 1 => 2
    | 1, 0 => 3
    | 1, 1 => 1

/-- Definitional unfolding of `twoByTwoGameMatrix`. -/
theorem twoByTwoGameMatrix_def :
    twoByTwoGameMatrix = Matrix.of (fun i j : Fin 2 ↦ match i, j with
      | 0, 0 => (1 : ℝ)
      | 0, 1 => 2
      | 1, 0 => 3
      | 1, 1 => 1) := by rfl

private lemma twoByTwoGameMatrix_kernel_eq (x y : EuclideanSpace ℝ (Fin 2)) :
    matrixGameKernel twoByTwoGameMatrix x y =
      x 0 * (y 0 + 2 * y 1) + x 1 * (3 * y 0 + y 1) := by
  rw [twoByTwoGameMatrix_def]
  simp only [matrixGameKernel_apply, dotProduct, Matrix.mulVec, Fin.sum_univ_two, Matrix.of_apply]
  ring

/-- Exact saddle point of the `2 × 2` matrix game `twoByTwoGameMatrix` on
`probSimplex2 × probSimplex2`: `(x*, y*) = ((2/3, 1/3), (1/3, 2/3))` with saddle value `5 / 3`. -/
theorem isSaddlePointOn_twoByTwoGame :
    let xStar : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![2 / 3, 1 / 3]
    let yStar : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1 / 3, 2 / 3]
    xStar ∈ probSimplex2 ∧ yStar ∈ probSimplex2 ∧
      IsSaddlePointOn probSimplex2 probSimplex2 (matrixGameKernel twoByTwoGameMatrix) xStar yStar ∧
      matrixGameKernel twoByTwoGameMatrix xStar yStar = 5 / 3 := by
  intro xStar yStar
  have hxStar : xStar ∈ probSimplex2 := ⟨fun i ↦ by fin_cases i <;> norm_num [xStar], by
    simp [Fin.sum_univ_two, xStar]; norm_num⟩
  have hyStar : yStar ∈ probSimplex2 := ⟨fun i ↦ by fin_cases i <;> norm_num [yStar], by
    simp [Fin.sum_univ_two, yStar]; norm_num⟩
  have hval : matrixGameKernel twoByTwoGameMatrix xStar yStar = 5 / 3 := by
    rw [twoByTwoGameMatrix_kernel_eq]; norm_num [xStar, yStar]
  refine ⟨hxStar, hyStar, fun x hx y hy ↦ ?_, hval⟩
  rw [twoByTwoGameMatrix_kernel_eq, twoByTwoGameMatrix_kernel_eq]
  have hx_sum : x 0 + x 1 = 1 := by simpa [Fin.sum_univ_two] using hx.2
  have hy_sum : y 0 + y 1 = 1 := by simpa [Fin.sum_univ_two] using hy.2
  have hleft : xStar 0 * (y 0 + 2 * y 1) + xStar 1 * (3 * y 0 + y 1) = 5 / 3 := by
    simp [xStar]; linarith
  have hright : x 0 * (yStar 0 + 2 * yStar 1) + x 1 * (3 * yStar 0 + yStar 1) = 5 / 3 := by
    simp [yStar]; linarith
  linarith

/-- Minimax and maximin equality for the `2 × 2` matrix game on `probSimplex2 × probSimplex2`:
both equal `((5 / 3 : ℝ) : EReal)`. -/
theorem minimax_twoByTwoGame :
    (⨆ y ∈ probSimplex2, ⨅ x ∈ probSimplex2,
        (matrixGameKernel twoByTwoGameMatrix x y : EReal)) = ((5 / 3 : ℝ) : EReal) ∧
      (⨅ x ∈ probSimplex2, ⨆ y ∈ probSimplex2,
        (matrixGameKernel twoByTwoGameMatrix x y : EReal)) = ((5 / 3 : ℝ) : EReal) := by
  obtain ⟨hxStar, hyStar, hsp, hval⟩ := isSaddlePointOn_twoByTwoGame
  obtain ⟨hmaximin, hminimax⟩ := minimax_ereal_eq_of_isSaddlePointOn hxStar hyStar hsp
  rw [hval] at hmaximin hminimax
  exact ⟨hmaximin, hminimax⟩

end MatrixGame

/-! ### 3. Robust Markowitz portfolio construction problem (Subsection 4.5) -/

section RobustMarkowitz

/-- Mean return uncertainty box `𝓜 = {μBar + δ | ∀ i, |δ i| ≤ rho i}`. -/
@[nolint defsWithUnderscore]
def markowitzMeanUncertaintySet {n : ℕ} (muBar rho : EuclideanSpace ℝ (Fin n)) :
    Set (EuclideanSpace ℝ (Fin n)) :=
  {mu | ∀ i : Fin n, |mu i - muBar i| ≤ rho i}

/-- Definitional unfolding of `markowitzMeanUncertaintySet`. -/
theorem markowitzMeanUncertaintySet_def {n : ℕ} (muBar rho : EuclideanSpace ℝ (Fin n)) :
    markowitzMeanUncertaintySet muBar rho = {mu | ∀ i : Fin n, |mu i - muBar i| ≤ rho i} := by rfl

@[grind =] theorem mem_markowitzMeanUncertaintySet_iff {n : ℕ}
    {muBar rho mu : EuclideanSpace ℝ (Fin n)} :
    mu ∈ markowitzMeanUncertaintySet muBar rho ↔ ∀ i : Fin n, |mu i - muBar i| ≤ rho i := by
  exact Iff.rfl

/-- Convexity of `markowitzMeanUncertaintySet muBar rho`. -/
theorem convex_markowitzMeanUncertaintySet {n : ℕ} (muBar rho : EuclideanSpace ℝ (Fin n)) :
    Convex ℝ (markowitzMeanUncertaintySet muBar rho) := by
  intro mu₁ h₁ mu₂ h₂ a b ha hb hab i
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  have heq : a * mu₁ i + b * mu₂ i - muBar i = a * (mu₁ i - muBar i) + b * (mu₂ i - muBar i) := by
    have hb' : b = 1 - a := by linarith
    rw [hb']; ring
  rw [heq]
  calc |a * (mu₁ i - muBar i) + b * (mu₂ i - muBar i)|
      ≤ |a * (mu₁ i - muBar i)| + |b * (mu₂ i - muBar i)| := abs_add_le _ _
    _ = a * |mu₁ i - muBar i| + b * |mu₂ i - muBar i| := by
        rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
    _ ≤ a * rho i + b * rho i :=
        add_le_add (mul_le_mul_of_nonneg_left (h₁ i) ha) (mul_le_mul_of_nonneg_left (h₂ i) hb)
    _ = rho i := by rw [← add_mul, hab, one_mul]

/-- Covariance matrix uncertainty set
`𝓢 = {Σ | Σ.PosSemidef ∧ ∀ i j, |Σ i j - sigmaBar i j| ≤ eta * √(sigmaBar i i * sigmaBar j j)}`. -/
@[nolint defsWithUnderscore]
def markowitzCovUncertaintySet {n : ℕ} (sigmaBar : Matrix (Fin n) (Fin n) ℝ) (eta : ℝ) :
    Set (Matrix (Fin n) (Fin n) ℝ) :=
  {sigma | sigma.PosSemidef ∧
    ∀ i j : Fin n, |sigma i j - sigmaBar i j| ≤ eta * Real.sqrt (sigmaBar i i * sigmaBar j j)}

/-- Definitional unfolding of `markowitzCovUncertaintySet`. -/
theorem markowitzCovUncertaintySet_def {n : ℕ} (sigmaBar : Matrix (Fin n) (Fin n) ℝ) (eta : ℝ) :
    markowitzCovUncertaintySet sigmaBar eta =
      {sigma | sigma.PosSemidef ∧
        ∀ i j : Fin n,
          |sigma i j - sigmaBar i j| ≤ eta * Real.sqrt (sigmaBar i i * sigmaBar j j)} := by
  rfl

@[grind =] theorem mem_markowitzCovUncertaintySet_iff {n : ℕ}
    {sigmaBar sigma : Matrix (Fin n) (Fin n) ℝ} {eta : ℝ} :
    sigma ∈ markowitzCovUncertaintySet sigmaBar eta ↔
      sigma.PosSemidef ∧
        ∀ i j : Fin n,
          |sigma i j - sigmaBar i j| ≤ eta * Real.sqrt (sigmaBar i i * sigmaBar j j) := by
  exact Iff.rfl

/-- Convexity of `markowitzCovUncertaintySet sigmaBar eta`. -/
theorem convex_markowitzCovUncertaintySet {n : ℕ} (sigmaBar : Matrix (Fin n) (Fin n) ℝ)
    (eta : ℝ) : Convex ℝ (markowitzCovUncertaintySet sigmaBar eta) := by
  intro S₁ h₁ S₂ h₂ a b ha hb hab
  have h_herm : (a • S₁ + b • S₂).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_add,
      Matrix.conjTranspose_eq_transpose_of_trivial,
      Matrix.conjTranspose_eq_transpose_of_trivial,
      Matrix.transpose_smul, Matrix.transpose_smul,
      ← Matrix.conjTranspose_eq_transpose_of_trivial,
      ← Matrix.conjTranspose_eq_transpose_of_trivial,
      h₁.1.1.eq, h₂.1.1.eq]
  refine ⟨⟨h_herm, fun x ↦ ?_⟩, fun i j ↦ ?_⟩
  · have hx_nonneg1 := h₁.1.2 x
    have hx_nonneg2 := h₂.1.2 x
    rw [Finsupp.sum_fintype _ _ (fun _ ↦ by simp)] at hx_nonneg1 hx_nonneg2 ⊢
    have h_in : ∀ A : Matrix (Fin n) (Fin n) ℝ,
        (∑ i : Fin n, x.sum fun j xj ↦ star (x i) * A i j * xj) =
          ∑ i : Fin n, ∑ j : Fin n, x i * A i j * x j := fun A ↦ by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finsupp.sum_fintype _ _ (fun _ ↦ by simp)]
      simp only [star_trivial]
    rw [h_in] at hx_nonneg1 hx_nonneg2 ⊢
    have hlin :
        (∑ i : Fin n, ∑ j : Fin n, x i * (a • S₁ + b • S₂) i j * x j) =
          a * (∑ i : Fin n, ∑ j : Fin n, x i * S₁ i j * x j) +
            b * (∑ i : Fin n, ∑ j : Fin n, x i * S₂ i j * x j) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
      ring
    rw [hlin]
    exact add_nonneg (mul_nonneg ha hx_nonneg1) (mul_nonneg hb hx_nonneg2)
  · simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    have heq : a * S₁ i j + b * S₂ i j - sigmaBar i j =
        a * (S₁ i j - sigmaBar i j) + b * (S₂ i j - sigmaBar i j) := by
      have hb' : b = 1 - a := by linarith
      rw [hb']; ring
    rw [heq]
    calc |a * (S₁ i j - sigmaBar i j) + b * (S₂ i j - sigmaBar i j)|
        ≤ |a * (S₁ i j - sigmaBar i j)| + |b * (S₂ i j - sigmaBar i j)| := abs_add_le _ _
      _ = a * |S₁ i j - sigmaBar i j| + b * |S₂ i j - sigmaBar i j| := by
          rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
      _ ≤ a * (eta * Real.sqrt (sigmaBar i i * sigmaBar j j)) +
            b * (eta * Real.sqrt (sigmaBar i i * sigmaBar j j)) :=
          add_le_add (mul_le_mul_of_nonneg_left (h₁.2 i j) ha)
            (mul_le_mul_of_nonneg_left (h₂.2 i j) hb)
      _ = eta * Real.sqrt (sigmaBar i i * sigmaBar j j) := by rw [← add_mul, hab, one_mul]

/-- Robust Markowitz saddle kernel `f((μ, Σ), w) = μ ⬝ᵥ w - gamma * (w ⬝ᵥ (Σ *ᵥ w))`. -/
@[nolint defsWithUnderscore]
def robustMarkowitzKernel {n : ℕ} (gamma : ℝ)
    (muSigma : EuclideanSpace ℝ (Fin n) × Matrix (Fin n) (Fin n) ℝ)
    (w : EuclideanSpace ℝ (Fin n)) : ℝ :=
  muSigma.1.ofLp ⬝ᵥ w.ofLp - gamma * (w.ofLp ⬝ᵥ (muSigma.2 *ᵥ w.ofLp))

/-- Definitional unfolding of `robustMarkowitzKernel`. -/
theorem robustMarkowitzKernel_def {n : ℕ} (gamma : ℝ) :
    robustMarkowitzKernel (n := n) gamma =
      fun muSigma w ↦ muSigma.1.ofLp ⬝ᵥ w.ofLp - gamma * (w.ofLp ⬝ᵥ (muSigma.2 *ᵥ w.ofLp)) := by rfl

@[simp, grind =] theorem robustMarkowitzKernel_apply {n : ℕ} (gamma : ℝ)
    (muSigma : EuclideanSpace ℝ (Fin n) × Matrix (Fin n) (Fin n) ℝ)
    (w : EuclideanSpace ℝ (Fin n)) :
    robustMarkowitzKernel gamma muSigma w =
      muSigma.1.ofLp ⬝ᵥ w.ofLp - gamma * (w.ofLp ⬝ᵥ (muSigma.2 *ᵥ w.ofLp)) := by rfl

/-- For fixed `w`, `(μ, Σ) ↦ robustMarkowitzKernel gamma (μ, Σ) w` is convex on `𝓜 ×ˢ 𝓢`. -/
theorem convexOn_robustMarkowitzKernel_left {n : ℕ} (gamma : ℝ)
    {M : Set (EuclideanSpace ℝ (Fin n))} (hM : Convex ℝ M)
    {S : Set (Matrix (Fin n) (Fin n) ℝ)} (hS : Convex ℝ S)
    (w : EuclideanSpace ℝ (Fin n)) :
    ConvexOn ℝ (M ×ˢ S) (fun muSigma ↦ robustMarkowitzKernel gamma muSigma w) := by
  refine ⟨hM.prod hS, fun z₁ _ z₂ _ a b _ _ hab ↦ ?_⟩
  simp only [robustMarkowitzKernel_apply, Prod.fst_add, Prod.snd_add, Prod.smul_fst,
    Prod.smul_snd, WithLp.ofLp_add, WithLp.ofLp_smul, add_dotProduct, smul_dotProduct,
    Matrix.add_mulVec, Matrix.smul_mulVec, dotProduct_add, dotProduct_smul, smul_eq_mul]
  exact le_of_eq (by ring)

/-- For `0 ≤ gamma` and `Σ ∈ markowitzCovUncertaintySet sigmaBar eta`,
`w ↦ robustMarkowitzKernel gamma (μ, Σ) w` is concave on any convex portfolio set `W`. -/
theorem concaveOn_robustMarkowitzKernel_right {n : ℕ} {gamma eta : ℝ} (hgamma : 0 ≤ gamma)
    {sigmaBar : Matrix (Fin n) (Fin n) ℝ} {mu : EuclideanSpace ℝ (Fin n)}
    {sigma : Matrix (Fin n) (Fin n) ℝ} (hsigma : sigma ∈ markowitzCovUncertaintySet sigmaBar eta)
    {W : Set (EuclideanSpace ℝ (Fin n))} (hW : Convex ℝ W) :
    ConcaveOn ℝ W (fun w ↦ robustMarkowitzKernel gamma (mu, sigma) w) := by
  refine ⟨hW, fun w₁ _ w₂ _ a b ha hb hab ↦ ?_⟩
  have hb' : b = 1 - a := by linarith
  have hpsd : 0 ≤ (w₁.ofLp - w₂.ofLp) ⬝ᵥ (sigma *ᵥ (w₁.ofLp - w₂.ofLp)) := by
    let v : Fin n →₀ ℝ := Finsupp.equivFunOnFinite.symm (w₁.ofLp - w₂.ofLp)
    have hv : ∀ i : Fin n, v i = w₁.ofLp i - w₂.ofLp i := fun i ↦
      congrFun (Finsupp.equivFunOnFinite.apply_symm_apply (w₁.ofLp - w₂.ofLp)) i
    have hpsd_f := hsigma.1.2 v
    rw [Finsupp.sum_fintype _ _ (fun _ ↦ by simp)] at hpsd_f
    have hpsd_eq :
        (∑ i : Fin n, v.sum fun j xj ↦ star (v i) * sigma i j * xj) =
          (w₁.ofLp - w₂.ofLp) ⬝ᵥ (sigma *ᵥ (w₁.ofLp - w₂.ofLp)) := by
      simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finsupp.sum_fintype _ _ (fun _ ↦ by simp)]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp only [hv, star_trivial, Pi.sub_apply]
      ring
    linarith
  have hsym : w₁.ofLp ⬝ᵥ (sigma *ᵥ w₂.ofLp) = w₂.ofLp ⬝ᵥ (sigma *ᵥ w₁.ofLp) := by
    calc w₁.ofLp ⬝ᵥ (sigma *ᵥ w₂.ofLp)
        = (sigmaᵀ *ᵥ w₁.ofLp) ⬝ᵥ w₂.ofLp := by
            rw [Matrix.dotProduct_mulVec, Matrix.mulVec_transpose]
      _ = (sigma *ᵥ w₁.ofLp) ⬝ᵥ w₂.ofLp := by
          rw [← Matrix.conjTranspose_eq_transpose_of_trivial, hsigma.1.1.eq]
      _ = w₂.ofLp ⬝ᵥ (sigma *ᵥ w₁.ofLp) := dotProduct_comm _ _
  have hquad_id :
      (a • w₁.ofLp + b • w₂.ofLp) ⬝ᵥ (sigma *ᵥ (a • w₁.ofLp + b • w₂.ofLp)) =
        a * (w₁.ofLp ⬝ᵥ (sigma *ᵥ w₁.ofLp)) + b * (w₂.ofLp ⬝ᵥ (sigma *ᵥ w₂.ofLp)) -
          a * b * ((w₁.ofLp - w₂.ofLp) ⬝ᵥ (sigma *ᵥ (w₁.ofLp - w₂.ofLp))) := by
    simp only [Matrix.mulVec_add, Matrix.mulVec_sub, Matrix.mulVec_smul, add_dotProduct,
      sub_dotProduct, dotProduct_add, dotProduct_sub, smul_dotProduct, dotProduct_smul,
      smul_eq_mul, hsym]
    rw [hb']; ring
  simp only [robustMarkowitzKernel_apply, WithLp.ofLp_add, WithLp.ofLp_smul, dotProduct_add,
    dotProduct_smul, smul_eq_mul, hquad_id]
  have hterm : 0 ≤ gamma * (a * b * ((w₁.ofLp - w₂.ofLp) ⬝ᵥ (sigma *ᵥ (w₁.ofLp - w₂.ofLp)))) :=
    mul_nonneg hgamma (mul_nonneg (mul_nonneg ha hb) hpsd)
  rw [hb'] at hterm ⊢
  linarith

end RobustMarkowitz

end Papers.arxiv_2305_15653
