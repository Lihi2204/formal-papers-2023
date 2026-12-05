module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Endre Csóka, András Pongrácz, "Finding
   cliques and dense subgraphs using edge queries", arXiv:2310.06826,
   https://arxiv.org/abs/2310.06826, DOI: https://doi.org/10.1016/j.disc.2026.115226. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Topology.Order.LocalExtr
public import Papers.arxiv_2310_06826.CriticalEdges
public import Papers.arxiv_2310_06826.Defs
public import Papers.arxiv_2310_06826.EntropyAndDensity

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Order.IntermediateValue

/-!
# Analytic Theory of the Dense-Subgraph Objective (`arXiv:2310.06826`, Section 4)

Complete calculus, convexity, stationary-point, and root-reduction theory under standard Lean
axioms for `denseRatio`, `denseObj`, `denseMOne`, `denseAlphaOne`, `denseAlphaTwo`, and
`denseAlphaZero` in Section 4 of Endre Csóka and András Pongrácz,
*Finding cliques and dense subgraphs using edge queries*
(`ECs_AP_cliques.tex`, `arXiv:2310.06826`,
DOI: `10.1016/j.disc.2026.115226`).

## Main declarations

- `Papers.arxiv_2310_06826.denseRatio_mem_Icc`,
  `Papers.arxiv_2310_06826.contDiffOn_denseRatio`:
  domain bounds `1 / 2 < 2 * η - 1 ≤ denseRatio γ₀ η α m ≤ η ≤ 1` and smoothness on `[0, α / 2]`.
- `Papers.arxiv_2310_06826.denseDeriv`, `Papers.arxiv_2310_06826.denseDeriv2`,
  `Papers.arxiv_2310_06826.denseDeriv3`,
  `Papers.arxiv_2310_06826.hasDerivAt_denseObj`,
  `Papers.arxiv_2310_06826.hasDerivAt_denseDeriv`,
  `Papers.arxiv_2310_06826.hasDerivAt_denseDeriv2`:
  first, second, and third derivatives of `denseObj` in `m`, noting the two display typos in
  `ECs_AP_cliques.tex` lines 933–936 (`3 α^4 n` for `3 α^4 η` and missing `1 / Real.log 2`).
- `Papers.arxiv_2310_06826.convexOn_denseDeriv`,
  `Papers.arxiv_2310_06826.strictConvexOn_denseDeriv`,
  `Papers.arxiv_2310_06826.ncard_denseStationarySet_le_two`,
  `Papers.arxiv_2310_06826.denseMOne_eq_of_isLocalMax`:
  convexity of `denseDeriv`, finiteness (`≤ 2` roots) of `denseStationarySet`, and
  characterization of interior maximizers via `denseMOne`.
- `Papers.arxiv_2310_06826.strictMonoOn_denseObj_alpha_of_nonneg`,
  `Papers.arxiv_2310_06826.denseAlphaTwo_eq`,
  `Papers.arxiv_2310_06826.denseAlphaZero_eta_one`,
  `Papers.arxiv_2310_06826.denseAlphaZero_delta_two`,
  `Papers.arxiv_2310_06826.denseAlphaZero_lt_two_div`,
  `Papers.arxiv_2310_06826.exists_denseObj_pos_of_denseAlphaZero_lt`:
  monotonicity in `α`, closed-form `α₂` and `η = 1` / `δ = 2` specializations, strict improvement
  over `2 / (1 - H(η))` for `δ < 2`, and positive-exponent extraction beyond `denseAlphaZero`.
-/

public section

namespace Papers.arxiv_2310_06826

open Filter Topology

/-! ### Domain Bounds, Identities, and Smoothness for `denseRatio` -/

private theorem denseRatio_eq_scaled (γ₀ η α m : ℝ) :
    denseRatio γ₀ η α m = (η * α ^ 2 - 4 * γ₀ * m ^ 2) / (α ^ 2 - 4 * γ₀ * m ^ 2) := by
  rw [denseRatio_def, ← mul_div_mul_left _ _ (by norm_num : (2 : ℝ) ≠ 0)]
  congr 1 <;> ring

/-- The non-critical edge count denominator `α ^ 2 / 2 - 2 * γ₀ * m ^ 2` lies in
`[α ^ 2 / 4, α ^ 2 / 2]` for `0 ≤ γ₀ ≤ 1 / 2`, `0 < α`, and `m ∈ [0, α / 2]`. -/
theorem denseDenom_mem_Icc {γ₀ α m : ℝ} (hγ₀ : 0 ≤ γ₀) (hγ₁ : γ₀ ≤ 1 / 2)
    (hα : 0 < α) (hm : m ∈ Set.Icc 0 (α / 2)) :
    α ^ 2 / 2 - 2 * γ₀ * m ^ 2 ∈ Set.Icc (α ^ 2 / 4) (α ^ 2 / 2) := by
  have hm_sq : m ^ 2 ≤ α ^ 2 / 4 := by nlinarith [hm.1, hm.2]
  have h1 : 0 ≤ 2 * γ₀ * m ^ 2 := by positivity
  have h2 : 2 * γ₀ * m ^ 2 ≤ α ^ 2 / 4 := by
    calc 2 * γ₀ * m ^ 2 ≤ 2 * (1 / 2) * (α ^ 2 / 4) := by gcongr
      _ = α ^ 2 / 4 := by ring
  exact ⟨by linarith, by linarith⟩

/-- Strict positivity of `α ^ 2 / 2 - 2 * γ₀ * m ^ 2` on `[0, α / 2]`. -/
theorem denseDenom_pos {γ₀ α m : ℝ} (hγ₀ : 0 ≤ γ₀) (hγ₁ : γ₀ ≤ 1 / 2)
    (hα : 0 < α) (hm : m ∈ Set.Icc 0 (α / 2)) :
    0 < α ^ 2 / 2 - 2 * γ₀ * m ^ 2 :=
  lt_of_lt_of_le (by positivity) (denseDenom_mem_Icc hγ₀ hγ₁ hα hm).1

/-- Scaled denominator `α ^ 2 - 4 * γ₀ * m ^ 2` lies in `[α ^ 2 / 2, α ^ 2]` on `[0, α / 2]`. -/
theorem two_mul_denseDenom_mem_Icc {γ₀ α m : ℝ} (hγ₀ : 0 ≤ γ₀) (hγ₁ : γ₀ ≤ 1 / 2)
    (hα : 0 < α) (hm : m ∈ Set.Icc 0 (α / 2)) :
    α ^ 2 - 4 * γ₀ * m ^ 2 ∈ Set.Icc (α ^ 2 / 2) (α ^ 2) := by
  have h := denseDenom_mem_Icc hγ₀ hγ₁ hα hm
  exact ⟨by linarith [h.1], by linarith [h.2]⟩

/-- Scaled numerator `η * α ^ 2 - 4 * γ₀ * m ^ 2` is positive for `η > 3 / 4` on `[0, α / 2]`. -/
theorem two_mul_denseNumer_pos {γ₀ η α m : ℝ} (hγ₀ : 0 ≤ γ₀) (hγ₁ : γ₀ ≤ 1 / 2)
    (hη : 3 / 4 < η) (hα : 0 < α) (hm : m ∈ Set.Icc 0 (α / 2)) :
    0 < η * α ^ 2 - 4 * γ₀ * m ^ 2 := by
  have h := denseDenom_mem_Icc hγ₀ hγ₁ hα hm
  exact lt_of_lt_of_le (mul_pos (by linarith : 0 < η - 1 / 2) (sq_pos_of_pos hα))
    (by linarith [h.1])

/-- Complement formula `1 - denseRatio γ₀ η α m` when the denominator is nonzero. -/
theorem one_sub_denseRatio {γ₀ η α m : ℝ} (hd : α ^ 2 / 2 - 2 * γ₀ * m ^ 2 ≠ 0) :
    1 - denseRatio γ₀ η α m = (1 - η) * (α ^ 2 / 2) / (α ^ 2 / 2 - 2 * γ₀ * m ^ 2) := by
  rw [denseRatio_def, one_sub_div hd]; congr 1; ring

/-- Gap formula `η - denseRatio γ₀ η α m` when the denominator is nonzero. -/
theorem eta_sub_denseRatio {γ₀ η α m : ℝ} (hd : α ^ 2 / 2 - 2 * γ₀ * m ^ 2 ≠ 0) :
    η - denseRatio γ₀ η α m = (1 - η) * (2 * γ₀ * m ^ 2) / (α ^ 2 / 2 - 2 * γ₀ * m ^ 2) := by
  refine mul_left_cancel₀ hd ?_
  rw [mul_sub, denseRatio_def, mul_div_cancel₀ _ hd, mul_div_cancel₀ _ hd]; ring

/-- Endpoint value `denseRatio γ₀ η α 0 = η` for `α ≠ 0`. -/
@[simp]
theorem denseRatio_zero {γ₀ η α : ℝ} (hα : α ≠ 0) : denseRatio γ₀ η α 0 = η := by
  have hd : α ^ 2 / 2 ≠ 0 := by positivity
  rw [denseRatio_def]; simp; field_simp

/-- Endpoint value `denseRatio γ₀ η α (α / 2) = (η - γ₀) / (1 - γ₀)` for `α ≠ 0`, `γ₀ ≠ 1`. -/
theorem denseRatio_half {γ₀ η α : ℝ} (hα : α ≠ 0) (hγ : γ₀ ≠ 1) :
    denseRatio γ₀ η α (α / 2) = (η - γ₀) / (1 - γ₀) := by
  have h1 : 1 - γ₀ ≠ 0 := sub_ne_zero.mpr hγ.symm
  rw [denseRatio_def, show α ^ 2 / 2 - 2 * γ₀ * (α / 2) ^ 2 = (1 - γ₀) * α ^ 2 / 2 by ring,
    show η * α ^ 2 / 2 - 2 * γ₀ * (α / 2) ^ 2 = (η - γ₀) * α ^ 2 / 2 by ring]
  field_simp

/-- At `η = 1`, `denseRatio γ₀ 1 α m = 1` on `[0, α / 2]`. -/
theorem denseRatio_eta_one {γ₀ α m : ℝ} (hγ₀ : 0 ≤ γ₀) (hγ₁ : γ₀ ≤ 1 / 2)
    (hα : 0 < α) (hm : m ∈ Set.Icc 0 (α / 2)) :
    denseRatio γ₀ 1 α m = 1 := by
  rw [denseRatio_def, one_mul, div_self (denseDenom_pos hγ₀ hγ₁ hα hm).ne']

/-- Range enclosure `denseRatio γ₀ η α m ∈ [2 * η - 1, η]` on `[0, α / 2]`. -/
theorem denseRatio_mem_Icc {γ₀ η α m : ℝ} (hγ₀ : 0 ≤ γ₀) (hγ₁ : γ₀ ≤ 1 / 2)
    (hη : η ∈ Set.Ioc (3 / 4) 1) (hα : 0 < α) (hm : m ∈ Set.Icc 0 (α / 2)) :
    denseRatio γ₀ η α m ∈ Set.Icc (2 * η - 1) η := by
  have hd := denseDenom_mem_Icc hγ₀ hγ₁ hα hm
  have hdpos : 0 < α ^ 2 / 2 - 2 * γ₀ * m ^ 2 := lt_of_lt_of_le (by positivity) hd.1
  have hsub := one_sub_denseRatio (η := η) hdpos.ne'
  have hnum : 0 ≤ (1 - η) * (α ^ 2 / 2) := mul_nonneg (sub_nonneg.mpr hη.2) (by positivity)
  have hlo := div_le_div_of_nonneg_left hnum hdpos hd.2
  have hhi := div_le_div_of_nonneg_left hnum (by positivity : 0 < α ^ 2 / 4) hd.1
  have hlo' : 1 - η ≤ 1 - denseRatio γ₀ η α m := by
    rw [hsub]; refine le_trans ?_ hlo; field_simp; rfl
  have hhi' : 1 - denseRatio γ₀ η α m ≤ 2 * (1 - η) := by
    rw [hsub]; refine le_trans hhi ?_; field_simp; ring_nf; rfl
  exact ⟨by linarith, by linarith⟩

/-- Strict lower bound `1 / 2 < denseRatio γ₀ η α m` on `[0, α / 2]` for `η ∈ (3 / 4, 1]`. -/
theorem half_lt_denseRatio {γ₀ η α m : ℝ} (hγ₀ : 0 ≤ γ₀) (hγ₁ : γ₀ ≤ 1 / 2)
    (hη : η ∈ Set.Ioc (3 / 4) 1) (hα : 0 < α) (hm : m ∈ Set.Icc 0 (α / 2)) :
    1 / 2 < denseRatio γ₀ η α m :=
  lt_of_lt_of_le (by linarith [hη.1]) (denseRatio_mem_Icc hγ₀ hγ₁ hη hα hm).1

/-- Upper bound `denseRatio γ₀ η α m ≤ 1` on `[0, α / 2]` for `η ∈ (3 / 4, 1]`. -/
theorem denseRatio_le_one {γ₀ η α m : ℝ} (hγ₀ : 0 ≤ γ₀) (hγ₁ : γ₀ ≤ 1 / 2)
    (hη : η ∈ Set.Ioc (3 / 4) 1) (hα : 0 < α) (hm : m ∈ Set.Icc 0 (α / 2)) :
    denseRatio γ₀ η α m ≤ 1 :=
  (denseRatio_mem_Icc hγ₀ hγ₁ hη hα hm).2.trans hη.2

/-- Open unit-interval membership `denseRatio γ₀ η α m ∈ (1 / 2, 1)` when `η ∈ (3 / 4, 1)`. -/
theorem denseRatio_mem_Ioo {γ₀ η α m : ℝ} (hγ₀ : 0 ≤ γ₀) (hγ₁ : γ₀ ≤ 1 / 2)
    (hη : η ∈ Set.Ioo (3 / 4) 1) (hα : 0 < α) (hm : m ∈ Set.Icc 0 (α / 2)) :
    denseRatio γ₀ η α m ∈ Set.Ioo (1 / 2) 1 :=
  ⟨half_lt_denseRatio hγ₀ hγ₁ ⟨hη.1, hη.2.le⟩ hα hm,
    lt_of_le_of_lt (denseRatio_mem_Icc hγ₀ hγ₁ ⟨hη.1, hη.2.le⟩ hα hm).2 hη.2⟩

/-- Smoothness (`C^n` for every `n : WithTop ℕ∞`) of `denseRatio γ₀ η α` on `[0, α / 2]`. -/
theorem contDiffOn_denseRatio {γ₀ η α : ℝ} (hγ₀ : 0 ≤ γ₀) (hγ₁ : γ₀ ≤ 1 / 2)
    (hα : 0 < α) (n : WithTop ℕ∞) :
    ContDiffOn ℝ n (denseRatio γ₀ η α) (Set.Icc 0 (α / 2)) := by
  rw [show denseRatio γ₀ η α =
      (fun m ↦ η * α ^ 2 / 2 - 2 * γ₀ * m ^ 2) / (fun m ↦ α ^ 2 / 2 - 2 * γ₀ * m ^ 2) from
    funext fun m ↦ denseRatio_def γ₀ η α m]
  exact (contDiffOn_const.sub (contDiffOn_const.mul (contDiffOn_id.pow 2))).div
    (contDiffOn_const.sub (contDiffOn_const.mul (contDiffOn_id.pow 2)))
    fun _ hm ↦ (denseDenom_pos hγ₀ hγ₁ hα hm).ne'

/-- Continuity of `m ↦ denseRatio γ₀ η α m` on `[0, α / 2]`. -/
theorem continuousOn_denseRatio {γ₀ η α : ℝ} (hγ₀ : 0 ≤ γ₀) (hγ₁ : γ₀ ≤ 1 / 2) (hα : 0 < α) :
    ContinuousOn (denseRatio γ₀ η α) (Set.Icc 0 (α / 2)) :=
  (contDiffOn_denseRatio hγ₀ hγ₁ hα 0).continuousOn

/-- Continuity of `m ↦ denseObj δ ℓ η α m` on `[0, α / 2]`. -/
theorem continuousOn_denseObj {δ η α : ℝ} {ℓ : ℕ∞} (hα : 0 < α) :
    ContinuousOn (denseObj δ ℓ η α) (Set.Icc 0 (α / 2)) := by
  rw [show denseObj δ ℓ η α = fun m ↦ (α ^ 2 / 2 - 2 * gamma ℓ * m ^ 2) *
      (1 - binEntropyTwo (denseRatio (gamma ℓ) η α m)) - α + (2 - δ) * m from
    funext fun m ↦ denseObj_def δ ℓ η α m]
  have hp := continuousOn_denseRatio (η := η) (gamma_nonneg ℓ) (gamma_le_half ℓ) hα
  exact (((continuousOn_const.sub (continuousOn_const.mul (continuousOn_pow 2))).mul
    (continuousOn_const.sub (continuous_binEntropyTwo.comp_continuousOn hp))).sub
    (continuousOn_const (c := α))).add (continuousOn_const.mul continuousOn_id)

/-! ### First, Second, and Third Derivatives of `denseObj` in `m` -/

/-- First derivative of `denseObj δ ℓ η α` with respect to `m`:
`-4 * gamma ℓ * m * (1 + Real.logb 2 (denseRatio (gamma ℓ) η α m)) + (2 - δ)`. -/
noncomputable def denseDeriv (δ : ℝ) (ℓ : ℕ∞) (η α m : ℝ) : ℝ :=
  -4 * gamma ℓ * m * (1 + Real.logb 2 (denseRatio (gamma ℓ) η α m)) + (2 - δ)

theorem denseDeriv_def (δ : ℝ) (ℓ : ℕ∞) (η α : ℝ) :
    denseDeriv δ ℓ η α = fun m ↦
      -4 * gamma ℓ * m * (1 + Real.logb 2 (denseRatio (gamma ℓ) η α m)) + (2 - δ) := by rfl

@[simp]
theorem denseDeriv_apply (δ : ℝ) (ℓ : ℕ∞) (η α m : ℝ) :
    denseDeriv δ ℓ η α m =
      -4 * gamma ℓ * m * (1 + Real.logb 2 (denseRatio (gamma ℓ) η α m)) + (2 - δ) := by rfl

/-- Second derivative of `denseObj δ ℓ η α` with respect to `m`. -/
noncomputable def denseDeriv2 (ℓ : ℕ∞) (η α m : ℝ) : ℝ :=
  -4 * gamma ℓ * (1 + Real.logb 2 (denseRatio (gamma ℓ) η α m)) +
    32 * α ^ 2 * gamma ℓ ^ 2 * (1 - η) * m ^ 2 /
      (Real.log 2 * (α ^ 2 - 4 * gamma ℓ * m ^ 2) * (η * α ^ 2 - 4 * gamma ℓ * m ^ 2))

theorem denseDeriv2_def (ℓ : ℕ∞) (η α : ℝ) :
    denseDeriv2 ℓ η α = fun m ↦
      -4 * gamma ℓ * (1 + Real.logb 2 (denseRatio (gamma ℓ) η α m)) +
        32 * α ^ 2 * gamma ℓ ^ 2 * (1 - η) * m ^ 2 /
          (Real.log 2 * (α ^ 2 - 4 * gamma ℓ * m ^ 2) * (η * α ^ 2 - 4 * gamma ℓ * m ^ 2)) := by
  rfl

@[simp]
theorem denseDeriv2_apply (ℓ : ℕ∞) (η α m : ℝ) :
    denseDeriv2 ℓ η α m =
      -4 * gamma ℓ * (1 + Real.logb 2 (denseRatio (gamma ℓ) η α m)) +
        32 * α ^ 2 * gamma ℓ ^ 2 * (1 - η) * m ^ 2 /
          (Real.log 2 * (α ^ 2 - 4 * gamma ℓ * m ^ 2) * (η * α ^ 2 - 4 * gamma ℓ * m ^ 2)) := by
  rfl

/-- Third derivative of `denseObj δ ℓ η α` with respect to `m` (correcting the two display typos
in `ECs_AP_cliques.tex` lines 933–936, namely `3 α^4 n` for `3 α^4 η` and the omitted factor
`1 / Real.log 2` from base-2 logarithms). -/
noncomputable def denseDeriv3 (ℓ : ℕ∞) (η α m : ℝ) : ℝ :=
  32 * α ^ 2 * gamma ℓ ^ 2 * m * (1 - η) *
    (3 * η * α ^ 4 - 4 * α ^ 2 * gamma ℓ * m ^ 2 * (1 + η) - 16 * gamma ℓ ^ 2 * m ^ 4) /
    (Real.log 2 * (α ^ 2 - 4 * gamma ℓ * m ^ 2) ^ 2 * (η * α ^ 2 - 4 * gamma ℓ * m ^ 2) ^ 2)

theorem denseDeriv3_def (ℓ : ℕ∞) (η α : ℝ) :
    denseDeriv3 ℓ η α = fun m ↦
      32 * α ^ 2 * gamma ℓ ^ 2 * m * (1 - η) *
        (3 * η * α ^ 4 - 4 * α ^ 2 * gamma ℓ * m ^ 2 * (1 + η) - 16 * gamma ℓ ^ 2 * m ^ 4) /
        (Real.log 2 * (α ^ 2 - 4 * gamma ℓ * m ^ 2) ^ 2 *
          (η * α ^ 2 - 4 * gamma ℓ * m ^ 2) ^ 2) := by rfl

@[simp]
theorem denseDeriv3_apply (ℓ : ℕ∞) (η α m : ℝ) :
    denseDeriv3 ℓ η α m =
      32 * α ^ 2 * gamma ℓ ^ 2 * m * (1 - η) *
        (3 * η * α ^ 4 - 4 * α ^ 2 * gamma ℓ * m ^ 2 * (1 + η) - 16 * gamma ℓ ^ 2 * m ^ 4) /
        (Real.log 2 * (α ^ 2 - 4 * gamma ℓ * m ^ 2) ^ 2 *
          (η * α ^ 2 - 4 * gamma ℓ * m ^ 2) ^ 2) := by rfl

private theorem hasDerivAt_denseRatio {γ₀ η α m : ℝ} (hγ₀ : 0 ≤ γ₀) (hγ₁ : γ₀ ≤ 1 / 2)
    (hα : 0 < α) (hm : m ∈ Set.Icc 0 (α / 2)) :
    HasDerivAt (denseRatio γ₀ η α)
      (-8 * γ₀ * m * (1 - η) * α ^ 2 / (α ^ 2 - 4 * γ₀ * m ^ 2) ^ 2) m := by
  have hden2 : α ^ 2 - 4 * γ₀ * m ^ 2 ≠ 0 := by linarith [denseDenom_pos hγ₀ hγ₁ hα hm]
  have hnum : HasDerivAt (fun x : ℝ ↦ η * α ^ 2 - 4 * γ₀ * x ^ 2) (-8 * γ₀ * m) m :=
    ((hasDerivAt_const m (η * α ^ 2)).fun_sub
      ((hasDerivAt_pow 2 m).const_mul (4 * γ₀))).congr_deriv (by ring)
  have hden : HasDerivAt (fun x : ℝ ↦ α ^ 2 - 4 * γ₀ * x ^ 2) (-8 * γ₀ * m) m :=
    ((hasDerivAt_const m (α ^ 2)).fun_sub
      ((hasDerivAt_pow 2 m).const_mul (4 * γ₀))).congr_deriv (by ring)
  rw [show denseRatio γ₀ η α = fun x ↦ (η * α ^ 2 - 4 * γ₀ * x ^ 2) / (α ^ 2 - 4 * γ₀ * x ^ 2)
    from funext fun x ↦ denseRatio_eq_scaled γ₀ η α x]
  refine (hnum.fun_div hden hden2).congr_deriv ?_
  congr 1; ring

/-- Exact first derivative of `denseObj δ ℓ η α` at `m ∈ [0, α / 2]` for `η ∈ (3 / 4, 1]`. -/
theorem hasDerivAt_denseObj {δ η α m : ℝ} {ℓ : ℕ∞} (hη : η ∈ Set.Ioc (3 / 4) 1)
    (hα : 0 < α) (hm : m ∈ Set.Icc 0 (α / 2)) :
    HasDerivAt (denseObj δ ℓ η α) (denseDeriv δ ℓ η α m) m := by
  have hγ₀ := gamma_nonneg ℓ
  have hγ₁ := gamma_le_half ℓ
  have hdpos := denseDenom_pos hγ₀ hγ₁ hα hm
  have hu : HasDerivAt (fun x : ℝ ↦ α ^ 2 / 2 - 2 * gamma ℓ * x ^ 2) (-4 * gamma ℓ * m) m :=
    ((hasDerivAt_const m (α ^ 2 / 2)).fun_sub
      ((hasDerivAt_pow 2 m).const_mul (2 * gamma ℓ))).congr_deriv (by ring)
  have hlin : HasDerivAt (fun x : ℝ ↦ (2 - δ) * x) (2 - δ) m :=
    ((hasDerivAt_id' m).const_mul (2 - δ)).congr_deriv (by ring)
  rcases eq_or_lt_of_le hη.2 with rfl | hη_lt
  · have hcont : ContinuousAt (fun x : ℝ ↦ α ^ 2 / 2 - 2 * gamma ℓ * x ^ 2) m :=
      (continuous_const.sub (continuous_const.mul (continuous_pow 2))).continuousAt
    have hev : ∀ᶠ x in 𝓝 m,
        denseObj δ ℓ 1 α x = α ^ 2 / 2 - 2 * gamma ℓ * x ^ 2 - α + (2 - δ) * x := by
      filter_upwards [hcont.eventually (Ioi_mem_nhds hdpos)] with x hx
      have hrat : denseRatio (gamma ℓ) 1 α x = 1 := by
        rw [denseRatio_def, one_mul, div_self hx.ne']
      simp only [denseObj_def, hrat, binEntropyTwo_one, sub_zero, mul_one]
    have hpoly : HasDerivAt (fun x : ℝ ↦ α ^ 2 / 2 - 2 * gamma ℓ * x ^ 2 - α + (2 - δ) * x)
        (-4 * gamma ℓ * m + (2 - δ)) m :=
      ((hu.fun_sub (hasDerivAt_const m α)).fun_add hlin).congr_deriv (by ring)
    refine (hpoly.congr_of_eventuallyEq hev).congr_deriv ?_
    rw [denseDeriv_apply, denseRatio_eta_one hγ₀ hγ₁ hα hm, Real.logb_one]; ring
  · have hp := denseRatio_mem_Ioo hγ₀ hγ₁ ⟨hη.1, hη_lt⟩ hα hm
    have hcomp := (hasDerivAt_binEntropyTwo (by linarith [hp.1]) (by linarith [hp.2])).comp m
      (hasDerivAt_denseRatio (η := η) hγ₀ hγ₁ hα hm)
    rw [Function.comp_def] at hcomp
    have hH := hcomp.const_sub 1
    have hprod := ((hu.fun_mul hH).fun_sub (hasDerivAt_const m α)).fun_add hlin
    rw [show (fun x ↦ (α ^ 2 / 2 - 2 * gamma ℓ * x ^ 2) *
        (1 - binEntropyTwo (denseRatio (gamma ℓ) η α x)) - α + (2 - δ) * x) =
        denseObj δ ℓ η α from funext fun x ↦ (denseObj_def δ ℓ η α x).symm] at hprod
    refine hprod.congr_deriv ?_
    set D : ℝ := α ^ 2 - 4 * gamma ℓ * m ^ 2
    have hden2 : D ≠ 0 := by dsimp [D]; linarith
    have h1mp : (1 - η) * α ^ 2 / D = 1 - denseRatio (gamma ℓ) η α m := by
      rw [denseRatio_eq_scaled, one_sub_div hden2]; dsimp [D]; congr 1; ring
    have halg : (α ^ 2 / 2 - 2 * gamma ℓ * m ^ 2) *
        -((Real.logb 2 (1 - denseRatio (gamma ℓ) η α m) -
            Real.logb 2 (denseRatio (gamma ℓ) η α m)) *
          (-8 * gamma ℓ * m * (1 - η) * α ^ 2 / D ^ 2)) =
        4 * gamma ℓ * m * (1 - denseRatio (gamma ℓ) η α m) *
          (Real.logb 2 (1 - denseRatio (gamma ℓ) η α m) -
            Real.logb 2 (denseRatio (gamma ℓ) η α m)) := by
      rw [← h1mp, show α ^ 2 / 2 - 2 * gamma ℓ * m ^ 2 = D / 2 by dsimp [D]; ring]
      field_simp [hden2]; ring
    rw [denseDeriv_apply, halg, binEntropyTwo_eq_logb]; ring

/-- Exact second derivative of `denseObj δ ℓ η α` at `m ∈ [0, α / 2]` for `η ∈ (3 / 4, 1]`. -/
theorem hasDerivAt_denseDeriv {δ η α m : ℝ} {ℓ : ℕ∞} (hη : η ∈ Set.Ioc (3 / 4) 1)
    (hα : 0 < α) (hm : m ∈ Set.Icc 0 (α / 2)) :
    HasDerivAt (denseDeriv δ ℓ η α) (denseDeriv2 ℓ η α m) m := by
  have hγ₀ := gamma_nonneg ℓ; have hγ₁ := gamma_le_half ℓ
  have hp_pos : 0 < denseRatio (gamma ℓ) η α m :=
    lt_trans (by norm_num) (half_lt_denseRatio hγ₀ hγ₁ hη hα hm)
  have hcomp := (Real.hasDerivAt_log hp_pos.ne').comp m
    (hasDerivAt_denseRatio (η := η) hγ₀ hγ₁ hα hm)
  rw [Function.comp_def] at hcomp
  have hlog := (hcomp.div_const (Real.log 2)).const_add 1
  have hlin : HasDerivAt (fun x : ℝ ↦ -4 * gamma ℓ * x) (-4 * gamma ℓ) m :=
    ((hasDerivAt_id' m).const_mul (-4 * gamma ℓ)).congr_deriv (by ring)
  have htot := (hlin.fun_mul hlog).fun_add (hasDerivAt_const m (2 - δ))
  change HasDerivAt (denseDeriv δ ℓ η α) _ m at htot
  refine htot.congr_deriv ?_
  rw [denseDeriv2_apply, denseRatio_eq_scaled]
  set D : ℝ := α ^ 2 - 4 * gamma ℓ * m ^ 2
  set N : ℝ := η * α ^ 2 - 4 * gamma ℓ * m ^ 2
  have hden2 : D ≠ 0 := by dsimp [D]; linarith [denseDenom_pos hγ₀ hγ₁ hα hm]
  have hnum2 : N ≠ 0 := (two_mul_denseNumer_pos hγ₀ hγ₁ hη.1 hα hm).ne'
  have hlog2 : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
  simp only [Real.logb]
  field_simp [hden2, hnum2, hlog2]; ring

/-- Exact third derivative of `denseObj δ ℓ η α` at `m ∈ [0, α / 2]` for `η ∈ (3 / 4, 1]`. Note
the two display typos in `ECs_AP_cliques.tex` lines 933–936 (`3 α^4 n` for `3 α^4 η` and missing
`1 / Real.log 2`). -/
theorem hasDerivAt_denseDeriv2 {η α m : ℝ} {ℓ : ℕ∞} (hη : η ∈ Set.Ioc (3 / 4) 1)
    (hα : 0 < α) (hm : m ∈ Set.Icc 0 (α / 2)) :
    HasDerivAt (denseDeriv2 ℓ η α) (denseDeriv3 ℓ η α m) m := by
  have hγ₀ := gamma_nonneg ℓ; have hγ₁ := gamma_le_half ℓ
  have hp_pos : 0 < denseRatio (gamma ℓ) η α m :=
    lt_trans (by norm_num) (half_lt_denseRatio hγ₀ hγ₁ hη hα hm)
  have hden2 : α ^ 2 - 4 * gamma ℓ * m ^ 2 ≠ 0 := by linarith [denseDenom_pos hγ₀ hγ₁ hα hm]
  have hnum2 : η * α ^ 2 - 4 * gamma ℓ * m ^ 2 ≠ 0 :=
    (two_mul_denseNumer_pos hγ₀ hγ₁ hη.1 hα hm).ne'
  have hlog2 : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
  have hcomp := (Real.hasDerivAt_log hp_pos.ne').comp m
    (hasDerivAt_denseRatio (η := η) hγ₀ hγ₁ hα hm)
  rw [Function.comp_def] at hcomp
  have h1 := ((hcomp.div_const (Real.log 2)).const_add 1).const_mul (-4 * gamma ℓ)
  have hA : HasDerivAt (fun x : ℝ ↦ α ^ 2 - 4 * gamma ℓ * x ^ 2) (-8 * gamma ℓ * m) m :=
    ((hasDerivAt_const m (α ^ 2)).fun_sub
      ((hasDerivAt_pow 2 m).const_mul (4 * gamma ℓ))).congr_deriv (by ring)
  have hB : HasDerivAt (fun x : ℝ ↦ η * α ^ 2 - 4 * gamma ℓ * x ^ 2) (-8 * gamma ℓ * m) m :=
    ((hasDerivAt_const m (η * α ^ 2)).fun_sub
      ((hasDerivAt_pow 2 m).const_mul (4 * gamma ℓ))).congr_deriv (by ring)
  have hD := (hA.const_mul (Real.log 2)).fun_mul hB
  have hN : HasDerivAt (fun x : ℝ ↦ 32 * α ^ 2 * gamma ℓ ^ 2 * (1 - η) * x ^ 2)
      (32 * α ^ 2 * gamma ℓ ^ 2 * (1 - η) * (2 * m)) m :=
    ((hasDerivAt_pow 2 m).const_mul (32 * α ^ 2 * gamma ℓ ^ 2 * (1 - η))).congr_deriv (by ring)
  have htot := h1.fun_add (hN.fun_div hD (mul_ne_zero (mul_ne_zero hlog2 hden2) hnum2))
  change HasDerivAt (denseDeriv2 ℓ η α) _ m at htot
  refine htot.congr_deriv ?_
  rw [denseDeriv3_apply, denseRatio_eq_scaled]
  set D : ℝ := α ^ 2 - 4 * gamma ℓ * m ^ 2
  set N : ℝ := η * α ^ 2 - 4 * gamma ℓ * m ^ 2
  field_simp [hden2, hnum2, hlog2]; ring

/-- Polynomial factor bound (`ECs_AP_cliques.tex` line 936):
`3 * η * α ^ 4 - 4 * α ^ 2 * γ * m ^ 2 * (1 + η) - 16 * γ ^ 2 * m ^ 4 ≥ (10 * η - 3) * α ^ 4 / 4`.
-/
theorem denseDeriv3_poly_ge {η α m : ℝ} {ℓ : ℕ∞} (hη : 0 ≤ η) (hα : 0 ≤ α)
    (hm : m ∈ Set.Icc 0 (α / 2)) :
    (10 * η - 3) * α ^ 4 / 4 ≤
      3 * η * α ^ 4 - 4 * α ^ 2 * gamma ℓ * m ^ 2 * (1 + η) - 16 * gamma ℓ ^ 2 * m ^ 4 := by
  have hγ₀ := gamma_nonneg ℓ; have hγ₁ := gamma_le_half ℓ
  have hm_sq : m ^ 2 ≤ α ^ 2 / 4 := by nlinarith [hm.1, hm.2]
  set t : ℝ := 4 * gamma ℓ * m ^ 2
  have ht0 : 0 ≤ t := by positivity
  have ht1 : t ≤ α ^ 2 / 2 := by
    dsimp [t]
    calc 4 * gamma ℓ * m ^ 2 ≤ 4 * (1 / 2) * (α ^ 2 / 4) := by gcongr
      _ = α ^ 2 / 2 := by ring
  have ht_sq : t ^ 2 ≤ α ^ 4 / 4 := by
    calc t ^ 2 ≤ (α ^ 2 / 2) ^ 2 := by gcongr
      _ = α ^ 4 / 4 := by ring
  have hlin : α ^ 2 * (1 + η) * t ≤ α ^ 2 * (1 + η) * (α ^ 2 / 2) := by gcongr
  rw [show 3 * η * α ^ 4 - 4 * α ^ 2 * gamma ℓ * m ^ 2 * (1 + η) - 16 * gamma ℓ ^ 2 * m ^ 4 =
    3 * η * α ^ 4 - α ^ 2 * (1 + η) * t - t ^ 2 by dsimp [t]; ring]
  linarith

/-- Strict positivity of `denseDeriv3` on `(0, α / 2]` when `0 < gamma ℓ`, `η ∈ (3 / 4, 1)`, and
`0 < α`. -/
theorem denseDeriv3_pos {η α m : ℝ} {ℓ : ℕ∞} (hγ : 0 < gamma ℓ) (hη : η ∈ Set.Ioo (3 / 4) 1)
    (hα : 0 < α) (hm : m ∈ Set.Ioc 0 (α / 2)) :
    0 < denseDeriv3 ℓ η α m := by
  have hm_cc : m ∈ Set.Icc 0 (α / 2) := ⟨hm.1.le, hm.2⟩
  have hpoly : 0 < 3 * η * α ^ 4 - 4 * α ^ 2 * gamma ℓ * m ^ 2 * (1 + η) -
      16 * gamma ℓ ^ 2 * m ^ 4 := lt_of_lt_of_le
    (mul_pos (mul_pos (by linarith [hη.1]) (pow_pos hα 4)) (by norm_num))
    (denseDeriv3_poly_ge (by linarith [hη.1]) hα.le hm_cc)
  have h1η : 0 < 1 - η := sub_pos.mpr hη.2
  have hden2 : α ^ 2 - 4 * gamma ℓ * m ^ 2 ≠ 0 := by
    linarith [denseDenom_pos (gamma_nonneg ℓ) (gamma_le_half ℓ) hα hm_cc]
  have hnum2 : η * α ^ 2 - 4 * gamma ℓ * m ^ 2 ≠ 0 :=
    (two_mul_denseNumer_pos (gamma_nonneg ℓ) (gamma_le_half ℓ) hη.1 hα hm_cc).ne'
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hm_pos : 0 < m := hm.1
  rw [denseDeriv3_apply]; positivity

/-! ### Convexity of `denseDeriv`, Stationary Set Bounds, and Interior Maximizers -/

/-- When `η = 1`, `denseDeriv δ ℓ 1 α` equals `-4 * gamma ℓ * m + (2 - δ)` on `[0, α / 2]`. -/
theorem eqOn_denseDeriv_eta_one {δ α : ℝ} {ℓ : ℕ∞} (hα : 0 < α) :
    Set.EqOn (denseDeriv δ ℓ 1 α) (fun m ↦ -4 * gamma ℓ * m + (2 - δ)) (Set.Icc 0 (α / 2)) := by
  intro m hm
  rw [denseDeriv_apply, denseRatio_eta_one (gamma_nonneg ℓ) (gamma_le_half ℓ) hα hm,
    Real.logb_one]
  ring

/-- When `gamma ℓ = 0`, `denseDeriv δ ℓ η α` is constantly `2 - δ`. -/
theorem denseDeriv_of_gamma_eq_zero {δ η α m : ℝ} {ℓ : ℕ∞} (hγ : gamma ℓ = 0) :
    denseDeriv δ ℓ η α m = 2 - δ := by
  simp [denseDeriv_apply, hγ]

/-- Continuity of `m ↦ denseDeriv δ ℓ η α m` on `[0, α / 2]` for `η ∈ (3 / 4, 1]` and `0 < α`. -/
theorem continuousOn_denseDeriv {δ η α : ℝ} {ℓ : ℕ∞} (hη : η ∈ Set.Ioc (3 / 4) 1) (hα : 0 < α) :
    ContinuousOn (denseDeriv δ ℓ η α) (Set.Icc 0 (α / 2)) :=
  fun _ hm ↦ (hasDerivAt_denseDeriv hη hα hm).continuousAt.continuousWithinAt

/-- Strict convexity of `denseDeriv δ ℓ η α` on `[0, α / 2]` when `0 < gamma ℓ`,
`η ∈ (3 / 4, 1)`, and `0 < α`. -/
theorem strictConvexOn_denseDeriv {δ η α : ℝ} {ℓ : ℕ∞} (hγ : 0 < gamma ℓ)
    (hη : η ∈ Set.Ioo (3 / 4) 1) (hα : 0 < α) :
    StrictConvexOn ℝ (Set.Icc 0 (α / 2)) (denseDeriv δ ℓ η α) := by
  have hη' : η ∈ Set.Ioc (3 / 4) 1 := ⟨hη.1, hη.2.le⟩
  have hmono2 : StrictMonoOn (denseDeriv2 ℓ η α) (Set.Icc 0 (α / 2)) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc 0 (α / 2))
      (fun _ hm ↦ (hasDerivAt_denseDeriv2 hη' hα hm).continuousAt.continuousWithinAt) fun m hm ↦ ?_
    rw [interior_Icc] at hm
    rw [(hasDerivAt_denseDeriv2 hη' hα ⟨hm.1.le, hm.2.le⟩).deriv]
    exact denseDeriv3_pos hγ hη hα ⟨hm.1, hm.2.le⟩
  refine StrictMonoOn.strictConvexOn_of_deriv (convex_Icc 0 (α / 2))
    (continuousOn_denseDeriv hη' hα) ?_
  rw [interior_Icc]
  intro x hx y hy hxy
  rw [(hasDerivAt_denseDeriv hη' hα ⟨hx.1.le, hx.2.le⟩).deriv,
    (hasDerivAt_denseDeriv hη' hα ⟨hy.1.le, hy.2.le⟩).deriv]
  exact hmono2 ⟨hx.1.le, hx.2.le⟩ ⟨hy.1.le, hy.2.le⟩ hxy

/-- Convexity of `denseDeriv δ ℓ η α` on `[0, α / 2]` for `η ∈ (3 / 4, 1]` and `0 < α`. -/
theorem convexOn_denseDeriv {δ η α : ℝ} {ℓ : ℕ∞} (hη : η ∈ Set.Ioc (3 / 4) 1) (hα : 0 < α) :
    ConvexOn ℝ (Set.Icc 0 (α / 2)) (denseDeriv δ ℓ η α) := by
  rcases eq_or_lt_of_le (gamma_nonneg ℓ) with hγ0 | hγpos
  · exact (convexOn_const (2 - δ) (convex_Icc 0 (α / 2))).congr
      (fun _ _ ↦ (denseDeriv_of_gamma_eq_zero hγ0.symm).symm)
  · rcases eq_or_lt_of_le hη.2 with rfl | hηlt
    · refine ConvexOn.congr ⟨convex_Icc 0 (α / 2), fun x _ y _ a b _ _ hab ↦ ?_⟩
        (eqOn_denseDeriv_eta_one hα).symm
      simp only [smul_eq_mul]
      rw [show a * (-4 * gamma ℓ * x + (2 - δ)) + b * (-4 * gamma ℓ * y + (2 - δ)) =
        -4 * gamma ℓ * (a * x + b * y) + (a + b) * (2 - δ) by ring, hab, one_mul]
    · exact (strictConvexOn_denseDeriv hγpos ⟨hη.1, hηlt⟩ hα).convexOn

/-- Characterization
`m ∈ denseStationarySet δ ℓ η α ↔ m ∈ [0, α / 2] ∧ denseDeriv δ ℓ η α m = 0`. -/
theorem mem_denseStationarySet_iff_denseDeriv_eq_zero {δ η α m : ℝ} {ℓ : ℕ∞} :
    m ∈ denseStationarySet δ ℓ η α ↔ m ∈ Set.Icc 0 (α / 2) ∧ denseDeriv δ ℓ η α m = 0 := by
  rw [mem_denseStationarySet_iff, denseDeriv_apply]
  constructor <;> rintro ⟨hm, heq⟩ <;> exact ⟨hm, by linarith⟩

/-- Boundedness below of `denseStationarySet δ ℓ η α`. -/
theorem bddBelow_denseStationarySet (δ : ℝ) (ℓ : ℕ∞) (η α : ℝ) :
    BddBelow (denseStationarySet δ ℓ η α) :=
  ⟨0, fun _ hm ↦ ((mem_denseStationarySet_iff _ _ _ _ _).mp hm).1.1⟩

/-- Boundedness above of `denseStationarySet δ ℓ η α`. -/
theorem bddAbove_denseStationarySet (δ : ℝ) (ℓ : ℕ∞) (η α : ℝ) :
    BddAbove (denseStationarySet δ ℓ η α) :=
  ⟨α / 2, fun _ hm ↦ ((mem_denseStationarySet_iff _ _ _ _ _).mp hm).1.2⟩

/-- Closedness of `denseStationarySet δ ℓ η α` for `η ∈ (3 / 4, 1]` and `0 < α`. -/
theorem isClosed_denseStationarySet {δ η α : ℝ} {ℓ : ℕ∞} (hη : η ∈ Set.Ioc (3 / 4) 1)
    (hα : 0 < α) : IsClosed (denseStationarySet δ ℓ η α) := by
  rw [show denseStationarySet δ ℓ η α = Set.Icc 0 (α / 2) ∩ (denseDeriv δ ℓ η α) ⁻¹' {0} by
    ext m; simp [mem_denseStationarySet_iff_denseDeriv_eq_zero]]
  exact (continuousOn_denseDeriv hη hα).preimage_isClosed_of_isClosed
    isClosed_Icc isClosed_singleton

/-- Compactness of `denseStationarySet δ ℓ η α` for `η ∈ (3 / 4, 1]` and `0 < α`. -/
theorem isCompact_denseStationarySet {δ η α : ℝ} {ℓ : ℕ∞} (hη : η ∈ Set.Ioc (3 / 4) 1)
    (hα : 0 < α) : IsCompact (denseStationarySet δ ℓ η α) :=
  isCompact_Icc.of_isClosed_subset (isClosed_denseStationarySet hη hα)
    (fun _ hm ↦ ((mem_denseStationarySet_iff _ _ _ _ _).mp hm).1)

/-- At `η = 1` and `0 < gamma ℓ`, `denseStationarySet δ ℓ 1 α` has at most one element. -/
theorem subsingleton_denseStationarySet_eta_one {δ α : ℝ} {ℓ : ℕ∞} (hγ : 0 < gamma ℓ)
    (hα : 0 < α) : (denseStationarySet δ ℓ 1 α).Subsingleton := by
  intro m₁ hm₁ m₂ hm₂
  rw [mem_denseStationarySet_iff_denseDeriv_eq_zero] at hm₁ hm₂
  rw [eqOn_denseDeriv_eta_one hα hm₁.1] at hm₁
  rw [eqOn_denseDeriv_eta_one hα hm₂.1] at hm₂
  exact mul_left_cancel₀ (by linarith) (by linarith : -4 * gamma ℓ * m₁ = -4 * gamma ℓ * m₂)

private theorem strictConvexOn_root_lt {D : Set ℝ} {g : ℝ → ℝ}
    (hg : StrictConvexOn ℝ D g) {x y z : ℝ} (hx : x ∈ D) (_hy : y ∈ D) (hz : z ∈ D)
    (hxy : x < y) (hyz : y < z) (hx0 : g x = 0) (hy0 : g y = 0) (hz0 : g z = 0) : False := by
  have hxz : 0 < z - x := sub_pos.mpr (hxy.trans hyz)
  let a : ℝ := (z - y) / (z - x); let b : ℝ := (y - x) / (z - x)
  have hcomb : a • x + b • z = y := by simp only [a, b, smul_eq_mul]; field_simp [hxz.ne']; ring
  have hlt := hg.2 hx hz (hxy.trans hyz).ne (div_pos (sub_pos.mpr hyz) hxz)
    (div_pos (sub_pos.mpr hxy) hxz) (by field_simp [hxz.ne']; ring)
  rw [hcomb, hx0, hz0, hy0, smul_eq_mul, smul_eq_mul, mul_zero, mul_zero, add_zero] at hlt
  exact lt_irrefl 0 hlt

private theorem strictConvexOn_three_roots {D : Set ℝ} {g : ℝ → ℝ}
    (hg : StrictConvexOn ℝ D g) {a b c : ℝ} (ha : a ∈ D) (hb : b ∈ D) (hc : c ∈ D)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (ha0 : g a = 0) (hb0 : g b = 0) (hc0 : g c = 0) : False := by
  wlog h_ab : a < b generalizing a b
  · exact this hb ha hab.symm hbc hac hb0 ha0 (lt_of_le_of_ne (not_lt.mp h_ab) hab.symm)
  rcases lt_trichotomy c a with hca | rfl | hac_lt
  · exact strictConvexOn_root_lt hg hc ha hb hca h_ab hc0 ha0 hb0
  · exact hac rfl
  · rcases lt_trichotomy c b with hcb | rfl | hbc_lt
    · exact strictConvexOn_root_lt hg ha hc hb hac_lt hcb ha0 hc0 hb0
    · exact hbc rfl
    · exact strictConvexOn_root_lt hg ha hb hc h_ab hbc_lt ha0 hb0 hc0

/-- When `0 < gamma ℓ` and `η ∈ (3 / 4, 1)`, `denseStationarySet δ ℓ η α` has at most two
elements. -/
theorem ncard_denseStationarySet_le_two {δ η α : ℝ} {ℓ : ℕ∞} (hγ : 0 < gamma ℓ)
    (hη : η ∈ Set.Ioo (3 / 4) 1) (hα : 0 < α) :
    (denseStationarySet δ ℓ η α).ncard ≤ 2 := by
  by_contra hgt; push Not at hgt
  have hfin : (denseStationarySet δ ℓ η α).Finite := by
    by_contra hinf; rw [Set.Infinite.ncard hinf] at hgt; omega
  have h3 : 3 ≤ hfin.toFinset.card := by rw [← Set.ncard_eq_toFinset_card _ hfin]; omega
  obtain ⟨s, hs_sub, hs_card⟩ := Finset.exists_subset_card_eq h3
  obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := Finset.card_eq_three.mp hs_card
  have hmem := fun x (hx : x ∈ ({a, b, c} : Finset ℝ)) ↦
    mem_denseStationarySet_iff_denseDeriv_eq_zero.mp ((Set.Finite.mem_toFinset hfin).mp (hs_sub hx))
  obtain ⟨ha1, ha2⟩ := hmem a (by simp)
  obtain ⟨hb1, hb2⟩ := hmem b (by simp)
  obtain ⟨hc1, hc2⟩ := hmem c (by simp)
  exact strictConvexOn_three_roots (strictConvexOn_denseDeriv hγ hη hα) ha1 hb1 hc1
    hab hac hbc ha2 hb2 hc2

/-- When `δ < 2`, `η ∈ (3 / 4, 1]`, and `0 < α`, `denseObj δ ℓ η α` has positive derivative at
`0`, so `0` is never a global maximizer on `[0, α / 2]`. -/
theorem exists_denseObj_gt_zero_at_zero {δ η α : ℝ} {ℓ : ℕ∞} (hδ : δ < 2)
    (hη : η ∈ Set.Ioc (3 / 4) 1) (hα : 0 < α) :
    ∃ m ∈ Set.Ioo 0 (α / 2), denseObj δ ℓ η α 0 < denseObj δ ℓ η α m := by
  have hd0 : HasDerivAt (denseObj δ ℓ η α) (2 - δ) 0 := by
    simpa [denseDeriv_apply] using hasDerivAt_denseObj (δ := δ) (ℓ := ℓ) hη hα ⟨le_rfl, by linarith⟩
  have hlim := (hd0.tendsto_slope.mono_left
    (nhdsWithin_mono 0 (s := Set.Ioi 0) fun _ hx ↦ hx.ne')).congr
    (fun y ↦ slope_def_field (denseObj δ ℓ η α) 0 y)
  obtain ⟨m, hm_gt, hm_ioo⟩ := ((hlim.eventually (Ioi_mem_nhds (sub_pos.mpr hδ))).and
    (Ioo_mem_nhdsGT (by linarith : (0 : ℝ) < α / 2))).exists
  refine ⟨m, hm_ioo, ?_⟩
  have hprod := mul_pos hm_gt (sub_pos.mpr hm_ioo.1)
  rw [div_mul_cancel₀ _ (sub_pos.mpr hm_ioo.1).ne'] at hprod
  linarith

/-- Any interior local maximizer `m* ∈ (0, α / 2)` of `denseObj δ ℓ η α` when `δ < 2`,
`η ∈ (3 / 4, 1]`, and `0 < α` must be `sInf (denseStationarySet δ ℓ η α)`. -/
theorem denseMOne_eq_of_isLocalMax {δ η α m : ℝ} {ℓ : ℕ∞} (hδ : δ < 2)
    (hη : η ∈ Set.Ioc (3 / 4) 1) (hα : 0 < α) (hm : m ∈ Set.Ioo 0 (α / 2))
    (hmax : IsLocalMax (denseObj δ ℓ η α) m) :
    (denseStationarySet δ ℓ η α).Nonempty ∧
      m = sInf (denseStationarySet δ ℓ η α) ∧ (m : WithTop ℝ) = denseMOne δ ℓ η α := by
  have hm_cc : m ∈ Set.Icc 0 (α / 2) := ⟨hm.1.le, hm.2.le⟩
  have hd_zero := hmax.hasDerivAt_eq_zero (hasDerivAt_denseObj hη hα hm_cc)
  have hm_stat := mem_denseStationarySet_iff_denseDeriv_eq_zero.mpr ⟨hm_cc, hd_zero⟩
  have hne : (denseStationarySet δ ℓ η α).Nonempty := ⟨m, hm_stat⟩
  suffices hm_eq : m = sInf (denseStationarySet δ ℓ η α) from
    ⟨hne, hm_eq, by rw [denseMOne_of_nonempty hne, ← hm_eq]⟩
  have hm₁_mem :=
    (isClosed_denseStationarySet hη hα).csInf_mem hne (bddBelow_denseStationarySet δ ℓ η α)
  rcases eq_or_lt_of_le (csInf_le (bddBelow_denseStationarySet δ ℓ η α) hm_stat) with h_eq | h_lt
  · exact h_eq.symm
  · exfalso
    rcases eq_or_lt_of_le (gamma_nonneg ℓ) with hγ0 | hγpos
    · linarith [denseDeriv_of_gamma_eq_zero (δ := δ) (η := η) (α := α) (m := m) hγ0.symm]
    · rcases eq_or_lt_of_le hη.2 with rfl | hηlt
      · exact h_lt.ne (subsingleton_denseStationarySet_eta_one hγpos hα hm₁_mem hm_stat)
      · have hcv := strictConvexOn_denseDeriv (δ := δ) hγpos ⟨hη.1, hηlt⟩ hα
        have hm₁_stat := mem_denseStationarySet_iff_denseDeriv_eq_zero.mp hm₁_mem
        have hderiv_pos : ∀ y ∈ Set.Ioo m (α / 2), 0 < deriv (denseObj δ ℓ η α) y := fun y hy ↦ by
          have hy_cc : y ∈ Set.Icc 0 (α / 2) := ⟨hm.1.le.trans hy.1.le, hy.2.le⟩
          rw [(hasDerivAt_denseObj hη hα hy_cc).deriv]
          have hxy : 0 < y - sInf (denseStationarySet δ ℓ η α) := sub_pos.mpr (h_lt.trans hy.1)
          let a : ℝ := (y - m) / (y - sInf (denseStationarySet δ ℓ η α))
          let b : ℝ :=
            (m - sInf (denseStationarySet δ ℓ η α)) / (y - sInf (denseStationarySet δ ℓ η α))
          have ha : 0 < a := div_pos (sub_pos.mpr hy.1) hxy
          have hb : 0 < b := div_pos (sub_pos.mpr h_lt) hxy
          have hcomb : a • sInf (denseStationarySet δ ℓ η α) + b • y = m := by
            simp only [a, b, smul_eq_mul]; field_simp [hxy.ne']; ring
          have hlt := hcv.2 hm₁_stat.1 hy_cc (h_lt.trans hy.1).ne ha hb
            (by dsimp [a, b]; field_simp [hxy.ne']; ring)
          rw [hcomb, hm₁_stat.2, hd_zero, smul_eq_mul, smul_eq_mul, mul_zero, zero_add] at hlt
          exact (mul_pos_iff.mp hlt).elim (fun h ↦ h.2) (fun h ↦ (not_lt_of_gt hb h.1).elim)
        have hmono : StrictMonoOn (denseObj δ ℓ η α) (Set.Icc m (α / 2)) :=
          strictMonoOn_of_deriv_pos (convex_Icc m (α / 2))
            ((continuousOn_denseObj hα).mono (Set.Icc_subset_Icc hm.1.le le_rfl))
            (by rw [interior_Icc]; exact hderiv_pos)
        rcases Metric.eventually_nhds_iff.mp hmax with ⟨r, hr_pos, hr_le⟩
        let y : ℝ := (m + min (m + r) (α / 2)) / 2
        have hmin : m < min (m + r) (α / 2) := lt_min (by linarith) hm.2
        have hy1 : m < y := by dsimp [y]; linarith
        have hy2 : y < min (m + r) (α / 2) := by dsimp [y]; linarith
        have hlt_val := hmono ⟨le_rfl, hm.2.le⟩ ⟨hy1.le, hy2.le.trans (min_le_right _ _)⟩ hy1
        have hy_dist : dist y m < r := by
          rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hy1)]
          linarith [lt_of_lt_of_le hy2 (min_le_left _ _)]
        exact absurd hlt_val (not_lt_of_ge (hr_le hy_dist))

/-! ### Derivative and Monotonicity of `denseObj` in `α` -/

/-- Derivative of `α ↦ denseObj δ ℓ η α m` with respect to `α`. -/
noncomputable def denseDerivAlpha (ℓ : ℕ∞) (η m α : ℝ) : ℝ :=
  α * (1 - binEntropyTwo (denseRatio (gamma ℓ) η α m)) +
    α * (η - denseRatio (gamma ℓ) η α m) *
      (Real.logb 2 (denseRatio (gamma ℓ) η α m) -
        Real.logb 2 (1 - denseRatio (gamma ℓ) η α m)) - 1

theorem denseDerivAlpha_def (ℓ : ℕ∞) (η m : ℝ) :
    denseDerivAlpha ℓ η m = fun α ↦
      α * (1 - binEntropyTwo (denseRatio (gamma ℓ) η α m)) +
        α * (η - denseRatio (gamma ℓ) η α m) *
          (Real.logb 2 (denseRatio (gamma ℓ) η α m) -
            Real.logb 2 (1 - denseRatio (gamma ℓ) η α m)) - 1 := by rfl

@[simp]
theorem denseDerivAlpha_apply (ℓ : ℕ∞) (η m α : ℝ) :
    denseDerivAlpha ℓ η m α =
      α * (1 - binEntropyTwo (denseRatio (gamma ℓ) η α m)) +
        α * (η - denseRatio (gamma ℓ) η α m) *
          (Real.logb 2 (denseRatio (gamma ℓ) η α m) -
            Real.logb 2 (1 - denseRatio (gamma ℓ) η α m)) - 1 := by rfl

/-- Exact derivative of `α ↦ denseObj δ ℓ η α m` at `α > 0` for `m ∈ [0, α / 2]` and
`η ∈ (3 / 4, 1]` (including `η = 1`). -/
theorem hasDerivAt_denseObj_alpha {δ η α m : ℝ} {ℓ : ℕ∞} (hη : η ∈ Set.Ioc (3 / 4) 1)
    (hα : 0 < α) (hm : m ∈ Set.Icc 0 (α / 2)) :
    HasDerivAt (fun a ↦ denseObj δ ℓ η a m) (denseDerivAlpha ℓ η m α) α := by
  have hγ₀ := gamma_nonneg ℓ; have hγ₁ := gamma_le_half ℓ
  have hdpos := denseDenom_pos hγ₀ hγ₁ hα hm
  have hu : HasDerivAt (fun a : ℝ ↦ a ^ 2 / 2 - 2 * gamma ℓ * m ^ 2) α α :=
    (((hasDerivAt_pow 2 α).div_const 2).fun_sub
      (hasDerivAt_const α (2 * gamma ℓ * m ^ 2))).congr_deriv (by ring)
  rcases eq_or_lt_of_le hη.2 with rfl | hη_lt
  · have hcont : ContinuousAt (fun a : ℝ ↦ a ^ 2 / 2 - 2 * gamma ℓ * m ^ 2) α :=
      ((continuous_pow 2).div_const 2 |>.sub continuous_const).continuousAt
    have hev : ∀ᶠ a in 𝓝 α,
        denseObj δ ℓ 1 a m = a ^ 2 / 2 - 2 * gamma ℓ * m ^ 2 - a + (2 - δ) * m := by
      filter_upwards [hcont.eventually (Ioi_mem_nhds hdpos)] with a ha
      have hrat : denseRatio (gamma ℓ) 1 a m = 1 := by
        rw [denseRatio_def, one_mul, div_self ha.ne']
      simp only [denseObj_def, hrat, binEntropyTwo_one, sub_zero, mul_one]
    have hpoly : HasDerivAt (fun a : ℝ ↦ a ^ 2 / 2 - 2 * gamma ℓ * m ^ 2 - a + (2 - δ) * m)
        (α - 1) α :=
      ((hu.fun_sub (hasDerivAt_id' α)).fun_add
        (hasDerivAt_const α ((2 - δ) * m))).congr_deriv (by ring)
    refine (hpoly.congr_of_eventuallyEq hev).congr_deriv ?_
    rw [denseDerivAlpha_apply, denseRatio_eta_one hγ₀ hγ₁ hα hm, binEntropyTwo_one]; ring
  · have hp := denseRatio_mem_Ioo hγ₀ hγ₁ ⟨hη.1, hη_lt⟩ hα hm
    set D : ℝ := α ^ 2 - 4 * gamma ℓ * m ^ 2
    set N : ℝ := η * α ^ 2 - 4 * gamma ℓ * m ^ 2
    have hden2 : D ≠ 0 := by dsimp [D]; linarith
    have hnum : HasDerivAt (fun a : ℝ ↦ η * a ^ 2 - 4 * gamma ℓ * m ^ 2) (2 * η * α) α :=
      (((hasDerivAt_pow 2 α).const_mul η).fun_sub
        (hasDerivAt_const α (4 * gamma ℓ * m ^ 2))).congr_deriv (by ring)
    have hden : HasDerivAt (fun a : ℝ ↦ a ^ 2 - 4 * gamma ℓ * m ^ 2) (2 * α) α :=
      ((hasDerivAt_pow 2 α).fun_sub
        (hasDerivAt_const α (4 * gamma ℓ * m ^ 2))).congr_deriv (by ring)
    have hp_deriv : HasDerivAt (fun a ↦ denseRatio (gamma ℓ) η a m)
        ((2 * η * α * D - N * (2 * α)) / D ^ 2) α := by
      rw [show (fun a ↦ denseRatio (gamma ℓ) η a m) = fun a ↦
          (η * a ^ 2 - 4 * gamma ℓ * m ^ 2) / (a ^ 2 - 4 * gamma ℓ * m ^ 2) from
        funext fun a ↦ denseRatio_eq_scaled (gamma ℓ) η a m]
      exact hnum.fun_div hden hden2
    have hcomp :=
      (hasDerivAt_binEntropyTwo (by linarith [hp.1]) (by linarith [hp.2])).comp α hp_deriv
    rw [Function.comp_def] at hcomp
    have hH := hcomp.const_sub 1
    have hprod := ((hu.fun_mul hH).fun_sub (hasDerivAt_id' α)).fun_add
      (hasDerivAt_const α ((2 - δ) * m))
    rw [show (fun a ↦ (a ^ 2 / 2 - 2 * gamma ℓ * m ^ 2) *
        (1 - binEntropyTwo (denseRatio (gamma ℓ) η a m)) - a + (2 - δ) * m) =
        fun a ↦ denseObj δ ℓ η a m from funext fun a ↦ (denseObj_def δ ℓ η a m).symm] at hprod
    refine hprod.congr_deriv ?_
    have hdp : (α ^ 2 / 2 - 2 * gamma ℓ * m ^ 2) * ((2 * η * α * D - N * (2 * α)) / D ^ 2) =
        α * (η - denseRatio (gamma ℓ) η α m) := by
      rw [denseRatio_eq_scaled]
      change (α ^ 2 / 2 - 2 * gamma ℓ * m ^ 2) * ((2 * η * α * D - N * (2 * α)) / D ^ 2) =
        α * (η - N / D)
      rw [show α ^ 2 / 2 - 2 * gamma ℓ * m ^ 2 = D / 2 by dsimp [D]; ring]
      field_simp [hden2]
    rw [denseDerivAlpha_apply, ← hdp]; ring

/-- Whenever `0 ≤ denseObj δ ℓ η α m`, its `α`-derivative `denseDerivAlpha ℓ η m α` is strictly
positive for `δ ∈ [1, 2]`, `0 < gamma ℓ`, `η ∈ (3 / 4, 1]`, `0 < α`, and `m ∈ [0, α / 2]`. -/
theorem denseDerivAlpha_pos_of_nonneg {δ η α m : ℝ} {ℓ : ℕ∞} (hδ : δ ∈ Set.Icc 1 2)
    (hγ : 0 < gamma ℓ) (hη : η ∈ Set.Ioc (3 / 4) 1) (hα : 0 < α) (hm : m ∈ Set.Icc 0 (α / 2))
    (hf : 0 ≤ denseObj δ ℓ η α m) :
    0 < denseDerivAlpha ℓ η m α := by
  have hγ₀ := gamma_nonneg ℓ; have hγ₁ := gamma_le_half ℓ
  set p := denseRatio (gamma ℓ) η α m
  have hp_lo := half_lt_denseRatio hγ₀ hγ₁ hη hα hm
  have h1mH_pos : 0 < 1 - binEntropyTwo p := sub_pos.mpr (binEntropyTwo_lt_one hp_lo.ne')
  have hdpos := denseDenom_pos hγ₀ hγ₁ hα hm
  have h_obj : α - (2 - δ) * m ≤ (α ^ 2 / 2 - 2 * gamma ℓ * m ^ 2) * (1 - binEntropyTwo p) := by
    rw [denseObj_def] at hf; linarith
  have h1_lt : 1 < α * (1 - binEntropyTwo p) := by
    rcases eq_or_lt_of_le hm.1 with hm0 | hm_pos
    · have hle : α ≤ (α / 2) * (α * (1 - binEntropyTwo p)) := by
        calc α = α - (2 - δ) * m := by rw [← hm0, mul_zero, sub_zero]
          _ ≤ (α ^ 2 / 2 - 2 * gamma ℓ * m ^ 2) * (1 - binEntropyTwo p) := h_obj
          _ = (α / 2) * (α * (1 - binEntropyTwo p)) := by rw [← hm0]; ring
      nlinarith
    · have h2δ : (2 - δ) * m ≤ α / 2 := by nlinarith [hδ.1, hm.2]
      have hgm : 0 < gamma ℓ * m ^ 2 := mul_pos hγ (sq_pos_of_pos hm_pos)
      have hu_lt : α ^ 2 / 2 - 2 * gamma ℓ * m ^ 2 < α ^ 2 / 2 := by linarith
      have hlt : α / 2 < (α / 2) * (α * (1 - binEntropyTwo p)) := by
        calc α / 2 ≤ α - (2 - δ) * m := by linarith
          _ ≤ (α ^ 2 / 2 - 2 * gamma ℓ * m ^ 2) * (1 - binEntropyTwo p) := h_obj
          _ < (α ^ 2 / 2) * (1 - binEntropyTwo p) := mul_lt_mul_of_pos_right hu_lt h1mH_pos
          _ = (α / 2) * (α * (1 - binEntropyTwo p)) := by ring
      nlinarith
  have h2_nn : 0 ≤ α * (η - p) * (Real.logb 2 p - Real.logb 2 (1 - p)) := by
    rcases eq_or_lt_of_le hη.2 with rfl | hη_lt
    · rw [show p = 1 from denseRatio_eta_one hγ₀ hγ₁ hα hm, sub_self, mul_zero, zero_mul]
    · have hp_lt := (denseRatio_mem_Ioo hγ₀ hγ₁ ⟨hη.1, hη_lt⟩ hα hm).2
      have hηp : 0 ≤ η - p := by
        rw [eta_sub_denseRatio hdpos.ne']
        have h1η : 0 ≤ 1 - η := by linarith
        positivity
      have hlog : Real.logb 2 (1 - p) < Real.logb 2 p :=
        Real.logb_lt_logb (by norm_num) (sub_pos.mpr hp_lt) (by linarith)
      have hlog_nn : 0 ≤ Real.logb 2 p - Real.logb 2 (1 - p) := sub_nonneg.mpr hlog.le
      positivity
  rw [denseDerivAlpha_apply]; linarith

private theorem strict_increase_of_deriv_pos_on_nonneg {g : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hcont : ContinuousOn g (Set.Icc a b)) (hga : 0 ≤ g a)
    (hderiv : ∀ x ∈ Set.Icc a b, 0 ≤ g x → ∃ d > 0, HasDerivAt g d x) :
    g a < g b := by
  obtain ⟨d₀, hd₀_pos, hd₀⟩ := hderiv a ⟨le_rfl, hab.le⟩ hga
  have hlim := (hd₀.tendsto_slope.mono_left
    (nhdsWithin_mono a (s := Set.Ioi a) fun _ hx ↦ hx.ne')).congr (fun y ↦ slope_def_field g a y)
  obtain ⟨a', ha'_gt, ha'_sub⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp
    ((hlim.eventually (Ioi_mem_nhds hd₀_pos)).and (Ioc_mem_nhdsGT hab))
  set u : ℝ := min a' b
  have hu_gt : a < u := lt_min ha'_gt hab
  have hu_pos : ∀ y ∈ Set.Ioc a u, g a < g y := fun y hy ↦ by
    have hprod := mul_pos (ha'_sub ⟨hy.1, hy.2.trans (min_le_left _ _)⟩).1 (sub_pos.mpr hy.1)
    rw [div_mul_cancel₀ _ (sub_pos.mpr hy.1).ne'] at hprod; linarith
  have hpos_Ioc : ∀ x ∈ Set.Ioc a b, 0 < g x := by
    by_contra hnot; push Not at hnot; obtain ⟨x, hx_ioc, hx_le⟩ := hnot
    have hxu : u < x := by by_contra hle; push Not at hle; linarith [hu_pos x ⟨hx_ioc.1, hle⟩]
    set S : Set ℝ := Set.Icc u b ∩ g ⁻¹' Set.Iic 0
    have hS_cl : IsClosed S :=
      (hcont.mono (Set.Icc_subset_Icc hu_gt.le le_rfl)).preimage_isClosed_of_isClosed
        isClosed_Icc isClosed_Iic
    have hS_bdd : BddBelow S := ⟨u, fun _ h ↦ h.1.1⟩
    set c : ℝ := sInf S
    have hc_mem : c ∈ S := hS_cl.csInf_mem ⟨x, ⟨hxu.le, hx_ioc.2⟩, hx_le⟩ hS_bdd
    have hgu : 0 < g u := lt_of_le_of_lt hga (hu_pos u ⟨hu_gt, le_rfl⟩)
    have huc : u < c := lt_of_le_of_ne hc_mem.1.1 fun h ↦ by
      have hc0 : g c ≤ 0 := hc_mem.2; rw [← h] at hc0; linarith
    have hgt_left : ∀ y ∈ Set.Ioo u c, 0 < g y := fun y hy ↦ by
      by_contra hy_le; push Not at hy_le
      exact notMem_of_lt_csInf hy.2 hS_bdd ⟨⟨hy.1.le, hy.2.le.trans hc_mem.1.2⟩, hy_le⟩
    have hc_ge : 0 ≤ g c := ge_of_tendsto ((hcont c ⟨hu_gt.le.trans hc_mem.1.1,
      hc_mem.1.2⟩).mono_of_mem_nhdsWithin (mem_of_superset (Ioo_mem_nhdsLT huc) fun y hy ↦
        ⟨hu_gt.le.trans hy.1.le, hy.2.le.trans hc_mem.1.2⟩))
      (eventually_of_mem (Ioo_mem_nhdsLT huc) fun y hy ↦ (hgt_left y hy).le)
    obtain ⟨dc, hdc_pos, hdc⟩ := hderiv c ⟨hu_gt.le.trans hc_mem.1.1, hc_mem.1.2⟩ hc_ge
    have hlim_c := (hdc.tendsto_slope.mono_left
      (nhdsWithin_mono c (s := Set.Iio c) fun _ hx ↦ hx.ne)).congr (fun y ↦ slope_def_field g c y)
    obtain ⟨y, hy_sl, hy_ioo⟩ := ((hlim_c.eventually (Ioi_mem_nhds hdc_pos)).and
      (Ioo_mem_nhdsLT huc)).exists
    have hneg := mul_neg_of_pos_of_neg hy_sl (sub_neg.mpr hy_ioo.2)
    rw [div_mul_cancel₀ _ (sub_neg.mpr hy_ioo.2).ne] at hneg
    linarith [hgt_left y hy_ioo, show g c ≤ 0 from hc_mem.2]
  have hmono : StrictMonoOn g (Set.Icc a b) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc a b) hcont fun x hx ↦ ?_
    rw [interior_Icc] at hx
    obtain ⟨d, hd_pos, hd⟩ := hderiv x ⟨hx.1.le, hx.2.le⟩ (hpos_Ioc x ⟨hx.1, hx.2.le⟩).le
    rw [hd.deriv]; exact hd_pos
  exact hmono ⟨le_rfl, hab.le⟩ ⟨hab.le, le_rfl⟩ hab

/-- Strict monotonicity of `α ↦ denseObj δ ℓ η α m` above any `α₁` where `0 ≤ denseObj δ ℓ η α₁ m`
(`δ ∈ [1, 2]`, `0 < gamma ℓ`, `η ∈ (3 / 4, 1]`, `0 < α₁ < α₂`, `m ∈ [0, α₁ / 2]`). -/
theorem strictMonoOn_denseObj_alpha_of_nonneg {δ η α₁ α₂ m : ℝ} {ℓ : ℕ∞}
    (hδ : δ ∈ Set.Icc 1 2) (hγ : 0 < gamma ℓ) (hη : η ∈ Set.Ioc (3 / 4) 1)
    (hα₁ : 0 < α₁) (hα₁₂ : α₁ < α₂) (hm : m ∈ Set.Icc 0 (α₁ / 2))
    (hf : 0 ≤ denseObj δ ℓ η α₁ m) :
    denseObj δ ℓ η α₁ m < denseObj δ ℓ η α₂ m := by
  have hcont : ContinuousOn (fun a ↦ denseObj δ ℓ η a m) (Set.Icc α₁ α₂) := fun a ha ↦
    (hasDerivAt_denseObj_alpha hη (lt_of_lt_of_le hα₁ ha.1)
      ⟨hm.1, hm.2.trans (by linarith [ha.1])⟩).continuousAt.continuousWithinAt
  refine strict_increase_of_deriv_pos_on_nonneg hα₁₂ hcont hf fun a ha hfa ↦ ?_
  have hm_a : m ∈ Set.Icc 0 (a / 2) := ⟨hm.1, hm.2.trans (by linarith [ha.1])⟩
  exact ⟨denseDerivAlpha ℓ η m a,
    denseDerivAlpha_pos_of_nonneg hδ hγ hη (lt_of_lt_of_le hα₁ ha.1) hm_a hfa,
    hasDerivAt_denseObj_alpha hη (lt_of_lt_of_le hα₁ ha.1) hm_a⟩

/-! ### Boundary Quadratic `α₂` and Its Specializations -/

private theorem denseAlphaTwoDenom_pos {η : ℝ} (ℓ : ℕ∞) (hη : η ∈ Set.Ioc (3 / 4) 1) :
    0 < (1 - gamma ℓ) * (1 - binEntropyTwo ((η - gamma ℓ) / (1 - gamma ℓ))) := by
  have h1γ : 0 < 1 - gamma ℓ := by linarith [gamma_le_half ℓ]
  have hq : 1 / 2 < (η - gamma ℓ) / (1 - gamma ℓ) := by
    rw [lt_div_iff₀ h1γ]; linarith [hη.1, gamma_le_half ℓ]
  exact mul_pos h1γ (sub_pos.mpr (binEntropyTwo_lt_one hq.ne'))

private theorem denseObj_half_eq {δ η α : ℝ} {ℓ : ℕ∞} (hα : α ≠ 0) :
    denseObj δ ℓ η α (α / 2) =
      (α / 2) * ((1 - gamma ℓ) *
        (1 - binEntropyTwo ((η - gamma ℓ) / (1 - gamma ℓ))) * α - δ) := by
  rw [denseObj_def, denseRatio_half hα (by linarith [gamma_le_half ℓ])]; ring

/-- Closed-form expression for `denseAlphaTwo δ ℓ η` whenever `0 < δ` and `η ∈ (3 / 4, 1]`. -/
theorem denseAlphaTwo_eq {δ η : ℝ} (ℓ : ℕ∞) (hδ : 0 < δ) (hη : η ∈ Set.Ioc (3 / 4) 1) :
    denseAlphaTwo δ ℓ η =
      δ / ((1 - gamma ℓ) * (1 - binEntropyTwo ((η - gamma ℓ) / (1 - gamma ℓ)))) := by
  set c : ℝ := (1 - gamma ℓ) * (1 - binEntropyTwo ((η - gamma ℓ) / (1 - gamma ℓ)))
  have hc : 0 < c := denseAlphaTwoDenom_pos ℓ hη
  have hset : denseAlphaTwoSet δ ℓ η = {δ / c} := by
    ext α; rw [mem_denseAlphaTwoSet_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨hα, heq⟩
      rw [denseObj_half_eq hα.ne', mul_eq_zero] at heq
      exact heq.elim (fun h0 ↦ by linarith) (fun h0 ↦ eq_div_of_mul_eq hc.ne' (by linarith))
    · rintro rfl; refine ⟨div_pos hδ hc, ?_⟩
      rw [denseObj_half_eq (div_pos hδ hc).ne']
      change (δ / c / 2) * (c * (δ / c) - δ) = 0
      rw [mul_div_cancel₀ _ hc.ne', sub_self, mul_zero]
  rw [denseAlphaTwo_def, hset, csSup_singleton]

/-- Positivity of `denseAlphaTwo δ ℓ η` for `0 < δ` and `η ∈ (3 / 4, 1]`. -/
theorem denseAlphaTwo_pos {δ η : ℝ} (ℓ : ℕ∞) (hδ : 0 < δ) (hη : η ∈ Set.Ioc (3 / 4) 1) :
    0 < denseAlphaTwo δ ℓ η := by
  rw [denseAlphaTwo_eq ℓ hδ hη]
  exact div_pos hδ (denseAlphaTwoDenom_pos ℓ hη)

/-- Sign characterization `denseObj δ ℓ η α (α / 2) ≤ 0 ↔ α ≤ denseAlphaTwo δ ℓ η`. -/
theorem denseObj_half_le_zero_iff {δ η α : ℝ} {ℓ : ℕ∞} (hδ : 0 < δ)
    (hη : η ∈ Set.Ioc (3 / 4) 1) (hα : 0 < α) :
    denseObj δ ℓ η α (α / 2) ≤ 0 ↔ α ≤ denseAlphaTwo δ ℓ η := by
  have hc := denseAlphaTwoDenom_pos ℓ hη
  rw [denseObj_half_eq hα.ne', denseAlphaTwo_eq ℓ hδ hη, mul_nonpos_iff, le_div_iff₀' hc]
  exact ⟨fun h ↦ h.elim (fun h1 ↦ by linarith) (fun h2 ↦ by linarith),
    fun h ↦ .inl ⟨by linarith, by linarith⟩⟩

/-- Strict negative characterization `denseObj δ ℓ η α (α / 2) < 0 ↔ α < denseAlphaTwo δ ℓ η`. -/
theorem denseObj_half_lt_zero_iff {δ η α : ℝ} {ℓ : ℕ∞} (hδ : 0 < δ)
    (hη : η ∈ Set.Ioc (3 / 4) 1) (hα : 0 < α) :
    denseObj δ ℓ η α (α / 2) < 0 ↔ α < denseAlphaTwo δ ℓ η := by
  have hc := denseAlphaTwoDenom_pos ℓ hη
  rw [denseObj_half_eq hα.ne', denseAlphaTwo_eq ℓ hδ hη, mul_neg_iff, lt_div_iff₀' hc]
  exact ⟨fun h ↦ h.elim (fun h1 ↦ by linarith) (fun h2 ↦ by linarith),
    fun h ↦ .inl ⟨by linarith, by linarith⟩⟩

/-- Strict positive characterization `0 < denseObj δ ℓ η α (α / 2) ↔ denseAlphaTwo δ ℓ η < α`. -/
theorem denseObj_half_pos_iff {δ η α : ℝ} {ℓ : ℕ∞} (hδ : 0 < δ)
    (hη : η ∈ Set.Ioc (3 / 4) 1) (hα : 0 < α) :
    0 < denseObj δ ℓ η α (α / 2) ↔ denseAlphaTwo δ ℓ η < α := by
  rw [← not_iff_not, not_lt, not_lt]; exact denseObj_half_le_zero_iff hδ hη hα

/-- Exact formula `denseAlphaTwo 1 ⊤ η = 2 / (1 - binEntropyTwo (2 * η - 1))`
(`ECs_AP_cliques.tex` line 977). -/
theorem denseAlphaTwo_one_top {η : ℝ} (hη : η ∈ Set.Ioc (3 / 4) 1) :
    denseAlphaTwo 1 ⊤ η = 2 / (1 - binEntropyTwo (2 * η - 1)) := by
  have h1H : 0 < 1 - binEntropyTwo (2 * η - 1) :=
    sub_pos.mpr (binEntropyTwo_lt_one (by linarith [hη.1]))
  rw [denseAlphaTwo_eq ⊤ one_pos hη, prop_linfty_gamma,
    show (η - 1 / 2) / (1 - 1 / 2) = 2 * η - 1 by ring]
  field_simp [h1H.ne']; ring

/-- At `δ = 1` and `ℓ = ⊤`, `α₂` is never stronger than `2 / (1 - binEntropyTwo η)`
(`ECs_AP_cliques.tex` line 978). -/
theorem two_div_le_denseAlphaTwo_one_top {η : ℝ} (hη : η ∈ Set.Ioc (3 / 4) 1) :
    2 / (1 - binEntropyTwo η) ≤ denseAlphaTwo 1 ⊤ η := by
  rw [denseAlphaTwo_one_top hη]
  have h2η1 : 1 / 2 < 2 * η - 1 := by linarith [hη.1]
  have hH := strictAntiOn_binEntropyTwo.antitoneOn ⟨h2η1.le, by linarith [hη.2]⟩
    ⟨by linarith [hη.1], hη.2⟩ (by linarith [hη.2] : 2 * η - 1 ≤ η)
  exact div_le_div_of_nonneg_left (by norm_num)
    (sub_pos.mpr (binEntropyTwo_lt_one h2η1.ne')) (by linarith)

/-! ### Explicit Specializations for `η = 1` and `δ = 2` -/

/-- Exact value of `denseMOne δ ℓ 1 α` when `(2 - δ) / (4 * gamma ℓ) ≤ α / 2`. -/
theorem denseMOne_eta_one_eq {δ α : ℝ} {ℓ : ℕ∞} (hγ : 0 < gamma ℓ) (hδ : δ ≤ 2)
    (hα : 0 < α) (hm : (2 - δ) / (4 * gamma ℓ) ≤ α / 2) :
    denseMOne δ ℓ 1 α = ↑((2 - δ) / (4 * gamma ℓ)) := by
  set m₀ : ℝ := (2 - δ) / (4 * gamma ℓ)
  have hm₀_cc : m₀ ∈ Set.Icc 0 (α / 2) := ⟨div_nonneg (sub_nonneg.mpr hδ) (by linarith), hm⟩
  have hset : denseStationarySet δ ℓ 1 α = {m₀} := by
    ext m; rw [mem_denseStationarySet_iff_denseDeriv_eq_zero, Set.mem_singleton_iff]
    constructor
    · rintro ⟨hm_cc, hder⟩
      rw [eqOn_denseDeriv_eta_one hα hm_cc] at hder
      exact eq_div_of_mul_eq (by linarith) (by linarith)
    · rintro rfl; refine ⟨hm₀_cc, ?_⟩
      rw [eqOn_denseDeriv_eta_one hα hm₀_cc]; dsimp [m₀]; field_simp [hγ.ne']; ring
  rw [denseMOne_of_nonempty ⟨m₀, by simp [hset]⟩, hset, csInf_singleton]

/-- When `α / 2 < (2 - δ) / (4 * gamma ℓ)`, `denseMOne δ ℓ 1 α = ⊤`. -/
theorem denseMOne_eta_one_eq_top {δ α : ℝ} {ℓ : ℕ∞} (hγ : 0 < gamma ℓ)
    (hα : 0 < α) (hm : α / 2 < (2 - δ) / (4 * gamma ℓ)) :
    denseMOne δ ℓ 1 α = ⊤ := by
  refine denseMOne_of_not_nonempty ?_
  rintro ⟨m, hm_mem⟩
  rw [mem_denseStationarySet_iff_denseDeriv_eq_zero] at hm_mem
  have hder := hm_mem.2; rw [eqOn_denseDeriv_eta_one hα hm_mem.1] at hder
  have hm_eq : m = (2 - δ) / (4 * gamma ℓ) := eq_div_of_mul_eq (by linarith) (by linarith)
  linarith [hm_mem.1.2]

private theorem denseMOne_eta_one_le_half_root {δ : ℝ} {ℓ : ℕ∞} (hδ : δ ∈ Set.Icc 1 2)
    (hγ : 3 / 8 ≤ gamma ℓ) :
    (2 - δ) / (4 * gamma ℓ) ≤ (1 + Real.sqrt (1 - (2 - δ) ^ 2 / (4 * gamma ℓ))) / 2 := by
  set x : ℝ := 2 - δ; set γ : ℝ := gamma ℓ
  have hx0 : 0 ≤ x := sub_nonneg.mpr hδ.2; have hx1 : x ≤ 1 := by dsimp [x]; linarith [hδ.1]
  have hγpos : 0 < γ := lt_of_lt_of_le (by norm_num) hγ
  suffices h : x / (2 * γ) - 1 ≤ Real.sqrt (1 - x ^ 2 / (4 * γ)) by
    have : x / (4 * γ) = (x / (2 * γ)) / 2 := by ring
    linarith
  rcases le_or_gt (x / (2 * γ) - 1) 0 with hle | _
  · exact hle.trans (Real.sqrt_nonneg _)
  · refine Real.le_sqrt_of_sq_le ?_
    have hdiff : 1 - x ^ 2 / (4 * γ) - (x / (2 * γ) - 1) ^ 2 =
        x * (4 * γ - x * (1 + γ)) / (4 * γ ^ 2) := by field_simp [hγpos.ne']; ring
    have hnn : 0 ≤ x * (4 * γ - x * (1 + γ)) / (4 * γ ^ 2) :=
      div_nonneg (mul_nonneg hx0 (sub_nonneg.mpr (by nlinarith))) (by positivity)
    linarith

private theorem eta_one_witness {δ : ℝ} {ℓ : ℕ∞} (hδ : δ ∈ Set.Icc 1 2) (hγ : 3 / 8 ≤ gamma ℓ) :
    let αs := 1 + Real.sqrt (1 - (2 - δ) ^ 2 / (4 * gamma ℓ))
    0 < αs ∧ (2 - δ) / (4 * gamma ℓ) ∈ Set.Icc 0 (αs / 2) ∧
      denseObj δ ℓ 1 αs ((2 - δ) / (4 * gamma ℓ)) = 0 := by
  have hγpos : 0 < gamma ℓ := lt_of_lt_of_le (by norm_num) hγ
  set D : ℝ := 1 - (2 - δ) ^ 2 / (4 * gamma ℓ)
  have hD_pos : 0 < D := by
    have hsq : (2 - δ) ^ 2 ≤ 1 := by nlinarith [hδ.1, hδ.2]
    have hdiv : (2 - δ) ^ 2 / (4 * gamma ℓ) ≤ 1 / (3 / 2) :=
      div_le_div₀ (by positivity) hsq (by norm_num) (by linarith)
    dsimp [D]; linarith
  set αs : ℝ := 1 + Real.sqrt D
  have hαs_pos : 0 < αs := by dsimp [αs]; linarith [Real.sqrt_pos.mpr hD_pos]
  have hm₀_cc : (2 - δ) / (4 * gamma ℓ) ∈ Set.Icc 0 (αs / 2) :=
    ⟨div_nonneg (sub_nonneg.mpr hδ.2) (by linarith), denseMOne_eta_one_le_half_root hδ hγ⟩
  refine ⟨hαs_pos, hm₀_cc, ?_⟩
  rw [denseObj_def, denseRatio_eta_one hγpos.le (gamma_le_half ℓ) hαs_pos hm₀_cc, binEntropyTwo_one]
  have hsq : αs ^ 2 / 2 - αs = (D - 1) / 2 := by
    have hrt : Real.sqrt D ^ 2 = D := Real.sq_sqrt hD_pos.le
    dsimp [αs]; nlinarith
  have hquad : -2 * gamma ℓ * ((2 - δ) / (4 * gamma ℓ)) ^ 2 +
      (2 - δ) * ((2 - δ) / (4 * gamma ℓ)) = (1 - D) / 2 := by
    dsimp [D]; field_simp [hγpos.ne']; ring
  linarith

/-- Closed form of `denseAlphaOne δ ℓ 1` when `δ ∈ [1, 2]` and `3 / 8 ≤ gamma ℓ`. -/
theorem denseAlphaOne_eta_one {δ : ℝ} {ℓ : ℕ∞} (hδ : δ ∈ Set.Icc 1 2)
    (hγ : 3 / 8 ≤ gamma ℓ) :
    denseAlphaOne δ ℓ 1 = ↑(1 + Real.sqrt (1 - (2 - δ) ^ 2 / (4 * gamma ℓ))) := by
  have hγpos : 0 < gamma ℓ := lt_of_lt_of_le (by norm_num) hγ
  set m₀ : ℝ := (2 - δ) / (4 * gamma ℓ)
  set D : ℝ := 1 - (2 - δ) ^ 2 / (4 * gamma ℓ)
  set αs : ℝ := 1 + Real.sqrt D
  obtain ⟨hαs_pos, hm₀_cc, hobj_m₀⟩ := eta_one_witness hδ hγ
  have hobj_eq : ∀ {α : ℝ}, 0 < α → m₀ ≤ α / 2 →
      denseObj δ ℓ 1 α m₀ = ((α - 1) ^ 2 - D) / 2 := fun {α} hα hm ↦ by
    rw [denseObj_def, denseRatio_eta_one hγpos.le (gamma_le_half ℓ) hα ⟨hm₀_cc.1, hm⟩,
      binEntropyTwo_one]
    dsimp [m₀, D]; field_simp [hγpos.ne']; ring
  have hαs_mem : αs ∈ denseAlphaOneSet δ ℓ 1 := by
    rw [mem_denseAlphaOneSet_iff]
    have hne : (denseStationarySet δ ℓ 1 αs).Nonempty := by
      refine ⟨m₀, mem_denseStationarySet_iff_denseDeriv_eq_zero.mpr ⟨hm₀_cc, ?_⟩⟩
      rw [eqOn_denseDeriv_eta_one hαs_pos hm₀_cc]; dsimp [m₀]; field_simp [hγpos.ne']; ring
    have hinf := WithTop.coe_injective
      ((denseMOne_of_nonempty hne).symm.trans (denseMOne_eta_one_eq hγpos hδ.2 hαs_pos hm₀_cc.2))
    exact ⟨hαs_pos, hne, by rw [hinf]; exact hobj_m₀⟩
  have hub : ∀ α ∈ denseAlphaOneSet δ ℓ 1, α ≤ αs := fun α hα ↦ by
    rw [mem_denseAlphaOneSet_iff] at hα; rcases hα with ⟨hα_pos, hne, hobj0⟩
    have hmem := (isClosed_denseStationarySet (by norm_num) hα_pos).csInf_mem hne
      (bddBelow_denseStationarySet δ ℓ 1 α)
    rw [mem_denseStationarySet_iff_denseDeriv_eq_zero] at hmem
    have hder := hmem.2; rw [eqOn_denseDeriv_eta_one hα_pos hmem.1] at hder
    have hinf_eq : sInf (denseStationarySet δ ℓ 1 α) = m₀ :=
      eq_div_of_mul_eq (by linarith) (by linarith)
    rw [hinf_eq] at hmem hobj0
    rw [hobj_eq hα_pos hmem.1.2] at hobj0
    have hle := Real.le_sqrt_of_sq_le (by linarith : (α - 1) ^ 2 ≤ D)
    dsimp [αs]; linarith
  rw [denseAlphaOne_of_nonempty ⟨αs, hαs_mem⟩]
  exact congrArg WithTop.some
    (le_antisymm (csSup_le ⟨αs, hαs_mem⟩ hub) (le_csSup ⟨αs, hub⟩ hαs_mem))

/-- Closed form of `denseAlphaZero δ ℓ 1` when `δ ∈ [1, 2]` and `3 / 8 ≤ gamma ℓ`. -/
theorem denseAlphaZero_eta_one {δ : ℝ} {ℓ : ℕ∞} (hδ : δ ∈ Set.Icc 1 2)
    (hγ : 3 / 8 ≤ gamma ℓ) :
    denseAlphaZero δ ℓ 1 = ↑(1 + Real.sqrt (1 - (2 - δ) ^ 2 / (4 * gamma ℓ))) := by
  have hγpos : 0 < gamma ℓ := lt_of_lt_of_le (by norm_num) hγ
  set m₀ : ℝ := (2 - δ) / (4 * gamma ℓ)
  set αs : ℝ := 1 + Real.sqrt (1 - (2 - δ) ^ 2 / (4 * gamma ℓ))
  obtain ⟨hαs_pos, hm₀_cc, hobj_m₀⟩ := eta_one_witness hδ hγ
  have hdiff : denseObj δ ℓ 1 αs (αs / 2) - denseObj δ ℓ 1 αs m₀ =
      -2 * gamma ℓ * (αs / 2 - m₀) ^ 2 := by
    rw [denseObj_def, denseObj_def,
      denseRatio_eta_one hγpos.le (gamma_le_half ℓ) hαs_pos ⟨by linarith, le_rfl⟩,
      denseRatio_eta_one hγpos.le (gamma_le_half ℓ) hαs_pos hm₀_cc, binEntropyTwo_one,
      show 2 - δ = 4 * gamma ℓ * m₀ by dsimp [m₀]; field_simp [hγpos.ne']]
    ring
  have hhalf_le : denseObj δ ℓ 1 αs (αs / 2) ≤ 0 := by
    have : -2 * gamma ℓ * (αs / 2 - m₀) ^ 2 ≤ 0 := by nlinarith [sq_nonneg (αs / 2 - m₀)]
    linarith
  have hαs_le := (denseObj_half_le_zero_iff (by linarith [hδ.1]) (by norm_num) hαs_pos).mp hhalf_le
  rw [denseAlphaZero_def, denseAlphaOne_eta_one hδ hγ]
  exact min_eq_left (WithTop.coe_le_coe.mpr hαs_le)

private theorem one_add_logb_denseRatio_pos {ℓ : ℕ∞} {η α m : ℝ} (hη : η ∈ Set.Ioc (3 / 4) 1)
    (hα : 0 < α) (hm : m ∈ Set.Icc 0 (α / 2)) :
    0 < 1 + Real.logb 2 (denseRatio (gamma ℓ) η α m) := by
  have hp := half_lt_denseRatio (gamma_nonneg ℓ) (gamma_le_half ℓ) hη hα hm
  have hlog : Real.logb 2 (1 / 2) < Real.logb 2 (denseRatio (gamma ℓ) η α m) :=
    Real.logb_lt_logb (by norm_num) (by norm_num) hp
  have hinv : Real.logb 2 (1 / 2 : ℝ) = -1 := by
    rw [one_div, Real.logb_inv, Real.logb_self_eq_one (by norm_num)]
  linarith

/-- At `δ = 2`, the only stationary point on `[0, α / 2]` is `0`. -/
theorem denseStationarySet_delta_two {η α : ℝ} {ℓ : ℕ∞} (hγ : 0 < gamma ℓ)
    (hη : η ∈ Set.Ioc (3 / 4) 1) (hα : 0 < α) :
    denseStationarySet 2 ℓ η α = {0} := by
  ext m; rw [mem_denseStationarySet_iff, Set.mem_singleton_iff]
  refine ⟨fun ⟨hm_cc, heq⟩ ↦ ?_, fun hm0 ↦ by subst hm0; exact ⟨⟨le_rfl, by linarith⟩, by simp⟩⟩
  have h1 := one_add_logb_denseRatio_pos (ℓ := ℓ) hη hα hm_cc
  rcases mul_eq_zero.mp (by linarith : 4 * gamma ℓ * m *
      (1 + Real.logb 2 (denseRatio (gamma ℓ) η α m)) = 0) with h0 | h0
  · exact (mul_eq_zero.mp h0).elim (fun h4 ↦ by linarith) id
  · linarith

/-- At `δ = 2`, `denseMOne 2 ℓ η α = 0`. -/
theorem denseMOne_delta_two {η α : ℝ} {ℓ : ℕ∞} (hγ : 0 < gamma ℓ)
    (hη : η ∈ Set.Ioc (3 / 4) 1) (hα : 0 < α) : denseMOne 2 ℓ η α = 0 := by
  have hset := denseStationarySet_delta_two hγ hη hα
  rw [denseMOne_of_nonempty ⟨0, by simp [hset]⟩, hset, csInf_singleton]; rfl

/-- At `δ = 2`, `denseAlphaOne 2 ℓ η = ↑(2 / (1 - binEntropyTwo η))`. -/
theorem denseAlphaOne_delta_two {η : ℝ} {ℓ : ℕ∞} (hγ : 0 < gamma ℓ)
    (hη : η ∈ Set.Ioc (3 / 4) 1) :
    denseAlphaOne 2 ℓ η = ↑(2 / (1 - binEntropyTwo η)) := by
  have h1H : 0 < 1 - binEntropyTwo η := sub_pos.mpr (binEntropyTwo_lt_one (by linarith [hη.1]))
  set β : ℝ := 2 / (1 - binEntropyTwo η)
  have hset : denseAlphaOneSet 2 ℓ η = {β} := by
    ext α; rw [mem_denseAlphaOneSet_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨hα, _, heq⟩
      rw [denseStationarySet_delta_two hγ hη hα, csInf_singleton, denseObj_def,
        denseRatio_zero hα.ne'] at heq
      rcases mul_eq_zero.mp (by linarith : (α / 2) * (α * (1 - binEntropyTwo η) - 2) = 0) with
        h0 | h0
      · linarith
      · exact eq_div_of_mul_eq h1H.ne' (by linarith)
    · rintro rfl; have hβ_pos : 0 < β := div_pos (by norm_num) h1H
      have hs := denseStationarySet_delta_two hγ hη hβ_pos
      refine ⟨hβ_pos, ⟨0, by simp [hs]⟩, ?_⟩
      rw [hs, csInf_singleton, denseObj_def, denseRatio_zero hβ_pos.ne']
      have hmul : β * (1 - binEntropyTwo η) = 2 := by dsimp [β]; field_simp [h1H.ne']
      nlinarith
  rw [denseAlphaOne_of_nonempty ⟨β, by simp [hset]⟩, hset, csSup_singleton]

/-- At `δ = 2`, `denseAlphaZero 2 ℓ η = ↑(2 / (1 - binEntropyTwo η))`. -/
theorem denseAlphaZero_delta_two {η : ℝ} {ℓ : ℕ∞} (hγ : 0 < gamma ℓ)
    (hη : η ∈ Set.Ioc (3 / 4) 1) :
    denseAlphaZero 2 ℓ η = ↑(2 / (1 - binEntropyTwo η)) := by
  have h1H : 0 < 1 - binEntropyTwo η := sub_pos.mpr (binEntropyTwo_lt_one (by linarith [hη.1]))
  set β : ℝ := 2 / (1 - binEntropyTwo η)
  have hβ_pos : 0 < β := div_pos (by norm_num) h1H
  have hanti : StrictAntiOn (denseObj 2 ℓ η β) (Set.Icc 0 (β / 2)) := by
    refine strictAntiOn_of_deriv_neg (convex_Icc 0 (β / 2)) (continuousOn_denseObj hβ_pos) ?_
    rw [interior_Icc]; intro m hm
    rw [(hasDerivAt_denseObj hη hβ_pos ⟨hm.1.le, hm.2.le⟩).deriv, denseDeriv_apply]
    have h1 := one_add_logb_denseRatio_pos (ℓ := ℓ) hη hβ_pos ⟨hm.1.le, hm.2.le⟩
    have hm_pos : 0 < m := hm.1
    have hmul : 0 < 4 * gamma ℓ * m * (1 + Real.logb 2 (denseRatio (gamma ℓ) η β m)) := by
      positivity
    linarith
  have hhalf_lt := hanti ⟨le_rfl, by linarith⟩ ⟨by linarith, le_rfl⟩ (by linarith)
  have hzero : denseObj 2 ℓ η β 0 = 0 := by
    rw [denseObj_def, denseRatio_zero hβ_pos.ne']
    have hmul : β * (1 - binEntropyTwo η) = 2 := by dsimp [β]; field_simp [h1H.ne']
    nlinarith
  rw [denseAlphaZero_def, denseAlphaOne_delta_two hγ hη]
  exact min_eq_left (WithTop.coe_le_coe.mpr
    ((denseObj_half_le_zero_iff (by norm_num) hη hβ_pos).mp (by linarith)))

/-! ### Strict Improvement Over `2 / (1 - H(η))` and Positive-Exponent Extraction -/

/-- Universal upper bound `denseObj δ ℓ η α m ≤ (α / 2) * (α - δ)` on `[0, α / 2]`. -/
theorem denseObj_le_half_mul_sub {δ η α m : ℝ} {ℓ : ℕ∞} (hδ : δ ≤ 2)
    (hη : η ∈ Set.Ioc (3 / 4) 1) (hα : 0 < α) (hm : m ∈ Set.Icc 0 (α / 2)) :
    denseObj δ ℓ η α m ≤ (α / 2) * (α - δ) := by
  have hp_lo := half_lt_denseRatio (gamma_nonneg ℓ) (gamma_le_half ℓ) hη hα hm
  have hp_hi := denseRatio_le_one (gamma_nonneg ℓ) (gamma_le_half ℓ) hη hα hm
  have hH_nn : 0 ≤ binEntropyTwo (denseRatio (gamma ℓ) η α m) :=
    binEntropyTwo_nonneg (by linarith) hp_hi
  have hu_nn := (denseDenom_pos (gamma_nonneg ℓ) (gamma_le_half ℓ) hα hm).le
  have hterm1 : (α ^ 2 / 2 - 2 * gamma ℓ * m ^ 2) *
      (1 - binEntropyTwo (denseRatio (gamma ℓ) η α m)) ≤ α ^ 2 / 2 := by
    have hle := mul_le_mul_of_nonneg_left (by linarith : 1 - binEntropyTwo _ ≤ 1) hu_nn
    linarith [show 0 ≤ 2 * gamma ℓ * m ^ 2 by have := gamma_nonneg ℓ; positivity]
  have hterm2 := mul_le_mul_of_nonneg_left hm.2 (sub_nonneg.mpr hδ)
  rw [denseObj_def]
  linarith [show α ^ 2 / 2 - α + (2 - δ) * (α / 2) = (α / 2) * (α - δ) by ring]

/-- Lower bound `δ ≤ denseAlphaTwo δ ℓ η` for `0 < δ ≤ 2` and `η ∈ (3 / 4, 1]`. -/
theorem le_denseAlphaTwo {δ η : ℝ} {ℓ : ℕ∞} (hδ₀ : 0 < δ) (hδ₂ : δ ≤ 2)
    (hη : η ∈ Set.Ioc (3 / 4) 1) : δ ≤ denseAlphaTwo δ ℓ η :=
  (denseObj_half_le_zero_iff hδ₀ hη hδ₀).mp (by
    simpa using denseObj_le_half_mul_sub (ℓ := ℓ) hδ₂ hη hδ₀ ⟨by linarith, le_rfl⟩)

/-- Finiteness of `denseAlphaZero δ ℓ η` (`≠ ⊤`). -/
theorem denseAlphaZero_ne_top (δ : ℝ) (ℓ : ℕ∞) (η : ℝ) : denseAlphaZero δ ℓ η ≠ ⊤ := by
  rw [denseAlphaZero_def, ← WithTop.lt_top_iff_ne_top]
  exact lt_of_le_of_lt (min_le_right _ _) (WithTop.coe_lt_top _)

/-- Every `α ∈ denseAlphaOneSet δ ℓ η` stays uniformly below `2 / (1 - binEntropyTwo η)` by at
least `(2 - δ) ^ 2 / (8 * gamma ℓ)` when `δ < 2`, `0 < gamma ℓ`, and `η ∈ (3 / 4, 1]`. -/
theorem denseAlphaOneSet_le_sub_gap {δ η α : ℝ} {ℓ : ℕ∞} (hδ : δ < 2)
    (hγ : 0 < gamma ℓ) (hη : η ∈ Set.Ioc (3 / 4) 1) (hα : α ∈ denseAlphaOneSet δ ℓ η) :
    α ≤ 2 / (1 - binEntropyTwo η) - (2 - δ) ^ 2 / (8 * gamma ℓ) := by
  rw [mem_denseAlphaOneSet_iff] at hα; rcases hα with ⟨hα_pos, hne, hobj0⟩
  have hγ₀ := gamma_nonneg ℓ; have hγ₁ := gamma_le_half ℓ
  have h1H : 0 < 1 - binEntropyTwo η := sub_pos.mpr (binEntropyTwo_lt_one (by linarith [hη.1]))
  set m₁ : ℝ := sInf (denseStationarySet δ ℓ η α)
  have hm₁_mem := (isClosed_denseStationarySet hη hα_pos).csInf_mem hne
    (bddBelow_denseStationarySet δ ℓ η α)
  have hm₁_stat := mem_denseStationarySet_iff_denseDeriv_eq_zero.mp hm₁_mem
  have hm₁_eq := ((mem_denseStationarySet_iff _ _ _ _ _).mp hm₁_mem).2
  have hp₁_pos : 0 < denseRatio (gamma ℓ) η α m₁ :=
    lt_trans (by norm_num) (half_lt_denseRatio hγ₀ hγ₁ hη hα_pos hm₁_stat.1)
  have hlog₁_le := Real.logb_nonpos (by norm_num : (1 : ℝ) < 2) hp₁_pos.le
    (denseRatio_le_one hγ₀ hγ₁ hη hα_pos hm₁_stat.1)
  have h1log₁_pos := one_add_logb_denseRatio_pos (ℓ := ℓ) hη hα_pos hm₁_stat.1
  set mmin : ℝ := (2 - δ) / (4 * gamma ℓ)
  have hmmin_pos : 0 < mmin := div_pos (sub_pos.mpr hδ) (by linarith)
  have hmmin_le : mmin ≤ m₁ :=
    (div_le_iff₀' (by linarith : 0 < 4 * gamma ℓ)).mpr (by nlinarith [hm₁_stat.1.1])
  have h_obj_mono : denseObj δ ℓ η α mmin ≤ denseObj δ ℓ η α m₁ := by
    have hderiv_nn : ∀ x ∈ Set.Ioo 0 m₁, 0 ≤ deriv (denseObj δ ℓ η α) x := fun x hx ↦ by
      have hx_cc : x ∈ Set.Icc 0 (α / 2) := ⟨hx.1.le, hx.2.le.trans hm₁_stat.1.2⟩
      rw [(hasDerivAt_denseObj hη hα_pos hx_cc).deriv]
      by_contra hlt; push Not at hlt
      have hd0 : 0 < denseDeriv δ ℓ η α 0 := by
        rw [denseDeriv_apply, mul_zero, zero_mul, zero_add]; linarith
      obtain ⟨r, hr_cc, hr0⟩ := intermediate_value_Icc' hx.1.le
        ((continuousOn_denseDeriv hη hα_pos).mono (Set.Icc_subset_Icc le_rfl hx_cc.2))
        ⟨hlt.le, hd0.le⟩
      have := csInf_le (bddBelow_denseStationarySet δ ℓ η α)
        (mem_denseStationarySet_iff_denseDeriv_eq_zero.mpr ⟨⟨hr_cc.1, hr_cc.2.trans hx_cc.2⟩, hr0⟩)
      linarith [hx.2, hr_cc.2]
    have hmono : MonotoneOn (denseObj δ ℓ η α) (Set.Icc 0 m₁) :=
      monotoneOn_of_deriv_nonneg (convex_Icc 0 m₁)
        ((continuousOn_denseObj hα_pos).mono (Set.Icc_subset_Icc le_rfl hm₁_stat.1.2))
        (by rw [interior_Icc]; exact fun x hx ↦ (hasDerivAt_denseObj hη hα_pos
          ⟨hx.1.le, hx.2.le.trans hm₁_stat.1.2⟩).differentiableAt.differentiableWithinAt)
        (by rwa [interior_Icc])
    exact hmono ⟨hmmin_pos.le, hmmin_le⟩ ⟨hm₁_stat.1.1, le_rfl⟩ hmmin_le
  set h : ℝ → ℝ := fun m ↦ denseObj δ ℓ η α m - ((2 - δ) * m - 2 * gamma ℓ * m ^ 2)
  have hh_deriv : ∀ m ∈ Set.Icc 0 mmin,
      HasDerivAt h (-4 * gamma ℓ * m * Real.logb 2 (denseRatio (gamma ℓ) η α m)) m := fun m hm ↦ by
    have hm_cc : m ∈ Set.Icc 0 (α / 2) := ⟨hm.1, hm.2.trans (hmmin_le.trans hm₁_stat.1.2)⟩
    have hd2 : HasDerivAt (fun x : ℝ ↦ (2 - δ) * x - 2 * gamma ℓ * x ^ 2)
        ((2 - δ) - 4 * gamma ℓ * m) m :=
      (((hasDerivAt_id' m).const_mul (2 - δ)).fun_sub
        ((hasDerivAt_pow 2 m).const_mul (2 * gamma ℓ))).congr_deriv (by ring)
    exact ((hasDerivAt_denseObj hη hα_pos hm_cc).fun_sub hd2).congr_deriv
      (by rw [denseDeriv_apply]; ring)
  have hh_mono : MonotoneOn h (Set.Icc 0 mmin) :=
    monotoneOn_of_deriv_nonneg (convex_Icc 0 mmin)
      (fun m hm ↦ (hh_deriv m hm).continuousAt.continuousWithinAt)
      (by rw [interior_Icc]; exact fun m hm ↦
        (hh_deriv m ⟨hm.1.le, hm.2.le⟩).differentiableAt.differentiableWithinAt)
      (by rw [interior_Icc]; intro m hm
          have hm_cc : m ∈ Set.Icc 0 (α / 2) :=
            ⟨hm.1.le, hm.2.le.trans (hmmin_le.trans hm₁_stat.1.2)⟩
          rw [(hh_deriv m ⟨hm.1.le, hm.2.le⟩).deriv]
          have hp_pos : 0 < denseRatio (gamma ℓ) η α m :=
            lt_trans (by norm_num) (half_lt_denseRatio hγ₀ hγ₁ hη hα_pos hm_cc)
          exact mul_nonneg_of_nonpos_of_nonpos (by nlinarith [hm.1])
            (Real.logb_nonpos (by norm_num) hp_pos.le (denseRatio_le_one hγ₀ hγ₁ hη hα_pos hm_cc)))
  have h0_le := hh_mono ⟨le_rfl, hmmin_pos.le⟩ ⟨hmmin_pos.le, le_rfl⟩ hmmin_pos.le
  have hquad : (2 - δ) * mmin - 2 * gamma ℓ * mmin ^ 2 = (2 - δ) ^ 2 / (8 * gamma ℓ) := by
    dsimp [mmin]; field_simp [hγ.ne']; ring
  have hobj_0 : h 0 = (α ^ 2 / 2) * (1 - binEntropyTwo η) - α := by
    simp only [h, denseObj_def, denseRatio_zero hα_pos.ne']; ring
  have h_le_c : (α ^ 2 / 2) * (1 - binEntropyTwo η) - α ≤ -((2 - δ) ^ 2 / (8 * gamma ℓ)) := by
    have : h mmin ≤ -((2 - δ) ^ 2 / (8 * gamma ℓ)) := by dsimp [h]; linarith
    linarith
  set c : ℝ := (2 - δ) ^ 2 / (8 * gamma ℓ); set s : ℝ := 1 - binEntropyTwo η
  have hc0 : 0 ≤ c := by dsimp [c]; positivity
  have hαs_le : α * s ≤ 2 := by
    have : α * (2 - α * s) ≥ 0 := by linarith
    nlinarith
  have hprod : 0 ≤ α * s * (2 / s - α - c) := by
    have hmul1 : c * (α * s) ≤ 2 * c := by linarith [mul_le_mul_of_nonneg_left hαs_le hc0]
    have hmul2 : α * s * (2 / s - α - c) = 2 * (α - (α ^ 2 / 2) * s) - c * (α * s) := by
      rw [show α * s * (2 / s - α - c) = α * (2 / s * s) - α ^ 2 * s - c * (α * s) by ring,
        div_mul_cancel₀ 2 h1H.ne']; ring
    linarith
  have hαs_pos : 0 < α * s := mul_pos hα_pos h1H
  nlinarith

private theorem mem_denseAlphaOneSet_delta_two_eq {η α : ℝ} {ℓ : ℕ∞}
    (hα : α ∈ denseAlphaOneSet 2 ℓ η) :
    α * (1 - binEntropyTwo η) = 2 := by
  rw [mem_denseAlphaOneSet_iff] at hα; rcases hα with ⟨hα_pos, hst_ne, hobj0⟩
  have h0_mem : (0 : ℝ) ∈ denseStationarySet 2 ℓ η α :=
    (mem_denseStationarySet_iff _ _ _ _ _).mpr ⟨⟨le_rfl, by linarith⟩, by simp⟩
  have hinf : sInf (denseStationarySet 2 ℓ η α) = 0 :=
    le_antisymm (csInf_le (bddBelow_denseStationarySet 2 ℓ η α) h0_mem)
      (le_csInf hst_ne fun _ hm ↦ ((mem_denseStationarySet_iff _ _ _ _ _).mp hm).1.1)
  rw [hinf, denseObj_def, denseRatio_zero hα_pos.ne'] at hobj0
  rcases mul_eq_zero.mp (by linarith : (α / 2) * (α * (1 - binEntropyTwo η) - 2) = 0) with
    h0 | h0 <;> linarith

/-- Boundedness above of `denseAlphaOneSet δ ℓ η` for `δ ≤ 2` and `η ∈ (3 / 4, 1]`. -/
theorem bddAbove_denseAlphaOneSet {δ η : ℝ} (ℓ : ℕ∞) (hδ : δ ≤ 2)
    (hη : η ∈ Set.Ioc (3 / 4) 1) :
    BddAbove (denseAlphaOneSet δ ℓ η) := by
  have h1H : 0 < 1 - binEntropyTwo η := sub_pos.mpr (binEntropyTwo_lt_one (by linarith [hη.1]))
  refine ⟨2 / (1 - binEntropyTwo η), fun α hα ↦ ?_⟩
  rcases eq_or_lt_of_le hδ with rfl | hδ_lt
  · exact (eq_div_of_mul_eq h1H.ne' (mem_denseAlphaOneSet_delta_two_eq hα)).le
  · rcases eq_or_lt_of_le (gamma_nonneg ℓ) with hγ0 | hγ_pos
    · rw [mem_denseAlphaOneSet_iff] at hα; rcases hα with ⟨_, ⟨m, hm⟩, _⟩
      have hder := (mem_denseStationarySet_iff_denseDeriv_eq_zero.mp hm).2
      rw [denseDeriv_of_gamma_eq_zero hγ0.symm] at hder; linarith
    · have hgap := denseAlphaOneSet_le_sub_gap hδ_lt hγ_pos hη hα
      have hnn : 0 ≤ (2 - δ) ^ 2 / (8 * gamma ℓ) := by positivity
      linarith

/-- Lower bound `↑δ ≤ denseAlphaZero δ ℓ η` for `δ ∈ [1, 2]` and `η ∈ (3 / 4, 1]`. -/
theorem le_denseAlphaZero {δ η : ℝ} {ℓ : ℕ∞} (hδ : δ ∈ Set.Icc 1 2)
    (hη : η ∈ Set.Ioc (3 / 4) 1) :
    (δ : WithTop ℝ) ≤ denseAlphaZero δ ℓ η := by
  have hδ₀ : 0 < δ := by linarith [hδ.1]
  rw [denseAlphaZero_def]
  refine le_min ?_ (WithTop.coe_le_coe.mpr (le_denseAlphaTwo hδ₀ hδ.2 hη))
  by_cases hne : (denseAlphaOneSet δ ℓ η).Nonempty
  · rw [denseAlphaOne_of_nonempty hne, WithTop.coe_le_coe]
    obtain ⟨α, hα⟩ := hne
    have hα' := hα; rw [mem_denseAlphaOneSet_iff] at hα'
    rcases hα' with ⟨hα_pos, hst_ne, heq⟩
    have hm_mem := (isClosed_denseStationarySet hη hα_pos).csInf_mem hst_ne
      (bddBelow_denseStationarySet δ ℓ η α)
    have hneg := denseObj_le_half_mul_sub (ℓ := ℓ) hδ.2 hη hα_pos
      ((mem_denseStationarySet_iff _ _ _ _ _).mp hm_mem).1
    have hδα : δ ≤ α := by
      by_contra hlt; push Not at hlt
      have : (α / 2) * (α - δ) < 0 := mul_neg_of_pos_of_neg (by linarith) (sub_neg.mpr hlt)
      linarith
    exact hδα.trans (le_csSup (bddAbove_denseAlphaOneSet ℓ hδ.2 hη) hα)
  · rw [denseAlphaOne_of_not_nonempty hne]; exact le_top

private theorem continuousOn_sSup_denseObj {δ η β : ℝ} {ℓ : ℕ∞} (hδ₀ : 0 < δ) :
    ContinuousOn (fun α ↦ sSup (denseObj δ ℓ η α '' Set.Icc 0 (α / 2))) (Set.Icc δ β) := by
  let Φ : ℝ × ℝ → ℝ := fun p ↦ denseObj δ ℓ η p.1 (p.2 * (p.1 / 2))
  let K : Set (ℝ × ℝ) := Set.Icc δ β ×ˢ Set.Icc 0 1
  have hK : IsCompact K := isCompact_Icc.prod isCompact_Icc
  have hcont_Φ : ContinuousOn Φ K := by
    have hden_pos : ∀ p ∈ K, 0 < p.1 ^ 2 / 2 - 2 * gamma ℓ * (p.2 * (p.1 / 2)) ^ 2 := by
      rintro ⟨a, t⟩ ⟨ha, ht⟩
      have ha0 : 0 < a := lt_of_lt_of_le hδ₀ ha.1
      exact denseDenom_pos (gamma_nonneg ℓ) (gamma_le_half ℓ) ha0
        ⟨mul_nonneg ht.1 (by linarith), mul_le_of_le_one_left (by linarith) ht.2⟩
    have hnum : ContinuousOn (fun p : ℝ × ℝ ↦
        η * p.1 ^ 2 / 2 - 2 * gamma ℓ * (p.2 * (p.1 / 2)) ^ 2) K :=
      ((continuousOn_const.mul (continuousOn_fst.pow 2)).div_const 2).sub
        (continuousOn_const.mul ((continuousOn_snd.mul (continuousOn_fst.div_const 2)).pow 2))
    have hden : ContinuousOn (fun p : ℝ × ℝ ↦
        p.1 ^ 2 / 2 - 2 * gamma ℓ * (p.2 * (p.1 / 2)) ^ 2) K :=
      ((continuousOn_fst.pow 2).div_const 2).sub
        (continuousOn_const.mul ((continuousOn_snd.mul (continuousOn_fst.div_const 2)).pow 2))
    have hrat : ContinuousOn (fun p : ℝ × ℝ ↦ denseRatio (gamma ℓ) η p.1 (p.2 * (p.1 / 2))) K :=
      (hnum.div hden fun p hp ↦ (hden_pos p hp).ne').congr fun p _ ↦
        denseRatio_def (gamma ℓ) η p.1 (p.2 * (p.1 / 2))
    refine (((hden.mul ((continuousOn_const (c := (1 : ℝ))).sub
        (continuous_binEntropyTwo.comp_continuousOn hrat))).sub continuousOn_fst).add
        ((continuousOn_const (c := 2 - δ)).mul
          (continuousOn_snd.mul (continuousOn_fst.div_const 2)))).congr fun p _ ↦
      denseObj_def δ ℓ η p.1 (p.2 * (p.1 / 2))
  have huc := hK.uniformContinuousOn_of_continuous hcont_Φ
  have himg : ∀ a ∈ Set.Icc δ β,
      denseObj δ ℓ η a '' Set.Icc 0 (a / 2) = (fun t ↦ Φ (a, t)) '' Set.Icc 0 1 := fun a ha ↦ by
    have ha0 : 0 < a := lt_of_lt_of_le hδ₀ ha.1
    ext y; simp only [Set.mem_image]
    exact ⟨fun ⟨m, hm, hm_eq⟩ ↦ ⟨m / (a / 2), ⟨div_nonneg hm.1 (by linarith),
        (div_le_one (by linarith : 0 < a / 2)).mpr hm.2⟩,
        by simp only [Φ]; rwa [div_mul_cancel₀ _ (by linarith : a / 2 ≠ 0)]⟩,
      fun ⟨t, ht, ht_eq⟩ ↦ ⟨t * (a / 2),
        ⟨mul_nonneg ht.1 (by linarith), mul_le_of_le_one_left (by linarith) ht.2⟩, ht_eq⟩⟩
  have hbdd : ∀ a ∈ Set.Icc δ β, BddAbove ((fun t ↦ Φ (a, t)) '' Set.Icc 0 1) := fun a ha ↦ by
    obtain ⟨t₀, _, ht₀⟩ := isCompact_Icc.exists_isMaxOn ⟨0, le_rfl, zero_le_one⟩
      (hcont_Φ.comp (continuousOn_const.prodMk continuousOn_id) fun t ht ↦ ⟨ha, ht⟩)
    exact ⟨Φ (a, t₀), fun _ ⟨t, ht, hy⟩ ↦ hy ▸ ht₀ ht⟩
  refine Metric.continuousOn_iff.mpr fun a ha ε hε ↦ ?_
  obtain ⟨δu, hδu_pos, hδu⟩ := Metric.uniformContinuousOn_iff.mp huc (ε / 2) (by linarith)
  refine ⟨δu, hδu_pos, fun a' ha' hdist ↦ ?_⟩
  rw [himg a ha, himg a' ha']
  have hstep : ∀ u ∈ Set.Icc δ β, ∀ v ∈ Set.Icc δ β, dist u v < δu →
      sSup ((fun t ↦ Φ (u, t)) '' Set.Icc 0 1) ≤
        sSup ((fun t ↦ Φ (v, t)) '' Set.Icc 0 1) + ε / 2 := fun u hu v hv huv ↦ by
    refine csSup_le ⟨Φ (u, 0), 0, ⟨le_rfl, zero_le_one⟩, rfl⟩ ?_
    rintro _ ⟨t, ht, rfl⟩
    have hd_pair : dist (u, t) (v, t) < δu := by
      rwa [Prod.dist_eq, dist_self, max_eq_left dist_nonneg]
    have h1 := (abs_lt.mp (Real.dist_eq (Φ (u, t)) (Φ (v, t)) ▸
      hδu (u, t) ⟨hu, ht⟩ (v, t) ⟨hv, ht⟩ hd_pair)).2
    have h2 := le_csSup (hbdd v hv) ⟨t, ht, rfl⟩
    linarith
  have hle1 := hstep a' ha' a ha hdist
  have hle2 := hstep a ha a' ha' (dist_comm a' a ▸ hdist)
  rw [Real.dist_eq, abs_lt]; constructor <;> linarith

/-- Strict improvement over `2 / (1 - H(η))` whenever `δ ∈ [1, 2)` and `η ∈ (3 / 4, 1]`:
`denseAlphaZero δ ℓ η < ↑(2 / (1 - binEntropyTwo η))`. -/
theorem denseAlphaZero_lt_two_div {δ η : ℝ} (ℓ : ℕ∞) (hδ : δ ∈ Set.Ico 1 2)
    (hη : η ∈ Set.Ioc (3 / 4) 1) :
    denseAlphaZero δ ℓ η < ↑(2 / (1 - binEntropyTwo η)) := by
  have h1H : 0 < 1 - binEntropyTwo η := sub_pos.mpr (binEntropyTwo_lt_one (by linarith [hη.1]))
  set β : ℝ := 2 / (1 - binEntropyTwo η)
  have hβ_pos : 0 < β := div_pos (by norm_num) h1H
  have h2_le_β : 2 ≤ β :=
    (le_div_iff₀ h1H).mpr (by linarith [binEntropyTwo_nonneg (by linarith [hη.1]) hη.2])
  rcases lt_or_ge (denseAlphaTwo δ ℓ η) β with hlt | hβ_le
  · exact lt_of_le_of_lt (by rw [denseAlphaZero_def]; exact min_le_right _ _)
      (WithTop.coe_lt_coe.mpr hlt)
  · have hγ_pos : 0 < gamma ℓ := by
      rcases eq_or_lt_of_le (gamma_nonneg ℓ) with hγ0 | hγ_pos
      · exfalso
        have h2eq : denseAlphaTwo δ ℓ η = δ / (1 - binEntropyTwo η) := by
          rw [denseAlphaTwo_eq ℓ (by linarith [hδ.1]) hη, ← hγ0]; simp
        have hlt : denseAlphaTwo δ ℓ η < β := by
          rw [h2eq]; exact div_lt_div_of_pos_right hδ.2 h1H
        linarith
      · exact hγ_pos
    let g : ℝ → ℝ := fun α ↦ sSup (denseObj δ ℓ η α '' Set.Icc 0 (α / 2))
    have hδ₀ : 0 < δ := by linarith [hδ.1]
    have hg_δ : g δ ≤ 0 := csSup_le ⟨denseObj δ ℓ η δ 0, 0, ⟨le_rfl, by linarith⟩, rfl⟩
      fun _ ⟨m, hm, hy⟩ ↦ by
        subst hy; linarith [denseObj_le_half_mul_sub (ℓ := ℓ) hδ.2.le hη hδ₀ hm]
    have hg_β : 0 < g β := by
      have h0 : denseObj δ ℓ η β 0 = 0 := by
        rw [denseObj_def, denseRatio_zero hβ_pos.ne']
        have hmul : β * (1 - binEntropyTwo η) = 2 := by dsimp [β]; field_simp [h1H.ne']
        nlinarith
      obtain ⟨m₀, hm₀, hm₀_gt⟩ := exists_denseObj_gt_zero_at_zero (ℓ := ℓ) hδ.2 hη hβ_pos
      obtain ⟨m_max, _, hm_ismax⟩ := isCompact_Icc.exists_isMaxOn ⟨0, le_rfl, by linarith⟩
        (continuousOn_denseObj (δ := δ) (ℓ := ℓ) (η := η) hβ_pos)
      exact lt_of_lt_of_le (by linarith) (le_csSup ⟨denseObj δ ℓ η β m_max,
        fun _ ⟨m, hm, hy⟩ ↦ hy ▸ hm_ismax hm⟩ ⟨m₀, ⟨hm₀.1.le, hm₀.2.le⟩, rfl⟩)
    obtain ⟨αs, hαs_cc, hg_αs⟩ := intermediate_value_Icc (by linarith [hδ.2] : δ ≤ β)
      (continuousOn_sSup_denseObj (δ := δ) (ℓ := ℓ) (η := η) hδ₀) ⟨hg_δ, hg_β.le⟩
    change g αs = 0 at hg_αs
    have hαs_pos : 0 < αs := lt_of_lt_of_le hδ₀ hαs_cc.1
    have hαs_lt : αs < β := lt_of_le_of_ne hαs_cc.2 fun h ↦ by
      have h' : g αs = g β := congrArg g h
      rw [hg_αs] at h'; linarith
    obtain ⟨mₛ, hmₛ_cc, hmₛ_max⟩ := isCompact_Icc.exists_isMaxOn ⟨0, le_rfl, by linarith⟩
      (continuousOn_denseObj (δ := δ) (ℓ := ℓ) (η := η) hαs_pos)
    have hmₛ_eq : denseObj δ ℓ η αs mₛ = 0 := by
      have hsup : g αs = denseObj δ ℓ η αs mₛ :=
        le_antisymm (csSup_le ⟨denseObj δ ℓ η αs mₛ, mₛ, hmₛ_cc, rfl⟩
          fun _ ⟨m, hm, hy⟩ ↦ hy ▸ hmₛ_max hm)
          (le_csSup ⟨denseObj δ ℓ η αs mₛ, fun _ ⟨m, hm, hy⟩ ↦ hy ▸ hmₛ_max hm⟩
            ⟨mₛ, hmₛ_cc, rfl⟩)
      rw [← hsup, hg_αs]
    have hmₛ_0 : 0 < mₛ := lt_of_le_of_ne hmₛ_cc.1 fun h0 ↦ by
      obtain ⟨m', hm', hm'_gt⟩ := exists_denseObj_gt_zero_at_zero (ℓ := ℓ) hδ.2 hη hαs_pos
      have hle : denseObj δ ℓ η αs m' ≤ denseObj δ ℓ η αs mₛ := hmₛ_max ⟨hm'.1.le, hm'.2.le⟩
      rw [← h0] at hle; linarith
    have hmₛ_half : mₛ < αs / 2 := lt_of_le_of_ne hmₛ_cc.2 fun hhalf ↦ by
      have hneg :=
        (denseObj_half_lt_zero_iff (ℓ := ℓ) hδ₀ hη hαs_pos).mpr (lt_of_lt_of_le hαs_lt hβ_le)
      rw [← hhalf, hmₛ_eq] at hneg; exact lt_irrefl 0 hneg
    obtain ⟨hne, hm_inf, _⟩ := denseMOne_eq_of_isLocalMax hδ.2 hη hαs_pos ⟨hmₛ_0, hmₛ_half⟩
      (hmₛ_max.isLocalMax (Icc_mem_nhds hmₛ_0 hmₛ_half))
    have hαs_mem : αs ∈ denseAlphaOneSet δ ℓ η :=
      (mem_denseAlphaOneSet_iff _ _ _ _).mpr ⟨hαs_pos, hne, by rw [← hm_inf]; exact hmₛ_eq⟩
    have hsup_lt : sSup (denseAlphaOneSet δ ℓ η) < β := by
      have hle := csSup_le ⟨αs, hαs_mem⟩ fun α hα ↦ denseAlphaOneSet_le_sub_gap hδ.2 hγ_pos hη hα
      have hgap_pos : 0 < (2 - δ) ^ 2 / (8 * gamma ℓ) :=
        div_pos (sq_pos_of_pos (sub_pos.mpr hδ.2)) (by linarith)
      linarith
    rw [denseAlphaZero_def, denseAlphaOne_of_nonempty ⟨αs, hαs_mem⟩]
    exact lt_of_le_of_lt (min_le_left _ _) (WithTop.coe_lt_coe.mpr hsup_lt)

/-- Whenever `denseAlphaZero δ ℓ η < ↑α`, we have `0 < α` and there exists `m ∈ [0, α / 2]` with
`0 < denseObj δ ℓ η α m`. -/
theorem exists_denseObj_pos_of_denseAlphaZero_lt {δ η α : ℝ} {ℓ : ℕ∞} (hδ : δ ∈ Set.Icc 1 2)
    (hη : η ∈ Set.Ioc (3 / 4) 1) (hα_gt : denseAlphaZero δ ℓ η < ↑α) :
    0 < α ∧ ∃ m ∈ Set.Icc 0 (α / 2), 0 < denseObj δ ℓ η α m := by
  have hα_pos : 0 < α := by
    have hle : (δ : WithTop ℝ) < ↑α := lt_of_le_of_lt (le_denseAlphaZero hδ hη) hα_gt
    rw [WithTop.coe_lt_coe] at hle; linarith [hδ.1]
  refine ⟨hα_pos, ?_⟩
  rw [denseAlphaZero_def, min_lt_iff] at hα_gt
  rcases hα_gt with hα₁ | hα₂
  · have hne : (denseAlphaOneSet δ ℓ η).Nonempty := by
      by_contra hemp; rw [denseAlphaOne_of_not_nonempty hemp] at hα₁
      exact not_lt_of_ge le_top (lt_trans hα₁ (WithTop.coe_lt_top α))
    rw [denseAlphaOne_of_nonempty hne, WithTop.coe_lt_coe] at hα₁
    obtain ⟨α₁, hα₁_mem⟩ := hne
    have hα₁_lt : α₁ < α :=
      lt_of_le_of_lt (le_csSup (bddAbove_denseAlphaOneSet ℓ hδ.2 hη) hα₁_mem) hα₁
    have hα₁' := hα₁_mem; rw [mem_denseAlphaOneSet_iff] at hα₁'
    rcases hα₁' with ⟨hα₁_pos, hst_ne, heq⟩
    rcases eq_or_lt_of_le (gamma_nonneg ℓ) with hγ0 | hγ_pos
    · rcases eq_or_lt_of_le hδ.2 with rfl | hδ_lt
      · have hα₁_eq := mem_denseAlphaOneSet_delta_two_eq hα₁_mem
        refine ⟨0, ⟨le_rfl, by linarith⟩, ?_⟩
        rw [denseObj_def, denseRatio_zero hα_pos.ne']
        have h1H : 0 < 1 - binEntropyTwo η :=
          sub_pos.mpr (binEntropyTwo_lt_one (by linarith [hη.1]))
        nlinarith [mul_lt_mul_of_pos_right hα₁_lt h1H]
      · obtain ⟨m, hm⟩ := hst_ne
        have hder := (mem_denseStationarySet_iff_denseDeriv_eq_zero.mp hm).2
        rw [denseDeriv_of_gamma_eq_zero hγ0.symm] at hder; linarith
    · set m₁ := sInf (denseStationarySet δ ℓ η α₁)
      have hm₁_mem := (isClosed_denseStationarySet hη hα₁_pos).csInf_mem hst_ne
        (bddBelow_denseStationarySet δ ℓ η α₁)
      have hm₁_cc := ((mem_denseStationarySet_iff _ _ _ _ _).mp hm₁_mem).1
      refine ⟨m₁, ⟨hm₁_cc.1, hm₁_cc.2.trans (by linarith)⟩, ?_⟩
      linarith [strictMonoOn_denseObj_alpha_of_nonneg hδ hγ_pos hη hα₁_pos hα₁_lt hm₁_cc
        (le_of_eq heq.symm)]
  · rw [WithTop.coe_lt_coe] at hα₂
    exact ⟨α / 2, ⟨by linarith, le_rfl⟩,
      (denseObj_half_pos_iff (by linarith [hδ.1]) hη hα_pos).mpr hα₂⟩

end Papers.arxiv_2310_06826
