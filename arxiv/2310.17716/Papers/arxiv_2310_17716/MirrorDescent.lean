module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Nietner, "Unifying (Quantum)
   Statistical and Parametrized (Quantum) Algorithms", arXiv:2310.17716,
   https://arxiv.org/abs/2310.17716. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.Quantum.DensityMatrix.QuantumPinsker
public import CslibFrontier.MachineLearning.OnlineLearning.OnlineMirrorDescent
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Convex.Strong
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Module.Seminorm.Basic
public import TauCeti.Analysis.Matrix.Entropy
import CslibFrontier.Foundations.Analysis.Convex.Strong
import CslibFrontier.Foundations.LinearAlgebra.Matrix.BlockDiagonal
import CslibFrontier.Probability.Divergence
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import TauCeti.Analysis.Calculus.Gradient

/-!
# Omitted Definitions for Mirror Descent (Appendix B)

Formalization of Appendix B (`\label{app:convex}`, `main.tex`,
lines 854–923) of Alexander Nietner, *Unifying (Quantum) Statistical and Parametrized (Quantum)
Algorithms* (`arXiv:2310.17716`).

## Main definitions

* `Papers.arxiv_2310_17716.dualNorm`: dual norm `‖v‖_⋆ = sup_{p x ≤ 1} |⟪v, x⟫|`.
* `Papers.arxiv_2310_17716.StrongConvexOnWith`,
  `Papers.arxiv_2310_17716.IsAlphaRegularizerWith`: Definition B.1 (`def:alpharegularizer`).
* `Papers.arxiv_2310_17716.bregmanDivergence`: repaired Definition B.2 (`def:bregmandivergence`),
  referencing `Cslib.MachineLearning.OnlineLearning.OCO.bregmanDiv` and Mathlib's `gradient`.
* `Papers.arxiv_2310_17716.euclideanReg`, `Papers.arxiv_2310_17716.negShannonReg`,
  `Papers.arxiv_2310_17716.klBregmanDiv`, `Papers.arxiv_2310_17716.negVonNeumannReg`,
  `Papers.arxiv_2310_17716.quantumBregmanDiv`: the three regularizers and Bregman divergences
  (`main.tex:879–885`).
* `Papers.arxiv_2310_17716.IsMirrorMap`: Definition B.3 (`def:mirrormap`).
* `Papers.arxiv_2310_17716.IsConstraintSet`: Definition B.4 (`def:constraintset`).
* `Papers.arxiv_2310_17716.IsBregmanProjection`: Definition B.5 (`def:bregmanprojection`).

## Main results

* `Papers.arxiv_2310_17716.bregmanDivergence_literal_neg_counterexample`: counterexample to the
  literal line-874 argument `∇ R(x)` (showing it is `-1/2 < 0` for `R_2`).
* `Papers.arxiv_2310_17716.strongConvexOnWith_iff_bregmanDivergence_ge`: equivalence between
  `α`-strong convexity w.r.t. a seminorm and `D_R(x, y) ≥ (α / 2) * p (x - y) ^ 2`
  (`main.tex:886–889`).
* `Papers.arxiv_2310_17716.bregmanDivergence_euclideanReg`,
  `Papers.arxiv_2310_17716.bregmanDivergence_negShannonReg_eq_klBregmanDiv`,
  `Papers.arxiv_2310_17716.klBregmanDiv_ge_half_l1_sq` (classical Pinsker, `ζ_S = 1`),
  `Papers.arxiv_2310_17716.quantumPinsker_natLog` (quantum Pinsker in nats, `ζ_N = 1`, via
  `Cslib.Quantum.traceNorm_sub_sq_div_two_le_relativeEntropy`), and
  `Papers.arxiv_2310_17716.quantumPinsker_base2` (base-2 quantum Pinsker, `ζ_N = 1 / ln 2`).
* `Papers.arxiv_2310_17716.quantumBregmanDiv_literal_plus_neg_counterexample` and
  `Papers.arxiv_2310_17716.quantumPinsker_inv_log_two_counterexample`: counterexamples to the
  sign of `tr[X - Y]` (`main.tex:883`) and the constant `1 / ln 2` for natural-log `D_N`
  (`main.tex:890`).
* `Papers.arxiv_2310_17716.isMirrorMap_euclideanReg`,
  `Papers.arxiv_2310_17716.isMirrorMap_negShannonReg`: concrete mirror maps on `ℝ^n` and
  `ℝ_{>0}^n`.
* `Papers.arxiv_2310_17716.isBregmanProjection_unique`,
  `Papers.arxiv_2310_17716.isBregmanProjection_first_order`,
  `Papers.arxiv_2310_17716.isBregmanProjection_pythagorean`,
  `Papers.arxiv_2310_17716.existsUnique_isBregmanProjection_of_isCompact`, and
  `Papers.arxiv_2310_17716.existsUnique_isBregmanProjection`: uniqueness, variational inequality,
  generalized Pythagorean inequality, and existence of Bregman projections (`main.tex:911–922`).
-/

public section

open Filter Set Topology
open scoped RealInnerProductSpace Gradient NNReal ENNReal ComplexOrder MatrixOrder Matrix

namespace Papers.arxiv_2310_17716

section DualNorm

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- The dual norm `‖v‖_⋆ = sup { |⟪v, x⟫| | p x ≤ 1 }` associated with a primal norm/seminorm `p`
on an inner product space `V` (`main.tex:859`). -/
noncomputable def dualNorm (p : V → ℝ) (v : V) : ℝ :=
  sSup {r : ℝ | ∃ x : V, p x ≤ 1 ∧ r = |⟪v, x⟫|}

/-- The dual norm of the Hilbert norm `‖·‖` equals the Hilbert norm `‖·‖`. -/
theorem dualNorm_norm_eq_norm (v : V) : dualNorm (norm : V → ℝ) v = ‖v‖ := by
  unfold dualNorm
  have hne : {r : ℝ | ∃ x : V, ‖x‖ ≤ 1 ∧ r = |⟪v, x⟫|}.Nonempty :=
    ⟨0, 0, by simp, by simp⟩
  have hbdd : BddAbove {r : ℝ | ∃ x : V, ‖x‖ ≤ 1 ∧ r = |⟪v, x⟫|} := by
    refine ⟨‖v‖, ?_⟩
    rintro r ⟨x, hx, rfl⟩
    calc |⟪v, x⟫| ≤ ‖v‖ * ‖x‖ := abs_real_inner_le_norm v x
      _ ≤ ‖v‖ * 1 := mul_le_mul_of_nonneg_left hx (norm_nonneg v)
      _ = ‖v‖ := mul_one _
  refine le_antisymm (csSup_le hne ?_) ?_
  · rintro r ⟨x, hx, rfl⟩
    calc |⟪v, x⟫| ≤ ‖v‖ * ‖x‖ := abs_real_inner_le_norm v x
      _ ≤ ‖v‖ * 1 := mul_le_mul_of_nonneg_left hx (norm_nonneg v)
      _ = ‖v‖ := mul_one _
  · by_cases hv : v = 0
    · subst hv
      refine le_csSup hbdd ⟨0, by simp, by simp⟩
    · have hpos : 0 < ‖v‖ := norm_pos_iff.mpr hv
      refine le_csSup hbdd ⟨(‖v‖⁻¹) • v, ?_, ?_⟩
      · rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hpos.le), inv_mul_cancel₀ hpos.ne']
      · rw [inner_smul_right, real_inner_self_eq_norm_sq, abs_of_nonneg (by positivity)]
        field_simp [hpos.ne']

/-- Hölder pairing inequality for a seminorm `p`: if the unit ball dual-norm set is bounded above
and `p x > 0`, then `|⟪v, x⟫| ≤ dualNorm p v * p x`. -/
theorem abs_inner_le_dualNorm_mul (p : Seminorm ℝ V) (v x : V)
    (hbdd : BddAbove {r : ℝ | ∃ y : V, p y ≤ 1 ∧ r = |⟪v, y⟫|}) (hx : 0 < p x) :
    |⟪v, x⟫| ≤ dualNorm p v * p x := by
  have hmem : |⟪v, (p x)⁻¹ • x⟫| ∈ {r : ℝ | ∃ y : V, p y ≤ 1 ∧ r = |⟪v, y⟫|} := by
    refine ⟨(p x)⁻¹ • x, ?_, rfl⟩
    rw [map_smul_eq_mul, Real.norm_of_nonneg (inv_nonneg.mpr hx.le), inv_mul_cancel₀ hx.ne']
  have hle : |⟪v, (p x)⁻¹ • x⟫| ≤ dualNorm p v := le_csSup hbdd hmem
  rw [inner_smul_right, abs_mul, abs_of_nonneg (inv_nonneg.mpr hx.le)] at hle
  have hmul := mul_le_mul_of_nonneg_right hle hx.le
  rwa [inv_mul_eq_div, div_mul_cancel₀ _ hx.ne'] at hmul

end DualNorm

section AlphaRegularizer

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- `R : V → ℝ` is `α`-strongly convex on `W` with respect to a general primal norm/seminorm `p`
(`main.tex:864–867`). -/
def StrongConvexOnWith (W : Set V) (p : V → ℝ) (α : ℝ) (R : V → ℝ) : Prop :=
  Convex ℝ W ∧ ∀ x ∈ W, ∀ y ∈ W, ∀ t ∈ Set.Icc (0 : ℝ) 1,
    R (t • x + (1 - t) • y) ≤
      t * R x + (1 - t) * R y - α * t * (1 - t) / 2 * p (x - y) ^ 2

/-- Definition B.1 (`def:alpharegularizer`, `main.tex:863–869`): for `α > 0`, an `α`-regularizer
on `W` with respect to `p` is `α`-strongly convex; for `α = 0`, a `0`-regularizer is strictly
convex on `W`. -/
def IsAlphaRegularizerWith (W : Set V) (p : V → ℝ) (α : ℝ) (R : V → ℝ) : Prop :=
  0 ≤ α ∧ (α = 0 → StrictConvexOn ℝ W R) ∧ (0 < α → StrongConvexOnWith W p α R)

/-- When `p` is the space norm `‖·‖`, `StrongConvexOnWith W norm α R` agrees with Mathlib's
`StrongConvexOn W α R`. -/
theorem strongConvexOnWith_norm_iff {W : Set V} {α : ℝ} {R : V → ℝ} :
    StrongConvexOnWith W norm α R ↔ StrongConvexOn W α R := by
  constructor
  · rintro ⟨hW, hR⟩
    refine ⟨hW, fun x hx y hy a b ha hb hab ↦ ?_⟩
    have hb_eq : b = 1 - a := eq_sub_of_add_eq' hab
    subst hb_eq
    have ha1 : a ≤ 1 := by linarith
    have h := hR x hx y hy a ⟨ha, ha1⟩
    simp only [smul_eq_mul]
    linarith
  · rintro ⟨hW, hR⟩
    refine ⟨hW, fun x hx y hy t ht ↦ ?_⟩
    have h := hR hx hy ht.1 (sub_nonneg.mpr ht.2) (add_sub_cancel t 1)
    simp only [smul_eq_mul] at h
    linarith

/-- Every `α`-strongly convex function with `α > 0` (with respect to a point-separating seminorm
`p`) is strictly convex. -/
theorem StrongConvexOnWith.strictConvexOn {W : Set V} {p : V → ℝ} {α : ℝ} {R : V → ℝ}
    (hR : StrongConvexOnWith W p α R) (hα : 0 < α) (hp : ∀ z : V, z ≠ 0 → 0 < p z) :
    StrictConvexOn ℝ W R := by
  refine ⟨hR.1, fun x hx y hy hxy a b ha hb hab ↦ ?_⟩
  have hb_eq : b = 1 - a := eq_sub_of_add_eq' hab
  subst hb_eq
  have ha1 : a ≤ 1 := by linarith
  have h := hR.2 x hx y hy a ⟨ha.le, ha1⟩
  have hp_pos : 0 < p (x - y) := hp (x - y) (sub_ne_zero.mpr hxy)
  have hterm : 0 < α * a * (1 - a) / 2 * p (x - y) ^ 2 := by positivity
  simp only [smul_eq_mul]
  linarith

/-- Every `α`-regularizer (`α ≥ 0`, w.r.t. a point-separating `p`) is strictly convex on `W`. -/
theorem IsAlphaRegularizerWith.strictConvexOn {W : Set V} {p : V → ℝ} {α : ℝ} {R : V → ℝ}
    (hR : IsAlphaRegularizerWith W p α R) (hp : ∀ z : V, z ≠ 0 → 0 < p z) :
    StrictConvexOn ℝ W R := by
  rcases eq_or_lt_of_le hR.1 with rfl | hpos
  · exact hR.2.1 rfl
  · exact (hR.2.2 hpos).strictConvexOn hpos hp

/-- Every `α`-regularizer (`α ≥ 0`, w.r.t. a point-separating `p`) is convex on `W`. -/
theorem IsAlphaRegularizerWith.convexOn {W : Set V} {p : V → ℝ} {α : ℝ} {R : V → ℝ}
    (hR : IsAlphaRegularizerWith W p α R) (hp : ∀ z : V, z ≠ 0 → 0 < p z) :
    ConvexOn ℝ W R :=
  (hR.strictConvexOn hp).convexOn

end AlphaRegularizer

section BregmanDivergence

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]

/-- Counterexample (Formalization Note on Definition B.2, `def:bregmandivergence`, `main.tex:874`):
evaluating the literal source expression `R(x) - R(y) - ⟪∇ R(x), x - y⟫` (with `∇ R(x)` instead of
`∇ R(y)`) on the Euclidean regularizer `R(x) = x ^ 2 / 2` at `x = 1`, `y = 0` yields `-1 / 2 < 0`,
contradicting the stated codomain `ℝ≥0` and Eq. (B.6). -/
theorem bregmanDivergence_literal_neg_counterexample :
    let R : ℝ → ℝ := fun z ↦ z ^ 2 / 2
    R 1 - R 0 - ⟪∇ R 1, (1 : ℝ) - 0⟫ < 0 := by
  intro R
  have hgrad : ∇ R 1 = 1 := by
    have hd : HasDerivAt R 1 1 := by
      have h1 : HasDerivAt (fun z : ℝ ↦ z ^ 2 / 2) ((2 * (1 : ℝ) ^ 1) / 2) 1 :=
        (hasDerivAt_pow 2 (1 : ℝ)).div_const 2
      simpa using h1
    exact hd.hasGradientAt'.gradient
  rw [hgrad]
  norm_num [R]

/-- Repaired Definition B.2 (`def:bregmandivergence`, `main.tex:871–877`): the Bregman divergence
`D_R(x, y) = R(x) - R(y) - ⟪∇ R(y), x - y⟫`, directly instantiating
`Cslib.MachineLearning.OnlineLearning.OCO.bregmanDiv` with Mathlib's `gradient`. -/
noncomputable def bregmanDivergence (R : V → ℝ) (x y : V) : ℝ :=
  Cslib.MachineLearning.OnlineLearning.OCO.bregmanDiv R (∇ R) x y

/-- `D_R(x, x) = 0`. -/
@[simp]
theorem bregmanDivergence_self (R : V → ℝ) (x : V) : bregmanDivergence R x x = 0 :=
  Cslib.MachineLearning.OnlineLearning.OCO.bregmanDiv_self R (∇ R) x

/-- Three-point identity for `bregmanDivergence` (via `CslibFrontier`). -/
theorem bregmanDivergence_three_point (R : V → ℝ) (x y z : V) :
    bregmanDivergence R x y + bregmanDivergence R y z - bregmanDivergence R x z =
      ⟪∇ R z - ∇ R y, x - y⟫ :=
  Cslib.MachineLearning.OnlineLearning.OCO.bregmanDiv_three_point R (∇ R) x y z

/-- Generalized Pythagorean inequality for `bregmanDivergence` (via `CslibFrontier`). -/
theorem bregmanDivergence_pythagorean_of_inner_nonneg (R : V → ℝ) {u y' y : V}
    (hopt : 0 ≤ ⟪∇ R y' - ∇ R y, u - y'⟫) :
    bregmanDivergence R u y' + bregmanDivergence R y' y ≤ bregmanDivergence R u y :=
  Cslib.MachineLearning.OnlineLearning.OCO.bregman_pythagorean R (∇ R) hopt

private lemma hasDerivAt_segment_of_hasGradientAt {R : V → ℝ} {y x g : V}
    (hg : HasGradientAt R g y) :
    HasDerivAt (fun t : ℝ ↦ R (y + t • (x - y))) ⟪g, x - y⟫ 0 := by
  have hline : HasDerivAt (fun t : ℝ ↦ y + t • (x - y)) (x - y) 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).smul_const (x - y) |>.const_add y
  have hf : HasFDerivAt R (InnerProductSpace.toDual ℝ V g) (y + (0 : ℝ) • (x - y)) := by
    simpa using hg.hasFDerivAt
  have hcomp := hf.comp_hasDerivAt (0 : ℝ) hline
  simpa [Function.comp_def] using hcomp

/-- First-order lower bound (`main.tex:886–889`, forward direction): if `R` is `α`-strongly convex
on `W` with respect to `p` and has gradient at `y ∈ W`, then
`(α / 2) * p (x - y) ^ 2 ≤ D_R(x, y)` for all `x ∈ W`. -/
theorem StrongConvexOnWith.bregmanDivergence_ge {W : Set V} {p : V → ℝ} {α : ℝ} {R : V → ℝ}
    (hR : StrongConvexOnWith W p α R) {x y : V} (hx : x ∈ W) (hy : y ∈ W)
    (hdiff : DifferentiableAt ℝ R y) :
    α / 2 * p (x - y) ^ 2 ≤ bregmanDivergence R x y := by
  have hderiv : HasDerivAt (fun t : ℝ ↦ R (y + t • (x - y))) ⟪∇ R y, x - y⟫ 0 :=
    hasDerivAt_segment_of_hasGradientAt hdiff.hasGradientAt
  have htend_lhs :
      Tendsto (fun t : ℝ ↦ (R (y + t • (x - y)) - R y) / t) (𝓝[>] (0 : ℝ))
        (𝓝 ⟪∇ R y, x - y⟫) := by
    have hslope := hderiv.tendsto_slope_zero_right
    simpa [smul_eq_mul, inv_mul_eq_div] using hslope
  have htend_rhs :
      Tendsto (fun t : ℝ ↦ R x - R y - α * (1 - t) / 2 * p (x - y) ^ 2) (𝓝[>] (0 : ℝ))
        (𝓝 (R x - R y - α / 2 * p (x - y) ^ 2)) := by
    have hcont : Continuous (fun t : ℝ ↦ R x - R y - α * (1 - t) / 2 * p (x - y) ^ 2) := by
      fun_prop
    have h0 : Tendsto (fun t : ℝ ↦ R x - R y - α * (1 - t) / 2 * p (x - y) ^ 2)
        (𝓝[>] (0 : ℝ)) (𝓝 (R x - R y - α * (1 - (0 : ℝ)) / 2 * p (x - y) ^ 2)) :=
      (hcont.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
    simpa using h0
  have hev : (fun t : ℝ ↦ (R (y + t • (x - y)) - R y) / t) ≤ᶠ[𝓝[>] (0 : ℝ)]
      (fun t : ℝ ↦ R x - R y - α * (1 - t) / 2 * p (x - y) ^ 2) := by
    have hIoo : Set.Ioo (0 : ℝ) 1 ∈ 𝓝[>] (0 : ℝ) := Ioo_mem_nhdsGT zero_lt_one
    filter_upwards [hIoo] with t ht
    have hpt : y + t • (x - y) = t • x + (1 - t) • y := by
      rw [smul_sub, sub_smul, one_smul]
      abel
    have hsc := hR.2 x hx y hy t ⟨ht.1.le, ht.2.le⟩
    rw [← hpt] at hsc
    rw [div_le_iff₀ ht.1]
    linarith
  have hlim : ⟪∇ R y, x - y⟫ ≤ R x - R y - α / 2 * p (x - y) ^ 2 :=
    le_of_tendsto_of_tendsto htend_lhs htend_rhs hev
  change α / 2 * p (x - y) ^ 2 ≤ R x - R y - ⟪∇ R y, x - y⟫
  linarith

/-- Converse characterization (`main.tex:886–889`): if `W` is convex and `p` is a seminorm such
that `D_R(x, y) ≥ (α / 2) * p (x - y) ^ 2` for all `x, y ∈ W`, then `R` is `α`-strongly convex on
`W` with respect to `p`. -/
theorem strongConvexOnWith_of_bregmanDivergence_ge {W : Set V} (hW : Convex ℝ W)
    (p : Seminorm ℝ V) {α : ℝ} {R : V → ℝ}
    (hD : ∀ x ∈ W, ∀ y ∈ W, α / 2 * p (x - y) ^ 2 ≤ bregmanDivergence R x y) :
    StrongConvexOnWith W p α R := by
  refine ⟨hW, fun x hx y hy t ht ↦ ?_⟩
  let z : V := t • x + (1 - t) • y
  have hz : z ∈ W := hW hx hy ht.1 (sub_nonneg.mpr ht.2) (add_sub_cancel t 1)
  have hxz : x - z = (1 - t) • (x - y) := by
    simp only [z, smul_sub, sub_smul, one_smul]
    abel
  have hyz : y - z = (-t) • (x - y) := by
    simp only [z, smul_sub, sub_smul, one_smul, neg_smul]
    abel
  have hDx : α / 2 * p (x - z) ^ 2 ≤ R x - R z - ⟪∇ R z, x - z⟫ := hD x hx z hz
  have hDy : α / 2 * p (y - z) ^ 2 ≤ R y - R z - ⟪∇ R z, y - z⟫ := hD y hy z hz
  have hpxz : p (x - z) = (1 - t) * p (x - y) := by
    rw [hxz, map_smul_eq_mul, Real.norm_of_nonneg (sub_nonneg.mpr ht.2)]
  have hpyz : p (y - z) = t * p (x - y) := by
    rw [hyz, map_smul_eq_mul, Real.norm_eq_abs, abs_neg, abs_of_nonneg ht.1]
  have hcancel : t * ⟪∇ R z, x - z⟫ + (1 - t) * ⟪∇ R z, y - z⟫ = 0 := by
    rw [hxz, hyz, inner_smul_right, inner_smul_right]
    ring
  rw [hpxz] at hDx
  rw [hpyz] at hDy
  have h1 := mul_le_mul_of_nonneg_left hDx ht.1
  have h2 := mul_le_mul_of_nonneg_left hDy (sub_nonneg.mpr ht.2)
  change R z ≤ t * R x + (1 - t) * R y - α * t * (1 - t) / 2 * p (x - y) ^ 2
  nlinarith

/-- Full equivalence (`main.tex:886–889`): on an open convex set `W`, a differentiable function `R`
is `α`-strongly convex with respect to a seminorm `p` if and only if its Bregman divergence
satisfies `D_R(x, y) ≥ (α / 2) * p (x - y) ^ 2` for all `x, y ∈ W`. -/
theorem strongConvexOnWith_iff_bregmanDivergence_ge {W : Set V} (hWopen : IsOpen W)
    (hWconv : Convex ℝ W) (p : Seminorm ℝ V) {α : ℝ} {R : V → ℝ}
    (hdiff : DifferentiableOn ℝ R W) :
    StrongConvexOnWith W p α R ↔
      ∀ x ∈ W, ∀ y ∈ W, α / 2 * p (x - y) ^ 2 ≤ bregmanDivergence R x y :=
  ⟨fun h _ hx _ hy ↦ h.bregmanDivergence_ge hx hy (hdiff.differentiableAt (hWopen.mem_nhds hy)),
    strongConvexOnWith_of_bregmanDivergence_ge hWconv p⟩

/-- Supporting-hyperplane inequality for a convex function on `s` at an interior/differentiable
point `y ∈ s`: `bregmanDivergence R x y ≥ 0`. -/
theorem bregmanDivergence_nonneg_of_convexOn {s : Set V} {R : V → ℝ} (hconv : ConvexOn ℝ s R)
    {x y : V} (hx : x ∈ s) (hy : y ∈ s) (hdiff : DifferentiableAt ℝ R y) :
    0 ≤ bregmanDivergence R x y := by
  have hsc : StrongConvexOnWith s (fun _ ↦ (0 : ℝ)) 0 R := by
    refine ⟨hconv.1, fun a ha b hb t ht ↦ ?_⟩
    have h := hconv.2 ha hb ht.1 (sub_nonneg.mpr ht.2) (add_sub_cancel t 1)
    simp only [smul_eq_mul] at h
    linarith
  simpa using hsc.bregmanDivergence_ge hx hy hdiff

/-- For a strictly convex differentiable function `R` on a convex set `W`, `D_R(x, y) = 0` iff
`x = y`. -/
theorem bregmanDivergence_eq_zero_iff_of_strictConvexOn {W : Set V} {R : V → ℝ}
    (hstrict : StrictConvexOn ℝ W R) {x y : V} (hx : x ∈ W) (hy : y ∈ W)
    (hdiff : DifferentiableAt ℝ R y) :
    bregmanDivergence R x y = 0 ↔ x = y := by
  constructor
  · intro hzero
    by_contra hne
    let m : V := (1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y
    have hm : m ∈ W := hstrict.1 hx hy (by norm_num) (by norm_num) (by norm_num)
    have hlt : R m < (1 / 2 : ℝ) * R x + (1 / 2 : ℝ) * R y := by
      simpa [m, smul_eq_mul] using
        hstrict.2 hx hy hne (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num) (by norm_num)
    have hge : 0 ≤ bregmanDivergence R m y :=
      bregmanDivergence_nonneg_of_convexOn hstrict.convexOn hm hy hdiff
    have hm_sub : m - y = (1 / 2 : ℝ) • (x - y) := by
      simp only [m, smul_sub]
      module
    change R x - R y - ⟪∇ R y, x - y⟫ = 0 at hzero
    change 0 ≤ R m - R y - ⟪∇ R y, m - y⟫ at hge
    rw [hm_sub, inner_smul_right] at hge
    linarith
  · rintro rfl
    exact bregmanDivergence_self R x

end BregmanDivergence

section ExplicitRegularizers

section Euclidean

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]

/-- The Euclidean quadratic regularizer `R_2(x) = ‖x‖^2 / 2` (`main.tex:882`). -/
noncomputable def euclideanReg (x : V) : ℝ := ‖x‖ ^ 2 / 2

/-- The gradient of `R_2` at `y` is `y`. -/
theorem hasGradientAt_euclideanReg (y : V) : HasGradientAt (euclideanReg (V := V)) y y := by
  have h := TauCeti.hasGradientAt_mul_norm_sq_add (E := V) 1 0 y
  have heq : (fun z : V ↦ (1 : ℝ) / 2 * ‖z‖ ^ 2 + 0) = euclideanReg := by
    ext z
    simp [euclideanReg, div_eq_inv_mul]
  rw [heq, one_smul] at h
  exact h

/-- `∇ R_2(y) = y`. -/
@[simp]
theorem gradient_euclideanReg (y : V) : ∇ (euclideanReg (V := V)) y = y :=
  (hasGradientAt_euclideanReg y).gradient

/-- Eq. (B.4) (`main.tex:882`): the Bregman divergence of `R_2` is
`D_2(x, y) = R_2(x - y) = ‖x - y‖^2 / 2` (via `CslibFrontier`). -/
theorem bregmanDivergence_euclideanReg (x y : V) :
    bregmanDivergence (euclideanReg (V := V)) x y = euclideanReg (x - y) := by
  have hgrad : (∇ (euclideanReg (V := V))) = id := funext gradient_euclideanReg
  unfold bregmanDivergence
  rw [hgrad]
  exact Cslib.MachineLearning.OnlineLearning.OCO.bregmanDiv_sq_norm_half x y

omit [CompleteSpace V] in
/-- `R_2` is a `1`-regularizer (`ζ_2 = 1`) with respect to `‖·‖` on all of `V` (`main.tex:890`). -/
theorem isAlphaRegularizerWith_euclideanReg :
    IsAlphaRegularizerWith (Set.univ : Set V) norm 1 euclideanReg := by
  refine ⟨by norm_num, fun h ↦ absurd h (by norm_num), fun _ ↦ ?_⟩
  rw [strongConvexOnWith_norm_iff]
  have h := strongConvexOn_mul_norm_sq (F := V) convex_univ (1 / 2 : ℝ)
  have heq : (fun y : V ↦ (1 / 2 : ℝ) * ‖y‖ ^ 2) = euclideanReg := by
    ext y
    simp [euclideanReg, div_eq_inv_mul]
  rw [heq] at h
  simpa using h

end Euclidean

section Shannon

/-- The open positive orthant `ℝ_{>0}^n` in `EuclideanSpace ℝ (Fin n)`. -/
def posOrthant (n : ℕ) : Set (EuclideanSpace ℝ (Fin n)) :=
  {x | ∀ i : Fin n, 0 < x i}

/-- The positive probability simplex `{x ∈ ℝ_{>0}^n | ∑ i, x i = 1}`. -/
def posSimplex (n : ℕ) : Set (EuclideanSpace ℝ (Fin n)) :=
  {x | (∀ i : Fin n, 0 < x i) ∧ ∑ i : Fin n, x i = 1}

/-- The closed probability simplex `{x ∈ ℝ_{≥0}^n | ∑ i, x i = 1}`. -/
def closedSimplex (n : ℕ) : Set (EuclideanSpace ℝ (Fin n)) :=
  {x | (∀ i : Fin n, 0 ≤ x i) ∧ ∑ i : Fin n, x i = 1}

/-- The `ℓ_1` seminorm `‖x‖_1 = ∑ i, |x i|` on `EuclideanSpace ℝ (Fin n)`. -/
noncomputable def l1Seminorm (n : ℕ) : Seminorm ℝ (EuclideanSpace ℝ (Fin n)) where
  toFun x := ∑ i : Fin n, |x i|
  map_zero' := by simp
  add_le' x y := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun i _ ↦ abs_add_le (x i) (y i)
  neg' x := by simp
  smul' c x := by
    simp only [PiLp.smul_apply, smul_eq_mul, abs_mul, Real.norm_eq_abs, ← Finset.mul_sum]

/-- Negative Shannon entropy `R_S(x) = ∑ i, x_i ln(x_i)` (`main.tex:881`). -/
noncomputable def negShannonReg {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ∑ i : Fin n, x i * Real.log (x i)

/-- Unnormalized Kullback–Leibler divergence `D_S(x, y) = ∑ i, (x_i ln(x_i / y_i) - x_i + y_i)`
(`main.tex:881`). -/
noncomputable def klBregmanDiv {n : ℕ} (x y : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ∑ i : Fin n, (x i * Real.log (x i / y i) - x i + y i)

/-- The positive orthant `posOrthant n` is open. -/
theorem isOpen_posOrthant (n : ℕ) : IsOpen (posOrthant n) := by
  have heq : posOrthant n = ⋂ i : Fin n, {x : EuclideanSpace ℝ (Fin n) | 0 < x i} := by
    ext x; simp [posOrthant]
  rw [heq]
  exact isOpen_iInter_of_finite fun i ↦
    isOpen_lt continuous_const (PiLp.continuous_apply 2 _ i)

/-- The positive orthant `posOrthant n` is convex. -/
theorem convex_posOrthant (n : ℕ) : Convex ℝ (posOrthant n) := by
  intro x hx y hy a b ha hb hab i
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  rcases eq_or_lt_of_le ha with rfl | ha_pos
  · have hb1 : b = 1 := by linarith
    subst hb1
    simpa using hy i
  · have h1 : 0 < a * x i := mul_pos ha_pos (hx i)
    have h2 : 0 ≤ b * y i := mul_nonneg hb (hy i).le
    linarith

/-- The positive probability simplex `posSimplex n` is convex. -/
theorem convex_posSimplex (n : ℕ) : Convex ℝ (posSimplex n) := by
  intro x hx y hy a b ha hb hab
  refine ⟨convex_posOrthant n hx.1 hy.1 ha hb hab, ?_⟩
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
    ← Finset.mul_sum, hx.2, hy.2]
  linarith

/-- Gradient of `negShannonReg` at any point `y ∈ posOrthant n`: `(∇ R_S(y))_i = ln(y_i) + 1`. -/
theorem hasGradientAt_negShannonReg {n : ℕ} {y : EuclideanSpace ℝ (Fin n)}
    (hy : y ∈ posOrthant n) :
    HasGradientAt (negShannonReg (n := n))
      (WithLp.toLp 2 (fun i : Fin n ↦ Real.log (y i) + 1)) y := by
  rw [hasGradientAt_iff_hasFDerivAt]
  let proj : Fin n → (EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) := fun i ↦
    (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin n) i).toContinuousLinearMap
  have hterm : ∀ i : Fin n,
      HasFDerivAt (fun x : EuclideanSpace ℝ (Fin n) ↦ x i * Real.log (x i))
        ((Real.log (y i) + 1) • proj i) y := by
    intro i
    have hproj : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin n) ↦ x i) (proj i) y :=
      (proj i).hasFDerivAt
    have hd : HasDerivAt (fun t : ℝ ↦ t * Real.log t) (Real.log (y i) + 1) (y i) := by
      have hmul : HasDerivAt (fun t : ℝ ↦ t * Real.log t)
          (1 * Real.log (y i) + y i * (y i)⁻¹) (y i) :=
        (hasDerivAt_id (y i)).fun_mul (Real.hasDerivAt_log (hy i).ne')
      have hval : 1 * Real.log (y i) + y i * (y i)⁻¹ = Real.log (y i) + 1 := by
        rw [one_mul, mul_inv_cancel₀ (hy i).ne']
      rwa [hval] at hmul
    simpa [Function.comp_def] using hd.comp_hasFDerivAt y hproj
  have hsum : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin n) ↦ ∑ i : Fin n, x i * Real.log (x i))
      (∑ i : Fin n, (Real.log (y i) + 1) • proj i) y :=
    HasFDerivAt.fun_sum fun i _ ↦ hterm i
  have hfdeq : InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))
        (WithLp.toLp 2 (fun i : Fin n ↦ Real.log (y i) + 1)) =
      ∑ i : Fin n, (Real.log (y i) + 1) • proj i := by
    ext v
    rw [InnerProductSpace.toDual_apply_apply, EuclideanSpace.inner_eq_star_dotProduct,
      FunLike.coe_sum, Finset.sum_apply]
    simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, star_trivial, dotProduct]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    change v i * (Real.log (y i) + 1) = (Real.log (y i) + 1) * v i
    ring
  rw [hfdeq]
  exact hsum

/-- `∇ R_S(y)` on `posOrthant n` has `i`-th coordinate `Real.log (y i) + 1`. -/
theorem gradient_negShannonReg {n : ℕ} {y : EuclideanSpace ℝ (Fin n)} (hy : y ∈ posOrthant n) :
    ∇ (negShannonReg (n := n)) y = WithLp.toLp 2 (fun i : Fin n ↦ Real.log (y i) + 1) :=
  (hasGradientAt_negShannonReg hy).gradient

/-- Eq. (B.3) (`main.tex:881`): for `x, y ∈ posOrthant n`, the Bregman divergence of negative
Shannon entropy `R_S` equals the unnormalized KL divergence `D_S(x, y)`. -/
theorem bregmanDivergence_negShannonReg_eq_klBregmanDiv {n : ℕ}
    {x y : EuclideanSpace ℝ (Fin n)} (hx : x ∈ posOrthant n) (hy : y ∈ posOrthant n) :
    bregmanDivergence negShannonReg x y = klBregmanDiv x y := by
  change negShannonReg x - negShannonReg y - ⟪∇ negShannonReg y, x - y⟫ = klBregmanDiv x y
  rw [gradient_negShannonReg hy, EuclideanSpace.inner_eq_star_dotProduct]
  simp only [negShannonReg, klBregmanDiv, star_trivial, dotProduct, PiLp.sub_apply,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Real.log_div (hx i).ne' (hy i).ne']
  ring

/-- Classical Pinsker's inequality (`main.tex:890`, `ζ_S = 1` w.r.t. `‖·‖_1`): for `x, y` in the
positive probability simplex, `D_S(x, y) ≥ (1 / 2) * ‖x - y‖_1^2`, proved via
`Cslib.Probability.PMF.two_mul_dist_sq_le_sum_mul_log_div`. -/
theorem klBregmanDiv_ge_half_l1_sq {n : ℕ} {x y : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ posSimplex n) (hy : y ∈ posSimplex n) :
    (1 : ℝ) / 2 * (l1Seminorm n (x - y)) ^ 2 ≤ klBregmanDiv x y := by
  let px : PMF (Fin n) := PMF.ofFintype (fun i ↦ ENNReal.ofReal (x i)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ ↦ (hx.1 i).le), hx.2, ENNReal.ofReal_one])
  let py : PMF (Fin n) := PMF.ofFintype (fun i ↦ ENNReal.ofReal (y i)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ ↦ (hy.1 i).le), hy.2, ENNReal.ofReal_one])
  have hpx_toReal : ∀ i, (px i).toReal = x i := fun i ↦ by
    simp [px, ENNReal.toReal_ofReal (hx.1 i).le]
  have hpy_toReal : ∀ i, (py i).toReal = y i := fun i ↦ by
    simp [py, ENNReal.toReal_ofReal (hy.1 i).le]
  have hsupp : px.support ⊆ py.support := by
    intro i _
    rw [PMF.mem_support_iff]
    simp [py, hy.1 i]
  have hpinsker := Cslib.Probability.PMF.two_mul_dist_sq_le_sum_mul_log_div hsupp
  have hdist : Cslib.Probability.PMF.instMetricSpace.dist px py =
      l1Seminorm n (x - y) / 2 := by
    change (∑ i : Fin n, |(px i).toReal - (py i).toReal|) / 2 =
      (∑ i : Fin n, |(x - y) i|) / 2
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hpx_toReal, hpy_toReal, PiLp.sub_apply]
  have hkl : klBregmanDiv x y =
      ∑ i : Fin n, (px i).toReal * Real.log ((px i).toReal / (py i).toReal) := by
    unfold klBregmanDiv
    have hsum_sub : ∑ i : Fin n, (x i * Real.log (x i / y i) - x i + y i) =
        (∑ i : Fin n, x i * Real.log (x i / y i)) - (∑ i : Fin n, x i) + (∑ i : Fin n, y i) := by
      simp [Finset.sum_add_distrib, Finset.sum_sub_distrib]
    rw [hsum_sub, hx.2, hy.2, sub_add_cancel]
    refine Finset.sum_congr rfl fun i _ ↦ by rw [hpx_toReal, hpy_toReal]
  rw [hkl]
  have hsq : (1 : ℝ) / 2 * (l1Seminorm n (x - y)) ^ 2 =
      2 * (Cslib.Probability.PMF.instMetricSpace.dist px py) ^ 2 := by
    rw [hdist]
    ring
  rw [hsq]
  exact hpinsker

/-- `negShannonReg` is a `1`-regularizer (`ζ_S = 1`) with respect to the `ℓ_1` norm on the positive
probability simplex (`main.tex:890`). -/
theorem isAlphaRegularizerWith_negShannonReg_posSimplex (n : ℕ) :
    IsAlphaRegularizerWith (posSimplex n) (l1Seminorm n) 1 negShannonReg := by
  refine ⟨by norm_num, fun h ↦ absurd h (by norm_num), fun _ ↦ ?_⟩
  refine strongConvexOnWith_of_bregmanDivergence_ge (convex_posSimplex n) (l1Seminorm n) ?_
  intro x hx y hy
  rw [bregmanDivergence_negShannonReg_eq_klBregmanDiv hx.1 hy.1]
  exact klBregmanDiv_ge_half_l1_sq hx hy

private lemma mul_log_div_sub_add_pos {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hne : a ≠ b) :
    0 < a * Real.log (a / b) - a + b := by
  have hratio_pos : 0 < b / a := div_pos hb ha
  have hratio_ne : b / a ≠ 1 := by
    intro h
    exact hne ((div_eq_one_iff_eq ha.ne').mp h).symm
  have hlog := Real.log_lt_sub_one_of_pos hratio_pos hratio_ne
  rw [Real.log_div hb.ne' ha.ne'] at hlog
  have hlog' : Real.log a - Real.log b > 1 - b / a := by linarith
  have hmul := mul_lt_mul_of_pos_left hlog' ha
  rw [Real.log_div ha.ne' hb.ne']
  have hsimp : a * (1 - b / a) = a - b := by
    field_simp [ha.ne']
  linarith

/-- On `posOrthant n`, `klBregmanDiv x y > 0` whenever `x ≠ y`. -/
theorem klBregmanDiv_pos {n : ℕ} {x y : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ posOrthant n) (hy : y ∈ posOrthant n) (hne : x ≠ y) :
    0 < klBregmanDiv x y := by
  have hne_coord : ∃ i : Fin n, x i ≠ y i := by
    by_contra hall
    push Not at hall
    exact hne (by ext i; exact hall i)
  obtain ⟨i₀, hi₀⟩ := hne_coord
  unfold klBregmanDiv
  refine Finset.sum_pos' (fun i _ ↦ ?_) ⟨i₀, Finset.mem_univ i₀,
    mul_log_div_sub_add_pos (hx i₀) (hy i₀) hi₀⟩
  by_cases hi : x i = y i
  · rw [hi, div_self (hy i).ne', Real.log_one]
    linarith
  · exact (mul_log_div_sub_add_pos (hx i) (hy i) hi).le

/-- `negShannonReg` is strictly convex (a `0`-regularizer) on the positive orthant
`posOrthant n`. -/
theorem strictConvexOn_negShannonReg_posOrthant (n : ℕ) :
    StrictConvexOn ℝ (posOrthant n) negShannonReg := by
  refine ⟨convex_posOrthant n, fun x hx y hy hxy a b ha hb hab ↦ ?_⟩
  let z : EuclideanSpace ℝ (Fin n) := a • x + b • y
  have hz : z ∈ posOrthant n := convex_posOrthant n hx hy ha.le hb.le hab
  have hxz_ne : x ≠ z := by
    intro h
    have h1 : b • (x - y) = 0 := by
      have : x - z = b • (x - y) := by
        simp only [z, smul_sub]
        have ha_eq : a = 1 - b := by linarith
        rw [ha_eq, sub_smul, one_smul]
        abel
      rw [← this, h, sub_self]
    rcases smul_eq_zero.mp h1 with hb0 | hsub0
    · linarith
    · exact hxy (sub_eq_zero.mp hsub0)
  have hyz_ne : y ≠ z := by
    intro h
    have h1 : a • (y - x) = 0 := by
      have : y - z = a • (y - x) := by
        simp only [z, smul_sub]
        have hb_eq : b = 1 - a := by linarith
        rw [hb_eq, sub_smul, one_smul]
        abel
      rw [← this, h, sub_self]
    rcases smul_eq_zero.mp h1 with ha0 | hsub0
    · linarith
    · exact hxy (sub_eq_zero.mp hsub0).symm
  have hDx : 0 < bregmanDivergence negShannonReg x z := by
    rw [bregmanDivergence_negShannonReg_eq_klBregmanDiv hx hz]
    exact klBregmanDiv_pos hx hz hxz_ne
  have hDy : 0 < bregmanDivergence negShannonReg y z := by
    rw [bregmanDivergence_negShannonReg_eq_klBregmanDiv hy hz]
    exact klBregmanDiv_pos hy hz hyz_ne
  change 0 < negShannonReg x - negShannonReg z - ⟪∇ negShannonReg z, x - z⟫ at hDx
  change 0 < negShannonReg y - negShannonReg z - ⟪∇ negShannonReg z, y - z⟫ at hDy
  have hlin : a • (x - z) + b • (y - z) = 0 := by
    simp only [z, smul_sub]
    have h1 : a • x + b • y - (a + b) • (a • x + b • y) = 0 := by
      rw [hab, one_smul, sub_self]
    calc a • x - a • (a • x + b • y) + (b • y - b • (a • x + b • y))
        = a • x + b • y - (a + b) • (a • x + b • y) := by rw [add_smul]; abel
      _ = 0 := h1
  have hinner : a * ⟪∇ negShannonReg z, x - z⟫ + b * ⟪∇ negShannonReg z, y - z⟫ = 0 := by
    have := congrArg (fun v ↦ ⟪∇ negShannonReg z, v⟫) hlin
    simpa [inner_add_right, inner_smul_right] using this
  have hcomb : 0 < a * (negShannonReg x - negShannonReg z - ⟪∇ negShannonReg z, x - z⟫) +
      b * (negShannonReg y - negShannonReg z - ⟪∇ negShannonReg z, y - z⟫) :=
    add_pos (mul_pos ha hDx) (mul_pos hb hDy)
  have hz_comb : a * negShannonReg z + b * negShannonReg z = negShannonReg z := by
    rw [← add_mul, hab, one_mul]
  simp only [smul_eq_mul]
  change negShannonReg z < a * negShannonReg x + b * negShannonReg y
  linarith

end Shannon

section VonNeumann

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Negative von Neumann entropy `R_N(X) = -S(X) = Re tr[X ln X]` (`main.tex:883`), directly
referencing `Matrix.vonNeumannEntropy` from `TauCeti.Analysis.Matrix.Entropy`. -/
noncomputable def negVonNeumannReg (X : Matrix ι ι ℂ) : ℝ :=
  -Matrix.vonNeumannEntropy X

/-- For Hermitian matrices, `negVonNeumannReg X = Re tr[X ln X]`. -/
theorem negVonNeumannReg_eq_re_trace_mul_cfc_log {X : Matrix ι ι ℂ} (hX : X.IsHermitian) :
    negVonNeumannReg X = (X * cfc Real.log X).trace.re := by
  unfold negVonNeumannReg
  rw [hX.vonNeumannEntropy_eq_neg_re_trace_mul_cfc_log, neg_neg]
  rfl

/-- Repaired quantum Bregman divergence `D_N(X, Y) = Re tr[X ln X - X ln Y] - Re tr[X - Y]`
(`main.tex:883`, repairing `+ tr[X - Y]` to `- tr[X - Y]`), referencing
`Cslib.Quantum.relativeEntropyReal`. -/
noncomputable def quantumBregmanDiv (X Y : Matrix ι ι ℂ) : ℝ :=
  Cslib.Quantum.relativeEntropyReal X Y - (X - Y).trace.re

/-- Counterexample (Formalization Note on `main.tex:883`): with the literal `+ tr[X - Y]` sign on
`1 × 1` positive definite matrices `X = (1/2) • 1` and `Y = 1`, the expression
`Re tr[X ln X - X ln Y] + Re tr[X - Y]` is strictly negative (`-(1/2) ln 2 - 1/2 < 0`). -/
theorem quantumBregmanDiv_literal_plus_neg_counterexample :
    let X : Matrix (Fin 1) (Fin 1) ℂ := algebraMap ℝ (Matrix (Fin 1) (Fin 1) ℂ) (1 / 2)
    let Y : Matrix (Fin 1) (Fin 1) ℂ := algebraMap ℝ (Matrix (Fin 1) (Fin 1) ℂ) 1
    X.PosDef ∧ Y.PosDef ∧
      Cslib.Quantum.relativeEntropyReal X Y + (X - Y).trace.re < 0 := by
  intro X Y
  have hXpd : X.PosDef := by
    have hdiag : X = Matrix.diagonal (fun _ : Fin 1 ↦ ((1 / 2 : ℝ) : ℂ)) := by
      ext i j; fin_cases i; fin_cases j; simp [X, Algebra.algebraMap_eq_smul_one]
    rw [hdiag, Matrix.posDef_diagonal_iff]
    intro _; exact_mod_cast (by norm_num : (0 : ℝ) < 1 / 2)
  have hYpd : Y.PosDef := by
    have hdiag : Y = Matrix.diagonal (fun _ : Fin 1 ↦ ((1 : ℝ) : ℂ)) := by
      ext i j; fin_cases i; fin_cases j; simp [Y, Algebra.algebraMap_eq_smul_one]
    rw [hdiag, Matrix.posDef_diagonal_iff]
    intro _; exact_mod_cast zero_lt_one
  refine ⟨hXpd, hYpd, ?_⟩
  have htr_alg : ∀ r : ℝ,
      (algebraMap ℝ (Matrix (Fin 1) (Fin 1) ℂ) r).trace.re = r := fun r ↦ by
    simp [Algebra.algebraMap_eq_smul_one, Matrix.trace, Matrix.diag]
  unfold Cslib.Quantum.relativeEntropyReal
  rw [cfc_algebraMap (1 / 2 : ℝ) Real.log, cfc_algebraMap (1 : ℝ) Real.log,
    Real.log_one, map_zero, sub_zero]
  have h1 : (X * algebraMap ℝ (Matrix (Fin 1) (Fin 1) ℂ) (Real.log (1 / 2 : ℝ))).trace.re =
      (1 / 2 : ℝ) * Real.log (1 / 2 : ℝ) := by
    dsimp only [X]
    rw [← map_mul, htr_alg]
  have h2 : (X - Y).trace.re = -(1 / 2 : ℝ) := by
    dsimp only [X, Y]
    rw [← map_sub, htr_alg]
    norm_num
  rw [h1, h2]
  have hlog_neg : Real.log (1 / 2 : ℝ) < 0 :=
    Real.log_neg (by norm_num) (by norm_num)
  linarith

/-- Nonnegativity of the repaired quantum Bregman divergence `D_N(X, Y)` on positive definite
matrices (via `TauCeti.Analysis.Matrix.Entropy`). -/
theorem quantumBregmanDiv_nonneg_of_posDef {X Y : Matrix ι ι ℂ}
    (hX : X.PosSemidef) (hY : Y.PosDef) :
    0 ≤ quantumBregmanDiv X Y := by
  have htau := hX.re_trace_sub_trace_le_relativeEntropy hY.posSemidef
  rw [Matrix.relativeEntropy_of_posDef hY, EReal.coe_le_coe_iff] at htau
  have htr : (X - Y).trace.re = RCLike.re (X.trace - Y.trace) := by
    rw [Matrix.trace_sub]; rfl
  unfold quantumBregmanDiv Cslib.Quantum.relativeEntropyReal
  rw [htr]
  have hrel : (X * (cfc Real.log X - cfc Real.log Y)).trace.re =
      RCLike.re (X * (cfc Real.log X - cfc Real.log Y)).trace := rfl
  rw [hrel]
  linarith

/-- On density matrices (`tr X = tr Y = 1`), `quantumBregmanDiv X Y` equals
`Cslib.Quantum.relativeEntropyReal X Y`. -/
theorem quantumBregmanDiv_eq_relativeEntropyReal_of_isDensityMatrix {X Y : Matrix ι ι ℂ}
    (hX : Cslib.Quantum.IsDensityMatrix X) (hY : Cslib.Quantum.IsDensityMatrix Y) :
    quantumBregmanDiv X Y = Cslib.Quantum.relativeEntropyReal X Y := by
  unfold quantumBregmanDiv
  rw [Matrix.trace_sub, hX.trace_eq_one, hY.trace_eq_one, sub_self, Complex.zero_re, sub_zero]

/-- Repaired Quantum Pinsker inequality (`main.tex:890`, natural logarithm `ζ_N = 1`): for density
matrices `ρ, σ` with `SupportLE ρ σ`, `(1 / 2) * ‖ρ - σ‖_tr^2 ≤ D_N(ρ, σ)`, directly from
`Cslib.Quantum.traceNorm_sub_sq_div_two_le_relativeEntropy`. -/
theorem quantumPinsker_natLog {ρ σ : Matrix ι ι ℂ}
    (hρ : Cslib.Quantum.IsDensityMatrix ρ) (hσ : Cslib.Quantum.IsDensityMatrix σ)
    (hsupp : Cslib.Quantum.SupportLE ρ σ) :
    (1 : ℝ) / 2 * (ρ - σ).traceNorm ^ 2 ≤ quantumBregmanDiv ρ σ := by
  rw [quantumBregmanDiv_eq_relativeEntropyReal_of_isDensityMatrix hρ hσ]
  have hq := Cslib.Quantum.traceNorm_sub_sq_div_two_le_relativeEntropy hρ hσ
  rw [Cslib.Quantum.relativeEntropy_of_supportLE hsupp, WithTop.coe_le_coe] at hq
  linarith

/-- Base-2 Quantum Pinsker inequality (`main.tex:890`, `ζ_N = 1 / ln 2`): for the base-2 quantum
relative entropy `D_N(ρ, σ) / ln 2`, the strong-convexity constant w.r.t. trace norm is
`1 / ln 2`. -/
theorem quantumPinsker_base2 {ρ σ : Matrix ι ι ℂ}
    (hρ : Cslib.Quantum.IsDensityMatrix ρ) (hσ : Cslib.Quantum.IsDensityMatrix σ)
    (hsupp : Cslib.Quantum.SupportLE ρ σ) :
    (1 / Real.log 2) / 2 * (ρ - σ).traceNorm ^ 2 ≤ quantumBregmanDiv ρ σ / Real.log 2 := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hnat := quantumPinsker_natLog hρ hσ hsupp
  rw [show (1 / Real.log 2) / 2 * (ρ - σ).traceNorm ^ 2 =
      ((1 : ℝ) / 2 * (ρ - σ).traceNorm ^ 2) / Real.log 2 by ring]
  exact div_le_div_of_nonneg_right hnat hlog2.le

/-- Counterexample (Formalization Note on `main.tex:890`): for the natural-logarithm quantum
relative entropy `D_N` defined in Eq. (B.5) (`main.tex:883`), the constant `ζ_N = 1 / ln 2` is too
large: on `2 × 2` diagonal density matrices `ρ = diag(3/5, 2/5)` and `σ = diag(1/2, 1/2)`,
`D_N(ρ, σ) < ((1 / ln 2) / 2) * ‖ρ - σ‖_tr^2`. -/
theorem quantumPinsker_inv_log_two_counterexample :
    ∃ ρ σ : Matrix (Fin 1 × Fin 2) (Fin 1 × Fin 2) ℂ,
      Cslib.Quantum.IsDensityMatrix ρ ∧ Cslib.Quantum.IsDensityMatrix σ ∧
      Cslib.Quantum.SupportLE ρ σ ∧
      quantumBregmanDiv ρ σ < (1 / Real.log 2) / 2 * (ρ - σ).traceNorm ^ 2 := by
  let a : Fin 2 → ℝ := ![3 / 5, 2 / 5]
  let b : Fin 2 → ℝ := ![1 / 2, 1 / 2]
  let A : Fin 2 → Matrix (Fin 1) (Fin 1) ℂ := fun k ↦ algebraMap ℝ _ (a k)
  let B : Fin 2 → Matrix (Fin 1) (Fin 1) ℂ := fun k ↦ algebraMap ℝ _ (b k)
  let ρ : Matrix (Fin 1 × Fin 2) (Fin 1 × Fin 2) ℂ := Matrix.blockDiagonal A
  let σ : Matrix (Fin 1 × Fin 2) (Fin 1 × Fin 2) ℂ := Matrix.blockDiagonal B
  have hρ_diag : ρ = Matrix.diagonal (fun p : Fin 1 × Fin 2 ↦ (a p.2 : ℂ)) := by
    ext ⟨i, k⟩ ⟨j, l⟩
    fin_cases i; fin_cases j
    by_cases hkl : k = l
    · subst hkl; simp [ρ, A, Matrix.blockDiagonal_apply, Algebra.algebraMap_eq_smul_one]
    · simp [ρ, A, Matrix.blockDiagonal_apply, hkl]
  have hσ_diag : σ = Matrix.diagonal (fun p : Fin 1 × Fin 2 ↦ (b p.2 : ℂ)) := by
    ext ⟨i, k⟩ ⟨j, l⟩
    fin_cases i; fin_cases j
    by_cases hkl : k = l
    · subst hkl; simp [σ, B, Matrix.blockDiagonal_apply, Algebra.algebraMap_eq_smul_one]
    · simp [σ, B, Matrix.blockDiagonal_apply, hkl]
  have hρ_psd : ρ.PosSemidef := by
    rw [hρ_diag, Matrix.posSemidef_diagonal_iff]
    rintro ⟨_, k⟩
    fin_cases k
    · exact_mod_cast (by norm_num : (0 : ℝ) ≤ 3 / 5)
    · exact_mod_cast (by norm_num : (0 : ℝ) ≤ 2 / 5)
  have hσ_pd : σ.PosDef := by
    rw [hσ_diag, Matrix.posDef_diagonal_iff]
    rintro ⟨_, k⟩; fin_cases k <;> exact_mod_cast (by norm_num : (0 : ℝ) < 1 / 2)
  have hρ_dm : Cslib.Quantum.IsDensityMatrix ρ := by
    refine ⟨hρ_psd, ?_⟩
    rw [hρ_diag, Matrix.trace_diagonal]
    simp only [Fintype.sum_prod_type, Fin.sum_univ_one, Fin.sum_univ_two, a]
    norm_num
  have hσ_dm : Cslib.Quantum.IsDensityMatrix σ := by
    refine ⟨hσ_pd.posSemidef, ?_⟩
    rw [hσ_diag, Matrix.trace_diagonal]
    simp only [Fintype.sum_prod_type, Fin.sum_univ_one, Fin.sum_univ_two, b]
    norm_num
  have hsupp : Cslib.Quantum.SupportLE ρ σ := by
    intro v hv
    have hv0 : v = 0 := by
      ext ⟨i, k⟩
      have hmul := congr_fun hv (i, k)
      rw [hσ_diag, Matrix.mulVec_diagonal] at hmul
      have hbk : (b k : ℂ) ≠ 0 := by
        fin_cases k <;> norm_num [b]
      exact (mul_eq_zero.mp hmul).resolve_left hbk
    simp [hv0]
  refine ⟨ρ, σ, hρ_dm, hσ_dm, hsupp, ?_⟩
  have hA_herm : ∀ k, (A k).IsHermitian := fun k ↦ by
    simp [A, Algebra.algebraMap_eq_smul_one, Matrix.IsHermitian]
  have hB_herm : ∀ k, (B k).IsHermitian := fun k ↦ by
    simp [B, Algebra.algebraMap_eq_smul_one, Matrix.IsHermitian]
  have hDval : quantumBregmanDiv ρ σ =
      (3 / 5 : ℝ) * Real.log (6 / 5) + (2 / 5 : ℝ) * Real.log (4 / 5) := by
    rw [quantumBregmanDiv_eq_relativeEntropyReal_of_isDensityMatrix hρ_dm hσ_dm]
    unfold Cslib.Quantum.relativeEntropyReal
    simp only [ρ, σ, Matrix.cfc_blockDiagonal Real.log A hA_herm,
      Matrix.cfc_blockDiagonal Real.log B hB_herm]
    have hlogA : ∀ k, cfc Real.log (A k) = algebraMap ℝ _ (Real.log (a k)) :=
      fun k ↦ cfc_algebraMap (a k) Real.log
    have hlogB : ∀ k, cfc Real.log (B k) = algebraMap ℝ _ (Real.log (b k)) :=
      fun k ↦ cfc_algebraMap (b k) Real.log
    simp only [hlogA, hlogB, ← Matrix.blockDiagonal_sub, ← Matrix.blockDiagonal_mul,
      Matrix.trace_blockDiagonal, Fin.sum_univ_two, Complex.add_re, Pi.sub_apply]
    have htr_alg : ∀ r : ℝ,
        (algebraMap ℝ (Matrix (Fin 1) (Fin 1) ℂ) r).trace.re = r := fun r ↦ by
      simp [Algebra.algebraMap_eq_smul_one, Matrix.trace, Matrix.diag]
    have hterm : ∀ k : Fin 2,
        (A k * ((algebraMap ℝ (Matrix (Fin 1) (Fin 1) ℂ)) (Real.log (a k)) -
          (algebraMap ℝ (Matrix (Fin 1) (Fin 1) ℂ)) (Real.log (b k)))).trace.re =
        a k * (Real.log (a k) - Real.log (b k)) := fun k ↦ by
      dsimp only [A]
      rw [← map_sub, ← map_mul, htr_alg]
    rw [hterm 0, hterm 1]
    simp only [a, b, Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [← Real.log_div (by norm_num) (by norm_num), ← Real.log_div (by norm_num) (by norm_num)]
    norm_num
  -- Lower bound ‖ρ - σ‖_tr ≥ 1/5 using unitary U = diag(1, -1)
  let sgn : Fin 2 → ℂ := ![1, -1]
  let U : Matrix (Fin 1 × Fin 2) (Fin 1 × Fin 2) ℂ := Matrix.diagonal (fun p ↦ sgn p.2)
  have hU : U ∈ Matrix.unitaryGroup (Fin 1 × Fin 2) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff']
    ext ⟨i, k⟩ ⟨j, l⟩
    fin_cases i; fin_cases j; fin_cases k <;> fin_cases l <;>
      simp [U, sgn]
  have htn_ge : (1 / 5 : ℝ) ≤ (ρ - σ).traceNorm := by
    have hle := Matrix.re_trace_conjTranspose_mul_le_traceNorm (ρ - σ) U hU
    have hval : (Uᴴ * (ρ - σ)).trace.re = 1 / 5 := by
      rw [hρ_diag, hσ_diag, Matrix.mul_sub, Matrix.trace_sub, Complex.sub_re]
      simp only [U, Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal,
        Matrix.trace_diagonal, Fintype.sum_prod_type, Fin.sum_univ_one, Fin.sum_univ_two,
        sgn, a, b]
      norm_num
    linarith
  have hlog65 : Real.log (6 / 5 : ℝ) ≤ 183 / 1000 := by
    rw [Real.log_le_iff_le_exp (by norm_num)]
    have hexp := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 183 / 1000) 4
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial] at hexp
    linarith
  have hlog45 : Real.log (4 / 5 : ℝ) ≤ -(215 / 1000 : ℝ) := by
    rw [Real.log_le_iff_le_exp (by norm_num)]
    have hstep : (1 - 215 / 4000 : ℝ) ≤ Real.exp (-(215 / 4000 : ℝ)) := by
      have h := Real.add_one_le_exp (-(215 / 4000 : ℝ))
      linarith
    have hpow : (1 - 215 / 4000 : ℝ) ^ 4 ≤ (Real.exp (-(215 / 4000 : ℝ))) ^ 4 :=
      pow_le_pow_left₀ (by norm_num) hstep 4
    rw [← Real.exp_nat_mul] at hpow
    have h4 : (4 : ℕ) * (-(215 / 4000 : ℝ)) = -(215 / 1000 : ℝ) := by norm_num
    rw [h4] at hpow
    have hnum : (4 / 5 : ℝ) ≤ (1 - 215 / 4000 : ℝ) ^ 4 := by norm_num
    exact le_trans hnum hpow
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlog2_lt : Real.log 2 < 7 / 10 := lt_trans Real.log_two_lt_d9 (by norm_num)
  have hinv_gt : (10 / 7 : ℝ) < 1 / Real.log 2 := by
    rw [div_lt_div_iff₀ (by norm_num) hlog2_pos]
    linarith
  have htn_sq : (1 / 25 : ℝ) ≤ (ρ - σ).traceNorm ^ 2 := by
    have h1 : ((1 / 5 : ℝ) ^ 2) ≤ (ρ - σ).traceNorm ^ 2 :=
      pow_le_pow_left₀ (by norm_num) htn_ge 2
    linarith
  have hrhs : (1 / 35 : ℝ) < (1 / Real.log 2) / 2 * (ρ - σ).traceNorm ^ 2 := by
    have hpos : (0 : ℝ) < (1 / Real.log 2) / 2 := by positivity
    nlinarith
  rw [hDval]
  linarith

end VonNeumann

end ExplicitRegularizers

section MirrorMapAndProjection

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]

/-- Definition B.3 (`def:mirrormap`, `main.tex:892–900`): `R : V → ℝ` is a mirror map on an open
convex primal space `W` (with respect to primal norm `p` and strong-convexity parameter `α ≥ 0`) if
`R` is an `α`-regularizer on `W`, differentiable on `W`, `∇ R` maps `W` surjectively onto `V`, and
`‖∇ R(x)‖ → ∞` as `x → ∂W` within `W`. -/
def IsMirrorMap (W : Set V) (p : V → ℝ) (α : ℝ) (R : V → ℝ) : Prop :=
  IsOpen W ∧ IsAlphaRegularizerWith W p α R ∧ DifferentiableOn ℝ R W ∧
    (∇ R) '' W = Set.univ ∧
    ∀ b ∈ frontier W, Tendsto (fun x : V ↦ ‖∇ R x‖) (𝓝[W] b) atTop

/-- Definition B.4 (`def:constraintset`, `main.tex:902–909`): `K` is a constraint set with respect
to `W` if `K` is closed and convex, `K ⊆ closure W`, and `K ∩ W` is nonempty. -/
def IsConstraintSet (W K : Set V) : Prop :=
  IsClosed K ∧ Convex ℝ K ∧ K ⊆ closure W ∧ (K ∩ W).Nonempty

/-- Definition B.5 (`def:bregmanprojection`, `main.tex:911–916`): `x` is a Bregman projection of
`y` onto `K ∩ W` with respect to `R` if `x ∈ K ∩ W` minimizes `z ↦ D_R(z, y)` over `K ∩ W`. -/
def IsBregmanProjection (W K : Set V) (R : V → ℝ) (y x : V) : Prop :=
  x ∈ K ∩ W ∧ IsMinOn (fun z ↦ bregmanDivergence R z y) (K ∩ W) x

/-- The Euclidean regularizer `R_2(x) = ‖x‖^2 / 2` is a `1`-mirror map on `W = Set.univ`. -/
theorem isMirrorMap_euclideanReg :
    IsMirrorMap (Set.univ : Set V) norm 1 euclideanReg := by
  refine ⟨isOpen_univ, isAlphaRegularizerWith_euclideanReg, ?_, ?_, ?_⟩
  · intro x _
    exact (hasGradientAt_euclideanReg x).differentiableAt.differentiableWithinAt
  · ext v
    simp only [Set.mem_image, Set.mem_univ, true_and, iff_true]
    exact ⟨v, gradient_euclideanReg v⟩
  · intro b hb
    rw [frontier_univ] at hb
    exact hb.elim

/-- Negative Shannon entropy `R_S` is a `0`-mirror map on the positive orthant `posOrthant n`
(providing a concrete mirror map with nonempty boundary `frontier (posOrthant n)` whenever
`0 < n`). -/
theorem isMirrorMap_negShannonReg (n : ℕ) :
    IsMirrorMap (posOrthant n) (l1Seminorm n) 0 negShannonReg := by
  refine ⟨isOpen_posOrthant n, ⟨le_rfl, fun _ ↦ strictConvexOn_negShannonReg_posOrthant n,
    fun h ↦ absurd h (lt_irrefl 0)⟩, ?_, ?_, ?_⟩
  · intro x hx
    exact (hasGradientAt_negShannonReg hx).differentiableAt.differentiableWithinAt
  · ext v
    simp only [Set.mem_image, Set.mem_univ, iff_true]
    refine ⟨WithLp.toLp 2 (fun i : Fin n ↦ Real.exp (v i - 1)),
      fun i ↦ Real.exp_pos (v i - 1), ?_⟩
    rw [gradient_negShannonReg (fun i ↦ Real.exp_pos (v i - 1))]
    ext i
    simp [Real.log_exp]
  · intro b hb
    have hb_cl : b ∈ closure (posOrthant n) := hb.1
    have hb_not : b ∉ posOrthant n := by
      rw [frontier, (isOpen_posOrthant n).interior_eq] at hb
      exact hb.2
    have hbi_nonneg : ∀ i : Fin n, 0 ≤ b i := by
      intro i
      have hsub : posOrthant n ⊆ {x : EuclideanSpace ℝ (Fin n) | 0 ≤ x i} :=
        fun x hx ↦ (hx i).le
      exact closure_minimal hsub (isClosed_le continuous_const (PiLp.continuous_apply 2 _ i)) hb_cl
    have hex : ∃ i : Fin n, b i = 0 := by
      by_contra hall
      push Not at hall
      exact hb_not fun i ↦ lt_of_le_of_ne (hbi_nonneg i) (Ne.symm (hall i))
    obtain ⟨i₀, hi₀⟩ := hex
    rw [Filter.tendsto_atTop]
    intro M
    have htend_coord : Tendsto (fun x : EuclideanSpace ℝ (Fin n) ↦ x i₀) (𝓝[posOrthant n] b)
        (𝓝[>] (0 : ℝ)) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
      · rw [← hi₀]
        exact ((PiLp.continuous_apply 2 _ i₀).continuousAt.tendsto).mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with x hx
        exact hx i₀
    have htend_log : Tendsto (fun x : EuclideanSpace ℝ (Fin n) ↦ Real.log (x i₀))
        (𝓝[posOrthant n] b) atBot :=
      Real.tendsto_log_nhdsGT_zero.comp htend_coord
    have hev_log : ∀ᶠ x in 𝓝[posOrthant n] b, Real.log (x i₀) ≤ -(max M 0) - 1 :=
      (Filter.tendsto_atBot.mp htend_log) (-(max M 0) - 1)
    filter_upwards [self_mem_nhdsWithin, hev_log] with x hx hlog
    rw [gradient_negShannonReg hx]
    have hcoord : |Real.log (x i₀) + 1| ≤
        ‖WithLp.toLp 2 (fun i : Fin n ↦ Real.log (x i) + 1)‖ := by
      simpa using PiLp.norm_apply_le (WithLp.toLp 2 (fun i : Fin n ↦ Real.log (x i) + 1)) i₀
    have habs : max M 0 ≤ |Real.log (x i₀) + 1| := by
      rw [abs_of_nonpos (by linarith [le_max_right M 0])]
      linarith
    exact le_trans (le_max_left M 0) (le_trans habs hcoord)

/-- For fixed `y ∈ V`, `x ↦ D_R(x, y)` preserves `α`-strong convexity on `W`. -/
theorem StrongConvexOnWith.bregmanDivergence_left {W : Set V} {p : V → ℝ} {α : ℝ} {R : V → ℝ}
    (hR : StrongConvexOnWith W p α R) (y : V) :
    StrongConvexOnWith W p α (fun x ↦ bregmanDivergence R x y) := by
  refine ⟨hR.1, fun x₁ hx₁ x₂ hx₂ t ht ↦ ?_⟩
  have h := hR.2 x₁ hx₁ x₂ hx₂ t ht
  change R (t • x₁ + (1 - t) • x₂) - R y - ⟪∇ R y, t • x₁ + (1 - t) • x₂ - y⟫ ≤
    t * (R x₁ - R y - ⟪∇ R y, x₁ - y⟫) + (1 - t) * (R x₂ - R y - ⟪∇ R y, x₂ - y⟫) -
      α * t * (1 - t) / 2 * p (x₁ - x₂) ^ 2
  have hsub : t • x₁ + (1 - t) • x₂ - y = t • (x₁ - y) + (1 - t) • (x₂ - y) := by
    module
  rw [hsub, inner_add_right, inner_smul_right, inner_smul_right]
  linarith

/-- For fixed `y ∈ V`, `x ↦ D_R(x, y)` preserves strict convexity on `W`. -/
theorem StrictConvexOn.bregmanDivergence_left {W : Set V} {R : V → ℝ}
    (hR : StrictConvexOn ℝ W R) (y : V) :
    StrictConvexOn ℝ W (fun x ↦ bregmanDivergence R x y) := by
  refine ⟨hR.1, fun x₁ hx₁ x₂ hx₂ hne a b ha hb hab ↦ ?_⟩
  have h := hR.2 hx₁ hx₂ hne ha hb hab
  simp only [smul_eq_mul] at h ⊢
  change R (a • x₁ + b • x₂) - R y - ⟪∇ R y, a • x₁ + b • x₂ - y⟫ <
    a * (R x₁ - R y - ⟪∇ R y, x₁ - y⟫) + b * (R x₂ - R y - ⟪∇ R y, x₂ - y⟫)
  have hsub : a • x₁ + b • x₂ - y = a • (x₁ - y) + b • (x₂ - y) := by
    have h1 : (a + b) • y = y := by rw [hab, one_smul]
    calc a • x₁ + b • x₂ - y = a • x₁ + b • x₂ - (a + b) • y := by rw [h1]
      _ = a • (x₁ - y) + b • (x₂ - y) := by rw [add_smul, smul_sub, smul_sub]; abel
  have hy_comb : a * R y + b * R y = R y := by rw [← add_mul, hab, one_mul]
  rw [hsub, inner_add_right, inner_smul_right, inner_smul_right]
  linarith

/-- Uniqueness of the Bregman projection (`main.tex:918–922`): if `R` is strictly convex on `W`
and `K` is convex, any `y` has at most one Bregman projection onto `K ∩ W`. -/
theorem isBregmanProjection_unique {W K : Set V} {R : V → ℝ} {y x₁ x₂ : V}
    (hstrict : StrictConvexOn ℝ W R) (hK : Convex ℝ K)
    (h₁ : IsBregmanProjection W K R y x₁) (h₂ : IsBregmanProjection W K R y x₂) :
    x₁ = x₂ := by
  by_contra hne
  have hstrictD := StrictConvexOn.bregmanDivergence_left hstrict y
  let m : V := (1 / 2 : ℝ) • x₁ + (1 / 2 : ℝ) • x₂
  have hm : m ∈ K ∩ W := (hK.inter hstrict.1) h₁.1 h₂.1 (by norm_num) (by norm_num) (by norm_num)
  have hlt : bregmanDivergence R m y <
      (1 / 2 : ℝ) * bregmanDivergence R x₁ y + (1 / 2 : ℝ) * bregmanDivergence R x₂ y := by
    simpa [m, smul_eq_mul] using
      hstrictD.2 h₁.1.2 h₂.1.2 hne (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num) (by norm_num)
  have hle1 : bregmanDivergence R x₁ y ≤ bregmanDivergence R m y := h₁.2 hm
  have hle2 : bregmanDivergence R x₂ y ≤ bregmanDivergence R m y := h₂.2 hm
  linarith

/-- First-order variational optimality condition for a Bregman projection onto `K ∩ W`:
for all `u ∈ K ∩ W`, `0 ≤ ⟪∇ R(x) - ∇ R(y), u - x⟫`. -/
theorem isBregmanProjection_first_order {W K : Set V} {R : V → ℝ} {y x : V}
    (hWopen : IsOpen W) (hWconv : Convex ℝ W) (hKconv : Convex ℝ K)
    (hdiff : DifferentiableOn ℝ R W) (hproj : IsBregmanProjection W K R y x)
    {u : V} (hu : u ∈ K ∩ W) :
    0 ≤ ⟪∇ R x - ∇ R y, u - x⟫ := by
  have hdiffx : DifferentiableAt ℝ R x := hdiff.differentiableAt (hWopen.mem_nhds hproj.1.2)
  have hgD : HasGradientAt (fun z ↦ bregmanDivergence R z y) (∇ R x - ∇ R y) x := by
    rw [hasGradientAt_iff_hasFDerivAt, map_sub]
    have h1 : HasFDerivAt (fun z : V ↦ R z - R y) (InnerProductSpace.toDual ℝ V (∇ R x)) x :=
      hdiffx.hasGradientAt.hasFDerivAt.sub_const (R y)
    have h2 : HasFDerivAt (fun z : V ↦ ⟪∇ R y, z - y⟫)
        (InnerProductSpace.toDual ℝ V (∇ R y)) x := by
      have hlin :=
        (TauCeti.hasGradientAt_inner_const_left (𝕜 := ℝ) (∇ R y) x).hasFDerivAt.sub_const
          ⟪∇ R y, y⟫
      have heq : (fun z : V ↦ ⟪∇ R y, z - y⟫) = (fun z : V ↦ ⟪∇ R y, z⟫ - ⟪∇ R y, y⟫) := by
        ext z; exact inner_sub_right _ _ _
      rwa [heq]
    have hsub : HasFDerivAt (fun z : V ↦ R z - R y - ⟪∇ R y, z - y⟫)
        (InnerProductSpace.toDual ℝ V (∇ R x) - InnerProductSpace.toDual ℝ V (∇ R y)) x :=
      h1.fun_sub h2
    exact hsub
  have hderiv := hasDerivAt_segment_of_hasGradientAt (x := u) hgD
  have htend :
      Tendsto (fun t : ℝ ↦ (bregmanDivergence R (x + t • (u - x)) y - bregmanDivergence R x y) / t)
        (𝓝[>] (0 : ℝ)) (𝓝 ⟪∇ R x - ∇ R y, u - x⟫) := by
    simpa [smul_eq_mul, inv_mul_eq_div] using hderiv.tendsto_slope_zero_right
  have hev : (0 : ℝ → ℝ) ≤ᶠ[𝓝[>] (0 : ℝ)]
      (fun t : ℝ ↦ (bregmanDivergence R (x + t • (u - x)) y - bregmanDivergence R x y) / t) := by
    filter_upwards [Ioo_mem_nhdsGT (zero_lt_one : (0 : ℝ) < 1)] with t ht
    have hpt : x + t • (u - x) = (1 - t) • x + t • u := by
      rw [smul_sub, sub_smul, one_smul]; abel
    have hmem : x + t • (u - x) ∈ K ∩ W := by
      rw [hpt]
      exact (hKconv.inter hWconv) hproj.1 hu (sub_nonneg.mpr ht.2.le) ht.1.le (sub_add_cancel 1 t)
    exact div_nonneg (sub_nonneg.mpr (hproj.2 hmem)) ht.1.le
  exact ge_of_tendsto htend hev

/-- Generalized Pythagorean inequality for Bregman projections:
`D_R(u, x) + D_R(x, y) ≤ D_R(u, y)` for all `u ∈ K ∩ W`. -/
theorem isBregmanProjection_pythagorean {W K : Set V} {R : V → ℝ} {y x : V}
    (hWopen : IsOpen W) (hWconv : Convex ℝ W) (hKconv : Convex ℝ K)
    (hdiff : DifferentiableOn ℝ R W) (hproj : IsBregmanProjection W K R y x)
    {u : V} (hu : u ∈ K ∩ W) :
    bregmanDivergence R u x + bregmanDivergence R x y ≤ bregmanDivergence R u y :=
  bregmanDivergence_pythagorean_of_inner_nonneg R
    (isBregmanProjection_first_order hWopen hWconv hKconv hdiff hproj hu)

omit [CompleteSpace V] in
private lemma convexOn_closure_of_continuousOn {W : Set V} {R : V → ℝ}
    (hRconv : ConvexOn ℝ W R) (hRcont : ContinuousOn R (closure W)) :
    ConvexOn ℝ (closure W) R := by
  refine ⟨hRconv.1.closure, fun x hx y hy a b ha hb hab ↦ ?_⟩
  have hclosed : IsClosed {p : V × V | p ∈ closure W ×ˢ closure W ∧
      R (a • p.1 + b • p.2) ≤ a * R p.1 + b * R p.2} := by
    have hcl : IsClosed (closure W ×ˢ closure W) := isClosed_closure.prod isClosed_closure
    have hcomb : ContinuousOn (fun p : V × V ↦ a • p.1 + b • p.2) (closure W ×ˢ closure W) :=
      (continuous_const.smul continuous_fst |>.add
        (continuous_const.smul continuous_snd)).continuousOn
    have hmaps : MapsTo (fun p : V × V ↦ a • p.1 + b • p.2) (closure W ×ˢ closure W) (closure W) :=
      fun p hp ↦ hRconv.1.closure hp.1 hp.2 ha hb hab
    have hlhs : ContinuousOn (fun p : V × V ↦ R (a • p.1 + b • p.2)) (closure W ×ˢ closure W) :=
      hRcont.comp hcomb hmaps
    have hfst : ContinuousOn (fun p : V × V ↦ R p.1) (closure W ×ˢ closure W) :=
      hRcont.comp continuous_fst.continuousOn (fun (_ : V × V) hp ↦ hp.1)
    have hsnd : ContinuousOn (fun p : V × V ↦ R p.2) (closure W ×ˢ closure W) :=
      hRcont.comp continuous_snd.continuousOn (fun (_ : V × V) hp ↦ hp.2)
    have hrhs : ContinuousOn (fun p : V × V ↦ a * R p.1 + b * R p.2) (closure W ×ˢ closure W) :=
      (continuousOn_const.mul hfst).add (continuousOn_const.mul hsnd)
    have hpre := (hrhs.sub hlhs).preimage_isClosed_of_isClosed hcl (isClosed_Ici (a := (0 : ℝ)))
    convert hpre using 1
    ext p
    simp [sub_nonneg]
  have hsub : W ×ˢ W ⊆ {p : V × V | p ∈ closure W ×ˢ closure W ∧
      R (a • p.1 + b • p.2) ≤ a * R p.1 + b * R p.2} := by
    rintro ⟨u, v⟩ ⟨hu, hv⟩
    exact ⟨⟨subset_closure hu, subset_closure hv⟩, by
      simpa [smul_eq_mul] using hRconv.2 hu hv ha hb hab⟩
  have hcl_prod : (x, y) ∈ closure (W ×ˢ W) := by
    rw [closure_prod_eq]
    exact ⟨hx, hy⟩
  simpa [smul_eq_mul] using (closure_minimal hsub hclosed hcl_prod).2

/-- Boundary-exclusion lemma (`main.tex:920–922`): if `R` is continuous on `closure W` and is a
mirror map on `W` (so `‖∇ R(x)‖ → ∞` on `∂W`), then no point of `K \ W` can minimize `D_R(·, y)`
over `K`. -/
private lemma minimizer_mem_interior_of_mirrorMap [FiniteDimensional ℝ V]
    {W K : Set V} {p : V → ℝ} {α : ℝ} {R : V → ℝ}
    (hM : IsMirrorMap W p α R) (hp : ∀ z : V, z ≠ 0 → 0 < p z)
    (hRcont : ContinuousOn R (closure W)) (hK : IsConstraintSet W K)
    {y xStar : V} (hxStar_mem : xStar ∈ K)
    (hxStar_min : IsMinOn (fun z ↦ bregmanDivergence R z y) K xStar) :
    xStar ∈ W := by
  by_contra hx_notW
  have hWopen : IsOpen W := hM.1
  have hWconv : Convex ℝ W := (hM.2.1.convexOn hp).1
  have hRconv_cl : ConvexOn ℝ (closure W) R :=
    convexOn_closure_of_continuousOn (hM.2.1.convexOn hp) hRcont
  have hfront : xStar ∈ frontier W := by
    rw [frontier, hWopen.interior_eq]
    exact ⟨hK.2.2.1 hxStar_mem, hx_notW⟩
  obtain ⟨x₀, hx₀K, hx₀W⟩ := hK.2.2.2
  -- Closed ball around x₀ inside open W
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp hWopen x₀ hx₀W
  have hball_sub : Metric.closedBall x₀ (r / 2) ⊆ W :=
    (Metric.closedBall_subset_ball (half_lt_self hr_pos)).trans hr_sub
  have hball_comp : IsCompact (Metric.closedBall x₀ (r / 2)) := isCompact_closedBall x₀ (r / 2)
  have hball_cont : ContinuousOn R (Metric.closedBall x₀ (r / 2)) :=
    hRcont.mono (hball_sub.trans subset_closure)
  obtain ⟨M, hM_bound⟩ := hball_comp.bddAbove_image hball_cont
  -- Curve x(t) = xStar + t • (x₀ - xStar) approaches xStar from inside K ∩ W
  let γ : ℝ → V := fun t ↦ xStar + t • (x₀ - xStar)
  have hγ_W : ∀ t ∈ Set.Ioc (0 : ℝ) 1, γ t ∈ W := by
    intro t ht
    have hy_int : xStar + (x₀ - xStar) ∈ interior W := by
      rw [add_sub_cancel, hWopen.interior_eq]
      exact hx₀W
    have hmem_int := hWconv.add_smul_mem_interior' (hK.2.2.1 hxStar_mem) hy_int ht
    rwa [hWopen.interior_eq] at hmem_int
  have hγ_K : ∀ t ∈ Set.Icc (0 : ℝ) 1, γ t ∈ K := by
    intro t ht
    have hEq : γ t = (1 - t) • xStar + t • x₀ := by
      simp only [γ, smul_sub, sub_smul, one_smul]; abel
    rw [hEq]
    exact hK.2.1 hxStar_mem hx₀K (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel 1 t)
  have hγ_tend : Tendsto γ (𝓝[>] (0 : ℝ)) (𝓝[W] xStar) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · have hcont : Continuous γ := by fun_prop
      have h0 : Tendsto γ (𝓝[>] (0 : ℝ)) (𝓝 (γ 0)) :=
        (hcont.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
      simpa [γ] using h0
    · filter_upwards [Ioo_mem_nhdsGT (zero_lt_one : (0 : ℝ) < 1)] with t ht
      exact hγ_W t ⟨ht.1, ht.2.le⟩
  have hnorm_atTop : Tendsto (fun t : ℝ ↦ ‖∇ R (γ t)‖) (𝓝[>] (0 : ℝ)) atTop :=
    (hM.2.2.2.2 xStar hfront).comp hγ_tend
  -- R(γ t) → R(xStar) as t → 0⁺
  have hR_tend : Tendsto (fun t : ℝ ↦ R (γ t)) (𝓝[>] (0 : ℝ)) (𝓝 (R xStar)) := by
    have hcl_tend : Tendsto γ (𝓝[>] (0 : ℝ)) (𝓝[closure W] xStar) :=
      hγ_tend.mono_right (nhdsWithin_mono _ subset_closure)
    exact (hRcont xStar (hK.2.2.1 hxStar_mem)).tendsto.comp hcl_tend
  -- Pick t ∈ (0, 1) where ‖∇ R (γ t)‖ is huge and R(γ t) ≥ R(xStar) - 1
  let B : ℝ := max 1 ((M - (R xStar - 1) - min 0 ⟪∇ R y, x₀ - xStar⟫ + 1) / (r / 2))
  have hev_norm : ∀ᶠ t in 𝓝[>] (0 : ℝ), B < ‖∇ R (γ t)‖ :=
    (Filter.tendsto_atTop.mp hnorm_atTop) (B + 1) |>.mono fun _ h ↦ by linarith
  have hev_R : ∀ᶠ t in 𝓝[>] (0 : ℝ), R xStar - 1 < R (γ t) :=
    hR_tend.eventually (Ioi_mem_nhds (by linarith))
  have hev_Ioo : ∀ᶠ t in 𝓝[>] (0 : ℝ), t ∈ Set.Ioo (0 : ℝ) 1 := Ioo_mem_nhdsGT zero_lt_one
  have hev_all : ∀ᶠ t in 𝓝[>] (0 : ℝ),
      t ∈ Set.Ioo (0 : ℝ) 1 ∧ B < ‖∇ R (γ t)‖ ∧ R xStar - 1 < R (γ t) :=
    hev_Ioo.and (hev_norm.and hev_R)
  obtain ⟨t, ht_Ioo, ht_norm, ht_R⟩ := hev_all.exists
  have hγt_W : γ t ∈ W := hγ_W t ⟨ht_Ioo.1, ht_Ioo.2.le⟩
  have hγt_K : γ t ∈ K := hγ_K t ⟨ht_Ioo.1.le, ht_Ioo.2.le⟩
  have hdiff_t : DifferentiableAt ℝ R (γ t) :=
    hM.2.2.1.differentiableAt (hWopen.mem_nhds hγt_W)
  -- Step 1: convexity of R on closure W gives D_R(xStar, γ t) ≥ 0, hence
  -- ⟪∇ R y, x₀ - xStar⟫ ≤ ⟪∇ R (γ t), x₀ - xStar⟫
  have hD_pos : 0 ≤ bregmanDivergence R xStar (γ t) :=
    bregmanDivergence_nonneg_of_convexOn hRconv_cl (hK.2.2.1 hxStar_mem)
      (subset_closure hγt_W) hdiff_t
  have hmin_le : bregmanDivergence R xStar y ≤ bregmanDivergence R (γ t) y := hxStar_min hγt_K
  have hsub_t : xStar - γ t = (-t) • (x₀ - xStar) := by
    simp only [γ, neg_smul]; abel
  have hinner_ge : ⟪∇ R y, x₀ - xStar⟫ ≤ ⟪∇ R (γ t), x₀ - xStar⟫ := by
    change 0 ≤ R xStar - R (γ t) - ⟪∇ R (γ t), xStar - γ t⟫ at hD_pos
    change R xStar - R y - ⟪∇ R y, xStar - y⟫ ≤ R (γ t) - R y - ⟪∇ R y, γ t - y⟫ at hmin_le
    have hdiff_y : ⟪∇ R y, γ t - y⟫ - ⟪∇ R y, xStar - y⟫ = t * ⟪∇ R y, x₀ - xStar⟫ := by
      rw [← inner_sub_right, show γ t - y - (xStar - y) = t • (x₀ - xStar) by simp [γ],
        inner_smul_right]
    rw [hsub_t, inner_smul_right] at hD_pos
    have hmul : t * ⟪∇ R y, x₀ - xStar⟫ ≤ t * ⟪∇ R (γ t), x₀ - xStar⟫ := by linarith
    exact le_of_mul_le_mul_left hmul ht_Ioo.1
  -- Step 2: test supporting hyperplane at z = x₀ + (r/2) • (∇ R (γ t) / ‖∇ R (γ t)‖) ∈ closedBall
  have hgrad_pos : 0 < ‖∇ R (γ t)‖ :=
    lt_of_le_of_lt (le_trans zero_le_one (le_max_left _ _)) ht_norm
  let z : V := x₀ + ((r / 2) / ‖∇ R (γ t)‖) • ∇ R (γ t)
  have hz_ball : z ∈ Metric.closedBall x₀ (r / 2) := by
    rw [Metric.mem_closedBall, dist_eq_norm, show z - x₀ = ((r / 2) / ‖∇ R (γ t)‖) • ∇ R (γ t) by
      simp [z], norm_smul, Real.norm_of_nonneg (by positivity)]
    rw [div_mul_cancel₀ _ hgrad_pos.ne']
  have hz_bound : R z ≤ M := hM_bound ⟨z, hz_ball, rfl⟩
  have hsup : 0 ≤ bregmanDivergence R z (γ t) :=
    bregmanDivergence_nonneg_of_convexOn hRconv_cl (subset_closure (hball_sub hz_ball))
      (subset_closure hγt_W) hdiff_t
  change 0 ≤ R z - R (γ t) - ⟪∇ R (γ t), z - γ t⟫ at hsup
  have hz_sub : z - γ t = (1 - t) • (x₀ - xStar) + ((r / 2) / ‖∇ R (γ t)‖) • ∇ R (γ t) := by
    simp only [z, γ, smul_sub, sub_smul, one_smul]; abel
  rw [hz_sub, inner_add_right, inner_smul_right, inner_smul_right,
    real_inner_self_eq_norm_sq] at hsup
  have hnorm_term : (r / 2) / ‖∇ R (γ t)‖ * ‖∇ R (γ t)‖ ^ 2 = (r / 2) * ‖∇ R (γ t)‖ := by
    field_simp [hgrad_pos.ne']
  rw [hnorm_term] at hsup
  have h1mt : 0 ≤ 1 - t := sub_nonneg.mpr ht_Ioo.2.le
  have hinner_low : min 0 ⟪∇ R y, x₀ - xStar⟫ ≤ (1 - t) * ⟪∇ R (γ t), x₀ - xStar⟫ := by
    calc min 0 ⟪∇ R y, x₀ - xStar⟫
        ≤ (1 - t) * min 0 ⟪∇ R y, x₀ - xStar⟫ := by
          nlinarith [min_le_left (0 : ℝ) ⟪∇ R y, x₀ - xStar⟫, ht_Ioo.1]
      _ ≤ (1 - t) * ⟪∇ R y, x₀ - xStar⟫ :=
          mul_le_mul_of_nonneg_left (min_le_right _ _) h1mt
      _ ≤ (1 - t) * ⟪∇ R (γ t), x₀ - xStar⟫ :=
          mul_le_mul_of_nonneg_left hinner_ge h1mt
  have hB_ge : (M - (R xStar - 1) - min 0 ⟪∇ R y, x₀ - xStar⟫ + 1) / (r / 2) ≤ B :=
    le_max_right _ _
  have hr2_pos : 0 < r / 2 := half_pos hr_pos
  have hbig : M - (R xStar - 1) - min 0 ⟪∇ R y, x₀ - xStar⟫ + 1 < (r / 2) * ‖∇ R (γ t)‖ := by
    have hlt := lt_of_le_of_lt hB_ge ht_norm
    rwa [div_lt_iff₀ hr2_pos, mul_comm] at hlt
  linarith

/-- Existence and uniqueness of the Bregman projection (`main.tex:911–922`) for a compact
constraint set `K` and any continuous-on-`closure W` mirror map `R` (`α ≥ 0`, covering both
strongly convex mirror maps and `0`-regularizers such as negative Shannon entropy on the closed
simplex). -/
theorem existsUnique_isBregmanProjection_of_isCompact [FiniteDimensional ℝ V]
    {W K : Set V} {p : V → ℝ} {α : ℝ} {R : V → ℝ}
    (hM : IsMirrorMap W p α R) (hp : ∀ z : V, z ≠ 0 → 0 < p z)
    (hRcont : ContinuousOn R (closure W)) (hK : IsConstraintSet W K)
    (hKcomp : IsCompact K) (y : V) :
    ∃! x : V, IsBregmanProjection W K R y x := by
  have hDcont : ContinuousOn (fun z ↦ bregmanDivergence R z y) K := by
    have hlin : Continuous (fun z : V ↦ R y + ⟪∇ R y, z - y⟫) := by fun_prop
    have hsub : ContinuousOn (fun z ↦ R z - (R y + ⟪∇ R y, z - y⟫)) K :=
      (hRcont.mono hK.2.2.1).sub hlin.continuousOn
    refine hsub.congr fun z _ ↦ ?_
    change R z - R y - ⟪∇ R y, z - y⟫ = R z - (R y + ⟪∇ R y, z - y⟫)
    ring
  obtain ⟨x₀, hx₀K, _⟩ := hK.2.2.2
  obtain ⟨xStar, hxStarK, hxStarMin⟩ := hKcomp.exists_isMinOn ⟨x₀, hx₀K⟩ hDcont
  have hxStarW : xStar ∈ W := minimizer_mem_interior_of_mirrorMap hM hp hRcont hK hxStarK hxStarMin
  refine ⟨xStar, ⟨⟨hxStarK, hxStarW⟩, fun z hz ↦ hxStarMin hz.1⟩, fun x hx ↦ ?_⟩
  exact isBregmanProjection_unique (hM.2.1.strictConvexOn hp) hK.2.1 hx
    ⟨⟨hxStarK, hxStarW⟩, fun z hz ↦ hxStarMin hz.1⟩

/-- Existence and uniqueness of the Bregman projection (`main.tex:911–922`, cf. Lemma 3.11.3 in
[Portella2019]): in finite dimensions, for any continuous-on-`closure W` `α`-strongly convex mirror
map (`α > 0`, w.r.t. `‖·‖`) and any closed constraint set `K` (not necessarily bounded), every
`y ∈ W` admits a unique Bregman projection onto `K ∩ W`. -/
theorem existsUnique_isBregmanProjection [FiniteDimensional ℝ V]
    {W K : Set V} {α : ℝ} {R : V → ℝ}
    (hM : IsMirrorMap W norm α R) (hα : 0 < α)
    (hRcont : ContinuousOn R (closure W)) (hK : IsConstraintSet W K)
    {y : V} (hy : y ∈ W) :
    ∃! x : V, IsBregmanProjection W K R y x := by
  have hp : ∀ z : V, z ≠ 0 → 0 < ‖z‖ := fun _ hz ↦ norm_pos_iff.mpr hz
  have hsc : StrongConvexOnWith W norm α R := hM.2.1.2.2 hα
  have hdiffy : DifferentiableAt ℝ R y := hM.2.2.1.differentiableAt (hM.1.mem_nhds hy)
  -- Quadratic lower bound extends by continuity from W to closure W
  have hquad_cl : ∀ x ∈ closure W, α / 2 * ‖x - y‖ ^ 2 ≤ bregmanDivergence R x y := by
    intro x hx
    have hDcont_cl : ContinuousOn (fun z ↦ bregmanDivergence R z y) (closure W) := by
      have hlin : Continuous (fun z : V ↦ R y + ⟪∇ R y, z - y⟫) := by fun_prop
      exact (hRcont.sub hlin.continuousOn).congr fun z _ ↦ by
        change R z - R y - ⟪∇ R y, z - y⟫ = R z - (R y + ⟪∇ R y, z - y⟫); ring
    have hqcont : Continuous (fun z : V ↦ α / 2 * ‖z - y‖ ^ 2) := by fun_prop
    have hclosed : IsClosed {z ∈ closure W | α / 2 * ‖z - y‖ ^ 2 ≤ bregmanDivergence R z y} := by
      have h1 : ContinuousOn (fun z ↦ bregmanDivergence R z y - α / 2 * ‖z - y‖ ^ 2) (closure W) :=
        hDcont_cl.sub hqcont.continuousOn
      have hpre := h1.preimage_isClosed_of_isClosed isClosed_closure (isClosed_Ici (a := (0 : ℝ)))
      convert hpre using 1
      ext z
      simp [sub_nonneg]
    have hsub : W ⊆ {z ∈ closure W | α / 2 * ‖z - y‖ ^ 2 ≤ bregmanDivergence R z y} :=
      fun z hz ↦ ⟨subset_closure hz, hsc.bregmanDivergence_ge hz hy hdiffy⟩
    exact (closure_minimal hsub hclosed hx).2
  -- Restrict to the compact sublevel set S = {x ∈ K | D_R(x, y) ≤ D_R(x₀, y)}
  obtain ⟨x₀, hx₀K, _⟩ := hK.2.2.2
  let c : ℝ := bregmanDivergence R x₀ y
  let S : Set V := {x ∈ K | bregmanDivergence R x y ≤ c}
  have hDcont_K : ContinuousOn (fun z ↦ bregmanDivergence R z y) K := by
    have hlin : Continuous (fun z : V ↦ R y + ⟪∇ R y, z - y⟫) := by fun_prop
    exact ((hRcont.mono hK.2.2.1).sub hlin.continuousOn).congr fun z _ ↦ by
      change R z - R y - ⟪∇ R y, z - y⟫ = R z - (R y + ⟪∇ R y, z - y⟫); ring
  have hS_closed : IsClosed S := by
    have hpre := hDcont_K.preimage_isClosed_of_isClosed hK.1 (isClosed_Iic (a := c))
    exact hpre
  have hS_bdd : Bornology.IsBounded S := by
    refine (Metric.isBounded_closedBall (x := y) (r := Real.sqrt (max 0 (2 * c / α)))).subset ?_
    intro x ⟨hxK, hxle⟩
    rw [Metric.mem_closedBall, dist_eq_norm]
    have hq := hquad_cl x (hK.2.2.1 hxK)
    have hsq : ‖x - y‖ ^ 2 ≤ max 0 (2 * c / α) := by
      refine le_trans ?_ (le_max_right 0 _)
      rw [le_div_iff₀ hα]
      linarith
    exact Real.le_sqrt_of_sq_le hsq
  have hS_comp : IsCompact S := Metric.isCompact_of_isClosed_isBounded hS_closed hS_bdd
  have hS_ne : S.Nonempty := ⟨x₀, hx₀K, le_rfl⟩
  obtain ⟨xStar, hxStarS, hxStarSMin⟩ := hS_comp.exists_isMinOn hS_ne (hDcont_K.mono fun _ h ↦ h.1)
  have hxStarMin : IsMinOn (fun z ↦ bregmanDivergence R z y) K xStar := by
    intro z hz
    by_cases hzc : bregmanDivergence R z y ≤ c
    · exact hxStarSMin ⟨hz, hzc⟩
    · exact le_trans hxStarS.2 (le_of_not_ge hzc)
  have hxStarW : xStar ∈ W :=
    minimizer_mem_interior_of_mirrorMap hM hp hRcont hK hxStarS.1 hxStarMin
  refine ⟨xStar, ⟨⟨hxStarS.1, hxStarW⟩, fun z hz ↦ hxStarMin hz.1⟩, fun x hx ↦ ?_⟩
  exact isBregmanProjection_unique (hM.2.1.strictConvexOn hp) hK.2.1 hx
    ⟨⟨hxStarS.1, hxStarW⟩, fun z hz ↦ hxStarMin hz.1⟩

end MirrorMapAndProjection

section NonVacuityWitnesses

/-- Concrete non-vacuity witness for Appendix B:
1. Euclidean mirror map `R_2` on `ℝ^2` with constraint set `{x | x 0 + x 1 = 1}` has a unique
   Bregman projection for `y = (0, 0)`.
2. Entropic mirror map `R_S` on `posOrthant 2` with the closed probability simplex `closedSimplex 2`
   (which meets `∂(posOrthant 2)`) satisfies `IsMirrorMap` and `IsConstraintSet`, and admits a
   unique Bregman projection strictly in the interior `posSimplex 2`. -/
theorem mirrorDescent_nonvacuity :
    (∃! x : EuclideanSpace ℝ (Fin 2),
      IsBregmanProjection Set.univ (closedSimplex 2) euclideanReg 0 x) ∧
    (IsMirrorMap (posOrthant 2) (l1Seminorm 2) 0 negShannonReg ∧
      IsConstraintSet (posOrthant 2) (closedSimplex 2) ∧
      ∃! x : EuclideanSpace ℝ (Fin 2),
        IsBregmanProjection (posOrthant 2) (closedSimplex 2) negShannonReg
          (WithLp.toLp 2 (fun _ : Fin 2 ↦ (1 / 2 : ℝ))) x) := by
  have hK_closed : IsClosed (closedSimplex 2) := by
    have heq : closedSimplex 2 =
        (⋂ i : Fin 2, {x : EuclideanSpace ℝ (Fin 2) | 0 ≤ x i}) ∩
          {x : EuclideanSpace ℝ (Fin 2) | ∑ i : Fin 2, x i = 1} := by
      ext x; simp [closedSimplex]
    rw [heq]
    refine (isClosed_iInter fun i ↦
      isClosed_le continuous_const (PiLp.continuous_apply 2 _ i)).inter ?_
    have hsum_cont : Continuous (fun x : EuclideanSpace ℝ (Fin 2) ↦ ∑ i : Fin 2, x i) := by
      have hfn : (fun x : EuclideanSpace ℝ (Fin 2) ↦ ∑ i : Fin 2, x i) =
          fun x ↦ x 0 + x 1 := by ext x; exact Fin.sum_univ_two _
      rw [hfn]
      exact (PiLp.continuous_apply 2 _ (0 : Fin 2)).add (PiLp.continuous_apply 2 _ (1 : Fin 2))
    exact isClosed_eq hsum_cont continuous_const
  have hK_conv : Convex ℝ (closedSimplex 2) := by
    intro x hx y hy a b ha hb hab
    refine ⟨fun i ↦ ?_, ?_⟩
    · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      exact add_nonneg (mul_nonneg ha (hx.1 i)) (mul_nonneg hb (hy.1 i))
    · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
        ← Finset.mul_sum, hx.2, hy.2]
      linarith
  let mid : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 (fun _ : Fin 2 ↦ (1 / 2 : ℝ))
  have hmid_pos : mid ∈ posOrthant 2 := fun _ ↦ by norm_num [mid]
  have hmid_K : mid ∈ closedSimplex 2 :=
    ⟨fun _ ↦ by norm_num [mid], by simp [mid]⟩
  have hK_sub_cl : closedSimplex 2 ⊆ closure (posOrthant 2) := by
    intro x hx
    rw [Metric.mem_closure_iff]
    intro ε hε
    let δ : ℝ := ε / 4
    have hδ : 0 < δ := by positivity
    let z : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 (fun i : Fin 2 ↦ x i + δ)
    refine ⟨z, fun i ↦ by linarith [hx.1 i], ?_⟩
    rw [dist_eq_norm, EuclideanSpace.norm_eq]
    have hsum : ∑ i : Fin 2, ‖(x - z) i‖ ^ 2 = 2 * δ ^ 2 := by
      simp only [Fin.sum_univ_two, PiLp.sub_apply, z, Real.norm_eq_abs]
      have h0 : x 0 - (x 0 + δ) = -δ := by ring
      have h1 : x 1 - (x 1 + δ) = -δ := by ring
      rw [h0, h1, abs_neg, abs_of_pos hδ]
      ring
    rw [hsum]
    have hlt : 2 * δ ^ 2 < ε ^ 2 := by
      dsimp only [δ]
      nlinarith
    exact (Real.sqrt_lt' hε).mpr hlt
  have hK_cs : IsConstraintSet (posOrthant 2) (closedSimplex 2) :=
    ⟨hK_closed, hK_conv, hK_sub_cl, ⟨mid, hmid_K, hmid_pos⟩⟩
  have hK_cs_univ : IsConstraintSet Set.univ (closedSimplex 2) :=
    ⟨hK_closed, hK_conv, fun _ _ ↦ by simp, ⟨mid, hmid_K, trivial⟩⟩
  have hK_comp : IsCompact (closedSimplex 2) := by
    have hbdd : Bornology.IsBounded (closedSimplex 2) := by
      refine (Metric.isBounded_closedBall (x := (0 : EuclideanSpace ℝ (Fin 2))) (r := 2)).subset ?_
      intro x hx
      rw [Metric.mem_closedBall, dist_zero_right, EuclideanSpace.norm_eq]
      have hsum_eq : x 0 + x 1 = 1 := by
        have hsum := hx.2
        rwa [Fin.sum_univ_two] at hsum
      have hle0 : x 0 ≤ 1 := by linarith [hx.1 1]
      have hle1 : x 1 ≤ 1 := by linarith [hx.1 0]
      have hsq : ∑ i : Fin 2, ‖x i‖ ^ 2 ≤ 4 := by
        simp only [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]
        nlinarith [hx.1 0, hx.1 1]
      exact Real.sqrt_le_iff.mpr ⟨by norm_num, by linarith⟩
    exact Metric.isCompact_of_isClosed_isBounded hK_closed hbdd
  have hR2_cont : ContinuousOn (euclideanReg (V := EuclideanSpace ℝ (Fin 2))) (closure Set.univ) :=
    (by unfold euclideanReg; fun_prop : Continuous euclideanReg).continuousOn
  have hRS_cont : ContinuousOn (negShannonReg (n := 2)) (closure (posOrthant 2)) := by
    have hcont : Continuous (negShannonReg (n := 2)) := by
      have hfn : negShannonReg (n := 2) =
          fun x ↦ x 0 * Real.log (x 0) + x 1 * Real.log (x 1) := by
        ext x; exact Fin.sum_univ_two _
      rw [hfn]
      exact (Real.continuous_mul_log.comp (PiLp.continuous_apply 2 _ (0 : Fin 2))).add
        (Real.continuous_mul_log.comp (PiLp.continuous_apply 2 _ (1 : Fin 2)))
    exact hcont.continuousOn
  have hl1_pos : ∀ z : EuclideanSpace ℝ (Fin 2), z ≠ 0 → 0 < l1Seminorm 2 z := by
    intro z hz
    have hex : ∃ i : Fin 2, z i ≠ 0 := by
      by_contra hall; push Not at hall; exact hz (by ext i; exact hall i)
    obtain ⟨i₀, hi₀⟩ := hex
    exact Finset.sum_pos' (fun i _ ↦ abs_nonneg (z i))
      ⟨i₀, Finset.mem_univ i₀, abs_pos.mpr hi₀⟩
  refine ⟨existsUnique_isBregmanProjection isMirrorMap_euclideanReg zero_lt_one hR2_cont
      hK_cs_univ trivial,
    isMirrorMap_negShannonReg 2, hK_cs,
    existsUnique_isBregmanProjection_of_isCompact (isMirrorMap_negShannonReg 2) hl1_pos
      hRS_cont hK_cs hK_comp mid⟩

end NonVacuityWitnesses

end Papers.arxiv_2310_17716
