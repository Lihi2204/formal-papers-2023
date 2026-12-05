module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrei Stan, "Role of partial functionals
   in the study of variational systems", arXiv:2311.15552 (v1),
   https://arxiv.org/abs/2311.15552v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2311_15552.EllipticApplication

import Mathlib.Basic.Real.Basic
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import TauCeti.Analysis.Sobolev.Poincare.W1p0
import TauCeti.MeasureTheory.Function.L2Space
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Unit-Ball Counterexamples and Non-Vacuity Witness for Coupled Elliptic Systems (`n = 3`)

This module formalizes, under standard Lean axioms, explicit `3`-dimensional unit-ball
(`B(0, 1) ⊆ ℝ³`) counterexamples and a concrete non-vacuity witness complementing Subsection 3.1
of Andrei Stan, *"Role of partial functionals in the study of variational systems"*
(`arXiv:2311.15552v1`):

1. **Counterexamples on the unit ball `B(0, 1) ⊆ ℝ³` (`n = 3`)**: constructs explicit `C¹`
   potentials and strongly monotone symmetric operators on `unitBall3` refuting both the uninverted
   `θ • M_bar` scaling in `(H3)` (`not_exists_criticalPoint_nash_of_mul_theta_ball3`) and the
   first-component pairing `x - x'` in the second inequality of `(H2)`
   (`not_exists_criticalPoint_nash_of_h2_fst_pairing_ball3`).
2. **Concrete non-vacuity witness on `B(0, 1) ⊆ ℝ³`**: proves
   `exists_nontrivial_elliptic_solution_unitBall3`, exhibiting an explicit coupled nonlinear `C¹`
   potential and strictly positive matrix `M_bar` satisfying all hypotheses of
   `exists_criticalPoint_and_nash_energyH10` on `unitBall3HelmholtzEnergyH10` whose Nash saddle
   point `(u*, v*)` is nonzero in both components (`u* ≠ 0`, `v* ≠ 0`).

## Main declarations

* Unit-ball counterexamples (`n = 3`):
  `not_exists_criticalPoint_nash_of_mul_theta_ball3`,
  `not_exists_criticalPoint_nash_of_h2_fst_pairing_ball3`.
* Concrete non-vacuity witness (`n = 3`):
  `exists_nontrivial_elliptic_solution_unitBall3`.

## Source correspondence

Read against `elsarticle-template-harv.tex` (`arXiv:2311.15552v1`,
Subsection 3.1, lines 656--733):

* Conditions `(H1)`--`(H3)` and main elliptic existence theorem (lines 656--733):
  `not_exists_criticalPoint_nash_of_mul_theta_ball3`,
  `not_exists_criticalPoint_nash_of_h2_fst_pairing_ball3`,
  `exists_nontrivial_elliptic_solution_unitBall3`.

## Formalization Notes

* Subsection 3.1, Condition `(H2)`, second inequality (line 667 of `arXiv:2311.15552v1`, echoed on
  lines 720--721): the second monotonicity inequality pairs `f₂(x, y) - f₂(x', y')` with `x - x'`
  instead of `y - y'`. `not_exists_criticalPoint_nash_of_h2_fst_pairing_ball3` constructs an
  explicit counterexample on `unitBall3 ⊆ ℝ³` (`θ = 1`, `A = helmholtzOp unitBall3`) satisfying
  `(H1)`, `(H3)`, and the printed `x - x'` form of `(H2)` for which no critical point attains the
  partial supremum of `E₂`.
* Subsection 3.1, Condition `(H3)` and `(H1)` scaling (lines 657--659, 674--680, 701, 706, 717,
  723--725 of `arXiv:2311.15552v1`): propagating the inverted Poincaré constant `√θ` from line 234
  causes `(H3)` to assume convergence to zero of `θ • M_bar` rather than `θ⁻¹ • M_bar`.
  `not_exists_criticalPoint_nash_of_mul_theta_ball3` constructs an explicit counterexample on
  `unitBall3 ⊆ ℝ³` satisfying `(H1)`, repaired `(H2)`, and convergence to zero of `θ • M_bar` for
  which no critical point attains the partial infimum of `E₁`.
-/

public section

noncomputable section

namespace Papers.arxiv_2311_15552

open Bornology Filter Function MeasureTheory Metric Set TopologicalSpace TauCeti
open scoped ENNReal InnerProductSpace Matrix NNReal Topology

/-! ### Auxiliary Scalar Calculus Estimates -/

section ScalarHelpers

private lemma abs_sin_sub_sin_le_abs (a b : ℝ) : |Real.sin a - Real.sin b| ≤ |a - b| := by
  have hd : ∀ t : ℝ, ‖deriv Real.sin t‖ ≤ 1 := fun t ↦ by
    rw [Real.deriv_sin, Real.norm_eq_abs]; exact Real.abs_cos_le_one t
  simpa only [Real.norm_eq_abs, one_mul] using
    convex_univ.norm_image_sub_le_of_norm_deriv_le
      (fun _ _ ↦ Real.differentiableAt_sin) (fun t _ ↦ hd t) (mem_univ b) (mem_univ a)

private lemma abs_cos_sub_cos_le_abs (a b : ℝ) : |Real.cos a - Real.cos b| ≤ |a - b| := by
  have hd : ∀ t : ℝ, ‖deriv Real.cos t‖ ≤ 1 := fun t ↦ by
    rw [Real.deriv_cos, Real.norm_eq_abs, abs_neg]; exact Real.abs_sin_le_one t
  simpa only [Real.norm_eq_abs, one_mul] using
    convex_univ.norm_image_sub_le_of_norm_deriv_le
      (fun _ _ ↦ Real.differentiableAt_cos) (fun t _ ↦ hd t) (mem_univ b) (mem_univ a)

private lemma abs_inv_one_add_sq_sub_le (a b : ℝ) :
    |1 / (1 + a ^ 2) - 1 / (1 + b ^ 2)| ≤ |a - b| := by
  have ha : 0 < 1 + a ^ 2 := by positivity
  have hb : 0 < 1 + b ^ 2 := by positivity
  have heq : 1 / (1 + a ^ 2) - 1 / (1 + b ^ 2) =
      (b - a) * (a + b) / ((1 + a ^ 2) * (1 + b ^ 2)) := by field_simp [ha.ne', hb.ne']; ring
  rw [heq, abs_div, abs_mul, abs_of_pos (mul_pos ha hb), abs_sub_comm b a]
  refine (div_le_iff₀ (mul_pos ha hb)).mpr (mul_le_mul_of_nonneg_left ?_ (abs_nonneg _))
  have htri : |a + b| ≤ |a| + |b| := abs_add_le a b
  nlinarith [sq_nonneg (|a| - 1), sq_nonneg (|b| - 1), sq_abs a, sq_abs b,
    mul_nonneg (sq_nonneg a) (sq_nonneg b)]

private lemma monotone_arctan : Monotone Real.arctan :=
  monotone_of_deriv_nonneg Real.differentiable_arctan fun t ↦ by rw [Real.deriv_arctan]; positivity

private lemma abs_arctan_sub_le (a b : ℝ) : |Real.arctan a - Real.arctan b| ≤ |a - b| := by
  have hd : ∀ t : ℝ, ‖deriv Real.arctan t‖ ≤ 1 := fun t ↦ by
    rw [Real.deriv_arctan, Real.norm_eq_abs, abs_of_pos (by positivity)]
    exact div_le_one_of_le₀ (by linarith [sq_nonneg t]) (by positivity)
  simpa only [Real.norm_eq_abs, one_mul] using
    convex_univ.norm_image_sub_le_of_norm_deriv_le
      (fun t _ ↦ Real.differentiableAt_arctan t) (fun t _ ↦ hd t) (mem_univ b) (mem_univ a)

private lemma abs_arctan_le_two (a : ℝ) : |Real.arctan a| ≤ 2 :=
  abs_le.mpr ⟨by linarith [Real.neg_pi_div_two_lt_arctan a, Real.pi_le_four],
    by linarith [Real.arctan_lt_pi_div_two a, Real.pi_le_four]⟩

private lemma arctan_mul_self_nonneg_and_eq_zero (z : ℝ) :
    0 ≤ Real.arctan z * z ∧ (Real.arctan z * z = 0 ↔ z = 0) := by
  refine ⟨?_, by rw [mul_eq_zero, Real.arctan_eq_zero_iff, or_self]⟩
  rcases lt_trichotomy z 0 with hz | rfl | hz
  · exact mul_nonneg_of_nonpos_of_nonpos (Real.arctan_lt_zero.mpr hz).le hz.le
  · simp
  · exact mul_nonneg (Real.arctan_pos.mpr hz).le hz.le

private lemma abs_arctan_sub_div_one_add_sq_le (z : ℝ) :
    |Real.arctan z - z / (1 + z ^ 2)| ≤ z ^ 2 := by
  let φ : ℝ → ℝ := fun t ↦ Real.arctan t - t / (1 + t ^ 2)
  have hφ_deriv (t : ℝ) : HasDerivAt φ (2 * t ^ 2 / (1 + t ^ 2) ^ 2) t := by
    have hd_sq : HasDerivAt (fun s : ℝ ↦ s ^ 2) (2 * t) t :=
      ((hasDerivAt_id' t).pow 2).congr_deriv (by ring)
    have hd_den : HasDerivAt (fun s : ℝ ↦ 1 + s ^ 2) (2 * t) t :=
      ((hasDerivAt_const t (1 : ℝ)).add hd_sq).congr_deriv (by ring)
    have hpos : (1 + t ^ 2 : ℝ) ≠ 0 := by positivity
    exact ((Real.hasDerivAt_arctan t).sub ((hasDerivAt_id' t).div hd_den hpos)).congr_deriv
      (by field_simp [hpos]; ring)
  have hnonneg : ∀ t : ℝ, 0 ≤ t → 0 ≤ φ t ∧ φ t ≤ t ^ 2 := fun t ht ↦ by
    have hm₁ : MonotoneOn φ (Ici 0) :=
      monotoneOn_of_deriv_nonneg (convex_Ici 0)
        (fun s _ ↦ (hφ_deriv s).continuousAt.continuousWithinAt)
        (fun s _ ↦ (hφ_deriv s).differentiableAt.differentiableWithinAt)
        fun s _ ↦ by rw [(hφ_deriv s).deriv]; positivity
    let ψ : ℝ → ℝ := fun s ↦ s ^ 2 - φ s
    have hψ_deriv (s : ℝ) : HasDerivAt ψ (2 * s - 2 * s ^ 2 / (1 + s ^ 2) ^ 2) s :=
      (((hasDerivAt_id' s).pow 2).congr_deriv (by ring)).sub (hφ_deriv s)
    have hm₂ : MonotoneOn ψ (Ici 0) :=
      monotoneOn_of_deriv_nonneg (convex_Ici 0)
        (fun s _ ↦ (hψ_deriv s).continuousAt.continuousWithinAt)
        (fun s _ ↦ (hψ_deriv s).differentiableAt.differentiableWithinAt) fun s hs ↦ by
          rw [(hψ_deriv s).deriv, sub_nonneg, div_le_iff₀ (by positivity)]
          have hs_pos : 0 < s := by simpa only [interior_Ici, mem_Ioi] using hs
          have h1 : s ≤ (1 + s ^ 2) ^ 2 := by
            nlinarith [sq_nonneg (s - 1), sq_nonneg s, sq_nonneg (s ^ 2)]
          nlinarith
    have h0 : φ 0 = 0 := by simp [φ]
    have hlo : φ 0 ≤ φ t := hm₁ (le_refl 0) ht ht
    have hhi : ψ 0 ≤ ψ t := hm₂ (le_refl 0) ht ht
    dsimp only [ψ] at hhi; rw [h0] at hlo hhi
    exact ⟨hlo, by nlinarith⟩
  rcases le_total 0 z with hz | hz
  · obtain ⟨_, hhi⟩ := hnonneg z hz
    exact abs_le.mpr ⟨by linarith [sq_nonneg z], hhi⟩
  · obtain ⟨_, hhi⟩ := hnonneg (-z) (neg_nonneg.mpr hz)
    have hodd : φ (-z) = -φ z := by dsimp only [φ]; rw [Real.arctan_neg, neg_sq, neg_div]; ring
    rw [← abs_neg, ← hodd]
    exact abs_le.mpr ⟨by linarith [sq_nonneg z], by simpa only [neg_sq] using hhi⟩

private lemma h2_of_joint_lipschitz {F : ℝ × ℝ → ℝ} {c : ℝ}
    (hf₁ : ∀ x y x' y' : ℝ,
      |deriv (fun s ↦ F (s, y)) x - deriv (fun s ↦ F (s, y')) x'| ≤ c * (|x - x'| + |y - y'|))
    (hf₂ : ∀ x y x' y' : ℝ,
      |deriv (fun s ↦ F (x, s)) y - deriv (fun s ↦ F (x', s)) y'| ≤ c * (|x - x'| + |y - y'|))
    (x y x' y' : ℝ) :
    let M : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![c, c], ![c, c]]
    (deriv (fun s ↦ F (s, y)) x - deriv (fun s ↦ F (s, y')) x') * (x - x') ≤
        M 0 0 * (x - x') ^ 2 + M 0 1 * |x - x'| * |y - y'| ∧
      (deriv (fun s ↦ F (x, s)) y - deriv (fun s ↦ F (x', s)) y') * (y - y') ≥
        -(M 1 1 * (y - y') ^ 2 + M 1 0 * |x - x'| * |y - y'|) := by
  dsimp only
  simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  constructor
  · have h1 := mul_le_mul_of_nonneg_right (hf₁ x y x' y') (abs_nonneg (x - x'))
    have h2 : |(deriv (fun s ↦ F (s, y)) x - deriv (fun s ↦ F (s, y')) x') * (x - x')| =
        |deriv (fun s ↦ F (s, y)) x - deriv (fun s ↦ F (s, y')) x'| * |x - x'| := abs_mul _ _
    have h3 := le_abs_self ((deriv (fun s ↦ F (s, y)) x - deriv (fun s ↦ F (s, y')) x') * (x - x'))
    have h4 : c * (|x - x'| + |y - y'|) * |x - x'| =
        c * (x - x') ^ 2 + c * |x - x'| * |y - y'| := by rw [← sq_abs (x - x')]; ring
    linarith
  · have h1 := mul_le_mul_of_nonneg_right (hf₂ x y x' y') (abs_nonneg (y - y'))
    have h2 : |(deriv (fun s ↦ F (x, s)) y - deriv (fun s ↦ F (x', s)) y') * (y - y')| =
        |deriv (fun s ↦ F (x, s)) y - deriv (fun s ↦ F (x', s)) y'| * |y - y'| := abs_mul _ _
    have h3 := neg_abs_le ((deriv (fun s ↦ F (x, s)) y - deriv (fun s ↦ F (x', s)) y') * (y - y'))
    have h4 : c * (|x - x'| + |y - y'|) * |y - y'| =
        c * (y - y') ^ 2 + c * |x - x'| * |y - y'| := by rw [← sq_abs (y - y')]; ring
    linarith

private lemma hlin_of_bounded_partial_derivs {F : ℝ × ℝ → ℝ} (hF : ContDiff ℝ 1 F)
    {L : ℝ} (hL : 0 ≤ L)
    (hb₁ : ∀ x y : ℝ, |deriv (fun s ↦ F (s, y)) x| ≤ L)
    (hb₂ : ∀ x y : ℝ, |deriv (fun s ↦ F (x, s)) y| ≤ L) :
    ∃ M ≥ 0, ∀ x y : ℝ,
      ‖potentialGrad₁ F x y‖ ≤ M * (1 + ‖x‖ + ‖y‖) ∧
        ‖potentialGrad₂ F x y‖ ≤ M * (1 + ‖x‖ + ‖y‖) := by
  have hdiff : Differentiable ℝ F := hF.differentiable one_ne_zero
  refine ⟨L, hL, fun x y ↦ ?_⟩
  have hR : L ≤ L * (1 + ‖x‖ + ‖y‖) :=
    le_mul_of_one_le_right hL (by linarith [norm_nonneg x, norm_nonneg y])
  exact ⟨by rw [potentialGrad₁_real_eq_deriv hdiff, Real.norm_eq_abs]; exact (hb₁ x y).trans hR,
    by rw [potentialGrad₂_real_eq_deriv hdiff, Real.norm_eq_abs]; exact (hb₂ x y).trans hR⟩

end ScalarHelpers

/-! ### 1. Counterexamples on `B(0, 1) ⊆ ℝ³` for `(H3)` Scaling and `(H2)` Pairing -/

section CounterexamplesBall3

attribute [local instance] TauCeti.W1p0.instNormedAddCommGroup TauCeti.W1p0.instInnerProductSpace

private lemma isFiniteMeasure_restrict_unitBall3 :
    IsFiniteMeasure (volume.restrict (unitBall3 : Set (EuclideanSpace ℝ (Fin 3)))) :=
  ⟨by rw [Measure.restrict_apply_univ]; exact isBounded_unitBall3.measure_lt_top⟩

private lemma energyH10L2Lift_injective {n : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    {θ : ℝ} {A : W1p0 volume Ω 2 →L[ℝ] StrongDual ℝ (W1p0 volume Ω 2)}
    (hA : IsStronglyMonotoneWith θ A) (hsym : IsSymmetricOp A) :
    Function.Injective (energyH10L2Lift hA hsym) := by
  intro f g hfg
  have horth : ∀ y : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))),
      ⟪y, f - g⟫_ℝ = 0 := fun y ↦ by
    refine (W1p0.denseRange_valueL_two (mu := volume) (Omega := Ω)).induction_on y
      (isClosed_eq (continuous_id.inner continuous_const) continuous_const) fun w ↦ ?_
    have hw : ⟪energyH10L2Lift hA hsym f, (⟨w⟩ : EnergyH10 hA hsym)⟫_ℝ =
        ⟪energyH10L2Lift hA hsym g, (⟨w⟩ : EnergyH10 hA hsym)⟫_ℝ := congrArg (inner ℝ · ⟨w⟩) hfg
    rw [inner_energyH10L2Lift_left, inner_energyH10L2Lift_left, energyH10ValueCLM_apply] at hw
    rw [real_inner_comm, W1p0.valueL_apply, inner_sub_left, hw, sub_self]
  exact sub_eq_zero.mp (inner_self_eq_zero.mp (horth (f - g)))

private lemma energyH10_zero_value_ae {n : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    {θ : ℝ} {A : W1p0 volume Ω 2 →L[ℝ] StrongDual ℝ (W1p0 volume Ω 2)}
    (hA : IsStronglyMonotoneWith θ A) (hsym : IsSymmetricOp A) :
    (W1p.value ((0 : EnergyH10 hA hsym).val : W1p volume Ω 2) : _ → ℝ) =ᵐ[
      volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))] 0 := by
  have hz : W1p.value ((0 : EnergyH10 hA hsym).val : W1p volume Ω 2) = 0 := by
    rw [← energyH10ValueCLM_apply, map_zero]
  rw [hz]; exact Lp.coeFn_zero ℝ 2 _

private lemma integral_cos_split_unitBall3 (w₀ : W1p0 volume unitBall3 2) :
    let μ := volume.restrict (unitBall3 : Set (EuclideanSpace ℝ (Fin 3)))
    (∫ x in (unitBall3 : Set (EuclideanSpace ℝ (Fin 3))),
        Real.cos (W1p.value (w₀ : W1p volume unitBall3 2) x)) =
      μ.real Set.univ -
        ∫ x in (unitBall3 : Set (EuclideanSpace ℝ (Fin 3))),
          (1 - Real.cos (W1p.value (w₀ : W1p volume unitBall3 2) x)) := by
  let μ := volume.restrict (unitBall3 : Set (EuclideanSpace ℝ (Fin 3)))
  have _ : IsFiniteMeasure μ := isFiniteMeasure_restrict_unitBall3
  have hint_cos : Integrable
      (fun x ↦ Real.cos (W1p.value (w₀ : W1p volume unitBall3 2) x)) μ :=
    (integrable_const (1 : ℝ)).mono'
      (Real.continuous_cos.comp_aestronglyMeasurable
        (Lp.aestronglyMeasurable (W1p.value (w₀ : W1p volume unitBall3 2))))
      (.of_forall fun _ ↦ by rw [Real.norm_eq_abs]; exact Real.abs_cos_le_one _)
  have h := integral_sub (μ := μ) (integrable_const (1 : ℝ)) hint_cos
  rw [integral_const, smul_eq_mul, mul_one] at h
  change (∫ x, Real.cos (W1p.value (w₀ : W1p volume unitBall3 2) x) ∂μ) =
    μ.real Set.univ - ∫ x, (1 - Real.cos (W1p.value (w₀ : W1p volume unitBall3 2) x)) ∂μ
  linarith

private lemma exists_w1p0_one_sub_cos_pos_unitBall3 :
    ∃ (w₀ : W1p0 volume unitBall3 2) (δ : ℝ),
      δ = (∫ x in (unitBall3 : Set (EuclideanSpace ℝ (Fin 3))),
        (1 - Real.cos (W1p.value (w₀ : W1p volume unitBall3 2) x))) ∧ 0 < δ := by
  let μ := volume.restrict (unitBall3 : Set (EuclideanSpace ℝ (Fin 3)))
  have _ : IsFiniteMeasure μ := isFiniteMeasure_restrict_unitBall3
  let hex :=
    W1p0.exists_value_ne_zero (mu := volume) (Omega := unitBall3) (p := 2) nonempty_unitBall3
  let u₀ : W1p0 volume unitBall3 2 := hex.choose
  let g := W1p.value (u₀ : W1p volume unitBall3 2)
  have hg_pos : 0 < ‖g‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hex.choose_spec)
  let tent : ℕ → ℝ → ℝ := fun k s ↦ max 0 (min |s| (2 * ((k : ℝ) + 1) - |s|))
  let truncSq : ℕ → EuclideanSpace ℝ (Fin 3) → ℝ := fun k x ↦ tent k (g x) ^ 2
  have hg_sq_int : Integrable (fun x ↦ ‖g x‖ ^ 2) μ := (Lp.memLp g).norm.integrable_sq
  have htent_nn (k : ℕ) (s : ℝ) : 0 ≤ tent k s := le_max_left _ _
  have htent_le (k : ℕ) (s : ℝ) : tent k s ≤ |s| := max_le (abs_nonneg s) (min_le_left _ _)
  have htrunc_meas (k : ℕ) : AEStronglyMeasurable (truncSq k) μ :=
    ((continuous_const.max (continuous_abs.min (continuous_const.sub continuous_abs))).pow 2
      |>.comp_aestronglyMeasurable (Lp.aestronglyMeasurable g))
  have htrunc_dom (k : ℕ) : ∀ᵐ x ∂μ, ‖truncSq k x‖ ≤ ‖g x‖ ^ 2 := .of_forall fun x ↦ by
    dsimp only [truncSq]; rw [Real.norm_of_nonneg (sq_nonneg _), Real.norm_eq_abs]
    exact pow_le_pow_left₀ (htent_nn k (g x)) (htent_le k (g x)) 2
  have htrunc_lim : ∀ᵐ x ∂μ, Tendsto (fun k ↦ truncSq k x) atTop (𝓝 (‖g x‖ ^ 2)) :=
    .of_forall fun x ↦ by
      obtain ⟨k₀, hk₀⟩ := exists_nat_gt |g x|
      refine tendsto_atTop_of_eventually_const (i₀ := k₀) fun k hk ↦ ?_
      have hk' : (k₀ : ℝ) ≤ k := Nat.cast_le.mpr hk
      have h1 : |g x| ≤ 2 * ((k : ℝ) + 1) - |g x| := by linarith
      dsimp only [truncSq, tent]
      rw [min_eq_left h1, max_eq_right (abs_nonneg _), Real.norm_eq_abs, sq_abs]
  have hint_lim : Tendsto (fun k ↦ ∫ x, truncSq k x ∂μ) atTop (𝓝 (∫ x, ‖g x‖ ^ 2 ∂μ)) :=
    tendsto_integral_of_dominated_convergence _ htrunc_meas hg_sq_int htrunc_dom htrunc_lim
  rw [Lp.integral_norm_sq_eq_norm_sq] at hint_lim
  obtain ⟨k, hk_pos⟩ := (hint_lim.eventually (Ioi_mem_nhds hg_pos)).exists
  let t : ℝ := (2 * ((k : ℝ) + 1))⁻¹
  have ht_pos : 0 < t := by positivity
  let w₀ : W1p0 volume unitBall3 2 := t • u₀
  refine ⟨w₀, _, rfl, ?_⟩
  have hw₀_ae : (W1p.value (w₀ : W1p volume unitBall3 2) : _ → ℝ) =ᵐ[μ] fun x ↦ t * g x := by
    have hval : W1p.value (w₀ : W1p volume unitBall3 2) = t • g := by
      rw [← W1p0.valueL_apply, map_smul, W1p0.valueL_apply]
    rw [hval]; filter_upwards [Lp.coeFn_smul t g] with x hx; rw [hx, Pi.smul_apply, smul_eq_mul]
  have hint_cos : Integrable (fun x ↦ 1 - Real.cos (t * g x)) μ :=
    (integrable_const (2 : ℝ)).mono'
      (aestronglyMeasurable_const.sub
        (Real.continuous_cos.comp_aestronglyMeasurable ((Lp.aestronglyMeasurable g).const_mul t)))
      (.of_forall fun x ↦ by
        rw [Real.norm_of_nonneg (sub_nonneg.mpr (Real.cos_le_one _))]
        linarith [Real.neg_one_le_cos (t * g x)])
  have hpt (x : EuclideanSpace ℝ (Fin 3)) :
      (2 / Real.pi ^ 2) * t ^ 2 * truncSq k x ≤ 1 - Real.cos (t * g x) := by
    by_cases hle : |g x| ≤ 2 * ((k : ℝ) + 1)
    · have ht_abs : |t * g x| ≤ Real.pi := by
        rw [abs_mul, abs_of_pos ht_pos]
        have h1 : t * |g x| ≤ 1 := by dsimp only [t]; rwa [inv_mul_le_iff₀ (by positivity), mul_one]
        linarith [Real.two_le_pi]
      have hcos := Real.cos_le_one_sub_mul_cos_sq ht_abs
      have hsq_le : truncSq k x ≤ g x ^ 2 :=
        (pow_le_pow_left₀ (htent_nn k (g x)) (htent_le k (g x)) 2).trans_eq (sq_abs (g x))
      have hmul := mul_le_mul_of_nonneg_left hsq_le
        (show 0 ≤ (2 / Real.pi ^ 2) * t ^ 2 by positivity)
      have hid : (2 / Real.pi ^ 2) * (t * g x) ^ 2 = (2 / Real.pi ^ 2) * t ^ 2 * g x ^ 2 := by ring
      linarith
    · push Not at hle
      have hzero : tent k (g x) = 0 := max_eq_left ((min_le_right _ _).trans (by linarith))
      simp only [truncSq, hzero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero]
      exact sub_nonneg.mpr (Real.cos_le_one _)
  have hint_mono := integral_mono_ae
    ((hg_sq_int.mono' (htrunc_meas k) (htrunc_dom k)).const_mul ((2 / Real.pi ^ 2) * t ^ 2))
    hint_cos (.of_forall hpt)
  rw [integral_const_mul] at hint_mono
  have hlhs_pos : 0 < (2 / Real.pi ^ 2) * t ^ 2 * ∫ x, truncSq k x ∂μ :=
    mul_pos (mul_pos (div_pos zero_lt_two (sq_pos_of_pos Real.pi_pos)) (sq_pos_of_pos ht_pos))
      hk_pos
  have heq_int : ∫ x, (1 - Real.cos (W1p.value (w₀ : W1p volume unitBall3 2) x)) ∂μ =
      ∫ x, (1 - Real.cos (t * g x)) ∂μ :=
    integral_congr_ae (hw₀_ae.mono fun _ hx ↦ by dsimp only at hx ⊢; rw [hx])
  exact hlhs_pos.trans_le (hint_mono.trans_eq heq_int.symm)

private lemma not_exists_criticalPoint_nash_of_mul_theta_aux
    (w₀ : W1p0 volume unitBall3 2) (δ : ℝ)
    (hδ_eq : δ = ∫ x in (unitBall3 : Set (EuclideanSpace ℝ (Fin 3))),
      (1 - Real.cos (W1p.value (w₀ : W1p volume unitBall3 2) x)))
    {θ : ℝ} (hθ_pos : 0 < θ) (hθ_le_div : θ ≤ δ / (‖w₀‖ ^ 2 + 1))
    (A : W1p0 volume unitBall3 2 →L[ℝ] StrongDual ℝ (W1p0 volume unitBall3 2))
    (hA : IsStronglyMonotoneWith θ A) (hsym : IsSymmetricOp A)
    (hA_apply : ∀ u v : W1p0 volume unitBall3 2, A u v = θ * ⟪u, v⟫_ℝ)
    (F : ℝ × ℝ → ℝ) (hF_eq : F = fun q : ℝ × ℝ ↦ -Real.cos (q.1 - q.2)) :
    ¬ ∃ p : EnergyH10 hA hsym × EnergyH10 hA hsym,
      fderiv ℝ (ellipticEnergyFunctional hA hsym F) p = 0 ∧
      ellipticPartialEnergy1 hA hsym F p.1 p.2 =
        (⨅ u : EnergyH10 hA hsym, ellipticPartialEnergy1 hA hsym F u p.2) := by
  let μ := volume.restrict (unitBall3 : Set (EuclideanSpace ℝ (Fin 3)))
  have _ : IsFiniteMeasure μ := isFiniteMeasure_restrict_unitBall3
  have hF_c1 : ContDiff ℝ 1 F := by
    subst hF_eq; exact (Real.contDiff_cos.comp (contDiff_fst.sub contDiff_snd)).neg
  have hdf₁ (x y : ℝ) : deriv (fun s ↦ F (s, y)) x = Real.sin (x - y) := by
    subst hF_eq; exact ((((hasDerivAt_id' x).sub_const y).cos.neg).congr_deriv (by ring)).deriv
  have hdf₂ (x y : ℝ) : deriv (fun s ↦ F (x, s)) y = -Real.sin (x - y) := by
    subst hF_eq
    exact ((((hasDerivAt_const y x).sub (hasDerivAt_id' y)).cos.neg).congr_deriv (by simp)).deriv
  rintro ⟨p, hp_crit, hp_min⟩
  rw [ellipticEnergyFunctional_def] at hp_crit
  have hdiff : Differentiable ℝ F := hF_c1.differentiable one_ne_zero
  have hlin := hlin_of_bounded_partial_derivs hF_c1 zero_le_one
    (fun x y ↦ by rw [hdf₁]; exact Real.abs_sin_le_one _)
    (fun x y ↦ by rw [hdf₂, abs_neg]; exact Real.abs_sin_le_one _)
  have hN_diff := (hasFDerivAt_ellipticNemytskiiFunctional isBounded_unitBall3 hA hsym
    hF_c1 hlin p).differentiableAt
  obtain ⟨hp_u, hp_v⟩ := isPartialCriticalPoint_iff_eq_partialGrad.mp
    ((fderiv_energyFunctional_eq_zero_iff_isPartialCriticalPoint hN_diff).mp hp_crit)
  rw [partialGradU_ellipticNemytskiiFunctional_eq isBounded_unitBall3 hA hsym hF_c1 hlin p.1 p.2]
    at hp_u
  rw [partialGradV_ellipticNemytskiiFunctional_eq isBounded_unitBall3 hA hsym hF_c1 hlin p.1 p.2]
    at hp_v
  let uL2 := energyH10ValueCLM hA hsym p.1
  let vL2 := energyH10ValueCLM hA hsym p.2
  have hg₂_eq : nemytskiiGrad₂ μ F uL2 vL2 = -nemytskiiGrad₁ μ F uL2 vL2 := by
    apply Lp.ext
    filter_upwards [coeFn_nemytskiiGrad₂ hF_c1 hlin uL2 vL2,
      coeFn_nemytskiiGrad₁ hF_c1 hlin uL2 vL2,
      Lp.coeFn_neg (nemytskiiGrad₁ μ F uL2 vL2)] with x h2 h1 hneg
    rw [h2, hneg, Pi.neg_apply, h1, potentialGrad₁_real_eq_deriv hdiff,
      potentialGrad₂_real_eq_deriv hdiff, hdf₁, hdf₂]
  have hp2_eq_p1 : p.2 = p.1 := neg_inj.mp (by rw [hp_v, hg₂_eq, map_neg, ← hp_u])
  have hvL2_eq : vL2 = uL2 := congrArg (energyH10ValueCLM hA hsym) hp2_eq_p1
  have hg₁_zero : nemytskiiGrad₁ μ F uL2 vL2 = 0 := by
    rw [hvL2_eq]; apply Lp.ext
    filter_upwards [coeFn_nemytskiiGrad₁ hF_c1 hlin uL2 uL2, Lp.coeFn_zero ℝ 2 μ] with x h1 h0
    rw [h1, h0, Pi.zero_apply, potentialGrad₁_real_eq_deriv hdiff, hdf₁, sub_self, Real.sin_zero]
  have hp1 : p.1 = 0 := by rw [hp_u, hg₁_zero, map_zero]
  have hp2 : p.2 = 0 := hp2_eq_p1.trans hp1
  rw [hp1, hp2] at hp_min
  have hquad_F : ∀ x y : ℝ, |F (x, y)| ≤ 1 * (1 + ‖x‖ ^ 2 + ‖y‖ ^ 2) := fun x y ↦ by
    rw [hF_eq]; dsimp only; rw [abs_neg]
    nlinarith [Real.abs_cos_le_one (x - y), sq_nonneg ‖x‖, sq_nonneg ‖y‖]
  have hE1_bdd : BddBelow (Set.range fun u : EnergyH10 hA hsym ↦
      ellipticPartialEnergy1 hA hsym F u 0) := by
    refine ⟨-μ.real Set.univ, forall_mem_range.mpr fun u ↦ ?_⟩
    rw [ellipticPartialEnergy1_apply, operatorNorm_sq hA u.val]
    have hint_le : (∫ x in (unitBall3 : Set (EuclideanSpace ℝ (Fin 3))),
        F (W1p.value (u.val : W1p volume unitBall3 2) x,
           W1p.value ((0 : EnergyH10 hA hsym).val : W1p volume unitBall3 2) x)) ≤
        μ.real Set.univ := by
      have hm := integral_mono_ae
        (integrable_comp_lp2_of_quad hF_c1.continuous hquad_F
          (W1p.value (u.val : W1p volume unitBall3 2))
          (W1p.value ((0 : EnergyH10 hA hsym).val : W1p volume unitBall3 2)))
        (integrable_const (1 : ℝ)) (.of_forall fun x ↦ by
          rw [hF_eq]; dsimp only; linarith [Real.neg_one_le_cos
            (W1p.value (u.val : W1p volume unitBall3 2) x -
             W1p.value ((0 : EnergyH10 hA hsym).val : W1p volume unitBall3 2) x)])
      rw [integral_const, smul_eq_mul, mul_one] at hm; exact hm
    linarith [hA.apply_self_nonneg u.val]
  have hzero_ae := energyH10_zero_value_ae hA hsym
  let z₀ : EnergyH10 hA hsym := 0
  have hE1_zero : ellipticPartialEnergy1 hA hsym F z₀ z₀ = μ.real Set.univ := by
    rw [ellipticPartialEnergy1_apply]
    have hint_eq : (∫ x in (unitBall3 : Set (EuclideanSpace ℝ (Fin 3))),
        F (W1p.value (z₀.val : W1p volume unitBall3 2) x,
           W1p.value (z₀.val : W1p volume unitBall3 2) x)) =
        ∫ _ : EuclideanSpace ℝ (Fin 3), (-1 : ℝ) ∂μ :=
      integral_congr_ae (hzero_ae.mono fun x hx ↦ by
        dsimp only [z₀] at hx ⊢; rw [hx, Pi.zero_apply]; subst hF_eq; simp)
    rw [hint_eq]; dsimp only [z₀]; rw [EnergyH10.val_zero, operatorNorm_zero, integral_const,
      smul_eq_mul]; ring
  obtain ⟨u_test, hu_val⟩ : ∃ u : EnergyH10 hA hsym, u.val = w₀ :=
    ⟨(energyH10EquivW1p0 hA hsym).symm w₀,
      (energyH10EquivW1p0_apply hA hsym _).symm.trans
        ((energyH10EquivW1p0 hA hsym).apply_symm_apply w₀)⟩
  have hE1_test : ellipticPartialEnergy1 hA hsym F u_test z₀ =
      (1 / 2 : ℝ) * (θ * ‖w₀‖ ^ 2) + (μ.real Set.univ - δ) := by
    rw [ellipticPartialEnergy1_apply]
    have hnorm_u : operatorNorm A u_test.val ^ 2 = θ * ‖w₀‖ ^ 2 :=
      (congrArg (fun u : W1p0 volume unitBall3 2 ↦ operatorNorm A u ^ 2) hu_val).trans
        ((operatorNorm_sq hA w₀).trans
          ((hA_apply w₀ w₀).trans (congrArg (θ * ·) (real_inner_self_eq_norm_sq w₀))))
    have hsplit := integral_cos_split_unitBall3 w₀
    dsimp only at hsplit
    rw [← hδ_eq] at hsplit
    suffices h : (∫ x in (unitBall3 : Set (EuclideanSpace ℝ (Fin 3))),
        F (W1p.value (u_test.val : W1p volume unitBall3 2) x,
           W1p.value (z₀.val : W1p volume unitBall3 2) x)) =
        -(μ.real Set.univ - δ) by linarith [hnorm_u]
    refine (congrArg (fun u : W1p0 volume unitBall3 2 ↦
        ∫ x in (unitBall3 : Set (EuclideanSpace ℝ (Fin 3))),
          F (W1p.value (u : W1p volume unitBall3 2) x,
             W1p.value (z₀.val : W1p volume unitBall3 2) x)) hu_val).trans ?_
    refine (integral_congr_ae
        (g := fun x ↦ -Real.cos (W1p.value (w₀ : W1p volume unitBall3 2) x))
        (hzero_ae.mono fun x hx ↦ ?_)).trans ?_
    · have hx0 : _ = (0 : ℝ) := hx
      exact (congrArg (fun z ↦ F (W1p.value (w₀ : W1p volume unitBall3 2) x, z)) hx0).trans
        (by subst hF_eq; dsimp only; exact congrArg (fun t ↦ -Real.cos t) (sub_zero _))
    · rw [integral_neg, hsplit]
  have hle_inf : ellipticPartialEnergy1 hA hsym F z₀ z₀ ≤
      ellipticPartialEnergy1 hA hsym F u_test z₀ := by
    dsimp only [z₀]; rw [hp_min]; exact ciInf_le hE1_bdd u_test
  have hθ_strict : θ * ‖w₀‖ ^ 2 < δ := by
    have h1 : θ * (‖w₀‖ ^ 2 + 1) ≤ δ := (le_div_iff₀ (by positivity)).mp hθ_le_div
    have h2 : θ * (‖w₀‖ ^ 2 + 1) = θ * ‖w₀‖ ^ 2 + θ := by ring
    linarith only [h1, h2, hθ_pos]
  have h1 : μ.real Set.univ ≤ (1 / 2 : ℝ) * (θ * ‖w₀‖ ^ 2) + (μ.real Set.univ - δ) :=
    hE1_zero.symm.trans_le (hle_inf.trans_eq hE1_test)
  linarith only [h1, hθ_strict, mul_nonneg hθ_pos.le (sq_nonneg ‖w₀‖)]

private def scaledHelmholtzOp (θ : ℝ) :
    W1p0 volume unitBall3 2 →L[ℝ] StrongDual ℝ (W1p0 volume unitBall3 2) :=
  θ • helmholtzOp unitBall3

private lemma scaledHelmholtzOp_apply (θ : ℝ) (u v : W1p0 volume unitBall3 2) :
    scaledHelmholtzOp θ u v = θ * helmholtzOp unitBall3 u v := rfl

private lemma helmholtzOp_self_eq_norm_sq (u : W1p0 volume unitBall3 2) :
    helmholtzOp unitBall3 u u = ‖u‖ ^ 2 :=
  (helmholtzOp_apply (Ω := unitBall3) u u).trans
    ((real_inner_self_eq_norm_sq (u : W1p volume unitBall3 2)).trans
      (congrArg (· ^ 2) (Submodule.norm_coe u)))

private lemma helmholtzOp_symm (u v : W1p0 volume unitBall3 2) :
    helmholtzOp unitBall3 u v = helmholtzOp unitBall3 v u :=
  (isSymmetricOp_iff.mp (isSymmetricOp_helmholtz (Ω := unitBall3))) u v

private lemma scaledHelmholtzOp_isStronglyMonotone {θ : ℝ} (hθ : 0 < θ) :
    IsStronglyMonotoneWith θ (scaledHelmholtzOp θ) :=
  isStronglyMonotoneWith_iff.mpr ⟨hθ, fun u : W1p0 volume unitBall3 2 ↦
    ((congrArg (θ * ·) (helmholtzOp_self_eq_norm_sq u).symm).trans
      (scaledHelmholtzOp_apply θ u u).symm).le⟩

private lemma scaledHelmholtzOp_isSymmetric (θ : ℝ) :
    IsSymmetricOp (scaledHelmholtzOp θ) :=
  isSymmetricOp_iff.mpr fun u v ↦
    (scaledHelmholtzOp_apply θ u v).trans
      ((congrArg (θ * ·) (helmholtzOp_symm u v)).trans (scaledHelmholtzOp_apply θ v u).symm)

private lemma not_exists_criticalPoint_nash_of_mul_theta_of_witness
    (w₀ : W1p0 volume unitBall3 2) (δ : ℝ)
    (hδ_eq : δ = ∫ x in (unitBall3 : Set (EuclideanSpace ℝ (Fin 3))),
      (1 - Real.cos (W1p.value (w₀ : W1p volume unitBall3 2) x)))
    (θ : ℝ) (hθ_pos : 0 < θ) (hθ_le_quarter : θ ≤ 1 / 4)
    (hθ_le_div : θ ≤ δ / (‖w₀‖ ^ 2 + 1)) :
    ∃ (θ' : ℝ) (A : W1p0 volume unitBall3 2 →L[ℝ] StrongDual ℝ (W1p0 volume unitBall3 2))
      (hA : IsStronglyMonotoneWith θ' A) (hsym : IsSymmetricOp A)
      (F : ℝ × ℝ → ℝ) (τ₁ τ₂ C : ℝ) (M_bar : Matrix (Fin 2) (Fin 2) ℝ),
      (∀ w : W1p0 volume unitBall3 2,
        θ' * ‖W1p.gradient (w : W1p volume unitBall3 2)‖ ^ 2 ≤ A w w) ∧
      ContDiff ℝ 1 F ∧
      0 ≤ τ₁ ∧ τ₁ ≤ 1 / (4 * θ') ∧ 0 ≤ τ₂ ∧ τ₂ ≤ 1 / (4 * θ') ∧ 0 < C ∧
      (∀ x y : ℝ, -τ₁ * y ^ 2 - C ≤ F (x, y) ∧ F (x, y) ≤ τ₂ * x ^ 2 + C) ∧
      (∀ x y : ℝ, -τ₁ * x ^ 2 - C ≤ F (x, y) ∧ F (x, y) ≤ τ₂ * y ^ 2 + C) ∧
      M_bar.IsEntrywiseNonneg ∧
      (∀ x y x' y' : ℝ,
        (deriv (fun s ↦ F (s, y)) x - deriv (fun s ↦ F (s, y')) x') * (x - x') ≤
            M_bar 0 0 * (x - x') ^ 2 + M_bar 0 1 * |x - x'| * |y - y'| ∧
          (deriv (fun s ↦ F (x, s)) y - deriv (fun s ↦ F (x', s)) y') * (y - y') ≥
            -(M_bar 1 1 * (y - y') ^ 2 + M_bar 1 0 * |x - x'| * |y - y'|)) ∧
      IsConvergentToZero (θ' • M_bar) ∧
      ¬ ∃ p : EnergyH10 hA hsym × EnergyH10 hA hsym,
        fderiv ℝ (ellipticEnergyFunctional hA hsym F) p = 0 ∧
        ellipticPartialEnergy1 hA hsym F p.1 p.2 =
          (⨅ u : EnergyH10 hA hsym, ellipticPartialEnergy1 hA hsym F u p.2) := by
  have hA := scaledHelmholtzOp_isStronglyMonotone hθ_pos
  have hsym := scaledHelmholtzOp_isSymmetric θ
  let F : ℝ × ℝ → ℝ := fun p ↦ -Real.cos (p.1 - p.2)
  have hF_c1 : ContDiff ℝ 1 F := (Real.contDiff_cos.comp (contDiff_fst.sub contDiff_snd)).neg
  have hdf₁ (x y : ℝ) : deriv (fun s ↦ F (s, y)) x = Real.sin (x - y) :=
    ((((hasDerivAt_id' x).sub_const y).cos.neg).congr_deriv (by ring)).deriv
  have hdf₂ (x y : ℝ) : deriv (fun s ↦ F (x, s)) y = -Real.sin (x - y) :=
    ((((hasDerivAt_const y x).sub (hasDerivAt_id' y)).cos.neg).congr_deriv (by simp)).deriv
  let M_bar : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, 1], ![1, 1]]
  have hM_nn : M_bar.IsEntrywiseNonneg := fun i j ↦ by fin_cases i <;> fin_cases j <;> simp [M_bar]
  have hH2 := h2_of_joint_lipschitz (F := F) (c := 1)
    (fun x y x' y' ↦ by
      rw [hdf₁, hdf₁, one_mul]
      exact (abs_sin_sub_sin_le_abs _ _).trans
        (by rw [show (x - y) - (x' - y') = (x - x') - (y - y') by ring]; exact abs_sub _ _))
    (fun x y x' y' ↦ by
      rw [hdf₂, hdf₂, one_mul,
        show -Real.sin (x - y) - -Real.sin (x' - y') =
          -(Real.sin (x - y) - Real.sin (x' - y')) by ring, abs_neg]
      exact (abs_sin_sub_sin_le_abs _ _).trans
        (by rw [show (x - y) - (x' - y') = (x - x') - (y - y') by ring]; exact abs_sub _ _))
  have hconv : IsConvergentToZero (θ • M_bar) := by
    have hθM_nn : (θ • M_bar).IsEntrywiseNonneg := fun i j ↦ mul_nonneg hθ_pos.le (hM_nn i j)
    rw [isConvergentToZero_fin_two_iff hθM_nn]
    simp only [M_bar, Matrix.smul_apply, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, smul_eq_mul, mul_one]
    exact ⟨by linarith, by linarith, by nlinarith⟩
  have hH1_bound (x y : ℝ) : -(0 : ℝ) * y ^ 2 - 1 ≤ F (x, y) ∧ F (x, y) ≤ 0 * x ^ 2 + 1 := by
    simp only [F, neg_zero, zero_mul, zero_sub, zero_add]
    exact ⟨by linarith [Real.cos_le_one (x - y)], by linarith [Real.neg_one_le_cos (x - y)]⟩
  refine ⟨θ, scaledHelmholtzOp θ, hA, hsym, F, 0, 0, 1, M_bar, ?_, hF_c1, le_rfl, by positivity,
    le_rfl, by positivity, zero_lt_one, hH1_bound, fun x y ↦ ?_, hM_nn, hH2, hconv,
    not_exists_criticalPoint_nash_of_mul_theta_aux w₀ δ hδ_eq hθ_pos hθ_le_div
      (scaledHelmholtzOp θ) hA hsym
      (fun u v ↦ by rw [scaledHelmholtzOp_apply, helmholtzOp_apply]) F rfl⟩
  · intro w
    have hg : ‖W1p.gradient (w : W1p volume unitBall3 2)‖ ^ 2 ≤ ‖w‖ ^ 2 := by
      rw [← Submodule.norm_coe w]
      exact pow_le_pow_left₀ (norm_nonneg _) (W1p.norm_gradient_le (w : W1p volume unitBall3 2)) 2
    rw [scaledHelmholtzOp_apply, helmholtzOp_self_eq_norm_sq]
    exact mul_le_mul_of_nonneg_left hg hθ_pos.le
  · have h := hH1_bound x y; simp only [neg_zero, zero_mul, zero_sub, zero_add] at h ⊢; exact h

/-- **Counterexample on `B(0, 1) ⊆ ℝ³` (`n = 3`) refuting the uninverted `θ • M_bar` condition in
`(H3)`.** There exist `θ > 0`, a symmetric `θ`-strongly monotone operator `A` on `H¹₀(B(0, 1))`
(also satisfying `θ ‖∇w‖_{L²}² ≤ ⟨A w, w⟩`), a `C¹` potential `F(x, y) = -cos(x - y)`, constants
`τ₁ = τ₂ = 0 ≤ 1 / (4 θ)` and `C = 1 > 0`, and entrywise nonnegative `M_bar` satisfying `(H1)` (in
both variable orderings), repaired `(H2)` (with `y - y'`), and `IsConvergentToZero (θ • M_bar)`,
for which no critical point of `E` attains the partial infimum `⨅ u, E₁(u, v*)`. -/
theorem not_exists_criticalPoint_nash_of_mul_theta_ball3 :
    ∃ (θ : ℝ) (A : W1p0 volume unitBall3 2 →L[ℝ] StrongDual ℝ (W1p0 volume unitBall3 2))
      (hA : IsStronglyMonotoneWith θ A) (hsym : IsSymmetricOp A)
      (F : ℝ × ℝ → ℝ) (τ₁ τ₂ C : ℝ) (M_bar : Matrix (Fin 2) (Fin 2) ℝ),
      (∀ w : W1p0 volume unitBall3 2,
        θ * ‖W1p.gradient (w : W1p volume unitBall3 2)‖ ^ 2 ≤ A w w) ∧
      ContDiff ℝ 1 F ∧
      0 ≤ τ₁ ∧ τ₁ ≤ 1 / (4 * θ) ∧ 0 ≤ τ₂ ∧ τ₂ ≤ 1 / (4 * θ) ∧ 0 < C ∧
      (∀ x y : ℝ, -τ₁ * y ^ 2 - C ≤ F (x, y) ∧ F (x, y) ≤ τ₂ * x ^ 2 + C) ∧
      (∀ x y : ℝ, -τ₁ * x ^ 2 - C ≤ F (x, y) ∧ F (x, y) ≤ τ₂ * y ^ 2 + C) ∧
      M_bar.IsEntrywiseNonneg ∧
      (∀ x y x' y' : ℝ,
        (deriv (fun s ↦ F (s, y)) x - deriv (fun s ↦ F (s, y')) x') * (x - x') ≤
            M_bar 0 0 * (x - x') ^ 2 + M_bar 0 1 * |x - x'| * |y - y'| ∧
          (deriv (fun s ↦ F (x, s)) y - deriv (fun s ↦ F (x', s)) y') * (y - y') ≥
            -(M_bar 1 1 * (y - y') ^ 2 + M_bar 1 0 * |x - x'| * |y - y'|)) ∧
      IsConvergentToZero (θ • M_bar) ∧
      ¬ ∃ p : EnergyH10 hA hsym × EnergyH10 hA hsym,
        fderiv ℝ (ellipticEnergyFunctional hA hsym F) p = 0 ∧
        ellipticPartialEnergy1 hA hsym F p.1 p.2 =
          (⨅ u : EnergyH10 hA hsym, ellipticPartialEnergy1 hA hsym F u p.2) :=
  exists_w1p0_one_sub_cos_pos_unitBall3.elim fun w₀ h ↦
    h.elim fun δ ⟨hδ_eq, hδ_pos⟩ ↦
      not_exists_criticalPoint_nash_of_mul_theta_of_witness w₀ δ hδ_eq
        (min (1 / 4) (δ / (‖w₀‖ ^ 2 + 1)))
        (lt_min (by norm_num) (div_pos hδ_pos (by positivity)))
        (min_le_left _ _) (min_le_right _ _)

private lemma h2_fst_pairing_bddAbove {C : ℝ} {F : ℝ × ℝ → ℝ}
    (hF_c1 : ContDiff ℝ 1 F) (hF_abs : ∀ x y : ℝ, |F (x, y)| ≤ C) (hC_pos : 0 < C)
    (u : unitBall3HelmholtzEnergyH10) :
    BddAbove (Set.range fun v : unitBall3HelmholtzEnergyH10 ↦
      ellipticPartialEnergy2 isStronglyMonotoneWith_helmholtz isSymmetricOp_helmholtz F u v) := by
  let μ := volume.restrict (unitBall3 : Set (EuclideanSpace ℝ (Fin 3)))
  have _ : IsFiniteMeasure μ := isFiniteMeasure_restrict_unitBall3
  have hquad_F : ∀ x y : ℝ, |F (x, y)| ≤ C * (1 + ‖x‖ ^ 2 + ‖y‖ ^ 2) := fun x y ↦
    (hF_abs x y).trans
      (le_mul_of_one_le_right hC_pos.le (by linarith [sq_nonneg ‖x‖, sq_nonneg ‖y‖]))
  refine ⟨C * μ.real Set.univ, forall_mem_range.mpr fun v ↦ ?_⟩
  rw [ellipticPartialEnergy2_apply, operatorNorm_sq isStronglyMonotoneWith_helmholtz v.val]
  have hint_ge : -C * μ.real Set.univ ≤
      ∫ x in (unitBall3 : Set (EuclideanSpace ℝ (Fin 3))),
        F (W1p.value (u.val : W1p volume unitBall3 2) x,
           W1p.value (v.val : W1p volume unitBall3 2) x) := by
    have hm := integral_mono_ae (integrable_const (-C))
      (integrable_comp_lp2_of_quad hF_c1.continuous hquad_F
        (W1p.value (u.val : W1p volume unitBall3 2))
        (W1p.value (v.val : W1p volume unitBall3 2)))
      (.of_forall fun x ↦ (abs_le.mp (hF_abs _ _)).1)
    rw [integral_const, smul_eq_mul, mul_comm] at hm; exact hm
  linarith [isStronglyMonotoneWith_helmholtz.apply_self_nonneg v.val]

private lemma h2_fst_pairing_crit_fst_ne_zero
    (w₀ : W1p0 volume unitBall3 2) (δ : ℝ)
    (hδ_eq : δ = ∫ x in (unitBall3 : Set (EuclideanSpace ℝ (Fin 3))),
      (1 - Real.cos (W1p.value (w₀ : W1p volume unitBall3 2) x)))
    (hδ_pos : 0 < δ) (v₀ : unitBall3HelmholtzEnergyH10) (hv_val : v₀.val = w₀)
    {K ε : ℝ} (hK_def : K = ‖v₀‖ ^ 2 / δ + 1)
    (hε_pos : 0 < ε)
    {F : ℝ × ℝ → ℝ}
    (hF_eq : F = fun p : ℝ × ℝ ↦ Real.arctan (ε * p.1) * Real.arctan p.2 + K * Real.cos p.2)
    (hF_c1 : ContDiff ℝ 1 F)
    (hlin : ∃ M ≥ 0, ∀ x y : ℝ,
      ‖potentialGrad₁ F x y‖ ≤ M * (1 + ‖x‖ + ‖y‖) ∧ ‖potentialGrad₂ F x y‖ ≤ M * (1 + ‖x‖ + ‖y‖))
    (hE2_bdd : ∀ u : unitBall3HelmholtzEnergyH10,
      BddAbove (Set.range fun v : unitBall3HelmholtzEnergyH10 ↦
        ellipticPartialEnergy2 isStronglyMonotoneWith_helmholtz isSymmetricOp_helmholtz F u v))
    {p : unitBall3HelmholtzEnergyH10 × unitBall3HelmholtzEnergyH10}
    (hp_crit : fderiv ℝ (ellipticEnergyFunctional isStronglyMonotoneWith_helmholtz
      isSymmetricOp_helmholtz F) p = 0)
    (hp_max : ellipticPartialEnergy2 isStronglyMonotoneWith_helmholtz
        isSymmetricOp_helmholtz F p.1 p.2 =
      (⨆ v : unitBall3HelmholtzEnergyH10,
        ellipticPartialEnergy2 isStronglyMonotoneWith_helmholtz
          isSymmetricOp_helmholtz F p.1 v)) :
    p.1 ≠ 0 := by
  intro hu0
  let μ := volume.restrict (unitBall3 : Set (EuclideanSpace ℝ (Fin 3)))
  have _ : IsFiniteMeasure μ := isFiniteMeasure_restrict_unitBall3
  have hdiff : Differentiable ℝ F := hF_c1.differentiable one_ne_zero
  have hdf₁ (x y : ℝ) : deriv (fun s ↦ F (s, y)) x = (ε / (1 + (ε * x) ^ 2)) * Real.arctan y := by
    subst hF_eq
    exact ((((((hasDerivAt_id' x).const_mul ε).arctan).mul_const (Real.arctan y)).add
      (hasDerivAt_const x (K * Real.cos y))).congr_deriv (by ring)).deriv
  let N := ellipticNemytskiiFunctional (isStronglyMonotoneWith_helmholtz (Ω := unitBall3))
    (isSymmetricOp_helmholtz (Ω := unitBall3)) F
  have hN_diff := (hasFDerivAt_ellipticNemytskiiFunctional isBounded_unitBall3
    isStronglyMonotoneWith_helmholtz isSymmetricOp_helmholtz hF_c1 hlin p).differentiableAt
  rw [ellipticEnergyFunctional_def] at hp_crit
  obtain ⟨hu_grad, hv_grad⟩ := isPartialCriticalPoint_iff_eq_partialGrad.mp
    ((fderiv_energyFunctional_eq_zero_iff_isPartialCriticalPoint hN_diff).mp hp_crit)
  let uL2 := energyH10ValueCLM isStronglyMonotoneWith_helmholtz isSymmetricOp_helmholtz p.1
  let vL2 := energyH10ValueCLM isStronglyMonotoneWith_helmholtz isSymmetricOp_helmholtz p.2
  have huL2_zero : uL2 = 0 := by dsimp only [uL2]; rw [hu0, map_zero]
  have hpair_u : ⟪partialGradU N p.1 p.2, p.2⟫_ℝ = 0 := by rw [← hu_grad, hu0, inner_zero_left]
  rw [partialGradU_ellipticNemytskiiFunctional_eq isBounded_unitBall3
    isStronglyMonotoneWith_helmholtz isSymmetricOp_helmholtz hF_c1 hlin p.1 p.2,
    inner_energyH10L2Lift_left, inner_nemytskiiGrad₁ hF_c1 hlin uL2 vL2 vL2] at hpair_u
  have hint_atan_v : Integrable (fun x ↦ Real.arctan (vL2 x) * vL2 x) μ := by
    have hm := (Real.continuous_arctan.comp_aestronglyMeasurable
      (Lp.aestronglyMeasurable vL2)).mul (Lp.aestronglyMeasurable vL2)
    refine (Lp.memLp vL2).norm.integrable_sq.mono' hm (.of_forall fun x ↦ ?_)
    rw [Real.norm_of_nonneg (arctan_mul_self_nonneg_and_eq_zero (vL2 x)).1, Real.norm_eq_abs]
    exact (le_abs_self _).trans ((abs_mul _ _).trans_le
      ((mul_le_mul_of_nonneg_right Real.abs_arctan_le_abs (abs_nonneg _)).trans_eq
        (sq |vL2 x|).symm))
  have hint_eq : (∫ x, ⟪potentialGrad₁ F (uL2 x) (vL2 x), vL2 x⟫_ℝ ∂μ) =
      ε * ∫ x, Real.arctan (vL2 x) * vL2 x ∂μ := by
    rw [← integral_const_mul]
    refine integral_congr_ae ((huL2_zero ▸ Lp.coeFn_zero ℝ 2 μ).mono fun x hu_x ↦ ?_)
    dsimp only at hu_x ⊢
    rw [hu_x, Pi.zero_apply, potentialGrad₁_real_eq_deriv hdiff, hdf₁, mul_zero,
      real_inner_eq_re_inner, RCLike.inner_apply, conj_trivial, RCLike.re_to_real]; ring
  rw [hint_eq] at hpair_u
  have hv_ae_zero : ∀ᵐ x ∂μ, Real.arctan (vL2 x) * vL2 x = 0 :=
    (integral_eq_zero_iff_of_nonneg
      (fun x ↦ (arctan_mul_self_nonneg_and_eq_zero (vL2 x)).1) hint_atan_v).mp
      ((mul_eq_zero.mp hpair_u).resolve_left hε_pos.ne')
  have hvL2_zero : vL2 = 0 := by
    apply Lp.ext
    filter_upwards [hv_ae_zero, Lp.coeFn_zero ℝ 2 μ] with x hx h0
    rw [h0, Pi.zero_apply]; exact (arctan_mul_self_nonneg_and_eq_zero (vL2 x)).2.mp hx
  have hv0 : p.2 = 0 := by
    have hpair_v : -‖p.2‖ ^ 2 = ⟪partialGradV N p.1 p.2, p.2⟫_ℝ := by
      rw [← hv_grad, inner_neg_left, real_inner_self_eq_norm_sq]
    rw [partialGradV_ellipticNemytskiiFunctional_eq isBounded_unitBall3
      isStronglyMonotoneWith_helmholtz isSymmetricOp_helmholtz hF_c1 hlin
      p.1 p.2, inner_energyH10L2Lift_left] at hpair_v
    change -‖p.2‖ ^ 2 = ⟪nemytskiiGrad₂ μ F uL2 vL2, vL2⟫_ℝ at hpair_v
    rw [hvL2_zero, inner_zero_right] at hpair_v
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp (by linarith))
  rw [hu0, hv0] at hp_max
  have hzero_ae := energyH10_zero_value_ae
    (isStronglyMonotoneWith_helmholtz (Ω := unitBall3)) (isSymmetricOp_helmholtz (Ω := unitBall3))
  have hE2_zero : ellipticPartialEnergy2 isStronglyMonotoneWith_helmholtz
      isSymmetricOp_helmholtz F (0 : unitBall3HelmholtzEnergyH10)
        (0 : unitBall3HelmholtzEnergyH10) = -K * μ.real Set.univ := by
    rw [ellipticPartialEnergy2_apply]
    have hint_z : (∫ x in (unitBall3 : Set (EuclideanSpace ℝ (Fin 3))),
        F (W1p.value ((0 : unitBall3HelmholtzEnergyH10).val : W1p volume unitBall3 2) x,
           W1p.value ((0 : unitBall3HelmholtzEnergyH10).val : W1p volume unitBall3 2) x)) =
        ∫ _ : EuclideanSpace ℝ (Fin 3), K ∂μ :=
      integral_congr_ae (hzero_ae.mono fun x hx ↦ by
        dsimp only at hx ⊢; rw [hx, Pi.zero_apply]; subst hF_eq; simp)
    rw [hint_z, EnergyH10.val_zero, operatorNorm_zero, integral_const, smul_eq_mul]; ring
  have hE2_test : ellipticPartialEnergy2 isStronglyMonotoneWith_helmholtz
      isSymmetricOp_helmholtz F 0 v₀ =
      -(1 / 2 : ℝ) * ‖v₀‖ ^ 2 - K * (μ.real Set.univ - δ) := by
    have hnorm_v₀ : operatorNorm (helmholtzOp unitBall3) v₀.val = ‖v₀‖ :=
      (energyH10_norm isStronglyMonotoneWith_helmholtz isSymmetricOp_helmholtz v₀).symm
    have hint_F_eq : (∫ x in (unitBall3 : Set (EuclideanSpace ℝ (Fin 3))),
        F (W1p.value ((0 : unitBall3HelmholtzEnergyH10).val : W1p volume unitBall3 2) x,
           W1p.value (v₀.val : W1p volume unitBall3 2) x)) =
        ∫ x in (unitBall3 : Set (EuclideanSpace ℝ (Fin 3))),
          K * Real.cos (W1p.value (w₀ : W1p volume unitBall3 2) x) := by
      refine integral_congr_ae ?_
      filter_upwards [hzero_ae] with x hx
      have hvx : W1p.value (v₀.val : W1p volume unitBall3 2) x =
          W1p.value (w₀ : W1p volume unitBall3 2) x :=
        congrFun (congrArg (fun u : W1p0 volume unitBall3 2 ↦
          (W1p.value (u : W1p volume unitBall3 2) : EuclideanSpace ℝ (Fin 3) → ℝ)) hv_val) x
      have hx0 : _ = (0 : ℝ) := hx
      refine (congrArg (fun z ↦ F (z, W1p.value (v₀.val : W1p volume unitBall3 2) x)) hx0).trans ?_
      refine (congrArg (fun w ↦ F (0, w)) hvx).trans ?_
      subst hF_eq; dsimp only; rw [mul_zero, Real.arctan_zero, zero_mul, zero_add]
    have hsplit := integral_cos_split_unitBall3 w₀
    dsimp only at hsplit
    rw [ellipticPartialEnergy2_apply, hnorm_v₀, hint_F_eq, integral_const_mul, hsplit, ← hδ_eq]
  have hge_sup : ellipticPartialEnergy2 isStronglyMonotoneWith_helmholtz
      isSymmetricOp_helmholtz F (0 : unitBall3HelmholtzEnergyH10) v₀ ≤
      ellipticPartialEnergy2 isStronglyMonotoneWith_helmholtz
        isSymmetricOp_helmholtz F (0 : unitBall3HelmholtzEnergyH10)
          (0 : unitBall3HelmholtzEnergyH10) := by
    rw [hp_max]; exact le_ciSup (hE2_bdd 0) v₀
  have hKδ : K * δ = ‖v₀‖ ^ 2 + δ := by rw [hK_def]; field_simp [hδ_pos.ne']
  linarith [hE2_zero, hE2_test, hge_sup, hKδ, sq_nonneg ‖v₀‖, hδ_pos]

private lemma h2_fst_pairing_printed_h2 {K ε : ℝ} (hK_ge_one : 1 ≤ K) (hε_pos : 0 < ε)
    {F : ℝ × ℝ → ℝ}
    (hF_eq : F = fun p : ℝ × ℝ ↦ Real.arctan (ε * p.1) * Real.arctan p.2 + K * Real.cos p.2)
    {M_bar : Matrix (Fin 2) (Fin 2) ℝ}
    (hM_eq : M_bar = Matrix.of ![![2 * ε ^ 2, ε], ![K + 2, 0]])
    (x y x' y' : ℝ) :
    (deriv (fun s ↦ F (s, y)) x - deriv (fun s ↦ F (s, y')) x') * (x - x') ≤
        M_bar 0 0 * (x - x') ^ 2 + M_bar 0 1 * |x - x'| * |y - y'| ∧
      (deriv (fun s ↦ F (x, s)) y - deriv (fun s ↦ F (x', s)) y') * (x - x') ≥
        -(M_bar 1 1 * (y - y') ^ 2 + M_bar 1 0 * |x - x'| * |y - y'|) := by
  subst hF_eq hM_eq
  have hdf₁ (a b : ℝ) :
      deriv (fun s ↦ Real.arctan (ε * s) * Real.arctan b + K * Real.cos b) a =
        (ε / (1 + (ε * a) ^ 2)) * Real.arctan b :=
    ((((((hasDerivAt_id' a).const_mul ε).arctan).mul_const (Real.arctan b)).add
      (hasDerivAt_const a (K * Real.cos b))).congr_deriv (by ring)).deriv
  have hdf₂ (a b : ℝ) :
      deriv (fun s ↦ Real.arctan (ε * a) * Real.arctan s + K * Real.cos s) b =
        Real.arctan (ε * a) * (1 / (1 + b ^ 2)) - K * Real.sin b :=
    ((((Real.hasDerivAt_arctan b).const_mul (Real.arctan (ε * a))).add
      ((Real.hasDerivAt_cos b).const_mul K)).congr_deriv (by ring)).deriv
  rw [hdf₁, hdf₁, hdf₂, hdf₂]
  constructor
  · have hsplit : (ε / (1 + (ε * x) ^ 2)) * Real.arctan y -
        (ε / (1 + (ε * x') ^ 2)) * Real.arctan y' =
        ε * (1 / (1 + (ε * x) ^ 2) - 1 / (1 + (ε * x') ^ 2)) * Real.arctan y +
          (ε / (1 + (ε * x') ^ 2)) * (Real.arctan y - Real.arctan y') := by ring
    have hb1 : |ε * (1 / (1 + (ε * x) ^ 2) - 1 / (1 + (ε * x') ^ 2)) * Real.arctan y| ≤
        2 * ε ^ 2 * |x - x'| := by
      rw [abs_mul, abs_mul, abs_of_pos hε_pos]
      have hinv : |1 / (1 + (ε * x) ^ 2) - 1 / (1 + (ε * x') ^ 2)| ≤ ε * |x - x'| :=
        (abs_inv_one_add_sq_sub_le (ε * x) (ε * x')).trans_eq
          (by rw [← mul_sub, abs_mul, abs_of_pos hε_pos])
      exact (mul_le_mul (mul_le_mul_of_nonneg_left hinv hε_pos.le) (abs_arctan_le_two y)
        (abs_nonneg _) (by positivity)).trans_eq (by ring)
    have hb2 : |(ε / (1 + (ε * x') ^ 2)) * (Real.arctan y - Real.arctan y')| ≤ ε * |y - y'| := by
      rw [abs_mul, abs_of_pos (by positivity)]
      exact mul_le_mul (div_le_self hε_pos.le (by linarith [sq_nonneg (ε * x')]))
        (abs_arctan_sub_le y y') (abs_nonneg _) hε_pos.le
    have htot : |(ε / (1 + (ε * x) ^ 2)) * Real.arctan y -
        (ε / (1 + (ε * x') ^ 2)) * Real.arctan y'| ≤
        2 * ε ^ 2 * |x - x'| + ε * |y - y'| := by
      rw [hsplit]; exact (abs_add_le _ _).trans (add_le_add hb1 hb2)
    calc ((ε / (1 + (ε * x) ^ 2)) * Real.arctan y -
            (ε / (1 + (ε * x') ^ 2)) * Real.arctan y') * (x - x')
        ≤ (2 * ε ^ 2 * |x - x'| + ε * |y - y'|) * |x - x'| := by
          refine (le_abs_self _).trans ?_
          rw [abs_mul]; exact mul_le_mul_of_nonneg_right htot (abs_nonneg _)
      _ = _ := by
          simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
            ← sq_abs (x - x')]; ring
  · have hmono_x : 0 ≤ (Real.arctan (ε * x) - Real.arctan (ε * x')) * (x - x') *
        (1 / (1 + y ^ 2)) := by
      refine mul_nonneg ?_ (by positivity)
      rcases le_total x x' with hle | hle
      · exact mul_nonneg_of_nonpos_of_nonpos
          (sub_nonpos.mpr (monotone_arctan (mul_le_mul_of_nonneg_left hle hε_pos.le)))
          (sub_nonpos.mpr hle)
      · exact mul_nonneg
          (sub_nonneg.mpr (monotone_arctan (mul_le_mul_of_nonneg_left hle hε_pos.le)))
          (sub_nonneg.mpr hle)
    have h1 : |Real.arctan (ε * x') * (1 / (1 + y ^ 2) - 1 / (1 + y' ^ 2))| ≤ 2 * |y - y'| := by
      rw [abs_mul]; exact mul_le_mul (abs_arctan_le_two _) (abs_inv_one_add_sq_sub_le y y')
        (abs_nonneg _) zero_le_two
    have h2 : |K * (Real.sin y - Real.sin y')| ≤ K * |y - y'| := by
      rw [abs_mul, abs_of_pos (by linarith)]
      exact mul_le_mul_of_nonneg_left (abs_sin_sub_sin_le_abs y y') (by linarith)
    have hlip_y : |Real.arctan (ε * x') * (1 / (1 + y ^ 2) - 1 / (1 + y' ^ 2)) -
        K * (Real.sin y - Real.sin y')| ≤ (K + 2) * |y - y'| := by
      linarith [(abs_sub (Real.arctan (ε * x') * (1 / (1 + y ^ 2) - 1 / (1 + y' ^ 2)))
        (K * (Real.sin y - Real.sin y'))).trans (add_le_add h1 h2)]
    have hpair_y : -((K + 2) * |x - x'| * |y - y'|) ≤
        (Real.arctan (ε * x') * (1 / (1 + y ^ 2) - 1 / (1 + y' ^ 2)) -
          K * (Real.sin y - Real.sin y')) * (x - x') := by
      have habs : |(Real.arctan (ε * x') * (1 / (1 + y ^ 2) - 1 / (1 + y' ^ 2)) -
          K * (Real.sin y - Real.sin y')) * (x - x')| ≤ (K + 2) * |x - x'| * |y - y'| := by
        rw [abs_mul]; exact (mul_le_mul_of_nonneg_right hlip_y (abs_nonneg _)).trans_eq (by ring)
      exact (neg_le_neg habs).trans (neg_abs_le _)
    have hsplit2 : (Real.arctan (ε * x) * (1 / (1 + y ^ 2)) - K * Real.sin y -
        (Real.arctan (ε * x') * (1 / (1 + y' ^ 2)) - K * Real.sin y')) * (x - x') =
        (Real.arctan (ε * x) - Real.arctan (ε * x')) * (x - x') * (1 / (1 + y ^ 2)) +
          (Real.arctan (ε * x') * (1 / (1 + y ^ 2) - 1 / (1 + y' ^ 2)) -
            K * (Real.sin y - Real.sin y')) * (x - x') := by ring
    simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, zero_mul, zero_add]
    linarith

private lemma h2_fst_pairing_contradiction_of_fst_ne_zero {K ε : ℝ}
    (hε_pos : 0 < ε) (hε_le : ε ≤ 1 / 12)
    {F : ℝ × ℝ → ℝ}
    (hF_eq : F = fun p : ℝ × ℝ ↦ Real.arctan (ε * p.1) * Real.arctan p.2 + K * Real.cos p.2)
    (hF_c1 : ContDiff ℝ 1 F)
    (hlin : ∃ M ≥ 0, ∀ x y : ℝ,
      ‖potentialGrad₁ F x y‖ ≤ M * (1 + ‖x‖ + ‖y‖) ∧ ‖potentialGrad₂ F x y‖ ≤ M * (1 + ‖x‖ + ‖y‖))
    (hE2_bdd : ∀ u : unitBall3HelmholtzEnergyH10,
      BddAbove (Set.range fun v : unitBall3HelmholtzEnergyH10 ↦
        ellipticPartialEnergy2 isStronglyMonotoneWith_helmholtz isSymmetricOp_helmholtz F u v))
    {p : unitBall3HelmholtzEnergyH10 × unitBall3HelmholtzEnergyH10}
    (hp_crit : fderiv ℝ (ellipticEnergyFunctional isStronglyMonotoneWith_helmholtz
      isSymmetricOp_helmholtz F) p = 0)
    (hp_max : ellipticPartialEnergy2 isStronglyMonotoneWith_helmholtz
        isSymmetricOp_helmholtz F p.1 p.2 =
      (⨆ v : unitBall3HelmholtzEnergyH10,
        ellipticPartialEnergy2 isStronglyMonotoneWith_helmholtz
          isSymmetricOp_helmholtz F p.1 v))
    (hu0 : p.1 ≠ 0) : False := by
  let μ := volume.restrict (unitBall3 : Set (EuclideanSpace ℝ (Fin 3)))
  have _ : IsFiniteMeasure μ := isFiniteMeasure_restrict_unitBall3
  have hdiff : Differentiable ℝ F := hF_c1.differentiable one_ne_zero
  have hdf₁ (x y : ℝ) : deriv (fun s ↦ F (s, y)) x = (ε / (1 + (ε * x) ^ 2)) * Real.arctan y := by
    subst hF_eq
    exact ((((((hasDerivAt_id' x).const_mul ε).arctan).mul_const (Real.arctan y)).add
      (hasDerivAt_const x (K * Real.cos y))).congr_deriv (by ring)).deriv
  let N := ellipticNemytskiiFunctional (isStronglyMonotoneWith_helmholtz (Ω := unitBall3))
    (isSymmetricOp_helmholtz (Ω := unitBall3)) F
  have hN_diff := (hasFDerivAt_ellipticNemytskiiFunctional isBounded_unitBall3
    isStronglyMonotoneWith_helmholtz isSymmetricOp_helmholtz hF_c1 hlin p).differentiableAt
  rw [ellipticEnergyFunctional_def] at hp_crit
  obtain ⟨hu_grad, _⟩ := isPartialCriticalPoint_iff_eq_partialGrad.mp
    ((fderiv_energyFunctional_eq_zero_iff_isPartialCriticalPoint hN_diff).mp hp_crit)
  let uL2 := energyH10ValueCLM isStronglyMonotoneWith_helmholtz isSymmetricOp_helmholtz p.1
  let vL2 := energyH10ValueCLM isStronglyMonotoneWith_helmholtz isSymmetricOp_helmholtz p.2
  have hu_pos : 0 < ‖p.1‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hu0)
  have hpair_u : ‖p.1‖ ^ 2 = ⟪partialGradU N p.1 p.2, p.1⟫_ℝ := by
    rw [← real_inner_self_eq_norm_sq]; exact congrArg (inner ℝ · p.1) hu_grad
  rw [partialGradU_ellipticNemytskiiFunctional_eq isBounded_unitBall3
    isStronglyMonotoneWith_helmholtz isSymmetricOp_helmholtz hF_c1 hlin p.1 p.2,
    inner_energyH10L2Lift_left, inner_nemytskiiGrad₁ hF_c1 hlin uL2 vL2 uL2] at hpair_u
  have hint_g1 : Integrable
      (fun x ↦ ((ε * uL2 x) / (1 + (ε * uL2 x) ^ 2)) * Real.arctan (vL2 x)) μ :=
    (L2.integrable_inner (nemytskiiGrad₁ μ F uL2 vL2) uL2).congr
      ((coeFn_nemytskiiGrad₁ hF_c1 hlin uL2 vL2).mono fun x hx ↦ by
        dsimp only at hx ⊢
        rw [hx, potentialGrad₁_real_eq_deriv hdiff, hdf₁, real_inner_eq_re_inner,
          RCLike.inner_apply, conj_trivial, RCLike.re_to_real]; ring)
  have hpair_u' : ‖p.1‖ ^ 2 =
      ∫ x, ((ε * uL2 x) / (1 + (ε * uL2 x) ^ 2)) * Real.arctan (vL2 x) ∂μ := by
    rw [hpair_u]; refine integral_congr_ae (.of_forall fun x ↦ ?_)
    dsimp only; rw [potentialGrad₁_real_eq_deriv hdiff, hdf₁, real_inner_eq_re_inner,
      RCLike.inner_apply, conj_trivial, RCLike.re_to_real]; ring
  have hint_prod : Integrable (fun x ↦ Real.arctan (ε * uL2 x) * Real.arctan (vL2 x)) μ :=
    (integrable_const (4 : ℝ)).mono'
      (((Real.continuous_arctan.comp (continuous_const.mul continuous_id))
        |>.comp_aestronglyMeasurable (Lp.aestronglyMeasurable uL2)).mul
        (Real.continuous_arctan.comp_aestronglyMeasurable (Lp.aestronglyMeasurable vL2)))
      (.of_forall fun x ↦ by
        rw [Real.norm_eq_abs, abs_mul]
        exact (mul_le_mul (abs_arctan_le_two _) (abs_arctan_le_two _)
          (abs_nonneg _) zero_le_two).trans_eq (by norm_num))
  have hpt_low (x : EuclideanSpace ℝ (Fin 3)) :
      ((ε * uL2 x) / (1 + (ε * uL2 x) ^ 2)) * Real.arctan (vL2 x) - 2 * ε ^ 2 * ‖uL2 x‖ ^ 2 ≤
        Real.arctan (ε * uL2 x) * Real.arctan (vL2 x) := by
    have hdiff_le : |((ε * uL2 x) / (1 + (ε * uL2 x) ^ 2) - Real.arctan (ε * uL2 x)) *
        Real.arctan (vL2 x)| ≤ 2 * ε ^ 2 * ‖uL2 x‖ ^ 2 := by
      rw [abs_mul, abs_sub_comm]
      exact (mul_le_mul (abs_arctan_sub_div_one_add_sq_le (ε * uL2 x)) (abs_arctan_le_two _)
        (abs_nonneg _) (sq_nonneg _)).trans_eq (by rw [Real.norm_eq_abs, sq_abs]; ring)
    linarith [le_abs_self (((ε * uL2 x) / (1 + (ε * uL2 x) ^ 2) - Real.arctan (ε * uL2 x)) *
      Real.arctan (vL2 x))]
  have hint_low := integral_mono_ae
    (hint_g1.sub ((Lp.memLp uL2).norm.integrable_sq.const_mul (2 * ε ^ 2)))
    hint_prod (.of_forall hpt_low)
  simp only [Pi.sub_apply] at hint_low
  rw [integral_sub hint_g1 ((Lp.memLp uL2).norm.integrable_sq.const_mul (2 * ε ^ 2)),
    ← hpair_u', integral_const_mul, Lp.integral_norm_sq_eq_norm_sq] at hint_low
  have huL2_le : ‖uL2‖ ^ 2 ≤ ‖p.1‖ ^ 2 := by
    simpa only [inv_one, one_mul] using
      norm_energyH10ValueCLM_sq_le isStronglyMonotoneWith_helmholtz isSymmetricOp_helmholtz p.1
  have hprod_pos : 0 < ∫ x, Real.arctan (ε * uL2 x) * Real.arctan (vL2 x) ∂μ := by
    have hε_sq_le : ε ^ 2 ≤ (1 / 12 : ℝ) ^ 2 :=
      sq_le_sq.mpr (by rw [abs_of_pos hε_pos, abs_of_pos (by norm_num)]; exact hε_le)
    have hmul_le : 2 * ε ^ 2 * ‖uL2‖ ^ 2 ≤ (1 / 2) * ‖p.1‖ ^ 2 :=
      (mul_le_mul_of_nonneg_left huL2_le (by positivity)).trans
        (mul_le_mul_of_nonneg_right (by linarith [hε_sq_le]) (sq_nonneg _))
    linarith [hint_low, hmul_le, hu_pos]
  have hE2_diff : ellipticPartialEnergy2 isStronglyMonotoneWith_helmholtz
        isSymmetricOp_helmholtz F p.1 (-p.2) -
      ellipticPartialEnergy2 isStronglyMonotoneWith_helmholtz
        isSymmetricOp_helmholtz F p.1 p.2 =
      2 * ∫ x, Real.arctan (ε * uL2 x) * Real.arctan (vL2 x) ∂μ := by
    rw [ellipticPartialEnergy2_apply, ellipticPartialEnergy2_apply, EnergyH10.val_neg,
      operatorNorm_neg]
    have hsub_int : (∫ x in (unitBall3 : Set (EuclideanSpace ℝ (Fin 3))),
          F (W1p.value (p.1.val : W1p volume unitBall3 2) x,
             W1p.value (p.2.val : W1p volume unitBall3 2) x)) -
        (∫ x in (unitBall3 : Set (EuclideanSpace ℝ (Fin 3))),
          F (W1p.value (p.1.val : W1p volume unitBall3 2) x,
             W1p.value ((-p.2.val : W1p0 volume unitBall3 2) : W1p volume unitBall3 2) x)) =
        2 * ∫ x, Real.arctan (ε * uL2 x) * Real.arctan (vL2 x) ∂μ := by
      have hneg_v : W1p.value ((-p.2.val : W1p0 volume unitBall3 2) : W1p volume unitBall3 2) =
          -vL2 := by
        rw [← W1p0.valueL_apply, map_neg, W1p0.valueL_apply, ← energyH10ValueCLM_apply]
      simp only [← energyH10ValueCLM_apply, hneg_v]
      rw [← integral_sub (integrable_comp_lp2 hF_c1 hlin uL2 vL2)
        (integrable_comp_lp2 hF_c1 hlin uL2 (-vL2)), ← integral_const_mul]
      refine integral_congr_ae ((Lp.coeFn_neg vL2).mono fun x hx ↦ ?_)
      dsimp only at hx ⊢; rw [hx, Pi.neg_apply]; subst hF_eq; dsimp only
      rw [Real.arctan_neg, Real.cos_neg]; ring
    linarith
  have hle_sup : ellipticPartialEnergy2 isStronglyMonotoneWith_helmholtz
        isSymmetricOp_helmholtz F p.1 (-p.2) ≤
      ellipticPartialEnergy2 isStronglyMonotoneWith_helmholtz
        isSymmetricOp_helmholtz F p.1 p.2 := by rw [hp_max]; exact le_ciSup (hE2_bdd p.1) (-p.2)
  have hdiff_pos : 0 < ellipticPartialEnergy2 isStronglyMonotoneWith_helmholtz
        isSymmetricOp_helmholtz F p.1 (-p.2) -
      ellipticPartialEnergy2 isStronglyMonotoneWith_helmholtz
        isSymmetricOp_helmholtz F p.1 p.2 := by rw [hE2_diff]; positivity
  exact absurd (sub_nonpos.mpr hle_sup) (not_le.mpr hdiff_pos)

private lemma not_exists_criticalPoint_nash_of_h2_fst_pairing_of_witness
    (w₀ : W1p0 volume unitBall3 2) (δ : ℝ)
    (hδ_eq : δ = ∫ x in (unitBall3 : Set (EuclideanSpace ℝ (Fin 3))),
      (1 - Real.cos (W1p.value (w₀ : W1p volume unitBall3 2) x)))
    (hδ_pos : 0 < δ) :
    ∃ (F : ℝ × ℝ → ℝ) (τ₁ τ₂ C : ℝ) (M_bar : Matrix (Fin 2) (Fin 2) ℝ),
      ContDiff ℝ 1 F ∧
      0 ≤ τ₁ ∧ τ₁ ≤ 1 / 4 ∧ 0 ≤ τ₂ ∧ τ₂ ≤ 1 / 4 ∧ 0 < C ∧
      (∀ x y : ℝ, -τ₁ * y ^ 2 - C ≤ F (x, y) ∧ F (x, y) ≤ τ₂ * x ^ 2 + C) ∧
      (∀ x y : ℝ, -τ₁ * x ^ 2 - C ≤ F (x, y) ∧ F (x, y) ≤ τ₂ * y ^ 2 + C) ∧
      M_bar.IsEntrywiseNonneg ∧
      (∀ x y x' y' : ℝ,
        (deriv (fun s ↦ F (s, y)) x - deriv (fun s ↦ F (s, y')) x') * (x - x') ≤
            M_bar 0 0 * (x - x') ^ 2 + M_bar 0 1 * |x - x'| * |y - y'| ∧
          (deriv (fun s ↦ F (x, s)) y - deriv (fun s ↦ F (x', s)) y') * (x - x') ≥
            -(M_bar 1 1 * (y - y') ^ 2 + M_bar 1 0 * |x - x'| * |y - y'|)) ∧
      IsConvergentToZero ((1 : ℝ) • M_bar) ∧
      IsConvergentToZero ((1 : ℝ)⁻¹ • M_bar) ∧
      ¬ ∃ p : unitBall3HelmholtzEnergyH10 × unitBall3HelmholtzEnergyH10,
        fderiv ℝ (ellipticEnergyFunctional isStronglyMonotoneWith_helmholtz
          isSymmetricOp_helmholtz F) p = 0 ∧
        ellipticPartialEnergy2 isStronglyMonotoneWith_helmholtz isSymmetricOp_helmholtz F p.1 p.2 =
          (⨆ v : unitBall3HelmholtzEnergyH10,
            ellipticPartialEnergy2 isStronglyMonotoneWith_helmholtz
              isSymmetricOp_helmholtz F p.1 v) := by
  let μ := volume.restrict (unitBall3 : Set (EuclideanSpace ℝ (Fin 3)))
  have _ : IsFiniteMeasure μ := isFiniteMeasure_restrict_unitBall3
  let v₀ : unitBall3HelmholtzEnergyH10 :=
    (energyH10EquivW1p0 (Ω := unitBall3) isStronglyMonotoneWith_helmholtz
      isSymmetricOp_helmholtz).symm w₀
  have hv_val : v₀.val = w₀ :=
    (energyH10EquivW1p0_apply isStronglyMonotoneWith_helmholtz
      isSymmetricOp_helmholtz v₀).symm.trans
      ((energyH10EquivW1p0 (Ω := unitBall3) isStronglyMonotoneWith_helmholtz
        isSymmetricOp_helmholtz).apply_symm_apply w₀)
  let K : ℝ := ‖v₀‖ ^ 2 / δ + 1
  have hK_ge_one : 1 ≤ K := by dsimp only [K]; linarith [div_nonneg (sq_nonneg ‖v₀‖) hδ_pos.le]
  let ε : ℝ := 1 / (4 * (K + 2))
  have hε_pos : 0 < ε := by dsimp only [ε]; positivity
  have hε_le : ε ≤ 1 / 12 := one_div_le_one_div_of_le (by norm_num) (by linarith)
  let F : ℝ × ℝ → ℝ := fun p ↦ Real.arctan (ε * p.1) * Real.arctan p.2 + K * Real.cos p.2
  have hF_c1 : ContDiff ℝ 1 F :=
    ((contDiff_const.mul contDiff_fst).arctan.mul contDiff_snd.arctan).add
      (contDiff_const.mul (Real.contDiff_cos.comp contDiff_snd))
  have hdf₁ (x y : ℝ) :
      deriv (fun s ↦ F (s, y)) x = (ε / (1 + (ε * x) ^ 2)) * Real.arctan y :=
    ((((((hasDerivAt_id' x).const_mul ε).arctan).mul_const (Real.arctan y)).add
      (hasDerivAt_const x (K * Real.cos y))).congr_deriv (by ring)).deriv
  have hdf₂ (x y : ℝ) :
      deriv (fun s ↦ F (x, s)) y = Real.arctan (ε * x) * (1 / (1 + y ^ 2)) - K * Real.sin y :=
    ((((Real.hasDerivAt_arctan y).const_mul (Real.arctan (ε * x))).add
      ((Real.hasDerivAt_cos y).const_mul K)).congr_deriv (by ring)).deriv
  let C : ℝ := 4 + K + 1
  let M_bar : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![2 * ε ^ 2, ε], ![K + 2, 0]]
  have hM_nn : M_bar.IsEntrywiseNonneg := fun i j ↦ by
    fin_cases i <;> fin_cases j <;> simp only [M_bar, Matrix.of_apply] <;> dsimp <;> positivity
  have hH2_printed := h2_fst_pairing_printed_h2 hK_ge_one hε_pos rfl rfl
  have hconv : IsConvergentToZero M_bar := by
    rw [isConvergentToZero_fin_two_iff hM_nn]
    simp only [M_bar, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, sub_zero, mul_one]
    have hprod : ε * (K + 2) = 1 / 4 := by
      dsimp only [ε]; field_simp [show (K + 2 : ℝ) ≠ 0 by linarith]
    exact ⟨by nlinarith, zero_lt_one, by nlinarith⟩
  have hF_abs (x y : ℝ) : |F (x, y)| ≤ C := by
    dsimp only [F, C]
    have h1 : |Real.arctan (ε * x) * Real.arctan y| ≤ 4 := by
      rw [abs_mul]; exact (mul_le_mul (abs_arctan_le_two _) (abs_arctan_le_two _)
        (abs_nonneg _) zero_le_two).trans_eq (by norm_num)
    have h2 : |K * Real.cos y| ≤ K := by
      rw [abs_mul, abs_of_pos (by linarith)]
      exact mul_le_of_le_one_right (by linarith) (Real.abs_cos_le_one y)
    linarith [(abs_add_le (Real.arctan (ε * x) * Real.arctan y) (K * Real.cos y)).trans
      (add_le_add h1 h2)]
  refine ⟨F, 0, 0, C, M_bar, hF_c1, le_rfl, by norm_num, le_rfl, by norm_num,
    by dsimp only [C]; linarith,
    fun x y ↦ by
      obtain ⟨hlo, hhi⟩ := abs_le.mp (hF_abs x y)
      simp only [neg_zero, zero_mul, zero_sub, zero_add]; exact ⟨hlo, hhi⟩,
    fun x y ↦ by
      obtain ⟨hlo, hhi⟩ := abs_le.mp (hF_abs x y)
      simp only [neg_zero, zero_mul, zero_sub, zero_add]; exact ⟨hlo, hhi⟩,
    hM_nn, hH2_printed, by simpa using hconv, by simpa using hconv, ?_⟩
  rintro ⟨p, hp_crit, hp_max⟩
  have hlin := hlin_of_bounded_partial_derivs hF_c1 (L := K + 2) (by linarith [hK_ge_one])
    (fun x y ↦ by
      rw [hdf₁, abs_mul, abs_of_pos (by positivity)]
      have hm : (ε / (1 + (ε * x) ^ 2)) * |Real.arctan y| ≤ ε * 2 :=
        mul_le_mul (div_le_self hε_pos.le (by linarith [sq_nonneg (ε * x)]))
          (abs_arctan_le_two y) (abs_nonneg _) hε_pos.le
      linarith [hm, hε_le, hK_ge_one])
    (fun x y ↦ by
      rw [hdf₂]
      have ha : |Real.arctan (ε * x) * (1 / (1 + y ^ 2))| ≤ 2 := by
        have hden : (0 : ℝ) < 1 + y ^ 2 := by positivity
        have hdiv : 1 / (1 + y ^ 2) ≤ 1 := div_le_one_of_le₀ (by linarith [sq_nonneg y]) hden.le
        rw [abs_mul, abs_of_pos (div_pos zero_lt_one hden)]
        exact (mul_le_of_le_one_right (abs_nonneg (Real.arctan (ε * x))) hdiv).trans
          (abs_arctan_le_two _)
      have hb : |K * Real.sin y| ≤ K := by
        rw [abs_mul, abs_of_pos (by linarith [hK_ge_one])]
        exact mul_le_of_le_one_right (by linarith [hK_ge_one]) (Real.abs_sin_le_one y)
      linarith [(abs_sub (Real.arctan (ε * x) * (1 / (1 + y ^ 2))) (K * Real.sin y)).trans
        (add_le_add ha hb)])
  have hC_pos : 0 < C := by dsimp only [C]; linarith [hK_ge_one]
  have hE2_bdd := h2_fst_pairing_bddAbove hF_c1 hF_abs hC_pos
  have hu0 : p.1 ≠ 0 := h2_fst_pairing_crit_fst_ne_zero w₀ δ hδ_eq hδ_pos v₀ hv_val
    rfl hε_pos rfl hF_c1 hlin hE2_bdd hp_crit hp_max
  exact h2_fst_pairing_contradiction_of_fst_ne_zero hε_pos hε_le rfl hF_c1 hlin hE2_bdd
    hp_crit hp_max hu0

/-- **Counterexample on `B(0, 1) ⊆ ℝ³` (`n = 3`, `θ = 1`, `A = helmholtzOp unitBall3`) refuting the
printed `x - x'` pairing in the second inequality of `(H2)`.** On `unitBall3HelmholtzEnergyH10`
(where `θ = θ⁻¹ = 1`), there exist a `C¹` potential `F : ℝ × ℝ → ℝ`, `τ₁ = τ₂ = 0`, `C > 0`, and
entrywise nonnegative `M_bar` satisfying `(H1)` (in both variable orderings), `IsConvergentToZero`
for both `1 • M_bar` and `1⁻¹ • M_bar`, and the literal printed `(H2)` inequalities (pairing both
`f₁(x, y) - f₁(x', y')` and `f₂(x, y) - f₂(x', y')` with `x - x'`), yet no critical point of `E`
attains the partial supremum `⨆ v, E₂(u*, v)`. -/
theorem not_exists_criticalPoint_nash_of_h2_fst_pairing_ball3 :
    ∃ (F : ℝ × ℝ → ℝ) (τ₁ τ₂ C : ℝ) (M_bar : Matrix (Fin 2) (Fin 2) ℝ),
      ContDiff ℝ 1 F ∧
      0 ≤ τ₁ ∧ τ₁ ≤ 1 / 4 ∧ 0 ≤ τ₂ ∧ τ₂ ≤ 1 / 4 ∧ 0 < C ∧
      (∀ x y : ℝ, -τ₁ * y ^ 2 - C ≤ F (x, y) ∧ F (x, y) ≤ τ₂ * x ^ 2 + C) ∧
      (∀ x y : ℝ, -τ₁ * x ^ 2 - C ≤ F (x, y) ∧ F (x, y) ≤ τ₂ * y ^ 2 + C) ∧
      M_bar.IsEntrywiseNonneg ∧
      (∀ x y x' y' : ℝ,
        (deriv (fun s ↦ F (s, y)) x - deriv (fun s ↦ F (s, y')) x') * (x - x') ≤
            M_bar 0 0 * (x - x') ^ 2 + M_bar 0 1 * |x - x'| * |y - y'| ∧
          (deriv (fun s ↦ F (x, s)) y - deriv (fun s ↦ F (x', s)) y') * (x - x') ≥
            -(M_bar 1 1 * (y - y') ^ 2 + M_bar 1 0 * |x - x'| * |y - y'|)) ∧
      IsConvergentToZero ((1 : ℝ) • M_bar) ∧
      IsConvergentToZero ((1 : ℝ)⁻¹ • M_bar) ∧
      ¬ ∃ p : unitBall3HelmholtzEnergyH10 × unitBall3HelmholtzEnergyH10,
        fderiv ℝ (ellipticEnergyFunctional isStronglyMonotoneWith_helmholtz
          isSymmetricOp_helmholtz F) p = 0 ∧
        ellipticPartialEnergy2 isStronglyMonotoneWith_helmholtz isSymmetricOp_helmholtz F p.1 p.2 =
          (⨆ v : unitBall3HelmholtzEnergyH10,
            ellipticPartialEnergy2 isStronglyMonotoneWith_helmholtz
              isSymmetricOp_helmholtz F p.1 v) :=
  exists_w1p0_one_sub_cos_pos_unitBall3.elim fun w₀ h ↦
    h.elim fun δ ⟨hδ_eq, hδ_pos⟩ ↦
      not_exists_criticalPoint_nash_of_h2_fst_pairing_of_witness w₀ δ hδ_eq hδ_pos

end CounterexamplesBall3

/-! ### 2. Concrete Non-Vacuity Witness on `B(0, 1) ⊆ ℝ³` -/

section NonVacuityBall3

attribute [local instance] TauCeti.W1p0.instNormedAddCommGroup TauCeti.W1p0.instInnerProductSpace

/-- **Concrete non-vacuity witness on `B(0, 1) ⊆ ℝ³` (`n = 3`, `θ = 1`,
`unitBall3HelmholtzEnergyH10`).** There exist an explicit coupled nonlinear `C¹` potential
`F(x, y) = (1 / 8) sin(x + y)`, constants `τ₁ = τ₂ = 1 / 8 ≤ 1 / 4` and `C = 1 > 0`, and a strictly
positive matrix `M_bar` satisfying all hypotheses of `exists_criticalPoint_and_nash_energyH10`
(and `exists_criticalPoint_and_nash_energyH10_printedH1`), together with a critical point / weak
PDE solution / Nash saddle-point equilibrium `p = (u*, v*)` that is nonzero in both components
(`p.1 ≠ 0`, `p.2 ≠ 0`) and satisfies `p.1 = -p.2`. -/
theorem exists_nontrivial_elliptic_solution_unitBall3 :
    ∃ (F : ℝ × ℝ → ℝ) (τ₁ τ₂ C : ℝ) (M_bar : Matrix (Fin 2) (Fin 2) ℝ)
      (p : unitBall3HelmholtzEnergyH10 × unitBall3HelmholtzEnergyH10),
      ContDiff ℝ 1 F ∧
      0 ≤ τ₁ ∧ τ₁ ≤ (1 : ℝ) / 4 ∧ 0 ≤ τ₂ ∧ τ₂ ≤ (1 : ℝ) / 4 ∧ 0 < C ∧
      (∀ x y : ℝ, -τ₁ * y ^ 2 - C ≤ F (x, y) ∧ F (x, y) ≤ τ₂ * x ^ 2 + C) ∧
      (∀ i j : Fin 2, 0 < M_bar i j) ∧
      (∀ x y x' y' : ℝ,
        (deriv (fun s ↦ F (s, y)) x - deriv (fun s ↦ F (s, y')) x') * (x - x') ≤
            M_bar 0 0 * (x - x') ^ 2 + M_bar 0 1 * |x - x'| * |y - y'| ∧
          (deriv (fun s ↦ F (x, s)) y - deriv (fun s ↦ F (x', s)) y') * (y - y') ≥
            -(M_bar 1 1 * (y - y') ^ 2 + M_bar 1 0 * |x - x'| * |y - y'|)) ∧
      IsConvergentToZero ((1 : ℝ)⁻¹ • M_bar) ∧
      fderiv ℝ (ellipticEnergyFunctional isStronglyMonotoneWith_helmholtz
        isSymmetricOp_helmholtz F) p = 0 ∧
      IsPartialCriticalPoint
        (ellipticNemytskiiFunctional isStronglyMonotoneWith_helmholtz
          isSymmetricOp_helmholtz F) p.1 p.2 ∧
      IsWeakEllipticSystemSolution isStronglyMonotoneWith_helmholtz F p.1.val p.2.val ∧
      ellipticPartialEnergy1 isStronglyMonotoneWith_helmholtz isSymmetricOp_helmholtz F p.1 p.2 =
        (⨅ u : unitBall3HelmholtzEnergyH10,
          ellipticPartialEnergy1 isStronglyMonotoneWith_helmholtz
            isSymmetricOp_helmholtz F u p.2) ∧
      ellipticPartialEnergy2 isStronglyMonotoneWith_helmholtz isSymmetricOp_helmholtz F p.1 p.2 =
        (⨆ v : unitBall3HelmholtzEnergyH10,
          ellipticPartialEnergy2 isStronglyMonotoneWith_helmholtz
            isSymmetricOp_helmholtz F p.1 v) ∧
      p.1 ≠ 0 ∧ p.2 ≠ 0 ∧ p.1 = -p.2 := by
  let μ := volume.restrict (unitBall3 : Set (EuclideanSpace ℝ (Fin 3)))
  have _ : IsFiniteMeasure μ := isFiniteMeasure_restrict_unitBall3
  let F : ℝ × ℝ → ℝ := fun q ↦ (1 / 8 : ℝ) * Real.sin (q.1 + q.2)
  have hF_c1 : ContDiff ℝ 1 F :=
    contDiff_const.mul (Real.contDiff_sin.comp (contDiff_fst.add contDiff_snd))
  have hdf₁ (x y : ℝ) : deriv (fun s ↦ F (s, y)) x = (1 / 8 : ℝ) * Real.cos (x + y) :=
    ((((hasDerivAt_id' x).add_const y).sin.const_mul (1 / 8 : ℝ)).congr_deriv (by ring)).deriv
  have hdf₂ (x y : ℝ) : deriv (fun s ↦ F (x, s)) y = (1 / 8 : ℝ) * Real.cos (x + y) :=
    ((((hasDerivAt_id' y).const_add x).sin.const_mul (1 / 8 : ℝ)).congr_deriv (by ring)).deriv
  let M_bar : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1 / 8, 1 / 8], ![1 / 8, 1 / 8]]
  have hM_pos : ∀ i j : Fin 2, 0 < M_bar i j := fun i j ↦ by
    fin_cases i <;> fin_cases j <;> simp [M_bar]
  have hM_nn : M_bar.IsEntrywiseNonneg := fun i j ↦ (hM_pos i j).le
  have hH1 : ∀ x y : ℝ, -(1 / 8 : ℝ) * y ^ 2 - 1 ≤ F (x, y) ∧ F (x, y) ≤ (1 / 8 : ℝ) * x ^ 2 + 1 :=
    fun x y ↦ ⟨by dsimp only [F]; nlinarith [Real.neg_one_le_sin (x + y), sq_nonneg y],
      by dsimp only [F]; nlinarith [Real.sin_le_one (x + y), sq_nonneg x]⟩
  have hcos_lip (x y x' y' : ℝ) :
      |(1 / 8 : ℝ) * Real.cos (x + y) - (1 / 8 : ℝ) * Real.cos (x' + y')| ≤
        (1 / 8 : ℝ) * (|x - x'| + |y - y'|) := by
    rw [← mul_sub, abs_mul, abs_of_pos (by norm_num)]
    exact mul_le_mul_of_nonneg_left ((abs_cos_sub_cos_le_abs (x + y) (x' + y')).trans
      (by rw [show (x + y) - (x' + y') = (x - x') + (y - y') by ring]; exact abs_add_le _ _))
      (by norm_num)
  have hH2 := h2_of_joint_lipschitz (F := F) (c := 1 / 8)
    (fun x y x' y' ↦ by rw [hdf₁, hdf₁]; exact hcos_lip x y x' y')
    (fun x y x' y' ↦ by rw [hdf₂, hdf₂]; exact hcos_lip x y x' y')
  have hH3 : IsConvergentToZero ((1 : ℝ)⁻¹ • M_bar) := by
    rw [inv_one, one_smul, isConvergentToZero_fin_two_iff hM_nn]; simp [M_bar]; norm_num
  obtain ⟨p, hp_crit, hp_part, hp_weak, hp_min, hp_max⟩ :=
    exists_criticalPoint_and_nash_energyH10 isBounded_unitBall3
      isStronglyMonotoneWith_helmholtz isSymmetricOp_helmholtz hF_c1
      (by norm_num : (0 : ℝ) ≤ 1 / 8) (by norm_num : (0 : ℝ) ≤ 1 / 8)
      (by norm_num) (by norm_num) zero_lt_one hH1 hM_nn hH2 hH3
  have hdiff : Differentiable ℝ F := hF_c1.differentiable one_ne_zero
  have hlin := hlin_of_bounded_partial_derivs hF_c1 (L := 1) zero_le_one
    (fun x y ↦ by
      rw [hdf₁, abs_mul, abs_of_pos (by norm_num)]; linarith [Real.abs_cos_le_one (x + y)])
    (fun x y ↦ by
      rw [hdf₂, abs_mul, abs_of_pos (by norm_num)]; linarith [Real.abs_cos_le_one (x + y)])
  obtain ⟨hp_u, hp_v⟩ := isPartialCriticalPoint_iff_eq_partialGrad.mp hp_part
  rw [partialGradU_ellipticNemytskiiFunctional_eq isBounded_unitBall3
    isStronglyMonotoneWith_helmholtz isSymmetricOp_helmholtz hF_c1 hlin p.1 p.2] at hp_u
  rw [partialGradV_ellipticNemytskiiFunctional_eq isBounded_unitBall3
    isStronglyMonotoneWith_helmholtz isSymmetricOp_helmholtz hF_c1 hlin p.1 p.2] at hp_v
  let uL2 := energyH10ValueCLM isStronglyMonotoneWith_helmholtz isSymmetricOp_helmholtz p.1
  let vL2 := energyH10ValueCLM isStronglyMonotoneWith_helmholtz isSymmetricOp_helmholtz p.2
  have hg_eq : nemytskiiGrad₁ μ F uL2 vL2 = nemytskiiGrad₂ μ F uL2 vL2 := by
    apply Lp.ext
    filter_upwards [coeFn_nemytskiiGrad₁ hF_c1 hlin uL2 vL2,
      coeFn_nemytskiiGrad₂ hF_c1 hlin uL2 vL2] with x h1 h2
    rw [h1, h2, potentialGrad₁_real_eq_deriv hdiff, potentialGrad₂_real_eq_deriv hdiff, hdf₁, hdf₂]
  have hp1_neg_p2 : p.1 = -p.2 := by rw [hp_u, hg_eq, ← hp_v]
  have hp1_ne : p.1 ≠ 0 := by
    intro hp1_zero
    have hp2_zero : p.2 = 0 := by
      simpa only [hp1_zero, neg_zero, neg_neg] using (congrArg Neg.neg hp1_neg_p2).symm
    have hg_zero : nemytskiiGrad₁ μ F 0 0 = 0 := by
      apply energyH10L2Lift_injective isStronglyMonotoneWith_helmholtz isSymmetricOp_helmholtz
      have h0 : p.1 = energyH10L2Lift isStronglyMonotoneWith_helmholtz isSymmetricOp_helmholtz
          (nemytskiiGrad₁ μ F uL2 vL2) := hp_u
      dsimp only [uL2, vL2] at h0
      rw [hp1_zero, hp2_zero, map_zero] at h0
      exact h0.symm.trans
        (map_zero (energyH10L2Lift isStronglyMonotoneWith_helmholtz isSymmetricOp_helmholtz)).symm
    have hae_false : ∀ᵐ _ : EuclideanSpace ℝ (Fin 3) ∂μ, (1 / 8 : ℝ) = 0 := by
      filter_upwards [coeFn_nemytskiiGrad₁ hF_c1 hlin 0 0,
        hg_zero ▸ Lp.coeFn_zero ℝ 2 μ, Lp.coeFn_zero ℝ 2 μ] with x h1 hg0 hz
      rw [hg0, Pi.zero_apply, potentialGrad₁_real_eq_deriv hdiff, hdf₁, hz, Pi.zero_apply,
        add_zero, Real.cos_zero, mul_one] at h1
      exact h1.symm
    have hμ_ne : μ ≠ 0 := fun hμ0 ↦
      exists_w1p0_one_sub_cos_pos_unitBall3.elim fun w₀ hw ↦
        hw.elim fun δ ⟨hδ_eq, hδ_pos⟩ ↦ by
          change δ = ∫ x, (1 - Real.cos (W1p.value (w₀ : W1p volume unitBall3 2) x)) ∂μ at hδ_eq
          simp [hμ0] at hδ_eq; linarith
    have : Filter.NeBot (ae μ) := ae_neBot.mpr hμ_ne
    obtain ⟨_, hbad⟩ := hae_false.exists
    norm_num at hbad
  have hp2_ne : p.2 ≠ 0 := fun hp2_zero ↦ hp1_ne (by rw [hp1_neg_p2, hp2_zero, neg_zero])
  exact ⟨F, 1 / 8, 1 / 8, 1, M_bar, p, hF_c1, by norm_num, by norm_num, by norm_num, by norm_num,
    zero_lt_one, hH1, hM_pos, hH2, hH3, hp_crit, hp_part, hp_weak, hp_min, hp_max,
    hp1_ne, hp2_ne, hp1_neg_p2⟩

end NonVacuityBall3

end Papers.arxiv_2311_15552
