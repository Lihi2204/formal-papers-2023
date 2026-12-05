module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Akshit Goyal, Andrew Lamperski, "An
   algorithm for bilevel optimization with traffic equilibrium constraints: convergence rate
   analysis", arXiv:2306.14235v1, https://arxiv.org/abs/2306.14235v1. Original paper copyright (c)
   2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2306_14235.MainConvergence

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Unconstrained Convergence and Lemma 9 Witness for `arXiv:2306.14235`

Constructs the joint non-vacuous unconstrained witness `unconstrainedData` of `ProblemData` on
`C = Set.univ`, `Uh = Set.univ`, `Uy = Set.univ`, and `η = 1`:

- `sigmaFn`: equilibrium coordinate difference `(e^{-u} - e^u) / (e^{-u} + e^u)` with global
  Lipschitz, derivative-Lipschitz, and `[-1, 1]` lower-slope bounds.
- `unconstrainedG` and `unconstrainedF`: smooth trigonometric bilevel example whose exact
  equilibrium map `hStar unconstrainedData y` yields `FObj unconstrainedData y = 0` for all `y`
  while `gradY unconstrainedF (hStar unconstrainedData y) y` remains in `[1 / 9, 1]`.
- `unconstrained_convergence_nonvacuous`: non-vacuity theorem instantiating Theorem 1
  (`unconstrained_convergence`) on `unconstrainedData`.
-/

public section

namespace Papers.arxiv_2306_14235

open Filter Set Topology
open scoped InnerProductSpace Matrix

section SigmaHelper

/-- Equilibrium difference function `σ(u) = (e^{-u} - e^u) / (e^{-u} + e^u)`. -/
noncomputable def sigmaFn (u : ℝ) : ℝ :=
  (Real.exp (-u) - Real.exp u) / (Real.exp (-u) + Real.exp u)

/-- Definitional unfolding of `sigmaFn`. -/
theorem sigmaFn_def (u : ℝ) :
    sigmaFn u = (Real.exp (-u) - Real.exp u) / (Real.exp (-u) + Real.exp u) := (rfl)

/-- Lower bound `2 ≤ e^{-u} + e^u` for all `u : ℝ`. -/
theorem sigmaFn_denom_ge_two (u : ℝ) : 2 ≤ Real.exp (-u) + Real.exp u := by
  have hexp : 0 < Real.exp u := Real.exp_pos u
  rw [Real.exp_neg, ← sub_nonneg]
  have hsq : 0 ≤ (Real.exp u - 1) ^ 2 / Real.exp u := div_nonneg (sq_nonneg _) hexp.le
  refine hsq.trans_eq ?_
  field_simp [hexp.ne']
  ring

/-- Global bound `|σ(u)| ≤ 1`. -/
theorem abs_sigmaFn_le_one (u : ℝ) : |sigmaFn u| ≤ 1 := by
  have hden : 0 < Real.exp (-u) + Real.exp u := by linarith [sigmaFn_denom_ge_two u]
  rw [sigmaFn_def, abs_div, abs_of_pos hden, div_le_one hden, abs_le]
  constructor <;> linarith [Real.exp_pos (-u), Real.exp_pos u]

/-- Derivative `σ'(u) = -4 / (e^{-u} + e^u)^2`. -/
theorem hasDerivAt_sigmaFn (u : ℝ) :
    HasDerivAt sigmaFn (-4 / (Real.exp (-u) + Real.exp u) ^ 2) u := by
  have hden : Real.exp (-u) + Real.exp u ≠ 0 := by linarith [sigmaFn_denom_ge_two u]
  have hneg : HasDerivAt (fun x : ℝ ↦ Real.exp (-x)) (-Real.exp (-u)) u :=
    ((Real.hasDerivAt_exp (-u)).comp u (hasDerivAt_id u).neg).congr_deriv (by ring)
  have hnum : HasDerivAt (fun x : ℝ ↦ Real.exp (-x) - Real.exp x)
      (-Real.exp (-u) - Real.exp u) u := hneg.sub (Real.hasDerivAt_exp u)
  have hdenD : HasDerivAt (fun x : ℝ ↦ Real.exp (-x) + Real.exp x)
      (-Real.exp (-u) + Real.exp u) u := hneg.add (Real.hasDerivAt_exp u)
  refine (hnum.div hdenD hden).congr_deriv ?_
  have hprod : Real.exp (-u) * Real.exp u = 1 := by
    rw [Real.exp_neg, inv_mul_cancel₀ (Real.exp_pos u).ne']
  calc ((-Real.exp (-u) - Real.exp u) * (Real.exp (-u) + Real.exp u) -
        (Real.exp (-u) - Real.exp u) * (-Real.exp (-u) + Real.exp u)) /
          (Real.exp (-u) + Real.exp u) ^ 2
      = (-4 * (Real.exp (-u) * Real.exp u)) / (Real.exp (-u) + Real.exp u) ^ 2 := by ring
    _ = -4 / (Real.exp (-u) + Real.exp u) ^ 2 := by rw [hprod]; ring

/-- Global derivative bound `|σ'(u)| ≤ 1`. -/
theorem abs_deriv_sigmaFn_le_one (u : ℝ) : |deriv sigmaFn u| ≤ 1 := by
  rw [(hasDerivAt_sigmaFn u).deriv]
  have h2 : 2 ≤ Real.exp (-u) + Real.exp u := sigmaFn_denom_ge_two u
  have hsq : 4 ≤ (Real.exp (-u) + Real.exp u) ^ 2 := by nlinarith
  have hden : 0 < (Real.exp (-u) + Real.exp u) ^ 2 := by linarith
  rw [abs_div, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 4), abs_of_pos hden, div_le_one hden]
  exact hsq

/-- Strict negativity `σ'(u) < 0`. -/
theorem deriv_sigmaFn_neg (u : ℝ) : deriv sigmaFn u < 0 := by
  rw [(hasDerivAt_sigmaFn u).deriv]
  have hden : 0 < (Real.exp (-u) + Real.exp u) ^ 2 := by
    have := sigmaFn_denom_ge_two u; positivity
  exact div_neg_of_neg_of_pos (by norm_num) hden

/-- Lower bound `1 / 9 ≤ -σ'(u)` on `|u| ≤ 1`. -/
theorem one_ninth_le_neg_deriv_sigmaFn {u : ℝ} (hu : |u| ≤ 1) : 1 / 9 ≤ -deriv sigmaFn u := by
  rw [(hasDerivAt_sigmaFn u).deriv, neg_div, neg_neg]
  have hu_le := abs_le.mp hu
  have hexp1 : Real.exp u ≤ Real.exp 1 := Real.exp_le_exp.mpr hu_le.2
  have hexp2 : Real.exp (-u) ≤ Real.exp 1 := Real.exp_le_exp.mpr (by linarith)
  have he1 : Real.exp 1 < 3 := Real.exp_one_lt_d9.trans (by norm_num)
  have hsum_pos : 0 < Real.exp (-u) + Real.exp u := by linarith [sigmaFn_denom_ge_two u]
  have hsum_lt : Real.exp (-u) + Real.exp u < 6 := by linarith
  have hsq_le : (Real.exp (-u) + Real.exp u) ^ 2 ≤ 36 := by nlinarith
  have hsq_pos : 0 < (Real.exp (-u) + Real.exp u) ^ 2 := sq_pos_of_pos hsum_pos
  calc (1 / 9 : ℝ) = 4 / 36 := by norm_num
    _ ≤ 4 / (Real.exp (-u) + Real.exp u) ^ 2 :=
      div_le_div_of_nonneg_left (by norm_num) hsq_pos hsq_le

/-- Global `1`-Lipschitz continuity of `sigmaFn`. -/
theorem abs_sigmaFn_sub_sigmaFn_le (u₁ u₂ : ℝ) : |sigmaFn u₁ - sigmaFn u₂| ≤ |u₁ - u₂| := by
  wlog hle : u₁ ≤ u₂ generalizing u₁ u₂
  · rw [abs_sub_comm, abs_sub_comm u₁ u₂]
    exact this u₂ u₁ (le_of_not_ge hle)
  rcases eq_or_lt_of_le hle with rfl | hlt
  · simp
  have hcont : ContinuousOn sigmaFn (Set.Icc u₁ u₂) :=
    fun x _ ↦ (hasDerivAt_sigmaFn x).continuousAt.continuousWithinAt
  obtain ⟨c, _, hc⟩ := exists_hasDerivAt_eq_slope sigmaFn
    (fun x ↦ -4 / (Real.exp (-x) + Real.exp x) ^ 2) hlt hcont
    fun x _ ↦ hasDerivAt_sigmaFn x
  have hc_eq : sigmaFn u₂ - sigmaFn u₁ = deriv sigmaFn c * (u₂ - u₁) := by
    rw [eq_div_iff (sub_pos.mpr hlt).ne'] at hc
    rw [(hasDerivAt_sigmaFn c).deriv]; linarith
  rw [abs_sub_comm, hc_eq, abs_mul, abs_sub_comm u₂ u₁]
  exact (mul_le_mul_of_nonneg_right (abs_deriv_sigmaFn_le_one c) (abs_nonneg _)).trans_eq
    (one_mul _)

/-- Global `2`-Lipschitz continuity of `deriv sigmaFn`. -/
theorem deriv_sigmaFn_lipschitz (u₁ u₂ : ℝ) :
    |deriv sigmaFn u₁ - deriv sigmaFn u₂| ≤ 2 * |u₁ - u₂| := by
  let dFn : ℝ → ℝ := fun u ↦ -4 / (Real.exp (-u) + Real.exp u) ^ 2
  have hd_eq : deriv sigmaFn = dFn := funext fun u ↦ (hasDerivAt_sigmaFn u).deriv
  have hd_deriv (u : ℝ) :
      HasDerivAt dFn
        (8 * (Real.exp u - Real.exp (-u)) / (Real.exp (-u) + Real.exp u) ^ 3) u := by
    have hsum_ne : Real.exp (-u) + Real.exp u ≠ 0 := by linarith [sigmaFn_denom_ge_two u]
    have hneg : HasDerivAt (fun x : ℝ ↦ Real.exp (-x)) (-Real.exp (-u)) u :=
      ((Real.hasDerivAt_exp (-u)).comp u (hasDerivAt_id u).neg).congr_deriv (by ring)
    have hsumD : HasDerivAt (fun x : ℝ ↦ Real.exp (-x) + Real.exp x)
        (-Real.exp (-u) + Real.exp u) u := hneg.add (Real.hasDerivAt_exp u)
    have hsqD : HasDerivAt (fun x : ℝ ↦ (Real.exp (-x) + Real.exp x) ^ 2)
        (2 * (Real.exp (-u) + Real.exp u) ^ 1 * (-Real.exp (-u) + Real.exp u)) u :=
      hsumD.pow 2
    refine ((hasDerivAt_const u (-4 : ℝ)).div hsqD (pow_ne_zero 2 hsum_ne)).congr_deriv ?_
    field_simp [hsum_ne]
    ring
  have hd_bnd (u : ℝ) :
      |8 * (Real.exp u - Real.exp (-u)) / (Real.exp (-u) + Real.exp u) ^ 3| ≤ 2 := by
    have hsum_ge : 2 ≤ Real.exp (-u) + Real.exp u := sigmaFn_denom_ge_two u
    have hsum_pos : 0 < Real.exp (-u) + Real.exp u := by linarith
    have hnum : |Real.exp u - Real.exp (-u)| ≤ Real.exp (-u) + Real.exp u := by
      rw [abs_le]; constructor <;> linarith [Real.exp_pos u, Real.exp_pos (-u)]
    rw [abs_div, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 8),
      abs_of_pos (pow_pos hsum_pos 3), div_le_iff₀ (pow_pos hsum_pos 3)]
    have h1 : 8 * |Real.exp u - Real.exp (-u)| ≤ 8 * (Real.exp (-u) + Real.exp u) :=
      mul_le_mul_of_nonneg_left hnum (by norm_num)
    have h2 : 8 * (Real.exp (-u) + Real.exp u) ≤ 2 * (Real.exp (-u) + Real.exp u) ^ 3 := by
      have hsq : 4 ≤ (Real.exp (-u) + Real.exp u) ^ 2 := by nlinarith
      nlinarith
    exact h1.trans h2
  rw [hd_eq]
  wlog hle : u₁ ≤ u₂ generalizing u₁ u₂
  · rw [abs_sub_comm, abs_sub_comm u₁ u₂]
    exact this u₂ u₁ (le_of_not_ge hle)
  rcases eq_or_lt_of_le hle with rfl | hlt
  · simp
  have hcont : ContinuousOn dFn (Set.Icc u₁ u₂) :=
    fun x _ ↦ (hd_deriv x).continuousAt.continuousWithinAt
  obtain ⟨c, _, hc⟩ := exists_hasDerivAt_eq_slope dFn
    (fun x ↦ 8 * (Real.exp x - Real.exp (-x)) / (Real.exp (-x) + Real.exp x) ^ 3)
    hlt hcont fun x _ ↦ hd_deriv x
  have hc_eq : dFn u₂ - dFn u₁ =
      (8 * (Real.exp c - Real.exp (-c)) / (Real.exp (-c) + Real.exp c) ^ 3) * (u₂ - u₁) := by
    rw [eq_div_iff (sub_pos.mpr hlt).ne'] at hc; linarith
  rw [abs_sub_comm, hc_eq, abs_mul, abs_sub_comm u₂ u₁]
  exact mul_le_mul_of_nonneg_right (hd_bnd c) (abs_nonneg _)

/-- Lower slope bound `(1 / 9) * |u₁ - u₂| ≤ |σ(u₁) - σ(u₂)|` for `|u₁|, |u₂| ≤ 1`. -/
theorem sigmaFn_ge_of_sub {u₁ u₂ : ℝ} (hu₁ : |u₁| ≤ 1) (hu₂ : |u₂| ≤ 1) :
    (1 / 9 : ℝ) * |u₁ - u₂| ≤ |sigmaFn u₁ - sigmaFn u₂| := by
  wlog hle : u₁ ≤ u₂ generalizing u₁ u₂
  · rw [abs_sub_comm u₁ u₂, abs_sub_comm (sigmaFn u₁) (sigmaFn u₂)]
    exact this hu₂ hu₁ (le_of_not_ge hle)
  rcases eq_or_lt_of_le hle with rfl | hlt
  · simp
  have hcont : ContinuousOn sigmaFn (Set.Icc u₁ u₂) :=
    fun x _ ↦ (hasDerivAt_sigmaFn x).continuousAt.continuousWithinAt
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope sigmaFn
    (fun x ↦ -4 / (Real.exp (-x) + Real.exp x) ^ 2) hlt hcont
    fun x _ ↦ hasDerivAt_sigmaFn x
  have hc_abs : |c| ≤ 1 := by
    rw [abs_le]
    exact ⟨by linarith [(abs_le.mp hu₁).1, hc.1], by linarith [(abs_le.mp hu₂).2, hc.2]⟩
  have hderiv_lb : 1 / 9 ≤ |deriv sigmaFn c| := by
    rw [abs_of_neg (deriv_sigmaFn_neg c)]
    exact one_ninth_le_neg_deriv_sigmaFn hc_abs
  have hc_eq : sigmaFn u₂ - sigmaFn u₁ = deriv sigmaFn c * (u₂ - u₁) := by
    rw [eq_div_iff (sub_pos.mpr hlt).ne'] at hslope
    rw [(hasDerivAt_sigmaFn c).deriv]; linarith
  rw [abs_sub_comm (sigmaFn u₁) (sigmaFn u₂), hc_eq, abs_mul, abs_sub_comm u₂ u₁]
  exact mul_le_mul_of_nonneg_right hderiv_lb (abs_nonneg _)

end SigmaHelper

section WitnessObjectives

private def coordLowerCLM (p : Σ _ : Fin 2, Fin 2) :
    LowerSpace (Fin 2) (fun _ ↦ Fin 2) →L[ℝ] ℝ where
  toFun h := h.ofLp p
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  cont := PiLp.continuous_apply 2 _ p

private lemma coordLowerCLM_apply (p : Σ _ : Fin 2, Fin 2)
    (h : LowerSpace (Fin 2) (fun _ ↦ Fin 2)) :
    coordLowerCLM p h = h.ofLp p := (rfl)

private def coordUpperCLM : UpperSpace Unit →L[ℝ] ℝ where
  toFun y := y.ofLp ()
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  cont := PiLp.continuous_apply 2 _ ()

private lemma coordUpperCLM_apply (y : UpperSpace Unit) :
    coordUpperCLM y = y.ofLp () := (rfl)

private lemma norm_upperUnit_eq (y : UpperSpace Unit) : ‖y‖ = |y.ofLp ()| := by
  have hsq : ‖y‖ ^ 2 = |y.ofLp ()| ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp [Real.norm_eq_abs]
  exact (sq_eq_sq₀ (norm_nonneg y) (abs_nonneg _)).mp hsq

/-- Unconstrained witness lower-level objective `g(h, y)`. -/
noncomputable def unconstrainedG (z : JointSpace (Fin 2) (fun _ ↦ Fin 2) Unit) : ℝ :=
  let h := fstLower z; let t := (sndUpper z).ofLp ()
  Real.cos t * (h.ofLp ⟨0, 0⟩ - h.ofLp ⟨0, 1⟩) + Real.sin t * (h.ofLp ⟨1, 0⟩ - h.ofLp ⟨1, 1⟩)

/-- Definitional unfolding of `unconstrainedG`. -/
theorem unconstrainedG_def (z : JointSpace (Fin 2) (fun _ ↦ Fin 2) Unit) :
    unconstrainedG z =
      Real.cos ((sndUpper z).ofLp ()) * ((fstLower z).ofLp ⟨0, 0⟩ - (fstLower z).ofLp ⟨0, 1⟩) +
        Real.sin ((sndUpper z).ofLp ()) *
          ((fstLower z).ofLp ⟨1, 0⟩ - (fstLower z).ofLp ⟨1, 1⟩) := (rfl)

/-- Simplifies `unconstrainedG (joinZY h y)`. -/
@[simp] theorem unconstrainedG_joinZY (h : LowerSpace (Fin 2) (fun _ ↦ Fin 2))
    (y : UpperSpace Unit) :
    unconstrainedG (joinZY h y) =
      Real.cos (y.ofLp ()) * (h.ofLp ⟨0, 0⟩ - h.ofLp ⟨0, 1⟩) +
        Real.sin (y.ofLp ()) * (h.ofLp ⟨1, 0⟩ - h.ofLp ⟨1, 1⟩) := by
  simp [unconstrainedG_def]

/-- `C²` smoothness of `unconstrainedG` on the joint space. -/
theorem contDiff_unconstrainedG : ContDiff ℝ 2 unconstrainedG := by
  let tCLM : JointSpace (Fin 2) (fun _ ↦ Fin 2) Unit →L[ℝ] ℝ :=
    coordUpperCLM.comp sndUpperCLM
  let cCLM (p : Σ _ : Fin 2, Fin 2) :
      JointSpace (Fin 2) (fun _ ↦ Fin 2) Unit →L[ℝ] ℝ :=
    (coordLowerCLM p).comp fstLowerCLM
  have heq : unconstrainedG = fun z ↦
      Real.cos (tCLM z) * (cCLM ⟨0, 0⟩ z - cCLM ⟨0, 1⟩ z) +
        Real.sin (tCLM z) * (cCLM ⟨1, 0⟩ z - cCLM ⟨1, 1⟩ z) :=
    funext fun z ↦ by
      simp only [unconstrainedG_def, tCLM, cCLM, ContinuousLinearMap.comp_apply,
        fstLowerCLM_apply, sndUpperCLM_apply, coordUpperCLM_apply, coordLowerCLM_apply]
  rw [heq]
  have hcos : ContDiff ℝ 2 (fun z ↦ Real.cos (tCLM z)) :=
    Real.contDiff_cos.comp tCLM.contDiff
  have hsin : ContDiff ℝ 2 (fun z ↦ Real.sin (tCLM z)) :=
    Real.contDiff_sin.comp tCLM.contDiff
  have hd0 : ContDiff ℝ 2 (fun z ↦ cCLM ⟨0, 0⟩ z - cCLM ⟨0, 1⟩ z) :=
    (cCLM ⟨0, 0⟩).contDiff.sub (cCLM ⟨0, 1⟩).contDiff
  have hd1 : ContDiff ℝ 2 (fun z ↦ cCLM ⟨1, 0⟩ z - cCLM ⟨1, 1⟩ z) :=
    (cCLM ⟨1, 0⟩).contDiff.sub (cCLM ⟨1, 1⟩).contDiff
  exact (hcos.mul hd0).add (hsin.mul hd1)

/-- Exact lower-level gradient `∇_h unconstrainedG(h, y)`. -/
theorem gradH_unconstrainedG (h : LowerSpace (Fin 2) (fun _ ↦ Fin 2)) (y : UpperSpace Unit) :
    gradH unconstrainedG h y = WithLp.toLp 2 (fun p : Σ _ : Fin 2, Fin 2 ↦
      (if p.1 = 0 then Real.cos (y.ofLp ()) else Real.sin (y.ofLp ())) *
        (if p.2 = 0 then 1 else -1)) := by
  let v : LowerSpace (Fin 2) (fun _ ↦ Fin 2) := WithLp.toLp 2 (fun p : Σ _ : Fin 2, Fin 2 ↦
    (if p.1 = 0 then Real.cos (y.ofLp ()) else Real.sin (y.ofLp ())) *
      (if p.2 = 0 then 1 else -1))
  have hd : DifferentiableAt ℝ unconstrainedG (joinZY h y) :=
    (contDiff_unconstrainedG.differentiable (by simp)).differentiableAt
  rw [gradH_eq_gradient unconstrainedG hd]
  have hinner : (fun h' : LowerSpace (Fin 2) (fun _ ↦ Fin 2) ↦ unconstrainedG (joinZY h' y)) =
      fun h' ↦ ⟪v, h'⟫_ℝ := by
    ext h'
    rw [unconstrainedG_joinZY, PiLp.inner_apply, Fintype.sum_sigma, Fin.sum_univ_two,
      Fin.sum_univ_two, Fin.sum_univ_two]
    simp [v, RCLike.inner_apply]
    ring
  rw [hinner]
  have hg : HasGradientAt (fun h' : LowerSpace (Fin 2) (fun _ ↦ Fin 2) ↦ ⟪v, h'⟫_ℝ) v h := by
    rw [hasGradientAt_iff_hasFDerivAt]
    exact (InnerProductSpace.toDual ℝ (LowerSpace (Fin 2) (fun _ ↦ Fin 2)) v).hasFDerivAt
  exact hg.gradient

/-- Vanishing lower-level Hessian `∇²_h unconstrainedG(h, y) = 0`. -/
theorem hessianH_unconstrainedG (h : LowerSpace (Fin 2) (fun _ ↦ Fin 2)) (y : UpperSpace Unit) :
    hessianH unconstrainedG h y = 0 := by
  let c : LowerSpace (Fin 2) (fun _ ↦ Fin 2) := WithLp.toLp 2 (fun p : Σ _ : Fin 2, Fin 2 ↦
    (if p.1 = 0 then Real.cos (y.ofLp ()) else Real.sin (y.ofLp ())) *
      (if p.2 = 0 then 1 else -1))
  have hconst : (fun h' ↦ gradH unconstrainedG h' y) = Function.const _ c :=
    funext fun h' ↦ gradH_unconstrainedG h' y
  ext p q
  rw [hessianH_apply, hconst, fderiv_const]
  simp

/-- Exact cross-Hessian `∇_y ∇_h unconstrainedG(h, y)`. -/
theorem crossHessianYH_unconstrainedG (h : LowerSpace (Fin 2) (fun _ ↦ Fin 2))
    (y : UpperSpace Unit) :
    crossHessianYH unconstrainedG h y = Matrix.of (fun (p : Σ _ : Fin 2, Fin 2) (_ : Unit) ↦
      (if p.1 = 0 then -Real.sin (y.ofLp ()) else Real.cos (y.ofLp ())) *
        (if p.2 = 0 then 1 else -1)) := by
  let L_toLp : ((Σ _ : Fin 2, Fin 2) → ℝ) →L[ℝ] LowerSpace (Fin 2) (fun _ ↦ Fin 2) :=
    ((EuclideanSpace.equiv (Σ _ : Fin 2, Fin 2) ℝ).symm :
      ((Σ _ : Fin 2, Fin 2) → ℝ) →L[ℝ] LowerSpace (Fin 2) (fun _ ↦ Fin 2))
  let gMap : UpperSpace Unit → ((Σ _ : Fin 2, Fin 2) → ℝ) := fun y' p ↦
    (if p.1 = 0 then Real.cos (y'.ofLp ()) else Real.sin (y'.ofLp ())) *
      (if p.2 = 0 then 1 else -1)
  have hcoord (p : Σ _ : Fin 2, Fin 2) :
      HasFDerivAt (fun y' : UpperSpace Unit ↦ gMap y' p)
        (((if p.1 = 0 then -Real.sin (y.ofLp ()) else Real.cos (y.ofLp ())) *
          (if p.2 = 0 then 1 else -1)) • coordUpperCLM) y := by
    have htrig : HasDerivAt
        (fun t : ℝ ↦ (if p.1 = 0 then Real.cos t else Real.sin t) *
          (if p.2 = 0 then 1 else -1))
        ((if p.1 = 0 then -Real.sin (y.ofLp ()) else Real.cos (y.ofLp ())) *
          (if p.2 = 0 then 1 else -1)) (y.ofLp ()) := by
      by_cases hp1 : p.1 = 0
      · simp only [hp1, ↓reduceIte]
        exact (Real.hasDerivAt_cos (y.ofLp ())).mul_const _
      · simp only [hp1, ↓reduceIte]
        exact (Real.hasDerivAt_sin (y.ofLp ())).mul_const _
    exact htrig.comp_hasFDerivAt y coordUpperCLM.hasFDerivAt
  have hfd : HasFDerivAt (fun y' ↦ gradH unconstrainedG h y')
      (L_toLp.comp (ContinuousLinearMap.pi fun p ↦
        ((if p.1 = 0 then -Real.sin (y.ofLp ()) else Real.cos (y.ofLp ())) *
          (if p.2 = 0 then 1 else -1)) • coordUpperCLM)) y := by
    refine (L_toLp.hasFDerivAt.comp y (hasFDerivAt_pi.mpr hcoord)).congr_of_eventuallyEq
      (Eventually.of_forall fun y' ↦ ?_)
    exact gradH_unconstrainedG h y'
  ext p a
  cases a
  rw [crossHessianYH_apply, hfd.fderiv]
  by_cases hp1 : p.1 = 0 <;> by_cases hp2 : p.2 = 0 <;>
    simp [hp1, hp2, L_toLp, coordUpperCLM_apply]

/-- Convexity of `unconstrainedG (joinZY · y)` on the nonnegative orthant. -/
theorem convexOn_unconstrainedG (y : UpperSpace Unit) :
    ConvexOn ℝ (nonnegOrthant (Fin 2) (fun _ ↦ Fin 2))
      (fun h ↦ unconstrainedG (joinZY h y)) := by
  refine ⟨convex_nonnegOrthant, fun h₁ _ h₂ _ a b _ _ _ ↦ ?_⟩
  simp only [unconstrainedG_joinZY, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  linarith

/-- Unconstrained witness upper-level objective `f(h, y)`. -/
noncomputable def unconstrainedF (z : JointSpace (Fin 2) (fun _ ↦ Fin 2) Unit) : ℝ :=
  let h := fstLower z; let t := (sndUpper z).ofLp ()
  (h.ofLp ⟨0, 0⟩ - h.ofLp ⟨0, 1⟩ - sigmaFn (Real.cos t)) * (-Real.sin t) +
    (h.ofLp ⟨1, 0⟩ - h.ofLp ⟨1, 1⟩ - sigmaFn (Real.sin t)) * Real.cos t

/-- Definitional unfolding of `unconstrainedF`. -/
theorem unconstrainedF_def (z : JointSpace (Fin 2) (fun _ ↦ Fin 2) Unit) :
    unconstrainedF z =
      ((fstLower z).ofLp ⟨0, 0⟩ - (fstLower z).ofLp ⟨0, 1⟩ -
          sigmaFn (Real.cos ((sndUpper z).ofLp ()))) * (-Real.sin ((sndUpper z).ofLp ())) +
        ((fstLower z).ofLp ⟨1, 0⟩ - (fstLower z).ofLp ⟨1, 1⟩ -
          sigmaFn (Real.sin ((sndUpper z).ofLp ()))) * Real.cos ((sndUpper z).ofLp ()) := (rfl)

/-- Simplifies `unconstrainedF (joinZY h y)`. -/
@[simp] theorem unconstrainedF_joinZY (h : LowerSpace (Fin 2) (fun _ ↦ Fin 2))
    (y : UpperSpace Unit) :
    unconstrainedF (joinZY h y) =
      (h.ofLp ⟨0, 0⟩ - h.ofLp ⟨0, 1⟩ - sigmaFn (Real.cos (y.ofLp ()))) *
          (-Real.sin (y.ofLp ())) +
        (h.ofLp ⟨1, 0⟩ - h.ofLp ⟨1, 1⟩ - sigmaFn (Real.sin (y.ofLp ()))) *
          Real.cos (y.ofLp ()) := by
  simp [unconstrainedF_def]

/-- Global Fréchet differentiability of `unconstrainedF`. -/
theorem differentiable_unconstrainedF : Differentiable ℝ unconstrainedF := by
  have hsig : Differentiable ℝ sigmaFn := fun u ↦ (hasDerivAt_sigmaFn u).differentiableAt
  let tCLM : JointSpace (Fin 2) (fun _ ↦ Fin 2) Unit →L[ℝ] ℝ :=
    coordUpperCLM.comp sndUpperCLM
  let cCLM (p : Σ _ : Fin 2, Fin 2) :
      JointSpace (Fin 2) (fun _ ↦ Fin 2) Unit →L[ℝ] ℝ :=
    (coordLowerCLM p).comp fstLowerCLM
  have ht : Differentiable ℝ tCLM := tCLM.differentiable
  have hcos : Differentiable ℝ (fun z ↦ Real.cos (tCLM z)) := Real.differentiable_cos.comp ht
  have hsin : Differentiable ℝ (fun z ↦ Real.sin (tCLM z)) := Real.differentiable_sin.comp ht
  have hs0 : Differentiable ℝ (fun z ↦ sigmaFn (Real.cos (tCLM z))) := hsig.comp hcos
  have hs1 : Differentiable ℝ (fun z ↦ sigmaFn (Real.sin (tCLM z))) := hsig.comp hsin
  have hd0 : Differentiable ℝ (fun z ↦ cCLM ⟨0, 0⟩ z - cCLM ⟨0, 1⟩ z) :=
    (cCLM ⟨0, 0⟩).differentiable.sub (cCLM ⟨0, 1⟩).differentiable
  have hd1 : Differentiable ℝ (fun z ↦ cCLM ⟨1, 0⟩ z - cCLM ⟨1, 1⟩ z) :=
    (cCLM ⟨1, 0⟩).differentiable.sub (cCLM ⟨1, 1⟩).differentiable
  have heq : unconstrainedF = fun z ↦
      (cCLM ⟨0, 0⟩ z - cCLM ⟨0, 1⟩ z - sigmaFn (Real.cos (tCLM z))) * (-Real.sin (tCLM z)) +
        (cCLM ⟨1, 0⟩ z - cCLM ⟨1, 1⟩ z - sigmaFn (Real.sin (tCLM z))) * Real.cos (tCLM z) :=
    funext fun z ↦ by
      simp only [unconstrainedF_def, tCLM, cCLM, ContinuousLinearMap.comp_apply,
        fstLowerCLM_apply, sndUpperCLM_apply, coordUpperCLM_apply, coordLowerCLM_apply]
  rw [heq]
  exact ((hd0.sub hs0).mul hsin.neg).add ((hd1.sub hs1).mul hcos)

/-- Exact lower-level gradient `∇_h unconstrainedF(h, y)` (independent of `h`). -/
theorem gradH_unconstrainedF (h : LowerSpace (Fin 2) (fun _ ↦ Fin 2)) (y : UpperSpace Unit) :
    gradH unconstrainedF h y = WithLp.toLp 2 (fun p : Σ _ : Fin 2, Fin 2 ↦
      (if p.1 = 0 then -Real.sin (y.ofLp ()) else Real.cos (y.ofLp ())) *
        (if p.2 = 0 then 1 else -1)) := by
  let v : LowerSpace (Fin 2) (fun _ ↦ Fin 2) := WithLp.toLp 2 (fun p : Σ _ : Fin 2, Fin 2 ↦
    (if p.1 = 0 then -Real.sin (y.ofLp ()) else Real.cos (y.ofLp ())) *
      (if p.2 = 0 then 1 else -1))
  let c : ℝ := (-sigmaFn (Real.cos (y.ofLp ()))) * (-Real.sin (y.ofLp ())) +
    (-sigmaFn (Real.sin (y.ofLp ()))) * Real.cos (y.ofLp ())
  rw [gradH_eq_gradient unconstrainedF (differentiable_unconstrainedF (joinZY h y))]
  have hinner : (fun h' : LowerSpace (Fin 2) (fun _ ↦ Fin 2) ↦ unconstrainedF (joinZY h' y)) =
      fun h' ↦ ⟪v, h'⟫_ℝ + c := by
    ext h'
    rw [unconstrainedF_joinZY, PiLp.inner_apply, Fintype.sum_sigma, Fin.sum_univ_two,
      Fin.sum_univ_two, Fin.sum_univ_two]
    simp [v, c, RCLike.inner_apply]
    ring
  rw [hinner]
  have hg : HasGradientAt (fun h' : LowerSpace (Fin 2) (fun _ ↦ Fin 2) ↦ ⟪v, h'⟫_ℝ + c)
      v h := by
    rw [hasGradientAt_iff_hasFDerivAt]
    exact (InnerProductSpace.toDual ℝ (LowerSpace (Fin 2) (fun _ ↦ Fin 2)) v).hasFDerivAt.add_const
      c
  exact hg.gradient

/-- Exact upper-level partial gradient `∇_y unconstrainedF(h, y)`. -/
theorem gradY_unconstrainedF (h : LowerSpace (Fin 2) (fun _ ↦ Fin 2)) (y : UpperSpace Unit) :
    gradY unconstrainedF h y = WithLp.toLp 2 (fun _ : Unit ↦
      ((h.ofLp ⟨0, 0⟩ - h.ofLp ⟨0, 1⟩ - sigmaFn (Real.cos (y.ofLp ()))) * (-Real.cos (y.ofLp ())) +
        (h.ofLp ⟨1, 0⟩ - h.ofLp ⟨1, 1⟩ - sigmaFn (Real.sin (y.ofLp ()))) *
          (-Real.sin (y.ofLp ()))) +
        (-deriv sigmaFn (Real.cos (y.ofLp ())) * Real.sin (y.ofLp ()) ^ 2 -
          deriv sigmaFn (Real.sin (y.ofLp ())) * Real.cos (y.ofLp ()) ^ 2)) := by
  let a := h.ofLp ⟨0, 0⟩ - h.ofLp ⟨0, 1⟩
  let b := h.ofLp ⟨1, 0⟩ - h.ofLp ⟨1, 1⟩
  let φ : ℝ → ℝ := fun t ↦
    (a - sigmaFn (Real.cos t)) * (-Real.sin t) + (b - sigmaFn (Real.sin t)) * Real.cos t
  let t0 := y.ofLp ()
  let φ' : ℝ :=
    ((a - sigmaFn (Real.cos t0)) * (-Real.cos t0) +
      (b - sigmaFn (Real.sin t0)) * (-Real.sin t0)) +
      (-deriv sigmaFn (Real.cos t0) * Real.sin t0 ^ 2 -
        deriv sigmaFn (Real.sin t0) * Real.cos t0 ^ 2)
  have hsig (u : ℝ) : HasDerivAt sigmaFn (deriv sigmaFn u) u := by
    simpa only [← (hasDerivAt_sigmaFn u).deriv] using hasDerivAt_sigmaFn u
  have hφ : HasDerivAt φ φ' t0 := by
    have h1 := ((hasDerivAt_const t0 a).sub ((hsig (Real.cos t0)).comp t0
      (Real.hasDerivAt_cos t0))).mul (Real.hasDerivAt_sin t0).neg
    have h2 := ((hasDerivAt_const t0 b).sub ((hsig (Real.sin t0)).comp t0
      (Real.hasDerivAt_sin t0))).mul (Real.hasDerivAt_cos t0)
    refine (h1.add h2).congr_deriv ?_
    dsimp only [φ', a, b, t0, Function.comp_def, Pi.sub_apply, Pi.neg_apply]
    ring
  let gvec : UpperSpace Unit := WithLp.toLp 2 (fun _ : Unit ↦ φ')
  have hdual : InnerProductSpace.toDual ℝ (UpperSpace Unit) gvec = φ' • coordUpperCLM := by
    ext v
    simp [InnerProductSpace.toDual_apply_apply, PiLp.inner_apply, coordUpperCLM_apply, gvec]
    ring
  have hg : HasGradientAt (fun y' : UpperSpace Unit ↦ unconstrainedF (joinZY h y')) gvec y := by
    rw [hasGradientAt_iff_hasFDerivAt, hdual]
    refine (hφ.comp_hasFDerivAt y coordUpperCLM.hasFDerivAt).congr_of_eventuallyEq
      (Eventually.of_forall fun y' ↦ ?_)
    simp [φ, a, b, coordUpperCLM_apply]
  rw [gradY_eq_gradient unconstrainedF (differentiable_unconstrainedF (joinZY h y))]
  exact hg.gradient

end WitnessObjectives

section BoundsAndData

private lemma abs_sin_sub_sin_le (x y : ℝ) : |Real.sin x - Real.sin y| ≤ |x - y| := by
  wlog hle : x ≤ y generalizing x y
  · rw [abs_sub_comm x y, abs_sub_comm (Real.sin x) (Real.sin y)]
    exact this y x (le_of_not_ge hle)
  rcases eq_or_lt_of_le hle with rfl | hlt
  · simp
  obtain ⟨c, _, hc⟩ := exists_hasDerivAt_eq_slope Real.sin Real.cos hlt
    Real.continuous_sin.continuousOn (fun t _ ↦ Real.hasDerivAt_sin t)
  rw [eq_div_iff (sub_pos.mpr hlt).ne'] at hc
  rw [abs_sub_comm x y, abs_sub_comm (Real.sin x) (Real.sin y), ← hc, abs_mul]
  exact (mul_le_mul_of_nonneg_right (Real.abs_cos_le_one c) (abs_nonneg _)).trans_eq (one_mul _)

private lemma abs_cos_sub_cos_le (x y : ℝ) : |Real.cos x - Real.cos y| ≤ |x - y| := by
  wlog hle : x ≤ y generalizing x y
  · rw [abs_sub_comm x y, abs_sub_comm (Real.cos x) (Real.cos y)]
    exact this y x (le_of_not_ge hle)
  rcases eq_or_lt_of_le hle with rfl | hlt
  · simp
  obtain ⟨c, _, hc⟩ := exists_hasDerivAt_eq_slope Real.cos (fun t ↦ -Real.sin t) hlt
    Real.continuous_cos.continuousOn (fun t _ ↦ Real.hasDerivAt_cos t)
  rw [eq_div_iff (sub_pos.mpr hlt).ne'] at hc
  rw [abs_sub_comm x y, abs_sub_comm (Real.cos x) (Real.cos y), ← hc, abs_mul, abs_neg]
  exact (mul_le_mul_of_nonneg_right (Real.abs_sin_le_one c) (abs_nonneg _)).trans_eq (one_mul _)

private lemma diff_abs_le_one_of_simplexProd {h : LowerSpace (Fin 2) (fun _ ↦ Fin 2)}
    (hh : h ∈ simplexProd (Fin 2) (fun _ ↦ Fin 2)) (i : Fin 2) :
    |h.ofLp ⟨i, 0⟩ - h.ofLp ⟨i, 1⟩| ≤ 1 := by
  have hi := (mem_simplexProd_iff.mp hh) i
  have hsum : h.ofLp ⟨i, 0⟩ + h.ofLp ⟨i, 1⟩ = 1 := by simpa [Fin.sum_univ_two] using hi.2
  rw [abs_le]
  constructor <;> linarith [hi.1 0, hi.1 1]

private lemma spectralNorm_col_le (A : Matrix (Σ _ : Fin 2, Fin 2) Unit ℝ) {C : ℝ} (hC : 0 ≤ C)
    (hsum : ∑ p : Σ _ : Fin 2, Fin 2, A p () ^ 2 ≤ C ^ 2) :
    Matrix.spectralNorm A ≤ C := by
  refine (Matrix.spectralNorm_le_iff hC).mpr fun x ↦
    (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hC (norm_nonneg x))).mp ?_
  have hsq : ‖A.toEuclideanLin x‖ ^ 2 =
      (∑ p : Σ _ : Fin 2, Fin 2, A p () ^ 2) * (x.ofLp () ^ 2) := by
    rw [EuclideanSpace.norm_sq_eq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [Matrix.toLpLin_apply, WithLp.ofLp_toLp, Matrix.mulVec, dotProduct, Fintype.sum_unique,
      Real.norm_eq_abs, sq_abs, mul_pow]
  have hx : ‖x‖ ^ 2 = x.ofLp () ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fintype.sum_unique, Real.norm_eq_abs, sq_abs]
  rw [hsq, mul_pow, hx]
  exact mul_le_mul_of_nonneg_right hsum (sq_nonneg _)

/-- `(L2)` bound `‖∇_h unconstrainedG(h, y)‖ ≤ 2`. -/
theorem norm_gradH_unconstrainedG_le (h : LowerSpace (Fin 2) (fun _ ↦ Fin 2))
    (y : UpperSpace Unit) : ‖gradH unconstrainedG h y‖ ≤ 2 := by
  refine (sq_le_sq₀ (norm_nonneg _) (by norm_num)).mp ?_
  rw [gradH_unconstrainedG, EuclideanSpace.norm_sq_eq, Fintype.sum_sigma, Fin.sum_univ_two,
    Fin.sum_univ_two, Fin.sum_univ_two]
  simp only [Fin.isValue, ↓reduceIte, mul_one, mul_neg, norm_neg, Real.norm_eq_abs, sq_abs,
    one_ne_zero]
  have htrig : Real.cos (y.ofLp ()) ^ 2 + Real.sin (y.ofLp ()) ^ 2 = 1 :=
    Real.cos_sq_add_sin_sq _
  linarith

/-- `(L5)` bound `‖∇_y ∇_h unconstrainedG(h, y)‖ ≤ 2`. -/
theorem spectralNorm_crossHessianYH_unconstrainedG_le
    (h : LowerSpace (Fin 2) (fun _ ↦ Fin 2)) (y : UpperSpace Unit) :
    Matrix.spectralNorm (crossHessianYH unconstrainedG h y) ≤ 2 := by
  refine spectralNorm_col_le _ (by norm_num) ?_
  rw [crossHessianYH_unconstrainedG, Fintype.sum_sigma, Fin.sum_univ_two, Fin.sum_univ_two,
    Fin.sum_univ_two]
  simp only [Matrix.of_apply, Fin.isValue, ↓reduceIte, mul_one, mul_neg, neg_sq, one_ne_zero]
  have htrig : Real.sin (y.ofLp ()) ^ 2 + Real.cos (y.ofLp ()) ^ 2 = 1 :=
    Real.sin_sq_add_cos_sq _
  linarith

/-- `(L6)` cross-Hessian Lipschitz bound `‖∇_y ∇_h g(h, y₁) - ∇_y ∇_h g(h, y₂)‖ ≤ 2 ‖y₁ - y₂‖`. -/
theorem spectralNorm_crossHessianYH_unconstrainedG_sub_le
    (h : LowerSpace (Fin 2) (fun _ ↦ Fin 2)) (y₁ y₂ : UpperSpace Unit) :
    Matrix.spectralNorm
        (crossHessianYH unconstrainedG h y₁ - crossHessianYH unconstrainedG h y₂) ≤
      2 * ‖y₁ - y₂‖ := by
  refine spectralNorm_col_le _ (by positivity) ?_
  rw [crossHessianYH_unconstrainedG, crossHessianYH_unconstrainedG, Fintype.sum_sigma,
    Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
  simp only [Matrix.sub_apply, Matrix.of_apply, Fin.isValue, ↓reduceIte, mul_one, mul_neg,
    one_ne_zero]
  have hs : |Real.sin (y₁.ofLp ()) - Real.sin (y₂.ofLp ())| ≤ |y₁.ofLp () - y₂.ofLp ()| :=
    abs_sin_sub_sin_le _ _
  have hc : |Real.cos (y₁.ofLp ()) - Real.cos (y₂.ofLp ())| ≤ |y₁.ofLp () - y₂.ofLp ()| :=
    abs_cos_sub_cos_le _ _
  have hs2 : (-Real.sin (y₁.ofLp ()) - -Real.sin (y₂.ofLp ())) ^ 2 ≤
      |y₁.ofLp () - y₂.ofLp ()| ^ 2 := by
    rw [show (-Real.sin (y₁.ofLp ()) - -Real.sin (y₂.ofLp ())) ^ 2 =
      |Real.sin (y₁.ofLp ()) - Real.sin (y₂.ofLp ())| ^ 2 by rw [sq_abs]; ring]
    exact pow_le_pow_left₀ (abs_nonneg _) hs 2
  have hs2' : (Real.sin (y₁.ofLp ()) - Real.sin (y₂.ofLp ())) ^ 2 ≤
      |y₁.ofLp () - y₂.ofLp ()| ^ 2 := by
    rw [← sq_abs (Real.sin (y₁.ofLp ()) - Real.sin (y₂.ofLp ()))]
    exact pow_le_pow_left₀ (abs_nonneg _) hs 2
  have hc2 : (Real.cos (y₁.ofLp ()) - Real.cos (y₂.ofLp ())) ^ 2 ≤
      |y₁.ofLp () - y₂.ofLp ()| ^ 2 := by
    rw [← sq_abs (Real.cos (y₁.ofLp ()) - Real.cos (y₂.ofLp ()))]
    exact pow_le_pow_left₀ (abs_nonneg _) hc 2
  have hc2' : (-Real.cos (y₁.ofLp ()) - -Real.cos (y₂.ofLp ())) ^ 2 ≤
      |y₁.ofLp () - y₂.ofLp ()| ^ 2 := by
    rw [show (-Real.cos (y₁.ofLp ()) - -Real.cos (y₂.ofLp ())) ^ 2 =
      |Real.cos (y₁.ofLp ()) - Real.cos (y₂.ofLp ())| ^ 2 by rw [sq_abs]; ring]
    exact pow_le_pow_left₀ (abs_nonneg _) hc 2
  have hy : ‖y₁ - y₂‖ = |y₁.ofLp () - y₂.ofLp ()| := by
    simpa [PiLp.sub_apply] using norm_upperUnit_eq (y₁ - y₂)
  rw [hy, mul_pow]
  linarith

/-- `(U2)` bound `‖∇_z unconstrainedF(h, y)‖ ≤ 8` on `ℋ × ℝ`. -/
theorem norm_gradient_unconstrainedF_le {h : LowerSpace (Fin 2) (fun _ ↦ Fin 2)}
    (hh : h ∈ simplexProd (Fin 2) (fun _ ↦ Fin 2)) (y : UpperSpace Unit) :
    ‖gradient unconstrainedF (joinZY h y)‖ ≤ 8 := by
  have hsq : ‖gradient unconstrainedF (joinZY h y)‖ ^ 2 =
      ‖gradH unconstrainedF h y‖ ^ 2 + ‖gradY unconstrainedF h y‖ ^ 2 := by
    rw [gradient_joinZY_eq, norm_sq_joinZY]
  have hH : ‖gradH unconstrainedF h y‖ ^ 2 = 2 := by
    rw [gradH_unconstrainedF, EuclideanSpace.norm_sq_eq, Fintype.sum_sigma, Fin.sum_univ_two,
      Fin.sum_univ_two, Fin.sum_univ_two]
    simp only [Fin.isValue, ↓reduceIte, mul_one, mul_neg, norm_neg, Real.norm_eq_abs, sq_abs,
      one_ne_zero]
    have htrig : Real.sin (y.ofLp ()) ^ 2 + Real.cos (y.ofLp ()) ^ 2 = 1 :=
      Real.sin_sq_add_cos_sq _
    linarith
  have hd0 : |h.ofLp ⟨0, 0⟩ - h.ofLp ⟨0, 1⟩| ≤ 1 := diff_abs_le_one_of_simplexProd hh 0
  have hd1 : |h.ofLp ⟨1, 0⟩ - h.ofLp ⟨1, 1⟩| ≤ 1 := diff_abs_le_one_of_simplexProd hh 1
  have hY_abs : |(gradY unconstrainedF h y).ofLp ()| ≤ 5 := by
    rw [gradY_unconstrainedF, WithLp.ofLp_toLp]
    set t := y.ofLp ()
    have ha : |h.ofLp ⟨0, 0⟩ - h.ofLp ⟨0, 1⟩ - sigmaFn (Real.cos t)| ≤ 2 :=
      (abs_sub _ _).trans (by linarith [abs_sigmaFn_le_one (Real.cos t)])
    have hb : |h.ofLp ⟨1, 0⟩ - h.ofLp ⟨1, 1⟩ - sigmaFn (Real.sin t)| ≤ 2 :=
      (abs_sub _ _).trans (by linarith [abs_sigmaFn_le_one (Real.sin t)])
    have ht1 : |(h.ofLp ⟨0, 0⟩ - h.ofLp ⟨0, 1⟩ - sigmaFn (Real.cos t)) * (-Real.cos t)| ≤ 2 := by
      rw [abs_mul, abs_neg]
      exact (mul_le_mul ha (Real.abs_cos_le_one t) (abs_nonneg _) (by norm_num)).trans_eq
        (mul_one 2)
    have ht2 : |(h.ofLp ⟨1, 0⟩ - h.ofLp ⟨1, 1⟩ - sigmaFn (Real.sin t)) * (-Real.sin t)| ≤ 2 := by
      rw [abs_mul, abs_neg]
      exact (mul_le_mul hb (Real.abs_sin_le_one t) (abs_nonneg _) (by norm_num)).trans_eq
        (mul_one 2)
    have ht3 : |-deriv sigmaFn (Real.cos t) * Real.sin t ^ 2 -
        deriv sigmaFn (Real.sin t) * Real.cos t ^ 2| ≤ 1 := by
      refine (abs_sub _ _).trans ?_
      rw [abs_mul, abs_neg, abs_mul, abs_of_nonneg (sq_nonneg (Real.sin t)),
        abs_of_nonneg (sq_nonneg (Real.cos t))]
      have h1 := mul_le_mul_of_nonneg_right (abs_deriv_sigmaFn_le_one (Real.cos t))
        (sq_nonneg (Real.sin t))
      have h2 := mul_le_mul_of_nonneg_right (abs_deriv_sigmaFn_le_one (Real.sin t))
        (sq_nonneg (Real.cos t))
      linarith [Real.sin_sq_add_cos_sq t]
    exact ((abs_add_le _ _).trans
      (add_le_add ((abs_add_le _ _).trans (add_le_add ht1 ht2)) ht3)).trans_eq (by norm_num)
  have hY : ‖gradY unconstrainedF h y‖ ^ 2 ≤ 25 := by
    rw [norm_upperUnit_eq]
    exact (pow_le_pow_left₀ (abs_nonneg _) hY_abs 2).trans_eq (by norm_num)
  exact (sq_le_sq₀ (norm_nonneg _) (by norm_num)).mp (by linarith)

/-- `(U1)` Lipschitz bound `‖∇_z unconstrainedF(z₁) - ∇_z unconstrainedF(z₂)‖ ≤ 20 ‖z₁ - z₂‖`. -/
theorem norm_gradient_unconstrainedF_sub_le {h₁ h₂ : LowerSpace (Fin 2) (fun _ ↦ Fin 2)}
    (_hh₁ : h₁ ∈ simplexProd (Fin 2) (fun _ ↦ Fin 2))
    (hh₂ : h₂ ∈ simplexProd (Fin 2) (fun _ ↦ Fin 2)) (y₁ y₂ : UpperSpace Unit) :
    ‖gradient unconstrainedF (joinZY h₁ y₁) - gradient unconstrainedF (joinZY h₂ y₂)‖ ≤
      20 * ‖joinZY h₁ y₁ - joinZY h₂ y₂‖ := by
  let z := joinZY h₁ y₁ - joinZY h₂ y₂
  have hz_eq : z = joinZY (h₁ - h₂) (y₁ - y₂) := (joinZY_sub h₁ h₂ y₁ y₂).symm
  have hh_le : ‖h₁ - h₂‖ ≤ ‖z‖ := by simpa [hz_eq] using norm_fstLower_le z
  have hy_le : ‖y₁ - y₂‖ ≤ ‖z‖ := by simpa [hz_eq] using norm_sndUpper_le z
  set t₁ := y₁.ofLp ()
  set t₂ := y₂.ofLp ()
  have ht_eq : |t₁ - t₂| = ‖y₁ - y₂‖ := by
    simpa [t₁, t₂, PiLp.sub_apply] using (norm_upperUnit_eq (y₁ - y₂)).symm
  have hcoord (p : Σ _ : Fin 2, Fin 2) : |h₁.ofLp p - h₂.ofLp p| ≤ ‖h₁ - h₂‖ := by
    simpa [PiLp.sub_apply, Real.norm_eq_abs] using PiLp.norm_apply_le (h₁ - h₂) p
  have hsplit : gradient unconstrainedF (joinZY h₁ y₁) - gradient unconstrainedF (joinZY h₂ y₂) =
      joinZY (gradH unconstrainedF h₁ y₁ - gradH unconstrainedF h₂ y₂)
        (gradY unconstrainedF h₁ y₁ - gradY unconstrainedF h₂ y₂) := by
    rw [gradient_joinZY_eq, gradient_joinZY_eq, joinZY_sub]
  have hnorm_join : ‖gradient unconstrainedF (joinZY h₁ y₁) -
      gradient unconstrainedF (joinZY h₂ y₂)‖ ≤
      ‖gradH unconstrainedF h₁ y₁ - gradH unconstrainedF h₂ y₂‖ +
        ‖gradY unconstrainedF h₁ y₁ - gradY unconstrainedF h₂ y₂‖ := by
    rw [hsplit]
    refine (sq_le_sq₀ (norm_nonneg _)
      (add_nonneg (norm_nonneg _) (norm_nonneg _))).mp ?_
    rw [norm_sq_joinZY, add_sq]
    linarith [mul_nonneg (mul_nonneg two_pos.le
      (norm_nonneg (gradH unconstrainedF h₁ y₁ - gradH unconstrainedF h₂ y₂)))
      (norm_nonneg (gradY unconstrainedF h₁ y₁ - gradY unconstrainedF h₂ y₂))]
  have hH_lip : ‖gradH unconstrainedF h₁ y₁ - gradH unconstrainedF h₂ y₂‖ ≤ 2 * |t₁ - t₂| := by
    refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_
    rw [gradH_unconstrainedF, gradH_unconstrainedF, EuclideanSpace.norm_sq_eq, Fintype.sum_sigma,
      Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
    simp only [PiLp.sub_apply, Fin.isValue, ↓reduceIte, mul_one, mul_neg,
      one_ne_zero, Real.norm_eq_abs, sq_abs]
    have hs : (-Real.sin t₁ - -Real.sin t₂) ^ 2 ≤ |t₁ - t₂| ^ 2 := by
      rw [show (-Real.sin t₁ - -Real.sin t₂) ^ 2 = |Real.sin t₁ - Real.sin t₂| ^ 2 by
        rw [sq_abs]; ring]
      exact pow_le_pow_left₀ (abs_nonneg _) (abs_sin_sub_sin_le t₁ t₂) 2
    have hs' : (Real.sin t₁ - Real.sin t₂) ^ 2 ≤ |t₁ - t₂| ^ 2 := by
      rw [← sq_abs (Real.sin t₁ - Real.sin t₂)]
      exact pow_le_pow_left₀ (abs_nonneg _) (abs_sin_sub_sin_le t₁ t₂) 2
    have hc : (Real.cos t₁ - Real.cos t₂) ^ 2 ≤ |t₁ - t₂| ^ 2 := by
      rw [← sq_abs (Real.cos t₁ - Real.cos t₂)]
      exact pow_le_pow_left₀ (abs_nonneg _) (abs_cos_sub_cos_le t₁ t₂) 2
    have hc' : (-Real.cos t₁ - -Real.cos t₂) ^ 2 ≤ |t₁ - t₂| ^ 2 := by
      rw [show (-Real.cos t₁ - -Real.cos t₂) ^ 2 = |Real.cos t₁ - Real.cos t₂| ^ 2 by
        rw [sq_abs]; ring]
      exact pow_le_pow_left₀ (abs_nonneg _) (abs_cos_sub_cos_le t₁ t₂) 2
    rw [mul_pow]; linarith
  have hY_lip : ‖gradY unconstrainedF h₁ y₁ - gradY unconstrainedF h₂ y₂‖ ≤
      4 * ‖h₁ - h₂‖ + 14 * |t₁ - t₂| := by
    rw [show ‖gradY unconstrainedF h₁ y₁ - gradY unconstrainedF h₂ y₂‖ =
      |(gradY unconstrainedF h₁ y₁).ofLp () - (gradY unconstrainedF h₂ y₂).ofLp ()| by
      simpa [PiLp.sub_apply] using norm_upperUnit_eq
        (gradY unconstrainedF h₁ y₁ - gradY unconstrainedF h₂ y₂)]
    simp only [gradY_unconstrainedF, WithLp.ofLp_toLp]
    let A1 := h₁.ofLp ⟨0, 0⟩ - h₁.ofLp ⟨0, 1⟩ - sigmaFn (Real.cos t₁)
    let A2 := h₂.ofLp ⟨0, 0⟩ - h₂.ofLp ⟨0, 1⟩ - sigmaFn (Real.cos t₂)
    let B1 := h₁.ofLp ⟨1, 0⟩ - h₁.ofLp ⟨1, 1⟩ - sigmaFn (Real.sin t₁)
    let B2 := h₂.ofLp ⟨1, 0⟩ - h₂.ofLp ⟨1, 1⟩ - sigmaFn (Real.sin t₂)
    have hA2 : |A2| ≤ 2 := by
      dsimp only [A2]
      have h1 := diff_abs_le_one_of_simplexProd hh₂ 0
      have h2 := abs_sigmaFn_le_one (Real.cos t₂)
      exact (abs_sub _ _).trans (by linarith)
    have hB2 : |B2| ≤ 2 := by
      dsimp only [B2]
      have h1 := diff_abs_le_one_of_simplexProd hh₂ 1
      have h2 := abs_sigmaFn_le_one (Real.sin t₂)
      exact (abs_sub _ _).trans (by linarith)
    have hA_diff : |A1 - A2| ≤ 2 * ‖h₁ - h₂‖ + |t₁ - t₂| := by
      have heq : A1 - A2 = (h₁.ofLp ⟨0, 0⟩ - h₂.ofLp ⟨0, 0⟩) -
          (h₁.ofLp ⟨0, 1⟩ - h₂.ofLp ⟨0, 1⟩) - (sigmaFn (Real.cos t₁) - sigmaFn (Real.cos t₂)) := by
        dsimp only [A1, A2]; ring
      rw [heq]
      have h1 := hcoord ⟨0, 0⟩; have h2 := hcoord ⟨0, 1⟩
      have h3 := (abs_sigmaFn_sub_sigmaFn_le (Real.cos t₁) (Real.cos t₂)).trans
        (abs_cos_sub_cos_le t₁ t₂)
      have h12 : |h₁.ofLp ⟨0, 0⟩ - h₂.ofLp ⟨0, 0⟩ - (h₁.ofLp ⟨0, 1⟩ - h₂.ofLp ⟨0, 1⟩)| ≤
          2 * ‖h₁ - h₂‖ :=
        (abs_sub _ _).trans ((add_le_add h1 h2).trans_eq (two_mul _).symm)
      exact (abs_sub _ _).trans (add_le_add h12 h3)
    have hB_diff : |B1 - B2| ≤ 2 * ‖h₁ - h₂‖ + |t₁ - t₂| := by
      have heq : B1 - B2 = (h₁.ofLp ⟨1, 0⟩ - h₂.ofLp ⟨1, 0⟩) -
          (h₁.ofLp ⟨1, 1⟩ - h₂.ofLp ⟨1, 1⟩) - (sigmaFn (Real.sin t₁) - sigmaFn (Real.sin t₂)) := by
        dsimp only [B1, B2]; ring
      rw [heq]
      have h1 := hcoord ⟨1, 0⟩; have h2 := hcoord ⟨1, 1⟩
      have h3 := (abs_sigmaFn_sub_sigmaFn_le (Real.sin t₁) (Real.sin t₂)).trans
        (abs_sin_sub_sin_le t₁ t₂)
      have h12 : |h₁.ofLp ⟨1, 0⟩ - h₂.ofLp ⟨1, 0⟩ - (h₁.ofLp ⟨1, 1⟩ - h₂.ofLp ⟨1, 1⟩)| ≤
          2 * ‖h₁ - h₂‖ :=
        (abs_sub _ _).trans ((add_le_add h1 h2).trans_eq (two_mul _).symm)
      exact (abs_sub _ _).trans (add_le_add h12 h3)
    have hT1 : |A1 * (-Real.cos t₁) - A2 * (-Real.cos t₂)| ≤
        2 * ‖h₁ - h₂‖ + 3 * |t₁ - t₂| := by
      rw [show A1 * (-Real.cos t₁) - A2 * (-Real.cos t₂) =
        (A1 - A2) * (-Real.cos t₁) + A2 * (Real.cos t₂ - Real.cos t₁) by ring]
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_neg, abs_mul, abs_sub_comm (Real.cos t₂) (Real.cos t₁)]
      have h1 := mul_le_mul hA_diff (Real.abs_cos_le_one t₁) (abs_nonneg _)
        (by positivity)
      have h2 := mul_le_mul hA2 (abs_cos_sub_cos_le t₁ t₂) (abs_nonneg _) (by norm_num)
      linarith
    have hT2 : |B1 * (-Real.sin t₁) - B2 * (-Real.sin t₂)| ≤
        2 * ‖h₁ - h₂‖ + 3 * |t₁ - t₂| := by
      rw [show B1 * (-Real.sin t₁) - B2 * (-Real.sin t₂) =
        (B1 - B2) * (-Real.sin t₁) + B2 * (Real.sin t₂ - Real.sin t₁) by ring]
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_neg, abs_mul, abs_sub_comm (Real.sin t₂) (Real.sin t₁)]
      have h1 := mul_le_mul hB_diff (Real.abs_sin_le_one t₁) (abs_nonneg _)
        (by positivity)
      have h2 := mul_le_mul hB2 (abs_sin_sub_sin_le t₁ t₂) (abs_nonneg _) (by norm_num)
      linarith
    have hT3 : |-deriv sigmaFn (Real.cos t₁) * Real.sin t₁ ^ 2 -
        -deriv sigmaFn (Real.cos t₂) * Real.sin t₂ ^ 2| ≤ 4 * |t₁ - t₂| := by
      rw [show -deriv sigmaFn (Real.cos t₁) * Real.sin t₁ ^ 2 -
          -deriv sigmaFn (Real.cos t₂) * Real.sin t₂ ^ 2 =
        (deriv sigmaFn (Real.cos t₂) - deriv sigmaFn (Real.cos t₁)) * Real.sin t₁ ^ 2 +
          (-deriv sigmaFn (Real.cos t₂)) * ((Real.sin t₁ - Real.sin t₂) *
            (Real.sin t₁ + Real.sin t₂)) by ring]
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_mul, abs_neg, abs_mul, abs_sub_comm (deriv sigmaFn (Real.cos t₂)) _]
      have hds := (deriv_sigmaFn_lipschitz (Real.cos t₁) (Real.cos t₂)).trans
        (mul_le_mul_of_nonneg_left (abs_cos_sub_cos_le t₁ t₂) (by norm_num))
      have hs_sq : |Real.sin t₁ ^ 2| ≤ 1 := by
        rw [abs_of_nonneg (sq_nonneg _)]
        nlinarith [Real.sin_sq_add_cos_sq t₁, sq_nonneg (Real.cos t₁)]
      have hsum_s : |Real.sin t₁ + Real.sin t₂| ≤ 2 :=
        (abs_add_le _ _).trans ((add_le_add (Real.abs_sin_le_one t₁)
          (Real.abs_sin_le_one t₂)).trans_eq (by norm_num))
      have h1 := mul_le_mul hds hs_sq (abs_nonneg _) (by positivity)
      have h2 := mul_le_mul (abs_deriv_sigmaFn_le_one (Real.cos t₂))
        (mul_le_mul (abs_sin_sub_sin_le t₁ t₂) hsum_s (abs_nonneg _) (abs_nonneg _))
        (by positivity) (by norm_num)
      linarith
    have hT4 : |-deriv sigmaFn (Real.sin t₁) * Real.cos t₁ ^ 2 -
        -deriv sigmaFn (Real.sin t₂) * Real.cos t₂ ^ 2| ≤ 4 * |t₁ - t₂| := by
      rw [show -deriv sigmaFn (Real.sin t₁) * Real.cos t₁ ^ 2 -
          -deriv sigmaFn (Real.sin t₂) * Real.cos t₂ ^ 2 =
        (deriv sigmaFn (Real.sin t₂) - deriv sigmaFn (Real.sin t₁)) * Real.cos t₁ ^ 2 +
          (-deriv sigmaFn (Real.sin t₂)) * ((Real.cos t₁ - Real.cos t₂) *
            (Real.cos t₁ + Real.cos t₂)) by ring]
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_mul, abs_neg, abs_mul, abs_sub_comm (deriv sigmaFn (Real.sin t₂)) _]
      have hds := (deriv_sigmaFn_lipschitz (Real.sin t₁) (Real.sin t₂)).trans
        (mul_le_mul_of_nonneg_left (abs_sin_sub_sin_le t₁ t₂) (by norm_num))
      have hc_sq : |Real.cos t₁ ^ 2| ≤ 1 := by
        rw [abs_of_nonneg (sq_nonneg _)]
        nlinarith [Real.sin_sq_add_cos_sq t₁, sq_nonneg (Real.sin t₁)]
      have hsum_c : |Real.cos t₁ + Real.cos t₂| ≤ 2 :=
        (abs_add_le _ _).trans ((add_le_add (Real.abs_cos_le_one t₁)
          (Real.abs_cos_le_one t₂)).trans_eq (by norm_num))
      have h1 := mul_le_mul hds hc_sq (abs_nonneg _) (by positivity)
      have h2 := mul_le_mul (abs_deriv_sigmaFn_le_one (Real.sin t₂))
        (mul_le_mul (abs_cos_sub_cos_le t₁ t₂) hsum_c (abs_nonneg _) (abs_nonneg _))
        (by positivity) (by norm_num)
      linarith
    have hfull : (A1 * (-Real.cos t₁) + B1 * (-Real.sin t₁) +
          (-deriv sigmaFn (Real.cos t₁) * Real.sin t₁ ^ 2 -
            deriv sigmaFn (Real.sin t₁) * Real.cos t₁ ^ 2)) -
        (A2 * (-Real.cos t₂) + B2 * (-Real.sin t₂) +
          (-deriv sigmaFn (Real.cos t₂) * Real.sin t₂ ^ 2 -
            deriv sigmaFn (Real.sin t₂) * Real.cos t₂ ^ 2)) =
        ((A1 * (-Real.cos t₁) - A2 * (-Real.cos t₂)) +
          (B1 * (-Real.sin t₁) - B2 * (-Real.sin t₂))) +
        ((-deriv sigmaFn (Real.cos t₁) * Real.sin t₁ ^ 2 -
            -deriv sigmaFn (Real.cos t₂) * Real.sin t₂ ^ 2) +
          (-deriv sigmaFn (Real.sin t₁) * Real.cos t₁ ^ 2 -
            -deriv sigmaFn (Real.sin t₂) * Real.cos t₂ ^ 2)) := by ring
    dsimp only [A1, A2, B1, B2] at hfull hT1 hT2
    rw [hfull]
    have htri := (abs_add_le _ _).trans (add_le_add
      ((abs_add_le _ _).trans (add_le_add hT1 hT2))
      ((abs_add_le _ _).trans (add_le_add hT3 hT4)))
    linarith
  linarith [hnorm_join, hH_lip, hY_lip, ht_eq ▸ hy_le, hh_le]

/-- Joint unconstrained `ProblemData` instance supporting Theorem 1 and Lemma 9 counterexamples. -/
noncomputable def unconstrainedData : ProblemData (Fin 2) (fun _ ↦ Fin 2) Unit where
  f := unconstrainedF
  g := unconstrainedG
  C := Set.univ
  Uh := Set.univ
  Uy := Set.univ
  η := 1
  Lf := 20
  Ωf := 8
  Lg := 0
  Ωg := 2
  τgh := 0
  τgy := 2
  ρgh := 0
  ρgy := 0
  Λgyh := 2
  hC_nonempty := Set.univ_nonempty
  hC_closed := isClosed_univ
  hC_convex := convex_univ
  hUh_open := isOpen_univ
  hUh_cov := Set.subset_univ _
  hUy_open := isOpen_univ
  hUy_cov := Set.subset_univ _
  hf_diff := differentiable_unconstrainedF.differentiableOn
  hg_contDiff := contDiff_unconstrainedG.contDiffOn
  hg_convex := fun y _ ↦ convexOn_unconstrainedG y
  hη_pos := by norm_num
  hLf_pos := by norm_num
  hΩf_nonneg := by norm_num
  hLg_nonneg := by norm_num
  hΩg_pos := by norm_num
  hτgh_nonneg := by norm_num
  hτgy_nonneg := by norm_num
  hρgh_nonneg := by norm_num
  hρgy_nonneg := by norm_num
  hΛgyh_pos := by norm_num
  hU1 := fun _ hh₁ y₁ _ _ hh₂ y₂ _ ↦ norm_gradient_unconstrainedF_sub_le hh₁ hh₂ y₁ y₂
  hU2 := fun _ hh y _ ↦ norm_gradient_unconstrainedF_le hh y
  hL1 := fun h₁ _ h₂ _ y _ ↦ by
    rw [gradH_unconstrainedG, gradH_unconstrainedG, sub_self, norm_zero, zero_mul]
  hL2 := fun h _ y _ ↦ norm_gradH_unconstrainedG_le h y
  hL3_cross := fun h₁ _ h₂ _ y _ ↦ by
    rw [crossHessianYH_unconstrainedG, crossHessianYH_unconstrainedG, sub_self,
      Matrix.spectralNorm_zero, zero_mul]
  hL3_hess := fun h₁ _ h₂ _ y _ ↦ by
    rw [hessianH_unconstrainedG, hessianH_unconstrainedG, sub_self, Matrix.spectralNorm_zero,
      zero_mul]
  hL4 := fun h _ y _ ↦ by rw [hessianH_unconstrainedG, Matrix.spectralNorm_zero]
  hL5 := fun h _ y _ ↦ spectralNorm_crossHessianYH_unconstrainedG_le h y
  hL6_cross := fun h _ y₁ _ y₂ _ ↦ spectralNorm_crossHessianYH_unconstrainedG_sub_le h y₁ y₂
  hL6_hess := fun h _ y₁ _ y₂ _ ↦ by
    rw [hessianH_unconstrainedG, hessianH_unconstrainedG, sub_self, Matrix.spectralNorm_zero,
      zero_mul]

/-- The upper-level constraint set of `unconstrainedData` is `Set.univ`. -/
theorem unconstrainedData_C_eq_univ : unconstrainedData.C = Set.univ := by dsimp [unconstrainedData]

/-- `unconstrainedData.f` unfolds to `unconstrainedF`. -/
theorem unconstrainedData_f_eq : unconstrainedData.f = unconstrainedF := by
  dsimp [unconstrainedData]

/-- `unconstrainedData.g` unfolds to `unconstrainedG`. -/
theorem unconstrainedData_g_eq : unconstrainedData.g = unconstrainedG := by
  dsimp [unconstrainedData]

/-- `unconstrainedData.η` equals `1`. -/
theorem unconstrainedData_η_eq : unconstrainedData.η = 1 := by dsimp [unconstrainedData]

/-- `unconstrainedData.Uy` equals `Set.univ`. -/
theorem unconstrainedData_Uy_eq_univ : unconstrainedData.Uy = Set.univ := by
  dsimp [unconstrainedData]

/-- `unconstrainedData.Ωf` equals `8`. -/
theorem unconstrainedData_Ωf_eq : unconstrainedData.Ωf = 8 := by dsimp [unconstrainedData]

private noncomputable def hStarCand (y : UpperSpace Unit) :
    LowerSpace (Fin 2) (fun _ ↦ Fin 2) :=
  let t := y.ofLp ()
  WithLp.toLp 2 fun p : Σ _ : Fin 2, Fin 2 ↦
    if p.1 = 0 then
      if p.2 = 0 then Real.exp (-Real.cos t) / (Real.exp (-Real.cos t) + Real.exp (Real.cos t))
      else Real.exp (Real.cos t) / (Real.exp (-Real.cos t) + Real.exp (Real.cos t))
    else
      if p.2 = 0 then Real.exp (-Real.sin t) / (Real.exp (-Real.sin t) + Real.exp (Real.sin t))
      else Real.exp (Real.sin t) / (Real.exp (-Real.sin t) + Real.exp (Real.sin t))

/-- Exact coordinate formulas for `hStar unconstrainedData y` on all four coordinates. -/
theorem hStar_unconstrainedData (y : UpperSpace Unit) :
    (hStar unconstrainedData y).ofLp ⟨0, 0⟩ =
        Real.exp (-Real.cos (y.ofLp ())) /
          (Real.exp (-Real.cos (y.ofLp ())) + Real.exp (Real.cos (y.ofLp ()))) ∧
      (hStar unconstrainedData y).ofLp ⟨0, 1⟩ =
        Real.exp (Real.cos (y.ofLp ())) /
          (Real.exp (-Real.cos (y.ofLp ())) + Real.exp (Real.cos (y.ofLp ()))) ∧
      (hStar unconstrainedData y).ofLp ⟨1, 0⟩ =
        Real.exp (-Real.sin (y.ofLp ())) /
          (Real.exp (-Real.sin (y.ofLp ())) + Real.exp (Real.sin (y.ofLp ()))) ∧
      (hStar unconstrainedData y).ofLp ⟨1, 1⟩ =
        Real.exp (Real.sin (y.ofLp ())) /
          (Real.exp (-Real.sin (y.ofLp ())) + Real.exp (Real.sin (y.ofLp ()))) := by
  let t := y.ofLp ()
  let h := hStarCand y
  have hden0 : 0 < Real.exp (-Real.cos t) + Real.exp (Real.cos t) :=
    add_pos (Real.exp_pos _) (Real.exp_pos _)
  have hden1 : 0 < Real.exp (-Real.sin t) + Real.exp (Real.sin t) :=
    add_pos (Real.exp_pos _) (Real.exp_pos _)
  have hfin2 (k : Fin 2) : k = 0 ∨ k = 1 := by omega
  have h00 : h.ofLp ⟨0, 0⟩ =
      Real.exp (-Real.cos t) / (Real.exp (-Real.cos t) + Real.exp (Real.cos t)) := by
    simp [h, hStarCand, t]
  have h01 : h.ofLp ⟨0, 1⟩ =
      Real.exp (Real.cos t) / (Real.exp (-Real.cos t) + Real.exp (Real.cos t)) := by
    simp [h, hStarCand, t]
  have h10 : h.ofLp ⟨1, 0⟩ =
      Real.exp (-Real.sin t) / (Real.exp (-Real.sin t) + Real.exp (Real.sin t)) := by
    simp [h, hStarCand, t]
  have h11 : h.ofLp ⟨1, 1⟩ =
      Real.exp (Real.sin t) / (Real.exp (-Real.sin t) + Real.exp (Real.sin t)) := by
    simp [h, hStarCand, t]
  have hpos : h ∈ posSimplexProd (Fin 2) (fun _ ↦ Fin 2) := by
    refine mem_posSimplexProd_iff.mpr ⟨mem_simplexProd_iff.mpr fun i ↦ ⟨fun j ↦ ?_, ?_⟩, ?_⟩
    · rcases hfin2 i with rfl | rfl <;> rcases hfin2 j with rfl | rfl
      · rw [h00]; exact div_nonneg (Real.exp_pos _).le hden0.le
      · rw [h01]; exact div_nonneg (Real.exp_pos _).le hden0.le
      · rw [h10]; exact div_nonneg (Real.exp_pos _).le hden1.le
      · rw [h11]; exact div_nonneg (Real.exp_pos _).le hden1.le
    · rcases hfin2 i with rfl | rfl
      · rw [Fin.sum_univ_two, h00, h01, ← add_div]; exact div_self hden0.ne'
      · rw [Fin.sum_univ_two, h10, h11, ← add_div]; exact div_self hden1.ne'
    · intro ⟨i, j⟩
      rcases hfin2 i with rfl | rfl <;> rcases hfin2 j with rfl | rfl
      · rw [h00]; exact div_pos (Real.exp_pos _) hden0
      · rw [h01]; exact div_pos (Real.exp_pos _) hden0
      · rw [h10]; exact div_pos (Real.exp_pos _) hden1
      · rw [h11]; exact div_pos (Real.exp_pos _) hden1
  have hg_const (i j : Fin 2) : (gradGEta unconstrainedData h y).ofLp ⟨i, j⟩ =
      if i = 0 then -Real.log (Real.exp (-Real.cos t) + Real.exp (Real.cos t))
      else -Real.log (Real.exp (-Real.sin t) + Real.exp (Real.sin t)) := by
    rw [gradGEta_apply, unconstrainedData_g_eq, unconstrainedData_η_eq, gradH_unconstrainedG,
      one_mul, WithLp.ofLp_toLp]
    change (if i = 0 then Real.cos t else Real.sin t) * (if j = 0 then 1 else -1) +
        Real.log (h.ofLp ⟨i, j⟩) =
      if i = 0 then -Real.log (Real.exp (-Real.cos t) + Real.exp (Real.cos t))
      else -Real.log (Real.exp (-Real.sin t) + Real.exp (Real.sin t))
    rcases hfin2 i with rfl | rfl <;> rcases hfin2 j with rfl | rfl
    · rw [h00, Real.log_div (Real.exp_pos _).ne' hden0.ne', Real.log_exp]
      simp only [↓reduceIte, mul_one]; ring
    · rw [h01, Real.log_div (Real.exp_pos _).ne' hden0.ne', Real.log_exp]
      simp only [Fin.isValue, one_ne_zero, ↓reduceIte, mul_neg, mul_one]; ring
    · rw [h10, Real.log_div (Real.exp_pos _).ne' hden1.ne', Real.log_exp]
      simp only [Fin.isValue, one_ne_zero, ↓reduceIte, mul_one]; ring
    · rw [h11, Real.log_div (Real.exp_pos _).ne' hden1.ne', Real.log_exp]
      simp only [Fin.isValue, one_ne_zero, ↓reduceIte, mul_neg, mul_one]; ring
  have hvar : ∀ h' ∈ simplexProd (Fin 2) (fun _ ↦ Fin 2),
      0 ≤ ⟪gradGEta unconstrainedData h y, h' - h⟫_ℝ := by
    intro h' hh'
    have hs' := mem_simplexProd_iff.mp hh'
    have hs := mem_simplexProd_iff.mp (mem_posSimplexProd_iff.mp hpos).1
    rw [inner_lowerSpace_eq_sum_blockVec]
    refine (Finset.sum_eq_zero fun i _ ↦ ?_).ge
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, blockVec_apply, PiLp.sub_apply,
      hg_const i, ← Finset.sum_mul, Finset.sum_sub_distrib, (hs' i).2, (hs i).2, sub_self,
      zero_mul]
  have heq : h = hStar unconstrainedData y :=
    hStar_isMin_unique unconstrainedData (Set.mem_univ y)
      ((isLowerOpt_iff_variational unconstrainedData (Set.mem_univ y) hpos).mpr hvar)
  rw [← heq]
  exact ⟨h00, h01, h10, h11⟩

/-- Population-0 equilibrium coordinate difference equals `σ(cos(y()))`. -/
theorem hStar_unconstrainedData_diff0 (y : UpperSpace Unit) :
    (hStar unconstrainedData y).ofLp ⟨0, 0⟩ - (hStar unconstrainedData y).ofLp ⟨0, 1⟩ =
      sigmaFn (Real.cos (y.ofLp ())) := by
  have hst := hStar_unconstrainedData y
  rw [hst.1, hst.2.1, sigmaFn_def, sub_div]

/-- Population-1 equilibrium coordinate difference equals `σ(sin(y()))`. -/
theorem hStar_unconstrainedData_diff1 (y : UpperSpace Unit) :
    (hStar unconstrainedData y).ofLp ⟨1, 0⟩ - (hStar unconstrainedData y).ofLp ⟨1, 1⟩ =
      sigmaFn (Real.sin (y.ofLp ())) := by
  have hst := hStar_unconstrainedData y
  rw [hst.2.2.1, hst.2.2.2, sigmaFn_def, sub_div]

/-- Identical vanishing of the bilevel objective `F(y) = 0` on `unconstrainedData`. -/
theorem FObj_unconstrainedData_eq_zero (y : UpperSpace Unit) : FObj unconstrainedData y = 0 := by
  rw [FObj_def, unconstrainedData_f_eq, unconstrainedF_joinZY,
    hStar_unconstrainedData_diff0, hStar_unconstrainedData_diff1]
  ring

/-- Identical vanishing of the bilevel gradient `∇F(y) = 0` on `unconstrainedData`. -/
theorem gradient_FObj_unconstrainedData_eq_zero (y : UpperSpace Unit) :
    gradient (FObj unconstrainedData) y = 0 := by
  have hfun : FObj unconstrainedData = Function.const _ (0 : ℝ) :=
    funext FObj_unconstrainedData_eq_zero
  rw [hfun, gradient_const]

/-- Lower and upper bounds `1 / 9 ≤ ∇_y f(h*(y), y) ≤ 1` showing `∇_y f(h*(y), y)` stays
bounded away from zero despite `∇F(y) = 0`. -/
theorem gradY_unconstrainedF_hStar (y : UpperSpace Unit) :
    1 / 9 ≤ (gradY unconstrainedF (hStar unconstrainedData y) y).ofLp () ∧
      (gradY unconstrainedF (hStar unconstrainedData y) y).ofLp () ≤ 1 := by
  rw [gradY_unconstrainedF, WithLp.ofLp_toLp, hStar_unconstrainedData_diff0,
    hStar_unconstrainedData_diff1]
  simp only [sub_self, zero_mul, zero_add]
  set t := y.ofLp ()
  have hc1 : 1 / 9 ≤ -deriv sigmaFn (Real.cos t) :=
    one_ninth_le_neg_deriv_sigmaFn (Real.abs_cos_le_one t)
  have hs1 : 1 / 9 ≤ -deriv sigmaFn (Real.sin t) :=
    one_ninth_le_neg_deriv_sigmaFn (Real.abs_sin_le_one t)
  have hc_up : -deriv sigmaFn (Real.cos t) ≤ 1 := by
    linarith [(abs_le.mp (abs_deriv_sigmaFn_le_one (Real.cos t))).1]
  have hs_up : -deriv sigmaFn (Real.sin t) ≤ 1 := by
    linarith [(abs_le.mp (abs_deriv_sigmaFn_le_one (Real.sin t))).1]
  have htrig : Real.sin t ^ 2 + Real.cos t ^ 2 = 1 := Real.sin_sq_add_cos_sq t
  have hlo : (1 / 9 : ℝ) * Real.sin t ^ 2 + (1 / 9 : ℝ) * Real.cos t ^ 2 ≤
      -deriv sigmaFn (Real.cos t) * Real.sin t ^ 2 -
        deriv sigmaFn (Real.sin t) * Real.cos t ^ 2 := by
    nlinarith [sq_nonneg (Real.sin t), sq_nonneg (Real.cos t)]
  have hhi : -deriv sigmaFn (Real.cos t) * Real.sin t ^ 2 -
      deriv sigmaFn (Real.sin t) * Real.cos t ^ 2 ≤
      1 * Real.sin t ^ 2 + 1 * Real.cos t ^ 2 := by
    nlinarith [sq_nonneg (Real.sin t), sq_nonneg (Real.cos t)]
  constructor <;> linarith

/-- Joint non-vacuity witness instantiating **Theorem 1 (`unconstrained_convergence`)** on
`unconstrainedData` with `y0 := 0`, `h0 := barycenterSimplexProd (Fin 2) (fun _ ↦ Fin 2)`,
and `FInf := 0`. -/
theorem unconstrained_convergence_nonvacuous :
    unconstrainedData.C = Set.univ ∧
      (0 : UpperSpace Unit) ∈ unconstrainedData.C ∧
      barycenterSimplexProd (Fin 2) (fun _ ↦ Fin 2) ∈
        interiorSimplexProd (Fin 2) (fun _ ↦ Fin 2)
          unconstrainedData.Ωg unconstrainedData.η ∧
      (∀ y ∈ unconstrainedData.C, (0 : ℝ) ≤ FObj unconstrainedData y) ∧
      ∃ barα underlineβ overlineβ : ℝ,
        0 < barα ∧ 0 < underlineβ ∧ underlineβ < overlineβ ∧
        ∀ {aStep bStep : ℝ}, 0 < aStep → aStep ≤ barα →
          underlineβ ≤ bStep → bStep ≤ overlineβ →
          ∃ (D0 : ℕ) (lam : ℝ), 0 < lam ∧ lam < 1 ∧
            ∃ c1 c2 : ℝ, 0 ≤ c1 ∧ 0 ≤ c2 ∧
              ∀ {D K : ℕ}, D0 ≤ D → 0 < K →
                (1 / (K : ℝ)) * ∑ k ∈ Finset.range K,
                  ‖gradient (FObj unconstrainedData)
                    (algoY unconstrainedData D (fun _ ↦ aStep) (fun _ ↦ bStep)
                      (barycenterSimplexProd (Fin 2) (fun _ ↦ Fin 2)) 0 k)‖ ^ 2 ≤
                  c1 / (K : ℝ) + c2 * lam ^ D := by
  have hy0 : (0 : UpperSpace Unit) ∈ unconstrainedData.C := Set.mem_univ _
  have hh0 : barycenterSimplexProd (Fin 2) (fun _ ↦ Fin 2) ∈
      interiorSimplexProd (Fin 2) (fun _ ↦ Fin 2)
        unconstrainedData.Ωg unconstrainedData.η :=
    barycenterSimplexProd_mem_interiorSimplexProd (Fin 2) (fun _ ↦ Fin 2)
      unconstrainedData.hΩg_pos.le unconstrainedData.hη_pos
  have hFInf : ∀ y ∈ unconstrainedData.C, (0 : ℝ) ≤ FObj unconstrainedData y :=
    fun y _ ↦ (FObj_unconstrainedData_eq_zero y).ge
  obtain ⟨barα, underlineβ, overlineβ, hbar, hlo, hlt, hstep⟩ :=
    unconstrained_convergence unconstrainedData unconstrainedData_C_eq_univ
  refine ⟨unconstrainedData_C_eq_univ, hy0, hh0, hFInf, barα, underlineβ, overlineβ,
    hbar, hlo, hlt, fun ha_pos ha_le hb_lo hb_hi ↦ ?_⟩
  obtain ⟨D0, lam, hlam0, hlam1, hsub⟩ := hstep ha_pos ha_le hb_lo hb_hi
  exact ⟨D0, lam, hlam0, hlam1, hsub hy0 hh0 hFInf⟩

end BoundsAndData

end Papers.arxiv_2306_14235
