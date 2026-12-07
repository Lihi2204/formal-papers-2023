module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hong Liu, Zhiyuan Li, David Hall, Percy
   Liang, Tengyu Ma, "Sophia: A Scalable Stochastic Second-order Optimizer for Language Model
   Pre-training", arXiv:2305.14342 (v4), https://arxiv.org/abs/2305.14342v4. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_14342.Defs

import PaperLib.Optimization.FirstOrder.ConvexGradient
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Errata Witnesses for Sophia Convex Analysis

Concrete genuine-carrier counterexamples documenting statement discrepancies in the appendix proofs
of *Sophia: A Scalable Stochastic Second-order Optimizer for Language Model Pre-training*
(`arXiv:2305.14342v4`), proved under standard Lean axioms.

## Main declarations

* `lem_2nd_phase_counterexample_rho_large`: `L(θ) = 9 log(cosh(θ₀ / 3))` on
  `EuclideanSpace ℝ (Fin 1)` satisfies all standing assumptions with `μ = 1`, `R = 1`,
  `η = 1 / 1000`, `ρ = 1000` (`η * ρ ≤ R / √1` and `0 < η ≤ 1`, while `ρ > R / √2`), and
  `L(θ₀) - L(0) ≤ μ ρ² / 8` at `θ₀ = 10000`, yet both the unclipped Newton-step conclusion and the
  `(1 - η(1 - η))` loss-contraction bound fail.
* `lem_2nd_phase_counterexample_eta_gt_one`:
  `L₂(θ) = ∫₀^{θ₀} ((3/2)s - (1/2)(√(s² + δ²) - δ)) ds` with `δ = 1 / 1000` satisfies all
  standing assumptions with `μ = 3 / 2`, `R = 10`, `ρ = 1 / 2` (`ρ ≤ R / √2`), `η = 4`
  (`η * ρ = 2 ≤ R / √1`, while `η > 1`), and `L₂(θ₀) - L₂(0) ≤ μ ρ² / 8` at `θ₀ = 1 / 10`, yet the
  `(1 - η(1 - η))` loss-contraction bound fails at `t = 1`.
* `lem_mirror_ode_typo_theta0_eq_thetastar_false`: on `L(θ) = (1 / 2) θ₀²` (`μ = 1`, `R = 1`,
  `θ* = 0`) at `θ = 1`, `HasSophiaMinPD` and `HasHessianMultLipschitz` hold while no curve
  `x : ℝ → EuclideanSpace ℝ (Fin 1)` can simultaneously satisfy `x 0 = θ` and the literal typo
  `x 0 = θ*`.

## Source correspondence

* `appendix.tex` (`\label{lem:2nd_phase_convex}`, lines 376–394):
  `lem_2nd_phase_counterexample_rho_large`, `lem_2nd_phase_counterexample_eta_gt_one`.
* `appendix.tex` (`\label{lem:soln_existence_mirror_ode}`,
  lines 167–173): `lem_mirror_ode_typo_theta0_eq_thetastar_false`.

## Formalization Notes

* `appendix.tex` (`\label{lem:2nd_phase_convex}`, lines 376–394):
  requires `0 < η ≤ 1` and `ρ ≤ R / √2` in addition to `η * ρ ≤ R / √d`.
* `appendix.tex` (`\label{lem:soln_existence_mirror_ode}`,
  line 172): writes `θ(0) = θ*` where `θ(1) = θ*` is intended.
-/

public section

noncomputable section

open Filter InnerProductSpace Matrix MeasureTheory Set
open scoped BigOperators ContDiff RealInnerProductSpace

namespace Papers.arxiv_2305_14342

/-! ### Private 1D Calculus and Clipped-Newton Helpers -/

section OneDimHelpers

private def proj0 : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ := EuclideanSpace.proj (0 : Fin 1)

private lemma proj0_apply (θ : EuclideanSpace ℝ (Fin 1)) : proj0 θ = θ.ofLp 0 := rfl

private lemma proj0_single_zero : proj0 (EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) = 1 := by
  simp [proj0_apply]

private lemma norm_fin_one (v : EuclideanSpace ℝ (Fin 1)) : ‖v‖ = |v.ofLp 0| := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_one, Real.norm_eq_abs, sq_abs, Real.sqrt_sq_eq_abs]

private lemma contDiff_two_of_hasDerivAt {φ φ' φ'' : ℝ → ℝ}
    (hφ' : ∀ x : ℝ, HasDerivAt φ (φ' x) x) (hφ'' : ∀ x : ℝ, HasDerivAt φ' (φ'' x) x)
    (hcont : Continuous φ'') : ContDiff ℝ 2 φ := by
  have hdφ : Differentiable ℝ φ := fun x ↦ (hφ' x).differentiableAt
  have hdφ' : Differentiable ℝ φ' := fun x ↦ (hφ'' x).differentiableAt
  have hderiv1 : deriv φ = φ' := funext fun x ↦ (hφ' x).deriv
  have hderiv2 : deriv φ' = φ'' := funext fun x ↦ (hφ'' x).deriv
  have hc1 : ContDiff ℝ 1 φ' := contDiff_one_iff_deriv.mpr ⟨hdφ', hderiv2 ▸ hcont⟩
  rw [show (2 : ℕ∞ω) = (1 : ℕ∞ω) + 1 from rfl, contDiff_succ_iff_deriv]
  refine ⟨hdφ, fun h ↦ absurd h WithTop.coe_ne_top, ?_⟩
  simpa [hderiv1] using hc1

private lemma hasFDerivAt_comp_proj0 {φ φ' : ℝ → ℝ}
    (hφ' : ∀ x : ℝ, HasDerivAt φ (φ' x) x) (θ : EuclideanSpace ℝ (Fin 1)) :
    HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 1) ↦ φ (z.ofLp 0))
      (φ' (θ.ofLp 0) • proj0) θ := by
  convert (hφ' (θ.ofLp 0)).comp_hasFDerivAt θ proj0.hasFDerivAt using 1
  ext v
  simp [proj0_apply]

private lemma gradient_comp_proj0 {φ φ' : ℝ → ℝ}
    (hφ' : ∀ x : ℝ, HasDerivAt φ (φ' x) x) (θ : EuclideanSpace ℝ (Fin 1)) :
    gradient (fun z : EuclideanSpace ℝ (Fin 1) ↦ φ (z.ofLp 0)) θ =
      φ' (θ.ofLp 0) • EuclideanSpace.single (0 : Fin 1) 1 := by
  refine HasGradientAt.gradient ?_
  rw [hasGradientAt_iff_hasFDerivAt]
  convert hasFDerivAt_comp_proj0 hφ' θ using 1
  ext v
  rw [toDual_apply_apply, real_inner_smul_left, EuclideanSpace.inner_single_left]
  simp [proj0_apply]

private lemma hessianMat_comp_proj0 {φ φ' φ'' : ℝ → ℝ}
    (hφ' : ∀ x : ℝ, HasDerivAt φ (φ' x) x) (hφ'' : ∀ x : ℝ, HasDerivAt φ' (φ'' x) x)
    (θ : EuclideanSpace ℝ (Fin 1)) :
    Optimization.hessianMat (fun z : EuclideanSpace ℝ (Fin 1) ↦ φ (z.ofLp 0)) θ =
      Matrix.diagonal (fun _ : Fin 1 ↦ φ'' (θ.ofLp 0)) := by
  have hf1 : fderiv ℝ (fun z : EuclideanSpace ℝ (Fin 1) ↦ φ (z.ofLp 0)) =
      fun z ↦ φ' (z.ofLp 0) • proj0 :=
    funext fun z ↦ (hasFDerivAt_comp_proj0 hφ' z).fderiv
  have hf2 : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 1) ↦ φ' (z.ofLp 0) • proj0)
      ((φ'' (θ.ofLp 0) • proj0).smulRight proj0) θ :=
    (hasFDerivAt_comp_proj0 hφ'' θ).smul_const proj0
  ext i j
  rw [Fin.eq_zero i, Fin.eq_zero j, Optimization.hessianMat_apply, hf1, hf2.fderiv]
  simp [proj0_single_zero]

private lemma posDef_diagonal_fin_one {c : ℝ} (hc : 0 < c) :
    (Matrix.diagonal (fun _ : Fin 1 ↦ c)).PosDef := by
  have hsymm : (Matrix.diagonal (fun _ : Fin 1 ↦ c)).IsHermitian := by
    rw [Matrix.isHermitian_iff_isSymm]
    ext i j
    rw [Fin.eq_zero i, Fin.eq_zero j]
    simp
  refine Matrix.PosDef.of_dotProduct_mulVec_pos hsymm fun v hv ↦ ?_
  have hv0 : v 0 ≠ 0 := fun h ↦ hv (funext fun i ↦ by rw [Fin.eq_zero i]; exact h)
  rw [star_trivial, dotProduct, Fin.sum_univ_one]
  simp only [Matrix.mulVec_diagonal]
  rw [show v 0 * (c * v 0) = c * v 0 ^ 2 by ring]
  exact mul_pos hc (sq_pos_of_ne_zero hv0)

private lemma inv_diagonal_fin_one {c : ℝ} (hc : c ≠ 0) :
    (Matrix.diagonal (fun _ : Fin 1 ↦ c))⁻¹ = Matrix.diagonal (fun _ : Fin 1 ↦ c⁻¹) := by
  refine Matrix.inv_eq_right_inv ?_
  ext i j
  rw [Fin.eq_zero i, Fin.eq_zero j]
  simp [hc]

private lemma hasSophiaMinPD_of_oneDim {φ φ' φ'' : ℝ → ℝ}
    (hφ' : ∀ x : ℝ, HasDerivAt φ (φ' x) x) (hφ'' : ∀ x : ℝ, HasDerivAt φ' (φ'' x) x)
    (hcont : Continuous φ'') (h0 : φ' 0 = 0) (hpos : ∀ x : ℝ, 0 < φ'' x) :
    HasSophiaMinPD (fun z : EuclideanSpace ℝ (Fin 1) ↦ φ (z.ofLp 0)) 0 (φ'' 0) := by
  let L : EuclideanSpace ℝ (Fin 1) → ℝ := fun z ↦ φ (z.ofLp 0)
  have hc2 : ContDiff ℝ 2 L := (contDiff_two_of_hasDerivAt hφ' hφ'' hcont).comp proj0.contDiff
  have hhess : ∀ z, (Optimization.hessianMat L z).PosDef := fun z ↦ by
    rw [hessianMat_comp_proj0 hφ' hφ'' z]
    exact posDef_diagonal_fin_one (hpos (z.ofLp 0))
  have hstrict : StrictConvexOn ℝ Set.univ L :=
    Optimization.strictConvexOn_univ_of_posDef_hessianMat hc2 hhess
  have hgrad0 : gradient L 0 = 0 := by
    rw [gradient_comp_proj0 hφ' 0]
    simp [h0]
  have hmin : IsMinOn L Set.univ 0 :=
    (PaperLib.Optimization.FirstOrder.isMinOn_iff_gradient_eq_zero_of_convexOn
      hstrict.convexOn
      (fun z ↦ (hc2.differentiable (by norm_num) z).hasGradientAt) 0).mpr hgrad0
  refine ⟨hc2, hstrict, hmin, hpos 0, fun v ↦ ?_, ⟨EuclideanSpace.single 0 1, ?_, ?_⟩⟩
  · rw [hessianMat_comp_proj0 hφ' hφ'' 0, norm_fin_one, sq_abs]
    simp only [dotProduct, Matrix.mulVec_diagonal, Fin.sum_univ_one, PiLp.zero_apply]
    linarith [show v.ofLp 0 * (φ'' 0 * v.ofLp 0) = φ'' 0 * v.ofLp 0 ^ 2 by ring]
  · simp
  · rw [hessianMat_comp_proj0 hφ' hφ'' 0]
    simp [dotProduct, Matrix.mulVec_diagonal]

private lemma hasHessianMultLipschitz_of_oneDim {φ φ' φ'' : ℝ → ℝ} {R : ℝ}
    (hφ' : ∀ x : ℝ, HasDerivAt φ (φ' x) x) (hφ'' : ∀ x : ℝ, HasDerivAt φ' (φ'' x) x)
    (hR : 0 < R) (hpos : ∀ x : ℝ, 0 < φ'' x)
    (hlip : ∀ x x' : ℝ, |x - x'| ≤ R → φ'' x / φ'' x' ≤ 2) :
    HasHessianMultLipschitz (fun z : EuclideanSpace ℝ (Fin 1) ↦ φ (z.ofLp 0)) R := by
  refine ⟨hR, fun θ ↦ ?_, fun θ θ' hdist ↦ ?_⟩
  · rw [hessianMat_comp_proj0 hφ' hφ'' θ]
    exact (posDef_diagonal_fin_one (hpos (θ.ofLp 0))).isUnit
  · rw [hessianMat_comp_proj0 hφ' hφ'' θ', hessianMat_comp_proj0 hφ' hφ'' θ,
      inv_diagonal_fin_one (hpos (θ'.ofLp 0)).ne', Matrix.diagonal_mul_diagonal]
    rw [Matrix.l2_opNorm_toEuclideanCLM, Matrix.l2_opNorm_diagonal,
      pi_norm_le_iff_of_nonneg zero_le_two]
    intro i
    rw [Fin.eq_zero i, Real.norm_eq_abs, inv_mul_eq_div]
    have hpos_div : 0 ≤ φ'' (θ.ofLp 0) / φ'' (θ'.ofLp 0) :=
      div_nonneg (hpos _).le (hpos _).le
    rw [abs_of_nonneg hpos_div]
    refine hlip (θ.ofLp 0) (θ'.ofLp 0) ?_
    simpa [norm_fin_one] using hdist

private lemma clipScalar_neg_eq {z ρ : ℝ} (hρ : 0 ≤ ρ) :
    clipScalar (-z) ρ = -clipScalar z ρ := by
  rcases le_total z (-ρ) with hlo | hlo
  · rw [clipScalar_def, min_eq_right (by linarith), max_eq_left (by linarith)]
    rw [clipScalar_def, min_eq_left (by linarith), max_eq_right hlo, neg_neg]
  · rcases le_total z ρ with hhi | hhi
    · rw [clipScalar_eq_self_of_abs_le (abs_le.mpr ⟨by linarith, by linarith⟩),
        clipScalar_eq_self_of_abs_le (abs_le.mpr ⟨hlo, hhi⟩)]
    · rw [clipScalar_def, min_eq_left (by linarith), max_eq_right (by linarith)]
      rw [clipScalar_def, min_eq_right hhi, max_eq_left (by linarith)]

private lemma isSophiaConvexTrajectory_canonical {d : ℕ} {L : EuclideanSpace ℝ (Fin d) → ℝ}
    (hL : ContDiff ℝ 2 L) (η ρ : ℝ) (θ₀ : EuclideanSpace ℝ (Fin d)) :
    IsSophiaConvexTrajectory L η ρ (canonicalSophiaTrajectory L η ρ θ₀) := by
  intro t
  set θt := canonicalSophiaTrajectory L η ρ θ₀ t
  have hH : (Optimization.hessianMat L θt).IsHermitian :=
    Optimization.isHermitian_hessianMat hL.contDiffAt
  refine ⟨canonicalEigenMat (Optimization.hessianMat L θt) hH,
    canonicalEigenVals (Optimization.hessianMat L θt) hH,
    isEigenDecomp_canonical hH, ?_⟩
  change sophiaNewtonStep L η ρ
    (if h' : (Optimization.hessianMat L θt).IsHermitian then
      canonicalEigenMat (Optimization.hessianMat L θt) h' else 1) θt = _
  split_ifs
  rfl

private lemma canonicalStep_oneDim {φ φ' φ'' : ℝ → ℝ}
    (hφ' : ∀ x : ℝ, HasDerivAt φ (φ' x) x) (hφ'' : ∀ x : ℝ, HasDerivAt φ' (φ'' x) x)
    (hcont : Continuous φ'') (hpos : ∀ x : ℝ, 0 < φ'' x)
    (η ρ : ℝ) (hρ : 0 ≤ ρ) (θ₀ : EuclideanSpace ℝ (Fin 1)) :
    (canonicalSophiaTrajectory (fun z : EuclideanSpace ℝ (Fin 1) ↦ φ (z.ofLp 0))
      η ρ θ₀ 1).ofLp 0 =
      θ₀.ofLp 0 - η * clipScalar (φ' (θ₀.ofLp 0) / φ'' (θ₀.ofLp 0)) ρ := by
  let L : EuclideanSpace ℝ (Fin 1) → ℝ := fun z ↦ φ (z.ofLp 0)
  have hc2 : ContDiff ℝ 2 L := (contDiff_two_of_hasDerivAt hφ' hφ'' hcont).comp proj0.contDiff
  have hH : (Optimization.hessianMat L θ₀).IsHermitian :=
    Optimization.isHermitian_hessianMat hc2.contDiffAt
  let V := canonicalEigenMat (Optimization.hessianMat L θ₀) hH
  have hdec := isEigenDecomp_canonical hH
  have hVsq : V 0 0 * V 0 0 = 1 := by
    have h00 := congrArg (fun M : Matrix (Fin 1) (Fin 1) ℝ ↦ M 0 0) hdec.orth
    simpa [V, Matrix.mul_apply, Fin.sum_univ_one] using h00
  have hV_cases : V 0 0 = 1 ∨ V 0 0 = -1 := mul_self_eq_one_iff.mp hVsq
  have hcanon : canonicalSophiaTrajectory L η ρ θ₀ 1 = sophiaNewtonStep L η ρ V θ₀ := by
    change sophiaNewtonStep L η ρ
      (if h' : (Optimization.hessianMat L θ₀).IsHermitian then
        canonicalEigenMat (Optimization.hessianMat L θ₀) h' else 1) θ₀ = _
    split_ifs
    rfl
  have hinv_grad : ((Optimization.hessianMat L θ₀)⁻¹ *ᵥ (gradient L θ₀).ofLp) 0 =
      φ' (θ₀.ofLp 0) / φ'' (θ₀.ofLp 0) := by
    rw [hessianMat_comp_proj0 hφ' hφ'' θ₀, inv_diagonal_fin_one (hpos (θ₀.ofLp 0)).ne',
      gradient_comp_proj0 hφ' θ₀]
    simp [Matrix.mulVec_diagonal, div_eq_inv_mul]
  have hV_mul : ∀ w : Fin 1 → ℝ, (V *ᵥ w) 0 = V 0 0 * w 0 := fun w ↦ by
    simp [Matrix.mulVec, dotProduct]
  have hVt_mul : ∀ w : Fin 1 → ℝ, (Vᵀ *ᵥ w) 0 = V 0 0 * w 0 := fun w ↦ by
    simp [Matrix.mulVec, dotProduct]
  rw [hcanon, sophiaNewtonStep_def, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
  dsimp only
  rw [hVt_mul, clipVec_apply]
  dsimp only
  rw [hV_mul, hinv_grad]
  rcases hV_cases with hv | hv
  · simp [hv]
  · simp [hv, clipScalar_neg_eq hρ]

end OneDimHelpers

/-! ### Counterexample 1: Large `ρ` (`ρ > R / √2`) -/

section CounterexampleOne

private def φ₁ (x : ℝ) : ℝ := 9 * Real.log (Real.cosh (x / 3))
private def φ₁' (x : ℝ) : ℝ := 3 * Real.sinh (x / 3) / Real.cosh (x / 3)
private def φ₁'' (x : ℝ) : ℝ := (Real.cosh (x / 3))⁻¹ ^ 2

private lemma hasDerivAt_φ₁ (x : ℝ) : HasDerivAt φ₁ (φ₁' x) x := by
  have h1 : HasDerivAt (fun t : ℝ ↦ t / 3) (1 / 3) x := by
    simpa using (hasDerivAt_id x).div_const (3 : ℝ)
  have h3 := (h1.cosh.log (Real.cosh_pos _).ne').const_mul (9 : ℝ)
  have heq : (9 : ℝ) * ((Real.sinh (x / 3) * (1 / 3)) / Real.cosh (x / 3)) = φ₁' x := by
    dsimp only [φ₁']; ring
  exact heq ▸ h3

private lemma hasDerivAt_φ₁' (x : ℝ) : HasDerivAt φ₁' (φ₁'' x) x := by
  have h1 : HasDerivAt (fun t : ℝ ↦ t / 3) (1 / 3) x := by
    simpa using (hasDerivAt_id x).div_const (3 : ℝ)
  have hd := (h1.sinh.div h1.cosh (Real.cosh_pos _).ne').const_mul (3 : ℝ)
  have hfn : (fun t : ℝ ↦ 3 * (Real.sinh (t / 3) / Real.cosh (t / 3))) = φ₁' := by
    ext t; dsimp only [φ₁']; ring
  have hder : 3 * (((Real.cosh (x / 3) * (1 / 3)) * Real.cosh (x / 3) -
      Real.sinh (x / 3) * (Real.sinh (x / 3) * (1 / 3))) / Real.cosh (x / 3) ^ 2) = φ₁'' x := by
    have hcs := Real.cosh_sq_sub_sinh_sq (x / 3)
    have hne : Real.cosh (x / 3) ≠ 0 := (Real.cosh_pos _).ne'
    dsimp only [φ₁'']; field_simp [hne]; linarith
  exact hfn ▸ hder ▸ hd

private lemma continuous_φ₁'' : Continuous φ₁'' :=
  ((Real.continuous_cosh.comp (continuous_id.div_const 3)).inv₀
    fun _ ↦ (Real.cosh_pos _).ne').pow 2

private lemma cosh_div_cosh_le_exp_abs (u v : ℝ) :
    Real.cosh u / Real.cosh v ≤ Real.exp |u - v| := by
  rw [div_le_iff₀ (Real.cosh_pos v), Real.cosh_eq, Real.cosh_eq]
  have h1 : Real.exp u ≤ Real.exp |u - v| * Real.exp v := by
    rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by linarith [le_abs_self (u - v)])
  have h2 : Real.exp (-u) ≤ Real.exp |u - v| * Real.exp (-v) := by
    rw [← Real.exp_add]
    exact Real.exp_le_exp.mpr (by linarith [abs_sub_comm u v, le_abs_self (v - u)])
  linarith

private lemma exp_two_thirds_lt_two : Real.exp ((2 : ℝ) / 3) < 2 := by
  have hpow : (Real.exp ((2 : ℝ) / 3)) ^ 3 < (2 : ℝ) ^ 3 := by
    rw [← Real.exp_nat_mul, show ((3 : ℕ) : ℝ) * ((2 : ℝ) / 3) = 2 by norm_num]
    rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add, ← sq]
    have hexp := Real.exp_one_lt_d9
    have hexp0 : 0 < Real.exp 1 := Real.exp_pos 1
    nlinarith
  exact (pow_lt_pow_iff_left₀ (Real.exp_pos _).le (by norm_num) (by norm_num : 3 ≠ 0)).mp hpow

/-- One-dimensional smooth strictly convex counterexample when the clipping bound `ρ ≤ R / √2` is
omitted from the second-phase contraction condition: for `L(θ) = 9 log(cosh(θ₀ / 3))` on `ℝ¹`,
`μ = 1`, `R = 1`, `η = 1 / 1000`, `ρ = 1000` (so `0 < η ≤ 1` and `η * ρ ≤ R / √1`), and
`θ₀ = 10000`, we have `L(θ₀) - L(0) ≤ μ ρ² / 8`, yet both the unclipped-step identity and the
single-step loss contraction factor `1 - η(1 - η)` fail at the first step. -/
theorem lem_2nd_phase_counterexample_rho_large :
    let L : EuclideanSpace ℝ (Fin 1) → ℝ := fun θ ↦ 9 * Real.log (Real.cosh (θ.ofLp 0 / 3))
    let μ : ℝ := 1
    let R : ℝ := 1
    let η : ℝ := 1 / 1000
    let ρ : ℝ := 1000
    let θ : ℕ → EuclideanSpace ℝ (Fin 1) :=
      canonicalSophiaTrajectory L η ρ (WithLp.toLp 2 ![10000])
    0 < η ∧ η ≤ 1 ∧ 0 < ρ ∧ η * ρ ≤ R / Real.sqrt 1 ∧
      HasSophiaMinPD L 0 μ ∧ HasHessianMultLipschitz L R ∧
      IsSophiaConvexTrajectory L η ρ θ ∧
      L (θ 0) - L 0 ≤ μ * ρ ^ 2 / 8 ∧
      θ 1 ≠ θ 0 - η • WithLp.toLp 2
        ((Optimization.hessianMat L (θ 0))⁻¹ *ᵥ (gradient L (θ 0)).ofLp) ∧
      ¬ (L (θ 1) - L 0 ≤ (1 - η * (1 - η)) ^ 1 * (L (θ 0) - L 0)) := by
  intro L μ R η ρ θ
  have hL_eq : L = fun z : EuclideanSpace ℝ (Fin 1) ↦ φ₁ (z.ofLp 0) := rfl
  have hφ0 : φ₁' 0 = 0 := by norm_num [φ₁']
  have hφ''_pos : ∀ x : ℝ, 0 < φ₁'' x := fun x ↦ sq_pos_of_pos (inv_pos.mpr (Real.cosh_pos _))
  have hminPD : HasSophiaMinPD L 0 μ := by
    simpa [L, φ₁, φ₁'', μ] using
      hasSophiaMinPD_of_oneDim hasDerivAt_φ₁ hasDerivAt_φ₁' continuous_φ₁'' hφ0 hφ''_pos
  have hmultLip : HasHessianMultLipschitz L R := by
    refine hasHessianMultLipschitz_of_oneDim hasDerivAt_φ₁ hasDerivAt_φ₁' one_pos hφ''_pos
      fun x x' hxx' ↦ ?_
    have hdiv : φ₁'' x / φ₁'' x' = (Real.cosh (x' / 3) / Real.cosh (x / 3)) ^ 2 := by
      simp only [φ₁'']; field_simp [(Real.cosh_pos _).ne']
    rw [hdiv]
    have hsq : (Real.cosh (x' / 3) / Real.cosh (x / 3)) ^ 2 ≤ (Real.exp |x' / 3 - x / 3|) ^ 2 :=
      pow_le_pow_left₀ (div_nonneg (Real.cosh_pos _).le (Real.cosh_pos _).le)
        (cosh_div_cosh_le_exp_abs (x' / 3) (x / 3)) 2
    have hexp_bound : (Real.exp |x' / 3 - x / 3|) ^ 2 ≤ Real.exp ((2 : ℝ) / 3) := by
      rw [← Real.exp_nat_mul]
      refine Real.exp_le_exp.mpr ?_
      have habs : |x' - x| ≤ 1 := by simpa [abs_sub_comm, R] using hxx'
      have hscaled : |x' / 3 - x / 3| = |x' - x| / 3 := by
        rw [show x' / 3 - x / 3 = (x' - x) / 3 by ring, abs_div]; norm_num
      rw [hscaled]; norm_num; linarith
    exact le_trans hsq (le_trans hexp_bound exp_two_thirds_lt_two.le)
  have htraj : IsSophiaConvexTrajectory L η ρ θ :=
    isSophiaConvexTrajectory_canonical hminPD.contDiff η ρ _
  have hL0 : L 0 = 0 := by simp [L]
  have hθ0_coord : (θ 0).ofLp 0 = 10000 := rfl
  have hL_θ0_le : L (θ 0) - L 0 ≤ μ * ρ ^ 2 / 8 := by
    rw [hL0, sub_zero]
    have hcosh_le : Real.cosh (10000 / 3 : ℝ) ≤ Real.exp (10000 / 3 : ℝ) := by
      rw [Real.cosh_eq]
      linarith [Real.exp_le_exp.mpr (by norm_num : -(10000 / 3 : ℝ) ≤ 10000 / 3)]
    have hlog_le : Real.log (Real.cosh (10000 / 3 : ℝ)) ≤ 10000 / 3 :=
      (Real.log_le_log (Real.cosh_pos _) hcosh_le).trans_eq (Real.log_exp _)
    have hLval : L (θ 0) = 9 * Real.log (Real.cosh (10000 / 3 : ℝ)) := by simp [L, hθ0_coord]
    rw [hLval]; norm_num [μ, ρ]; linarith
  have hu0_gt : ρ < φ₁' 10000 / φ₁'' 10000 := by
    have heq : φ₁' 10000 / φ₁'' 10000 =
        (3 / 4 : ℝ) * (Real.exp (20000 / 3 : ℝ) - Real.exp (-(20000 / 3 : ℝ))) := by
      have hne : Real.cosh (10000 / 3 : ℝ) ≠ 0 := (Real.cosh_pos _).ne'
      simp only [φ₁', φ₁'', Real.sinh_eq, Real.cosh_eq]
      rw [div_eq_mul_inv, inv_pow, inv_inv]
      have hexp1 : Real.exp (10000 / 3 : ℝ) * Real.exp (10000 / 3 : ℝ) =
          Real.exp (20000 / 3 : ℝ) := by rw [← Real.exp_add]; norm_num
      have hexp2 : Real.exp (-(10000 / 3 : ℝ)) * Real.exp (-(10000 / 3 : ℝ)) =
          Real.exp (-(20000 / 3 : ℝ)) := by rw [← Real.exp_add]; norm_num
      field_simp [hne]; nlinarith [hexp1, hexp2]
    have hexp_hi : (20000 / 3 : ℝ) + 1 ≤ Real.exp (20000 / 3 : ℝ) := Real.add_one_le_exp _
    have hexp_lo : Real.exp (-(20000 / 3 : ℝ)) ≤ 1 := Real.exp_le_one_iff.mpr (by norm_num)
    rw [heq]; norm_num [ρ]; linarith
  have hθ1_coord : (θ 1).ofLp 0 = 9999 := by
    have hstep := canonicalStep_oneDim hasDerivAt_φ₁ hasDerivAt_φ₁' continuous_φ₁'' hφ''_pos
      η ρ (by norm_num [ρ]) (WithLp.toLp 2 ![10000])
    have hclip : clipScalar (φ₁' 10000 / φ₁'' 10000) ρ = ρ := by
      rw [clipScalar_def, min_eq_right hu0_gt.le, max_eq_left (by norm_num [ρ])]
    change (canonicalSophiaTrajectory (fun z ↦ φ₁ (z.ofLp 0)) η ρ
      (WithLp.toLp 2 ![10000]) 1).ofLp 0 = 9999
    rw [hstep]; norm_num [hclip, η, ρ]
  have hclaim1 : θ 1 ≠ θ 0 - η • WithLp.toLp 2
      ((Optimization.hessianMat L (θ 0))⁻¹ *ᵥ (gradient L (θ 0)).ofLp) := by
    intro heq
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v.ofLp 0) heq
    have hinv : ((Optimization.hessianMat L (θ 0))⁻¹ *ᵥ (gradient L (θ 0)).ofLp) 0 =
        φ₁' 10000 / φ₁'' 10000 := by
      rw [hL_eq, hessianMat_comp_proj0 hasDerivAt_φ₁ hasDerivAt_φ₁' (θ 0),
        inv_diagonal_fin_one (hφ''_pos _).ne', gradient_comp_proj0 hasDerivAt_φ₁ (θ 0)]
      simp [hθ0_coord, Matrix.mulVec_diagonal, div_eq_inv_mul]
    rw [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul] at h0
    dsimp only at h0
    rw [hθ1_coord, hθ0_coord, hinv] at h0
    norm_num [η] at h0; norm_num [ρ] at hu0_gt; linarith
  have hclaim2 : ¬ (L (θ 1) - L 0 ≤ (1 - η * (1 - η)) ^ 1 * (L (θ 0) - L 0)) := by
    rw [hL0, sub_zero, sub_zero, pow_one]
    have hdrop : L (θ 0) - L (θ 1) ≤ 3 := by
      have hdiv := cosh_div_cosh_le_exp_abs (10000 / 3 : ℝ) (9999 / 3 : ℝ)
      have hlog_div : Real.log (Real.cosh (10000 / 3 : ℝ)) -
          Real.log (Real.cosh (9999 / 3 : ℝ)) ≤ 1 / 3 := by
        rw [← Real.log_div (Real.cosh_pos _).ne' (Real.cosh_pos _).ne']
        calc Real.log (Real.cosh (10000 / 3 : ℝ) / Real.cosh (9999 / 3 : ℝ))
            ≤ Real.log (Real.exp |(10000 / 3 : ℝ) - 9999 / 3|) :=
              Real.log_le_log (div_pos (Real.cosh_pos _) (Real.cosh_pos _)) hdiv
          _ = |(10000 / 3 : ℝ) - 9999 / 3| := Real.log_exp _
          _ = 1 / 3 := by norm_num
      simp only [L, hθ0_coord, hθ1_coord]; linarith
    have hL_big : 29991 < L (θ 0) := by
      have hcosh_gt : Real.exp (10000 / 3 : ℝ) / 2 < Real.cosh (10000 / 3 : ℝ) := by
        rw [Real.cosh_eq]; linarith [Real.exp_pos (-(10000 / 3 : ℝ))]
      have hlog_gt : 10000 / 3 - Real.log 2 < Real.log (Real.cosh (10000 / 3 : ℝ)) := by
        have hlt := Real.log_lt_log (div_pos (Real.exp_pos _) zero_lt_two) hcosh_gt
        rwa [Real.log_div (Real.exp_pos _).ne' two_ne_zero, Real.log_exp] at hlt
      have hlog2 : Real.log 2 < 1 :=
        (Real.log_exp 1) ▸ Real.log_lt_log zero_lt_two Real.exp_one_gt_two
      simp only [L, hθ0_coord]; linarith
    intro hle; norm_num [η] at hle; linarith
  refine ⟨by norm_num [η], by norm_num [η], by norm_num [ρ], by norm_num [η, ρ, R],
    hminPD, hmultLip, htraj, hL_θ0_le, hclaim1, hclaim2⟩

end CounterexampleOne

/-! ### Counterexample 2: Large Step Size (`η > 1` with `ρ ≤ R / √2`) -/

section CounterexampleTwo

private def δ₂ : ℝ := 1 / 1000
private def g₂ (s : ℝ) : ℝ := (3 / 2 : ℝ) * s - (1 / 2 : ℝ) * (Real.sqrt (s ^ 2 + δ₂ ^ 2) - δ₂)
private def g₂' (s : ℝ) : ℝ := (3 / 2 : ℝ) - (1 / 2 : ℝ) * s / Real.sqrt (s ^ 2 + δ₂ ^ 2)
private def φ₂ (x : ℝ) : ℝ := ∫ s in (0 : ℝ)..x, g₂ s

private lemma δ₂_pos : 0 < δ₂ := by norm_num [δ₂]

private lemma sqrt_sq_add_δ₂_sq_pos (x : ℝ) : 0 < Real.sqrt (x ^ 2 + δ₂ ^ 2) :=
  Real.sqrt_pos.mpr (add_pos_of_nonneg_of_pos (sq_nonneg x) (sq_pos_of_pos δ₂_pos))

private lemma continuous_g₂ : Continuous g₂ := by unfold g₂; fun_prop

private lemma continuous_g₂' : Continuous g₂' := by
  unfold g₂'
  exact continuous_const.sub ((continuous_const.mul continuous_id).div (by fun_prop)
    fun x ↦ (sqrt_sq_add_δ₂_sq_pos x).ne')

private lemma hasDerivAt_φ₂ (x : ℝ) : HasDerivAt φ₂ (g₂ x) x :=
  (continuous_g₂.integral_hasStrictDerivAt 0 x).hasDerivAt

private lemma hasDerivAt_g₂ (x : ℝ) : HasDerivAt g₂ (g₂' x) x := by
  have h1 : HasDerivAt (fun s : ℝ ↦ s ^ 2 + δ₂ ^ 2) (2 * x) x := by
    simpa using (hasDerivAt_pow 2 x).add_const (δ₂ ^ 2)
  have hpos : x ^ 2 + δ₂ ^ 2 ≠ 0 :=
    (add_pos_of_nonneg_of_pos (sq_nonneg x) (sq_pos_of_pos δ₂_pos)).ne'
  have h2 := (h1.sqrt hpos).sub_const δ₂
  have h3 : HasDerivAt (fun s : ℝ ↦ (3 / 2 : ℝ) * s) (3 / 2 : ℝ) x := by
    simpa using (hasDerivAt_id x).const_mul (3 / 2 : ℝ)
  have heq : (3 / 2 : ℝ) - (1 / 2 : ℝ) * ((2 * x) / (2 * Real.sqrt (x ^ 2 + δ₂ ^ 2))) =
      g₂' x := by
    have hsq : Real.sqrt (x ^ 2 + δ₂ ^ 2) ≠ 0 := (sqrt_sq_add_δ₂_sq_pos x).ne'
    dsimp only [g₂']; field_simp [hsq]
  exact heq ▸ h3.sub (h2.const_mul (1 / 2 : ℝ))

private lemma g₂'_gt_one_and_lt_two (x : ℝ) : 1 < g₂' x ∧ g₂' x < 2 := by
  have hsq : Real.sqrt (x ^ 2) < Real.sqrt (x ^ 2 + δ₂ ^ 2) :=
    Real.sqrt_lt_sqrt (sq_nonneg x) (lt_add_of_pos_right _ (sq_pos_of_pos δ₂_pos))
  rw [Real.sqrt_sq_eq_abs] at hsq
  have hpos := sqrt_sq_add_δ₂_sq_pos x
  have habs : |x / Real.sqrt (x ^ 2 + δ₂ ^ 2)| < 1 := by
    rw [abs_div, abs_of_pos hpos, div_lt_one hpos]; exact hsq
  rcases abs_lt.mp habs with ⟨hlo, hhi⟩
  simp only [g₂', mul_div_assoc]
  exact ⟨by linarith, by linarith⟩

private lemma integral_linear_eq {a b m c : ℝ} :
    ∫ s in a..b, (m * s + c) = ((m / 2) * b ^ 2 + c * b) - ((m / 2) * a ^ 2 + c * a) := by
  have hd : ∀ s ∈ Set.uIcc a b,
      HasDerivAt (fun x : ℝ ↦ (m / 2) * x ^ 2 + c * x) (m * s + c) s := fun s _ ↦ by
    have h1 : HasDerivAt (fun x : ℝ ↦ (m / 2) * x ^ 2) (m * s) s := by
      have heq : (m / 2) * ((2 : ℕ) * s ^ (2 - 1)) = m * s := by norm_num; ring
      exact heq ▸ (hasDerivAt_pow 2 s).const_mul (m / 2)
    have h2 : HasDerivAt (fun x : ℝ ↦ c * x) c s := by
      simpa using (hasDerivAt_id s).const_mul c
    exact h1.add h2
  have hcont : Continuous fun s : ℝ ↦ m * s + c :=
    (continuous_const.mul continuous_id).add continuous_const
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hcont.intervalIntegrable a b)

/-- One-dimensional smooth strictly convex counterexample when `η ≤ 1` is omitted from the
second-phase contraction condition even though `ρ ≤ R / √2` holds: for
`L₂(θ) = ∫₀^{θ₀} ((3/2)s - (1/2)(√(s² + (1/1000)²) - 1/1000)) ds` on `ℝ¹`, `μ = 3 / 2`, `R = 10`,
`ρ = 1 / 2` (so `ρ ≤ R / √2`), `η = 4` (so `η * ρ = 2 ≤ R / √1`), and `θ₀ = 1 / 10`, we have
`L₂(θ₀) - L₂(0) ≤ μ ρ² / 8`, yet the loss contraction bound with factor `1 - η(1 - η)` fails at
`t = 1`. -/
theorem lem_2nd_phase_counterexample_eta_gt_one :
    let L : EuclideanSpace ℝ (Fin 1) → ℝ := fun θ ↦
      ∫ s in (0 : ℝ)..(θ.ofLp 0),
        ((3 / 2 : ℝ) * s - (1 / 2 : ℝ) * (Real.sqrt (s ^ 2 + (1 / 1000 : ℝ) ^ 2) - 1 / 1000))
    let μ : ℝ := 3 / 2
    let R : ℝ := 10
    let η : ℝ := 4
    let ρ : ℝ := 1 / 2
    let θ : ℕ → EuclideanSpace ℝ (Fin 1) :=
      canonicalSophiaTrajectory L η ρ (WithLp.toLp 2 ![1 / 10])
    0 < η ∧ 0 < ρ ∧ ρ ≤ R / Real.sqrt 2 ∧ η * ρ ≤ R / Real.sqrt 1 ∧
      HasSophiaMinPD L 0 μ ∧ HasHessianMultLipschitz L R ∧
      IsSophiaConvexTrajectory L η ρ θ ∧
      L (θ 0) - L 0 ≤ μ * ρ ^ 2 / 8 ∧
      ¬ (L (θ 1) - L 0 ≤ (1 - η * (1 - η)) ^ 1 * (L (θ 0) - L 0)) := by
  intro L μ R η ρ θ
  have hρ_le : ρ ≤ R / Real.sqrt 2 := by
    have hsqrt2 : Real.sqrt 2 < 2 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
    have hdiv : R / 2 < R / Real.sqrt 2 :=
      div_lt_div_of_pos_left (by norm_num [R]) (Real.sqrt_pos.mpr (by norm_num)) hsqrt2
    linarith [show ρ ≤ R / 2 by norm_num [ρ, R]]
  have hL_eq : L = fun z : EuclideanSpace ℝ (Fin 1) ↦ φ₂ (z.ofLp 0) := rfl
  have hg0 : g₂ 0 = 0 := by
    dsimp only [g₂]; rw [show (0 : ℝ) ^ 2 + δ₂ ^ 2 = δ₂ ^ 2 by ring, Real.sqrt_sq δ₂_pos.le]; ring
  have hg'0 : g₂' 0 = μ := by norm_num [g₂', μ]
  have hg'_pos : ∀ x : ℝ, 0 < g₂' x := fun x ↦ by linarith [(g₂'_gt_one_and_lt_two x).1]
  have hminPD : HasSophiaMinPD L 0 μ := by
    rw [hL_eq, ← hg'0]
    exact hasSophiaMinPD_of_oneDim hasDerivAt_φ₂ hasDerivAt_g₂ continuous_g₂' hg0 hg'_pos
  have hmultLip : HasHessianMultLipschitz L R := by
    rw [hL_eq]
    refine hasHessianMultLipschitz_of_oneDim hasDerivAt_φ₂ hasDerivAt_g₂
      (by norm_num [R]) hg'_pos fun x x' _ ↦ ?_
    have hx := g₂'_gt_one_and_lt_two x; have hx' := g₂'_gt_one_and_lt_two x'
    exact (div_le_iff₀ (by linarith [hx'.1])).mpr (by linarith [hx.2, hx'.1])
  have htraj : IsSophiaConvexTrajectory L η ρ θ :=
    isSophiaConvexTrajectory_canonical hminPD.contDiff η ρ _
  have hL0 : L 0 = 0 := by simp [L]
  have hθ0_coord : (θ 0).ofLp 0 = 1 / 10 := rfl
  have hφ₂_upper : φ₂ (1 / 10 : ℝ) ≤ 101 / 20000 := by
    have hmono : ∫ s in (0 : ℝ)..(1 / 10 : ℝ), g₂ s ≤
        ∫ s in (0 : ℝ)..(1 / 10 : ℝ), (1 * s + δ₂ / 2) := by
      refine intervalIntegral.integral_mono_on (by norm_num)
        (continuous_g₂.intervalIntegrable _ _)
        (((continuous_const.mul continuous_id).add continuous_const).intervalIntegrable _ _)
        fun s hs ↦ ?_
      have hsqrt_ge : s ≤ Real.sqrt (s ^ 2 + δ₂ ^ 2) :=
        Real.le_sqrt_of_sq_le (le_add_of_nonneg_right (sq_nonneg δ₂))
      simp only [g₂]; linarith [hs.1]
    have hmono' :=
      hmono.trans_eq (integral_linear_eq (a := 0) (b := 1 / 10) (m := 1) (c := δ₂ / 2))
    norm_num [δ₂] at hmono'; exact hmono'
  have hL_θ0_le : L (θ 0) - L 0 ≤ μ * ρ ^ 2 / 8 := by
    rw [hL0, sub_zero, hL_eq]; dsimp only; rw [hθ0_coord]; norm_num [μ, ρ] at *; linarith
  have hsqrt_at : Real.sqrt ((1 / 10 : ℝ) ^ 2 + δ₂ ^ 2) < 1001 / 10000 :=
    (Real.sqrt_lt' (by norm_num)).mpr (by norm_num [δ₂])
  have hg_at_gt : 2009 / 20000 < g₂ (1 / 10 : ℝ) := by dsimp only [g₂, δ₂] at *; linarith
  have hg_at_le : g₂ (1 / 10 : ℝ) ≤ 3 / 20 := by
    have hge : δ₂ ≤ Real.sqrt ((1 / 10 : ℝ) ^ 2 + δ₂ ^ 2) :=
      Real.le_sqrt_of_sq_le (le_add_of_nonneg_left (sq_nonneg _))
    simp only [g₂]; linarith
  have hg'_at_lt : g₂' (1 / 10 : ℝ) < 2003 / 2002 := by
    have hdiv : (1 / 10 : ℝ) / (1001 / 10000) <
        (1 / 10 : ℝ) / Real.sqrt ((1 / 10 : ℝ) ^ 2 + δ₂ ^ 2) :=
      div_lt_div_of_pos_left (by norm_num) (sqrt_sq_add_δ₂_sq_pos _) hsqrt_at
    simp only [g₂', mul_div_assoc]; linarith
  have hg'_at_gt1 : 1 < g₂' (1 / 10 : ℝ) := (g₂'_gt_one_and_lt_two _).1
  have hu0_gt : 1 / 10 < g₂ (1 / 10 : ℝ) / g₂' (1 / 10 : ℝ) := by
    rw [lt_div_iff₀ (by linarith)]; linarith
  have hu0_le : |g₂ (1 / 10 : ℝ) / g₂' (1 / 10 : ℝ)| ≤ ρ := by
    rw [abs_of_nonneg (div_nonneg (by linarith) (by linarith)), div_le_iff₀ (by linarith)]
    norm_num [ρ] at *; linarith
  have hθ1_lt : (θ 1).ofLp 0 < -3 / 10 := by
    have hstep := canonicalStep_oneDim hasDerivAt_φ₂ hasDerivAt_g₂ continuous_g₂' hg'_pos
      η ρ (by norm_num [ρ]) (WithLp.toLp 2 ![1 / 10])
    have hclip : clipScalar (g₂ (1 / 10 : ℝ) / g₂' (1 / 10 : ℝ)) ρ =
        g₂ (1 / 10 : ℝ) / g₂' (1 / 10 : ℝ) := clipScalar_eq_self_of_abs_le hu0_le
    have h10 : (WithLp.toLp 2 (![1 / 10] : Fin 1 → ℝ)).ofLp 0 = 1 / 10 := rfl
    have hθ1_eq : (θ 1).ofLp 0 = 1 / 10 - 4 * (g₂ (1 / 10 : ℝ) / g₂' (1 / 10 : ℝ)) := by
      change (canonicalSophiaTrajectory (fun z ↦ φ₂ (z.ofLp 0)) η ρ
        (WithLp.toLp 2 ![1 / 10]) 1).ofLp 0 = _
      rw [hstep, h10, hclip]
    rw [hθ1_eq]; linarith
  have hφ₂_x1_ge : 1797 / 20000 ≤ φ₂ ((θ 1).ofLp 0) := by
    set x₁ := (θ 1).ofLp 0
    have hnonneg : ∀ s : ℝ, s ≤ 0 → 0 ≤ -g₂ s := fun s hs ↦ by
      have hge : δ₂ ≤ Real.sqrt (s ^ 2 + δ₂ ^ 2) :=
        Real.le_sqrt_of_sq_le (le_add_of_nonneg_left (sq_nonneg s))
      simp only [g₂]; linarith
    have hlower : ∀ s : ℝ, s ≤ 0 → (-2 : ℝ) * s + -(δ₂ / 2) ≤ -g₂ s := fun s hs ↦ by
      have hge : -s ≤ Real.sqrt (s ^ 2 + δ₂ ^ 2) :=
        Real.le_sqrt_of_sq_le (by nlinarith [sq_nonneg δ₂])
      simp only [g₂]; linarith
    have hsplit : φ₂ x₁ = (∫ s in x₁..(-3 / 10 : ℝ), -g₂ s) +
        ∫ s in (-3 / 10 : ℝ)..0, -g₂ s := by
      rw [φ₂, intervalIntegral.integral_symm, ← intervalIntegral.integral_neg]
      exact (intervalIntegral.integral_add_adjacent_intervals
        (continuous_g₂.neg.intervalIntegrable _ _)
        (continuous_g₂.neg.intervalIntegrable _ _)).symm
    have htail : 0 ≤ ∫ s in x₁..(-3 / 10 : ℝ), -g₂ s :=
      intervalIntegral.integral_nonneg hθ1_lt.le fun s hs ↦ hnonneg s (by linarith [hs.2])
    have hhead : 1797 / 20000 ≤ ∫ s in (-3 / 10 : ℝ)..0, -g₂ s := by
      have hmono : ∫ s in (-3 / 10 : ℝ)..0, ((-2 : ℝ) * s + -(δ₂ / 2)) ≤
          ∫ s in (-3 / 10 : ℝ)..0, -g₂ s :=
        intervalIntegral.integral_mono_on (by norm_num)
          (((continuous_const.mul continuous_id).add continuous_const).intervalIntegrable _ _)
          (continuous_g₂.neg.intervalIntegrable _ _) fun s hs ↦ hlower s hs.2
      have hint : (1797 / 20000 : ℝ) =
          ∫ s in (-3 / 10 : ℝ)..0, ((-2 : ℝ) * s + -(δ₂ / 2)) := by
        rw [integral_linear_eq]
        norm_num [δ₂]
      exact hint.trans_le hmono
    linarith
  have hclaim2 : ¬ (L (θ 1) - L 0 ≤ (1 - η * (1 - η)) ^ 1 * (L (θ 0) - L 0)) := by
    rw [hL0, sub_zero, sub_zero, pow_one, hL_eq]; dsimp only; rw [hθ0_coord]
    norm_num [η]; linarith [hφ₂_x1_ge, hφ₂_upper]
  refine ⟨by norm_num [η], by norm_num [ρ], hρ_le, by norm_num [η, ρ, R],
    hminPD, hmultLip, htraj, hL_θ0_le, hclaim2⟩

end CounterexampleTwo

/-! ### Counterexample 3: Mirror ODE Endpoint Typo `θ(0) = θ*` vs. `θ(1) = θ*` -/

section MirrorODETypo

/-- On `L(θ) = (1 / 2) θ₀²` on `EuclideanSpace ℝ (Fin 1)` (`μ = 1`, `R = 1`, `θ* = 0`), all
standing assumptions `HasSophiaMinPD` and `HasHessianMultLipschitz` hold, yet for `θ = 1` no curve
`x : ℝ → EuclideanSpace ℝ (Fin 1)` can satisfy both the initial condition `x 0 = θ` and the literal
typographical condition `x 0 = θ*` (confirming `x 1 = θ*` is required). -/
theorem lem_mirror_ode_typo_theta0_eq_thetastar_false :
    let L : EuclideanSpace ℝ (Fin 1) → ℝ := fun z ↦ (1 / 2 : ℝ) * (z.ofLp 0) ^ 2
    let θ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![1]
    HasSophiaMinPD L 0 1 ∧ HasHessianMultLipschitz L 1 ∧
      ¬ ∃ x : ℝ → EuclideanSpace ℝ (Fin 1), x 0 = θ ∧ x 0 = 0 := by
  intro L θ
  have hd1 : ∀ s : ℝ, HasDerivAt (fun u : ℝ ↦ (1 / 2 : ℝ) * u ^ 2) s s := fun s ↦ by
    simpa using (hasDerivAt_pow 2 s).const_mul (1 / 2 : ℝ)
  have hd2 : ∀ s : ℝ, HasDerivAt (fun u : ℝ ↦ u) 1 s := hasDerivAt_id
  have hminPD : HasSophiaMinPD L 0 1 :=
    hasSophiaMinPD_of_oneDim hd1 hd2 continuous_const rfl (fun _ ↦ one_pos)
  have hmultLip : HasHessianMultLipschitz L 1 :=
    hasHessianMultLipschitz_of_oneDim hd1 hd2 one_pos (fun _ ↦ one_pos)
      (fun _ _ _ ↦ by norm_num)
  refine ⟨hminPD, hmultLip, ?_⟩
  rintro ⟨x, hxθ, hx0⟩
  have h := congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v.ofLp 0) (hxθ.symm.trans hx0)
  simp [θ] at h

end MirrorODETypo

end Papers.arxiv_2305_14342
