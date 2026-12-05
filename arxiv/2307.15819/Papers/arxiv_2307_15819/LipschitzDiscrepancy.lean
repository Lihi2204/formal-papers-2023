module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alessandro Duca, Eugenio Pozzoli,
   "Small-Time Controllability for the Nonlinear Schrödinger Equation on \(\mathbb{R}^N\) via
   Bilinear Electromagnetic Fields", arXiv:2307.15819v2, https://arxiv.org/abs/2307.15819v2, DOI:
   https://doi.org/10.1137/23m1590305. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2307_15819.WellPosedness

import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Distribution.SchwartzSpace.Fourier
import TauCeti.Analysis.Fourier.LpSpace

/-!
# Refutation of Data-Independent Lipschitz Stability in Proposition 2.1

Proves under standard Lean axioms (`[propext, Classical.choice, Quot.sound]`) that Proposition 2.1
(`prop:well`, `revised_ale_2.tex:299-303`) admits no data-independent Lipschitz constant `C`, via
the 1D focusing cubic soliton family `\psi_c(t, x) = e^{i c^2 t} \sqrt{2} c \mathrm{sech}(c x)`.
-/

public section
noncomputable section

open MeasureTheory Set Filter TopologicalSpace
open scoped SchwartzMap FourierTransform BesselPotentialSpace NNReal Topology
  RealInnerProductSpace LineDeriv Laplacian

namespace Papers.arxiv_2307_15819

/-! ### 1. Hyperbolic Secant as a Schwartz Function -/

private theorem inv_cosh_pos (x : ℝ) : 0 < (Real.cosh x)⁻¹ := inv_pos.mpr (Real.cosh_pos x)

private theorem tanh_sq_add_inv_cosh_sq (x : ℝ) : Real.tanh x ^ 2 + (Real.cosh x)⁻¹ ^ 2 = 1 := by
  rw [Real.tanh_eq_sinh_div_cosh]; have hne := (Real.cosh_pos x).ne'
  field_simp; linarith [Real.cosh_sq_sub_sinh_sq x]

private theorem abs_tanh_le_one (x : ℝ) : |Real.tanh x| ≤ 1 := (sq_le_one_iff_abs_le_one _).mp
  (by linarith [tanh_sq_add_inv_cosh_sq x, sq_nonneg (Real.cosh x)⁻¹])

private theorem abs_pow_mul_inv_cosh_le (k : ℕ) (y : ℝ) :
    |y| ^ k * (Real.cosh y)⁻¹ ≤ 2 * (k.factorial : ℝ) := by
  have hcosh : (Real.cosh y)⁻¹ ≤ 2 * Real.exp (-|y|) := (inv_anti₀ (by positivity)
    (by rw [← Real.cosh_abs, Real.cosh_eq]; linarith [(Real.exp_pos (-|y|)).le] :
      Real.exp |y| / 2 ≤ Real.cosh y)).trans_eq (by rw [Real.exp_neg]; ring)
  have h1 : |y| ^ k * Real.exp (-|y|) ≤ (k.factorial : ℝ) := by
    rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos |y|), mul_comm]
    exact (div_le_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos k))).mp
      (Real.pow_div_factorial_le_exp |y| (abs_nonneg y) k)
  linarith [mul_le_mul_of_nonneg_left hcosh (pow_nonneg (abs_nonneg y) k)]

private theorem hasDerivAt_inv_cosh (x : ℝ) : HasDerivAt (fun t : ℝ ↦ (Real.cosh t)⁻¹)
    (-(Real.cosh x)⁻¹ * Real.tanh x) x := ((Real.hasDerivAt_cosh x).inv
  (Real.cosh_pos x).ne').congr_deriv (by rw [Real.tanh_eq_sinh_div_cosh]; ring)

private theorem hasDerivAt_tanh (x : ℝ) : HasDerivAt Real.tanh ((Real.cosh x)⁻¹ ^ 2) x := by
  rw [show Real.tanh = fun t ↦ Real.sinh t / Real.cosh t from funext Real.tanh_eq_sinh_div_cosh]
  exact ((Real.hasDerivAt_sinh x).div (Real.hasDerivAt_cosh x) (Real.cosh_pos x).ne').congr_deriv
    (by field_simp; linarith [Real.cosh_sq_sub_sinh_sq x])

private theorem contDiff_inv_cosh {m : WithTop ℕ∞} : ContDiff ℝ m (fun x : ℝ ↦ (Real.cosh x)⁻¹) :=
  (Real.contDiff_cosh (n := m)).inv fun x ↦ (Real.cosh_pos x).ne'

private theorem contDiff_tanh {m : WithTop ℕ∞} : ContDiff ℝ m Real.tanh :=
  (show Real.tanh = fun t ↦ Real.sinh t / Real.cosh t from funext Real.tanh_eq_sinh_div_cosh) ▸
    (Real.contDiff_sinh (n := m)).div (Real.contDiff_cosh (n := m)) fun x ↦ (Real.cosh_pos x).ne'

private def sechTanh (a b : ℕ) (t : ℝ) : ℝ := (Real.cosh t)⁻¹ ^ (a + 1) * Real.tanh t ^ b

private theorem deriv_sechTanh (a b : ℕ) : deriv (sechTanh a b) =
    (fun t : ℝ ↦ -((a + 1 : ℕ) : ℝ) * sechTanh a (b + 1) t) +
      fun t : ℝ ↦ (b : ℝ) * sechTanh (a + 2) (b - 1) t := by
  ext t; rw [show sechTanh a b = (fun s : ℝ ↦ (Real.cosh s)⁻¹) ^ (a + 1) * Real.tanh ^ b from rfl,
    (((hasDerivAt_inv_cosh t).pow (a + 1)).mul ((hasDerivAt_tanh t).pow b)).deriv]
  simp only [Pi.add_apply, Pi.pow_apply, sechTanh, Nat.add_sub_cancel]; push_cast; ring

private theorem exists_bound_iteratedDeriv_sechTanh (n : ℕ) : ∀ a b : ℕ,
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : ℝ, |iteratedDeriv n (sechTanh a b) x| ≤ C * (Real.cosh x)⁻¹ := by
  induction n with
  | zero => exact fun a b ↦ ⟨1, zero_le_one, fun x ↦ by
      simp only [iteratedDeriv_zero, sechTanh, one_mul, abs_mul, abs_pow,
        abs_of_pos (inv_cosh_pos x), pow_succ']
      exact (mul_le_mul_of_nonneg_left (pow_le_one₀ (abs_nonneg _) (abs_tanh_le_one x))
        (by positivity)).trans ((mul_one _).trans_le (mul_le_of_le_one_right (inv_cosh_pos x).le
          (pow_le_one₀ (inv_cosh_pos x).le (inv_le_one_of_one_le₀ (Real.one_le_cosh x)))))⟩
  | succ n ih =>
      intro a b; obtain ⟨C₁, _, hC₁⟩ := ih a (b + 1); obtain ⟨C₂, _, hC₂⟩ := ih (a + 2) (b - 1)
      refine ⟨((a + 1 : ℕ) : ℝ) * C₁ + (b : ℝ) * C₂, by positivity, fun x ↦ ?_⟩
      have hcd i j : ContDiff ℝ (n : WithTop ℕ∞) (sechTanh i j) :=
        (contDiff_inv_cosh.pow (i + 1)).mul (contDiff_tanh.pow j)
      rw [iteratedDeriv_succ', deriv_sechTanh, iteratedDeriv_add (contDiff_const.mul
          (hcd a (b + 1))).contDiffAt (contDiff_const.mul (hcd (a + 2) (b - 1))).contDiffAt,
        iteratedDeriv_const_mul_field, iteratedDeriv_const_mul_field]
      refine (abs_add_le _ _).trans ?_; rw [abs_mul, abs_mul, abs_neg, Nat.abs_cast, Nat.abs_cast]
      linarith [mul_le_mul_of_nonneg_left (hC₁ x) (Nat.cast_nonneg (a + 1)),
        mul_le_mul_of_nonneg_left (hC₂ x) (Nat.cast_nonneg b)]

/-- The hyperbolic secant function `x \mapsto (\cosh x)^{-1}` as a real Schwartz function. -/
def sechSchwartz : 𝓢(ℝ, ℝ) where
  toFun x := (Real.cosh x)⁻¹; smooth' := contDiff_inv_cosh
  decay' k n := by
    obtain ⟨C, hC0, hC⟩ := exists_bound_iteratedDeriv_sechTanh n 0 0
    refine ⟨C * (2 * (k.factorial : ℝ)), fun x ↦ ?_⟩
    rw [Real.norm_eq_abs, norm_iteratedFDeriv_eq_norm_iteratedDeriv, Real.norm_eq_abs,
      show (fun t : ℝ ↦ (Real.cosh t)⁻¹) = sechTanh 0 0 from funext fun t ↦ by simp [sechTanh]]
    exact ((mul_le_mul_of_nonneg_left (hC x) (pow_nonneg (abs_nonneg x) k)).trans_eq
      (by ring)).trans (mul_le_mul_of_nonneg_left (abs_pow_mul_inv_cosh_le k x) hC0)

@[simp] theorem sechSchwartz_apply (x : ℝ) : sechSchwartz x = (Real.cosh x)⁻¹ := by
  rw [sechSchwartz]; rfl

/-! ### 2. Rescaled 1D Soliton Profile and Focusing Cubic NLS ODE -/

/-- Focusing 1D cubic soliton profile `Q_c(x) = \sqrt{2}\,c \mathrm{sech}(c x)`. -/
def solitonFun (c x : ℝ) : ℝ := Real.sqrt 2 * c * (Real.cosh (c * x))⁻¹

theorem solitonFun_def (c x : ℝ) : solitonFun c x = Real.sqrt 2 * c * (Real.cosh (c * x))⁻¹ := by
  rw [solitonFun]

private def scaleSpaceOneCLE (c : ℝ) (hc : 0 < c) : Space 1 ≃L[ℝ] ℝ :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun x ↦ c * x 0, invFun := fun r ↦ WithLp.toLp 2 (fun _ : Fin 1 ↦ c⁻¹ * r),
      map_add' := fun x y ↦ by simp [mul_add], map_smul' := fun r x ↦ by simp [smul_eq_mul]; ring,
      left_inv := fun x ↦ by ext i; fin_cases i; simp [hc.ne'],
      right_inv := fun r ↦ by simp [hc.ne'] }

/-- Complex Schwartz representative of the rescaled 1D cubic soliton `Q_c` on `Space 1`. -/
def solitonSchwartz (c : ℝ) (hc : 0 < c) : 𝓢(Space 1, ℂ) := SchwartzMap.postcompCLM (𝕜 := ℝ)
  Complex.ofRealCLM ((Real.sqrt 2 * c) • SchwartzMap.compCLMOfContinuousLinearEquiv ℝ
    (scaleSpaceOneCLE c hc) sechSchwartz)

@[simp] theorem solitonSchwartz_apply (c : ℝ) (hc : 0 < c) (x : Space 1) :
    solitonSchwartz c hc x = ((solitonFun c (x 0) : ℝ) : ℂ) := by
  rw [solitonSchwartz, SchwartzMap.postcompCLM_apply, smul_apply,
    SchwartzMap.compCLMOfContinuousLinearEquiv_apply, Function.comp_apply, sechSchwartz_apply,
    smul_eq_mul, solitonFun_def]; rfl

private def solitonCubeSchwartz (c : ℝ) (hc : 0 < c) : 𝓢(Space 1, ℂ) :=
  SchwartzMap.smulLeftCLM ℂ (fun x : Space 1 ↦ (solitonSchwartz c hc x) ^ 2) (solitonSchwartz c hc)

private theorem solitonCubeSchwartz_apply (c : ℝ) (hc : 0 < c) (x : Space 1) :
    solitonCubeSchwartz c hc x = (solitonSchwartz c hc x) ^ 3 := by
  have htg : (fun y : Space 1 ↦ (solitonSchwartz c hc y) ^ 2).HasTemperateGrowth :=
    (solitonSchwartz c hc).hasTemperateGrowth.pow 2
  rw [solitonCubeSchwartz, SchwartzMap.smulLeftCLM_apply_apply htg, smul_eq_mul]; ring

private theorem hasDerivAt_solitonFun (c x : ℝ) : HasDerivAt (solitonFun c)
    (-(Real.sqrt 2 * c ^ 2 * (Real.cosh (c * x))⁻¹ * Real.tanh (c * x))) x :=
  ((((hasDerivAt_inv_cosh (c * x)).comp x (by simpa using (hasDerivAt_id x).const_mul c)).const_mul
    (Real.sqrt 2 * c)).congr_of_eventuallyEq (.of_forall fun y ↦ by
      simp [solitonFun_def])).congr_deriv (by ring)

private theorem deriv_solitonFun_eq (c : ℝ) : deriv (solitonFun c) = fun x : ℝ ↦
    -(Real.sqrt 2 * c ^ 2 * (Real.cosh (c * x))⁻¹ * Real.tanh (c * x)) :=
  funext fun x ↦ (hasDerivAt_solitonFun c x).deriv

private theorem hasDerivAt_deriv_solitonFun (c x : ℝ) :
    HasDerivAt (deriv (solitonFun c)) (c ^ 2 * solitonFun c x - solitonFun c x ^ 3) x := by
  have hlin : HasDerivAt (fun t : ℝ ↦ c * t) c x := by simpa using (hasDerivAt_id x).const_mul c
  refine (((((hasDerivAt_inv_cosh (c * x)).comp x hlin).mul ((hasDerivAt_tanh (c * x)).comp x
    hlin)).const_mul (-(Real.sqrt 2 * c ^ 2))).congr_of_eventuallyEq (.of_forall fun y ↦ by
      rw [deriv_solitonFun_eq]; dsimp; ring)).congr_deriv ?_
  simp only [Function.comp_apply]; rw [solitonFun_def, mul_pow, mul_pow,
    show Real.sqrt 2 ^ 3 = 2 * Real.sqrt 2 by rw [pow_succ, Real.sq_sqrt (by norm_num)]]
  linear_combination (Real.sqrt 2 * c ^ 3 * (Real.cosh (c * x))⁻¹) *
    tanh_sq_add_inv_cosh_sq (c * x)

private theorem lineDeriv_comp_spaceOneCoordCLM (g g' : ℝ → ℝ) (hg : ∀ t, HasDerivAt g (g' t) t)
    (x : Space 1) : lineDeriv ℝ (fun y : Space 1 ↦ ((g (y 0) : ℝ) : ℂ)) x
      (EuclideanSpace.single 0 (1 : ℝ)) = ((g' (x 0) : ℝ) : ℂ) := by
  let coord : Space 1 →L[ℝ] ℝ := (scaleSpaceOneCLE 1 zero_lt_one).toContinuousLinearMap
  have hc y : coord y = y 0 := by simp [coord, scaleSpaceOneCLE]
  have h2 : HasFDerivAt (fun y : Space 1 ↦ ((g (y 0) : ℝ) : ℂ)) _ x := (Complex.ofRealCLM
    |>.hasFDerivAt.comp x ((hg (coord x)).hasFDerivAt.comp x coord.hasFDerivAt))
    |>.congr_of_eventuallyEq (.of_forall fun y ↦ by simp [hc])
  simpa [hc] using (h2.hasLineDerivAt (EuclideanSpace.single 0 (1 : ℝ))).lineDeriv

private theorem lineDeriv_solitonSchwartz (c : ℝ) (hc : 0 < c) (x : Space 1) :
    (∂_{EuclideanSpace.single (0 : Fin 1) (1 : ℝ)} (solitonSchwartz c hc)) x =
      ((deriv (solitonFun c) (x 0) : ℝ) : ℂ) := by
  rw [SchwartzMap.lineDerivOp_apply, show (solitonSchwartz c hc : Space 1 → ℂ) =
    fun z ↦ ((solitonFun c (z 0) : ℝ) : ℂ) from funext (solitonSchwartz_apply c hc)]
  exact lineDeriv_comp_spaceOneCoordCLM _ _
    (fun t ↦ (hasDerivAt_solitonFun c t).deriv ▸ hasDerivAt_solitonFun c t) x

private theorem fourier_solitonCubeSchwartz (c : ℝ) (hc : 0 < c) (ξ : Space 1) :
    𝓕 (solitonCubeSchwartz c hc) ξ =
      ((c ^ 2 + 4 * Real.pi ^ 2 * ‖ξ‖ ^ 2 : ℝ) : ℂ) • 𝓕 (solitonSchwartz c hc) ξ := by
  have hlap : Δ (solitonSchwartz c hc) =
      ((c ^ 2 : ℝ) : ℂ) • solitonSchwartz c hc - solitonCubeSchwartz c hc := by
    rw [SchwartzMap.laplacian_eq_sum (EuclideanSpace.basisFun (Fin 1) ℝ), Fin.sum_univ_one]
    ext x; simp only [EuclideanSpace.basisFun_apply, sub_apply, smul_apply, smul_eq_mul]
    rw [SchwartzMap.lineDerivOp_apply, funext (lineDeriv_solitonSchwartz c hc),
      lineDeriv_comp_spaceOneCoordCLM _ _ (hasDerivAt_deriv_solitonFun c),
      solitonCubeSchwartz_apply, solitonSchwartz_apply]; push_cast; ring
  rw [show solitonCubeSchwartz c hc = ((c ^ 2 : ℝ) : ℂ) • solitonSchwartz c hc -
      Δ (solitonSchwartz c hc) from by rw [hlap, sub_sub_cancel], sub_eq_add_neg,
    FourierTransform.fourier_add, FourierTransform.fourier_neg, FourierTransform.fourier_smul,
    add_apply, neg_apply, smul_apply, SchwartzMap.fourier_laplacian_apply]
  simp only [Complex.real_smul, smul_eq_mul]; push_cast; ring

/-! ### 3. Global Standing-Wave Soliton Mild Solutions -/

/-- Global-in-time standing-wave soliton `\psi_c(t, x) = e^{i c^2 t} Q_c(x)` in
`H^1(\mathbb{R}, \mathbb{C})`. -/
def solitonState (c : ℝ) (hc : 0 < c) (t : ℝ) : StateSpace 1 1 :=
  Complex.exp (Complex.I * ((c ^ 2 * t : ℝ) : ℂ)) •
    SchwartzMap.toBesselPotentialSpaceCLM 1 2 (solitonSchwartz c hc)

theorem solitonState_def (c : ℝ) (hc : 0 < c) (t : ℝ) : solitonState c hc t = Complex.exp
    (Complex.I * ((c ^ 2 * t : ℝ) : ℂ)) • SchwartzMap.toBesselPotentialSpaceCLM 1 2
    (solitonSchwartz c hc) := by rw [solitonState]

@[simp] theorem solitonState_zero (c : ℝ) (hc : 0 < c) :
    solitonState c hc 0 = SchwartzMap.toBesselPotentialSpaceCLM 1 2 (solitonSchwartz c hc) := by
  simp [solitonState_def]

private theorem norm_lp_sq_eq_integral (d : Lp ℂ 2 (volume : Measure (Space 1))) :
    ‖d‖ ^ 2 = ∫ ξ : Space 1, ‖(d : Space 1 → ℂ) ξ‖ ^ 2 := by
  rw [show ‖d‖ ^ 2 = Complex.re (inner ℂ d d) by simp only [inner_self_eq_norm_sq_to_K]; norm_cast,
    L2.inner_def, ← Complex.reCLM_apply,
    ← Complex.reCLM.integral_comp_comm (L2.integrable_inner d d)]
  exact integral_congr_ae (.of_forall fun ξ ↦ by
    simp only [Complex.reCLM_apply, inner_self_eq_norm_sq_to_K]; norm_cast)

private theorem nlsNonlin_solitonState (c : ℝ) (hc : 0 < c) {hs : ((1 : ℕ) : ℝ) / 2 < (1 : ℝ)}
    (τ : ℝ) : nlsNonlin 1 hs (-1) 1 (solitonState c hc τ) =
      -(Complex.exp (Complex.I * ((c ^ 2 * τ : ℝ) : ℂ)) •
        SchwartzMap.toBesselPotentialSpaceCLM 1 2 (solitonCubeSchwartz c hc)) := by
  refine toL2_injective (zero_le_one : (0 : ℝ) ≤ 1) (Lp.ext ?_)
  have hsm (a : ℂ) (φ : 𝓢(Space 1, ℂ)) : (toL2 (zero_le_one : (0 : ℝ) ≤ 1) (a •
      SchwartzMap.toBesselPotentialSpaceCLM 1 2 φ) : Space 1 → ℂ) =ᵐ[volume] fun x ↦ a * φ x := by
    rw [map_smul, toL2_apply, BesselPotentialSpace.inclusion_toBesselPotentialSpaceCLM,
      SchwartzMap.toLp_toBesselPotentialSpaceCLM_zero]
    filter_upwards [Lp.coeFn_smul a (φ.toLp 2 volume), φ.coeFn_toLp 2 volume] with x h1 h2
    rw [h1, Pi.smul_apply, h2, smul_eq_mul]
  let α : ℂ := Complex.exp (Complex.I * ((c ^ 2 * τ : ℝ) : ℂ))
  have hα : ‖α‖ = 1 := Complex.norm_exp_I_mul_ofReal _
  have h1 := hsm α (solitonSchwartz c hc); rw [← solitonState_def] at h1
  have h2 := hsm (-α) (solitonCubeSchwartz c hc); rw [neg_smul] at h2
  filter_upwards [toL2_nlsNonlin_ae_eq hs (-1) 1 (solitonState c hc τ), h1, h2] with x x1 x2 x3
  rw [x1, x2, x3, solitonCubeSchwartz_apply, solitonSchwartz_apply]
  simp only [pow_one, Complex.ofReal_neg, Complex.ofReal_one, norm_mul, hα, one_mul,
    Complex.norm_real, Real.norm_eq_abs, sq_abs]; push_cast; ring

private def stateFourierEquiv : StateSpace 1 1 ≃ₗᵢ[ℂ] Lp ℂ 2 (volume : Measure (Space 1)) :=
  (BesselPotentialSpace.toLpₗᵢ (Space 1) ℂ 1 2).trans (Lp.fourierTransformₗᵢ (Space 1) ℂ)

private theorem stateFourierEquiv_apply (ψ : StateSpace 1 1) : stateFourierEquiv ψ = 𝓕 ψ.toLp := by
  rw [stateFourierEquiv, LinearIsometryEquiv.trans_apply, BesselPotentialSpace.toLpₗᵢ_apply]; rfl

private theorem stateFourierEquiv_toBessel (φ : 𝓢(Space 1, ℂ)) :
    (stateFourierEquiv (SchwartzMap.toBesselPotentialSpaceCLM 1 2 φ) : Space 1 → ℂ) =ᵐ[volume]
      fun ξ : Space 1 ↦ (((1 + ‖ξ‖ ^ 2) ^ ((1 : ℝ) / 2) : ℝ) : ℂ) • 𝓕 φ ξ := by
  have hw : (fun x : Space 1 ↦ (((1 + ‖x‖ ^ 2) ^ ((1 : ℝ) / 2) : ℝ) : ℂ)).HasTemperateGrowth := by
    fun_prop
  rw [stateFourierEquiv_apply, SchwartzMap.toLp_toBesselPotentialSpaceCLM,
    SchwartzMap.toLp_fourier_eq, SchwartzMap.fourierMultiplierCLM_apply,
    FourierTransform.fourier_fourierInv_eq]
  filter_upwards [(SchwartzMap.smulLeftCLM ℂ (fun x : Space 1 ↦
      (((1 + ‖x‖ ^ 2) ^ ((1 : ℝ) / 2) : ℝ) : ℂ)) (𝓕 φ)).coeFn_toLp 2 volume] with ξ hξ
  rw [hξ, SchwartzMap.smulLeftCLM_apply_apply hw]

private theorem stateFourierEquiv_freePropagator (a : ℝ) (ψ : StateSpace 1 1) :
    (stateFourierEquiv (freePropagator 1 1 a 0 ψ) : Space 1 → ℂ) =ᵐ[volume] fun ξ : Space 1 ↦
      Complex.exp (Complex.I * ((-(4 * Real.pi ^ 2 * a * ‖ξ‖ ^ 2) : ℝ) : ℂ)) *
        (stateFourierEquiv ψ : Space 1 → ℂ) ξ := by
  rw [stateFourierEquiv_apply, stateFourierEquiv_apply, freePropagator_def,
    BesselPotentialSpace.toLp_phasePropagator]
  filter_upwards [TauCeti.coeFn_fourier_phasePropagator (F := ℂ)
    (driftTransportSymbol 1 a 0) 1 ψ.toLp] with ξ hξ
  rw [hξ, TauCeti.phaseSymbol_apply, one_mul, driftTransportSymbol_apply, smul_eq_mul]
  simp only [Pi.zero_apply, zero_mul, Finset.sum_const_zero, mul_zero, add_zero, mul_comm Complex.I]

private theorem hasDerivAt_soliton_pullback (c : ℝ) (hc : 0 < c) {hs : ((1 : ℕ) : ℝ) / 2 < (1 : ℝ)}
    (τ : ℝ) : HasDerivAt (fun σ : ℝ ↦ freePropagator 1 1 (-σ) 0 (solitonState c hc σ))
      ((-Complex.I) • freePropagator 1 1 (-τ) 0 (nlsNonlin 1 hs (-1) 1 (solitonState c hc τ)))
      τ := by
  let Q := SchwartzMap.toBesselPotentialSpaceCLM 1 2 (solitonSchwartz c hc)
  let Qc := SchwartzMap.toBesselPotentialSpaceCLM 1 2 (solitonCubeSchwartz c hc)
  let g σ := freePropagator 1 1 (-σ) 0 (solitonState c hc σ)
  let g' σ := (-Complex.I) • freePropagator 1 1 (-σ) 0
    (nlsNonlin 1 hs (-1) 1 (solitonState c hc σ))
  let freq (ξ : Space 1) : ℝ := c ^ 2 + 4 * Real.pi ^ 2 * ‖ξ‖ ^ 2
  let E σ ξ := Complex.exp (Complex.I * ((freq ξ * σ : ℝ) : ℂ))
  let q := (stateFourierEquiv Q : Space 1 → ℂ)
  have hfreq ξ : 0 ≤ freq ξ := by dsimp only [freq]; positivity
  have hQc_f : (stateFourierEquiv Qc : Space 1 → ℂ) =ᵐ[volume] fun ξ ↦ (freq ξ : ℂ) * q ξ := by
    filter_upwards [stateFourierEquiv_toBessel (solitonCubeSchwartz c hc),
      stateFourierEquiv_toBessel (solitonSchwartz c hc)] with ξ h1 h2
    dsimp only [q, freq]; rw [h1, h2, fourier_solitonCubeSchwartz c hc ξ]; simp [smul_eq_mul]; ring
  have hg_f σ : (stateFourierEquiv (g σ) : Space 1 → ℂ) =ᵐ[volume] fun ξ ↦ E σ ξ * q ξ := by
    dsimp only [g]; rw [solitonState_def, map_smul, map_smul]
    filter_upwards [Lp.coeFn_smul (Complex.exp (Complex.I * ((c ^ 2 * σ : ℝ) : ℂ)))
      (stateFourierEquiv (freePropagator 1 1 (-σ) 0 Q)),
      stateFourierEquiv_freePropagator (-σ) Q] with ξ h1 h2
    rw [h1, Pi.smul_apply, h2, smul_eq_mul, ← mul_assoc, ← Complex.exp_add]
    dsimp only [E, freq, q]; congr 2; push_cast; ring
  have hg'_f : (stateFourierEquiv (g' τ) : Space 1 → ℂ) =ᵐ[volume]
      fun ξ ↦ (Complex.I * (freq ξ : ℂ)) * E τ ξ * q ξ := by
    dsimp only [g']; rw [nlsNonlin_solitonState c hc τ]
    simp only [map_neg, map_smul, smul_neg, smul_smul]; rw [← neg_smul, neg_mul, neg_neg]
    filter_upwards [Lp.coeFn_smul (Complex.I * Complex.exp (Complex.I * ((c ^ 2 * τ : ℝ) : ℂ)))
      (stateFourierEquiv (freePropagator 1 1 (-τ) 0 Qc)),
      stateFourierEquiv_freePropagator (-τ) Qc, hQc_f] with ξ h1 h4 h5
    have hexp : Complex.exp (Complex.I * ((c ^ 2 * τ : ℝ) : ℂ)) * Complex.exp (Complex.I *
        ((-(4 * Real.pi ^ 2 * (-τ) * ‖ξ‖ ^ 2) : ℝ) : ℂ)) = E τ ξ := by
      rw [← Complex.exp_add]; dsimp only [E, freq]; congr 2; push_cast; ring
    rw [h1, Pi.smul_apply, h4, h5, smul_eq_mul]
    linear_combination (Complex.I * (freq ξ : ℂ) * q ξ) * hexp
  have hPhi : HasDerivAt (fun σ : ℝ ↦ stateFourierEquiv (g σ)) (stateFourierEquiv (g' τ)) τ := by
    rw [hasDerivAt_iff_tendsto_slope, tendsto_iff_norm_sub_tendsto_zero]
    let dFun (σ : ℝ) (ξ : Space 1) : ℂ :=
      (((σ - τ)⁻¹ : ℝ) : ℂ) * (E (σ - τ) ξ - 1) - Complex.I * (freq ξ : ℂ)
    have hsq_eq σ (_ : σ ≠ τ) : ‖slope (fun s ↦ stateFourierEquiv (g s)) τ σ -
        stateFourierEquiv (g' τ)‖ ^ 2 = ∫ ξ : Space 1, ‖dFun σ ξ * q ξ‖ ^ 2 := by
      refine (norm_lp_sq_eq_integral _).trans (integral_congr_ae ?_)
      let dLp := stateFourierEquiv (g σ) - stateFourierEquiv (g τ)
      filter_upwards [Lp.coeFn_sub (((σ - τ)⁻¹ : ℝ) • dLp) (stateFourierEquiv (g' τ)),
        Lp.coeFn_smul ((σ - τ)⁻¹ : ℝ) dLp, Lp.coeFn_sub (stateFourierEquiv (g σ))
        (stateFourierEquiv (g τ)), hg_f σ, hg_f τ, hg'_f] with ξ h1 h2 h3 h4 h5 h6
      rw [slope_def_module, h1, Pi.sub_apply, h2, Pi.smul_apply, h3, Pi.sub_apply, h4, h5, h6,
        Complex.real_smul, show (((σ - τ)⁻¹ : ℝ) : ℂ) * (E σ ξ * q ξ - E τ ξ * q ξ) -
          Complex.I * (freq ξ : ℂ) * E τ ξ * q ξ = E τ ξ * (dFun σ ξ * q ξ) by
          rw [← sub_mul, show E σ ξ - E τ ξ = E τ ξ * (E (σ - τ) ξ - 1) by
            dsimp only [E]; rw [mul_sub_one, ← Complex.exp_add]; congr 2; push_cast; ring]
          dsimp only [dFun]; ring, norm_mul]
      dsimp only [E]; rw [Complex.norm_exp_I_mul_ofReal, one_mul]
    have hconv : Tendsto (fun σ ↦ ∫ ξ, ‖dFun σ ξ * q ξ‖ ^ 2) (𝓝[≠] τ) (𝓝 0) := by
      rw [← integral_zero (Space 1) ℝ (μ := volume)]
      refine tendsto_integral_filter_of_dominated_convergence (G := ℝ) (l := 𝓝[≠] τ)
        (F := fun σ ξ ↦ ‖dFun σ ξ * q ξ‖ ^ 2) (f := fun _ : Space 1 ↦ (0 : ℝ))
        (fun ξ ↦ 4 * ‖(stateFourierEquiv Qc : Space 1 → ℂ) ξ‖ ^ 2) (.of_forall fun σ ↦
          ((by dsimp only [dFun, E, freq]; fun_prop : Continuous (dFun σ)).aestronglyMeasurable.mul
            (Lp.aestronglyMeasurable (stateFourierEquiv Q))).norm.pow 2)
        (eventually_mem_nhdsWithin.mono fun σ hσ ↦ ?_)
        ((Lp.memLp (stateFourierEquiv Qc)).norm.integrable_sq.const_mul 4) (.of_forall fun ξ ↦ ?_)
      · filter_upwards [hQc_f] with ξ hξ
        have hexp : ‖(((σ - τ)⁻¹ : ℝ) : ℂ) * (E (σ - τ) ξ - 1)‖ ≤ freq ξ := by
          have h1 := Real.norm_exp_I_mul_ofReal_sub_one_le (x := freq ξ * (σ - τ))
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hfreq ξ)] at h1
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_inv]
          refine (mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr (abs_nonneg _))).trans_eq ?_
          field_simp [abs_ne_zero.mpr (sub_ne_zero.mpr hσ)]
        have hI : ‖Complex.I * (freq ξ : ℂ)‖ = freq ξ := by simp [abs_of_nonneg (hfreq ξ)]
        have h2 : ‖dFun σ ξ‖ ≤ 2 * freq ξ := (norm_sub_le _ _).trans (by linarith)
        rw [Real.norm_of_nonneg (sq_nonneg _), norm_mul, mul_pow, hξ, norm_mul, Complex.norm_real,
          Real.norm_eq_abs, abs_of_nonneg (hfreq ξ)]
        exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) h2 2)
          (sq_nonneg _)).trans_eq (by ring)
      · have hlim : Tendsto (fun σ : ℝ ↦ (((σ - τ)⁻¹ : ℝ) : ℂ) * (E (σ - τ) ξ - 1)) (𝓝[≠] τ)
            (𝓝 (Complex.I * (freq ξ : ℂ))) := (hasDerivAt_iff_tendsto_slope.mp (by
          simpa [E] using ((((hasDerivAt_id τ).sub_const τ).const_mul
            (freq ξ)).ofReal_comp.const_mul Complex.I).cexp :
            HasDerivAt (fun σ : ℝ ↦ E (σ - τ) ξ) _ τ)).congr' (eventually_mem_nhdsWithin.mono
              fun σ _ ↦ by simp [E, slope_def_module, Complex.real_smul])
        simpa [dFun] using ((hlim.sub_const (Complex.I * (freq ξ : ℂ))).mul_const (q ξ)).norm.pow 2
    have hsqrt := (Real.continuous_sqrt.tendsto 0).comp (hconv.congr'
      (eventually_mem_nhdsWithin.mono fun σ hσ ↦ (hsq_eq σ hσ).symm))
    rw [Real.sqrt_zero] at hsqrt; exact hsqrt.congr fun σ ↦ Real.sqrt_sq (norm_nonneg _)
  have hres := (stateFourierEquiv.symm.toContinuousLinearEquiv.toContinuousLinearMap
    |>.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt τ hPhi
  change HasDerivAt (fun σ ↦ g σ) (g' τ) τ; convert hres using 1 <;> simp [Function.comp_def]

/-- **Global-in-time mild solution property for the soliton family**: for every `c > 0` and
`T \ge 0`, `solitonState c hc` is a mild solution of focusing 1D cubic `(NLS)` on `[0, T]` with
zero control `constControl 1 0 0`. -/
theorem isNlsMildSolution_solitonState (c : ℝ) (hc : 0 < c) {hs : ((1 : ℕ) : ℝ) / 2 < (1 : ℝ)}
    {T : ℝ} (hT : 0 ≤ T) : IsNlsMildSolution 1 hs (-1) 1 (constControl 1 0 0)
      (solitonState c hc 0) T (solitonState c hc) := by
  have hcont : Continuous (solitonState c hc) := (show solitonState c hc = fun t ↦ Complex.exp
    (Complex.I * ((c ^ 2 * t : ℝ) : ℂ)) • SchwartzMap.toBesselPotentialSpaceCLM 1 2
      (solitonSchwartz c hc) from funext (solitonState_def c hc)) ▸ by fun_prop
  refine ⟨hT, hcont.continuousOn, fun t _ ↦ ?_⟩
  let Qc := SchwartzMap.toBesselPotentialSpaceCLM 1 2 (solitonCubeSchwartz c hc)
  let g' σ := (-Complex.I) • freePropagator 1 1 (-σ) 0
    (nlsNonlin 1 hs (-1) 1 (solitonState c hc σ))
  have hg'_cont : Continuous g' := by
    have hU : Continuous (fun σ : ℝ ↦ freePropagator 1 1 (-σ) 0 Qc) := continuous_iff_continuousAt
      |>.mpr fun _ ↦ tendsto_freePropagator_apply 1 1 continuous_neg.continuousAt.tendsto
        tendsto_const_nhds Qc
    rw [show g' = fun σ ↦ (-Complex.I) • (-(Complex.exp (Complex.I * ((c ^ 2 * σ : ℝ) : ℂ)) •
        freePropagator 1 1 (-σ) 0 Qc)) from funext fun σ ↦ by
      dsimp only [g']; rw [nlsNonlin_solitonState c hc σ, map_neg, map_smul]]; fun_prop
  have happly := congrArg (freePropagator 1 1 t 0) (eq_add_of_sub_eq'
    (intervalIntegral.integral_eq_sub_of_hasDerivAt (fun τ _ ↦ hasDerivAt_soliton_pullback c hc τ)
      (hg'_cont.intervalIntegrable 0 t)).symm)
  have hmom a b : controlMomentumIntegral 1 (constControl 1 0 0) a b = 0 := by
    ext j; simp [controlMomentumIntegral_def]
  rw [map_add, ← ContinuousLinearMap.comp_apply, freePropagator_comp, add_neg_cancel, add_zero,
    freePropagator_zero, ContinuousLinearMap.id_apply, neg_zero, freePropagator_zero,
    ContinuousLinearMap.id_apply, ← (freePropagator 1 1 t 0).intervalIntegral_comp_comm
      (hg'_cont.intervalIntegrable 0 t)] at happly
  rw [happly, controlPropagator_def, hmom, sub_zero]
  refine congrArg _ (intervalIntegral.integral_congr fun τ _ ↦ ?_)
  dsimp only [g']; rw [nlsRhs_def, controlPropagator_def, hmom, constControl_apply]
  erw [zero_smul, zero_add]
  rw [map_smul, ← ContinuousLinearMap.comp_apply, freePropagator_comp, add_zero, ← sub_eq_add_neg]

/-! ### 4. Norm Growth at `t = 1` vs. Uniform Boundedness at `t = 0` -/

private theorem finrank_space_one_lt_two : (Module.finrank ℝ (Space 1) : ℝ) < 2 * (1 : ℝ) := by
  rw [finrank_euclideanSpace_fin]; norm_num

/-- Non-vacuity witness: the unit-frequency soliton initial state is nonzero in
`H^1(\mathbb{R}, \mathbb{C})`. -/
theorem solitonState_one_zero_ne_zero : solitonState 1 zero_lt_one 0 ≠ 0 := by
  intro h0; have hev := congrArg (fun ψ : StateSpace 1 1 ↦
    BesselPotentialSpace.toZeroAtInftyCLM finrank_space_one_lt_two ψ 0) h0
  rw [ContinuousLinearMap.map_zero, FunLike.coe_zero, Pi.zero_apply, solitonState_zero,
    BesselPotentialSpace.toZeroAtInftyCLM_toBesselPotentialSpaceCLM, solitonSchwartz_apply,
    solitonFun_def, PiLp.zero_apply, mul_zero, Real.cosh_zero, inv_one, mul_one, mul_one,
    Complex.ofReal_eq_zero] at hev; exact (Real.sqrt_pos.mpr (by norm_num)).ne' hev

private def solitonLowerConst : ℝ := (max 1 ‖BesselPotentialSpace.toZeroAtInftyCLM
  (E := Space 1) (F := ℂ) finrank_space_one_lt_two‖)⁻¹

private theorem solitonLowerConst_pos : 0 < solitonLowerConst := by
  dsimp only [solitonLowerConst]; positivity

private theorem norm_solitonState_one_sub_ge {c : ℝ} (hc1 : 1 ≤ c) :
    let hc : 0 < c := zero_lt_one.trans_le hc1; let c' : ℝ := Real.sqrt (c ^ 2 + Real.pi)
    let hc' : 0 < c' := Real.sqrt_pos.mpr (by positivity)
    solitonLowerConst * c ≤ ‖solitonState c' hc' 1 - solitonState c hc 1‖ := by
  intro hc c' hc'
  let ι := BesselPotentialSpace.toZeroAtInftyCLM (E := Space 1) (F := ℂ) finrank_space_one_lt_two
  let Qsum :=
    SchwartzMap.toBesselPotentialSpaceCLM 1 2 (solitonSchwartz c' hc' + solitonSchwartz c hc)
  have hexp : Complex.exp (Complex.I * ((c' ^ 2 * 1 : ℝ) : ℂ)) =
      -Complex.exp (Complex.I * ((c ^ 2 * 1 : ℝ) : ℂ)) := by
    rw [mul_one, mul_one, Real.sq_sqrt (by positivity), Complex.ofReal_add, mul_add,
      Complex.exp_add, mul_comm Complex.I (Real.pi : ℂ), Complex.exp_pi_mul_I, mul_neg_one]
  have hnorm_eq : ‖solitonState c' hc' 1 - solitonState c hc 1‖ = ‖Qsum‖ := by
    rw [show solitonState c' hc' 1 - solitonState c hc 1 = (-Complex.exp (Complex.I *
      ((c ^ 2 * 1 : ℝ) : ℂ))) • Qsum by rw [solitonState_def, solitonState_def, hexp,
      sub_eq_add_neg, ← neg_smul, ← smul_add]; dsimp only [Qsum]; rw [map_add], norm_smul,
      norm_neg, Complex.norm_exp_I_mul_ofReal, one_mul]
  have hev_le : ‖ι Qsum 0‖ ≤ max 1 ‖ι‖ * ‖Qsum‖ := (BoundedContinuousFunction.norm_coe_le_norm
    (ι Qsum).toBCF 0).trans ((ZeroAtInftyContinuousMap.norm_toBCF_eq_norm.trans_le
    (ι.le_opNorm Qsum)).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _)))
  have hlow : c ≤ ‖ι Qsum 0‖ := by
    rw [show ‖ι Qsum 0‖ = Real.sqrt 2 * (c' + c) by
      dsimp only [Qsum, ι]; rw [BesselPotentialSpace.toZeroAtInftyCLM_toBesselPotentialSpaceCLM,
        add_apply, solitonSchwartz_apply, solitonSchwartz_apply, solitonFun_def, solitonFun_def,
        PiLp.zero_apply, mul_zero, mul_zero, Real.cosh_zero, inv_one, mul_one, mul_one,
        ← Complex.ofReal_add, Complex.norm_real, Real.norm_of_nonneg (by positivity)]; ring]
    nlinarith [show (1 : ℝ) ≤ Real.sqrt 2 by simp, hc'.le]
  rw [hnorm_eq, solitonLowerConst, inv_mul_le_iff₀ (lt_of_lt_of_le zero_lt_one (le_max_left _ _))]
  exact hlow.trans hev_le

private theorem norm_toBesselPotentialSpaceCLM_one_sq_le (φ : 𝓢(Space 1, ℂ)) :
    ‖SchwartzMap.toBesselPotentialSpaceCLM 1 2 φ‖ ^ 2 ≤ (∫ x : Space 1, ‖φ x‖ ^ 2) +
      ∫ x : Space 1, ‖(∂_{EuclideanSpace.single (0 : Fin 1) (1 : ℝ)} φ) x‖ ^ 2 := by
  let e₀ : Space 1 := EuclideanSpace.single (0 : Fin 1) (1 : ℝ)
  have hl2 (u : 𝓢(Space 1, ℂ)) : ∫ x : Space 1, ‖u x‖ ^ 2 = ‖u.toLp 2 volume‖ ^ 2 :=
    (norm_lp_sq_eq_integral _).symm ▸ (integral_congr_ae (by
      filter_upwards [u.coeFn_toLp 2 volume] with x hx; rw [hx])).symm
  have h_eq_ae : (fun ξ ↦ ‖(stateFourierEquiv (SchwartzMap.toBesselPotentialSpaceCLM 1 2 φ) :
      Space 1 → ℂ) ξ‖ ^ 2) =ᵐ[volume] fun ξ ↦ (1 + ‖ξ‖ ^ 2) * ‖𝓕 φ ξ‖ ^ 2 := by
    filter_upwards [stateFourierEquiv_toBessel φ] with ξ hξ
    rw [hξ, smul_eq_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity), mul_pow,
      ← Real.rpow_natCast _ 2, ← Real.rpow_mul (by positivity)]; norm_num
  have hpl (ψ : 𝓢(Space 1, ℂ)) : ∫ x : Space 1, ‖ψ x‖ ^ 2 = ∫ ξ : Space 1, ‖𝓕 ψ ξ‖ ^ 2 := by
    rw [hl2 ψ, ← (Lp.fourierTransformₗᵢ (Space 1) ℂ).norm_map (ψ.toLp 2 volume),
      show (Lp.fourierTransformₗᵢ (Space 1) ℂ) (ψ.toLp 2 volume) = 𝓕 (ψ.toLp 2 volume) from rfl,
      SchwartzMap.toLp_fourier_eq, ← hl2 (𝓕 ψ)]
  rw [← stateFourierEquiv.norm_map, norm_lp_sq_eq_integral, integral_congr_ae h_eq_ae, hpl φ,
    hpl (∂_{e₀} φ), ← integral_add ((𝓕 φ).memLp 2 volume).norm.integrable_sq
      ((𝓕 (∂_{e₀} φ)).memLp 2 volume).norm.integrable_sq]
  refine integral_mono (((Lp.memLp _).norm.integrable_sq).congr h_eq_ae)
    ((((𝓕 φ).memLp 2 volume).norm.integrable_sq).add
      ((𝓕 (∂_{e₀} φ)).memLp 2 volume).norm.integrable_sq) fun ξ ↦ ?_
  have hder : ‖𝓕 (∂_{e₀} φ) ξ‖ ^ 2 = (2 * Real.pi) ^ 2 * ‖ξ‖ ^ 2 * ‖𝓕 φ ξ‖ ^ 2 := by
    rw [SchwartzMap.fourier_lineDerivOp_apply, smul_eq_mul, show (2 * Real.pi * Complex.I) *
        (⟪ξ, e₀⟫ : ℂ) = ((2 * Real.pi * ⟪ξ, e₀⟫ : ℝ) : ℂ) * Complex.I by push_cast; ring,
      norm_mul, norm_mul, Complex.norm_real, Complex.norm_I, mul_one, Real.norm_eq_abs, mul_pow,
      sq_abs, EuclideanSpace.inner_single_right, starRingEnd_apply, star_trivial, one_mul,
      EuclideanSpace.norm_sq_eq, Fin.sum_univ_one, Real.norm_eq_abs, sq_abs]; ring
  have hpi : (1 : ℝ) ≤ (2 * Real.pi) ^ 2 := by nlinarith [Real.two_le_pi]
  rw [hder]; nlinarith [sq_nonneg ‖ξ‖, sq_nonneg ‖𝓕 φ ξ‖]

private theorem pow_mul_inv_cosh_sq_le {k : ℕ} (hk : k ≤ 1) {b : ℝ} (hb : 1 ≤ b) (y : ℝ) :
    (|b * y| ^ k * (Real.cosh (b * y))⁻¹) ^ 2 ≤ 20 * (1 + y ^ 2)⁻¹ := by
  have h1 : |b * y| ^ k * (Real.cosh (b * y))⁻¹ ≤ 2 :=
    (abs_pow_mul_inv_cosh_le k (b * y)).trans (by interval_cases k <;> norm_num)
  have h2 : |b * y| ^ (k + 1) * (Real.cosh (b * y))⁻¹ ≤ 4 :=
    (abs_pow_mul_inv_cosh_le (k + 1) (b * y)).trans (by interval_cases k <;> norm_num)
  have hy : y ^ 2 ≤ (b * y) ^ 2 := by
    rw [mul_pow]; exact le_mul_of_one_le_left (sq_nonneg y) (by nlinarith)
  rw [← div_eq_mul_inv (20 : ℝ), le_div_iff₀ (by positivity), mul_comm]
  nlinarith [show (1 + (b * y) ^ 2) * (|b * y| ^ k * (Real.cosh (b * y))⁻¹) ^ 2 =
    (|b * y| ^ k * (Real.cosh (b * y))⁻¹) ^ 2 + (|b * y| ^ (k + 1) * (Real.cosh (b * y))⁻¹) ^ 2
    by rw [← sq_abs (b * y), pow_succ]; ring, sq_nonneg (|b * y| ^ k * (Real.cosh (b * y))⁻¹),
    show 0 ≤ |b * y| ^ k * (Real.cosh (b * y))⁻¹ by positivity,
    show 0 ≤ |b * y| ^ (k + 1) * (Real.cosh (b * y))⁻¹ by positivity]

private theorem mvt_sech_bound {f f' : ℝ → ℝ} (hf : ∀ t, HasDerivAt f (f' t) t)
    (hb : ∀ t, |f' t| ≤ 3 * (Real.cosh t)⁻¹) {c c' x : ℝ} (hc0 : 0 < c) (hcc' : c ≤ c') :
    |f (c' * x) - f (c * x)| ≤ 3 * (c' - c) * |x| * (Real.cosh (c * x))⁻¹ := by
  have hbd ξ (hξ : ξ ∈ Set.Icc (min (c * x) (c' * x)) (max (c * x) (c' * x))) :
      ‖f' ξ‖ ≤ 3 * (Real.cosh (c * x))⁻¹ := by
    have habs : |c * x| ≤ |ξ| := by
      rcases le_total 0 x with hx | hx
      · have h1 := hξ.1; rw [min_eq_left (mul_le_mul_of_nonneg_right hcc' hx)] at h1
        exact (abs_of_nonneg (mul_nonneg hc0.le hx)).trans_le (h1.trans (le_abs_self ξ))
      · have h2 := hξ.2; rw [max_eq_left (mul_le_mul_of_nonpos_right hcc' hx)] at h2
        exact (abs_of_nonpos (mul_nonpos_of_nonneg_of_nonpos hc0.le hx)).trans_le
          ((neg_le_neg h2).trans (neg_le_abs ξ))
    exact (hb ξ).trans (mul_le_mul_of_nonneg_left
      (inv_anti₀ (Real.cosh_pos _) (Real.cosh_le_cosh.mpr habs)) (by norm_num))
  have hmvt := (convex_Icc _ _).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun t _ ↦ (hf t).hasDerivWithinAt) hbd ⟨min_le_left _ _, le_max_left _ _⟩
    ⟨min_le_right _ _, le_max_right _ _⟩
  rw [Real.norm_eq_abs, Real.norm_eq_abs, ← sub_mul, abs_mul,
    abs_of_nonneg (sub_nonneg.mpr hcc')] at hmvt; exact hmvt.trans_eq (by ring)

private theorem sech_diff_sq_le {F F' : ℝ → ℝ} (hF : ∀ t, HasDerivAt F (F' t) t)
    (hF_bd : ∀ t, |F t| ≤ (Real.cosh t)⁻¹) (hF'_bd : ∀ t, |F' t| ≤ 3 * (Real.cosh t)⁻¹)
    {c c' a a' y : ℝ} (hc1 : 1 ≤ c) (hcc' : c ≤ c')
    (ha0 : 0 ≤ a) (ha1 : |a' - a| ≤ Real.pi) (ha2 : a * (c' - c) ≤ c * (Real.pi / 2)) :
    (Real.sqrt 2 * a' * F (c' * y) - Real.sqrt 2 * a * F (c * y)) ^ 2 ≤
      260 * Real.pi ^ 2 * (1 + y ^ 2)⁻¹ := by
  have hc : 0 < c := zero_lt_one.trans_le hc1
  let u := (a' - a) * F (c' * y); let v := a * (F (c' * y) - F (c * y))
  have hu2 : u ^ 2 ≤ 20 * Real.pi ^ 2 * (1 + y ^ 2)⁻¹ := by
    rw [mul_pow]; exact (mul_le_mul (by nlinarith [abs_le.mp ha1] : (a' - a) ^ 2 ≤ Real.pi ^ 2)
      (((sq_abs _).symm.trans_le (pow_le_pow_left₀ (abs_nonneg _) (hF_bd _) 2)).trans
        (by simpa using pow_mul_inv_cosh_sq_le (Nat.zero_le 1) (hc1.trans hcc') y))
      (sq_nonneg _) (by positivity)).trans_eq (by ring)
  have hv2 : v ^ 2 ≤ 45 * Real.pi ^ 2 * (1 + y ^ 2)⁻¹ := by
    have h1 : |v| ≤ 3 / 2 * Real.pi * (|c * y| * (Real.cosh (c * y))⁻¹) := by
      have hm := mul_le_mul_of_nonneg_left (mvt_sech_bound hF hF'_bd hc hcc' (x := y)) ha0
      rw [abs_mul, abs_of_nonneg ha0, abs_mul, abs_of_pos hc]; nlinarith [show 0 ≤ |y| *
        (Real.cosh (c * y))⁻¹ by positivity]
    have h2 := pow_mul_inv_cosh_sq_le le_rfl hc1 y; rw [pow_one] at h2
    rw [← sq_abs v]; exact (pow_le_pow_left₀ (abs_nonneg _) h1 2).trans
      (by rw [mul_pow]; exact (mul_le_mul_of_nonneg_left h2 (by positivity)).trans_eq (by ring))
  rw [show Real.sqrt 2 * a' * F (c' * y) - Real.sqrt 2 * a * F (c * y) = Real.sqrt 2 * (u + v) by
    dsimp only [u, v]; ring, mul_pow, Real.sq_sqrt (by norm_num)]; nlinarith [sq_nonneg (u - v)]

private def solitonUpperConst : ℝ := Real.sqrt (520 * Real.pi ^ 2 * ∫ x : ℝ, (1 + x ^ 2)⁻¹)

private theorem norm_solitonState_zero_sub_le {c : ℝ} (hc1 : 1 ≤ c) :
    let hc : 0 < c := zero_lt_one.trans_le hc1; let c' : ℝ := Real.sqrt (c ^ 2 + Real.pi)
    let hc' : 0 < c' := Real.sqrt_pos.mpr (by positivity)
    ‖solitonState c' hc' 0 - solitonState c hc 0‖ ≤ solitonUpperConst := by
  intro hc c' hc'; have hc'2 : c' ^ 2 = c ^ 2 + Real.pi := Real.sq_sqrt (by positivity)
  have hcc' : c ≤ c' := by nlinarith [Real.pi_pos, hc.le, hc'.le]
  have hc_mul_diff : c * (c' - c) ≤ Real.pi / 2 := by nlinarith
  have hdiff_le : c' - c ≤ Real.pi / 2 := by nlinarith [sub_nonneg.mpr hcc']
  let φ : 𝓢(Space 1, ℂ) := solitonSchwartz c' hc' - solitonSchwartz c hc
  let e₀ : Space 1 := EuclideanSpace.single (0 : Fin 1) (1 : ℝ)
  have h_int_le (f : 𝓢(Space 1, ℂ)) (g : ℝ → ℝ) (hgc : Continuous g)
      (hfg : ∀ x, f x = ((g (x 0) : ℝ) : ℂ))
      (hub : ∀ y, g y ^ 2 ≤ 260 * Real.pi ^ 2 * (1 + y ^ 2)⁻¹) :
      ∫ x : Space 1, ‖f x‖ ^ 2 ≤ 260 * Real.pi ^ 2 * ∫ y : ℝ, (1 + y ^ 2)⁻¹ := by
    rw [show (fun x : Space 1 ↦ ‖f x‖ ^ 2) = fun x ↦ g (((MeasurableEquiv.toLp 2
        (Fin 1 → ℝ)).symm.trans (MeasurableEquiv.funUnique (Fin 1) ℝ)) x) ^ 2 from
        funext fun x ↦ by rw [hfg]; simp [Complex.norm_real, Real.norm_eq_abs, sq_abs],
      ((volume_preserving_funUnique (Fin 1) ℝ).comp
        (PiLp.volume_preserving_ofLp (Fin 1))).integral_comp' (g := fun y : ℝ ↦ g y ^ 2)]
    exact (integral_mono ((integrable_inv_one_add_sq.const_mul _).mono'
      (by fun_prop : Continuous fun y ↦ g y ^ 2).aestronglyMeasurable (.of_forall fun y ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hub y))
      (integrable_inv_one_add_sq.const_mul _) hub).trans_eq (integral_const_mul _ _)
  let S₁ (t : ℝ) : ℝ := -(Real.cosh t)⁻¹ * Real.tanh t
  have hS₁_bd t : |S₁ t| ≤ (Real.cosh t)⁻¹ := by
    dsimp only [S₁]; rw [abs_mul, abs_neg, abs_of_pos (inv_cosh_pos t)]
    exact mul_le_of_le_one_right (inv_cosh_pos t).le (abs_tanh_le_one t)
  have hb1 (y : ℝ) :
      (solitonFun c' y - solitonFun c y) ^ 2 ≤ 260 * Real.pi ^ 2 * (1 + y ^ 2)⁻¹ := by
    simp only [solitonFun_def]
    refine sech_diff_sq_le hasDerivAt_inv_cosh (fun t ↦ by rw [abs_of_pos (inv_cosh_pos t)])
      (fun t ↦ (hS₁_bd t).trans (by linarith [inv_cosh_pos t])) hc1 hcc' hc.le
      (by rw [abs_of_nonneg (sub_nonneg.mpr hcc')]; linarith [Real.pi_pos])
      (mul_le_mul_of_nonneg_left hdiff_le hc.le)
  have hS₁_deriv (t : ℝ) : HasDerivAt S₁ ((Real.cosh t)⁻¹ - 2 * (Real.cosh t)⁻¹ ^ 3) t :=
    (((hasDerivAt_inv_cosh t).neg).mul (hasDerivAt_tanh t)).congr_deriv (by
      simp only [Pi.neg_apply]; linear_combination (Real.cosh t)⁻¹ * tanh_sq_add_inv_cosh_sq t)
  have hb2 (y : ℝ) : (deriv (solitonFun c') y - deriv (solitonFun c) y) ^ 2 ≤
      260 * Real.pi ^ 2 * (1 + y ^ 2)⁻¹ := by
    rw [show deriv (solitonFun c') y - deriv (solitonFun c) y = Real.sqrt 2 * c' ^ 2 * S₁ (c' * y)
      - Real.sqrt 2 * c ^ 2 * S₁ (c * y) by
      rw [deriv_solitonFun_eq, deriv_solitonFun_eq]; dsimp only [S₁]; ring]
    refine sech_diff_sq_le hS₁_deriv hS₁_bd (fun t ↦ abs_le.mpr (by
        constructor <;> nlinarith [inv_cosh_pos t, inv_le_one_of_one_le₀ (Real.one_le_cosh t),
          sq_nonneg (Real.cosh t)⁻¹, pow_pos (inv_cosh_pos t) 3]))
      hc1 hcc' (sq_nonneg c)
      (by rw [show c' ^ 2 - c ^ 2 = Real.pi by linarith, abs_of_pos Real.pi_pos])
      (by nlinarith [hc.le, hc_mul_diff])
  have hcont_tanh : Continuous Real.tanh := (contDiff_tanh (m := 0)).continuous
  have hi1 := h_int_le φ (fun y ↦ solitonFun c' y - solitonFun c y)
    (by simp only [solitonFun_def]; fun_prop (disch := intro t; exact (Real.cosh_pos _).ne'))
    (fun x ↦ by simp [φ, solitonSchwartz_apply]) hb1
  have hi2 := h_int_le (∂_{e₀} φ) (fun y ↦ deriv (solitonFun c') y - deriv (solitonFun c) y)
    (by rw [deriv_solitonFun_eq, deriv_solitonFun_eq]
        fun_prop (disch := intro t; exact (Real.cosh_pos _).ne'))
    (fun x ↦ by
      dsimp only [φ]; rw [sub_eq_add_neg, LineDeriv.lineDerivOp_add, LineDeriv.lineDerivOp_neg,
        add_apply, neg_apply, lineDeriv_solitonSchwartz c' hc', lineDeriv_solitonSchwartz c hc,
        Complex.ofReal_sub, sub_eq_add_neg]) hb2
  refine Real.le_sqrt_of_sq_le ?_
  rw [show solitonState c' hc' 0 - solitonState c hc 0 =
    SchwartzMap.toBesselPotentialSpaceCLM 1 2 φ by simp [φ]]
  exact (norm_toBesselPotentialSpaceCLM_one_sq_le φ).trans (by linarith)

/-! ### 5. Disproof of Data-Independent Lipschitz Stability in `prop:well` -/

/-- **Refutation of data-independent Lipschitz stability for `(NLS)`.**
For `N = 1`, `s = 1 > 1/2`, `p = 1`, `\kappa = -1`, zero control, and evaluation time `t = 1`,
the global focusing cubic soliton trajectories `solitonState c hc` (`c \ge 1`) and
`solitonState c' hc'` (`c' = \sqrt{c^2 + \pi}`) rule out any initial-data-independent Lipschitz
constant `C` (even when `C` may depend on `(u_0, t, N, s, p, \kappa, h_0)`). -/
theorem prop_well_lipschitz_data_independent_false :
    let hs : ((1 : ℕ) : ℝ) / 2 < (1 : ℝ) := by norm_num
    let ctrl : ControlLaw 1 := constControl 1 0 0
    ¬ ∃ C : ℝ, 0 ≤ C ∧ ∀ (ψ₀ φ₀ : StateSpace 1 1) (ψ φ : ℝ → StateSpace 1 1),
      (∀ T : ℝ, 0 ≤ T → IsNlsMildSolution 1 hs (-1) 1 ctrl ψ₀ T ψ) →
      (∀ T : ℝ, 0 ≤ T → IsNlsMildSolution 1 hs (-1) 1 ctrl φ₀ T φ) →
      ‖ψ 1 - φ 1‖ ≤ C * ‖ψ₀ - φ₀‖ := by
  intro hs ctrl ⟨C, hC0, hLip⟩
  let c : ℝ := max 1 ((C * solitonUpperConst + 1) / solitonLowerConst)
  have hc1 : 1 ≤ c := le_max_left _ _; have hc : 0 < c := zero_lt_one.trans_le hc1
  let c' : ℝ := Real.sqrt (c ^ 2 + Real.pi)
  have h1 := hLip (solitonState c hc 0) (solitonState c' (Real.sqrt_pos.mpr (by positivity)) 0)
    (solitonState c hc) (solitonState c' _)
    (fun _ hT ↦ isNlsMildSolution_solitonState c hc hT)
    (fun _ hT ↦ isNlsMildSolution_solitonState c' _ hT)
  have hlow := norm_solitonState_one_sub_ge hc1; have hupp := norm_solitonState_zero_sub_le hc1
  dsimp only at hlow hupp
  rw [norm_sub_rev (solitonState c hc 1), norm_sub_rev (solitonState c hc 0)] at h1
  have hc_ge : C * solitonUpperConst + 1 ≤ c * solitonLowerConst :=
    (div_le_iff₀ solitonLowerConst_pos).mp (le_max_right _ _)
  linarith [hlow.trans (h1.trans (mul_le_mul_of_nonneg_left hupp hC0))]

end Papers.arxiv_2307_15819
