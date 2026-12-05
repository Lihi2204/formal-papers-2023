module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: M. Fazeel Anwar, Muhammad Usman, Muhammad
   Danish Zia, "Perturbation determinant and Levinson's formula for Schr\"odinger operators with
   generalized point interaction", arXiv:2301.11388 (v2), https://arxiv.org/abs/2301.11388.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2301_11388.Defs
public import Papers.arxiv_2301_11388.KreinResolvent
public import Papers.arxiv_2301_11388.HalfLineJost
public import Papers.arxiv_2301_11388.FreeResolventFactor
public import Papers.arxiv_2301_11388.SchrodingerOperator
public import Papers.arxiv_2301_11388.SchrodingerResolvent
public import Papers.arxiv_2301_11388.TraceAndFredholmCore

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.InnerProductSpace.L2.Product

/-!
# Dirichlet Birman–Schwinger Identity and Yafaev Trace-Norm Bound

Establishes the single-edge Dirichlet second resolvent identity via Carathéodory integration by
parts, constructs the explicit inverse `1 - u R_V^D(\zeta^2) v` of `1 + u R_0^D(\zeta^2) v`,
proves trace-class membership, the diagonal trace formula, Yafaev's `O(t^{-3/2})` high-energy
trace-norm decay on the negative real axis, the Dirichlet perturbation determinant identity
`\det(I + u R_0^D(\zeta^2) v) = w(\zeta)`, and the Dirichlet trace formula under standard Lean
axioms.
-/

public section

open Complex Filter MeasureTheory Set Topology ContinuousLinearMap
open scoped ENNReal NNReal InnerProductSpace

namespace Papers.arxiv_2301_11388

local notation "μH" => halfLineMeasure
local notation "μH2" => (halfLineMeasure.prod halfLineMeasure)
local notation "uF" => potFactorU
local notation "vF" => potFactorV
local notation "fK" => freeDirichletKernel

/-! ### Section 1A: Pointwise Dirichlet Second Resolvent Identity -/
private lemma norm_zeta_pos' {ζ : ℂ} (hζ : 0 < ζ.im) : 0 < ‖ζ‖ :=
  lt_of_lt_of_le hζ ((le_abs_self _).trans (Complex.abs_im_le_norm ζ))
private lemma zeta_ne_zero' {ζ : ℂ} (hζ : 0 < ζ.im) : ζ ≠ 0 :=
  norm_pos_iff.mp (norm_zeta_pos' hζ)
private lemma ae_pos_μH : ∀ᵐ x : ℝ ∂μH, 0 < x := by
  rw [halfLineMeasure_def]; exact ae_restrict_mem measurableSet_Ioi
private lemma ae_pos_μH2 : ∀ᵐ p : ℝ × ℝ ∂μH2, 0 < p.1 ∧ 0 < p.2 := by
  rw [halfLineMeasure_def, Measure.prod_restrict]
  exact ae_restrict_mem (measurableSet_Ioi.prod measurableSet_Ioi)
/-- Wronskian difference identity for two Carathéodory Schrödinger solutions. -/
theorem wronskian_caratheodory_sub_pot {V₁ V₂ : ℝ → ℝ} (hV₁ : IsL1Potential V₁)
    (hV₂ : IsL1Potential V₂) {z₁ z₂ : ℂ} {u u' v v' : ℝ → ℂ} {a b : ℝ} (ha : 0 ≤ a)
    (hab : a ≤ b) (hu : CaratheodorySol V₁ z₁ u u') (hv : CaratheodorySol V₂ z₂ v v') :
    wronskian u u' v v' b - wronskian u u' v v' a =
      ∫ t in a..b, (((V₂ t : ℂ) - (V₁ t : ℂ)) + (z₁ - z₂)) * u t * v t := by
  have hsub : Icc a b ⊆ Ici (0 : ℝ) := fun _ ht ↦ le_trans ha ht.1
  have hpair := caratheodory_ibp_pair hab (hu.cont.mono hsub) (hv.cont.mono hsub)
    (hv.contDeriv.mono hsub) (hu.contDeriv.mono hsub).neg
    ((hu.contDeriv.mono hsub).integrableOn_Icc.mono_set Ioc_subset_Icc_self)
    ((hv.contDeriv.mono hsub).integrableOn_Icc.mono_set Ioc_subset_Icc_self)
    (integrableOn_V_sub_const_mul hV₂ z₂ ha hab hv.cont)
    (integrableOn_V_sub_const_mul hV₁ z₁ ha hab hu.cont).neg
    (fun y hy ↦ hu.eq_int a y ha (hsub hy)) (fun y hy ↦ hv.eq_int a y ha (hsub hy))
    (fun y hy ↦ hv.deriv_eq_int a y ha (hsub hy)) (fun y hy ↦ by
      simp only [Pi.neg_apply, intervalIntegral.integral_neg]
      rw [← hu.deriv_eq_int a y ha (hsub hy)]; ring)
  rw [wronskian_apply, wronskian_apply,
    show (u b * v' b - u' b * v b) - (u a * v' a - u' a * v a) =
      (u b * v' b + v b * (-u') b) - (u a * v' a + v a * (-u') a) by simp [Pi.neg_apply]; ring,
    hpair]
  exact intervalIntegral.integral_congr fun _ _ ↦ by simp only [Pi.neg_apply]; ring
private lemma isL1Potential_zero : IsL1Potential (0 : ℝ → ℝ) := by
  rw [isL1Potential_iff]; exact integrableOn_zero
/-- The free Jost solution `e^{i\zeta x}` is a Carathéodory solution for `V = 0`. -/
theorem caratheodorySol_freeJost {ζ : ℂ} (hζ : 0 < ζ.im) :
    CaratheodorySol 0 (ζ ^ 2) (freeJost ζ) (freeJostDeriv ζ) := by
  have h := caratheodorySol_halfLineJost isL1Potential_zero hζ
  rwa [show halfLineJost 0 ζ = freeJost ζ from funext (halfLineJost_zero_pot ζ),
    show halfLineJostDeriv 0 ζ = freeJostDeriv ζ from funext (halfLineJostDeriv_zero_pot ζ)] at h
/-- The free regular solution `\sin(\zeta x)/\zeta` is a Carathéodory solution for `V = 0`. -/
theorem caratheodorySol_freeRegular {ζ : ℂ} (hζ : 0 < ζ.im) :
    CaratheodorySol 0 (ζ ^ 2) (freeRegular ζ) (freeRegularDeriv ζ) := by
  have hc : Continuous (freeRegular ζ) := by
    rw [show freeRegular ζ = fun x : ℝ ↦ Complex.sin (ζ * (x : ℂ)) / ζ from
      funext (freeRegular_def ζ)]; fun_prop
  have hc' : Continuous (freeRegularDeriv ζ) := by
    rw [show freeRegularDeriv ζ = fun x : ℝ ↦ Complex.cos (ζ * (x : ℂ)) from
      funext (freeRegularDeriv_def ζ)]; fun_prop
  refine ⟨hc.continuousOn, hc'.continuousOn, fun a b _ _ ↦
    (intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun x _ ↦ hasDerivAt_freeRegular (zeta_ne_zero' hζ) x) (hc'.intervalIntegrable a b)).symm,
    fun a b _ _ ↦ by
      simpa only [Pi.zero_apply, Complex.ofReal_zero] using
        (intervalIntegral.integral_eq_sub_of_hasDerivAt
          (fun x _ ↦ hasDerivAt_freeRegularDeriv ζ x)
          ((continuous_const.mul hc).intervalIntegrable a b)).symm⟩
/-- Exponential decay bound on the single-edge Dirichlet Green's kernel `G_V^D(x, y; \zeta)`. -/
theorem norm_dirichletKernel_le {V : ℝ → ℝ} (hV : IsL1Potential V) {ζ : ℂ} (hζ : 0 < ζ.im)
    {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    ‖dirichletKernel (halfLineJost V ζ) (halfLineReg V ζ) (halfLineJost V ζ 0) x y‖ ≤
      (Real.exp (2 * tailL1 V 0 / ‖ζ‖) / (‖ζ‖ * ‖halfLineJost V ζ 0‖)) *
        Real.exp (-ζ.im * |x - y|) := by
  have hle : ∀ {a b : ℝ}, 0 ≤ a → a ≤ b →
      ‖dirichletKernel (halfLineJost V ζ) (halfLineReg V ζ) (halfLineJost V ζ 0) a b‖ ≤
        (Real.exp (2 * tailL1 V 0 / ‖ζ‖) / (‖ζ‖ * ‖halfLineJost V ζ 0‖)) *
          Real.exp (-ζ.im * (b - a)) := fun {a b} ha hab ↦ by
    rw [dirichletKernel_of_le _ _ _ hab, norm_div]
    exact (div_le_div_of_nonneg_right (norm_halfLineReg_mul_halfLineJost_le hV hζ ha hab)
      (norm_nonneg _)).trans_eq (by ring)
  rcases le_total x y with hxy | hyx
  · rw [abs_of_nonpos (sub_nonpos.mpr hxy), neg_sub]; exact hle hx hxy
  · rw [dirichletKernel_symm, abs_of_nonneg (sub_nonneg.mpr hyx)]; exact hle hy hyx
private lemma asm_dirichletKernel_row {θ φ : ℝ → ℂ} {w : ℂ} (hθ : ContinuousOn θ (Ici 0))
    (hφ : ContinuousOn φ (Ici 0)) (a : ℝ) :
    AEStronglyMeasurable (fun s ↦ dirichletKernel θ φ w a s) μH := by
  rw [halfLineMeasure_def]
  refine (AEStronglyMeasurable.piecewise (measurableSet_Ici (a := a)).nullMeasurableSet
    ((((continuousOn_const (c := φ a)).mul (hθ.mono Ioi_subset_Ici_self)).div_const
      w).aestronglyMeasurable measurableSet_Ioi |>.mono_measure Measure.restrict_le_self)
    ((((continuousOn_const (c := θ a)).mul (hφ.mono Ioi_subset_Ici_self)).div_const
      w).aestronglyMeasurable measurableSet_Ioi |>.mono_measure Measure.restrict_le_self)).congr
    (ae_of_all _ fun s ↦ by by_cases h : a ≤ s <;> simp [Set.piecewise, dirichletKernel_def, h])
private lemma asm_freeDirichletKernel_row {ζ : ℂ} (hζ : 0 < ζ.im) (a : ℝ) :
    AEStronglyMeasurable (fun s ↦ fK ζ a s) μH :=
  (asm_dirichletKernel_row (w := (1 : ℂ)) (caratheodorySol_freeJost hζ).cont
    (caratheodorySol_freeRegular hζ).cont a).congr
    (ae_of_all _ fun s ↦ (freeDirichletKernel_def ζ a s).symm)
private lemma integrableOn_G0_V_GV {V : ℝ → ℝ} (hV : IsL1Potential V) {ζ : ℂ} (hζ : 0 < ζ.im)
    {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    IntegrableOn (fun s : ℝ ↦ freeDirichletKernel ζ x s * (V s : ℂ) *
      dirichletKernel (halfLineJost V ζ) (halfLineReg V ζ) (halfLineJost V ζ 0) s y)
      (Ioi (0 : ℝ)) volume := by
  set C := (1 / ‖ζ‖) * (Real.exp (2 * tailL1 V 0 / ‖ζ‖) / (‖ζ‖ * ‖halfLineJost V ζ 0‖))
  have hKV : AEStronglyMeasurable (fun s ↦
      dirichletKernel (halfLineJost V ζ) (halfLineReg V ζ) (halfLineJost V ζ 0) s y) μH :=
    (asm_dirichletKernel_row (continuousOn_halfLineJost hV hζ)
      (continuousOn_halfLineReg hV hζ) y).congr (ae_of_all _ fun _ ↦ dirichletKernel_symm ..)
  have hV_asm : AEStronglyMeasurable (fun s : ℝ ↦ (V s : ℂ)) μH := by
    rw [halfLineMeasure_def]
    exact (Complex.ofRealCLM.integrable_comp (isL1Potential_iff.mp hV)).aestronglyMeasurable
  change Integrable _ μH
  have hdom : Integrable (fun s : ℝ ↦ C * ‖V s‖) μH := by
    rw [halfLineMeasure_def]; exact (isL1Potential_iff.mp hV).norm.const_mul C
  refine hdom.mono' (((asm_freeDirichletKernel_row hζ x).mul hV_asm).mul hKV)
    (ae_pos_μH.mono fun s hs ↦ ?_)
  have h0 : ‖fK ζ x s‖ ≤ 1 / ‖ζ‖ := (norm_freeDirichletKernel_le hζ hx hs.le).trans
    (div_le_div_of_nonneg_right (Real.exp_le_one_iff.mpr (by nlinarith [abs_nonneg (x - s)]))
      (norm_nonneg _))
  have h1 : ‖dirichletKernel (halfLineJost V ζ) (halfLineReg V ζ) (halfLineJost V ζ 0) s y‖ ≤
      Real.exp (2 * tailL1 V 0 / ‖ζ‖) / (‖ζ‖ * ‖halfLineJost V ζ 0‖) :=
    (norm_dirichletKernel_le hV hζ hs.le hy).trans (mul_le_of_le_one_right (by positivity)
      (Real.exp_le_one_iff.mpr (by nlinarith [abs_nonneg (s - y)])))
  rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs]
  exact (mul_le_mul (mul_le_mul_of_nonneg_right h0 (abs_nonneg _)) h1 (norm_nonneg _)
    (by positivity)).trans_eq (by simp only [C]; ring)
private lemma tendsto_wronskian_freeJost_halfLineJost {V : ℝ → ℝ} (hV : IsL1Potential V)
    {ζ : ℂ} (hζ : 0 < ζ.im) :
    Tendsto (fun R : ℝ ↦ wronskian (freeJost ζ) (freeJostDeriv ζ)
      (halfLineJost V ζ) (halfLineJostDeriv V ζ) R) atTop (𝓝 0) := by
  have hζpos := norm_zeta_pos' hζ
  set C := (1 + ‖ζ‖) * (tailL1 V 0 + ‖ζ‖ + 1) * Real.exp (tailL1 V 0 / ‖ζ‖)
  refine squeeze_zero_norm' (a := fun R : ℝ ↦ C * Real.exp (-(2 * ζ.im) * R)) ?_ ?_
  · filter_upwards [Ici_mem_atTop (0 : ℝ)] with R hR
    have hθ0 : ‖freeJost ζ R‖ = Real.exp (-ζ.im * R) := by
      rw [freeJost_def, Complex.norm_exp]; congr 1; simp [Complex.mul_re, Complex.mul_im]
    have hθ0' : ‖freeJostDeriv ζ R‖ = ‖ζ‖ * Real.exp (-ζ.im * R) := by
      rw [freeJostDeriv_def, norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_exp]
      congr 2; simp [Complex.mul_re, Complex.mul_im]
    have htail : tailL1 V R ≤ tailL1 V 0 := tailL1_antitone hV le_rfl hR
    have hexp_le : Real.exp (tailL1 V R / ‖ζ‖) ≤ Real.exp (tailL1 V 0 / ‖ζ‖) :=
      Real.exp_le_exp.mpr (div_le_div_of_nonneg_right htail hζpos.le)
    have hθ : ‖halfLineJost V ζ R‖ ≤ Real.exp (tailL1 V 0 / ‖ζ‖) * Real.exp (-ζ.im * R) :=
      (norm_halfLineJost_le hV hζ hR).trans
        ((mul_le_mul_of_nonneg_left hexp_le (Real.exp_pos _).le).trans_eq (mul_comm _ _))
    have hθ' : ‖halfLineJostDeriv V ζ R‖ ≤
        (tailL1 V 0 + ‖ζ‖) * Real.exp (tailL1 V 0 / ‖ζ‖) * Real.exp (-ζ.im * R) := by
      have h1 := norm_halfLineJostDeriv_sub_free_le hV hζ hR
      have h2 := norm_sub_norm_le (halfLineJostDeriv V ζ R) (I * ζ * halfLineJost V ζ R)
      have h3 : ‖I * ζ * halfLineJost V ζ R‖ = ‖ζ‖ * ‖halfLineJost V ζ R‖ := by
        rw [norm_mul, norm_mul, Complex.norm_I, one_mul]
      have h4 : tailL1 V R * Real.exp (tailL1 V R / ‖ζ‖) * Real.exp (-ζ.im * R) ≤
          tailL1 V 0 * Real.exp (tailL1 V 0 / ‖ζ‖) * Real.exp (-ζ.im * R) := by
        gcongr; exact tailL1_nonneg V 0
      nlinarith [mul_le_mul_of_nonneg_left hθ (norm_nonneg ζ)]
    rw [wronskian_apply]
    have hsum := norm_sub_le (freeJost ζ R * halfLineJostDeriv V ζ R)
      (freeJostDeriv ζ R * halfLineJost V ζ R)
    rw [norm_mul, norm_mul, hθ0, hθ0'] at hsum
    have hE : Real.exp (-ζ.im * R) * Real.exp (-ζ.im * R) = Real.exp (-(2 * ζ.im) * R) := by
      rw [← Real.exp_add]; congr 1; ring
    have ht1 : Real.exp (-ζ.im * R) * ‖halfLineJostDeriv V ζ R‖ ≤
        (tailL1 V 0 + ‖ζ‖) * Real.exp (tailL1 V 0 / ‖ζ‖) * Real.exp (-(2 * ζ.im) * R) :=
      (mul_le_mul_of_nonneg_left hθ' (Real.exp_pos _).le).trans_eq (by rw [← hE]; ring)
    have ht2 : ‖ζ‖ * Real.exp (-ζ.im * R) * ‖halfLineJost V ζ R‖ ≤
        ‖ζ‖ * Real.exp (tailL1 V 0 / ‖ζ‖) * Real.exp (-(2 * ζ.im) * R) :=
      (mul_le_mul_of_nonneg_left hθ (by positivity)).trans_eq (by rw [← hE]; ring)
    have hcoeff : (tailL1 V 0 + ‖ζ‖) + ‖ζ‖ ≤ (1 + ‖ζ‖) * (tailL1 V 0 + ‖ζ‖ + 1) := by
      nlinarith [tailL1_nonneg V 0, norm_nonneg ζ]
    refine (hsum.trans (by linarith)).trans <| (mul_le_mul_of_nonneg_right hcoeff
      (by positivity : 0 ≤ Real.exp (tailL1 V 0 / ‖ζ‖) * Real.exp (-(2 * ζ.im) * R))).trans_eq ?_
    simp only [C]; ring
  · have hlin : Tendsto (fun R : ℝ ↦ -(2 * ζ.im) * R) atTop atBot :=
      Tendsto.const_mul_atTop_of_neg (by linarith) tendsto_id
    simpa only [Function.comp_def, mul_zero] using (Real.tendsto_exp_atBot.comp hlin).const_mul C
/-- Pointwise single-edge Dirichlet second resolvent identity (left form):
`G_V^D(x, y) - G_0^D(x, y) = -\int_0^\infty G_0^D(x, s) V(s) G_V^D(s, y)\,ds`. -/
theorem dirichletKernel_second_resolvent_left {V : ℝ → ℝ} (hV : IsL1Potential V) {ζ : ℂ}
    (hζ : 0 < ζ.im) (hw : halfLineJost V ζ 0 ≠ 0) {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    dirichletKernel (halfLineJost V ζ) (halfLineReg V ζ) (halfLineJost V ζ 0) x y -
        freeDirichletKernel ζ x y =
      -∫ s in Ioi (0 : ℝ), freeDirichletKernel ζ x s * (V s : ℂ) *
        dirichletKernel (halfLineJost V ζ) (halfLineReg V ζ) (halfLineJost V ζ 0) s y := by
  set θ := halfLineJost V ζ; set θ' := halfLineJostDeriv V ζ
  set φ := halfLineReg V ζ; set φ' := halfLineRegDeriv V ζ; set w := θ 0
  set θ₀ := freeJost ζ; set θ₀' := freeJostDeriv ζ
  set φ₀ := freeRegular ζ; set φ₀' := freeRegularDeriv ζ
  have hθs := caratheodorySol_halfLineJost hV hζ; have hφs := caratheodorySol_halfLineReg hV hζ
  have hθ0s := caratheodorySol_freeJost hζ; have hφ0s := caratheodorySol_freeRegular hζ
  have hint := integrableOn_G0_V_GV hV hζ hx hy
  have hW_int : ∀ {u u' v v' : ℝ → ℂ} {a b : ℝ}, 0 ≤ a → a ≤ b →
      CaratheodorySol 0 (ζ ^ 2) u u' → CaratheodorySol V (ζ ^ 2) v v' →
      ∫ s in Ioc a b, (V s : ℂ) * u s * v s =
        wronskian u u' v v' b - wronskian u u' v v' a := fun {u u' v v' a b} ha hab hu hv ↦ by
    rw [← intervalIntegral.integral_of_le hab,
      wronskian_caratheodory_sub_pot isL1Potential_zero hV ha hab hu hv]
    exact intervalIntegral.integral_congr fun _ _ ↦ by simp
  have htail : ∀ {m : ℝ}, 0 ≤ m →
      ∫ s in Ioi m, (V s : ℂ) * θ₀ s * θ s = -wronskian θ₀ θ₀' θ θ' m := fun {m} hm ↦ by
    have hI : IntegrableOn (fun s ↦ (V s : ℂ) * θ₀ s * θ s) (Ioi m) volume := by
      set hC := Real.exp (tailL1 V 0 / ‖ζ‖)
      have hVasm :=
        (Complex.ofRealCLM.integrable_comp (isL1Potential_iff.mp hV)).aestronglyMeasurable
      refine ((IntegrableOn.mono_set (isL1Potential_iff.mp hV).norm
          (Ioi_subset_Ioi hm)).const_mul hC).mono'
        (((hVasm.mono_measure (Measure.restrict_mono (Ioi_subset_Ioi hm) le_rfl)).mul
          ((hθ0s.cont.mono (Ioi_subset_Ici_self.trans (Ici_subset_Ici.mpr hm))).aestronglyMeasurable
            measurableSet_Ioi)).mul
          ((hθs.cont.mono (Ioi_subset_Ici_self.trans (Ici_subset_Ici.mpr hm))).aestronglyMeasurable
            measurableSet_Ioi)) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
      have hs0 : 0 ≤ s := le_trans hm hs.le
      have h0 : ‖θ₀ s‖ ≤ 1 := by
        simp only [θ₀, freeJost_def, Complex.norm_exp]
        exact Real.exp_le_one_iff.mpr (by simp [Complex.mul_re, Complex.mul_im]; nlinarith)
      have h1 : ‖θ s‖ ≤ hC := (norm_halfLineJost_le hV hζ hs0).trans (mul_le_of_le_one_left
        (Real.exp_pos _).le (Real.exp_le_one_iff.mpr (by nlinarith)) |>.trans
        (Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (tailL1_antitone hV le_rfl hs0)
          (norm_zeta_pos' hζ).le)))
      rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs]
      exact (mul_le_mul (mul_le_mul_of_nonneg_left h0 (abs_nonneg _)) h1 (norm_nonneg _)
        (by positivity)).trans_eq (by ring)
    have hlim2 : Tendsto (fun R : ℝ ↦ wronskian θ₀ θ₀' θ θ' R - wronskian θ₀ θ₀' θ θ' m)
        atTop (𝓝 (-wronskian θ₀ θ₀' θ θ' m)) := by
      simpa only [zero_sub] using
        (tendsto_wronskian_freeJost_halfLineJost hV hζ).sub_const (wronskian θ₀ θ₀' θ θ' m)
    refine tendsto_nhds_unique (intervalIntegral_tendsto_integral_Ioi m hI tendsto_id)
      (hlim2.congr' ?_)
    filter_upwards [Ici_mem_atTop m] with R hR
    rw [id_eq, intervalIntegral.integral_of_le hR, hW_int hm hR hθ0s hθs]
  have hsplit3 : ∀ {a b : ℝ}, 0 ≤ a → a ≤ b →
      ∫ s in Ioi (0 : ℝ), fK ζ x s * (V s : ℂ) * dirichletKernel θ φ w s y =
        (∫ s in Ioc 0 a, fK ζ x s * (V s : ℂ) * dirichletKernel θ φ w s y) +
        (∫ s in Ioc a b, fK ζ x s * (V s : ℂ) * dirichletKernel θ φ w s y) +
        (∫ s in Ioi b, fK ζ x s * (V s : ℂ) * dirichletKernel θ φ w s y) := fun {a b} ha hab ↦ by
    rw [show Ioi (0 : ℝ) = Ioc 0 a ∪ Ioi a from (Ioc_union_Ioi_eq_Ioi ha).symm,
      setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi
        (hint.mono_set Ioc_subset_Ioi_self) (hint.mono_set (Ioi_subset_Ioi ha)),
      show Ioi a = Ioc a b ∪ Ioi b from (Ioc_union_Ioi_eq_Ioi hab).symm,
      setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi
        (hint.mono_set (Ioc_subset_Ioi_self.trans (Ioi_subset_Ioi ha)))
        (hint.mono_set (Ioi_subset_Ioi (le_trans ha hab))), add_assoc]
  have hW0 : wronskian φ₀ φ₀' φ φ' 0 = 0 := by
    simp only [wronskian_apply, φ₀, φ, freeRegular_zero, halfLineReg_zero]; ring
  have hW1 := wronskian_freeJost_freeRegular ζ x
  have hW2 := wronskian_halfLineJost_halfLineReg_eq hV hζ hy
  rcases le_total x y with hxy | hyx
  · rw [hsplit3 hx hxy]
    have hI1 : ∫ s in Ioc 0 x, fK ζ x s * (V s : ℂ) * dirichletKernel θ φ w s y =
        (θ₀ x * θ y / w) * wronskian φ₀ φ₀' φ φ' x := by
      rw [← sub_zero (wronskian φ₀ φ₀' φ φ' x), ← hW0, ← hW_int le_rfl hx hφ0s hφs,
        ← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ ?_
      rw [freeDirichletKernel_def, dirichletKernel_symm θ₀ φ₀ 1, dirichletKernel_of_le θ₀ φ₀ 1 hs.2,
        dirichletKernel_of_le θ φ w (le_trans hs.2 hxy), div_one]; ring
    have hI2 : ∫ s in Ioc x y, fK ζ x s * (V s : ℂ) * dirichletKernel θ φ w s y =
        (φ₀ x * θ y / w) * (wronskian θ₀ θ₀' φ φ' y - wronskian θ₀ θ₀' φ φ' x) := by
      rw [← hW_int hx hxy hθ0s hφs, ← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ ?_
      rw [freeDirichletKernel_def, dirichletKernel_of_le θ₀ φ₀ 1 hs.1.le,
        dirichletKernel_of_le θ φ w hs.2, div_one]; ring
    have hI3 : ∫ s in Ioi y, fK ζ x s * (V s : ℂ) * dirichletKernel θ φ w s y =
        (φ₀ x * φ y / w) * (-wronskian θ₀ θ₀' θ θ' y) := by
      rw [← htail hy, ← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioi fun s hs ↦ ?_
      rw [freeDirichletKernel_def, dirichletKernel_of_le θ₀ φ₀ 1 (le_trans hxy hs.le),
        dirichletKernel_symm θ φ w, dirichletKernel_of_le θ φ w hs.le, div_one]; ring
    rw [hI1, hI2, hI3, dirichletKernel_of_le θ φ w hxy, freeDirichletKernel_def,
      dirichletKernel_of_le θ₀ φ₀ 1 hxy, div_one]
    simp only [wronskian_apply] at hW1 hW2 ⊢; field_simp [hw]
    linear_combination -φ x * θ y * hW1 + φ₀ x * θ₀ y * hW2
  · rw [hsplit3 hy hyx]
    have hI1 : ∫ s in Ioc 0 y, fK ζ x s * (V s : ℂ) * dirichletKernel θ φ w s y =
        (θ₀ x * θ y / w) * wronskian φ₀ φ₀' φ φ' y := by
      rw [← sub_zero (wronskian φ₀ φ₀' φ φ' y), ← hW0, ← hW_int le_rfl hy hφ0s hφs,
        ← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ ?_
      rw [freeDirichletKernel_def, dirichletKernel_symm θ₀ φ₀ 1,
        dirichletKernel_of_le θ₀ φ₀ 1 (le_trans hs.2 hyx), dirichletKernel_of_le θ φ w hs.2,
        div_one]; ring
    have hI2 : ∫ s in Ioc y x, fK ζ x s * (V s : ℂ) * dirichletKernel θ φ w s y =
        (θ₀ x * φ y / w) * (wronskian φ₀ φ₀' θ θ' x - wronskian φ₀ φ₀' θ θ' y) := by
      rw [← hW_int hy hyx hφ0s hθs, ← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ ?_
      rw [freeDirichletKernel_def, dirichletKernel_symm θ₀ φ₀ 1, dirichletKernel_of_le θ₀ φ₀ 1 hs.2,
        dirichletKernel_symm θ φ w, dirichletKernel_of_le θ φ w hs.1.le, div_one]; ring
    have hI3 : ∫ s in Ioi x, fK ζ x s * (V s : ℂ) * dirichletKernel θ φ w s y =
        (φ₀ x * φ y / w) * (-wronskian θ₀ θ₀' θ θ' x) := by
      rw [← htail hx, ← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioi fun s hs ↦ ?_
      rw [freeDirichletKernel_def, dirichletKernel_of_le θ₀ φ₀ 1 hs.le,
        dirichletKernel_symm θ φ w, dirichletKernel_of_le θ φ w (le_trans hyx hs.le), div_one]; ring
    rw [hI1, hI2, hI3, dirichletKernel_symm θ φ w, dirichletKernel_of_le θ φ w hyx,
      freeDirichletKernel_def, dirichletKernel_symm θ₀ φ₀ 1,
      dirichletKernel_of_le θ₀ φ₀ 1 hyx, div_one]
    simp only [wronskian_apply] at hW1 hW2 ⊢; field_simp [hw]
    linear_combination -θ x * φ y * hW1 + θ₀ x * φ₀ y * hW2
/-- Pointwise single-edge Dirichlet second resolvent identity (right form):
`G_V^D(x, y) - G_0^D(x, y) = -\int_0^\infty G_V^D(x, s) V(s) G_0^D(s, y)\,ds`. -/
theorem dirichletKernel_second_resolvent_right {V : ℝ → ℝ} (hV : IsL1Potential V) {ζ : ℂ}
    (hζ : 0 < ζ.im) (hw : halfLineJost V ζ 0 ≠ 0) {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    dirichletKernel (halfLineJost V ζ) (halfLineReg V ζ) (halfLineJost V ζ 0) x y -
        freeDirichletKernel ζ x y =
      -∫ s in Ioi (0 : ℝ),
        dirichletKernel (halfLineJost V ζ) (halfLineReg V ζ) (halfLineJost V ζ 0) x s *
        (V s : ℂ) * freeDirichletKernel ζ s y := by
  rw [dirichletKernel_symm _ _ _ x y, freeDirichletKernel_symm ζ x y,
    dirichletKernel_second_resolvent_left hV hζ hw hy hx]
  congr 1; refine setIntegral_congr_fun measurableSet_Ioi fun s _ ↦ ?_
  rw [freeDirichletKernel_symm ζ y s, dirichletKernel_symm _ _ _ s x]; ring

/-! ### Section 1B: Free and Perturbed HS Factors, Explicit Inverse `1 - W_V`, and Trace -/
private lemma isOpen_uhp : IsOpen {z : ℂ | 0 < z.im} :=
  isOpen_lt continuous_const Complex.continuous_im
private lemma asm_dirichletKernel {V : ℝ → ℝ} (hV : IsL1Potential V) {ζ : ℂ} (hζ : 0 < ζ.im) :
    AEStronglyMeasurable (fun p : ℝ × ℝ ↦
      dirichletKernel (halfLineJost V ζ) (halfLineReg V ζ) (halfLineJost V ζ 0) p.1 p.2) μH2 := by
  have hms : MeasurableSet (Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ)) := measurableSet_Ioi.prod measurableSet_Ioi
  have hθC := continuousOn_halfLineJost hV hζ; have hφC := continuousOn_halfLineReg hV hζ
  rw [halfLineMeasure_def, Measure.prod_restrict]
  refine (AEStronglyMeasurable.piecewise
    (measurableSet_le measurable_fst measurable_snd).nullMeasurableSet
    ((((hφC.comp continuous_fst.continuousOn fun _ (hp : _ ∈ Ioi 0 ×ˢ Ioi 0) ↦ hp.1.le).mul
      (hθC.comp continuous_snd.continuousOn fun _ (hp : _ ∈ Ioi 0 ×ˢ Ioi 0) ↦ hp.2.le)).div_const
      (halfLineJost V ζ 0)).aestronglyMeasurable hms).restrict
    ((((hθC.comp continuous_fst.continuousOn fun _ (hp : _ ∈ Ioi 0 ×ˢ Ioi 0) ↦ hp.1.le).mul
      (hφC.comp continuous_snd.continuousOn fun _ (hp : _ ∈ Ioi 0 ×ˢ Ioi 0) ↦ hp.2.le)).div_const
      (halfLineJost V ζ 0)).aestronglyMeasurable hms).restrict).congr (ae_of_all _ fun p ↦ by
        by_cases h : p.1 ≤ p.2 <;> simp [Set.piecewise, dirichletKernel_def, h])
private lemma int_absV_exp' {V : ℝ → ℝ} (hV : IsL1Potential V) {c : ℝ} (hc : 0 < c) :
    Integrable (fun p : ℝ × ℝ ↦ |V p.1| * Real.exp (-c * |p.1 - p.2|)) μH2 := by
  have ham : AEStronglyMeasurable (fun p : ℝ × ℝ ↦ |V p.1| * Real.exp (-c * |p.1 - p.2|)) μH2 :=
    (int_absV hV).aestronglyMeasurable.comp_fst.mul
      (by fun_prop : Continuous fun p : ℝ × ℝ ↦ Real.exp (-c * |p.1 - p.2|)).aestronglyMeasurable
  rw [integrable_prod_iff ham]
  refine ⟨ae_of_all _ fun x ↦ by
      dsimp only; rw [halfLineMeasure_def]; exact (int_exp_neg_abs hc x).integrableOn.const_mul _,
    ((int_absV hV).mul_const (2 / c)).mono' ham.norm.integral_prod_right' (ae_of_all _ fun x ↦ ?_)⟩
  rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _), halfLineMeasure_def]
  change (∫ y in Ioi (0 : ℝ), ‖|V x| * Real.exp (-c * |x - y|)‖) ≤ _
  rw [setIntegral_congr_fun measurableSet_Ioi fun _ _ ↦ Real.norm_of_nonneg
    (mul_nonneg (abs_nonneg _) (Real.exp_pos _).le), integral_const_mul]
  exact mul_le_mul_of_nonneg_left (integral_exp_neg_abs_le hc x) (abs_nonneg _)
private lemma memLp_dirichletInvRaw {V : ℝ → ℝ} (hV : IsL1Potential V) {ζ : ℂ} (hζ : 0 < ζ.im) :
    MemLp (fun p : ℝ × ℝ ↦ uF V p.1 *
      dirichletKernel (halfLineJost V ζ) (halfLineReg V ζ) (halfLineJost V ζ 0) p.1 p.2 *
      vF V p.2) 2 μH2 := by
  have ham : AEStronglyMeasurable (fun p : ℝ × ℝ ↦ uF V p.1 *
      dirichletKernel (halfLineJost V ζ) (halfLineReg V ζ) (halfLineJost V ζ 0) p.1 p.2 *
      vF V p.2) μH2 :=
    ((asm_u hV).comp_fst.mul (asm_dirichletKernel hV hζ)).mul (asm_v hV).comp_snd
  rw [memLp_two_iff_integrable_sq_norm ham]
  set M := Real.exp (2 * tailL1 V 0 / ‖ζ‖) / (‖ζ‖ * ‖halfLineJost V ζ 0‖)
  refine (((int_absV hV).mul_prod (int_absV hV)).const_mul (M ^ 2)).mono' (ham.norm.pow 2)
    (ae_pos_μH2.mono fun p hp ↦ ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _), norm_mul, norm_mul, mul_pow, mul_pow,
    norm_potFactorU_sq, norm_potFactorV_sq]
  have hG : ‖dirichletKernel (halfLineJost V ζ) (halfLineReg V ζ)
      (halfLineJost V ζ 0) p.1 p.2‖ ≤ M :=
    (norm_dirichletKernel_le hV hζ hp.1.le hp.2.le).trans (mul_le_of_le_one_right (by positivity)
      (Real.exp_le_one_iff.mpr (by nlinarith [abs_nonneg (p.1 - p.2)])))
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (norm_nonneg _) hG 2) (abs_nonneg _)) (abs_nonneg _)).trans_eq (by ring)
private lemma memLp_dirichletMulLeftRaw {V : ℝ → ℝ} (hV : IsL1Potential V) {ζ : ℂ}
    (hζ : 0 < ζ.im) :
    MemLp (fun p : ℝ × ℝ ↦ uF V p.1 *
      dirichletKernel (halfLineJost V ζ) (halfLineReg V ζ) (halfLineJost V ζ 0) p.1 p.2) 2 μH2 := by
  have ham : AEStronglyMeasurable (fun p : ℝ × ℝ ↦ uF V p.1 *
      dirichletKernel (halfLineJost V ζ) (halfLineReg V ζ) (halfLineJost V ζ 0) p.1 p.2) μH2 :=
    (asm_u hV).comp_fst.mul (asm_dirichletKernel hV hζ)
  rw [memLp_two_iff_integrable_sq_norm ham]
  set M := Real.exp (2 * tailL1 V 0 / ‖ζ‖) / (‖ζ‖ * ‖halfLineJost V ζ 0‖)
  refine ((int_absV_exp' hV (by linarith : 0 < 2 * ζ.im)).const_mul (M ^ 2)).mono'
    (ham.norm.pow 2) (ae_pos_μH2.mono fun p hp ↦ ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _), norm_mul, mul_pow, norm_potFactorU_sq]
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _)
    (norm_dirichletKernel_le hV hζ hp.1.le hp.2.le) 2) (abs_nonneg _)).trans_eq ?_
  rw [mul_pow, ← Real.exp_nat_mul, show (2 : ℕ) * (-ζ.im * |p.1 - p.2|) =
    -(2 * ζ.im) * |p.1 - p.2| by push_cast; ring]; ring
/-- Explicit `L^2((0, \infty)^2)` kernel `(x, y) \mapsto u(x) R_V^D(x, y; \zeta^2) v(y)`. -/
noncomputable def birmanSchwingerDirichletInvKernel (V : ℝ → ℝ) (ζ : ℂ) : Lp ℂ 2 μH2 := by
  classical
  exact if h : IsL1Potential V ∧ 0 < ζ.im then
    (memLp_dirichletInvRaw h.1 h.2).toLp (fun p : ℝ × ℝ ↦ uF V p.1 *
      dirichletKernel (halfLineJost V ζ) (halfLineReg V ζ) (halfLineJost V ζ 0) p.1 p.2 *
      vF V p.2) else 0
/-- Explicit `L^2((0, \infty)^2)` kernel `(x, y) \mapsto u(x) R_V^D(x, y; \zeta^2)`. -/
noncomputable def dirichletResMulLeftKernel (V : ℝ → ℝ) (ζ : ℂ) : Lp ℂ 2 μH2 := by
  classical
  exact if h : IsL1Potential V ∧ 0 < ζ.im then
    (memLp_dirichletMulLeftRaw h.1 h.2).toLp (fun p : ℝ × ℝ ↦ uF V p.1 *
      dirichletKernel (halfLineJost V ζ) (halfLineReg V ζ) (halfLineJost V ζ 0) p.1 p.2) else 0
theorem birmanSchwingerDirichletInvKernel_ae_eq {V : ℝ → ℝ} (hV : IsL1Potential V) {ζ : ℂ}
    (hζ : 0 < ζ.im) :
    (birmanSchwingerDirichletInvKernel V ζ : ℝ × ℝ → ℂ) =ᵐ[μH2] fun p ↦ uF V p.1 *
      dirichletKernel (halfLineJost V ζ) (halfLineReg V ζ) (halfLineJost V ζ 0) p.1 p.2 *
      vF V p.2 := by
  classical
  simp only [birmanSchwingerDirichletInvKernel, hV, hζ, and_self, ↓reduceDIte]
  exact (memLp_dirichletInvRaw hV hζ).coeFn_toLp
theorem dirichletResMulLeftKernel_ae_eq {V : ℝ → ℝ} (hV : IsL1Potential V) {ζ : ℂ}
    (hζ : 0 < ζ.im) :
    (dirichletResMulLeftKernel V ζ : ℝ × ℝ → ℂ) =ᵐ[μH2] fun p ↦ uF V p.1 *
      dirichletKernel (halfLineJost V ζ) (halfLineReg V ζ) (halfLineJost V ζ 0) p.1 p.2 := by
  classical
  simp only [dirichletResMulLeftKernel, hV, hζ, and_self, ↓reduceDIte]
  exact (memLp_dirichletMulLeftRaw hV hζ).coeFn_toLp
/-- Perturbed Birman–Schwinger operator `W_V = u R_V^D(\zeta^2) v` on `HalfLineL2`, yielding the
explicit inverse `1 - W_V` of `1 + birmanSchwingerDirichletOp V ζ`. -/
noncomputable def birmanSchwingerDirichletInvOp (V : ℝ → ℝ) (ζ : ℂ) :
    HalfLineL2 →L[ℂ] HalfLineL2 :=
  hsIntegralCLM (birmanSchwingerDirichletInvKernel V ζ)
theorem birmanSchwingerDirichletInvOp_def (V : ℝ → ℝ) (ζ : ℂ) :
    birmanSchwingerDirichletInvOp V ζ = hsIntegralCLM (birmanSchwingerDirichletInvKernel V ζ) := by
  rw [birmanSchwingerDirichletInvOp]
/-- Hilbert–Schmidt operator `u R_V^D(\zeta^2)` on `HalfLineL2`. -/
noncomputable def dirichletResMulLeftOp (V : ℝ → ℝ) (ζ : ℂ) : HalfLineL2 →L[ℂ] HalfLineL2 :=
  hsIntegralCLM (dirichletResMulLeftKernel V ζ)
theorem dirichletResMulLeftOp_def (V : ℝ → ℝ) (ζ : ℂ) :
    dirichletResMulLeftOp V ζ = hsIntegralCLM (dirichletResMulLeftKernel V ζ) := by
  rw [dirichletResMulLeftOp]
/-- Pointwise a.e. representation of `hsIntegralCLM` against a raw kernel representative. -/
theorem hsIntegralCLM_ae_eq_raw {K : Lp ℂ 2 μH2} {raw : ℝ × ℝ → ℂ}
    (hK : (K : ℝ × ℝ → ℂ) =ᵐ[μH2] raw) (f : HalfLineL2) :
    (hsIntegralCLM K f : ℝ → ℂ) =ᵐ[μH] fun x ↦ ∫ y in Ioi (0 : ℝ), raw (x, y) * f y := by
  filter_upwards [hsIntegralCLM_ae_eq K f, Measure.ae_ae_of_ae_prod hK] with x hx hKx
  rw [hx]
  exact (integral_congr_ae (hKx.mono fun _ hy ↦ by rw [hy])).trans
    (congrArg (fun ν ↦ ∫ y, raw (x, y) * f y ∂ν) halfLineMeasure_def)
/-- Pointwise a.e. representation of a composition of two Hilbert–Schmidt integral operators. -/
theorem hsIntegralCLM_comp_ae_eq_raw {K₁ K₂ : Lp ℂ 2 μH2} {r₁ r₂ : ℝ × ℝ → ℂ}
    (h₁ : (K₁ : ℝ × ℝ → ℂ) =ᵐ[μH2] r₁) (h₂ : (K₂ : ℝ × ℝ → ℂ) =ᵐ[μH2] r₂) (f : HalfLineL2) :
    ((hsIntegralCLM K₁ ∘L hsIntegralCLM K₂) f : ℝ → ℂ) =ᵐ[μH] fun x ↦
      ∫ y in Ioi (0 : ℝ), (∫ s in Ioi (0 : ℝ), r₁ (x, s) * r₂ (s, y)) * f y := by
  have h2sw : ∀ᵐ y ∂μH, ∀ᵐ s ∂μH, K₂ (s, y) = r₂ (s, y) := Measure.ae_ae_of_ae_prod
    ((Measure.measurePreserving_swap (μ := μH) (ν := μH)).quasiMeasurePreserving.ae h₂)
  filter_upwards [hsIntegralCLM_comp_ae_eq K₁ K₂ f, Measure.ae_ae_of_ae_prod h₁] with x hx h1x
  rw [hx]
  refine (integral_congr_ae (h2sw.mono fun y h2y ↦ ?_)).trans
    (congrArg (fun ν ↦ ∫ y, (∫ s in Ioi (0 : ℝ), r₁ (x, s) * r₂ (s,
      y)) * f y ∂ν) halfLineMeasure_def)
  congr 1
  exact (integral_congr_ae (by filter_upwards [h1x, h2y] with s hs1 hs2; rw [hs1, hs2])).trans
    (congrArg (fun ν ↦ ∫ s, r₁ (x, s) * r₂ (s, y) ∂ν) halfLineMeasure_def)
private lemma memLp_birmanSchwingerRaw {V : ℝ → ℝ} (hV : IsL1Potential V) {ζ : ℂ} (hζ : 0 < ζ.im) :
    MemLp (fun p : ℝ × ℝ ↦ uF V p.1 * fK ζ p.1 p.2 * vF V p.2) 2 μH2 := by
  have ham : AEStronglyMeasurable (fun p : ℝ × ℝ ↦ uF V p.1 * fK ζ p.1 p.2 * vF V p.2) μH2 :=
    ((asm_u hV).comp_fst.mul (meas_fK ζ).aestronglyMeasurable).mul (asm_v hV).comp_snd
  rw [memLp_two_iff_integrable_sq_norm ham]
  refine (((int_absV hV).mul_prod (int_absV hV)).div_const (‖ζ‖ ^ 2)).mono' (ham.norm.pow 2)
    (ae_pos_μH2.mono fun p hp ↦ ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _), norm_mul, norm_mul, mul_pow, mul_pow,
    norm_potFactorU_sq, norm_potFactorV_sq]
  have hG : ‖fK ζ p.1 p.2‖ ≤ 1 / ‖ζ‖ := (norm_freeDirichletKernel_le hζ hp.1.le hp.2.le).trans
    (div_le_div_of_nonneg_right (Real.exp_le_one_iff.mpr (by nlinarith [abs_nonneg (p.1 - p.2)]))
      (norm_nonneg _))
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (norm_nonneg _) hG 2) (abs_nonneg _)) (abs_nonneg _)).trans_eq (by ring)
private noncomputable def birmanSchwingerDirichletKernel (V : ℝ → ℝ) (ζ : ℂ) : Lp ℂ 2 μH2 := by
  classical
  exact if h : IsL1Potential V ∧ 0 < ζ.im then
    (memLp_birmanSchwingerRaw h.1 h.2).toLp (fun p : ℝ × ℝ ↦ uF V p.1 * fK ζ p.1 p.2 * vF V p.2)
  else 0
private lemma birmanSchwingerDirichletKernel_ae_eq {V : ℝ → ℝ} (hV : IsL1Potential V) {ζ : ℂ}
    (hζ : 0 < ζ.im) :
    (birmanSchwingerDirichletKernel V ζ : ℝ × ℝ → ℂ) =ᵐ[μH2]
      fun p ↦ uF V p.1 * fK ζ p.1 p.2 * vF V p.2 := by
  classical
  simp only [birmanSchwingerDirichletKernel, hV, hζ, and_self, ↓reduceDIte]
  exact (memLp_birmanSchwingerRaw hV hζ).coeFn_toLp
private lemma birmanSchwingerDirichletOp_eq_hsIntegralCLM {V : ℝ → ℝ} (hV : IsL1Potential V)
    {ζ : ℂ} (hζ : 0 < ζ.im) :
    birmanSchwingerDirichletOp V ζ = hsIntegralCLM (birmanSchwingerDirichletKernel V ζ) := by
  ext1 f; refine Lp.ext ?_
  filter_upwards [birmanSchwingerDirichletOp_ae_eq hV hζ f,
    hsIntegralCLM_ae_eq_raw (birmanSchwingerDirichletKernel_ae_eq hV hζ) f] with _ h1 h2
  rw [h1, h2]
/-- Integrability of the perturbed and free Dirichlet kernels against an `L^2` function. -/
theorem integrableOn_dirichlet_sub_free_mul {V : ℝ → ℝ} (hV : IsL1Potential V) {ζ : ℂ}
    (hζ : 0 < ζ.im) (f : HalfLineL2) {x : ℝ} (hx : 0 ≤ x) :
    IntegrableOn (fun y : ℝ ↦
      dirichletKernel (halfLineJost V ζ) (halfLineReg V ζ) (halfLineJost V ζ 0) x y * f y)
      (Ioi (0 : ℝ)) volume ∧
    IntegrableOn (fun y : ℝ ↦ fK ζ x y * f y) (Ioi (0 : ℝ)) volume := by
  have hexp : MemLp (fun y : ℝ ↦ Real.exp (-ζ.im * |x - y|)) 2 μH := by
    have ham : AEStronglyMeasurable (fun y : ℝ ↦ Real.exp (-ζ.im * |x - y|)) μH :=
      (by fun_prop : Continuous fun y : ℝ ↦ Real.exp (-ζ.im * |x - y|)).aestronglyMeasurable
    rw [memLp_two_iff_integrable_sq_norm ham]
    rw [show (fun y : ℝ ↦ ‖Real.exp (-ζ.im * |x - y|)‖ ^ 2) =
        fun y ↦ Real.exp (-(2 * ζ.im) * |x - y|) from funext fun y ↦ by
      rw [Real.norm_of_nonneg (Real.exp_pos _).le, ← Real.exp_nat_mul]; congr 1; push_cast; ring,
      halfLineMeasure_def]
    exact (int_exp_neg_abs (by linarith : 0 < 2 * ζ.im) x).integrableOn
  have hbase : Integrable (fun y : ℝ ↦ Real.exp (-ζ.im * |x - y|) * ‖f y‖) μH :=
    hexp.integrable_mul (Lp.memLp f).norm
  constructor
  · change Integrable _ μH
    refine (hbase.const_mul (Real.exp (2 * tailL1 V 0 / ‖ζ‖) /
        (‖ζ‖ * ‖halfLineJost V ζ 0‖))).mono'
      ((asm_dirichletKernel_row (continuousOn_halfLineJost hV hζ)
        (continuousOn_halfLineReg hV hζ) x).mul (Lp.aestronglyMeasurable f))
      (ae_pos_μH.mono fun y hy ↦ ?_)
    rw [norm_mul, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (norm_dirichletKernel_le hV hζ hx hy.le) (norm_nonneg _)
  · change Integrable _ μH
    refine (hbase.const_mul (1 / ‖ζ‖)).mono'
      ((asm_freeDirichletKernel_row hζ x).mul (Lp.aestronglyMeasurable f))
      (ae_pos_μH.mono fun y hy ↦ ?_)
    rw [norm_mul, show 1 / ‖ζ‖ * (Real.exp (-ζ.im * |x - y|) * ‖f y‖) =
      (Real.exp (-ζ.im * |x - y|) / ‖ζ‖) * ‖f y‖ by ring]
    exact mul_le_mul_of_nonneg_right (norm_freeDirichletKernel_le hζ hx hy.le) (norm_nonneg _)
private lemma birmanSchwingerDirichlet_sub_ae_eq {V : ℝ → ℝ} (hV : IsL1Potential V) {ζ : ℂ}
    (hζ : 0 < ζ.im) :
    ((birmanSchwingerDirichletKernel V ζ - birmanSchwingerDirichletInvKernel V ζ :
        Lp ℂ 2 μH2) : ℝ × ℝ → ℂ) =ᵐ[μH2] fun p ↦
      uF V p.1 * (fK ζ p.1 p.2 -
        dirichletKernel (halfLineJost V ζ) (halfLineReg V ζ) (halfLineJost V ζ 0) p.1 p.2) *
        vF V p.2 := by
  filter_upwards [Lp.coeFn_sub (birmanSchwingerDirichletKernel V ζ)
    (birmanSchwingerDirichletInvKernel V ζ), birmanSchwingerDirichletKernel_ae_eq hV hζ,
    birmanSchwingerDirichletInvKernel_ae_eq hV hζ] with p hp h1 h2
  rw [hp, Pi.sub_apply, h1, h2]; ring
/-- Left inverse identity `(1 + W_0)(1 - W_V) = 1` for the Dirichlet Birman–Schwinger operator. -/
theorem one_add_birmanSchwingerDirichletOp_comp_one_sub_inv {V : ℝ → ℝ} (hV : IsL1Potential V)
    {ζ : ℂ} (hζ : 0 < ζ.im) (hw : halfLineJost V ζ 0 ≠ 0) :
    (1 + birmanSchwingerDirichletOp V ζ) ∘L (1 - birmanSchwingerDirichletInvOp V ζ) = 1 := by
  have hrel : birmanSchwingerDirichletOp V ζ ∘L birmanSchwingerDirichletInvOp V ζ =
      birmanSchwingerDirichletOp V ζ - birmanSchwingerDirichletInvOp V ζ := by
    ext1 f; refine Lp.ext ?_
    rw [birmanSchwingerDirichletOp_eq_hsIntegralCLM hV hζ, birmanSchwingerDirichletInvOp_def,
      ← hsIntegralCLM_sub]
    filter_upwards [hsIntegralCLM_comp_ae_eq_raw (birmanSchwingerDirichletKernel_ae_eq hV hζ)
        (birmanSchwingerDirichletInvKernel_ae_eq hV hζ) f,
      hsIntegralCLM_ae_eq_raw (birmanSchwingerDirichlet_sub_ae_eq hV hζ) f, ae_pos_μH]
      with x hx hsub hxpos
    rw [hx, hsub]; refine setIntegral_congr_fun measurableSet_Ioi fun y hy ↦ ?_
    have hpt := dirichletKernel_second_resolvent_left hV hζ hw hxpos.le hy.le
    have hker : (∫ s in Ioi (0 : ℝ), uF V x * fK ζ x s * vF V s * (uF V s *
        dirichletKernel (halfLineJost V ζ) (halfLineReg V ζ) (halfLineJost V ζ 0) s y *
        vF V y)) = uF V x * (∫ s in Ioi (0 : ℝ), fK ζ x s * (V s : ℂ) *
          dirichletKernel (halfLineJost V ζ) (halfLineReg V ζ) (halfLineJost V ζ 0) s y) *
          vF V y := by
      rw [← integral_const_mul, ← integral_mul_const]
      refine setIntegral_congr_fun measurableSet_Ioi fun s _ ↦ ?_
      linear_combination fK ζ x s *
        dirichletKernel (halfLineJost V ζ) (halfLineReg V ζ) (halfLineJost V ζ 0) s y *
        uF V x * vF V y * potFactorU_mul_potFactorV V s
    rw [hker]; linear_combination uF V x * vF V y * f y * hpt
  ext1 f; have h1 := congrArg (fun T : HalfLineL2 →L[ℂ] HalfLineL2 ↦ T f) hrel
  simp only [comp_apply, add_apply, sub_apply, one_apply_eq_self, map_sub] at h1 ⊢; rw [h1]; abel
/-- Right inverse identity `(1 - W_V)(1 + W_0) = 1` for the Dirichlet Birman–Schwinger operator. -/
theorem one_sub_inv_comp_one_add_birmanSchwingerDirichletOp {V : ℝ → ℝ} (hV : IsL1Potential V)
    {ζ : ℂ} (hζ : 0 < ζ.im) (hw : halfLineJost V ζ 0 ≠ 0) :
    (1 - birmanSchwingerDirichletInvOp V ζ) ∘L (1 + birmanSchwingerDirichletOp V ζ) = 1 := by
  have hrel : birmanSchwingerDirichletInvOp V ζ ∘L birmanSchwingerDirichletOp V ζ =
      birmanSchwingerDirichletOp V ζ - birmanSchwingerDirichletInvOp V ζ := by
    ext1 f; refine Lp.ext ?_
    rw [birmanSchwingerDirichletOp_eq_hsIntegralCLM hV hζ, birmanSchwingerDirichletInvOp_def,
      ← hsIntegralCLM_sub]
    filter_upwards [hsIntegralCLM_comp_ae_eq_raw (birmanSchwingerDirichletInvKernel_ae_eq hV hζ)
        (birmanSchwingerDirichletKernel_ae_eq hV hζ) f,
      hsIntegralCLM_ae_eq_raw (birmanSchwingerDirichlet_sub_ae_eq hV hζ) f, ae_pos_μH]
      with x hx hsub hxpos
    rw [hx, hsub]; refine setIntegral_congr_fun measurableSet_Ioi fun y hy ↦ ?_
    have hpt := dirichletKernel_second_resolvent_right hV hζ hw hxpos.le hy.le
    have hker : (∫ s in Ioi (0 : ℝ), uF V x *
        dirichletKernel (halfLineJost V ζ) (halfLineReg V ζ) (halfLineJost V ζ 0) x s * vF V s *
        (uF V s * fK ζ s y * vF V y)) = uF V x * (∫ s in Ioi (0 : ℝ),
          dirichletKernel (halfLineJost V ζ) (halfLineReg V ζ) (halfLineJost V ζ 0) x s *
          (V s : ℂ) * fK ζ s y) * vF V y := by
      rw [← integral_const_mul, ← integral_mul_const]
      refine setIntegral_congr_fun measurableSet_Ioi fun s _ ↦ ?_
      linear_combination dirichletKernel (halfLineJost V ζ) (halfLineReg V ζ)
        (halfLineJost V ζ 0) x s * fK ζ s y * uF V x * vF V y * potFactorU_mul_potFactorV V s
    rw [hker]; linear_combination uF V x * vF V y * f y * hpt
  ext1 f; have h1 := congrArg (fun T : HalfLineL2 →L[ℂ] HalfLineL2 ↦ T f) hrel
  simp only [comp_apply, add_apply, sub_apply, one_apply_eq_self, map_add] at h1 ⊢; rw [h1]; abel
/-- Whenever `w(\zeta) \neq 0`, `1 + birmanSchwingerDirichletOp V ζ` is invertible with explicit
inverse `1 - birmanSchwingerDirichletInvOp V ζ`. -/
theorem isUnit_one_add_birmanSchwingerDirichletOp {V : ℝ → ℝ} (hV : IsL1Potential V) {ζ : ℂ}
    (hζ : 0 < ζ.im) (hw : halfLineJost V ζ 0 ≠ 0) :
    IsUnit (1 + birmanSchwingerDirichletOp V ζ) :=
  ⟨⟨1 + birmanSchwingerDirichletOp V ζ, 1 - birmanSchwingerDirichletInvOp V ζ,
    one_add_birmanSchwingerDirichletOp_comp_one_sub_inv hV hζ hw,
    one_sub_inv_comp_one_add_birmanSchwingerDirichletOp hV hζ hw⟩, rfl⟩

/-! ### Section 2: Resolvent Difference Factorization, Trace Class,
  and Yafaev `O(t^{-3/2})` Bound -/
/-- Operator-level second resolvent factorization on `HalfLineL2`:
`R_V^D(\zeta^2) - R_0^D(\zeta^2) = -(R_0^D(\zeta^2) v) \circ (u R_V^D(\zeta^2))`. -/
theorem dirichletResOp_sub_freeDirichletResOp_eq_comp {V : ℝ → ℝ} (hV : IsL1Potential V) {ζ : ℂ}
    (hζ : 0 < ζ.im) (hw : halfLineJost V ζ 0 ≠ 0) :
    dirichletResOp V ζ - freeDirichletResOp ζ =
      -(freeResMulRightOp V ζ ∘L dirichletResMulLeftOp V ζ) := by
  ext1 f; refine Lp.ext ?_
  have hθf : IntegrableOn (fun y : ℝ ↦ halfLineJost V ζ y * (f : ℝ → ℂ) y) (Ioi (0 : ℝ)) volume :=
    (memLp_halfLineJost hV hζ).integrable_mul (Lp.memLp f)
  rw [freeResMulRightOp_def, dirichletResMulLeftOp_def]
  filter_upwards [Lp.coeFn_sub (dirichletResOp V ζ f) (freeDirichletResOp ζ f),
    Lp.coeFn_neg ((hsIntegralCLM (freeResMulRightKernel V ζ) ∘L
      hsIntegralCLM (dirichletResMulLeftKernel V ζ)) f),
    dirichletResOp_ae_eq hV hζ hw f, freeDirichletResOp_ae_eq hζ f,
    hsIntegralCLM_comp_ae_eq_raw (freeResMulRightKernel_ae_eq hV hζ)
      (dirichletResMulLeftKernel_ae_eq hV hζ) f, ae_pos_μH] with x hxsub hxneg hxV hx0 hcomp hxpos
  change (dirichletResOp V ζ f - freeDirichletResOp ζ f) x =
    (-((hsIntegralCLM (freeResMulRightKernel V ζ) ∘L
      hsIntegralCLM (dirichletResMulLeftKernel V ζ)) f)) x
  rw [hxsub, Pi.sub_apply, hxneg, Pi.neg_apply, hxV, hx0, hcomp]
  have hφf : IntegrableOn (fun y : ℝ ↦ halfLineReg V ζ y * (f : ℝ → ℂ) y) (Ioc 0 x) volume :=
    integrableOn_cont_mul ((continuousOn_halfLineReg hV hζ).mono fun _ ht ↦ ht.1)
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le hxpos.le).mp
        (intervalIntegrable_coe_halfLineL2 f le_rfl hxpos.le))
  rw [← integral_dirichletKernel_eq_dirichletIntegral hxpos.le hφf
      (hθf.mono_set (Ioi_subset_Ioi hxpos.le)),
    ← integral_sub (integrableOn_dirichlet_sub_free_mul hV hζ f hxpos.le).1
      (integrableOn_dirichlet_sub_free_mul hV hζ f hxpos.le).2, ← integral_neg]
  refine setIntegral_congr_fun measurableSet_Ioi fun y hy ↦ ?_
  have hpt := dirichletKernel_second_resolvent_left hV hζ hw hxpos.le hy.le
  have hker : (∫ s in Ioi (0 : ℝ), fK ζ x s * vF V s * (uF V s *
      dirichletKernel (halfLineJost V ζ) (halfLineReg V ζ) (halfLineJost V ζ 0) s y)) =
      ∫ s in Ioi (0 : ℝ), fK ζ x s * (V s : ℂ) *
        dirichletKernel (halfLineJost V ζ) (halfLineReg V ζ) (halfLineJost V ζ 0) s y :=
    setIntegral_congr_fun measurableSet_Ioi fun s _ ↦ by
      linear_combination fK ζ x s *
        dirichletKernel (halfLineJost V ζ) (halfLineReg V ζ) (halfLineJost V ζ 0) s y *
        potFactorU_mul_potFactorV V s
  rw [hker]; linear_combination (f : ℝ → ℂ) y * hpt
private lemma norm_dirichletResMulLeftKernel_le {V : ℝ → ℝ} (hV : IsL1Potential V) {ζ : ℂ}
    (hζ : 0 < ζ.im) :
    ‖dirichletResMulLeftKernel V ζ‖ ≤
      (Real.exp (2 * tailL1 V 0 / ‖ζ‖) / (‖ζ‖ * ‖halfLineJost V ζ 0‖)) *
        Real.sqrt ((∫ x in Ioi (0 : ℝ), |V x|) / ζ.im) := by
  classical
  set M := Real.exp (2 * tailL1 V 0 / ‖ζ‖) / (‖ζ‖ * ‖halfLineJost V ζ 0‖)
  have hsq : ‖dirichletResMulLeftKernel V ζ‖ ^ 2 ≤
    M ^ 2 * ((∫ x in Ioi (0 : ℝ), |V x|) / ζ.im) := by
    simp only [dirichletResMulLeftKernel, hV, hζ, and_self, ↓reduceDIte]
    rw [norm_toLp_sq_eq_int (memLp_dirichletMulLeftRaw hV hζ)]
    have ham : AEStronglyMeasurable (fun p : ℝ × ℝ ↦ uF V p.1 *
        dirichletKernel (halfLineJost V ζ) (halfLineReg V ζ) (halfLineJost V ζ 0) p.1 p.2) μH2 :=
      (asm_u hV).comp_fst.mul (asm_dirichletKernel hV hζ)
    refine (integral_mono_ae ((memLp_two_iff_integrable_sq_norm ham).mp
        (memLp_dirichletMulLeftRaw hV hζ))
      ((int_absV_exp' hV (by linarith : 0 < 2 * ζ.im)).const_mul (M ^ 2))
      (ae_pos_μH2.mono fun p hp ↦ ?_)).trans ?_
    · dsimp only; rw [norm_mul, mul_pow, norm_potFactorU_sq]
      refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _)
        (norm_dirichletKernel_le hV hζ hp.1.le hp.2.le) 2) (abs_nonneg _)).trans_eq ?_
      rw [mul_pow, ← Real.exp_nat_mul, show (2 : ℕ) * (-ζ.im * |p.1 - p.2|) =
        -(2 * ζ.im) * |p.1 - p.2| by push_cast; ring]; ring
    · rw [integral_const_mul, integral_prod _ (int_absV_exp' hV (by linarith)), halfLineMeasure_def]
      refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg M)
      have hmono : (∫ x in Ioi (0 : ℝ), ∫ y in Ioi (0 : ℝ),
            |V x| * Real.exp (-(2 * ζ.im) * |x - y|)) ≤
          (∫ x in Ioi (0 : ℝ), |V x|) * (2 / (2 * ζ.im)) := by
        rw [← integral_mul_const]
        refine setIntegral_mono_on (int_absV_exp' hV (by linarith)).integral_prod_left
          ((isL1Potential_iff.mp hV).norm.mul_const _) measurableSet_Ioi fun x _ ↦ ?_
        rw [integral_const_mul]
        exact mul_le_mul_of_nonneg_left (integral_exp_neg_abs_le (by linarith) x) (abs_nonneg _)
      exact hmono.trans_eq (by field_simp [hζ.ne'])
  rw [← Real.sqrt_sq (norm_nonneg _)]
  exact (Real.sqrt_le_sqrt hsq).trans_eq (by rw [Real.sqrt_mul (sq_nonneg M),
    Real.sqrt_sq (by positivity)])
/-- Trace-norm bound on `R_V^D(\zeta^2) - R_0^D(\zeta^2)`. -/
theorem nuclearENorm_dirichletResOp_sub_free_le {V : ℝ → ℝ} (hV : IsL1Potential V) {ζ : ℂ}
    (hζ : 0 < ζ.im) (hw : halfLineJost V ζ 0 ≠ 0) :
    (dirichletResOp V ζ - freeDirichletResOp ζ).nuclearENorm ≤
      ENNReal.ofReal (2 * (Real.exp (2 * tailL1 V 0 / ‖ζ‖) / (‖ζ‖ * ‖halfLineJost V ζ 0‖)) *
        ((∫ x in Ioi (0 : ℝ), |V x|) / (ζ.im * ‖ζ‖))) := by
  rw [dirichletResOp_sub_freeDirichletResOp_eq_comp hV hζ hw, nuclearENorm_neg,
    freeResMulRightOp_def, dirichletResMulLeftOp_def]
  refine (nuclearENorm_hs_comp_le _ _).trans (ENNReal.ofReal_le_ofReal ?_)
  have h1 : ‖freeResMulRightKernel V ζ‖ ≤
      Real.sqrt ((∫ x in Ioi (0 : ℝ), |V x|) / (ζ.im * ‖ζ‖ ^ 2)) := by
    rw [← hilbertSchmidtNorm_hsIntegralCLM, ← freeResMulRightOp_def]
    exact hilbertSchmidtNorm_freeResMulRightOp_le hV hζ
  have h2 := norm_dirichletResMulLeftKernel_le hV hζ
  have hI0 : 0 ≤ ∫ x in Ioi (0 : ℝ), |V x| := integral_nonneg fun _ ↦ abs_nonneg _
  have hζpos := norm_zeta_pos' hζ
  have hs : Real.sqrt ((∫ x in Ioi (0 : ℝ), |V x|) / (ζ.im * ‖ζ‖ ^ 2)) *
      Real.sqrt ((∫ x in Ioi (0 : ℝ), |V x|) / ζ.im) =
      (∫ x in Ioi (0 : ℝ), |V x|) / (ζ.im * ‖ζ‖) := by
    rw [← Real.sqrt_mul (by positivity),
      show (∫ x in Ioi (0 : ℝ), |V x|) / (ζ.im * ‖ζ‖ ^ 2) *
          ((∫ x in Ioi (0 : ℝ), |V x|) / ζ.im) =
        ((∫ x in Ioi (0 : ℝ), |V x|) / (ζ.im * ‖ζ‖)) ^ 2 by ring,
      Real.sqrt_sq (by positivity)]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul h1 h2 (norm_nonneg _) (Real.sqrt_nonneg _))
    (by norm_num)).trans_eq ?_
  linear_combination 2 * (Real.exp (2 * tailL1 V 0 / ‖ζ‖) / (‖ζ‖ * ‖halfLineJost V ζ 0‖)) * hs
/-- Single-edge Dirichlet resolvent difference `R_V^D(\zeta^2) - R_0^D(\zeta^2)` is trace class. -/
theorem nuclearENorm_dirichletResOp_sub_free_lt_top {V : ℝ → ℝ} (hV : IsL1Potential V) {ζ : ℂ}
    (hζ : 0 < ζ.im) (hw : halfLineJost V ζ 0 ≠ 0) :
    (dirichletResOp V ζ - freeDirichletResOp ζ).nuclearENorm < ⊤ :=
  (nuclearENorm_dirichletResOp_sub_free_le hV hζ hw).trans_lt ENNReal.ofReal_lt_top
/-- Lower bound `1/2 \le \|w(\zeta)\|` for `\|\zeta\|` sufficiently large in the UHP. -/
theorem halfLineJost_zero_ge_half_of_im_large {V : ℝ → ℝ} (hV : IsL1Potential V) {ζ : ℂ}
    (hζ : 0 < ζ.im) (h1 : 1 ≤ ‖ζ‖) (hbig : 2 * tailL1 V 0 * Real.exp (tailL1 V 0) < ‖ζ‖) :
    (1 / 2 : ℝ) ≤ ‖halfLineJost V ζ 0‖ := by
  have hbd := norm_halfLineJost_sub_free_le hV hζ le_rfl
  rw [freeJost_zero, mul_zero, Real.exp_zero, mul_one] at hbd
  have hexp : Real.exp (tailL1 V 0 / ‖ζ‖) ≤ Real.exp (tailL1 V 0) :=
    Real.exp_le_exp.mpr (div_le_self (tailL1_nonneg V 0) h1)
  have hsub : ‖halfLineJost V ζ 0 - 1‖ ≤ 1 / 2 := by
    refine hbd.trans ?_; rw [div_mul_eq_mul_div, div_le_iff₀ (norm_zeta_pos' hζ)]
    nlinarith [tailL1_nonneg V 0, hexp, hbig]
  have htr := norm_sub_norm_le (1 : ℂ) (halfLineJost V ζ 0)
  rw [norm_one, norm_sub_rev] at htr; linarith
private lemma eventually_halfLineJost_neg_axis_ge_half {V : ℝ → ℝ} (hV : IsL1Potential V) :
    ∀ᶠ t : ℝ in atTop, 1 ≤ t ∧ (1 / 2 : ℝ) ≤ ‖halfLineJost V (I * (Real.sqrt t : ℂ)) 0‖ := by
  filter_upwards [Ici_mem_atTop (max 1 ((2 * tailL1 V 0 * Real.exp (tailL1 V 0)) ^ 2 + 1))]
    with t ht
  have ht1 : 1 ≤ t := le_trans (le_max_left _ _) ht
  have hs1 : 1 ≤ Real.sqrt t := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt ht1
  set ζ : ℂ := I * (Real.sqrt t : ℂ)
  have hζpos : 0 < ζ.im := by simp [ζ, Complex.mul_im]; linarith
  have hζn : ‖ζ‖ = Real.sqrt t := by
    simp [ζ, Complex.norm_I, Complex.norm_real, Real.norm_of_nonneg (by linarith : 0 ≤ Real.sqrt t)]
  have ht0 := tailL1_nonneg V 0
  have hbig : 2 * tailL1 V 0 * Real.exp (tailL1 V 0) < ‖ζ‖ := by
    rw [hζn, ← Real.sqrt_sq (x := 2 * tailL1 V 0 * Real.exp (tailL1 V 0)) (by positivity)]
    exact Real.sqrt_lt_sqrt (sq_nonneg _) (by linarith [le_trans (le_max_right _ _) ht])
  exact ⟨ht1, halfLineJost_zero_ge_half_of_im_large hV hζpos (hζn ▸ hs1) hbig⟩
/-- **Yafaev Lemma 4.5.6 (single edge):** high-energy `O(t^{-3/2})` trace-norm decay of
`R_V^D(-t) - R_0^D(-t)` on the negative real axis `z = -t = (i\sqrt{t})^2`. -/
theorem dirichletResOp_sub_free_nuclearENorm_neg_axis {V : ℝ → ℝ} (hV : IsL1Potential V) :
    ∃ C > 0, ∀ᶠ t : ℝ in atTop,
      (dirichletResOp V (I * (Real.sqrt t : ℂ)) -
          freeDirichletResOp (I * (Real.sqrt t : ℂ))).nuclearENorm < ⊤ ∧
      ((dirichletResOp V (I * (Real.sqrt t : ℂ)) -
          freeDirichletResOp (I * (Real.sqrt t : ℂ))).nuclearENorm).toReal ≤
        C * t ^ (-(3 / 2 : ℝ)) := by
  set I0 := ∫ x in Ioi (0 : ℝ), |V x|
  have hI0 : 0 ≤ I0 := integral_nonneg fun _ ↦ abs_nonneg _
  have ht0 := tailL1_nonneg V 0
  refine ⟨4 * Real.exp (2 * tailL1 V 0) * I0 + 1, by positivity, ?_⟩
  filter_upwards [eventually_halfLineJost_neg_axis_ge_half hV] with t ⟨ht1, hw_ge⟩
  have htpos : 0 < t := by linarith
  have hs1 : 1 ≤ Real.sqrt t := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt ht1
  have hspos : 0 < Real.sqrt t := by linarith
  set ζ : ℂ := I * (Real.sqrt t : ℂ)
  have hζim : ζ.im = Real.sqrt t := by simp [ζ, Complex.mul_im]
  have hζpos : 0 < ζ.im := hζim ▸ hspos
  have hζn : ‖ζ‖ = Real.sqrt t := by
    simp [ζ, Complex.norm_I, Complex.norm_real, Real.norm_of_nonneg hspos.le]
  have hle := nuclearENorm_dirichletResOp_sub_free_le hV hζpos (norm_pos_iff.mp (by linarith))
  refine ⟨hle.trans_lt ENNReal.ofReal_lt_top,
    (ENNReal.toReal_mono ENNReal.ofReal_ne_top hle).trans ?_⟩
  rw [ENNReal.toReal_ofReal (by positivity), hζim, hζn]
  have hexp2 : Real.exp (2 * tailL1 V 0 / Real.sqrt t) ≤ Real.exp (2 * tailL1 V 0) :=
    Real.exp_le_exp.mpr (div_le_self (by positivity) hs1)
  have hpow : (Real.sqrt t * (Real.sqrt t * Real.sqrt t))⁻¹ = t ^ (-(3 / 2 : ℝ)) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add htpos, ← Real.rpow_add htpos,
      show (1 / 2 : ℝ) + ((1 / 2 : ℝ) + (1 / 2 : ℝ)) = 3 / 2 by norm_num, Real.rpow_neg htpos.le]
  have hinv : 1 / ‖halfLineJost V ζ 0‖ ≤ 2 := by rw [div_le_iff₀ (by linarith)]; linarith
  have hfrac : Real.exp (2 * tailL1 V 0 / Real.sqrt t) / (Real.sqrt t * ‖halfLineJost V ζ 0‖) ≤
      2 * Real.exp (2 * tailL1 V 0) / Real.sqrt t := by
    rw [show Real.exp (2 * tailL1 V 0 / Real.sqrt t) / (Real.sqrt t * ‖halfLineJost V ζ 0‖) =
      (Real.exp (2 * tailL1 V 0 / Real.sqrt t) * (1 / ‖halfLineJost V ζ 0‖)) / Real.sqrt t by ring,
      show 2 * Real.exp (2 * tailL1 V 0) / Real.sqrt t =
      (Real.exp (2 * tailL1 V 0) * 2) / Real.sqrt t by ring]; gcongr
  calc
    2 * (Real.exp (2 * tailL1 V 0 / Real.sqrt t) / (Real.sqrt t * ‖halfLineJost V ζ 0‖)) *
        (I0 / (Real.sqrt t * Real.sqrt t))
        ≤ 2 * (2 * Real.exp (2 * tailL1 V 0) / Real.sqrt t) *
            (I0 / (Real.sqrt t * Real.sqrt t)) := by gcongr
    _ = (4 * Real.exp (2 * tailL1 V 0) * I0) * t ^ (-(3 / 2 : ℝ)) := by rw [← hpow]; ring
    _ ≤ (4 * Real.exp (2 * tailL1 V 0) * I0 + 1) * t ^ (-(3 / 2 : ℝ)) :=
        mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg htpos.le _)
/-- The Dirichlet resolvent operator at zero potential equals `freeDirichletResOp`. -/
theorem dirichletResOp_zero_pot_eq_free {ζ : ℂ} (hζ : 0 < ζ.im) :
    dirichletResOp 0 ζ = freeDirichletResOp ζ := by
  have hw0 : halfLineJost 0 ζ 0 ≠ 0 := by
    rw [halfLineJost_zero_pot, freeJost_zero]; exact one_ne_zero
  have h := dirichletResOp_sub_freeDirichletResOp_eq_comp isL1Potential_zero hζ hw0
  have hzero : freeResMulRightOp 0 ζ = 0 := by
    rw [freeResMulRightOp_def]; ext1 f; refine Lp.ext ?_
    filter_upwards [hsIntegralCLM_ae_eq_raw (freeResMulRightKernel_ae_eq isL1Potential_zero hζ) f,
      Lp.coeFn_zero ℂ 2 μH] with x hx hz
    simp only [zero_apply]; rw [hx, hz, Pi.zero_apply]
    rw [setIntegral_congr_fun measurableSet_Ioi (g := fun _ ↦ (0 : ℂ)) fun _ _ ↦ by
      simp [potFactorV_def], integral_zero]
  rw [hzero, zero_comp, neg_zero] at h; exact sub_eq_zero.mp h
private lemma opNorm_edge_lifts_projs :
    ‖edge0Lift‖ ≤ 1 ∧ ‖edge1Lift‖ ≤ 1 ∧ ‖edge0Proj‖ ≤ 1 ∧ ‖edge1Proj‖ ≤ 1 := by
  refine ⟨opNorm_le_bound _ zero_le_one fun u ↦ ?_, opNorm_le_bound _ zero_le_one fun u ↦ ?_,
    opNorm_le_bound _ zero_le_one fun x ↦ ?_, opNorm_le_bound _ zero_le_one fun x ↦ ?_⟩
  · rw [edge0Lift_apply, one_mul, WithLp.prod_norm_eq_of_L2]; simp [Real.sqrt_sq (norm_nonneg u)]
  · rw [edge1Lift_apply, one_mul, WithLp.prod_norm_eq_of_L2]; simp [Real.sqrt_sq (norm_nonneg u)]
  · rw [edge0Proj_apply, one_mul, WithLp.prod_norm_eq_of_L2]
    exact (Real.sqrt_sq (norm_nonneg _)).symm.trans_le
      (Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg _)))
  · rw [edge1Proj_apply, one_mul, WithLp.prod_norm_eq_of_L2]
    exact (Real.sqrt_sq (norm_nonneg _)).symm.trans_le
      (Real.sqrt_le_sqrt (le_add_of_nonneg_left (sq_nonneg _)))
/-- Block-diagonal decomposition of `decoupledDirichletResOp` via edge lifts and projections. -/
theorem decoupledDirichletResOp_eq_block {V₁ V₂ : ℝ → ℝ} (hV₁ : IsL1Potential V₁)
    (hV₂ : IsL1Potential V₂) {ζ : ℂ} (hζ : 0 < ζ.im)
    (hw₁ : halfLineJost V₁ ζ 0 ≠ 0) (hw₂ : halfLineJost V₂ ζ 0 ≠ 0) :
    decoupledDirichletResOp V₁ V₂ ζ =
      edge0Lift ∘L dirichletResOp V₁ ζ ∘L edge0Proj +
      edge1Lift ∘L dirichletResOp V₂ ζ ∘L edge1Proj := by
  have hmem := (LinearPMap.isResolventAt_iff_forall_mem_graph.mp
    (isResolventAt_schrodingerOpD hV₁ hV₂ hζ hw₁ hw₂).1).1
  ext1 f; apply WithLp.ofLp_injective 2
  have hmf := hmem (-f); simp only [neg_apply, map_neg, neg_neg, sub_neg_eq_add] at hmf
  rcases (mem_schrodingerOpD_graph_iff hV₁ hV₂).mp hmf with ⟨ψ₁, ψ₁', ψ₂, ψ₂', hd1, hd2, hb1, hb2⟩
  have huniq : ∀ {W : ℝ → ℝ} (hW : IsL1Potential W) (hw : halfLineJost W ζ 0 ≠ 0)
      {u₀ f₀ : HalfLineL2} {ψ ψ' : ℝ → ℂ},
      HalfLineDomProp W u₀ (ζ ^ 2 • u₀ + f₀) ψ ψ' → ψ 0 = 0 → u₀ = dirichletResOp W ζ f₀ := by
    intro W hW hw u₀ f₀ ψ ψ' hdom hb
    have hd := dirichletResOp_maps_to_dom hW hζ hw f₀
    have hdiff := hdom.add (hd.1.smul (-1 : ℂ))
      (fun _ _ ha hb' ↦ integrableOn_V_mul_continuousOn hW (halfLineDomProp_iff.mp hdom).1 ha hb')
      (fun _ _ ha hb' ↦ integrableOn_V_mul_continuousOn hW
        ((halfLineDomProp_iff.mp hd.1).1.const_smul (-1 : ℂ)) ha hb')
    rw [show (ζ ^ 2 • u₀ + f₀) + (-1 : ℂ) • (ζ ^ 2 • dirichletResOp W ζ f₀ + f₀) =
        ζ ^ 2 • (u₀ + (-1 : ℂ) • dirichletResOp W ζ f₀) by
      simp only [smul_add, neg_one_smul, smul_neg]; abel] at hdiff
    obtain ⟨c, hc_eq, hc0, _⟩ := eq_smul_jostToLp_of_mem_ker hW hζ hdiff
    have hc_zero : c = 0 := by
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hb, hd.2, mul_zero, add_zero] at hc0
      exact (mul_eq_zero.mp hc0.symm).resolve_right hw
    rw [hc_zero, zero_smul, neg_one_smul, add_neg_eq_zero] at hc_eq; exact hc_eq
  refine Prod.ext ?_ ?_
  · simp only [add_apply, comp_apply, edge0Proj_apply, edge1Proj_apply, edge0Lift_apply,
      edge1Lift_apply, WithLp.ofLp_add, Prod.fst_add, add_zero]
    exact huniq hV₁ hw₁ (by simpa only [WithLp.ofLp_add, WithLp.ofLp_smul, Prod.fst_add,
      Prod.smul_fst] using hd1) hb1
  · simp only [add_apply, comp_apply, edge0Proj_apply, edge1Proj_apply, edge0Lift_apply,
      edge1Lift_apply, WithLp.ofLp_add, Prod.snd_add, zero_add]
    exact huniq hV₂ hw₂ (by simpa only [WithLp.ofLp_add, WithLp.ofLp_smul, Prod.snd_add,
      Prod.smul_snd] using hd2) hb2
/-- **Yafaev Lemma 4.5.6 (two-edge decoupled):** high-energy `O(t^{-3/2})` trace-norm decay of
`R_V^D(-t) - R_0^D(-t)` on `TwoEdgeL2`. -/
theorem decoupledDirichletResOp_sub_free_nuclearENorm_neg_axis {V₁ V₂ : ℝ → ℝ}
    (hV₁ : IsL1Potential V₁) (hV₂ : IsL1Potential V₂) :
    ∃ C > 0, ∀ᶠ t : ℝ in atTop,
      (decoupledDirichletResOp V₁ V₂ (I * (Real.sqrt t : ℂ)) -
          decoupledDirichletResOp 0 0 (I * (Real.sqrt t : ℂ))).nuclearENorm < ⊤ ∧
      ((decoupledDirichletResOp V₁ V₂ (I * (Real.sqrt t : ℂ)) -
          decoupledDirichletResOp 0 0 (I * (Real.sqrt t : ℂ))).nuclearENorm).toReal ≤
        C * t ^ (-(3 / 2 : ℝ)) := by
  obtain ⟨C₁, hC₁, h1⟩ := dirichletResOp_sub_free_nuclearENorm_neg_axis hV₁
  obtain ⟨C₂, hC₂, h2⟩ := dirichletResOp_sub_free_nuclearENorm_neg_axis hV₂
  refine ⟨C₁ + C₂, by linarith, ?_⟩
  obtain ⟨hL0, hL1, hP0, hP1⟩ := opNorm_edge_lifts_projs
  have hnorm_le : ∀ (L : HalfLineL2 →L[ℂ] TwoEdgeL2) (P : TwoEdgeL2 →L[ℂ] HalfLineL2)
      (A : HalfLineL2 →L[ℂ] HalfLineL2), ‖L‖ ≤ 1 → ‖P‖ ≤ 1 →
      (L ∘L A ∘L P).nuclearENorm ≤ A.nuclearENorm := fun L P A hL hP ↦ by
    have hL' : ‖L‖ₑ ≤ 1 := by
      rw [← ofReal_norm]; exact (ENNReal.ofReal_le_ofReal hL).trans_eq ENNReal.ofReal_one
    have hP' : ‖P‖ₑ ≤ 1 := by
      rw [← ofReal_norm]; exact (ENNReal.ofReal_le_ofReal hP).trans_eq ENNReal.ofReal_one
    exact (nuclearENorm_comp_left_le L (A ∘L P)).trans
      ((mul_le_mul' hL' (nuclearENorm_comp_right_le A P)).trans
        (by rw [one_mul]; exact (mul_le_mul' le_rfl hP').trans_eq (mul_one _)))
  filter_upwards [h1, h2, eventually_halfLineJost_neg_axis_ge_half hV₁,
    eventually_halfLineJost_neg_axis_ge_half hV₂] with t ht1 ht2 ⟨ht1', hw₁⟩ ⟨_, hw₂⟩
  set ζ : ℂ := I * (Real.sqrt t : ℂ)
  have hζpos : 0 < ζ.im := by simp [ζ, Complex.mul_im, Real.sqrt_pos.mpr (by linarith : 0 < t)]
  have hw0 : halfLineJost 0 ζ 0 ≠ 0 := by
    rw [halfLineJost_zero_pot, freeJost_zero]; exact one_ne_zero
  have hdecomp : decoupledDirichletResOp V₁ V₂ ζ - decoupledDirichletResOp 0 0 ζ =
      edge0Lift ∘L (dirichletResOp V₁ ζ - freeDirichletResOp ζ) ∘L edge0Proj +
      edge1Lift ∘L (dirichletResOp V₂ ζ - freeDirichletResOp ζ) ∘L edge1Proj := by
    rw [decoupledDirichletResOp_eq_block hV₁ hV₂ hζpos (norm_pos_iff.mp (by linarith))
        (norm_pos_iff.mp (by linarith)),
      decoupledDirichletResOp_eq_block isL1Potential_zero isL1Potential_zero hζpos hw0 hw0,
      dirichletResOp_zero_pot_eq_free hζpos]
    ext1 f; simp only [sub_apply, add_apply, comp_apply, map_sub]; abel
  have hle_sum : (decoupledDirichletResOp V₁ V₂ ζ - decoupledDirichletResOp 0 0 ζ).nuclearENorm ≤
      (dirichletResOp V₁ ζ - freeDirichletResOp ζ).nuclearENorm +
      (dirichletResOp V₂ ζ - freeDirichletResOp ζ).nuclearENorm :=
    hdecomp ▸ (nuclearENorm_add_le _ _).trans (add_le_add
      (hnorm_le edge0Lift edge0Proj _ hL0 hP0) (hnorm_le edge1Lift edge1Proj _ hL1 hP1))
  refine ⟨hle_sum.trans_lt (ENNReal.add_lt_top.mpr ⟨ht1.1, ht2.1⟩),
    (ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨ht1.1.ne, ht2.1.ne⟩) hle_sum).trans ?_⟩
  rw [ENNReal.toReal_add ht1.1.ne ht2.1.ne]
  linarith [ht1.2, ht2.2, show (C₁ + C₂) * t ^ (-(3 / 2 : ℝ)) =
    C₁ * t ^ (-(3 / 2 : ℝ)) + C₂ * t ^ (-(3 / 2 : ℝ)) by ring]


end Papers.arxiv_2301_11388
