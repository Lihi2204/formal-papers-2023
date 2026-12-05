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

public import Papers.arxiv_2301_11388.BirmanSchwingerDirichlet

import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.InnerProductSpace.L2.Product

/-!
# Dirichlet Fredholm Determinant and Trace Formula

Establishes the diagonal trace identity for `R_V^D(\zeta^2) - R_0^D(\zeta^2)`, the complex Jacobi
variational derivative of `\det(I + u R_0^D(\zeta^2) v)`, the Dirichlet perturbation determinant
identity `\det(I + u R_0^D(\zeta^2) v) = w(\zeta)`, and the Dirichlet trace formula
`\mathrm{Tr}(R_V^D(\zeta^2) - R_0^D(\zeta^2)) = -\dot{w}(\zeta) / (2\zeta w(\zeta))` under
standard Lean axioms.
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

private lemma norm_zeta_pos' {ζ : ℂ} (hζ : 0 < ζ.im) : 0 < ‖ζ‖ :=
  lt_of_lt_of_le hζ ((le_abs_self _).trans (Complex.abs_im_le_norm ζ))
private lemma zeta_ne_zero' {ζ : ℂ} (hζ : 0 < ζ.im) : ζ ≠ 0 :=
  norm_pos_iff.mp (norm_zeta_pos' hζ)
private lemma ae_pos_μH : ∀ᵐ x : ℝ ∂μH, 0 < x := by
  rw [halfLineMeasure_def]; exact ae_restrict_mem measurableSet_Ioi
private lemma isL1Potential_zero : IsL1Potential (0 : ℝ → ℝ) := by
  rw [isL1Potential_iff]; exact integrableOn_zero
private lemma isOpen_uhp : IsOpen {z : ℂ | 0 < z.im} :=
  isOpen_lt continuous_const Complex.continuous_im

/-! ### Section 3: Diagonal Trace Formula, Jacobi Identity, and `\det(I + W_0) = w(\zeta)` -/
/-- Diagonal trace identity:
`\mathrm{Tr}(R_V^D(\zeta^2) - R_0^D(\zeta^2)) = \int_0^\infty (G_V^D(x, x) - G_0^D(x, x))\,dx`. -/
theorem opTrace_dirichletResOp_sub_free_eq_integral_diag {V : ℝ → ℝ} (hV : IsL1Potential V) {ζ : ℂ}
    (hζ : 0 < ζ.im) (hw : halfLineJost V ζ 0 ≠ 0) :
    opTrace (dirichletResOp V ζ - freeDirichletResOp ζ) =
      ∫ x in Ioi (0 : ℝ),
        (dirichletKernel (halfLineJost V ζ) (halfLineReg V ζ) (halfLineJost V ζ 0) x x -
          freeDirichletKernel ζ x x) := by
  obtain ⟨ι, ⟨b⟩⟩ := exists_hilbertBasis ℂ HalfLineL2
  rw [dirichletResOp_sub_freeDirichletResOp_eq_comp hV hζ hw, opTrace_neg, freeResMulRightOp_def,
    dirichletResMulLeftOp_def,
    opTrace_eq_tsum_hilbertBasis b ((nuclearENorm_hs_comp_le _ _).trans_lt ENNReal.ofReal_lt_top),
    tsum_inner_comp_hsIntegralCLM b]
  have hae : (fun p : ℝ × ℝ ↦ freeResMulRightKernel V ζ p.swap *
      dirichletResMulLeftKernel V ζ p) =ᵐ[μH2] fun p ↦
        fK ζ p.2 p.1 * (V p.1 : ℂ) *
          dirichletKernel (halfLineJost V ζ) (halfLineReg V ζ) (halfLineJost V ζ 0) p.1 p.2 := by
    filter_upwards [(Measure.measurePreserving_swap (μ := μH) (ν := μH)).quasiMeasurePreserving.ae
      (freeResMulRightKernel_ae_eq hV hζ), dirichletResMulLeftKernel_ae_eq hV hζ] with p hp1 hp2
    change freeResMulRightKernel V ζ p.swap = _ at hp1
    rw [hp1, hp2]; dsimp only [Prod.swap]
    have huv := potFactorU_mul_potFactorV V p.1
    linear_combination fK ζ p.2 p.1 *
      dirichletKernel (halfLineJost V ζ) (halfLineReg V ζ) (halfLineJost V ζ 0) p.1 p.2 * huv
  have hint : Integrable (fun p : ℝ × ℝ ↦ fK ζ p.2 p.1 * (V p.1 : ℂ) *
      dirichletKernel (halfLineJost V ζ) (halfLineReg V ζ) (halfLineJost V ζ 0) p.1 p.2) μH2 :=
    (((Lp.memLp (freeResMulRightKernel V ζ)).comp_measurePreserving
      Measure.measurePreserving_swap).integrable_mul
        (Lp.memLp (dirichletResMulLeftKernel V ζ))).congr hae
  rw [integral_congr_ae hae, integral_prod_symm _ hint, halfLineMeasure_def, ← integral_neg]
  refine setIntegral_congr_fun measurableSet_Ioi fun x hx ↦ ?_
  rw [dirichletKernel_second_resolvent_left hV hζ hw hx.le hx.le]
private lemma opTrace_inv_comp_deriv_eq {V : ℝ → ℝ} (hV : IsL1Potential V) {ζ : ℂ}
    (hζ : 0 < ζ.im) (hw : halfLineJost V ζ 0 ≠ 0) :
    opTrace ((1 - birmanSchwingerDirichletInvOp V ζ) ∘L
        (freeResMulLeftOp V ζ ∘L freeResMulRightOp V ζ)) =
      -opTrace (dirichletResOp V ζ - freeDirichletResOp ζ) := by
  have h1 : (1 - birmanSchwingerDirichletInvOp V ζ) ∘L freeResMulLeftOp V ζ =
      dirichletResMulLeftOp V ζ := by
    ext1 f; refine Lp.ext ?_
    rw [show (1 - birmanSchwingerDirichletInvOp V ζ) ∘L freeResMulLeftOp V ζ =
        freeResMulLeftOp V ζ - birmanSchwingerDirichletInvOp V ζ ∘L freeResMulLeftOp V ζ by
      ext1 x; simp [ContinuousLinearMap.comp_apply],
      birmanSchwingerDirichletInvOp_def, freeResMulLeftOp_def, dirichletResMulLeftOp_def]
    filter_upwards [Lp.coeFn_sub (hsIntegralCLM (freeResMulLeftKernel V ζ) f)
        ((hsIntegralCLM (birmanSchwingerDirichletInvKernel V ζ) ∘L
          hsIntegralCLM (freeResMulLeftKernel V ζ)) f),
      hsIntegralCLM_ae_eq_raw (freeResMulLeftKernel_ae_eq hV hζ) f,
      hsIntegralCLM_comp_ae_eq_raw (birmanSchwingerDirichletInvKernel_ae_eq hV hζ)
        (freeResMulLeftKernel_ae_eq hV hζ) f,
      hsIntegralCLM_ae_eq_raw (dirichletResMulLeftKernel_ae_eq hV hζ) f, ae_pos_μH]
      with x hxsub hxL hcomp hxD hxpos
    change (hsIntegralCLM (freeResMulLeftKernel V ζ) f -
      (hsIntegralCLM (birmanSchwingerDirichletInvKernel V ζ) ∘L
        hsIntegralCLM (freeResMulLeftKernel V ζ)) f) x = _
    rw [hxsub, Pi.sub_apply, hxL, hcomp, hxD]
    have hpt_ker : ∀ y, 0 ≤ y → (∫ s in Ioi (0 : ℝ), uF V x *
        dirichletKernel (halfLineJost V ζ) (halfLineReg V ζ) (halfLineJost V ζ 0) x s * vF V s *
        (uF V s * fK ζ s y)) = uF V x * (fK ζ x y -
          dirichletKernel (halfLineJost V ζ) (halfLineReg V ζ) (halfLineJost V ζ 0) x y) :=
      fun y hy ↦ by
        have hker : (∫ s in Ioi (0 : ℝ), uF V x *
            dirichletKernel (halfLineJost V ζ) (halfLineReg V ζ) (halfLineJost V ζ 0) x s *
            vF V s * (uF V s * fK ζ s y)) = uF V x * ∫ s in Ioi (0 : ℝ),
              dirichletKernel (halfLineJost V ζ) (halfLineReg V ζ) (halfLineJost V ζ 0) x s *
              (V s : ℂ) * fK ζ s y := by
          rw [← integral_const_mul]
          refine setIntegral_congr_fun measurableSet_Ioi fun s _ ↦ ?_
          linear_combination uF V x *
            dirichletKernel (halfLineJost V ζ) (halfLineReg V ζ) (halfLineJost V ζ 0) x s *
            fK ζ s y * potFactorU_mul_potFactorV V s
        rw [hker]
        linear_combination uF V x * dirichletKernel_second_resolvent_right hV hζ hw hxpos.le hy
    have hmul := integrableOn_dirichlet_sub_free_mul hV hζ f hxpos.le
    have hi1 : IntegrableOn (fun y : ℝ ↦ uF V x * fK ζ x y * f y) (Ioi (0 : ℝ)) volume :=
      IntegrableOn.congr_fun (hmul.2.const_mul (uF V x)) (fun _ _ ↦ by ring) measurableSet_Ioi
    have hi2 : IntegrableOn (fun y : ℝ ↦ (∫ s in Ioi (0 : ℝ), uF V x *
        dirichletKernel (halfLineJost V ζ) (halfLineReg V ζ) (halfLineJost V ζ 0) x s * vF V s *
        (uF V s * fK ζ s y)) * f y) (Ioi (0 : ℝ)) volume :=
      IntegrableOn.congr_fun ((hmul.2.sub hmul.1).const_mul (uF V x))
        (fun y hy ↦ by simp only [Pi.sub_apply, hpt_ker y hy.le]; ring) measurableSet_Ioi
    rw [← integral_sub hi1 hi2]
    refine setIntegral_congr_fun measurableSet_Ioi fun y hy ↦ ?_; rw [hpt_ker y hy.le]; ring
  rw [← comp_assoc, h1, dirichletResOp_sub_freeDirichletResOp_eq_comp hV hζ hw, opTrace_neg,
    neg_neg]
  obtain ⟨ι, ⟨b⟩⟩ := exists_hilbertBasis ℂ HalfLineL2
  exact opTrace_comp_comm_of_hs
    (by rw [dirichletResMulLeftOp_def,
      hilbertSchmidtEnergy_hsIntegralCLM b]; exact ENNReal.pow_ne_top eNorm_ne_top)
    (hilbertSchmidtEnergy_freeResMulRightOp_ne_top b V ζ)
/-- **Complex Jacobi derivative of the Dirichlet Fredholm determinant** in the spectral variable
`z = \zeta^2`:
`\frac{d}{dz} \det(I + W_0(\sqrt{z})) =
  -\det(I + W_0(\zeta)) \cdot \mathrm{Tr}(R_V^D(\zeta^2) - R_0^D(\zeta^2))`. -/
theorem hasDerivAt_opFredholmDet_birmanSchwingerDirichlet_sq {V : ℝ → ℝ} (hV : IsL1Potential V)
    {ζ₀ : ℂ} (hζ₀ : 0 < ζ₀.im) (hw : halfLineJost V ζ₀ 0 ≠ 0) :
    HasDerivAt (fun z : ℂ ↦ opFredholmDet (birmanSchwingerDirichletOp V (uhpSqrt z)))
      (-(opFredholmDet (birmanSchwingerDirichletOp V ζ₀) *
        opTrace (dirichletResOp V ζ₀ - freeDirichletResOp ζ₀))) (ζ₀ ^ 2) := by
  let u : (HalfLineL2 →L[ℂ] HalfLineL2)ˣ :=
    ⟨1 + birmanSchwingerDirichletOp V ζ₀, 1 - birmanSchwingerDirichletInvOp V ζ₀,
      one_add_birmanSchwingerDirichletOp_comp_one_sub_inv hV hζ₀ hw,
      one_sub_inv_comp_one_add_birmanSchwingerDirichletOp hV hζ₀ hw⟩
  have hAz₀ : (birmanSchwingerDirichletOp V (uhpSqrt (ζ₀ ^ 2))).nuclearENorm < ∞ := by
    rw [uhpSqrt_sq_eq hζ₀]
    exact (nuclearENorm_birmanSchwingerDirichletOp_le hV hζ₀).trans_lt ENNReal.ofReal_lt_top
  have hA' : (freeResMulLeftOp V ζ₀ ∘L freeResMulRightOp V ζ₀).nuclearENorm < ∞ := by
    rw [freeResMulLeftOp_def, freeResMulRightOp_def]
    exact (nuclearENorm_hs_comp_le _ _).trans_lt ENNReal.ofReal_lt_top
  have hζt : Tendsto (fun w : ℂ ↦ uhpSqrt (ζ₀ ^ 2 + w)) (𝓝 0) (𝓝 ζ₀) := by
    have hc := (continuousAt_uhpSqrt_sq hζ₀).tendsto; rw [uhpSqrt_sq_eq hζ₀] at hc
    have hadd : Tendsto (fun w : ℂ ↦ ζ₀ ^ 2 + w) (𝓝 0) (𝓝 (ζ₀ ^ 2)) := by
      have h := (tendsto_const_nhds (x := ζ₀ ^ 2)).add (tendsto_id (x := 𝓝 (0 : ℂ)))
      simpa only [id_eq, add_zero] using h
    exact hc.comp hadd
  have hA_near : ∀ᶠ w in 𝓝 (0 : ℂ),
      (birmanSchwingerDirichletOp V (uhpSqrt (ζ₀ ^ 2 + w))).nuclearENorm < ∞ :=
    Filter.Eventually.mono (hζt (isOpen_uhp.mem_nhds hζ₀)) fun _ him ↦
      (nuclearENorm_birmanSchwingerDirichletOp_le hV him).trans_lt ENNReal.ofReal_lt_top
  have hjac := hasDerivAt_opFredholmDet_of_tendsto_nuclearENorm
    (A := fun z : ℂ ↦ birmanSchwingerDirichletOp V (uhpSqrt z)) (z₀ := ζ₀ ^ 2)
    hAz₀ hA' hA_near
    (by simpa only [uhpSqrt_sq_eq hζ₀] using
      tendsto_nuclearENorm_birmanSchwingerDirichletOp_deriv hV hζ₀)
    (u := u) (by simp only [u, uhpSqrt_sq_eq hζ₀])
  rw [uhpSqrt_sq_eq hζ₀] at hjac
  change HasDerivAt _ (opFredholmDet (birmanSchwingerDirichletOp V ζ₀) *
    opTrace ((1 - birmanSchwingerDirichletInvOp V ζ₀) ∘L
      (freeResMulLeftOp V ζ₀ ∘L freeResMulRightOp V ζ₀))) (ζ₀ ^ 2) at hjac
  rwa [opTrace_inv_comp_deriv_eq hV hζ₀ hw, mul_neg] at hjac
/-- **Complex Jacobi derivative in the momentum variable `\zeta`**:
`\frac{d}{d\zeta} \det(I + W_0(\zeta)) =
  -2\zeta \det(I + W_0(\zeta)) \cdot \mathrm{Tr}(R_V^D(\zeta^2) - R_0^D(\zeta^2))`. -/
theorem hasDerivAt_opFredholmDet_birmanSchwingerDirichlet {V : ℝ → ℝ} (hV : IsL1Potential V)
    {ζ₀ : ℂ} (hζ₀ : 0 < ζ₀.im) (hw : halfLineJost V ζ₀ 0 ≠ 0) :
    HasDerivAt (fun ζ : ℂ ↦ opFredholmDet (birmanSchwingerDirichletOp V ζ))
      (-(2 * ζ₀) * opFredholmDet (birmanSchwingerDirichletOp V ζ₀) *
        opTrace (dirichletResOp V ζ₀ - freeDirichletResOp ζ₀)) ζ₀ := by
  have hsq : HasDerivAt (fun ζ : ℂ ↦ ζ ^ 2) (2 * ζ₀) ζ₀ := by
    simpa [pow_one] using hasDerivAt_pow 2 ζ₀
  have hcomp : HasDerivAt
      (fun ζ : ℂ ↦ opFredholmDet (birmanSchwingerDirichletOp V (uhpSqrt (ζ ^ 2))))
      (-(opFredholmDet (birmanSchwingerDirichletOp V ζ₀) *
        opTrace (dirichletResOp V ζ₀ - freeDirichletResOp ζ₀)) * (2 * ζ₀)) ζ₀ :=
    HasDerivAt.comp (h₂ := fun z : ℂ ↦ opFredholmDet (birmanSchwingerDirichletOp V (uhpSqrt z)))
      (h := fun ζ : ℂ ↦ ζ ^ 2) ζ₀
      (hasDerivAt_opFredholmDet_birmanSchwingerDirichlet_sq hV hζ₀ hw) hsq
  refine (hcomp.congr_of_eventuallyEq
    (Filter.Eventually.mono (isOpen_uhp.mem_nhds hζ₀) fun ζ hζ ↦ by
      dsimp only; rw [uhpSqrt_sq_eq hζ])).congr_deriv ?_; ring
private lemma truncPot_support_zero {V : ℝ → ℝ} {R t : ℝ} (ht : R < t) : truncPot V R t = 0 := by
  rw [truncPot_def, Set.indicator_of_notMem]; exact fun h ↦ not_lt_of_ge h.2 ht
private lemma truncPot_tail_sol {V : ℝ → ℝ} (hV : IsL1Potential V) {R : ℝ} (hR : 0 ≤ R) {ζ : ℂ}
    (hζ : 0 < ζ.im) (hw : halfLineJost (truncPot V R) ζ 0 ≠ 0) :
    ∃ c : ℂ, (∀ x, R ≤ x → halfLineReg (truncPot V R) ζ x / halfLineJost (truncPot V R) ζ 0 -
        freeRegular ζ x = c * freeJost ζ x) ∧
      (∀ x, R ≤ x → halfLineRegDeriv (truncPot V R) ζ x / halfLineJost (truncPot V R) ζ 0 -
        freeRegularDeriv ζ x = c * freeJostDeriv ζ x) := by
  set W := truncPot V R; have hW : IsL1Potential W := hV.truncPot R; set w := halfLineJost W ζ 0
  set u : ℝ → ℂ := fun x ↦ halfLineReg W ζ x / w - freeRegular ζ x
  set u' : ℝ → ℂ := fun x ↦ halfLineRegDeriv W ζ x / w - freeRegularDeriv ζ x
  have hWconst : ∀ {a b : ℝ} {g g' : ℝ → ℂ}, R ≤ a → a ≤ b →
      CaratheodorySol 0 (ζ ^ 2) g g' →
      wronskian g g' u u' b = wronskian g g' u u' a := fun {a b g g'} ha hab hg ↦ by
    have h10 : wronskian g g' (halfLineReg W ζ) (halfLineRegDeriv W ζ) b -
        wronskian g g' (halfLineReg W ζ) (halfLineRegDeriv W ζ) a = 0 :=
      (wronskian_caratheodory_sub_pot isL1Potential_zero hW (le_trans hR ha) hab hg
        (caratheodorySol_halfLineReg hW hζ)).trans <|
      (intervalIntegral.integral_congr_ae (ae_of_all _ fun t ht ↦ by
        rw [uIoc_of_le hab] at ht; simp [W, truncPot_support_zero (lt_of_le_of_lt ha ht.1)])).trans
        intervalIntegral.integral_zero
    have h20 : wronskian g g' (freeRegular ζ) (freeRegularDeriv ζ) b -
        wronskian g g' (freeRegular ζ) (freeRegularDeriv ζ) a = 0 := by
      simpa using wronskian_caratheodory_sub_pot isL1Potential_zero isL1Potential_zero
        (le_trans hR ha) hab hg (caratheodorySol_freeRegular hζ)
    simp only [wronskian_apply, u, u'] at h10 h20 ⊢; linear_combination h10 / w - h20
  have hW1 : ∀ x, R ≤ x → wronskian (freeJost ζ) (freeJostDeriv ζ) u u' x = 0 := fun x hx ↦ by
    have h1 := wronskian_halfLineJost_halfLineReg_eq hW hζ (le_trans hR hx)
    have h2 := wronskian_freeJost_freeRegular ζ x
    rw [wronskian_apply,
      halfLineJost_eq_free_of_support_le (fun _ ht ↦ truncPot_support_zero ht) ζ hx,
      halfLineJostDeriv_eq_free_of_support_le (fun _ ht ↦ truncPot_support_zero ht) ζ hx] at h1
    rw [wronskian_apply] at h2 ⊢; simp only [u, u', w] at h1 h2 ⊢
    have hw' : halfLineJost W ζ 0 ≠ 0 := hw
    field_simp [hw']; linear_combination h1 - halfLineJost W ζ 0 * h2
  have hpsi : CaratheodorySol 0 (ζ ^ 2) (fun x ↦ exp (-I * ζ * (x : ℂ)))
      (fun x ↦ -I * ζ * exp (-I * ζ * (x : ℂ))) := by
    have hd1 : ∀ x : ℝ, HasDerivAt (fun t : ℝ ↦ exp (-I * ζ * (t : ℂ)))
        (-I * ζ * exp (-I * ζ * (x : ℂ))) x := fun x ↦ by
      simpa [mul_comm] using ((hasDerivAt_id (x : ℝ)).ofReal_comp.const_mul (-I * ζ)).cexp
    have hd2 : ∀ x : ℝ, HasDerivAt (fun t : ℝ ↦ -I * ζ * exp (-I * ζ * (t : ℂ)))
        ((-ζ ^ 2) * exp (-I * ζ * (x : ℂ))) x := fun x ↦
      ((hd1 x).const_mul (-I * ζ)).congr_deriv (by
        linear_combination (ζ ^ 2 * exp (-I * ζ * (x : ℂ))) * I_sq)
    exact ⟨(by fun_prop : Continuous fun x : ℝ ↦ exp (-I * ζ * (x : ℂ))).continuousOn,
      (by fun_prop : Continuous fun x : ℝ ↦ -I * ζ * exp (-I * ζ * (x : ℂ))).continuousOn,
      fun a b _ _ ↦ (intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ ↦ hd1 x)
        ((by fun_prop : Continuous fun x : ℝ ↦ -I * ζ * exp (-I * ζ * (x : ℂ))).intervalIntegrable
          a b)).symm,
      fun a b _ _ ↦ by
        simpa using (intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ ↦ hd2 x)
          ((by fun_prop : Continuous fun x : ℝ ↦
            (-ζ ^ 2) * exp (-I * ζ * (x : ℂ))).intervalIntegrable a b)).symm⟩
  set c : ℂ := wronskian (fun x ↦ exp (-I * ζ * (x : ℂ)))
    (fun x ↦ -I * ζ * exp (-I * ζ * (x : ℂ))) u u' R / (2 * I * ζ)
  have hu : ∀ x, R ≤ x → u x = c * freeJost ζ x := fun x hx ↦ by
    have hW2 := hWconst le_rfl hx hpsi; have hW1x := hW1 x hx
    simp only [wronskian_apply, freeJost_def, freeJostDeriv_def] at hW1x hW2 ⊢
    have h2Iζ : 2 * I * ζ ≠ 0 := mul_ne_zero (mul_ne_zero two_ne_zero I_ne_zero) (zeta_ne_zero' hζ)
    have hexp : exp (I * ζ * (x : ℂ)) * exp (-I * ζ * (x : ℂ)) = 1 := by
      rw [← Complex.exp_add]; simp
    have h1 : u' x - I * ζ * u x = 0 := by
      linear_combination exp (-I * ζ * (x : ℂ)) * hW1x - (u' x - I * ζ * u x) * hexp
    have hcomb : (2 * I * ζ) * u x = exp (I * ζ * (x : ℂ)) *
        (exp (-I * ζ * (x : ℂ)) * u' x - -I * ζ * exp (-I * ζ * (x : ℂ)) * u x) := by
      linear_combination -h1 - (u' x + I * ζ * u x) * hexp
    rw [hW2] at hcomb
    simp only [c, wronskian_apply]
    rw [div_mul_eq_mul_div, eq_div_iff h2Iζ]
    linear_combination hcomb
  refine ⟨c, hu, fun x hx ↦ ?_⟩
  have hW1x := hW1 x hx; rw [wronskian_apply, hu x hx] at hW1x
  exact mul_left_cancel₀ (a := freeJost ζ x) (by rw [freeJost_def]; exact Complex.exp_ne_zero _)
    (by linear_combination hW1x)
private lemma truncPot_diag_split {V : ℝ → ℝ} (hV : IsL1Potential V) {R : ℝ} (hR : 0 ≤ R)
    {ζ z c : ℂ} (hζ : 0 < ζ.im) (hz : 0 < z.im)
    (hc : ∀ x, R ≤ x → halfLineReg (truncPot V R) ζ x / halfLineJost (truncPot V R) ζ 0 -
      freeRegular ζ x = c * freeJost ζ x) :
    let W := truncPot V R; let w := halfLineJost W ζ 0
    (∀ x ∈ Ioi R, halfLineJost W z x * halfLineReg W ζ x / w - freeJost z x * freeRegular ζ x =
      c * exp ((I * (z + ζ)) * (x : ℂ))) ∧
    (∫ x in Ioi (0 : ℝ),
        (halfLineJost W z x * halfLineReg W ζ x / w - freeJost z x * freeRegular ζ x)) =
      (∫ x in Ioc (0 : ℝ) R,
        (halfLineJost W z x * halfLineReg W ζ x / w - freeJost z x * freeRegular ζ x)) +
      (∫ x in Ioi R,
        (halfLineJost W z x * halfLineReg W ζ x / w - freeJost z x * freeRegular ζ x)) := by
  dsimp only; set W := truncPot V R; have hW : IsL1Potential W := hV.truncPot R
  set w := halfLineJost W ζ 0
  have hIoi_eq : ∀ x ∈ Ioi R, halfLineJost W z x * halfLineReg W ζ x / w -
      freeJost z x * freeRegular ζ x = c * exp ((I * (z + ζ)) * (x : ℂ)) := fun x hx ↦ by
    rw [halfLineJost_eq_free_of_support_le (fun _ ht ↦ truncPot_support_zero ht) z hx.le,
      show freeJost z x * halfLineReg W ζ x / w - freeJost z x * freeRegular ζ x =
        freeJost z x * (halfLineReg W ζ x / w - freeRegular ζ x) by ring,
      hc x hx.le, freeJost_def, freeJost_def,
      show exp (I * z * (x : ℂ)) * (c * exp (I * ζ * (x : ℂ))) =
        c * (exp (I * z * (x : ℂ)) * exp (I * ζ * (x : ℂ))) by ring, ← Complex.exp_add]
    congr 2; ring
  have hint_oc : IntegrableOn (fun x : ℝ ↦ halfLineJost W z x * halfLineReg W ζ x / w -
      freeJost z x * freeRegular ζ x) (Ioc 0 R) volume :=
    (((((continuousOn_halfLineJost hW hz).mono fun _ (ht : _ ∈ Icc 0 R) ↦ ht.1).mul
      ((continuousOn_halfLineReg hW hζ).mono fun _ (ht : _ ∈ Icc 0 R) ↦ ht.1)).div_const w).sub
      (((caratheodorySol_freeJost hz).cont.mono fun _ (ht : _ ∈ Icc 0 R) ↦ ht.1).mul
        ((caratheodorySol_freeRegular hζ).cont.mono fun _ (ht : _ ∈ Icc 0 R) ↦
          ht.1))).integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have hint_oi : IntegrableOn (fun x : ℝ ↦ halfLineJost W z x * halfLineReg W ζ x / w -
      freeJost z x * freeRegular ζ x) (Ioi R) volume :=
    IntegrableOn.congr_fun ((integrableOn_exp_mul_complex_Ioi
      (by simp [Complex.mul_re]; linarith) R).const_mul c)
      (fun x hx ↦ (hIoi_eq x hx).symm) measurableSet_Ioi
  exact ⟨hIoi_eq, by
    rw [show Ioi (0 : ℝ) = Ioc 0 R ∪ Ioi R from (Ioc_union_Ioi_eq_Ioi hR).symm,
      setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi hint_oc hint_oi]⟩
private lemma integral_diag_truncPot_pair {V : ℝ → ℝ} (hV : IsL1Potential V) {R : ℝ} (hR : 0 ≤ R)
    {ζ z : ℂ} (hζ : 0 < ζ.im) (hz : 0 < z.im) (hw : halfLineJost (truncPot V R) ζ 0 ≠ 0) :
    (z ^ 2 - ζ ^ 2) * ∫ x in Ioi (0 : ℝ),
      (halfLineJost (truncPot V R) z x * halfLineReg (truncPot V R) ζ x /
          halfLineJost (truncPot V R) ζ 0 - freeJost z x * freeRegular ζ x) =
      -(halfLineJost (truncPot V R) z 0 / halfLineJost (truncPot V R) ζ 0 - 1) := by
  set W := truncPot V R; have hW : IsL1Potential W := hV.truncPot R
  set w := halfLineJost W ζ 0; set φ := halfLineReg W ζ; set φ' := halfLineRegDeriv W ζ
  set φ₀ := freeRegular ζ; set φ₀' := freeRegularDeriv ζ
  obtain ⟨c, hc, hc'⟩ := truncPot_tail_sol hV hR hζ hw
  obtain ⟨hIoi_eq, hsplit⟩ := truncPot_diag_split hV hR hζ hz hc
  have hIoc : (z ^ 2 - ζ ^ 2) * ∫ x in Ioc (0 : ℝ) R,
      (halfLineJost W z x * φ x / w - freeJost z x * φ₀ x) =
      -(halfLineJost W z 0 / w - 1) +
        (freeJost z R * (φ' R / w - φ₀' R) - freeJostDeriv z R * (φ R / w - φ₀ R)) := by
    have h1' : (z ^ 2 - ζ ^ 2) * ∫ x in (0 : ℝ)..R, halfLineJost W z x * φ x =
        wronskian (halfLineJost W z) (halfLineJostDeriv W z) φ φ' R -
          wronskian (halfLineJost W z) (halfLineJostDeriv W z) φ φ' 0 := by
      rw [wronskian_caratheodory_sub_pot hW hW le_rfl hR (caratheodorySol_halfLineJost hW hz)
        (caratheodorySol_halfLineReg hW hζ), ← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_congr fun _ _ ↦ by ring
    have h2' : (z ^ 2 - ζ ^ 2) * ∫ x in (0 : ℝ)..R, freeJost z x * φ₀ x =
        wronskian (freeJost z) (freeJostDeriv z) φ₀ φ₀' R -
          wronskian (freeJost z) (freeJostDeriv z) φ₀ φ₀' 0 := by
      rw [wronskian_caratheodory_sub_pot isL1Potential_zero isL1Potential_zero le_rfl hR
        (caratheodorySol_freeJost hz) (caratheodorySol_freeRegular hζ),
        ← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_congr fun _ _ ↦ by ring
    have hint1 : IntervalIntegrable (fun x : ℝ ↦ halfLineJost W z x * φ x / w) volume 0 R :=
      (((((continuousOn_halfLineJost hW hz).mono fun _ (ht : _ ∈ Icc 0 R) ↦ ht.1).mul
        ((continuousOn_halfLineReg hW hζ).mono fun _ (ht : _ ∈ Icc 0 R) ↦
          ht.1)).div_const w).intervalIntegrable_of_Icc hR)
    have hint2 : IntervalIntegrable (fun x : ℝ ↦ freeJost z x * φ₀ x) volume 0 R :=
      ((((caratheodorySol_freeJost hz).cont.mono fun _ (ht : _ ∈ Icc 0 R) ↦ ht.1).mul
        ((caratheodorySol_freeRegular hζ).cont.mono fun _ (ht : _ ∈ Icc 0 R) ↦
          ht.1)).intervalIntegrable_of_Icc hR)
    rw [← intervalIntegral.integral_of_le hR, intervalIntegral.integral_sub hint1 hint2,
      intervalIntegral.integral_div, mul_sub, ← mul_div_assoc, h1', h2']
    simp only [wronskian_apply, W, φ, φ', φ₀, φ₀',
      halfLineJost_eq_free_of_support_le (fun _ ht ↦ truncPot_support_zero ht) z le_rfl,
      halfLineJostDeriv_eq_free_of_support_le (fun _ ht ↦ truncPot_support_zero ht) z le_rfl,
      halfLineReg_zero, halfLineRegDeriv_zero, freeRegular_zero, freeRegularDeriv_zero,
      freeJost_zero]; ring
  have hIoi : (z ^ 2 - ζ ^ 2) * ∫ x in Ioi R,
      (halfLineJost W z x * φ x / w - freeJost z x * φ₀ x) =
      -(freeJost z R * (φ' R / w - φ₀' R) - freeJostDeriv z R * (φ R / w - φ₀ R)) := by
    rw [setIntegral_congr_fun measurableSet_Ioi hIoi_eq, integral_const_mul,
      integral_exp_mul_complex_Ioi (by simp [Complex.mul_re]; linarith) R, hc R le_rfl,
      hc' R le_rfl, freeJost_def, freeJostDeriv_def, freeJost_def, freeJostDeriv_def]
    have hzz : z + ζ ≠ 0 := fun h0 ↦ by
      have h := congrArg Complex.im h0; simp at h; linarith
    rw [show exp (I * (z + ζ) * (R : ℂ)) = exp (I * z * (R : ℂ)) * exp (I * ζ * (R : ℂ)) by
      rw [← Complex.exp_add]; congr 1; ring]
    field_simp [I_ne_zero, hzz]
    have hI2 : I ^ 2 = -1 := I_sq
    rw [hI2]; ring
  rw [hsplit, mul_add, hIoc, hIoi]; ring
private lemma integral_diag_truncPot_eq {V : ℝ → ℝ} (hV : IsL1Potential V) {R : ℝ} (hR : 0 ≤ R)
    {ζ : ℂ} (hζ : 0 < ζ.im) (hw : halfLineJost (truncPot V R) ζ 0 ≠ 0) :
    ∫ x in Ioi (0 : ℝ),
      (dirichletKernel (halfLineJost (truncPot V R) ζ) (halfLineReg (truncPot V R) ζ)
          (halfLineJost (truncPot V R) ζ 0) x x - freeDirichletKernel ζ x x) =
      -deriv (fun z ↦ halfLineJost (truncPot V R) z 0) ζ /
        (2 * ζ * halfLineJost (truncPot V R) ζ 0) := by
  set W := truncPot V R; have hW : IsL1Potential W := hV.truncPot R
  set θ := halfLineJost W ζ; set φ := halfLineReg W ζ; set w := θ 0
  set θ₀ := freeJost ζ; set φ₀ := freeRegular ζ
  obtain ⟨c, hc, _⟩ := truncPot_tail_sol hV hR hζ hw
  have hdiag : ∫ x in Ioi (0 : ℝ), (dirichletKernel θ φ w x x - fK ζ x x) =
      ∫ x in Ioi (0 : ℝ), (θ x * φ x / w - θ₀ x * φ₀ x) :=
    setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ by
      rw [dirichletKernel_of_le θ φ w le_rfl, freeDirichletKernel_def,
        dirichletKernel_of_le θ₀ φ₀ 1 le_rfl, div_one]; ring
  rw [hdiag]
  have hlim_Ioc : Tendsto (fun z : ℂ ↦ ∫ x in Ioc (0 : ℝ) R,
      (halfLineJost W z x * φ x / w - freeJost z x * φ₀ x)) (𝓝 ζ)
      (𝓝 (∫ x in Ioc (0 : ℝ) R, (θ x * φ x / w - θ₀ x * φ₀ x))) := by
    set B := Real.exp (tailL1 W 0 / (ζ.im / 2))
    set Cφ := Real.exp (ζ.im * R) / ‖ζ‖ * Real.exp (tailL1 W 0 / ‖ζ‖)
    set Cφ₀ := Real.exp (ζ.im * R) / ‖ζ‖ * Real.exp (tailL1 0 0 / ‖ζ‖)
    have hnb : ∀ᶠ z : ℂ in 𝓝 ζ, ζ.im / 2 < z.im :=
      (isOpen_lt continuous_const Complex.continuous_im).mem_nhds (show ζ.im / 2 < ζ.im by linarith)
    refine tendsto_integral_filter_of_dominated_convergence
      (bound := fun _ : ℝ ↦ B * Cφ / ‖w‖ + Cφ₀)
      (hnb.mono fun z hz ↦ (((((continuousOn_halfLineJost hW (by linarith)).mono fun _
          (ht : _ ∈ Ioc 0 R) ↦ ht.1.le).mul ((continuousOn_halfLineReg hW hζ).mono fun _
          (ht : _ ∈ Ioc 0 R) ↦ ht.1.le)).div_const w).sub
        (((caratheodorySol_freeJost (by linarith)).cont.mono fun _ (ht : _ ∈ Ioc 0 R) ↦ ht.1.le).mul
          ((caratheodorySol_freeRegular hζ).cont.mono fun _ (ht : _ ∈ Ioc 0 R) ↦
            ht.1.le))).aestronglyMeasurable measurableSet_Ioc)
      (hnb.mono fun z hz ↦ by
        have hzim : 0 < z.im := by linarith
        have hzn : ζ.im / 2 ≤ ‖z‖ := hz.le.trans ((le_abs_self _).trans (Complex.abs_im_le_norm z))
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
        have hθz : ‖halfLineJost W z x‖ ≤ B :=
          (norm_halfLineJost_le hW hzim hx.1.le).trans (mul_le_of_le_one_left (Real.exp_pos _).le
            (Real.exp_le_one_iff.mpr (by nlinarith [hx.1])) |>.trans
            (Real.exp_le_exp.mpr ((div_le_div_of_nonneg_right (tailL1_antitone hW le_rfl hx.1.le)
              (norm_zeta_pos' hzim).le).trans (div_le_div_of_nonneg_left (tailL1_nonneg W 0)
              (by positivity) hzn))))
        have hθ0z : ‖freeJost z x‖ ≤ 1 := by
          rw [freeJost_def, Complex.norm_exp]
          exact Real.exp_le_one_iff.mpr (by simp [Complex.mul_re]; nlinarith [hx.1])
        have hφx : ‖φ x‖ ≤ Cφ := (norm_halfLineReg_le hW hζ hx.1.le).trans
          (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
            (Real.exp_le_exp.mpr (by nlinarith [hx.2])) (norm_nonneg _)) (Real.exp_pos _).le)
        have hφ0x : ‖φ₀ x‖ ≤ Cφ₀ := by
          have := norm_halfLineReg_le isL1Potential_zero hζ hx.1.le
          rw [halfLineReg_zero_pot] at this
          exact this.trans (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
            (Real.exp_le_exp.mpr (by nlinarith [hx.2])) (norm_nonneg _)) (Real.exp_pos _).le)
        refine (norm_sub_le _ _).trans (add_le_add (by rw [norm_div, norm_mul]; gcongr) ?_)
        rw [norm_mul]
        exact (mul_le_mul hθ0z hφ0x (norm_nonneg _) zero_le_one).trans (by rw [one_mul]))
      (integrableOn_const (hs := measure_Ioc_lt_top.ne))
      (ae_restrict_of_forall_mem measurableSet_Ioc fun x hx ↦
        ((((differentiableOn_halfLineJost hW hx.1.le).differentiableAt
          (isOpen_uhp.mem_nhds hζ)).continuousAt.mul continuousAt_const).div_const w).sub
          ((by rw [show (fun z : ℂ ↦ freeJost z x) = fun z ↦ exp (I * z * (x : ℂ)) from
            funext fun z ↦ freeJost_def z x]; fun_prop : Continuous fun z ↦
              freeJost z x).continuousAt.mul continuousAt_const) |>.tendsto)
  have hlim_Ioi : Tendsto (fun z : ℂ ↦ ∫ x in Ioi R,
      (halfLineJost W z x * φ x / w - freeJost z x * φ₀ x)) (𝓝 ζ)
      (𝓝 (∫ x in Ioi R, (θ x * φ x / w - θ₀ x * φ₀ x))) := by
    have heq_fn : ∀ z : ℂ, 0 < z.im → ∫ x in Ioi R,
        (halfLineJost W z x * φ x / w - freeJost z x * φ₀ x) =
        c * (-exp (I * (z + ζ) * (R : ℂ)) / (I * (z + ζ))) := fun z hz ↦ by
      rw [setIntegral_congr_fun measurableSet_Ioi (truncPot_diag_split hV hR hζ hz hc).1,
        integral_const_mul, integral_exp_mul_complex_Ioi (by simp [Complex.mul_re]; linarith) R]
    have hIz : I * (ζ + ζ) ≠ 0 := mul_ne_zero I_ne_zero
      (by rw [← two_mul]; exact mul_ne_zero two_ne_zero (zeta_ne_zero' hζ))
    have hcont : ContinuousAt (fun z : ℂ ↦ c * (-exp (I * (z + ζ) * (R : ℂ)) / (I * (z + ζ)))) ζ :=
      continuousAt_const.mul (((Complex.continuous_exp.comp
        (by fun_prop : Continuous fun z : ℂ ↦ I * (z + ζ) * (R : ℂ))).neg.continuousAt).div
        (by fun_prop : Continuous fun z : ℂ ↦ I * (z + ζ)).continuousAt hIz)
    rw [heq_fn ζ hζ]
    exact hcont.tendsto.congr'
      (Eventually.mono (isOpen_uhp.mem_nhds hζ) fun z hz ↦ (heq_fn z hz).symm)
  have hadd_lim : Tendsto (fun z : ℂ ↦ ∫ x in Ioi (0 : ℝ),
      (halfLineJost W z x * φ x / w - freeJost z x * φ₀ x)) (𝓝 ζ)
      (𝓝 (∫ x in Ioi (0 : ℝ), (θ x * φ x / w - θ₀ x * φ₀ x))) := by
    rw [(truncPot_diag_split hV hR hζ hζ hc).2]
    exact (hlim_Ioc.add hlim_Ioi).congr'
      (Eventually.mono (isOpen_uhp.mem_nhds hζ) fun z hz ↦
        (truncPot_diag_split hV hR hζ hz hc).2.symm)
  have hlim_rhs : Tendsto (fun z : ℂ ↦ (z - ζ)⁻¹ * -(halfLineJost W z 0 / w - 1)) (𝓝[≠] ζ)
      (𝓝 (-deriv (fun z ↦ halfLineJost W z 0) ζ / w)) := by
    have hd := hasDerivAt_iff_tendsto_slope.mp
      ((differentiableOn_halfLineJost hW le_rfl).differentiableAt
        (isOpen_uhp.mem_nhds hζ)).hasDerivAt
    exact (hd.neg.div_const w).congr' (Filter.Eventually.of_forall fun z ↦ by
      simp only [slope_def_field, div_eq_inv_mul]
      rw [show halfLineJost W ζ 0 = w from rfl]; field_simp [hw])
  have hlim_lhs : Tendsto (fun z : ℂ ↦ (z + ζ) * ∫ x in Ioi (0 : ℝ),
      (halfLineJost W z x * φ x / w - freeJost z x * φ₀ x)) (𝓝[≠] ζ)
      (𝓝 ((2 * ζ) * ∫ x in Ioi (0 : ℝ), (θ x * φ x / w - θ₀ x * φ₀ x))) := by
    have hsum : Tendsto (fun z : ℂ ↦ z + ζ) (𝓝 ζ) (𝓝 (2 * ζ)) := by
      have h := (tendsto_id (x := 𝓝 ζ)).add (tendsto_const_nhds (x := ζ))
      simpa only [id_eq, ← two_mul] using h
    exact (hsum.mul hadd_lim).mono_left nhdsWithin_le_nhds
  have heq_lim : (2 * ζ) * ∫ x in Ioi (0 : ℝ), (θ x * φ x / w - θ₀ x * φ₀ x) =
      -deriv (fun z ↦ halfLineJost W z 0) ζ / w := by
    refine tendsto_nhds_unique (hlim_lhs.congr' ?_) hlim_rhs
    filter_upwards [nhdsWithin_le_nhds (isOpen_uhp.mem_nhds hζ), self_mem_nhdsWithin]
      with z hz hne'
    have hp := integral_diag_truncPot_pair hV hR hζ hz hw
    rw [show z ^ 2 - ζ ^ 2 = (z - ζ) * (z + ζ) by ring, mul_assoc] at hp
    have hdiv := congrArg ((z - ζ)⁻¹ * ·) hp
    rwa [inv_mul_cancel_left₀ (sub_ne_zero.mpr hne')] at hdiv
  rw [eq_div_iff (mul_ne_zero (mul_ne_zero two_ne_zero (zeta_ne_zero' hζ)) hw)]
  have hwdiv : w * (-deriv (fun z ↦ halfLineJost W z 0) ζ / w) =
      -deriv (fun z ↦ halfLineJost W z 0) ζ := by field_simp [hw]
  linear_combination w * heq_lim + hwdiv
private lemma continuousOn_opFredholmDet_bs {W : ℝ → ℝ} (hW : IsL1Potential W) :
    ContinuousOn (fun z : ℂ ↦ opFredholmDet (birmanSchwingerDirichletOp W z)) {z : ℂ | 0 < z.im} :=
  fun z₀ hz₀ ↦ ContinuousAt.continuousWithinAt <| by
    have hz₀im : 0 < z₀.im := hz₀
    refine tendsto_opFredholmDet_of_tendsto_nuclearENorm
      ((nuclearENorm_birmanSchwingerDirichletOp_le hW hz₀im).trans_lt ENNReal.ofReal_lt_top)
      (Eventually.mono (isOpen_uhp.mem_nhds hz₀im) fun z hz ↦
        (nuclearENorm_birmanSchwingerDirichletOp_le hW hz).trans_lt ENNReal.ofReal_lt_top) ?_
    have hsq_cont : Tendsto (fun z : ℂ ↦ z ^ 2 - z₀ ^ 2) (𝓝 z₀) (𝓝 0) := by
      have h := ((continuous_pow 2).continuousAt (x := z₀)).tendsto.sub_const (z₀ ^ 2)
      rwa [sub_self] at h
    have h0lim : Tendsto (fun z : ℂ ↦ ‖z ^ 2 - z₀ ^ 2‖ *
        (2 * (Real.sqrt ((∫ x in Ioi (0 : ℝ), |W x|) / ((z₀.im / 2) * (z₀.im / 2) ^ 2)) *
          (freeResMulRightOp W z₀).hilbertSchmidtNorm))) (𝓝 z₀) (𝓝 0) := by
      simpa only [norm_zero, zero_mul] using hsq_cont.norm.mul_const
        (2 * (Real.sqrt ((∫ x in Ioi (0 : ℝ), |W x|) / ((z₀.im / 2) * (z₀.im / 2) ^ 2)) *
          (freeResMulRightOp W z₀).hilbertSchmidtNorm))
    refine squeeze_zero' (Filter.Eventually.of_forall fun _ ↦ ENNReal.toReal_nonneg) ?_ h0lim
    filter_upwards [(isOpen_lt continuous_const Complex.continuous_im).mem_nhds
      (show z₀.im / 2 < z₀.im by linarith)] with z hz
    have hzim : 0 < z.im := by linarith
    rw [birmanSchwingerDirichletOp_sub_eq_comp hW hzim hz₀im, nuclearENorm_smul, ENNReal.toReal_mul,
      ← ofReal_norm, ENNReal.toReal_ofReal (norm_nonneg _), freeResMulLeftOp_def,
      freeResMulRightOp_def]
    refine mul_le_mul_of_nonneg_left ((ENNReal.toReal_mono ENNReal.ofReal_ne_top
      (nuclearENorm_hs_comp_le _ _)).trans ?_) (norm_nonneg _)
    rw [ENNReal.toReal_ofReal (by positivity), ← hilbertSchmidtNorm_hsIntegralCLM,
      ← hilbertSchmidtNorm_hsIntegralCLM, ← freeResMulLeftOp_def, ← freeResMulRightOp_def]
    have hzn : z₀.im / 2 ≤ ‖z‖ := hz.le.trans ((le_abs_self _).trans (Complex.abs_im_le_norm z))
    have hLle := (hilbertSchmidtNorm_freeResMulLeftOp_le hW hzim).trans (Real.sqrt_le_sqrt
      (div_le_div_of_nonneg_left (integral_nonneg fun _ ↦ abs_nonneg _) (by positivity)
        (mul_le_mul hz.le (pow_le_pow_left₀ (by positivity) hzn 2) (by positivity) hzim.le)))
    have hRnn := (freeResMulRightOp W z₀).hilbertSchmidtNorm_nonneg
    gcongr
private lemma opFredholmDet_birmanSchwingerDirichletOp_trunc_eq {V : ℝ → ℝ} (hV : IsL1Potential V)
    {R : ℝ} (hR : 0 ≤ R) {ζ : ℂ} (hζ : 0 < ζ.im) :
    opFredholmDet (birmanSchwingerDirichletOp (truncPot V R) ζ) =
      halfLineJost (truncPot V R) ζ 0 := by
  set W := truncPot V R; have hW : IsL1Potential W := hV.truncPot R
  set f : ℂ → ℂ := fun z ↦ opFredholmDet (birmanSchwingerDirichletOp W z)
  set g : ℂ → ℂ := fun z ↦ halfLineJost W z 0
  set M : ℝ := max (4 * (∫ x in Ioi (0 : ℝ), |W x|) + 1)
    (2 * tailL1 W 0 * Real.exp (tailL1 W 0) + 1)
  have hI0 : 0 ≤ ∫ x in Ioi (0 : ℝ), |W x| := integral_nonneg fun _ ↦ abs_nonneg _
  have hM : 0 < M := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  set U : Set ℂ := {z : ℂ | M < z.im}
  have hU_open : IsOpen U := isOpen_lt continuous_const Complex.continuous_im
  have hconv : ∀ c : ℝ, Convex ℝ {z : ℂ | c < z.im} := fun c x hx y hy a b ha hb hab ↦ by
    change c < (a • x + b • y).im
    simp only [Complex.add_im, Complex.real_smul, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, add_zero]
    have hxc : c < x.im := hx; have hyc : c < y.im := hy
    rcases eq_or_lt_of_le ha with rfl | ha'
    · have hb1 : b = 1 := by linarith
      subst hb1; linarith
    · have h1 : a * c < a * x.im := mul_lt_mul_of_pos_left hxc ha'
      have h2 : b * c ≤ b * y.im := mul_le_mul_of_nonneg_left hyc.le hb
      have hc_eq : c = a * c + b * c := by linear_combination -c * hab
      linarith
  have hg_ne_U : ∀ z ∈ U, g z ≠ 0 := fun z hz ↦ by
    have hzim : 0 < z.im := lt_trans hM hz
    have hzn : M < ‖z‖ := lt_of_lt_of_le hz ((le_abs_self _).trans (Complex.abs_im_le_norm z))
    have h1 : 1 ≤ ‖z‖ := by
      have hm1 : 4 * (∫ x in Ioi (0 : ℝ), |W x|) + 1 ≤ M := le_max_left _ _
      linarith
    have hbig : 2 * tailL1 W 0 * Real.exp (tailL1 W 0) < ‖z‖ := by
      have hm2 : 2 * tailL1 W 0 * Real.exp (tailL1 W 0) + 1 ≤ M := le_max_right _ _
      linarith
    exact norm_pos_iff.mp (by linarith [halfLineJost_zero_ge_half_of_im_large hW hzim h1 hbig])
  have hderiv_ratio : ∀ z ∈ U, HasDerivAt (fun w ↦ f w / g w) 0 z := fun z hz ↦ by
    have hzim : 0 < z.im := lt_trans hM hz; have hgw : halfLineJost W z 0 ≠ 0 := hg_ne_U z hz
    have hf' := hasDerivAt_opFredholmDet_birmanSchwingerDirichlet hW hzim hgw
    have hg' := ((differentiableOn_halfLineJost hW le_rfl).differentiableAt
      (isOpen_uhp.mem_nhds hzim)).hasDerivAt
    have htr := (opTrace_dirichletResOp_sub_free_eq_integral_diag hW hzim hgw).trans
      (integral_diag_truncPot_eq hV hR hzim hgw)
    rw [htr] at hf'; refine (hf'.div hg' hgw).congr_deriv ?_
    have hz_ne : z ≠ 0 := zeta_ne_zero' hzim
    have hgw' : halfLineJost (truncPot V R) z 0 ≠ 0 := hgw
    change (-(2 * z) * opFredholmDet (birmanSchwingerDirichletOp (truncPot V R) z) *
        (-deriv (fun w ↦ halfLineJost (truncPot V R) w 0) z /
          (2 * z * halfLineJost (truncPot V R) z 0)) * halfLineJost (truncPot V R) z 0 -
      opFredholmDet (birmanSchwingerDirichletOp (truncPot V R) z) *
        deriv (fun w ↦ halfLineJost (truncPot V R) w 0) z) /
      (halfLineJost (truncPot V R) z 0) ^ 2 = 0
    field_simp [hgw', hz_ne]; ring
  have hconst_U : ∀ z₁ ∈ U, ∀ z₂ ∈ U, f z₁ / g z₁ = f z₂ / g z₂ := fun z₁ hz₁ z₂ hz₂ ↦
    (hconv M).is_const_of_fderivWithin_eq_zero
      (fun z hz ↦ (hderiv_ratio z hz).differentiableAt.differentiableWithinAt)
      (fun z hz ↦ by
        rw [fderivWithin_of_isOpen hU_open hz, (hderiv_ratio z hz).hasFDerivAt.fderiv]; ext; simp)
      hz₁ hz₂
  have hlim_ratio : Tendsto (fun y : ℝ ↦ f (I * (y : ℂ)) / g (I * (y : ℂ))) atTop (𝓝 1) := by
    have hf1 : Tendsto (fun y : ℝ ↦ f (I * (y : ℂ))) atTop (𝓝 1) := by
      rw [← opFredholmDet_zero (H := HalfLineL2)]
      refine tendsto_opFredholmDet_of_tendsto_nuclearENorm (by simp)
        (Eventually.mono (Ioi_mem_atTop (0 : ℝ)) fun y hy ↦
          (nuclearENorm_birmanSchwingerDirichletOp_le hW
            (by have hy0 : 0 < y := hy; simp [hy0])).trans_lt ENNReal.ofReal_lt_top) ?_
      refine squeeze_zero' (Filter.Eventually.of_forall fun _ ↦ ENNReal.toReal_nonneg) ?_
        (tendsto_const_nhds.div_atTop tendsto_id :
          Tendsto (fun y : ℝ ↦ 2 * (∫ x in Ioi (0 : ℝ), |W x|) / y) atTop (𝓝 0))
      filter_upwards [Ioi_mem_atTop (0 : ℝ)] with y hy
      have hy0 : 0 < y := hy; rw [sub_zero]
      have hpos : 0 < (I * (y : ℂ)).im := by simp [hy0]
      have hle := nuclearENorm_birmanSchwingerDirichletOp_le hW hpos
      refine (ENNReal.toReal_mono ENNReal.ofReal_ne_top hle).trans_eq ?_
      have hnn : 0 ≤ 2 * (∫ x in Ioi (0 : ℝ), |W x|) / (I * (y : ℂ)).im :=
        div_nonneg (by linarith) hpos.le
      rw [ENNReal.toReal_ofReal hnn, show (I * (y : ℂ)).im = y by simp]
    have hg1 : Tendsto (fun y : ℝ ↦ g (I * (y : ℂ))) atTop (𝓝 1) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      have h0g : Tendsto (fun y : ℝ ↦ (tailL1 W 0 / y) * Real.exp (tailL1 W 0)) atTop (𝓝 0) := by
        have h := ((tendsto_const_nhds (x := tailL1 W 0)).div_atTop tendsto_id).mul_const
          (Real.exp (tailL1 W 0))
        simpa only [id_eq, zero_mul] using h
      refine squeeze_zero' (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ h0g
      filter_upwards [Ici_mem_atTop (1 : ℝ)] with y hy
      have hy1 : (1 : ℝ) ≤ y := hy
      have hy0 : 0 < y := by linarith
      have hbd := norm_halfLineJost_sub_free_le hW (show 0 < (I * (y : ℂ)).im by simp [hy0]) le_rfl
      rw [freeJost_zero, mul_zero, Real.exp_zero, mul_one, show ‖I * (y : ℂ)‖ = y by
        simp [Complex.norm_I, Complex.norm_real, Real.norm_of_nonneg hy0.le]] at hbd
      have ht0 := tailL1_nonneg W 0
      exact hbd.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (div_le_self ht0 hy1))
        (by positivity))
    have hdiv : Tendsto (fun y : ℝ ↦ f (I * (y : ℂ)) / g (I * (y : ℂ))) atTop (𝓝 (1 / 1)) :=
      hf1.div hg1 one_ne_zero
    simpa only [div_one] using hdiv
  have heq_U : ∀ z ∈ U, f z = g z := fun z hz ↦
    (div_eq_one_iff_eq (hg_ne_U z hz)).mp <| tendsto_nhds_unique
      (tendsto_const_nhds.congr' (Eventually.mono (Ioi_mem_atTop M) fun y hy ↦
        hconst_U z hz (I * (y : ℂ)) (by change M < (I * (y : ℂ)).im; simpa using hy)))
      hlim_ratio
  have hg_an : AnalyticOnNhd ℂ g {z : ℂ | 0 < z.im} :=
    (differentiableOn_halfLineJost hW le_rfl).analyticOnNhd isOpen_uhp
  have hf_diff : DifferentiableOn ℂ f {z : ℂ | 0 < z.im} := fun z₀ hz₀ ↦ by
    by_cases hgw : g z₀ ≠ 0
    · exact (hasDerivAt_opFredholmDet_birmanSchwingerDirichlet hW hz₀
        hgw).differentiableAt.differentiableWithinAt
    · push Not at hgw
      have hnot_zero : ¬ ∀ᶠ z in 𝓝 z₀, g z = 0 := fun hzero ↦
        hg_ne_U (I * ((M + 1 : ℝ) : ℂ)) (by change M < (I * ((M + 1 : ℝ) : ℂ)).im; simp)
          (hg_an.eqOn_of_preconnected_of_eventuallyEq (analyticOnNhd_const (v := (0 : ℂ)))
            (hconv 0).isPreconnected hz₀ hzero
            (by change 0 < (I * ((M + 1 : ℝ) : ℂ)).im; simp; linarith))
      have hne_near : ∀ᶠ z in 𝓝[≠] z₀, g z ≠ 0 :=
        ((hg_an z₀ hz₀).eventually_eq_zero_or_eventually_ne_zero).resolve_left hnot_zero
      obtain ⟨r, hr_pos, hr_sub⟩ := Metric.eventually_nhds_iff.mp
        (eventually_nhdsWithin_iff.mp (hne_near.and (nhdsWithin_le_nhds (isOpen_uhp.mem_nhds hz₀))))
      have hball_diff : DifferentiableOn ℂ f (Metric.ball z₀ r) :=
        (Complex.differentiableOn_compl_singleton_and_continuousAt_iff
          (Metric.ball_mem_nhds z₀ hr_pos)).mp ⟨fun z hz ↦ by
            have h := hr_sub hz.1 hz.2
            exact (hasDerivAt_opFredholmDet_birmanSchwingerDirichlet hW h.2
              h.1).differentiableAt.differentiableWithinAt,
          (continuousOn_opFredholmDet_bs hW z₀ hz₀).continuousAt (isOpen_uhp.mem_nhds hz₀)⟩
      exact (hball_diff.differentiableAt (Metric.ball_mem_nhds z₀ hr_pos)).differentiableWithinAt
  set z₀ : ℂ := I * ((M + 1 : ℝ) : ℂ)
  have hz₀U : z₀ ∈ U := by change M < (I * ((M + 1 : ℝ) : ℂ)).im; simp
  exact (hf_diff.analyticOnNhd isOpen_uhp).eqOn_of_preconnected_of_eventuallyEq hg_an
    (hconv 0).isPreconnected (lt_trans hM hz₀U) (Eventually.mono (hU_open.mem_nhds hz₀U) heq_U) hζ
/-- **Dirichlet Fredholm determinant equals the Jost function** (Eq. `(t11)` / Remark 1.2):
for every `L^1` potential `V` and every `\zeta` in the open upper half-plane,
`\det(I + u R_0^D(\zeta^2) v) = w(\zeta)`. -/
theorem opFredholmDet_birmanSchwingerDirichletOp_eq_halfLineJost {V : ℝ → ℝ} (hV : IsL1Potential V)
    {ζ : ℂ} (hζ : 0 < ζ.im) :
    opFredholmDet (birmanSchwingerDirichletOp V ζ) = halfLineJost V ζ 0 := by
  have h1 : Tendsto (fun R : ℝ ↦ opFredholmDet (birmanSchwingerDirichletOp (truncPot V R) ζ))
      atTop (𝓝 (opFredholmDet (birmanSchwingerDirichletOp V ζ))) := by
    refine tendsto_opFredholmDet_of_tendsto_nuclearENorm
      ((nuclearENorm_birmanSchwingerDirichletOp_le hV hζ).trans_lt ENNReal.ofReal_lt_top)
      (Filter.Eventually.of_forall fun R ↦
        (nuclearENorm_birmanSchwingerDirichletOp_le (hV.truncPot R) hζ).trans_lt
          ENNReal.ofReal_lt_top) ?_
    simpa only [truncPot_def] using tendsto_nuclearENorm_birmanSchwingerDirichletOp_trunc hV hζ
  exact tendsto_nhds_unique
    (h1.congr' (Eventually.mono (Ici_mem_atTop (0 : ℝ)) fun R hR ↦
      opFredholmDet_birmanSchwingerDirichletOp_trunc_eq hV hR hζ))
    ((tendstoLocallyUniformlyOn_halfLineJost_trunc hV le_rfl).tendsto_at hζ)
/-- **Dirichlet trace formula (Eq. `(traceformula)` / Remark 1.2):**
for every `L^1` potential `V` and every `\zeta` with `\mathrm{Im}\,\zeta > 0` and
`w(\zeta) \neq 0`,
`\mathrm{Tr}(R_V^D(\zeta^2) - R_0^D(\zeta^2)) = -w'(\zeta) / (2\zeta w(\zeta))`. -/
theorem opTrace_dirichletResOp_sub_free_eq {V : ℝ → ℝ} (hV : IsL1Potential V) {ζ : ℂ}
    (hζ : 0 < ζ.im) (hw : halfLineJost V ζ 0 ≠ 0) :
    opTrace (dirichletResOp V ζ - freeDirichletResOp ζ) =
      -deriv (fun z ↦ halfLineJost V z 0) ζ / (2 * ζ * halfLineJost V ζ 0) := by
  have hd2 : HasDerivAt (fun z ↦ opFredholmDet (birmanSchwingerDirichletOp V z))
      (deriv (fun z ↦ halfLineJost V z 0) ζ) ζ :=
    (((differentiableOn_halfLineJost hV le_rfl).differentiableAt
      (isOpen_uhp.mem_nhds hζ)).hasDerivAt).congr_of_eventuallyEq
      (Eventually.mono (isOpen_uhp.mem_nhds hζ) fun z hz ↦
        opFredholmDet_birmanSchwingerDirichletOp_eq_halfLineJost hV hz)
  have heq := (hasDerivAt_opFredholmDet_birmanSchwingerDirichlet hV hζ hw).unique hd2
  rw [opFredholmDet_birmanSchwingerDirichletOp_eq_halfLineJost hV hζ] at heq
  rw [eq_div_iff (mul_ne_zero (mul_ne_zero two_ne_zero (zeta_ne_zero' hζ)) hw)]
  linear_combination -heq

end Papers.arxiv_2301_11388
