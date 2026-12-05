module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thomas Miller, Alexander K. Y. Tam, Robert
   Marangell, Martin Wechselberger, Bronwyn H. Bradshaw-Hajek, "Analytic shock-fronted solutions
   to a reaction-diffusion equation with negative diffusivity", arXiv:2309.00204 (v1),
   https://arxiv.org/abs/2309.00204. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.UnboundedOperator.WeylSpectrum
public import Mathlib.MeasureTheory.Function.L2Space
public import Papers.arxiv_2309_00204.LinearisedOperator
import PaperLib.Analysis.ODE.Wronskian
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.ContinuousMap.Bounded.Normed
import Mathlib.Topology.MetricSpace.Contracting

/-!
# Piecewise ODE Propagation, Abel's Identity, and Far-Field Asymptotics

Piecewise-smooth second-order ODE analysis, Sturm--Liouville weighted Wronskian constancy,
essential-spectrum inclusion `closure B ⊆ σ(L(ū))`, and far-field asymptotics in `Ω` from
Section 2.4.2 (`subsubsection:TWS_Stability`, `th:stability`) of Miller, Tam, Marangell,
Wechselberger, and Bradshaw-Hajek (`arXiv:2309.00204v1`). All results use standard Lean axioms.

## Main declarations

* `IsPiecewiseOdeSol`, `isPiecewiseOdeSol_def`, `IsPiecewiseOdeSol.{zero,add,smul,sub}`,
  `isPiecewiseOdeSol_of_eigenfunction`, `exists_isPiecewiseOdeSol_at_zero`,
  `exists_isPiecewiseOdeSol_from_left`, `isPiecewiseOdeSol_unique`, `dirichletOdeSol`,
  `dirichletOdeSol_isPiecewiseOdeSol`, `dirichletOdeSol_zero_val`, `dirichletOdeSol_zero_deriv`.
* `weightedWronskian`, `weightedWronskian_def`, `weightedWronskian_const`.
* `leftRegion_ode_backward_bound`, `leftRegion_ode_exp_decay`, `leftRegion_subset_pointSpectrum`,
  `closure_leftRegion_subset_spectrum`.
* `exists_decayingOdeSol_omegaRegion`, `omegaRegion_ode_growth_bound`,
  `eigenfunction_omegaRegion_eq_smul_decaying`, `eigenfunction_omegaRegion_exp_decay`,
  `decayingOdeSol_zero_ne_zero_of_not_eigenvalue`.

## Formalization Notes

None in this module.
-/

public section

noncomputable section

open Filter MeasureTheory Set Topology
open scoped NNReal BoundedContinuousFunction

namespace Papers.arxiv_2309_00204

/-! ### Section 1: Piecewise-Smooth 2×2 Linear ODE System on `(-∞, 0]` -/

/-- A piecewise-classical `C¹` solution `(p, p₁)` of the homogeneous linearised eigenvalue ODE
`L(ū) p = λ p` on `(-∞, 0]`, continuously differentiable across `z_s` and solving the second-order
ODE classically on both `(-∞, z_s)` and `(z_s, 0)`. -/
def IsPiecewiseOdeSol (a b k : ℝ) (lam : ℂ) (p p₁ : ℝ → ℂ) : Prop :=
  ContinuousOn p (Iic (0 : ℝ)) ∧ ContinuousOn p₁ (Iic (0 : ℝ)) ∧
  (∀ z < 0, HasDerivAt p (p₁ z) z) ∧
  (∀ z < twShockPos a b k, HasDerivAt p₁
    ((lam * p z - (twCoeffA1 a b k z : ℂ) * p₁ z - (twCoeffA0 a b k z : ℂ) * p z) /
      (twCoeffA2 a b k z : ℂ)) z) ∧
  (∀ z ∈ Ioo (twShockPos a b k) 0, HasDerivAt p₁
    ((lam * p z - (twCoeffA1 a b k z : ℂ) * p₁ z - (twCoeffA0 a b k z : ℂ) * p z) /
      (twCoeffA2 a b k z : ℂ)) z)

theorem isPiecewiseOdeSol_def (a b k : ℝ) (lam : ℂ) (p p₁ : ℝ → ℂ) :
    IsPiecewiseOdeSol a b k lam p p₁ ↔
      ContinuousOn p (Iic (0 : ℝ)) ∧ ContinuousOn p₁ (Iic (0 : ℝ)) ∧
      (∀ z < 0, HasDerivAt p (p₁ z) z) ∧
      (∀ z < twShockPos a b k, HasDerivAt p₁
        ((lam * p z - (twCoeffA1 a b k z : ℂ) * p₁ z - (twCoeffA0 a b k z : ℂ) * p z) /
          (twCoeffA2 a b k z : ℂ)) z) ∧
      (∀ z ∈ Ioo (twShockPos a b k) 0, HasDerivAt p₁
        ((lam * p z - (twCoeffA1 a b k z : ℂ) * p₁ z - (twCoeffA0 a b k z : ℂ) * p z) /
          (twCoeffA2 a b k z : ℂ)) z) := by rfl

/-- The zero pair `(0, 0)` is a piecewise ODE solution. -/
theorem IsPiecewiseOdeSol.zero (a b k : ℝ) (lam : ℂ) : IsPiecewiseOdeSol a b k lam 0 0 := by
  have hz : ∀ z : ℝ, HasDerivAt (0 : ℝ → ℂ) 0 z := fun z ↦ hasDerivAt_const z (0 : ℂ)
  refine ⟨continuousOn_const, continuousOn_const, fun z _ ↦ hz z, fun z _ ↦ ?_, fun z _ ↦ ?_⟩ <;>
    simpa only [Pi.zero_apply, mul_zero, sub_self, zero_div] using hz z

/-- Sum of two piecewise ODE solutions. -/
theorem IsPiecewiseOdeSol.add {a b k : ℝ} {lam : ℂ} {p p₁ q q₁ : ℝ → ℂ}
    (hp : IsPiecewiseOdeSol a b k lam p p₁) (hq : IsPiecewiseOdeSol a b k lam q q₁) :
    IsPiecewiseOdeSol a b k lam (p + q) (p₁ + q₁) :=
  ⟨hp.1.add hq.1, hp.2.1.add hq.2.1, fun z hz ↦ (hp.2.2.1 z hz).add (hq.2.2.1 z hz),
    fun z hz ↦ ((hp.2.2.2.1 z hz).add (hq.2.2.2.1 z hz)).congr_deriv (by simp; ring),
    fun z hz ↦ ((hp.2.2.2.2 z hz).add (hq.2.2.2.2 z hz)).congr_deriv (by simp; ring)⟩

/-- Scalar multiple of a piecewise ODE solution. -/
theorem IsPiecewiseOdeSol.smul {a b k : ℝ} {lam : ℂ} {p p₁ : ℝ → ℂ}
    (hp : IsPiecewiseOdeSol a b k lam p p₁) (c : ℂ) :
    IsPiecewiseOdeSol a b k lam (c • p) (c • p₁) :=
  ⟨hp.1.const_smul c, hp.2.1.const_smul c, fun z hz ↦ (hp.2.2.1 z hz).const_smul c,
    fun z hz ↦ ((hp.2.2.2.1 z hz).const_smul c).congr_deriv (by simp; ring),
    fun z hz ↦ ((hp.2.2.2.2 z hz).const_smul c).congr_deriv (by simp; ring)⟩

/-- Difference of two piecewise ODE solutions. -/
theorem IsPiecewiseOdeSol.sub {a b k : ℝ} {lam : ℂ} {p p₁ q q₁ : ℝ → ℂ}
    (hp : IsPiecewiseOdeSol a b k lam p p₁) (hq : IsPiecewiseOdeSol a b k lam q q₁) :
    IsPiecewiseOdeSol a b k lam (p - q) (p₁ - q₁) := by
  simpa only [sub_eq_add_neg, neg_one_smul] using hp.add (hq.smul (-1))

/-- Every `H² ∩ H¹₀` eigenfunction representative of `twLinOp` is a piecewise ODE solution. -/
theorem isPiecewiseOdeSol_of_eigenfunction {a b k : ℝ} (hab : a < b) (hul : 0 < shockLeft a b)
    (hur : shockRight a b < 1) (hk : 0 < k) {f : Lp ℂ 2 (volume.restrict (Iio (0 : ℝ)))}
    (hf : f ∈ (twLinOp a b k hab hul hur hk).domain) {lam : ℂ} {p p₁ p₂ : ℝ → ℂ}
    (hae : (f : ℝ → ℂ) =ᵐ[volume.restrict (Iio (0 : ℝ))] p) (hrep : IsH2ZeroRep p p₁ p₂)
    (heig : twLinOp a b k hab hul hur hk ⟨f, hf⟩ = lam • f) :
    IsPiecewiseOdeSol a b k lam p p₁ :=
  ⟨hrep.continuousOn_val, hrep.continuousOn_deriv,
    eigenfunction_classical_ode hab hul hur hk hf hae hrep heig⟩

private theorem eq_of_continuousOn_Icc_hasDerivAt_zero {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {f : ℝ → E} {c d : ℝ} (hcd : c ≤ d) (hcont : ContinuousOn f (Icc c d))
    (hderiv : ∀ x ∈ Ioo c d, HasDerivAt f 0 x) : f d = f c := by
  rcases eq_or_lt_of_le hcd with rfl | hlt
  · rfl
  · have hopen : ∀ x ∈ Ioo c d, f x = f d := fun x hx ↦
      (constant_of_has_deriv_right_zero (hcont.mono (Icc_subset_Icc_left hx.1.le))
        (fun t ht ↦ (hderiv t ⟨hx.1.trans_le ht.1, ht.2⟩).hasDerivWithinAt)
        d (right_mem_Icc.mpr hx.2.le)).symm
    have hne : (𝓝[Ioo c d] c).NeBot :=
      mem_closure_iff_nhdsWithin_neBot.mp (closure_Ioo hlt.ne ▸ left_mem_Icc.mpr hcd)
    exact tendsto_nhds_unique
      (tendsto_const_nhds.congr'
        (by filter_upwards [self_mem_nhdsWithin] with x hx; exact (hopen x hx).symm))
      ((hcont c (left_mem_Icc.mpr hcd)).mono_left (nhdsWithin_mono c Ioo_subset_Icc_self))

private def upperProfileExt (a b k z : ℝ) : ℝ :=
  upperBranchInv a b (quadPhi a b 0 * Real.exp (k * min z (twShockPos a b k)))

private def lowerProfileExt (a b k z : ℝ) : ℝ :=
  lowerBranchInv a b (quadPhi a b 0 * Real.exp (k * min (max z (twShockPos a b k)) 0))

private theorem upperProfileExt_props {a b k : ℝ} (hab : a < b) (hul : 0 < shockLeft a b)
    (hur : shockRight a b < 1) (hk : 0 < k) :
    Continuous (upperProfileExt a b k) ∧ (∀ z, quadD a b (upperProfileExt a b k z) ≠ 0) ∧
    (∀ z ≤ twShockPos a b k, upperProfileExt a b k z = twProfile a b k z) := by
  have hb_lt : quadPhi a b b < quadPhi a b (shockLeft a b) :=
    (quadPhi_shockLeft_eq_shockRight a b).symm ▸
      strictMonoOn_quadPhi_Ici hab le_rfl (right_lt_shockRight hab).le (right_lt_shockRight hab)
  have hge : ∀ z, quadPhi a b (shockLeft a b) ≤
      quadPhi a b 0 * Real.exp (k * min z (twShockPos a b k)) := fun z ↦
    quadPhi_zero_mul_exp_twShockPos hab hul hur hk.ne' ▸ mul_le_mul_of_nonpos_left
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (min_le_right z _) hk.le))
      (quadPhi_zero_neg_of_shock_bounds hab hul hur).le
  refine ⟨(continuousOn_upperBranchInv hab).comp_continuous (continuous_const.mul
      (Real.continuous_exp.comp (continuous_const.mul (continuous_id.min continuous_const))))
      (fun z ↦ hb_lt.le.trans (hge z)),
    fun z ↦ ((by positivity : (0 : ℝ) < (b - a) ^ 2 / 2).trans_le (quadD_ge_on_shock_domain
      (Or.inr (by
        rw [upperProfileExt, ← upperBranchInv_quadPhi hab (right_lt_shockRight hab).le,
          ← quadPhi_shockLeft_eq_shockRight]
        exact (strictMonoOn_upperBranchInv hab).monotoneOn hb_lt.le
          (hb_lt.le.trans (hge z)) (hge z))))).ne',
    fun z hz ↦ by
      rw [upperProfileExt, min_eq_left hz, twProfile_eq_upper_of_le_shockPos hab hul hur hk hz]⟩

private theorem lowerProfileExt_props {a b k : ℝ} (hab : a < b) (hul : 0 < shockLeft a b)
    (hur : shockRight a b < 1) (hk : 0 < k) :
    Continuous (lowerProfileExt a b k) ∧ (∀ z, quadD a b (lowerProfileExt a b k z) ≠ 0) ∧
    (∀ z ∈ Ioc (twShockPos a b k) 0, lowerProfileExt a b k z = twProfile a b k z) := by
  have hul_lt : quadPhi a b (shockLeft a b) < quadPhi a b a :=
    strictMonoOn_quadPhi_Iic hab (shockLeft_lt_left hab).le le_rfl (shockLeft_lt_left hab)
  have hle : ∀ z, quadPhi a b 0 * Real.exp (k * min (max z (twShockPos a b k)) 0) ≤
      quadPhi a b (shockLeft a b) := fun z ↦
    quadPhi_zero_mul_exp_twShockPos hab hul hur hk.ne' ▸ mul_le_mul_of_nonpos_left
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
        (le_min (le_max_right z _) (twShockPos_neg hab hul hur hk).le) hk.le))
      (quadPhi_zero_neg_of_shock_bounds hab hul hur).le
  refine ⟨(continuousOn_lowerBranchInv hab).comp_continuous (continuous_const.mul
      (Real.continuous_exp.comp (continuous_const.mul
        ((continuous_id.max continuous_const).min continuous_const))))
      (fun z ↦ (hle z).trans hul_lt.le),
    fun z ↦ ((by positivity : (0 : ℝ) < (b - a) ^ 2 / 2).trans_le (quadD_ge_on_shock_domain
      (Or.inl (by
        rw [lowerProfileExt, ← lowerBranchInv_quadPhi hab (shockLeft_lt_left hab).le]
        exact (strictMonoOn_lowerBranchInv hab).monotoneOn ((hle z).trans hul_lt.le)
          hul_lt.le (hle z))))).ne',
    fun z hz ↦ by
      rw [lowerProfileExt, max_eq_left hz.1.le, min_eq_left hz.2,
        twProfile_eq_lower_of_gt_shockPos hab hul hur hk hz.1]⟩

private def matCLM (c00 c01 c10 c11 : ℂ) : (ℂ × ℂ) →L[ℝ] (ℂ × ℂ) :=
  ContinuousLinearMap.restrictScalars ℝ
    ((c00 • ContinuousLinearMap.fst ℂ ℂ ℂ + c01 • ContinuousLinearMap.snd ℂ ℂ ℂ).prod
      (c10 • ContinuousLinearMap.fst ℂ ℂ ℂ + c11 • ContinuousLinearMap.snd ℂ ℂ ℂ))

private def odeCLM (c₀ c₁ : ℂ) : (ℂ × ℂ) →L[ℝ] (ℂ × ℂ) :=
  matCLM 0 1 0 0 + c₀.re • matCLM 0 0 1 0 + c₀.im • matCLM 0 0 Complex.I 0 +
    c₁.re • matCLM 0 0 0 1 + c₁.im • matCLM 0 0 0 Complex.I

private theorem odeCLM_apply (c₀ c₁ : ℂ) (v : ℂ × ℂ) :
    odeCLM c₀ c₁ v = (v.2, c₀ * v.1 + c₁ * v.2) := by
  have hm : ∀ a0 a1 a2 a3 (w : ℂ × ℂ),
      matCLM a0 a1 a2 a3 w = (a0 * w.1 + a1 * w.2, a2 * w.1 + a3 * w.2) := fun _ _ _ _ _ ↦ rfl
  simp only [odeCLM, add_apply, smul_apply, hm, Prod.mk_add_mk, Prod.smul_mk, Complex.real_smul]
  refine Prod.ext (by ring) ?_
  linear_combination v.1 * Complex.re_add_im c₀ + v.2 * Complex.re_add_im c₁

private theorem continuous_odeCLM {c₀ c₁ : ℝ → ℂ} (h0 : Continuous c₀) (h1 : Continuous c₁) :
    Continuous (fun z ↦ odeCLM (c₀ z) (c₁ z)) := by
  unfold odeCLM
  have := Complex.continuous_re.comp h0; have := Complex.continuous_im.comp h0
  have := Complex.continuous_re.comp h1; have := Complex.continuous_im.comp h1; fun_prop

private def odeCoeff0 (a b k : ℝ) (lam : ℂ) (u : ℝ) : ℂ :=
  (lam - ((twDiffSecondDeriv a b k u + quadRDeriv a b k u : ℝ) : ℂ)) / (quadD a b u : ℂ)

private def odeCoeff1 (a b k : ℝ) (u : ℝ) : ℂ :=
  -((2 * twDiffFirstDeriv a b k u + twSpeed a b k : ℝ) : ℂ) / (quadD a b u : ℂ)

private def odeMatLeft (a b k : ℝ) (lam : ℂ) (z : ℝ) : (ℂ × ℂ) →L[ℝ] (ℂ × ℂ) :=
  odeCLM (odeCoeff0 a b k lam (upperProfileExt a b k z))
    (odeCoeff1 a b k (upperProfileExt a b k z))

private def odeMatRight (a b k : ℝ) (lam : ℂ) (z : ℝ) : (ℂ × ℂ) →L[ℝ] (ℂ × ℂ) :=
  odeCLM (odeCoeff0 a b k lam (lowerProfileExt a b k z))
    (odeCoeff1 a b k (lowerProfileExt a b k z))

private theorem continuous_odeCoeffs_comp {a b : ℝ} (k : ℝ) (lam : ℂ) {u : ℝ → ℝ}
    (hu : Continuous u) (hD : ∀ z, quadD a b (u z) ≠ 0) :
    Continuous (fun z ↦ odeCoeff0 a b k lam (u z)) ∧
    Continuous (fun z ↦ odeCoeff1 a b k (u z)) := by
  have hcD := (continuous_quadD a b).comp hu; have hcPhi := (continuous_quadPhi a b).comp hu
  have hcD' : Continuous (fun z ↦ quadDDeriv a b (u z)) := by
    simpa only [quadDDeriv_def] using (by fun_prop : Continuous fun z ↦ 2 * u z - (a + b))
  have hc1 : Continuous (fun z ↦ twDiffFirstDeriv a b k (u z)) := by
    simp_rw [twDiffFirstDeriv_def]; exact (by fun_prop : Continuous _).div hcD hD
  have hc2 : Continuous (fun z ↦ twDiffSecondDeriv a b k (u z)) := by
    simp_rw [twDiffSecondDeriv_def]
    exact (by fun_prop : Continuous _).div (hcD.pow 3) fun z ↦ pow_ne_zero 3 (hD z)
  have hcR : Continuous (fun z ↦ quadRDeriv a b k (u z)) := by
    simp_rw [quadRDeriv_def]
    exact (((by fun_prop : Continuous _).div (hcD.pow 2) fun z ↦ pow_ne_zero 2 (hD z)).mul
      hcPhi).add (((continuous_const.div hcD hD).sub continuous_const).mul hcD)
  have hDc := Complex.continuous_ofReal.comp hcD
  have hDc_ne : ∀ z, (quadD a b (u z) : ℂ) ≠ 0 := fun z ↦ Complex.ofReal_ne_zero.mpr (hD z)
  exact ⟨(continuous_const.sub (Complex.continuous_ofReal.comp (hc2.add hcR))).div hDc hDc_ne,
    ((Complex.continuous_ofReal.comp ((continuous_const.mul hc1).add continuous_const)).neg).div
      hDc hDc_ne⟩

private theorem continuous_odeMatLeft {a b k : ℝ} (hab : a < b) (hul : 0 < shockLeft a b)
    (hur : shockRight a b < 1) (hk : 0 < k) (lam : ℂ) : Continuous (odeMatLeft a b k lam) :=
  let h := upperProfileExt_props hab hul hur hk
  let hc := continuous_odeCoeffs_comp k lam h.1 h.2.1; continuous_odeCLM hc.1 hc.2

private theorem continuous_odeMatRight {a b k : ℝ} (hab : a < b) (hul : 0 < shockLeft a b)
    (hur : shockRight a b < 1) (hk : 0 < k) (lam : ℂ) : Continuous (odeMatRight a b k lam) :=
  let h := lowerProfileExt_props hab hul hur hk
  let hc := continuous_odeCoeffs_comp k lam h.1 h.2.1; continuous_odeCLM hc.1 hc.2

private theorem odeCLM_odeCoeff_apply {a b k z : ℝ} (lam : ℂ) {u : ℝ} (hu : u = twProfile a b k z)
    (v : ℂ × ℂ) :
    odeCLM (odeCoeff0 a b k lam u) (odeCoeff1 a b k u) v =
      (v.2, (lam * v.1 - (twCoeffA1 a b k z : ℂ) * v.2 - (twCoeffA0 a b k z : ℂ) * v.1) /
        (twCoeffA2 a b k z : ℂ)) := by
  rw [odeCLM_apply, hu]; refine Prod.ext rfl ?_
  simp only [odeCoeff0, odeCoeff1, twCoeffA0_def, twCoeffA1_def, twCoeffA2_def]; push_cast; ring

private theorem odeMatLeft_apply_of_le {a b k z : ℝ} (hab : a < b) (hul : 0 < shockLeft a b)
    (hur : shockRight a b < 1) (hk : 0 < k) (lam : ℂ) (hz : z ≤ twShockPos a b k) (v : ℂ × ℂ) :
    odeMatLeft a b k lam z v =
      (v.2, (lam * v.1 - (twCoeffA1 a b k z : ℂ) * v.2 - (twCoeffA0 a b k z : ℂ) * v.1) /
        (twCoeffA2 a b k z : ℂ)) :=
  odeCLM_odeCoeff_apply lam ((upperProfileExt_props hab hul hur hk).2.2 z hz) v

private theorem odeMatRight_apply_of_mem {a b k z : ℝ} (hab : a < b) (hul : 0 < shockLeft a b)
    (hur : shockRight a b < 1) (hk : 0 < k) (lam : ℂ) (hz : z ∈ Ioc (twShockPos a b k) 0)
    (v : ℂ × ℂ) :
    odeMatRight a b k lam z v =
      (v.2, (lam * v.1 - (twCoeffA1 a b k z : ℂ) * v.2 - (twCoeffA0 a b k z : ℂ) * v.1) /
        (twCoeffA2 a b k z : ℂ)) :=
  odeCLM_odeCoeff_apply lam ((lowerProfileExt_props hab hul hur hk).2.2 z hz) v

private def gluedOdeSol (a b k : ℝ) (lam : ℂ) (v_s : ℂ × ℂ) (z : ℝ) : ℂ × ℂ :=
  if z ≤ twShockPos a b k then
    TauCeti.linearPropagator (odeMatLeft a b k lam) z (twShockPos a b k) v_s
  else TauCeti.linearPropagator (odeMatRight a b k lam) z (twShockPos a b k) v_s

private theorem gluedOdeSol_isPiecewiseOdeSol {a b k : ℝ} (hab : a < b) (hul : 0 < shockLeft a b)
    (hur : shockRight a b < 1) (hk : 0 < k) (lam : ℂ) (v_s : ℂ × ℂ) :
    IsPiecewiseOdeSol a b k lam (fun z ↦ (gluedOdeSol a b k lam v_s z).1)
      (fun z ↦ (gluedOdeSol a b k lam v_s z).2) := by
  set z_s := twShockPos a b k
  have hML := continuous_odeMatLeft hab hul hur hk lam
  have hMR := continuous_odeMatRight hab hul hur hk lam
  let YL : ℝ → ℂ × ℂ := fun z ↦ TauCeti.linearPropagator (odeMatLeft a b k lam) z z_s v_s
  let YR : ℝ → ℂ × ℂ := fun z ↦ TauCeti.linearPropagator (odeMatRight a b k lam) z z_s v_s
  have hmatch : YL z_s = YR z_s := by
    dsimp only [YL, YR]
    rw [TauCeti.linearPropagator_self hML, TauCeti.linearPropagator_self hMR]
  have hPc : ∀ {M : ℝ → (ℂ × ℂ) →L[ℝ] (ℂ × ℂ)}, Continuous M →
      Continuous (fun z ↦ TauCeti.linearPropagator M z z_s v_s) := fun hM ↦
    ((TauCeti.continuous_linearPropagator hM).comp
      (continuous_id.prodMk continuous_const)).clm_apply continuous_const
  have hY_c : Continuous (gluedOdeSol a b k lam v_s) :=
    continuous_if_le continuous_id continuous_const (hPc hML).continuousOn (hPc hMR).continuousOn
      fun z hz ↦ by dsimp only [YL, YR] at hmatch; rw [hz, hmatch]
  have hYL_d := TauCeti.hasDerivAt_linearPropagator_apply hML z_s v_s
  have hYR_d := TauCeti.hasDerivAt_linearPropagator_apply hMR z_s v_s
  have hfst : ∀ {f : ℝ → ℂ × ℂ} {f' : ℂ × ℂ} {z}, HasDerivAt f f' z →
      HasDerivAt (fun t ↦ (f t).1) f'.1 z :=
    fun hf ↦ (ContinuousLinearMap.fst ℝ ℂ ℂ).hasFDerivAt.comp_hasDerivAt _ hf
  have hsnd : ∀ {f : ℝ → ℂ × ℂ} {f' : ℂ × ℂ} {z}, HasDerivAt f f' z →
      HasDerivAt (fun t ↦ (f t).2) f'.2 z :=
    fun hf ↦ (ContinuousLinearMap.snd ℝ ℂ ℂ).hasFDerivAt.comp_hasDerivAt _ hf
  have hL_eq : ∀ z ≤ z_s, gluedOdeSol a b k lam v_s z = YL z := fun z hz ↦ by
    simp only [gluedOdeSol, YL, z_s, hz, ↓reduceIte]
  have hR_eq : ∀ z ≥ z_s, gluedOdeSol a b k lam v_s z = YR z := fun z hz ↦
    (eq_or_lt_of_le hz).elim (fun h ↦ by rw [← h, hL_eq _ le_rfl, hmatch]) fun hgt ↦ by
      simp only [gluedOdeSol, YR, z_s, not_le.mpr hgt, ↓reduceIte]
  have h1L : ∀ z ≤ z_s, (odeMatLeft a b k lam z (YL z)).1 = (gluedOdeSol a b k lam v_s z).2 :=
    fun z hz ↦ by rw [hL_eq z hz, odeMatLeft, odeCLM_apply]
  have h1R : ∀ z ≥ z_s, (odeMatRight a b k lam z (YR z)).1 = (gluedOdeSol a b k lam v_s z).2 :=
    fun z hz ↦ by rw [hR_eq z hz, odeMatRight, odeCLM_apply]
  refine ⟨(continuous_fst.comp hY_c).continuousOn, (continuous_snd.comp hY_c).continuousOn,
    fun z _ ↦ ?_, fun z hz ↦ ?_, fun z hz ↦ ?_⟩
  · rcases lt_trichotomy z z_s with hlt | rfl | hgt
    · exact ((hfst (hYL_d z)).congr_of_eventuallyEq (by
        filter_upwards [Iio_mem_nhds hlt] with t ht; exact congrArg Prod.fst (hL_eq t ht.le))
        ).congr_deriv (h1L z hlt.le)
    · rw [← hasDerivWithinAt_univ, ← Iic_union_Ici (a := z_s)]
      exact ((h1L z_s le_rfl ▸ (hfst (hYL_d z_s)).hasDerivWithinAt).congr
          (fun t ht ↦ congrArg Prod.fst (hL_eq t ht)) (congrArg Prod.fst (hL_eq z_s le_rfl))).union
        ((h1R z_s le_rfl ▸ (hfst (hYR_d z_s)).hasDerivWithinAt).congr
          (fun t ht ↦ congrArg Prod.fst (hR_eq t ht)) (congrArg Prod.fst (hR_eq z_s le_rfl)))
    · exact ((hfst (hYR_d z)).congr_of_eventuallyEq (by
        filter_upwards [Ioi_mem_nhds hgt] with t ht; exact congrArg Prod.fst (hR_eq t ht.le))
        ).congr_deriv (h1R z hgt.le)
  · have hd := (hsnd (hYL_d z)).congr_of_eventuallyEq
      (by filter_upwards [Iio_mem_nhds hz] with t ht; exact congrArg Prod.snd (hL_eq t ht.le))
    dsimp only [YL] at hL_eq
    rwa [← hL_eq z hz.le, odeMatLeft_apply_of_le hab hul hur hk lam hz.le] at hd
  · have hd := (hsnd (hYR_d z)).congr_of_eventuallyEq
      (by filter_upwards [Ioi_mem_nhds hz.1] with t ht; exact congrArg Prod.snd (hR_eq t ht.le))
    dsimp only [YR] at hR_eq
    rwa [← hR_eq z hz.1.le, odeMatRight_apply_of_mem hab hul hur hk lam ⟨hz.1, hz.2.le⟩] at hd

private theorem gluedOdeSol_at_zero {a b k : ℝ} (hab : a < b) (hul : 0 < shockLeft a b)
    (hur : shockRight a b < 1) (hk : 0 < k) (lam : ℂ) (v : ℂ × ℂ) :
    gluedOdeSol a b k lam
      (TauCeti.linearPropagator (odeMatRight a b k lam) (twShockPos a b k) 0 v) 0 = v := by
  have hMR := continuous_odeMatRight hab hul hur hk lam
  simp only [gluedOdeSol, not_le.mpr (twShockPos_neg hab hul hur hk), ↓reduceIte]
  change (TauCeti.linearPropagator (odeMatRight a b k lam) 0 (twShockPos a b k) *
    TauCeti.linearPropagator (odeMatRight a b k lam) (twShockPos a b k) 0) v = v
  rw [TauCeti.linearPropagator_mul_linearPropagator hMR, TauCeti.linearPropagator_self hMR]; rfl

/-- Existence of a global piecewise ODE solution on `(-∞, 0]` with prescribed Cauchy data at `0`. -/
theorem exists_isPiecewiseOdeSol_at_zero {a b k : ℝ} (hab : a < b) (hul : 0 < shockLeft a b)
    (hur : shockRight a b < 1) (hk : 0 < k) (lam : ℂ) (v₀ v₁ : ℂ) :
    ∃ p p₁ : ℝ → ℂ, IsPiecewiseOdeSol a b k lam p p₁ ∧ p 0 = v₀ ∧ p₁ 0 = v₁ :=
  have h0 := gluedOdeSol_at_zero hab hul hur hk lam (v₀, v₁)
  ⟨_, _, gluedOdeSol_isPiecewiseOdeSol hab hul hur hk lam _,
    congrArg Prod.fst h0, congrArg Prod.snd h0⟩

/-- Existence of a global piecewise ODE solution on `(-∞, 0]` with prescribed Cauchy data at any
point `z₀ ≤ z_s` behind the shock. -/
theorem exists_isPiecewiseOdeSol_from_left {a b k z₀ : ℝ} (hab : a < b) (hul : 0 < shockLeft a b)
    (hur : shockRight a b < 1) (hk : 0 < k) (hz₀ : z₀ ≤ twShockPos a b k) (lam : ℂ) (v₀ v₁ : ℂ) :
    ∃ p p₁ : ℝ → ℂ, IsPiecewiseOdeSol a b k lam p p₁ ∧ p z₀ = v₀ ∧ p₁ z₀ = v₁ := by
  have hML := continuous_odeMatLeft hab hul hur hk lam
  set v_s := TauCeti.linearPropagator (odeMatLeft a b k lam) (twShockPos a b k) z₀ (v₀, v₁)
  have hz : gluedOdeSol a b k lam v_s z₀ = (v₀, v₁) := by
    simp only [gluedOdeSol, hz₀, ↓reduceIte]
    change (TauCeti.linearPropagator (odeMatLeft a b k lam) z₀ (twShockPos a b k) *
      TauCeti.linearPropagator (odeMatLeft a b k lam) (twShockPos a b k) z₀) (v₀, v₁) = _
    rw [TauCeti.linearPropagator_mul_linearPropagator hML, TauCeti.linearPropagator_self hML]; rfl
  exact ⟨_, _, gluedOdeSol_isPiecewiseOdeSol hab hul hur hk lam v_s,
    congrArg Prod.fst hz, congrArg Prod.snd hz⟩

private theorem eq_linearPropagator_of_hasDerivAt_Ioo {M : ℝ → (ℂ × ℂ) →L[ℝ] (ℂ × ℂ)}
    (hM : Continuous M) {w : ℝ → ℂ × ℂ} {c d : ℝ} (hcd : c ≤ d)
    (hcont : ContinuousOn w (Icc c d)) (hw : ∀ z ∈ Ioo c d, HasDerivAt w (M z (w z)) z) :
    w d = TauCeti.linearPropagator M d c (w c) ∧ w c = TauCeti.linearPropagator M c d (w d) := by
  have h1 : w d = TauCeti.linearPropagator M d c (w c) := by
    simpa only [Function.comp_def, id_eq, TauCeti.linearPropagator_self hM, one_apply_eq_self] using
      eq_of_continuousOn_Icc_hasDerivAt_zero hcd
        ((((TauCeti.continuous_linearPropagator hM).comp
          (continuous_const.prodMk continuous_id)).continuousOn).clm_apply hcont)
        fun s hs ↦ ((TauCeti.hasDerivAt_linearPropagator_right hM d s).clm_apply
          (hw s hs)).congr_deriv (by simp only [neg_apply, mul_apply_eq_comp, neg_add_cancel])
  refine ⟨h1, ?_⟩; rw [h1]
  change w c = (TauCeti.linearPropagator M c d * TauCeti.linearPropagator M d c) (w c)
  rw [TauCeti.linearPropagator_mul_swap hM, one_apply_eq_self]

/-- Uniqueness of piecewise ODE solutions on `(-∞, 0]`: two solutions agreeing in value and first
derivative at any single point `z₀ ≤ 0` coincide everywhere on `(-∞, 0]`. -/
theorem isPiecewiseOdeSol_unique {a b k z₀ : ℝ} {lam : ℂ} {p p₁ q q₁ : ℝ → ℂ}
    (hab : a < b) (hul : 0 < shockLeft a b) (hur : shockRight a b < 1) (hk : 0 < k)
    (hp : IsPiecewiseOdeSol a b k lam p p₁) (hq : IsPiecewiseOdeSol a b k lam q q₁)
    (hz₀ : z₀ ≤ 0) (hv : p z₀ = q z₀) (hd : p₁ z₀ = q₁ z₀) :
    ∀ z ≤ 0, p z = q z ∧ p₁ z = q₁ z := by
  set z_s := twShockPos a b k; have hzs := twShockPos_neg hab hul hur hk
  have hdiff := hp.sub hq; let w : ℝ → ℂ × ℂ := fun z ↦ (p z - q z, p₁ z - q₁ z)
  have hw_c : ContinuousOn w (Iic (0 : ℝ)) := hdiff.1.prodMk hdiff.2.1
  have hML := continuous_odeMatLeft hab hul hur hk lam
  have hMR := continuous_odeMatRight hab hul hur hk lam
  have hzero_iff : ∀ z ≤ 0, w z = 0 ↔ w z_s = 0 := fun z hz ↦ by
    by_cases hle : z ≤ z_s
    · have h := eq_linearPropagator_of_hasDerivAt_Ioo hML hle
        (hw_c.mono fun _ (ht : _ ∈ Icc z z_s) ↦ ht.2.trans hzs.le) fun t ht ↦ by
          rw [odeMatLeft_apply_of_le hab hul hur hk lam ht.2.le]
          exact (hdiff.2.2.1 t (ht.2.trans hzs)).prodMk (hdiff.2.2.2.1 t ht.2)
      exact ⟨fun h0 ↦ by rw [h.1, h0, map_zero], fun h0 ↦ by rw [h.2, h0, map_zero]⟩
    · push Not at hle
      have h := eq_linearPropagator_of_hasDerivAt_Ioo hMR hle.le
        (hw_c.mono fun _ (ht : _ ∈ Icc z_s z) ↦ ht.2.trans hz) fun t ht ↦ by
          rw [odeMatRight_apply_of_mem hab hul hur hk lam ⟨ht.1, (ht.2.trans_le hz).le⟩]
          exact (hdiff.2.2.1 t (ht.2.trans_le hz)).prodMk (hdiff.2.2.2.2 t ⟨ht.1, ht.2.trans_le hz⟩)
      exact ⟨fun h0 ↦ by rw [h.2, h0, map_zero], fun h0 ↦ by rw [h.1, h0, map_zero]⟩
  have hws : w z_s = 0 := (hzero_iff z₀ hz₀).mp (Prod.ext (sub_eq_zero.mpr hv) (sub_eq_zero.mpr hd))
  intro z hz; have hwz : w z = 0 := (hzero_iff z hz).mpr hws
  exact ⟨sub_eq_zero.mp (congrArg Prod.fst hwz), sub_eq_zero.mp (congrArg Prod.snd hwz)⟩

/-- Canonical Dirichlet piecewise ODE solution `(p₀, p₀')` with `p₀(0) = 0` and `p₀'(0) = 1`. -/
def dirichletOdeSol (a b k : ℝ) (lam : ℂ) : (ℝ → ℂ) × (ℝ → ℂ) :=
  let v_s := TauCeti.linearPropagator (odeMatRight a b k lam) (twShockPos a b k) 0 (0, 1)
  (fun z ↦ (gluedOdeSol a b k lam v_s z).1, fun z ↦ (gluedOdeSol a b k lam v_s z).2)

/-- `dirichletOdeSol` is a piecewise ODE solution on `(-∞, 0]`. -/
theorem dirichletOdeSol_isPiecewiseOdeSol {a b k : ℝ} (hab : a < b) (hul : 0 < shockLeft a b)
    (hur : shockRight a b < 1) (hk : 0 < k) (lam : ℂ) :
    IsPiecewiseOdeSol a b k lam (dirichletOdeSol a b k lam).1 (dirichletOdeSol a b k lam).2 :=
  gluedOdeSol_isPiecewiseOdeSol hab hul hur hk lam _

/-- The canonical Dirichlet solution vanishes at `z = 0`. -/
theorem dirichletOdeSol_zero_val {a b k : ℝ} (hab : a < b) (hul : 0 < shockLeft a b)
    (hur : shockRight a b < 1) (hk : 0 < k) (lam : ℂ) : (dirichletOdeSol a b k lam).1 0 = 0 :=
  congrArg Prod.fst (gluedOdeSol_at_zero hab hul hur hk lam (0, 1))

/-- The canonical Dirichlet solution has unit derivative at `z = 0`. -/
theorem dirichletOdeSol_zero_deriv {a b k : ℝ} (hab : a < b) (hul : 0 < shockLeft a b)
    (hur : shockRight a b < 1) (hk : 0 < k) (lam : ℂ) : (dirichletOdeSol a b k lam).2 0 = 1 :=
  congrArg Prod.snd (gluedOdeSol_at_zero hab hul hur hk lam (0, 1))

/-! ### Section 2: Abel's Weighted Wronskian Identity Across `z_s` -/

/-- Sturm--Liouville weighted Wronskian `S₁(z) (p(z) q₁(z) - p₁(z) q(z))`. -/
def weightedWronskian (a b k : ℝ) (p p₁ q q₁ : ℝ → ℂ) (z : ℝ) : ℂ :=
  (slWeightS1 a b k z : ℂ) * (p z * q₁ z - p₁ z * q z)

theorem weightedWronskian_def (a b k : ℝ) (p p₁ q q₁ : ℝ → ℂ) (z : ℝ) :
    weightedWronskian a b k p p₁ q q₁ z =
      (slWeightS1 a b k z : ℂ) * (p z * q₁ z - p₁ z * q z) := by rfl

private theorem twCoeffA2_ne_zero {a b k : ℝ} (hab : a < b) (z : ℝ) :
    (twCoeffA2 a b k z : ℂ) ≠ 0 :=
  (twCoeffA2_def a b k z).symm ▸ Complex.ofReal_ne_zero.mpr (quadD_twProfile_pos hab k z).ne'

/-- Abel's identity across the shock: for any two piecewise ODE solutions at the same spectral
parameter `λ`, the Sturm--Liouville weighted Wronskian is constant on `(-∞, 0]`. -/
theorem weightedWronskian_const {a b k : ℝ} {lam : ℂ} {p p₁ q q₁ : ℝ → ℂ}
    (hab : a < b) (hul : 0 < shockLeft a b) (hur : shockRight a b < 1) (hk : 0 < k)
    (hp : IsPiecewiseOdeSol a b k lam p p₁) (hq : IsPiecewiseOdeSol a b k lam q q₁)
    {z₁ z₂ : ℝ} (hz₁ : z₁ ≤ 0) (hz₂ : z₂ ≤ 0) :
    weightedWronskian a b k p p₁ q q₁ z₁ = weightedWronskian a b k p p₁ q q₁ z₂ := by
  set z_s := twShockPos a b k; have hzs := twShockPos_neg hab hul hur hk
  let W : ℝ → ℂ := weightedWronskian a b k p p₁ q q₁
  have hW_cont : ContinuousOn W (Iic (0 : ℝ)) :=
    (Complex.continuous_ofReal.comp_continuousOn (continuousOn_slWeightS1_Iic hab hul hur hk)).mul
      ((hp.1.mul hq.2.1).sub (hp.2.1.mul hq.1))
  have hW_deriv : ∀ z < 0, z ≠ z_s → HasDerivAt W 0 z := fun z hz0 hzne ↦ by
    have hSpq : ∀ {u u₁ : ℝ → ℂ}, IsPiecewiseOdeSol a b k lam u u₁ →
        HasDerivAt (fun s ↦ (slWeightS1 a b k s : ℂ) * u₁ s)
          ((slWeightS3 a b k z : ℂ) * (lam * u z) - (slWeightS2 a b k z : ℂ) * u z) z :=
      fun {u u₁} hu ↦ by
        let u₂ : ℝ → ℂ := fun t ↦ (lam * u t - (twCoeffA1 a b k t : ℂ) * u₁ t -
          (twCoeffA0 a b k t : ℂ) * u t) / (twCoeffA2 a b k t : ℂ)
        have hLu : twLinExpr a b k u u₁ u₂ z = lam * u z := by
          rw [twLinExpr_def]; dsimp only [u₂]; field_simp [twCoeffA2_ne_zero hab z]; ring
        simpa only [hLu] using sturm_liouville_identity (p := u) (p₁ := u₁) (p₂ := u₂)
          hab hul hur hk hzne
          ((lt_or_gt_of_ne hzne).elim (hu.2.2.2.1 z) fun hgt ↦ hu.2.2.2.2 z ⟨hgt, hz0⟩)
    rw [show W = fun s ↦ p s * ((slWeightS1 a b k s : ℂ) * q₁ s) -
        ((slWeightS1 a b k s : ℂ) * p₁ s) * q s by
      ext s; dsimp only [W]; rw [weightedWronskian_def]; ring]
    exact (((hp.2.2.1 z hz0).mul (hSpq hq)).sub ((hSpq hp).mul (hq.2.2.1 z hz0))).congr_deriv
      (by ring)
  have hconst_zs : ∀ z ≤ 0, W z = W z_s := fun z hz ↦ by
    by_cases hle : z ≤ z_s
    · exact (eq_of_continuousOn_Icc_hasDerivAt_zero hle
        (hW_cont.mono fun _ (ht : _ ∈ Icc z z_s) ↦ ht.2.trans hzs.le)
        fun t ht ↦ hW_deriv t (ht.2.trans hzs) ht.2.ne).symm
    · exact eq_of_continuousOn_Icc_hasDerivAt_zero (not_le.mp hle).le
        (hW_cont.mono fun _ (ht : _ ∈ Icc z_s z) ↦ ht.2.trans hz)
        fun t ht ↦ hW_deriv t (ht.2.trans_le hz) ht.1.ne'
  exact (hconst_zs z₁ hz₁).trans (hconst_zs z₂ hz₂).symm

/-! ### Section 3: Far-Field Perturbation Bound, `B ⊆ σ_p(L(ū))`, and `closure B ⊆ σ(L(ū))` -/

private def farErr0 (a b k : ℝ) (lam : ℂ) (z : ℝ) : ℂ :=
  odeCoeff0 a b k lam (upperProfileExt a b k z) -
    (lam - (quadRDeriv a b k 1 : ℂ)) / (quadD a b 1 : ℂ)

private def farErr1 (a b k : ℝ) (z : ℝ) : ℂ :=
  odeCoeff1 a b k (upperProfileExt a b k z) - (-((twSpeed a b k : ℝ) : ℂ) / (quadD a b 1 : ℂ))

private theorem continuous_farErr {a b k : ℝ} (hab : a < b) (hul : 0 < shockLeft a b)
    (hur : shockRight a b < 1) (hk : 0 < k) (lam : ℂ) :
    Continuous (farErr0 a b k lam) ∧ Continuous (farErr1 a b k) :=
  let hp := upperProfileExt_props hab hul hur hk
  let hc := continuous_odeCoeffs_comp k lam hp.1 hp.2.1
  ⟨hc.1.sub continuous_const, hc.2.sub continuous_const⟩

private theorem norm_div_sub_div_le {m d d0 : ℝ} {x x0 : ℂ} (hm : 0 < m) (hd : m ≤ d)
    (hd0 : 0 < d0) :
    ‖x / (d : ℂ) - x0 / (d0 : ℂ)‖ ≤ (‖x - x0‖ * d0 + ‖x0‖ * |d - d0|) / (m * d0) := by
  have hdp : 0 < d := hm.trans_le hd
  have hsub : x / (d : ℂ) - x0 / (d0 : ℂ) =
      ((x - x0) * (d0 : ℂ) - x0 * ((d - d0 : ℝ) : ℂ)) / ((d * d0 : ℝ) : ℂ) := by
    have hd' : (d : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hdp.ne'
    have hd0' : (d0 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hd0.ne'
    push_cast; field_simp [hd', hd0']; ring
  rw [hsub, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (mul_pos hdp hd0)]
  refine div_le_div₀ (by positivity) ?_ (mul_pos hm hd0) (mul_le_mul_of_nonneg_right hd hd0.le)
  simpa only [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hd0] using
    norm_sub_le ((x - x0) * (d0 : ℂ)) (x0 * ((d - d0 : ℝ) : ℂ))

private theorem farErr_exp_bound {a b k : ℝ} (hab : a < b) (hul : 0 < shockLeft a b)
    (hur : shockRight a b < 1) (hk : 0 < k) (lam : ℂ) :
    ∃ C_e > 0, ∀ z ≤ twShockPos a b k,
      ‖farErr0 a b k lam z‖ ≤ C_e * Real.exp (k * z) ∧
      ‖farErr1 a b k z‖ ≤ C_e * Real.exp (k * z) := by
  have hb1 : b < 1 := (right_lt_shockRight hab).trans hur
  have hD1 : 0 < quadD a b 1 :=
    (quadD_one a b).symm ▸ mul_pos (sub_pos.mpr (hab.trans hb1)) (sub_pos.mpr hb1)
  have hm : 0 < (b - a) ^ 2 / 2 := by positivity
  obtain ⟨CD, _, hD_exp⟩ := quadD_comp_twProfile_sub_one_le_exp hab hul hur hk
  obtain ⟨CD1, _, hD1_exp⟩ := twDiffFirstDeriv_comp_twProfile_le_exp hab hul hur hk
  obtain ⟨CD2, _, hD2_exp⟩ := twDiffSecondDeriv_comp_twProfile_le_exp hab hul hur hk
  obtain ⟨CR, _, hR_exp⟩ := quadRDeriv_comp_twProfile_sub_one_le_exp hab hul hur hk
  set den : ℝ := ((b - a) ^ 2 / 2) * quadD a b 1
  set C0 : ℝ := ((CD2 + CR) * quadD a b 1 + ‖lam - (quadRDeriv a b k 1 : ℂ)‖ * CD) / den
  set C1 : ℝ := (2 * CD1 * quadD a b 1 + ‖-((twSpeed a b k : ℝ) : ℂ)‖ * CD) / den
  refine ⟨max (max C0 C1) 1, by positivity, fun z hz ↦ ?_⟩
  set u := twProfile a b k z
  have hup : upperProfileExt a b k z = u := (upperProfileExt_props hab hul hur hk).2.2 z hz
  have hstep : ∀ {A : ℝ} {x x0 : ℂ}, ‖x - x0‖ ≤ A * Real.exp (k * z) →
      ‖x / (quadD a b u : ℂ) - x0 / (quadD a b 1 : ℂ)‖ ≤
        ((A * quadD a b 1 + ‖x0‖ * CD) / den) * Real.exp (k * z) := fun {A x x0} hdx ↦ by
    refine (norm_div_sub_div_le hm (quadD_twProfile_ge hab k z) hD1).trans ?_
    rw [show ((A * quadD a b 1 + ‖x0‖ * CD) / den) * Real.exp (k * z) =
        (A * Real.exp (k * z) * quadD a b 1 + ‖x0‖ * (CD * Real.exp (k * z))) / den by ring]
    exact div_le_div_of_nonneg_right (add_le_add (mul_le_mul_of_nonneg_right hdx hD1.le)
      (mul_le_mul_of_nonneg_left (hD_exp z hz) (norm_nonneg _))) (by positivity)
  refine ⟨?_, ?_⟩
  · rw [farErr0, hup, odeCoeff0]
    refine (hstep (A := CD2 + CR) ?_).trans (mul_le_mul_of_nonneg_right
      ((le_max_left C0 C1).trans (le_max_left _ 1)) (Real.exp_pos _).le)
    rw [show (lam - ((twDiffSecondDeriv a b k u + quadRDeriv a b k u : ℝ) : ℂ)) -
        (lam - (quadRDeriv a b k 1 : ℂ)) =
        -((twDiffSecondDeriv a b k u + (quadRDeriv a b k u - quadRDeriv a b k 1) : ℝ) : ℂ) by
      push_cast; ring, norm_neg, Complex.norm_real, Real.norm_eq_abs]
    exact (abs_add_le _ _).trans (by linarith [hD2_exp z hz, hR_exp z hz])
  · rw [farErr1, hup, odeCoeff1]
    refine (hstep (A := 2 * CD1) ?_).trans (mul_le_mul_of_nonneg_right
      ((le_max_right C0 C1).trans (le_max_left _ 1)) (Real.exp_pos _).le)
    rw [show -((2 * twDiffFirstDeriv a b k u + twSpeed a b k : ℝ) : ℂ) -
        (-((twSpeed a b k : ℝ) : ℂ)) = -((2 * twDiffFirstDeriv a b k u : ℝ) : ℂ) by
      push_cast; ring, norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_mul,
      abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    linarith [hD1_exp z hz]

private theorem norm_farErr_lin_le {a b k z : ℝ} {lam r : ℂ} {Ce : ℝ}
    (h0 : ‖farErr0 a b k lam z‖ ≤ Ce * Real.exp (k * z))
    (h1 : ‖farErr1 a b k z‖ ≤ Ce * Real.exp (k * z)) :
    ‖farErr0 a b k lam z + farErr1 a b k z * r‖ ≤ Ce * (1 + ‖r‖) * Real.exp (k * z) := by
  have htri : ‖farErr0 a b k lam z + farErr1 a b k z * r‖ ≤
      ‖farErr0 a b k lam z‖ + ‖farErr1 a b k z‖ * ‖r‖ := by
    simpa only [norm_mul] using norm_add_le (farErr0 a b k lam z) (farErr1 a b k z * r)
  nlinarith [norm_nonneg r]

private theorem norm_farErr_pair_le {a b k z : ℝ} {lam rp rm u₁ u₂ : ℂ} {Ce M : ℝ}
    (hCe : 0 < Ce) (h0 : ‖farErr0 a b k lam z‖ ≤ Ce * Real.exp (k * z))
    (h1 : ‖farErr1 a b k z‖ ≤ Ce * Real.exp (k * z)) (hu1 : ‖u₁‖ ≤ M) (hu2 : ‖u₂‖ ≤ M) :
    ‖(farErr0 a b k lam z + farErr1 a b k z * rp) * u₁ +
        (farErr0 a b k lam z + farErr1 a b k z * rm) * u₂‖ ≤
      Ce * (2 + ‖rp‖ + ‖rm‖) * Real.exp (k * z) * M := by
  set c₁ := farErr0 a b k lam z + farErr1 a b k z * rp
  set c₂ := farErr0 a b k lam z + farErr1 a b k z * rm
  have htri : ‖c₁ * u₁ + c₂ * u₂‖ ≤ ‖c₁‖ * ‖u₁‖ + ‖c₂‖ * ‖u₂‖ := by
    simpa only [norm_mul] using norm_add_le (c₁ * u₁) (c₂ * u₂)
  have hb1 := mul_le_mul (norm_farErr_lin_le h0 h1 (r := rp)) hu1 (norm_nonneg _) (by positivity)
  have hb2 := mul_le_mul (norm_farErr_lin_le h0 h1 (r := rm)) hu2 (norm_nonneg _) (by positivity)
  linarith

private theorem exp_mul_le_of_le_log_div {k c z : ℝ} (hk : 0 < k) (hc : 0 < c)
    (hz : z ≤ (1 / k) * Real.log c) : Real.exp (k * z) ≤ c := by
  have h := mul_le_mul_of_nonneg_left hz hk.le
  rw [← mul_assoc, mul_one_div_cancel hk.ne', one_mul] at h
  exact (Real.exp_le_exp.mpr h).trans (Real.exp_log hc).le

private theorem exp_mul_exp_neg_eq_one (c : ℂ) (z : ℝ) :
    Complex.exp (c * (z : ℂ)) * Complex.exp (-c * (z : ℂ)) = 1 := by
  rw [← Complex.exp_add, show c * (z : ℂ) + -c * (z : ℂ) = 0 by ring, Complex.exp_zero]

private theorem hasDerivAt_norm_sq_complex {f : ℝ → ℂ} {f' : ℂ} {z : ℝ} (hf : HasDerivAt f f' z) :
    HasDerivAt (fun s ↦ ‖f s‖ ^ 2) (2 * (f' * starRingEnd ℂ (f z)).re) z := by
  rw [show (fun s ↦ ‖f s‖ ^ 2) = fun s ↦ (f s).re ^ 2 + (f s).im ^ 2 by
    ext s; rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring]
  refine (((Complex.reCLM.hasFDerivAt.comp_hasDerivAt z hf).pow 2).add
    ((Complex.imCLM.hasFDerivAt.comp_hasDerivAt z hf).pow 2)).congr_deriv ?_
  simp only [Function.comp_apply, Complex.reCLM_apply, Complex.imCLM_apply,
    Complex.mul_re, Complex.conj_re, Complex.conj_im]; ring

private theorem re_const_mul_sq (c w : ℂ) : (c * w * starRingEnd ℂ w).re = c.re * ‖w‖ ^ 2 := by
  rw [mul_assoc, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]

private theorem abs_re_mul_conj_le (c w : ℂ) : |(c * starRingEnd ℂ w).re| ≤ ‖c‖ * ‖w‖ := by
  simpa only [norm_mul, Complex.norm_conj] using Complex.abs_re_le_norm (c * starRingEnd ℂ w)

private theorem neg_re_mul_conj_le (c w : ℂ) : -((c * starRingEnd ℂ w).re) ≤ ‖c‖ * ‖w‖ :=
  (neg_le_abs _).trans (abs_re_mul_conj_le c w)

private theorem ode_rhs_split {a b k z : ℝ} (hab : a < b) (hul : 0 < shockLeft a b)
    (hur : shockRight a b < 1) (hk : 0 < k) (lam : ℂ) (hz : z ≤ twShockPos a b k) (v₀ v₁ : ℂ) :
    (lam * v₀ - (twCoeffA1 a b k z : ℂ) * v₁ - (twCoeffA0 a b k z : ℂ) * v₀) /
        (twCoeffA2 a b k z : ℂ) =
      -(charRootPlus a b k lam * charRootMinus a b k lam) * v₀ +
        (charRootPlus a b k lam + charRootMinus a b k lam) * v₁ +
        farErr0 a b k lam z * v₀ + farErr1 a b k z * v₁ := by
  have hb1 : b < 1 := (right_lt_shockRight hab).trans hur
  have hD1 : quadD a b 1 ≠ 0 :=
    ((quadD_one a b).symm ▸ mul_pos (sub_pos.mpr (hab.trans hb1)) (sub_pos.mpr hb1)).ne'
  rw [charRootPlus_mul_charRootMinus hD1, charRootPlus_add_charRootMinus hD1, farErr0, farErr1,
    (upperProfileExt_props hab hul hur hk).2.2 z hz, odeCoeff0, odeCoeff1, twCoeffA2_def,
    twCoeffA1_def, twCoeffA0_def, twSpeed_def]; push_cast; ring

private theorem far_field_ode_split {a b k z : ℝ} {lam : ℂ} {p p₁ : ℝ → ℂ}
    (hab : a < b) (hul : 0 < shockLeft a b) (hur : shockRight a b < 1) (hk : 0 < k)
    (hp : IsPiecewiseOdeSol a b k lam p p₁) (hz : z < twShockPos a b k) :
    HasDerivAt p₁
      (-(charRootPlus a b k lam * charRootMinus a b k lam) * p z +
        (charRootPlus a b k lam + charRootMinus a b k lam) * p₁ z +
        farErr0 a b k lam z * p z + farErr1 a b k z * p₁ z) z :=
  (hp.2.2.2.1 z hz).congr_deriv (ode_rhs_split hab hul hur hk lam hz.le (p z) (p₁ z))

private theorem extend_exp_bound_to_zero {p p₁ : ℝ → ℂ} {z₀ rate C₀ : ℝ}
    (hp : ContinuousOn p (Iic (0 : ℝ))) (hp₁ : ContinuousOn p₁ (Iic (0 : ℝ)))
    (hbound : ∀ z ≤ z₀, ‖p z‖ ≤ C₀ * Real.exp (rate * z) ∧ ‖p₁ z‖ ≤ C₀ * Real.exp (rate * z)) :
    ∃ C > 0, ∀ z ≤ 0, ‖p z‖ ≤ C * Real.exp (rate * z) ∧ ‖p₁ z‖ ≤ C * Real.exp (rate * z) := by
  have hexp : ContinuousOn (fun z : ℝ ↦ Real.exp (-rate * z)) (Icc z₀ 0) :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn
  obtain ⟨M₁, hM₁⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hexp.mul (hp.mono fun _ (ht : _ ∈ Icc z₀ 0) ↦ ht.2).norm)
  obtain ⟨M₂, hM₂⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hexp.mul (hp₁.mono fun _ (ht : _ ∈ Icc z₀ 0) ↦ ht.2).norm)
  set C := max (max C₀ (max M₁ M₂)) 1; refine ⟨C, by positivity, fun z hz ↦ ?_⟩
  by_cases hle : z ≤ z₀
  · have hb := hbound z hle; have hC0 : C₀ ≤ C := (le_max_left _ _).trans (le_max_left _ _)
    exact ⟨hb.1.trans (mul_le_mul_of_nonneg_right hC0 (Real.exp_pos _).le),
      hb.2.trans (mul_le_mul_of_nonneg_right hC0 (Real.exp_pos _).le)⟩
  · have hmul : ∀ {f : ℝ → ℂ} {M : ℝ}, ‖Real.exp (-rate * z) * ‖f z‖‖ ≤ M → M ≤ C →
        ‖f z‖ ≤ C * Real.exp (rate * z) := fun hM hMC ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Real.exp_pos _).le (norm_nonneg _))] at hM
      have h1 := mul_le_mul_of_nonneg_left hM (Real.exp_pos (rate * z)).le
      rw [← mul_assoc, ← Real.exp_add, show rate * z + -rate * z = 0 by ring, Real.exp_zero,
        one_mul, mul_comm] at h1
      exact h1.trans (mul_le_mul_of_nonneg_right hMC (Real.exp_pos _).le)
    have hmem : z ∈ Icc z₀ 0 := ⟨(not_le.mp hle).le, hz⟩
    exact ⟨hmul (hM₁ z hmem) (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_left _ _)),
      hmul (hM₂ z hmem) (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_left _ _))⟩

private theorem norm_le_of_sq_add_sq_le {u v : ℂ} {M : ℝ} (hM : 0 ≤ M)
    (h : ‖u‖ ^ 2 + ‖v‖ ^ 2 ≤ M ^ 2) : ‖u‖ ≤ M ∧ ‖v‖ ≤ M :=
  ⟨by nlinarith [sq_nonneg ‖v‖, norm_nonneg u], by nlinarith [sq_nonneg ‖u‖, norm_nonneg v]⟩

/-- Uniform backward exponential decay from any point `s ≤ z₀` for every piecewise ODE solution
when `λ ∈ B` (`leftRegion`), with threshold `z₀ ≤ z_s` and constant `K` independent of the
solution `(p, p₁)` and starting point `s`. -/
theorem leftRegion_ode_backward_bound {a b k : ℝ} {lam : ℂ} (hab : a < b)
    (hul : 0 < shockLeft a b) (hur : shockRight a b < 1) (hk : 0 < k)
    (hlam : lam ∈ leftRegion a b k) :
    ∃ z₀ ≤ twShockPos a b k, ∃ K > 0, ∀ {p p₁ : ℝ → ℂ},
      IsPiecewiseOdeSol a b k lam p p₁ →
      ∀ {s : ℝ}, s ≤ z₀ → ∀ {z : ℝ}, z ≤ s →
        ‖p z‖ ≤ K * (‖p s‖ + ‖p₁ s‖) *
          Real.exp (min (charRootPlus a b k lam).re (charRootMinus a b k lam).re / 2 * (z - s)) ∧
        ‖p₁ z‖ ≤ K * (‖p s‖ + ‖p₁ s‖) *
          Real.exp (min (charRootPlus a b k lam).re (charRootMinus a b k lam).re / 2 *
            (z - s)) := by
  have ha0 := hul.trans (shockLeft_lt_left hab); have hb1 := (right_lt_shockRight hab).trans hur
  set rp := charRootPlus a b k lam; set rm := charRootMinus a b k lam
  obtain ⟨hrp, hrm⟩ := charRoot_re_pos_of_mem_leftRegion ha0 hab hb1 hk hlam
  set γ : ℝ := min rp.re rm.re / 2; have hγ : 0 < γ := by positivity
  set ε : ℝ := γ / 2; have hε : 0 < ε := by positivity
  have hεc : (ε : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hε.ne'
  obtain ⟨Ce, hCe, hE⟩ := farErr_exp_bound hab hul hur hk lam
  set Cη : ℝ := Ce * (1 + ‖rp‖ + ε) / ε; have hCη : 0 < Cη := by positivity
  set z_s := twShockPos a b k; set z₀ : ℝ := min z_s ((1 / k) * Real.log (γ / (2 * Cη)))
  have hz₀_zs : z₀ ≤ z_s := min_le_left _ _
  have hz₀_neg : z₀ ≤ 0 := hz₀_zs.trans (twShockPos_neg hab hul hur hk).le
  set M_init : ℝ := 1 + (1 + ‖rp‖) / ε
  set K : ℝ := (1 + ‖rp‖ + ε) * M_init
  refine ⟨z₀, hz₀_zs, K, by positivity, fun {p p₁} hp {s} hs {z} hz ↦ ?_⟩
  let w₁ : ℝ → ℂ := p; let w₂ : ℝ → ℂ := fun t ↦ (p₁ t - rp * p t) / (ε : ℂ)
  let Φ : ℝ → ℝ := fun t ↦ Real.exp (-2 * γ * t) * (‖w₁ t‖ ^ 2 + ‖w₂ t‖ ^ 2)
  have hw₁_c : ContinuousOn w₁ (Iic z₀) := hp.1.mono fun _ (ht : _ ∈ Iic z₀) ↦ ht.trans hz₀_neg
  have hw₂_c : ContinuousOn w₂ (Iic z₀) :=
    ((hp.2.1.mono fun _ (ht : _ ∈ Iic z₀) ↦ ht.trans hz₀_neg).sub
      (continuousOn_const.mul hw₁_c)).div_const _
  have hΦ_mono : MonotoneOn Φ (Iic z₀) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Iic z₀)
      ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.mul
        ((hw₁_c.norm.pow 2).add (hw₂_c.norm.pow 2))) (fun t ht ↦ ?_) (fun t ht ↦ ?_)
      (f' := fun t ↦ Real.exp (-2 * γ * t) * (-2 * γ * (‖w₁ t‖ ^ 2 + ‖w₂ t‖ ^ 2) +
        2 * ((rp * w₁ t + (ε : ℂ) * w₂ t) * starRingEnd ℂ (w₁ t)).re +
        2 * ((rm * w₂ t + ((farErr0 a b k lam t + farErr1 a b k t * rp) / (ε : ℂ)) * w₁ t +
          farErr1 a b k t * w₂ t) * starRingEnd ℂ (w₂ t)).re))
    · rw [interior_Iic] at ht; have hzs : t < z_s := ht.trans_le hz₀_zs
      have hz0 : t < 0 := hzs.trans (twShockPos_neg hab hul hur hk)
      have hw₁' : HasDerivAt w₁ (rp * w₁ t + (ε : ℂ) * w₂ t) t :=
        (hp.2.2.1 t hz0).congr_deriv (by dsimp only [w₁, w₂]; field_simp [hεc]; ring)
      have hw₂' : HasDerivAt w₂ (rm * w₂ t + ((farErr0 a b k lam t + farErr1 a b k t * rp) /
            (ε : ℂ)) * w₁ t + farErr1 a b k t * w₂ t) t :=
        (((far_field_ode_split hab hul hur hk hp hzs).sub
          ((hp.2.2.1 t hz0).const_mul rp)).div_const (ε : ℂ)).congr_deriv
          (by dsimp only [w₁, w₂]; field_simp [hεc]; ring)
      have hexp' : HasDerivAt (fun u ↦ Real.exp (-2 * γ * u)) (-2 * γ * Real.exp (-2 * γ * t)) t :=
        ((Real.hasDerivAt_exp _).comp t ((hasDerivAt_id t).const_mul (-2 * γ))).congr_deriv
          (by dsimp only [id_eq]; ring)
      exact ((hexp'.mul ((hasDerivAt_norm_sq_complex hw₁').add
        (hasDerivAt_norm_sq_complex hw₂'))).congr_deriv
          (by dsimp only [Pi.add_apply]; ring)).hasDerivWithinAt
    · rw [interior_Iic] at ht; obtain ⟨he0, he1⟩ := hE t (ht.le.trans hz₀_zs)
      set η₁ := (farErr0 a b k lam t + farErr1 a b k t * rp) / (ε : ℂ); set η₂ := farErr1 a b k t
      have hη_exp : Real.exp (k * t) ≤ γ / (2 * Cη) :=
        exp_mul_le_of_le_log_div hk (by positivity) (ht.le.trans (min_le_right _ _))
      have hη1_le : ‖η₁‖ ≤ Cη * Real.exp (k * t) := by
        rw [show η₁ = _ from rfl, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hε]
        refine (div_le_div_of_nonneg_right (norm_farErr_lin_le he0 he1) hε.le).trans ?_
        dsimp only [Cη]; rw [div_mul_eq_mul_div]
        exact div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_right (by nlinarith) (Real.exp_pos _).le) hε.le
      have hη2_le : ‖η₂‖ ≤ Cη * Real.exp (k * t) := he1.trans (mul_le_mul_of_nonneg_right
        (by dsimp only [Cη]; rw [le_div_iff₀ hε]; nlinarith [norm_nonneg rp]) (Real.exp_pos _).le)
      have hη_sum : ‖η₁‖ + 2 * ‖η₂‖ ≤ (3 / 2 : ℝ) * γ := by
        have h1 := mul_le_mul_of_nonneg_left hη_exp hCη.le
        rw [show Cη * (γ / (2 * Cη)) = γ / 2 by field_simp [hCη.ne']] at h1; linarith
      have ht1 : ((rp * w₁ t + (ε : ℂ) * w₂ t) * starRingEnd ℂ (w₁ t)).re =
          rp.re * ‖w₁ t‖ ^ 2 + ε * (w₂ t * starRingEnd ℂ (w₁ t)).re := by
        rw [add_mul, Complex.add_re, re_const_mul_sq, mul_assoc, Complex.re_ofReal_mul]
      have ht2 : ((rm * w₂ t + η₁ * w₁ t + η₂ * w₂ t) * starRingEnd ℂ (w₂ t)).re =
          rm.re * ‖w₂ t‖ ^ 2 + (η₁ * w₁ t * starRingEnd ℂ (w₂ t)).re + η₂.re * ‖w₂ t‖ ^ 2 := by
        rw [add_mul, add_mul, Complex.add_re, Complex.add_re, re_const_mul_sq, re_const_mul_sq]
      have hc1 := neg_re_mul_conj_le (w₂ t) (w₁ t)
      have hc2 := by simpa only [norm_mul] using neg_re_mul_conj_le (η₁ * w₁ t) (w₂ t)
      have hc3 : -η₂.re ≤ ‖η₂‖ := (neg_le_abs _).trans (Complex.abs_re_le_norm η₂)
      have hcs : 2 * (‖w₁ t‖ * ‖w₂ t‖) ≤ ‖w₁ t‖ ^ 2 + ‖w₂ t‖ ^ 2 := by
        nlinarith [sq_nonneg (‖w₁ t‖ - ‖w₂ t‖)]
      refine mul_nonneg (Real.exp_pos _).le ?_; rw [ht1, ht2]
      have h1 := mul_le_mul_of_nonneg_right hη_sum
        (add_nonneg (sq_nonneg ‖w₁ t‖) (sq_nonneg ‖w₂ t‖))
      have h2 : ε * -(w₂ t * starRingEnd ℂ (w₁ t)).re ≤ ε * (‖w₁ t‖ * ‖w₂ t‖) := by
        simpa only [mul_comm ‖w₂ t‖ ‖w₁ t‖] using mul_le_mul_of_nonneg_left hc1 hε.le
      have h3 := mul_le_mul_of_nonneg_left hcs hε.le
      have h4 := mul_le_mul_of_nonneg_left hcs (norm_nonneg η₁)
      have h5 := mul_le_mul_of_nonneg_right hc3 (sq_nonneg ‖w₂ t‖)
      have h6 : 0 ≤ ‖η₂‖ * ‖w₁ t‖ ^ 2 := mul_nonneg (norm_nonneg η₂) (sq_nonneg _)
      have h7 := mul_le_mul_of_nonneg_right (min_le_left rp.re rm.re) (sq_nonneg ‖w₁ t‖)
      have h8 := mul_le_mul_of_nonneg_right (min_le_right rp.re rm.re) (sq_nonneg ‖w₂ t‖)
      dsimp only [ε, γ] at h1 h2 h3 ⊢
      linarith
  set B₀ : ℝ := Real.sqrt (‖w₁ s‖ ^ 2 + ‖w₂ s‖ ^ 2)
  set M : ℝ := B₀ * Real.exp (γ * (z - s)); have hM : 0 ≤ M := by positivity
  have hsq_le : ‖w₁ z‖ ^ 2 + ‖w₂ z‖ ^ 2 ≤ M ^ 2 := by
    have hmul := mul_le_mul_of_nonneg_left (hΦ_mono (hz.trans hs) hs hz)
      (Real.exp_pos (2 * γ * z)).le
    have hpow : Real.exp (2 * γ * z) * Real.exp (-2 * γ * s) = Real.exp (γ * (z - s)) ^ 2 := by
      rw [sq, ← Real.exp_add, ← Real.exp_add]; congr 1; ring
    dsimp only [Φ] at hmul
    rw [← mul_assoc, ← Real.exp_add, show 2 * γ * z + -2 * γ * z = 0 by ring, Real.exp_zero,
      one_mul, ← mul_assoc, hpow] at hmul
    rw [show M ^ 2 = (‖w₁ s‖ ^ 2 + ‖w₂ s‖ ^ 2) * Real.exp (γ * (z - s)) ^ 2 by
      dsimp only [M]; rw [mul_pow, Real.sq_sqrt (by positivity)]]
    nlinarith [sq_nonneg (Real.exp (γ * (z - s)))]
  obtain ⟨hw1_le, hw2_le⟩ := norm_le_of_sq_add_sq_le hM hsq_le
  have hw2_init : ‖w₂ s‖ ≤ ((1 + ‖rp‖) / ε) * (‖p s‖ + ‖p₁ s‖) := by
    dsimp only [w₂]
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hε, div_mul_eq_mul_div]
    refine div_le_div_of_nonneg_right ?_ hε.le
    have htri : ‖p₁ s - rp * p s‖ ≤ ‖p₁ s‖ + ‖rp‖ * ‖p s‖ := by
      simpa only [norm_mul] using norm_sub_le (p₁ s) (rp * p s)
    nlinarith [norm_nonneg rp, norm_nonneg (p s), norm_nonneg (p₁ s)]
  have hB₀_le : B₀ ≤ M_init * (‖p s‖ + ‖p₁ s‖) := by
    have hsum : ‖w₁ s‖ + ‖w₂ s‖ ≤ M_init * (‖p s‖ + ‖p₁ s‖) := by
      dsimp only [w₁, M_init]
      nlinarith [norm_nonneg (p s), norm_nonneg (p₁ s)]
    exact (Real.sqrt_le_iff.mpr ⟨by positivity, by
      nlinarith [norm_nonneg (w₁ s), norm_nonneg (w₂ s)]⟩).trans hsum
  have hp1_le : ‖p₁ z‖ ≤ (‖rp‖ + ε) * M := by
    rw [show p₁ z = rp * w₁ z + (ε : ℂ) * w₂ z by dsimp only [w₁, w₂]; field_simp [hεc]; ring]
    have htri : ‖rp * w₁ z + (ε : ℂ) * w₂ z‖ ≤ ‖rp‖ * ‖w₁ z‖ + ε * ‖w₂ z‖ := by
      simpa only [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hε] using
        norm_add_le (rp * w₁ z) ((ε : ℂ) * w₂ z)
    nlinarith [norm_nonneg rp]
  have hM_le : M ≤ M_init * (‖p s‖ + ‖p₁ s‖) * Real.exp (γ * (z - s)) :=
    mul_le_mul_of_nonneg_right hB₀_le (Real.exp_pos _).le
  have hK1 : M_init ≤ K := by
    dsimp only [K]; nlinarith [show (0 : ℝ) ≤ M_init by positivity, norm_nonneg rp]
  have hK2 : (‖rp‖ + ε) * M_init ≤ K :=
    mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  refine ⟨hw1_le.trans (hM_le.trans ?_), hp1_le.trans ((mul_le_mul_of_nonneg_left hM_le
    (by positivity)).trans ?_)⟩
  · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hK1 (by positivity))
      (Real.exp_pos _).le
  · rw [← mul_assoc, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hK2 (by positivity))
      (Real.exp_pos _).le

/-- Exponential far-field decay of every piecewise ODE solution when `λ ∈ B` (`leftRegion`),
with explicit decay rate `γ = min(Re r₊(λ), Re r₋(λ)) / 2 > 0`. -/
theorem leftRegion_ode_exp_decay {a b k : ℝ} {lam : ℂ} {p p₁ : ℝ → ℂ}
    (hab : a < b) (hul : 0 < shockLeft a b) (hur : shockRight a b < 1) (hk : 0 < k)
    (hlam : lam ∈ leftRegion a b k) (hp : IsPiecewiseOdeSol a b k lam p p₁) :
    ∃ C > 0, ∀ z ≤ 0,
      ‖p z‖ ≤ C * Real.exp (min (charRootPlus a b k lam).re (charRootMinus a b k lam).re / 2 * z) ∧
      ‖p₁ z‖ ≤ C *
        Real.exp (min (charRootPlus a b k lam).re (charRootMinus a b k lam).re / 2 * z) := by
  obtain ⟨z₀, hz₀_zs, K, hK, hback⟩ := leftRegion_ode_backward_bound hab hul hur hk hlam
  set γ := min (charRootPlus a b k lam).re (charRootMinus a b k lam).re / 2
  set C₀ : ℝ := K * (‖p z₀‖ + ‖p₁ z₀‖) * Real.exp (-γ * z₀)
  refine extend_exp_bound_to_zero (z₀ := z₀) hp.1 hp.2.1 (C₀ := C₀) fun z hz ↦ ?_
  obtain ⟨h1, h2⟩ := hback hp le_rfl hz
  have hexp : Real.exp (γ * (z - z₀)) = Real.exp (-γ * z₀) * Real.exp (γ * z) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [hexp] at h1 h2
  exact ⟨by linarith, by linarith⟩

private theorem memLp_two_Iio_of_exp_decay {f : ℝ → ℂ} {γ C : ℝ}
    (hm : AEStronglyMeasurable f (volume.restrict (Iio (0 : ℝ)))) (hγ : 0 < γ)
    (hbound : ∀ z < 0, ‖f z‖ ≤ C * Real.exp (γ * z)) :
    MemLp f 2 (volume.restrict (Iio (0 : ℝ))) := by
  rw [memLp_two_iff_integrable_sq_norm hm]
  refine (IntegrableOn.mono_set ((integrableOn_exp_mul_Iic (by positivity : 0 < 2 * γ)
    (0 : ℝ)).const_mul (C ^ 2)) Iio_subset_Iic_self).mono' (hm.norm.pow 2) ?_
  rw [ae_restrict_iff' measurableSet_Iio]; refine Eventually.of_forall fun z hz ↦ ?_
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  have h1 := hbound z hz
  have h2 : (C * Real.exp (γ * z)) ^ 2 = C ^ 2 * Real.exp ((2 * γ) * z) := by
    rw [mul_pow, sq (Real.exp _), ← Real.exp_add]; ring_nf
  nlinarith [norm_nonneg (f z), h2]

private theorem mem_pointSpectrum_of_isPiecewiseOdeSol_exp_decay {a b k : ℝ} {lam : ℂ}
    {p p₁ : ℝ → ℂ} (hab : a < b) (hul : 0 < shockLeft a b) (hur : shockRight a b < 1)
    (hk : 0 < k) (hp : IsPiecewiseOdeSol a b k lam p p₁) (hp0 : p 0 = 0)
    (hne : ∃ z₀ ≤ 0, p z₀ ≠ 0 ∨ p₁ z₀ ≠ 0) {γ C : ℝ} (hγ : 0 < γ) (hC : 0 < C)
    (hbound : ∀ z ≤ 0, ‖p z‖ ≤ C * Real.exp (γ * z) ∧ ‖p₁ z‖ ≤ C * Real.exp (γ * z)) :
    lam ∈ (twLinOp a b k hab hul hur hk).pointSpectrum := by
  set z_s := twShockPos a b k; have hzs := twShockPos_neg hab hul hur hk
  let p₂ : ℝ → ℂ := fun z ↦ (lam * p z - (twCoeffA1 a b k z : ℂ) * p₁ z -
    (twCoeffA0 a b k z : ℂ) * p z) / (twCoeffA2 a b k z : ℂ)
  have hmp_of : ∀ {g : ℝ → ℂ}, ContinuousOn g (Iic (0 : ℝ)) →
      (∀ z < 0, ‖g z‖ ≤ C * Real.exp (γ * z)) → MemLp g 2 (volume.restrict (Iio (0 : ℝ))) :=
    fun hc hb ↦ memLp_two_Iio_of_exp_decay
      ((hc.mono Iio_subset_Iic_self).aestronglyMeasurable measurableSet_Iio) hγ hb
  have hmp := hmp_of hp.1 fun z hz ↦ (hbound z hz.le).1
  have hmp₁ := hmp_of hp.2.1 fun z hz ↦ (hbound z hz.le).2
  have hm_p₂ : AEStronglyMeasurable p₂ (volume.restrict (Iio (0 : ℝ))) := by
    have hae_set : (Iio z_s ∪ Ioc z_s 0 : Set ℝ) =ᵐ[volume] Iio (0 : ℝ) := by
      rw [ae_eq_set]
      refine ⟨measure_mono_null (fun z ⟨h1, h2⟩ ↦ mem_singleton_iff.mpr (h1.elim
          (fun hlt ↦ (h2 (hlt.trans hzs)).elim) fun h ↦ le_antisymm h.2 (not_lt.mp h2)))
          (measure_singleton 0),
        measure_mono_null (fun z ⟨h1, h2⟩ ↦ mem_singleton_iff.mpr (by
          by_contra h; exact (lt_or_gt_of_ne h).elim (fun hlt ↦ h2 (Or.inl hlt))
            fun hgt ↦ h2 (Or.inr ⟨hgt, h1.le⟩))) (measure_singleton z_s)⟩
    have hc_on : ∀ {s : Set ℝ} {M : ℝ → (ℂ × ℂ) →L[ℝ] (ℂ × ℂ)}, Continuous M → s ⊆ Iic 0 →
        (∀ z ∈ s, p₂ z = (M z (p z, p₁ z)).2) → MeasurableSet s →
        AEStronglyMeasurable p₂ (volume.restrict s) := fun hM hs hEq hm ↦
      ((continuous_snd.comp_continuousOn
        (hM.continuousOn.clm_apply ((hp.1.mono hs).prodMk (hp.2.1.mono hs)))).congr
        hEq).aestronglyMeasurable hm
    rw [← Measure.restrict_congr_set hae_set]
    exact aestronglyMeasurable_union_iff.mpr
      ⟨hc_on (continuous_odeMatLeft hab hul hur hk lam)
          (fun _ (ht : _ ∈ Iio z_s) ↦ (ht.trans hzs).le)
          (fun z hz ↦ by rw [odeMatLeft_apply_of_le hab hul hur hk lam hz.le]) measurableSet_Iio,
        hc_on (continuous_odeMatRight hab hul hur hk lam) (fun _ (ht : _ ∈ Ioc z_s 0) ↦ ht.2)
          (fun z hz ↦ by rw [odeMatRight_apply_of_mem hab hul hur hk lam hz]) measurableSet_Ioc⟩
  obtain ⟨CA1, hCA1⟩ := bounded_twCoeffA1_Iic hab hul hur hk
  obtain ⟨CA0, hCA0⟩ := bounded_twCoeffA0_Iic hab hul hur hk
  have hm : 0 < (b - a) ^ 2 / 2 := by positivity
  set C2 : ℝ := (‖lam‖ + max CA1 0 + max CA0 0) * C / ((b - a) ^ 2 / 2)
  have hmp₂ : MemLp p₂ 2 (volume.restrict (Iio (0 : ℝ))) := by
    refine memLp_two_Iio_of_exp_decay (C := C2) hm_p₂ hγ fun z hz ↦ ?_
    have hDz := quadD_twProfile_ge hab k z; dsimp only [p₂]
    rw [norm_div, twCoeffA2_def, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (hm.trans_le hDz),
      show C2 * Real.exp (γ * z) = (‖lam‖ + max CA1 0 + max CA0 0) * C * Real.exp (γ * z) /
        ((b - a) ^ 2 / 2) by dsimp only [C2]; ring]
    refine div_le_div₀ (by positivity) ?_ hm hDz
    have h1 := norm_sub_le (lam * p z - (twCoeffA1 a b k z : ℂ) * p₁ z)
      ((twCoeffA0 a b k z : ℂ) * p z)
    have h2 := norm_sub_le (lam * p z) ((twCoeffA1 a b k z : ℂ) * p₁ z)
    simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs] at h1 h2
    obtain ⟨hb1, hb2⟩ := hbound z hz.le
    have := mul_le_mul ((hCA1 z hz.le).trans (le_max_left _ 0)) hb2 (norm_nonneg _)
      (le_max_right _ 0)
    have := mul_le_mul ((hCA0 z hz.le).trans (le_max_left _ 0)) hb1 (norm_nonneg _)
      (le_max_right _ 0)
    nlinarith [norm_nonneg lam, norm_nonneg (p z), norm_nonneg (p₁ z)]
  have hint_p₂ : ∀ x y : ℝ, x ≤ y → y ≤ 0 → IntervalIntegrable p₂ volume x y := fun x y hxy hy ↦ by
    have hsub : ∀ {u v : ℝ}, v ≤ 0 → volume.restrict (Ioc u v) ≤ volume.restrict (Iio (0 : ℝ)) :=
      fun {u v} hv ↦ by
        rw [Measure.restrict_congr_set (Ioo_ae_eq_Ioc (a := u) (b := v)).symm]
        exact Measure.restrict_mono (fun _ (ht : _ ∈ Ioo u v) ↦ ht.2.trans_le hv) le_rfl
    exact ⟨(hmp₂.mono_measure (hsub hy)).integrable one_le_two,
      (hmp₂.mono_measure (hsub (hxy.trans hy))).integrable one_le_two⟩
  have hftc : ∀ {u v : ℝ}, u ≤ v → v ≤ 0 → (v ≤ z_s ∨ z_s ≤ u) →
      ∫ t in u..v, p₂ t = p₁ v - p₁ u := fun {u v} huv hv hside ↦
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le huv
      (hp.2.1.mono fun _ (ht : _ ∈ Icc u v) ↦ ht.2.trans hv)
      (fun t ht ↦ hside.elim (fun h1 ↦ hp.2.2.2.1 t (ht.2.trans_le h1))
        (fun h2 ↦ hp.2.2.2.2 t ⟨h2.trans_lt ht.1, ht.2.trans_le hv⟩)) (hint_p₂ u v huv hv)
  have hrep : IsH2ZeroRep p p₁ p₂ := by
    rw [isH2ZeroRep_def]; refine ⟨hmp, hmp₁, hmp₂, hp0, fun x y hxy hy ↦ ?_, fun x y hxy hy ↦ ?_⟩
    · exact (intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hxy
        (hp.1.mono fun _ (ht : _ ∈ Icc x y) ↦ ht.2.trans hy)
        (fun t ht ↦ hp.2.2.1 t (ht.2.trans_le hy))
        ((hp.2.1.mono fun _ (ht : _ ∈ Icc x y) ↦ ht.2.trans hy).intervalIntegrable_of_Icc hxy)).symm
    · by_cases h1 : y ≤ z_s
      · exact (hftc hxy hy (Or.inl h1)).symm
      · by_cases h2 : z_s ≤ x
        · exact (hftc hxy hy (Or.inr h2)).symm
        · push Not at h1 h2
          rw [← intervalIntegral.integral_add_adjacent_intervals (hint_p₂ x z_s h2.le hzs.le)
            (hint_p₂ z_s y h1.le hy), hftc h2.le hzs.le (Or.inl le_rfl),
            hftc h1.le hy (Or.inr le_rfl)]; ring
  set f : Lp ℂ 2 (volume.restrict (Iio (0 : ℝ))) := hmp.toLp p
  have hf_dom : f ∈ (twLinOp a b k hab hul hur hk).domain :=
    (mem_twLinOp_domain_iff hab hul hur hk f).mpr ⟨p, p₁, p₂, hmp.coeFn_toLp, hrep⟩
  have hf_ne : f ≠ 0 := fun hf0 ↦ by
    have h0 : (f : ℝ → ℂ) =ᵐ[volume.restrict (Iio (0 : ℝ))] 0 := by
      rw [hf0]; exact Lp.coeFn_zero _ _ _
    obtain ⟨hp_z, hp1_z, _⟩ := hrep.unique_of_ae_eq isH2ZeroRep_zero (hmp.coeFn_toLp.symm.trans h0)
    obtain ⟨z₀, hz₀, hne₀⟩ := hne
    exact hne₀.elim (fun h ↦ h (hp_z z₀ hz₀)) (fun h ↦ h (hp1_z z₀ hz₀))
  refine ⟨⟨f, hf_dom⟩, hf_ne, Lp.ext ((coeFn_twLinOp_apply hab hul hur hk hf_dom hmp.coeFn_toLp
    hrep).trans (Filter.EventuallyEq.trans (Eventually.of_forall fun z ↦ ?_)
      ((Lp.coeFn_smul lam f).trans (hmp.coeFn_toLp.const_smul lam)).symm))⟩
  rw [twLinExpr_def]; dsimp only [p₂, Pi.smul_apply, smul_eq_mul]
  field_simp [twCoeffA2_ne_zero hab z]; ring

/-- Every spectral parameter `λ ∈ B` (`leftRegion`) is an eigenvalue of `twLinOp`. -/
theorem leftRegion_subset_pointSpectrum {a b k : ℝ} (hab : a < b) (hul : 0 < shockLeft a b)
    (hur : shockRight a b < 1) (hk : 0 < k) :
    leftRegion a b k ⊆ (twLinOp a b k hab hul hur hk).pointSpectrum := fun lam hlam ↦ by
  obtain ⟨hrp, hrm⟩ := charRoot_re_pos_of_mem_leftRegion
    (hul.trans (shockLeft_lt_left hab)) hab ((right_lt_shockRight hab).trans hur) hk hlam
  have hode := dirichletOdeSol_isPiecewiseOdeSol hab hul hur hk lam
  obtain ⟨C, hC, hbound⟩ := leftRegion_ode_exp_decay hab hul hur hk hlam hode
  exact mem_pointSpectrum_of_isPiecewiseOdeSol_exp_decay hab hul hur hk hode
    (dirichletOdeSol_zero_val hab hul hur hk lam)
    ⟨0, le_rfl, Or.inr (by rw [dirichletOdeSol_zero_deriv hab hul hur hk lam]; exact one_ne_zero)⟩
    (by positivity) hC hbound

/-- The closure `closure B` of the left parabolic region is contained in the spectrum of
`twLinOp`. -/
theorem closure_leftRegion_subset_spectrum {a b k : ℝ} (hab : a < b) (hul : 0 < shockLeft a b)
    (hur : shockRight a b < 1) (hk : 0 < k) :
    closure (leftRegion a b k) ⊆ (twLinOp a b k hab hul hur hk).spectrum :=
  closure_minimal ((leftRegion_subset_pointSpectrum hab hul hur hk).trans
    (twLinOp a b k hab hul hur hk).pointSpectrum_subset_spectrum)
    (isClosed_spectrum_twLinOp hab hul hur hk)

/-! ### Section 4: `Ω` Fundamental Solutions and Eigenfunction Exponential Decay -/

private theorem omega_roots_props {a b k : ℝ} (hab : a < b) (hul : 0 < shockLeft a b)
    (hur : shockRight a b < 1) (hk : 0 < k) {lam : ℂ} (hlam : lam ∈ omegaRegion a b k) :
    quadD a b 1 ≠ 0 ∧ 0 < (charRootPlus a b k lam).re ∧ (charRootMinus a b k lam).re < 0 ∧
    (charRootMinus a b k lam - charRootPlus a b k lam).re < 0 ∧
    charRootMinus a b k lam - charRootPlus a b k lam ≠ 0 := by
  have ha0 := hul.trans (shockLeft_lt_left hab); have hb1 := (right_lt_shockRight hab).trans hur
  have hD0 : 0 < quadD a b 0 := (quadD_zero a b).symm ▸ mul_pos ha0 (ha0.trans hab)
  have hD1 : 0 < quadD a b 1 :=
    (quadD_one a b).symm ▸ mul_pos (sub_pos.mpr (hab.trans hb1)) (sub_pos.mpr hb1)
  obtain ⟨hrp_gt, hrm_neg, _⟩ := charRoot_re_of_mem_omegaRegion ha0 hab hb1 hk hlam
  have hrp_pos : 0 < (charRootPlus a b k lam).re := (div_pos (mul_pos hk hD0) hD1).trans hrp_gt
  have hδ_re : (charRootMinus a b k lam - charRootPlus a b k lam).re < 0 := by
    rw [Complex.sub_re]; linarith
  exact ⟨hD1.ne', hrp_pos, hrm_neg, hδ_re, fun h ↦ hδ_re.ne (by rw [h, Complex.zero_re])⟩

private theorem hasDerivAt_complex_exp_mul (c : ℂ) (z : ℝ) :
    HasDerivAt (fun s : ℝ ↦ Complex.exp (c * (s : ℂ))) (c * Complex.exp (c * (z : ℂ))) z :=
  (((Complex.hasDerivAt_exp (c * (z : ℂ))).comp (z : ℂ)
    ((hasDerivAt_id (z : ℂ)).const_mul c)).comp_ofReal).congr_deriv (by ring)

private theorem norm_complex_exp_mul_real (c : ℂ) (x : ℝ) :
    ‖Complex.exp (c * (x : ℂ))‖ = Real.exp (c.re * x) := by
  rw [Complex.norm_exp, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]

private theorem continuous_integral_Iic_subtype {f : ℝ → ℂ} {z₀ : ℝ} (hf : Continuous f)
    (hint : ∀ z ≤ z₀, IntegrableOn f (Iic z) volume) :
    Continuous (fun z : Iic z₀ ↦ ∫ s in Iic z.1, f s) := by
  rw [show (fun z : Iic z₀ ↦ ∫ s in Iic z.1, f s) =
      fun z : Iic z₀ ↦ (∫ s in Iic z₀, f s) + ∫ s in z₀..z.1, f s by
    ext z; linear_combination intervalIntegral.integral_Iic_sub_Iic (hint z₀ le_rfl) (hint z.1 z.2)]
  exact continuous_const.add ((intervalIntegral.continuous_primitive
    (fun a b ↦ hf.intervalIntegrable (μ := volume) a b) z₀).comp continuous_subtype_val)

private theorem hasDerivAt_integral_Iic {f : ℝ → ℂ} {z₀ z : ℝ} (hf : Continuous f)
    (hint : ∀ t ≤ z₀, IntegrableOn f (Iic t) volume) (hz : z < z₀) :
    HasDerivAt (fun t ↦ ∫ s in Iic t, f s) (f z) z := by
  refine ((intervalIntegral.integral_hasDerivAt_right (hf.intervalIntegrable z₀ z)
    (hf.stronglyMeasurableAtFilter volume (𝓝 z)) hf.continuousAt).const_add
      (∫ s in Iic z₀, f s)).congr_of_eventuallyEq ?_
  filter_upwards [Iio_mem_nhds hz] with t ht
  linear_combination intervalIntegral.integral_Iic_sub_Iic (hint z₀ le_rfl) (hint t ht.le)

private theorem norm_diag_pair_le {rp rm u₁ u₂ : ℂ} {B : ℝ} (hB : 0 ≤ B)
    (h1 : ‖u₁‖ ≤ B) (h2 : ‖u₂‖ ≤ B) :
    ‖u₁ + u₂‖ ≤ (2 + ‖rp‖ + ‖rm‖) * B ∧ ‖rp * u₁ + rm * u₂‖ ≤ (2 + ‖rp‖ + ‖rm‖) * B := by
  refine ⟨by have := (norm_add_le u₁ u₂).trans (add_le_add h1 h2)
             nlinarith [norm_nonneg rp, norm_nonneg rm], ?_⟩
  have htri : ‖rp * u₁ + rm * u₂‖ ≤ ‖rp‖ * ‖u₁‖ + ‖rm‖ * ‖u₂‖ := by
    simpa only [norm_mul] using norm_add_le (rp * u₁) (rm * u₂)
  nlinarith [norm_nonneg rp, norm_nonneg rm]

private theorem integral_Iic_exp_bounds {k : ℝ} (hk : 0 < k) {δ : ℂ} (hδ : δ.re < 0)
    {f : ℝ → ℂ} {M z : ℝ} (hf : Continuous f) (hfb : ∀ s ≤ z, ‖f s‖ ≤ M * Real.exp (k * s)) :
    ‖∫ s in Iic z, f s‖ ≤ M / k * Real.exp (k * z) ∧
    ‖Complex.exp (δ * (z : ℂ)) * ∫ s in Iic z, Complex.exp (-δ * (s : ℂ)) * f s‖ ≤
      M / k * Real.exp (k * z) := by
  have hdom : IntegrableOn (fun s : ℝ ↦ M * Real.exp (k * s)) (Iic z) volume :=
    (integrableOn_exp_mul_Iic hk z).const_mul M
  have hval : ∫ s in Iic z, M * Real.exp (k * s) = M / k * Real.exp (k * z) := by
    rw [integral_const_mul, integral_exp_mul_Iic hk z]; ring
  have hbd : ∀ {g : ℝ → ℂ}, Continuous g → (∀ s ∈ Iic z, ‖g s‖ ≤ M * Real.exp (k * s)) →
      ‖∫ s in Iic z, g s‖ ≤ M / k * Real.exp (k * z) := fun hg hgb ↦
    (norm_integral_le_integral_norm _).trans (hval ▸ setIntegral_mono_on
      (hdom.mono' hg.aestronglyMeasurable
        (by rw [ae_restrict_iff' measurableSet_Iic]; exact Eventually.of_forall hgb)).norm
      hdom measurableSet_Iic hgb)
  refine ⟨hbd hf hfb, ?_⟩
  rw [← integral_const_mul, setIntegral_congr_fun measurableSet_Iic (fun s _ ↦ by
    rw [← mul_assoc, ← Complex.exp_add]; congr 2; push_cast; ring :
      ∀ s ∈ Iic z, Complex.exp (δ * (z : ℂ)) * (Complex.exp (-δ * (s : ℂ)) * f s) =
        Complex.exp (δ * ((z - s : ℝ) : ℂ)) * f s)]
  refine hbd ((Complex.continuous_exp.comp (continuous_const.mul
    (Complex.continuous_ofReal.comp (continuous_const.sub continuous_id)))).mul hf) fun s hs ↦ ?_
  rw [norm_mul, norm_complex_exp_mul_real]
  exact (mul_le_of_le_one_left (norm_nonneg _) (Real.exp_le_one_iff.mpr
    (mul_nonpos_of_nonpos_of_nonneg hδ.le (sub_nonneg.mpr hs)))).trans (hfb s hs)

private theorem exists_omega_fixedPoint {k Ct : ℝ} (hk : 0 < k) (hCt : 0 < Ct) {δ : ℂ}
    (hδ : δ.re < 0) {z₀ : ℝ} {g₁ g₂ : ℝ → ℂ} (hg₁ : Continuous g₁) (hg₂ : Continuous g₂)
    (hbound : ∀ s ≤ z₀, ∀ u : ℂ × ℂ, ‖g₁ s * u.1 + g₂ s * u.2‖ ≤ Ct * Real.exp (k * s) * ‖u‖)
    (hsmall : ∀ z ≤ z₀, Ct / k * Real.exp (k * z) ≤ 1 / 2) :
    ∃ U : (Iic z₀) →ᵇ (ℂ × ℂ),
      let extU : ℝ → ℂ × ℂ := fun s ↦ U ⟨min s z₀, min_le_right s z₀⟩
      let hU : ℝ → ℂ := fun s ↦ g₁ s * (extU s).1 + g₂ s * (extU s).2
      Continuous hU ∧ (∀ s ≤ z₀, ‖hU s‖ ≤ Ct * ‖U‖ * Real.exp (k * s)) ∧
      (∀ z ≤ z₀, IntegrableOn hU (Iic z) volume) ∧
      (∀ z ≤ z₀, IntegrableOn (fun s : ℝ ↦ Complex.exp (-δ * (s : ℂ)) * hU s) (Iic z) volume) ∧
      (∀ z ≤ z₀, (extU z).1 = 1 - ∫ s in Iic z, hU s ∧
        (extU z).2 = Complex.exp (δ * (z : ℂ)) * ∫ s in Iic z, Complex.exp (-δ * (s : ℂ)) * hU s) :=
  by
  let B := (Iic z₀) →ᵇ (ℂ × ℂ); let ext : B → ℝ → ℂ × ℂ := fun U s ↦ U ⟨min s z₀, min_le_right s z₀⟩
  let hOf : B → ℝ → ℂ := fun U s ↦ g₁ s * (ext U s).1 + g₂ s * (ext U s).2
  have hcont : ∀ U : B, Continuous (hOf U) := fun U ↦
    let he : Continuous (ext U) :=
      U.continuous.comp ((continuous_id.min continuous_const).subtype_mk fun s ↦ min_le_right s z₀)
    (hg₁.mul (continuous_fst.comp he)).add (hg₂.mul (continuous_snd.comp he))
  have hbd : ∀ U : B, ∀ s ≤ z₀, ‖hOf U s‖ ≤ Ct * ‖U‖ * Real.exp (k * s) := fun U s hs ↦ by
    linarith [(hbound s hs (ext U s)).trans
      (mul_le_mul_of_nonneg_left (U.norm_coe_le_norm _) (by positivity))]
  have hint1 : ∀ U : B, ∀ z ≤ z₀, IntegrableOn (hOf U) (Iic z) volume := fun U z hz ↦
    ((integrableOn_exp_mul_Iic hk z).const_mul (Ct * ‖U‖)).mono' (hcont U).aestronglyMeasurable
      (by rw [ae_restrict_iff' measurableSet_Iic]; exact Eventually.of_forall fun s hs ↦
            hbd U s (hs.trans hz))
  have hcexp : ∀ U : B, Continuous (fun s : ℝ ↦ Complex.exp (-δ * (s : ℂ)) * hOf U s) := fun U ↦
    (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).mul (hcont U)
  have hint2 : ∀ U : B, ∀ z ≤ z₀,
      IntegrableOn (fun s : ℝ ↦ Complex.exp (-δ * (s : ℂ)) * hOf U s) (Iic z) volume :=
    fun U z hz ↦ ((integrableOn_exp_mul_Iic hk z).const_mul
        (Real.exp ((-δ).re * z₀) * (Ct * ‖U‖))).mono' (hcexp U).aestronglyMeasurable (by
      rw [ae_restrict_iff' measurableSet_Iic]; refine Eventually.of_forall fun s hs ↦ ?_
      rw [norm_mul, norm_complex_exp_mul_real]
      have hne : 0 ≤ (-δ).re := by rw [Complex.neg_re]; linarith
      linarith [mul_le_mul (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (hs.trans hz) hne))
        (hbd U s (hs.trans hz)) (norm_nonneg _) (Real.exp_pos _).le])
  let Traw : B → ℝ → ℂ × ℂ := fun U z ↦ (1 - ∫ s in Iic z, hOf U s,
    Complex.exp (δ * (z : ℂ)) * ∫ s in Iic z, Complex.exp (-δ * (s : ℂ)) * hOf U s)
  have hstep : ∀ (V : B) (z : Iic z₀), Ct * ‖V‖ / k * Real.exp (k * z.1) ≤ (1 / 2 : ℝ) * ‖V‖ :=
    fun V z ↦ by
      rw [show Ct * ‖V‖ / k * Real.exp (k * z.1) = (Ct / k * Real.exp (k * z.1)) * ‖V‖ by ring]
      exact mul_le_mul_of_nonneg_right (hsmall z.1 z.2) (norm_nonneg _)
  let T : B → B := fun U ↦ BoundedContinuousFunction.ofNormedAddCommGroup (fun z ↦ Traw U z.1)
    ((continuous_const.sub (continuous_integral_Iic_subtype (hcont U) (hint1 U))).prodMk
      ((Complex.continuous_exp.comp (continuous_const.mul
        (Complex.continuous_ofReal.comp continuous_subtype_val))).mul
        (continuous_integral_Iic_subtype (hcexp U) (hint2 U)))) (1 + (1 / 2 : ℝ) * ‖U‖) fun z ↦ by
      obtain ⟨hb1, hb2⟩ := integral_Iic_exp_bounds hk hδ (hcont U) fun s hs ↦ hbd U s (hs.trans z.2)
      have hs := hstep U z; rw [Prod.norm_def]; refine max_le ?_ (hb2.trans (by linarith))
      have htri := norm_sub_le (1 : ℂ) (∫ s in Iic z.1, hOf U s); rw [norm_one] at htri; linarith
  have hT_contr : ContractingWith (1 / 2 : ℝ≥0) T := by
    refine ⟨by norm_num, LipschitzWith.of_dist_le_mul fun U V ↦ ?_⟩
    rw [dist_eq_norm, dist_eq_norm, NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat]
    refine (BoundedContinuousFunction.norm_le (by positivity)).2 fun z ↦ ?_
    have hsub : ∀ s, hOf U s - hOf V s = hOf (U - V) s := fun s ↦ by
      dsimp only [hOf, ext]; simp only [sub_apply, Prod.fst_sub, Prod.snd_sub]; ring
    have hd1 : (T U z).1 - (T V z).1 = -(∫ s in Iic z.1, hOf (U - V) s) := by
      change (1 - ∫ s in Iic z.1, hOf U s) - (1 - ∫ s in Iic z.1, hOf V s) = _
      have := integral_sub (hint1 U z.1 z.2) (hint1 V z.1 z.2)
      simp_rw [hsub] at this; linear_combination this
    have hd2 : (T U z).2 - (T V z).2 = Complex.exp (δ * (z.1 : ℂ)) *
        ∫ s in Iic z.1, Complex.exp (-δ * (s : ℂ)) * hOf (U - V) s := by
      change Complex.exp (δ * (z.1 : ℂ)) * (∫ s in Iic z.1, Complex.exp (-δ * (s : ℂ)) * hOf U s) -
        Complex.exp (δ * (z.1 : ℂ)) * (∫ s in Iic z.1, Complex.exp (-δ * (s : ℂ)) * hOf V s) = _
      rw [← mul_sub, ← integral_sub (hint2 U z.1 z.2) (hint2 V z.1 z.2)]
      exact congrArg _ (setIntegral_congr_fun measurableSet_Iic fun s _ ↦ by rw [← mul_sub, hsub])
    obtain ⟨hb1, hb2⟩ := integral_Iic_exp_bounds hk hδ (hcont (U - V))
      fun s hs ↦ hbd (U - V) s (hs.trans z.2)
    rw [sub_apply, Prod.norm_def, Prod.fst_sub, Prod.snd_sub, hd1, hd2, norm_neg]
    exact max_le (hb1.trans (hstep (U - V) z)) (hb2.trans (hstep (U - V) z))
  let U : B := hT_contr.fixedPoint T
  refine ⟨U, hcont U, hbd U, hint1 U, hint2 U, fun z hz ↦ ?_⟩
  have hpt : ext U z = Traw U z := by
    dsimp only [ext]
    rw [show (⟨min z z₀, min_le_right z z₀⟩ : Iic z₀) = ⟨z, hz⟩ from Subtype.ext (min_eq_left hz),
      ← congrArg (fun f : B ↦ f ⟨z, hz⟩) hT_contr.fixedPoint_isFixedPt]; rfl
  exact ⟨congrArg Prod.fst hpt, congrArg Prod.snd hpt⟩

/-- Existence of the decaying fundamental solution `p₊` in `Ω` satisfying
`exp(-r₊(λ) z) p₊(z) → 1` as `z → -∞` together with uniform `exp(Re(r₊(λ)) z)` decay bounds for
both `p₊` and `p₊'` on `(-∞, 0]`. -/
theorem exists_decayingOdeSol_omegaRegion {a b k : ℝ} (hab : a < b) (hul : 0 < shockLeft a b)
    (hur : shockRight a b < 1) (hk : 0 < k) {lam : ℂ} (hlam : lam ∈ omegaRegion a b k) :
    ∃ pPlus pPlus' : ℝ → ℂ, ∃ C > 0,
      IsPiecewiseOdeSol a b k lam pPlus pPlus' ∧
      Tendsto (fun z : ℝ ↦ Complex.exp (-charRootPlus a b k lam * (z : ℂ)) * pPlus z)
        atBot (𝓝 1) ∧
      ∀ z ≤ 0,
        ‖pPlus z‖ ≤ C * Real.exp ((charRootPlus a b k lam).re * z) ∧
        ‖pPlus' z‖ ≤ C * Real.exp ((charRootPlus a b k lam).re * z) := by
  set rp := charRootPlus a b k lam; set rm := charRootMinus a b k lam; set δ : ℂ := rm - rp
  obtain ⟨_, _, _, hδ_re, hδ_ne⟩ := omega_roots_props hab hul hur hk hlam
  have hδ_ne' : δ ≠ 0 := hδ_ne; have hδ_norm : 0 < ‖δ‖ := norm_pos_iff.mpr hδ_ne'
  obtain ⟨Ce, hCe, hE⟩ := farErr_exp_bound hab hul hur hk lam; set z_s := twShockPos a b k
  let g₁ : ℝ → ℂ := fun s ↦ (farErr0 a b k lam s + farErr1 a b k s * rp) / δ
  let g₂ : ℝ → ℂ := fun s ↦ (farErr0 a b k lam s + farErr1 a b k s * rm) / δ
  obtain ⟨hf0, hf1⟩ := continuous_farErr hab hul hur hk lam
  set Ct : ℝ := Ce * (2 + ‖rp‖ + ‖rm‖) / ‖δ‖; have hCt : 0 < Ct := by positivity
  set z₀ : ℝ := min z_s ((1 / k) * Real.log (k / (2 * Ct)))
  have hz₀_zs : z₀ ≤ z_s := min_le_left _ _
  have hz₀_neg : z₀ ≤ 0 := hz₀_zs.trans (twShockPos_neg hab hul hur hk).le
  have hg_bound : ∀ s ≤ z₀, ∀ u : ℂ × ℂ,
      ‖g₁ s * u.1 + g₂ s * u.2‖ ≤ Ct * Real.exp (k * s) * ‖u‖ := fun s hs u ↦ by
    obtain ⟨he0, he1⟩ := hE s (hs.trans hz₀_zs)
    rw [show g₁ s * u.1 + g₂ s * u.2 = ((farErr0 a b k lam s + farErr1 a b k s * rp) * u.1 +
        (farErr0 a b k lam s + farErr1 a b k s * rm) * u.2) / δ by dsimp only [g₁, g₂]; ring,
      norm_div, show Ct * Real.exp (k * s) * ‖u‖ =
        Ce * (2 + ‖rp‖ + ‖rm‖) * Real.exp (k * s) * ‖u‖ / ‖δ‖ by dsimp only [Ct]; ring]
    exact div_le_div_of_nonneg_right
      (norm_farErr_pair_le hCe he0 he1 (norm_fst_le u) (norm_snd_le u)) hδ_norm.le
  have hsmall : ∀ z ≤ z₀, Ct / k * Real.exp (k * z) ≤ 1 / 2 := fun z hz ↦ by
    have h1 := mul_le_mul_of_nonneg_left (exp_mul_le_of_le_log_div hk (by positivity)
      (hz.trans (min_le_right _ _))) (by positivity : 0 ≤ Ct / k)
    rwa [show Ct / k * (k / (2 * Ct)) = 1 / 2 by field_simp [hk.ne', hCt.ne']] at h1
  obtain ⟨U, hU_cont, hU_bound, hU_int1, hU_int2, hU_fix⟩ := exists_omega_fixedPoint hk hCt hδ_re
    ((hf0.add (hf1.mul continuous_const)).div_const δ)
    ((hf0.add (hf1.mul continuous_const)).div_const δ) hg_bound hsmall
  let extU : ℝ → ℂ × ℂ := fun s ↦ U ⟨min s z₀, min_le_right s z₀⟩
  let hU : ℝ → ℂ := fun s ↦ g₁ s * (extU s).1 + g₂ s * (extU s).2
  let YL : ℝ → ℂ × ℂ := fun z ↦
    (Complex.exp (rp * (z : ℂ)) * ((extU z).1 + (extU z).2),
     Complex.exp (rp * (z : ℂ)) * (rp * (extU z).1 + rm * (extU z).2))
  have hYL_cont : ContinuousOn YL (Iic z₀) :=
    let hext : Continuous extU :=
      U.continuous.comp ((continuous_id.min continuous_const).subtype_mk fun s ↦ min_le_right s z₀)
    let hexp : Continuous (fun s : ℝ ↦ Complex.exp (rp * (s : ℂ))) :=
      Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)
    ((hexp.mul ((continuous_fst.comp hext).add (continuous_snd.comp hext))).prodMk
      (hexp.mul ((continuous_const.mul (continuous_fst.comp hext)).add
        (continuous_const.mul (continuous_snd.comp hext))))).continuousOn
  have hYL_deriv : ∀ z < z₀, HasDerivAt YL (odeMatLeft a b k lam z (YL z)) z := fun z hz ↦ by
    have hU1_d : HasDerivAt (fun t ↦ (extU t).1) (-hU z) z :=
      ((hasDerivAt_integral_Iic hU_cont hU_int1 hz).const_sub 1).congr_of_eventuallyEq
        (by filter_upwards [Iio_mem_nhds hz] with t ht; exact (hU_fix t ht.le).1)
    have hF2_c : Continuous (fun s : ℝ ↦ Complex.exp (-δ * (s : ℂ)) * hU s) :=
      (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).mul hU_cont
    have hU2_d : HasDerivAt (fun t ↦ (extU t).2) (δ * (extU z).2 + hU z) z := by
      refine (((hasDerivAt_complex_exp_mul δ z).mul
        (hasDerivAt_integral_Iic hF2_c hU_int2 hz)).congr_of_eventuallyEq
        (by filter_upwards [Iio_mem_nhds hz] with t ht; exact (hU_fix t ht.le).2)).congr_deriv ?_
      rw [(hU_fix z hz.le).2]; linear_combination hU z * exp_mul_exp_neg_eq_one δ z
    have hexp_d := hasDerivAt_complex_exp_mul rp z
    have hY1_d : HasDerivAt (fun t ↦ (YL t).1) (YL z).2 z :=
      (hexp_d.mul (hU1_d.add hU2_d)).congr_deriv (by dsimp only [Pi.add_apply, YL, δ]; ring)
    have hY2_d : HasDerivAt (fun t ↦ (YL t).2) ((odeMatLeft a b k lam z (YL z)).2) z := by
      refine (hexp_d.mul ((hU1_d.const_mul rp).add (hU2_d.const_mul rm))).congr_deriv ?_
      have hz_zs : z ≤ z_s := hz.le.trans hz₀_zs
      rw [odeMatLeft_apply_of_le hab hul hur hk lam hz_zs,
        ode_rhs_split hab hul hur hk lam hz_zs (YL z).1 (YL z).2]
      have hδh : δ * hU z = (farErr0 a b k lam z + farErr1 a b k z * rp) * (extU z).1 +
          (farErr0 a b k lam z + farErr1 a b k z * rm) * (extU z).2 := by
        dsimp only [hU, g₁, g₂]; field_simp [hδ_ne']
      dsimp only [Pi.add_apply, YL]; linear_combination Complex.exp (rp * (z : ℂ)) * hδh
    exact ((show (odeMatLeft a b k lam z (YL z)).1 = (YL z).2 by rw [odeMatLeft, odeCLM_apply]) ▸
      hY1_d).prodMk hY2_d
  obtain ⟨pPlus, pPlus', hode, hpz₀, hp'z₀⟩ :=
    exists_isPiecewiseOdeSol_from_left hab hul hur hk hz₀_zs lam (YL z₀).1 (YL z₀).2
  have hagree : ∀ z ≤ z₀, pPlus z = (YL z).1 ∧ pPlus' z = (YL z).2 := fun z hz ↦ by
    have hML := continuous_odeMatLeft hab hul hur hk lam
    have hP_eq := (eq_linearPropagator_of_hasDerivAt_Ioo hML hz
      ((hode.1.mono fun _ (ht : _ ∈ Icc z z₀) ↦ ht.2.trans hz₀_neg).prodMk
        (hode.2.1.mono fun _ (ht : _ ∈ Icc z z₀) ↦ ht.2.trans hz₀_neg)) fun t ht ↦ by
        have htz : t < z_s := ht.2.trans_le hz₀_zs
        rw [odeMatLeft_apply_of_le hab hul hur hk lam htz.le]
        exact (hode.2.2.1 t (htz.trans (twShockPos_neg hab hul hur hk))).prodMk
          (hode.2.2.2.1 t htz)).2
    have hYL_eq := (eq_linearPropagator_of_hasDerivAt_Ioo hML hz
      (hYL_cont.mono fun _ (ht : _ ∈ Icc z z₀) ↦ ht.2) fun t ht ↦ hYL_deriv t ht.2).2
    have hsame : (pPlus z, pPlus' z) = YL z := by rw [hP_eq, hYL_eq, hpz₀, hp'z₀]
    exact ⟨congrArg Prod.fst hsame, congrArg Prod.snd hsame⟩
  have hlim : Tendsto (fun z : ℝ ↦ Complex.exp (-rp * (z : ℂ)) * pPlus z) atBot (𝓝 1) := by
    have hzero : Tendsto (fun z : ℝ ↦ 2 * (Ct * ‖U‖ / k) * Real.exp (k * z)) atBot (𝓝 0) := by
      simpa only [Function.comp_def, id_eq, mul_zero] using
        (Real.tendsto_exp_atBot.comp (Tendsto.const_mul_atBot hk tendsto_id)).const_mul _
    rw [Metric.tendsto_nhds]; intro ε hε
    filter_upwards [eventually_le_atBot z₀, hzero.eventually (gt_mem_nhds hε)] with z hz hlt
    have heq : Complex.exp (-rp * (z : ℂ)) * pPlus z - 1 = -(∫ s in Iic z, hU s) +
        Complex.exp (δ * (z : ℂ)) * ∫ s in Iic z, Complex.exp (-δ * (s : ℂ)) * hU s := by
      rw [(hagree z hz).1]; dsimp only [YL]
      have h1 := (hU_fix z hz).1; have h2 := (hU_fix z hz).2
      change (extU z).1 = 1 - ∫ s in Iic z, hU s at h1
      change (extU z).2 = Complex.exp (δ * (z : ℂ)) *
        ∫ s in Iic z, Complex.exp (-δ * (s : ℂ)) * hU s at h2
      rw [← mul_assoc, mul_comm (Complex.exp (-rp * (z : ℂ))), exp_mul_exp_neg_eq_one rp z,
        one_mul, h1, h2]; ring
    obtain ⟨hb1, hb2⟩ := integral_Iic_exp_bounds hk hδ_re hU_cont
      fun s hs ↦ hU_bound s (hs.trans hz)
    change ‖∫ s in Iic z, hU s‖ ≤ _ at hb1
    change ‖Complex.exp (δ * (z : ℂ)) * ∫ s in Iic z, Complex.exp (-δ * (s : ℂ)) * hU s‖ ≤ _ at hb2
    rw [dist_eq_norm, heq]
    have htri := norm_add_le (-(∫ s in Iic z, hU s))
      (Complex.exp (δ * (z : ℂ)) * ∫ s in Iic z, Complex.exp (-δ * (s : ℂ)) * hU s)
    rw [norm_neg] at htri; linarith
  obtain ⟨C, hC, hbound⟩ := extend_exp_bound_to_zero (z₀ := z₀) hode.1 hode.2.1
    (rate := rp.re) (C₀ := (2 + ‖rp‖ + ‖rm‖) * ‖U‖) fun z hz ↦ by
      obtain ⟨hp_eq, hp'_eq⟩ := hagree z hz
      obtain ⟨hs1, hs2⟩ := norm_diag_pair_le (rp := rp) (rm := rm) (norm_nonneg U)
        ((norm_fst_le _).trans (U.norm_coe_le_norm _))
        ((norm_snd_le _).trans (U.norm_coe_le_norm _))
      rw [hp_eq, hp'_eq]; dsimp only [YL]; rw [norm_mul, norm_mul, norm_complex_exp_mul_real]
      exact ⟨by nlinarith [Real.exp_pos (rp.re * z)], by nlinarith [Real.exp_pos (rp.re * z)]⟩
  exact ⟨pPlus, pPlus', C, hC, hode, hlim, hbound⟩

/-- Universal backward growth bound in `Ω`: every piecewise ODE solution satisfies
`‖p(z)‖, ‖p₁(z)‖ ≤ C exp(Re(r₋(λ)) z)` on `(-∞, 0]`. -/
theorem omegaRegion_ode_growth_bound {a b k : ℝ} {lam : ℂ} {p p₁ : ℝ → ℂ}
    (hab : a < b) (hul : 0 < shockLeft a b) (hur : shockRight a b < 1) (hk : 0 < k)
    (hlam : lam ∈ omegaRegion a b k) (hp : IsPiecewiseOdeSol a b k lam p p₁) :
    ∃ C > 0, ∀ z ≤ 0,
      ‖p z‖ ≤ C * Real.exp ((charRootMinus a b k lam).re * z) ∧
      ‖p₁ z‖ ≤ C * Real.exp ((charRootMinus a b k lam).re * z) := by
  set rp := charRootPlus a b k lam; set rm := charRootMinus a b k lam; set δ : ℂ := rm - rp
  obtain ⟨_, hrp_pos, hrm_neg, _, hδ_ne⟩ := omega_roots_props hab hul hur hk hlam
  have hrmp : rm - rp ≠ 0 := hδ_ne; have hδ_norm : 0 < ‖δ‖ := norm_pos_iff.mpr hδ_ne
  obtain ⟨Ce, hCe, hE⟩ := farErr_exp_bound hab hul hur hk lam
  set Ct : ℝ := Ce * (2 + ‖rp‖ + ‖rm‖) / ‖δ‖; have hCt : 0 < Ct := by positivity
  set z_s := twShockPos a b k; have hzs := twShockPos_neg hab hul hur hk
  let v₁ : ℝ → ℂ := fun z ↦ Complex.exp (-rm * (z : ℂ)) * ((rm * p z - p₁ z) / δ)
  let v₂ : ℝ → ℂ := fun z ↦ Complex.exp (-rm * (z : ℂ)) * ((-rp * p z + p₁ z) / δ)
  let Ψ : ℝ → ℝ := fun z ↦ Real.exp ((4 * Ct / k) * Real.exp (k * z)) * (‖v₁ z‖ ^ 2 + ‖v₂ z‖ ^ 2)
  let hV : ℝ → ℂ := fun z ↦ ((farErr0 a b k lam z + farErr1 a b k z * rp) * v₁ z +
    (farErr0 a b k lam z + farErr1 a b k z * rm) * v₂ z) / δ
  have hexp_c : ContinuousOn (fun z : ℝ ↦ Complex.exp (-rm * (z : ℂ))) (Iic z_s) :=
    (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).continuousOn
  have hp_c := hp.1.mono fun _ (ht : _ ∈ Iic z_s) ↦ ht.trans hzs.le
  have hp1_c := hp.2.1.mono fun _ (ht : _ ∈ Iic z_s) ↦ ht.trans hzs.le
  have hΨ_mono : MonotoneOn Ψ (Iic z_s) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Iic z_s)
      ((Real.continuous_exp.comp (continuous_const.mul
        (Real.continuous_exp.comp (continuous_const.mul continuous_id)))).continuousOn.mul
        (((hexp_c.mul (((continuousOn_const.mul hp_c).sub hp1_c).div_const δ)).norm.pow 2).add
          ((hexp_c.mul (((continuousOn_const.mul hp_c).add hp1_c).div_const δ)).norm.pow 2)))
      (fun z hz ↦ ?_) (fun z hz ↦ ?_)
      (f' := fun z ↦ Real.exp ((4 * Ct / k) * Real.exp (k * z)) *
        (4 * Ct * Real.exp (k * z) * (‖v₁ z‖ ^ 2 + ‖v₂ z‖ ^ 2) +
          2 * (((rp - rm) * v₁ z - hV z) * starRingEnd ℂ (v₁ z)).re +
          2 * (hV z * starRingEnd ℂ (v₂ z)).re))
    · rw [interior_Iic] at hz; have hp' := hp.2.2.1 z (hz.trans hzs)
      have hp1' : HasDerivAt p₁ (-(rp * rm) * p z + (rp + rm) * p₁ z +
          farErr0 a b k lam z * p z + farErr1 a b k z * p₁ z) z :=
        far_field_ode_split hab hul hur hk hp hz
      have hexp_d := hasDerivAt_complex_exp_mul (-rm) z
      have hv₁' : HasDerivAt v₁ ((rp - rm) * v₁ z - hV z) z :=
        (hexp_d.mul (((hp'.const_mul rm).sub hp1').div_const δ)).congr_deriv
          (by dsimp only [Pi.sub_apply, Pi.add_apply, v₁, v₂, hV, δ]; field_simp [hrmp]; ring)
      have hv₂' : HasDerivAt v₂ (hV z) z :=
        (hexp_d.mul (((hp'.const_mul (-rp)).add hp1').div_const δ)).congr_deriv
          (by dsimp only [Pi.sub_apply, Pi.add_apply, v₁, v₂, hV, δ]; field_simp [hrmp]; ring)
      have hfac' : HasDerivAt (fun s ↦ Real.exp ((4 * Ct / k) * Real.exp (k * s)))
          (4 * Ct * Real.exp (k * z) * Real.exp ((4 * Ct / k) * Real.exp (k * z))) z :=
        ((Real.hasDerivAt_exp _).comp z (((Real.hasDerivAt_exp (k * z)).comp z
          ((hasDerivAt_id z).const_mul k)).const_mul (4 * Ct / k))).congr_deriv
          (by simp only [Function.comp_def]; field_simp [hk.ne'])
      exact ((hfac'.mul ((hasDerivAt_norm_sq_complex hv₁').add
        (hasDerivAt_norm_sq_complex hv₂'))).congr_deriv
          (by dsimp only [Pi.add_apply]; ring)).hasDerivWithinAt
    · rw [interior_Iic] at hz; obtain ⟨he0, he1⟩ := hE z hz.le; set m := max ‖v₁ z‖ ‖v₂ z‖
      have hhV : ‖hV z‖ ≤ Ct * Real.exp (k * z) * m := by
        dsimp only [hV]
        rw [norm_div, show Ct * Real.exp (k * z) * m =
          Ce * (2 + ‖rp‖ + ‖rm‖) * Real.exp (k * z) * m / ‖δ‖ by dsimp only [Ct]; ring]
        exact div_le_div_of_nonneg_right
          (norm_farErr_pair_le hCe he0 he1 (le_max_left _ _) (le_max_right _ _)) hδ_norm.le
      have hre1 : (((rp - rm) * v₁ z - hV z) * starRingEnd ℂ (v₁ z)).re =
          (rp.re - rm.re) * ‖v₁ z‖ ^ 2 - (hV z * starRingEnd ℂ (v₁ z)).re := by
        rw [sub_mul, Complex.sub_re, re_const_mul_sq, Complex.sub_re]
      have hc1 := (le_abs_self _).trans (abs_re_mul_conj_le (hV z) (v₁ z))
      have hc2 := neg_re_mul_conj_le (hV z) (v₂ z)
      have hmsq : m ^ 2 ≤ ‖v₁ z‖ ^ 2 + ‖v₂ z‖ ^ 2 := by
        rcases max_cases ‖v₁ z‖ ‖v₂ z‖ with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [show m = _ from h] <;>
          nlinarith [sq_nonneg ‖v₁ z‖, sq_nonneg ‖v₂ z‖]
      have h1 : m * (‖v₁ z‖ + ‖v₂ z‖) ≤ 2 * (‖v₁ z‖ ^ 2 + ‖v₂ z‖ ^ 2) := by
        nlinarith [le_max_left ‖v₁ z‖ ‖v₂ z‖, le_max_right ‖v₁ z‖ ‖v₂ z‖, norm_nonneg (v₁ z)]
      have hprod : ‖hV z‖ * (‖v₁ z‖ + ‖v₂ z‖) ≤
          2 * Ct * Real.exp (k * z) * (‖v₁ z‖ ^ 2 + ‖v₂ z‖ ^ 2) := by
        have := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ Ct * Real.exp (k * z))
        nlinarith [norm_nonneg (v₁ z), norm_nonneg (v₂ z)]
      refine mul_nonneg (Real.exp_pos _).le ?_; rw [hre1]; nlinarith [sq_nonneg ‖v₁ z‖]
  set B₀ : ℝ := Real.sqrt (Ψ z_s)
  have hΨ_nn : 0 ≤ Ψ z_s := mul_nonneg (Real.exp_pos _).le (by positivity)
  refine extend_exp_bound_to_zero (z₀ := z_s) hp.1 hp.2.1 (rate := rm.re)
    (C₀ := (2 + ‖rp‖ + ‖rm‖) * B₀) fun z hz ↦ ?_
  have hle : ‖v₁ z‖ ^ 2 + ‖v₂ z‖ ^ 2 ≤ B₀ ^ 2 := by
    have : (1 : ℝ) ≤ Real.exp ((4 * Ct / k) * Real.exp (k * z)) := Real.one_le_exp (by positivity)
    rw [show B₀ ^ 2 = Ψ z_s from Real.sq_sqrt hΨ_nn]
    nlinarith [hΨ_mono hz le_rfl hz, sq_nonneg ‖v₁ z‖, sq_nonneg ‖v₂ z‖]
  obtain ⟨hv1, hv2⟩ := norm_le_of_sq_add_sq_le (Real.sqrt_nonneg _) hle
  have hp_eq : p z = Complex.exp (rm * (z : ℂ)) * (v₁ z + v₂ z) := by
    dsimp only [v₁, v₂, δ]
    have hs : (rm * p z - p₁ z) / (rm - rp) + (-rp * p z + p₁ z) / (rm - rp) = p z := by
      field_simp [hrmp]; ring
    rw [← mul_add, hs, ← mul_assoc, exp_mul_exp_neg_eq_one rm z, one_mul]
  have hp1_eq : p₁ z = Complex.exp (rm * (z : ℂ)) * (rp * v₁ z + rm * v₂ z) := by
    dsimp only [v₁, v₂, δ]
    have hs : rp * ((rm * p z - p₁ z) / (rm - rp)) + rm * ((-rp * p z + p₁ z) / (rm - rp)) =
        p₁ z := by field_simp [hrmp]; ring
    linear_combination -Complex.exp (rm * (z : ℂ)) * Complex.exp (-rm * (z : ℂ)) * hs -
      p₁ z * exp_mul_exp_neg_eq_one rm z
  obtain ⟨hs1, hs2⟩ := norm_diag_pair_le (rp := rp) (rm := rm) (Real.sqrt_nonneg _) hv1 hv2
  rw [hp_eq, hp1_eq, norm_mul, norm_mul, norm_complex_exp_mul_real]
  exact ⟨by nlinarith [Real.exp_pos (rm.re * z)], by nlinarith [Real.exp_pos (rm.re * z)]⟩

private theorem exists_nonzero_of_tendsto_exp_mul_one {r : ℂ} {p : ℝ → ℂ}
    (hlim : Tendsto (fun z : ℝ ↦ Complex.exp (-r * (z : ℂ)) * p z) atBot (𝓝 1)) :
    ∃ z₀ ≤ 0, p z₀ ≠ 0 :=
  let ⟨z₀, hz₀, hne⟩ := ((eventually_le_atBot (0 : ℝ)).and (hlim.eventually_ne one_ne_zero)).exists
  ⟨z₀, hz₀, right_ne_zero_of_mul hne⟩

/-- Proportional uniqueness in `Ω`: every `L²` eigenfunction of `twLinOp` at `λ ∈ Ω` is a constant
complex multiple of the decaying fundamental solution `(pPlus, pPlus')` on `(-∞, 0]`. -/
theorem eigenfunction_omegaRegion_eq_smul_decaying {a b k : ℝ} (hab : a < b)
    (hul : 0 < shockLeft a b) (hur : shockRight a b < 1) (hk : 0 < k)
    {lam : ℂ} (hlam : lam ∈ omegaRegion a b k)
    {f : Lp ℂ 2 (volume.restrict (Iio (0 : ℝ)))}
    (hf : f ∈ (twLinOp a b k hab hul hur hk).domain)
    {p p₁ p₂ : ℝ → ℂ} (hae : (f : ℝ → ℂ) =ᵐ[volume.restrict (Iio (0 : ℝ))] p)
    (hrep : IsH2ZeroRep p p₁ p₂)
    (heig : twLinOp a b k hab hul hur hk ⟨f, hf⟩ = lam • f)
    {pPlus pPlus' : ℝ → ℂ} (hpPlus : IsPiecewiseOdeSol a b k lam pPlus pPlus')
    (hlim : Tendsto (fun z : ℝ ↦ Complex.exp (-charRootPlus a b k lam * (z : ℂ)) * pPlus z)
      atBot (𝓝 1))
    (hbound : ∃ C > 0, ∀ z ≤ 0,
      ‖pPlus z‖ ≤ C * Real.exp ((charRootPlus a b k lam).re * z) ∧
      ‖pPlus' z‖ ≤ C * Real.exp ((charRootPlus a b k lam).re * z)) :
    ∃ c : ℂ, ∀ z ≤ 0, p z = c * pPlus z ∧ p₁ z = c * pPlus' z := by
  set rp := charRootPlus a b k lam; set rm := charRootMinus a b k lam
  obtain ⟨hD1, _, hrm_neg, _, _⟩ := omega_roots_props hab hul hur hk hlam
  have hvieta : rp.re + rm.re = k * quadD a b 0 / quadD a b 1 := by
    simpa only [Complex.add_re, Complex.ofReal_re] using
      congrArg Complex.re (charRootPlus_add_charRootMinus (k := k) hD1 lam)
  have hp_ode := isPiecewiseOdeSol_of_eigenfunction hab hul hur hk hf hae hrep heig
  obtain ⟨Cp, hCp, hbp⟩ := hbound; obtain ⟨_, c₂, _, hc₂, hS1⟩ := slWeightS1_asymp hab hul hur hk
  set W₀ : ℂ := weightedWronskian a b k pPlus pPlus' p p₁ 0
  have hW_zero : W₀ = 0 := by
    have hnorm_le : ∀ z ≤ 0,
        ‖W₀‖ ≤ (c₂ * Cp) * Real.exp (-rm.re * z) * (‖p₁ z‖ + ‖p z‖) := fun z hz ↦ by
      rw [show W₀ = weightedWronskian a b k pPlus pPlus' p p₁ z from
        weightedWronskian_const hab hul hur hk hpPlus hp_ode le_rfl hz, weightedWronskian_def,
        norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (slWeightS1_pos hab k z)]
      have hdet : ‖pPlus z * p₁ z - pPlus' z * p z‖ ≤
          Cp * Real.exp (rp.re * z) * (‖p₁ z‖ + ‖p z‖) := by
        obtain ⟨h1, h2⟩ := hbp z hz
        have htri : ‖pPlus z * p₁ z - pPlus' z * p z‖ ≤
            ‖pPlus z‖ * ‖p₁ z‖ + ‖pPlus' z‖ * ‖p z‖ := by
          simpa only [norm_mul] using norm_sub_le (pPlus z * p₁ z) (pPlus' z * p z)
        nlinarith [norm_nonneg (p₁ z), norm_nonneg (p z)]
      have hexp : Real.exp (-(k * quadD a b 0 / quadD a b 1) * z) * Real.exp (rp.re * z) =
          Real.exp (-rm.re * z) := by rw [← Real.exp_add, ← hvieta]; congr 1; ring
      have hmul := mul_le_mul (hS1 z hz).2 hdet (norm_nonneg _) (by positivity)
      rwa [show (c₂ * Real.exp (-(k * quadD a b 0 / quadD a b 1) * z)) *
          (Cp * Real.exp (rp.re * z) * (‖p₁ z‖ + ‖p z‖)) = (c₂ * Cp) *
          (Real.exp (-(k * quadD a b 0 / quadD a b 1) * z) * Real.exp (rp.re * z)) *
          (‖p₁ z‖ + ‖p z‖) by ring, hexp] at hmul
    have hlim_rhs : Tendsto (fun z : ℝ ↦ (c₂ * Cp) * Real.exp (-rm.re * z) * (‖p₁ z‖ + ‖p z‖))
        atBot (𝓝 0) := by
      simpa only [Function.comp_def, id_eq, norm_zero, mul_zero, add_zero] using
        ((Real.tendsto_exp_atBot.comp (Tendsto.const_mul_atBot (neg_pos.mpr hrm_neg)
          tendsto_id)).const_mul (c₂ * Cp)).mul
          (hrep.tendsto_deriv_atBot.norm.add hrep.tendsto_val_atBot.norm)
    exact norm_eq_zero.mp (tendsto_nhds_unique tendsto_const_nhds
      (squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg W₀)
        (by filter_upwards [eventually_le_atBot (0 : ℝ)] with z hz; exact hnorm_le z hz) hlim_rhs))
  have hdet0 : pPlus 0 * p₁ 0 - pPlus' 0 * p 0 = 0 :=
    (mul_eq_zero.mp hW_zero).resolve_left (Complex.ofReal_ne_zero.mpr (slWeightS1_pos hab k 0).ne')
  have hpPlus_nz : pPlus 0 ≠ 0 ∨ pPlus' 0 ≠ 0 := by
    by_contra hall; push Not at hall
    obtain ⟨z₀, hz₀, hz₀_ne⟩ := exists_nonzero_of_tendsto_exp_mul_one hlim
    exact hz₀_ne (isPiecewiseOdeSol_unique hab hul hur hk hpPlus (IsPiecewiseOdeSol.zero a b k lam)
      le_rfl hall.1 hall.2 z₀ hz₀).1
  obtain ⟨c, hc0, hc1⟩ : ∃ c : ℂ, p 0 = c * pPlus 0 ∧ p₁ 0 = c * pPlus' 0 := by
    rcases hpPlus_nz with h1 | h2
    · exact ⟨p 0 / pPlus 0, (div_mul_cancel₀ _ h1).symm,
        by rw [div_mul_eq_mul_div, eq_div_iff h1]; linear_combination hdet0⟩
    · exact ⟨p₁ 0 / pPlus' 0,
        by rw [div_mul_eq_mul_div, eq_div_iff h2]; linear_combination -hdet0,
        (div_mul_cancel₀ _ h2).symm⟩
  exact ⟨c, isPiecewiseOdeSol_unique hab hul hur hk hp_ode (hpPlus.smul c) le_rfl hc0 hc1⟩

/-- Every `L²` eigenfunction of `twLinOp` for `λ ∈ Ω` decays exponentially at rate `Re(r₊(λ))`
along with its first derivative on `(-∞, 0]`. -/
theorem eigenfunction_omegaRegion_exp_decay {a b k : ℝ} (hab : a < b)
    (hul : 0 < shockLeft a b) (hur : shockRight a b < 1) (hk : 0 < k)
    {lam : ℂ} (hlam : lam ∈ omegaRegion a b k)
    {f : Lp ℂ 2 (volume.restrict (Iio (0 : ℝ)))}
    (hf : f ∈ (twLinOp a b k hab hul hur hk).domain)
    {p p₁ p₂ : ℝ → ℂ} (hae : (f : ℝ → ℂ) =ᵐ[volume.restrict (Iio (0 : ℝ))] p)
    (hrep : IsH2ZeroRep p p₁ p₂)
    (heig : twLinOp a b k hab hul hur hk ⟨f, hf⟩ = lam • f) :
    ∃ C > 0, ∀ z ≤ 0,
      ‖p z‖ ≤ C * Real.exp ((charRootPlus a b k lam).re * z) ∧
      ‖p₁ z‖ ≤ C * Real.exp ((charRootPlus a b k lam).re * z) := by
  obtain ⟨pPlus, pPlus', Cp, hCp, hpPlus, hlim, hbound⟩ :=
    exists_decayingOdeSol_omegaRegion hab hul hur hk hlam
  obtain ⟨c, hc⟩ := eigenfunction_omegaRegion_eq_smul_decaying hab hul hur hk hlam hf hae hrep heig
    hpPlus hlim ⟨Cp, hCp, hbound⟩
  refine ⟨(‖c‖ + 1) * Cp, by positivity, fun z hz ↦ ?_⟩
  obtain ⟨hpz, hp1z⟩ := hc z hz; obtain ⟨h1, h2⟩ := hbound z hz
  rw [hpz, hp1z, norm_mul, norm_mul]
  exact ⟨by nlinarith [norm_nonneg c, Real.exp_pos ((charRootPlus a b k lam).re * z)],
    by nlinarith [norm_nonneg c, Real.exp_pos ((charRootPlus a b k lam).re * z)]⟩

/-- If `λ ∈ Ω` is not an eigenvalue of `twLinOp`, then any decaying fundamental solution `pPlus` at
`λ` is nonzero at the front `z = 0`. -/
theorem decayingOdeSol_zero_ne_zero_of_not_eigenvalue {a b k : ℝ} (hab : a < b)
    (hul : 0 < shockLeft a b) (hur : shockRight a b < 1) (hk : 0 < k)
    {lam : ℂ} (hlam : lam ∈ omegaRegion a b k)
    (hnp : lam ∉ (twLinOp a b k hab hul hur hk).pointSpectrum)
    {pPlus pPlus' : ℝ → ℂ} (hpPlus : IsPiecewiseOdeSol a b k lam pPlus pPlus')
    (hlim : Tendsto (fun z : ℝ ↦ Complex.exp (-charRootPlus a b k lam * (z : ℂ)) * pPlus z)
      atBot (𝓝 1))
    (hbound : ∃ C > 0, ∀ z ≤ 0,
      ‖pPlus z‖ ≤ C * Real.exp ((charRootPlus a b k lam).re * z) ∧
      ‖pPlus' z‖ ≤ C * Real.exp ((charRootPlus a b k lam).re * z)) :
    pPlus 0 ≠ 0 := fun hp0 ↦
  let ⟨_, hrp_pos, _, _, _⟩ := omega_roots_props hab hul hur hk hlam
  let ⟨z₀, hz₀, hz₀_ne⟩ := exists_nonzero_of_tendsto_exp_mul_one hlim
  let ⟨_, hC, hb⟩ := hbound
  hnp (mem_pointSpectrum_of_isPiecewiseOdeSol_exp_decay hab hul hur hk hpPlus hp0
    ⟨z₀, hz₀, Or.inl hz₀_ne⟩ hrp_pos hC hb)

end Papers.arxiv_2309_00204
