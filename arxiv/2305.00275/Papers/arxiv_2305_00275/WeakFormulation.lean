module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pei Zhang, Yanli Wang, Zhennan Zhou,
   "A spectral method for a Fokker-Planck equation in neuroscience with applications in neural
   networks with learning rules", arXiv:2305.00275 (v1, 2023-04-29),
   https://arxiv.org/abs/2305.00275v1. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by
   the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Module.Submodule.Basic
public import Papers.arxiv_2305_00275.SobolevLift

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.TangentCone.Real
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Normed.Lp.ProdLp
import TauCeti.Analysis.Sobolev.W1p.Interval.AbsolutelyContinuous
import TauCeti.Analysis.Sobolev.W1p.Interval.Trace
import TauCeti.Analysis.Sobolev.WeakDeriv.Basic
import TauCeti.Analysis.Sobolev.WeakDeriv.Interval
import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Gluing
import TauCeti.MeasureTheory.Function.LocallyIntegrable
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# Weak Formulation and Forward Equivalence with Classical Solutions

Formalization of Section 2 of Pei Zhang, Yanli Wang, and Zhennan Zhou, *A spectral method for a
Fokker-Planck equation in neuroscience with applications in neural networks with learning rules*
(`arXiv:2305.00275v1`), under standard Lean axioms:

- Test subspaces `V₁, V₂, V₃ ≤ H¹(V_min, V_F)` and piecewise integration by parts (Eq. (2.9)).
- Mass-balance identity and equivalence between mass conservation and `∂_v p(V_min, t) = 0`.
- Forward direction of Theorem 1: classical solutions satisfying the left Neumann condition lift to
  weak solutions on `(0, T]` and on `[0, T]`.

## Main declarations

- `Papers.arxiv_2305_00275.testSubspaceV1`, `Papers.arxiv_2305_00275.testSubspaceV2`,
  `Papers.arxiv_2305_00275.testSubspaceV3`, `Papers.arxiv_2305_00275.pdeResidualLeft`,
  `Papers.arxiv_2305_00275.pdeResidualRight`,
  `Papers.arxiv_2305_00275.variationalForm_eq_piecewise_ibp`.
- `Papers.arxiv_2305_00275.integral_timeDeriv_eq_neg_diffusion_mul_leftDeriv`,
  `Papers.arxiv_2305_00275.integral_timeDeriv_eq_zero_iff_satisfiesLeftNeumann`,
  `Papers.arxiv_2305_00275.mass_conservation_iff_satisfiesLeftNeumann`.
- `Papers.arxiv_2305_00275.weakSolutionOnIoc_of_classicalSolution`,
  `Papers.arxiv_2305_00275.weakSolution_of_classicalSolution`.

## Source correspondence

- `weak_formulation.tex`:
  - Eqs. (2.2)–(2.3) (`\label{eq:mass_conservation}`, lines 19–27):
    `integral_timeDeriv_eq_neg_diffusion_mul_leftDeriv`,
    `integral_timeDeriv_eq_zero_iff_satisfiesLeftNeumann`,
    `mass_conservation_iff_satisfiesLeftNeumann`.
  - Eq. (2.9) (`\label{eq:int_by_part3}`, lines 95–99) and test subspaces `\mathbb{V}_1,
    \mathbb{V}_2, \mathbb{V}_3` (lines 101, 116, 124): `testSubspaceV1`, `testSubspaceV2`,
    `testSubspaceV3`, `variationalForm_eq_piecewise_ibp`.
  - Theorem 1 forward direction (lines 76–80): `weakSolutionOnIoc_of_classicalSolution`,
    `weakSolution_of_classicalSolution`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2305_00275

open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff RealInnerProductSpace

/-! ### Test Subspaces `V₁, V₂, V₃` and Piecewise Integration by Parts -/

/-- Test function subspace `V₁(V_min, V_F) = {φ ∈ H¹(V_min, V_F) : φ(V_R) = φ(V_min) = 0}` used
to isolate the interior Fokker-Planck residual on `(V_min, V_R) ∪ (V_R, V_F)`. -/
def testSubspaceV1 {V_min V_F : ℝ} (hV : V_min < V_F) (V_R : ℝ) :
    Submodule ℝ (H1Space V_min V_F) where
  carrier := {φ | h1Eval hV φ V_R = 0 ∧ h1Eval hV φ V_min = 0}
  add_mem' ha hb := ⟨by simp [ha.1, hb.1], by simp [ha.2, hb.2]⟩
  zero_mem' := ⟨by simp, by simp⟩
  smul_mem' _ _ h := ⟨by simp [h.1], by simp [h.2]⟩

@[simp]
lemma mem_testSubspaceV1_iff {V_min V_F : ℝ} (hV : V_min < V_F) (V_R : ℝ)
    (φ : H1Space V_min V_F) :
    φ ∈ testSubspaceV1 hV V_R ↔ h1Eval hV φ V_R = 0 ∧ h1Eval hV φ V_min = 0 := by
  rfl

/-- Test function subspace `V₂(V_min, V_F) = {φ ∈ H¹(V_min, V_F) : φ(V_R) = 0}` used to recover
the homogeneous left Neumann boundary condition `∂_v p(V_min, t) = 0`. -/
def testSubspaceV2 {V_min V_F : ℝ} (hV : V_min < V_F) (V_R : ℝ) :
    Submodule ℝ (H1Space V_min V_F) where
  carrier := {φ | h1Eval hV φ V_R = 0}
  add_mem' {a b} ha hb := by
    change h1Eval hV a V_R = 0 at ha; change h1Eval hV b V_R = 0 at hb
    change h1Eval hV (a + b) V_R = 0; simp [ha, hb]
  zero_mem' := by change h1Eval hV 0 V_R = 0; simp
  smul_mem' c {a} h := by
    change h1Eval hV a V_R = 0 at h; change h1Eval hV (c • a) V_R = 0; simp [h]

@[simp]
lemma mem_testSubspaceV2_iff {V_min V_F : ℝ} (hV : V_min < V_F) (V_R : ℝ)
    (φ : H1Space V_min V_F) :
    φ ∈ testSubspaceV2 hV V_R ↔ h1Eval hV φ V_R = 0 := by
  rfl

/-- Test function subspace `V₃(V_min, V_F) = {φ ∈ H¹(V_min, V_F) : φ(V_min) = 0}` used to recover
the reset flux-jump condition at `V_R`. -/
def testSubspaceV3 {V_min V_F : ℝ} (hV : V_min < V_F) :
    Submodule ℝ (H1Space V_min V_F) where
  carrier := {φ | h1Eval hV φ V_min = 0}
  add_mem' {a b} ha hb := by
    change h1Eval hV a V_min = 0 at ha; change h1Eval hV b V_min = 0 at hb
    change h1Eval hV (a + b) V_min = 0; simp [ha, hb]
  zero_mem' := by change h1Eval hV 0 V_min = 0; simp
  smul_mem' c {a} h := by
    change h1Eval hV a V_min = 0 at h; change h1Eval hV (c • a) V_min = 0; simp [h]

@[simp]
lemma mem_testSubspaceV3_iff {V_min V_F : ℝ} (hV : V_min < V_F) (φ : H1Space V_min V_F) :
    φ ∈ testSubspaceV3 hV ↔ h1Eval hV φ V_min = 0 := by
  rfl

/-- Pointwise Fokker-Planck PDE residual on the left voltage subinterval `[V_min, V_R)` at time
`t`. -/
def pdeResidualLeft (V_min V_R V_F T a₀ a₁ b : ℝ) (p : ℝ → ℝ → ℝ) (t v : ℝ) : ℝ :=
  derivWithin (fun s ↦ p v s) (Ioc 0 T) t +
    derivWithin (fun w ↦ driftCoeff b (firingRate V_F a₀ a₁ p t) w * p w t) (Ico V_min V_R) v -
    diffusionCoeff a₀ a₁ (firingRate V_F a₀ a₁ p t) *
      derivWithin (derivWithin (fun w ↦ p w t) (Ico V_min V_R)) (Ico V_min V_R) v

lemma pdeResidualLeft_def (V_min V_R V_F T a₀ a₁ b : ℝ) (p : ℝ → ℝ → ℝ) (t v : ℝ) :
    pdeResidualLeft V_min V_R V_F T a₀ a₁ b p t v =
      derivWithin (fun s ↦ p v s) (Ioc 0 T) t +
        derivWithin (fun w ↦ driftCoeff b (firingRate V_F a₀ a₁ p t) w * p w t)
          (Ico V_min V_R) v -
        diffusionCoeff a₀ a₁ (firingRate V_F a₀ a₁ p t) *
          derivWithin (derivWithin (fun w ↦ p w t) (Ico V_min V_R)) (Ico V_min V_R) v := by
  rfl

/-- Pointwise Fokker-Planck PDE residual on the right voltage subinterval `(V_R, V_F]` at time
`t`. -/
def pdeResidualRight (V_R V_F T a₀ a₁ b : ℝ) (p : ℝ → ℝ → ℝ) (t v : ℝ) : ℝ :=
  derivWithin (fun s ↦ p v s) (Ioc 0 T) t +
    derivWithin (fun w ↦ driftCoeff b (firingRate V_F a₀ a₁ p t) w * p w t) (Ioc V_R V_F) v -
    diffusionCoeff a₀ a₁ (firingRate V_F a₀ a₁ p t) *
      derivWithin (derivWithin (fun w ↦ p w t) (Ioc V_R V_F)) (Ioc V_R V_F) v

lemma pdeResidualRight_def (V_R V_F T a₀ a₁ b : ℝ) (p : ℝ → ℝ → ℝ) (t v : ℝ) :
    pdeResidualRight V_R V_F T a₀ a₁ b p t v =
      derivWithin (fun s ↦ p v s) (Ioc 0 T) t +
        derivWithin (fun w ↦ driftCoeff b (firingRate V_F a₀ a₁ p t) w * p w t)
          (Ioc V_R V_F) v -
        diffusionCoeff a₀ a₁ (firingRate V_F a₀ a₁ p t) *
          derivWithin (derivWithin (fun w ↦ p w t) (Ioc V_R V_F)) (Ioc V_R V_F) v := by
  rfl

private lemma derivWithin_Icc_left_endpoint {a b : ℝ} (hab : a < b) (f : ℝ → ℝ) :
    derivWithin f (Icc a b) a = derivWithin f (Ico a b) a := by
  apply derivWithin_congr_set
  rw [Filter.eventuallyEqSet_iff]
  filter_upwards [Iio_mem_nhds hab] with x hx
  exact ⟨fun h ↦ ⟨h.1, mem_Iio.mp hx⟩, fun h ↦ ⟨h.1, h.2.le⟩⟩

private lemma derivWithin_Icc_right_endpoint_Iic {a b : ℝ} (hab : a < b) (f : ℝ → ℝ) :
    derivWithin f (Icc a b) b = derivWithin f (Iic b) b := by
  apply derivWithin_congr_set
  rw [Filter.eventuallyEqSet_iff]
  filter_upwards [Ioi_mem_nhds hab] with x hx
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨(mem_Ioi.mp hx).le, h⟩⟩

private lemma derivWithin_Icc_right_endpoint_Iio {a b : ℝ} (hab : a < b) (f : ℝ → ℝ) :
    derivWithin f (Icc a b) b = derivWithin f (Iio b) b := by
  apply derivWithin_congr_set' b
  rw [Filter.eventuallyEqSet_iff, eventually_nhdsWithin_iff]
  filter_upwards [Ioi_mem_nhds hab] with x hx hne
  exact ⟨fun h ↦ lt_of_le_of_ne h.2 (mem_compl_singleton_iff.mp hne),
    fun h ↦ ⟨(mem_Ioi.mp hx).le, h.le⟩⟩

private lemma derivWithin_Icc_left_endpoint_Ioi {a b : ℝ} (hab : a < b) (f : ℝ → ℝ) :
    derivWithin f (Icc a b) a = derivWithin f (Ioi a) a := by
  apply derivWithin_congr_set' a
  rw [Filter.eventuallyEqSet_iff, eventually_nhdsWithin_iff]
  filter_upwards [Iio_mem_nhds hab] with x hx hne
  exact ⟨fun h ↦ lt_of_le_of_ne h.1 (Ne.symm (mem_compl_singleton_iff.mp hne)),
    fun h ↦ ⟨h.le, (mem_Iio.mp hx).le⟩⟩

private lemma intervalIntegral_congr_ae_Ioo {a b : ℝ} (hab : a ≤ b) {f g : ℝ → ℝ}
    (h : f =ᵐ[volume.restrict (Ioo a b)] g) :
    (∫ v in a..b, f v) = ∫ v in a..b, g v := by
  refine intervalIntegral.integral_congr_ae ?_
  rw [uIoc_of_le hab]
  filter_upwards [(ae_restrict_iff' measurableSet_Ioo).mp h, volume.ae_ne b] with v hv hne hvIoc
  exact hv ⟨hvIoc.1, lt_of_le_of_ne hvIoc.2 hne⟩

private lemma subinterval_contDiffOn_ibp {V_min V_F a b : ℝ}
    (hV : V_min < V_F) (hab : a < b) (hma : V_min ≤ a) (hbF : b ≤ V_F)
    {f : ℝ → ℝ} (hf : ContDiffOn ℝ 1 f (Icc a b)) (φ : H1Space V_min V_F)
    {f' : ℝ → ℝ} (hf' : ∀ v ∈ Ioo a b, deriv f v = f' v) :
    IntervalIntegrable (fun v ↦ f v * TauCeti.W1p.gradient φ v) volume a b ∧
      IntervalIntegrable (fun v ↦ f' v * h1Eval hV φ v) volume a b ∧
      (∫ v in a..b, f v * TauCeti.W1p.gradient φ v) =
        f b * h1Eval hV φ b - f a * h1Eval hV φ a - ∫ v in a..b, f' v * h1Eval hV φ v := by
  have heval_eq : h1Eval hV φ =
      fun t ↦ TauCeti.W1p.intervalRepresentativeL hV φ (projIcc V_min V_F hV.le t) :=
    funext (h1Eval_def hV φ)
  have hac_f : AbsolutelyContinuousOnInterval f a b :=
    (uIcc_of_le hab.le ▸ hf).absolutelyContinuousOnInterval
  have hac_all : AbsolutelyContinuousOnInterval (h1Eval hV φ) V_min V_F :=
    heval_eq ▸ TauCeti.W1p.absolutelyContinuousOnInterval_intervalRepresentativeL hV φ
  have hmem_b : b ∈ uIcc V_min V_F := uIcc_of_le hV.le ▸ ⟨hma.trans hab.le, hbF⟩
  have hmem_a : a ∈ uIcc V_min b := uIcc_of_le (hma.trans hab.le) ▸ ⟨hma, hab.le⟩
  have hac_φ : AbsolutelyContinuousOnInterval (h1Eval hV φ) a b :=
    ((TauCeti.absolutelyContinuousOnInterval_iff_and hmem_a).1
      ((TauCeti.absolutelyContinuousOnInterval_iff_and hmem_b).1 hac_all).1).2
  have hderiv_f : ∀ᵐ v, v ∈ uIoc a b → HasDerivAt f (f' v) v := by
    filter_upwards [volume.ae_ne b] with v hne hv
    rw [uIoc_of_le hab.le] at hv
    have hvIoo : v ∈ Ioo a b := ⟨hv.1, lt_of_le_of_ne hv.2 hne⟩
    exact hf' v hvIoo ▸ ((hf.differentiableOn one_ne_zero v
      (Ioo_subset_Icc_self hvIoo)).differentiableAt (Icc_mem_nhds hvIoo.1 hvIoo.2)).hasDerivAt
  have hderiv_φ : ∀ᵐ v, v ∈ uIoc a b → HasDerivAt (h1Eval hV φ) (TauCeti.W1p.gradient φ v) v := by
    filter_upwards [TauCeti.W1p.ae_hasDerivAt_intervalRepresentativeL hV φ] with v hv hvab
    rw [uIoc_of_le hab.le] at hvab
    rw [heval_eq]
    exact hv (uIoc_of_le hV.le ▸ ⟨hma.trans_lt hvab.1, hvab.2.trans hbF⟩)
  exact ⟨(hac_φ.intervalIntegrable_of_ae_hasDerivAt hderiv_φ).continuousOn_mul hac_f.continuousOn,
    (hac_f.intervalIntegrable_of_ae_hasDerivAt hderiv_f).mul_continuousOn hac_φ.continuousOn,
    hac_f.integral_mul_deriv_eq_deriv_mul_of_ae_hasDerivAt hac_φ hderiv_f hderiv_φ⟩

private lemma subinterval_variational_ibp {V_min V_F a c : ℝ}
    (hV : V_min < V_F) (hac : a < c) (hma : V_min ≤ a) (hcF : c ≤ V_F)
    {S : Set ℝ} (hS_nhds : ∀ v ∈ Ioo a c, S ∈ 𝓝 v)
    {N_t a_t b_conn : ℝ} {f pt : ℝ → ℝ}
    (hf : ContDiffOn ℝ 1 f (Icc a c))
    (hdp : ContDiffOn ℝ 1 (derivWithin f (Icc a c)) (Icc a c))
    (hpt : ContinuousOn pt (Icc a c))
    {val_ut val_u grad_u : ℝ → ℝ} (φ : H1Space V_min V_F)
    (hval_u : ∀ v ∈ Icc a c, val_u v = f v)
    (hval_ut : val_ut =ᵐ[volume.restrict (Ioo a c)] pt)
    (hgrad_u : grad_u =ᵐ[volume.restrict (Ioo a c)] derivWithin f (Icc a c)) :
    let intgd := fun v ↦ val_ut v * h1Eval hV φ v -
      driftCoeff b_conn N_t v * val_u v * TauCeti.W1p.gradient φ v +
      a_t * grad_u v * TauCeti.W1p.gradient φ v
    let res := fun v ↦ pt v + derivWithin (fun w ↦ driftCoeff b_conn N_t w * f w) S v -
      a_t * derivWithin (derivWithin f S) S v
    IntervalIntegrable intgd volume a c ∧
      (∫ v in a..c, intgd v) = (∫ v in a..c, res v * h1Eval hV φ v) -
        (driftCoeff b_conn N_t c * f c * h1Eval hV φ c -
          driftCoeff b_conn N_t a * f a * h1Eval hV φ a) +
        a_t * (derivWithin f (Icc a c) c * h1Eval hV φ c -
          derivWithin f (Icc a c) a * h1Eval hV φ a) := by
  intro intgd res
  have hdr_c1 : ContDiffOn ℝ 1 (fun v ↦ driftCoeff b_conn N_t v * f v) (Icc a c) := by
    have hd : ContDiff ℝ 1 (driftCoeff b_conn N_t) :=
      (funext (driftCoeff_def b_conn N_t)) ▸ (contDiff_id.neg.add contDiff_const)
    exact hd.contDiffOn.mul hf
  obtain ⟨hdr_i1, hdr_i2, hdr_ibp⟩ := subinterval_contDiffOn_ibp hV hac hma hcF hdr_c1 φ
    (f' := fun v ↦ derivWithin (fun w ↦ driftCoeff b_conn N_t w * f w) S v)
    fun v hv ↦ (derivWithin_of_mem_nhds (hS_nhds v hv)).symm
  obtain ⟨hdp_i1, hdp_i2, hdp_ibp⟩ := subinterval_contDiffOn_ibp hV hac hma hcF hdp φ
    (f' := fun v ↦ derivWithin (derivWithin f S) S v) fun v hv ↦ by
      rw [derivWithin_of_mem_nhds (hS_nhds v hv)]
      refine Filter.EventuallyEq.deriv_eq ?_
      filter_upwards [Ioo_mem_nhds hv.1 hv.2] with w hw
      rw [derivWithin_of_mem_nhds (Icc_mem_nhds hw.1 hw.2), derivWithin_of_mem_nhds (hS_nhds w hw)]
  have hpt_int : IntervalIntegrable (fun v ↦ pt v * h1Eval hV φ v) volume a c :=
    (hpt.mul (continuous_h1Eval hV φ).continuousOn).intervalIntegrable_of_Icc hac.le
  have hae_intgd : intgd =ᵐ[volume.restrict (Ioo a c)] fun v ↦ pt v * h1Eval hV φ v -
      driftCoeff b_conn N_t v * f v * TauCeti.W1p.gradient φ v +
      a_t * (derivWithin f (Icc a c) v * TauCeti.W1p.gradient φ v) := by
    filter_upwards [hval_ut, hgrad_u, ae_restrict_mem measurableSet_Ioo] with v hvut hvgr hv
    dsimp [intgd]
    rw [hvut, hvgr, hval_u v (Ioo_subset_Icc_self hv)]
    ring
  have hint_ok : IntervalIntegrable intgd volume a c := by
    refine ((hpt_int.sub hdr_i1).add (hdp_i1.const_mul a_t)).congr_ae ?_
    rw [uIoc_of_le hac.le, ← restrict_Ioo_eq_restrict_Ioc]
    exact hae_intgd.symm
  refine ⟨hint_ok, ?_⟩
  rw [intervalIntegral_congr_ae_Ioo hac.le hae_intgd,
    intervalIntegral.integral_add (hpt_int.sub hdr_i1) (hdp_i1.const_mul a_t),
    intervalIntegral.integral_sub hpt_int hdr_i1, intervalIntegral.integral_const_mul,
    hdr_ibp, hdp_ibp]
  have hres_exp : (fun v ↦ res v * h1Eval hV φ v) =
      fun v ↦ (pt v * h1Eval hV φ v +
        derivWithin (fun w ↦ driftCoeff b_conn N_t w * f w) S v * h1Eval hV φ v) -
        a_t * (derivWithin (derivWithin f S) S v * h1Eval hV φ v) :=
    funext fun v ↦ by dsimp [res]; ring
  rw [hres_exp, intervalIntegral.integral_sub (hpt_int.add hdr_i2) (hdp_i2.const_mul a_t),
    intervalIntegral.integral_add hpt_int hdr_i2, intervalIntegral.integral_const_mul]
  ring

/-- Fundamental piecewise integration-by-parts identity Eq. (2.9) (`\label{eq:int_by_part3}`,
`weak_formulation.tex:95–99`) relating `variationalForm` at time `t ∈ (0, T]` to the left and
right classical Fokker-Planck PDE residuals and the boundary traces at `V_R` and `V_min`. -/
theorem variationalForm_eq_piecewise_ibp {V_min V_R V_F T a₀ a₁ b : ℝ}
    (hVR : V_min < V_R) (hRF : V_R < V_F) {timeDom : Set ℝ}
    {p : ℝ → ℝ → ℝ} (hreg : PiecewiseSpaceTimeReg V_min V_R V_F T p)
    {u : ℝ → H1ZeroSpace V_min V_F} {t : ℝ} (ht : t ∈ Ioc 0 T)
    (hu_eval : ∀ v ∈ Icc V_min V_F,
      h1Eval (hVR.trans hRF) (u t : H1Space V_min V_F) v = p v t)
    (hut_ae : TauCeti.W1p.value ((derivWithin u timeDom t : H1ZeroSpace V_min V_F) :
        H1Space V_min V_F) =ᵐ[volume.restrict (Ioo V_min V_F)]
      fun v ↦ derivWithin (fun s ↦ p v s) (Ioc 0 T) t)
    (φ : H1Space V_min V_F) :
    variationalForm (hVR.trans hRF) V_R a₀ a₁ b timeDom u t φ =
      (∫ v in V_min..V_R,
        pdeResidualLeft V_min V_R V_F T a₀ a₁ b p t v * h1Eval (hVR.trans hRF) φ v) +
      (∫ v in V_R..V_F,
        pdeResidualRight V_R V_F T a₀ a₁ b p t v * h1Eval (hVR.trans hRF) φ v) +
      diffusionCoeff a₀ a₁ (firingRate V_F a₀ a₁ p t) * h1Eval (hVR.trans hRF) φ V_R *
        (derivWithin (fun v ↦ p v t) (Iio V_R) V_R -
          derivWithin (fun v ↦ p v t) (Ioi V_R) V_R +
          derivWithin (fun v ↦ p v t) (Iic V_F) V_F) -
      diffusionCoeff a₀ a₁ (firingRate V_F a₀ a₁ p t) *
        derivWithin (fun v ↦ p v t) (Ico V_min V_R) V_min * h1Eval (hVR.trans hRF) φ V_min := by
  have hV : V_min < V_F := hVR.trans hRF
  have hp_min : p V_min t = 0 :=
    (hu_eval V_min (left_mem_Icc.2 hV.le)).symm.trans (h1Eval_coe_left_eq_zero hV (u t))
  have hp_F : p V_F t = 0 :=
    (hu_eval V_F (right_mem_Icc.2 hV.le)).symm.trans (h1Eval_coe_right_eq_zero hV (u t))
  have hslope_eq : derivWithin (h1Eval hV (u t : H1Space V_min V_F)) (Iic V_F) V_F =
      boundarySlopeVF V_F p t := by
    rw [boundarySlopeVF_def]
    refine Filter.EventuallyEq.derivWithin_eq ?_ (hu_eval V_F (right_mem_Icc.2 hV.le))
    rw [EventuallyEq, eventually_nhdsWithin_iff]
    filter_upwards [Ioi_mem_nhds hV] with v hv hvF
    exact hu_eval v ⟨(mem_Ioi.mp hv).le, hvF⟩
  have hsL : ContDiffOn ℝ 1 (fun v ↦ p v t) (Icc V_min V_R) :=
    hreg.contDiffOn_left.comp (contDiff_id.prodMk (contDiff_const (c := t))).contDiffOn
      fun v hv ↦ ⟨hv, ht⟩
  have hsR : ContDiffOn ℝ 1 (fun v ↦ p v t) (Icc V_R V_F) :=
    hreg.contDiffOn_right.comp (contDiff_id.prodMk (contDiff_const (c := t))).contDiffOn
      fun v hv ↦ ⟨hv, ht⟩
  have hdpL : ContDiffOn ℝ 1 (derivWithin (fun v ↦ p v t) (Icc V_min V_R)) (Icc V_min V_R) :=
    hreg.contDiffOn_deriv_left.comp (contDiff_id.prodMk (contDiff_const (c := t))).contDiffOn
      fun v hv ↦ ⟨hv, ht⟩
  have hdpR : ContDiffOn ℝ 1 (derivWithin (fun v ↦ p v t) (Icc V_R V_F)) (Icc V_R V_F) :=
    hreg.contDiffOn_deriv_right.comp (contDiff_id.prodMk (contDiff_const (c := t))).contDiffOn
      fun v hv ↦ ⟨hv, ht⟩
  obtain ⟨_, hgrad_both⟩ := existsUnique_h1_of_piecewise_contDiffOn hVR hRF hsL hsR
  obtain ⟨hgradL, hgradR⟩ := hgrad_both (u t : H1Space V_min V_F) hu_eval
  obtain ⟨_, hptL_cont⟩ :=
    contDiffOn_slice_timeDeriv (uniqueDiffOn_Icc hVR) (uniqueDiffOn_Ioc 0 T) hreg.contDiffOn_left
  obtain ⟨_, hptR_cont⟩ :=
    contDiffOn_slice_timeDeriv (uniqueDiffOn_Icc hRF) (uniqueDiffOn_Ioc 0 T) hreg.contDiffOn_right
  obtain ⟨hintL, hcalcL⟩ := subinterval_variational_ibp hV hVR le_rfl hRF.le
    (S := Ico V_min V_R) (fun v hv ↦ Ico_mem_nhds hv.1 hv.2)
    (N_t := firingRate V_F a₀ a₁ p t)
    (a_t := diffusionCoeff a₀ a₁ (firingRate V_F a₀ a₁ p t)) (b_conn := b)
    (pt := fun v ↦ derivWithin (fun s ↦ p v s) (Ioc 0 T) t) hsL hdpL
    (hptL_cont.comp (continuous_id.prodMk continuous_const).continuousOn fun v hv ↦ ⟨hv, ht⟩) φ
    (fun v hv ↦ hu_eval v ⟨hv.1, hv.2.trans hRF.le⟩)
    (ae_restrict_of_ae_restrict_of_subset (Ioo_subset_Ioo_right hRF.le) hut_ae) hgradL
  obtain ⟨hintR, hcalcR⟩ := subinterval_variational_ibp hV hRF hVR.le le_rfl
    (S := Ioc V_R V_F) (fun v hv ↦ Ioc_mem_nhds hv.1 hv.2)
    (N_t := firingRate V_F a₀ a₁ p t)
    (a_t := diffusionCoeff a₀ a₁ (firingRate V_F a₀ a₁ p t)) (b_conn := b)
    (pt := fun v ↦ derivWithin (fun s ↦ p v s) (Ioc 0 T) t) hsR hdpR
    (hptR_cont.comp (continuous_id.prodMk continuous_const).continuousOn fun v hv ↦ ⟨hv, ht⟩) φ
    (fun v hv ↦ hu_eval v ⟨hVR.le.trans hv.1, hv.2⟩)
    (ae_restrict_of_ae_restrict_of_subset (Ioo_subset_Ioo_left hVR.le) hut_ae) hgradR
  dsimp only at hcalcL hcalcR
  rw [variationalForm_def]
  simp only [hslope_eq, ← firingRate_def]
  rw [← intervalIntegral.integral_add_adjacent_intervals hintL hintR, hcalcL, hcalcR,
    derivWithin_Icc_right_endpoint_Iio hVR, derivWithin_Icc_left_endpoint hVR,
    derivWithin_Icc_right_endpoint_Iic hRF, derivWithin_Icc_left_endpoint_Ioi hRF,
    hp_min, hp_F, boundarySlopeVF_def]
  have hresL_eq : (∫ v in V_min..V_R,
        (derivWithin (fun s ↦ p v s) (Ioc 0 T) t +
          derivWithin (fun w ↦ driftCoeff b (firingRate V_F a₀ a₁ p t) w * p w t)
            (Ico V_min V_R) v -
          diffusionCoeff a₀ a₁ (firingRate V_F a₀ a₁ p t) *
            derivWithin (derivWithin (fun w ↦ p w t) (Ico V_min V_R)) (Ico V_min V_R) v) *
          h1Eval hV φ v) =
      ∫ v in V_min..V_R, pdeResidualLeft V_min V_R V_F T a₀ a₁ b p t v * h1Eval hV φ v :=
    intervalIntegral.integral_congr fun v _ ↦ by rw [pdeResidualLeft_def]
  have hresR_eq : (∫ v in V_R..V_F,
        (derivWithin (fun s ↦ p v s) (Ioc 0 T) t +
          derivWithin (fun w ↦ driftCoeff b (firingRate V_F a₀ a₁ p t) w * p w t)
            (Ioc V_R V_F) v -
          diffusionCoeff a₀ a₁ (firingRate V_F a₀ a₁ p t) *
            derivWithin (derivWithin (fun w ↦ p w t) (Ioc V_R V_F)) (Ioc V_R V_F) v) *
          h1Eval hV φ v) =
      ∫ v in V_R..V_F, pdeResidualRight V_R V_F T a₀ a₁ b p t v * h1Eval hV φ v :=
    intervalIntegral.integral_congr fun v _ ↦ by rw [pdeResidualRight_def]
  rw [hresL_eq, hresR_eq]
  ring

/-! ### Mass Balance and Left Neumann Boundary Condition -/

/-- Mass-balance identity for classical solutions of Eq. (2.1): integrating `∂_t p(v, t)` across
`[V_min, V_F]` cancels the interior flux jump at `V_R` against the firing-rate flux at `V_F`,
leaving `-a(N(t)) * ∂_v p(V_min, t)`. -/
theorem integral_timeDeriv_eq_neg_diffusion_mul_leftDeriv
    {V_min V_R V_F T a₀ a₁ b : ℝ} (hVR : V_min < V_R) (hRF : V_R < V_F) (ha₀ : 0 < a₀)
    {p₀ : ℝ → ℝ} {p : ℝ → ℝ → ℝ}
    (hp : IsClassicalSolution V_min V_R V_F T a₀ a₁ b p₀ p) {t : ℝ} (ht : t ∈ Ioc 0 T) :
    (∫ v in V_min..V_F, derivWithin (fun s ↦ p v s) (Ioc 0 T) t) =
      -diffusionCoeff a₀ a₁ (firingRate V_F a₀ a₁ p t) *
        derivWithin (fun v ↦ p v t) (Ico V_min V_R) V_min := by
  have hV : V_min < V_F := hVR.trans hRF
  have : IsFiniteMeasure (volume.restrict (Ioo V_min V_F)) := ⟨by simp [Real.volume_Ioo]⟩
  obtain ⟨_, hu_eval, hut_ae⟩ := contDiffOn_h1ZeroLift_Ioc hVR hRF hp
  let u : ℝ → H1ZeroSpace V_min V_F := fun s ↦ h1ZeroLiftOfProfile hV (fun v ↦ p v s)
  let φ1 : H1Space V_min V_F := TauCeti.W1p.const 1
  have hφ1_eval : ∀ v : ℝ, h1Eval hV φ1 v = 1 := by
    intro v
    rw [h1Eval_def]
    change (TauCeti.W1p.intervalRepresentativeL hV (TauCeti.W1p.const 1)) _ = 1
    rw [TauCeti.W1p.intervalRepresentativeL_const]
    rfl
  have hibp := variationalForm_eq_piecewise_ibp (a₀ := a₀) (a₁ := a₁) (b := b)
    hVR hRF hp.reg ht (hu_eval t ht) (hut_ae t ht) φ1
  have hvar1 : variationalForm hV V_R a₀ a₁ b (Ioc 0 T) u t φ1 =
      ∫ v in V_min..V_F, derivWithin (fun s ↦ p v s) (Ioc 0 T) t := by
    rw [variationalForm_def]
    simp only [hφ1_eval, sub_self, mul_zero, add_zero]
    refine intervalIntegral_congr_ae_Ioo hV.le ?_
    have hgr0 : (TauCeti.W1p.gradient φ1 : ℝ → ℝ) =ᵐ[volume.restrict (Ioo V_min V_F)] 0 := by
      change (TauCeti.W1p.gradient (TauCeti.W1p.const 1 : H1Space V_min V_F) : ℝ → ℝ) =ᵐ[_] 0
      rw [TauCeti.W1p.gradient_const]
      exact Lp.coeFn_zero _ _ _
    filter_upwards [hut_ae t ht, hgr0] with v hvut hvgr
    change TauCeti.W1p.value ((derivWithin u (Ioc 0 T) t : H1ZeroSpace V_min V_F) :
      H1Space V_min V_F) v = _ at hvut
    simp [hvut, hvgr]
  have hresL0 : (∫ v in V_min..V_R,
      pdeResidualLeft V_min V_R V_F T a₀ a₁ b p t v * h1Eval hV φ1 v) = 0 := by
    refine (intervalIntegral_congr_ae_Ioo hVR.le (g := 0) ?_).trans intervalIntegral.integral_zero
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with v hv
    rw [pdeResidualLeft_def, hp.pde_left t ht v (Ioo_subset_Ico_self hv), zero_mul, Pi.zero_apply]
  have hresR0 : (∫ v in V_R..V_F,
      pdeResidualRight V_R V_F T a₀ a₁ b p t v * h1Eval hV φ1 v) = 0 := by
    refine (intervalIntegral_congr_ae_Ioo hRF.le (g := 0) ?_).trans intervalIntegral.integral_zero
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with v hv
    rw [pdeResidualRight_def, hp.pde_right t ht v (Ioo_subset_Ioc_self hv), zero_mul, Pi.zero_apply]
  have hden : 0 < 1 + a₁ * boundarySlopeVF V_F p t := hp.pos_firing_denom t ⟨ht.1.le, ht.2⟩
  have ha_pos : 0 < diffusionCoeff a₀ a₁ (firingRate V_F a₀ a₁ p t) :=
    (firingRate_def V_F a₀ a₁ p t) ▸ diffusionCoeff_firingRateFromSlope_pos ha₀ hden
  have hN_rel : firingRate V_F a₀ a₁ p t =
      -diffusionCoeff a₀ a₁ (firingRate V_F a₀ a₁ p t) * boundarySlopeVF V_F p t :=
    (firingRate_eq_iff hden.ne').2 (firingRate_def V_F a₀ a₁ p t)
  have hdiv : firingRate V_F a₀ a₁ p t / diffusionCoeff a₀ a₁ (firingRate V_F a₀ a₁ p t) =
      -boundarySlopeVF V_F p t :=
    (div_eq_iff ha_pos.ne').2 (by linarith [hN_rel])
  have hjump_zero : derivWithin (fun v ↦ p v t) (Iio V_R) V_R -
      derivWithin (fun v ↦ p v t) (Ioi V_R) V_R +
      derivWithin (fun v ↦ p v t) (Iic V_F) V_F = 0 := by
    rw [hp.deriv_jump_V_R t ht, hdiv, boundarySlopeVF_def]
    ring
  change variationalForm hV V_R a₀ a₁ b (Ioc 0 T) u t φ1 =
    ((∫ v in V_min..V_R, pdeResidualLeft V_min V_R V_F T a₀ a₁ b p t v * h1Eval hV φ1 v) +
      ∫ v in V_R..V_F, pdeResidualRight V_R V_F T a₀ a₁ b p t v * h1Eval hV φ1 v) +
    diffusionCoeff a₀ a₁ (firingRate V_F a₀ a₁ p t) * h1Eval hV φ1 V_R *
      (derivWithin (fun v ↦ p v t) (Iio V_R) V_R -
        derivWithin (fun v ↦ p v t) (Ioi V_R) V_R +
        derivWithin (fun v ↦ p v t) (Iic V_F) V_F) -
    diffusionCoeff a₀ a₁ (firingRate V_F a₀ a₁ p t) *
      derivWithin (fun v ↦ p v t) (Ico V_min V_R) V_min * h1Eval hV φ1 V_min at hibp
  rw [hvar1, hresL0, hresR0, hjump_zero, hφ1_eval V_R, hφ1_eval V_min] at hibp
  linarith

/-- Vanishing of the integrated time derivative `∫_{V_min}^{V_F} ∂_t p(v, t) dv = 0` on `(0, T]`
is equivalent to `SatisfiesLeftNeumann` (`∂_v p(V_min, t) = 0`). -/
theorem integral_timeDeriv_eq_zero_iff_satisfiesLeftNeumann
    {V_min V_R V_F T a₀ a₁ b : ℝ} (hVR : V_min < V_R) (hRF : V_R < V_F) (ha₀ : 0 < a₀)
    {p₀ : ℝ → ℝ} {p : ℝ → ℝ → ℝ}
    (hp : IsClassicalSolution V_min V_R V_F T a₀ a₁ b p₀ p) :
    (∀ t ∈ Ioc 0 T, (∫ v in V_min..V_F, derivWithin (fun s ↦ p v s) (Ioc 0 T) t) = 0) ↔
      SatisfiesLeftNeumann V_min V_R T p := by
  rw [satisfiesLeftNeumann_def]
  refine forall₂_congr fun t ht ↦ ?_
  rw [integral_timeDeriv_eq_neg_diffusion_mul_leftDeriv hVR hRF ha₀ hp ht]
  have ha_pos : 0 < diffusionCoeff a₀ a₁ (firingRate V_F a₀ a₁ p t) :=
    (firingRate_def V_F a₀ a₁ p t) ▸
      diffusionCoeff_firingRateFromSlope_pos ha₀ (hp.pos_firing_denom t ⟨ht.1.le, ht.2⟩)
  simp only [mul_eq_zero, neg_eq_zero, ha_pos.ne', false_or]

/-- Equivalence between conservation of total mass `∫_{V_min}^{V_F} p(v, t) dv =
∫_{V_min}^{V_F} p₀(v) dv` for `t ∈ (0, T]` (Eq. (2.2)) and the homogeneous left-boundary Neumann
condition `∂_v p(V_min, t) = 0` (Eq. (2.3)). -/
theorem mass_conservation_iff_satisfiesLeftNeumann
    {V_min V_R V_F T a₀ a₁ b : ℝ} (hVR : V_min < V_R) (hRF : V_R < V_F) (ha₀ : 0 < a₀)
    {p₀ : ℝ → ℝ} {p : ℝ → ℝ → ℝ}
    (hp : IsClassicalSolution V_min V_R V_F T a₀ a₁ b p₀ p) :
    (∀ t ∈ Ioc 0 T, (∫ v in V_min..V_F, p v t) = ∫ v in V_min..V_F, p₀ v) ↔
      SatisfiesLeftNeumann V_min V_R T p := by
  have hV : V_min < V_F := hVR.trans hRF
  let μ := volume.restrict (Ioo V_min V_F)
  rw [← integral_timeDeriv_eq_zero_iff_satisfiesLeftNeumann hVR hRF ha₀ hp]
  obtain ⟨hu_c1, hu_eval, hut_ae⟩ := contDiffOn_h1ZeroLift_Ioc hVR hRF hp
  let u : ℝ → H1ZeroSpace V_min V_F := fun s ↦ h1ZeroLiftOfProfile hV (fun v ↦ p v s)
  let c1 : Lp ℝ 2 μ := Lp.const 2 μ 1
  let massL : H1ZeroSpace V_min V_F →L[ℝ] ℝ := (innerSL ℝ c1).comp TauCeti.W1p0.valueL
  have hmass_val : ∀ w : H1ZeroSpace V_min V_F,
      massL w = ∫ v in V_min..V_F, TauCeti.W1p.value (w : H1Space V_min V_F) v := fun w ↦ by
    simp only [massL, ContinuousLinearMap.comp_apply, innerSL_apply_apply,
      MeasureTheory.L2.inner_def, intervalIntegral.integral_of_le hV.le,
      integral_Ioc_eq_integral_Ioo]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_const 2 μ (1 : ℝ)] with v hvc
    change ((TauCeti.W1p0.valueL w : Lp ℝ 2 μ) : ℝ → ℝ) v *
      ((Lp.const 2 μ (1 : ℝ) : Lp ℝ 2 μ) : ℝ → ℝ) v =
      ((TauCeti.W1p.value (w : H1Space V_min V_F) : Lp ℝ 2 μ) : ℝ → ℝ) v
    rw [hvc, Function.const_apply, mul_one, TauCeti.W1p0.valueL_apply]
  let M : ℝ → ℝ := fun t ↦ ∫ v in V_min..V_F, p v t
  have hM_eq_massL : ∀ s ∈ Ioc 0 T, massL (u s) = M s := fun s hs ↦ by
    rw [hmass_val]
    refine intervalIntegral_congr_ae_Ioo hV.le ?_
    filter_upwards [TauCeti.W1p.value_ae_eq_intervalRepresentativeL hV (u s : H1Space V_min V_F),
      ae_restrict_mem measurableSet_Ioo] with v hvw hvIoo
    rw [hvw, ← h1Eval_def, hu_eval s hs v (Ioo_subset_Icc_self hvIoo)]
  have hM_deriv : ∀ t ∈ Ioc 0 T,
      HasDerivWithinAt M (∫ v in V_min..V_F, derivWithin (fun s ↦ p v s) (Ioc 0 T) t)
        (Ioc 0 T) t := fun t ht ↦ by
    have hu_d := (hu_c1.differentiableOn one_ne_zero t ht).hasDerivWithinAt
    have hcomp := (massL.hasFDerivAt.comp_hasDerivWithinAt t hu_d).congr
      (fun s hs ↦ (hM_eq_massL s hs).symm) (hM_eq_massL t ht).symm
    rwa [hmass_val, intervalIntegral_congr_ae_Ioo hV.le (hut_ae t ht)] at hcomp
  constructor
  · intro hconst t ht
    have hd0 : HasDerivWithinAt M 0 (Ioc 0 T) t :=
      (hasDerivWithinAt_const t (Ioc 0 T) (∫ v in V_min..V_F, p₀ v)).congr hconst (hconst t ht)
    exact ((hM_deriv t ht).derivWithin (uniqueDiffOn_Ioc 0 T t ht)).symm.trans
      (hd0.derivWithin (uniqueDiffOn_Ioc 0 T t ht))
  · intro hzero t ht
    have hT_pos : 0 < T := ht.1.trans_le ht.2
    have hM0 : M 0 = ∫ v in V_min..V_F, p₀ v := by
      refine intervalIntegral.integral_congr_ae ?_
      rw [uIoc_of_le hV.le]
      filter_upwards [volume.ae_ne V_R] with v hne hv
      exact (lt_or_gt_of_ne hne).elim (fun h ↦ hp.init v (Or.inl ⟨hv.1.le, h⟩))
        (fun h ↦ hp.init v (Or.inr ⟨h, hv.2⟩))
    have hM_const : ∀ s ∈ Ioc 0 T, M s = M t := fun s hs ↦ by
      have hsub : uIcc s t ⊆ Ioc 0 T := (convex_Ioc 0 T).ordConnected.uIcc_subset hs ht
      have hd : ∀ τ ∈ uIcc s t, HasDerivWithinAt M 0 (uIcc s t) τ := fun τ hτ ↦
        (hzero τ (hsub hτ) ▸ hM_deriv τ (hsub hτ)).mono hsub
      have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (C := 0) hd
        (fun _ _ ↦ by simp) (convex_uIcc s t) right_mem_uIcc left_mem_uIcc
      rwa [zero_mul, Real.norm_eq_abs, abs_nonpos_iff, sub_eq_zero] at hmvt
    have hM_cont0 : Tendsto M (𝓝[Icc 0 T] 0) (𝓝 (M 0)) := by
      rw [Metric.tendsto_nhdsWithin_nhds]
      intro ε hε
      have hδ : 0 < ε / (2 * (V_F - V_min)) := div_pos hε (mul_pos zero_lt_two (sub_pos.mpr hV))
      obtain ⟨r, hr, hball⟩ := Metric.mem_nhdsWithin_iff.mp
        (eventually_uniform_on_compact_slice isCompact_Icc (⟨le_rfl, hT_pos.le⟩ : (0 : ℝ) ∈ Icc 0 T)
          hp.continuousOn_domain hδ)
      refine ⟨r, hr, fun s hs hdist ↦ ?_⟩
      have hint_s : IntervalIntegrable (fun v ↦ p v s) volume V_min V_F :=
        (hp.continuousOn_domain.comp (continuous_id.prodMk (continuous_const (y := s))).continuousOn
          fun v hv ↦ ⟨hv, hs⟩).intervalIntegrable_of_Icc hV.le
      have hint_0 : IntervalIntegrable (fun v ↦ p v 0) volume V_min V_F :=
        (hp.continuousOn_domain.comp
          (continuous_id.prodMk (continuous_const (y := (0 : ℝ)))).continuousOn
          fun v hv ↦ ⟨hv, le_rfl, hT_pos.le⟩).intervalIntegrable_of_Icc hV.le
      have hle : |M s - M 0| ≤ ε / (2 * (V_F - V_min)) * |V_F - V_min| := by
        dsimp [M]; rw [← intervalIntegral.integral_sub hint_s hint_0, ← Real.norm_eq_abs]
        exact intervalIntegral.norm_integral_le_of_norm_le_const fun v hv ↦ by
          simpa [Real.norm_eq_abs] using
            hball ⟨hdist, hs⟩ v (uIcc_of_le hV.le ▸ uIoc_subset_uIcc hv)
      rw [Real.dist_eq]; rw [abs_of_pos (sub_pos.mpr hV)] at hle
      have hcalc : ε / (2 * (V_F - V_min)) * (V_F - V_min) = ε / 2 := by
        field_simp [(sub_pos.mpr hV).ne']
      linarith
    let seq : ℕ → ℝ := fun n ↦ T / ((n : ℝ) + 2)
    have hseq_Ioc : ∀ n : ℕ, seq n ∈ Ioc 0 T := fun n ↦
      ⟨div_pos hT_pos (by positivity), div_le_self hT_pos.le (by linarith)⟩
    have htend_seq : Tendsto seq atTop (𝓝[Icc 0 T] 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        (by simpa [seq, div_eq_mul_inv] using (tendsto_inv_atTop_zero.comp
          (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)).const_mul T)
        (Filter.Eventually.of_forall fun n ↦ Ioc_subset_Icc_self (hseq_Ioc n))
    change M t = ∫ v in V_min..V_F, p₀ v
    rw [tendsto_nhds_unique
      (tendsto_const_nhds.congr fun n ↦ (hM_const (seq n) (hseq_Ioc n)).symm)
      (hM_cont0.comp htend_seq), hM0]

/-! ### Theorem 1: Equivalence of Classical and Weak Solutions (Forward Direction) -/

private lemma variationalForm_eq_zero_of_classical {V_min V_R V_F T a₀ a₁ b : ℝ}
    (hVR : V_min < V_R) (hRF : V_R < V_F) (ha₀ : 0 < a₀) {timeDom : Set ℝ}
    {p₀ : ℝ → ℝ} {p : ℝ → ℝ → ℝ} (hp : IsClassicalSolution V_min V_R V_F T a₀ a₁ b p₀ p)
    (hneu : SatisfiesLeftNeumann V_min V_R T p) {u : ℝ → H1ZeroSpace V_min V_F}
    {t : ℝ} (ht : t ∈ Ioc 0 T)
    (hu_eval : ∀ v ∈ Icc V_min V_F, h1Eval (hVR.trans hRF) (u t : H1Space V_min V_F) v = p v t)
    (hut_ae : TauCeti.W1p.value ((derivWithin u timeDom t : H1ZeroSpace V_min V_F) :
        H1Space V_min V_F) =ᵐ[volume.restrict (Ioo V_min V_F)]
      fun v ↦ derivWithin (fun s ↦ p v s) (Ioc 0 T) t)
    (φ : H1Space V_min V_F) :
    variationalForm (hVR.trans hRF) V_R a₀ a₁ b timeDom u t φ = 0 := by
  have hV : V_min < V_F := hVR.trans hRF
  rw [variationalForm_eq_piecewise_ibp hVR hRF hp.reg ht hu_eval hut_ae φ]
  have hL0 : (∫ v in V_min..V_R,
      pdeResidualLeft V_min V_R V_F T a₀ a₁ b p t v * h1Eval hV φ v) = 0 := by
    refine (intervalIntegral_congr_ae_Ioo hVR.le (g := 0) ?_).trans intervalIntegral.integral_zero
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with v hv
    rw [pdeResidualLeft_def, hp.pde_left t ht v (Ioo_subset_Ico_self hv), zero_mul, Pi.zero_apply]
  have hR0 : (∫ v in V_R..V_F,
      pdeResidualRight V_R V_F T a₀ a₁ b p t v * h1Eval hV φ v) = 0 := by
    refine (intervalIntegral_congr_ae_Ioo hRF.le (g := 0) ?_).trans intervalIntegral.integral_zero
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with v hv
    rw [pdeResidualRight_def, hp.pde_right t ht v (Ioo_subset_Ioc_self hv), zero_mul, Pi.zero_apply]
  have hden := hp.pos_firing_denom t ⟨ht.1.le, ht.2⟩
  have ha_pos := (firingRate_def V_F a₀ a₁ p t) ▸ diffusionCoeff_firingRateFromSlope_pos ha₀ hden
  have hN_rel := (firingRate_eq_iff hden.ne').2 (firingRate_def V_F a₀ a₁ p t)
  have hdiv : firingRate V_F a₀ a₁ p t / diffusionCoeff a₀ a₁ (firingRate V_F a₀ a₁ p t) =
      -boundarySlopeVF V_F p t := (div_eq_iff ha_pos.ne').2 (by linarith [hN_rel])
  rw [hL0, hR0, hp.deriv_jump_V_R t ht, hdiv, boundarySlopeVF_def,
    (satisfiesLeftNeumann_def V_min V_R T p).1 hneu t ht]
  ring

/-- Forward direction of Theorem 1 on `(0, T]`: any classical solution `p` of Eq. (2.1) satisfying
`SatisfiesLeftNeumann` whose initial profile belongs to `H¹₀(V_min, V_F)` lifts canonically to a
weak solution on `(0, T]`. -/
theorem weakSolutionOnIoc_of_classicalSolution {V_min V_R V_F T a₀ a₁ b : ℝ}
    (hVR : V_min < V_R) (hRF : V_R < V_F) (ha₀ : 0 < a₀) {p₀ : ℝ → ℝ} {p : ℝ → ℝ → ℝ}
    (hp : IsClassicalSolution V_min V_R V_F T a₀ a₁ b p₀ p)
    (hneu : SatisfiesLeftNeumann V_min V_R T p)
    (hu₀ : ∃ u₀ : H1ZeroSpace V_min V_F,
      ∀ v ∈ Icc V_min V_F, h1Eval (hVR.trans hRF) (u₀ : H1Space V_min V_F) v = p v 0) :
    IsWeakSolutionOnIoc (hVR.trans hRF) V_R T a₀ a₁ b p₀
      (fun t ↦ h1ZeroLiftOfProfile (hVR.trans hRF) (fun v ↦ p v t)) := by
  have hV : V_min < V_F := hVR.trans hRF
  obtain ⟨u₀, hu₀_eval⟩ := hu₀
  obtain ⟨hu_c1, hu_eval, hut_ae⟩ := contDiffOn_h1ZeroLift_Ioc hVR hRF hp
  have hu0_eq : h1ZeroLiftOfProfile hV (fun v ↦ p v 0) = u₀ :=
    h1ZeroLiftOfProfile_eq_of_eval hV hu₀_eval
  have heval_all : ∀ t ∈ Icc 0 T, ∀ v ∈ Icc V_min V_F,
      h1Eval hV (h1ZeroLiftOfProfile hV (fun w ↦ p w t) : H1Space V_min V_F) v = p v t := by
    intro t ht v hv
    rcases eq_or_lt_of_le ht.1 with rfl | hpos
    · rw [hu0_eq]; exact hu₀_eval v hv
    · exact hu_eval t ⟨hpos, ht.2⟩ v hv
  have heq_nhds : ∀ t ∈ Icc 0 T,
      h1Eval hV (h1ZeroLiftOfProfile hV (fun w ↦ p w t) : H1Space V_min V_F) =ᶠ[𝓝[Iic V_F] V_F]
        fun w ↦ p w t := by
    intro t ht
    rw [EventuallyEq, eventually_nhdsWithin_iff]
    filter_upwards [Ioi_mem_nhds hV] with v hv hvF
    exact heval_all t ht v ⟨(mem_Ioi.mp hv).le, hvF⟩
  refine ⟨hu_c1, hp.continuousOn_domain.congr fun vt hvt ↦ heval_all vt.2 hvt.2 vt.1 hvt.1,
    fun t ht ↦ ?_, fun t ht ↦ ?_,
    fun t ht φ ↦ variationalForm_eq_zero_of_classical hVR hRF ha₀ hp hneu ht
      (hu_eval t ht) (hut_ae t ht) φ,
    fun v hv ↦ ?_⟩
  · exact ((heq_nhds t (Ioc_subset_Icc_self ht)).differentiableWithinAt_iff
      (hu_eval t ht V_F (right_mem_Icc.2 hV.le))).2
      (hp.differentiableWithinAt_V_F t (Ioc_subset_Icc_self ht))
  · have hslope : derivWithin (h1Eval hV
        (h1ZeroLiftOfProfile hV (fun w ↦ p w t) : H1Space V_min V_F)) (Iic V_F) V_F =
        boundarySlopeVF V_F p t := by
      rw [boundarySlopeVF_def]
      exact (heq_nhds t (Ioc_subset_Icc_self ht)).derivWithin_eq
        (hu_eval t ht V_F (right_mem_Icc.2 hV.le))
    exact hslope ▸ hp.pos_firing_denom t (Ioc_subset_Icc_self ht)
  · change h1Eval hV (h1ZeroLiftOfProfile hV (fun w ↦ p w 0) : H1Space V_min V_F) v = p₀ v
    rw [hu0_eq, hu₀_eval v (hv.elim (fun h ↦ ⟨h.1, h.2.le.trans hRF.le⟩)
      fun h ↦ ⟨hVR.le.trans h.1.le, h.2⟩)]
    exact hp.init v hv

/-- Forward direction of Theorem 1 in `C¹([0, T]; H¹₀(V_min, V_F))`: if `u` is `C¹` on `[0, T]` and
its spatial representative `p` satisfies `IsClassicalSolution` and `SatisfiesLeftNeumann`, then `u`
satisfies `IsWeakSolution` (Definition 2). -/
theorem weakSolution_of_classicalSolution {V_min V_R V_F T a₀ a₁ b : ℝ}
    (hVR : V_min < V_R) (hRF : V_R < V_F) (ha₀ : 0 < a₀) {p₀ : ℝ → ℝ} {p : ℝ → ℝ → ℝ}
    {u : ℝ → H1ZeroSpace V_min V_F} (hu_c1 : ContDiffOn ℝ 1 u (Icc 0 T))
    (hu_eval : ∀ t ∈ Icc 0 T, ∀ v ∈ Icc V_min V_F,
      h1Eval (hVR.trans hRF) (u t : H1Space V_min V_F) v = p v t)
    (hp : IsClassicalSolution V_min V_R V_F T a₀ a₁ b p₀ p)
    (hneu : SatisfiesLeftNeumann V_min V_R T p) :
    IsWeakSolution (hVR.trans hRF) V_R T a₀ a₁ b (u 0) u := by
  have hV : V_min < V_F := hVR.trans hRF
  have heq_nhds : ∀ t ∈ Icc 0 T,
      h1Eval hV (u t : H1Space V_min V_F) =ᶠ[𝓝[Iic V_F] V_F] fun w ↦ p w t := by
    intro t ht
    rw [EventuallyEq, eventually_nhdsWithin_iff]
    filter_upwards [Ioi_mem_nhds hV] with v hv hvF
    exact hu_eval t ht v ⟨(mem_Ioi.mp hv).le, hvF⟩
  refine ⟨hu_c1, fun t ht ↦ ?_, fun t ht ↦ ?_, fun t ht φ ↦ ?_, rfl⟩
  · exact ((heq_nhds t (Ioc_subset_Icc_self ht)).differentiableWithinAt_iff
      (hu_eval t (Ioc_subset_Icc_self ht) V_F (right_mem_Icc.2 hV.le))).2
      (hp.differentiableWithinAt_V_F t (Ioc_subset_Icc_self ht))
  · have hslope : derivWithin (h1Eval hV (u t : H1Space V_min V_F)) (Iic V_F) V_F =
        boundarySlopeVF V_F p t := by
      rw [boundarySlopeVF_def]
      exact (heq_nhds t ht).derivWithin_eq (hu_eval t ht V_F (right_mem_Icc.2 hV.le))
    exact hslope ▸ hp.pos_firing_denom t ht
  · have hnontriv : ∀ s ∈ Ioc 0 T, ∃ r ∈ Ioc 0 T, r ≠ s := fun s hs ↦
      ⟨s / 2, ⟨half_pos hs.1, (half_le_self hs.1.le).trans hs.2⟩, by linarith [hs.1]⟩
    obtain ⟨_, hut_ae⟩ := contDiffOn_time_of_piecewiseReg_on hVR hRF (convex_Ioc 0 T)
      (uniqueDiffOn_Ioc 0 T) hnontriv hp.reg.contDiffOn_left hp.reg.contDiffOn_right
      hp.reg.contDiffOn_deriv_left hp.reg.contDiffOn_deriv_right
      (fun s hs v hv ↦ hu_eval s (Ioc_subset_Icc_self hs) v hv)
    have hder_eq : derivWithin u (Icc 0 T) t = derivWithin u (Ioc 0 T) t := by
      apply derivWithin_congr_set; rw [Filter.eventuallyEqSet_iff]
      filter_upwards [Ioi_mem_nhds ht.1] with s hs
      exact ⟨fun h ↦ ⟨mem_Ioi.mp hs, h.2⟩, fun h ↦ Ioc_subset_Icc_self h⟩
    exact variationalForm_eq_zero_of_classical hVR hRF ha₀ hp hneu ht
      (hu_eval t (Ioc_subset_Icc_self ht)) (hder_eq ▸ hut_ae t ht) φ

end Papers.arxiv_2305_00275

end

