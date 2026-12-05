module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michel Rouleux, "Tunneling for a
   semi-classical magnetic Schr\"odinger operator with symmetries", arXiv:2310.08190 (v1),
   https://arxiv.org/abs/2310.08190. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Sobolev.LipschitzGaussGreen.Weighted
public import Papers.arxiv_2310_08190.Defs

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Star
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Rademacher
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Basic.Real.Basic

/-!
# Magnetic Agmon Identities and Standard Exponential Decay Estimates

This module establishes $U(1)$ gauge covariance of the magnetic momentum and Schrödinger
operators and proves the complex- and real-weight magnetic Agmon identities (Proposition 1 and
Corollary 2) on bounded open Gauss--Green domains (including `TauCeti.PDE.IsSmoothBoundedDomain`),
verified under standard Lean axioms.

## Main declarations

* `magMomentum_gauge_transform`, `norm_sq_magMomentum_gauge_transform`,
  `magSchrodingerOp_gauge_transform`, `exact_gauge_zero_decay`: $U(1)$ gauge covariance.
* `agmon_identity_prop1`, `agmon_identity_prop1_of_open`, `agmon_identity_prop1_re`,
  `agmon_identity_prop1_smoothDomain`: complex-weight magnetic Agmon identity.
* `agmon_identity_cor2`, `agmon_identity_cor2_of_open`, `agmon_identity_cor2_re`,
  `agmon_identity_cor2_smoothDomain`: real-weight magnetic Agmon identity.
-/

public section

noncomputable section

namespace Papers.arxiv_2310_08190

open Filter Metric MeasureTheory Set
open scoped ContDiff ENNReal InnerProductSpace NNReal Topology

private abbrev Euc (d : ℕ) := EuclideanSpace ℝ (Fin d)

/-! ### Private Helpers -/

section Helpers

private lemma gradient_apply_eq_fderiv_single {d : ℕ} (φ : Euc d → ℝ) (x : Euc d) (j : Fin d) :
    gradient φ x j = fderiv ℝ φ x (EuclideanSpace.single j 1) := by
  rw [← inner_gradient_left, EuclideanSpace.inner_single_right]; simp

private lemma vec_eq_sum_single {d : ℕ} (v : Euc d) :
    v = ∑ j : Fin d, v j • EuclideanSpace.single j 1 := by
  ext i; simp [Finset.sum_apply, Pi.single_apply]

private lemma re_finset_sum {ι : Type*} (s : Finset ι) (f : ι → ℂ) :
    (∑ j ∈ s, f j).re = ∑ j ∈ s, (f j).re := by
  simpa only [Complex.reCLM_apply] using map_sum Complex.reCLM f s

private lemma lipschitzOnWith_const_mul {d : ℕ} {s : Set (Euc d)} {K : ℝ≥0} {Φ : Euc d → ℝ}
    (c : ℝ) (hΦ : LipschitzOnWith K Φ s) : LipschitzOnWith (‖c‖₊ * K) (fun x ↦ c * Φ x) s :=
  LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ by
    simpa [Real.dist_eq, ← mul_sub, abs_mul, mul_assoc] using
      mul_le_mul_of_nonneg_left (hΦ.dist_le_mul x hx y hy) (abs_nonneg c)

private lemma lipschitzOnWith_closure_of_continuousOn {d : ℕ} {Ω : Set (Euc d)} {K : ℝ≥0}
    {ψ : Euc d → ℝ} (hψ_lip : LipschitzOnWith K ψ Ω) (hψ_cont : ContinuousOn ψ (closure Ω)) :
    LipschitzOnWith K ψ (closure Ω) := by
  refine LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ ?_
  obtain ⟨u, hum, hul⟩ := mem_closure_iff_seq_limit.mp hx
  obtain ⟨v, hvm, hvl⟩ := mem_closure_iff_seq_limit.mp hy
  have ht (z) (hz : z ∈ closure Ω) (w : ℕ → Euc d) (hw : ∀ k, w k ∈ Ω)
      (hwl : Tendsto w atTop (𝓝 z)) := (hψ_cont z hz).tendsto.comp
    (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within w hwl
      (Eventually.of_forall fun k ↦ subset_closure (hw k)))
  exact le_of_tendsto_of_tendsto ((ht x hx u hum hul).dist (ht y hy v hvm hvl))
    (tendsto_const_nhds.mul (hul.dist hvl))
    (Eventually.of_forall fun k ↦ hψ_lip.dist_le_mul (u k) (hum k) (v k) (hvm k))

private lemma hasFDerivAt_exp_i_mul_real_div {d : ℕ} (h μ : ℝ) {χ : Euc d → ℝ} {x : Euc d}
    (hχ : DifferentiableAt ℝ χ x) :
    HasFDerivAt (fun y ↦ Complex.exp (Complex.I * ((μ * χ y / h : ℝ) : ℂ)))
      (Complex.exp (Complex.I * ((μ * χ x / h : ℝ) : ℂ)) •
        ((Complex.I * ((μ / h : ℝ) : ℂ)) • (Complex.ofRealCLM.comp (fderiv ℝ χ x)))) x := by
  have hm : HasFDerivAt (fun y ↦ μ * χ y / h) ((μ / h) • fderiv ℝ χ x) x := by
    rw [show (fun y ↦ μ * χ y / h) = fun y ↦ (μ / h) * χ y by ext y; ring]
    exact hχ.hasFDerivAt.const_mul (μ / h)
  refine ((Complex.hasDerivAt_exp _).comp_hasFDerivAt x
    ((Complex.ofRealCLM.hasFDerivAt.comp x hm).const_mul Complex.I)).congr_fderiv ?_
  ext v; simp [Complex.ofReal_mul, Complex.ofReal_div]; ring

private lemma exists_bound_compact {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
    {K : Set E} (hK : IsCompact K) {f : E → F} (hf : ContinuousOn f K) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ x ∈ K, ‖f x‖ ≤ M :=
  let ⟨B, hB⟩ := hK.exists_bound_of_continuousOn hf
  ⟨max B 0, le_max_right _ _, fun x hx ↦ (hB x hx).trans (le_max_left _ _)⟩

private lemma continuousOn_exp_two_mul_div {d : ℕ} {s : Set (Euc d)} (h : ℝ) {Φ : Euc d → ℝ}
    (hΦ : ContinuousOn Φ s) : ContinuousOn (fun x ↦ Real.exp (2 * Φ x / h)) s :=
  Real.continuous_exp.comp_continuousOn (((continuousOn_const (c := (2 : ℝ))).mul hΦ).div_const h)

private lemma integrableOn_ofReal_mul_re {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {s : Set α} {r : α → ℝ} {g : α → ℂ} (hg : IntegrableOn (fun x ↦ (r x : ℂ) * g x) s μ) :
    IntegrableOn (fun x ↦ r x * (g x).re) s μ :=
  (Complex.reCLM.integrable_comp hg).congr (Eventually.of_forall fun _ ↦
    Complex.re_ofReal_mul _ _)

private lemma integral_ofReal_mul_re {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {s : Set α} {r : α → ℝ} {g : α → ℂ} (hg : IntegrableOn (fun x ↦ (r x : ℂ) * g x) s μ) :
    (∫ x in s, (r x : ℂ) * g x ∂μ).re = ∫ x in s, r x * (g x).re ∂μ := by
  have hc := Complex.reCLM.integral_comp_comm hg; dsimp only [Complex.reCLM_apply] at hc
  rw [← hc]; exact integral_congr_ae (Eventually.of_forall fun _ ↦ Complex.re_ofReal_mul _ _)

end Helpers

/-! ### 1. Gauge Covariance -/

section GaugeCovariance

/-- $U(1)$ gauge covariance of the magnetic momentum operator under the gauge transformation
$A \mapsto A + \nabla\chi$, $u \mapsto e^{i\mu\chi / h} u$. -/
theorem magMomentum_gauge_transform {d : ℕ} {h μ : ℝ} (hh : h ≠ 0)
    {A : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {χ : EuclideanSpace ℝ (Fin d) → ℝ} {u : EuclideanSpace ℝ (Fin d) → ℂ}
    {x : EuclideanSpace ℝ (Fin d)} (hχ : ContDiffAt ℝ 1 χ x) (hu : DifferentiableAt ℝ u x) :
    magMomentum h μ (fun y ↦ A y + gradient χ y)
        (fun y ↦ Complex.exp (Complex.I * ((μ * χ y / h : ℝ) : ℂ)) * u y) x =
      Complex.exp (Complex.I * ((μ * χ x / h : ℝ) : ℂ)) • magMomentum h μ A u x := by
  have hprod := (hasFDerivAt_exp_i_mul_real_div h μ
    (hχ.differentiableAt (by simp))).fun_mul hu.hasFDerivAt
  have hc : (h : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hh
  ext j; simp only [magMomentum_apply, PiLp.smul_apply, PiLp.add_apply, smul_eq_mul,
    WithLp.ofLp_toLp, hprod.fderiv, add_apply, smul_apply, ContinuousLinearMap.comp_apply,
    Complex.ofRealCLM_apply, gradient_apply_eq_fderiv_single χ x j]
  push_cast; field_simp [hc]
  linear_combination -(↑μ * u x * ↑(fderiv ℝ χ x (EuclideanSpace.single j 1))) * Complex.I_sq

/-- Gauge invariance of the pointwise squared norm of the magnetic momentum. -/
theorem norm_sq_magMomentum_gauge_transform {d : ℕ} {h μ : ℝ} (hh : h ≠ 0)
    {A : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {χ : EuclideanSpace ℝ (Fin d) → ℝ} {u : EuclideanSpace ℝ (Fin d) → ℂ}
    {x : EuclideanSpace ℝ (Fin d)} (hχ : ContDiffAt ℝ 1 χ x) (hu : DifferentiableAt ℝ u x) :
    ‖magMomentum h μ (fun y ↦ A y + gradient χ y)
        (fun y ↦ Complex.exp (Complex.I * ((μ * χ y / h : ℝ) : ℂ)) * u y) x‖ ^ 2 =
      ‖magMomentum h μ A u x‖ ^ 2 := by
  rw [magMomentum_gauge_transform hh hχ hu, norm_smul,
    mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, one_mul]

/-- $U(1)$ gauge covariance of the semi-classical magnetic Schrödinger operator
$P_{A + \nabla\chi}(x, h D_x)(e^{i\mu\chi / h} u) = e^{i\mu\chi / h} P_A(x, h D_x) u$. -/
theorem magSchrodingerOp_gauge_transform {d : ℕ} {h μ : ℝ} (hh : h ≠ 0)
    {A : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (V : EuclideanSpace ℝ (Fin d) → ℝ)
    {χ : EuclideanSpace ℝ (Fin d) → ℝ} {u : EuclideanSpace ℝ (Fin d) → ℂ}
    {x : EuclideanSpace ℝ (Fin d)} (hχ : ContDiffAt ℝ 2 χ x)
    (hu : ContDiffAt ℝ 2 u x) (hA : ContDiffAt ℝ 1 A x) :
    magSchrodingerOp h μ (fun y ↦ A y + gradient χ y) V
        (fun y ↦ Complex.exp (Complex.I * ((μ * χ y / h : ℝ) : ℂ)) * u y) x =
      Complex.exp (Complex.I * ((μ * χ x / h : ℝ) : ℂ)) * magSchrodingerOp h μ A V u x := by
  let Uχ : Euc d → ℂ := fun y ↦ Complex.exp (Complex.I * ((μ * χ y / h : ℝ) : ℂ)) * u y
  let A' : Euc d → Euc d := fun y ↦ A y + gradient χ y
  have hc : (h : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hh
  have hud := hu.differentiableAt (by norm_num)
  have hfdu := (hu.fderiv_right (m := 1) (by norm_num)).differentiableAt (by simp)
  have hexp := hasFDerivAt_exp_i_mul_real_div h μ (hχ.differentiableAt (by norm_num))
  have hterm (j : Fin d) : (-Complex.I * (h : ℂ)) * fderiv ℝ (fun y ↦ magMomentum h μ A' Uχ y j)
      x (EuclideanSpace.single j 1) - ((μ * A' x j : ℝ) : ℂ) * magMomentum h μ A' Uχ x j =
      Complex.exp (Complex.I * ((μ * χ x / h : ℝ) : ℂ)) * ((-Complex.I * (h : ℂ)) * fderiv ℝ
        (fun y ↦ magMomentum h μ A u y j) x (EuclideanSpace.single j 1) -
        ((μ * A x j : ℝ) : ℂ) * magMomentum h μ A u x j) := by
    have hev : (fun y ↦ magMomentum h μ A' Uχ y j) =ᶠ[𝓝 x] fun y ↦
        Complex.exp (Complex.I * ((μ * χ y / h : ℝ) : ℂ)) * magMomentum h μ A u y j := by
      filter_upwards [(hχ.of_le (by norm_num) : ContDiffAt ℝ 1 χ x).eventually (by simp),
        ((hu.of_le (by norm_num) : ContDiffAt ℝ 1 u x).eventually (by simp)).mono fun _ hy ↦
          hy.differentiableAt (by simp)] with y hyχ hyu
      dsimp only [Uχ, A']; simpa [PiLp.smul_apply, smul_eq_mul] using congrArg
        (fun v : EuclideanSpace ℂ (Fin d) ↦ v j) (magMomentum_gauge_transform hh hyχ hyu)
    have hmd : DifferentiableAt ℝ (fun y ↦ magMomentum h μ A u y j) x := by
      rw [show (fun y ↦ magMomentum h μ A u y j) = fun y ↦ (-Complex.I * (h : ℂ)) *
          fderiv ℝ u y (EuclideanSpace.single j 1) - ((μ * A y j : ℝ) : ℂ) * u y by
        ext y; simp [magMomentum_apply]]
      exact (((ContinuousLinearMap.apply ℝ ℂ _).differentiableAt.comp x hfdu).const_mul _).fun_sub
        ((Complex.ofRealCLM.differentiableAt.comp x (((EuclideanSpace.proj j : Euc d →L[ℝ]
          ℝ).differentiableAt.comp x (hA.differentiableAt (by simp))).const_mul μ)).fun_mul hud)
    have hmg := congrArg (fun v : EuclideanSpace ℂ (Fin d) ↦ v j)
      (magMomentum_gauge_transform (A := A) (μ := μ) hh (hχ.of_le (by norm_num)) hud)
    dsimp only [PiLp.smul_apply, smul_eq_mul] at hmg
    rw [hev.fderiv_eq, (hexp.fun_mul hmd.hasFDerivAt).fderiv]; dsimp only [Uχ, A']; rw [hmg]
    simp only [PiLp.add_apply, add_apply, smul_apply, ContinuousLinearMap.comp_apply,
      Complex.ofRealCLM_apply, smul_eq_mul, gradient_apply_eq_fderiv_single χ x j]
    push_cast; field_simp [hc]; linear_combination
      -(↑μ * magMomentum h μ A u x j * ↑(fderiv ℝ χ x (EuclideanSpace.single j 1))) * Complex.I_sq
  simp only [magSchrodingerOp_apply]
  rw [Finset.sum_congr rfl fun j _ ↦ hterm j, ← Finset.mul_sum]; ring

/-- For an exact gradient magnetic potential $A = \nabla\chi$, $u_A = e^{i\mu\chi/h} u_0$
preserves pointwise modulus and reduces $P_A u_A = \lambda u_A$ to $P_0 u_0 = \lambda u_0$. -/
theorem exact_gauge_zero_decay {d : ℕ} {h μ lam : ℝ} (hh : h ≠ 0)
    {U : Set (EuclideanSpace ℝ (Fin d))} (hU : IsOpen U)
    {A : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} (V : EuclideanSpace ℝ (Fin d) → ℝ)
    {χ : EuclideanSpace ℝ (Fin d) → ℝ} {u₀ : EuclideanSpace ℝ (Fin d) → ℂ}
    (hχ : ContDiffOn ℝ 2 χ U) (hA : A = gradient χ)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ U) (hu₀ : ContDiffAt ℝ 2 u₀ x) :
    ‖Complex.exp (Complex.I * ((μ * χ x / h : ℝ) : ℂ)) * u₀ x‖ = ‖u₀ x‖ ∧
      (magSchrodingerOp h μ A V
          (fun y ↦ Complex.exp (Complex.I * ((μ * χ y / h : ℝ) : ℂ)) * u₀ y) x =
        (lam : ℂ) * (Complex.exp (Complex.I * ((μ * χ x / h : ℝ) : ℂ)) * u₀ x) ↔
        magSchrodingerOp h μ 0 V u₀ x = (lam : ℂ) * u₀ x) := by
  refine ⟨by rw [norm_mul, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, one_mul], ?_⟩
  have hA' : (fun y ↦ (0 : Euc d → Euc d) y + gradient χ y) = A := by ext y j; simp [hA]
  have hgt := magSchrodingerOp_gauge_transform (A := (0 : Euc d → Euc d)) (μ := μ) hh V
    (hχ.contDiffAt (hU.mem_nhds hx)) hu₀ contDiffAt_const
  rw [hA'] at hgt; rw [hgt]
  exact ⟨fun heq ↦ mul_left_cancel₀ (Complex.exp_ne_zero _) (by
    rw [← mul_assoc, mul_comm (lam : ℂ), mul_assoc] at heq; exact heq),
    fun heq ↦ by rw [heq]; ring⟩

end GaugeCovariance

/-! ### 2. Complex-Weight Magnetic Agmon Identity -/

section Proposition1

private lemma lipschitzOnWith_exp_two_mul_div {d : ℕ} {Ω : Set (Euc d)}
    (hΩ_bdd : Bornology.IsBounded Ω) {h : ℝ} {K : ℝ≥0} {Φ : Euc d → ℝ}
    (hΦ : LipschitzOnWith K Φ (closure Ω)) :
    ∃ Kψ : ℝ≥0, LipschitzOnWith Kψ (fun x ↦ Real.exp (2 * Φ x / h)) (closure Ω) := by
  obtain ⟨B, _, hB⟩ := exists_bound_compact hΩ_bdd.isCompact_closure hΦ.continuousOn
  let M : ℝ := 2 * B / |h|; let L : ℝ≥0 := ⟨Real.exp M, (Real.exp_pos M).le⟩
  have hexp : LipschitzOnWith L Real.exp (Icc (-M) M) :=
    Convex.lipschitzOnWith_of_nnNorm_deriv_le (fun _ _ ↦ Real.differentiableAt_exp)
      (fun t ht ↦ by change ‖deriv Real.exp t‖₊ ≤ L; rw [Real.deriv_exp, ← NNReal.coe_le_coe,
        coe_nnNorm, Real.norm_of_nonneg (Real.exp_pos t).le]; exact Real.exp_le_exp.mpr ht.2)
      (convex_Icc (-M) M)
  have hlin : LipschitzOnWith (‖2 / h‖₊ * K) (fun x ↦ 2 * Φ x / h) (closure Ω) := by
    rw [show (fun x ↦ 2 * Φ x / h) = fun x ↦ (2 / h) * Φ x by ext x; ring]
    exact lipschitzOnWith_const_mul (2 / h) hΦ
  exact ⟨L * (‖2 / h‖₊ * K), hexp.comp hlin fun x hx ↦ by
    rw [mem_Icc, ← abs_le, abs_div, abs_mul, abs_two]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (hB x hx) two_pos.le)
      (abs_nonneg h)⟩

private lemma contDiffOn_real_conj_mul_fderiv {d : ℕ} {U : Set (Euc d)} (hU : IsOpen U)
    {u : Euc d → ℂ} (hu : ContDiffOn ℝ 2 u U) :
    ContDiffOn ℝ 1 (fun x ↦ WithLp.toLp 2 fun j : Fin d ↦
      (starRingEnd ℂ (u x) * fderiv ℝ u x (EuclideanSpace.single j 1)).re) U := by
  rw [IsOpen.contDiffOn_iff hU]; intro x hx; rw [contDiffAt_piLp]; intro j
  have hux := hu.contDiffAt (hU.mem_nhds hx)
  exact Complex.reCLM.contDiff.contDiffAt.comp x ((Complex.conjCLE.contDiff.contDiffAt.comp x
    (hux.of_le (by norm_num))).mul ((hux.fderiv_right (m := 1) (by norm_num)).clm_apply
      contDiffAt_const))

private lemma fderivDivergence_real_conj_mul_fderiv {d : ℕ} {u : Euc d → ℂ} {x : Euc d}
    (hu : ContDiffAt ℝ 2 u x) :
    fderivDivergence (fun y ↦ WithLp.toLp 2 fun j : Fin d ↦
      (starRingEnd ℂ (u y) * fderiv ℝ u y (EuclideanSpace.single j 1)).re) x =
      (∑ j : Fin d, ‖fderiv ℝ u x (EuclideanSpace.single j 1)‖ ^ 2) +
        (starRingEnd ℂ (u x) * complexLaplacian u x).re := by
  have hud := hu.differentiableAt (by norm_num)
  have hfdu := (hu.fderiv_right (m := 1) (by norm_num)).differentiableAt (by simp)
  have hterm (j : Fin d) : fderiv ℝ (fun y ↦ (starRingEnd ℂ (u y) *
        fderiv ℝ u y (EuclideanSpace.single j 1)).re) x (EuclideanSpace.single j 1) =
      ‖fderiv ℝ u x (EuclideanSpace.single j 1)‖ ^ 2 + (starRingEnd ℂ (u x) * fderiv ℝ
        (fun y ↦ fderiv ℝ u y (EuclideanSpace.single j 1)) x (EuclideanSpace.single j 1)).re := by
    have hconj : HasFDerivAt (fun y ↦ starRingEnd ℂ (u y))
        (Complex.conjCLE.toContinuousLinearMap.comp (fderiv ℝ u x)) x :=
      Complex.conjCLE.hasFDerivAt.comp x hud.hasFDerivAt
    have hfdj : HasFDerivAt (fun y ↦ fderiv ℝ u y (EuclideanSpace.single j 1))
        (fderiv ℝ (fun y ↦ fderiv ℝ u y (EuclideanSpace.single j 1)) x) x :=
      ((ContinuousLinearMap.apply ℝ ℂ (EuclideanSpace.single j (1 : ℝ))).differentiableAt.comp
        x hfdu).hasFDerivAt
    have hre : HasFDerivAt (fun y ↦ (starRingEnd ℂ (u y) *
        fderiv ℝ u y (EuclideanSpace.single j 1)).re) _ x :=
      Complex.reCLM.hasFDerivAt.comp x (hconj.fun_mul hfdj)
    rw [hre.fderiv]; simp only [ContinuousLinearMap.comp_apply, Complex.reCLM_apply, add_apply,
      smul_apply, smul_eq_mul, ContinuousLinearEquiv.coe_coe, Complex.conjCLE_apply, map_add]
    rw [Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq, add_comm]
  rw [fderivDivergence_apply]; simp only [hterm, Finset.sum_add_distrib]
  rw [complexLaplacian_eq_sum_fderiv hu, Finset.mul_sum, re_finset_sum]

private lemma inner_real_conj_mul_fderiv {d : ℕ} (u : Euc d → ℂ) (x ν : Euc d) :
    ⟪WithLp.toLp 2 fun j : Fin d ↦
        (starRingEnd ℂ (u x) * fderiv ℝ u x (EuclideanSpace.single j 1)).re, ν⟫_ℝ =
      (starRingEnd ℂ (u x) * fderiv ℝ u x ν).re := by
  rw [PiLp.inner_apply]; simp only [RCLike.inner_apply, conj_trivial]
  conv_rhs => rw [vec_eq_sum_single ν, map_sum, Finset.mul_sum, re_finset_sum]
  exact Finset.sum_congr rfl fun j _ ↦ by
    rw [map_smul, Complex.real_smul, mul_left_comm (starRingEnd ℂ (u x)), Complex.re_ofReal_mul,
      mul_comm (starRingEnd ℂ (u x))]

private lemma pointwise_agmon_coord (h μ r i a : ℝ) (u du : ℂ) :
    ‖(-Complex.I * (h : ℂ)) * du - Complex.I * (r : ℂ) * u + ((i - μ * a : ℝ) : ℂ) * u‖ ^ 2 -
      r ^ 2 * ‖u‖ ^ 2 - i ^ 2 * ‖u‖ ^ 2 + 2 * μ * (a * i) * ‖u‖ ^ 2 -
      h * (i * (2 * (du * starRingEnd ℂ u).im)) - μ ^ 2 * a ^ 2 * ‖u‖ ^ 2 -
      (2 * Complex.I * (h : ℂ) * (μ : ℂ) * (a : ℂ) * du * starRingEnd ℂ u).re =
    h ^ 2 * ‖du‖ ^ 2 + 2 * h * (starRingEnd ℂ u * du).re * r := by
  rw [show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num]
  simp only [Complex.sq_norm, Complex.normSq_apply, Complex.mul_re, Complex.mul_im, Complex.add_re,
    Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.neg_re, Complex.neg_im,
    Complex.conj_re, Complex.conj_im, Complex.I_re, Complex.I_im, Complex.ofReal_re,
    Complex.ofReal_im]
  ring

private lemma pointwise_agmon_identity {d : ℕ} {h : ℝ} (hh : h ≠ 0) (μ : ℝ) {A : Euc d → Euc d}
    {V Φ_R Φ_I : Euc d → ℝ} {u : Euc d → ℂ} {x : Euc d} (hΦR : DifferentiableAt ℝ Φ_R x)
    (hΦI : DifferentiableAt ℝ Φ_I x) (hu : ContDiffAt ℝ 2 u x) (hA : ContDiffAt ℝ 1 A x) :
    ‖magMomentum h μ A (fun y ↦ Complex.exp (((Φ_R y : ℂ) + Complex.I * (Φ_I y : ℂ)) /
        (h : ℂ)) * u y) x‖ ^ 2 + Real.exp (2 * Φ_R x / h) * (V x - ‖gradient Φ_R x‖ ^ 2 -
          ‖gradient Φ_I x‖ ^ 2 + 2 * μ * ⟪gradient Φ_I x, A x⟫_ℝ) * ‖u x‖ ^ 2 -
        h * (Real.exp (2 * Φ_R x / h) * ⟪quantumCurrent u x, gradient Φ_I x⟫_ℝ) -
        Real.exp (2 * Φ_R x / h) * (magSchrodingerOp h μ A V u x * starRingEnd ℂ (u x)).re =
      h ^ 2 * (⟪gradient (fun y ↦ Real.exp (2 * Φ_R y / h)) x, WithLp.toLp 2 fun j : Fin d ↦
          (starRingEnd ℂ (u x) * fderiv ℝ u x (EuclideanSpace.single j 1)).re⟫_ℝ +
        Real.exp (2 * Φ_R x / h) * fderivDivergence (fun y ↦ WithLp.toLp 2 fun j : Fin d ↦
          (starRingEnd ℂ (u y) * fderiv ℝ u y (EuclideanSpace.single j 1)).re) x) := by
  have hc : (h : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hh
  let ΦC : Euc d → ℂ := fun y ↦ ((Φ_R y : ℂ) + Complex.I * (Φ_I y : ℂ)) / (h : ℂ)
  have hΦC_fd : HasFDerivAt ΦC ((1 / (h : ℂ)) • (Complex.ofRealCLM.comp (fderiv ℝ Φ_R x) +
      Complex.I • Complex.ofRealCLM.comp (fderiv ℝ Φ_I x))) x := by
    rw [show ΦC = fun y ↦ (1 / (h : ℂ)) * ((Φ_R y : ℂ) + Complex.I * (Φ_I y : ℂ)) by
      ext y; simp [ΦC, div_eq_mul_inv, mul_comm]]
    exact ((Complex.ofRealCLM.hasFDerivAt.comp x hΦR.hasFDerivAt).add
      ((Complex.ofRealCLM.hasFDerivAt.comp x hΦI.hasFDerivAt).const_mul Complex.I)).const_mul _
  have hexp_fd : HasFDerivAt (fun y ↦ Complex.exp (ΦC y)) _ x :=
    (Complex.hasDerivAt_exp (ΦC x)).comp_hasFDerivAt x hΦC_fd
  have hprod := hexp_fd.fun_mul (hu.differentiableAt (by norm_num)).hasFDerivAt
  have hexp_sq : ‖Complex.exp (ΦC x)‖ ^ 2 = Real.exp (2 * Φ_R x / h) := by
    have hre : (ΦC x).re = Φ_R x / h := by
      rw [show ΦC x = ((Φ_R x / h : ℝ) : ℂ) + Complex.I * ((Φ_I x / h : ℝ) : ℂ) by
        simp only [ΦC, Complex.ofReal_div]; ring]; simp
    rw [Complex.norm_exp, hre, ← Real.exp_nat_mul]; congr 1; ring
  have hmm_sq : ‖magMomentum h μ A (fun y ↦ Complex.exp (ΦC y) * u y) x‖ ^ 2 =
      Real.exp (2 * Φ_R x / h) * ∑ j : Fin d, ‖(-Complex.I * (h : ℂ)) *
        fderiv ℝ u x (EuclideanSpace.single j 1) - Complex.I * (gradient Φ_R x j : ℂ) * u x +
          ((gradient Φ_I x j - μ * A x j : ℝ) : ℂ) * u x‖ ^ 2 := by
    rw [norm_sq_magMomentum, ← hexp_sq, Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hterm : (-Complex.I * (h : ℂ)) * fderiv ℝ (fun y ↦ Complex.exp (ΦC y) * u y) x
        (EuclideanSpace.single j 1) - ((μ * A x j : ℝ) : ℂ) * (Complex.exp (ΦC x) * u x) =
        Complex.exp (ΦC x) * ((-Complex.I * (h : ℂ)) * fderiv ℝ u x (EuclideanSpace.single j 1) -
          Complex.I * (gradient Φ_R x j : ℂ) * u x +
          ((gradient Φ_I x j - μ * A x j : ℝ) : ℂ) * u x) := by
      rw [hprod.fderiv]; simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply,
        Complex.ofRealCLM_apply, smul_eq_mul, gradient_apply_eq_fderiv_single Φ_R x j,
        gradient_apply_eq_fderiv_single Φ_I x j]
      push_cast; field_simp [hc]
      linear_combination -(u x * ↑(fderiv ℝ Φ_I x (EuclideanSpace.single j 1))) * Complex.I_sq
    rw [hterm, norm_mul, mul_pow]
  have hgrad_psi : gradient (fun y ↦ Real.exp (2 * Φ_R y / h)) x =
      (2 / h * Real.exp (2 * Φ_R x / h)) • gradient Φ_R x := by
    have hlin : HasFDerivAt (fun y ↦ 2 * Φ_R y / h) ((2 / h) • fderiv ℝ Φ_R x) x := by
      rw [show (fun y ↦ 2 * Φ_R y / h) = fun y ↦ (2 / h) * Φ_R y by ext y; ring]
      exact hΦR.hasFDerivAt.const_mul (2 / h)
    have hcomp : HasFDerivAt (fun y ↦ Real.exp (2 * Φ_R y / h)) _ x :=
      (Real.hasDerivAt_exp _).comp_hasFDerivAt x hlin
    have hfd : fderiv ℝ (fun y ↦ Real.exp (2 * Φ_R y / h)) x =
        (2 / h * Real.exp (2 * Φ_R x / h)) • fderiv ℝ Φ_R x := by
      rw [hcomp.fderiv]; ext v; simp only [smul_apply, smul_eq_mul]; ring
    simp only [gradient, hfd, map_smul]
  have hu2 : u x * starRingEnd ℂ (u x) = ((‖u x‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have hsch_re : (magSchrodingerOp h μ A V u x * starRingEnd ℂ (u x)).re =
      -h ^ 2 * (starRingEnd ℂ (u x) * complexLaplacian u x).re +
        (V x + μ ^ 2 * ‖A x‖ ^ 2) * ‖u x‖ ^ 2 + ∑ j : Fin d, (2 * Complex.I * (h : ℂ) * (μ : ℂ) *
          (A x j : ℂ) * fderiv ℝ u x (EuclideanSpace.single j 1) * starRingEnd ℂ (u x)).re := by
    rw [magSchrodingerOp_eq_expanded h μ V hu hA]; simp only [add_mul, Complex.add_re]
    have h1 : (-((h : ℂ) ^ 2) * complexLaplacian u x * starRingEnd ℂ (u x)).re =
        -h ^ 2 * (starRingEnd ℂ (u x) * complexLaplacian u x).re := by
      rw [← Complex.re_ofReal_mul (-h ^ 2)]; congr 1; push_cast; ring
    have h2 : (2 * Complex.I * (h : ℂ) * (μ : ℂ) * (∑ j : Fin d, (A x j : ℂ) *
        fderiv ℝ u x (EuclideanSpace.single j 1)) * starRingEnd ℂ (u x)).re =
        ∑ j : Fin d, (2 * Complex.I * (h : ℂ) * (μ : ℂ) * (A x j : ℂ) *
          fderiv ℝ u x (EuclideanSpace.single j 1) * starRingEnd ℂ (u x)).re := by
      rw [Finset.mul_sum, Finset.sum_mul, re_finset_sum]
      exact Finset.sum_congr rfl fun j _ ↦ congrArg Complex.re (by ring)
    have h3 : (Complex.I * (h : ℂ) * (μ : ℂ) * (fderivDivergence A x : ℂ) * u x *
        starRingEnd ℂ (u x)).re = 0 := by
      rw [mul_assoc _ (u x), hu2]
      simp only [Complex.mul_re, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im]
      ring
    have h4 : ((μ : ℂ) ^ 2 * (‖A x‖ ^ 2 : ℂ) * u x * starRingEnd ℂ (u x)).re +
        ((V x : ℂ) * u x * starRingEnd ℂ (u x)).re = (V x + μ ^ 2 * ‖A x‖ ^ 2) * ‖u x‖ ^ 2 := by
      rw [mul_assoc _ (u x), mul_assoc _ (u x), hu2]; simp [← Complex.ofReal_pow, Complex.mul_re]
      ring
    rw [h1, h2, h3, add_assoc, h4]; ring
  rw [hmm_sq, hgrad_psi, fderivDivergence_real_conj_mul_fderiv hu, hsch_re, real_inner_smul_left,
    PiLp.inner_apply, PiLp.inner_apply, PiLp.inner_apply, EuclideanSpace.norm_sq_eq,
    EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
  simp only [WithLp.ofLp_toLp, quantumCurrent_apply, RCLike.inner_apply, conj_trivial,
    Real.norm_eq_abs, sq_abs]
  rw [mul_add (h ^ 2), ← mul_assoc (h ^ 2), show h ^ 2 * (2 / h * Real.exp (2 * Φ_R x / h)) =
      Real.exp (2 * Φ_R x / h) * (2 * h) by field_simp [hh],
    mul_left_comm h (Real.exp (2 * Φ_R x / h)), mul_left_comm (h ^ 2) (Real.exp (2 * Φ_R x / h))]
  have hsum := Finset.sum_congr rfl fun j (_ : j ∈ Finset.univ) ↦
    congrArg (Real.exp (2 * Φ_R x / h) * ·) (pointwise_agmon_coord h μ (gradient Φ_R x j)
      (gradient Φ_I x j) (A x j) (u x) (fderiv ℝ u x (EuclideanSpace.single j 1)))
  simp only [sub_mul, add_mul, mul_add, mul_sub, Finset.mul_sum, Finset.sum_mul,
    mul_assoc] at hsum ⊢
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib] at hsum; linear_combination hsum

private lemma continuousOn_fderiv_of_contDiffOn {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] {U : Set E} (hU : IsOpen U)
    {g : E → F} (hg : ContDiffOn ℝ 1 g U) : ContinuousOn (fderiv ℝ g) U := fun x hx ↦
  ((hg.contDiffAt (hU.mem_nhds hx)).fderiv_right (m := 0) (by simp)).continuousAt
    |>.continuousWithinAt

private lemma continuousOn_magSchrodingerOp {d : ℕ} (h μ : ℝ) {U : Set (Euc d)} (hU : IsOpen U)
    {A : Euc d → Euc d} (hA : ContDiffOn ℝ 1 A U) {V : Euc d → ℝ} (hV : ContinuousOn V U)
    {u : Euc d → ℂ} (hu : ContDiffOn ℝ 2 u U) : ContinuousOn (magSchrodingerOp h μ A V u) U := by
  refine ContinuousOn.congr ?_ fun x hx ↦ by
    have hux := hu.contDiffAt (hU.mem_nhds hx)
    rw [magSchrodingerOp_eq_expanded h μ V hux (hA.contDiffAt (hU.mem_nhds hx)),
      complexLaplacian_eq_sum_fderiv hux]
  have hfu := continuousOn_fderiv_of_contDiffOn hU (hu.of_le (by norm_num))
  have hc_s (j : Fin d) : ContinuousOn (fun _ : Euc d ↦ EuclideanSpace.single j (1 : ℝ)) U :=
    continuousOn_const
  have hfd_j (j : Fin d) : ContDiffOn ℝ 1 (fun y ↦ fderiv ℝ u y (EuclideanSpace.single j 1)) U :=
    (IsOpen.contDiffOn_iff hU).mpr fun x hx ↦ ((hu.contDiffAt (hU.mem_nhds hx)).fderiv_right
      (m := 1) (by norm_num)).clm_apply (contDiffAt_const (c := EuclideanSpace.single j (1 : ℝ)))
  have hlap := continuousOn_finsetSum Finset.univ fun j _ ↦
    (continuousOn_fderiv_of_contDiffOn hU (hfd_j j)).clm_apply (hc_s j)
  have hcur := continuousOn_finsetSum Finset.univ fun j _ ↦
    (Complex.continuous_ofReal.comp_continuousOn
      ((EuclideanSpace.proj j).continuous.comp_continuousOn hA.continuousOn)).mul
      (hfu.clm_apply (hc_s j))
  have hdivA : ContinuousOn (fderivDivergence A) U := by
    rw [fderivDivergence_def]; exact continuousOn_finsetSum Finset.univ fun j _ ↦
      (continuousOn_fderiv_of_contDiffOn hU
        ((EuclideanSpace.proj j : Euc d →L[ℝ] ℝ).contDiff.comp_contDiffOn hA)).clm_apply (hc_s j)
  exact ((continuousOn_const.mul hlap).add (continuousOn_const.mul hcur)).add
    (((continuousOn_const.mul (Complex.continuous_ofReal.comp_continuousOn hdivA)).add
      ((continuousOn_const.mul ((Complex.continuous_ofReal.comp_continuousOn
        hA.continuousOn.norm).pow 2)).add
        (Complex.continuous_ofReal.comp_continuousOn hV))).mul hu.continuousOn)

private lemma norm_gradient_le_of_lipschitzOn {d : ℕ} {Ω : Set (Euc d)} (hΩ : IsOpen Ω)
    {K : ℝ≥0} {φ : Euc d → ℝ} (hφ : LipschitzOnWith K φ (closure Ω)) {x : Euc d} (hx : x ∈ Ω) :
    ‖gradient φ x‖ ≤ K := by
  simpa [gradient] using norm_fderiv_le_of_lipschitzOn ℝ
    (Filter.mem_of_superset (hΩ.mem_nhds hx) subset_closure) hφ

private lemma measurable_gradient {d : ℕ} (φ : Euc d → ℝ) : Measurable (gradient φ) :=
  (InnerProductSpace.toDual ℝ (Euc d)).symm.continuous.measurable.comp (measurable_fderiv ℝ φ)

private lemma integrableOn_exp_mul_norm_sq {d : ℕ} {Ω U : Set (Euc d)}
    (hΩ_bdd : Bornology.IsBounded Ω) (hΩU : closure Ω ⊆ U) (h : ℝ) {Φ : Euc d → ℝ}
    (hΦ_cont : ContinuousOn Φ (closure Ω)) {u : Euc d → ℂ} (hu : ContDiffOn ℝ 2 u U) :
    IntegrableOn (fun x ↦ Real.exp (2 * Φ x / h) * ‖u x‖ ^ 2) Ω volume :=
  (((continuousOn_exp_two_mul_div h hΦ_cont).mul
    ((hu.continuousOn.mono hΩU).norm.pow 2)).integrableOn_compact
      (μ := volume) hΩ_bdd.isCompact_closure).mono_set subset_closure

private lemma integrableOn_exp_mul_fn_norm_sq {d : ℕ} {Ω U : Set (Euc d)}
    (hΩ_bdd : Bornology.IsBounded Ω) (hΩU : closure Ω ⊆ U) (h : ℝ) {Φ : Euc d → ℝ}
    (hΦ : ContinuousOn Φ (closure Ω)) {u : Euc d → ℂ} (hu : ContDiffOn ℝ 2 u U) {f : Euc d → ℝ}
    {C : ℝ} (hfm : AEStronglyMeasurable f (volume.restrict Ω))
    (hfb : ∀ᵐ x ∂volume.restrict Ω, ‖f x‖ ≤ C) :
    IntegrableOn (fun x ↦ Real.exp (2 * Φ x / h) * f x * ‖u x‖ ^ 2) Ω volume :=
  ((integrableOn_exp_mul_norm_sq hΩ_bdd hΩU h hΦ hu).bdd_mul (c := C) hfm hfb).congr
    (Eventually.of_forall fun _ ↦ by dsimp only; ring)

private lemma integrableOn_agmon_pot {d : ℕ} {Ω U : Set (Euc d)} (hΩ_open : IsOpen Ω)
    (hΩ_bdd : Bornology.IsBounded Ω) (hΩU : closure Ω ⊆ U) (h μ : ℝ) {A : Euc d → Euc d}
    (hA : ContDiffOn ℝ 1 A U) {V : Euc d → ℝ} (hV : ContinuousOn V U) {K_R K_I : ℝ≥0}
    {Φ_R Φ_I : Euc d → ℝ} (hΦR : LipschitzOnWith K_R Φ_R (closure Ω))
    (hΦI : LipschitzOnWith K_I Φ_I (closure Ω)) {u : Euc d → ℂ} (hu : ContDiffOn ℝ 2 u U) :
    IntegrableOn (fun x ↦ Real.exp (2 * Φ_R x / h) * (V x - ‖gradient Φ_R x‖ ^ 2 -
      ‖gradient Φ_I x‖ ^ 2 + 2 * μ * ⟪gradient Φ_I x, A x⟫_ℝ) * ‖u x‖ ^ 2) Ω volume := by
  obtain ⟨MV, _, hBV⟩ := exists_bound_compact hΩ_bdd.isCompact_closure (hV.mono hΩU)
  obtain ⟨MA, _, hBA⟩ := exists_bound_compact hΩ_bdd.isCompact_closure (hA.continuousOn.mono hΩU)
  have hm_V := (hV.mono (subset_closure.trans hΩU)).aestronglyMeasurable
    (μ := volume) hΩ_open.measurableSet
  have hm_A := (hA.continuousOn.mono (subset_closure.trans hΩU)).aestronglyMeasurable
    (μ := volume) hΩ_open.measurableSet
  have hm_gR := ((measurable_gradient Φ_R).aestronglyMeasurable (μ := volume)).restrict (s := Ω)
  have hm_gI := ((measurable_gradient Φ_I).aestronglyMeasurable (μ := volume)).restrict (s := Ω)
  refine integrableOn_exp_mul_fn_norm_sq hΩ_bdd hΩU h hΦR.continuousOn hu
    (C := MV + (K_R : ℝ) ^ 2 + (K_I : ℝ) ^ 2 + 2 * |μ| * ((K_I : ℝ) * MA))
    (((hm_V.sub (hm_gR.norm.pow 2)).sub (hm_gI.norm.pow 2)).add
      (((continuous_inner (𝕜 := ℝ)).comp_aestronglyMeasurable
        (hm_gI.prodMk hm_A)).const_mul _)) ?_
  filter_upwards [ae_restrict_mem hΩ_open.measurableSet] with x hxΩ
  have hxcl : x ∈ closure Ω := subset_closure hxΩ
  have h3 := norm_gradient_le_of_lipschitzOn hΩ_open hΦR hxΩ
  have h4 := norm_gradient_le_of_lipschitzOn hΩ_open hΦI hxΩ
  have hinner : ‖2 * μ * ⟪gradient Φ_I x, A x⟫_ℝ‖ ≤ 2 * |μ| * ((K_I : ℝ) * MA) := by
    rw [norm_mul, norm_mul, Real.norm_of_nonneg two_pos.le, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left ((norm_inner_le_norm (𝕜 := ℝ) _ _).trans
      (mul_le_mul h4 (hBA x hxcl) (norm_nonneg _) K_I.2)) (by positivity)
  refine (norm_add_le _ _).trans (add_le_add ((norm_sub_le _ _).trans (add_le_add
    ((norm_sub_le _ _).trans (add_le_add (hBV x hxcl) ?_)) ?_)) hinner) <;>
  · rw [Real.norm_of_nonneg (sq_nonneg _)]; gcongr

private lemma integrableOn_agmon_cur {d : ℕ} {Ω U : Set (Euc d)} (hΩ_open : IsOpen Ω)
    (hΩ_bdd : Bornology.IsBounded Ω) (hU : IsOpen U) (hΩU : closure Ω ⊆ U) (h : ℝ)
    {K_R K_I : ℝ≥0} {Φ_R Φ_I : Euc d → ℝ} (hΦR : LipschitzOnWith K_R Φ_R (closure Ω))
    (hΦI : LipschitzOnWith K_I Φ_I (closure Ω)) {u : Euc d → ℂ} (hu : ContDiffOn ℝ 2 u U) :
    IntegrableOn (fun x ↦ Real.exp (2 * Φ_R x / h) * ⟪quantumCurrent u x, gradient Φ_I x⟫_ℝ)
      Ω volume := by
  have hcur_cont : ContinuousOn (quantumCurrent u) U := by
    rw [quantumCurrent_def]
    refine (EuclideanSpace.equiv (Fin d) ℝ).symm.continuous.comp_continuousOn
      (continuousOn_pi.mpr fun j ↦ continuousOn_const.mul (Complex.continuous_im.comp_continuousOn
        (((continuousOn_fderiv_of_contDiffOn hU (hu.of_le (by norm_num))).clm_apply
          (continuousOn_const : ContinuousOn (fun _ ↦ EuclideanSpace.single j (1 : ℝ)) U)).mul
          (Complex.conjCLE.continuous.comp_continuousOn hu.continuousOn))))
  obtain ⟨BJ, hBJ0, hBJ⟩ := exists_bound_compact hΩ_bdd.isCompact_closure (hcur_cont.mono hΩU)
  have hψ_int := ((continuousOn_exp_two_mul_div h hΦR.continuousOn).integrableOn_compact
    (μ := volume) hΩ_bdd.isCompact_closure).mono_set subset_closure
  have hm_J := (hcur_cont.mono (subset_closure.trans hΩU)).aestronglyMeasurable
    (μ := volume) hΩ_open.measurableSet
  have hm_gI := ((measurable_gradient Φ_I).aestronglyMeasurable (μ := volume)).restrict (s := Ω)
  refine hψ_int.mul_bdd (c := BJ * (K_I : ℝ))
    ((continuous_inner (𝕜 := ℝ)).comp_aestronglyMeasurable (hm_J.prodMk hm_gI)) ?_
  filter_upwards [ae_restrict_mem hΩ_open.measurableSet] with x hxΩ
  exact (norm_inner_le_norm (𝕜 := ℝ) _ _).trans (mul_le_mul (hBJ x (subset_closure hxΩ))
    (norm_gradient_le_of_lipschitzOn hΩ_open hΦI hxΩ) (norm_nonneg _) hBJ0)

private lemma integrableOn_agmon_sch_complex {d : ℕ} {Ω U : Set (Euc d)}
    (hΩ_bdd : Bornology.IsBounded Ω) (hU : IsOpen U) (hΩU : closure Ω ⊆ U) (h μ : ℝ)
    {A : Euc d → Euc d} (hA : ContDiffOn ℝ 1 A U) {V : Euc d → ℝ} (hV : ContinuousOn V U)
    {K_R : ℝ≥0} {Φ_R : Euc d → ℝ} (hΦR : LipschitzOnWith K_R Φ_R (closure Ω)) {u : Euc d → ℂ}
    (hu : ContDiffOn ℝ 2 u U) :
    IntegrableOn (fun x ↦ ((Real.exp (2 * Φ_R x / h) : ℝ) : ℂ) *
      magSchrodingerOp h μ A V u x * starRingEnd ℂ (u x)) Ω volume :=
  ((((Complex.continuous_ofReal.comp_continuousOn
    (continuousOn_exp_two_mul_div h hΦR.continuousOn)).mul
    ((continuousOn_magSchrodingerOp h μ hU hA hV hu).mono hΩU)).mul
    (Complex.conjCLE.continuous.comp_continuousOn
      (hu.continuousOn.mono hΩU))).integrableOn_compact
      (μ := volume) hΩ_bdd.isCompact_closure).mono_set subset_closure

private lemma integrableOn_agmon_bdry_complex {d : ℕ} {Ω U : Set (Euc d)} {D : GaussGreenBundle d}
    (hD : IsGaussGreenBoundaryDomain Ω D) (hΩ_bdd : Bornology.IsBounded Ω) (hU : IsOpen U)
    (hΩU : closure Ω ⊆ U) (h : ℝ) {K_R : ℝ≥0} {Φ_R : Euc d → ℝ}
    (hΦR : LipschitzOnWith K_R Φ_R (closure Ω)) {u : Euc d → ℂ} (hu : ContDiffOn ℝ 2 u U) :
    IntegrableOn (fun x ↦ ((Real.exp (2 * Φ_R x / h) : ℝ) : ℂ) *
      starRingEnd ℂ (u x) * fderiv ℝ u x (D.outwardNormal x))
      (frontier Ω) D.boundaryMeasure := by
  rcases isGaussGreenBoundaryDomain_iff.mp hD with ⟨_, _, _, hfin, _, hmeas_ν, hunit_ν, _⟩
  have : IsFiniteMeasure D.boundaryMeasure := hfin
  have hfr_cpt : IsCompact (frontier Ω) :=
    hΩ_bdd.isCompact_closure.of_isClosed_subset isClosed_frontier frontier_subset_closure
  have hψu_int : IntegrableOn (fun x ↦ ((Real.exp (2 * Φ_R x / h) : ℝ) : ℂ) *
      starRingEnd ℂ (u x)) (frontier Ω) D.boundaryMeasure :=
    ((Complex.continuous_ofReal.comp_continuousOn ((continuousOn_exp_two_mul_div h
      hΦR.continuousOn).mono frontier_subset_closure)).mul
      (Complex.conjCLE.continuous.comp_continuousOn
        (hu.continuousOn.mono (frontier_subset_closure.trans hΩU)))).integrableOn_compact hfr_cpt
  have hfd_cont : ContinuousOn (fderiv ℝ u) (frontier Ω) :=
    (continuousOn_fderiv_of_contDiffOn hU (hu.of_le (by norm_num))).mono
      (frontier_subset_closure.trans hΩU)
  obtain ⟨M2, _, hB2⟩ := exists_bound_compact hfr_cpt hfd_cont
  have hm_fd := hfd_cont.aestronglyMeasurable
    (μ := D.boundaryMeasure) isClosed_frontier.measurableSet
  have hm_ν := (hmeas_ν.aestronglyMeasurable (μ := D.boundaryMeasure)).restrict (s := frontier Ω)
  have hm_ev : AEStronglyMeasurable (fun x ↦ fderiv ℝ u x (D.outwardNormal x))
      (D.boundaryMeasure.restrict (frontier Ω)) := by
    rw [show (fun x ↦ fderiv ℝ u x (D.outwardNormal x)) = fun x ↦ ∑ j : Fin d,
        (D.outwardNormal x j : ℝ) • fderiv ℝ u x (EuclideanSpace.single j 1) by
      ext x; conv_lhs => rw [vec_eq_sum_single (D.outwardNormal x), map_sum]
      exact Finset.sum_congr rfl fun j _ ↦ map_smul (fderiv ℝ u x) _ _]
    exact Finset.aestronglyMeasurable_fun_sum Finset.univ fun j _ ↦
      ((EuclideanSpace.proj j : Euc d →L[ℝ] ℝ).continuous.comp_aestronglyMeasurable hm_ν).smul
        ((ContinuousLinearMap.apply ℝ ℂ
          (EuclideanSpace.single j (1 : ℝ))).continuous.comp_aestronglyMeasurable hm_fd)
  refine hψu_int.mul_bdd (c := M2) hm_ev ?_
  filter_upwards [ae_restrict_mem isClosed_frontier.measurableSet] with x hxfr
  exact ((fderiv ℝ u x).le_opNorm _).trans (by rw [hunit_ν x hxfr, mul_one]; exact hB2 x hxfr)

/-- Complex-weight magnetic Agmon identity on a bounded open Gauss--Green domain. -/
theorem agmon_identity_prop1 {d : ℕ} {Ω U : Set (EuclideanSpace ℝ (Fin d))}
    {D : GaussGreenBundle d} (hD : IsGaussGreenBoundaryDomain Ω D) (hΩ_open : IsOpen Ω)
    (hΩ_bdd : Bornology.IsBounded Ω) (hU : IsOpen U) (hΩU : closure Ω ⊆ U)
    {h : ℝ} (hh : h ≠ 0) (μ : ℝ)
    {A : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} (hA : ContDiffOn ℝ 1 A U)
    {V : EuclideanSpace ℝ (Fin d) → ℝ} (hV : ContinuousOn V U)
    {K_R K_I : ℝ≥0} {Φ_R Φ_I : EuclideanSpace ℝ (Fin d) → ℝ}
    (hΦR : LipschitzOnWith K_R Φ_R (closure Ω)) (hΦI : LipschitzOnWith K_I Φ_I (closure Ω))
    {u : EuclideanSpace ℝ (Fin d) → ℂ} (hu : ContDiffOn ℝ 2 u U) :
    (∫ x in Ω, ‖magMomentum h μ A
      (fun y ↦ Complex.exp (((Φ_R y : ℂ) + Complex.I * (Φ_I y : ℂ)) / (h : ℂ)) * u y) x‖ ^ 2) +
    (∫ x in Ω, Real.exp (2 * Φ_R x / h) *
      (V x - ‖gradient Φ_R x‖ ^ 2 - ‖gradient Φ_I x‖ ^ 2 +
        2 * μ * ⟪gradient Φ_I x, A x⟫_ℝ) * ‖u x‖ ^ 2) -
    h * ∫ x in Ω, Real.exp (2 * Φ_R x / h) * ⟪quantumCurrent u x, gradient Φ_I x⟫_ℝ =
    (∫ x in Ω, Real.exp (2 * Φ_R x / h) *
      (magSchrodingerOp h μ A V u x * starRingEnd ℂ (u x)).re) +
    h ^ 2 * ∫ x in frontier Ω, Real.exp (2 * Φ_R x / h) *
      (starRingEnd ℂ (u x) * fderiv ℝ u x (D.outwardNormal x)).re ∂D.boundaryMeasure := by
  let ψ : Euc d → ℝ := fun x ↦ Real.exp (2 * Φ_R x / h)
  let W : Euc d → Euc d := fun x ↦ WithLp.toLp 2
    fun j : Fin d ↦ (starRingEnd ℂ (u x) * fderiv ℝ u x (EuclideanSpace.single j 1)).re
  obtain ⟨_, hψ_lip⟩ := lipschitzOnWith_exp_two_mul_div hΩ_bdd hΦR
  have hW_cd := contDiffOn_real_conj_mul_fderiv hU hu
  have hgg := hD.integral_inner_gradient_add_mul_fderivDivergence
    hΩ_open hΩ_bdd hψ_lip hU hΩU hW_cd
  have hgg_int := integrableOn_inner_gradient_add_mul_fderivDivergence_of_lipschitzOn
    hΩ_open hΩ_bdd hψ_lip hU hΩU hW_cd
  have hpot_int := integrableOn_agmon_pot hΩ_open hΩ_bdd hΩU h μ hA hV hΦR hΦI hu
  have hcur_int := integrableOn_agmon_cur hΩ_open hΩ_bdd hU hΩU h hΦR hΦI hu
  have hsch_int := integrableOn_ofReal_mul_re
    ((integrableOn_agmon_sch_complex hΩ_bdd hU hΩU h μ hA hV hΦR hu).congr
      (Eventually.of_forall fun x ↦ mul_assoc _ _ _))
  obtain ⟨ΦR_ext, hΦR_ext, hΦR_eq⟩ := hΦR.extend_real
  obtain ⟨ΦI_ext, hΦI_ext, hΦI_eq⟩ := hΦI.extend_real
  have hae_eq : ∀ᵐ x ∂(volume.restrict Ω), ‖magMomentum h μ A (fun y ↦ Complex.exp (((Φ_R y : ℂ) +
      Complex.I * (Φ_I y : ℂ)) / (h : ℂ)) * u y) x‖ ^ 2 = ψ x * (magSchrodingerOp h μ A V u x *
      starRingEnd ℂ (u x)).re + h ^ 2 * (⟪gradient ψ x, W x⟫_ℝ + ψ x * fderivDivergence W x) -
      ψ x * (V x - ‖gradient Φ_R x‖ ^ 2 - ‖gradient Φ_I x‖ ^ 2 +
        2 * μ * ⟪gradient Φ_I x, A x⟫_ℝ) * ‖u x‖ ^ 2 +
        h * (ψ x * ⟪quantumCurrent u x, gradient Φ_I x⟫_ℝ) := by
    filter_upwards [ae_restrict_mem hΩ_open.measurableSet,
      ae_restrict_of_ae hΦR_ext.ae_differentiableAt,
      ae_restrict_of_ae hΦI_ext.ae_differentiableAt] with x hxΩ hxR hxI
    linear_combination pointwise_agmon_identity (V := V) hh μ
      (hxR.congr_of_eventuallyEq (eventually_of_mem (hΩ_open.mem_nhds hxΩ) fun _ hy ↦
        hΦR_eq (subset_closure hy)))
      (hxI.congr_of_eventuallyEq (eventually_of_mem (hΩ_open.mem_nhds hxΩ) fun _ hy ↦
        hΦI_eq (subset_closure hy)))
      (hu.contDiffAt (hU.mem_nhds (hΩU (subset_closure hxΩ))))
      (hA.contDiffAt (hU.mem_nhds (hΩU (subset_closure hxΩ))))
  have h12 := hsch_int.fun_add (hgg_int.const_mul (h ^ 2))
  have hbd_eq : ∫ x in frontier Ω, ψ x * ⟪W x, D.outwardNormal x⟫_ℝ ∂D.boundaryMeasure =
      ∫ x in frontier Ω, ψ x *
        (starRingEnd ℂ (u x) * fderiv ℝ u x (D.outwardNormal x)).re ∂D.boundaryMeasure :=
    setIntegral_congr_fun isClosed_frontier.measurableSet fun x _ ↦
      congrArg (ψ x * ·) (inner_real_conj_mul_fderiv u x (D.outwardNormal x))
  rw [integral_congr_ae hae_eq, integral_add (h12.fun_sub hpot_int) (hcur_int.const_mul h),
    integral_sub h12 hpot_int, integral_add hsch_int (hgg_int.const_mul (h ^ 2)),
    integral_const_mul, integral_const_mul, hgg, hbd_eq]; ring

/-- Open-set variant of `agmon_identity_prop1` on $\Omega$ with continuous extension to
$\overline{\Omega}$. -/
theorem agmon_identity_prop1_of_open {d : ℕ} {Ω U : Set (EuclideanSpace ℝ (Fin d))}
    {D : GaussGreenBundle d} (hD : IsGaussGreenBoundaryDomain Ω D) (hΩ_open : IsOpen Ω)
    (hΩ_bdd : Bornology.IsBounded Ω) (hU : IsOpen U) (hΩU : closure Ω ⊆ U)
    {h : ℝ} (hh : h ≠ 0) (μ : ℝ)
    {A : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} (hA : ContDiffOn ℝ 1 A U)
    {V : EuclideanSpace ℝ (Fin d) → ℝ} (hV : ContinuousOn V U)
    {K_R K_I : ℝ≥0} {Φ_R Φ_I : EuclideanSpace ℝ (Fin d) → ℝ}
    (hΦR_lip : LipschitzOnWith K_R Φ_R Ω) (hΦR_cont : ContinuousOn Φ_R (closure Ω))
    (hΦI_lip : LipschitzOnWith K_I Φ_I Ω) (hΦI_cont : ContinuousOn Φ_I (closure Ω))
    {u : EuclideanSpace ℝ (Fin d) → ℂ} (hu : ContDiffOn ℝ 2 u U) :
    (∫ x in Ω, ‖magMomentum h μ A
      (fun y ↦ Complex.exp (((Φ_R y : ℂ) + Complex.I * (Φ_I y : ℂ)) / (h : ℂ)) * u y) x‖ ^ 2) +
    (∫ x in Ω, Real.exp (2 * Φ_R x / h) *
      (V x - ‖gradient Φ_R x‖ ^ 2 - ‖gradient Φ_I x‖ ^ 2 +
        2 * μ * ⟪gradient Φ_I x, A x⟫_ℝ) * ‖u x‖ ^ 2) -
    h * ∫ x in Ω, Real.exp (2 * Φ_R x / h) * ⟪quantumCurrent u x, gradient Φ_I x⟫_ℝ =
    (∫ x in Ω, Real.exp (2 * Φ_R x / h) *
      (magSchrodingerOp h μ A V u x * starRingEnd ℂ (u x)).re) +
    h ^ 2 * ∫ x in frontier Ω, Real.exp (2 * Φ_R x / h) *
      (starRingEnd ℂ (u x) * fderiv ℝ u x (D.outwardNormal x)).re ∂D.boundaryMeasure :=
  agmon_identity_prop1 hD hΩ_open hΩ_bdd hU hΩU hh μ hA hV
    (lipschitzOnWith_closure_of_continuousOn hΦR_lip hΦR_cont)
    (lipschitzOnWith_closure_of_continuousOn hΦI_lip hΦI_cont) hu

/-- Complex-weight magnetic Agmon identity with `.re` taken outside the Bochner integrals. -/
theorem agmon_identity_prop1_re {d : ℕ} {Ω U : Set (EuclideanSpace ℝ (Fin d))}
    {D : GaussGreenBundle d} (hD : IsGaussGreenBoundaryDomain Ω D) (hΩ_open : IsOpen Ω)
    (hΩ_bdd : Bornology.IsBounded Ω) (hU : IsOpen U) (hΩU : closure Ω ⊆ U)
    {h : ℝ} (hh : h ≠ 0) (μ : ℝ)
    {A : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} (hA : ContDiffOn ℝ 1 A U)
    {V : EuclideanSpace ℝ (Fin d) → ℝ} (hV : ContinuousOn V U)
    {K_R K_I : ℝ≥0} {Φ_R Φ_I : EuclideanSpace ℝ (Fin d) → ℝ}
    (hΦR : LipschitzOnWith K_R Φ_R (closure Ω)) (hΦI : LipschitzOnWith K_I Φ_I (closure Ω))
    {u : EuclideanSpace ℝ (Fin d) → ℂ} (hu : ContDiffOn ℝ 2 u U) :
    (∫ x in Ω, ‖magMomentum h μ A
      (fun y ↦ Complex.exp (((Φ_R y : ℂ) + Complex.I * (Φ_I y : ℂ)) / (h : ℂ)) * u y) x‖ ^ 2) +
    (∫ x in Ω, Real.exp (2 * Φ_R x / h) *
      (V x - ‖gradient Φ_R x‖ ^ 2 - ‖gradient Φ_I x‖ ^ 2 +
        2 * μ * ⟪gradient Φ_I x, A x⟫_ℝ) * ‖u x‖ ^ 2) -
    h * ∫ x in Ω, Real.exp (2 * Φ_R x / h) * ⟪quantumCurrent u x, gradient Φ_I x⟫_ℝ =
    (∫ x in Ω, ((Real.exp (2 * Φ_R x / h) : ℝ) : ℂ) *
      magSchrodingerOp h μ A V u x * starRingEnd ℂ (u x)).re +
    h ^ 2 * (∫ x in frontier Ω, ((Real.exp (2 * Φ_R x / h) : ℝ) : ℂ) *
      starRingEnd ℂ (u x) * fderiv ℝ u x (D.outwardNormal x) ∂D.boundaryMeasure).re := by
  have h1 := integral_ofReal_mul_re ((integrableOn_agmon_sch_complex hΩ_bdd hU hΩU h μ hA hV hΦR
    hu).congr (Eventually.of_forall fun x ↦ mul_assoc _ _ _))
  have h2 := integral_ofReal_mul_re ((integrableOn_agmon_bdry_complex hD hΩ_bdd hU hΩU h hΦR
    hu).congr (Eventually.of_forall fun x ↦ mul_assoc _ _ _))
  simp only [← mul_assoc] at h1 h2; rw [h1, h2]
  exact agmon_identity_prop1 hD hΩ_open hΩ_bdd hU hΩU hh μ hA hV hΦR hΦI hu

/-- Smooth bounded domain specialization of `agmon_identity_prop1` in dimension $d \ge 2$. -/
theorem agmon_identity_prop1_smoothDomain {d : ℕ} (hd : 2 ≤ d)
    {Ω U : Set (EuclideanSpace ℝ (Fin d))} (hΩ : TauCeti.PDE.IsSmoothBoundedDomain Ω)
    (hU : IsOpen U) (hΩU : closure Ω ⊆ U) {h : ℝ} (hh : h ≠ 0) (μ : ℝ)
    {A : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} (hA : ContDiffOn ℝ 1 A U)
    {V : EuclideanSpace ℝ (Fin d) → ℝ} (hV : ContinuousOn V U)
    {K_R K_I : ℝ≥0} {Φ_R Φ_I : EuclideanSpace ℝ (Fin d) → ℝ}
    (hΦR : LipschitzOnWith K_R Φ_R (closure Ω)) (hΦI : LipschitzOnWith K_I Φ_I (closure Ω))
    {u : EuclideanSpace ℝ (Fin d) → ℂ} (hu : ContDiffOn ℝ 2 u U) :
    (∫ x in Ω, ‖magMomentum h μ A
      (fun y ↦ Complex.exp (((Φ_R y : ℂ) + Complex.I * (Φ_I y : ℂ)) / (h : ℂ)) * u y) x‖ ^ 2) +
    (∫ x in Ω, Real.exp (2 * Φ_R x / h) *
      (V x - ‖gradient Φ_R x‖ ^ 2 - ‖gradient Φ_I x‖ ^ 2 +
        2 * μ * ⟪gradient Φ_I x, A x⟫_ℝ) * ‖u x‖ ^ 2) -
    h * ∫ x in Ω, Real.exp (2 * Φ_R x / h) * ⟪quantumCurrent u x, gradient Φ_I x⟫_ℝ =
    (∫ x in Ω, Real.exp (2 * Φ_R x / h) *
      (magSchrodingerOp h μ A V u x * starRingEnd ℂ (u x)).re) +
    h ^ 2 * ∫ x in frontier Ω, Real.exp (2 * Φ_R x / h) *
      (starRingEnd ℂ (u x) * fderiv ℝ u x
        (TauCeti.PDE.boundaryOutwardUnitNormal (closure Ω) x)).re
      ∂(TauCeti.PDE.surfaceMeasure Ω) := by
  have hD := isGaussGreenBoundaryDomain_of_isSmoothBoundedDomain hd hΩ
  simpa [smoothBoundedDomainGaussGreenBundle_boundaryMeasure,
    smoothBoundedDomainGaussGreenBundle_outwardNormal] using
    agmon_identity_prop1 hD hΩ.isOpen hΩ.isBounded hU hΩU hh μ hA hV hΦR hΦI hu

end Proposition1

/-! ### 3. Real-Weight Magnetic Agmon Identity -/

section Corollary2

private lemma cexp_real_div_eq {d : ℕ} (Φ : Euc d → ℝ) (h : ℝ) (u : Euc d → ℂ) :
    (fun y ↦ Complex.exp (((Φ y : ℂ) + Complex.I * (((0 : Euc d → ℝ) y : ℂ))) / (h : ℂ)) *
      u y) = fun y ↦ (Real.exp (Φ y / h) : ℂ) * u y := by ext y; simp [Complex.ofReal_exp]

private lemma gradient_zero_eq {d : ℕ} (x : Euc d) :
    gradient (fun _ : Euc d ↦ (0 : ℝ)) x = 0 := by simp [gradient]

/-- Real-weight magnetic Agmon identity obtained by setting $\Phi_I = 0$ in
`agmon_identity_prop1`. -/
theorem agmon_identity_cor2 {d : ℕ} {Ω U : Set (EuclideanSpace ℝ (Fin d))}
    {D : GaussGreenBundle d} (hD : IsGaussGreenBoundaryDomain Ω D) (hΩ_open : IsOpen Ω)
    (hΩ_bdd : Bornology.IsBounded Ω) (hU : IsOpen U) (hΩU : closure Ω ⊆ U)
    {h : ℝ} (hh : h ≠ 0) (μ : ℝ)
    {A : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} (hA : ContDiffOn ℝ 1 A U)
    {V : EuclideanSpace ℝ (Fin d) → ℝ} (hV : ContinuousOn V U)
    {K : ℝ≥0} {Φ : EuclideanSpace ℝ (Fin d) → ℝ} (hΦ : LipschitzOnWith K Φ (closure Ω))
    {u : EuclideanSpace ℝ (Fin d) → ℂ} (hu : ContDiffOn ℝ 2 u U) :
    (∫ x in Ω, ‖magMomentum h μ A (fun y ↦ (Real.exp (Φ y / h) : ℂ) * u y) x‖ ^ 2) +
    (∫ x in Ω, Real.exp (2 * Φ x / h) * (V x - ‖gradient Φ x‖ ^ 2) * ‖u x‖ ^ 2) =
    (∫ x in Ω, Real.exp (2 * Φ x / h) *
      (magSchrodingerOp h μ A V u x * starRingEnd ℂ (u x)).re) +
    h ^ 2 * ∫ x in frontier Ω, Real.exp (2 * Φ x / h) *
      (starRingEnd ℂ (u x) * fderiv ℝ u x (D.outwardNormal x)).re ∂D.boundaryMeasure := by
  simpa [gradient_zero_eq, cexp_real_div_eq] using agmon_identity_prop1 hD hΩ_open hΩ_bdd hU hΩU
    hh μ hA hV hΦ (LipschitzWith.const (0 : ℝ)).lipschitzOnWith hu

/-- Open-set variant of `agmon_identity_cor2` on $\Omega$ with continuous extension to
$\overline{\Omega}$. -/
theorem agmon_identity_cor2_of_open {d : ℕ} {Ω U : Set (EuclideanSpace ℝ (Fin d))}
    {D : GaussGreenBundle d} (hD : IsGaussGreenBoundaryDomain Ω D) (hΩ_open : IsOpen Ω)
    (hΩ_bdd : Bornology.IsBounded Ω) (hU : IsOpen U) (hΩU : closure Ω ⊆ U)
    {h : ℝ} (hh : h ≠ 0) (μ : ℝ)
    {A : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} (hA : ContDiffOn ℝ 1 A U)
    {V : EuclideanSpace ℝ (Fin d) → ℝ} (hV : ContinuousOn V U)
    {K : ℝ≥0} {Φ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hΦ_lip : LipschitzOnWith K Φ Ω) (hΦ_cont : ContinuousOn Φ (closure Ω))
    {u : EuclideanSpace ℝ (Fin d) → ℂ} (hu : ContDiffOn ℝ 2 u U) :
    (∫ x in Ω, ‖magMomentum h μ A (fun y ↦ (Real.exp (Φ y / h) : ℂ) * u y) x‖ ^ 2) +
    (∫ x in Ω, Real.exp (2 * Φ x / h) * (V x - ‖gradient Φ x‖ ^ 2) * ‖u x‖ ^ 2) =
    (∫ x in Ω, Real.exp (2 * Φ x / h) *
      (magSchrodingerOp h μ A V u x * starRingEnd ℂ (u x)).re) +
    h ^ 2 * ∫ x in frontier Ω, Real.exp (2 * Φ x / h) *
      (starRingEnd ℂ (u x) * fderiv ℝ u x (D.outwardNormal x)).re ∂D.boundaryMeasure :=
  agmon_identity_cor2 hD hΩ_open hΩ_bdd hU hΩU hh μ hA hV
    (lipschitzOnWith_closure_of_continuousOn hΦ_lip hΦ_cont) hu

/-- Real-weight magnetic Agmon identity with `.re` taken outside the Bochner integrals. -/
theorem agmon_identity_cor2_re {d : ℕ} {Ω U : Set (EuclideanSpace ℝ (Fin d))}
    {D : GaussGreenBundle d} (hD : IsGaussGreenBoundaryDomain Ω D) (hΩ_open : IsOpen Ω)
    (hΩ_bdd : Bornology.IsBounded Ω) (hU : IsOpen U) (hΩU : closure Ω ⊆ U)
    {h : ℝ} (hh : h ≠ 0) (μ : ℝ)
    {A : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} (hA : ContDiffOn ℝ 1 A U)
    {V : EuclideanSpace ℝ (Fin d) → ℝ} (hV : ContinuousOn V U)
    {K : ℝ≥0} {Φ : EuclideanSpace ℝ (Fin d) → ℝ} (hΦ : LipschitzOnWith K Φ (closure Ω))
    {u : EuclideanSpace ℝ (Fin d) → ℂ} (hu : ContDiffOn ℝ 2 u U) :
    (∫ x in Ω, ‖magMomentum h μ A (fun y ↦ (Real.exp (Φ y / h) : ℂ) * u y) x‖ ^ 2) +
    (∫ x in Ω, Real.exp (2 * Φ x / h) * (V x - ‖gradient Φ x‖ ^ 2) * ‖u x‖ ^ 2) =
    (∫ x in Ω, ((Real.exp (2 * Φ x / h) : ℝ) : ℂ) *
      magSchrodingerOp h μ A V u x * starRingEnd ℂ (u x)).re +
    h ^ 2 * (∫ x in frontier Ω, ((Real.exp (2 * Φ x / h) : ℝ) : ℂ) *
      starRingEnd ℂ (u x) * fderiv ℝ u x (D.outwardNormal x) ∂D.boundaryMeasure).re := by
  simpa [gradient_zero_eq, cexp_real_div_eq] using agmon_identity_prop1_re hD hΩ_open hΩ_bdd hU
    hΩU hh μ hA hV hΦ (LipschitzWith.const (0 : ℝ)).lipschitzOnWith hu

/-- Smooth bounded domain specialization of `agmon_identity_cor2` in dimension $d \ge 2$. -/
theorem agmon_identity_cor2_smoothDomain {d : ℕ} (hd : 2 ≤ d)
    {Ω U : Set (EuclideanSpace ℝ (Fin d))} (hΩ : TauCeti.PDE.IsSmoothBoundedDomain Ω)
    (hU : IsOpen U) (hΩU : closure Ω ⊆ U) {h : ℝ} (hh : h ≠ 0) (μ : ℝ)
    {A : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} (hA : ContDiffOn ℝ 1 A U)
    {V : EuclideanSpace ℝ (Fin d) → ℝ} (hV : ContinuousOn V U)
    {K : ℝ≥0} {Φ : EuclideanSpace ℝ (Fin d) → ℝ} (hΦ : LipschitzOnWith K Φ (closure Ω))
    {u : EuclideanSpace ℝ (Fin d) → ℂ} (hu : ContDiffOn ℝ 2 u U) :
    (∫ x in Ω, ‖magMomentum h μ A (fun y ↦ (Real.exp (Φ y / h) : ℂ) * u y) x‖ ^ 2) +
    (∫ x in Ω, Real.exp (2 * Φ x / h) * (V x - ‖gradient Φ x‖ ^ 2) * ‖u x‖ ^ 2) =
    (∫ x in Ω, Real.exp (2 * Φ x / h) *
      (magSchrodingerOp h μ A V u x * starRingEnd ℂ (u x)).re) +
    h ^ 2 * ∫ x in frontier Ω, Real.exp (2 * Φ x / h) *
      (starRingEnd ℂ (u x) * fderiv ℝ u x
        (TauCeti.PDE.boundaryOutwardUnitNormal (closure Ω) x)).re
      ∂(TauCeti.PDE.surfaceMeasure Ω) := by
  have hD := isGaussGreenBoundaryDomain_of_isSmoothBoundedDomain hd hΩ
  simpa [smoothBoundedDomainGaussGreenBundle_boundaryMeasure,
    smoothBoundedDomainGaussGreenBundle_outwardNormal] using
    agmon_identity_cor2 hD hΩ.isOpen hΩ.isBounded hU hΩU hh μ hA hV hΦ hu

end Corollary2

end Papers.arxiv_2310_08190

end
