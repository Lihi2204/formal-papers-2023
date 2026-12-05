module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Bildhauer, Martin Fuchs,
   "Splitting-type variational problems with asymmetrical growth conditions", arXiv:2301.01072,
   https://arxiv.org/abs/2301.01072. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2301_01072.FirstVariation
public import TauCeti.Analysis.Sobolev.Wkp.Basic

import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Topology.Separation.Regular
import TauCeti.Analysis.Distribution.TestFunction.LineDeriv
import TauCeti.Analysis.Sobolev.W1p.CompactSupport
import TauCeti.Analysis.Sobolev.Wkp.Classical
import TauCeti.Analysis.Sobolev.Wkp.LineDeriv
import TauCeti.Analysis.Sobolev.Wkp.Local.Approximation
import TauCeti.MeasureTheory.Function.Lp.L1Convergence
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Differentiated Euler–Lagrange Equation

Differentiated Euler–Lagrange equation
$\int_V D^2 g(\nabla u)(\nabla \partial_i u, \nabla \psi)\,dx = 0$ for $\psi \in W^{1,2}_0(V)$
on $V \Subset D$ for local minimizers
$u \in W^{1,\infty}_{\mathrm{loc}}(D) \cap W^{2,2}_{\mathrm{loc}}(D)$.

## Main declarations

* `Papers.arxiv_2301_01072.second_variation_eulerLagrange`: differentiated Euler–Lagrange
  equation $\int_V D^2 g(\nabla u(x))(\nabla \partial_i u(x), \nabla \psi(x))\,dx = 0$ for
  $\psi \in W^{1,2}_0(V)$ on $V \Subset D$.

## Source correspondence

* `asymmetrical_splitting.tex` (`arXiv:2301.01072v1`):
  - Section 4 (`\label{proof}`, Lemma `\label{proof lem 1}` setup):
    `second_variation_eulerLagrange`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set TauCeti TopologicalSpace
open scoped ContDiff Distributions ENNReal InnerProductSpace NNReal Topology

namespace Papers.arxiv_2301_01072

/-! ### Differentiated Euler–Lagrange equation on $W^{1,2}_0(V)$ -/

section SecondVariation

private lemma memLp_two_integrable_norm_mul {α E F : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup E] [NormedAddCommGroup F] {f : α → E} {g : α → F}
    (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    Integrable (fun x ↦ ‖f x‖ * ‖g x‖) μ := by
  refine (hf.norm.integrable_sq.add hg.norm.integrable_sq).mono'
    (hf.norm.aestronglyMeasurable.mul hg.norm.aestronglyMeasurable) ?_
  filter_upwards with x
  dsimp only [Pi.add_apply]
  rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))]
  nlinarith [sq_nonneg (‖f x‖ - ‖g x‖)]

private lemma lp_two_integral_norm_mul_le {α E F : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup E] [NormedAddCommGroup F] (f : Lp E 2 μ) (g : Lp F 2 μ) :
    (∫ x, ‖f x‖ * ‖g x‖ ∂μ) ≤ ‖f‖ * ‖g‖ := by
  let f' : Lp ℝ 2 μ := (Lp.memLp f).norm.toLp (fun x ↦ ‖f x‖)
  let g' : Lp ℝ 2 μ := (Lp.memLp g).norm.toLp (fun x ↦ ‖g x‖)
  have hf'_norm : ‖f'‖ = ‖f‖ := by
    rw [Lp.norm_toLp (fun x ↦ ‖f x‖) (Lp.memLp f).norm,
      eLpNorm_norm (f : α → E) (Lp.aestronglyMeasurable f), ← Lp.norm_def]
  have hg'_norm : ‖g'‖ = ‖g‖ := by
    rw [Lp.norm_toLp (fun x ↦ ‖g x‖) (Lp.memLp g).norm,
      eLpNorm_norm (g : α → F) (Lp.aestronglyMeasurable g), ← Lp.norm_def]
  have hint_eq : (∫ x, ‖f x‖ * ‖g x‖ ∂μ) = ⟪f', g'⟫_ℝ := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [(Lp.memLp f).norm.coeFn_toLp, (Lp.memLp g).norm.coeFn_toLp] with x hx1 hx2
    rw [hx1, hx2, RCLike.inner_apply, conj_trivial, mul_comm]
  rw [hint_eq, ← hf'_norm, ← hg'_norm]
  exact (le_abs_self _).trans (abs_real_inner_le_norm f' g')

private lemma second_variation_rhs_limit {n : ℕ}
    {V Wo : Opens (EuclideanSpace ℝ (Fin n))}
    {g_cut : EuclideanSpace ℝ (Fin n) → ℝ} (hg_cut : ContDiff ℝ 2 g_cut)
    {M1_cut : ℝ} (hM1_cut_pos : 0 < M1_cut)
    (hB1_le : ∀ Z : EuclideanSpace ℝ (Fin n), ‖gradient g_cut Z‖ ≤ M1_cut)
    {u_grad : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (ψ_sub : ℕ → 𝓓(V, ℝ))
    (hae_grad_sub : ∀ᵐ x ∂volume.restrict (Wo : Set (EuclideanSpace ℝ (Fin n))),
      Tendsto (fun k ↦ gradient (ψ_sub k : EuclideanSpace ℝ (Fin n) → ℝ) x) atTop
        (𝓝 (u_grad x)))
    (dφi : 𝓓(V, ℝ)) (hdφW : tsupport (dφi : EuclideanSpace ℝ (Fin n) → ℝ) ⊆ Wo)
    (hWc : IsCompact (closure (Wo : Set (EuclideanSpace ℝ (Fin n)))))
    {Mdφ : ℝ}
    (hgraddφ : ∀ x : EuclideanSpace ℝ (Fin n),
      ‖gradient (dφi : EuclideanSpace ℝ (Fin n) → ℝ) x‖ ≤ Mdφ) :
    Tendsto
      (fun k ↦ ∫ x in (V : Set (EuclideanSpace ℝ (Fin n))),
        ⟪gradient g_cut (gradient (ψ_sub k : EuclideanSpace ℝ (Fin n) → ℝ) x),
          gradient (dφi : EuclideanSpace ℝ (Fin n) → ℝ) x⟫_ℝ)
      atTop
      (𝓝 (∫ x in (V : Set (EuclideanSpace ℝ (Fin n))),
        ⟪gradient g_cut (u_grad x), gradient (dφi : EuclideanSpace ℝ (Fin n) → ℝ) x⟫_ℝ)) := by
  let E := EuclideanSpace ℝ (Fin n)
  let Vs : Set E := V
  let Wos : Set E := Wo
  have hrew : ∀ (Gvec : E → E),
      (∫ x in Vs, ⟪Gvec x, gradient (dφi : E → ℝ) x⟫_ℝ) =
      ∫ x in Wos, ⟪Gvec x, gradient (dφi : E → ℝ) x⟫_ℝ := fun Gvec ↦ by
    have h1 : ∀ S : Set E, MeasurableSet S → tsupport (dφi : E → ℝ) ⊆ S →
        (∫ x in S, ⟪Gvec x, gradient (dφi : E → ℝ) x⟫_ℝ) =
        ∫ x in S, (tsupport (dφi : E → ℝ)).indicator
          (fun y ↦ ⟪Gvec y, gradient (dφi : E → ℝ) y⟫_ℝ) x := fun S hS _ ↦ by
      refine setIntegral_congr_fun hS fun x _ ↦ ?_
      by_cases hx : x ∈ tsupport (dφi : E → ℝ)
      · rw [indicator_of_mem hx]
      · rw [indicator_of_notMem hx]
        have hgrad0 : gradient (dφi : E → ℝ) x = 0 :=
          (notMem_tsupport_iff_eventuallyEq.mp hx).gradient_eq.trans
            (gradient_fun_const x (0 : ℝ))
        simp [hgrad0]
    have hW_inter : Wos ∩ tsupport (dφi : E → ℝ) = tsupport (dφi : E → ℝ) :=
      inter_eq_right.mpr hdφW
    rw [h1 Vs V.isOpen.measurableSet dφi.tsupport_subset,
      h1 Wos Wo.isOpen.measurableSet hdφW,
      setIntegral_indicator dφi.hasCompactSupport.measurableSet,
      setIntegral_indicator dφi.hasCompactSupport.measurableSet,
      inter_eq_right.mpr dφi.tsupport_subset, hW_inter]
  have hrew_k :
      (fun k ↦ ∫ x in Vs, ⟪gradient g_cut (gradient (ψ_sub k : E → ℝ) x),
        gradient (dφi : E → ℝ) x⟫_ℝ) =
      fun k ↦ ∫ x in Wos, ⟪gradient g_cut (gradient (ψ_sub k : E → ℝ) x),
        gradient (dφi : E → ℝ) x⟫_ℝ := funext fun k ↦ hrew _
  rw [hrew_k, hrew (fun x ↦ gradient g_cut (u_grad x))]
  refine tendsto_integral_of_dominated_convergence
    (F := fun k x ↦ ⟪gradient g_cut (gradient (ψ_sub k : E → ℝ) x),
      gradient (dφi : E → ℝ) x⟫_ℝ)
    (f := fun x ↦ ⟪gradient g_cut (u_grad x), gradient (dφi : E → ℝ) x⟫_ℝ)
    (fun (_ : E) ↦ M1_cut * Mdφ)
    (fun k ↦ ?_)
    (integrableOn_const (C := M1_cut * Mdφ)
      (hs := (lt_of_le_of_lt (measure_mono subset_closure) (hWc.measure_lt_top (μ := volume))).ne)
      (hC := eNorm_ne_top))
    (fun k ↦ Filter.Eventually.of_forall fun x ↦ ?_) ?_
  · have hcont1 : Continuous (fun x : E ↦
        gradient g_cut (gradient (ψ_sub k : E → ℝ) x)) :=
      ((InnerProductSpace.toDual ℝ E).symm.continuous.comp
        (hg_cut.continuous_fderiv (by norm_num))).comp
        ((InnerProductSpace.toDual ℝ E).symm.continuous.comp
          ((ψ_sub k).contDiff.continuous_fderiv (by norm_num)))
    have hcont2 : Continuous (gradient (dφi : E → ℝ)) :=
      (InnerProductSpace.toDual ℝ E).symm.continuous.comp
        (dφi.contDiff.continuous_fderiv (by norm_num))
    exact hcont1.aestronglyMeasurable.inner hcont2.aestronglyMeasurable
  · exact (abs_real_inner_le_norm _ _).trans
      (mul_le_mul (hB1_le _) (hgraddφ x) (norm_nonneg _) hM1_cut_pos.le)
  · filter_upwards [hae_grad_sub] with x hx_sub
    have hcont_g : Continuous (fun Z : E ↦ gradient g_cut Z) :=
      (InnerProductSpace.toDual ℝ E).symm.continuous.comp (hg_cut.continuous_fderiv (by norm_num))
    exact ((hcont_g.tendsto _).comp hx_sub).inner tendsto_const_nhds

private lemma second_variation_lhs_dct {n : ℕ}
    {V Wo : Opens (EuclideanSpace ℝ (Fin n))} (hWoV : Wo ≤ V)
    {g_cut : EuclideanSpace ℝ (Fin n) → ℝ} (hg_cut : ContDiff ℝ 2 g_cut)
    {M2_cut : ℝ} (hM2_cut_pos : 0 < M2_cut)
    (hB2_le : ∀ Z : EuclideanSpace ℝ (Fin n), ‖fderiv ℝ (fderiv ℝ g_cut) Z‖ ≤ M2_cut)
    (hWc : IsCompact (closure (Wo : Set (EuclideanSpace ℝ (Fin n)))))
    {u_grad : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (ψ_sub : ℕ → 𝓓(V, ℝ))
    (hae_grad_sub : ∀ᵐ x ∂volume.restrict (Wo : Set (EuclideanSpace ℝ (Fin n))),
      Tendsto (fun k ↦ gradient (ψ_sub k : EuclideanSpace ℝ (Fin n) → ℝ) x) atTop
        (𝓝 (u_grad x)))
    (di : W1p volume V 2) (φ : 𝓓(V, ℝ)) {Mφ : ℝ}
    (hgradφ : ∀ x : EuclideanSpace ℝ (Fin n),
      ‖gradient (φ : EuclideanSpace ℝ (Fin n) → ℝ) x‖ ≤ Mφ) :
    Tendsto
      (fun k ↦ ∫ x in (Wo : Set (EuclideanSpace ℝ (Fin n))),
        fderiv ℝ (fderiv ℝ g_cut) (gradient (ψ_sub k : EuclideanSpace ℝ (Fin n) → ℝ) x)
          (W1p.gradient di x) (gradient (φ : EuclideanSpace ℝ (Fin n) → ℝ) x))
      atTop
      (𝓝 (∫ x in (Wo : Set (EuclideanSpace ℝ (Fin n))),
        fderiv ℝ (fderiv ℝ g_cut) (u_grad x) (W1p.gradient di x)
          (gradient (φ : EuclideanSpace ℝ (Fin n) → ℝ) x))) := by
  let E := EuclideanSpace ℝ (Fin n)
  let Wos : Set E := Wo
  have hfin_Wo : IsFiniteMeasure (volume.restrict Wos) :=
    isFiniteMeasure_restrict.2 (lt_of_le_of_lt (measure_mono subset_closure) hWc.measure_lt_top).ne
  have hD2_cut_cont : Continuous (fun Z : E ↦ fderiv ℝ (fderiv ℝ g_cut) Z) :=
    ((contDiff_succ_iff_fderiv (n := (1 : WithTop ℕ∞))).mp hg_cut).2.2.continuous_fderiv one_ne_zero
  have hdi_int_Wos : IntegrableOn (fun x ↦ ‖W1p.gradient di x‖) Wos volume :=
    (((Lp.memLp (W1p.gradient di)).norm).mono_measure
      (Measure.restrict_mono hWoV le_rfl)).integrable Fact.out
  refine tendsto_integral_of_dominated_convergence
    (fun x ↦ M2_cut * ‖W1p.gradient di x‖ * Mφ)
    (fun k ↦ ?_)
    ((hdi_int_Wos.const_mul M2_cut).mul_const Mφ)
    (fun k ↦ Filter.Eventually.of_forall fun x ↦ ?_) ?_
  · have h1 : AEStronglyMeasurable
        (fun x ↦ fderiv ℝ (fderiv ℝ g_cut) (gradient (ψ_sub k : E → ℝ) x)) (volume.restrict Wos) :=
      (hD2_cut_cont.comp ((InnerProductSpace.toDual ℝ E).symm.continuous.comp
        ((ψ_sub k).contDiff.continuous_fderiv (by norm_num)))).aestronglyMeasurable
    have h2 := (continuous_fst.clm_apply continuous_snd).comp_aestronglyMeasurable
      (h1.prodMk ((Lp.aestronglyMeasurable (W1p.gradient di)).mono_measure
        (Measure.restrict_mono hWoV le_rfl)))
    exact (continuous_fst.clm_apply continuous_snd).comp_aestronglyMeasurable
      (h2.prodMk ((InnerProductSpace.toDual ℝ E).symm.continuous.comp
        (φ.contDiff.continuous_fderiv (by norm_num))).aestronglyMeasurable)
  · calc
      ‖fderiv ℝ (fderiv ℝ g_cut) (gradient (ψ_sub k : E → ℝ) x)
          (W1p.gradient di x) (gradient (φ : E → ℝ) x)‖
        ≤ (‖fderiv ℝ (fderiv ℝ g_cut) (gradient (ψ_sub k : E → ℝ) x)‖ *
            ‖W1p.gradient di x‖) * ‖gradient (φ : E → ℝ) x‖ :=
            (ContinuousLinearMap.le_opNorm _ _).trans
              (mul_le_mul_of_nonneg_right (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _))
      _ ≤ M2_cut * ‖W1p.gradient di x‖ * Mφ :=
            mul_le_mul (mul_le_mul_of_nonneg_right (hB2_le _) (norm_nonneg _))
              (hgradφ x) (norm_nonneg _) (mul_nonneg hM2_cut_pos.le (norm_nonneg _))
  · filter_upwards [hae_grad_sub] with x hx_sub
    have hcont_eval : Continuous (fun Z : E ↦
        fderiv ℝ (fderiv ℝ g_cut) Z (W1p.gradient di x) (gradient (φ : E → ℝ) x)) :=
      ((hD2_cut_cont.clm_apply continuous_const).clm_apply continuous_const)
    exact (hcont_eval.tendsto _).comp hx_sub

private lemma second_variation_lhs_diff_zero {n : ℕ}
    {V Wo : Opens (EuclideanSpace ℝ (Fin n))} (hWoV : Wo ≤ V)
    {g_cut : EuclideanSpace ℝ (Fin n) → ℝ} (hg_cut : ContDiff ℝ 2 g_cut)
    {M2_cut : ℝ} (hM2_cut_pos : 0 < M2_cut)
    (hB2_le : ∀ Z : EuclideanSpace ℝ (Fin n), ‖fderiv ℝ (fderiv ℝ g_cut) Z‖ ≤ M2_cut)
    (hWc : IsCompact (closure (Wo : Set (EuclideanSpace ℝ (Fin n)))))
    (i : Fin n) (di : W1p volume V 2) (φ : 𝓓(V, ℝ)) {Mφ : ℝ}
    (hgradφ : ∀ x : EuclideanSpace ℝ (Fin n), ‖gradient (φ : EuclideanSpace ℝ (Fin n) → ℝ) x‖ ≤ Mφ)
    (ψ_sub : ℕ → 𝓓(V, ℝ)) (H_lim : Lp (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) 2
      (volume.restrict (Wo : Set (EuclideanSpace ℝ (Fin n)))))
    (hconv_hess : Tendsto
      (fun k ↦ Wkp.iteratedGradient 1
        (Wkp.restrictL hWoV 2 (Wkp.ofTestFunctionₗ (p := 2) 2 (ψ_sub k))))
      atTop (𝓝 H_lim))
    (h_hess_seq_ae : ∀ k,
      (fun x ↦ Wkp.iteratedGradient 1
        (Wkp.restrictL hWoV 2 (Wkp.ofTestFunctionₗ (mu := volume) (p := 2) 2 (ψ_sub k))) x
        (EuclideanSpace.single i 1)) =ᵐ[
        volume.restrict (Wo : Set (EuclideanSpace ℝ (Fin n)))]
        fun x ↦ fderiv ℝ (gradient (ψ_sub k : EuclideanSpace ℝ (Fin n) → ℝ)) x
          (EuclideanSpace.single i 1))
    (h_hess_lim_ae :
      (fun x ↦ H_lim x (EuclideanSpace.single i 1)) =ᵐ[
        volume.restrict (Wo : Set (EuclideanSpace ℝ (Fin n)))]
        fun x ↦ W1p.gradient di x) :
    Tendsto
      (fun k ↦ ∫ x in (Wo : Set (EuclideanSpace ℝ (Fin n))),
        fderiv ℝ (fderiv ℝ g_cut) (gradient (ψ_sub k : EuclideanSpace ℝ (Fin n) → ℝ) x)
          (fderiv ℝ (gradient (ψ_sub k : EuclideanSpace ℝ (Fin n) → ℝ)) x
            (EuclideanSpace.single i 1) - W1p.gradient di x)
          (gradient (φ : EuclideanSpace ℝ (Fin n) → ℝ) x))
      atTop (𝓝 0) := by
  let E := EuclideanSpace ℝ (Fin n)
  let Wos : Set E := Wo
  let ei : E := EuclideanSpace.single i 1
  have hfin_Wo : IsFiniteMeasure (volume.restrict Wos) :=
    isFiniteMeasure_restrict.2 (lt_of_le_of_lt (measure_mono subset_closure) hWc.measure_lt_top).ne
  have hD2_cut_cont : Continuous (fun Z : E ↦ fderiv ℝ (fderiv ℝ g_cut) Z) :=
    ((contDiff_succ_iff_fderiv (n := (1 : WithTop ℕ∞))).mp hg_cut).2.2.continuous_fderiv one_ne_zero
  let um : ℕ → Wkp volume Wo 2 2 := fun k ↦
    Wkp.restrictL hWoV 2 (Wkp.ofTestFunctionₗ (p := 2) 2 (ψ_sub k))
  have h_norm_tendsto : Tendsto
      (fun k ↦ ‖Wkp.iteratedGradient 1 (um k) - H_lim‖) atTop (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mp (by simpa [sub_self] using hconv_hess.sub_const H_lim)
  refine tendsto_zero_iff_norm_tendsto_zero.mpr (tendsto_of_tendsto_of_tendsto_of_le_of_le
    tendsto_const_nhds
    (by simpa using h_norm_tendsto.const_mul (M2_cut * Mφ * (volume Wos).toReal ^ (1 / 2 : ℝ)))
    (fun _ ↦ norm_nonneg _) (fun k ↦ ?_))
  let HdiffLp : Lp (E →L[ℝ] E) 2 (volume.restrict Wos) :=
    Wkp.iteratedGradient 1 (um k) - H_lim
  have h_hess_diff_ae :
      (fun x ↦ fderiv ℝ (gradient (ψ_sub k : E → ℝ)) x ei - W1p.gradient di x) =ᵐ[
        volume.restrict Wos]
        fun x ↦ HdiffLp x ei := by
    filter_upwards [h_hess_seq_ae k, h_hess_lim_ae,
      Lp.coeFn_sub (Wkp.iteratedGradient 1 (um k)) H_lim] with x hx1 hx2 hx3
    rw [← hx1, ← hx2, hx3, Pi.sub_apply, sub_apply]
  have hMφ0 : 0 ≤ Mφ := (norm_nonneg _).trans (hgradφ 0)
  have hei_norm : ‖ei‖ = 1 := by
    rw [EuclideanSpace.norm_eq, Real.sqrt_eq_one]
    simp [ei]
  have hdom_int : IntegrableOn (fun x ↦ M2_cut * Mφ * ‖HdiffLp x‖) Wos volume :=
    ((Lp.memLp HdiffLp).integrable Fact.out).norm.const_mul (M2_cut * Mφ)
  have hmeas_diff : AEStronglyMeasurable
      (fun x ↦ fderiv ℝ (fderiv ℝ g_cut) (gradient (ψ_sub k : E → ℝ) x)
        (fderiv ℝ (gradient (ψ_sub k : E → ℝ)) x ei - W1p.gradient di x)
        (gradient (φ : E → ℝ) x)) (volume.restrict Wos) := by
    have hgrad_ψ_c1 : ContDiff ℝ 1 (gradient (ψ_sub k : E → ℝ)) :=
      ((InnerProductSpace.toDual ℝ E).symm.contDiff.comp
        ((contDiff_succ_iff_fderiv (n := (1 : WithTop ℕ∞))).mp
          ((ψ_sub k).contDiff.of_le (by decide))).2.2)
    have h1 : AEStronglyMeasurable
        (fun x ↦ fderiv ℝ (fderiv ℝ g_cut) (gradient (ψ_sub k : E → ℝ) x)) (volume.restrict Wos) :=
      (hD2_cut_cont.comp hgrad_ψ_c1.continuous).aestronglyMeasurable
    have h2 := (continuous_fst.clm_apply continuous_snd).comp_aestronglyMeasurable
      (h1.prodMk
        (((hgrad_ψ_c1.continuous_fderiv one_ne_zero).clm_apply
          (continuous_const (y := ei))).aestronglyMeasurable.sub
          ((Lp.aestronglyMeasurable (W1p.gradient di)).mono_measure
            (Measure.restrict_mono hWoV le_rfl))))
    exact (continuous_fst.clm_apply continuous_snd).comp_aestronglyMeasurable
      (h2.prodMk ((InnerProductSpace.toDual ℝ E).symm.continuous.comp
        (φ.contDiff.continuous_fderiv (by norm_num))).aestronglyMeasurable)
  have hpt_le : ∀ᵐ x ∂volume.restrict Wos,
      ‖fderiv ℝ (fderiv ℝ g_cut) (gradient (ψ_sub k : E → ℝ) x)
        (fderiv ℝ (gradient (ψ_sub k : E → ℝ)) x ei - W1p.gradient di x)
        (gradient (φ : E → ℝ) x)‖ ≤ M2_cut * Mφ * ‖HdiffLp x‖ := by
    filter_upwards [h_hess_diff_ae] with x hx
    calc
      ‖fderiv ℝ (fderiv ℝ g_cut) (gradient (ψ_sub k : E → ℝ) x)
          (fderiv ℝ (gradient (ψ_sub k : E → ℝ)) x ei - W1p.gradient di x)
          (gradient (φ : E → ℝ) x)‖
        ≤ (‖fderiv ℝ (fderiv ℝ g_cut) (gradient (ψ_sub k : E → ℝ) x)‖ *
            ‖fderiv ℝ (gradient (ψ_sub k : E → ℝ)) x ei - W1p.gradient di x‖) *
            ‖gradient (φ : E → ℝ) x‖ :=
            (ContinuousLinearMap.le_opNorm _ _).trans
              (mul_le_mul_of_nonneg_right (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _))
      _ ≤ M2_cut * ‖HdiffLp x ei‖ * Mφ := by
            rw [hx]
            exact mul_le_mul (mul_le_mul_of_nonneg_right (hB2_le _) (norm_nonneg _))
              (hgradφ x) (norm_nonneg _) (mul_nonneg hM2_cut_pos.le (norm_nonneg _))
      _ ≤ M2_cut * (‖HdiffLp x‖ * ‖ei‖) * Mφ :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm _ _) hM2_cut_pos.le)
              hMφ0
      _ = M2_cut * Mφ * ‖HdiffLp x‖ := by rw [hei_norm]; ring
  calc
    ‖∫ x in Wos, fderiv ℝ (fderiv ℝ g_cut) (gradient (ψ_sub k : E → ℝ) x)
        (fderiv ℝ (gradient (ψ_sub k : E → ℝ)) x ei - W1p.gradient di x)
        (gradient (φ : E → ℝ) x)‖
      ≤ ∫ x in Wos, ‖fderiv ℝ (fderiv ℝ g_cut) (gradient (ψ_sub k : E → ℝ) x)
          (fderiv ℝ (gradient (ψ_sub k : E → ℝ)) x ei - W1p.gradient di x)
          (gradient (φ : E → ℝ) x)‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ x in Wos, M2_cut * Mφ * ‖HdiffLp x‖ := by
          refine integral_mono_ae (hdom_int.mono' hmeas_diff.norm ?_) hdom_int hpt_le
          filter_upwards [hpt_le] with x hx
          rwa [Real.norm_of_nonneg (norm_nonneg _)]
    _ = M2_cut * Mφ * ∫ x in Wos, ‖HdiffLp x‖ := integral_const_mul _ _
    _ ≤ M2_cut * Mφ * ((volume Wos).toReal ^ (2⁻¹ : ℝ) * ‖HdiffLp‖) := by
          refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg hM2_cut_pos.le hMφ0)
          by_cases hμ : volume.restrict Wos = 0
          · simp only [hμ, integral_zero_measure]; positivity
          · have hcs := lp_two_integral_norm_mul_le
              ((memLp_const (1 : ℝ) (μ := volume.restrict Wos) (p := 2)).toLp
                (fun _ ↦ (1 : ℝ))) HdiffLp
            have hone : ‖(memLp_const (1 : ℝ) (μ := volume.restrict Wos) (p := 2)).toLp
                (fun _ ↦ (1 : ℝ))‖ = (volume Wos).toReal ^ (2⁻¹ : ℝ) := by
              rw [Lp.norm_toLp,
                eLpNorm_const (c := (1 : ℝ)) (p := 2) (μ := volume.restrict Wos) (by norm_num) hμ]
              simp [ENNReal.toReal_rpow]
            have hlhs_eq : (∫ x in Wos, ‖HdiffLp x‖) =
                ∫ x in Wos, ‖(memLp_const (1 : ℝ) (μ := volume.restrict Wos) (p := 2)).toLp
                  (fun _ ↦ (1 : ℝ)) x‖ * ‖HdiffLp x‖ := by
              refine integral_congr_ae ?_
              filter_upwards [(memLp_const (1 : ℝ) (μ := volume.restrict Wos)
                (p := 2)).coeFn_toLp] with x hx
              rw [hx, norm_one, one_mul]
            rw [hlhs_eq, ← hone]
            exact hcs
    _ = M2_cut * Mφ * (volume Wos).toReal ^ (2⁻¹ : ℝ) * ‖HdiffLp‖ := by ring

private lemma second_variation_lhs_split_k {n : ℕ}
    {V Wo : Opens (EuclideanSpace ℝ (Fin n))} (hWoV : Wo ≤ V)
    {g_cut : EuclideanSpace ℝ (Fin n) → ℝ} (hg_cut : ContDiff ℝ 2 g_cut)
    {M2_cut : ℝ} (hM2_cut_pos : 0 < M2_cut)
    (hB2_le : ∀ Z : EuclideanSpace ℝ (Fin n), ‖fderiv ℝ (fderiv ℝ g_cut) Z‖ ≤ M2_cut)
    (hWc : IsCompact (closure (Wo : Set (EuclideanSpace ℝ (Fin n)))))
    (i : Fin n) (di : W1p volume V 2) (φ : 𝓓(V, ℝ)) {Mφ : ℝ}
    (hgradφ : ∀ x : EuclideanSpace ℝ (Fin n),
      ‖gradient (φ : EuclideanSpace ℝ (Fin n) → ℝ) x‖ ≤ Mφ)
    (ψm : 𝓓(V, ℝ)) :
    (∫ x in (Wo : Set (EuclideanSpace ℝ (Fin n))),
      fderiv ℝ (fderiv ℝ g_cut) (gradient (ψm : EuclideanSpace ℝ (Fin n) → ℝ) x)
        (fderiv ℝ (gradient (ψm : EuclideanSpace ℝ (Fin n) → ℝ)) x
          (EuclideanSpace.single i 1) - W1p.gradient di x)
        (gradient (φ : EuclideanSpace ℝ (Fin n) → ℝ) x)) +
    (∫ x in (Wo : Set (EuclideanSpace ℝ (Fin n))),
      fderiv ℝ (fderiv ℝ g_cut) (gradient (ψm : EuclideanSpace ℝ (Fin n) → ℝ) x)
        (W1p.gradient di x) (gradient (φ : EuclideanSpace ℝ (Fin n) → ℝ) x)) =
    ∫ x in (Wo : Set (EuclideanSpace ℝ (Fin n))),
      fderiv ℝ (fderiv ℝ g_cut) (gradient (ψm : EuclideanSpace ℝ (Fin n) → ℝ) x)
        (fderiv ℝ (gradient (ψm : EuclideanSpace ℝ (Fin n) → ℝ)) x
          (EuclideanSpace.single i 1))
        (gradient (φ : EuclideanSpace ℝ (Fin n) → ℝ) x) := by
  let E := EuclideanSpace ℝ (Fin n)
  let Wos : Set E := Wo
  let ei : E := EuclideanSpace.single i 1
  have hD2_cut_cont : Continuous (fun Z : E ↦ fderiv ℝ (fderiv ℝ g_cut) Z) :=
    ((contDiff_succ_iff_fderiv (n := (1 : WithTop ℕ∞))).mp hg_cut).2.2.continuous_fderiv one_ne_zero
  have hfin_Wo : IsFiniteMeasure (volume.restrict Wos) :=
    isFiniteMeasure_restrict.2
      (lt_of_le_of_lt (measure_mono subset_closure) (hWc.measure_lt_top (μ := volume))).ne
  have hdi_int_Wos : IntegrableOn (fun x ↦ ‖W1p.gradient di x‖) Wos volume :=
    (((Lp.memLp (W1p.gradient di)).norm).mono_measure
      (Measure.restrict_mono hWoV le_rfl)).integrable Fact.out
  have hint1 : IntegrableOn
      (fun x ↦ fderiv ℝ (fderiv ℝ g_cut) (gradient (ψm : E → ℝ) x)
        (fderiv ℝ (gradient (ψm : E → ℝ)) x ei - W1p.gradient di x)
        (gradient (φ : E → ℝ) x)) Wos volume := by
    have hgrad_ψ_c1 : ContDiff ℝ 1 (gradient (ψm : E → ℝ)) :=
      ((InnerProductSpace.toDual ℝ E).symm.contDiff.comp
        ((contDiff_succ_iff_fderiv (n := (1 : WithTop ℕ∞))).mp
          (ψm.contDiff.of_le (by decide))).2.2)
    have hhess_cont : Continuous (fun x : E ↦ fderiv ℝ (gradient (ψm : E → ℝ)) x ei) :=
      (hgrad_ψ_c1.continuous_fderiv one_ne_zero).clm_apply continuous_const
    have hmeas : AEStronglyMeasurable
        (fun x ↦ fderiv ℝ (fderiv ℝ g_cut) (gradient (ψm : E → ℝ) x)
          (fderiv ℝ (gradient (ψm : E → ℝ)) x ei - W1p.gradient di x)
          (gradient (φ : E → ℝ) x)) (volume.restrict Wos) := by
      have h1 : AEStronglyMeasurable
          (fun x ↦ fderiv ℝ (fderiv ℝ g_cut) (gradient (ψm : E → ℝ) x)) (volume.restrict Wos) :=
        (hD2_cut_cont.comp hgrad_ψ_c1.continuous).aestronglyMeasurable
      have h2 := (continuous_fst.clm_apply continuous_snd).comp_aestronglyMeasurable
        (h1.prodMk
          (hhess_cont.aestronglyMeasurable.sub
            ((Lp.aestronglyMeasurable (W1p.gradient di)).mono_measure
              (Measure.restrict_mono hWoV le_rfl))))
      exact (continuous_fst.clm_apply continuous_snd).comp_aestronglyMeasurable
        (h2.prodMk ((InnerProductSpace.toDual ℝ E).symm.continuous.comp
          (φ.contDiff.continuous_fderiv (by norm_num))).aestronglyMeasurable)
    have hdom : IntegrableOn
        (fun x ↦ M2_cut * (‖fderiv ℝ (gradient (ψm : E → ℝ)) x ei‖ +
          ‖W1p.gradient di x‖) * Mφ) Wos volume :=
      ((((hhess_cont.norm.continuousOn.integrableOn_compact hWc).mono_set subset_closure).add
        hdi_int_Wos).const_mul M2_cut).mul_const Mφ
    refine hdom.mono' hmeas ?_
    filter_upwards with x
    have h_nonneg1 : 0 ≤ M2_cut *
        ‖fderiv ℝ (gradient (ψm : E → ℝ)) x ei - W1p.gradient di x‖ :=
      mul_nonneg hM2_cut_pos.le (norm_nonneg _)
    calc
      ‖fderiv ℝ (fderiv ℝ g_cut) (gradient (ψm : E → ℝ) x)
          (fderiv ℝ (gradient (ψm : E → ℝ)) x ei - W1p.gradient di x)
          (gradient (φ : E → ℝ) x)‖
        ≤ (‖fderiv ℝ (fderiv ℝ g_cut) (gradient (ψm : E → ℝ) x)‖ *
            ‖fderiv ℝ (gradient (ψm : E → ℝ)) x ei - W1p.gradient di x‖) *
            ‖gradient (φ : E → ℝ) x‖ :=
            (ContinuousLinearMap.le_opNorm _ _).trans
              (mul_le_mul_of_nonneg_right (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _))
      _ ≤ M2_cut * ‖fderiv ℝ (gradient (ψm : E → ℝ)) x ei - W1p.gradient di x‖ * Mφ :=
            mul_le_mul (mul_le_mul_of_nonneg_right (hB2_le _) (norm_nonneg _))
              (hgradφ x) (norm_nonneg _) h_nonneg1
      _ ≤ M2_cut * (‖fderiv ℝ (gradient (ψm : E → ℝ)) x ei‖ + ‖W1p.gradient di x‖) * Mφ :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left (norm_sub_le _ _) hM2_cut_pos.le)
              ((norm_nonneg _).trans (hgradφ 0))
  have hint2 : IntegrableOn
      (fun x ↦ fderiv ℝ (fderiv ℝ g_cut) (gradient (ψm : E → ℝ) x)
        (W1p.gradient di x) (gradient (φ : E → ℝ) x)) Wos volume := by
    have hgrad_ψ_cont : Continuous (gradient (ψm : E → ℝ)) :=
      (InnerProductSpace.toDual ℝ E).symm.continuous.comp
        (ψm.contDiff.continuous_fderiv (by norm_num))
    have hgrad_φ_cont : Continuous (gradient (φ : E → ℝ)) :=
      (InnerProductSpace.toDual ℝ E).symm.continuous.comp
        (φ.contDiff.continuous_fderiv (by norm_num))
    have h1 : AEStronglyMeasurable
        (fun x ↦ fderiv ℝ (fderiv ℝ g_cut) (gradient (ψm : E → ℝ) x)) (volume.restrict Wos) :=
      (hD2_cut_cont.comp hgrad_ψ_cont).aestronglyMeasurable
    have h2 := (continuous_fst.clm_apply continuous_snd).comp_aestronglyMeasurable
      (h1.prodMk ((Lp.aestronglyMeasurable (W1p.gradient di)).mono_measure
        (Measure.restrict_mono hWoV le_rfl)))
    refine ((hdi_int_Wos.const_mul M2_cut).mul_const Mφ).mono'
      ((continuous_fst.clm_apply continuous_snd).comp_aestronglyMeasurable
        (h2.prodMk hgrad_φ_cont.aestronglyMeasurable)) ?_
    filter_upwards with x
    exact ((ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_mul_of_nonneg_right (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _))).trans
      (mul_le_mul (mul_le_mul_of_nonneg_right (hB2_le _) (norm_nonneg _))
        (hgradφ x) (norm_nonneg _) (mul_nonneg hM2_cut_pos.le (norm_nonneg _)))
  rw [← integral_add hint1 hint2]
  refine integral_congr_ae ?_
  filter_upwards with x
  simp [map_sub, ei]

private lemma testFunction_second_variation {n : ℕ}
    {g : EuclideanSpace ℝ (Fin n) → ℝ} (hg : ContDiff ℝ 2 g)
    {D : Opens (EuclideanSpace ℝ (Fin n))} {u : W1p volume D 1}
    (hreg : IsRegularSobolevFun D u) (hmin : IsGeneralLocalMinimizer g D u)
    {V : Opens (EuclideanSpace ℝ (Fin n))}
    (hVD : closure (V : Set (EuclideanSpace ℝ (Fin n))) ⊆ D)
    {u22 : Wkp volume V 2 2}
    (hu22 : Wkp.value 2 u22 =ᵐ[volume.restrict (V : Set (EuclideanSpace ℝ (Fin n)))] W1p.value u)
    (i : Fin n) {di : W1p volume V 2}
    (hdi : HasWeakLineDerivOn volume V (Wkp.value 2 u22) (W1p.value di)
      (EuclideanSpace.single i 1))
    {Mu : ℝ} (hMu0 : 0 ≤ Mu)
    (hgrad_u_bound : ∀ᵐ x ∂volume.restrict (V : Set (EuclideanSpace ℝ (Fin n))),
      ‖W1p.gradient u x‖ ≤ Mu)
    (φ : 𝓓(V, ℝ)) :
    ∫ x in (V : Set (EuclideanSpace ℝ (Fin n))),
      fderiv ℝ (fderiv ℝ g) (W1p.gradient u x) (W1p.gradient di x)
        (W1p.gradient (W1p.ofTestFunctionₗ volume V 2 φ) x) = 0 := by
  let E := EuclideanSpace ℝ (Fin n)
  let Vs : Set E := V
  have hV_sub_D : V ≤ D := subset_closure.trans hVD
  let ei : E := EuclideanSpace.single i 1
  let ρ : ContDiffBump (0 : E) := ⟨Mu + 2, Mu + 3, by positivity, by linarith⟩
  let g_cut : E → ℝ := fun Z ↦ ρ Z * g Z
  have hg_cut : ContDiff ℝ 2 g_cut := (ρ.contDiff (n := 2)).mul hg
  have hg_cut_supp : HasCompactSupport g_cut := ρ.hasCompactSupport.mul_right
  have hg_cut_eq : ∀ Z ∈ Metric.closedBall (0 : E) (Mu + 1),
      gradient g_cut Z = gradient g Z ∧
      fderiv ℝ (fderiv ℝ g_cut) Z = fderiv ℝ (fderiv ℝ g) Z := fun Z hZ ↦ by
    have hev : g_cut =ᶠ[𝓝 Z] g := by
      filter_upwards [Metric.ball_mem_nhds Z zero_lt_one] with Y hY
      have hY' : Y ∈ Metric.closedBall (0 : E) (Mu + 2) := by
        rw [Metric.mem_closedBall, dist_zero_right] at hZ ⊢
        rw [Metric.mem_ball, dist_eq_norm] at hY
        have htri : ‖Y‖ ≤ ‖Y - Z‖ + ‖Z‖ := by
          simpa [sub_add_cancel] using norm_add_le (Y - Z) Z
        linarith
      simp [g_cut, ρ.one_of_mem_closedBall hY']
    exact ⟨hev.gradient_eq, hev.fderiv.fderiv_eq⟩
  let dφi : 𝓓(V, ℝ) := TestFunction.lineDerivCLM ℝ ei φ
  let dφi_D : 𝓓(D, ℝ) :=
    ⟨(dφi : E → ℝ), dφi.contDiff, dφi.hasCompactSupport, dφi.tsupport_subset.trans hV_sub_D⟩
  have hEL : ∫ x in (D : Set E),
      ⟪gradient g (W1p.gradient u x), gradient (dφi_D : E → ℝ) x⟫_ℝ = 0 :=
    eulerLagrange_testFunction hg hreg hmin dφi_D
  have hEL_V : ∫ x in Vs,
      ⟪gradient g_cut (W1p.gradient u x), gradient (dφi : E → ℝ) x⟫_ℝ = 0 := by
    have hEL' : ∫ x in (D : Set E),
        (tsupport (dφi : E → ℝ)).indicator
          (fun y ↦ ⟪gradient g (W1p.gradient u y), gradient (dφi : E → ℝ) y⟫_ℝ) x = 0 := by
      refine (integral_congr_ae ?_).trans hEL
      filter_upwards with x
      by_cases hx : x ∈ tsupport (dφi : E → ℝ)
      · rw [indicator_of_mem hx]; rfl
      · rw [indicator_of_notMem hx]
        have hgrad0 : gradient (dφi_D : E → ℝ) x = 0 :=
          (notMem_tsupport_iff_eventuallyEq.mp hx).gradient_eq.trans
            (gradient_fun_const x (0 : ℝ))
        simp [hgrad0]
    have hV_eq : ∫ x in Vs,
        (tsupport (dφi : E → ℝ)).indicator
          (fun y ↦ ⟪gradient g (W1p.gradient u y), gradient (dφi : E → ℝ) y⟫_ℝ) x =
        ∫ x in Vs,
          ⟪gradient g_cut (W1p.gradient u x), gradient (dφi : E → ℝ) x⟫_ℝ := by
      refine integral_congr_ae ?_
      filter_upwards [hgrad_u_bound] with x hMux
      have hMux' : ‖W1p.gradient u x‖ ≤ Mu := hMux
      by_cases hx : x ∈ tsupport (dφi : E → ℝ)
      · rw [indicator_of_mem hx]
        have hmem : W1p.gradient u x ∈ Metric.closedBall (0 : E) (Mu + 1) := by
          rw [Metric.mem_closedBall, dist_zero_right]; linarith
        rw [(hg_cut_eq _ hmem).1]
      · rw [indicator_of_notMem hx]
        have hgrad0 : gradient (dφi : E → ℝ) x = 0 :=
          (notMem_tsupport_iff_eventuallyEq.mp hx).gradient_eq.trans
            (gradient_fun_const x (0 : ℝ))
        simp [hgrad0]
    rw [← hV_eq, setIntegral_indicator dφi.hasCompactSupport.measurableSet,
      inter_eq_right.mpr dφi.tsupport_subset]
    rw [setIntegral_indicator dφi.hasCompactSupport.measurableSet,
      inter_eq_right.mpr (dφi.tsupport_subset.trans hV_sub_D)] at hEL'
    exact hEL'
  obtain ⟨W, hWo, hφW, hWV, hWc⟩ :=
    exists_open_between_and_isCompact_closure φ.hasCompactSupport V.isOpen φ.tsupport_subset
  let Wo : Opens E := ⟨W, hWo⟩
  let Wos : Set E := Wo
  have hWoV : Wo ≤ V := subset_closure.trans hWV
  obtain ⟨ψ_seq, hψ_conv⟩ :=
    TauCeti.Wkp.exists_testFunction_approximation_restrictL (mu := volume) (p := 2)
      (by norm_num : (2 : ℝ≥0∞) ≠ ⊤) (U := Wo) hWc hWV 2 u22
  have hgrad_u22_eq : W1p.gradient (Wkp.lowerOrder 1 u22) =ᵐ[volume.restrict Vs]
      W1p.gradient u := by
    have hres := W1p.gradient_restrictL_ae (mu := volume) (p := 1) hV_sub_D u
    have hweak : HasWeakFDerivOn volume V (W1p.value (Wkp.lowerOrder 1 u22))
        (fun x ↦ innerSL ℝ (W1p.gradient u x)) := by
      have hv : W1p.value (Wkp.lowerOrder 1 u22) = Wkp.value 2 u22 :=
        Wkp.value_lowerOrder_one u22
      rw [hv]
      exact ((W1p.hasWeakFDerivOn (W1p.restrictL hV_sub_D u)).congr_ae
        ((W1p.value_restrictL_ae hV_sub_D u).trans hu22.symm)).congr_ae_deriv (by
          filter_upwards [hres] with y hy
          rw [hy])
    have hae := (W1p.hasWeakFDerivOn (Wkp.lowerOrder 1 u22)).ae_eq hweak
    filter_upwards [hae] with x hx
    exact (InnerProductSpace.toDual ℝ E).injective (by
      ext y
      simpa [InnerProductSpace.toDual_apply_apply, innerSL_apply_apply] using
        congrArg (fun l : E →L[ℝ] ℝ ↦ l y) hx)
  obtain ⟨di', hdi'_weak, hdi'_hess⟩ :=
    Wkp.exists_hasWeakLineDerivOn_value_and_inner_gradient_ae_eq u22 ei
  have hdi_eq : W1p.value di =ᵐ[volume.restrict Vs] W1p.value di' := hdi.ae_eq hdi'_weak
  have hgrad_di_eq : W1p.gradient di =ᵐ[volume.restrict Vs] W1p.gradient di' := by
    have hweak : HasWeakFDerivOn volume V (W1p.value di)
        (fun x ↦ innerSL ℝ (W1p.gradient di' x)) :=
      (W1p.hasWeakFDerivOn di').congr_ae hdi_eq.symm
    have hae := (W1p.hasWeakFDerivOn di).ae_eq hweak
    filter_upwards [hae] with x hx
    exact (InnerProductSpace.toDual ℝ E).injective (by
      ext y
      simpa [InnerProductSpace.toDual_apply_apply, innerSL_apply_apply] using
        congrArg (fun l : E →L[ℝ] ℝ ↦ l y) hx)
  have hgrad_di_hess : (fun x ↦ W1p.gradient di x) =ᵐ[volume.restrict Vs]
      fun x ↦ Wkp.iteratedGradient 1 u22 x ei := by
    have hall := ae_all_iff.mpr fun j : Fin n ↦
      (hdi'_hess (EuclideanSpace.single j 1)).trans
        (Wkp.inner_iteratedGradient_one_apply_ae_eq u22 (EuclideanSpace.single j 1) ei)
    filter_upwards [hgrad_di_eq, hall] with x h1 h2
    ext k
    have hk := h2 k
    rw [h1]
    simpa [EuclideanSpace.inner_single_right] using hk
  have hD2_cut_cont : Continuous (fun Z : E ↦ fderiv ℝ (fderiv ℝ g_cut) Z) :=
    ((contDiff_succ_iff_fderiv (n := (1 : WithTop ℕ∞))).mp hg_cut).2.2.continuous_fderiv
      one_ne_zero
  have hsmooth_ibp : ∀ ψm : 𝓓(V, ℝ),
      (∫ x in Vs, fderiv ℝ (fderiv ℝ g_cut) (gradient (ψm : E → ℝ) x)
        (fderiv ℝ (gradient (ψm : E → ℝ)) x ei) (gradient (φ : E → ℝ) x)) =
      -(∫ x in Vs, ⟪gradient g_cut (gradient (ψm : E → ℝ) x),
        gradient (dφi : E → ℝ) x⟫_ℝ) := fun ψm ↦
    smooth_second_variation_ibp hg_cut i φ ψm
  obtain ⟨B1, hB1⟩ := (hg_cut_supp.fderiv (𝕜 := ℝ)).exists_bound_of_continuous
    (hg_cut.continuous_fderiv (by norm_num))
  obtain ⟨B2, hB2⟩ :=
    ((hg_cut_supp.fderiv (𝕜 := ℝ)).fderiv (𝕜 := ℝ)).exists_bound_of_continuous hD2_cut_cont
  let M1_cut : ℝ := max B1 1
  let M2_cut : ℝ := max B2 1
  have hM1_cut_pos : 0 < M1_cut := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hM2_cut_pos : 0 < M2_cut := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hB1_le : ∀ Z : E, ‖gradient g_cut Z‖ ≤ M1_cut := fun Z ↦ by
    have hZ : ‖gradient g_cut Z‖ ≤ B1 := by
      rw [← (InnerProductSpace.toDual ℝ E).norm_map, toDual_gradient]
      exact hB1 Z
    exact hZ.trans (le_max_left _ _)
  have hB2_le : ∀ Z : E, ‖fderiv ℝ (fderiv ℝ g_cut) Z‖ ≤ M2_cut := fun Z ↦
    (hB2 Z).trans (le_max_left _ _)
  obtain ⟨Mφ, _, _, hgradφ⟩ :=
    (φ.contDiff.of_le (by simp)).exists_abs_le_and_norm_gradient_le φ.hasCompactSupport
  obtain ⟨Mdφ, _, _, hgraddφ⟩ :=
    (dφi.contDiff.of_le (by simp)).exists_abs_le_and_norm_gradient_le dφi.hasCompactSupport
  have hconv_grad : Tendsto
      (fun m ↦ W1p.gradient (Wkp.lowerOrder 1
        (Wkp.restrictL hWoV 2 (Wkp.ofTestFunctionₗ 2 (ψ_seq m)))))
      atTop (𝓝 (W1p.gradient (Wkp.lowerOrder 1 (Wkp.restrictL hWoV 2 u22)))) := by
    let L1 : Wkp volume Wo 2 2 →L[ℝ] W1p volume Wo 2 := Wkp.lowerOrderL 1
    let L2 : W1p volume Wo 2 →L[ℝ] Lp E 2 (volume.restrict Wos) :=
      W1p.gradientL (mu := volume) (Omega := Wo) (p := 2)
    have hL : ∀ w : Wkp volume Wo 2 2, W1p.gradient (Wkp.lowerOrder 1 w) = (L2.comp L1) w :=
      fun w ↦ by
        rw [ContinuousLinearMap.comp_apply, W1p.gradientL_apply]
        exact congrArg W1p.gradient (Wkp.lowerOrderL_apply 1 w).symm
    simp_rw [hL]
    exact ((L2.comp L1).continuous.tendsto _).comp hψ_conv
  have hconv_hess : Tendsto
      (fun m ↦ Wkp.iteratedGradient 1
        (Wkp.restrictL hWoV 2 (Wkp.ofTestFunctionₗ 2 (ψ_seq m))))
      atTop (𝓝 (Wkp.iteratedGradient 1 (Wkp.restrictL hWoV 2 u22))) := by
    let L : Wkp volume Wo 2 2 →L[ℝ] Lp (E →L[ℝ] E) 2 (volume.restrict Wos) :=
      Wkp.iteratedGradientL (mu := volume) (Omega := Wo) (p := 2) 1
    have hL : ∀ w : Wkp volume Wo 2 2, Wkp.iteratedGradient 1 w = L w :=
      fun w ↦ (Wkp.iteratedGradientL_apply 1 w).symm
    simp_rw [hL]
    exact (L.continuous.tendsto _).comp hψ_conv
  obtain ⟨φ_sub, hφ_mono, hae_grad_sub⟩ :=
    (tendstoInMeasure_of_tendsto_Lp hconv_grad).exists_seq_tendsto_ae
  have hmono_Wo : ae (volume.restrict Wos) ≤ ae (volume.restrict Vs) :=
    ae_mono (Measure.restrict_mono hWoV le_rfl)
  have hgrad_eq_of_val_eq : ∀ a b : W1p volume Wo 2,
      W1p.value a =ᵐ[volume.restrict Wos] W1p.value b →
      W1p.gradient a =ᵐ[volume.restrict Wos] W1p.gradient b := fun a b hab ↦ by
    have hae := (W1p.hasWeakFDerivOn a).ae_eq ((W1p.hasWeakFDerivOn b).congr_ae hab.symm)
    filter_upwards [hae] with x hx
    exact (InnerProductSpace.toDual ℝ E).injective (by
      ext y
      simpa [InnerProductSpace.toDual_apply_apply, innerSL_apply_apply] using
        congrArg (fun l : E →L[ℝ] ℝ ↦ l y) hx)
  have h_seq_val_ae : ∀ m,
      (Wkp.value 2 (Wkp.restrictL hWoV 2 (Wkp.ofTestFunctionₗ (p := 2) 2 (ψ_seq m))) : E → ℝ) =ᵐ[
        volume.restrict Wos] (ψ_seq m : E → ℝ) := fun m ↦ by
    rw [Wkp.value_restrictL (mu := volume), Wkp.value_ofTestFunctionₗ]
    let htf : Lp ℝ (2 : ℝ≥0∞) (volume.restrict Vs) :=
      testFunctionLp (mu := volume) (2 : ℝ≥0∞) (ψ_seq m)
    filter_upwards [Lp.coeFn_LpToLpOfMeasureLeSMul (c := (1 : ℝ≥0∞)) (by simp)
      (by simpa using Measure.restrict_mono hWoV le_rfl) htf,
      (testFunctionLp_apply_ae (mu := volume) (2 : ℝ≥0∞) (ψ_seq m)).filter_mono hmono_Wo]
      with x hx1 hx2
    rw [hx1, hx2]
  have h_grad_seq_ae : ∀ m,
      (W1p.gradient (Wkp.lowerOrder 1
        (Wkp.restrictL hWoV 2 (Wkp.ofTestFunctionₗ 2 (ψ_seq m)))) : E → E) =ᵐ[volume.restrict Wos]
        fun x ↦ gradient (ψ_seq m : E → ℝ) x := fun m ↦ by
    let u1 : W1p volume V 2 := W1p.ofTestFunctionₗ volume V 2 (ψ_seq m)
    let um : Wkp volume Wo 2 2 :=
      Wkp.restrictL hWoV 2 (Wkp.ofTestFunctionₗ (p := 2) 2 (ψ_seq m))
    have hlo : W1p.value (Wkp.lowerOrder 1 um) = Wkp.value 2 um :=
      Wkp.value_lowerOrder_one um
    have hval1 : W1p.value (Wkp.lowerOrder 1 um) =ᵐ[volume.restrict Wos]
        W1p.value (W1p.restrictL hWoV u1) := by
      rw [hlo]
      filter_upwards [h_seq_val_ae m,
        W1p.value_restrictL_ae (mu := volume) (p := 2) hWoV u1,
        (testFunctionLp_apply_ae (mu := volume) 2 (ψ_seq m)).filter_mono hmono_Wo]
        with x hx1 hx2 hx3
      rw [hx1, hx2]
      dsimp only [u1]
      rw [W1p.value_ofTestFunctionₗ (ψ_seq m), hx3]
    filter_upwards [hgrad_eq_of_val_eq (Wkp.lowerOrder 1 um) (W1p.restrictL hWoV u1) hval1,
      W1p.gradient_restrictL_ae (mu := volume) (p := 2) hWoV u1,
      (gradientTestFunctionLp_apply_ae (mu := volume) 2 (ψ_seq m)).filter_mono hmono_Wo]
      with x hx1 hx2 hx3
    rw [hx1, hx2]
    dsimp only [u1]
    rw [W1p.gradient_ofTestFunctionₗ (ψ_seq m), hx3]
  have h_grad_lim_ae :
      (W1p.gradient (Wkp.lowerOrder 1 (Wkp.restrictL hWoV 2 u22)) : E → E) =ᵐ[volume.restrict Wos]
        fun x ↦ W1p.gradient u x := by
    let u1 : W1p volume V 2 := Wkp.lowerOrder 1 u22
    have hval1 : W1p.value (Wkp.lowerOrder 1 (Wkp.restrictL hWoV 2 u22)) =ᵐ[volume.restrict Wos]
        W1p.value (W1p.restrictL hWoV u1) := by
      rw [Wkp.value_lowerOrder_one (Wkp.restrictL hWoV 2 u22),
        Wkp.value_restrictL (mu := volume), W1p.value_restrictL,
        Wkp.value_lowerOrder_one u22]
    filter_upwards [hgrad_eq_of_val_eq _ _ hval1,
      W1p.gradient_restrictL_ae (mu := volume) (p := 2) hWoV u1,
      hgrad_u22_eq.filter_mono hmono_Wo] with x hx1 hx2 hx3
    rw [hx1, hx2, hx3]
  have h_hess_seq_ae : ∀ m,
      (fun x ↦ Wkp.iteratedGradient 1
        (Wkp.restrictL hWoV 2 (Wkp.ofTestFunctionₗ 2 (ψ_seq m))) x ei) =ᵐ[volume.restrict Wos]
        fun x ↦ fderiv ℝ (gradient (ψ_seq m : E → ℝ)) x ei := fun m ↦ by
    have h1 := Wkp.iteratedGradient_ae_eq_of_contDiffOn (mu := volume) (Omega := Wo)
      (p := 2) 1 (Wkp.restrictL hWoV 2 (Wkp.ofTestFunctionₗ 2 (ψ_seq m)))
      ((ψ_seq m).contDiff.of_le (by simp) |>.contDiffOn) (h_seq_val_ae m)
    filter_upwards [h1] with x hx
    rw [hx]
    simp [TauCeti.iteratedGradientChain_succ, TauCeti.iteratedGradientChain_zero]
  have h_hess_lim_ae :
      (fun x ↦ Wkp.iteratedGradient 1 (Wkp.restrictL hWoV 2 u22) x ei) =ᵐ[volume.restrict Wos]
        fun x ↦ W1p.gradient di x := by
    have h1 := Wkp.iteratedGradient_restrictL_ae (mu := volume) (p := 2) hWoV 1 u22
    filter_upwards [h1, hgrad_di_hess.filter_mono hmono_Wo] with x hx1 hx2
    rw [hx1, hx2]
  have hdφW : tsupport (dφi : E → ℝ) ⊆ W := by
    refine (closure_minimal (fun x hx ↦ ?_) (isClosed_tsupport (φ : E → ℝ))).trans hφW
    by_contra hx_not
    have hev : (φ : E → ℝ) =ᶠ[𝓝 x] 0 := notMem_tsupport_iff_eventuallyEq.mp hx_not
    have hd0 : lineDeriv ℝ (φ : E → ℝ) x ei = 0 := by simp [hev.lineDeriv_eq]
    exact hx (by simpa [dφi, TestFunction.coe_lineDerivCLM] using hd0)
  have hae_sub_lim : ∀ᵐ x ∂volume.restrict Wos,
      Tendsto (fun k ↦ gradient (ψ_seq (φ_sub k) : E → ℝ) x) atTop (𝓝 (W1p.gradient u x)) := by
    have hae_all := ae_all_iff.mpr fun k ↦ h_grad_seq_ae (φ_sub k)
    filter_upwards [hae_grad_sub, hae_all, h_grad_lim_ae] with x hx_sub hx_seq hx_lim
    rw [← hx_lim]
    exact hx_sub.congr fun k ↦ hx_seq k
  have hlim_rhs : Tendsto
      (fun k ↦ ∫ x in Vs, ⟪gradient g_cut (gradient (ψ_seq (φ_sub k) : E → ℝ) x),
        gradient (dφi : E → ℝ) x⟫_ℝ)
      atTop (𝓝 (∫ x in Vs, ⟪gradient g_cut (W1p.gradient u x),
        gradient (dφi : E → ℝ) x⟫_ℝ)) :=
    second_variation_rhs_limit hg_cut hM1_cut_pos hB1_le (fun k ↦ ψ_seq (φ_sub k))
      hae_sub_lim dφi hdφW hWc hgraddφ
  have hlim_lhs : Tendsto
      (fun k ↦ ∫ x in Vs, fderiv ℝ (fderiv ℝ g_cut) (gradient (ψ_seq (φ_sub k) : E → ℝ) x)
        (fderiv ℝ (gradient (ψ_seq (φ_sub k) : E → ℝ)) x ei) (gradient (φ : E → ℝ) x))
      atTop (𝓝 (∫ x in Vs, fderiv ℝ (fderiv ℝ g) (W1p.gradient u x)
        (W1p.gradient di x) (gradient (φ : E → ℝ) x))) := by
    have hrew : ∀ (Bmap : E → E →L[ℝ] E →L[ℝ] ℝ) (Hvec : E → E),
        (∫ x in Vs, Bmap x (Hvec x) (gradient (φ : E → ℝ) x)) =
        ∫ x in Wos, Bmap x (Hvec x) (gradient (φ : E → ℝ) x) := fun Bmap Hvec ↦ by
      have h1 : ∀ S : Set E, MeasurableSet S → tsupport (φ : E → ℝ) ⊆ S →
          (∫ x in S, Bmap x (Hvec x) (gradient (φ : E → ℝ) x)) =
          ∫ x in S, (tsupport (φ : E → ℝ)).indicator
            (fun y ↦ Bmap y (Hvec y) (gradient (φ : E → ℝ) y)) x := fun S hS _ ↦ by
        refine setIntegral_congr_fun hS fun x _ ↦ ?_
        by_cases hx : x ∈ tsupport (φ : E → ℝ)
        · rw [indicator_of_mem hx]
        · rw [indicator_of_notMem hx]
          have hgrad0 : gradient (φ : E → ℝ) x = 0 :=
            (notMem_tsupport_iff_eventuallyEq.mp hx).gradient_eq.trans
              (gradient_fun_const x (0 : ℝ))
          simp [hgrad0]
      have hW_inter : Wos ∩ tsupport (φ : E → ℝ) = tsupport (φ : E → ℝ) :=
        inter_eq_right.mpr hφW
      rw [h1 Vs V.isOpen.measurableSet φ.tsupport_subset,
        h1 Wos Wo.isOpen.measurableSet hφW,
        setIntegral_indicator φ.hasCompactSupport.measurableSet,
        setIntegral_indicator φ.hasCompactSupport.measurableSet,
        inter_eq_right.mpr φ.tsupport_subset, hW_inter]
    simp_rw [hrew]
    have hlim_eq : (∫ x in Wos, fderiv ℝ (fderiv ℝ g) (W1p.gradient u x)
          (W1p.gradient di x) (gradient (φ : E → ℝ) x)) =
        ∫ x in Wos, fderiv ℝ (fderiv ℝ g_cut) (W1p.gradient u x)
          (W1p.gradient di x) (gradient (φ : E → ℝ) x) := by
      refine integral_congr_ae ?_
      filter_upwards [hgrad_u_bound.filter_mono hmono_Wo] with x hMux
      have hMux' : ‖W1p.gradient u x‖ ≤ Mu := hMux
      have hmem : W1p.gradient u x ∈ Metric.closedBall (0 : E) (Mu + 1) := by
        rw [Metric.mem_closedBall, dist_zero_right]; linarith
      rw [(hg_cut_eq _ hmem).2]
    rw [hlim_eq]
    have h_dct := second_variation_lhs_dct hWoV hg_cut hM2_cut_pos hB2_le hWc
      (fun k ↦ ψ_seq (φ_sub k)) hae_sub_lim di φ hgradφ
    have h_diff_zero := second_variation_lhs_diff_zero hWoV hg_cut hM2_cut_pos hB2_le hWc i di φ
      hgradφ (fun k ↦ ψ_seq (φ_sub k)) (Wkp.iteratedGradient 1 (Wkp.restrictL hWoV 2 u22))
      (hconv_hess.comp hφ_mono.tendsto_atTop) (fun k ↦ h_hess_seq_ae (φ_sub k)) h_hess_lim_ae
    have hsum := h_diff_zero.add h_dct
    rw [zero_add] at hsum
    exact hsum.congr fun k ↦
      second_variation_lhs_split_k hWoV hg_cut hM2_cut_pos hB2_le hWc i di φ hgradφ
        (ψ_seq (φ_sub k))
  have hlim_rhs0 : Tendsto
      (fun k ↦ ∫ x in Vs, ⟪gradient g_cut (gradient (ψ_seq (φ_sub k) : E → ℝ) x),
        gradient (dφi : E → ℝ) x⟫_ℝ)
      atTop (𝓝 0) := hEL_V ▸ hlim_rhs
  have hlim_lhs0 : Tendsto
      (fun k ↦ ∫ x in Vs, fderiv ℝ (fderiv ℝ g_cut) (gradient (ψ_seq (φ_sub k) : E → ℝ) x)
        (fderiv ℝ (gradient (ψ_seq (φ_sub k) : E → ℝ)) x ei) (gradient (φ : E → ℝ) x))
      atTop (𝓝 0) := by
    simpa [hsmooth_ibp] using hlim_rhs0.neg
  have heq_zero := tendsto_nhds_unique hlim_lhs hlim_lhs0
  change (∫ x in Vs, fderiv ℝ (fderiv ℝ g) (W1p.gradient u x) (W1p.gradient di x)
    (W1p.gradient (W1p.ofTestFunctionₗ volume V 2 φ) x)) = 0
  have hae_φ : (fun x ↦ fderiv ℝ (fderiv ℝ g) (W1p.gradient u x) (W1p.gradient di x)
        (W1p.gradient (W1p.ofTestFunctionₗ volume V 2 φ) x)) =ᵐ[volume.restrict Vs]
      fun x ↦ fderiv ℝ (fderiv ℝ g) (W1p.gradient u x) (W1p.gradient di x)
        (gradient (φ : E → ℝ) x) := by
    filter_upwards [gradientTestFunctionLp_apply_ae (mu := volume) 2 φ] with x hx
    rw [W1p.gradient_ofTestFunctionₗ, hx]
  rw [integral_congr_ae hae_φ]
  exact heq_zero

/-- **Differentiated Euler–Lagrange equation.** On any open subset $V$ with
$\overline{V} \subseteq D$, for every $i \in \{1, \dots, n\}$ and every $\psi \in W^{1,2}_0(V)$,
$\int_V D^2 g(\nabla u(x))(\nabla \partial_i u(x), \nabla \psi(x))\,dx = 0$. -/
theorem second_variation_eulerLagrange {n : ℕ}
    {g : EuclideanSpace ℝ (Fin n) → ℝ} (hg : ContDiff ℝ 2 g)
    {D : Opens (EuclideanSpace ℝ (Fin n))} {u : W1p volume D 1}
    (hreg : IsRegularSobolevFun D u) (hmin : IsGeneralLocalMinimizer g D u)
    {V : Opens (EuclideanSpace ℝ (Fin n))}
    (hVD : closure (V : Set (EuclideanSpace ℝ (Fin n))) ⊆ D)
    {u22 : Wkp volume V 2 2}
    (hu22 : Wkp.value 2 u22 =ᵐ[volume.restrict (V : Set (EuclideanSpace ℝ (Fin n)))] W1p.value u)
    (i : Fin n) {di : W1p volume V 2}
    (hdi : HasWeakLineDerivOn volume V (Wkp.value 2 u22) (W1p.value di)
      (EuclideanSpace.single i 1))
    {ψ : W1p volume V 2} (hψ : ψ ∈ w1p0Submodule volume V 2) :
    ∫ x in (V : Set (EuclideanSpace ℝ (Fin n))),
      fderiv ℝ (fderiv ℝ g) (W1p.gradient u x) (W1p.gradient di x) (W1p.gradient ψ x) = 0 := by
  let E := EuclideanSpace ℝ (Fin n)
  let Vs : Set E := V
  have hV_sub_D : V ≤ D := subset_closure.trans hVD
  obtain ⟨Mu, hMu0, hgrad_u_bound⟩ := hreg.exists_grad_bound_of_closure_subset hVD
  have hD2_cont : Continuous (fun Z : E ↦ fderiv ℝ (fderiv ℝ g) Z) :=
    ((contDiff_succ_iff_fderiv (n := (1 : WithTop ℕ∞))).mp hg).2.2.continuous_fderiv one_ne_zero
  obtain ⟨LD2, hLD2⟩ := (isCompact_closedBall (0 : E) Mu).exists_bound_of_continuousOn
    hD2_cont.continuousOn
  let M2 : ℝ := max LD2 1
  have hM2 : 0 < M2 := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hD2_bound : ∀ᵐ x ∂volume.restrict Vs, ‖fderiv ℝ (fderiv ℝ g) (W1p.gradient u x)‖ ≤ M2 := by
    filter_upwards [hgrad_u_bound] with x hx
    exact (hLD2 _ (by simpa [Metric.mem_closedBall, dist_zero_right] using hx)).trans
      (le_max_left _ _)
  have h_integrable : ∀ w : W1p volume V 2, IntegrableOn
      (fun x ↦ fderiv ℝ (fderiv ℝ g) (W1p.gradient u x)
        (W1p.gradient di x) (W1p.gradient w x)) Vs volume := fun w ↦ by
    have hmeas : AEStronglyMeasurable
        (fun x ↦ fderiv ℝ (fderiv ℝ g) (W1p.gradient u x)
          (W1p.gradient di x) (W1p.gradient w x)) (volume.restrict Vs) := by
      have h1 := hD2_cont.comp_aestronglyMeasurable
        ((Lp.aestronglyMeasurable (W1p.gradient u)).mono_measure
          (Measure.restrict_mono hV_sub_D le_rfl))
      have h2 := (continuous_fst.clm_apply continuous_snd).comp_aestronglyMeasurable
        (h1.prodMk (Lp.aestronglyMeasurable (W1p.gradient di)))
      exact (continuous_fst.clm_apply continuous_snd).comp_aestronglyMeasurable
        (h2.prodMk (Lp.aestronglyMeasurable (W1p.gradient w)))
    have hdom : IntegrableOn (fun x ↦ M2 * (‖W1p.gradient di x‖ * ‖W1p.gradient w x‖))
        Vs volume :=
      (memLp_two_integrable_norm_mul (Lp.memLp (W1p.gradient di))
        (Lp.memLp (W1p.gradient w))).const_mul M2
    refine hdom.mono' hmeas ?_
    filter_upwards [hD2_bound] with x hx
    calc
      ‖fderiv ℝ (fderiv ℝ g) (W1p.gradient u x) (W1p.gradient di x) (W1p.gradient w x)‖
        ≤ (‖fderiv ℝ (fderiv ℝ g) (W1p.gradient u x)‖ * ‖W1p.gradient di x‖) *
            ‖W1p.gradient w x‖ :=
            (ContinuousLinearMap.le_opNorm _ _).trans
              (mul_le_mul_of_nonneg_right (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _))
      _ = ‖fderiv ℝ (fderiv ℝ g) (W1p.gradient u x)‖ *
            (‖W1p.gradient di x‖ * ‖W1p.gradient w x‖) := by ring
      _ ≤ M2 * (‖W1p.gradient di x‖ * ‖W1p.gradient w x‖) :=
            mul_le_mul_of_nonneg_right hx (mul_nonneg (norm_nonneg _) (norm_nonneg _))
  let L_add : W1p volume V 2 →+ ℝ :=
    { toFun := fun w ↦ ∫ x in Vs,
        fderiv ℝ (fderiv ℝ g) (W1p.gradient u x) (W1p.gradient di x) (W1p.gradient w x)
      map_zero' := by
        have h0 : W1p.gradient (0 : W1p volume V 2) = 0 := by
          simp only [← W1p.gradientL_apply, map_zero]
        have hae : (fun x ↦ fderiv ℝ (fderiv ℝ g) (W1p.gradient u x)
              (W1p.gradient di x) (W1p.gradient (0 : W1p volume V 2) x)) =ᵐ[volume.restrict Vs]
            fun _ ↦ (0 : ℝ) := by
          rw [h0]
          filter_upwards [Lp.coeFn_zero E 2 (volume.restrict Vs)] with x hx
          rw [hx, Pi.zero_apply, map_zero]
        rw [integral_congr_ae hae, integral_zero]
      map_add' := fun w₁ w₂ ↦ by
        have hlin : W1p.gradient (w₁ + w₂) = W1p.gradient w₁ + W1p.gradient w₂ := by
          simp only [← W1p.gradientL_apply, map_add]
        have hae : (fun x ↦ fderiv ℝ (fderiv ℝ g) (W1p.gradient u x)
              (W1p.gradient di x) (W1p.gradient (w₁ + w₂) x)) =ᵐ[volume.restrict Vs]
            fun x ↦ fderiv ℝ (fderiv ℝ g) (W1p.gradient u x)
              (W1p.gradient di x) (W1p.gradient w₁ x) +
              fderiv ℝ (fderiv ℝ g) (W1p.gradient u x)
              (W1p.gradient di x) (W1p.gradient w₂ x) := by
          rw [hlin]
          filter_upwards [Lp.coeFn_add (μ := volume.restrict Vs)
            (W1p.gradient w₁) (W1p.gradient w₂)] with x hx
          rw [hx, Pi.add_apply, map_add]
        rw [integral_congr_ae hae, integral_add (h_integrable w₁) (h_integrable w₂)] }
  let L_func : W1p volume V 2 →L[ℝ] ℝ :=
    { toAddHom := L_add.toAddHom
      map_smul' := fun c w ↦ by
        change (∫ x in Vs, fderiv ℝ (fderiv ℝ g) (W1p.gradient u x)
          (W1p.gradient di x) (W1p.gradient (c • w) x)) =
          (RingHom.id ℝ) c • ∫ x in Vs, fderiv ℝ (fderiv ℝ g) (W1p.gradient u x)
            (W1p.gradient di x) (W1p.gradient w x)
        have hlin : W1p.gradient (c • w) = c • W1p.gradient w := by
          simp only [← W1p.gradientL_apply, map_smul]
        have hae : (fun x ↦ fderiv ℝ (fderiv ℝ g) (W1p.gradient u x)
              (W1p.gradient di x) (W1p.gradient (c • w) x)) =ᵐ[volume.restrict Vs]
            fun x ↦ c • fderiv ℝ (fderiv ℝ g) (W1p.gradient u x)
              (W1p.gradient di x) (W1p.gradient w x) := by
          rw [hlin]
          filter_upwards [Lp.coeFn_smul (μ := volume.restrict Vs) c (W1p.gradient w)] with x hx
          rw [hx, Pi.smul_apply, map_smul]
        rw [integral_congr_ae hae, integral_smul, RingHom.id_apply]
      cont := by
        refine AddMonoidHomClass.continuous_of_bound L_add (M2 * ‖W1p.gradient di‖) fun w ↦ ?_
        change ‖∫ x in Vs, fderiv ℝ (fderiv ℝ g) (W1p.gradient u x)
          (W1p.gradient di x) (W1p.gradient w x)‖ ≤ (M2 * ‖W1p.gradient di‖) * ‖w‖
        calc
          ‖∫ x in Vs, fderiv ℝ (fderiv ℝ g) (W1p.gradient u x)
              (W1p.gradient di x) (W1p.gradient w x)‖
            ≤ ∫ x in Vs, ‖fderiv ℝ (fderiv ℝ g) (W1p.gradient u x)
                (W1p.gradient di x) (W1p.gradient w x)‖ := norm_integral_le_integral_norm _
          _ ≤ ∫ x in Vs, M2 * (‖W1p.gradient di x‖ * ‖W1p.gradient w x‖) := by
                refine integral_mono_ae (h_integrable w).norm
                  ((memLp_two_integrable_norm_mul (Lp.memLp (W1p.gradient di))
                    (Lp.memLp (W1p.gradient w))).const_mul M2) ?_
                filter_upwards [hD2_bound] with x hx
                calc
                  ‖fderiv ℝ (fderiv ℝ g) (W1p.gradient u x)
                      (W1p.gradient di x) (W1p.gradient w x)‖
                    ≤ (‖fderiv ℝ (fderiv ℝ g) (W1p.gradient u x)‖ *
                        ‖W1p.gradient di x‖) * ‖W1p.gradient w x‖ :=
                        (ContinuousLinearMap.le_opNorm _ _).trans
                          (mul_le_mul_of_nonneg_right (ContinuousLinearMap.le_opNorm _ _)
                            (norm_nonneg _))
                  _ = ‖fderiv ℝ (fderiv ℝ g) (W1p.gradient u x)‖ *
                        (‖W1p.gradient di x‖ * ‖W1p.gradient w x‖) := by ring
                  _ ≤ M2 * (‖W1p.gradient di x‖ * ‖W1p.gradient w x‖) :=
                        mul_le_mul_of_nonneg_right hx (mul_nonneg (norm_nonneg _) (norm_nonneg _))
          _ = M2 * ∫ x in Vs, ‖W1p.gradient di x‖ * ‖W1p.gradient w x‖ := integral_const_mul _ _
          _ ≤ M2 * (‖W1p.gradient di‖ * ‖W1p.gradient w‖) :=
                mul_le_mul_of_nonneg_left
                  (lp_two_integral_norm_mul_le (W1p.gradient di) (W1p.gradient w)) hM2.le
          _ ≤ (M2 * ‖W1p.gradient di‖) * ‖w‖ := by
                rw [mul_assoc]
                exact mul_le_mul_of_nonneg_left
                  (mul_le_mul_of_nonneg_left (W1p.norm_gradient_le w) (norm_nonneg _)) hM2.le }
  have hclosed : IsClosed {w : W1p volume V 2 | L_func w = 0} :=
    isClosed_singleton.preimage L_func.continuous
  refine w1p0Submodule_subset_of_isClosed hclosed (fun φ ↦ ?_) hψ
  exact testFunction_second_variation hg hreg hmin hVD hu22 i hdi hMu0 hgrad_u_bound φ

end SecondVariation

end Papers.arxiv_2301_01072
