module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pierre Magal, "A return-to-home model with
   commuting people and workers", arXiv:2309.17030, https://arxiv.org/abs/2309.17030v1. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2309_17030.Basic
public import Papers.arxiv_2309_17030.Convection

import PaperLib.Analysis.NonlinearKineticDecoupling.ContinuityTransportProof.FriedrichsConvergence
import PaperLib.Analysis.NonlinearKineticDecoupling.FriedrichsCommutator
import PaperLib.Analysis.NonlinearKineticDecoupling.TransportMollification
import Mathlib.Analysis.Calculus.MeanValue
import Papers.arxiv_2309_17030.ConvectionFlow
import TauCeti.Analysis.Calculus.BumpFunction.Convolution
import TauCeti.Analysis.Semigroups.Generator.Closed
import TauCeti.Analysis.Sobolev.WeakDeriv.Basic

/-!
# `C¹_c(ℝ²)` Core of the Convective Generator (Section 3.2 of `arXiv:2309.17030`)

Formalizes the graph-closure core theorem of Section 3.2 (`Magal-article.tex:750-769`) for an
admissible velocity field `C : R2 → R2` (`IsAdmissibleVelocity C`, Assumption 3.3):

1. Weak adjoint identity `integral_convGen_mul_eq` on `D(B_y)` against `C¹_c(ℝ²)` test functions.
2. Spatial mollification regularity `isC1W11_mollifySpace` and pointwise Friedrichs commutator
   identity `mollifySpace_convGen_add_divR2_eq_commutator`.
3. Global `L¹` Friedrichs commutator vanishing `tendsto_lintegral_contFriedrichsCommutator_global`
   and smooth radial cutoff approximation `exists_cutoff_approx_convCc1Graph`.
4. Graph closure `closure_convCc1Graph_eq_convGen_graph` (`convCc1Graph C` is dense in `B_y`).
-/

public section

noncomputable section

namespace Papers.arxiv_2309_17030

open Filter MeasureTheory Set Topology TopologicalSpace
open scoped ENNReal InnerProductSpace NNReal Gradient Convolution

/-! ### Section 5: `C¹_c(ℝ²)` core of the convective generator `convGen` -/

/-- Graph of the restriction of `-∇ · (· C)` to `C¹_c(ℝ²)`, embedded in `L¹(ℝ²) × L¹(ℝ²)`. -/
def convCc1Graph (C : R2 → R2) : Set (L1R2 × L1R2) :=
  {p : L1R2 × L1R2 | ∃ v : R2 → ℝ, ContDiff ℝ 1 v ∧ HasCompactSupport v ∧
    (p.1 : R2 → ℝ) =ᵐ[volume] v ∧
    (p.2 : R2 → ℝ) =ᵐ[volume] fun x ↦ -divR2 (fun z ↦ v z • C z) x}

private lemma integral_convGen_mul_eq (C : R2 → R2) (hC : IsAdmissibleVelocity C)
    {u : L1R2} (hu : u ∈ (convGen C hC).domain) {φ : R2 → ℝ}
    (hφ : ContDiff ℝ 1 φ) (hφc : HasCompactSupport φ) :
    ∫ x : R2, (convGen C hC ⟨u, hu⟩ : R2 → ℝ) x * φ x =
      ∫ x : R2, (u : R2 → ℝ) x * ⟪gradient φ x, C x⟫_ℝ := by
  let w : L1R2 := convGen C hC ⟨u, hu⟩
  obtain ⟨Mφ, hMφ⟩ := hφc.exists_bound_of_continuous hφ.continuous
  let Mφ' : ℝ := max Mφ 0
  have hMφ'_bd : ∀ x : R2, ‖φ x‖ ≤ Mφ' := fun x ↦ (hMφ x).trans (le_max_left _ _)
  have hi_mul : ∀ f : L1R2, Integrable (fun x : R2 ↦ (f : R2 → ℝ) x * φ x) volume := fun f ↦
    ((memLp_one_iff_integrable.mp (Lp.memLp f)).norm.const_mul Mφ').mono'
      ((Lp.aestronglyMeasurable f).mul hφ.continuous.aestronglyMeasurable)
      (ae_of_all _ fun x ↦ by
        rw [norm_mul, mul_comm]
        exact mul_le_mul_of_nonneg_right (hMφ'_bd x) (norm_nonneg ((f : R2 → ℝ) x)))
  let Lφ : L1R2 →L[ℝ] ℝ := LinearMap.mkContinuous
    { toFun := fun f ↦ ∫ x : R2, (f : R2 → ℝ) x * φ x
      map_add' := fun f₁ f₂ ↦ by
        have hae : (fun x : R2 ↦ ((f₁ + f₂ : L1R2) : R2 → ℝ) x * φ x) =ᵐ[volume]
            fun x ↦ (f₁ : R2 → ℝ) x * φ x + (f₂ : R2 → ℝ) x * φ x := by
          filter_upwards [Lp.coeFn_add f₁ f₂] with x hx
          rw [hx, Pi.add_apply, add_mul]
        rw [integral_congr_ae hae, integral_add (hi_mul f₁) (hi_mul f₂)]
      map_smul' := fun c f ↦ by
        have hae : (fun x : R2 ↦ ((c • f : L1R2) : R2 → ℝ) x * φ x) =ᵐ[volume]
            fun x ↦ c * ((f : R2 → ℝ) x * φ x) := by
          filter_upwards [Lp.coeFn_smul c f] with x hx
          rw [hx, Pi.smul_apply, smul_eq_mul, mul_assoc]
        rw [integral_congr_ae hae, integral_const_mul c _]; rfl }
    Mφ' fun f ↦ by
      rw [norm_l1_eq_integral]
      change ‖∫ x : R2, (f : R2 → ℝ) x * φ x‖ ≤ Mφ' * ∫ x : R2, ‖(f : R2 → ℝ) x‖
      rw [← integral_const_mul]
      refine (norm_integral_le_integral_norm _).trans (integral_mono (hi_mul f).norm
        ((memLp_one_iff_integrable.mp (Lp.memLp f)).norm.const_mul Mφ') fun x ↦ ?_)
      rw [norm_mul, mul_comm]
      exact mul_le_mul_of_nonneg_right (hMφ'_bd x) (norm_nonneg ((f : R2 → ℝ) x))
  have hlim1 : Tendsto (fun t : ℝ ↦ Lφ ((1 / t) • (convOp C hC t u - u))) (𝓝[>] 0) (𝓝 (Lφ w)) :=
    (Lφ.continuous.tendsto w).comp (convGen_tendsto C hC hu)
  have heq : ∀ t : ℝ, 0 < t →
      Lφ ((1 / t) • (convOp C hC t u - u)) =
        ∫ z : R2, (u : R2 → ℝ) z * ((1 / t) * (φ (charFlow C hC z t) - φ z)) := fun t ht ↦ by
    have hL : Lφ ((1 / t) • (convOp C hC t u - u)) =
        (1 / t) * (Lφ (convOp C hC t u) - Lφ u) := by
      rw [map_smul, map_sub, smul_eq_mul]
    rw [hL]
    have hcov : Lφ (convOp C hC t u) =
        ∫ z : R2, (u : R2 → ℝ) z * φ (charFlow C hC z t) := by
      change ∫ x : R2, (convOp C hC t u : R2 → ℝ) x * φ x = _
      have hae : (fun x : R2 ↦ (convOp C hC t u : R2 → ℝ) x * φ x) =ᵐ[volume]
          fun x ↦ convOpFun C hC t (fun z ↦ (u : R2 → ℝ) z * φ (charFlow C hC z t)) x := by
        filter_upwards [convOp_ae_eq C hC ht.le u] with x hx
        rw [hx, convOpFun_def, convOpFun_def, charFlow_right_inv]; ring
      rw [integral_congr_ae hae, integral_convOpFun_eq]
    have hu_int := memLp_one_iff_integrable.mp (Lp.memLp u)
    have hi1 : Integrable (fun z : R2 ↦ (u : R2 → ℝ) z * φ (charFlow C hC z t)) volume :=
      (hu_int.norm.const_mul Mφ').mono'
        ((Lp.aestronglyMeasurable u).mul (hφ.continuous.comp ((continuous_charFlow C hC).comp
          (continuous_id.prodMk (continuous_const (y := t))))).aestronglyMeasurable)
        (ae_of_all _ fun z ↦ by
          rw [norm_mul, mul_comm]
          exact mul_le_mul_of_nonneg_right (hMφ'_bd _) (norm_nonneg ((u : R2 → ℝ) z)))
    change (1 / t) * (Lφ (convOp C hC t u) - ∫ z : R2, (u : R2 → ℝ) z * φ z) = _
    rw [hcov, ← integral_sub hi1 (hi_mul u), ← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun z ↦ ?_); ring
  let M_C := hC.norm_bounded.choose
  obtain ⟨D, hD⟩ := (hφc.fderiv ℝ).exists_bound_of_continuous (hφ.continuous_fderiv one_ne_zero)
  let D' : ℝ := max D 0
  have hD'0 : 0 ≤ D' := le_max_right _ _
  have hu_int := memLp_one_iff_integrable.mp (Lp.memLp u)
  have hlim2 : Tendsto
      (fun t : ℝ ↦ ∫ z : R2, (u : R2 → ℝ) z * ((1 / t) * (φ (charFlow C hC z t) - φ z)))
      (𝓝[>] 0) (𝓝 (∫ z : R2, (u : R2 → ℝ) z * ⟪gradient φ z, C z⟫_ℝ)) := by
    refine tendsto_integral_filter_of_dominated_convergence
      (fun z ↦ (D' * M_C) * ‖(u : R2 → ℝ) z‖) ?_ ?_ (hu_int.norm.const_mul (D' * M_C)) ?_
    · refine Eventually.of_forall fun t ↦ ?_
      have hcont_t : Continuous fun z : R2 ↦ (1 / t) * (φ (charFlow C hC z t) - φ z) :=
        continuous_const.mul ((hφ.continuous.comp ((continuous_charFlow C hC).comp
          (continuous_id.prodMk continuous_const))).sub hφ.continuous)
      exact (Lp.aestronglyMeasurable u).mul hcont_t.aestronglyMeasurable
    · filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
      refine ae_of_all _ fun z ↦ ?_
      have hmvt : ‖φ (charFlow C hC z t) - φ z‖ ≤ D' * ‖charFlow C hC z t - z‖ :=
        Convex.norm_image_sub_le_of_norm_fderiv_le (fun y _ ↦ hφ.differentiable one_ne_zero y)
          (fun y _ ↦ (hD y).trans (le_max_left _ _)) convex_univ trivial trivial
      have hfl : ‖charFlow C hC z t - z‖ ≤ M_C * t := by
        simpa [abs_of_pos ht] using norm_charFlow_sub_le C hC z t
      have hq : ‖(1 / t) * (φ (charFlow C hC z t) - φ z)‖ ≤ D' * M_C := by
        rw [norm_mul, Real.norm_eq_abs, abs_of_pos (one_div_pos.mpr ht)]
        calc (1 / t) * ‖φ (charFlow C hC z t) - φ z‖
            ≤ (1 / t) * (D' * (M_C * t)) := mul_le_mul_of_nonneg_left
              (hmvt.trans (mul_le_mul_of_nonneg_left hfl hD'0)) (by positivity)
          _ = D' * M_C := by field_simp
      rw [norm_mul, mul_comm]
      exact mul_le_mul_of_nonneg_right hq (norm_nonneg _)
    · refine ae_of_all _ fun z ↦ ?_
      have hd : HasDerivAt (fun s : ℝ ↦ φ (charFlow C hC z s)) (fderiv ℝ φ z (C z)) 0 := by
        have hf : HasFDerivAt φ (fderiv ℝ φ z) (charFlow C hC z 0) := by
          rw [charFlow_zero]; exact (hφ.differentiable one_ne_zero z).hasFDerivAt
        simpa only [Function.comp_def, charFlow_zero] using
          hf.comp_hasDerivAt 0 (hasDerivAt_charFlow C hC z 0)
      have hsl : Tendsto (fun t : ℝ ↦ (1 / t) * (φ (charFlow C hC z t) - φ z))
          (𝓝[>] 0) (𝓝 ⟪gradient φ z, C z⟫_ℝ) := by
        rw [gradient_apply_eq_fderiv]
        refine hd.tendsto_slope_zero_right.congr' (eventually_nhdsWithin_of_forall fun t _ ↦ ?_)
        simp only [zero_add, smul_eq_mul, one_div, charFlow_zero]
      exact tendsto_const_nhds.mul hsl
  exact tendsto_nhds_unique
    (hlim1.congr' (eventually_nhdsWithin_of_forall fun t ht ↦ heq t ht)) hlim2

private lemma isC1W11_mollifySpace (δ : ℝ) (hδ : 0 < δ) (u : L1R2) :
    IsC1W11 (mollifySpace volume δ hδ (u : R2 → ℝ)) := by
  have hu_int := memLp_one_iff_integrable.mp (Lp.memLp u)
  have hu_cd : ContDiff ℝ 1 (mollifySpace volume δ hδ (u : R2 → ℝ)) :=
    (mollifySpace_contDiff δ hδ hu_int.locallyIntegrable).of_le (by simp)
  have hum : Integrable (mollifySpace volume δ hδ (u : R2 → ℝ)) volume :=
    memLp_one_iff_integrable.mp
      (ContinuityTransportProof.mollifySpace_memLp δ hδ 1 le_rfl (Lp.memLp u))
  have hgrad_eq : gradient (mollifySpace volume δ hδ (u : R2 → ℝ)) =
      (u : R2 → ℝ) ⋆[ContinuousLinearMap.lsmul ℝ ℝ (E := R2), volume]
        ∇ ((mollifierBump (E := R2) δ hδ).normed volume) := by
    funext x
    rw [gradient_mollifySpace_eq δ hδ hu_int.locallyIntegrable x]
    simp only [convolution_def, ContinuousLinearMap.lsmul_apply]
  have hker_int : Integrable (∇ ((mollifierBump (E := R2) δ hδ).normed volume)) volume :=
    (continuous_gradient_mollifierBump_normed (E := R2) (μ := volume) δ
      hδ).integrable_of_hasCompactSupport
      (hasCompactSupport_gradient_mollifierBump_normed (E := R2) (μ := volume) δ hδ)
  have hgrad_int : Integrable (gradient (mollifySpace volume δ hδ (u : R2 → ℝ))) volume := by
    rw [hgrad_eq]
    exact hu_int.integrable_convolution (ContinuousLinearMap.lsmul ℝ ℝ (E := R2)) hker_int
  rw [isC1W11_def]
  refine ⟨hu_cd, hum, fun i ↦ ?_⟩
  have hcont : Continuous fun x : R2 ↦
      fderiv ℝ (mollifySpace volume δ hδ (u : R2 → ℝ)) x (EuclideanSpace.single i 1) :=
    (hu_cd.continuous_fderiv one_ne_zero).clm_apply continuous_const
  refine hgrad_int.norm.mono' hcont.aestronglyMeasurable (ae_of_all _ fun x ↦ ?_)
  rw [← gradient_apply_eq_fderiv]
  calc ‖⟪gradient (mollifySpace volume δ hδ (u : R2 → ℝ)) x,
        EuclideanSpace.single i (1 : ℝ)⟫_ℝ‖
      ≤ ‖gradient (mollifySpace volume δ hδ (u : R2 → ℝ)) x‖ *
          ‖EuclideanSpace.single i (1 : ℝ)‖ := norm_inner_le_norm _ _
    _ ≤ ‖gradient (mollifySpace volume δ hδ (u : R2 → ℝ)) x‖ * 1 := by
        gcongr; simp [PiLp.norm_single]
    _ = ‖gradient (mollifySpace volume δ hδ (u : R2 → ℝ)) x‖ := mul_one _

private lemma mollifySpace_apply_eq (δ : ℝ) (hδ : 0 < δ) (f : R2 → ℝ) (x : R2) :
    mollifySpace volume δ hδ f x =
      ∫ y : R2, f y * (mollifierBump (E := R2) δ hδ).normed volume (x - y) := by
  rw [mollifySpace_eq_convolution, ← convolution_flip]
  simp only [convolution_def, ContinuousLinearMap.flip_apply, ContinuousLinearMap.lsmul_apply,
    smul_eq_mul, mul_comm]

private lemma mollifySpace_convGen_add_divR2_eq_commutator (C : R2 → R2)
    (hC : IsAdmissibleVelocity C) {u : L1R2} (hu : u ∈ (convGen C hC).domain)
    (δ : ℝ) (hδ : 0 < δ) (x : R2) :
    mollifySpace volume δ hδ (convGen C hC ⟨u, hu⟩ : R2 → ℝ) x +
      divR2 (fun z ↦ mollifySpace volume δ hδ (u : R2 → ℝ) z • C z) x =
      ContinuityTransportProof.contFriedrichsCommutator δ hδ C (fderiv ℝ C)
        (u : R2 → ℝ) x := by
  let ρ := (mollifierBump (E := R2) δ hδ).normed volume
  let φ : R2 → ℝ := fun y ↦ ρ (x - y)
  have hρ_cd : ContDiff ℝ 1 ρ := (mollifierBump δ hδ).contDiff_normed
  have hφ_cd : ContDiff ℝ 1 φ := hρ_cd.comp (contDiff_const.sub contDiff_id)
  have hφ_cpt : HasCompactSupport φ :=
    ((mollifierBump δ hδ).hasCompactSupport_normed).comp_homeomorph (Homeomorph.subLeft x)
  have hφ_grad : ∀ y : R2, gradient φ y = -∇ ρ (x - y) := fun y ↦ by
    have h1 := (hρ_cd.differentiable one_ne_zero (x - y)).hasFDerivAt.comp y
      ((hasFDerivAt_const x y).sub (hasFDerivAt_id y))
    have hfd : HasFDerivAt φ (-fderiv ℝ ρ (x - y)) y := by
      simpa only [Function.comp_def, zero_sub, ContinuousLinearMap.comp_neg,
        ContinuousLinearMap.comp_id] using h1
    simp only [gradient, hfd.fderiv, map_neg]
  have hw_eq : mollifySpace volume δ hδ (convGen C hC ⟨u, hu⟩ : R2 → ℝ) x =
      -∫ y : R2, (u : R2 → ℝ) y * ⟪C y, ∇ ρ (x - y)⟫_ℝ := by
    calc mollifySpace volume δ hδ (convGen C hC ⟨u, hu⟩ : R2 → ℝ) x
        = ∫ y : R2, (convGen C hC ⟨u, hu⟩ : R2 → ℝ) y * φ y := mollifySpace_apply_eq δ hδ _ x
      _ = ∫ y : R2, (u : R2 → ℝ) y * ⟪gradient φ y, C y⟫_ℝ :=
          integral_convGen_mul_eq C hC hu hφ_cd hφ_cpt
      _ = ∫ y : R2, -((u : R2 → ℝ) y * ⟪C y, ∇ ρ (x - y)⟫_ℝ) := by
          refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
          dsimp only; rw [hφ_grad y, inner_neg_left, real_inner_comm]; ring
      _ = -∫ y : R2, (u : R2 → ℝ) y * ⟪C y, ∇ ρ (x - y)⟫_ℝ := integral_neg _
  have ⟨hu_cd, _, _⟩ := (isC1W11_def _).mp (isC1W11_mollifySpace δ hδ u)
  have hu_int := memLp_one_iff_integrable.mp (Lp.memLp u)
  have hgrad_moll : gradient (mollifySpace volume δ hδ (u : R2 → ℝ)) x =
      ∫ y : R2, (u : R2 → ℝ) y • ∇ ρ (x - y) :=
    gradient_mollifySpace_eq δ hδ hu_int.locallyIntegrable x
  obtain ⟨B_g, hB_g⟩ :=
    (hasCompactSupport_gradient_mollifierBump_normed (E := R2) (μ := volume) δ
      hδ).exists_bound_of_continuous
      (continuous_gradient_mollifierBump_normed (E := R2) (μ := volume) δ hδ)
  have hint_grad : Integrable (fun y : R2 ↦ (u : R2 → ℝ) y • ∇ ρ (x - y)) volume := by
    refine (hu_int.norm.const_mul (max B_g 0)).mono' ((Lp.aestronglyMeasurable u).smul
      ((continuous_gradient_mollifierBump_normed (E := R2) (μ := volume) δ hδ).comp
        (continuous_const.sub continuous_id)).aestronglyMeasurable) (ae_of_all _ fun y ↦ ?_)
    rw [norm_smul, mul_comm]
    exact mul_le_mul_of_nonneg_right ((hB_g (x - y)).trans (le_max_left _ _)) (norm_nonneg _)
  have hinner_grad : ⟪gradient (mollifySpace volume δ hδ (u : R2 → ℝ)) x, C x⟫_ℝ =
      ∫ y : R2, (u : R2 → ℝ) y * ⟪C x, ∇ ρ (x - y)⟫_ℝ := by
    rw [hgrad_moll, real_inner_comm]
    have hcomp := (innerSL ℝ (C x)).integral_comp_comm hint_grad
    simp only [innerSL_apply_apply] at hcomp
    rw [← hcomp]
    refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
    dsimp only; rw [inner_smul_right]
  have hdiv_term : mollifySpace volume δ hδ (u : R2 → ℝ) x * divR2 C x =
      ∫ y : R2, (u : R2 → ℝ) y * (divR2 C x * ρ (x - y)) := by
    rw [mollifySpace_apply_eq δ hδ _ x, ← integral_mul_const]
    refine integral_congr_ae (ae_of_all _ fun y ↦ ?_); ring
  have hdiv_smul : divR2 (fun z ↦ mollifySpace volume δ hδ (u : R2 → ℝ) z • C z) x =
      mollifySpace volume δ hδ (u : R2 → ℝ) x * divR2 C x +
        ⟪gradient (mollifySpace volume δ hδ (u : R2 → ℝ)) x, C x⟫_ℝ :=
    divR2_smul (hu_cd.differentiable one_ne_zero x) (hC.differentiable x)
  obtain ⟨M_C, hM_C0, hM_C⟩ := hC.norm_bounded
  obtain ⟨M_div, hM_div0, hM_div⟩ := hC.divR2_bounded
  obtain ⟨B_ρ, hB_ρ⟩ :=
    ((mollifierBump (E := R2) δ hδ).hasCompactSupport_normed
      (μ := volume)).exists_bound_of_continuous
      ((mollifierBump (E := R2) δ hδ).continuous_normed (μ := volume))
  have hi_Cy : Integrable (fun y : R2 ↦ (u : R2 → ℝ) y * ⟪C y, ∇ ρ (x - y)⟫_ℝ) volume := by
    refine (hu_int.norm.const_mul (M_C * max B_g 0)).mono' ?_ (ae_of_all _ fun y ↦ ?_)
    · exact (Lp.aestronglyMeasurable u).mul (continuous_inner.comp_aestronglyMeasurable
        (hC.continuous.aestronglyMeasurable.prodMk
          ((continuous_gradient_mollifierBump_normed (E := R2) (μ := volume) δ hδ).comp
            (continuous_const.sub continuous_id)).aestronglyMeasurable))
    · rw [norm_mul, mul_comm]
      refine mul_le_mul_of_nonneg_right ((norm_inner_le_norm _ _).trans ?_) (norm_nonneg _)
      exact mul_le_mul (hM_C y) ((hB_g _).trans (le_max_left _ _)) (norm_nonneg _) hM_C0
  have hi_Cx : Integrable (fun y : R2 ↦ (u : R2 → ℝ) y * ⟪C x, ∇ ρ (x - y)⟫_ℝ) volume := by
    refine (hu_int.norm.const_mul (M_C * max B_g 0)).mono' ?_ (ae_of_all _ fun y ↦ ?_)
    · exact (Lp.aestronglyMeasurable u).mul (continuous_inner.comp_aestronglyMeasurable
        (aestronglyMeasurable_const.prodMk
          ((continuous_gradient_mollifierBump_normed (E := R2) (μ := volume) δ hδ).comp
            (continuous_const.sub continuous_id)).aestronglyMeasurable))
    · rw [norm_mul, mul_comm]
      refine mul_le_mul_of_nonneg_right ((norm_inner_le_norm _ _).trans ?_) (norm_nonneg _)
      exact mul_le_mul (hM_C x) ((hB_g _).trans (le_max_left _ _)) (norm_nonneg _) hM_C0
  have hi_div : Integrable (fun y : R2 ↦ (u : R2 → ℝ) y * (divR2 C x * ρ (x - y))) volume := by
    refine (hu_int.norm.const_mul (M_div * max B_ρ 0)).mono' ?_ (ae_of_all _ fun y ↦ ?_)
    · exact (Lp.aestronglyMeasurable u).mul (aestronglyMeasurable_const.mul
        ((mollifierBump δ hδ).continuous_normed.comp
          (continuous_const.sub continuous_id)).aestronglyMeasurable)
    · rw [norm_mul, norm_mul, mul_comm]
      refine mul_le_mul_of_nonneg_right (mul_le_mul (by simpa [Real.norm_eq_abs] using hM_div x)
        ((hB_ρ _).trans (le_max_left _ _)) (norm_nonneg _) hM_div0) (norm_nonneg _)
  have hi_sum : Integrable (fun a : R2 ↦ (u : R2 → ℝ) a * (divR2 C x * ρ (x - a)) +
      (u : R2 → ℝ) a * ⟪C x, ∇ ρ (x - a)⟫_ℝ) volume := hi_div.add hi_Cx
  rw [hw_eq, hdiv_smul, hdiv_term, hinner_grad,
    ContinuityTransportProof.contFriedrichsCommutator_apply,
    neg_add_eq_sub, ← integral_add hi_div hi_Cx, ← integral_sub hi_sum hi_Cy]
  refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
  dsimp only; rw [inner_sub_left, divR2_def]; ring

private lemma tendsto_lintegral_contFriedrichsCommutator_global (C : R2 → R2)
    (hC : IsAdmissibleVelocity C) (u : L1R2) :
    Tendsto (fun n : ℕ ↦ ∫⁻ x : R2,
        ‖ContinuityTransportProof.contFriedrichsCommutator
          (mollifierScale n) (mollifierScale_pos n) C (fderiv ℝ C) (u : R2 → ℝ) x‖ₑ)
      atTop (𝓝 0) := by
  have hb_wf : TauCeti.HasWeakFDerivOn volume (⊤ : Opens R2) C (fderiv ℝ C) :=
    TauCeti.hasWeakFDerivOn_of_differentiableOn
      ((hC.contDiff.continuous_fderiv one_ne_zero).locallyIntegrable.locallyIntegrableOn _)
      fun x _ ↦ hC.differentiable x
  obtain ⟨M_C, _, hM_C⟩ := hC.norm_bounded
  obtain ⟨M_D, _, hM_D⟩ := hC.fderiv_bounded
  have hb_lp : ∀ K : Set R2, IsCompact K → eLpNorm C ⊤ (volume.restrict K) < ⊤ := fun K _ ↦ by
    rw [eLpNorm_exponent_top hC.continuous.aestronglyMeasurable.restrict]
    exact (eLpNormEssSup_le_of_ae_eNorm_bound (ae_of_all _ fun x ↦ by
      rw [← ofReal_norm]; exact ENNReal.ofReal_mono (hM_C x))).trans_lt ENNReal.ofReal_lt_top
  have hDb_lp : ∀ K : Set R2, IsCompact K → eLpNorm (fderiv ℝ C) ⊤ (volume.restrict K) < ⊤ :=
    fun K _ ↦ by
      rw [eLpNorm_exponent_top
        (hC.contDiff.continuous_fderiv one_ne_zero).aestronglyMeasurable.restrict]
      exact (eLpNormEssSup_le_of_ae_eNorm_bound (ae_of_all _ fun x ↦ by
        rw [← ofReal_norm]; exact ENNReal.ofReal_mono (hM_D x))).trans_lt ENNReal.ofReal_lt_top
  let ρ₁ := (mollifierBump (E := R2) 1 zero_lt_one).normed volume
  obtain ⟨K_C, hK_C⟩ := hC.lipschitzWith
  obtain ⟨M_div, hM_div0, hM_div⟩ := hC.divR2_bounded
  let Φ : R2 → ℝ := fun w ↦ (K_C : ℝ) * ‖w‖ * ‖∇ ρ₁ w‖ + M_div * ρ₁ w
  have hΦ_cont : Continuous Φ :=
    ((continuous_const.mul continuous_norm).mul
      (continuous_gradient_mollifierBump_normed (E := R2) (μ := volume) 1 zero_lt_one).norm).add
      (continuous_const.mul ((mollifierBump (E := R2) 1 zero_lt_one).continuous_normed
        (μ := volume)))
  have hΦ_nonneg : ∀ w, 0 ≤ Φ w := fun w ↦
    add_nonneg (mul_nonneg (mul_nonneg K_C.coe_nonneg (norm_nonneg w)) (norm_nonneg _))
      (mul_nonneg hM_div0 ((mollifierBump 1 zero_lt_one).nonneg_normed w))
  have hΦ_zero : ∀ w, w ∉ Metric.closedBall (0 : R2) 1 → Φ w = 0 := fun w hw ↦ by
    obtain ⟨h1, h2⟩ := ContinuityTransportProof.mollifierBump_normed_eq_zero_of_notMem_closedBall
      zero_lt_one hw
    dsimp only [Φ, ρ₁]; simp [h1, h2]
  have hΦ_int : Integrable Φ volume :=
    hΦ_cont.integrable_of_hasCompactSupport
      (HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 1) fun w hw ↦ by
        by_contra hnot; exact hw (hΦ_zero w hnot))
  let A : ℝ := ∫ w : R2, Φ w
  have hA_enorm : ∫⁻ w in Metric.closedBall (0 : R2) 1, ENNReal.ofReal (Φ w) ≤
      ENNReal.ofReal A := by
    refine (setLIntegral_le_lintegral _ _).trans ?_
    rw [ofReal_integral_eq_lintegral_ofReal hΦ_int (ae_of_all _ hΦ_nonneg)]
  have hpt_bound : ∀ (n : ℕ) (x : R2),
      ‖ContinuityTransportProof.contFriedrichsCommutator
          (mollifierScale n) (mollifierScale_pos n) C (fderiv ℝ C) (u : R2 → ℝ) x‖ₑ ≤
        ∫⁻ w in Metric.closedBall (0 : R2) 1,
          ‖(u : R2 → ℝ) (x - mollifierScale n • w)‖ₑ * ENNReal.ofReal (Φ w) := by
    intro n x
    let ε := mollifierScale n
    have hε := mollifierScale_pos n
    rw [ContinuityTransportProof.contFriedrichsCommutator_eq_rescaled]
    refine (eNorm_integral_le_lintegral_eNorm _).trans ?_
    have hcompl : ∫⁻ w in (Metric.closedBall (0 : R2) 1)ᶜ,
        ‖(u : R2 → ℝ) (x - ε • w) *
          (⟪ε⁻¹ • (C x - C (x - ε • w)), ∇ ((mollifierBump 1 zero_lt_one).normed volume) w⟫_ℝ +
            LinearMap.trace ℝ R2 (fderiv ℝ C x) *
              (mollifierBump 1 zero_lt_one).normed volume w)‖ₑ = 0 := by
      refine setLIntegral_eq_zero Metric.isClosed_closedBall.measurableSet.compl fun w hw ↦ ?_
      obtain ⟨h1, h2⟩ := ContinuityTransportProof.mollifierBump_normed_eq_zero_of_notMem_closedBall
        zero_lt_one hw
      simp [h1, h2]
    rw [← lintegral_add_compl _ Metric.isClosed_closedBall.measurableSet, hcompl, add_zero]
    refine lintegral_mono fun w ↦ ?_
    rw [eNorm_mul]
    refine mul_le_mul_right ?_ _
    rw [← ofReal_norm]
    refine ENNReal.ofReal_mono ((norm_add_le _ _).trans (add_le_add ?_ ?_))
    · refine (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
      have hε_pos : 0 < ε := hε
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hε_pos)]
      have hLip : ‖C x - C (x - ε • w)‖ ≤ (K_C : ℝ) * (ε * ‖w‖) := by
        simpa only [dist_eq_norm, sub_sub_cancel, norm_smul, Real.norm_eq_abs,
          abs_of_pos hε_pos] using hK_C.dist_le_mul x (x - ε • w)
      calc ε⁻¹ * ‖C x - C (x - ε • w)‖
          ≤ ε⁻¹ * ((K_C : ℝ) * (ε * ‖w‖)) := mul_le_mul_of_nonneg_left hLip (by positivity)
        _ = (ε⁻¹ * ε) * ((K_C : ℝ) * ‖w‖) := by ring
        _ = (K_C : ℝ) * ‖w‖ := by rw [inv_mul_cancel₀ hε_pos.ne', one_mul]
    · rw [norm_mul, LinearMap.trace_eq_matrix_trace ℝ
        (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis (fderiv ℝ C x : R2 →ₗ[ℝ] R2),
        ← LinearMap.trace_eq_matrix_trace ℝ (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
          (fderiv ℝ C x : R2 →ₗ[ℝ] R2), ← divR2_def, Real.norm_eq_abs, Real.norm_of_nonneg
          ((mollifierBump 1 zero_lt_one).nonneg_normed w)]
      exact mul_le_mul_of_nonneg_right (hM_div x) ((mollifierBump 1 zero_lt_one).nonneg_normed w)
  have htail_tendsto : Tendsto
      (fun R : ℕ ↦ ∫⁻ y in (Metric.closedBall (0 : R2) (R : ℝ))ᶜ, ‖(u : R2 → ℝ) y‖ₑ)
      atTop (𝓝 0) := by
    have hu_fin : ∫⁻ y : R2, ‖(u : R2 → ℝ) y‖ₑ ≠ ⊤ := by
      rw [← eLpNorm_one_eq_lintegral_eNorm (Lp.aestronglyMeasurable u)]
      exact (Lp.memLp u).eLpNorm_lt_top.ne
    have hlim := tendsto_lintegral_of_dominated_convergence' (fun y ↦ ‖(u : R2 → ℝ) y‖ₑ)
      (F := fun (R : ℕ) (y : R2) ↦
        (Metric.closedBall (0 : R2) (R : ℝ))ᶜ.indicator (fun z ↦ ‖(u : R2 → ℝ) z‖ₑ) y)
      (f := fun _ ↦ 0)
      (fun R ↦ ((Lp.aestronglyMeasurable u).eNorm.indicator
        Metric.isClosed_closedBall.measurableSet.compl))
      (fun R ↦ ae_of_all _ fun y ↦ indicator_le_self _ _ y) hu_fin
      (ae_of_all _ fun y ↦ by
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [eventually_ge_atTop ⌈‖y‖⌉₊] with R hR
        have hy_mem : y ∈ Metric.closedBall (0 : R2) (R : ℝ) := by
          rw [Metric.mem_closedBall, dist_zero_right]
          exact (Nat.le_ceil ‖y‖).trans (Nat.cast_le.mpr hR)
        simp [Set.indicator_of_notMem (Set.notMem_compl_iff.mpr hy_mem)])
    simp only [lintegral_zero] at hlim
    refine hlim.congr fun R ↦ ?_
    rw [lintegral_indicator Metric.isClosed_closedBall.measurableSet.compl]
  rw [ENNReal.tendsto_atTop_zero]
  intro η hη
  by_cases hηtop : η = ⊤
  · exact ⟨0, fun _ _ ↦ hηtop ▸ le_top⟩
  have hη2 : 0 < η / 2 := ENNReal.div_pos hη.ne' (by simp)
  have htail_mul : Tendsto (fun R : ℕ ↦ ENNReal.ofReal A *
      ∫⁻ y in (Metric.closedBall (0 : R2) (R : ℝ))ᶜ, ‖(u : R2 → ℝ) y‖ₑ) atTop (𝓝 0) := by
    simpa using ENNReal.Tendsto.const_mul htail_tendsto (Or.inr ENNReal.ofReal_ne_top)
  obtain ⟨R, hR⟩ := (htail_mul.eventually (gt_mem_nhds hη2)).exists
  have hcomp := ContinuityTransportProof.tendsto_setLIntegral_contFriedrichsCommutator
    (p := ⊤) (p' := 1) ⟨by simp⟩ hb_wf hb_lp hDb_lp (Lp.memLp u)
    (isCompact_closedBall (0 : R2) ((R : ℝ) + 1))
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hcomp.eventually (gt_mem_nhds hη2))
  refine ⟨N, fun n hn ↦ ?_⟩
  have hmeas_ball : MeasurableSet (Metric.closedBall (0 : R2) ((R : ℝ) + 1)) :=
    Metric.isClosed_closedBall.measurableSet
  rw [← lintegral_add_compl _ hmeas_ball]
  have hhead : ∫⁻ x in Metric.closedBall (0 : R2) ((R : ℝ) + 1),
      ‖ContinuityTransportProof.contFriedrichsCommutator (mollifierScale n) (mollifierScale_pos n)
        C (fderiv ℝ C) (u : R2 → ℝ) x‖ₑ ≤ η / 2 := (hN n hn).le
  have htail : ∫⁻ x in (Metric.closedBall (0 : R2) ((R : ℝ) + 1))ᶜ,
      ‖ContinuityTransportProof.contFriedrichsCommutator (mollifierScale n) (mollifierScale_pos n)
        C (fderiv ℝ C) (u : R2 → ℝ) x‖ₑ ≤ η / 2 := by
    let ε := mollifierScale n
    have hε0 := mollifierScale_pos n
    have hε1 := mollifierScale_le_one n
    have hm_prod : AEMeasurable
        (fun q : R2 × R2 ↦ ‖(u : R2 → ℝ) (q.1 - ε • q.2)‖ₑ * ENNReal.ofReal (Φ q.2))
        ((volume.restrict (Metric.closedBall (0 : R2) ((R : ℝ) + 1))ᶜ).prod
          (volume.restrict (Metric.closedBall (0 : R2) 1))) := by
      have hqmp : QuasiMeasurePreserving (fun q : R2 × R2 ↦ q.1 - ε • q.2)
          ((volume.restrict (Metric.closedBall (0 : R2) ((R : ℝ) + 1))ᶜ).prod
            (volume.restrict (Metric.closedBall (0 : R2) 1))) volume :=
        (Measure.quasiMeasurePreserving_fst.comp
          (ContinuityTransportProof.measurePreserving_sub_smul ε).quasiMeasurePreserving).mono_left
          (Measure.prod_mono Measure.restrict_le_self Measure.restrict_le_self).absolutelyContinuous
      exact ((Lp.aestronglyMeasurable u).comp_quasiMeasurePreserving hqmp).eNorm.mul
        (hΦ_cont.measurable.ennreal_ofReal.comp measurable_snd).aemeasurable
    have hswap :
        (∫⁻ x in (Metric.closedBall (0 : R2) ((R : ℝ) + 1))ᶜ,
          ∫⁻ w in Metric.closedBall (0 : R2) 1,
            ‖(u : R2 → ℝ) (x - ε • w)‖ₑ * ENNReal.ofReal (Φ w)) =
        ∫⁻ w in Metric.closedBall (0 : R2) 1,
          ENNReal.ofReal (Φ w) *
            ∫⁻ x in (Metric.closedBall (0 : R2) ((R : ℝ) + 1))ᶜ,
              ‖(u : R2 → ℝ) (x - ε • w)‖ₑ := by
      rw [lintegral_lintegral_swap hm_prod]
      refine lintegral_congr fun w ↦ ?_
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      exact lintegral_congr fun x ↦ mul_comm _ _
    have htrans : ∀ w ∈ Metric.closedBall (0 : R2) 1,
        ∫⁻ x in (Metric.closedBall (0 : R2) ((R : ℝ) + 1))ᶜ, ‖(u : R2 → ℝ) (x - ε • w)‖ₑ ≤
          ∫⁻ y in (Metric.closedBall (0 : R2) (R : ℝ))ᶜ, ‖(u : R2 → ℝ) y‖ₑ := fun w hw ↦ by
      have hsub : ∀ x ∈ (Metric.closedBall (0 : R2) ((R : ℝ) + 1))ᶜ,
          ‖(u : R2 → ℝ) (x - ε • w)‖ₑ ≤
            (Metric.closedBall (0 : R2) (R : ℝ))ᶜ.indicator (fun y ↦ ‖(u : R2 → ℝ) y‖ₑ)
              (x - ε • w) := fun x hx ↦ by
        rw [Set.indicator_of_mem]
        rw [Set.mem_compl_iff, Metric.mem_closedBall, dist_zero_right, not_le] at hx ⊢
        have hw1 : ‖ε • w‖ ≤ 1 := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos hε0]
          have hwn : ‖w‖ ≤ 1 := by simpa [Metric.mem_closedBall, dist_zero_right] using hw
          calc ε * ‖w‖ ≤ 1 * 1 := mul_le_mul hε1 hwn (norm_nonneg _) zero_le_one
            _ = 1 := one_mul 1
        have htri := norm_add_le (x - ε • w) (ε • w)
        simp only [sub_add_cancel] at htri
        linarith
      calc ∫⁻ x in (Metric.closedBall (0 : R2) ((R : ℝ) + 1))ᶜ, ‖(u : R2 → ℝ) (x - ε • w)‖ₑ
          ≤ ∫⁻ x in (Metric.closedBall (0 : R2) ((R : ℝ) + 1))ᶜ,
              (Metric.closedBall (0 : R2) (R : ℝ))ᶜ.indicator (fun y ↦ ‖(u : R2 → ℝ) y‖ₑ)
                (x - ε • w) := setLIntegral_mono_ae' hmeas_ball.compl (ae_of_all _ hsub)
        _ ≤ ∫⁻ x : R2, (Metric.closedBall (0 : R2) (R : ℝ))ᶜ.indicator
              (fun y ↦ ‖(u : R2 → ℝ) y‖ₑ) (x - ε • w) := setLIntegral_le_lintegral _ _
        _ = ∫⁻ y : R2, (Metric.closedBall (0 : R2) (R : ℝ))ᶜ.indicator
              (fun y ↦ ‖(u : R2 → ℝ) y‖ₑ) y := by
            simp_rw [sub_eq_add_neg]; exact lintegral_add_right_eq_self _ (-(ε • w))
        _ = ∫⁻ y in (Metric.closedBall (0 : R2) (R : ℝ))ᶜ, ‖(u : R2 → ℝ) y‖ₑ :=
            lintegral_indicator Metric.isClosed_closedBall.measurableSet.compl _
    calc ∫⁻ x in (Metric.closedBall (0 : R2) ((R : ℝ) + 1))ᶜ,
            ‖ContinuityTransportProof.contFriedrichsCommutator ε hε0 C (fderiv ℝ C)
              (u : R2 → ℝ) x‖ₑ
        ≤ ∫⁻ x in (Metric.closedBall (0 : R2) ((R : ℝ) + 1))ᶜ,
            ∫⁻ w in Metric.closedBall (0 : R2) 1,
              ‖(u : R2 → ℝ) (x - ε • w)‖ₑ * ENNReal.ofReal (Φ w) :=
          setLIntegral_mono_ae' hmeas_ball.compl (ae_of_all _ fun x _ ↦ hpt_bound n x)
      _ = ∫⁻ w in Metric.closedBall (0 : R2) 1,
            ENNReal.ofReal (Φ w) *
              ∫⁻ x in (Metric.closedBall (0 : R2) ((R : ℝ) + 1))ᶜ,
                ‖(u : R2 → ℝ) (x - ε • w)‖ₑ := hswap
      _ ≤ ∫⁻ w in Metric.closedBall (0 : R2) 1,
            ENNReal.ofReal (Φ w) *
              ∫⁻ y in (Metric.closedBall (0 : R2) (R : ℝ))ᶜ, ‖(u : R2 → ℝ) y‖ₑ :=
          setLIntegral_mono_ae' Metric.isClosed_closedBall.measurableSet
            (ae_of_all _ fun w hw ↦ mul_le_mul_right (htrans w hw) _)
      _ = (∫⁻ w in Metric.closedBall (0 : R2) 1, ENNReal.ofReal (Φ w)) *
            ∫⁻ y in (Metric.closedBall (0 : R2) (R : ℝ))ᶜ, ‖(u : R2 → ℝ) y‖ₑ :=
          lintegral_mul_const _ hΦ_cont.measurable.ennreal_ofReal
      _ ≤ ENNReal.ofReal A *
            ∫⁻ y in (Metric.closedBall (0 : R2) (R : ℝ))ᶜ, ‖(u : R2 → ℝ) y‖ₑ :=
          mul_le_mul_left hA_enorm _
      _ ≤ η / 2 := hR.le
  calc (∫⁻ x in Metric.closedBall (0 : R2) ((R : ℝ) + 1), _) +
        (∫⁻ x in (Metric.closedBall (0 : R2) ((R : ℝ) + 1))ᶜ, _)
      ≤ η / 2 + η / 2 := add_le_add hhead htail
    _ = η := ENNReal.add_halves η

private lemma exists_cutoff_approx_convCc1Graph (C : R2 → R2) (hC : IsAdmissibleVelocity C)
    {v : R2 → ℝ} (hv : IsC1W11 v) {ε : ℝ} (hε : 0 < ε) :
    ∃ p ∈ convCc1Graph C,
      dist ((hv.memLp).toLp v,
        (memLp_one_iff_integrable.mpr (hv.integrable_divR2_smul hC).neg).toLp
          (fun x ↦ -divR2 (fun z ↦ v z • C z) x)) p < ε := by
  have ⟨hv_cd, hv_int, _⟩ := (isC1W11_def v).mp hv
  let divVC : R2 → ℝ := fun x ↦ -divR2 (fun z ↦ v z • C z) x
  let f : L1R2 := (hv.memLp).toLp v
  let g : L1R2 := (memLp_one_iff_integrable.mpr (hv.integrable_divR2_smul hC).neg).toLp divVC
  let χ₀ : ContDiffBump (0 : R2) := ⟨1, 2, zero_lt_one, one_lt_two⟩
  let χ : ℕ → R2 → ℝ := fun k x ↦ χ₀ (((k : ℝ) + 1)⁻¹ • x)
  have hχ_cd : ∀ k : ℕ, ContDiff ℝ 1 (χ k) := fun k ↦
    (χ₀.contDiff (n := 1)).comp (contDiff_id.const_smul ((k : ℝ) + 1)⁻¹)
  have hχ_bd : ∀ (k : ℕ) (x : R2), |χ k x - 1| ≤ 1 := fun k x ↦ abs_le.mpr
    ⟨by linarith [χ₀.nonneg (x := ((k : ℝ) + 1)⁻¹ • x)],
     by linarith [χ₀.le_one (x := ((k : ℝ) + 1)⁻¹ • x)]⟩
  have hχ_ev : ∀ x : R2, ∀ᶠ k : ℕ in atTop, χ k x = 1 := fun x ↦ by
    filter_upwards [eventually_ge_atTop ⌈‖x‖⌉₊] with k hk
    have hx1 : ((k : ℝ) + 1)⁻¹ • x ∈ Metric.closedBall (0 : R2) 1 := by
      rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs,
        abs_of_pos (by positivity)]
      have hle : ‖x‖ ≤ (k : ℝ) + 1 :=
        (Nat.le_ceil ‖x‖).trans (Nat.cast_le.mpr hk) |>.trans (by linarith)
      exact inv_mul_le_one_of_le₀ hle (by positivity)
    exact χ₀.one_of_mem_closedBall hx1
  have hχ_grad : ∀ (k : ℕ) (x : R2),
      gradient (χ k) x = ((k : ℝ) + 1)⁻¹ • gradient χ₀ (((k : ℝ) + 1)⁻¹ • x) := fun k x ↦ by
    have hc := ((χ₀.contDiff (n := 1)).differentiable one_ne_zero _).hasFDerivAt.comp x
      ((hasFDerivAt_id x).const_smul ((k : ℝ) + 1)⁻¹)
    have hfd : HasFDerivAt (χ k) (((k : ℝ) + 1)⁻¹ • fderiv ℝ χ₀ (((k : ℝ) + 1)⁻¹ • x)) x := by
      simpa only [Function.comp_def, Pi.smul_apply, id_eq, ContinuousLinearMap.comp_smul,
        ContinuousLinearMap.comp_id] using hc
    simp only [gradient, hfd.fderiv, map_smul]
  obtain ⟨D_χ, hD_χ⟩ := (χ₀.hasCompactSupport.fderiv ℝ).exists_bound_of_continuous
    ((χ₀.contDiff (n := 1)).continuous_fderiv one_ne_zero)
  let D_χ' : ℝ := max D_χ 0
  have hgrad_bd : ∀ (k : ℕ) (x : R2), ‖gradient (χ k) x‖ ≤ D_χ' * ((k : ℝ) + 1)⁻¹ :=
    fun k x ↦ by
      rw [hχ_grad k x, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)]
      have hg0 : ‖gradient χ₀ (((k : ℝ) + 1)⁻¹ • x)‖ ≤ D_χ' := by
        rw [gradient, LinearIsometryEquiv.norm_map]; exact (hD_χ _).trans (le_max_left _ _)
      rw [mul_comm]; exact mul_le_mul_of_nonneg_right hg0 (by positivity)
  have hv_k_cd : ∀ k : ℕ, ContDiff ℝ 1 (fun x ↦ χ k x * v x) := fun k ↦ (hχ_cd k).mul hv_cd
  have hv_k_cpt : ∀ k : ℕ, HasCompactSupport (fun x ↦ χ k x * v x) := fun k ↦
    HasCompactSupport.of_support_subset_isCompact
      (isCompact_closedBall (0 : R2) (2 * ((k : ℝ) + 1))) fun x hx ↦ by
        by_contra hnot
        rw [Metric.mem_closedBall, dist_zero_right] at hnot
        have hnot2 : χ₀.rOut ≤ dist (((k : ℝ) + 1)⁻¹ • x) 0 := by
          rw [dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)]
          change (2 : ℝ) ≤ ((k : ℝ) + 1)⁻¹ * ‖x‖
          by_contra hlt
          push Not at hlt
          apply hnot
          calc ‖x‖ = ((k : ℝ) + 1) * (((k : ℝ) + 1)⁻¹ * ‖x‖) := by field_simp
            _ ≤ ((k : ℝ) + 1) * 2 := mul_le_mul_of_nonneg_left hlt.le (by positivity)
            _ = 2 * ((k : ℝ) + 1) := mul_comm _ _
        have h0 : χ k x = 0 := χ₀.zero_of_le_dist hnot2
        exact hx (by simp [h0])
  have hlim_v : Tendsto (fun k : ℕ ↦ ∫ x : R2, ‖(χ k x - 1) * v x‖) atTop (𝓝 0) :=
    (tendsto_integral_filter_of_dominated_convergence (fun x ↦ ‖v x‖)
      (F := fun (k : ℕ) (x : R2) ↦ ‖(χ k x - 1) * v x‖) (f := fun _ ↦ (0 : ℝ))
      (Eventually.of_forall fun k ↦
        ((((hχ_cd k).continuous.sub continuous_const).mul
          hv_cd.continuous).norm).aestronglyMeasurable)
      (Eventually.of_forall fun k ↦ ae_of_all _ fun x ↦ by
        rw [Real.norm_eq_abs, abs_norm, norm_mul, Real.norm_eq_abs]
        simpa using mul_le_mul_of_nonneg_right (hχ_bd k x) (norm_nonneg (v x)))
      hv_int.norm (ae_of_all _ fun x ↦ tendsto_const_nhds.congr'
        (by filter_upwards [hχ_ev x] with k h1; simp [h1]))).trans (by simp)
  have hdiv_int : Integrable divVC volume := (hv.integrable_divR2_smul hC).neg
  have hlim_div1 : Tendsto (fun k : ℕ ↦ ∫ x : R2, ‖(χ k x - 1) * divVC x‖) atTop (𝓝 0) :=
    (tendsto_integral_filter_of_dominated_convergence (fun x ↦ ‖divVC x‖)
      (F := fun (k : ℕ) (x : R2) ↦ ‖(χ k x - 1) * divVC x‖) (f := fun _ ↦ (0 : ℝ))
      (Eventually.of_forall fun k ↦
        ((((hχ_cd k).continuous.sub continuous_const).mul
          (continuous_divR2_smul_of_isC1W11 C hC hv)).norm).aestronglyMeasurable)
      (Eventually.of_forall fun k ↦ ae_of_all _ fun x ↦ by
        rw [Real.norm_eq_abs, abs_norm, norm_mul, Real.norm_eq_abs]
        simpa using mul_le_mul_of_nonneg_right (hχ_bd k x) (norm_nonneg (divVC x)))
      hdiv_int.norm (ae_of_all _ fun x ↦ tendsto_const_nhds.congr'
        (by filter_upwards [hχ_ev x] with k h1; simp [h1]))).trans (by simp)
  obtain ⟨M_C, _, hM_C⟩ := hC.norm_bounded
  let V₁ : ℝ := ∫ x : R2, ‖v x‖
  have hlim_div2 : Tendsto
      (fun k : ℕ ↦ (D_χ' * M_C * V₁) * ((k : ℝ) + 1)⁻¹) atTop (𝓝 0) := by
    simpa using tendsto_const_nhds.mul
      (tendsto_inv_atTop_zero.comp
        ((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add (tendsto_const_nhds (x := (1 : ℝ)))))
  obtain ⟨k, hk1, hk2, hk3⟩ :=
    ((hlim_v.eventually (gt_mem_nhds hε)).and
      ((hlim_div1.eventually (gt_mem_nhds (half_pos hε))).and
        (hlim_div2.eventually (gt_mem_nhds (half_pos hε))))).exists
  let vk : R2 → ℝ := fun x ↦ χ k x * v x
  let hvk_c1w11 := IsC1W11.of_contDiff_hasCompactSupport (hv_k_cd k) (hv_k_cpt k)
  let fk : L1R2 := hvk_c1w11.memLp.toLp vk
  let divVCk : R2 → ℝ := fun x ↦ -divR2 (fun z ↦ vk z • C z) x
  have hdivk_mem : MemLp divVCk 1 volume :=
    memLp_one_iff_integrable.mpr (hvk_c1w11.integrable_divR2_smul hC).neg
  let gk : L1R2 := hdivk_mem.toLp divVCk
  refine ⟨(fk, gk), ⟨vk, hv_k_cd k, hv_k_cpt k,
    MemLp.coeFn_toLp hvk_c1w11.memLp, MemLp.coeFn_toLp hdivk_mem⟩, ?_⟩
  rw [Prod.dist_eq, max_lt_iff]
  constructor
  · rw [dist_eq_norm, norm_l1_eq_integral]
    have hae : (fun x : R2 ↦ ‖((f - fk : L1R2) : R2 → ℝ) x‖) =ᵐ[volume]
        fun x ↦ ‖(χ k x - 1) * v x‖ := by
      filter_upwards [Lp.coeFn_sub f fk, MemLp.coeFn_toLp hv.memLp,
        MemLp.coeFn_toLp hvk_c1w11.memLp] with x h1 h2 h3
      rw [h1, Pi.sub_apply, h2, h3]
      rw [show v x - χ k x * v x = -((χ k x - 1) * v x) by ring, norm_neg]
    rw [integral_congr_ae hae]
    exact hk1
  · rw [dist_eq_norm, norm_l1_eq_integral]
    have hpt_div : ∀ x : R2, divVCk x - divVC x =
        (χ k x - 1) * divVC x - v x * ⟪gradient (χ k) x, C x⟫_ℝ := fun x ↦ by
      dsimp only [divVCk, divVC, vk]
      have hsm : (fun z ↦ (χ k z * v z) • C z) = fun z ↦ χ k z • (v z • C z) := funext fun z ↦
        mul_smul (χ k z) (v z) (C z)
      rw [hsm, divR2_smul ((hχ_cd k).differentiable one_ne_zero x)
        ((hv_cd.differentiable one_ne_zero x).fun_smul (hC.differentiable x))]
      simp only [inner_smul_right]; ring
    have hg_ae : (g : R2 → ℝ) =ᵐ[volume] divVC :=
      MemLp.coeFn_toLp (memLp_one_iff_integrable.mpr (hv.integrable_divR2_smul hC).neg)
    have hgk_ae : (gk : R2 → ℝ) =ᵐ[volume] divVCk := MemLp.coeFn_toLp hdivk_mem
    have hae_g : (fun x : R2 ↦ ‖((g - gk : L1R2) : R2 → ℝ) x‖) =ᵐ[volume]
        fun x ↦ ‖divVC x - divVCk x‖ := by
      filter_upwards [Lp.coeFn_sub g gk, hg_ae, hgk_ae] with x h1 h2 h3
      rw [h1, Pi.sub_apply, h2, h3]
    have hint2 : Integrable (fun x : R2 ↦ ‖v x * ⟪gradient (χ k) x, C x⟫_ℝ‖) volume := by
      refine (hv_int.norm.const_mul (D_χ' * ((k : ℝ) + 1)⁻¹ * M_C)).mono'
        ((hv_cd.continuous.mul (((InnerProductSpace.toDual ℝ R2).symm.continuous.comp
          ((hχ_cd k).continuous_fderiv one_ne_zero)).inner
          hC.continuous)).norm.aestronglyMeasurable)
        (ae_of_all _ fun x ↦ ?_)
      rw [norm_norm, norm_mul, mul_comm]
      refine mul_le_mul_of_nonneg_right ((norm_inner_le_norm _ _).trans ?_) (norm_nonneg _)
      exact mul_le_mul (hgrad_bd k x) (hM_C x) (norm_nonneg _) (by positivity)
    have hle2 : ∫ x : R2, ‖v x * ⟪gradient (χ k) x, C x⟫_ℝ‖ ≤
        (D_χ' * M_C * V₁) * ((k : ℝ) + 1)⁻¹ := by
      have hdom : ∫ x : R2, (D_χ' * M_C * ((k : ℝ) + 1)⁻¹) * ‖v x‖ =
          (D_χ' * M_C * V₁) * ((k : ℝ) + 1)⁻¹ := by
        rw [integral_const_mul]; dsimp only [V₁]; ring
      rw [← hdom]
      refine integral_mono hint2 (hv_int.norm.const_mul _) fun x ↦ ?_
      rw [norm_mul, mul_comm]
      calc ‖⟪gradient (χ k) x, C x⟫_ℝ‖ * ‖v x‖
          ≤ (‖gradient (χ k) x‖ * ‖C x‖) * ‖v x‖ :=
            mul_le_mul_of_nonneg_right (norm_inner_le_norm _ _) (norm_nonneg _)
        _ ≤ (D_χ' * ((k : ℝ) + 1)⁻¹ * M_C) * ‖v x‖ :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul (hgrad_bd k x) (hM_C x) (norm_nonneg _) (by positivity))
              (norm_nonneg _)
        _ = (D_χ' * M_C * ((k : ℝ) + 1)⁻¹) * ‖v x‖ := by ring
    have hint1 : Integrable (fun x : R2 ↦ ‖(χ k x - 1) * divVC x‖) volume :=
      (hdiv_int.norm.const_mul 1).mono'
        ((((hχ_cd k).continuous.sub continuous_const).mul
          (continuous_divR2_smul_of_isC1W11 C hC hv)).norm.aestronglyMeasurable)
        (ae_of_all _ fun x ↦ by
          rw [norm_norm, norm_mul, Real.norm_eq_abs, one_mul]
          simpa using mul_le_mul_of_nonneg_right (hχ_bd k x) (norm_nonneg (divVC x)))
    rw [integral_congr_ae hae_g]
    calc ∫ x : R2, ‖divVC x - divVCk x‖
        ≤ ∫ x : R2, (‖(χ k x - 1) * divVC x‖ + ‖v x * ⟪gradient (χ k) x, C x⟫_ℝ‖) := by
          refine integral_mono ((hdiv_int.sub (hvk_c1w11.integrable_divR2_smul hC).neg).norm)
            (hint1.add hint2) fun x ↦ ?_
          rw [norm_sub_rev, hpt_div x]
          exact norm_sub_le _ _
      _ = (∫ x : R2, ‖(χ k x - 1) * divVC x‖) +
            ∫ x : R2, ‖v x * ⟪gradient (χ k) x, C x⟫_ℝ‖ := integral_add hint1 hint2
      _ < ε / 2 + ε / 2 := add_lt_add hk2 (hle2.trans_lt hk3)
      _ = ε := add_halves ε

/-- Graph closure characterization (`Magal-article.tex:769`): the graph of `B_y` equals the
closure in `L¹(ℝ²) × L¹(ℝ²)` of the graph of `-∇ · (· C)` on `C¹_c(ℝ²)`. -/
theorem closure_convCc1Graph_eq_convGen_graph (C : R2 → R2) (hC : IsAdmissibleVelocity C) :
    closure (convCc1Graph C) = ((convGen C hC).graph : Set (L1R2 × L1R2)) := by
  refine Subset.antisymm ?_ ?_
  · have hsub : convCc1Graph C ⊆ ((convGen C hC).graph : Set (L1R2 × L1R2)) := by
      rintro ⟨f, g⟩ ⟨v, hv, hvc, hfv, hgv⟩
      have hmem : f ∈ (convGen C hC).domain :=
        mem_domain_convGen_of_contDiff_hasCompactSupport C hC hv hvc hfv
      exact (LinearPMap.mem_graph_iff (convGen C hC)).mpr
        ⟨⟨f, hmem⟩, rfl, convGen_apply_of_contDiff_hasCompactSupport C hC hv hvc hfv hgv hmem⟩
    have hclosed : IsClosed ((convGen C hC).graph : Set (L1R2 × L1R2)) := by
      rw [convGen_def]
      exact (convSemigroup C hC).toStronglyContinuousSemigroup.isClosed_generator
    exact closure_minimal hsub hclosed
  · rintro ⟨u, w⟩ hmem
    obtain ⟨⟨u', hu'⟩, rfl, hwu⟩ := (LinearPMap.mem_graph_iff (convGen C hC)).mp hmem
    subst hwu
    rw [Metric.mem_closure_iff]
    intro ε hε
    have hcomm := tendsto_lintegral_contFriedrichsCommutator_global C hC u'
    have hm_u : Tendsto (fun n : ℕ ↦
        eLpNorm (mollifySpace volume (mollifierScale n) (mollifierScale_pos n) (u' : R2 → ℝ) -
          (u' : R2 → ℝ)) 1 volume) atTop (𝓝 0) :=
      ContinuityTransportProof.tendsto_mollifySpace_eLpNorm_sub ENNReal.one_ne_top (Lp.memLp u')
    have hm_w : Tendsto (fun n : ℕ ↦
        eLpNorm (mollifySpace volume (mollifierScale n) (mollifierScale_pos n)
          (convGen C hC ⟨u', hu'⟩ : R2 → ℝ) - (convGen C hC ⟨u', hu'⟩ : R2 → ℝ)) 1 volume)
        atTop (𝓝 0) :=
      ContinuityTransportProof.tendsto_mollifySpace_eLpNorm_sub ENNReal.one_ne_top
        (Lp.memLp (convGen C hC ⟨u', hu'⟩))
    have he2 : (0 : ℝ≥0∞) < ENNReal.ofReal (ε / 2) := ENNReal.ofReal_pos.mpr (half_pos hε)
    have he4 : (0 : ℝ≥0∞) < ENNReal.ofReal (ε / 4) := ENNReal.ofReal_pos.mpr (by positivity)
    obtain ⟨n, hn_u, hn_w, hn_c⟩ :=
      ((hm_u.eventually (gt_mem_nhds he2)).and
        ((hm_w.eventually (gt_mem_nhds he4)).and
          (hcomm.eventually (gt_mem_nhds he4)))).exists
    let δ := mollifierScale n
    let hδ := mollifierScale_pos n
    let un := mollifySpace volume δ hδ (u' : R2 → ℝ)
    let wn := mollifySpace volume δ hδ (convGen C hC ⟨u', hu'⟩ : R2 → ℝ)
    let hun := isC1W11_mollifySpace δ hδ u'
    let fn : L1R2 := hun.memLp.toLp un
    let divVCn : R2 → ℝ := fun x ↦ -divR2 (fun z ↦ un z • C z) x
    have hdivn_mem : MemLp divVCn 1 volume :=
      memLp_one_iff_integrable.mpr (hun.integrable_divR2_smul hC).neg
    let gn : L1R2 := hdivn_mem.toLp divVCn
    have hdu : dist u' fn < ε / 2 := by
      rw [dist_eq_norm, ← ENNReal.ofReal_lt_ofReal_iff (half_pos hε), ofReal_norm,
        Lp.eNorm_def, eLpNorm_one_eq_lintegral_eNorm (Lp.aestronglyMeasurable _)]
      have heq_u : ∫⁻ x : R2, ‖((u' - fn : L1R2) : R2 → ℝ) x‖ₑ =
          eLpNorm (un - (u' : R2 → ℝ)) 1 volume := by
        rw [eLpNorm_one_eq_lintegral_eNorm]
        · refine lintegral_congr_ae ?_
          filter_upwards [Lp.coeFn_sub u' fn, MemLp.coeFn_toLp hun.memLp] with x h1 h2
          rw [h1, Pi.sub_apply, h2, Pi.sub_apply, eNorm_sub_rev]
        · exact hun.memLp.aestronglyMeasurable.sub (Lp.aestronglyMeasurable u')
      rw [heq_u]
      exact hn_u
    have hdw : dist (convGen C hC ⟨u', hu'⟩) gn < ε / 2 := by
      rw [dist_eq_norm, ← ENNReal.ofReal_lt_ofReal_iff (half_pos hε), ofReal_norm,
        Lp.eNorm_def, eLpNorm_one_eq_lintegral_eNorm (Lp.aestronglyMeasurable _)]
      have hwn_mem := ContinuityTransportProof.mollifySpace_memLp δ hδ 1 le_rfl
        (Lp.memLp (convGen C hC ⟨u', hu'⟩))
      have hcomm_id : ∀ x : R2, ‖(convGen C hC ⟨u', hu'⟩ : R2 → ℝ) x - divVCn x‖ₑ ≤
          ‖wn x - (convGen C hC ⟨u', hu'⟩ : R2 → ℝ) x‖ₑ +
            ‖ContinuityTransportProof.contFriedrichsCommutator δ hδ C (fderiv ℝ C)
              (u' : R2 → ℝ) x‖ₑ := fun x ↦ by
        have hrel : (convGen C hC ⟨u', hu'⟩ : R2 → ℝ) x - divVCn x =
            ((convGen C hC ⟨u', hu'⟩ : R2 → ℝ) x - wn x) +
              ContinuityTransportProof.contFriedrichsCommutator δ hδ C (fderiv ℝ C)
                (u' : R2 → ℝ) x := by
          have hm := mollifySpace_convGen_add_divR2_eq_commutator C hC hu' δ hδ x
          dsimp only [wn, divVCn]
          linarith
        rw [hrel]
        exact (eNorm_add_le _ _).trans_eq (by rw [eNorm_sub_rev])
      have hgn_ae : (gn : R2 → ℝ) =ᵐ[volume] divVCn := MemLp.coeFn_toLp hdivn_mem
      have heq_w : ∫⁻ x : R2, ‖((convGen C hC ⟨u', hu'⟩ - gn : L1R2) : R2 → ℝ) x‖ₑ =
          ∫⁻ x : R2, ‖(convGen C hC ⟨u', hu'⟩ : R2 → ℝ) x - divVCn x‖ₑ := by
        refine lintegral_congr_ae ?_
        filter_upwards [Lp.coeFn_sub (convGen C hC ⟨u', hu'⟩) gn, hgn_ae] with x h1 h2
        rw [h1, Pi.sub_apply, h2]
      have hwn_eq : ∫⁻ x : R2, ‖wn x - (convGen C hC ⟨u', hu'⟩ : R2 → ℝ) x‖ₑ =
          eLpNorm (wn - (convGen C hC ⟨u', hu'⟩ : R2 → ℝ)) 1 volume :=
        (eLpNorm_one_eq_lintegral_eNorm
          (hwn_mem.aestronglyMeasurable.sub (Lp.aestronglyMeasurable _))).symm
      calc ∫⁻ x : R2, ‖((convGen C hC ⟨u', hu'⟩ - gn : L1R2) : R2 → ℝ) x‖ₑ
          = ∫⁻ x : R2, ‖(convGen C hC ⟨u', hu'⟩ : R2 → ℝ) x - divVCn x‖ₑ := heq_w
        _ ≤ ∫⁻ x : R2, (‖wn x - (convGen C hC ⟨u', hu'⟩ : R2 → ℝ) x‖ₑ +
              ‖ContinuityTransportProof.contFriedrichsCommutator δ hδ C (fderiv ℝ C)
                (u' : R2 → ℝ) x‖ₑ) := lintegral_mono hcomm_id
        _ = (∫⁻ x : R2, ‖wn x - (convGen C hC ⟨u', hu'⟩ : R2 → ℝ) x‖ₑ) +
              ∫⁻ x : R2, ‖ContinuityTransportProof.contFriedrichsCommutator δ hδ C (fderiv ℝ C)
                (u' : R2 → ℝ) x‖ₑ :=
            lintegral_add_left'
              (hwn_mem.aestronglyMeasurable.sub (Lp.aestronglyMeasurable _)).eNorm _
        _ < ENNReal.ofReal (ε / 4) + ENNReal.ofReal (ε / 4) := by
            rw [hwn_eq]; exact ENNReal.add_lt_add hn_w hn_c
        _ = ENNReal.ofReal (ε / 2) := by
            rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
            congr 1; ring
    obtain ⟨p, hp_mem, hp_dist⟩ := exists_cutoff_approx_convCc1Graph C hC hun (half_pos hε)
    refine ⟨p, hp_mem, ?_⟩
    have hmid : dist (u', convGen C hC ⟨u', hu'⟩) (fn, gn) < ε / 2 := by
      rw [Prod.dist_eq, max_lt_iff]
      exact ⟨hdu, hdw⟩
    calc dist (u', convGen C hC ⟨u', hu'⟩) p
        ≤ dist (u', convGen C hC ⟨u', hu'⟩) (fn, gn) + dist (fn, gn) p := dist_triangle _ _ _
      _ < ε / 2 + ε / 2 := add_lt_add hmid hp_dist
      _ = ε := add_halves ε

end Papers.arxiv_2309_17030

end
