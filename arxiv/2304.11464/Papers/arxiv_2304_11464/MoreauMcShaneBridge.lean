module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hassaan Hashmi, Spyridon Pougkakiotis,
   Dionysios S. Kalogerias, "Model-Free Learning of Two-Stage Beamformers for Passive IRS-Aided
   Network Design", arXiv:2304.11464 (v1), https://arxiv.org/abs/2304.11464. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2304_11464.PreliminaryResults
public import PaperLib.Optimization.NonsmoothOptimization.ConvexMcShane

import Mathlib.Analysis.Calculus.MeanValue

/-!
# Global Lipschitz Continuity, Convex McShane Extension, and Moreau Envelope Bridge

Global Lipschitz continuity of the first-stage objective `firstStageObj`, construction of a globally
`rho`-weakly convex continuous extension `firstStageGlobalNegExt` via `convexMcShaneExtension`, and
Moreau-envelope / proximal-map calculus lemmas (`proxMapPhi_mem`, `moreauEnvPhi_eq_add_div`,
`moreauEnvPhi_add_le`, `moreauEnvPhi_add_le_self`, `hasGradientAt_moreauEnvPhi`,
`gradient_moreauEnvPhi`, `lipschitzWith_gradient_moreauEnvPhi`, `le_moreauEnvPhi`) for Section III
of Hashmi–Pougkakiotis–Kalogerias (`arXiv:2304.11464` v1). All results use standard Lean axioms.
-/

public section

noncomputable section

namespace Papers.arxiv_2304_11464

open Filter MeasureTheory Metric ProbabilityTheory Set Topology
open scoped ENNReal Gradient NNReal RealInnerProductSpace

/-! ### Uniform Wirtinger Cogradient Bounds and First-Stage Lipschitz Continuity -/

section McShaneBridge

variable {S M_U : ℕ} {Ξ Ω : Type*}

/-- Upgrades a pointwise-in-`(θ, W)` `P`-a.e. bound on `‖wirtingerCograd F W (H θ (ω ξ))‖` to
a single `P`-a.e. event holding simultaneously for all `(θ, W) ∈ Θ × Wset`, using countable dense
subsets and continuity. -/
theorem ae_forall_mem_wirtingerCograd_le [MeasurableSpace Ξ]
    {P : Measure Ξ} {ω : Ξ → Ω}
    {F : EuclideanSpace ℂ (Fin M_U) → EuclideanSpace ℂ (Fin M_U) → ℝ}
    {Wset : Set (EuclideanSpace ℂ (Fin M_U))} {Θ : Set (EuclideanSpace ℝ (Fin S))}
    {H : EuclideanSpace ℝ (Fin S) → Ω → EuclideanSpace ℂ (Fin M_U)}
    {𝒰 : Set (EuclideanSpace ℝ (Fin S))} {B_H L_H0 L_H1 : ℝ} {rho_tilde : Ξ → ℝ}
    (hA : AssumptionA P ω F Wset Θ H 𝒰 B_H L_H0 L_H1 rho_tilde)
    {B_F : ℝ}
    (hBF : ∀ θ ∈ Θ, ∀ W ∈ Wset, ∀ᵐ ξ ∂P, ‖wirtingerCograd F W (H θ (ω ξ))‖ ≤ B_F) :
    ∀ᵐ ξ ∂P, ∀ θ ∈ Θ, ∀ W ∈ Wset, ‖wirtingerCograd F W (H θ (ω ξ))‖ ≤ B_F := by
  rw [assumptionA_iff] at hA
  rcases hA with ⟨hF, _, ⟨h𝒰, hΘ𝒰, _, _, _, _, hae⟩, _, _⟩
  obtain ⟨DW, hDW_count, hDW_sub, hDW_dense⟩ :=
    TopologicalSpace.exists_countable_dense_subset Wset
  obtain ⟨DΘ, hDΘ_count, hDΘ_sub, hDΘ_dense⟩ :=
    TopologicalSpace.exists_countable_dense_subset Θ
  have hD_ae : ∀ᵐ ξ ∂P, ∀ θ ∈ DΘ, ∀ W ∈ DW,
      ‖wirtingerCograd F W (H θ (ω ξ))‖ ≤ B_F :=
    (ae_ball_iff hDΘ_count).2 fun θ hθ ↦ (ae_ball_iff hDW_count).2 fun W hW ↦
      hBF θ (hDΘ_sub hθ) W (hDW_sub hW)
  let Φ : EuclideanSpace ℂ (Fin M_U) × EuclideanSpace ℂ (Fin M_U) → ℝ :=
    fun p ↦ ‖wirtingerCograd F p.1 p.2‖
  have hcontF : Continuous Φ := (continuous_wirtingerCograd (hF.of_le (by norm_num))).norm
  filter_upwards [hae, hD_ae] with ξ ⟨hHcd, _⟩ hD_bd θ hθ W hW
  obtain ⟨u, hu_mem, hu_lim⟩ := mem_closure_iff_seq_limit.1 (hDΘ_dense hθ)
  obtain ⟨v, hv_mem, hv_lim⟩ := mem_closure_iff_seq_limit.1 (hDW_dense hW)
  have hHcont : ContinuousAt (fun θ' ↦ H θ' (ω ξ)) θ :=
    hHcd.continuousOn.continuousAt (h𝒰.mem_nhds (hΘ𝒰 hθ))
  have hlim : Tendsto (fun n ↦ Φ (v n, H (u n) (ω ξ))) atTop
      (𝓝 (Φ (W, H θ (ω ξ)))) :=
    (hcontF.tendsto (W, H θ (ω ξ))).comp (hv_lim.prodMk_nhds (hHcont.tendsto.comp hu_lim))
  exact le_of_tendsto hlim (Eventually.of_forall fun n ↦
    hD_bd (u n) (hu_mem n) (v n) (hv_mem n))

/-- Nonnegativity of any `P`-a.e. Wirtinger cogradient upper bound `B_F` under `AssumptionA` and
`[IsProbabilityMeasure P]`. -/
theorem nonneg_of_wirtingerCograd_bound [MeasurableSpace Ξ]
    {P : Measure Ξ} [IsProbabilityMeasure P] {ω : Ξ → Ω}
    {F : EuclideanSpace ℂ (Fin M_U) → EuclideanSpace ℂ (Fin M_U) → ℝ}
    {Wset : Set (EuclideanSpace ℂ (Fin M_U))} {Θ : Set (EuclideanSpace ℝ (Fin S))}
    {H : EuclideanSpace ℝ (Fin S) → Ω → EuclideanSpace ℂ (Fin M_U)}
    {𝒰 : Set (EuclideanSpace ℝ (Fin S))} {B_H L_H0 L_H1 : ℝ} {rho_tilde : Ξ → ℝ}
    (hA : AssumptionA P ω F Wset Θ H 𝒰 B_H L_H0 L_H1 rho_tilde)
    {B_F : ℝ}
    (hBF : ∀ θ ∈ Θ, ∀ W ∈ Wset, ∀ᵐ ξ ∂P, ‖wirtingerCograd F W (H θ (ω ξ))‖ ≤ B_F) :
    0 ≤ B_F := by
  have hA' := hA; rw [assumptionA_iff] at hA'
  rcases hA' with ⟨_, ⟨_, _, ⟨θ₀, hθ₀⟩, _, ⟨W₀, hW₀⟩⟩, _, _, _⟩
  obtain ⟨ξ, hξ⟩ := (hBF θ₀ hθ₀ W₀ hW₀).exists
  exact (norm_nonneg _).trans hξ

private lemma piLp_sum_apply {𝕜 ι α : Type*} [RCLike 𝕜] (s : Finset α)
    (f : α → EuclideanSpace 𝕜 ι) (i : ι) :
    (∑ a ∈ s, f a) i = ∑ a ∈ s, f a i := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty, PiLp.zero_apply, Finset.sum_empty]
  | insert a s ha ih => rw [Finset.sum_insert ha, PiLp.add_apply, ih, Finset.sum_insert ha]

private lemma euclideanSpace_real_eq_sum (v : EuclideanSpace ℝ (Fin S)) :
    v = ∑ s : Fin S, v s • EuclideanSpace.single s (1 : ℝ) := by
  classical
  ext i
  rw [piLp_sum_apply]
  symm
  refine (Finset.sum_eq_single i (fun j _ hj ↦ ?_) (by simp)).trans ?_
  · simp [EuclideanSpace.single, hj.symm]
  · simp [EuclideanSpace.single]

private lemma cogradPairing_sum (s : Finset (Fin S))
    (c : EuclideanSpace ℂ (Fin M_U)) (f : Fin S → EuclideanSpace ℂ (Fin M_U)) :
    cogradPairing c (∑ i ∈ s, f i) = ∑ i ∈ s, cogradPairing c (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [cogradPairing_apply]
  | insert a s ha ih =>
      rw [Finset.sum_insert ha, cogradPairing_add_right, Finset.sum_insert ha, ih]

private lemma real_inner_compWirtingerGrad_eq
    (F : EuclideanSpace ℂ (Fin M_U) → EuclideanSpace ℂ (Fin M_U) → ℝ)
    (H : EuclideanSpace ℝ (Fin S) → Ω → EuclideanSpace ℂ (Fin M_U))
    (θ : EuclideanSpace ℝ (Fin S)) (w₀ : Ω) (W : EuclideanSpace ℂ (Fin M_U))
    (v : EuclideanSpace ℝ (Fin S)) :
    ⟪compWirtingerGrad F H θ w₀ W, v⟫ =
      2 * cogradPairing (wirtingerCograd F W (H θ w₀))
        (fderiv ℝ (fun θ' ↦ H θ' w₀) θ v) := by
  have hinner : ⟪compWirtingerGrad F H θ w₀ W, v⟫ =
      ∑ s : Fin S, v s * compWirtingerGrad F H θ w₀ W s := by
    rw [PiLp.inner_apply]; exact Finset.sum_congr rfl fun s _ ↦ by simp
  rw [hinner]
  conv_lhs =>
    arg 2; ext s
    rw [compWirtingerGrad_apply, ← mul_assoc, mul_comm (v s) 2, mul_assoc,
      ← cogradPairing_smul_right, ← map_smul]
  rw [← Finset.mul_sum, ← cogradPairing_sum, ← map_sum, ← euclideanSpace_real_eq_sum v]

private lemma abs_secondStageObj_sub_le_on
    {F : EuclideanSpace ℂ (Fin M_U) → EuclideanSpace ℂ (Fin M_U) → ℝ}
    (hF : ContDiff ℝ 2 (Function.uncurry F))
    {H₀ : EuclideanSpace ℝ (Fin S) → EuclideanSpace ℂ (Fin M_U)}
    {Θ 𝒰 : Set (EuclideanSpace ℝ (Fin S))}
    (hΘc : Convex ℝ Θ) (h𝒰 : IsOpen 𝒰) (hΘ𝒰 : Θ ⊆ 𝒰)
    (hHcd : ContDiffOn ℝ 2 H₀ 𝒰)
    {L_H0 B_F : ℝ} (hL0 : 0 ≤ L_H0)
    (hHlip0 : ∀ θ₁ ∈ Θ, ∀ θ₂ ∈ Θ, ‖H₀ θ₁ - H₀ θ₂‖ ≤ L_H0 * ‖θ₁ - θ₂‖)
    {W : EuclideanSpace ℂ (Fin M_U)}
    (hBF : ∀ θ ∈ Θ, ‖wirtingerCograd F W (H₀ θ)‖ ≤ B_F)
    {θ₁ θ₂ : EuclideanSpace ℝ (Fin S)} (hθ₁ : θ₁ ∈ Θ) (hθ₂ : θ₂ ∈ Θ) :
    |F W (H₀ θ₁) - F W (H₀ θ₂)| ≤ 2 * B_F * L_H0 * ‖θ₁ - θ₂‖ := by
  let γ : ℝ → EuclideanSpace ℝ (Fin S) := fun t ↦ θ₁ + t • (θ₂ - θ₁)
  have hγ_mem : ∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ Θ := fun t ht ↦ by
    have h := hΘc hθ₁ hθ₂ (sub_nonneg.2 ht.2) ht.1 (by ring)
    rwa [show (1 - t) • θ₁ + t • θ₂ = γ t by simp only [γ]; module] at h
  have hγ_deriv : ∀ t : ℝ, HasDerivAt γ (θ₂ - θ₁) t := fun t ↦
    (((hasDerivAt_id t).smul_const (θ₂ - θ₁)).const_add θ₁).congr_deriv (one_smul ℝ _)
  let ω₀ : Unit := ()
  let H' : EuclideanSpace ℝ (Fin S) → Unit → EuclideanSpace ℂ (Fin M_U) := fun θ _ ↦ H₀ θ
  let g : ℝ → ℝ := fun t ↦ F W (H₀ (γ t))
  let g' : ℝ → ℝ := fun t ↦ ⟪compWirtingerGrad F H' (γ t) ω₀ W, θ₂ - θ₁⟫
  have hline_bd : ∀ t ∈ Icc (0 : ℝ) 1,
      ‖fderiv ℝ H₀ (γ t) (θ₂ - θ₁)‖ ≤ L_H0 * ‖θ₂ - θ₁‖ := fun t ht ↦ by
    have hHdiff : DifferentiableAt ℝ H₀ (γ t) :=
      (hHcd.contDiffAt (h𝒰.mem_nhds (hΘ𝒰 (hγ_mem t ht)))).differentiableAt (by norm_num)
    have hslope := hasDerivAt_iff_tendsto_slope.1
      (hHdiff.hasFDerivAt.comp_hasDerivAt t (hγ_deriv t))
    have hne_I : (𝓝[Icc (0 : ℝ) 1 \ {t}] t).NeBot := by
      rcases eq_or_lt_of_le ht.2 with rfl | ht1
      · have hnb : (𝓝[Ico (0 : ℝ) 1] 1).NeBot := mem_closure_iff_nhdsWithin_neBot.1
          (by rw [closure_Ico zero_ne_one]; exact right_mem_Icc.2 zero_le_one)
        exact hnb.mono (nhdsWithin_mono 1
          (show Ico (0 : ℝ) 1 ⊆ Icc 0 1 \ {1} from fun _ hs ↦ ⟨⟨hs.1, hs.2.le⟩, hs.2.ne⟩))
      · have hnb : (𝓝[Ioc t 1] t).NeBot := mem_closure_iff_nhdsWithin_neBot.1
          (by rw [closure_Ioc ht1.ne]; exact left_mem_Icc.2 ht1.le)
        exact hnb.mono (nhdsWithin_mono t
          (show Ioc t 1 ⊆ Icc 0 1 \ {t} from fun _ hs ↦
            ⟨⟨ht.1.trans hs.1.le, hs.2⟩, hs.1.ne'⟩))
    have hslope_bd : ∀ᶠ s in 𝓝[Icc (0 : ℝ) 1 \ {t}] t,
        ‖(s - t)⁻¹ • (H₀ (γ s) - H₀ (γ t))‖ ≤ L_H0 * ‖θ₂ - θ₁‖ := by
      filter_upwards [self_mem_nhdsWithin] with s ⟨hsI, hst⟩
      have hst0 : s - t ≠ 0 := sub_ne_zero.2 hst
      have h := hHlip0 (γ s) (hγ_mem s hsI) (γ t) (hγ_mem t ht)
      rw [show γ s - γ t = (s - t) • (θ₂ - θ₁) by simp only [γ]; module,
        norm_smul, Real.norm_eq_abs] at h
      rw [norm_smul, norm_inv, Real.norm_eq_abs]
      calc |s - t|⁻¹ * ‖H₀ (γ s) - H₀ (γ t)‖
          ≤ |s - t|⁻¹ * (L_H0 * (|s - t| * ‖θ₂ - θ₁‖)) :=
            mul_le_mul_of_nonneg_left h (inv_nonneg.2 (abs_nonneg _))
        _ = L_H0 * ‖θ₂ - θ₁‖ := by field_simp [abs_ne_zero.2 hst0]
    have hsub : Icc (0 : ℝ) 1 \ {t} ⊆ ({t}ᶜ : Set ℝ) := fun _ h ↦ h.2
    exact le_of_tendsto (hslope.norm.mono_left (nhdsWithin_mono t hsub)) hslope_bd
  have hg_deriv : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt g (g' t) t := fun t ht ↦ by
    have hHdiff : DifferentiableAt ℝ (fun θ' ↦ H' θ' ω₀) (γ t) :=
      (hHcd.contDiffAt (h𝒰.mem_nhds (hΘ𝒰 (hγ_mem t ht)))).differentiableAt (by norm_num)
    have hG := hasGradientAt_secondStageObj (F := F) (H := H') (θ := γ t) (w₀ := ω₀) (W := W)
      (hF.differentiable (by norm_num) (W, H₀ (γ t))) hHdiff
    have hG' := hG.hasFDerivAt.comp_hasDerivAt t (hγ_deriv t)
    simpa [g, g', H', Function.comp_def, InnerProductSpace.toDual_apply_apply] using hG'
  have hg'_bd : ∀ t ∈ Icc (0 : ℝ) 1, ‖g' t‖ ≤ 2 * B_F * L_H0 * ‖θ₁ - θ₂‖ := fun t ht ↦ by
    rw [Real.norm_eq_abs]
    change |⟪compWirtingerGrad F H' (γ t) ω₀ W, θ₂ - θ₁⟫| ≤ _
    rw [real_inner_compWirtingerGrad_eq, abs_mul, abs_two, norm_sub_rev θ₁ θ₂]
    calc 2 * |cogradPairing (wirtingerCograd F W (H' (γ t) ω₀))
          (fderiv ℝ (fun θ' ↦ H' θ' ω₀) (γ t) (θ₂ - θ₁))|
        ≤ 2 * (‖fderiv ℝ H₀ (γ t) (θ₂ - θ₁)‖ * ‖wirtingerCograd F W (H₀ (γ t))‖) := by
          gcongr; exact abs_cogradPairing_le _ _
      _ ≤ 2 * ((L_H0 * ‖θ₂ - θ₁‖) * B_F) := by
          gcongr
          · exact hline_bd t ht
          · exact hBF (γ t) (hγ_mem t ht)
      _ = 2 * B_F * L_H0 * ‖θ₂ - θ₁‖ := by ring
  have hmvt := (convex_Icc (0 : ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun t ht ↦ (hg_deriv t ht).hasDerivWithinAt) hg'_bd
    (left_mem_Icc.2 zero_le_one) (right_mem_Icc.2 zero_le_one)
  have h10 : ‖(1 : ℝ) - 0‖ = 1 := by norm_num
  have hg0 : g 0 = F W (H₀ θ₁) := by simp [g, γ]
  have hg1 : g 1 = F W (H₀ θ₂) := by simp [g, γ]
  rw [hg1, hg0, h10, mul_one, Real.norm_eq_abs, abs_sub_comm] at hmvt
  exact hmvt

/-- **Global Lipschitz continuity of `firstStageObj` on `Θ`**: under `AssumptionA` (`P` a
probability measure) and a `P`-a.e. Wirtinger cogradient bound `B_F` on `Θ × Wset`,
`firstStageObj P ω F Wset H` is `(2 * B_F * L_H0)`-Lipschitz on `Θ`. -/
theorem firstStageObj_lipschitzOn [MeasurableSpace Ξ]
    {P : Measure Ξ} [IsProbabilityMeasure P] {ω : Ξ → Ω}
    {F : EuclideanSpace ℂ (Fin M_U) → EuclideanSpace ℂ (Fin M_U) → ℝ}
    {Wset : Set (EuclideanSpace ℂ (Fin M_U))} {Θ : Set (EuclideanSpace ℝ (Fin S))}
    {H : EuclideanSpace ℝ (Fin S) → Ω → EuclideanSpace ℂ (Fin M_U)}
    {𝒰 : Set (EuclideanSpace ℝ (Fin S))} {B_H L_H0 L_H1 : ℝ} {rho_tilde : Ξ → ℝ}
    (hA : AssumptionA P ω F Wset Θ H 𝒰 B_H L_H0 L_H1 rho_tilde)
    {B_F : ℝ}
    (hBF : ∀ θ ∈ Θ, ∀ W ∈ Wset, ∀ᵐ ξ ∂P, ‖wirtingerCograd F W (H θ (ω ξ))‖ ≤ B_F) :
    ∀ θ₁ ∈ Θ, ∀ θ₂ ∈ Θ,
      |firstStageObj P ω F Wset H θ₁ - firstStageObj P ω F Wset H θ₂| ≤
        2 * B_F * L_H0 * ‖θ₁ - θ₂‖ := by
  have _ := nonneg_of_wirtingerCograd_bound hA hBF
  have hae_BF := ae_forall_mem_wirtingerCograd_le hA hBF
  have hA' := hA; rw [assumptionA_iff] at hA'
  rcases hA' with ⟨hF, ⟨_, hΘc, _, hWc, hWne⟩, ⟨h𝒰, hΘ𝒰, _, hL0, _, _, hae3⟩, _, hmem, _⟩
  have hF_W : ∀ z : EuclideanSpace ℂ (Fin M_U), Continuous (fun W ↦ F W z) := fun z ↦
    hF.continuous.comp (continuous_id.prodMk continuous_const)
  intro θ₁ hθ₁ θ₂ hθ₂
  have hint₁ : Integrable (fun ξ ↦ secondStageVal F Wset H θ₁ (ω ξ)) P :=
    (hmem θ₁ hθ₁).integrable one_le_two
  have hint₂ : Integrable (fun ξ ↦ secondStageVal F Wset H θ₂ (ω ξ)) P :=
    (hmem θ₂ hθ₂).integrable one_le_two
  have hae_val : ∀ᵐ ξ ∂P,
      |secondStageVal F Wset H θ₁ (ω ξ) - secondStageVal F Wset H θ₂ (ω ξ)| ≤
        2 * B_F * L_H0 * ‖θ₁ - θ₂‖ := by
    filter_upwards [hae3, hae_BF] with ξ ⟨hHcd, _, hHlip0, _⟩ hBFξ
    have hobj : ∀ W ∈ Wset,
        |F W (H θ₁ (ω ξ)) - F W (H θ₂ (ω ξ))| ≤ 2 * B_F * L_H0 * ‖θ₁ - θ₂‖ := fun W hW ↦
      abs_secondStageObj_sub_le_on hF hΘc h𝒰 hΘ𝒰 hHcd hL0 hHlip0
        (fun θ hθ ↦ hBFξ θ hθ W hW) hθ₁ hθ₂
    have hbd1 : BddAbove ((fun W ↦ F W (H θ₁ (ω ξ))) '' Wset) :=
      (hWc.image (hF_W (H θ₁ (ω ξ)))).bddAbove
    have hbd2 : BddAbove ((fun W ↦ F W (H θ₂ (ω ξ))) '' Wset) :=
      (hWc.image (hF_W (H θ₂ (ω ξ)))).bddAbove
    obtain ⟨W₀, hW₀⟩ := hWne
    rw [secondStageVal_apply, secondStageVal_apply, abs_le]
    refine ⟨?_, ?_⟩
    · have hle : sSup ((fun W ↦ F W (H θ₂ (ω ξ))) '' Wset) ≤
          sSup ((fun W ↦ F W (H θ₁ (ω ξ))) '' Wset) + 2 * B_F * L_H0 * ‖θ₁ - θ₂‖ := by
        refine csSup_le ⟨F W₀ (H θ₂ (ω ξ)), W₀, hW₀, rfl⟩ ?_
        rintro _ ⟨W, hW, rfl⟩
        have h1 := (abs_le.1 (hobj W hW)).1
        have h2 : F W (H θ₁ (ω ξ)) ≤ sSup ((fun W' ↦ F W' (H θ₁ (ω ξ))) '' Wset) :=
          le_csSup hbd1 ⟨W, hW, rfl⟩
        linarith
      linarith
    · have hle : sSup ((fun W ↦ F W (H θ₁ (ω ξ))) '' Wset) ≤
          sSup ((fun W ↦ F W (H θ₂ (ω ξ))) '' Wset) + 2 * B_F * L_H0 * ‖θ₁ - θ₂‖ := by
        refine csSup_le ⟨F W₀ (H θ₁ (ω ξ)), W₀, hW₀, rfl⟩ ?_
        rintro _ ⟨W, hW, rfl⟩
        have h1 := (abs_le.1 (hobj W hW)).2
        have h2 : F W (H θ₂ (ω ξ)) ≤ sSup ((fun W' ↦ F W' (H θ₂ (ω ξ))) '' Wset) :=
          le_csSup hbd2 ⟨W, hW, rfl⟩
        linarith
      linarith
  rw [firstStageObj_apply, firstStageObj_apply, ← integral_sub hint₁ hint₂]
  calc |∫ ξ, (secondStageVal F Wset H θ₁ (ω ξ) -
        secondStageVal F Wset H θ₂ (ω ξ)) ∂P|
      ≤ ∫ ξ, ‖secondStageVal F Wset H θ₁ (ω ξ) -
          secondStageVal F Wset H θ₂ (ω ξ)‖ ∂P := by
        simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm
          (fun ξ ↦ secondStageVal F Wset H θ₁ (ω ξ) - secondStageVal F Wset H θ₂ (ω ξ))
    _ ≤ ∫ _ : Ξ, 2 * B_F * L_H0 * ‖θ₁ - θ₂‖ ∂P := by
        refine integral_mono_ae (hint₁.sub hint₂).norm (integrable_const _) ?_
        filter_upwards [hae_val] with ξ hξ
        simpa only [Real.norm_eq_abs] using hξ
    _ = 2 * B_F * L_H0 * ‖θ₁ - θ₂‖ := by simp

/-- **Lipschitz continuity of `firstStageObj` from a `closedBall` Wirtinger cogradient bound**.
-/
theorem firstStageObj_lipschitzOn_of_closedBall [MeasurableSpace Ξ]
    {P : Measure Ξ} [IsProbabilityMeasure P] {ω : Ξ → Ω}
    {F : EuclideanSpace ℂ (Fin M_U) → EuclideanSpace ℂ (Fin M_U) → ℝ}
    {Wset : Set (EuclideanSpace ℂ (Fin M_U))} {Θ : Set (EuclideanSpace ℝ (Fin S))}
    {H : EuclideanSpace ℝ (Fin S) → Ω → EuclideanSpace ℂ (Fin M_U)}
    {𝒰 : Set (EuclideanSpace ℝ (Fin S))} {B_H L_H0 L_H1 : ℝ} {rho_tilde : Ξ → ℝ}
    (hA : AssumptionA P ω F Wset Θ H 𝒰 B_H L_H0 L_H1 rho_tilde)
    {B_F : ℝ}
    (hBF : ∀ W ∈ Wset, ∀ z ∈ Metric.closedBall (0 : EuclideanSpace ℂ (Fin M_U)) B_H,
      ‖wirtingerCograd F W z‖ ≤ B_F) :
    ∀ θ₁ ∈ Θ, ∀ θ₂ ∈ Θ,
      |firstStageObj P ω F Wset H θ₁ - firstStageObj P ω F Wset H θ₂| ≤
        2 * B_F * L_H0 * ‖θ₁ - θ₂‖ := by
  refine firstStageObj_lipschitzOn hA fun θ hθ W hW ↦ ?_
  have hA' := hA; rw [assumptionA_iff] at hA'
  filter_upwards [hA'.2.2.1.2.2.2.2.2.2] with ξ ⟨_, hbd, _⟩
  exact hBF W hW (H θ (ω ξ)) (mem_closedBall_zero_iff.2 (hbd θ hθ))

/-- Existence of a positive Lipschitz modulus for `firstStageObj` on `Θ` under `AssumptionA`. -/
theorem exists_firstStageObj_lipschitzOn_of_assumptionA [MeasurableSpace Ξ]
    {P : Measure Ξ} [IsProbabilityMeasure P] {ω : Ξ → Ω}
    {F : EuclideanSpace ℂ (Fin M_U) → EuclideanSpace ℂ (Fin M_U) → ℝ}
    {Wset : Set (EuclideanSpace ℂ (Fin M_U))} {Θ : Set (EuclideanSpace ℝ (Fin S))}
    {H : EuclideanSpace ℝ (Fin S) → Ω → EuclideanSpace ℂ (Fin M_U)}
    {𝒰 : Set (EuclideanSpace ℝ (Fin S))} {B_H L_H0 L_H1 : ℝ} {rho_tilde : Ξ → ℝ}
    (hA : AssumptionA P ω F Wset Θ H 𝒰 B_H L_H0 L_H1 rho_tilde) :
    ∃ B_F > 0, ∀ θ₁ ∈ Θ, ∀ θ₂ ∈ Θ,
      |firstStageObj P ω F Wset H θ₁ - firstStageObj P ω F Wset H θ₂| ≤
        2 * B_F * L_H0 * ‖θ₁ - θ₂‖ := by
  obtain ⟨B_F, hBF, hbound⟩ := exists_bound_wirtingerCograd_of_assumptionA hA
  exact ⟨B_F, hBF, firstStageObj_lipschitzOn hA hbound⟩

/-- Global extension of `-f` obtained by subtracting `(rho / 2) * ‖θ‖ ^ 2` from the convex
McShane extension of `θ ↦ -f θ + (rho / 2) * ‖θ‖ ^ 2` on `Θ` with slope `L_u`. -/
def firstStageGlobalNegExt (Θ : Set (EuclideanSpace ℝ (Fin S))) (rho L_u : ℝ)
    (f : EuclideanSpace ℝ (Fin S) → ℝ) (θ : EuclideanSpace ℝ (Fin S)) : ℝ :=
  NonsmoothOptimization.convexMcShaneExtension Θ L_u
    (fun x ↦ -f x + (rho / 2) * ‖x‖ ^ 2) θ - (rho / 2) * ‖θ‖ ^ 2

/-- Definitional unfolding of `firstStageGlobalNegExt`. -/
theorem firstStageGlobalNegExt_def (Θ : Set (EuclideanSpace ℝ (Fin S))) (rho L_u : ℝ)
    (f : EuclideanSpace ℝ (Fin S) → ℝ) (θ : EuclideanSpace ℝ (Fin S)) :
    firstStageGlobalNegExt Θ rho L_u f θ =
      NonsmoothOptimization.convexMcShaneExtension Θ L_u
        (fun x ↦ -f x + (rho / 2) * ‖x‖ ^ 2) θ - (rho / 2) * ‖θ‖ ^ 2 := by
  rw [firstStageGlobalNegExt]

/-- Evaluation lemma for `firstStageGlobalNegExt`. -/
@[simp, grind =] theorem firstStageGlobalNegExt_apply
    (Θ : Set (EuclideanSpace ℝ (Fin S))) (rho L_u : ℝ)
    (f : EuclideanSpace ℝ (Fin S) → ℝ) (θ : EuclideanSpace ℝ (Fin S)) :
    firstStageGlobalNegExt Θ rho L_u f θ =
      NonsmoothOptimization.convexMcShaneExtension Θ L_u
        (fun x ↦ -f x + (rho / 2) * ‖x‖ ^ 2) θ - (rho / 2) * ‖θ‖ ^ 2 := by
  rw [firstStageGlobalNegExt]

private lemma sub_mul_norm_le_add_mul_norm_aux {E : Type*} [NormedAddCommGroup E]
    {Y : Set E} {L : ℝ} {f : E → ℝ} (hL : 0 ≤ L)
    (hlip : ∀ x ∈ Y, ∀ y ∈ Y, |f x - f y| ≤ L * ‖x - y‖)
    {w u : E} (hw : w ∈ Y) (hu : u ∈ Y) (x : E) :
    f w - L * ‖x - w‖ ≤ f u + L * ‖x - u‖ := by
  have h1 : f w - f u ≤ L * ‖w - u‖ := (le_abs_self _).trans (hlip w hw u hu)
  have h2 : ‖w - u‖ ≤ ‖x - w‖ + ‖x - u‖ := by
    calc ‖w - u‖ = ‖(x - u) - (x - w)‖ := by congr 1; abel
      _ ≤ ‖x - u‖ + ‖x - w‖ := norm_sub_le _ _
      _ = ‖x - w‖ + ‖x - u‖ := add_comm _ _
  nlinarith

private lemma convexMcShaneExtension_le_aux {E : Type*} [NormedAddCommGroup E]
    {Y : Set E} {L : ℝ} {f : E → ℝ} (hL : 0 ≤ L)
    (hlip : ∀ x ∈ Y, ∀ y ∈ Y, |f x - f y| ≤ L * ‖x - y‖)
    {w : E} (hw : w ∈ Y) (x : E) :
    NonsmoothOptimization.convexMcShaneExtension Y L f x ≤ f w + L * ‖x - w‖ :=
  csInf_le ⟨f w - L * ‖x - w‖, by
    rintro _ ⟨u, hu, rfl⟩; exact sub_mul_norm_le_add_mul_norm_aux hL hlip hw hu x⟩ ⟨w, hw, rfl⟩

private lemma le_convexMcShaneExtension_aux {E : Type*} [NormedAddCommGroup E]
    {Y : Set E} {L : ℝ} {f : E → ℝ} (hL : 0 ≤ L)
    (hlip : ∀ x ∈ Y, ∀ y ∈ Y, |f x - f y| ≤ L * ‖x - y‖)
    {w : E} (hw : w ∈ Y) (x : E) :
    f w - L * ‖x - w‖ ≤ NonsmoothOptimization.convexMcShaneExtension Y L f x :=
  le_csInf (Set.Nonempty.image _ ⟨w, hw⟩) fun _ ⟨_, hu, h⟩ ↦
    h ▸ sub_mul_norm_le_add_mul_norm_aux hL hlip hw hu x

private lemma convexMcShaneExtension_eq_of_mem_aux {E : Type*} [NormedAddCommGroup E]
    {Y : Set E} {L : ℝ} {f : E → ℝ} (hL : 0 ≤ L)
    (hlip : ∀ x ∈ Y, ∀ y ∈ Y, |f x - f y| ≤ L * ‖x - y‖) {x : E} (hx : x ∈ Y) :
    NonsmoothOptimization.convexMcShaneExtension Y L f x = f x :=
  le_antisymm (by simpa using convexMcShaneExtension_le_aux hL hlip hx x)
    (by simpa using le_convexMcShaneExtension_aux hL hlip hx x)

private lemma convexMcShaneExtension_sub_le_aux {E : Type*} [NormedAddCommGroup E]
    {Y : Set E} {L : ℝ} {f : E → ℝ} (hYne : Y.Nonempty) (hL : 0 ≤ L)
    (hlip : ∀ x ∈ Y, ∀ y ∈ Y, |f x - f y| ≤ L * ‖x - y‖) (x y : E) :
    NonsmoothOptimization.convexMcShaneExtension Y L f x -
      NonsmoothOptimization.convexMcShaneExtension Y L f y ≤ L * ‖x - y‖ := by
  have hle : NonsmoothOptimization.convexMcShaneExtension Y L f x - L * ‖x - y‖ ≤
      NonsmoothOptimization.convexMcShaneExtension Y L f y := by
    rw [NonsmoothOptimization.convexMcShaneExtension_def Y L f y]
    refine le_csInf (hYne.image _) ?_
    rintro _ ⟨w, hw, rfl⟩
    have h1 := convexMcShaneExtension_le_aux hL hlip hw x
    have h2 : ‖x - w‖ ≤ ‖x - y‖ + ‖y - w‖ := by
      simpa only [sub_add_sub_cancel] using norm_add_le (x - y) (y - w)
    nlinarith
  linarith

private lemma lipschitzWith_convexMcShaneExtension_aux {E : Type*} [NormedAddCommGroup E]
    {Y : Set E} {L : ℝ} {f : E → ℝ} (hYne : Y.Nonempty) (hL : 0 ≤ L)
    (hlip : ∀ x ∈ Y, ∀ y ∈ Y, |f x - f y| ≤ L * ‖x - y‖) :
    LipschitzWith ⟨L, hL⟩ (NonsmoothOptimization.convexMcShaneExtension Y L f) :=
  LipschitzWith.of_dist_le_mul fun x y ↦ by
    rw [Real.dist_eq, dist_eq_norm]
    change |NonsmoothOptimization.convexMcShaneExtension Y L f x -
      NonsmoothOptimization.convexMcShaneExtension Y L f y| ≤ L * ‖x - y‖
    refine abs_le.mpr ⟨?_, convexMcShaneExtension_sub_le_aux hYne hL hlip x y⟩
    have hsym := convexMcShaneExtension_sub_le_aux hYne hL hlip y x
    rw [norm_sub_rev] at hsym; linarith

private lemma convexOn_convexMcShaneExtension_aux {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {Y : Set E} {L : ℝ} {f : E → ℝ}
    (hY : Convex ℝ Y) (hYne : Y.Nonempty) (hf : ConvexOn ℝ Y f)
    (hlip : ∀ x ∈ Y, ∀ y ∈ Y, |f x - f y| ≤ L * ‖x - y‖) (hL : 0 ≤ L) :
    ConvexOn ℝ Set.univ (NonsmoothOptimization.convexMcShaneExtension Y L f) := by
  refine ⟨convex_univ, fun x₁ _ x₂ _ a b ha hb hab ↦ ?_⟩
  simp only [smul_eq_mul]
  by_cases ha0 : a = 0
  · simp [ha0, show b = 1 by linarith]
  by_cases hb0 : b = 0
  · simp [show a = 1 by linarith, hb0]
  have ha_pos : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
  have hb_pos : 0 < b := lt_of_le_of_ne hb (Ne.symm hb0)
  have hpair : ∀ w₁ ∈ Y, ∀ w₂ ∈ Y,
      NonsmoothOptimization.convexMcShaneExtension Y L f (a • x₁ + b • x₂) ≤
        a * (f w₁ + L * ‖x₁ - w₁‖) + b * (f w₂ + L * ‖x₂ - w₂‖) := by
    intro w₁ hw₁ w₂ hw₂
    have hle := convexMcShaneExtension_le_aux hL hlip (hY hw₁ hw₂ ha hb hab) (a • x₁ + b • x₂)
    have hf_conv : f (a • w₁ + b • w₂) ≤ a * f w₁ + b * f w₂ := by
      simpa only [smul_eq_mul] using hf.2 hw₁ hw₂ ha hb hab
    have hnorm : ‖(a • x₁ + b • x₂) - (a • w₁ + b • w₂)‖ ≤ a * ‖x₁ - w₁‖ + b * ‖x₂ - w₂‖ := by
      calc ‖(a • x₁ + b • x₂) - (a • w₁ + b • w₂)‖
          = ‖a • (x₁ - w₁) + b • (x₂ - w₂)‖ := by congr 1; module
        _ ≤ ‖a • (x₁ - w₁)‖ + ‖b • (x₂ - w₂)‖ := norm_add_le _ _
        _ = a * ‖x₁ - w₁‖ + b * ‖x₂ - w₂‖ := by
          rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
    nlinarith
  have hfinal : (NonsmoothOptimization.convexMcShaneExtension Y L f (a • x₁ + b • x₂) -
      b * NonsmoothOptimization.convexMcShaneExtension Y L f x₂) / a ≤
        NonsmoothOptimization.convexMcShaneExtension Y L f x₁ := by
    rw [NonsmoothOptimization.convexMcShaneExtension_def Y L f x₁]
    refine le_csInf (hYne.image _) ?_
    rintro _ ⟨w₁, hw₁, rfl⟩
    dsimp only
    have hstep2 : (NonsmoothOptimization.convexMcShaneExtension Y L f (a • x₁ + b • x₂) -
        a * (f w₁ + L * ‖x₁ - w₁‖)) / b ≤
          NonsmoothOptimization.convexMcShaneExtension Y L f x₂ := by
      rw [NonsmoothOptimization.convexMcShaneExtension_def Y L f x₂]
      refine le_csInf (hYne.image _) ?_
      rintro _ ⟨w₂, hw₂, rfl⟩
      dsimp only; rw [div_le_iff₀ hb_pos]; linarith [hpair w₁ hw₁ w₂ hw₂]
    rw [div_le_iff₀ hb_pos] at hstep2
    rw [div_le_iff₀ ha_pos]; linarith
  rw [div_le_iff₀ ha_pos] at hfinal; linarith

/-- `firstStageGlobalNegExt` agrees with `-f` on `Θ` whenever the shifted function is
`L_u`-Lipschitz on `Θ`. -/
theorem firstStageGlobalNegExt_eq_neg_of_mem {Θ : Set (EuclideanSpace ℝ (Fin S))}
    {rho L_u : ℝ} {f : EuclideanSpace ℝ (Fin S) → ℝ} (hLu : 0 ≤ L_u)
    (hlip : ∀ x ∈ Θ, ∀ y ∈ Θ,
      |(-f x + (rho / 2) * ‖x‖ ^ 2) - (-f y + (rho / 2) * ‖y‖ ^ 2)| ≤ L_u * ‖x - y‖)
    {θ : EuclideanSpace ℝ (Fin S)} (hθ : θ ∈ Θ) :
    firstStageGlobalNegExt Θ rho L_u f θ = -f θ := by
  rw [firstStageGlobalNegExt_apply,
    convexMcShaneExtension_eq_of_mem_aux hLu hlip hθ]
  ring

/-- Global `rho`-weak convexity of `firstStageGlobalNegExt`. -/
theorem isWeaklyConvex_firstStageGlobalNegExt {Θ : Set (EuclideanSpace ℝ (Fin S))}
    {rho L_u : ℝ} {f : EuclideanSpace ℝ (Fin S) → ℝ}
    (hΘc : Convex ℝ Θ) (hΘne : Θ.Nonempty) (hLu : 0 ≤ L_u)
    (hwconc : NonsmoothOptimization.IsWeaklyConcaveOn rho Θ f)
    (hlip : ∀ x ∈ Θ, ∀ y ∈ Θ,
      |(-f x + (rho / 2) * ‖x‖ ^ 2) - (-f y + (rho / 2) * ‖y‖ ^ 2)| ≤ L_u * ‖x - y‖) :
    NonsmoothOptimization.IsWeaklyConvex rho (firstStageGlobalNegExt Θ rho L_u f) := by
  rw [NonsmoothOptimization.isWeaklyConvex_iff]
  have hconv_u : ConvexOn ℝ Θ (fun x ↦ -f x + (rho / 2) * ‖x‖ ^ 2) := by
    simpa only [NonsmoothOptimization.isWeaklyConcaveOn_iff,
      NonsmoothOptimization.isWeaklyConvexOn_iff, Pi.neg_apply] using hwconc
  have heq : (fun θ ↦ firstStageGlobalNegExt Θ rho L_u f θ + (rho / 2) * ‖θ‖ ^ 2) =
      NonsmoothOptimization.convexMcShaneExtension Θ L_u
        (fun x ↦ -f x + (rho / 2) * ‖x‖ ^ 2) := by
    ext θ; simp [firstStageGlobalNegExt_apply]
  rw [heq]
  exact convexOn_convexMcShaneExtension_aux hΘc hΘne hconv_u hlip hLu

/-- Global continuity of `firstStageGlobalNegExt`. -/
theorem continuous_firstStageGlobalNegExt {Θ : Set (EuclideanSpace ℝ (Fin S))}
    {rho L_u : ℝ} {f : EuclideanSpace ℝ (Fin S) → ℝ}
    (hΘne : Θ.Nonempty) (hLu : 0 ≤ L_u)
    (hlip : ∀ x ∈ Θ, ∀ y ∈ Θ,
      |(-f x + (rho / 2) * ‖x‖ ^ 2) - (-f y + (rho / 2) * ‖y‖ ^ 2)| ≤ L_u * ‖x - y‖) :
    Continuous (firstStageGlobalNegExt Θ rho L_u f) := by
  have heq : firstStageGlobalNegExt Θ rho L_u f = fun θ ↦
      NonsmoothOptimization.convexMcShaneExtension Θ L_u
        (fun x ↦ -f x + (rho / 2) * ‖x‖ ^ 2) θ - (rho / 2) * ‖θ‖ ^ 2 :=
    funext (firstStageGlobalNegExt_apply Θ rho L_u f)
  rw [heq]
  exact (lipschitzWith_convexMcShaneExtension_aux hΘne hLu hlip).continuous.sub
    (continuous_const.mul (continuous_norm.pow 2))

/-- Composite identity on all of `ℝ^S`: `compositeObj (firstStageGlobalNegExt ...)` agrees
everywhere with `firstStagePhi`. -/
theorem compositeObj_firstStageGlobalNegExt_charIndicator_eq [MeasurableSpace Ξ]
    (P : Measure Ξ) (ω : Ξ → Ω)
    (F : EuclideanSpace ℂ (Fin M_U) → EuclideanSpace ℂ (Fin M_U) → ℝ)
    (Wset : Set (EuclideanSpace ℂ (Fin M_U))) (Θ : Set (EuclideanSpace ℝ (Fin S)))
    (H : EuclideanSpace ℝ (Fin S) → Ω → EuclideanSpace ℂ (Fin M_U))
    {rho L_u : ℝ} (hLu : 0 ≤ L_u)
    (hlip : ∀ x ∈ Θ, ∀ y ∈ Θ,
      |(-firstStageObj P ω F Wset H x + (rho / 2) * ‖x‖ ^ 2) -
        (-firstStageObj P ω F Wset H y + (rho / 2) * ‖y‖ ^ 2)| ≤ L_u * ‖x - y‖) :
    NonsmoothOptimization.compositeObj
        (firstStageGlobalNegExt Θ rho L_u (firstStageObj P ω F Wset H))
        (VariationalAnalysis.charIndicator Θ) =
      firstStagePhi P ω F Wset Θ H := by
  ext θ
  rw [firstStagePhi_apply, NonsmoothOptimization.compositeObj_apply]
  by_cases hθ : θ ∈ Θ
  · rw [VariationalAnalysis.charIndicator_of_mem hθ,
      firstStageGlobalNegExt_eq_neg_of_mem hLu hlip hθ, EReal.coe_neg]
  · rw [VariationalAnalysis.charIndicator_of_notMem hθ, ← EReal.coe_neg,
      EReal.coe_add_top, EReal.coe_add_top]

/-- Existence of a globally `rho`-weakly convex continuous extension of `-firstStageObj` matching
`firstStagePhi` via `compositeObj`. -/
theorem exists_firstStageGlobalNegExt_of_assumptionA [MeasurableSpace Ξ]
    {P : Measure Ξ} [IsProbabilityMeasure P] {ω : Ξ → Ω}
    {F : EuclideanSpace ℂ (Fin M_U) → EuclideanSpace ℂ (Fin M_U) → ℝ}
    {Wset : Set (EuclideanSpace ℂ (Fin M_U))} {Θ : Set (EuclideanSpace ℝ (Fin S))}
    {H : EuclideanSpace ℝ (Fin S) → Ω → EuclideanSpace ℂ (Fin M_U)}
    {𝒰 : Set (EuclideanSpace ℝ (Fin S))} {B_H L_H0 L_H1 : ℝ} {rho_tilde : Ξ → ℝ}
    (hA : AssumptionA P ω F Wset Θ H 𝒰 B_H L_H0 L_H1 rho_tilde)
    {rho : ℝ}
    (hwconc : NonsmoothOptimization.IsWeaklyConcaveOn rho Θ (firstStageObj P ω F Wset H)) :
    ∃ g_ext : EuclideanSpace ℝ (Fin S) → ℝ,
      NonsmoothOptimization.IsWeaklyConvex rho g_ext ∧
      Continuous g_ext ∧
      (∀ θ ∈ Θ, g_ext θ = -firstStageObj P ω F Wset H θ) ∧
      NonsmoothOptimization.compositeObj g_ext (VariationalAnalysis.charIndicator Θ) =
        firstStagePhi P ω F Wset Θ H := by
  obtain ⟨B_F, hBF, hLip_f⟩ := exists_firstStageObj_lipschitzOn_of_assumptionA hA
  have hA' := hA; rw [assumptionA_iff] at hA'
  rcases hA' with ⟨_, ⟨hΘcomp, hΘconv, hΘne, _, _⟩, ⟨_, _, _, hL0, _, _, _⟩, _, _⟩
  obtain ⟨R_raw, hR_raw⟩ := hΘcomp.isBounded.exists_norm_le
  set R_Θ : ℝ := max R_raw 0
  have hR_nn : 0 ≤ R_Θ := le_max_right _ _
  have hR_bd : ∀ θ ∈ Θ, ‖θ‖ ≤ R_Θ := fun θ hθ ↦ (hR_raw θ hθ).trans (le_max_left _ _)
  set L_u : ℝ := 2 * B_F * L_H0 + |rho| * R_Θ
  have hLu_nn : 0 ≤ L_u := by positivity
  have hLip_u : ∀ x ∈ Θ, ∀ y ∈ Θ,
      |(-firstStageObj P ω F Wset H x + (rho / 2) * ‖x‖ ^ 2) -
        (-firstStageObj P ω F Wset H y + (rho / 2) * ‖y‖ ^ 2)| ≤ L_u * ‖x - y‖ := by
    intro x hx y hy
    have hf_sub : |firstStageObj P ω F Wset H y - firstStageObj P ω F Wset H x| ≤
        (2 * B_F * L_H0) * ‖x - y‖ := by
      rw [norm_sub_rev]; exact hLip_f y hy x hx
    have hnorm_sq : |(rho / 2) * ‖x‖ ^ 2 - (rho / 2) * ‖y‖ ^ 2| ≤
        (|rho| * R_Θ) * ‖x - y‖ := by
      rw [show (rho / 2) * ‖x‖ ^ 2 - (rho / 2) * ‖y‖ ^ 2 =
          (rho / 2) * ((‖x‖ + ‖y‖) * (‖x‖ - ‖y‖)) by ring,
        abs_mul, abs_mul, abs_div, abs_two,
        abs_of_nonneg (add_nonneg (norm_nonneg x) (norm_nonneg y))]
      calc |rho| / 2 * ((‖x‖ + ‖y‖) * |‖x‖ - ‖y‖|)
          ≤ |rho| / 2 * ((R_Θ + R_Θ) * ‖x - y‖) := by
            gcongr
            · exact hR_bd x hx
            · exact hR_bd y hy
            · exact abs_norm_sub_norm_le x y
        _ = (|rho| * R_Θ) * ‖x - y‖ := by ring
    have hsplit : (-firstStageObj P ω F Wset H x + (rho / 2) * ‖x‖ ^ 2) -
        (-firstStageObj P ω F Wset H y + (rho / 2) * ‖y‖ ^ 2) =
        (firstStageObj P ω F Wset H y - firstStageObj P ω F Wset H x) +
          ((rho / 2) * ‖x‖ ^ 2 - (rho / 2) * ‖y‖ ^ 2) := by ring
    rw [hsplit]
    calc |(firstStageObj P ω F Wset H y - firstStageObj P ω F Wset H x) +
          ((rho / 2) * ‖x‖ ^ 2 - (rho / 2) * ‖y‖ ^ 2)|
        ≤ |firstStageObj P ω F Wset H y - firstStageObj P ω F Wset H x| +
          |(rho / 2) * ‖x‖ ^ 2 - (rho / 2) * ‖y‖ ^ 2| := abs_add_le _ _
      _ ≤ (2 * B_F * L_H0) * ‖x - y‖ + (|rho| * R_Θ) * ‖x - y‖ := add_le_add hf_sub hnorm_sq
      _ = L_u * ‖x - y‖ := by simp only [L_u]; ring
  refine ⟨firstStageGlobalNegExt Θ rho L_u (firstStageObj P ω F Wset H),
    isWeaklyConvex_firstStageGlobalNegExt hΘconv hΘne hLu_nn hwconc hLip_u,
    continuous_firstStageGlobalNegExt hΘne hLu_nn hLip_u,
    fun θ hθ ↦ firstStageGlobalNegExt_eq_neg_of_mem hLu_nn hLip_u hθ,
    compositeObj_firstStageGlobalNegExt_charIndicator_eq P ω F Wset Θ H hLu_nn hLip_u⟩

/-- Feasibility of `proxMapPhi`: for `0 < lam` and `0 < 1 - rho * lam`, `proxMapPhi ... lam x ∈ Θ`.
-/
theorem proxMapPhi_mem [MeasurableSpace Ξ]
    {P : Measure Ξ} [IsProbabilityMeasure P] {ω : Ξ → Ω}
    {F : EuclideanSpace ℂ (Fin M_U) → EuclideanSpace ℂ (Fin M_U) → ℝ}
    {Wset : Set (EuclideanSpace ℂ (Fin M_U))} {Θ : Set (EuclideanSpace ℝ (Fin S))}
    {H : EuclideanSpace ℝ (Fin S) → Ω → EuclideanSpace ℂ (Fin M_U)}
    {𝒰 : Set (EuclideanSpace ℝ (Fin S))} {B_H L_H0 L_H1 : ℝ} {rho_tilde : Ξ → ℝ}
    (hA : AssumptionA P ω F Wset Θ H 𝒰 B_H L_H0 L_H1 rho_tilde)
    {rho : ℝ}
    (hwconc : NonsmoothOptimization.IsWeaklyConcaveOn rho Θ (firstStageObj P ω F Wset H))
    {lam : ℝ≥0} (hlam : 0 < lam) (hρl : 0 < 1 - rho * (lam : ℝ))
    (x : EuclideanSpace ℝ (Fin S)) :
    proxMapPhi P ω F Wset Θ H lam x ∈ Θ := by
  obtain ⟨g_ext, hg_wc, hg_cont, _, hcomp⟩ :=
    exists_firstStageGlobalNegExt_of_assumptionA hA hwconc
  have hA' := hA; rw [assumptionA_iff] at hA'
  rcases hA' with ⟨_, ⟨hΘcomp, hΘconv, hΘne, _, _⟩, _, _, _⟩
  rw [proxMapPhi_apply, ← hcomp]
  exact NonsmoothOptimization.proximalMap_compositeObj_charIndicator_mem hg_wc
    hg_cont.lowerSemicontinuous hΘne hΘcomp.isClosed hΘconv hlam hρl x

/-- Attainment formula for `moreauEnvPhi` at `p = proxMapPhi ... lam x`. -/
theorem moreauEnvPhi_eq_add_div [MeasurableSpace Ξ]
    {P : Measure Ξ} [IsProbabilityMeasure P] {ω : Ξ → Ω}
    {F : EuclideanSpace ℂ (Fin M_U) → EuclideanSpace ℂ (Fin M_U) → ℝ}
    {Wset : Set (EuclideanSpace ℂ (Fin M_U))} {Θ : Set (EuclideanSpace ℝ (Fin S))}
    {H : EuclideanSpace ℝ (Fin S) → Ω → EuclideanSpace ℂ (Fin M_U)}
    {𝒰 : Set (EuclideanSpace ℝ (Fin S))} {B_H L_H0 L_H1 : ℝ} {rho_tilde : Ξ → ℝ}
    (hA : AssumptionA P ω F Wset Θ H 𝒰 B_H L_H0 L_H1 rho_tilde)
    {rho : ℝ}
    (hwconc : NonsmoothOptimization.IsWeaklyConcaveOn rho Θ (firstStageObj P ω F Wset H))
    {lam : ℝ≥0} (hlam : 0 < lam) (hρl : 0 < 1 - rho * (lam : ℝ))
    (x : EuclideanSpace ℝ (Fin S)) :
    moreauEnvPhi P ω F Wset Θ H lam x =
      -firstStageObj P ω F Wset H (proxMapPhi P ω F Wset Θ H lam x) +
        ‖x - proxMapPhi P ω F Wset Θ H lam x‖ ^ 2 / (2 * (lam : ℝ)) := by
  obtain ⟨g_ext, hg_wc, hg_cont, hg_eq, hcomp⟩ :=
    exists_firstStageGlobalNegExt_of_assumptionA hA hwconc
  have hA' := hA; rw [assumptionA_iff] at hA'
  rcases hA' with ⟨_, ⟨hΘcomp, hΘconv, hΘne, _, _⟩, _, _, _⟩
  have hr := NonsmoothOptimization.isClosedConvexProper_charIndicator hΘne hΘcomp.isClosed hΘconv
  have hp_mem : TauCeti.proximalMap
      (NonsmoothOptimization.compositeObj g_ext (VariationalAnalysis.charIndicator Θ)) lam x ∈
      Θ :=
    NonsmoothOptimization.proximalMap_compositeObj_charIndicator_mem hg_wc
      hg_cont.lowerSemicontinuous hΘne hΘcomp.isClosed hΘconv hlam hρl x
  rw [moreauEnvPhi_apply, proxMapPhi_apply, ← hcomp,
    NonsmoothOptimization.moreauEnvelope_compositeObj_eq_add_div hg_wc
      hg_cont.lowerSemicontinuous hr hlam hρl x,
    hg_eq _ hp_mem, VariationalAnalysis.charIndicator_of_mem hp_mem, EReal.toReal_zero, add_zero]

/-- Three-point strong quadratic minimality inequality for `moreauEnvPhi`. -/
theorem moreauEnvPhi_add_le [MeasurableSpace Ξ]
    {P : Measure Ξ} [IsProbabilityMeasure P] {ω : Ξ → Ω}
    {F : EuclideanSpace ℂ (Fin M_U) → EuclideanSpace ℂ (Fin M_U) → ℝ}
    {Wset : Set (EuclideanSpace ℂ (Fin M_U))} {Θ : Set (EuclideanSpace ℝ (Fin S))}
    {H : EuclideanSpace ℝ (Fin S) → Ω → EuclideanSpace ℂ (Fin M_U)}
    {𝒰 : Set (EuclideanSpace ℝ (Fin S))} {B_H L_H0 L_H1 : ℝ} {rho_tilde : Ξ → ℝ}
    (hA : AssumptionA P ω F Wset Θ H 𝒰 B_H L_H0 L_H1 rho_tilde)
    {rho : ℝ}
    (hwconc : NonsmoothOptimization.IsWeaklyConcaveOn rho Θ (firstStageObj P ω F Wset H))
    {lam : ℝ≥0} (hlam : 0 < lam) (hρl : 0 < 1 - rho * (lam : ℝ))
    (x : EuclideanSpace ℝ (Fin S)) {y : EuclideanSpace ℝ (Fin S)} (hy : y ∈ Θ) :
    moreauEnvPhi P ω F Wset Θ H lam x +
        ((1 - rho * (lam : ℝ)) / (2 * (lam : ℝ))) *
          ‖y - proxMapPhi P ω F Wset Θ H lam x‖ ^ 2 ≤
      -firstStageObj P ω F Wset H y + ‖x - y‖ ^ 2 / (2 * (lam : ℝ)) := by
  obtain ⟨g_ext, hg_wc, hg_cont, hg_eq, hcomp⟩ :=
    exists_firstStageGlobalNegExt_of_assumptionA hA hwconc
  have hA' := hA; rw [assumptionA_iff] at hA'
  rcases hA' with ⟨_, ⟨hΘcomp, hΘconv, hΘne, _, _⟩, _, _, _⟩
  have hr := NonsmoothOptimization.isClosedConvexProper_charIndicator hΘne hΘcomp.isClosed hΘconv
  have hy_top : VariationalAnalysis.charIndicator Θ y ≠ ⊤ := by
    simp [VariationalAnalysis.charIndicator_of_mem hy]
  have hle := NonsmoothOptimization.moreauEnvelope_compositeObj_add_le hg_wc
    hg_cont.lowerSemicontinuous hr hlam hρl x hy_top
  rw [hg_eq y hy, VariationalAnalysis.charIndicator_of_mem hy, EReal.toReal_zero, add_zero] at hle
  simpa only [moreauEnvPhi_apply, proxMapPhi_apply, ← hcomp] using hle

/-- One-step sufficient decrease for `moreauEnvPhi` at `x ∈ Θ`. -/
theorem moreauEnvPhi_add_le_self [MeasurableSpace Ξ]
    {P : Measure Ξ} [IsProbabilityMeasure P] {ω : Ξ → Ω}
    {F : EuclideanSpace ℂ (Fin M_U) → EuclideanSpace ℂ (Fin M_U) → ℝ}
    {Wset : Set (EuclideanSpace ℂ (Fin M_U))} {Θ : Set (EuclideanSpace ℝ (Fin S))}
    {H : EuclideanSpace ℝ (Fin S) → Ω → EuclideanSpace ℂ (Fin M_U)}
    {𝒰 : Set (EuclideanSpace ℝ (Fin S))} {B_H L_H0 L_H1 : ℝ} {rho_tilde : Ξ → ℝ}
    (hA : AssumptionA P ω F Wset Θ H 𝒰 B_H L_H0 L_H1 rho_tilde)
    {rho : ℝ}
    (hwconc : NonsmoothOptimization.IsWeaklyConcaveOn rho Θ (firstStageObj P ω F Wset H))
    {lam : ℝ≥0} (hlam : 0 < lam) (hρl : 0 < 1 - rho * (lam : ℝ))
    {x : EuclideanSpace ℝ (Fin S)} (hx : x ∈ Θ) :
    moreauEnvPhi P ω F Wset Θ H lam x +
        ((1 - rho * (lam : ℝ)) / (2 * (lam : ℝ))) *
          ‖x - proxMapPhi P ω F Wset Θ H lam x‖ ^ 2 ≤
      -firstStageObj P ω F Wset H x := by
  simpa only [sub_self, norm_zero, sq, mul_zero, zero_div, add_zero] using
    moreauEnvPhi_add_le hA hwconc hlam hρl x hx

/-- Fréchet gradient of `moreauEnvPhi` at every point `x : ℝ^S`. -/
theorem hasGradientAt_moreauEnvPhi [MeasurableSpace Ξ]
    {P : Measure Ξ} [IsProbabilityMeasure P] {ω : Ξ → Ω}
    {F : EuclideanSpace ℂ (Fin M_U) → EuclideanSpace ℂ (Fin M_U) → ℝ}
    {Wset : Set (EuclideanSpace ℂ (Fin M_U))} {Θ : Set (EuclideanSpace ℝ (Fin S))}
    {H : EuclideanSpace ℝ (Fin S) → Ω → EuclideanSpace ℂ (Fin M_U)}
    {𝒰 : Set (EuclideanSpace ℝ (Fin S))} {B_H L_H0 L_H1 : ℝ} {rho_tilde : Ξ → ℝ}
    (hA : AssumptionA P ω F Wset Θ H 𝒰 B_H L_H0 L_H1 rho_tilde)
    {rho : ℝ}
    (hwconc : NonsmoothOptimization.IsWeaklyConcaveOn rho Θ (firstStageObj P ω F Wset H))
    {lam : ℝ≥0} (hlam : 0 < lam) (hρl : 0 < 1 - rho * (lam : ℝ))
    (x : EuclideanSpace ℝ (Fin S)) :
    HasGradientAt (moreauEnvPhi P ω F Wset Θ H lam)
      ((lam : ℝ)⁻¹ • (x - proxMapPhi P ω F Wset Θ H lam x)) x := by
  obtain ⟨g_ext, hg_wc, hg_cont, _, hcomp⟩ :=
    exists_firstStageGlobalNegExt_of_assumptionA hA hwconc
  have hA' := hA; rw [assumptionA_iff] at hA'
  rcases hA' with ⟨_, ⟨hΘcomp, hΘconv, hΘne, _, _⟩, _, _, _⟩
  have hr := NonsmoothOptimization.isClosedConvexProper_charIndicator hΘne hΘcomp.isClosed hΘconv
  have heq : moreauEnvPhi P ω F Wset Θ H lam =
      TauCeti.moreauEnvelope
        (NonsmoothOptimization.compositeObj g_ext (VariationalAnalysis.charIndicator Θ)) lam := by
    ext y; rw [moreauEnvPhi_apply, hcomp]
  rw [heq, proxMapPhi_apply, ← hcomp]
  exact NonsmoothOptimization.hasGradientAt_moreauEnvelope_compositeObj hg_wc
    hg_cont.lowerSemicontinuous hr hlam hρl x

/-- Explicit gradient formula `∇ moreauEnvPhi lam x = lam⁻¹ • (x - proxMapPhi lam x)`. -/
theorem gradient_moreauEnvPhi [MeasurableSpace Ξ]
    {P : Measure Ξ} [IsProbabilityMeasure P] {ω : Ξ → Ω}
    {F : EuclideanSpace ℂ (Fin M_U) → EuclideanSpace ℂ (Fin M_U) → ℝ}
    {Wset : Set (EuclideanSpace ℂ (Fin M_U))} {Θ : Set (EuclideanSpace ℝ (Fin S))}
    {H : EuclideanSpace ℝ (Fin S) → Ω → EuclideanSpace ℂ (Fin M_U)}
    {𝒰 : Set (EuclideanSpace ℝ (Fin S))} {B_H L_H0 L_H1 : ℝ} {rho_tilde : Ξ → ℝ}
    (hA : AssumptionA P ω F Wset Θ H 𝒰 B_H L_H0 L_H1 rho_tilde)
    {rho : ℝ}
    (hwconc : NonsmoothOptimization.IsWeaklyConcaveOn rho Θ (firstStageObj P ω F Wset H))
    {lam : ℝ≥0} (hlam : 0 < lam) (hρl : 0 < 1 - rho * (lam : ℝ))
    (x : EuclideanSpace ℝ (Fin S)) :
    ∇ (moreauEnvPhi P ω F Wset Θ H lam) x =
      (lam : ℝ)⁻¹ • (x - proxMapPhi P ω F Wset Θ H lam x) :=
  (hasGradientAt_moreauEnvPhi hA hwconc hlam hρl x).gradient

/-- Global Lipschitz continuity of `∇ moreauEnvPhi lam`. -/
theorem lipschitzWith_gradient_moreauEnvPhi [MeasurableSpace Ξ]
    {P : Measure Ξ} [IsProbabilityMeasure P] {ω : Ξ → Ω}
    {F : EuclideanSpace ℂ (Fin M_U) → EuclideanSpace ℂ (Fin M_U) → ℝ}
    {Wset : Set (EuclideanSpace ℂ (Fin M_U))} {Θ : Set (EuclideanSpace ℝ (Fin S))}
    {H : EuclideanSpace ℝ (Fin S) → Ω → EuclideanSpace ℂ (Fin M_U)}
    {𝒰 : Set (EuclideanSpace ℝ (Fin S))} {B_H L_H0 L_H1 : ℝ} {rho_tilde : Ξ → ℝ}
    (hA : AssumptionA P ω F Wset Θ H 𝒰 B_H L_H0 L_H1 rho_tilde)
    {rho : ℝ}
    (hwconc : NonsmoothOptimization.IsWeaklyConcaveOn rho Θ (firstStageObj P ω F Wset H))
    {lam : ℝ≥0} (hlam : 0 < lam) (hρl : 0 < 1 - rho * (lam : ℝ)) :
    LipschitzWith (Real.toNNReal (max (lam : ℝ)⁻¹ (|rho| / (1 - rho * (lam : ℝ)))))
      (∇ (moreauEnvPhi P ω F Wset Θ H lam)) := by
  obtain ⟨g_ext, hg_wc, hg_cont, _, hcomp⟩ :=
    exists_firstStageGlobalNegExt_of_assumptionA hA hwconc
  have hA' := hA; rw [assumptionA_iff] at hA'
  rcases hA' with ⟨_, ⟨hΘcomp, hΘconv, hΘne, _, _⟩, _, _, _⟩
  have hr := NonsmoothOptimization.isClosedConvexProper_charIndicator hΘne hΘcomp.isClosed hΘconv
  have heq : moreauEnvPhi P ω F Wset Θ H lam =
      TauCeti.moreauEnvelope
        (NonsmoothOptimization.compositeObj g_ext (VariationalAnalysis.charIndicator Θ)) lam := by
    ext y; rw [moreauEnvPhi_apply, hcomp]
  rw [heq]
  exact NonsmoothOptimization.lipschitzWith_gradient_moreauEnvelope_compositeObj hg_wc
    hg_cont.lowerSemicontinuous hr hlam hρl

/-- Global lower bound on `moreauEnvPhi` by `phiMin = inf_{θ ∈ Θ} (-f θ)`. -/
theorem le_moreauEnvPhi [MeasurableSpace Ξ]
    {P : Measure Ξ} [IsProbabilityMeasure P] {ω : Ξ → Ω}
    {F : EuclideanSpace ℂ (Fin M_U) → EuclideanSpace ℂ (Fin M_U) → ℝ}
    {Wset : Set (EuclideanSpace ℂ (Fin M_U))} {Θ : Set (EuclideanSpace ℝ (Fin S))}
    {H : EuclideanSpace ℝ (Fin S) → Ω → EuclideanSpace ℂ (Fin M_U)}
    {𝒰 : Set (EuclideanSpace ℝ (Fin S))} {B_H L_H0 L_H1 : ℝ} {rho_tilde : Ξ → ℝ}
    (hA : AssumptionA P ω F Wset Θ H 𝒰 B_H L_H0 L_H1 rho_tilde)
    {rho : ℝ}
    (hwconc : NonsmoothOptimization.IsWeaklyConcaveOn rho Θ (firstStageObj P ω F Wset H))
    {lam : ℝ≥0} (hlam : 0 < lam) (hρl : 0 < 1 - rho * (lam : ℝ))
    (x : EuclideanSpace ℝ (Fin S)) :
    sInf ((fun θ ↦ -firstStageObj P ω F Wset H θ) '' Θ) ≤
      moreauEnvPhi P ω F Wset Θ H lam x := by
  obtain ⟨B_F, hBF, hLip_f⟩ := exists_firstStageObj_lipschitzOn_of_assumptionA hA
  have hA' := hA; rw [assumptionA_iff] at hA'
  rcases hA' with ⟨_, ⟨hΘcomp, _, ⟨θ₀, hθ₀⟩, _, _⟩, ⟨_, _, _, hL0, _, _, _⟩, _, _⟩
  have hcont_f : ContinuousOn (fun θ ↦ -firstStageObj P ω F Wset H θ) Θ := by
    refine ContinuousOn.neg ?_
    rw [Metric.continuousOn_iff]
    intro θ hθ ε hε
    refine ⟨ε / (2 * B_F * L_H0 + 1), div_pos hε (by positivity), fun θ' hθ' hdist ↦ ?_⟩
    rw [dist_eq_norm] at hdist
    rw [Real.dist_eq]
    calc |firstStageObj P ω F Wset H θ' - firstStageObj P ω F Wset H θ|
        ≤ (2 * B_F * L_H0) * ‖θ' - θ‖ := hLip_f θ' hθ' θ hθ
      _ < (2 * B_F * L_H0 + 1) * (ε / (2 * B_F * L_H0 + 1)) := by
          by_cases h0 : ‖θ' - θ‖ = 0
          · rw [h0, mul_zero]; exact mul_pos (by positivity) (div_pos hε (by positivity))
          · have hpos : 0 < ‖θ' - θ‖ := norm_pos_iff.2 (fun he ↦ h0 (by simp [he]))
            calc (2 * B_F * L_H0) * ‖θ' - θ‖
                < (2 * B_F * L_H0 + 1) * ‖θ' - θ‖ := by nlinarith
              _ < (2 * B_F * L_H0 + 1) * (ε / (2 * B_F * L_H0 + 1)) := by gcongr
      _ = ε := mul_div_cancel₀ _ (by positivity)
  have hbdd : BddBelow ((fun θ ↦ -firstStageObj P ω F Wset H θ) '' Θ) :=
    (hΘcomp.image_of_continuousOn hcont_f).bddBelow
  have hp_mem : proxMapPhi P ω F Wset Θ H lam x ∈ Θ := proxMapPhi_mem hA hwconc hlam hρl x
  have hmin_le : sInf ((fun θ ↦ -firstStageObj P ω F Wset H θ) '' Θ) ≤
      -firstStageObj P ω F Wset H (proxMapPhi P ω F Wset Θ H lam x) :=
    csInf_le hbdd ⟨proxMapPhi P ω F Wset Θ H lam x, hp_mem, rfl⟩
  rw [moreauEnvPhi_eq_add_div hA hwconc hlam hρl x]
  exact hmin_le.trans (le_add_of_nonneg_right (by positivity))

end McShaneBridge

end Papers.arxiv_2304_11464

end
