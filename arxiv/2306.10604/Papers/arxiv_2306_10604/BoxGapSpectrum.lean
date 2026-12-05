module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ivana Pultarova, "Generalized spectrum of
   second order differential operators: 3D problems", arXiv:2306.10604,
   https://arxiv.org/abs/2306.10604. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2306_10604.BoxWaveNorm

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Algebra.Spectrum

/-!
# Spectral Gap Inclusion for Constant and Locally Continuous Diagonal Conductivities

This module formalizes Lemmas 2.3 and 2.4 (`\label{lem23}` and `\label{lem24}`) of
Ivana Pultarova, *Generalized spectrum of second order differential operators: 3D problems*
(`arXiv:2306.10604`).

Using the 3D tensor-product damped sine wave packets from `BoxWaveBasis`, we establish weak
integration-by-parts residual bounds for `(r • I - ℒ⁻¹ 𝒜) u_n`, perturbation estimates for
locally continuous conductivities, and the full spectral gap inclusions
`[sup_Ω κ_j, inf_Ω κ_m] ⊆ sp(ℒ⁻¹ 𝒜)` for both subdomain-constant conductivities (Lemma 2.3)
and conductivities continuous at a single interior point `x₀ ∈ Ω` (Lemma 2.4).

## Main declarations

* `Papers.«arxiv-2306.10604».Icc_sup_inf_subset_spectrum_of_constOn`: Lemma 2.3 (`\label{lem23}`).
* `Papers.«arxiv-2306.10604».Icc_sup_inf_subset_spectrum_of_continuousAt`:
  Lemma 2.4 (`\label{lem24}`).

## Source correspondence

* `main.tex` lines 310–374 (`\label{lem23}`, `\label{lem24}`).
-/

public section

noncomputable section

namespace Papers.arxiv_2306_10604

open MeasureTheory Set TopologicalSpace
open scoped Distributions ENNReal InnerProductSpace NNReal

/-! ### 3D Integration by Parts on Test Functions and Residual Estimates -/

private theorem integrable_box_mul_bdd {i₁ i₂ i₃ : Fin 3}
    (h12 : i₁ ≠ i₂) (h13 : i₁ ≠ i₃) (h23 : i₂ ≠ i₃)
    (x₀ : Euclid3) (a₁ a₂ a₃ : ℝ)
    {f₁ f₂ h : ℝ → ℝ} {Φ : Euclid3 → ℝ} {Ch MΦ : ℝ}
    (hf₁_cont : Continuous f₁) (hf₁_supp : ∀ t ∉ Icc 0 a₁, f₁ t = 0)
    (hf₂_cont : Continuous f₂) (hf₂_supp : ∀ t ∉ Icc 0 a₂, f₂ t = 0)
    (hh_meas : Measurable h) (hh_bdd : ∀ t, |h t| ≤ Ch) (hh_supp : ∀ t ∉ Icc 0 a₃, h t = 0)
    (hΦ_meas : AEStronglyMeasurable Φ volume) (hΦ_bdd : ∀ x, |Φ x| ≤ MΦ) :
    Integrable (fun x : Euclid3 ↦ boxTriProd x₀ i₁ i₂ i₃ f₁ f₂ h x * Φ x) volume := by
  have hh_int : Integrable (fun t : ℝ ↦ cutIcc a₃ (fun u ↦ |h u|) (t - x₀ i₃)) volume := by
    have heq : (fun t : ℝ ↦ cutIcc a₃ (fun u ↦ |h u|) (t - x₀ i₃)) =
        (Icc (x₀ i₃) (x₀ i₃ + a₃)).indicator (fun t ↦ |h (t - x₀ i₃)|) := by
      ext t; simp only [cutIcc_apply, indicator, mem_Icc]
      split_ifs with h1 h2
      · rfl
      · exfalso; apply h2; constructor <;> linarith
      · exfalso; apply h1; constructor <;> linarith
      · rfl
    rw [heq, integrable_indicator_iff measurableSet_Icc]
    refine IntegrableOn.of_bound measure_Icc_lt_top
      ((hh_meas.comp (measurable_id.sub_const (x₀ i₃))).norm.aestronglyMeasurable.restrict)
      Ch (Filter.Eventually.of_forall fun t ↦ by rw [Real.norm_eq_abs, abs_abs]; exact hh_bdd _)
  have hdom := integrable_euclid3_separable h12 h13 h23
    (integrable_cutIcc_sub (x₀ i₁) (a := a₁) hf₁_cont.norm)
    (integrable_cutIcc_sub (x₀ i₂) (a := a₂) hf₂_cont.norm) hh_int
  refine (hdom.const_mul MΦ).mono' ?_ (Filter.Eventually.of_forall fun x ↦ ?_)
  · exact ((((hf₁_cont.comp ((EuclideanSpace.proj i₁).continuous.sub continuous_const)).mul
      (hf₂_cont.comp
        ((EuclideanSpace.proj i₂).continuous.sub continuous_const))).aestronglyMeasurable).mul
      (hh_meas.comp ((EuclideanSpace.proj i₃).continuous.sub
        continuous_const).measurable).aestronglyMeasurable).mul hΦ_meas
  · rw [boxTriProd_apply, Real.norm_eq_abs, abs_mul, abs_mul, abs_mul]
    have h1 : |f₁ (x i₁ - x₀ i₁)| = cutIcc a₁ (fun u ↦ ‖f₁ u‖) (x i₁ - x₀ i₁) := by
      by_cases hm : x i₁ - x₀ i₁ ∈ Icc 0 a₁
      · rw [cutIcc_of_mem hm, Real.norm_eq_abs]
      · rw [cutIcc_of_not_mem a₁ _ hm, hf₁_supp _ hm, abs_zero]
    have h2 : |f₂ (x i₂ - x₀ i₂)| = cutIcc a₂ (fun u ↦ ‖f₂ u‖) (x i₂ - x₀ i₂) := by
      by_cases hm : x i₂ - x₀ i₂ ∈ Icc 0 a₂
      · rw [cutIcc_of_mem hm, Real.norm_eq_abs]
      · rw [cutIcc_of_not_mem a₂ _ hm, hf₂_supp _ hm, abs_zero]
    have h3 : |h (x i₃ - x₀ i₃)| = cutIcc a₃ (fun u ↦ |h u|) (x i₃ - x₀ i₃) := by
      by_cases hm : x i₃ - x₀ i₃ ∈ Icc 0 a₃
      · rw [cutIcc_of_mem hm]
      · rw [cutIcc_of_not_mem a₃ _ hm, hh_supp _ hm, abs_zero]
    rw [h1, h2, h3]
    have hnn : 0 ≤ cutIcc a₁ (fun u ↦ ‖f₁ u‖) (x i₁ - x₀ i₁) *
        cutIcc a₂ (fun u ↦ ‖f₂ u‖) (x i₂ - x₀ i₂) *
        cutIcc a₃ (fun u ↦ |h u|) (x i₃ - x₀ i₃) :=
      mul_nonneg (mul_nonneg (by simp only [cutIcc_apply]; split_ifs <;> positivity)
        (by simp only [cutIcc_apply]; split_ifs <;> positivity))
        (by simp only [cutIcc_apply]; split_ifs <;> positivity)
    exact (mul_le_mul_of_nonneg_left (hΦ_bdd x) hnn).trans (by ring_nf; rfl)

private theorem integral_euclid3_ibp_thd {i₁ i₂ i₃ : Fin 3}
    (h12 : i₁ ≠ i₂) (h13 : i₁ ≠ i₃) (h23 : i₂ ≠ i₃)
    (x₀ : Euclid3) {a₁ a₂ a₃ : ℝ} (ha₃ : 0 < a₃)
    {f₁ f₂ g g' : ℝ → ℝ}
    (hf₁_cont : Continuous f₁) (hf₁_supp : ∀ t ∉ Icc 0 a₁, f₁ t = 0)
    (hf₂_cont : Continuous f₂) (hf₂_supp : ∀ t ∉ Icc 0 a₂, f₂ t = 0)
    (hg_cont : Continuous g) (hg_supp : ∀ t ∉ Icc 0 a₃, g t = 0)
    (hg'_meas : Measurable g') (hg'_bdd : ∃ Cg' : ℝ, ∀ t : ℝ, |g' t| ≤ Cg')
    (hg'_supp : ∀ t ∉ Icc 0 a₃, g' t = 0)
    (hibp : ∀ (ψ ψ' : ℝ → ℝ), (∀ t : ℝ, HasDerivAt ψ (ψ' t) t) → Continuous ψ' →
      ∫ t in (0 : ℝ)..a₃, g t * ψ' t = - ∫ t in (0 : ℝ)..a₃, g' t * ψ t)
    {Ω : Opens Euclid3} (φ : 𝓓(Ω, ℝ)) :
    ∫ x in (Ω : Set Euclid3),
      boxTriProd x₀ i₁ i₂ i₃ f₁ f₂ g x * _root_.gradient (φ : Euclid3 → ℝ) x i₃ =
    - ∫ x in (Ω : Set Euclid3),
      boxTriProd x₀ i₁ i₂ i₃ f₁ f₂ g' x * (φ : Euclid3 → ℝ) x := by
  have hφ_compl : ∀ x ∉ (Ω : Set Euclid3),
      (φ : Euclid3 → ℝ) x = 0 ∧ _root_.gradient (φ : Euclid3 → ℝ) x = 0 := by
    intro x hx
    have hnot : x ∉ tsupport (φ : Euclid3 → ℝ) := fun h ↦ hx (φ.tsupport_subset h)
    have hev : (φ : Euclid3 → ℝ) =ᶠ[nhds x] 0 := notMem_tsupport_iff_eventuallyEq.mp hnot
    refine ⟨image_eq_zero_of_notMem_tsupport hnot, ?_⟩
    change (InnerProductSpace.toDual ℝ Euclid3).symm (fderiv ℝ _ x) = 0; rw [hev.fderiv_eq]; simp
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx ↦ by simp [(hφ_compl x hx).2]),
    setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx ↦ by simp [(hφ_compl x hx).1])]
  obtain ⟨Mφ, hMφ⟩ := φ.continuous.bounded_above_of_compact_support φ.hasCompactSupport
  have hgrad_cont : Continuous (_root_.gradient (φ : Euclid3 → ℝ)) :=
    (InnerProductSpace.toDual ℝ Euclid3).symm.continuous.comp
      (φ.contDiff.continuous_fderiv (by simp))
  have hgrad_supp : HasCompactSupport (_root_.gradient (φ : Euclid3 → ℝ)) := by
    refine φ.hasCompactSupport.mono' fun x hne ↦ ?_
    by_contra hnot_tsupp
    have hev : (φ : Euclid3 → ℝ) =ᶠ[nhds x] 0 := by
      filter_upwards [(isClosed_tsupport (φ : Euclid3 → ℝ)).isOpen_compl.mem_nhds hnot_tsupp] with
        y hy
      exact image_eq_zero_of_notMem_tsupport hy
    have hfd : fderiv ℝ (φ : Euclid3 → ℝ) x = 0 := by rw [hev.fderiv_eq]; simp
    apply hne
    change (InnerProductSpace.toDual ℝ Euclid3).symm (fderiv ℝ (φ : Euclid3 → ℝ) x) = 0
    rw [hfd, map_zero]
  obtain ⟨Mdφ, hMdφ⟩ := hgrad_cont.bounded_above_of_compact_support hgrad_supp
  obtain ⟨Cg', hCg'⟩ := hg'_bdd
  have hCg : ∃ Cg : ℝ, ∀ t : ℝ, |g t| ≤ Cg := by
    obtain ⟨C, hC⟩ := ((isCompact_Icc (a := 0) (b := a₃)).image hg_cont.abs).bddAbove
    refine ⟨max C 0, fun t ↦ ?_⟩
    by_cases ht : t ∈ Icc 0 a₃
    · exact (hC ⟨t, ht, rfl⟩).trans (le_max_left _ _)
    · rw [hg_supp t ht, abs_zero]; exact le_max_right _ _
  obtain ⟨Cg, hCg⟩ := hCg
  have hint_lhs := integrable_box_mul_bdd h12 h13 h23 x₀ a₁ a₂ a₃
    hf₁_cont hf₁_supp hf₂_cont hf₂_supp hg_cont.measurable hCg hg_supp
    ((EuclideanSpace.proj i₃).continuous.comp hgrad_cont).aestronglyMeasurable
    fun x ↦ (by simpa [Real.norm_eq_abs] using
      PiLp.norm_apply_le (_root_.gradient (φ : Euclid3 → ℝ) x) i₃ :
      |_root_.gradient (φ : Euclid3 → ℝ) x i₃| ≤ ‖_root_.gradient (φ : Euclid3 → ℝ) x‖).trans
        (hMdφ x)
  have hint_rhs := integrable_box_mul_bdd h12 h13 h23 x₀ a₁ a₂ a₃
    hf₁_cont hf₁_supp hf₂_cont hf₂_supp hg'_meas hCg' hg'_supp
    φ.continuous.aestronglyMeasurable fun x ↦ by simpa [Real.norm_eq_abs] using hMφ x
  have hint_lhs' : Integrable (fun x : Euclid3 ↦
      boxTriProd x₀ i₁ i₂ i₃ f₁ f₂ g x * _root_.gradient (φ : Euclid3 → ℝ) x i₃) volume :=
    hint_lhs
  rw [integral_euclid3_eq i₁ i₂ hint_lhs', integral_euclid3_eq i₁ i₂ hint_rhs, ← integral_neg]
  refine integral_congr_ae (Filter.Eventually.of_forall fun t₁ ↦ ?_)
  dsimp only; rw [← integral_neg]
  refine integral_congr_ae (Filter.Eventually.of_forall fun t₂ ↦ ?_)
  dsimp only
  let y₀ : Euclid3 := (coordEquiv3 i₁ i₂).symm (t₁, (t₂, 0))
  let γ : ℝ → Euclid3 := fun t₃ ↦ y₀ + t₃ • EuclideanSpace.single i₃ 1
  have hγ_eq : ∀ t₃ : ℝ, (coordEquiv3 i₁ i₂).symm (t₁, (t₂, t₃)) = γ t₃ := fun t₃ ↦ by
    ext k; simp only [γ, y₀, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    rcases fin3_eq_or_eq_or_eq h12 h13.symm h23.symm k with rfl | rfl | rfl
    · rw [coordEquiv3_symm_apply_fst h12 h13 h23, coordEquiv3_symm_apply_fst h12 h13 h23,
        EuclideanSpace.single, PiLp.single_apply, ite_eq_right h13]; ring
    · rw [coordEquiv3_symm_apply_snd h12 h13 h23, coordEquiv3_symm_apply_snd h12 h13 h23,
        EuclideanSpace.single, PiLp.single_apply, ite_eq_right h23]; ring
    · rw [coordEquiv3_symm_apply_thd h12 h13 h23, coordEquiv3_symm_apply_thd h12 h13 h23,
        EuclideanSpace.single, PiLp.single_apply, ite_eq_left rfl]; ring
  let ψ : ℝ → ℝ := fun u ↦ (φ : Euclid3 → ℝ) (γ (u + x₀ i₃))
  let ψ' : ℝ → ℝ := fun u ↦ _root_.gradient (φ : Euclid3 → ℝ) (γ (u + x₀ i₃)) i₃
  have hψ_deriv : ∀ u : ℝ, HasDerivAt ψ (ψ' u) u := fun u ↦ by
    have hu : HasDerivAt (fun s : ℝ ↦ γ (s + x₀ i₃)) (EuclideanSpace.single i₃ 1) u := by
      have h1 : HasDerivAt γ (EuclideanSpace.single i₃ 1) (u + x₀ i₃) := by
        simpa [γ] using
          ((hasDerivAt_id (u + x₀ i₃)).smul_const (EuclideanSpace.single i₃ (1 : ℝ))).const_add y₀
      have h2 : HasDerivAt (fun s : ℝ ↦ s + x₀ i₃) 1 u := by
        simpa using (hasDerivAt_id u).add_const (x₀ i₃)
      simpa only [Function.comp_def, one_smul] using h1.scomp u h2
    refine ((φ.contDiff.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt u hu).congr_deriv ?_
    change fderiv ℝ (φ : Euclid3 → ℝ) (γ (u + x₀ i₃)) (EuclideanSpace.single i₃ 1) =
      _root_.gradient (φ : Euclid3 → ℝ) (γ (u + x₀ i₃)) i₃
    have hinner : ⟪_root_.gradient (φ : Euclid3 → ℝ) (γ (u + x₀ i₃)),
        EuclideanSpace.single i₃ (1 : ℝ)⟫_ℝ =
        fderiv ℝ (φ : Euclid3 → ℝ) (γ (u + x₀ i₃)) (EuclideanSpace.single i₃ 1) :=
      InnerProductSpace.toDual_symm_apply
    rw [← hinner, PiLp.inner_apply, Fintype.sum_eq_single i₃]
    · simp [RCLike.inner_apply, EuclideanSpace.single]
    · intro k hk; simp [RCLike.inner_apply, EuclideanSpace.single, hk]
  have hψ'_cont : Continuous ψ' :=
    ((EuclideanSpace.proj i₃).continuous.comp hgrad_cont).comp
      ((by fun_prop : Continuous γ).comp (continuous_id.add continuous_const))
  have hslice : ∀ (h : ℝ → ℝ) (hh_supp : ∀ t ∉ Icc 0 a₃, h t = 0) (F : Euclid3 → ℝ),
      (∫ t₃ : ℝ,
        boxTriProd x₀ i₁ i₂ i₃ f₁ f₂ h ((coordEquiv3 i₁ i₂).symm (t₁, (t₂, t₃))) *
          F ((coordEquiv3 i₁ i₂).symm (t₁, (t₂, t₃)))) =
      (f₁ (t₁ - x₀ i₁) * f₂ (t₂ - x₀ i₂)) * ∫ u in (0 : ℝ)..a₃, h u * F (γ (u + x₀ i₃)) := by
    intro h hh_supp F
    have hcongr : (fun t₃ : ℝ ↦
        boxTriProd x₀ i₁ i₂ i₃ f₁ f₂ h ((coordEquiv3 i₁ i₂).symm (t₁, (t₂, t₃))) *
          F ((coordEquiv3 i₁ i₂).symm (t₁, (t₂, t₃)))) =
        fun t₃ : ℝ ↦ (f₁ (t₁ - x₀ i₁) * f₂ (t₂ - x₀ i₂)) *
          cutIcc a₃ (fun u ↦ h u * F (γ (u + x₀ i₃))) (t₃ - x₀ i₃) := by
      ext t₃; rw [hγ_eq t₃, boxTriProd_apply]
      rw [← hγ_eq t₃, coordEquiv3_symm_apply_fst h12 h13 h23,
        coordEquiv3_symm_apply_snd h12 h13 h23, coordEquiv3_symm_apply_thd h12 h13 h23]
      by_cases hmem : t₃ - x₀ i₃ ∈ Icc 0 a₃
      · rw [cutIcc_of_mem hmem, sub_add_cancel, hγ_eq t₃]; ring
      · rw [cutIcc_of_not_mem a₃ _ hmem, hh_supp _ hmem]; ring
    rw [hcongr, integral_const_mul,
      integral_shift_cutIcc ha₃ (x₀ i₃) (fun u ↦ h u * F (γ (u + x₀ i₃)))]
  rw [hslice g hg_supp (fun y ↦ _root_.gradient (φ : Euclid3 → ℝ) y i₃),
    hslice g' hg'_supp (fun y ↦ (φ : Euclid3 → ℝ) y),
    hibp ψ ψ' hψ_deriv hψ'_cont]
  ring

private theorem abs_setIntegral_box_mul_gradient_le (Ω : Opens Euclid3) (x₀ : Euclid3)
    {j m l : Fin 3} (hjm : j ≠ m) (hlj : l ≠ j) (hlm : l ≠ m)
    {a_j a_m a_l : ℝ} (ha_j : 0 < a_j) (ha_m : 0 < a_m) (ha_l : 0 < a_l)
    (hBoxΩ : coordBox3D x₀ j m l a_j a_m a_l ⊆ (Ω : Set Euclid3))
    {G : Euclid3 → ℝ} (hG_meas : Measurable G) {CG : ℝ} (hCG : 0 ≤ CG)
    (hG_bdd : ∀ x : Euclid3, |G x| ≤ CG)
    (hG_supp : ∀ x ∉ coordBox3D x₀ j m l a_j a_m a_l, G x = 0)
    (i : Fin 3) (v : H01 Ω) :
    |∫ x in (Ω : Set Euclid3), G x * TauCeti.W1p.gradient v.toW1p x i| ≤
      CG * Real.sqrt (a_j * a_m * a_l) * dirichletNorm Ω v := by
  let χ : Euclid3 → ℝ :=
    boxTriProd x₀ j m l (cutIcc a_j fun _ ↦ 1) (cutIcc a_m fun _ ↦ 1) (cutIcc a_l fun _ ↦ 1)
  have hχ_nonneg : ∀ x, 0 ≤ χ x := fun x ↦
    mul_nonneg (mul_nonneg (by simp only [cutIcc_apply]; split_ifs <;> positivity)
      (by simp only [cutIcc_apply]; split_ifs <;> positivity))
      (by simp only [cutIcc_apply]; split_ifs <;> positivity)
  have hχ_sq : ∀ x, ‖χ x‖ ^ (2 : ℝ) = χ x := fun x ↦ by
    rw [Real.norm_eq_abs, abs_of_nonneg (hχ_nonneg x), Real.rpow_two]
    dsimp only [χ]; simp only [boxTriProd_apply, cutIcc_apply]; split_ifs <;> norm_num
  have hχ_supp : ∀ x ∉ coordBox3D x₀ j m l a_j a_m a_l, χ x = 0 := fun x hx ↦
    boxTriProd_eq_zero_of_not_mem x₀ (fun _ ht ↦ cutIcc_of_not_mem a_j _ ht)
      (fun _ ht ↦ cutIcc_of_not_mem a_m _ ht) (fun _ ht ↦ cutIcc_of_not_mem a_l _ ht) hx
  have hχ_int : Integrable χ volume :=
    integrable_boxProd x₀ hjm hlj hlm a_j a_m a_l continuous_const continuous_const continuous_const
  have hχ_val : ∫ x in (Ω : Set Euclid3), χ x = a_j * a_m * a_l := by
    rw [setIntegral_eq_integral_of_supp_subset hBoxΩ hχ_supp]
    dsimp only [χ]
    simp only [boxTriProd_apply]
    rw [integral_euclid3_separable hjm hlj.symm hlm.symm
        (fun t ↦ cutIcc a_j (fun _ ↦ 1) (t - x₀ j))
        (fun t ↦ cutIcc a_m (fun _ ↦ 1) (t - x₀ m))
        (fun t ↦ cutIcc a_l (fun _ ↦ 1) (t - x₀ l)),
      integral_shift_cutIcc ha_j (x₀ j) _, integral_shift_cutIcc ha_m (x₀ m) _,
      integral_shift_cutIcc ha_l (x₀ l) _]
    simp
  have hχ_memLp : MemLp χ (ENNReal.ofReal 2) (volume.restrict (Ω : Set Euclid3)) := by
    have h2 : (ENNReal.ofReal 2) = 2 := by norm_num
    rw [h2, memLp_two_iff_integrable_sq hχ_int.restrict.aestronglyMeasurable]
    refine hχ_int.restrict.congr (Filter.Eventually.of_forall fun x ↦ ?_)
    dsimp only [χ]; simp only [boxTriProd_apply, cutIcc_apply]; split_ifs <;> norm_num
  let gi : Euclid3 → ℝ := fun x ↦ TauCeti.W1p.gradient v.toW1p x i
  have hgv_lp := Lp.memLp (TauCeti.W1p.gradient v.toW1p)
  have hgi_meas : AEStronglyMeasurable gi (volume.restrict (Ω : Set Euclid3)) :=
    (EuclideanSpace.proj i).continuous.comp_aestronglyMeasurable hgv_lp.aestronglyMeasurable
  have hgi_le : ∀ x, ‖gi x‖ ≤ ‖TauCeti.W1p.gradient v.toW1p x‖ := fun x ↦ by
    simpa [gi, Real.norm_eq_abs] using PiLp.norm_apply_le (TauCeti.W1p.gradient v.toW1p x) i
  have hgi_memLp : MemLp gi (ENNReal.ofReal 2) (volume.restrict (Ω : Set Euclid3)) := by
    have h2 : (ENNReal.ofReal 2) = 2 := by norm_num
    rw [h2]; exact hgv_lp.norm.mono' hgi_meas (Filter.Eventually.of_forall hgi_le)
  have hcs := integral_mul_norm_le_Lp_mul_Lq
    (by constructor <;> norm_num : Real.HolderConjugate 2 2) hχ_memLp hgi_memLp
  have hχ_norm : (∫ x in (Ω : Set Euclid3), ‖χ x‖ ^ (2 : ℝ)) ^ (1 / 2 : ℝ) =
      Real.sqrt (a_j * a_m * a_l) := by
    simp_rw [hχ_sq]; rw [hχ_val, Real.sqrt_eq_rpow]
  have hgi_norm : (∫ x in (Ω : Set Euclid3), ‖gi x‖ ^ (2 : ℝ)) ^ (1 / 2 : ℝ) ≤
      dirichletNorm Ω v := by
    have h1 : ∫ x in (Ω : Set Euclid3), ‖gi x‖ ^ (2 : ℝ) ≤
        ∫ x in (Ω : Set Euclid3), ‖TauCeti.W1p.gradient v.toW1p x‖ ^ (2 : ℝ) :=
      integral_mono_ae
        (by simpa [Real.rpow_two, Real.norm_eq_abs, sq_abs] using
          (memLp_two_iff_integrable_sq hgi_meas).mp (by convert hgi_memLp; norm_num))
        (by simpa [Real.rpow_two] using
          (memLp_two_iff_integrable_sq hgv_lp.norm.aestronglyMeasurable).mp hgv_lp.norm)
        (Filter.Eventually.of_forall fun x ↦
          Real.rpow_le_rpow (norm_nonneg _) (hgi_le x) (by norm_num))
    have h2 : (∫ x in (Ω : Set Euclid3), ‖TauCeti.W1p.gradient v.toW1p x‖ ^ (2 : ℝ)) ^
        (1 / 2 : ℝ) = dirichletNorm Ω v := by
      simp_rw [Real.rpow_two]
      rw [TauCeti.W1p.integral_norm_gradient_sq_eq_norm_gradient_sq,
        ← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg _), ← dirichletNorm_eq_norm_gradient]
      norm_num
    rw [← h2]; exact Real.rpow_le_rpow (integral_nonneg fun _ ↦ by positivity) h1 (by norm_num)
  have hpoint : ∀ x : Euclid3, ‖G x * gi x‖ ≤ CG * (‖χ x‖ * ‖gi x‖) := fun x ↦ by
    rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs, abs_of_nonneg (hχ_nonneg x),
      Real.norm_eq_abs, ← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
    by_cases hxB : x ∈ coordBox3D x₀ j m l a_j a_m a_l
    · rw [mem_coordBox3D_iff] at hxB
      have hχ1 : χ x = 1 := by
        dsimp only [χ]
        rw [boxTriProd_apply, cutIcc_of_mem ⟨by linarith [hxB.1.1], by linarith [hxB.1.2]⟩,
          cutIcc_of_mem ⟨by linarith [hxB.2.1.1], by linarith [hxB.2.1.2]⟩,
          cutIcc_of_mem ⟨by linarith [hxB.2.2.1], by linarith [hxB.2.2.2]⟩]
        ring
      rw [hχ1, mul_one]; exact hG_bdd x
    · rw [hG_supp x hxB, abs_zero]; have := hχ_nonneg x; positivity
  have hprod_int : Integrable (fun x ↦ ‖χ x‖ * ‖gi x‖) (volume.restrict (Ω : Set Euclid3)) := by
    have h2 : (ENNReal.ofReal 2) = 2 := by norm_num
    rw [h2] at hχ_memLp hgi_memLp; exact hχ_memLp.norm.integrable_mul hgi_memLp.norm
  calc
    |∫ x in (Ω : Set Euclid3), G x * TauCeti.W1p.gradient v.toW1p x i|
      = ‖∫ x in (Ω : Set Euclid3), G x * gi x‖ := (Real.norm_eq_abs _).symm
    _ ≤ ∫ x in (Ω : Set Euclid3), ‖G x * gi x‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ x in (Ω : Set Euclid3), CG * (‖χ x‖ * ‖gi x‖) :=
        integral_mono_ae ((hprod_int.const_mul CG).mono'
          (hG_meas.aestronglyMeasurable.restrict.mul hgi_meas).norm
          (Filter.Eventually.of_forall fun x ↦ by rw [Real.norm_eq_abs, abs_norm]; exact hpoint x))
          (hprod_int.const_mul CG) (Filter.Eventually.of_forall hpoint)
    _ = CG * ∫ x in (Ω : Set Euclid3), ‖χ x‖ * ‖gi x‖ := integral_const_mul _ _
    _ ≤ CG * (Real.sqrt (a_j * a_m * a_l) * dirichletNorm Ω v) := by
        refine mul_le_mul_of_nonneg_left ?_ hCG
        rw [hχ_norm] at hcs
        exact hcs.trans (mul_le_mul_of_nonneg_left hgi_norm (Real.sqrt_nonneg _))
    _ = CG * Real.sqrt (a_j * a_m * a_l) * dirichletNorm Ω v := by ring

theorem isEssBoundedDiagCoeff_const (Ω : Opens Euclid3) (k : Fin 3 → ℝ) :
    IsEssBoundedDiagCoeff Ω (fun i _ ↦ k i) :=
  (isEssBoundedDiagCoeff_iff Ω _).mpr fun i ↦ memLp_top_const (k i)

private theorem memLp_gradient_coord {Ω : Opens Euclid3} (u : H01 Ω) (i : Fin 3) :
    MemLp (fun x ↦ TauCeti.W1p.gradient u.toW1p x i) 2 (volume.restrict (Ω : Set Euclid3)) := by
  have hgu := Lp.memLp (TauCeti.W1p.gradient u.toW1p)
  exact hgu.norm.mono'
    ((EuclideanSpace.proj i).continuous.comp_aestronglyMeasurable hgu.aestronglyMeasurable)
    (Filter.Eventually.of_forall fun x ↦ by
      simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (TauCeti.W1p.gradient u.toW1p x) i)

private theorem integrable_weighted_sum {Ω : Opens Euclid3} {κ : Fin 3 → Euclid3 → ℝ}
    (hκ : IsEssBoundedDiagCoeff Ω κ) (u v : H01 Ω) :
    Integrable
      (fun x ↦ ∑ i : Fin 3,
        κ i x * (TauCeti.W1p.gradient u.toW1p x i * TauCeti.W1p.gradient v.toW1p x i))
      (volume.restrict (Ω : Set Euclid3)) := by
  have hterm : ∀ i : Fin 3, Integrable
      (fun x ↦ κ i x * (TauCeti.W1p.gradient u.toW1p x i * TauCeti.W1p.gradient v.toW1p x i))
      (volume.restrict (Ω : Set Euclid3)) := fun i ↦
    ((isEssBoundedDiagCoeff_iff Ω _).mp hκ i).integrable_mul
      (memLp_one_iff_integrable.mpr
        ((memLp_gradient_coord u i).integrable_mul (memLp_gradient_coord v i)))
  simp_rw [Fin.sum_univ_three]
  exact ((hterm 0).add (hterm 1)).add (hterm 2)

private theorem exists_h01_of_testFunction (Ω : Opens Euclid3) (φ : 𝓓(Ω, ℝ)) :
    ∃ w : H01 Ω, w.toW1p = TauCeti.W1p.ofTestFunctionₗ volume Ω 2 φ := by
  have hφ1 : ContDiff ℝ (1 : WithTop ℕ∞) (φ : Euclid3 → ℝ) :=
    φ.contDiff.of_le (WithTop.coe_le_coe.mpr le_top)
  have hf_cont : Continuous (fderiv ℝ (φ : Euclid3 → ℝ)) := hφ1.continuous_fderiv (by norm_num)
  obtain ⟨Cf, hCf⟩ := φ.hasCompactSupport.exists_bound_of_continuousOn hf_cont.continuousOn
  let L : ℝ≥0 := ⟨max Cf 0, le_max_right _ _⟩
  have hLip : LipschitzWith L (φ : Euclid3 → ℝ) :=
    lipschitzWith_of_nnNorm_fderiv_le (fun _ ↦ hφ1.differentiable (by norm_num) _) fun x ↦ by
      change ‖fderiv ℝ (φ : Euclid3 → ℝ) x‖ ≤ (L : ℝ)
      by_cases hx : x ∈ tsupport (φ : Euclid3 → ℝ)
      · exact (hCf x hx).trans (le_max_left _ _)
      · have hev : (φ : Euclid3 → ℝ) =ᶠ[nhds x] 0 := notMem_tsupport_iff_eventuallyEq.mp hx
        rw [hev.fderiv_eq]; simp
  let w := ofLipschitzCompactSupport Ω (φ : Euclid3 → ℝ) hLip φ.hasCompactSupport
    φ.tsupport_subset (fun _ hx ↦ image_eq_zero_of_notMem_tsupport hx)
  refine ⟨w, TauCeti.W1p.ext (Lp.ext ?_) (Lp.ext ?_)⟩
  · filter_upwards [value_ofLipschitzCompactSupport_ae Ω (φ : Euclid3 → ℝ) hLip
      φ.hasCompactSupport φ.tsupport_subset (fun _ hx ↦ image_eq_zero_of_notMem_tsupport hx),
      TauCeti.W1p.value_ofTestFunctionₗ_ae (mu := volume) (p := 2) φ] with x h1 h2
    exact h1.trans h2.symm
  · filter_upwards [gradient_ofLipschitzCompactSupport_ae Ω (φ : Euclid3 → ℝ) hLip
      φ.hasCompactSupport φ.tsupport_subset (fun _ hx ↦ image_eq_zero_of_notMem_tsupport hx),
      TauCeti.gradientTestFunctionLp_apply_ae (mu := volume) 2 φ] with x h1 h2
    rw [TauCeti.W1p.gradient_ofTestFunctionₗ]; exact h1.trans h2.symm

private theorem abs_dampedSinSecondDeriv1D_le {a : ℝ} (ha : 0 < a) (n : ℕ) (t : ℝ) :
    |dampedSinSecondDeriv1D a n t| ≤
      ((n + 1 : ℝ) * Real.pi / a) ^ 2 + (Real.pi / a) ^ 2 +
        2 * (Real.pi / a) * ((n + 1 : ℝ) * Real.pi / a) := by
  rw [dampedSinSecondDeriv1D_decomp]
  have hd1 := abs_dampedSin1D_le_one a n t; have hc1 := abs_dampedCosProd1D_le_one a n t
  have h1 : |-((n + 1 : ℝ) * Real.pi / a) ^ 2 * dampedSin1D a n t| ≤
      ((n + 1 : ℝ) * Real.pi / a) ^ 2 := by
    rw [abs_mul, abs_neg, abs_of_pos (by positivity)]
    exact mul_le_of_le_one_right (by positivity) hd1
  have h2 : |(Real.pi / a) ^ 2 * dampedSin1D a n t| ≤ (Real.pi / a) ^ 2 := by
    rw [abs_mul, abs_of_pos (by positivity)]; exact mul_le_of_le_one_right (by positivity) hd1
  have h3 : |2 * (Real.pi / a) * ((n + 1 : ℝ) * Real.pi / a) * dampedCosProd1D a n t| ≤
      2 * (Real.pi / a) * ((n + 1 : ℝ) * Real.pi / a) := by
    rw [abs_mul, abs_of_pos (by positivity)]; exact mul_le_of_le_one_right (by positivity) hc1
  exact (abs_add_le _ _).trans (add_le_add ((abs_sub _ _).trans (add_le_add h1 h2)) h3)

private theorem abs_boxWaveGradL_le (x₀ : Euclid3) (j m l : Fin 3) {a_j a_m h : ℝ}
    (hh : 0 < h) (n : ℕ) (x : Euclid3) :
    |boxWaveGradL x₀ j m l a_j a_m h n x| ≤ Real.pi / h := by
  rw [boxWaveGradL_apply, boxTriProd_apply, abs_mul, abs_mul]
  have hl1 : |boxSinDeriv1D h 1 (x l - x₀ l)| ≤ Real.pi / h :=
    abs_cutIcc_le (by positivity) (fun u _ ↦ by
      rw [abs_mul, abs_of_pos (by positivity)]
      simpa using mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _)
        (by positivity : 0 ≤ (1 : ℕ) * Real.pi / h)) _
  calc
    |dampedSin1D a_j n (x j - x₀ j)| * |dampedSin1D a_m n (x m - x₀ m)| *
        |boxSinDeriv1D h 1 (x l - x₀ l)| ≤ 1 * 1 * (Real.pi / h) := by
      gcongr; exacts [abs_dampedSin1D_le_one _ _ _, abs_dampedSin1D_le_one _ _ _]
    _ = Real.pi / h := by ring

private theorem intervalIntegral_const_mul_left (c : ℝ) (f g : ℝ → ℝ) (a b : ℝ) :
    (∫ t in a..b, (c * f t) * g t) = c * ∫ t in a..b, f t * g t := by
  simp_rw [mul_assoc]; exact intervalIntegral.integral_const_mul c _

private theorem ibp_box_dampedSinDeriv_testFunction (Ω : Opens Euclid3) (x₀ : Euclid3)
    {i₁ i₂ i₃ : Fin 3} (h12 : i₁ ≠ i₂) (h13 : i₁ ≠ i₃) (h23 : i₂ ≠ i₃)
    {a₁ a₃ h c : ℝ} (ha₁ : 0 < a₁) (ha₃ : 0 < a₃) (hh : 0 < h) (n : ℕ) (φ : 𝓓(Ω, ℝ)) :
    ∫ x in (Ω : Set Euclid3),
      (dampedSin1D a₁ n (x i₁ - x₀ i₁) * boxSin1D h 1 (x i₂ - x₀ i₂) *
        (c * dampedSinDeriv1D a₃ n (x i₃ - x₀ i₃))) * _root_.gradient (φ : Euclid3 → ℝ) x i₃ =
    - ∫ x in (Ω : Set Euclid3),
      (dampedSin1D a₁ n (x i₁ - x₀ i₁) * boxSin1D h 1 (x i₂ - x₀ i₂) *
        (c * dampedSinSecondDeriv1D a₃ n (x i₃ - x₀ i₃))) * (φ : Euclid3 → ℝ) x := by
  refine integral_euclid3_ibp_thd h12 h13 h23 x₀ ha₃
    (lipschitzWith_dampedSin1D ha₁ n).continuous (fun _ ht ↦ cutIcc_of_not_mem a₁ _ ht)
    (lipschitzWith_boxSin1D hh 1).continuous (fun _ ht ↦ cutIcc_of_not_mem h _ ht)
    ((continuous_dampedSinDeriv1D ha₃ n).const_mul c)
    (fun _ ht ↦ by rw [dampedSinDeriv1D_apply, cutIcc_of_not_mem a₃ _ ht, mul_zero])
    ((measurable_cutIcc (by fun_prop)).const_mul c)
    ⟨|c| * (((n + 1 : ℝ) * Real.pi / a₃) ^ 2 + (Real.pi / a₃) ^ 2 +
        2 * (Real.pi / a₃) * ((n + 1 : ℝ) * Real.pi / a₃)), fun t ↦ by
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (abs_dampedSinSecondDeriv1D_le ha₃ n t) (abs_nonneg c)⟩
    (fun _ ht ↦ by rw [cutIcc_of_not_mem a₃ _ ht, mul_zero])
    (fun ψ ψ' hψ hψ'_cont ↦ by
      rw [intervalIntegral_const_mul_left, integral_dampedSinDeriv1D_mul_deriv ha₃ n hψ hψ'_cont]
      simp only [dampedSinSecondDeriv1D_apply]; rw [intervalIntegral_const_mul_left]; ring) φ

private theorem ibp_box_dampedSin_testFunction (Ω : Opens Euclid3) (x₀ : Euclid3)
    {i₁ i₂ i₃ : Fin 3} (h12 : i₁ ≠ i₂) (h13 : i₁ ≠ i₃) (h23 : i₂ ≠ i₃)
    {a₁ a₃ h c : ℝ} (ha₁ : 0 < a₁) (ha₃ : 0 < a₃) (hh : 0 < h) {n : ℕ} (hn : 1 ≤ n)
    (φ : 𝓓(Ω, ℝ)) :
    ∫ x in (Ω : Set Euclid3),
      (dampedSin1D a₁ n (x i₁ - x₀ i₁) * boxSin1D h 1 (x i₂ - x₀ i₂) *
        (c * dampedSin1D a₃ n (x i₃ - x₀ i₃))) * (φ : Euclid3 → ℝ) x =
    - ∫ x in (Ω : Set Euclid3),
      (dampedSin1D a₁ n (x i₁ - x₀ i₁) * boxSin1D h 1 (x i₂ - x₀ i₂) *
        (c * dampedTrigAntideriv1D (-1) a₃ n (x i₃ - x₀ i₃))) *
        _root_.gradient (φ : Euclid3 → ℝ) x i₃ := by
  refine neg_eq_iff_eq_neg.mp (integral_euclid3_ibp_thd h12 h13 h23 x₀ ha₃
    (lipschitzWith_dampedSin1D ha₁ n).continuous (fun _ ht ↦ cutIcc_of_not_mem a₁ _ ht)
    (lipschitzWith_boxSin1D hh 1).continuous (fun _ ht ↦ cutIcc_of_not_mem h _ ht)
    ((continuous_dampedTrigAntideriv1D ha₃ n).const_mul c)
    (fun _ ht ↦ by rw [dampedTrigAntideriv1D_apply, cutIcc_of_not_mem a₃ _ ht, mul_zero])
    ((lipschitzWith_dampedSin1D ha₃ n).continuous.const_mul c).measurable
    ⟨|c|, fun t ↦ by
      rw [abs_mul]
      simpa using mul_le_mul_of_nonneg_left (abs_dampedSin1D_le_one a₃ n t) (abs_nonneg c)⟩
    (fun _ ht ↦ by rw [dampedSin1D_apply, cutIcc_of_not_mem a₃ _ ht, mul_zero])
    (fun ψ ψ' hψ hψ'_cont ↦ by
      rw [intervalIntegral_const_mul_left, intervalIntegral_const_mul_left,
        integral_dampedSin1D_mul ha₃ hn hψ hψ'_cont]; ring) φ).symm

private theorem ibp_box_dampedCosProd_testFunction (Ω : Opens Euclid3) (x₀ : Euclid3)
    {i₁ i₂ i₃ : Fin 3} (h12 : i₁ ≠ i₂) (h13 : i₁ ≠ i₃) (h23 : i₂ ≠ i₃)
    {a₁ a₃ h c : ℝ} (ha₁ : 0 < a₁) (ha₃ : 0 < a₃) (hh : 0 < h) {n : ℕ} (hn : 1 ≤ n)
    (φ : 𝓓(Ω, ℝ)) :
    ∫ x in (Ω : Set Euclid3),
      (dampedSin1D a₁ n (x i₁ - x₀ i₁) * boxSin1D h 1 (x i₂ - x₀ i₂) *
        (c * dampedCosProd1D a₃ n (x i₃ - x₀ i₃))) * (φ : Euclid3 → ℝ) x =
    - ∫ x in (Ω : Set Euclid3),
      (dampedSin1D a₁ n (x i₁ - x₀ i₁) * boxSin1D h 1 (x i₂ - x₀ i₂) *
        (c * dampedTrigAntideriv1D 1 a₃ n (x i₃ - x₀ i₃))) *
        _root_.gradient (φ : Euclid3 → ℝ) x i₃ := by
  have hm : Measurable (dampedCosProd1D a₃ n) :=
    measurable_cutIcc (by fun_prop : Measurable fun t ↦
      Real.cos (Real.pi * t / a₃) * Real.cos ((n + 1 : ℝ) * Real.pi * t / a₃))
  refine neg_eq_iff_eq_neg.mp (integral_euclid3_ibp_thd h12 h13 h23 x₀ ha₃
    (lipschitzWith_dampedSin1D ha₁ n).continuous (fun _ ht ↦ cutIcc_of_not_mem a₁ _ ht)
    (lipschitzWith_boxSin1D hh 1).continuous (fun _ ht ↦ cutIcc_of_not_mem h _ ht)
    ((continuous_dampedTrigAntideriv1D ha₃ n).const_mul c)
    (fun _ ht ↦ by rw [dampedTrigAntideriv1D_apply, cutIcc_of_not_mem a₃ _ ht, mul_zero])
    (hm.const_mul c)
    ⟨|c|, fun t ↦ by
      rw [abs_mul]
      exact (mul_le_mul_of_nonneg_left (abs_dampedCosProd1D_le_one a₃ n t)
        (abs_nonneg c)).trans_eq (mul_one _)⟩
    (fun _ ht ↦ by rw [dampedCosProd1D_apply, cutIcc_of_not_mem a₃ _ ht, mul_zero])
    (fun ψ ψ' hψ hψ'_cont ↦ by
      rw [intervalIntegral_const_mul_left, intervalIntegral_const_mul_left,
        integral_dampedCosProd1D_mul ha₃ hn hψ hψ'_cont]; ring) φ).symm

private theorem integral_box_dampedSinSecondDeriv_split (Ω : Opens Euclid3) (x₀ : Euclid3)
    {i₁ i₂ i₃ : Fin 3} (h12 : i₁ ≠ i₂) (h13 : i₁ ≠ i₃) (h23 : i₂ ≠ i₃)
    {a₁ a₃ h : ℝ} (ha₁ : 0 < a₁) (ha₃ : 0 < a₃) (hh : 0 < h) (n : ℕ) (c : ℝ)
    (φ : 𝓓(Ω, ℝ)) :
    ∫ x in (Ω : Set Euclid3),
      (dampedSin1D a₁ n (x i₁ - x₀ i₁) * boxSin1D h 1 (x i₂ - x₀ i₂) *
        (c * dampedSinSecondDeriv1D a₃ n (x i₃ - x₀ i₃))) * (φ : Euclid3 → ℝ) x =
    -((n + 1 : ℝ) * Real.pi / a₃) ^ 2 * (∫ x in (Ω : Set Euclid3),
      (dampedSin1D a₁ n (x i₁ - x₀ i₁) * boxSin1D h 1 (x i₂ - x₀ i₂) *
        dampedSin1D a₃ n (x i₃ - x₀ i₃)) * (c * (φ : Euclid3 → ℝ) x)) -
    (Real.pi / a₃) ^ 2 * (∫ x in (Ω : Set Euclid3),
      (dampedSin1D a₁ n (x i₁ - x₀ i₁) * boxSin1D h 1 (x i₂ - x₀ i₂) *
        (c * dampedSin1D a₃ n (x i₃ - x₀ i₃))) * (φ : Euclid3 → ℝ) x) +
    2 * (Real.pi / a₃) * ((n + 1 : ℝ) * Real.pi / a₃) * (∫ x in (Ω : Set Euclid3),
      (dampedSin1D a₁ n (x i₁ - x₀ i₁) * boxSin1D h 1 (x i₂ - x₀ i₂) *
        (c * dampedCosProd1D a₃ n (x i₃ - x₀ i₃))) * (φ : Euclid3 → ℝ) x) := by
  obtain ⟨Mφ, hMφ⟩ := φ.continuous.bounded_above_of_compact_support φ.hasCompactSupport
  have hint_prod : ∀ {f₃ : ℝ → ℝ}, Measurable f₃ → (∀ t, |f₃ t| ≤ 1) →
      (∀ t ∉ Icc 0 a₃, f₃ t = 0) →
      Integrable (fun x : Euclid3 ↦
        (dampedSin1D a₁ n (x i₁ - x₀ i₁) * boxSin1D h 1 (x i₂ - x₀ i₂) *
          f₃ (x i₃ - x₀ i₃)) * (φ : Euclid3 → ℝ) x)
        (volume.restrict (Ω : Set Euclid3)) := fun {f₃} hf₃ hC3 hs3 ↦
    (integrable_box_mul_bdd h12 h13 h23 x₀ a₁ h a₃
      (lipschitzWith_dampedSin1D ha₁ n).continuous (fun _ ht ↦ cutIcc_of_not_mem a₁ _ ht)
      (lipschitzWith_boxSin1D hh 1).continuous (fun _ ht ↦ cutIcc_of_not_mem h _ ht)
      hf₃ hC3 hs3 φ.continuous.aestronglyMeasurable
      fun x ↦ by simpa [Real.norm_eq_abs] using hMφ x).restrict
  have hi_base := hint_prod (lipschitzWith_dampedSin1D ha₃ n).continuous.measurable
    (abs_dampedSin1D_le_one a₃ n) (fun _ ht ↦ cutIcc_of_not_mem a₃ _ ht)
  have hi_cos := hint_prod (measurable_cutIcc (by fun_prop))
    (abs_dampedCosProd1D_le_one a₃ n) (fun _ ht ↦ cutIcc_of_not_mem a₃ _ ht)
  have hi1 : Integrable (fun x : Euclid3 ↦
      (dampedSin1D a₁ n (x i₁ - x₀ i₁) * boxSin1D h 1 (x i₂ - x₀ i₂) *
        dampedSin1D a₃ n (x i₃ - x₀ i₃)) * (c * (φ : Euclid3 → ℝ) x))
      (volume.restrict (Ω : Set Euclid3)) := by
    simpa only [mul_left_comm, mul_comm, mul_assoc] using hi_base.const_mul c
  have hi2 : Integrable (fun x : Euclid3 ↦
      (dampedSin1D a₁ n (x i₁ - x₀ i₁) * boxSin1D h 1 (x i₂ - x₀ i₂) *
        (c * dampedSin1D a₃ n (x i₃ - x₀ i₃))) * (φ : Euclid3 → ℝ) x)
      (volume.restrict (Ω : Set Euclid3)) := by
    simpa only [mul_left_comm, mul_comm, mul_assoc] using hi_base.const_mul c
  have hi_cos : Integrable (fun x : Euclid3 ↦
      (dampedSin1D a₁ n (x i₁ - x₀ i₁) * boxSin1D h 1 (x i₂ - x₀ i₂) *
        dampedCosProd1D a₃ n (x i₃ - x₀ i₃)) * (φ : Euclid3 → ℝ) x)
      (volume.restrict (Ω : Set Euclid3)) :=
    hint_prod (measurable_cutIcc (by fun_prop))
      (abs_dampedCosProd1D_le_one a₃ n) (fun _ ht ↦ cutIcc_of_not_mem a₃ _ ht)
  have hi1 : Integrable (fun x : Euclid3 ↦
      (dampedSin1D a₁ n (x i₁ - x₀ i₁) * boxSin1D h 1 (x i₂ - x₀ i₂) *
        dampedSin1D a₃ n (x i₃ - x₀ i₃)) * (c * (φ : Euclid3 → ℝ) x))
      (volume.restrict (Ω : Set Euclid3)) := by
    simpa only [mul_left_comm, mul_comm, mul_assoc] using hi_base.const_mul c
  have hi2 : Integrable (fun x : Euclid3 ↦
      (dampedSin1D a₁ n (x i₁ - x₀ i₁) * boxSin1D h 1 (x i₂ - x₀ i₂) *
        (c * dampedSin1D a₃ n (x i₃ - x₀ i₃))) * (φ : Euclid3 → ℝ) x)
      (volume.restrict (Ω : Set Euclid3)) := by
    simpa only [mul_left_comm, mul_comm, mul_assoc] using hi_base.const_mul c
  have hi3 : Integrable (fun x : Euclid3 ↦
      (dampedSin1D a₁ n (x i₁ - x₀ i₁) * boxSin1D h 1 (x i₂ - x₀ i₂) *
        (c * dampedCosProd1D a₃ n (x i₃ - x₀ i₃))) * (φ : Euclid3 → ℝ) x)
      (volume.restrict (Ω : Set Euclid3)) := by
    simpa only [mul_left_comm, mul_comm, mul_assoc] using hi_cos.const_mul c
  have hcongr : (fun x : Euclid3 ↦
      (dampedSin1D a₁ n (x i₁ - x₀ i₁) * boxSin1D h 1 (x i₂ - x₀ i₂) *
        (c * dampedSinSecondDeriv1D a₃ n (x i₃ - x₀ i₃))) * (φ : Euclid3 → ℝ) x) =
      fun x : Euclid3 ↦
        (-((n + 1 : ℝ) * Real.pi / a₃) ^ 2) *
          ((dampedSin1D a₁ n (x i₁ - x₀ i₁) * boxSin1D h 1 (x i₂ - x₀ i₂) *
            dampedSin1D a₃ n (x i₃ - x₀ i₃)) * (c * (φ : Euclid3 → ℝ) x)) +
        (-(Real.pi / a₃) ^ 2) *
          ((dampedSin1D a₁ n (x i₁ - x₀ i₁) * boxSin1D h 1 (x i₂ - x₀ i₂) *
            (c * dampedSin1D a₃ n (x i₃ - x₀ i₃))) * (φ : Euclid3 → ℝ) x) +
        (2 * (Real.pi / a₃) * ((n + 1 : ℝ) * Real.pi / a₃)) *
          ((dampedSin1D a₁ n (x i₁ - x₀ i₁) * boxSin1D h 1 (x i₂ - x₀ i₂) *
            (c * dampedCosProd1D a₃ n (x i₃ - x₀ i₃))) * (φ : Euclid3 → ℝ) x) := by
    ext x; simp only [dampedSinSecondDeriv1D_decomp]; ring
  rw [hcongr,
    integral_add (by convert (hi1.const_mul _).add (hi2.const_mul _)) (by convert hi3.const_mul _),
    integral_add (by convert hi1.const_mul _) (by convert hi2.const_mul _),
    integral_const_mul, integral_const_mul, integral_const_mul]; ring

private def boxHalfJ (k : Fin 3 → ℝ) (j : Fin 3) (r h : ℝ) : ℝ :=
  h * Real.sqrt (r - k j)

private def boxHalfM (k : Fin 3 → ℝ) (m : Fin 3) (r h : ℝ) : ℝ :=
  h * Real.sqrt (k m - r)

private theorem boxHalfJ_pos {k : Fin 3 → ℝ} {j : Fin 3} {r h : ℝ} (hkj : k j < r) (hh : 0 < h) :
    0 < boxHalfJ k j r h :=
  mul_pos hh (Real.sqrt_pos.mpr (sub_pos.mpr hkj))

private theorem boxHalfM_pos {k : Fin 3 → ℝ} {m : Fin 3} {r h : ℝ} (hkm : r < k m) (hh : 0 < h) :
    0 < boxHalfM k m r h :=
  mul_pos hh (Real.sqrt_pos.mpr (sub_pos.mpr hkm))

private theorem dirichletInner_boxWaveH01_sub_weightedOp_testFunction {Ω : Opens Euclid3}
    (x₀ : Euclid3) {j m l : Fin 3} (hjm : j ≠ m) (hlj : l ≠ j) (hlm : l ≠ m)
    {k : Fin 3 → ℝ} {r : ℝ} (hkj : k j < r) (hkm : r < k m)
    {h : ℝ} (hh : 0 < h)
    (hBoxΩ : coordBox3D x₀ j m l (h * Real.sqrt (r - k j)) (h * Real.sqrt (k m - r)) h ⊆
      (Ω : Set Euclid3))
    {n : ℕ} (hn : 1 ≤ n) (φ : 𝓓(Ω, ℝ)) {w : H01 Ω}
    (hw_to : w.toW1p = TauCeti.W1p.ofTestFunctionₗ volume Ω 2 φ) :
    let a_j := boxHalfJ k j r h
    let a_m := boxHalfM k m r h
    let u := boxWaveH01 Ω x₀ hjm hlj hlm (boxHalfJ_pos hkj hh) (boxHalfM_pos hkm hh) hh hBoxΩ h n
    let c : ℝ := ((n + 1 : ℝ) * Real.sqrt h)⁻¹
    r * dirichletInner Ω u w - weightedOp Ω (isEssBoundedDiagCoeff_const Ω k) u w =
      -((r - k j) * (Real.pi / a_j) ^ 2) * (∫ x in (Ω : Set Euclid3),
        (dampedSin1D a_m n (x m - x₀ m) * boxSin1D h 1 (x l - x₀ l) *
          (c * dampedTrigAntideriv1D (-1) a_j n (x j - x₀ j))) * TauCeti.W1p.gradient w.toW1p x j) -
      ((r - k m) * (Real.pi / a_m) ^ 2) * (∫ x in (Ω : Set Euclid3),
        (dampedSin1D a_j n (x j - x₀ j) * boxSin1D h 1 (x l - x₀ l) *
          (c * dampedTrigAntideriv1D (-1) a_m n (x m - x₀ m))) * TauCeti.W1p.gradient w.toW1p x m) +
      (2 * (r - k j) * (Real.pi / a_j) * ((n + 1 : ℝ) * Real.pi / a_j)) * (∫ x in (Ω : Set Euclid3),
        (dampedSin1D a_m n (x m - x₀ m) * boxSin1D h 1 (x l - x₀ l) *
          (c * dampedTrigAntideriv1D 1 a_j n (x j - x₀ j))) * TauCeti.W1p.gradient w.toW1p x j) +
      (2 * (r - k m) * (Real.pi / a_m) * ((n + 1 : ℝ) * Real.pi / a_m)) * (∫ x in (Ω : Set Euclid3),
        (dampedSin1D a_j n (x j - x₀ j) * boxSin1D h 1 (x l - x₀ l) *
          (c * dampedTrigAntideriv1D 1 a_m n (x m - x₀ m))) * TauCeti.W1p.gradient w.toW1p x m) +
      (r - k l) * (∫ x in (Ω : Set Euclid3),
        (c * boxWaveGradL x₀ j m l a_j a_m h n x) * TauCeti.W1p.gradient w.toW1p x l) := by
  intro a_j a_m u c
  have ha_j : 0 < a_j := boxHalfJ_pos hkj hh
  have ha_m : 0 < a_m := boxHalfM_pos hkm hh
  let hκ_const : IsEssBoundedDiagCoeff Ω (fun i _ ↦ k i) := isEssBoundedDiagCoeff_const Ω k
  have hgrad_u := gradient_boxWaveH01_ae Ω x₀ hjm hlj hlm ha_j ha_m hh hBoxΩ h n
  have hgrad_w : TauCeti.W1p.gradient w.toW1p =ᵐ[volume.restrict (Ω : Set Euclid3)]
      _root_.gradient (φ : Euclid3 → ℝ) := by
    rw [hw_to, TauCeti.W1p.gradient_ofTestFunctionₗ]
    exact TauCeti.gradientTestFunctionLp_apply_ae 2 φ
  have hpair_eq : r * dirichletInner Ω u w - weightedOp Ω hκ_const u w =
      (r - k j) * (∫ x in (Ω : Set Euclid3),
        (c * boxWaveGradJ x₀ j m l a_j a_m h n x) * _root_.gradient (φ : Euclid3 → ℝ) x j) +
      (r - k m) * (∫ x in (Ω : Set Euclid3),
        (c * boxWaveGradM x₀ j m l a_j a_m h n x) * _root_.gradient (φ : Euclid3 → ℝ) x m) +
      (r - k l) * (∫ x in (Ω : Set Euclid3),
        (c * boxWaveGradL x₀ j m l a_j a_m h n x) * _root_.gradient (φ : Euclid3 → ℝ) x l) := by
    rw [dirichletInner_def, laplacianOp_apply, weightedOp_apply,
      ← integral_const_mul, ← integral_sub]
    · have hcongr : (fun x : Euclid3 ↦
          r * ⟪TauCeti.W1p.gradient u.toW1p x, TauCeti.W1p.gradient w.toW1p x⟫_ℝ -
          ∑ i : Fin 3, k i * (TauCeti.W1p.gradient u.toW1p x i * TauCeti.W1p.gradient w.toW1p x i))
        =ᵐ[volume.restrict (Ω : Set Euclid3)]
        (fun x : Euclid3 ↦
          (r - k j) *
            ((c * boxWaveGradJ x₀ j m l a_j a_m h n x) *
              _root_.gradient (φ : Euclid3 → ℝ) x j) +
          (r - k m) *
            ((c * boxWaveGradM x₀ j m l a_j a_m h n x) *
              _root_.gradient (φ : Euclid3 → ℝ) x m) +
          (r - k l) *
            ((c * boxWaveGradL x₀ j m l a_j a_m h n x) *
              _root_.gradient (φ : Euclid3 → ℝ) x l)) := by
        filter_upwards [hgrad_u, hgrad_w] with x hxu hxw
        rw [PiLp.inner_apply, fin3_sum_eq hjm hlj hlm, fin3_sum_eq hjm hlj hlm]
        simp only [RCLike.inner_apply, conj_trivial]
        rw [hxu j, hxu m, hxu l, hxw, ite_eq_left rfl, ite_eq_right hjm.symm, ite_eq_left rfl,
          ite_eq_right hlj, ite_eq_right hlm]
        dsimp only [c]; ring
      have hint_coord : ∀ (G : Euclid3 → ℝ) (i : Fin 3),
          (∀ᵐ x ∂volume.restrict (Ω : Set Euclid3), TauCeti.W1p.gradient u.toW1p x i = G x) →
          Integrable (fun x : Euclid3 ↦ G x * _root_.gradient (φ : Euclid3 → ℝ) x i)
            (volume.restrict (Ω : Set Euclid3)) := fun G i hGi ↦
        ((memLp_gradient_coord u i).integrable_mul (memLp_gradient_coord w i)).congr
          (by filter_upwards [hGi, hgrad_w] with x hx hxw; simp [Pi.mul_apply, hx, hxw])
      have hintJ := hint_coord _ j
        (by filter_upwards [hgrad_u] with x hxu; rw [hxu j, ite_eq_left rfl])
      have hintM := hint_coord _ m
        (by filter_upwards [hgrad_u] with x hxu; rw [hxu m, ite_eq_right hjm.symm, ite_eq_left rfl])
      have hintL := hint_coord _ l
        (by filter_upwards [hgrad_u] with x hxu; rw [hxu l, ite_eq_right hlj, ite_eq_right hlm])
      rw [integral_congr_ae hcongr,
        integral_add (by convert (hintJ.const_mul _).add (hintM.const_mul _))
          (by convert hintL.const_mul _),
        integral_add (by convert hintJ.const_mul _) (by convert hintM.const_mul _),
        integral_const_mul, integral_const_mul, integral_const_mul]
    · exact ((memLp_gradient_coord u 0).integrable_mul (memLp_gradient_coord w 0) |>.add
        ((memLp_gradient_coord u 1).integrable_mul (memLp_gradient_coord w 1)) |>.add
        ((memLp_gradient_coord u 2).integrable_mul (memLp_gradient_coord w 2))).congr
        (Filter.Eventually.of_forall fun x ↦ by
          dsimp only [Pi.add_apply, Pi.mul_apply]; rw [PiLp.inner_apply, Fin.sum_univ_three]
          simp only [RCLike.inner_apply, conj_trivial]; ring) |>.const_mul r
    · exact integrable_weighted_sum hκ_const u w
  have hibp_j :
      ∫ x in (Ω : Set Euclid3),
        (c * boxWaveGradJ x₀ j m l a_j a_m h n x) * _root_.gradient (φ : Euclid3 → ℝ) x j =
      - ∫ x in (Ω : Set Euclid3),
        (dampedSin1D a_m n (x m - x₀ m) * boxSin1D h 1 (x l - x₀ l) *
          (c * dampedSinSecondDeriv1D a_j n (x j - x₀ j))) * (φ : Euclid3 → ℝ) x := by
    rw [show (fun x : Euclid3 ↦ (c * boxWaveGradJ x₀ j m l a_j a_m h n x) *
          _root_.gradient (φ : Euclid3 → ℝ) x j) = fun x : Euclid3 ↦
        (dampedSin1D a_m n (x m - x₀ m) * boxSin1D h 1 (x l - x₀ l) *
          (c * dampedSinDeriv1D a_j n (x j - x₀ j))) * _root_.gradient (φ : Euclid3 → ℝ) x j by
      ext x; simp only [boxWaveGradJ_apply, boxTriProd_apply]; ring]
    exact ibp_box_dampedSinDeriv_testFunction Ω x₀ hlm.symm hjm.symm hlj ha_m ha_j hh n φ
  have hibp_m :
      ∫ x in (Ω : Set Euclid3),
        (c * boxWaveGradM x₀ j m l a_j a_m h n x) * _root_.gradient (φ : Euclid3 → ℝ) x m =
      - ∫ x in (Ω : Set Euclid3),
        (dampedSin1D a_j n (x j - x₀ j) * boxSin1D h 1 (x l - x₀ l) *
          (c * dampedSinSecondDeriv1D a_m n (x m - x₀ m))) * (φ : Euclid3 → ℝ) x := by
    rw [show (fun x : Euclid3 ↦ (c * boxWaveGradM x₀ j m l a_j a_m h n x) *
          _root_.gradient (φ : Euclid3 → ℝ) x m) = fun x : Euclid3 ↦
        (dampedSin1D a_j n (x j - x₀ j) * boxSin1D h 1 (x l - x₀ l) *
          (c * dampedSinDeriv1D a_m n (x m - x₀ m))) * _root_.gradient (φ : Euclid3 → ℝ) x m by
      ext x; simp only [boxWaveGradM_apply, boxTriProd_apply]; ring]
    exact ibp_box_dampedSinDeriv_testFunction Ω x₀ hlj.symm hjm hlm ha_j ha_m hh n φ
  have hsame_int :
      (∫ x in (Ω : Set Euclid3),
        (dampedSin1D a_m n (x m - x₀ m) * boxSin1D h 1 (x l - x₀ l) *
          dampedSin1D a_j n (x j - x₀ j)) * (c * (φ : Euclid3 → ℝ) x)) =
      ∫ x in (Ω : Set Euclid3),
        (dampedSin1D a_j n (x j - x₀ j) * boxSin1D h 1 (x l - x₀ l) *
          dampedSin1D a_m n (x m - x₀ m)) * (c * (φ : Euclid3 → ℝ) x) :=
    integral_congr_ae (Filter.Eventually.of_forall fun x ↦ by ring)
  have hcancel :
      (r - k j) * ((n + 1 : ℝ) * Real.pi / a_j) ^ 2 +
        (r - k m) * ((n + 1 : ℝ) * Real.pi / a_m) ^ 2 = 0 := by
    have haj2 : a_j ^ 2 = h ^ 2 * (r - k j) := by
      dsimp only [a_j, boxHalfJ]; rw [mul_pow, Real.sq_sqrt (sub_pos.mpr hkj).le]
    have ham2 : a_m ^ 2 = h ^ 2 * (k m - r) := by
      dsimp only [a_m, boxHalfM]; rw [mul_pow, Real.sq_sqrt (sub_pos.mpr hkm).le]
    rw [div_pow, div_pow, haj2, ham2]
    field_simp [hh.ne', (sub_pos.mpr hkj).ne', (sub_pos.mpr hkm).ne']; ring
  have hgrad_to_w : ∀ (G : Euclid3 → ℝ) (i : Fin 3),
      ∫ x in (Ω : Set Euclid3), G x * _root_.gradient (φ : Euclid3 → ℝ) x i =
        ∫ x in (Ω : Set Euclid3), G x * TauCeti.W1p.gradient w.toW1p x i := fun G i ↦
    integral_congr_ae (by filter_upwards [hgrad_w] with x hxw; rw [hxw])
  rw [hpair_eq, hibp_j, hibp_m,
    integral_box_dampedSinSecondDeriv_split Ω x₀ hlm.symm hjm.symm hlj ha_m ha_j hh n c φ,
    integral_box_dampedSinSecondDeriv_split Ω x₀ hlj.symm hjm hlm ha_j ha_m hh n c φ,
    hsame_int,
    ibp_box_dampedSin_testFunction Ω x₀ hlm.symm hjm.symm hlj ha_m ha_j hh hn φ,
    ibp_box_dampedSin_testFunction Ω x₀ hlj.symm hjm hlm ha_j ha_m hh hn φ,
    ibp_box_dampedCosProd_testFunction Ω x₀ hlm.symm hjm.symm hlj ha_m ha_j hh hn φ,
    ibp_box_dampedCosProd_testFunction Ω x₀ hlj.symm hjm hlm ha_j ha_m hh hn φ,
    ← hgrad_to_w _ j, ← hgrad_to_w _ m, ← hgrad_to_w _ j, ← hgrad_to_w _ m, ← hgrad_to_w _ l]
  have h0 : -((r - k j) * ((n + 1 : ℝ) * Real.pi / a_j) ^ 2 +
        (r - k m) * ((n + 1 : ℝ) * Real.pi / a_m) ^ 2) *
      (∫ x in (Ω : Set Euclid3),
        (dampedSin1D a_j n (x j - x₀ j) * boxSin1D h 1 (x l - x₀ l) *
          dampedSin1D a_m n (x m - x₀ m)) * (c * (φ : Euclid3 → ℝ) x)) = 0 := by
    rw [hcancel]; ring
  rw [← add_zero (_ + _), ← h0]; ring

private def boxWaveResConst (k : Fin 3 → ℝ) (j m l : Fin 3) (r h : ℝ) : ℝ :=
  let a_j := boxHalfJ k j r h
  let a_m := boxHalfM k m r h
  Real.sqrt (a_j * a_m * h) *
    (3 * (r - k j) * Real.pi / (a_j * Real.sqrt h) +
     3 * |r - k m| * Real.pi / (a_m * Real.sqrt h) +
     |r - k l| * Real.pi / (Real.sqrt h * h))

private theorem abs_dirichletInner_boxWaveH01_sub_weightedOp_testFunction_le {Ω : Opens Euclid3}
    (x₀ : Euclid3) {j m l : Fin 3} (hjm : j ≠ m) (hlj : l ≠ j) (hlm : l ≠ m)
    {k : Fin 3 → ℝ} {r : ℝ} (hkj : k j < r) (hkm : r < k m)
    {h : ℝ} (hh : 0 < h)
    (hBoxΩ : coordBox3D x₀ j m l (h * Real.sqrt (r - k j)) (h * Real.sqrt (k m - r)) h ⊆
      (Ω : Set Euclid3))
    {n : ℕ} (hn : 1 ≤ n) (φ : 𝓓(Ω, ℝ)) {w : H01 Ω}
    (hw_to : w.toW1p = TauCeti.W1p.ofTestFunctionₗ volume Ω 2 φ) :
    let C_box : ℝ := boxWaveResConst k j m l r h
    let u := boxWaveH01 Ω x₀ hjm hlj hlm (boxHalfJ_pos hkj hh) (boxHalfM_pos hkm hh) hh hBoxΩ h n
    |r * dirichletInner Ω u w - weightedOp Ω (isEssBoundedDiagCoeff_const Ω k) u w| ≤
      (C_box / (n : ℝ)) * dirichletNorm Ω w := by
  intro C_box u
  let a_j := boxHalfJ k j r h
  let a_m := boxHalfM k m r h
  have ha_j : 0 < a_j := boxHalfJ_pos hkj hh
  have ha_m : 0 < a_m := boxHalfM_pos hkm hh
  let hκ_const : IsEssBoundedDiagCoeff Ω (fun i _ ↦ k i) := isEssBoundedDiagCoeff_const Ω k
  let c : ℝ := ((n + 1 : ℝ) * Real.sqrt h)⁻¹
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hc_pos : 0 < c := by dsimp only [c]; positivity
  rw [dirichletInner_boxWaveH01_sub_weightedOp_testFunction
    x₀ hjm hlj hlm hkj hkm hh hBoxΩ hn φ hw_to]
  have hbound_anti : ∀ {i₁ i₃ : Fin 3} {a₁ a₃ : ℝ} (ha₁ : 0 < a₁) (ha₃ : 0 < a₃) (s : ℝ),
      |s| ≤ 1 →
      (∀ x ∉ coordBox3D x₀ j m l a_j a_m h,
        dampedSin1D a₁ n (x i₁ - x₀ i₁) * boxSin1D h 1 (x l - x₀ l) *
          (c * dampedTrigAntideriv1D s a₃ n (x i₃ - x₀ i₃)) = 0) →
      |∫ x in (Ω : Set Euclid3),
        (dampedSin1D a₁ n (x i₁ - x₀ i₁) * boxSin1D h 1 (x l - x₀ l) *
          (c * dampedTrigAntideriv1D s a₃ n (x i₃ - x₀ i₃))) * TauCeti.W1p.gradient w.toW1p x i₃| ≤
      (c * (a₃ / ((n : ℝ) * Real.pi))) * Real.sqrt (a_j * a_m * h) * dirichletNorm Ω w := by
    intro i₁ i₃ a₁ a₃ ha₁ ha₃ s hs hsupp_x
    refine abs_setIntegral_box_mul_gradient_le Ω x₀ hjm hlj hlm ha_j ha_m hh hBoxΩ ?_
      (by positivity) ?_ hsupp_x i₃ w
    · exact (((lipschitzWith_dampedSin1D ha₁ n).continuous.measurable.comp
        (measurable_id.sub_const (x₀ i₁))).comp (EuclideanSpace.proj i₁).measurable).mul
        (((lipschitzWith_boxSin1D hh 1).continuous.measurable.comp
        (measurable_id.sub_const (x₀ l))).comp (EuclideanSpace.proj l).measurable) |>.mul
        (((continuous_dampedTrigAntideriv1D ha₃ n).measurable.comp
          (measurable_id.sub_const (x₀ i₃))).comp (EuclideanSpace.proj i₃).measurable
          |>.const_mul c)
    · intro x; rw [abs_mul, abs_mul, abs_mul, abs_of_pos hc_pos]
      exact (mul_le_mul (mul_le_mul (abs_dampedSin1D_le_one _ _ _) (abs_boxSin1D_le_one _ _ _)
        (abs_nonneg _) zero_le_one) (mul_le_mul_of_nonneg_left
        (abs_dampedTrigAntideriv1D_le ha₃ hs hn _) hc_pos.le) (by positivity)
        (mul_nonneg zero_le_one zero_le_one)).trans_eq (by ring)
  have hsupp_jm : ∀ (s : ℝ) {i₁ i₃ : Fin 3} {a₁ a₃ : ℝ},
      (a₁ = a_j ∧ a₃ = a_m ∧ i₁ = j ∧ i₃ = m ∨ a₁ = a_m ∧ a₃ = a_j ∧ i₁ = m ∧ i₃ = j) →
      ∀ x ∉ coordBox3D x₀ j m l a_j a_m h,
        dampedSin1D a₁ n (x i₁ - x₀ i₁) * boxSin1D h 1 (x l - x₀ l) *
          (c * dampedTrigAntideriv1D s a₃ n (x i₃ - x₀ i₃)) = 0 := by
    intro s i₁ i₃ a₁ a₃ hord x hx
    rw [mem_coordBox3D_iff, not_and_or, not_and_or] at hx
    simp only [dampedSin1D_apply, boxSin1D_apply, dampedTrigAntideriv1D_apply]
    rcases hord with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ <;>
      rcases hx with hj' | hm' | hl'
    · rw [cutIcc_of_not_mem a_j _ (sub_notMem_Icc_of_notMem hj')]; ring
    · rw [cutIcc_of_not_mem a_m _ (sub_notMem_Icc_of_notMem hm')]; ring
    · rw [cutIcc_of_not_mem h _ (sub_notMem_Icc_of_notMem hl')]; ring
    · rw [cutIcc_of_not_mem a_j _ (sub_notMem_Icc_of_notMem hj')]; ring
    · rw [cutIcc_of_not_mem a_m _ (sub_notMem_Icc_of_notMem hm')]; ring
    · rw [cutIcc_of_not_mem h _ (sub_notMem_Icc_of_notMem hl')]; ring
  have hb1 := hbound_anti ha_m ha_j (-1) (by norm_num) (hsupp_jm (-1) (Or.inr ⟨rfl, rfl, rfl, rfl⟩))
  have hb2 := hbound_anti ha_j ha_m (-1) (by norm_num) (hsupp_jm (-1) (Or.inl ⟨rfl, rfl, rfl, rfl⟩))
  have hb3 := hbound_anti ha_m ha_j 1 (by norm_num) (hsupp_jm 1 (Or.inr ⟨rfl, rfl, rfl, rfl⟩))
  have hb4 := hbound_anti ha_j ha_m 1 (by norm_num) (hsupp_jm 1 (Or.inl ⟨rfl, rfl, rfl, rfl⟩))
  have hb5 : |∫ x in (Ω : Set Euclid3),
      (c * boxWaveGradL x₀ j m l a_j a_m h n x) * TauCeti.W1p.gradient w.toW1p x l| ≤
      (c * (Real.pi / h)) * Real.sqrt (a_j * a_m * h) * dirichletNorm Ω w := by
    refine abs_setIntegral_box_mul_gradient_le Ω x₀ hjm hlj hlm ha_j ha_m hh hBoxΩ ?_
      (by positivity)
      (fun x ↦ by
        rw [abs_mul, abs_of_pos hc_pos]
        exact mul_le_mul_of_nonneg_left (abs_boxWaveGradL_le x₀ j m l hh n x) hc_pos.le)
      (fun x hx ↦ by
        have := boxWaveGrad_eq_zero_of_not_mem x₀ n hx l
        simp only [hlj, hlm, ↓reduceIte] at this; rw [this, mul_zero]) l w
    simp only [boxWaveGradL_apply, boxTriProd_apply, boxSinDeriv1D_apply]
    exact (((lipschitzWith_dampedSin1D ha_j n).continuous.measurable.comp
      (measurable_id.sub_const (x₀ j))).comp (EuclideanSpace.proj j).measurable).mul
      (((lipschitzWith_dampedSin1D ha_m n).continuous.measurable.comp
      (measurable_id.sub_const (x₀ m))).comp (EuclideanSpace.proj m).measurable) |>.mul
      ((measurable_cutIcc (a := h) (by fun_prop : Continuous fun t ↦
        ((1 : ℕ) : ℝ) * Real.pi / h * Real.cos (((1 : ℕ) : ℝ) * Real.pi * t / h)).measurable).comp
        ((measurable_id.sub_const (x₀ l)).comp (EuclideanSpace.proj l).measurable)) |>.const_mul c
  have hn1_ge : (n : ℝ) ≤ (n + 1 : ℝ) * n := by nlinarith
  have hn1_ge' : (n : ℝ) ≤ n + 1 := by linarith
  have ht1 : |-((r - k j) * (Real.pi / a_j) ^ 2)| *
      (c * (a_j / ((n : ℝ) * Real.pi)) * Real.sqrt (a_j * a_m * h)) ≤
      Real.sqrt (a_j * a_m * h) * ((r - k j) * Real.pi / (a_j * Real.sqrt h)) / (n : ℝ) := by
    rw [abs_neg, abs_of_pos (mul_pos (sub_pos.mpr hkj) (by positivity)),
      show (r - k j) * (Real.pi / a_j) ^ 2 *
        (c * (a_j / ((n : ℝ) * Real.pi)) * Real.sqrt (a_j * a_m * h)) =
        Real.sqrt (a_j * a_m * h) * ((r - k j) * Real.pi / (a_j * Real.sqrt h)) /
          ((n + 1 : ℝ) * n) by
      dsimp only [c]; field_simp [ha_j.ne', hn_pos.ne', (by positivity : (n + 1 : ℝ) ≠ 0),
        Real.pi_pos.ne', (Real.sqrt_pos.mpr hh).ne']]
    exact div_le_div_of_nonneg_left (by have := sub_pos.mpr hkj; positivity) hn_pos hn1_ge
  have ht2 : |((r - k m) * (Real.pi / a_m) ^ 2)| *
      (c * (a_m / ((n : ℝ) * Real.pi)) * Real.sqrt (a_j * a_m * h)) ≤
      Real.sqrt (a_j * a_m * h) * (|r - k m| * Real.pi / (a_m * Real.sqrt h)) / (n : ℝ) := by
    rw [abs_mul, abs_of_pos (by positivity : 0 < (Real.pi / a_m) ^ 2),
      show |r - k m| * (Real.pi / a_m) ^ 2 *
        (c * (a_m / ((n : ℝ) * Real.pi)) * Real.sqrt (a_j * a_m * h)) =
        Real.sqrt (a_j * a_m * h) * (|r - k m| * Real.pi / (a_m * Real.sqrt h)) /
          ((n + 1 : ℝ) * n) by
      dsimp only [c]; field_simp [ha_m.ne', hn_pos.ne', (by positivity : (n + 1 : ℝ) ≠ 0),
        Real.pi_pos.ne', (Real.sqrt_pos.mpr hh).ne']]
    exact div_le_div_of_nonneg_left (by positivity) hn_pos hn1_ge
  have ht3 : |2 * (r - k j) * (Real.pi / a_j) * ((n + 1 : ℝ) * Real.pi / a_j)| *
      (c * (a_j / ((n : ℝ) * Real.pi)) * Real.sqrt (a_j * a_m * h)) =
      Real.sqrt (a_j * a_m * h) * (2 * (r - k j) * Real.pi / (a_j * Real.sqrt h)) / (n : ℝ) := by
    rw [abs_of_pos (by have := sub_pos.mpr hkj; positivity)]; dsimp only [c]
    field_simp [ha_j.ne', hn_pos.ne', (by positivity : (n + 1 : ℝ) ≠ 0),
      Real.pi_pos.ne', (Real.sqrt_pos.mpr hh).ne']
  have ht4 : |2 * (r - k m) * (Real.pi / a_m) * ((n + 1 : ℝ) * Real.pi / a_m)| *
      (c * (a_m / ((n : ℝ) * Real.pi)) * Real.sqrt (a_j * a_m * h)) =
      Real.sqrt (a_j * a_m * h) * (2 * |r - k m| * Real.pi / (a_m * Real.sqrt h)) / (n : ℝ) := by
    rw [show |2 * (r - k m) * (Real.pi / a_m) * ((n + 1 : ℝ) * Real.pi / a_m)| =
        2 * |r - k m| * (Real.pi / a_m) * ((n + 1 : ℝ) * Real.pi / a_m) by
      simp only [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2),
        abs_of_pos (by positivity : 0 < Real.pi / a_m),
        abs_of_pos (by positivity : 0 < (n + 1 : ℝ) * Real.pi / a_m)]]
    dsimp only [c]; field_simp [ha_m.ne', hn_pos.ne', (by positivity : (n + 1 : ℝ) ≠ 0),
      Real.pi_pos.ne', (Real.sqrt_pos.mpr hh).ne']
  have ht5 : |r - k l| * (c * (Real.pi / h) * Real.sqrt (a_j * a_m * h)) ≤
      Real.sqrt (a_j * a_m * h) * (|r - k l| * Real.pi / (Real.sqrt h * h)) / (n : ℝ) := by
    rw [show |r - k l| * (c * (Real.pi / h) * Real.sqrt (a_j * a_m * h)) =
        Real.sqrt (a_j * a_m * h) * (|r - k l| * Real.pi / (Real.sqrt h * h)) / (n + 1 : ℝ) by
      dsimp only [c]
      field_simp [hh.ne', (by positivity : (n + 1 : ℝ) ≠ 0), (Real.sqrt_pos.mpr hh).ne']]
    exact div_le_div_of_nonneg_left (by positivity) hn_pos hn1_ge'
  have hnw := dirichletNorm_nonneg Ω w
  have hsum :
      (Real.sqrt (a_j * a_m * h) * ((r - k j) * Real.pi / (a_j * Real.sqrt h)) / (n : ℝ) +
       Real.sqrt (a_j * a_m * h) * (|r - k m| * Real.pi / (a_m * Real.sqrt h)) / (n : ℝ) +
       Real.sqrt (a_j * a_m * h) * (2 * (r - k j) * Real.pi / (a_j * Real.sqrt h)) / (n : ℝ) +
       Real.sqrt (a_j * a_m * h) * (2 * |r - k m| * Real.pi / (a_m * Real.sqrt h)) / (n : ℝ) +
       Real.sqrt (a_j * a_m * h) * (|r - k l| * Real.pi / (Real.sqrt h * h)) / (n : ℝ)) *
      dirichletNorm Ω w = C_box / (n : ℝ) * dirichletNorm Ω w := by
    dsimp only [C_box, boxWaveResConst]; ring
  have habs5 (a b d e f : ℝ) : |a - b + d + e + f| ≤ |a| + |b| + |d| + |e| + |f| := by
    linarith [abs_add_le (a - b + d + e) f, abs_add_le (a - b + d) e,
      abs_add_le (a - b) d, abs_sub a b]
  dsimp only [a_j, a_m, boxHalfJ, boxHalfM] at ht1 ht2 ht3 ht4 ht5 hsum
  have h1 := mul_le_mul_of_nonneg_right ht1 hnw
  have h2 := mul_le_mul_of_nonneg_right ht2 hnw
  have h3 := congrArg (· * dirichletNorm Ω w) ht3
  have h4 := congrArg (· * dirichletNorm Ω w) ht4
  have h5 := mul_le_mul_of_nonneg_right ht5 hnw
  calc
    |-((r - k j) * (Real.pi / a_j) ^ 2) * (∫ x in (Ω : Set Euclid3),
        (dampedSin1D a_m n (x m - x₀ m) * boxSin1D h 1 (x l - x₀ l) *
          (c * dampedTrigAntideriv1D (-1) a_j n (x j - x₀ j))) * TauCeti.W1p.gradient w.toW1p x j) -
      ((r - k m) * (Real.pi / a_m) ^ 2) * (∫ x in (Ω : Set Euclid3),
        (dampedSin1D a_j n (x j - x₀ j) * boxSin1D h 1 (x l - x₀ l) *
          (c * dampedTrigAntideriv1D (-1) a_m n (x m - x₀ m))) * TauCeti.W1p.gradient w.toW1p x m) +
      (2 * (r - k j) * (Real.pi / a_j) * ((n + 1 : ℝ) * Real.pi / a_j)) * (∫ x in (Ω : Set Euclid3),
        (dampedSin1D a_m n (x m - x₀ m) * boxSin1D h 1 (x l - x₀ l) *
          (c * dampedTrigAntideriv1D 1 a_j n (x j - x₀ j))) * TauCeti.W1p.gradient w.toW1p x j) +
      (2 * (r - k m) * (Real.pi / a_m) * ((n + 1 : ℝ) * Real.pi / a_m)) * (∫ x in (Ω : Set Euclid3),
        (dampedSin1D a_j n (x j - x₀ j) * boxSin1D h 1 (x l - x₀ l) *
          (c * dampedTrigAntideriv1D 1 a_m n (x m - x₀ m))) * TauCeti.W1p.gradient w.toW1p x m) +
      (r - k l) * (∫ x in (Ω : Set Euclid3),
        (c * boxWaveGradL x₀ j m l a_j a_m h n x) * TauCeti.W1p.gradient w.toW1p x l)|
      ≤ |-((r - k j) * (Real.pi / a_j) ^ 2)| * |∫ x in (Ω : Set Euclid3),
          (dampedSin1D a_m n (x m - x₀ m) * boxSin1D h 1 (x l - x₀ l) *
            (c * dampedTrigAntideriv1D (-1) a_j n (x j - x₀ j))) *
            TauCeti.W1p.gradient w.toW1p x j| +
        |(r - k m) * (Real.pi / a_m) ^ 2| * |∫ x in (Ω : Set Euclid3),
          (dampedSin1D a_j n (x j - x₀ j) * boxSin1D h 1 (x l - x₀ l) *
            (c * dampedTrigAntideriv1D (-1) a_m n (x m - x₀ m))) *
            TauCeti.W1p.gradient w.toW1p x m| +
        |2 * (r - k j) * (Real.pi / a_j) * ((n + 1 : ℝ) * Real.pi / a_j)| *
          |∫ x in (Ω : Set Euclid3),
            (dampedSin1D a_m n (x m - x₀ m) * boxSin1D h 1 (x l - x₀ l) *
              (c * dampedTrigAntideriv1D 1 a_j n (x j - x₀ j))) *
              TauCeti.W1p.gradient w.toW1p x j| +
        |2 * (r - k m) * (Real.pi / a_m) * ((n + 1 : ℝ) * Real.pi / a_m)| *
          |∫ x in (Ω : Set Euclid3),
            (dampedSin1D a_j n (x j - x₀ j) * boxSin1D h 1 (x l - x₀ l) *
              (c * dampedTrigAntideriv1D 1 a_m n (x m - x₀ m))) *
              TauCeti.W1p.gradient w.toW1p x m| +
        |r - k l| * |∫ x in (Ω : Set Euclid3),
          (c * boxWaveGradL x₀ j m l a_j a_m h n x) * TauCeti.W1p.gradient w.toW1p x l| := by
        refine (habs5 _ _ _ _ _).trans_eq ?_; simp only [abs_mul]
    _ ≤ |-((r - k j) * (Real.pi / a_j) ^ 2)| *
          (c * (a_j / ((n : ℝ) * Real.pi)) * Real.sqrt (a_j * a_m * h) * dirichletNorm Ω w) +
        |(r - k m) * (Real.pi / a_m) ^ 2| *
          (c * (a_m / ((n : ℝ) * Real.pi)) * Real.sqrt (a_j * a_m * h) * dirichletNorm Ω w) +
        |2 * (r - k j) * (Real.pi / a_j) * ((n + 1 : ℝ) * Real.pi / a_j)| *
          (c * (a_j / ((n : ℝ) * Real.pi)) * Real.sqrt (a_j * a_m * h) * dirichletNorm Ω w) +
        |2 * (r - k m) * (Real.pi / a_m) * ((n + 1 : ℝ) * Real.pi / a_m)| *
          (c * (a_m / ((n : ℝ) * Real.pi)) * Real.sqrt (a_j * a_m * h) * dirichletNorm Ω w) +
        |r - k l| * (c * (Real.pi / h) * Real.sqrt (a_j * a_m * h) * dirichletNorm Ω w) := by
        gcongr
    _ ≤ C_box / (n : ℝ) * dirichletNorm Ω w := by
        dsimp only [a_j, a_m, boxHalfJ, boxHalfM]; linarith [h1, h2, h3, h4, h5, hsum]

private theorem dirichletNorm_sub_smul_preconditionedOp_const_le {Ω : Opens Euclid3}
    (hΩ : Bornology.IsBounded (Ω : Set Euclid3)) (x₀ : Euclid3)
    {j m l : Fin 3} (hjm : j ≠ m) (hlj : l ≠ j) (hlm : l ≠ m)
    {k : Fin 3 → ℝ} {r : ℝ} (hkj : k j < r) (hkm : r < k m)
    {h : ℝ} (hh : 0 < h)
    (hBoxΩ : coordBox3D x₀ j m l (h * Real.sqrt (r - k j)) (h * Real.sqrt (k m - r)) h ⊆
      (Ω : Set Euclid3))
    {n : ℕ} (hn : 1 ≤ n) :
    let C_box : ℝ := boxWaveResConst k j m l r h
    dirichletNorm Ω
      ((r • (1 : H01 Ω →L[ℝ] H01 Ω) - preconditionedOp Ω hΩ (isEssBoundedDiagCoeff_const Ω k))
        (boxWaveH01 Ω x₀ hjm hlj hlm (boxHalfJ_pos hkj hh) (boxHalfM_pos hkm hh) hh hBoxΩ h n)) ≤
      C_box / (n : ℝ) := by
  intro C_box
  let a_j := boxHalfJ k j r h
  let a_m := boxHalfM k m r h
  have ha_j : 0 < a_j := boxHalfJ_pos hkj hh
  have ha_m : 0 < a_m := boxHalfM_pos hkm hh
  let hκ_const : IsEssBoundedDiagCoeff Ω (fun i _ ↦ k i) := isEssBoundedDiagCoeff_const Ω k
  let u := boxWaveH01 Ω x₀ hjm hlj hlm ha_j ha_m hh hBoxΩ h n
  have hC_nonneg : 0 ≤ C_box / (n : ℝ) := by dsimp only [C_box, boxWaveResConst]; positivity
  refine dirichletNorm_sub_smul_preconditionedOp_le hΩ hκ_const r u hC_nonneg fun v ↦ ?_
  let L : H01 Ω →L[ℝ] ℝ := r • laplacianOp Ω u - weightedOp Ω hκ_const u
  let Φ : H01 Ω → ℝ := fun w ↦ |L w| - (C_box / (n : ℝ)) * dirichletNorm Ω w
  have htoW1p_cont : Continuous (fun w : H01 Ω ↦ w.toW1p) := by
    rw [Metric.continuous_iff]; intro w ε hε; refine ⟨ε, hε, fun w' hw' ↦ ?_⟩
    rw [dist_eq_norm, ← H01.toW1p_sub, ← H01.norm_eq, ← dist_eq_norm]; exact hw'
  have hΦ_cont : Continuous Φ := by
    refine L.continuous.abs.sub (continuous_const.mul ?_)
    have hgrad_cont : Continuous (fun w : H01 Ω ↦ TauCeti.W1p.gradient w.toW1p) := by
      simpa only [Function.comp_def, TauCeti.W1p.gradientL_apply] using
        (TauCeti.W1p.gradientL (mu := volume) (Omega := Ω) (p := 2)).continuous.comp htoW1p_cont
    have heq : dirichletNorm Ω = fun w : H01 Ω ↦ ‖TauCeti.W1p.gradient w.toW1p‖ :=
      funext (dirichletNorm_eq_norm_gradient Ω)
    rw [heq]; exact hgrad_cont.norm
  let S : Set (TauCeti.W1p volume Ω 2) := {x | ∃ w : H01 Ω, w.toW1p = x ∧ Φ w ≤ 0}
  have hS_closed : IsClosed S := by
    refine isSeqClosed_iff_isClosed.mp fun x_seq x hx_mem hx_lim ↦ ?_
    choose u_seq hu_to hu_le using hx_mem
    have hu_cauchy : CauchySeq u_seq := by
      rw [Metric.cauchySeq_iff]; intro ε hε
      obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hx_lim.cauchySeq ε hε
      refine ⟨N, fun m hm k hk ↦ ?_⟩
      rw [dist_eq_norm, H01.norm_eq, H01.toW1p_sub, hu_to m, hu_to k, ← dist_eq_norm]
      exact hN m hm k hk
    obtain ⟨u_lim, hu_lim⟩ := cauchySeq_tendsto_of_complete hu_cauchy
    have hto_lim : Filter.Tendsto (fun k ↦ (u_seq k).toW1p) Filter.atTop (nhds u_lim.toW1p) :=
      (htoW1p_cont.tendsto u_lim).comp hu_lim
    exact ⟨u_lim, tendsto_nhds_unique hto_lim (by simpa only [hu_to] using hx_lim),
      (isClosed_le hΦ_cont continuous_const).mem_of_tendsto hu_lim
        (Filter.Eventually.of_forall hu_le)⟩
  have hS_test : ∀ φ : 𝓓(Ω, ℝ), TauCeti.W1p.ofTestFunctionₗ volume Ω 2 φ ∈ S := by
    intro φ; obtain ⟨w, hw_to⟩ := exists_h01_of_testFunction Ω φ
    refine ⟨w, hw_to, ?_⟩
    change |r * laplacianOp Ω u w - weightedOp Ω hκ_const u w| -
      (C_box / (n : ℝ)) * dirichletNorm Ω w ≤ 0
    rw [← dirichletInner_def]
    linarith [abs_dirichletInner_boxWaveH01_sub_weightedOp_testFunction_le x₀ hjm hlj hlm
      hkj hkm hh hBoxΩ hn φ hw_to]
  obtain ⟨u_v, hto, hw_le⟩ := TauCeti.w1p0Submodule_subset_of_isClosed hS_closed hS_test v.toW1p_mem
  have hlap : laplacianOp Ω u u_v = laplacianOp Ω u v := by
    rw [laplacianOp_apply, laplacianOp_apply, hto]
  have hwop : weightedOp Ω hκ_const u u_v = weightedOp Ω hκ_const u v := by
    rw [weightedOp_apply, weightedOp_apply, hto]
  have hdn : dirichletNorm Ω u_v = dirichletNorm Ω v := by
    rw [dirichletNorm_eq_norm_gradient, dirichletNorm_eq_norm_gradient, hto]
  have hw_le' : |r * laplacianOp Ω u u_v - weightedOp Ω hκ_const u u_v| -
      (C_box / (n : ℝ)) * dirichletNorm Ω u_v ≤ 0 := hw_le
  rw [hlap, hwop, hdn, ← dirichletInner_def] at hw_le'
  exact sub_nonpos.mp hw_le'

private theorem abs_weightedOp_sub_const_le {Ω : Opens Euclid3}
    {κ : Fin 3 → Euclid3 → ℝ} (hκ : IsEssBoundedDiagCoeff Ω κ)
    (x₀ : Euclid3) {j m l : Fin 3} (hjm : j ≠ m) (hlj : l ≠ j) (hlm : l ≠ m)
    {a_j a_m h : ℝ} (ha_j : 0 < a_j) (ha_m : 0 < a_m) (hh : 0 < h)
    (hBoxΩ : coordBox3D x₀ j m l a_j a_m h ⊆ (Ω : Set Euclid3))
    {k : Fin 3 → ℝ} {ε : ℝ} (hε : 0 ≤ ε)
    (hclose : ∀ i : Fin 3, ∀ x ∈ coordBox3D x₀ j m l a_j a_m h, |κ i x - k i| ≤ ε)
    (n : ℕ) (v : H01 Ω) :
    let hκ_const : IsEssBoundedDiagCoeff Ω (fun i _ ↦ k i) := isEssBoundedDiagCoeff_const Ω k
    let u := boxWaveH01 Ω x₀ hjm hlj hlm ha_j ha_m hh hBoxΩ h n
    |weightedOp Ω hκ u v - weightedOp Ω hκ_const u v| ≤
      ε * dirichletNorm Ω u * dirichletNorm Ω v := by
  intro hκ_const u
  rw [weightedOp_apply, weightedOp_apply, ← integral_sub (integrable_weighted_sum hκ u v)
    (integrable_weighted_sum hκ_const u v)]
  have hpoint : ∀ᵐ x ∂volume.restrict (Ω : Set Euclid3),
      ‖∑ i : Fin 3,
          κ i x * (TauCeti.W1p.gradient u.toW1p x i * TauCeti.W1p.gradient v.toW1p x i) -
        ∑ i : Fin 3,
          k i * (TauCeti.W1p.gradient u.toW1p x i * TauCeti.W1p.gradient v.toW1p x i)‖ ≤
      ε * (‖TauCeti.W1p.gradient u.toW1p x‖ * ‖TauCeti.W1p.gradient v.toW1p x‖) := by
    filter_upwards [gradient_boxWaveH01_ae Ω x₀ hjm hlj hlm ha_j ha_m hh hBoxΩ h n] with x hxu
    rw [Real.norm_eq_abs, ← Finset.sum_sub_distrib]
    by_cases hxB : x ∈ coordBox3D x₀ j m l a_j a_m h
    · calc
        _ ≤ ∑ i : Fin 3,
              |(κ i x - k i) *
                (TauCeti.W1p.gradient u.toW1p x i * TauCeti.W1p.gradient v.toW1p x i)| :=
            (Finset.abs_sum_le_sum_abs _ _).trans
              (le_of_eq (Finset.sum_congr rfl fun i _ ↦ by ring_nf))
        _ ≤ ε * ∑ i : Fin 3,
              |TauCeti.W1p.gradient u.toW1p x i| * |TauCeti.W1p.gradient v.toW1p x i| := by
            rw [Finset.mul_sum]; refine Finset.sum_le_sum fun i _ ↦ ?_
            rw [abs_mul, abs_mul]
            exact mul_le_mul_of_nonneg_right (hclose i x hxB) (by positivity)
        _ ≤ ε * (‖TauCeti.W1p.gradient u.toW1p x‖ * ‖TauCeti.W1p.gradient v.toW1p x‖) := by
            refine mul_le_mul_of_nonneg_left ?_ hε
            have hcs := (abs_le.mp (abs_real_inner_le_norm
              (WithLp.toLp 2 (fun i : Fin 3 ↦ |TauCeti.W1p.gradient v.toW1p x i|) : Euclid3)
              (WithLp.toLp 2 (fun i : Fin 3 ↦ |TauCeti.W1p.gradient u.toW1p x i|) : Euclid3))).2
            simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, PiLp.norm_eq_of_L2,
              Real.norm_eq_abs, sq_abs] at hcs ⊢
            linarith [mul_comm (√(∑ i : Fin 3, |(TauCeti.W1p.gradient u.toW1p x) i| ^ 2))
              (√(∑ i : Fin 3, |(TauCeti.W1p.gradient v.toW1p x) i| ^ 2))]
    · have hu0 : TauCeti.W1p.gradient u.toW1p x = 0 := by
        ext i; rw [hxu i, boxWaveGrad_eq_zero_of_not_mem x₀ n hxB i]; simp
      simp [hu0]
  have hgu_lp := Lp.memLp (TauCeti.W1p.gradient u.toW1p)
  have hgv_lp := Lp.memLp (TauCeti.W1p.gradient v.toW1p)
  have hprod_int := hgu_lp.norm.integrable_mul hgv_lp.norm
  have hcs := integral_mul_norm_le_Lp_mul_Lq
    (by constructor <;> norm_num : Real.HolderConjugate 2 2)
    (by convert hgu_lp; norm_num : MemLp (TauCeti.W1p.gradient u.toW1p) (ENNReal.ofReal 2) _)
    (by convert hgv_lp; norm_num : MemLp (TauCeti.W1p.gradient v.toW1p) (ENNReal.ofReal 2) _)
  have hnorm_eq : ∀ w : H01 Ω,
      (∫ a in (Ω : Set Euclid3), ‖TauCeti.W1p.gradient w.toW1p a‖ ^ (2 : ℝ)) ^
        (1 / 2 : ℝ) = dirichletNorm Ω w := fun w ↦ by
    simp_rw [Real.rpow_two]
    rw [TauCeti.W1p.integral_norm_gradient_sq_eq_norm_gradient_sq,
      ← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg _), ← dirichletNorm_eq_norm_gradient]
    norm_num
  rw [hnorm_eq u, hnorm_eq v] at hcs
  calc
    ‖∫ x in (Ω : Set Euclid3),
        (∑ i : Fin 3,
            κ i x * (TauCeti.W1p.gradient u.toW1p x i * TauCeti.W1p.gradient v.toW1p x i) -
         ∑ i : Fin 3,
            k i * (TauCeti.W1p.gradient u.toW1p x i * TauCeti.W1p.gradient v.toW1p x i))‖
      ≤ ∫ x in (Ω : Set Euclid3),
          ‖∑ i : Fin 3,
              κ i x * (TauCeti.W1p.gradient u.toW1p x i * TauCeti.W1p.gradient v.toW1p x i) -
           ∑ i : Fin 3,
              k i * (TauCeti.W1p.gradient u.toW1p x i * TauCeti.W1p.gradient v.toW1p x i)‖ :=
        norm_integral_le_integral_norm _
    _ ≤ ∫ x in (Ω : Set Euclid3),
          ε * (‖TauCeti.W1p.gradient u.toW1p x‖ * ‖TauCeti.W1p.gradient v.toW1p x‖) :=
        integral_mono_ae
          ((integrable_weighted_sum hκ u v).sub (integrable_weighted_sum hκ_const u v)).norm
          (hprod_int.const_mul ε) hpoint
    _ = ε * ∫ x in (Ω : Set Euclid3),
          ‖TauCeti.W1p.gradient u.toW1p x‖ * ‖TauCeti.W1p.gradient v.toW1p x‖ :=
        integral_const_mul _ _
    _ ≤ ε * (dirichletNorm Ω u * dirichletNorm Ω v) := mul_le_mul_of_nonneg_left hcs hε
    _ = ε * dirichletNorm Ω u * dirichletNorm Ω v := by ring

/-! ### Main Spectral Gap Inclusion Theorems (Lemmas 2.3 and 2.4) -/

private theorem exists_boxWave_approx {Ω : Opens Euclid3}
    (hΩ : Bornology.IsBounded (Ω : Set Euclid3))
    (x₀ : Euclid3) {j m l : Fin 3} (hjm : j ≠ m) (hlj : l ≠ j) (hlm : l ≠ m)
    {k : Fin 3 → ℝ} {r : ℝ} (hkj : k j < r) (hkm : r < k m)
    {h : ℝ} (hh : 0 < h)
    (hBoxΩ : coordBox3D x₀ j m l (h * Real.sqrt (r - k j)) (h * Real.sqrt (k m - r)) h ⊆
      (Ω : Set Euclid3)) :
    let a_j := h * Real.sqrt (r - k j)
    let a_m := h * Real.sqrt (k m - r)
    let c₀ := Real.sqrt (Real.pi ^ 2 / 128 *
      (Real.sqrt (k m - r) / Real.sqrt (r - k j) +
       Real.sqrt (r - k j) / Real.sqrt (k m - r)))
    let C_up := Real.sqrt ((Real.pi ^ 2 / 2) *
      (Real.sqrt (k m - r) / Real.sqrt (r - k j) +
       Real.sqrt (r - k j) / Real.sqrt (k m - r)) +
      Real.pi ^ 2 * Real.sqrt (r - k j) * Real.sqrt (k m - r) / 32)
    let C_box := Real.sqrt (a_j * a_m * h) *
      (3 * (r - k j) * Real.pi / (a_j * Real.sqrt h) +
       3 * |r - k m| * Real.pi / (a_m * Real.sqrt h) +
       |r - k l| * Real.pi / (Real.sqrt h * h))
    ∃ u : ℕ → H01 Ω,
      (∀ n : ℕ, 3 ≤ n → c₀ ≤ dirichletNorm Ω (u n)) ∧
      (∀ n : ℕ, 1 ≤ n → dirichletNorm Ω (u n) ≤ C_up) ∧
      (∀ n : ℕ, 1 ≤ n →
        dirichletNorm Ω
          ((r • (1 : H01 Ω →L[ℝ] H01 Ω) -
            preconditionedOp Ω hΩ (isEssBoundedDiagCoeff_const Ω k)) (u n)) ≤
          C_box / (n : ℝ)) ∧
      (∀ {κ : Fin 3 → Euclid3 → ℝ} (hκ : IsEssBoundedDiagCoeff Ω κ) {ε : ℝ}, 0 ≤ ε →
        (∀ i : Fin 3, ∀ x ∈ coordBox3D x₀ j m l a_j a_m h, |κ i x - k i| ≤ ε) →
        ∀ (n : ℕ) (v : H01 Ω),
          |weightedOp Ω hκ (u n) v -
            weightedOp Ω (isEssBoundedDiagCoeff_const Ω k) (u n) v| ≤
            ε * dirichletNorm Ω (u n) * dirichletNorm Ω v) := by
  intro a_j a_m c₀ C_up C_box
  have ha_j : 0 < a_j := mul_pos hh (Real.sqrt_pos.mpr (sub_pos.mpr hkj))
  have ha_m : 0 < a_m := mul_pos hh (Real.sqrt_pos.mpr (sub_pos.mpr hkm))
  refine ⟨fun n ↦ boxWaveH01 Ω x₀ hjm hlj hlm ha_j ha_m hh hBoxΩ h n,
    fun n hn ↦ dirichletNorm_boxWaveH01_lower Ω x₀ hjm hlj hlm hkj hkm hh hBoxΩ hn,
    fun n hn ↦ dirichletNorm_boxWaveH01_upper Ω x₀ hjm hlj hlm hkj hkm hh hBoxΩ hn,
    fun n hn ↦ dirichletNorm_sub_smul_preconditionedOp_const_le hΩ x₀ hjm hlj hlm hkj hkm
      hh hBoxΩ hn,
    fun {κ} hκ {ε} hε hclose n v ↦ abs_weightedOp_sub_const_le hκ x₀ hjm hlj hlm ha_j ha_m hh hBoxΩ
      hε hclose n v⟩

/-- Residual bound for `boxWaveH01` against a constant diagonal conductivity `k`. -/
theorem dirichletNorm_sub_smul_preconditionedOp_const_boxWaveH01_le {Ω : Opens Euclid3}
    (hΩ : Bornology.IsBounded (Ω : Set Euclid3)) (x₀ : Euclid3)
    {j m l : Fin 3} (hjm : j ≠ m) (hlj : l ≠ j) (hlm : l ≠ m)
    {k : Fin 3 → ℝ} {r : ℝ} (hkj : k j < r) (hkm : r < k m)
    {h : ℝ} (hh : 0 < h)
    (hBoxΩ : coordBox3D x₀ j m l (h * Real.sqrt (r - k j)) (h * Real.sqrt (k m - r)) h ⊆
      (Ω : Set Euclid3))
    {n : ℕ} (hn : 1 ≤ n) :
    let a_j := h * Real.sqrt (r - k j)
    let a_m := h * Real.sqrt (k m - r)
    let C_box := Real.sqrt (a_j * a_m * h) *
      (3 * (r - k j) * Real.pi / (a_j * Real.sqrt h) +
       3 * |r - k m| * Real.pi / (a_m * Real.sqrt h) +
       |r - k l| * Real.pi / (Real.sqrt h * h))
    dirichletNorm Ω
      ((r • (1 : H01 Ω →L[ℝ] H01 Ω) - preconditionedOp Ω hΩ (isEssBoundedDiagCoeff_const Ω k))
        (boxWaveH01 Ω x₀ hjm hlj hlm (mul_pos hh (Real.sqrt_pos.mpr (sub_pos.mpr hkj)))
          (mul_pos hh (Real.sqrt_pos.mpr (sub_pos.mpr hkm))) hh hBoxΩ h n)) ≤
      C_box / (n : ℝ) :=
  dirichletNorm_sub_smul_preconditionedOp_const_le hΩ x₀ hjm hlj hlm hkj hkm hh hBoxΩ hn

private theorem Icc_subset_realSpectrum_of_Ioo
    {A : Type*} [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A] (T : A)
    {a b : ℝ} (hab : a < b)
    (hIoo : Set.Ioo a b ⊆ {r : ℝ | algebraMap ℝ ℂ r ∈ spectrum ℂ T}) :
    ∀ r ∈ Set.Icc a b, algebraMap ℝ ℂ r ∈ spectrum ℂ T := by
  have hclosed : IsClosed {r : ℝ | algebraMap ℝ ℂ r ∈ spectrum ℂ T} :=
    IsClosed.preimage Complex.continuous_ofReal (spectrum.isClosed T)
  change Set.Icc a b ⊆ {r : ℝ | algebraMap ℝ ℂ r ∈ spectrum ℂ T}
  rw [← closure_Ioo hab.ne]; exact closure_minimal hIoo hclosed

/-- **Spectral gap inclusion on a subdomain of constant conductivity** (Lemma 2.3, `\label{lem23}`):
if `K(x) = diag(κ 0 x, κ 1 x, κ 2 x)` is constant on some nonempty open subdomain `S ⊆ Ω` and
`sup_Ω κ_j < inf_Ω κ_m` (`j ≠ m`), then the entire closed interval `[sup_Ω κ_j, inf_Ω κ_m]`
lies in `sp(ℒ⁻¹ 𝒜)`. -/
theorem Icc_sup_inf_subset_spectrum_of_constOn
    (Ω : Opens Euclid3) (hΩ : Bornology.IsBounded (Ω : Set Euclid3))
    {κ : Fin 3 → Euclid3 → ℝ} (hκ : IsEssBoundedDiagCoeff Ω κ)
    {S : Opens Euclid3} (hSΩ : (S : Set Euclid3) ⊆ (Ω : Set Euclid3))
    (hSne : (S : Set Euclid3).Nonempty)
    (hconst : ∃ k : Fin 3 → ℝ, ∀ i : Fin 3, ∀ x ∈ (S : Set Euclid3), κ i x = k i)
    {j m : Fin 3} (hjm : j ≠ m)
    (hj_bdd : BddAbove (κ j '' (Ω : Set Euclid3)))
    (hm_bdd : BddBelow (κ m '' (Ω : Set Euclid3)))
    (hgap : sSup (κ j '' (Ω : Set Euclid3)) < sInf (κ m '' (Ω : Set Euclid3))) :
    ∀ r ∈ Set.Icc (sSup (κ j '' (Ω : Set Euclid3))) (sInf (κ m '' (Ω : Set Euclid3))),
      algebraMap ℝ ℂ r ∈ spectrum ℂ (preconditionedOpC Ω hΩ hκ) := by
  refine Icc_subset_realSpectrum_of_Ioo (preconditionedOpC Ω hΩ hκ) hgap fun r hr ↦ ?_
  obtain ⟨x₀, hx₀S⟩ := hSne; obtain ⟨k, hk⟩ := hconst
  have hx₀Ω : x₀ ∈ (Ω : Set Euclid3) := hSΩ hx₀S
  have hkj : k j < r := lt_of_le_of_lt ((hk j x₀ hx₀S).symm ▸ le_csSup hj_bdd ⟨x₀, hx₀Ω, rfl⟩) hr.1
  have hkm : r < k m := lt_of_lt_of_le hr.2 ((hk m x₀ hx₀S).symm ▸ csInf_le hm_bdd ⟨x₀, hx₀Ω, rfl⟩)
  let l := thirdCoord j m
  have hlj : l ≠ j := thirdCoord_ne_left hjm; have hlm : l ≠ m := thirdCoord_ne_right hjm
  obtain ⟨h, hh, hBoxS'⟩ := exists_box_subset_of_mem_open hx₀S hjm hlj hlm
    (Real.sqrt_pos.mpr (sub_pos.mpr hkj)) (Real.sqrt_pos.mpr (sub_pos.mpr hkm)) zero_lt_one
  have hBoxS : coordBox3D x₀ j m l (h * Real.sqrt (r - k j)) (h * Real.sqrt (k m - r)) h ⊆
      (S : Set Euclid3) := by simpa only [mul_one] using hBoxS'
  obtain ⟨w_seq, hlow, _, hres, hpert⟩ :=
    exists_boxWave_approx hΩ x₀ hjm hlj hlm hkj hkm hh (hBoxS.trans hSΩ)
  let u_seq : ℕ → H01 Ω := fun n ↦ w_seq (n + 3)
  let c₀ := Real.sqrt (Real.pi ^ 2 / 128 *
    (Real.sqrt (k m - r) / Real.sqrt (r - k j) + Real.sqrt (r - k j) / Real.sqrt (k m - r)))
  have hc₀ : 0 < c₀ := Real.sqrt_pos.mpr (by
    have := Real.sqrt_pos.mpr (sub_pos.mpr hkj)
    have := Real.sqrt_pos.mpr (sub_pos.mpr hkm); positivity)
  let hκ_const : IsEssBoundedDiagCoeff Ω (fun i _ ↦ k i) := isEssBoundedDiagCoeff_const Ω k
  refine mem_spectrum_preconditionedOpC_of_approx_eigenseq hΩ hκ r u_seq hc₀
    (fun n ↦ hlow (n + 3) (by omega)) ?_
  have heq_op : ∀ n : ℕ,
      dirichletNorm Ω ((r • (1 : H01 Ω →L[ℝ] H01 Ω) - preconditionedOp Ω hΩ hκ) (u_seq n)) =
      dirichletNorm Ω
        ((r • (1 : H01 Ω →L[ℝ] H01 Ω) - preconditionedOp Ω hΩ hκ_const) (u_seq n)) := by
    intro n
    have hw_eq : ∀ v : H01 Ω, weightedOp Ω hκ (u_seq n) v = weightedOp Ω hκ_const (u_seq n) v := by
      intro v
      have h0 := hpert hκ le_rfl (fun i x hx ↦ by rw [hk i x (hBoxS hx), sub_self, abs_zero])
        (n + 3) v
      simp only [zero_mul] at h0; exact sub_eq_zero.mp (abs_nonpos_iff.mp h0)
    set z1 := (r • (1 : H01 Ω →L[ℝ] H01 Ω) - preconditionedOp Ω hΩ hκ) (u_seq n)
    set z2 := (r • (1 : H01 Ω →L[ℝ] H01 Ω) - preconditionedOp Ω hΩ hκ_const) (u_seq n)
    have hz_pair : ∀ v : H01 Ω, dirichletInner Ω z1 v = dirichletInner Ω z2 v := fun v ↦ by
      change dirichletInner Ω (r • u_seq n - preconditionedOp Ω hΩ hκ (u_seq n)) v =
        dirichletInner Ω (r • u_seq n - preconditionedOp Ω hΩ hκ_const (u_seq n)) v
      rw [dirichletInner_sub_left, dirichletInner_sub_left,
        dirichletInner_preconditionedOp_eq, dirichletInner_preconditionedOp_eq, hw_eq v]
    have hsq : dirichletNorm Ω z1 ^ 2 = dirichletNorm Ω z2 ^ 2 := by
      rw [dirichletNorm_sq, dirichletNorm_sq, hz_pair z1, dirichletInner_comm Ω z2 z1, hz_pair z2]
    exact (sq_eq_sq₀ (dirichletNorm_nonneg Ω z1) (dirichletNorm_nonneg Ω z2)).mp hsq
  let a_j := h * Real.sqrt (r - k j); let a_m := h * Real.sqrt (k m - r)
  let C_box : ℝ := Real.sqrt (a_j * a_m * h) *
    (3 * (r - k j) * Real.pi / (a_j * Real.sqrt h) +
     3 * |r - k m| * Real.pi / (a_m * Real.sqrt h) +
     |r - k l| * Real.pi / (Real.sqrt h * h))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    ((tendsto_const_nhds (x := C_box)).div_atTop
      (tendsto_natCast_atTop_atTop.comp (Filter.tendsto_add_atTop_nat 3)))
    (fun n ↦ dirichletNorm_nonneg Ω _) (fun n ↦ ?_)
  rw [heq_op n]; exact hres (n + 3) (by omega)

private theorem exists_continuousAt_approx_step
    {Ω : Opens Euclid3} (hΩ : Bornology.IsBounded (Ω : Set Euclid3))
    {κ : Fin 3 → Euclid3 → ℝ} (hκ : IsEssBoundedDiagCoeff Ω κ)
    {x₀ : Euclid3} (hx₀ : x₀ ∈ (Ω : Set Euclid3))
    (hcont : ∀ i : Fin 3, ContinuousAt (κ i) x₀)
    {j m : Fin 3} (hjm : j ≠ m)
    {r : ℝ} (hkj : κ j x₀ < r) (hkm : r < κ m x₀) (p : ℕ) :
    let c₀ := Real.sqrt (Real.pi ^ 2 / 128 *
      (Real.sqrt (κ m x₀ - r) / Real.sqrt (r - κ j x₀) +
       Real.sqrt (r - κ j x₀) / Real.sqrt (κ m x₀ - r)))
    ∃ u_p : H01 Ω,
      c₀ ≤ dirichletNorm Ω u_p ∧
      dirichletNorm Ω ((r • (1 : H01 Ω →L[ℝ] H01 Ω) - preconditionedOp Ω hΩ hκ) u_p) ≤
        2 / ((p + 1 : ℝ)) := by
  intro c₀
  let k : Fin 3 → ℝ := fun i ↦ κ i x₀
  let l := thirdCoord j m
  have hlj : l ≠ j := thirdCoord_ne_left hjm; have hlm : l ≠ m := thirdCoord_ne_right hjm
  let C_up := Real.sqrt ((Real.pi ^ 2 / 2) *
    (Real.sqrt (k m - r) / Real.sqrt (r - k j) + Real.sqrt (r - k j) / Real.sqrt (k m - r)) +
    Real.pi ^ 2 * Real.sqrt (r - k j) * Real.sqrt (k m - r) / 32)
  let ε_p : ℝ := 1 / ((p + 1 : ℝ) * (C_up + 1))
  have hε_pos : 0 < ε_p := by dsimp only [ε_p]; positivity
  have hnhds : ∀ i : Fin 3, {x : Euclid3 | |κ i x - k i| ≤ ε_p} ∈ nhds x₀ := fun i ↦
    (hcont i).eventually (Metric.closedBall_mem_nhds (k i) hε_pos)
  have hopen_int : ∀ᶠ x in nhds x₀,
      x ∈ (Ω : Set Euclid3) ∧
        (|κ 0 x - k 0| ≤ ε_p ∧ |κ 1 x - k 1| ≤ ε_p ∧ |κ 2 x - k 2| ≤ ε_p) :=
    Filter.inter_mem (IsOpen.mem_nhds (Opens.isOpen Ω) hx₀)
      (Filter.inter_mem (hnhds 0) (Filter.inter_mem (hnhds 1) (hnhds 2)))
  rw [Metric.eventually_nhds_iff] at hopen_int
  obtain ⟨δ, hδ, hball⟩ := hopen_int
  let U : Opens Euclid3 := ⟨Metric.ball x₀ δ, Metric.isOpen_ball⟩
  obtain ⟨h_p, hh_p, hBoxU'⟩ := exists_box_subset_of_mem_open (U := U) (Metric.mem_ball_self hδ)
    hjm hlj hlm (Real.sqrt_pos.mpr (sub_pos.mpr hkj)) (Real.sqrt_pos.mpr (sub_pos.mpr hkm))
    zero_lt_one
  have hBoxU : coordBox3D x₀ j m l (h_p * Real.sqrt (r - k j))
      (h_p * Real.sqrt (k m - r)) h_p ⊆ Metric.ball x₀ δ := by
    change coordBox3D x₀ j m l (h_p * Real.sqrt (r - k j))
      (h_p * Real.sqrt (k m - r)) (h_p * 1) ⊆ Metric.ball x₀ δ at hBoxU'
    simpa only [mul_one] using hBoxU'
  obtain ⟨w_seq, hlow, hup, hres, hpert⟩ :=
    exists_boxWave_approx hΩ x₀ hjm hlj hlm hkj hkm hh_p fun x hx ↦ (hball (hBoxU hx)).1
  let a_j := h_p * Real.sqrt (r - k j); let a_m := h_p * Real.sqrt (k m - r)
  let C_box : ℝ := Real.sqrt (a_j * a_m * h_p) *
    (3 * (r - k j) * Real.pi / (a_j * Real.sqrt h_p) +
     3 * |r - k m| * Real.pi / (a_m * Real.sqrt h_p) +
     |r - k l| * Real.pi / (Real.sqrt h_p * h_p))
  obtain ⟨N, hN⟩ := exists_nat_gt (C_box * (p + 1 : ℝ))
  let n_p := max N 3
  have hn_p : 3 ≤ n_p := le_max_right N 3
  refine ⟨w_seq n_p, hlow n_p hn_p, ?_⟩
  let hκ_const : IsEssBoundedDiagCoeff Ω (fun i _ ↦ k i) := isEssBoundedDiagCoeff_const Ω k
  have h1 := hres n_p (by omega)
  have hC_box_nn : 0 ≤ C_box := by dsimp only [C_box, boxWaveResConst]; positivity
  have hterm1 : C_box / (n_p : ℝ) ≤ 1 / (p + 1 : ℝ) := by
    have hgt : C_box * (p + 1 : ℝ) < (n_p : ℝ) :=
      lt_of_lt_of_le hN (Nat.cast_le.mpr (le_max_left N 3))
    rw [div_le_div_iff₀ (Nat.cast_pos.mpr (by omega)) (by positivity)]; linarith
  have hterm2 : ε_p * C_up ≤ 1 / (p + 1 : ℝ) := by
    dsimp only [ε_p]; have hCup_nn : 0 ≤ C_up := Real.sqrt_nonneg _
    calc
      1 / ((p + 1 : ℝ) * (C_up + 1)) * C_up = C_up / ((p + 1 : ℝ) * (C_up + 1)) := by ring
      _ ≤ (C_up + 1) / ((p + 1 : ℝ) * (C_up + 1)) := by gcongr; linarith
      _ = 1 / (p + 1 : ℝ) := by
          field_simp [(by positivity : (p + 1 : ℝ) ≠ 0), (by linarith : C_up + 1 ≠ 0)]
  refine dirichletNorm_sub_smul_preconditionedOp_le hΩ hκ r (w_seq n_p) (by positivity) fun v ↦ ?_
  have hclose : ∀ i : Fin 3, ∀ x ∈ coordBox3D x₀ j m l a_j a_m h_p, |κ i x - k i| ≤ ε_p := by
    intro i x hx; have h3 := (hball (hBoxU hx)).2
    fin_cases i
    · exact h3.1
    · exact h3.2.1
    · exact h3.2.2
  have hdiff := hpert hκ hε_pos.le hclose n_p v
  have hup_n := hup n_p (by omega)
  let w := (r • (1 : H01 Ω →L[ℝ] H01 Ω) - preconditionedOp Ω hΩ hκ_const) (w_seq n_p)
  have hw_pair : dirichletInner Ω w v =
      r * dirichletInner Ω (w_seq n_p) v - weightedOp Ω hκ_const (w_seq n_p) v := by
    change dirichletInner Ω (r • w_seq n_p - preconditionedOp Ω hΩ hκ_const (w_seq n_p)) v = _
    rw [dirichletInner_sub_left, dirichletInner_smul_left, dirichletInner_preconditionedOp_eq]
  have hw_cs : |dirichletInner Ω w v| ≤ dirichletNorm Ω w * dirichletNorm Ω v := by
    rw [dirichletInner_eq_inner_gradient, dirichletNorm_eq_norm_gradient,
      dirichletNorm_eq_norm_gradient]
    exact abs_real_inner_le_norm _ _
  calc
    |r * dirichletInner Ω (w_seq n_p) v - weightedOp Ω hκ (w_seq n_p) v|
      = |dirichletInner Ω w v -
          (weightedOp Ω hκ (w_seq n_p) v - weightedOp Ω hκ_const (w_seq n_p) v)| := by
          rw [hw_pair]; ring_nf
    _ ≤ |dirichletInner Ω w v| +
          |weightedOp Ω hκ (w_seq n_p) v - weightedOp Ω hκ_const (w_seq n_p) v| := abs_sub _ _
    _ ≤ dirichletNorm Ω w * dirichletNorm Ω v +
          ε_p * dirichletNorm Ω (w_seq n_p) * dirichletNorm Ω v := add_le_add hw_cs hdiff
    _ ≤ (C_box / (n_p : ℝ) + ε_p * C_up) * dirichletNorm Ω v := by
          have hmul : ε_p * dirichletNorm Ω (w_seq n_p) ≤ ε_p * C_up :=
            mul_le_mul_of_nonneg_left hup_n hε_pos.le
          nlinarith [dirichletNorm_nonneg Ω v]
    _ ≤ (2 / (p + 1 : ℝ)) * dirichletNorm Ω v := by
          have hsum : C_box / (n_p : ℝ) + ε_p * C_up ≤ 2 / (p + 1 : ℝ) := by
            linarith [add_le_add hterm1 hterm2,
              show (1 : ℝ) / ((p : ℝ) + 1) + 1 / ((p : ℝ) + 1) = 2 / ((p : ℝ) + 1) by ring]
          exact mul_le_mul_of_nonneg_right hsum (dirichletNorm_nonneg Ω v)

/-- **Spectral gap inclusion at a point of continuity** (Lemma 2.4, `\label{lem24}`): if
`K(x) = diag(κ 0 x, κ 1 x, κ 2 x)` is continuous at a single interior point `x₀ ∈ Ω` and
`sup_Ω κ_j < inf_Ω κ_m` (`j ≠ m`), then the entire closed interval `[sup_Ω κ_j, inf_Ω κ_m]`
lies in `sp(ℒ⁻¹ 𝒜)`. -/
theorem Icc_sup_inf_subset_spectrum_of_continuousAt
    (Ω : Opens Euclid3) (hΩ : Bornology.IsBounded (Ω : Set Euclid3))
    {κ : Fin 3 → Euclid3 → ℝ} (hκ : IsEssBoundedDiagCoeff Ω κ)
    {x₀ : Euclid3} (hx₀ : x₀ ∈ (Ω : Set Euclid3))
    (hcont : ∀ i : Fin 3, ContinuousAt (κ i) x₀)
    {j m : Fin 3} (hjm : j ≠ m)
    (hj_bdd : BddAbove (κ j '' (Ω : Set Euclid3)))
    (hm_bdd : BddBelow (κ m '' (Ω : Set Euclid3)))
    (hgap : sSup (κ j '' (Ω : Set Euclid3)) < sInf (κ m '' (Ω : Set Euclid3))) :
    ∀ r ∈ Set.Icc (sSup (κ j '' (Ω : Set Euclid3))) (sInf (κ m '' (Ω : Set Euclid3))),
      algebraMap ℝ ℂ r ∈ spectrum ℂ (preconditionedOpC Ω hΩ hκ) := by
  refine Icc_subset_realSpectrum_of_Ioo (preconditionedOpC Ω hΩ hκ) hgap fun r hr ↦ ?_
  have hkj : κ j x₀ < r := lt_of_le_of_lt (le_csSup hj_bdd ⟨x₀, hx₀, rfl⟩) hr.1
  have hkm : r < κ m x₀ := lt_of_lt_of_le hr.2 (csInf_le hm_bdd ⟨x₀, hx₀, rfl⟩)
  let c₀ := Real.sqrt (Real.pi ^ 2 / 128 *
    (Real.sqrt (κ m x₀ - r) / Real.sqrt (r - κ j x₀) +
     Real.sqrt (r - κ j x₀) / Real.sqrt (κ m x₀ - r)))
  have hc₀ : 0 < c₀ := Real.sqrt_pos.mpr (by
    have := Real.sqrt_pos.mpr (sub_pos.mpr hkj)
    have := Real.sqrt_pos.mpr (sub_pos.mpr hkm); positivity)
  choose u_seq hlow_seq hres_seq using
    exists_continuousAt_approx_step hΩ hκ hx₀ hcont hjm hkj hkm
  refine mem_spectrum_preconditionedOpC_of_approx_eigenseq hΩ hκ r u_seq hc₀ hlow_seq ?_
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    ((tendsto_const_nhds (x := (2 : ℝ))).div_atTop
      (tendsto_natCast_atTop_atTop.comp (Filter.tendsto_add_atTop_nat 1)))
    (fun p ↦ dirichletNorm_nonneg Ω _) (fun p ↦ ?_)
  have hres := hres_seq p; dsimp only [Function.comp_apply]; push_cast at hres ⊢; exact hres

end Papers.arxiv_2306_10604

end
