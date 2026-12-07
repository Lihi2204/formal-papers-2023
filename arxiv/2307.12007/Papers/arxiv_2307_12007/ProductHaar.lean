module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Subham De, "Meromorphic Continuation Of
   Global Zeta Function For Number Fields", arXiv:2307.12007 (v3),
   https://arxiv.org/abs/2307.12007v3, DOI: https://doi.org/10.51483/IJPAMR.4.1.2024.109-125.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real
public import Mathlib.MeasureTheory.Measure.Haar.Basic
public import Mathlib.MeasureTheory.Measure.Haar.Unique
public import Mathlib.Topology.ContinuousMap.CompactlySupported
public import Papers.arxiv_2307_12007.RestrictedProducts
public import TauCeti.RepresentationTheory.Compact.Haar

import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.UrysohnsLemma

/-!
# Regularization of Haar Measures and Binary Product Haar Measures

This module provides regularity-preserving constructions for single-group and binary product
Haar measures on locally compact Hausdorff topological groups without countability or
second-countability hypotheses, via the Riesz–Markov–Kakutani representation theorem
(`RealRMK.rieszMeasure`). Finite-stage and coset-glued restricted Haar measures are built on top
of this in `Papers.arxiv_2307_12007.RestrictedRegularHaar`.

## Main declarations

* `Papers.arxiv_2307_12007.regularizeHaar`: the canonical regular left Haar measure on a locally
  compact Hausdorff group agreeing with a given left Haar measure `μ` on all open sets and on all
  continuous integrable functions.
* `Papers.arxiv_2307_12007.prodRegularHaar`: the regular product Haar measure on `A × B` via
  Riesz–Markov–Kakutani, with pure-tensor Fubini factorization for continuous integrable functions.
-/

public section

noncomputable section

open Complex Filter Function MeasureTheory MeasureTheory.Measure Set Topology
open scoped BigOperators CompactlySupported ENNReal NNReal Pointwise Topology

namespace Papers.arxiv_2307_12007

/-! ### Section 1: Regularization of Haar Measures and Continuous-Integrable Bridge -/

section RegularizeHaar

private def ccRe {X : Type*} [TopologicalSpace X] [T2Space X] (f : C_c(X, ℂ)) : C_c(X, ℝ) where
  toFun x := (f x).re
  continuous_toFun := Complex.continuous_re.comp f.continuous
  hasCompactSupport' := by
    refine HasCompactSupport.of_support_subset_isCompact f.hasCompactSupport fun x hx ↦ ?_
    refine subset_tsupport _ ?_
    intro h0
    exact hx (by simp [h0])

private def ccIm {X : Type*} [TopologicalSpace X] [T2Space X] (f : C_c(X, ℂ)) : C_c(X, ℝ) where
  toFun x := (f x).im
  continuous_toFun := Complex.continuous_im.comp f.continuous
  hasCompactSupport' := by
    refine HasCompactSupport.of_support_subset_isCompact f.hasCompactSupport fun x hx ↦ ?_
    refine subset_tsupport _ ?_
    intro h0
    exact hx (by simp [h0])

private lemma integral_ccComplex_eq {X : Type*} [TopologicalSpace X] [T2Space X]
    [MeasurableSpace X] [BorelSpace X]
    {μ₁ μ₂ : Measure X} [IsFiniteMeasureOnCompacts μ₁] [IsFiniteMeasureOnCompacts μ₂]
    (h_real : ∀ φ : C_c(X, ℝ), ∫ x, φ x ∂μ₁ = ∫ x, φ x ∂μ₂) (f : C_c(X, ℂ)) :
    ∫ x, f x ∂μ₁ = ∫ x, f x ∂μ₂ := by
  have hint (μ : Measure X) [IsFiniteMeasureOnCompacts μ] (g : C_c(X, ℝ)) :
      Integrable (g : X → ℝ) μ :=
    g.continuous.integrable_of_hasCompactSupport g.hasCompactSupport
  have hsplit (μ : Measure X) [IsFiniteMeasureOnCompacts μ] :
      ∫ x, f x ∂μ =
        ((∫ x, ccRe f x ∂μ : ℝ) : ℂ) + Complex.I * ((∫ x, ccIm f x ∂μ : ℝ) : ℂ) := by
    have hfun : ∀ x, f x = (ccRe f x : ℂ) + Complex.I * (ccIm f x : ℂ) := fun x ↦ by
      apply Complex.ext <;> simp [ccRe, ccIm]
    have h1 : Integrable (fun x ↦ (ccRe f x : ℂ)) μ := (hint μ (ccRe f)).ofReal
    have h2 : Integrable (fun x ↦ Complex.I * (ccIm f x : ℂ)) μ :=
      (hint μ (ccIm f)).ofReal.const_mul Complex.I
    have hr1 : ∫ a, (ccRe f a : ℂ) ∂μ = ((∫ x, ccRe f x ∂μ : ℝ) : ℂ) := integral_ofReal
    have hr2 : ∫ a, (ccIm f a : ℂ) ∂μ = ((∫ x, ccIm f x ∂μ : ℝ) : ℂ) := integral_ofReal
    simp_rw [hfun]
    rw [integral_add h1 h2, integral_const_mul, hr1, hr2]
  rw [hsplit μ₁, hsplit μ₂, h_real (ccRe f), h_real (ccIm f)]

private structure ContinuousCutoffData {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    (f : X → ℂ) (ν₂ : Measure X) where
  U : ℕ → Set X
  hU_eq : ∀ n, U n = {x : X | (1 : ℝ) / (n + 1 : ℕ) < ‖f x‖}
  hU_open : ∀ n, IsOpen (U n)
  K : ℕ → ℕ → Set X
  hK_sub : ∀ n k, K n k ⊆ U n
  hK_comp : ∀ n k, IsCompact (K n k)
  hK_diff : ∀ n k, ν₂ (U n \ K n k) < (1 / 2 : ℝ≥0∞) ^ (n + k + 1)
  χ : ℕ → C_c(X, ℝ)
  hχ_one : ∀ m, Set.EqOn (χ m) 1 (⋃ i ≤ m, ⋃ j ≤ m, K i j)
  hχ_Icc : ∀ m x, χ m x ∈ Set.Icc (0 : ℝ) 1

private lemma exists_continuousCutoffData {X : Type*} [TopologicalSpace X] [LocallyCompactSpace X]
    [T2Space X] [MeasurableSpace X] [BorelSpace X] {f : X → ℂ} (hf : Continuous f)
    {ν₂ : Measure X} [ν₂.Regular]
    (hfin : ∀ n : ℕ, ν₂ {x : X | (1 : ℝ) / (n + 1 : ℕ) < ‖f x‖} < ⊤) :
    Nonempty (ContinuousCutoffData f ν₂) := by
  let U : ℕ → Set X := fun n ↦ {x : X | (1 : ℝ) / (n + 1 : ℕ) < ‖f x‖}
  have hU_open : ∀ n, IsOpen (U n) := fun n ↦ isOpen_lt continuous_const hf.norm
  have hK_ex : ∀ n k : ℕ, ∃ K, K ⊆ U n ∧ IsCompact K ∧
      ν₂ (U n \ K) < (1 / 2 : ℝ≥0∞) ^ (n + k + 1) := by
    intro n k
    rcases eq_or_ne (ν₂ (U n)) 0 with h0 | hne
    · refine ⟨∅, empty_subset _, isCompact_empty, ?_⟩
      rw [Set.sdiff_empty, h0]
      exact ENNReal.pow_pos (by norm_num) _
    · have hpos : (0 : ℝ≥0∞) < (1 / 2 : ℝ≥0∞) ^ (n + k + 1) := ENNReal.pow_pos (by norm_num) _
      have h_sub_lt : ν₂ (U n) - (1 / 2 : ℝ≥0∞) ^ (n + k + 1) < ν₂ (U n) :=
        ENNReal.sub_lt_self (hfin n).ne hne hpos.ne'
      obtain ⟨K, hKU, hKc, hKgt⟩ := (hU_open n).exists_lt_isCompact h_sub_lt
      refine ⟨K, hKU, hKc, ?_⟩
      have hKm : MeasurableSet K := hKc.isClosed.measurableSet
      rw [measure_sdiff hKU hKm.nullMeasurableSet ((measure_mono hKU).trans_lt (hfin n)).ne]
      have h_lt1 : ν₂ (U n) < ν₂ K + (1 / 2 : ℝ≥0∞) ^ (n + k + 1) :=
        ENNReal.lt_add_of_sub_lt_right (Or.inl (hfin n).ne) hKgt
      exact ENNReal.sub_lt_of_lt_add (measure_mono hKU) (by rwa [add_comm])
  choose K hK_sub hK_comp hK_diff using hK_ex
  let L : ℕ → Set X := fun m ↦ ⋃ i ≤ m, ⋃ j ≤ m, K i j
  have hL_comp : ∀ m, IsCompact (L m) := by
    intro m
    dsimp only [L]
    have h_eq : (⋃ i ≤ m, ⋃ j ≤ m, K i j) =
        ⋃ p ∈ (Finset.range (m + 1) ×ˢ Finset.range (m + 1)), K p.1 p.2 := by
      ext x
      simp only [mem_iUnion, exists_prop, Finset.mem_product, Finset.mem_range, Nat.lt_succ_iff,
        Prod.exists]
      exact ⟨fun ⟨i, hi, j, hj, hx⟩ ↦ ⟨i, j, ⟨hi, hj⟩, hx⟩,
        fun ⟨i, j, ⟨hi, hj⟩, hx⟩ ↦ ⟨i, hi, j, hj, hx⟩⟩
    rw [h_eq]
    exact Finset.isCompact_biUnion _ fun p _ ↦ hK_comp p.1 p.2
  have hχ_ex : ∀ m, ∃ χ : C_c(X, ℝ), Set.EqOn χ 1 (L m) ∧ ∀ x, χ x ∈ Set.Icc (0 : ℝ) 1 := by
    intro m
    obtain ⟨g, hg1, hg_supp, -, hg_Icc⟩ :=
      exists_continuousMap_one_of_isCompact_subset_isOpen (hL_comp m) isOpen_univ (subset_univ _)
    exact ⟨⟨g, hg_supp⟩, hg1, hg_Icc⟩
  choose χ hχ_one hχ_Icc using hχ_ex
  exact ⟨⟨U, fun _ ↦ rfl, hU_open, K, hK_sub, hK_comp, hK_diff, χ, hχ_one, hχ_Icc⟩⟩

private lemma continuousCutoff_ae_null {X : Type*} [TopologicalSpace X] [T2Space X]
    [MeasurableSpace X] {f : X → ℂ} {ν₂ : Measure X} (D : ContinuousCutoffData f ν₂)
    {ν : Measure X} (hν : ∀ U, IsOpen U → ν U ≤ ν₂ U) :
    ν (⋃ n : ℕ, ⋂ k : ℕ, D.U n \ D.K n k) = 0 := by
  refine measure_iUnion_null fun n ↦ ?_
  refine le_antisymm ?_ bot_le
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
  obtain ⟨k, hk⟩ :=
    exists_pow_lt_of_lt_one (show (0 : ℝ) < ε from hε) (by norm_num : (1 / 2 : ℝ) < 1)
  have hk_le : (1 / 2 : ℝ≥0∞) ^ (n + k + 1) ≤ (ε : ℝ≥0∞) := by
    have h1 : (1 / 2 : ℝ) ^ (n + k + 1) ≤ (1 / 2 : ℝ) ^ k :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
    have h2 : ENNReal.ofReal ((1 / 2 : ℝ) ^ (n + k + 1)) ≤ ENNReal.ofReal ε :=
      ENNReal.ofReal_le_ofReal (h1.trans hk.le)
    have h2_eq : ENNReal.ofReal ((1 / 2 : ℝ) ^ (n + k + 1)) = (1 / 2 : ℝ≥0∞) ^ (n + k + 1) := by
      rw [ENNReal.ofReal_pow (by norm_num), one_div, ENNReal.ofReal_inv_of_pos (by norm_num),
        ENNReal.ofReal_ofNat, one_div]
    rw [h2_eq, ENNReal.ofReal_coe_nnreal] at h2
    exact h2
  have h_open : IsOpen (D.U n \ D.K n k) := (D.hU_open n).sdiff (D.hK_comp n k).isClosed
  calc ν (⋂ j : ℕ, D.U n \ D.K n j)
      ≤ ν (D.U n \ D.K n k) := measure_mono (iInter_subset _ k)
    _ ≤ ν₂ (D.U n \ D.K n k) := hν _ h_open
    _ ≤ (1 / 2 : ℝ≥0∞) ^ (n + k + 1) := (D.hK_diff n k).le
    _ ≤ 0 + (ε : ℝ≥0∞) := by simpa using hk_le

private lemma continuousCutoff_tendsto {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    {f : X → ℂ} {ν₂ : Measure X} (D : ContinuousCutoffData f ν₂)
    {x : X} (hx : x ∉ ⋃ n : ℕ, ⋂ k : ℕ, D.U n \ D.K n k) :
    Tendsto (fun m : ℕ ↦ (D.χ m x : ℂ) * f x) atTop (𝓝 (f x)) := by
  by_cases hfx : f x = 0
  · simp [hfx]
  · have hpos : 0 < ‖f x‖ := norm_pos_iff.mpr hfx
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt hpos
    have hxU : x ∈ D.U n := by rw [D.hU_eq n]; simpa [Nat.cast_add, Nat.cast_one] using hn
    have hnot_inter : x ∉ ⋂ k : ℕ, D.U n \ D.K n k := fun hmem ↦
      hx (mem_iUnion.mpr ⟨n, hmem⟩)
    simp only [mem_iInter, Set.mem_sdiff, not_forall, not_and, not_not] at hnot_inter
    obtain ⟨k, hk⟩ := hnot_inter
    have hxK : x ∈ D.K n k := hk hxU
    refine tendsto_atTop_of_eventually_const (i₀ := max n k) fun m hm ↦ ?_
    have hxL : x ∈ ⋃ i ≤ m, ⋃ j ≤ m, D.K i j :=
      mem_iUnion₂.mpr ⟨n, le_trans (le_max_left n k) hm,
        mem_iUnion₂.mpr ⟨k, le_trans (le_max_right n k) hm, hxK⟩⟩
    have h1 : D.χ m x = 1 := D.hχ_one m hxL
    simp [h1]

private lemma lintegral_enorm_eq_of_regular_agree_on_open {X : Type*} [TopologicalSpace X]
    [LocallyCompactSpace X] [T2Space X] [MeasurableSpace X] [BorelSpace X]
    {ν₁ ν₂ : Measure X} [IsFiniteMeasureOnCompacts ν₁] [ν₂.Regular]
    (h_open : ∀ U : Set X, IsOpen U → ν₁ U = ν₂ U)
    (h_cc : ∀ φ : C_c(X, ℝ), ∫ x, φ x ∂ν₁ = ∫ x, φ x ∂ν₂)
    {f : X → ℂ} (hf : Continuous f) :
    ∫⁻ x, ‖f x‖ₑ ∂ν₁ = ∫⁻ x, ‖f x‖ₑ ∂ν₂ := by
  have hle_of_fin : ∀ (μa μb : Measure X) [IsFiniteMeasureOnCompacts μa]
      [IsFiniteMeasureOnCompacts μb],
      (∀ U : Set X, IsOpen U → μa U = μb U) →
      (∀ φ : C_c(X, ℝ), ∫ x, φ x ∂μa = ∫ x, φ x ∂μb) →
      (μb = ν₂ ∨ μa = ν₂) →
      ∫⁻ x, ‖f x‖ₑ ∂μb < ⊤ →
      ∫⁻ x, ‖f x‖ₑ ∂μa ≤ ∫⁻ x, ‖f x‖ₑ ∂μb := by
    intro μa μb _ _ hab_open hab_cc h_is_nu2 hb_lt
    have hU_fin : ∀ n : ℕ, ν₂ {x : X | (1 : ℝ) / (n + 1 : ℕ) < ‖f x‖} < ⊤ := by
      intro n
      let Un := {x : X | (1 : ℝ) / (n + 1 : ℕ) < ‖f x‖}
      have hUn_open : IsOpen Un := isOpen_lt continuous_const hf.norm
      have hc_pos : (0 : ℝ≥0∞) < ENNReal.ofReal ((1 : ℝ) / (n + 1 : ℕ)) :=
        ENNReal.ofReal_pos.mpr (by positivity)
      have h_bound (μ : Measure X) :
          ENNReal.ofReal ((1 : ℝ) / (n + 1 : ℕ)) * μ Un ≤ ∫⁻ x, ‖f x‖ₑ ∂μ := by
        calc ENNReal.ofReal ((1 : ℝ) / (n + 1 : ℕ)) * μ Un
            = ∫⁻ _ in Un, ENNReal.ofReal ((1 : ℝ) / (n + 1 : ℕ)) ∂μ := by
                rw [setLIntegral_const]
          _ ≤ ∫⁻ x in Un, ‖f x‖ₑ ∂μ := by
                refine setLIntegral_mono' hUn_open.measurableSet fun x hx ↦ ?_
                rw [← ofReal_norm]
                exact ENNReal.ofReal_le_ofReal (le_of_lt hx)
          _ ≤ ∫⁻ x, ‖f x‖ₑ ∂μ := setLIntegral_le_lintegral _ _
      have hb_Un : μb Un < ⊤ := by
        have hlt := (h_bound μb).trans_lt hb_lt
        rcases eq_or_ne (μb Un) ⊤ with htop | hne
        · rw [htop, ENNReal.mul_top hc_pos.ne'] at hlt
          exact (lt_irrefl ⊤ hlt).elim
        · exact lt_top_iff_ne_top.mpr hne
      rcases h_is_nu2 with rfl | rfl
      · exact hb_Un
      · change μa Un < ⊤
        rwa [hab_open Un hUn_open]
    obtain ⟨D⟩ := exists_continuousCutoffData hf hU_fin
    have hae_a : ∀ᵐ x ∂μa, Tendsto (fun m ↦ ‖(D.χ m x : ℂ) * f x‖ₑ) atTop (𝓝 ‖f x‖ₑ) := by
      have hZ : μa (⋃ n : ℕ, ⋂ k : ℕ, D.U n \ D.K n k) = 0 := by
        rcases h_is_nu2 with rfl | rfl
        · exact continuousCutoff_ae_null D fun U hU ↦ (hab_open U hU).le
        · exact continuousCutoff_ae_null D fun _ _ ↦ le_rfl
      have hae_nmem : ∀ᵐ x ∂μa, x ∉ ⋃ n : ℕ, ⋂ k : ℕ, D.U n \ D.K n k :=
        ae_iff.mpr (by simpa only [not_not, Set.ofPred_mem_eq] using hZ)
      filter_upwards [hae_nmem] with x hx
      exact (continuous_eNorm.continuousAt.tendsto).comp (continuousCutoff_tendsto D hx)
    have hnorm_eq (m : ℕ) :
        ∫⁻ x, ‖(D.χ m x : ℂ) * f x‖ₑ ∂μa = ∫⁻ x, ‖(D.χ m x : ℂ) * f x‖ₑ ∂μb := by
      let gm : C_c(X, ℝ) :=
        { toFun := fun x ↦ D.χ m x * ‖f x‖
          continuous_toFun := (D.χ m).continuous.mul hf.norm
          hasCompactSupport' := (D.χ m).hasCompactSupport.mul_right }
      have h_id (μ : Measure X) [IsFiniteMeasureOnCompacts μ] :
          ∫⁻ x, ‖(D.χ m x : ℂ) * f x‖ₑ ∂μ = ENNReal.ofReal (∫ x, gm x ∂μ) := by
        have h0 : ∀ x, ‖(D.χ m x : ℂ) * f x‖ₑ = ENNReal.ofReal (gm x) := fun x ↦ by
          rw [← ofReal_norm, norm_mul, Complex.norm_real, Real.norm_of_nonneg (D.hχ_Icc m x).1]
          rfl
        simp_rw [h0]
        exact (ofReal_integral_eq_lintegral_ofReal
          (gm.continuous.integrable_of_hasCompactSupport gm.hasCompactSupport)
          (.of_forall fun x ↦ mul_nonneg (D.hχ_Icc m x).1 (norm_nonneg _))).symm
      rw [h_id μa, h_id μb, hab_cc gm]
    have hle_m (m : ℕ) : ∫⁻ x, ‖(D.χ m x : ℂ) * f x‖ₑ ∂μa ≤ ∫⁻ x, ‖f x‖ₑ ∂μb := by
      rw [hnorm_eq m]
      refine lintegral_mono fun x ↦ ?_
      simp_rw [← ofReal_norm, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (D.hχ_Icc m x).1]
      exact ENNReal.ofReal_le_ofReal (mul_le_of_le_one_left (norm_nonneg _) (D.hχ_Icc m x).2)
    calc ∫⁻ x, ‖f x‖ₑ ∂μa
        ≤ liminf (fun m ↦ ∫⁻ x, ‖(D.χ m x : ℂ) * f x‖ₑ ∂μa) atTop := by
          refine lintegral_liminf_le' (fun m ↦ ((Complex.continuous_ofReal.comp
            (D.χ m).continuous).mul hf).eNorm.aemeasurable) |>.trans_eq' ?_
          refine lintegral_congr_ae (hae_a.mono fun x hx ↦ ?_)
          change liminf (fun m ↦ ‖(D.χ m x : ℂ) * f x‖ₑ) atTop = ‖f x‖ₑ
          exact hx.liminf_eq
      _ ≤ ∫⁻ x, ‖f x‖ₑ ∂μb :=
          liminf_le_of_le (by isBoundedDefault) fun b hb ↦ by
            obtain ⟨m, hm⟩ := hb.exists
            exact hm.trans (hle_m m)
  rcases eq_or_lt_of_le (le_top : ∫⁻ x, ‖f x‖ₑ ∂ν₂ ≤ ⊤) with h2_top | h2_lt
  · rcases eq_or_lt_of_le (le_top : ∫⁻ x, ‖f x‖ₑ ∂ν₁ ≤ ⊤) with h1_top | h1_lt
    · rw [h1_top, h2_top]
    · have h2le1 := hle_of_fin ν₂ ν₁ (fun U hU ↦ (h_open U hU).symm) (fun φ ↦ (h_cc φ).symm)
        (Or.inr rfl) h1_lt
      exact False.elim (h2_top.not_lt (h2le1.trans_lt h1_lt))
  · have h1le2 := hle_of_fin ν₁ ν₂ h_open h_cc (Or.inl rfl) h2_lt
    have h1_lt : ∫⁻ x, ‖f x‖ₑ ∂ν₁ < ⊤ := h1le2.trans_lt h2_lt
    exact le_antisymm h1le2
      (hle_of_fin ν₂ ν₁ (fun U hU ↦ (h_open U hU).symm) (fun φ ↦ (h_cc φ).symm)
        (Or.inr rfl) h1_lt)

private lemma integrable_iff_and_integral_eq_of_regular_agree_on_open
    {X : Type*} [TopologicalSpace X] [LocallyCompactSpace X] [T2Space X]
    [MeasurableSpace X] [BorelSpace X]
    {ν₁ ν₂ : Measure X} [IsFiniteMeasureOnCompacts ν₁] [ν₂.Regular]
    (h_open : ∀ U : Set X, IsOpen U → ν₁ U = ν₂ U)
    (h_cc : ∀ φ : C_c(X, ℝ), ∫ x, φ x ∂ν₁ = ∫ x, φ x ∂ν₂)
    {f : X → ℂ} (hf : Continuous f) :
    (Integrable f ν₁ ↔ Integrable f ν₂) ∧ ∫ x, f x ∂ν₁ = ∫ x, f x ∂ν₂ := by
  have henorm : ∫⁻ x, ‖f x‖ₑ ∂ν₁ = ∫⁻ x, ‖f x‖ₑ ∂ν₂ :=
    lintegral_enorm_eq_of_regular_agree_on_open h_open h_cc hf
  have hint_iff : Integrable f ν₁ ↔ Integrable f ν₂ := by
    simp only [Integrable, HasFiniteIntegral, hf.aestronglyMeasurable, true_and, henorm]
  refine ⟨hint_iff, ?_⟩
  by_cases h1 : Integrable f ν₁
  · have h2 : Integrable f ν₂ := hint_iff.mp h1
    have hU_fin : ∀ n : ℕ, ν₂ {x : X | (1 : ℝ) / (n + 1 : ℕ) < ‖f x‖} < ⊤ := by
      intro n
      have hUn_open : IsOpen {x : X | (1 : ℝ) / (n + 1 : ℕ) < ‖f x‖} :=
        isOpen_lt continuous_const hf.norm
      have h_bound : ENNReal.ofReal ((1 : ℝ) / (n + 1 : ℕ)) *
          ν₂ {x : X | (1 : ℝ) / (n + 1 : ℕ) < ‖f x‖} ≤ ∫⁻ x, ‖f x‖ₑ ∂ν₂ := by
        rw [← setLIntegral_const]
        refine (setLIntegral_mono' hUn_open.measurableSet fun x hx ↦ ?_).trans
          (setLIntegral_le_lintegral _ _)
        rw [← ofReal_norm]
        exact ENNReal.ofReal_le_ofReal (le_of_lt hx)
      have hlt := h_bound.trans_lt h2.hasFiniteIntegral
      rcases eq_or_ne (ν₂ {x : X | (1 : ℝ) / (n + 1 : ℕ) < ‖f x‖}) ⊤ with ht | hn
      · rw [ht, ENNReal.mul_top (ENNReal.ofReal_pos.mpr (by positivity)).ne'] at hlt
        exact (lt_irrefl ⊤ hlt).elim
      · exact lt_top_iff_ne_top.mpr hn
    obtain ⟨D⟩ := exists_continuousCutoffData hf hU_fin
    have hae₁ : ∀ᵐ x ∂ν₁, Tendsto (fun m ↦ (D.χ m x : ℂ) * f x) atTop (𝓝 (f x)) := by
      have hZ := continuousCutoff_ae_null D fun U hU ↦ (h_open U hU).le
      have hae10 : ∀ᵐ x ∂ν₁, x ∉ ⋃ n, ⋂ k, D.U n \ D.K n k :=
        ae_iff.mpr (by simpa only [not_not, Set.ofPred_mem_eq] using hZ)
      filter_upwards [hae10] with x hx
      exact continuousCutoff_tendsto D hx
    have hae₂ : ∀ᵐ x ∂ν₂, Tendsto (fun m ↦ (D.χ m x : ℂ) * f x) atTop (𝓝 (f x)) := by
      have hZ := continuousCutoff_ae_null D fun _ _ ↦ le_rfl
      have hae20 : ∀ᵐ x ∂ν₂, x ∉ ⋃ n, ⋂ k, D.U n \ D.K n k :=
        ae_iff.mpr (by simpa only [not_not, Set.ofPred_mem_eq] using hZ)
      filter_upwards [hae20] with x hx
      exact continuousCutoff_tendsto D hx
    have ht1 : Tendsto (fun m ↦ ∫ x, (D.χ m x : ℂ) * f x ∂ν₁) atTop (𝓝 (∫ x, f x ∂ν₁)) :=
      tendsto_integral_of_dominated_convergence (fun x ↦ ‖f x‖)
        (fun m ↦ ((Complex.continuous_ofReal.comp (D.χ m).continuous).mul hf).aestronglyMeasurable)
        h1.norm
        (fun m ↦ .of_forall fun x ↦ by
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (D.hχ_Icc m x).1]
          exact mul_le_of_le_one_left (norm_nonneg _) (D.hχ_Icc m x).2)
        hae₁
    have ht2 : Tendsto (fun m ↦ ∫ x, (D.χ m x : ℂ) * f x ∂ν₂) atTop (𝓝 (∫ x, f x ∂ν₂)) :=
      tendsto_integral_of_dominated_convergence (fun x ↦ ‖f x‖)
        (fun m ↦ ((Complex.continuous_ofReal.comp (D.χ m).continuous).mul hf).aestronglyMeasurable)
        h2.norm
        (fun m ↦ .of_forall fun x ↦ by
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (D.hχ_Icc m x).1]
          exact mul_le_of_le_one_left (norm_nonneg _) (D.hχ_Icc m x).2)
        hae₂
    have heq_m (m : ℕ) : ∫ x, (D.χ m x : ℂ) * f x ∂ν₁ = ∫ x, (D.χ m x : ℂ) * f x ∂ν₂ := by
      let gm : C_c(X, ℂ) :=
        { toFun := fun x ↦ (D.χ m x : ℂ) * f x
          continuous_toFun := (Complex.continuous_ofReal.comp (D.χ m).continuous).mul hf
          hasCompactSupport' := by
            refine HasCompactSupport.of_support_subset_isCompact (D.χ m).hasCompactSupport
              fun x hx ↦ subset_tsupport _ ?_
            intro h0
            exact hx (by simp [h0]) }
      exact integral_ccComplex_eq h_cc gm
    simp_rw [heq_m] at ht1
    exact tendsto_nhds_unique ht1 ht2
  · have h2 : ¬ Integrable f ν₂ := mt hint_iff.mpr h1
    rw [integral_undef h1, integral_undef h2]

/-- The canonical regular left Haar measure on a locally compact Hausdorff group `G` associated
to a left Haar measure `μ`: it agrees with `μ` on all open sets and on all continuous integrable
functions. -/
@[expose, nolint defsWithUnderscore]
def regularizeHaar {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G] (μ : Measure G)
    [IsHaarMeasure μ] : Measure G :=
  Measure.haarScalarFactor μ Measure.haar • Measure.haar

lemma regularizeHaar_def {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G] (μ : Measure G)
    [IsHaarMeasure μ] :
    regularizeHaar μ = Measure.haarScalarFactor μ Measure.haar • Measure.haar := rfl

instance isHaarMeasure_regularizeHaar {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G]
    (μ : Measure G) [IsHaarMeasure μ] : (regularizeHaar μ).IsHaarMeasure := by
  rw [regularizeHaar_def]
  exact IsHaarMeasure.smul _
    (ENNReal.coe_ne_zero.mpr (Measure.haarScalarFactor_pos_of_isHaarMeasure μ Measure.haar).ne')
    ENNReal.coe_ne_top

instance regular_regularizeHaar {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G]
    (μ : Measure G) [IsHaarMeasure μ] : (regularizeHaar μ).Regular := by
  rw [regularizeHaar_def]
  infer_instance

theorem regularizeHaar_eq_self {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G] (μ : Measure G)
    [IsHaarMeasure μ] [μ.Regular] : regularizeHaar μ = μ :=
  (Measure.isMulLeftInvariant_eq_smul_of_regular μ Measure.haar).symm

theorem regularizeHaar_apply_isOpen {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G]
    (μ : Measure G) [IsHaarMeasure μ] {U : Set G} (hU : IsOpen U) :
    μ U = regularizeHaar μ U :=
  Measure.measure_isHaarMeasure_eq_smul_of_isOpen μ Measure.haar hU

theorem integral_regularizeHaar_cc {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G]
    (μ : Measure G) [IsHaarMeasure μ] (φ : C_c(G, ℝ)) :
    ∫ x, φ x ∂μ = ∫ x, φ x ∂(regularizeHaar μ) :=
  Measure.integral_isMulLeftInvariant_eq_smul_of_hasCompactSupport μ Measure.haar
    φ.continuous φ.hasCompactSupport

theorem integrable_iff_and_integral_eq_regularizeHaar {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [MeasurableSpace G] [BorelSpace G]
    (μ : Measure G) [IsHaarMeasure μ] {f : G → ℂ} (hf : Continuous f) :
    (Integrable f μ ↔ Integrable f (regularizeHaar μ)) ∧
      ∫ x, f x ∂μ = ∫ x, f x ∂(regularizeHaar μ) :=
  integrable_iff_and_integral_eq_of_regular_agree_on_open
    (fun _ hU ↦ regularizeHaar_apply_isOpen μ hU) (integral_regularizeHaar_cc μ) hf

theorem lintegral_enorm_eq_regularizeHaar {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [MeasurableSpace G] [BorelSpace G]
    (μ : Measure G) [IsHaarMeasure μ] {f : G → ℂ} (hf : Continuous f) :
    ∫⁻ x, ‖f x‖ₑ ∂μ = ∫⁻ x, ‖f x‖ₑ ∂(regularizeHaar μ) :=
  lintegral_enorm_eq_of_regular_agree_on_open
    (fun _ hU ↦ regularizeHaar_apply_isOpen μ hU) (integral_regularizeHaar_cc μ) hf

end RegularizeHaar

/-! ### Section 2: Regular Binary Product Haar Measure via Riesz–Markov–Kakutani -/

section ProdRegularHaar

private def prodSlice {A B : Type*} [TopologicalSpace A] [T2Space A] [TopologicalSpace B]
    [T2Space B] [MeasurableSpace B] [BorelSpace B] (μB : Measure B)
    [IsFiniteMeasureOnCompacts μB] (F : C_c(A × B, ℝ)) : C_c(A, ℝ) where
  toFun a := ∫ b, F (a, b) ∂μB
  continuous_toFun := by
    let K_B : Set B := Prod.snd '' tsupport F
    have hK_B : IsCompact K_B := F.hasCompactSupport.image continuous_snd
    rw [continuous_iff_continuousAt]
    intro a₀
    rw [ContinuousAt, Metric.tendsto_nhds]
    intro ε hε
    let M : ℝ := μB.real K_B + 1
    have hM_pos : 0 < M := add_pos_of_nonneg_of_pos measureReal_nonneg zero_lt_one
    have hcov : ∀ b ∈ K_B, ∃ U : Set A, ∃ V : Set B,
        IsOpen U ∧ IsOpen V ∧ a₀ ∈ U ∧ b ∈ V ∧
        ∀ a ∈ U, ∀ y ∈ V, |F (a, y) - F (a₀, b)| < ε / (2 * M) := by
      intro b _
      have hcont : ContinuousAt F (a₀, b) := F.continuous.continuousAt
      have hW_mem : F ⁻¹' Metric.ball (F (a₀, b)) (ε / (2 * M)) ∈ 𝓝 (a₀, b) :=
        hcont.preimage_mem_nhds (Metric.ball_mem_nhds _ (by positivity))
      rw [nhds_prod_eq, mem_prod_iff] at hW_mem
      obtain ⟨U, hU_nhds, V, hV_nhds, hUV⟩ := hW_mem
      obtain ⟨U', hU'_sub, hU'_open, ha₀⟩ := mem_nhds_iff.mp hU_nhds
      obtain ⟨V', hV'_sub, hV'_open, hb⟩ := mem_nhds_iff.mp hV_nhds
      refine ⟨U', V', hU'_open, hV'_open, ha₀, hb, fun a ha y hy ↦ ?_⟩
      simpa [Real.dist_eq] using hUV ⟨hU'_sub ha, hV'_sub hy⟩
    choose U_of V_of hU_open hV_open ha₀_mem hb_mem h_est using fun b (hb : b ∈ K_B) ↦ hcov b hb
    have h_cover : K_B ⊆ ⋃ b : K_B, V_of b.1 b.2 := fun b hb ↦
      mem_iUnion.mpr ⟨⟨b, hb⟩, hb_mem b hb⟩
    obtain ⟨t, ht⟩ := hK_B.elim_finite_subcover (fun b : K_B ↦ V_of b.1 b.2)
      (fun b ↦ hV_open b.1 b.2) h_cover
    let U : Set A := ⋂ b ∈ t, U_of b.1 b.2
    have hU_open_set : IsOpen U := t.finite_toSet.isOpen_biInter fun b _ ↦ hU_open b.1 b.2
    have ha₀_U : a₀ ∈ U := mem_biInter fun b _ ↦ ha₀_mem b.1 b.2
    filter_upwards [hU_open_set.mem_nhds ha₀_U] with a haU
    have hint (x : A) : Integrable (fun b : B ↦ F (x, b)) μB := by
      refine (F.continuous.comp
        (continuous_const.prodMk continuous_id)).integrable_of_hasCompactSupport ?_
      refine HasCompactSupport.of_support_subset_isCompact hK_B fun b hb ↦ ?_
      exact (mem_image Prod.snd (tsupport F) b).mpr ⟨(x, b), subset_tsupport _ (by simpa using hb),
        rfl⟩
    have hsub_le : ∀ b : B, |F (a, b) - F (a₀, b)| ≤ K_B.indicator (fun _ ↦ ε / M) b := by
      intro b
      by_cases hbK : b ∈ K_B
      · rw [Set.indicator_of_mem hbK]
        obtain ⟨c, hc_t, hbc⟩ := mem_iUnion₂.mp (ht hbK)
        have haUc : a ∈ U_of c.1 c.2 := Set.mem_iInter₂.mp haU c hc_t
        have h1 : |F (a, b) - F (a₀, c.1)| < ε / (2 * M) := h_est c.1 c.2 a haUc b hbc
        have h2 : |F (a₀, b) - F (a₀, c.1)| < ε / (2 * M) :=
          h_est c.1 c.2 a₀ (ha₀_mem c.1 c.2) b hbc
        have hdiff : F (a, b) - F (a₀, b) = (F (a, b) - F (a₀, c.1)) - (F (a₀, b) - F (a₀, c.1)) :=
          by ring
        calc |F (a, b) - F (a₀, b)|
            = |(F (a, b) - F (a₀, c.1)) - (F (a₀, b) - F (a₀, c.1))| := by rw [hdiff]
          _ ≤ |F (a, b) - F (a₀, c.1)| + |F (a₀, b) - F (a₀, c.1)| := abs_sub _ _
          _ ≤ ε / (2 * M) + ε / (2 * M) := (add_lt_add h1 h2).le
          _ = ε / M := by field_simp; ring
      · rw [Set.indicator_of_notMem hbK]
        have h1 : F (a, b) = 0 := image_eq_zero_of_notMem_tsupport fun hmem ↦
          hbK (mem_image_of_mem Prod.snd hmem)
        have h2 : F (a₀, b) = 0 := image_eq_zero_of_notMem_tsupport fun hmem ↦
          hbK (mem_image_of_mem Prod.snd hmem)
        simp [h1, h2]
    have h_ind_int : Integrable (K_B.indicator (fun _ : B ↦ ε / M)) μB :=
      (integrableOn_const hK_B.measure_lt_top.ne).integrable_indicator hK_B.isClosed.measurableSet
    rw [Real.dist_eq, ← integral_sub (hint a) (hint a₀)]
    calc |∫ b, (F (a, b) - F (a₀, b)) ∂μB|
        = ‖∫ b, (F (a, b) - F (a₀, b)) ∂μB‖ := (Real.norm_eq_abs _).symm
      _ ≤ ∫ b, ‖F (a, b) - F (a₀, b)‖ ∂μB := norm_integral_le_integral_norm _
      _ ≤ ∫ b, K_B.indicator (fun _ ↦ ε / M) b ∂μB := by
          refine integral_mono ((hint a).sub (hint a₀)).norm h_ind_int ?_
          intro b; simpa [Real.norm_eq_abs] using hsub_le b
      _ = (ε / M) * μB.real K_B := by
          rw [integral_indicator hK_B.isClosed.measurableSet, setIntegral_const, smul_eq_mul,
            mul_comm]
      _ < ε := by
          have hlt : μB.real K_B < M := by simp [M]
          have h_pos : 0 < ε / M := by positivity
          calc (ε / M) * μB.real K_B < (ε / M) * M := mul_lt_mul_of_pos_left hlt h_pos
            _ = ε := div_mul_cancel₀ ε hM_pos.ne'
  hasCompactSupport' := by
    refine HasCompactSupport.of_support_subset_isCompact
      (F.hasCompactSupport.image continuous_fst) fun a ha ↦ ?_
    by_contra ha_not
    apply ha
    have h0 : ∀ b : B, F (a, b) = 0 := fun b ↦ image_eq_zero_of_notMem_tsupport fun hmem ↦
      ha_not (mem_image_of_mem Prod.fst hmem)
    simp [h0]

/-- The positive linear functional `F ↦ ∫ a, (∫ b, F (a, b) ∂μB) ∂μA` on `C_c(A × B, ℝ)`. -/
@[nolint defsWithUnderscore]
def prodFunctional {A B : Type*} [TopologicalSpace A] [T2Space A] [TopologicalSpace B] [T2Space B]
    [MeasurableSpace A] [BorelSpace A] [MeasurableSpace B] [BorelSpace B]
    (μA : Measure A) (μB : Measure B) [IsFiniteMeasureOnCompacts μA]
    [IsFiniteMeasureOnCompacts μB] :
    C_c(A × B, ℝ) →ₚ[ℝ] ℝ where
  toFun F := ∫ a, prodSlice μB F a ∂μA
  map_add' F₁ F₂ := by
    have hint (F : C_c(A × B, ℝ)) : Integrable (fun a ↦ prodSlice μB F a) μA :=
      (prodSlice μB F).continuous.integrable_of_hasCompactSupport
        (prodSlice μB F).hasCompactSupport
    have hb_int (F : C_c(A × B, ℝ)) (a : A) : Integrable (fun b : B ↦ F (a, b)) μB :=
      (F.continuous.comp (continuous_const.prodMk continuous_id)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_support_subset_isCompact (F.hasCompactSupport.image continuous_snd)
          fun b hb ↦ mem_image_of_mem _ (subset_tsupport _ (by simpa using hb)))
    have hslice : (fun a ↦ prodSlice μB (F₁ + F₂) a) =
        fun a ↦ prodSlice μB F₁ a + prodSlice μB F₂ a := by
      ext a
      change ∫ b, (F₁ (a, b) + F₂ (a, b)) ∂μB =
        (∫ b, F₁ (a, b) ∂μB) + (∫ b, F₂ (a, b) ∂μB)
      exact integral_add (hb_int F₁ a) (hb_int F₂ a)
    change ∫ a, prodSlice μB (F₁ + F₂) a ∂μA =
      (∫ a, prodSlice μB F₁ a ∂μA) + (∫ a, prodSlice μB F₂ a ∂μA)
    rw [hslice, integral_add (hint F₁) (hint F₂)]
  map_smul' c F := by
    have hslice : (fun a ↦ prodSlice μB (c • F) a) = fun a ↦ c * prodSlice μB F a := by
      ext a
      change ∫ b, c * F (a, b) ∂μB = c * ∫ b, F (a, b) ∂μB
      exact integral_const_mul c _
    change ∫ a, prodSlice μB (c • F) a ∂μA = c • ∫ a, prodSlice μB F a ∂μA
    rw [hslice, smul_eq_mul, integral_const_mul]
  monotone' F₁ F₂ hle := by
    have hint (F : C_c(A × B, ℝ)) : Integrable (fun a ↦ prodSlice μB F a) μA :=
      (prodSlice μB F).continuous.integrable_of_hasCompactSupport
        (prodSlice μB F).hasCompactSupport
    have hb_int (F : C_c(A × B, ℝ)) (a : A) : Integrable (fun b : B ↦ F (a, b)) μB :=
      (F.continuous.comp (continuous_const.prodMk continuous_id)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_support_subset_isCompact (F.hasCompactSupport.image continuous_snd)
          fun b hb ↦ mem_image_of_mem _ (subset_tsupport _ (by simpa using hb)))
    refine integral_mono (hint F₁) (hint F₂) fun a ↦ ?_
    exact integral_mono (hb_int F₁ a) (hb_int F₂ a) fun b ↦ hle (a, b)

/-- Regular product Haar measure on `A × B` constructed via `RealRMK.rieszMeasure`. -/
@[expose, nolint defsWithUnderscore]
def prodRegularHaar {A B : Type*} [TopologicalSpace A] [LocallyCompactSpace A]
    [T2Space A] [TopologicalSpace B] [LocallyCompactSpace B] [T2Space B]
    [MeasurableSpace A] [BorelSpace A] [MeasurableSpace B] [BorelSpace B]
    [MeasurableSpace (A × B)] [BorelSpace (A × B)]
    (μA : Measure A) (μB : Measure B) [IsFiniteMeasureOnCompacts μA]
    [IsFiniteMeasureOnCompacts μB] : Measure (A × B) :=
  RealRMK.rieszMeasure (prodFunctional μA μB)

lemma prodRegularHaar_def {A B : Type*} [TopologicalSpace A] [LocallyCompactSpace A] [T2Space A]
    [TopologicalSpace B] [LocallyCompactSpace B] [T2Space B]
    [MeasurableSpace A] [BorelSpace A] [MeasurableSpace B] [BorelSpace B]
    [MeasurableSpace (A × B)] [BorelSpace (A × B)]
    (μA : Measure A) (μB : Measure B) [IsFiniteMeasureOnCompacts μA]
    [IsFiniteMeasureOnCompacts μB] :
    prodRegularHaar μA μB = RealRMK.rieszMeasure (prodFunctional μA μB) := rfl

instance regular_prodRegularHaar {A B : Type*} [TopologicalSpace A] [LocallyCompactSpace A]
    [T2Space A] [TopologicalSpace B] [LocallyCompactSpace B] [T2Space B]
    [MeasurableSpace A] [BorelSpace A] [MeasurableSpace B] [BorelSpace B]
    [MeasurableSpace (A × B)] [BorelSpace (A × B)]
    (μA : Measure A) (μB : Measure B) [IsFiniteMeasureOnCompacts μA]
    [IsFiniteMeasureOnCompacts μB] :
    (prodRegularHaar μA μB).Regular := by
  rw [prodRegularHaar_def]; infer_instance

theorem integral_prodRegularHaar_cc {A B : Type*} [TopologicalSpace A] [LocallyCompactSpace A]
    [T2Space A] [TopologicalSpace B] [LocallyCompactSpace B] [T2Space B]
    [MeasurableSpace A] [BorelSpace A] [MeasurableSpace B] [BorelSpace B]
    [MeasurableSpace (A × B)] [BorelSpace (A × B)]
    (μA : Measure A) (μB : Measure B) [IsFiniteMeasureOnCompacts μA]
    [IsFiniteMeasureOnCompacts μB] (F : C_c(A × B, ℝ)) :
    ∫ p, F p ∂(prodRegularHaar μA μB) = ∫ a, (∫ b, F (a, b) ∂μB) ∂μA := by
  rw [prodRegularHaar_def, RealRMK.integral_rieszMeasure]
  rfl

instance isHaarMeasure_prodRegularHaar {A B : Type*} [Group A] [Group B]
    [TopologicalSpace A] [IsTopologicalGroup A] [LocallyCompactSpace A] [T2Space A]
    [TopologicalSpace B] [IsTopologicalGroup B] [LocallyCompactSpace B] [T2Space B]
    [MeasurableSpace A] [BorelSpace A] [MeasurableSpace B] [BorelSpace B]
    [MeasurableSpace (A × B)] [BorelSpace (A × B)]
    (μA : Measure A) (μB : Measure B) [IsHaarMeasure μA] [IsHaarMeasure μB] :
    (prodRegularHaar μA μB).IsHaarMeasure := by
  refine
    { lt_top_of_isCompact := fun K hK ↦ hK.measure_lt_top
      map_mul_left_eq_self := fun g ↦ ?_
      open_pos := fun U hU hUne ↦ ?_ }
  · have : ((prodRegularHaar μA μB).map (g * ·)).Regular :=
      Regular.map (Homeomorph.mulLeft g)
    refine Measure.ext_of_integral_eq_on_compactlySupported fun F ↦ ?_
    have hmap := integral_map (μ := prodRegularHaar μA μB)
      (continuous_const_mul g).aemeasurable F.continuous.aestronglyMeasurable
    change ∫ p, F.toContinuousMap p ∂((prodRegularHaar μA μB).map (g * ·)) =
      ∫ p, F.toContinuousMap p ∂(prodRegularHaar μA μB)
    rw [hmap]
    let Fg : C_c(A × B, ℝ) :=
      { toFun := fun p ↦ F (g * p)
        continuous_toFun := F.continuous.comp (continuous_const_mul g)
        hasCompactSupport' := by
          change HasCompactSupport (⇑F ∘ ⇑(Homeomorph.mulLeft g))
          exact F.hasCompactSupport.comp_homeomorph (Homeomorph.mulLeft g) }
    change ∫ p, Fg p ∂(prodRegularHaar μA μB) = ∫ p, F p ∂(prodRegularHaar μA μB)
    rw [integral_prodRegularHaar_cc, integral_prodRegularHaar_cc]
    have hinner : ∀ a : A, ∫ b, F (g.1 * a, g.2 * b) ∂μB = ∫ b, F (g.1 * a, b) ∂μB := fun a ↦
      MeasureTheory.integral_mul_left_eq_self (fun b ↦ F (g.1 * a, b)) g.2
    change ∫ a, (∫ b, F (g.1 * a, g.2 * b) ∂μB) ∂μA = ∫ a, (∫ b, F (a, b) ∂μB) ∂μA
    simp_rw [hinner]
    exact MeasureTheory.integral_mul_left_eq_self (fun a ↦ ∫ b, F (a, b) ∂μB) g.1
  · obtain ⟨⟨a₀, b₀⟩, hx⟩ := hUne
    obtain ⟨UA, UB, hUA_open, hUB_open, ha₀, hb₀, hUV⟩ := isOpen_prod_iff.mp hU a₀ b₀ hx
    obtain ⟨φ, hφ1, hφ_supp, hφ_sub, hφ_Icc⟩ :=
      exists_continuousMap_one_of_isCompact_subset_isOpen isCompact_singleton hUA_open
        (singleton_subset_iff.mpr ha₀)
    obtain ⟨ψ, hψ1, hψ_supp, hψ_sub, hψ_Icc⟩ :=
      exists_continuousMap_one_of_isCompact_subset_isOpen isCompact_singleton hUB_open
        (singleton_subset_iff.mpr hb₀)
    let F : C_c(A × B, ℝ) :=
      { toFun := fun p ↦ φ p.1 * ψ p.2
        continuous_toFun :=
          (φ.continuous.comp continuous_fst).mul (ψ.continuous.comp continuous_snd)
        hasCompactSupport' := by
          refine HasCompactSupport.of_support_subset_isCompact (hφ_supp.prod hψ_supp) fun p hp ↦ ?_
          have h1 : φ p.1 ≠ 0 := fun h ↦ hp (by simp [h])
          have h2 : ψ p.2 ≠ 0 := fun h ↦ hp (by simp [h])
          exact ⟨subset_tsupport _ h1, subset_tsupport _ h2⟩ }
    have hF_Icc : ∀ p, 0 ≤ F p ∧ F p ≤ 1 := fun p ↦
      ⟨mul_nonneg (hφ_Icc p.1).1 (hψ_Icc p.2).1, by
        calc φ p.1 * ψ p.2 ≤ 1 * 1 :=
              mul_le_mul (hφ_Icc p.1).2 (hψ_Icc p.2).2 (hψ_Icc p.2).1 zero_le_one
          _ = 1 := one_mul 1⟩
    have hF_tsupp : tsupport F ⊆ U := by
      refine Subset.trans ?_ (Subset.trans (prod_mono hφ_sub hψ_sub) hUV)
      refine closure_minimal (fun p hp ↦ ?_) (hφ_supp.isClosed.prod hψ_supp.isClosed)
      have h1 : φ p.1 ≠ 0 := fun h ↦ hp (by simp [F, h])
      have h2 : ψ p.2 ≠ 0 := fun h ↦ hp (by simp [F, h])
      exact ⟨subset_tsupport _ h1, subset_tsupport _ h2⟩
    have hpos_φ : 0 < ∫ a, φ a ∂μA :=
      φ.continuous.integral_pos_of_hasCompactSupport_nonneg_ne_zero hφ_supp (fun a ↦ (hφ_Icc a).1)
        (x := a₀) (by simp [hφ1 (mem_singleton a₀)])
    have hpos_ψ : 0 < ∫ b, ψ b ∂μB :=
      ψ.continuous.integral_pos_of_hasCompactSupport_nonneg_ne_zero hψ_supp (fun b ↦ (hψ_Icc b).1)
        (x := b₀) (by simp [hψ1 (mem_singleton b₀)])
    have hF_val : prodFunctional μA μB F = (∫ a, φ a ∂μA) * (∫ b, ψ b ∂μB) := by
      change ∫ a, (∫ b, φ a * ψ b ∂μB) ∂μA = _
      simp_rw [integral_const_mul, integral_mul_const]
    have hle : ENNReal.ofReal (prodFunctional μA μB F) ≤ prodRegularHaar μA μB U :=
      RealRMK.le_rieszMeasure_tsupport_subset (prodFunctional μA μB) hF_Icc hF_tsupp
    exact (lt_of_lt_of_le (ENNReal.ofReal_pos.mpr (hF_val ▸ mul_pos hpos_φ hpos_ψ)) hle).ne'

theorem prodRegularHaar_regularizeHaar {A B : Type*} [Group A] [Group B]
    [TopologicalSpace A] [IsTopologicalGroup A] [LocallyCompactSpace A] [T2Space A]
    [TopologicalSpace B] [IsTopologicalGroup B] [LocallyCompactSpace B] [T2Space B]
    [MeasurableSpace A] [BorelSpace A] [MeasurableSpace B] [BorelSpace B]
    [MeasurableSpace (A × B)] [BorelSpace (A × B)]
    (μA : Measure A) (μB : Measure B) [IsHaarMeasure μA] [IsHaarMeasure μB] :
    prodRegularHaar (regularizeHaar μA) (regularizeHaar μB) = prodRegularHaar μA μB := by
  refine Measure.ext_of_integral_eq_on_compactlySupported fun F ↦ ?_
  rw [integral_prodRegularHaar_cc, integral_prodRegularHaar_cc]
  have hB : (fun a ↦ ∫ b, F (a, b) ∂regularizeHaar μB) = fun a ↦ ∫ b, F (a, b) ∂μB := by
    ext a
    let Fa : C_c(B, ℝ) :=
      { toFun := fun b ↦ F (a, b)
        continuous_toFun := F.continuous.comp (continuous_const.prodMk continuous_id)
        hasCompactSupport' := HasCompactSupport.of_support_subset_isCompact
          (F.hasCompactSupport.image continuous_snd) fun b hb ↦
            mem_image_of_mem _ (subset_tsupport _ (by simpa using hb)) }
    exact (integral_regularizeHaar_cc μB Fa).symm
  rw [hB]
  exact (integral_regularizeHaar_cc μA (prodSlice μB F)).symm

private lemma integrable_ccReal {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    [BorelSpace X] (μ : Measure X) [IsFiniteMeasureOnCompacts μ] (g : C_c(X, ℝ)) :
    Integrable (g : X → ℝ) μ :=
  g.continuous.integrable_of_hasCompactSupport g.hasCompactSupport

private lemma integral_prodRegularHaar_ccComplex_mul {A B : Type*} [TopologicalSpace A]
    [LocallyCompactSpace A] [T2Space A] [TopologicalSpace B] [LocallyCompactSpace B] [T2Space B]
    [MeasurableSpace A] [BorelSpace A] [MeasurableSpace B] [BorelSpace B]
    [MeasurableSpace (A × B)] [BorelSpace (A × B)]
    (μA : Measure A) (μB : Measure B) [IsFiniteMeasureOnCompacts μA]
    [IsFiniteMeasureOnCompacts μB] (fA : C_c(A, ℂ)) (fB : C_c(B, ℂ)) :
    ∫ p, fA p.1 * fB p.2 ∂(prodRegularHaar μA μB) = (∫ a, fA a ∂μA) * (∫ b, fB b ∂μB) := by
  have hreal (gA : C_c(A, ℝ)) (gB : C_c(B, ℝ)) :
      ∫ p, gA p.1 * gB p.2 ∂(prodRegularHaar μA μB) = (∫ a, gA a ∂μA) * (∫ b, gB b ∂μB) := by
    let gAB : C_c(A × B, ℝ) :=
      { toFun := fun p ↦ gA p.1 * gB p.2
        continuous_toFun :=
          (gA.continuous.comp continuous_fst).mul (gB.continuous.comp continuous_snd)
        hasCompactSupport' :=
          HasCompactSupport.of_support_subset_isCompact
            (gA.hasCompactSupport.prod gB.hasCompactSupport) fun p hp ↦
              ⟨subset_tsupport _ (fun h ↦ hp (by simp [h])),
               subset_tsupport _ (fun h ↦ hp (by simp [h]))⟩ }
    change ∫ p, gAB p ∂(prodRegularHaar μA μB) = _
    rw [integral_prodRegularHaar_cc]
    change ∫ a, (∫ b, gA a * gB b ∂μB) ∂μA = _
    simp_rw [integral_const_mul, integral_mul_const]
  have hcc_prod : ∀ gA : C_c(A, ℝ), ∀ gB : C_c(B, ℝ),
      Integrable (fun p : A × B ↦ gA p.1 * gB p.2) (prodRegularHaar μA μB) := by
    intro gA gB
    exact ((gA.continuous.comp continuous_fst).mul
      (gB.continuous.comp continuous_snd)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_support_subset_isCompact
        (gA.hasCompactSupport.prod gB.hasCompactSupport) fun p hp ↦
          ⟨subset_tsupport _ (fun h ↦ hp (by simp [h])),
           subset_tsupport _ (fun h ↦ hp (by simp [h]))⟩)
  have heq : ∀ p : A × B, fA p.1 * fB p.2 =
      ((ccRe fA p.1 * ccRe fB p.2 : ℝ) : ℂ) - ((ccIm fA p.1 * ccIm fB p.2 : ℝ) : ℂ) +
        Complex.I * (((ccRe fA p.1 * ccIm fB p.2 : ℝ) : ℂ) +
          ((ccIm fA p.1 * ccRe fB p.2 : ℝ) : ℂ)) := fun p ↦ by
    apply Complex.ext <;> simp [ccRe, ccIm]
  have i1 : Integrable (fun p : A × B ↦ ((ccRe fA p.1 * ccRe fB p.2 : ℝ) : ℂ))
      (prodRegularHaar μA μB) := (hcc_prod (ccRe fA) (ccRe fB)).ofReal
  have i2 : Integrable (fun p : A × B ↦ ((ccIm fA p.1 * ccIm fB p.2 : ℝ) : ℂ))
      (prodRegularHaar μA μB) := (hcc_prod (ccIm fA) (ccIm fB)).ofReal
  have i3 : Integrable (fun p : A × B ↦ ((ccRe fA p.1 * ccIm fB p.2 : ℝ) : ℂ))
      (prodRegularHaar μA μB) := (hcc_prod (ccRe fA) (ccIm fB)).ofReal
  have i4 : Integrable (fun p : A × B ↦ ((ccIm fA p.1 * ccRe fB p.2 : ℝ) : ℂ))
      (prodRegularHaar μA μB) := (hcc_prod (ccIm fA) (ccRe fB)).ofReal
  have i12 : Integrable (fun p : A × B ↦ ((ccRe fA p.1 * ccRe fB p.2 : ℝ) : ℂ) -
      ((ccIm fA p.1 * ccIm fB p.2 : ℝ) : ℂ)) (prodRegularHaar μA μB) := i1.sub i2
  have i34 : Integrable (fun p : A × B ↦ ((ccRe fA p.1 * ccIm fB p.2 : ℝ) : ℂ) +
      ((ccIm fA p.1 * ccRe fB p.2 : ℝ) : ℂ)) (prodRegularHaar μA μB) := i3.add i4
  have hr11 : ∫ p : A × B, ((ccRe fA p.1 * ccRe fB p.2 : ℝ) : ℂ) ∂(prodRegularHaar μA μB) =
      ((∫ p : A × B, ccRe fA p.1 * ccRe fB p.2 ∂(prodRegularHaar μA μB) : ℝ) : ℂ) :=
    integral_ofReal
  have hr22 : ∫ p : A × B, ((ccIm fA p.1 * ccIm fB p.2 : ℝ) : ℂ) ∂(prodRegularHaar μA μB) =
      ((∫ p : A × B, ccIm fA p.1 * ccIm fB p.2 ∂(prodRegularHaar μA μB) : ℝ) : ℂ) :=
    integral_ofReal
  have hr12 : ∫ p : A × B, ((ccRe fA p.1 * ccIm fB p.2 : ℝ) : ℂ) ∂(prodRegularHaar μA μB) =
      ((∫ p : A × B, ccRe fA p.1 * ccIm fB p.2 ∂(prodRegularHaar μA μB) : ℝ) : ℂ) :=
    integral_ofReal
  have hr21 : ∫ p : A × B, ((ccIm fA p.1 * ccRe fB p.2 : ℝ) : ℂ) ∂(prodRegularHaar μA μB) =
      ((∫ p : A × B, ccIm fA p.1 * ccRe fB p.2 ∂(prodRegularHaar μA μB) : ℝ) : ℂ) :=
    integral_ofReal
  simp_rw [heq]
  rw [integral_add i12 (i34.const_mul Complex.I), integral_sub i1 i2,
    integral_const_mul, integral_add i3 i4, hr11, hr22, hr12, hr21,
    hreal (ccRe fA) (ccRe fB), hreal (ccIm fA) (ccIm fB),
    hreal (ccRe fA) (ccIm fB), hreal (ccIm fA) (ccRe fB)]
  have hsplit (f : C_c(A, ℂ)) : ∫ a, f a ∂μA =
      ((∫ a, ccRe f a ∂μA : ℝ) : ℂ) + Complex.I * ((∫ a, ccIm f a ∂μA : ℝ) : ℂ) := by
    have hfun : ∀ x, f x = (ccRe f x : ℂ) + Complex.I * (ccIm f x : ℂ) := fun x ↦ by
      apply Complex.ext <;> simp [ccRe, ccIm]
    have h1 : Integrable (fun a ↦ (ccRe f a : ℂ)) μA := (integrable_ccReal μA (ccRe f)).ofReal
    have h2 : Integrable (fun a ↦ Complex.I * (ccIm f a : ℂ)) μA :=
      (integrable_ccReal μA (ccIm f)).ofReal.const_mul Complex.I
    have hr1 : ∫ a, (ccRe f a : ℂ) ∂μA = ((∫ a, ccRe f a ∂μA : ℝ) : ℂ) := integral_ofReal
    have hr2 : ∫ a, (ccIm f a : ℂ) ∂μA = ((∫ a, ccIm f a ∂μA : ℝ) : ℂ) := integral_ofReal
    simp_rw [hfun]
    rw [integral_add h1 h2, integral_const_mul, hr1, hr2]
  have hsplitB (f : C_c(B, ℂ)) : ∫ b, f b ∂μB =
      ((∫ b, ccRe f b ∂μB : ℝ) : ℂ) + Complex.I * ((∫ b, ccIm f b ∂μB : ℝ) : ℂ) := by
    have hfun : ∀ x, f x = (ccRe f x : ℂ) + Complex.I * (ccIm f x : ℂ) := fun x ↦ by
      apply Complex.ext <;> simp [ccRe, ccIm]
    have h1 : Integrable (fun b ↦ (ccRe f b : ℂ)) μB := (integrable_ccReal μB (ccRe f)).ofReal
    have h2 : Integrable (fun b ↦ Complex.I * (ccIm f b : ℂ)) μB :=
      (integrable_ccReal μB (ccIm f)).ofReal.const_mul Complex.I
    have hr1 : ∫ b, (ccRe f b : ℂ) ∂μB = ((∫ b, ccRe f b ∂μB : ℝ) : ℂ) := integral_ofReal
    have hr2 : ∫ b, (ccIm f b : ℂ) ∂μB = ((∫ b, ccIm f b ∂μB : ℝ) : ℂ) := integral_ofReal
    simp_rw [hfun]
    rw [integral_add h1 h2, integral_const_mul, hr1, hr2]
  rw [hsplit fA, hsplitB fB]
  push_cast
  ring_nf
  rw [Complex.I_sq]
  ring

private lemma prodRegularHaar_box_le {A B : Type*} [TopologicalSpace A]
    [LocallyCompactSpace A] [T2Space A] [TopologicalSpace B] [LocallyCompactSpace B] [T2Space B]
    [MeasurableSpace A] [BorelSpace A] [MeasurableSpace B] [BorelSpace B]
    [MeasurableSpace (A × B)] [BorelSpace (A × B)]
    (μA : Measure A) (μB : Measure B) [IsFiniteMeasureOnCompacts μA]
    [IsFiniteMeasureOnCompacts μB] {W : Set A} (hW_open : IsOpen W) (hW_lt : μA W < ⊤)
    {U : Set B} (hU_open : IsOpen U) (hU_lt : μB U < ⊤) :
    prodRegularHaar μA μB (W ×ˢ U) ≤ ENNReal.ofReal (μA.real W * μB.real U) := by
  have hWU_open : IsOpen (W ×ˢ U) := hW_open.prod hU_open
  rw [hWU_open.measure_eq_iSup_isCompact]
  refine iSup_le fun K ↦ iSup_le fun hKWU ↦ iSup_le fun hKc ↦ ?_
  let K1 : Set A := Prod.fst '' K
  let K2 : Set B := Prod.snd '' K
  have hK1c : IsCompact K1 := hKc.image continuous_fst
  have hK2c : IsCompact K2 := hKc.image continuous_snd
  obtain ⟨u, hu1, hu_supp, huW, hu_Icc⟩ :=
    exists_continuousMap_one_of_isCompact_subset_isOpen hK1c hW_open
      (fun _ ⟨p, hp, hpeq⟩ ↦ hpeq ▸ (hKWU hp).1)
  obtain ⟨v, hv1, hv_supp, hvU, hv_Icc⟩ :=
    exists_continuousMap_one_of_isCompact_subset_isOpen hK2c hU_open
      (fun _ ⟨p, hp, hpeq⟩ ↦ hpeq ▸ (hKWU hp).2)
  let F : C_c(A × B, ℝ) :=
    { toFun := fun p ↦ u p.1 * v p.2
      continuous_toFun :=
        (u.continuous.comp continuous_fst).mul (v.continuous.comp continuous_snd)
      hasCompactSupport' :=
        HasCompactSupport.of_support_subset_isCompact (hu_supp.prod hv_supp) fun p hp ↦
          ⟨subset_tsupport _ (fun h ↦ hp (by simp [h])),
           subset_tsupport _ (fun h ↦ hp (by simp [h]))⟩ }
  have hF_nonneg : ∀ p, 0 ≤ F p := fun p ↦ mul_nonneg (hu_Icc p.1).1 (hv_Icc p.2).1
  have hF_one : ∀ p ∈ K, F p = 1 := fun p hp ↦ by
    change u p.1 * v p.2 = 1
    rw [hu1 (mem_image_of_mem _ hp), hv1 (mem_image_of_mem _ hp)]
    simp only [Pi.one_apply, mul_one]
  have hK_le_F : prodRegularHaar μA μB K ≤ ENNReal.ofReal (prodFunctional μA μB F) :=
    RealRMK.rieszMeasure_le_of_eq_one (prodFunctional μA μB) hF_nonneg hKc hF_one
  have hval : prodFunctional μA μB F = (∫ a, u a ∂μA) * (∫ b, v b ∂μB) := by
    change ∫ a, (∫ b, u a * v b ∂μB) ∂μA = _
    simp_rw [integral_const_mul, integral_mul_const]
  have hu_int : ∫ a, u a ∂μA ≤ μA.real W := by
    have hu_ind : ∀ a : A, u a ≤ W.indicator (fun _ ↦ (1 : ℝ)) a := fun a ↦ by
      by_cases ha : a ∈ W
      · rw [Set.indicator_of_mem ha]; exact (hu_Icc a).2
      · rw [Set.indicator_of_notMem ha]
        exact (image_eq_zero_of_notMem_tsupport fun hm ↦ ha (huW hm)).le
    calc ∫ a, u a ∂μA ≤ ∫ a, W.indicator (fun _ ↦ (1 : ℝ)) a ∂μA :=
          integral_mono (u.continuous.integrable_of_hasCompactSupport hu_supp)
            ((integrableOn_const hW_lt.ne).integrable_indicator hW_open.measurableSet) hu_ind
      _ = μA.real W := by
          rw [integral_indicator hW_open.measurableSet, setIntegral_const, smul_eq_mul, mul_one]
  have hv_int : ∫ b, v b ∂μB ≤ μB.real U := by
    have hv_ind : ∀ b : B, v b ≤ U.indicator (fun _ ↦ (1 : ℝ)) b := fun b ↦ by
      by_cases hb : b ∈ U
      · rw [Set.indicator_of_mem hb]; exact (hv_Icc b).2
      · rw [Set.indicator_of_notMem hb]
        exact (image_eq_zero_of_notMem_tsupport fun hm ↦ hb (hvU hm)).le
    calc ∫ b, v b ∂μB ≤ ∫ b, U.indicator (fun _ ↦ (1 : ℝ)) b ∂μB :=
          integral_mono (v.continuous.integrable_of_hasCompactSupport hv_supp)
            ((integrableOn_const hU_lt.ne).integrable_indicator hU_open.measurableSet) hv_ind
      _ = μB.real U := by
          rw [integral_indicator hU_open.measurableSet, setIntegral_const, smul_eq_mul, mul_one]
  calc prodRegularHaar μA μB K
      ≤ ENNReal.ofReal ((∫ a, u a ∂μA) * (∫ b, v b ∂μB)) := hval ▸ hK_le_F
    _ ≤ ENNReal.ofReal (μA.real W * μB.real U) :=
        ENNReal.ofReal_le_ofReal (mul_le_mul hu_int hv_int
          (integral_nonneg fun b ↦ (hv_Icc b).1) measureReal_nonneg)

private lemma prodRegularHaar_null_prod_open {A B : Type*} [TopologicalSpace A]
    [LocallyCompactSpace A] [T2Space A] [TopologicalSpace B] [LocallyCompactSpace B] [T2Space B]
    [MeasurableSpace A] [BorelSpace A] [MeasurableSpace B] [BorelSpace B]
    [MeasurableSpace (A × B)] [BorelSpace (A × B)]
    (μA : Measure A) (μB : Measure B) [IsFiniteMeasureOnCompacts μA]
    [IsFiniteMeasureOnCompacts μB] [μA.OuterRegular]
    {Z : Set A} (hZ : μA Z = 0) {U : Set B} (hU_open : IsOpen U) (hU_lt : μB U < ⊤) :
    prodRegularHaar μA μB (Z ×ˢ U) = 0 := by
  refine le_antisymm ?_ bot_le
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
  let M : ℝ := μB.real U + 1
  have hM_pos : 0 < M := add_pos_of_nonneg_of_pos measureReal_nonneg zero_lt_one
  have h_lt : μA Z < ENNReal.ofReal ((ε : ℝ) / M) := by
    rw [hZ]; exact ENNReal.ofReal_pos.mpr (by positivity)
  obtain ⟨W, hZW, hW_open, hW_lt⟩ := Z.exists_isOpen_lt_of_lt _ h_lt
  have hW_real : μA.real W ≤ (ε : ℝ) / M := by
    rw [Measure.real, ← ENNReal.toReal_ofReal (by positivity : 0 ≤ (ε : ℝ) / M)]
    exact ENNReal.toReal_mono ENNReal.ofReal_lt_top.ne hW_lt.le
  calc prodRegularHaar μA μB (Z ×ˢ U)
      ≤ prodRegularHaar μA μB (W ×ˢ U) := measure_mono (prod_mono hZW Subset.rfl)
    _ ≤ ENNReal.ofReal (μA.real W * μB.real U) :=
        prodRegularHaar_box_le μA μB hW_open (hW_lt.trans ENNReal.ofReal_lt_top) hU_open hU_lt
    _ ≤ ENNReal.ofReal (((ε : ℝ) / M) * M) :=
        ENNReal.ofReal_le_ofReal (mul_le_mul hW_real (by simp [M]) measureReal_nonneg
          (by positivity))
    _ = 0 + (ε : ℝ≥0∞) := by
        rw [div_mul_cancel₀ _ hM_pos.ne', ENNReal.ofReal_coe_nnreal, zero_add]

private lemma prodRegularHaar_open_prod_null {A B : Type*} [TopologicalSpace A]
    [LocallyCompactSpace A] [T2Space A] [TopologicalSpace B] [LocallyCompactSpace B] [T2Space B]
    [MeasurableSpace A] [BorelSpace A] [MeasurableSpace B] [BorelSpace B]
    [MeasurableSpace (A × B)] [BorelSpace (A × B)]
    (μA : Measure A) (μB : Measure B) [IsFiniteMeasureOnCompacts μA]
    [IsFiniteMeasureOnCompacts μB] [μB.OuterRegular]
    {U : Set A} (hU_open : IsOpen U) (hU_lt : μA U < ⊤) {Z : Set B} (hZ : μB Z = 0) :
    prodRegularHaar μA μB (U ×ˢ Z) = 0 := by
  refine le_antisymm ?_ bot_le
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
  let M : ℝ := μA.real U + 1
  have hM_pos : 0 < M := add_pos_of_nonneg_of_pos measureReal_nonneg zero_lt_one
  have h_lt : μB Z < ENNReal.ofReal ((ε : ℝ) / M) := by
    rw [hZ]; exact ENNReal.ofReal_pos.mpr (by positivity)
  obtain ⟨W, hZW, hW_open, hW_lt⟩ := Z.exists_isOpen_lt_of_lt _ h_lt
  have hW_real : μB.real W ≤ (ε : ℝ) / M := by
    rw [Measure.real, ← ENNReal.toReal_ofReal (by positivity : 0 ≤ (ε : ℝ) / M)]
    exact ENNReal.toReal_mono ENNReal.ofReal_lt_top.ne hW_lt.le
  calc prodRegularHaar μA μB (U ×ˢ Z)
      ≤ prodRegularHaar μA μB (U ×ˢ W) := measure_mono (prod_mono Subset.rfl hZW)
    _ ≤ ENNReal.ofReal (μA.real U * μB.real W) :=
        prodRegularHaar_box_le μA μB hU_open hU_lt hW_open (hW_lt.trans ENNReal.ofReal_lt_top)
    _ ≤ ENNReal.ofReal (M * ((ε : ℝ) / M)) :=
        ENNReal.ofReal_le_ofReal (mul_le_mul (by simp [M]) hW_real (by positivity)
          (by positivity))
    _ = 0 + (ε : ℝ≥0∞) := by
        rw [mul_div_cancel₀ _ hM_pos.ne', ENNReal.ofReal_coe_nnreal, zero_add]

theorem integrable_and_integral_prodRegularHaar_mul {A B : Type*} [Group A] [Group B]
    [TopologicalSpace A] [IsTopologicalGroup A] [LocallyCompactSpace A] [T2Space A]
    [TopologicalSpace B] [IsTopologicalGroup B] [LocallyCompactSpace B] [T2Space B]
    [MeasurableSpace A] [BorelSpace A] [MeasurableSpace B] [BorelSpace B]
    [MeasurableSpace (A × B)] [BorelSpace (A × B)]
    (μA : Measure A) (μB : Measure B) [IsHaarMeasure μA] [IsHaarMeasure μB]
    {fA : A → ℂ} (hfA : Continuous fA) (hfA_int : Integrable fA μA)
    {fB : B → ℂ} (hfB : Continuous fB) (hfB_int : Integrable fB μB) :
    Integrable (fun p : A × B ↦ fA p.1 * fB p.2) (prodRegularHaar μA μB) ∧
      ∫ p : A × B, fA p.1 * fB p.2 ∂(prodRegularHaar μA μB) =
        (∫ a, fA a ∂μA) * (∫ b, fB b ∂μB) := by
  let μA_R := regularizeHaar μA
  let μB_R := regularizeHaar μB
  obtain ⟨hfA_iff, hIA_eq⟩ := integrable_iff_and_integral_eq_regularizeHaar μA hfA
  obtain ⟨hfB_iff, hIB_eq⟩ := integrable_iff_and_integral_eq_regularizeHaar μB hfB
  have hfA_R : Integrable fA μA_R := hfA_iff.mp hfA_int
  have hfB_R : Integrable fB μB_R := hfB_iff.mp hfB_int
  have hμ_eq : prodRegularHaar μA μB = prodRegularHaar μA_R μB_R :=
    (prodRegularHaar_regularizeHaar μA μB).symm
  let μ := prodRegularHaar μA_R μB_R
  have hU_finA : ∀ n : ℕ, μA_R {x : A | (1 : ℝ) / (n + 1 : ℕ) < ‖fA x‖} < ⊤ := by
    intro n
    have hUn_open : IsOpen {x : A | (1 : ℝ) / (n + 1 : ℕ) < ‖fA x‖} :=
      isOpen_lt continuous_const hfA.norm
    have h_bound : ENNReal.ofReal ((1 : ℝ) / (n + 1 : ℕ)) *
        μA_R {x : A | (1 : ℝ) / (n + 1 : ℕ) < ‖fA x‖} ≤ ∫⁻ x, ‖fA x‖ₑ ∂μA_R := by
      rw [← setLIntegral_const]
      refine (setLIntegral_mono' hUn_open.measurableSet fun x hx ↦ ?_).trans
        (setLIntegral_le_lintegral _ _)
      rw [← ofReal_norm]
      exact ENNReal.ofReal_le_ofReal (le_of_lt hx)
    have hlt := h_bound.trans_lt hfA_R.hasFiniteIntegral
    rcases eq_or_ne (μA_R {x : A | (1 : ℝ) / (n + 1 : ℕ) < ‖fA x‖}) ⊤ with ht | hn
    · rw [ht, ENNReal.mul_top (ENNReal.ofReal_pos.mpr (by positivity)).ne'] at hlt
      exact (lt_irrefl ⊤ hlt).elim
    · exact lt_top_iff_ne_top.mpr hn
  have hU_finB : ∀ n : ℕ, μB_R {x : B | (1 : ℝ) / (n + 1 : ℕ) < ‖fB x‖} < ⊤ := by
    intro n
    have hUn_open : IsOpen {x : B | (1 : ℝ) / (n + 1 : ℕ) < ‖fB x‖} :=
      isOpen_lt continuous_const hfB.norm
    have h_bound : ENNReal.ofReal ((1 : ℝ) / (n + 1 : ℕ)) *
        μB_R {x : B | (1 : ℝ) / (n + 1 : ℕ) < ‖fB x‖} ≤ ∫⁻ x, ‖fB x‖ₑ ∂μB_R := by
      rw [← setLIntegral_const]
      refine (setLIntegral_mono' hUn_open.measurableSet fun x hx ↦ ?_).trans
        (setLIntegral_le_lintegral _ _)
      rw [← ofReal_norm]
      exact ENNReal.ofReal_le_ofReal (le_of_lt hx)
    have hlt := h_bound.trans_lt hfB_R.hasFiniteIntegral
    rcases eq_or_ne (μB_R {x : B | (1 : ℝ) / (n + 1 : ℕ) < ‖fB x‖}) ⊤ with ht | hn
    · rw [ht, ENNReal.mul_top (ENNReal.ofReal_pos.mpr (by positivity)).ne'] at hlt
      exact (lt_irrefl ⊤ hlt).elim
    · exact lt_top_iff_ne_top.mpr hn
  obtain ⟨DA⟩ := exists_continuousCutoffData hfA hU_finA
  obtain ⟨DB⟩ := exists_continuousCutoffData hfB hU_finB
  let ZA := ⋃ n : ℕ, ⋂ k : ℕ, DA.U n \ DA.K n k
  let ZB := ⋃ n : ℕ, ⋂ k : ℕ, DB.U n \ DB.K n k
  have hZA_null : μA_R ZA = 0 := continuousCutoff_ae_null DA fun _ _ ↦ le_rfl
  have hZB_null : μB_R ZB = 0 := continuousCutoff_ae_null DB fun _ _ ↦ le_rfl
  let UA_tot := ⋃ n : ℕ, DA.U n
  let UB_tot := ⋃ n : ℕ, DB.U n
  have hN1 : μ (ZA ×ˢ UB_tot) = 0 := by
    rw [show ZA ×ˢ UB_tot = ⋃ n : ℕ, ZA ×ˢ DB.U n by ext p; simp [UB_tot]]
    exact measure_iUnion_null fun n ↦
      prodRegularHaar_null_prod_open μA_R μB_R hZA_null (DB.hU_open n)
        ((DB.hU_eq n).symm ▸ hU_finB n)
  have hN2 : μ (UA_tot ×ˢ ZB) = 0 := by
    rw [show UA_tot ×ˢ ZB = ⋃ n : ℕ, DA.U n ×ˢ ZB by ext p; simp [UA_tot]]
    exact measure_iUnion_null fun n ↦
      prodRegularHaar_open_prod_null μA_R μB_R (DA.hU_open n)
        ((DA.hU_eq n).symm ▸ hU_finA n) hZB_null
  have hN_null : μ ((ZA ×ˢ UB_tot) ∪ (UA_tot ×ˢ ZB)) = 0 :=
    measure_union_null hN1 hN2
  let fAm (m : ℕ) : C_c(A, ℂ) :=
    { toFun := fun a ↦ (DA.χ m a : ℂ) * fA a
      continuous_toFun := (Complex.continuous_ofReal.comp (DA.χ m).continuous).mul hfA
      hasCompactSupport' := HasCompactSupport.of_support_subset_isCompact
        (DA.χ m).hasCompactSupport fun a ha ↦ subset_tsupport _ (fun h0 ↦ ha (by simp [h0])) }
  let fBm (m : ℕ) : C_c(B, ℂ) :=
    { toFun := fun b ↦ (DB.χ m b : ℂ) * fB b
      continuous_toFun := (Complex.continuous_ofReal.comp (DB.χ m).continuous).mul hfB
      hasCompactSupport' := HasCompactSupport.of_support_subset_isCompact
        (DB.χ m).hasCompactSupport fun b hb ↦ subset_tsupport _ (fun h0 ↦ hb (by simp [h0])) }
  have hae_prod : ∀ᵐ p ∂μ, Tendsto (fun m ↦ fAm m p.1 * fBm m p.2) atTop
      (𝓝 (fA p.1 * fB p.2)) := by
    have hae_nmem : ∀ᵐ p ∂μ, p ∉ (ZA ×ˢ UB_tot) ∪ (UA_tot ×ˢ ZB) :=
      ae_iff.mpr (by simpa only [not_not, Set.ofPred_mem_eq] using hN_null)
    filter_upwards [hae_nmem] with p hpN
    by_cases hfa : fA p.1 = 0
    · simp [fAm, hfa]
    · by_cases hfb : fB p.2 = 0
      · simp [fBm, hfb]
      · obtain ⟨na, hna⟩ := exists_nat_one_div_lt (norm_pos_iff.mpr hfa)
        obtain ⟨nb, hnb⟩ := exists_nat_one_div_lt (norm_pos_iff.mpr hfb)
        have ha_mem : p.1 ∈ UA_tot := mem_iUnion.mpr ⟨na, by
          rw [DA.hU_eq na]; simpa [Nat.cast_add, Nat.cast_one] using hna⟩
        have hb_mem : p.2 ∈ UB_tot := mem_iUnion.mpr ⟨nb, by
          rw [DB.hU_eq nb]; simpa [Nat.cast_add, Nat.cast_one] using hnb⟩
        have ha_notZ : p.1 ∉ ZA := fun hz ↦ hpN (.inl ⟨hz, hb_mem⟩)
        have hb_notZ : p.2 ∉ ZB := fun hz ↦ hpN (.inr ⟨ha_mem, hz⟩)
        exact (continuousCutoff_tendsto DA ha_notZ).mul (continuousCutoff_tendsto DB hb_notZ)
  have hprod_norm_int_m (m : ℕ) :
      ∫⁻ p, ‖fAm m p.1 * fBm m p.2‖ₑ ∂μ ≤
        ENNReal.ofReal ((∫ a, ‖fA a‖ ∂μA_R) * (∫ b, ‖fB b‖ ∂μB_R)) := by
    let gAm : C_c(A, ℂ) :=
      { toFun := fun a ↦ (‖fAm m a‖ : ℂ)
        continuous_toFun := Complex.continuous_ofReal.comp (fAm m).continuous.norm
        hasCompactSupport' := HasCompactSupport.of_support_subset_isCompact
          (fAm m).hasCompactSupport fun a ha ↦ subset_tsupport _ (fun h0 ↦ ha (by simp [h0])) }
    let gBm : C_c(B, ℂ) :=
      { toFun := fun b ↦ (‖fBm m b‖ : ℂ)
        continuous_toFun := Complex.continuous_ofReal.comp (fBm m).continuous.norm
        hasCompactSupport' := HasCompactSupport.of_support_subset_isCompact
          (fBm m).hasCompactSupport fun b hb ↦ subset_tsupport _ (fun h0 ↦ hb (by simp [h0])) }
    have h_int_re :
        (∫ p, ‖fAm m p.1‖ * ‖fBm m p.2‖ ∂μ) =
          (∫ a, ‖fAm m a‖ ∂μA_R) * (∫ b, ‖fBm m b‖ ∂μB_R) := by
      have hc := integral_prodRegularHaar_ccComplex_mul μA_R μB_R gAm gBm
      have h_lhs : (∫ p, gAm p.1 * gBm p.2 ∂μ) =
          ((∫ p, ‖fAm m p.1‖ * ‖fBm m p.2‖ ∂μ : ℝ) : ℂ) := by
        simp_rw [show ∀ p : A × B, gAm p.1 * gBm p.2 = ((‖fAm m p.1‖ * ‖fBm m p.2‖ : ℝ) : ℂ) from
          fun p ↦ by simp [gAm, gBm]]
        exact integral_ofReal
      have h_rhsA : ∫ a, gAm a ∂μA_R = ((∫ a, ‖fAm m a‖ ∂μA_R : ℝ) : ℂ) := integral_ofReal
      have h_rhsB : ∫ b, gBm b ∂μB_R = ((∫ b, ‖fBm m b‖ ∂μB_R : ℝ) : ℂ) := integral_ofReal
      rw [h_lhs, h_rhsA, h_rhsB] at hc
      exact Complex.ofReal_injective (by simpa using hc)
    have hleA : ∫ a, ‖fAm m a‖ ∂μA_R ≤ ∫ a, ‖fA a‖ ∂μA_R := by
      have h_intA : Integrable (fun a ↦ ‖fAm m a‖) μA_R :=
        (fAm m).continuous.norm.integrable_of_hasCompactSupport
          (HasCompactSupport.comp_left (fAm m).hasCompactSupport norm_zero)
      refine integral_mono h_intA hfA_R.norm fun a ↦ ?_
      change ‖(DA.χ m a : ℂ) * fA a‖ ≤ ‖fA a‖
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (DA.hχ_Icc m a).1]
      exact mul_le_of_le_one_left (norm_nonneg _) (DA.hχ_Icc m a).2
    have hleB : ∫ b, ‖fBm m b‖ ∂μB_R ≤ ∫ b, ‖fB b‖ ∂μB_R := by
      have h_intB : Integrable (fun b ↦ ‖fBm m b‖) μB_R :=
        (fBm m).continuous.norm.integrable_of_hasCompactSupport
          (HasCompactSupport.comp_left (fBm m).hasCompactSupport norm_zero)
      refine integral_mono h_intB hfB_R.norm fun b ↦ ?_
      change ‖(DB.χ m b : ℂ) * fB b‖ ≤ ‖fB b‖
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (DB.hχ_Icc m b).1]
      exact mul_le_of_le_one_left (norm_nonneg _) (DB.hχ_Icc m b).2
    have h_enorm : ∀ p : A × B, ‖fAm m p.1 * fBm m p.2‖ₑ =
        ENNReal.ofReal (‖fAm m p.1‖ * ‖fBm m p.2‖) := fun p ↦ by
      rw [← ofReal_norm, norm_mul]
    simp_rw [h_enorm]
    have hint_norm_prod : Integrable (fun p : A × B ↦ ‖fAm m p.1‖ * ‖fBm m p.2‖) μ :=
      ((fAm m).continuous.norm.comp continuous_fst |>.mul
        ((fBm m).continuous.norm.comp continuous_snd)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_support_subset_isCompact
          ((fAm m).hasCompactSupport.prod (fBm m).hasCompactSupport) fun p hp ↦
            ⟨subset_tsupport _ (fun h ↦ hp (by simp [h])),
             subset_tsupport _ (fun h ↦ hp (by simp [h]))⟩)
    rw [← ofReal_integral_eq_lintegral_ofReal hint_norm_prod
      (.of_forall fun p ↦ mul_nonneg (norm_nonneg _) (norm_nonneg _)), h_int_re]
    exact ENNReal.ofReal_le_ofReal (mul_le_mul hleA hleB
      (integral_nonneg fun _ ↦ norm_nonneg _) (integral_nonneg fun _ ↦ norm_nonneg _))
  have hprod_lt_top : ∫⁻ p, ‖fA p.1 * fB p.2‖ₑ ∂μ < ⊤ := by
    calc ∫⁻ p, ‖fA p.1 * fB p.2‖ₑ ∂μ
        ≤ liminf (fun m ↦ ∫⁻ p, ‖fAm m p.1 * fBm m p.2‖ₑ ∂μ) atTop := by
          refine lintegral_liminf_le' (fun m ↦ (((fAm m).continuous.comp continuous_fst).mul
            ((fBm m).continuous.comp continuous_snd)).eNorm.aemeasurable) |>.trans_eq' ?_
          refine lintegral_congr_ae (hae_prod.mono fun p hp ↦ ?_)
          change liminf (fun m ↦ ‖fAm m p.1 * fBm m p.2‖ₑ) atTop = ‖fA p.1 * fB p.2‖ₑ
          exact ((continuous_eNorm.continuousAt.tendsto).comp hp).liminf_eq
      _ ≤ ENNReal.ofReal ((∫ a, ‖fA a‖ ∂μA_R) * (∫ b, ‖fB b‖ ∂μB_R)) :=
          liminf_le_of_le (by isBoundedDefault) fun b hb ↦ by
            obtain ⟨m, hm⟩ := hb.exists
            exact hm.trans (hprod_norm_int_m m)
      _ < ⊤ := ENNReal.ofReal_lt_top
  have hprod_int : Integrable (fun p : A × B ↦ fA p.1 * fB p.2) (prodRegularHaar μA μB) := by
    rw [hμ_eq]
    exact ⟨((hfA.comp continuous_fst).mul (hfB.comp continuous_snd)).aestronglyMeasurable,
      hprod_lt_top⟩
  refine ⟨hprod_int, ?_⟩
  have hdom_eq : ∫⁻ p : A × B, ‖‖fA p.1‖ * ‖fB p.2‖‖ₑ ∂μ =
      ∫⁻ p : A × B, ‖fA p.1 * fB p.2‖ₑ ∂μ := by
    refine lintegral_congr fun p ↦ ?_
    rw [← ofReal_norm, ← ofReal_norm]
    simp only [Real.norm_eq_abs, abs_norm, norm_mul]
  have hdom_int : Integrable (fun p : A × B ↦ ‖fA p.1‖ * ‖fB p.2‖) μ :=
    ⟨((hfA.norm.comp continuous_fst).mul (hfB.norm.comp continuous_snd)).aestronglyMeasurable,
      by change ∫⁻ p : A × B, ‖‖fA p.1‖ * ‖fB p.2‖‖ₑ ∂μ < ⊤; rw [hdom_eq]; exact hprod_lt_top⟩
  have h_aesm_prod (m : ℕ) :
      AEStronglyMeasurable (fun p : A × B ↦ fAm m p.1 * fBm m p.2) μ :=
    (((Complex.continuous_ofReal.comp (DA.χ m).continuous).mul hfA).comp continuous_fst |>.mul
      (((Complex.continuous_ofReal.comp (DB.χ m).continuous).mul hfB).comp
        continuous_snd)).aestronglyMeasurable
  have ht_prod : Tendsto (fun m ↦ ∫ p, fAm m p.1 * fBm m p.2 ∂μ) atTop
      (𝓝 (∫ p, fA p.1 * fB p.2 ∂μ)) :=
    tendsto_integral_of_dominated_convergence (fun p ↦ ‖fA p.1‖ * ‖fB p.2‖)
      h_aesm_prod hdom_int
      (fun m ↦ .of_forall fun p ↦ by
        rw [norm_mul]
        refine mul_le_mul ?_ ?_ (norm_nonneg _) (norm_nonneg _)
        · change ‖(DA.χ m p.1 : ℂ) * fA p.1‖ ≤ ‖fA p.1‖
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (DA.hχ_Icc m p.1).1]
          exact mul_le_of_le_one_left (norm_nonneg _) (DA.hχ_Icc m p.1).2
        · change ‖(DB.χ m p.2 : ℂ) * fB p.2‖ ≤ ‖fB p.2‖
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (DB.hχ_Icc m p.2).1]
          exact mul_le_of_le_one_left (norm_nonneg _) (DB.hχ_Icc m p.2).2)
      hae_prod
  have haeA : ∀ᵐ a ∂μA_R, Tendsto (fun m ↦ fAm m a) atTop (𝓝 (fA a)) := by
    have haeA0 : ∀ᵐ a ∂μA_R, a ∉ ZA :=
      ae_iff.mpr (by simpa only [not_not, Set.ofPred_mem_eq] using hZA_null)
    filter_upwards [haeA0] with a ha
    exact continuousCutoff_tendsto DA ha
  have haeB : ∀ᵐ b ∂μB_R, Tendsto (fun m ↦ fBm m b) atTop (𝓝 (fB b)) := by
    have haeB0 : ∀ᵐ b ∂μB_R, b ∉ ZB :=
      ae_iff.mpr (by simpa only [not_not, Set.ofPred_mem_eq] using hZB_null)
    filter_upwards [haeB0] with b hb
    exact continuousCutoff_tendsto DB hb
  have ht_A : Tendsto (fun m ↦ ∫ a, fAm m a ∂μA_R) atTop (𝓝 (∫ a, fA a ∂μA_R)) :=
    tendsto_integral_of_dominated_convergence (fun a ↦ ‖fA a‖)
      (fun m ↦ (fAm m).continuous.aestronglyMeasurable) hfA_R.norm
      (fun m ↦ .of_forall fun a ↦ by
        change ‖(DA.χ m a : ℂ) * fA a‖ ≤ ‖fA a‖
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (DA.hχ_Icc m a).1]
        exact mul_le_of_le_one_left (norm_nonneg _) (DA.hχ_Icc m a).2)
      haeA
  have ht_B : Tendsto (fun m ↦ ∫ b, fBm m b ∂μB_R) atTop (𝓝 (∫ b, fB b ∂μB_R)) :=
    tendsto_integral_of_dominated_convergence (fun b ↦ ‖fB b‖)
      (fun m ↦ (fBm m).continuous.aestronglyMeasurable) hfB_R.norm
      (fun m ↦ .of_forall fun b ↦ by
        change ‖(DB.χ m b : ℂ) * fB b‖ ≤ ‖fB b‖
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (DB.hχ_Icc m b).1]
        exact mul_le_of_le_one_left (norm_nonneg _) (DB.hχ_Icc m b).2)
      haeB
  have h_fac_m : (fun m ↦ ∫ p, fAm m p.1 * fBm m p.2 ∂μ) =
      fun m ↦ (∫ a, fAm m a ∂μA_R) * (∫ b, fBm m b ∂μB_R) := funext fun m ↦
    integral_prodRegularHaar_ccComplex_mul μA_R μB_R (fAm m) (fBm m)
  have ht_mul : Tendsto (fun m ↦ ∫ p, fAm m p.1 * fBm m p.2 ∂μ) atTop
      (𝓝 ((∫ a, fA a ∂μA_R) * (∫ b, fB b ∂μB_R))) := by
    rw [h_fac_m]; exact ht_A.mul ht_B
  rw [hμ_eq, tendsto_nhds_unique ht_prod ht_mul, hIA_eq, hIB_eq]

theorem lintegral_prodRegularHaar_eNorm_mul {A B : Type*} [Group A] [Group B]
    [TopologicalSpace A] [IsTopologicalGroup A] [LocallyCompactSpace A] [T2Space A]
    [TopologicalSpace B] [IsTopologicalGroup B] [LocallyCompactSpace B] [T2Space B]
    [MeasurableSpace A] [BorelSpace A] [MeasurableSpace B] [BorelSpace B]
    [MeasurableSpace (A × B)] [BorelSpace (A × B)]
    (μA : Measure A) (μB : Measure B) [IsHaarMeasure μA] [IsHaarMeasure μB]
    {fA : A → ℂ} (hfA : Continuous fA) (hfA_int : Integrable fA μA)
    {fB : B → ℂ} (hfB : Continuous fB) (hfB_int : Integrable fB μB) :
    (∫⁻ p : A × B, ‖fA p.1 * fB p.2‖ₑ ∂(prodRegularHaar μA μB)) =
      (∫⁻ a, ‖fA a‖ₑ ∂μA) * (∫⁻ b, ‖fB b‖ₑ ∂μB) := by
  have hcA : Continuous (fun a ↦ (‖fA a‖ : ℂ)) := Complex.continuous_ofReal.comp hfA.norm
  have hcB : Continuous (fun b ↦ (‖fB b‖ : ℂ)) := Complex.continuous_ofReal.comp hfB.norm
  have hintA : Integrable (fun a ↦ (‖fA a‖ : ℂ)) μA := hfA_int.norm.ofReal
  have hintB : Integrable (fun b ↦ (‖fB b‖ : ℂ)) μB := hfB_int.norm.ofReal
  obtain ⟨hprod_int, hprod_eq⟩ :=
    integrable_and_integral_prodRegularHaar_mul μA μB hcA hintA hcB hintB
  have hprod_re :
      ∫ p : A × B, ‖fA p.1‖ * ‖fB p.2‖ ∂(prodRegularHaar μA μB) =
        (∫ a, ‖fA a‖ ∂μA) * (∫ b, ‖fB b‖ ∂μB) := by
    have hL : ∫ p : A × B, (‖fA p.1‖ : ℂ) * (‖fB p.2‖ : ℂ) ∂(prodRegularHaar μA μB) =
        ((∫ p : A × B, ‖fA p.1‖ * ‖fB p.2‖ ∂(prodRegularHaar μA μB) : ℝ) : ℂ) := by
      simp_rw [← Complex.ofReal_mul]; exact integral_ofReal
    have hRA : ∫ a, (‖fA a‖ : ℂ) ∂μA = ((∫ a, ‖fA a‖ ∂μA : ℝ) : ℂ) := integral_ofReal
    have hRB : ∫ b, (‖fB b‖ : ℂ) ∂μB = ((∫ b, ‖fB b‖ ∂μB : ℝ) : ℂ) := integral_ofReal
    rw [hL, hRA, hRB] at hprod_eq
    exact Complex.ofReal_injective (by simpa [← Complex.ofReal_mul] using hprod_eq)
  have hprod_norm_fin : ∫⁻ p : A × B, ‖‖fA p.1‖ * ‖fB p.2‖‖ₑ ∂(prodRegularHaar μA μB) < ⊤ := by
    have h_eq : ∫⁻ p : A × B, ‖‖fA p.1‖ * ‖fB p.2‖‖ₑ ∂(prodRegularHaar μA μB) =
        ∫⁻ p : A × B, ‖(‖fA p.1‖ : ℂ) * (‖fB p.2‖ : ℂ)‖ₑ ∂(prodRegularHaar μA μB) := by
      refine lintegral_congr fun p ↦ ?_
      rw [← ofReal_norm, ← ofReal_norm]
      simp only [Real.norm_eq_abs, abs_norm, norm_mul, Complex.norm_real]
    exact h_eq ▸ hprod_int.hasFiniteIntegral
  have hprod_norm_int : Integrable (fun p : A × B ↦ ‖fA p.1‖ * ‖fB p.2‖)
      (prodRegularHaar μA μB) :=
    ⟨((hfA.norm.comp continuous_fst).mul (hfB.norm.comp continuous_snd)).aestronglyMeasurable,
      hprod_norm_fin⟩
  have h_eprod : (fun p : A × B ↦ ‖fA p.1 * fB p.2‖ₑ) =
      fun p ↦ ENNReal.ofReal (‖fA p.1‖ * ‖fB p.2‖) := by
    ext p; rw [← ofReal_norm, norm_mul]
  rw [h_eprod, ← ofReal_integral_eq_lintegral_ofReal hprod_norm_int
      (.of_forall fun _ ↦ mul_nonneg (norm_nonneg _) (norm_nonneg _)),
    hprod_re, ENNReal.ofReal_mul (integral_nonneg fun _ ↦ norm_nonneg _)]
  simp_rw [← ofReal_norm]
  rw [ofReal_integral_eq_lintegral_ofReal hfA_int.norm (.of_forall fun _ ↦ norm_nonneg _),
    ofReal_integral_eq_lintegral_ofReal hfB_int.norm (.of_forall fun _ ↦ norm_nonneg _)]

end ProdRegularHaar

end Papers.arxiv_2307_12007
