module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhenhe Zhang, Jun Zheng, Guchuan Zhu,
   "Power Tracking Control of Heterogeneous Populations of TCLs with Partially Measured States",
   arXiv:2310.07906 (v1), https://arxiv.org/abs/2310.07906v1, DOI:
   https://doi.org/10.1109/ACCESS.2024.3392511. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Intrinsic Moving-Interval Leibniz Rule and Spatial Flux FTC

Moving-boundary domains (`movingSlab`, `movingOpen`), continuity and intrinsic Leibniz rule for
`t ↦ ∫ x in a t..b t, φ x t` (and `[0, ∞)` specializations), and a spatial flux FTC wrapper
(`TCL_arxiv.tex`, `arXiv:2310.07906v1`, no source discrepancies).
-/

public section

namespace Papers.arxiv_2310_07906

open scoped Topology

/-! ### 1. Moving-boundary space-time domains -/

/-- The closed space-time moving-boundary slab `{(x, t) | t ∈ [t₁, t₂] ∧ a(t) ≤ x ≤ b(t)}`. -/
def movingSlab (a b : ℝ → ℝ) (t₁ t₂ : ℝ) : Set (ℝ × ℝ) :=
  {p | p.2 ∈ Set.Icc t₁ t₂ ∧ a p.2 ≤ p.1 ∧ p.1 ≤ b p.2}

/-- The open space-time moving-boundary region `{(x, t) | t ∈ (t₁, t₂) ∧ a(t) < x < b(t)}`. -/
def movingOpen (a b : ℝ → ℝ) (t₁ t₂ : ℝ) : Set (ℝ × ℝ) :=
  {p | p.2 ∈ Set.Ioo t₁ t₂ ∧ a p.2 < p.1 ∧ p.1 < b p.2}

/-- Definitional unfolding of `movingSlab`. -/
theorem movingSlab_def (a b : ℝ → ℝ) (t₁ t₂ : ℝ) :
    movingSlab a b t₁ t₂ = {p | p.2 ∈ Set.Icc t₁ t₂ ∧ a p.2 ≤ p.1 ∧ p.1 ≤ b p.2} := by rfl

/-- Definitional unfolding of `movingOpen`. -/
theorem movingOpen_def (a b : ℝ → ℝ) (t₁ t₂ : ℝ) :
    movingOpen a b t₁ t₂ = {p | p.2 ∈ Set.Ioo t₁ t₂ ∧ a p.2 < p.1 ∧ p.1 < b p.2} := by rfl

@[simp, grind =]
theorem mem_movingSlab_iff {a b : ℝ → ℝ} {t₁ t₂ : ℝ} {p : ℝ × ℝ} :
    p ∈ movingSlab a b t₁ t₂ ↔ t₁ ≤ p.2 ∧ p.2 ≤ t₂ ∧ a p.2 ≤ p.1 ∧ p.1 ≤ b p.2 := by
  simp [movingSlab_def, and_assoc]

@[simp, grind =]
theorem mem_movingOpen_iff {a b : ℝ → ℝ} {t₁ t₂ : ℝ} {p : ℝ × ℝ} :
    p ∈ movingOpen a b t₁ t₂ ↔ t₁ < p.2 ∧ p.2 < t₂ ∧ a p.2 < p.1 ∧ p.1 < b p.2 := by
  simp [movingOpen_def, and_assoc]

/-- The open moving-boundary region is contained in the closed moving-boundary slab. -/
theorem movingOpen_subset_movingSlab (a b : ℝ → ℝ) (t₁ t₂ : ℝ) :
    movingOpen a b t₁ t₂ ⊆ movingSlab a b t₁ t₂ :=
  fun _ hp ↦ ⟨⟨hp.1.1.le, hp.1.2.le⟩, hp.2.1.le, hp.2.2.le⟩

/-- For boundary curves `a` and `b` continuous on `[t₁, t₂]`, `movingSlab a b t₁ t₂` is compact
in `ℝ × ℝ`. -/
theorem isCompact_movingSlab {a b : ℝ → ℝ} {t₁ t₂ : ℝ}
    (ha : ContinuousOn a (Set.Icc t₁ t₂)) (hb : ContinuousOn b (Set.Icc t₁ t₂)) :
    IsCompact (movingSlab a b t₁ t₂) := by
  by_cases hT : t₁ ≤ t₂
  · obtain ⟨t_min, _, ht_min⟩ := isCompact_Icc.exists_isMinOn (Set.nonempty_Icc.mpr hT) ha
    obtain ⟨t_max, _, ht_max⟩ := isCompact_Icc.exists_isMaxOn (Set.nonempty_Icc.mpr hT) hb
    let K : Set (ℝ × ℝ) := Set.Icc (a t_min) (b t_max) ×ˢ Set.Icc t₁ t₂
    have hK : IsClosed K := isClosed_Icc.prod isClosed_Icc
    have ha_c : ContinuousOn (fun p : ℝ × ℝ ↦ a p.2) K :=
      ha.comp continuous_snd.continuousOn fun _ hp ↦ hp.2
    have hb_c : ContinuousOn (fun p : ℝ × ℝ ↦ b p.2) K :=
      hb.comp continuous_snd.continuousOn fun _ hp ↦ hp.2
    have heq : movingSlab a b t₁ t₂ = {p ∈ K | a p.2 ≤ p.1} ∩ {p ∈ K | p.1 ≤ b p.2} := by
      ext p; simp only [mem_movingSlab_iff, Set.mem_inter_iff, Set.mem_ofPred_eq, K,
        Set.mem_prod, Set.mem_Icc]
      refine ⟨fun ⟨ht₁, ht₂, ha_le, hb_le⟩ ↦ ?_,
        fun ⟨⟨_, ha_le⟩, ⟨⟨_, _⟩, ht₁, ht₂⟩, hb_le⟩ ↦ ⟨ht₁, ht₂, ha_le, hb_le⟩⟩
      exact ⟨⟨⟨⟨(ht_min ⟨ht₁, ht₂⟩).trans ha_le, hb_le.trans (ht_max ⟨ht₁, ht₂⟩)⟩,
        ⟨ht₁, ht₂⟩⟩, ha_le⟩, ⟨⟨⟨(ht_min ⟨ht₁, ht₂⟩).trans ha_le,
        hb_le.trans (ht_max ⟨ht₁, ht₂⟩)⟩, ⟨ht₁, ht₂⟩⟩, hb_le⟩⟩
    rw [heq]
    exact (isCompact_Icc.prod isCompact_Icc).of_isClosed_subset
      ((hK.isClosed_le ha_c continuous_fst.continuousOn).inter
        (hK.isClosed_le continuous_fst.continuousOn hb_c)) fun _ hp ↦ hp.1.1
  · have hempty : movingSlab a b t₁ t₂ = ∅ := by
      ext p; simp only [mem_movingSlab_iff, Set.mem_empty_iff_false, iff_false]
      exact fun ⟨ht₁, ht₂, _⟩ ↦ hT (ht₁.trans ht₂)
    rw [hempty]; exact isCompact_empty

/-- For boundary curves `a` and `b` continuous on `(t₁, t₂)`, `movingOpen a b t₁ t₂` is open
in `ℝ × ℝ`. -/
theorem isOpen_movingOpen {a b : ℝ → ℝ} {t₁ t₂ : ℝ}
    (ha : ContinuousOn a (Set.Ioo t₁ t₂)) (hb : ContinuousOn b (Set.Ioo t₁ t₂)) :
    IsOpen (movingOpen a b t₁ t₂) := by
  let U : Set (ℝ × ℝ) := Set.univ ×ˢ Set.Ioo t₁ t₂
  have hU : IsOpen U := isOpen_univ.prod isOpen_Ioo
  have ha_c : ContinuousOn (fun p : ℝ × ℝ ↦ a p.2) U :=
    ha.comp continuous_snd.continuousOn fun _ hp ↦ hp.2
  have hb_c : ContinuousOn (fun p : ℝ × ℝ ↦ b p.2) U :=
    hb.comp continuous_snd.continuousOn fun _ hp ↦ hp.2
  have ha_o : IsOpen (U ∩ (fun p : ℝ × ℝ ↦ p.1 - a p.2) ⁻¹' Set.Ioi 0) :=
    (continuous_fst.continuousOn.sub ha_c).isOpen_inter_preimage hU isOpen_Ioi
  have hb_o : IsOpen (U ∩ (fun p : ℝ × ℝ ↦ b p.2 - p.1) ⁻¹' Set.Ioi 0) :=
    (hb_c.sub continuous_fst.continuousOn).isOpen_inter_preimage hU isOpen_Ioi
  have heq : movingOpen a b t₁ t₂ =
      (U ∩ (fun p : ℝ × ℝ ↦ p.1 - a p.2) ⁻¹' Set.Ioi 0) ∩
        (U ∩ (fun p : ℝ × ℝ ↦ b p.2 - p.1) ⁻¹' Set.Ioi 0) := by
    ext p; simp only [mem_movingOpen_iff, Set.mem_inter_iff, Set.mem_preimage, Set.mem_Ioi,
      sub_pos, U, Set.mem_prod, Set.mem_univ, Set.mem_Ioo, true_and]; tauto
  rw [heq]; exact ha_o.inter hb_o

/-! ### 2. Slice continuity, integrability, and continuity of moving-interval integrals -/

private lemma continuousOn_slice_Icc {S : Set (ℝ × ℝ)} {f : ℝ → ℝ → ℝ}
    (hf : ContinuousOn (Function.uncurry f) S) {t u v : ℝ}
    (hmem : ∀ x ∈ Set.Icc u v, (x, t) ∈ S) : ContinuousOn (fun x ↦ f x t) (Set.Icc u v) :=
  hf.comp (continuous_id.prodMk continuous_const).continuousOn hmem

private lemma intervalIntegrable_slice_Icc {S : Set (ℝ × ℝ)} {f : ℝ → ℝ → ℝ}
    (hf : ContinuousOn (Function.uncurry f) S) {t u v : ℝ} (huv : u ≤ v)
    (hmem : ∀ x ∈ Set.Icc u v, (x, t) ∈ S) :
    IntervalIntegrable (fun x ↦ f x t) MeasureTheory.volume u v :=
  (continuousOn_slice_Icc hf hmem).intervalIntegrable_of_Icc huv

private lemma intervalIntegrable_of_continuousOn_Ioo_bounded {f : ℝ → ℝ} {u v : ℝ} (M : ℝ)
    (huv : u ≤ v) (hf_cont : ContinuousOn f (Set.Ioo u v))
    (hf_bdd : ∀ x ∈ Set.Ioo u v, |f x| ≤ M) : IntervalIntegrable f MeasureTheory.volume u v := by
  have hmeas : MeasureTheory.AEStronglyMeasurable f
      (MeasureTheory.volume.restrict (Set.Ioo u v)) :=
    hf_cont.aestronglyMeasurable measurableSet_Ioo
  have hbound : ∀ᵐ x ∂(MeasureTheory.volume.restrict (Set.Ioo u v)), ‖f x‖ ≤ M :=
    (MeasureTheory.ae_restrict_mem measurableSet_Ioo).mono fun x hx ↦ by
      simpa [Real.norm_eq_abs] using hf_bdd x hx
  exact (intervalIntegrable_iff_integrableOn_Ioo_of_le huv).mpr
    (MeasureTheory.IntegrableOn.of_bound (Real.volume_Ioo ▸ ENNReal.ofReal_lt_top)
      hmeas M hbound)

private lemma abs_integral_le_of_bound {φ : ℝ → ℝ → ℝ} {S : Set (ℝ × ℝ)} {u v t M : ℝ}
    (huv : u ≤ v) (hmem : ∀ x ∈ Set.Icc u v, (x, t) ∈ S)
    (hφ_bdd : ∀ ⦃x τ⦄, (x, τ) ∈ S → |φ x τ| ≤ M) : |∫ x in u..v, φ x t| ≤ M * (v - u) := by
  have hnorm : ∀ x ∈ Set.uIoc u v, ‖φ x t‖ ≤ M := fun x hx ↦ by
    rw [Set.uIoc_of_le huv] at hx; rw [Real.norm_eq_abs]
    exact hφ_bdd (hmem x ⟨hx.1.le, hx.2⟩)
  have hle := intervalIntegral.norm_integral_le_of_norm_le_const hnorm
  rwa [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr huv)] at hle

private lemma abs_integral_lt_fifth {φ : ℝ → ℝ → ℝ} {S : Set (ℝ × ℝ)} {u v t M ε : ℝ}
    (hM_pos : 0 < M) (huv : u ≤ v) (hgap : v - u < ε / (5 * M))
    (hmem : ∀ x ∈ Set.Icc u v, (x, t) ∈ S)
    (hφ_bdd : ∀ ⦃x τ⦄, (x, τ) ∈ S → |φ x τ| ≤ M) : |∫ x in u..v, φ x t| < ε / 5 :=
  ((abs_integral_le_of_bound huv hmem hφ_bdd).trans_lt
    (mul_lt_mul_of_pos_left hgap hM_pos)).trans_eq (by field_simp)

/-- For continuous boundary curves `a ≤ b` on `[t₁, t₂]` and `φ` continuous on
`movingSlab a b t₁ t₂`, `t ↦ ∫ x in a t..b t, φ x t` is continuous on `[t₁, t₂]`. -/
theorem continuousOn_moving_intervalIntegral {a b : ℝ → ℝ} {φ : ℝ → ℝ → ℝ} {t₁ t₂ : ℝ}
    (ha_cont : ContinuousOn a (Set.Icc t₁ t₂)) (hb_cont : ContinuousOn b (Set.Icc t₁ t₂))
    (hab : ∀ t ∈ Set.Icc t₁ t₂, a t ≤ b t)
    (hφ_cont : ContinuousOn (Function.uncurry φ) (movingSlab a b t₁ t₂)) :
    ContinuousOn (fun t ↦ ∫ x in a t..b t, φ x t) (Set.Icc t₁ t₂) := by
  intro t₀ ht₀; rw [Metric.continuousWithinAt_iff]; intro ε hε
  have hK : IsCompact (movingSlab a b t₁ t₂) := isCompact_movingSlab ha_cont hb_cont
  have h0_mem : (a t₀, t₀) ∈ movingSlab a b t₁ t₂ :=
    mem_movingSlab_iff.mpr ⟨ht₀.1, ht₀.2, le_rfl, hab t₀ ht₀⟩
  obtain ⟨p_max, _, hp_max⟩ :=
    hK.exists_isMaxOn ⟨(a t₀, t₀), h0_mem⟩ (continuous_abs.comp_continuousOn hφ_cont)
  let M : ℝ := |φ p_max.1 p_max.2| + 1
  have hM_pos : 0 < M := by positivity
  have hφ_bdd : ∀ ⦃x t⦄, (x, t) ∈ movingSlab a b t₁ t₂ → |φ x t| ≤ M :=
    fun x t hxt ↦ (hp_max hxt).trans (lt_add_one _).le
  have hmem_of : ∀ (t : ℝ), t ∈ Set.Icc t₁ t₂ → ∀ (u v : ℝ), a t ≤ u → v ≤ b t →
      ∀ x ∈ Set.Icc u v, (x, t) ∈ movingSlab a b t₁ t₂ :=
    fun t ht u v hu hv x hx ↦ mem_movingSlab_iff.mpr ⟨ht.1, ht.2, hu.trans hx.1, hx.2.trans hv⟩
  by_cases heq : a t₀ = b t₀
  · obtain ⟨δa, hδa_pos, hδa⟩ := Metric.continuousWithinAt_iff.mp (ha_cont t₀ ht₀)
      (ε / (2 * M)) (by positivity)
    obtain ⟨δb, hδb_pos, hδb⟩ := Metric.continuousWithinAt_iff.mp (hb_cont t₀ ht₀)
      (ε / (2 * M)) (by positivity)
    refine ⟨min δa δb, lt_min hδa_pos hδb_pos, fun t ht hdist ↦ ?_⟩
    simp only [lt_min_iff] at hdist
    have ha_d := hδa ht hdist.1; have hb_d := hδb ht hdist.2
    rw [Real.dist_eq] at ha_d hb_d
    have hgap : b t - a t < ε / M := by
      linarith [le_abs_self (b t - b t₀), abs_sub_comm (a t) (a t₀),
        le_abs_self (a t₀ - a t), heq, show ε / (2 * M) + ε / (2 * M) = ε / M by field_simp; ring]
    rw [Real.dist_eq, heq, intervalIntegral.integral_same, sub_zero]
    exact ((abs_integral_le_of_bound (hab t ht) (hmem_of t ht _ _ le_rfl le_rfl)
      hφ_bdd).trans_lt (mul_lt_mul_of_pos_left hgap hM_pos)).trans_eq (by field_simp)
  · have hab₀ : a t₀ < b t₀ := lt_of_le_of_ne (hab t₀ ht₀) heq
    let r : ℝ := (b t₀ - a t₀) / 3
    have hr_pos : 0 < r := by positivity
    let ε₁ : ℝ := ε / (5 * (b t₀ - a t₀ + 1))
    have hε₁_pos : 0 < ε₁ := by positivity
    obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := Metric.uniformContinuousOn_iff.mp
      (hK.uniformContinuousOn_of_continuous hφ_cont) ε₁ hε₁_pos
    have hεM : 0 < ε / (5 * M) := by positivity
    obtain ⟨δa, hδa_pos, hδa⟩ := Metric.continuousWithinAt_iff.mp (ha_cont t₀ ht₀)
      (min r (ε / (5 * M))) (lt_min hr_pos hεM)
    obtain ⟨δb, hδb_pos, hδb⟩ := Metric.continuousWithinAt_iff.mp (hb_cont t₀ ht₀)
      (min r (ε / (5 * M))) (lt_min hr_pos hεM)
    refine ⟨min δ₁ (min δa δb), lt_min hδ₁_pos (lt_min hδa_pos hδb_pos), fun t ht hdist ↦ ?_⟩
    simp only [lt_min_iff] at hdist
    have ha_lt := hδa ht hdist.2.1; have hb_lt := hδb ht hdist.2.2
    rw [Real.dist_eq, lt_min_iff] at ha_lt hb_lt
    let m : ℝ := max (a t) (a t₀); let n : ℝ := min (b t) (b t₀)
    have hma : a t ≤ m := le_max_left _ _; have hma₀ : a t₀ ≤ m := le_max_right _ _
    have hnb : n ≤ b t := min_le_left _ _; have hnb₀ : n ≤ b t₀ := min_le_right _ _
    have hmn : m ≤ n := by
      have hm_ub : m ≤ a t₀ + r := max_le (by linarith [le_abs_self (a t - a t₀)]) (by linarith)
      have hn_lb : b t₀ - r ≤ n := le_min (by linarith [neg_le_abs (b t - b t₀)]) (by linarith)
      dsimp [r] at hm_ub hn_lb; linarith
    have hsp : ∀ {τ}, τ ∈ Set.Icc t₁ t₂ → a τ ≤ m → n ≤ b τ →
        IntervalIntegrable (fun x ↦ φ x τ) MeasureTheory.volume m n ∧
        ∫ x in a τ..b τ, φ x τ =
          (∫ x in a τ..m, φ x τ) + (∫ x in m..n, φ x τ) + ∫ x in n..b τ, φ x τ := by
      intro τ hτ ham hnb_τ
      have hi1 := intervalIntegrable_slice_Icc hφ_cont ham
        (hmem_of τ hτ _ _ le_rfl (hmn.trans hnb_τ))
      have hi2 := intervalIntegrable_slice_Icc hφ_cont hmn (hmem_of τ hτ _ _ ham hnb_τ)
      have hi3 := intervalIntegrable_slice_Icc hφ_cont hnb_τ
        (hmem_of τ hτ _ _ (ham.trans hmn) le_rfl)
      exact ⟨hi2, by rw [← intervalIntegral.integral_add_adjacent_intervals (hi1.trans hi2) hi3,
        ← intervalIntegral.integral_add_adjacent_intervals hi1 hi2]⟩
    obtain ⟨hint_t2, hsp_t⟩ := hsp ht hma hnb; obtain ⟨hint_t₀2, hsp_t₀⟩ := hsp ht₀ hma₀ hnb₀
    have hdiff_eq : (∫ x in a t..b t, φ x t) - ∫ x in a t₀..b t₀, φ x t₀ =
        (∫ x in a t..m, φ x t) - (∫ x in a t₀..m, φ x t₀) +
          (∫ x in m..n, (φ x t - φ x t₀)) +
          ((∫ x in n..b t, φ x t) - ∫ x in n..b t₀, φ x t₀) := by
      rw [hsp_t, hsp_t₀, intervalIntegral.integral_sub hint_t2 hint_t₀2]; ring
    have h1 := abs_integral_lt_fifth (ε := ε) hM_pos hma
      (sub_lt_iff_lt_add'.mpr (max_lt (lt_add_of_pos_right (a t) hεM)
        (by linarith [(abs_lt.mp ha_lt.2).1])))
      (hmem_of t ht _ _ le_rfl (hmn.trans hnb)) hφ_bdd
    have h2 := abs_integral_lt_fifth (ε := ε) hM_pos hma₀
      (sub_lt_iff_lt_add'.mpr (max_lt (by linarith [(abs_lt.mp ha_lt.2).2])
        (lt_add_of_pos_right (a t₀) hεM)))
      (hmem_of t₀ ht₀ _ _ le_rfl (hmn.trans hnb₀)) hφ_bdd
    have h3 : |∫ x in m..n, (φ x t - φ x t₀)| < ε / 5 := by
      have hnorm : ∀ x ∈ Set.uIoc m n, ‖φ x t - φ x t₀‖ ≤ ε₁ := fun x hx ↦ by
        rw [Set.uIoc_of_le hmn] at hx
        exact (hδ₁ (x, t) (hmem_of t ht _ _ hma hnb x ⟨hx.1.le, hx.2⟩)
          (x, t₀) (hmem_of t₀ ht₀ _ _ hma₀ hnb₀ x ⟨hx.1.le, hx.2⟩)
          (by simpa [Prod.dist_eq] using hdist.1)).le
      have hle := intervalIntegral.norm_integral_le_of_norm_le_const hnorm
      rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hmn)] at hle
      calc |∫ x in m..n, (φ x t - φ x t₀)| ≤ ε₁ * (n - m) := hle
        _ < ε₁ * (b t₀ - a t₀ + 1) := mul_lt_mul_of_pos_left (by linarith) hε₁_pos
        _ = ε / 5 := by dsimp [ε₁]; field_simp
    have h4 := abs_integral_lt_fifth (ε := ε) hM_pos hnb
      (sub_lt_comm.mp (lt_min (sub_lt_self _ hεM) (by linarith [(abs_lt.mp hb_lt.2).2])))
      (hmem_of t ht _ _ (hma.trans hmn) le_rfl) hφ_bdd
    have h5 := abs_integral_lt_fifth (ε := ε) hM_pos hnb₀
      (sub_lt_comm.mp (lt_min (by linarith [(abs_lt.mp hb_lt.2).1]) (sub_lt_self _ hεM)))
      (hmem_of t₀ ht₀ _ _ (hma₀.trans hmn) le_rfl) hφ_bdd
    rw [Real.dist_eq, hdiff_eq]
    linarith [abs_add_le ((∫ x in a t..m, φ x t) - (∫ x in a t₀..m, φ x t₀) +
        ∫ x in m..n, (φ x t - φ x t₀)) ((∫ x in n..b t, φ x t) - ∫ x in n..b t₀, φ x t₀),
      abs_add_le ((∫ x in a t..m, φ x t) - ∫ x in a t₀..m, φ x t₀)
        (∫ x in m..n, (φ x t - φ x t₀)),
      abs_sub (∫ x in a t..m, φ x t) (∫ x in a t₀..m, φ x t₀),
      abs_sub (∫ x in n..b t, φ x t) (∫ x in n..b t₀, φ x t₀)]

/-- Half-line `[0, ∞)` specialization of `continuousOn_moving_intervalIntegral`. -/
theorem continuousOn_moving_intervalIntegral_Ici {a b : ℝ → ℝ} {φ : ℝ → ℝ → ℝ}
    (ha_cont : ContinuousOn a (Set.Ici 0)) (hb_cont : ContinuousOn b (Set.Ici 0))
    (hab : ∀ t ∈ Set.Ici (0 : ℝ), a t ≤ b t)
    (hφ_cont : ContinuousOn (Function.uncurry φ) {p | 0 ≤ p.2 ∧ a p.2 ≤ p.1 ∧ p.1 ≤ b p.2}) :
    ContinuousOn (fun t ↦ ∫ x in a t..b t, φ x t) (Set.Ici 0) := by
  intro t₀ ht₀; let T : ℝ := t₀ + 1
  have hsub_Icc : Set.Icc 0 T ⊆ Set.Ici 0 := fun _ ht ↦ ht.1
  have hwithin := continuousOn_moving_intervalIntegral (ha_cont.mono hsub_Icc)
    (hb_cont.mono hsub_Icc) (fun t ht ↦ hab t (hsub_Icc ht))
    (hφ_cont.mono fun _ hp ↦ ⟨hp.1.1, hp.2⟩) t₀ ⟨ht₀, by linarith⟩
  have hnhds : 𝓝[Set.Icc 0 T] t₀ = 𝓝[Set.Ici 0] t₀ := by
    refine le_antisymm (nhdsWithin_mono t₀ hsub_Icc) ?_
    rw [nhdsWithin_le_iff]
    exact mem_nhdsWithin.mpr ⟨Set.Iio T, isOpen_Iio, by simp [T],
      fun t ⟨ht_lt, ht_nonneg⟩ ↦ ⟨ht_nonneg, ht_lt.le⟩⟩
  rwa [ContinuousWithinAt, hnhds] at hwithin

/-! ### 3. Intrinsic two-sided moving-interval Leibniz differentiation rule -/

private lemma abs_sub_le_of_mem_uIcc {t₀ t τ : ℝ} (hτ : τ ∈ Set.uIcc t₀ t) :
    |τ - t₀| ≤ |t - t₀| := by
  rcases le_total t₀ t with h | h <;> [rw [Set.uIcc_of_le h] at hτ; rw [Set.uIcc_of_ge h] at hτ]
  · rw [abs_of_nonneg (sub_nonneg.mpr hτ.1), abs_of_nonneg (sub_nonneg.mpr h)]; linarith [hτ.2]
  · rw [abs_of_nonpos (sub_nonpos.mpr hτ.2), abs_of_nonpos (sub_nonpos.mpr h)]; linarith [hτ.1]

private lemma hasDerivAt_abs_sub_le_near {s : ℝ → ℝ} {s' t₀ : ℝ}
    (hs_diff : HasDerivAt s s' t₀) : ∀ᶠ t in 𝓝 t₀, |s t - s t₀| ≤ (|s'| + 1) * |t - t₀| := by
  filter_upwards [Asymptotics.isLittleO_iff.mp
    (by simpa [smul_eq_mul] using hasDerivAt_iff_isLittleO.mp hs_diff) zero_lt_one] with t ht
  rw [Real.norm_eq_abs, Real.norm_eq_abs, one_mul] at ht
  have htri : |s t - s t₀| ≤ |s t - s t₀ - (t - t₀) * s'| + |t - t₀| * |s'| := by
    simpa [abs_mul, sub_add_cancel] using abs_add_le (s t - s t₀ - (t - t₀) * s') ((t - t₀) * s')
  linarith

private lemma mvt_time_difference_bound {ψ ψt : ℝ → ℝ → ℝ} {t₀ t x ε : ℝ}
    (hderiv : ∀ τ ∈ Set.uIcc t₀ t, HasDerivAt (fun r ↦ ψ x r) (ψt x τ) τ)
    (hclose : ∀ τ ∈ Set.uIcc t₀ t, |ψt x τ - ψt x t₀| ≤ ε) :
    |ψ x t - ψ x t₀ - (t - t₀) * ψt x t₀| ≤ ε * |t - t₀| := by
  have h1 : ∀ τ ∈ Set.uIcc t₀ t,
      HasDerivWithinAt (fun r ↦ ψ x r - r * ψt x t₀) (ψt x τ - ψt x t₀) (Set.uIcc t₀ t) τ :=
    fun τ hτ ↦
      ((hderiv τ hτ).sub (by simpa using (hasDerivAt_id τ).mul_const (ψt x t₀))).hasDerivWithinAt
  have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le h1
    (fun τ hτ ↦ by simpa [Real.norm_eq_abs] using hclose τ hτ)
    (convex_uIcc t₀ t) Set.left_mem_uIcc Set.right_mem_uIcc
  simpa [Real.norm_eq_abs, show (ψ x t - t * ψt x t₀) - (ψ x t₀ - t₀ * ψt x t₀) =
    ψ x t - ψ x t₀ - (t - t₀) * ψt x t₀ by ring] using hmvt

private lemma abs_six_term_le {A B C D E F bound : ℝ}
    (h : |A| + |B| + |C| + |D| + |E| + |F| ≤ bound) : |A + B - C + D - E + F| ≤ bound := by
  linarith [abs_add_le (A + B - C + D - E) F, abs_sub (A + B - C + D) E,
    abs_add_le (A + B - C) D, abs_sub (A + B) C, abs_add_le A B]

private lemma boundary_strip_diff_le {b : ℝ → ℝ} {ψ ψt : ℝ → ℝ → ℝ}
    {s₁ s₂ c b₁ m_b t₀ t M : ℝ} (hsub_Icc : Set.uIcc t₀ t ⊆ Set.Ioo s₁ s₂)
    (hcb₁ : c ≤ b₁) (hm_gt : b₁ < m_b) (hm_le : ∀ τ ∈ Set.uIcc t₀ t, m_b ≤ b τ)
    (ht_slab : t ∈ Set.Icc s₁ s₂) (ht₀_slab : t₀ ∈ Set.Icc s₁ s₂)
    (hψ_cont : ContinuousOn (Function.uncurry ψ) (movingSlab (fun _ ↦ c) b s₁ s₂))
    (hψt_deriv : ∀ ⦃x τ⦄, τ ∈ Set.Ioo s₁ s₂ → c ≤ x → x < b τ →
      HasDerivAt (fun r ↦ ψ x r) (ψt x τ) τ)
    (hM_bound : ∀ ⦃x τ⦄, τ ∈ Set.Ioo s₁ s₂ → c ≤ x → x < b τ → |ψt x τ| ≤ M) :
    |∫ x in b₁..m_b, (ψ x t - ψ x t₀)| ≤ M * (m_b - b₁) * |t - t₀| := by
  let g : ℝ → ℝ := fun x ↦ |ψ x t - ψ x t₀|
  have hg_cont : ContinuousOn g (Set.Icc b₁ m_b) := continuous_abs.comp_continuousOn
    ((continuousOn_slice_Icc hψ_cont fun x hx ↦ mem_movingSlab_iff.mpr
        ⟨ht_slab.1, ht_slab.2, hcb₁.trans hx.1, hx.2.trans (hm_le t Set.right_mem_uIcc)⟩).sub
      (continuousOn_slice_Icc hψ_cont fun x hx ↦ mem_movingSlab_iff.mpr
        ⟨ht₀_slab.1, ht₀_slab.2, hcb₁.trans hx.1, hx.2.trans (hm_le t₀ Set.left_mem_uIcc)⟩))
  have hg_oo : ∀ x ∈ Set.Ioo b₁ m_b, g x ≤ M * |t - t₀| := fun x hx ↦ by
    have h1 : ∀ τ ∈ Set.uIcc t₀ t, HasDerivWithinAt (fun r ↦ ψ x r) (ψt x τ) (Set.uIcc t₀ t) τ :=
      fun τ hτ ↦ (hψt_deriv (hsub_Icc hτ) (hcb₁.trans hx.1.le)
        (hx.2.trans_le (hm_le τ hτ))).hasDerivWithinAt
    have h2 : ∀ τ ∈ Set.uIcc t₀ t, ‖ψt x τ‖ ≤ M := fun τ hτ ↦ by
      rw [Real.norm_eq_abs]; exact hM_bound (hsub_Icc hτ) (hcb₁.trans hx.1.le)
        (hx.2.trans_le (hm_le τ hτ))
    simpa [g, Real.norm_eq_abs] using Convex.norm_image_sub_le_of_norm_hasDerivWithin_le h1 h2
      (convex_uIcc t₀ t) Set.left_mem_uIcc Set.right_mem_uIcc
  have hnorm : ∀ x ∈ Set.uIoc b₁ m_b, ‖ψ x t - ψ x t₀‖ ≤ M * |t - t₀| := fun x hx ↦ by
    rw [Set.uIoc_of_le hm_gt.le] at hx; rw [Real.norm_eq_abs]
    rcases eq_or_lt_of_le hx.2 with hxm | hx_lt
    · rw [hxm]; have _ : (𝓝[Set.Ioo b₁ m_b] m_b).NeBot := mem_closure_iff_nhdsWithin_neBot.mp <|
        by rw [closure_Ioo hm_gt.ne]; exact ⟨hm_gt.le, le_rfl⟩
      exact le_of_tendsto ((hg_cont m_b ⟨hm_gt.le, le_rfl⟩).mono_left
        (nhdsWithin_mono _ Set.Ioo_subset_Icc_self)) (eventually_nhdsWithin_of_forall hg_oo)
    · exact hg_oo x ⟨hx.1, hx_lt⟩
  have hle := intervalIntegral.norm_integral_le_of_norm_le_const hnorm
  rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hm_gt.le)] at hle
  linarith [show M * |t - t₀| * (m_b - b₁) = M * (m_b - b₁) * |t - t₀| by ring]

private lemma moving_right_diff_split {b : ℝ → ℝ} {ψ ψt : ℝ → ℝ → ℝ}
    {s₁ s₂ c b₁ m_b t₀ t b' : ℝ}
    (ht_slab : t ∈ Set.Icc s₁ s₂) (ht₀_slab : t₀ ∈ Set.Icc s₁ s₂)
    (hcb₁ : c ≤ b₁) (hm_gt : b₁ ≤ m_b) (hm_le_t : m_b ≤ b t) (hm_le_t₀ : m_b ≤ b t₀)
    (hψ_cont : ContinuousOn (Function.uncurry ψ) (movingSlab (fun _ ↦ c) b s₁ s₂))
    (hint_ψt : IntervalIntegrable (fun x ↦ ψt x t₀) MeasureTheory.volume c (b t₀)) :
    (∫ x in c..(b t), ψ x t) - (∫ x in c..(b t₀), ψ x t₀) -
        (t - t₀) • (b' * ψ (b t₀) t₀ + ∫ x in c..(b t₀), ψt x t₀) =
      (∫ x in c..b₁, (ψ x t - ψ x t₀ - (t - t₀) * ψt x t₀)) +
        (∫ x in b₁..m_b, (ψ x t - ψ x t₀)) - (t - t₀) * (∫ x in b₁..(b t₀), ψt x t₀) +
        (∫ x in m_b..(b t), (ψ x t - ψ (b t₀) t₀)) -
        (∫ x in m_b..(b t₀), (ψ x t₀ - ψ (b t₀) t₀)) +
        (b t - b t₀ - (t - t₀) * b') * ψ (b t₀) t₀ := by
  have hi_of : ∀ {τ}, τ ∈ Set.Icc s₁ s₂ → m_b ≤ b τ →
      IntervalIntegrable (fun x ↦ ψ x τ) MeasureTheory.volume c b₁ ∧
      IntervalIntegrable (fun x ↦ ψ x τ) MeasureTheory.volume b₁ m_b ∧
      IntervalIntegrable (fun x ↦ ψ x τ) MeasureTheory.volume m_b (b τ) ∧
      ∫ x in c..(b τ), ψ x τ =
        (∫ x in c..b₁, ψ x τ) + (∫ x in b₁..m_b, ψ x τ) + ∫ x in m_b..(b τ), ψ x τ := by
    intro τ hτ hm_le
    have hmem : ∀ x ∈ Set.Icc c (b τ), (x, τ) ∈ movingSlab (fun _ ↦ c) b s₁ s₂ :=
      fun x hx ↦ mem_movingSlab_iff.mpr ⟨hτ.1, hτ.2, hx.1, hx.2⟩
    have hi1 := intervalIntegrable_slice_Icc hψ_cont hcb₁
      fun x hx ↦ hmem x ⟨hx.1, hx.2.trans (hm_gt.trans hm_le)⟩
    have hi2 := intervalIntegrable_slice_Icc hψ_cont hm_gt
      fun x hx ↦ hmem x ⟨hcb₁.trans hx.1, hx.2.trans hm_le⟩
    have hi3 := intervalIntegrable_slice_Icc hψ_cont hm_le
      fun x hx ↦ hmem x ⟨(hcb₁.trans hm_gt).trans hx.1, hx.2⟩
    exact ⟨hi1, hi2, hi3, by rw [← intervalIntegral.integral_add_adjacent_intervals
      (hi1.trans hi2) hi3, ← intervalIntegral.integral_add_adjacent_intervals hi1 hi2]⟩
  obtain ⟨hint_t1, hint_t2, hint_t3, hsplit_t⟩ := hi_of ht_slab hm_le_t
  obtain ⟨hint_t₀1, hint_t₀2, hint_t₀3, hsplit_t₀⟩ := hi_of ht₀_slab hm_le_t₀
  have hb₁_mem : b₁ ∈ Set.uIcc c (b t₀) := Set.mem_uIcc_of_le hcb₁ (hm_gt.trans hm_le_t₀)
  have hint_ψt1 := hint_ψt.mono_set (Set.uIcc_subset_uIcc_left hb₁_mem)
  have hint_ψt2 := hint_ψt.mono_set (Set.uIcc_subset_uIcc_right hb₁_mem)
  rw [hsplit_t, hsplit_t₀, ← intervalIntegral.integral_add_adjacent_intervals hint_ψt1 hint_ψt2,
    smul_eq_mul, intervalIntegral.integral_sub (hint_t1.sub hint_t₀1)
      (hint_ψt1.const_mul (t - t₀)), intervalIntegral.integral_sub hint_t1 hint_t₀1,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_sub hint_t2 hint_t₀2,
    intervalIntegral.integral_sub hint_t3 intervalIntegrable_const,
    intervalIntegral.integral_sub hint_t₀3 intervalIntegrable_const,
    intervalIntegral.integral_const, intervalIntegral.integral_const, smul_eq_mul, smul_eq_mul]
  ring

private lemma hasDerivAt_const_to_moving_intervalIntegral {c s₁ s₂ t₀ b' : ℝ}
    {b : ℝ → ℝ} {ψ ψt : ℝ → ℝ → ℝ} (ht₀ : t₀ ∈ Set.Ioo s₁ s₂)
    (hb_cont : ContinuousOn b (Set.Icc s₁ s₂)) (hb_lt : ∀ t ∈ Set.Icc s₁ s₂, c < b t)
    (hb_deriv : HasDerivAt b b' t₀)
    (hψ_cont : ContinuousOn (Function.uncurry ψ) (movingSlab (fun _ ↦ c) b s₁ s₂))
    (hψt_cont : ContinuousOn (Function.uncurry ψt)
      {p | p.2 ∈ Set.Ioo s₁ s₂ ∧ c ≤ p.1 ∧ p.1 < b p.2})
    (hψt_deriv : ∀ ⦃x t⦄, t ∈ Set.Ioo s₁ s₂ → c ≤ x → x < b t →
      HasDerivAt (fun τ ↦ ψ x τ) (ψt x t) t)
    (hψt_bdd : ∃ M : ℝ, ∀ ⦃x t⦄, t ∈ Set.Ioo s₁ s₂ → c ≤ x → x < b t → |ψt x t| ≤ M) :
    IntervalIntegrable (fun x ↦ ψt x t₀) MeasureTheory.volume c (b t₀) ∧
      HasDerivAt (fun t ↦ ∫ x in c..(b t), ψ x t)
        (b' * ψ (b t₀) t₀ + ∫ x in c..(b t₀), ψt x t₀) t₀ := by
  classical
  obtain ⟨M_raw, hM_raw⟩ := hψt_bdd
  let M : ℝ := max M_raw 1
  have hM_pos : 0 < M := by positivity
  have hM_bound : ∀ ⦃x t⦄, t ∈ Set.Ioo s₁ s₂ → c ≤ x → x < b t → |ψt x t| ≤ M :=
    fun x t ht hcx hxb ↦ (hM_raw ht hcx hxb).trans (le_max_left _ _)
  have ht₀_slab : t₀ ∈ Set.Icc s₁ s₂ := ⟨ht₀.1.le, ht₀.2.le⟩
  have hcb₀ : c < b t₀ := hb_lt t₀ ht₀_slab
  have hint_ψt : IntervalIntegrable (fun x ↦ ψt x t₀) MeasureTheory.volume c (b t₀) :=
    intervalIntegrable_of_continuousOn_Ioo_bounded M hcb₀.le
      (hψt_cont.comp (continuous_id.prodMk continuous_const).continuousOn
        fun x hx ↦ ⟨ht₀, hx.1.le, hx.2⟩) (fun x hx ↦ hM_bound ht₀ hx.1.le hx.2)
  refine ⟨hint_ψt, ?_⟩
  have hψ_uc := Metric.uniformContinuousOn_iff.mp <|
    (isCompact_movingSlab continuousOn_const hb_cont).uniformContinuousOn_of_continuous hψ_cont
  let L : ℝ := |b'| + 1
  let B₀ : ℝ := |ψ (b t₀) t₀| + 1
  have hL_pos : 0 < L := by positivity
  have hB₀_pos : 0 < B₀ := by positivity
  obtain ⟨r_b, hr_b_pos, hr_b⟩ :=
    Metric.eventually_nhds_iff.mp (hasDerivAt_abs_sub_le_near hb_deriv)
  rw [hasDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro ε hε
  let η : ℝ := min ((b t₀ - c) / 2) (ε / (11 * M)); have hη_pos : 0 < η := by positivity
  let b₁ : ℝ := b t₀ - η; have hb₁_lt : b₁ < b t₀ := by linarith
  have hcb₁ : c < b₁ := by have h1 : η ≤ (b t₀ - c) / 2 := min_le_left _ _; linarith
  have hη_err : 2 * M * η < ε / 5 :=
    (mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)).trans_lt
      (by rw [show 2 * M * (ε / (11 * M)) = (2 / 11) * ε by field_simp]; linarith)
  obtain ⟨r₀, hr₀_pos, hr₀⟩ := Metric.mem_nhds_iff.mp (Ioo_mem_nhds ht₀.1 ht₀.2)
  obtain ⟨r₁, hr₁_pos, hr₁⟩ := Metric.continuousAt_iff.mp
    (hb_cont.continuousAt (Icc_mem_nhds ht₀.1 ht₀.2)) (η / 2) (by positivity)
  let δ₀ : ℝ := min (r₀ / 2) (r₁ / 2); have hδ₀_pos : 0 < δ₀ := by positivity
  have hδ₀_sub : Set.Icc (t₀ - δ₀) (t₀ + δ₀) ⊆ Set.Ioo s₁ s₂ := fun τ hτ ↦ hr₀ <| by
    have h1 : δ₀ ≤ r₀ / 2 := min_le_left _ _; rw [Metric.mem_ball, Real.dist_eq]
    exact abs_lt.mpr ⟨by linarith [hτ.1, h1], by linarith [hτ.2, h1]⟩
  have hb₁_lt_b : ∀ τ ∈ Set.Icc (t₀ - δ₀) (t₀ + δ₀), b₁ < b τ := fun τ hτ ↦ by
    have h1 : δ₀ ≤ r₁ / 2 := min_le_right _ _
    have hdist : dist τ t₀ < r₁ := by
      rw [Real.dist_eq]; exact abs_lt.mpr ⟨by linarith [hτ.1, h1], by linarith [hτ.2, h1]⟩
    have hlt := hr₁ hdist; rw [Real.dist_eq] at hlt; linarith [neg_le_abs (b τ - b t₀)]
  let ε₁ : ℝ := ε / (5 * (b₁ - c + 1))
  let ε₂ : ℝ := ε / (5 * (2 * L + 1)); have hε₂_pos : 0 < ε₂ := by positivity
  let ε₃ : ℝ := ε / (5 * B₀)
  have hK_uc_cont :
      ContinuousOn (Function.uncurry ψt) (Set.Icc c b₁ ×ˢ Set.Icc (t₀ - δ₀) (t₀ + δ₀)) :=
    hψt_cont.mono fun p hp ↦ ⟨hδ₀_sub hp.2, hp.1.1, hp.1.2.trans_lt (hb₁_lt_b _ hp.2)⟩
  obtain ⟨δ_uc, hδ_uc_pos, hδ_uc⟩ := Metric.uniformContinuousOn_iff.mp
    ((isCompact_Icc.prod isCompact_Icc).uniformContinuousOn_of_continuous hK_uc_cont)
    ε₁ (by positivity)
  obtain ⟨δ_ψ, hδ_ψ_pos, hδ_ψ⟩ := hψ_uc ε₂ hε₂_pos
  obtain ⟨r_deriv, hr_deriv_pos, hr_deriv⟩ := Metric.eventually_nhds_iff.mp <|
    Asymptotics.isLittleO_iff.mp
      (by simpa [smul_eq_mul] using hasDerivAt_iff_isLittleO.mp hb_deriv)
      (by positivity : 0 < ε₃)
  let δ : ℝ := min (min δ₀ r_b) (min δ_uc (min (δ_ψ / (L + 1)) r_deriv))
  refine Metric.eventually_nhds_iff.mpr ⟨δ, by positivity, fun t ht_dist ↦ ?_⟩
  rw [Real.dist_eq] at ht_dist; simp only [δ, lt_min_iff] at ht_dist
  rcases ht_dist with ⟨⟨ht_δ₀, ht_rb⟩, ht_uc, ht_ψ, ht_deriv⟩
  have hsub_uIcc_Icc : Set.uIcc t₀ t ⊆ Set.Icc (t₀ - δ₀) (t₀ + δ₀) := fun τ hτ ↦
    ⟨by linarith [(abs_sub_le_of_mem_uIcc hτ).trans_lt ht_δ₀, neg_le_abs (τ - t₀)],
     by linarith [(abs_sub_le_of_mem_uIcc hτ).trans_lt ht_δ₀, le_abs_self (τ - t₀)]⟩
  obtain ⟨τ_min, hτ_min_mem, hτ_min⟩ := isCompact_uIcc.exists_isMinOn ⟨t₀, Set.left_mem_uIcc⟩
    (hb_cont.mono fun _ hτ ↦ Set.Ioo_subset_Icc_self (hδ₀_sub (hsub_uIcc_Icc hτ)))
  let m_b : ℝ := b τ_min
  have hm_gt : b₁ < m_b := hb₁_lt_b τ_min (hsub_uIcc_Icc hτ_min_mem)
  have hm_le : ∀ τ ∈ Set.uIcc t₀ t, m_b ≤ b τ := fun τ hτ ↦ hτ_min hτ
  have hm_le_t₀ := hm_le t₀ Set.left_mem_uIcc; have hm_le_t := hm_le t Set.right_mem_uIcc
  have ht_slab := Set.Ioo_subset_Icc_self (hδ₀_sub (hsub_uIcc_Icc Set.right_mem_uIcc))
  have hm_t₀_bound : b t₀ - m_b ≤ L * |t - t₀| := by
    have h1 := hr_b (by simpa [Real.dist_eq] using
      (abs_sub_le_of_mem_uIcc hτ_min_mem).trans_lt ht_rb)
    calc b t₀ - m_b ≤ |b τ_min - b t₀| := by rw [abs_sub_comm]; exact le_abs_self _
      _ ≤ L * |t - t₀| := h1.trans
          (mul_le_mul_of_nonneg_left (abs_sub_le_of_mem_uIcc hτ_min_mem) hL_pos.le)
  have ht_t₀_bound : |b t - b t₀| ≤ L * |t - t₀| := hr_b (by simpa [Real.dist_eq] using ht_rb)
  have hm_t_bound : b t - m_b ≤ 2 * L * |t - t₀| := by linarith [le_abs_self (b t - b t₀)]
  have hdiff_eq := moving_right_diff_split ht_slab ht₀_slab hcb₁.le hm_gt.le hm_le_t hm_le_t₀
    hψ_cont hint_ψt (b' := b')
  have hterm1 : |∫ x in c..b₁, (ψ x t - ψ x t₀ - (t - t₀) * ψt x t₀)| ≤ (ε / 5) * |t - t₀| := by
    have hnorm : ∀ x ∈ Set.uIoc c b₁, ‖ψ x t - ψ x t₀ - (t - t₀) * ψt x t₀‖ ≤ ε₁ * |t - t₀| := by
      intro x hx; rw [Set.uIoc_of_le hcb₁.le] at hx; rw [Real.norm_eq_abs]
      refine mvt_time_difference_bound
        (fun τ hτ ↦ hψt_deriv (hδ₀_sub (hsub_uIcc_Icc hτ)) hx.1.le
          (hx.2.trans_lt (hb₁_lt_b τ (hsub_uIcc_Icc hτ)))) (fun τ hτ ↦
        (hδ_uc (x, τ) ⟨⟨hx.1.le, hx.2⟩, hsub_uIcc_Icc hτ⟩ (x, t₀)
          ⟨⟨hx.1.le, hx.2⟩, by linarith, by linarith⟩
          (by simpa [Prod.dist_eq, Real.dist_eq] using
            (abs_sub_le_of_mem_uIcc hτ).trans_lt ht_uc)).le)
    have hle := intervalIntegral.norm_integral_le_of_norm_le_const hnorm
    rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hcb₁.le)] at hle
    calc |∫ x in c..b₁, (ψ x t - ψ x t₀ - (t - t₀) * ψt x t₀)| ≤ ε₁ * |t - t₀| * (b₁ - c) := hle
      _ ≤ ε₁ * |t - t₀| * (b₁ - c + 1) := by gcongr; linarith
      _ = (ε / 5) * |t - t₀| := by dsimp [ε₁]; field_simp
  have hterm2 : |∫ x in b₁..m_b, (ψ x t - ψ x t₀)| ≤ M * η * |t - t₀| :=
    (boundary_strip_diff_le (fun _ hτ ↦ hδ₀_sub (hsub_uIcc_Icc hτ)) hcb₁.le hm_gt hm_le
      ht_slab ht₀_slab hψ_cont hψt_deriv hM_bound).trans (by gcongr; linarith)
  have hterm3 : |(t - t₀) * ∫ x in b₁..(b t₀), ψt x t₀| ≤ M * η * |t - t₀| := by
    have hnorm_set : |∫ x in Set.Ioo b₁ (b t₀), ψt x t₀| ≤ M * (b t₀ - b₁) := by
      have h1 : ∀ x ∈ Set.Ioo b₁ (b t₀), ‖ψt x t₀‖ ≤ M := fun x hx ↦ by
        rw [Real.norm_eq_abs]; exact hM_bound ht₀ (hcb₁.le.trans hx.1.le) hx.2
      have hle := MeasureTheory.norm_setIntegral_le_of_norm_le_const
        (Real.volume_Ioo ▸ ENNReal.ofReal_lt_top) h1
      rwa [Real.norm_eq_abs, Real.volume_real_Ioo, max_eq_left (sub_nonneg.mpr hb₁_lt.le)] at hle
    rw [abs_mul, intervalIntegral.integral_of_le hb₁_lt.le,
      MeasureTheory.integral_Ioc_eq_integral_Ioo]
    exact (mul_le_mul_of_nonneg_left hnorm_set (abs_nonneg _)).trans_eq (by dsimp [b₁]; ring)
  let C₀ : ℝ := ψ (b t₀) t₀
  have hterm4_of : ∀ {τ}, τ ∈ Set.Icc s₁ s₂ → |b τ - b t₀| ≤ L * |t - t₀| →
      |τ - t₀| ≤ |t - t₀| → m_b ≤ b τ → b τ - m_b ≤ 2 * L * |t - t₀| →
      |∫ x in m_b..(b τ), (ψ x τ - C₀)| ≤ (ε / 5) * |t - t₀| := by
    intro τ hτ_s hbτ hτ_d hm_τ hgap_τ
    have hnorm : ∀ x ∈ Set.uIoc m_b (b τ), ‖ψ x τ - C₀‖ ≤ ε₂ := fun x hx ↦ by
      rw [Set.uIoc_of_le hm_τ] at hx; rw [Real.norm_eq_abs]
      have hL_lt : L * |t - t₀| < δ_ψ := by
        nlinarith [abs_nonneg (t - t₀), (lt_div_iff₀ (by positivity)).mp ht_ψ]
      have hdist_p : dist (x, τ) (b t₀, t₀) < δ_ψ := by
        rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]
        exact max_lt ((abs_le.mpr ⟨by linarith [hx.1],
            by linarith [hx.2, le_abs_self (b τ - b t₀)]⟩).trans_lt hL_lt)
          ((hτ_d.trans (le_mul_of_one_le_left (abs_nonneg _)
            (by dsimp [L]; linarith [abs_nonneg b']))).trans_lt hL_lt)
      exact (hδ_ψ (x, τ) (mem_movingSlab_iff.mpr
          ⟨hτ_s.1, hτ_s.2, (hcb₁.le.trans hm_gt.le).trans hx.1.le, hx.2⟩)
        (b t₀, t₀) (mem_movingSlab_iff.mpr ⟨ht₀_slab.1, ht₀_slab.2, hcb₀.le, le_rfl⟩) hdist_p).le
    have hle := intervalIntegral.norm_integral_le_of_norm_le_const hnorm
    rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hm_τ)] at hle
    calc |∫ x in m_b..(b τ), (ψ x τ - C₀)| ≤ ε₂ * (b τ - m_b) := hle
      _ ≤ ε₂ * ((2 * L + 1) * |t - t₀|) := mul_le_mul_of_nonneg_left
          (hgap_τ.trans (mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _))) hε₂_pos.le
      _ = (ε / 5) * |t - t₀| := by dsimp [ε₂]; field_simp
  have hterm4a := hterm4_of ht_slab ht_t₀_bound le_rfl hm_le_t hm_t_bound
  have hterm4b := hterm4_of ht₀_slab (by simp only [sub_self, abs_zero]; positivity)
    (by simp only [sub_self, abs_zero, abs_nonneg]) hm_le_t₀
    (hm_t₀_bound.trans (mul_le_mul_of_nonneg_right (by linarith [hL_pos]) (abs_nonneg _)))
  have hterm4c : |(b t - b t₀ - (t - t₀) * b') * C₀| ≤ (ε / 5) * |t - t₀| := by
    have h1 := hr_deriv (by simpa [Real.dist_eq] using ht_deriv)
    rw [Real.norm_eq_abs, Real.norm_eq_abs] at h1; rw [abs_mul]
    calc |b t - b t₀ - (t - t₀) * b'| * |C₀| ≤ (ε₃ * |t - t₀|) * B₀ := by
          gcongr; dsimp [B₀]; linarith
      _ = (ε / 5) * |t - t₀| := by dsimp [ε₃]; field_simp [hB₀_pos.ne']
  rw [Real.norm_eq_abs, Real.norm_eq_abs, hdiff_eq]
  exact abs_six_term_le <| by linarith [mul_le_mul_of_nonneg_right hη_err.le (abs_nonneg (t - t₀))]

/-- Intrinsic moving-interval Leibniz differentiation rule on `[a(t), b(t)]` (requiring no
external extension of `φ`, only local boundedness of `φt` on `movingOpen a b t₁ t₂`). -/
theorem hasDerivAt_moving_intervalIntegral {a b : ℝ → ℝ} {φ φt : ℝ → ℝ → ℝ}
    {t₁ t₂ t₀ a' b' : ℝ} (ht₀ : t₀ ∈ Set.Ioo t₁ t₂)
    (ha_cont : ContinuousOn a (Set.Icc t₁ t₂)) (hb_cont : ContinuousOn b (Set.Icc t₁ t₂))
    (hab : ∀ t ∈ Set.Icc t₁ t₂, a t < b t)
    (ha_deriv : HasDerivAt a a' t₀) (hb_deriv : HasDerivAt b b' t₀)
    (hφ_cont : ContinuousOn (Function.uncurry φ) (movingSlab a b t₁ t₂))
    (hφt_cont : ContinuousOn (Function.uncurry φt) (movingOpen a b t₁ t₂))
    (hφt_deriv : ∀ ⦃x t⦄, (x, t) ∈ movingOpen a b t₁ t₂ →
      HasDerivAt (fun τ ↦ φ x τ) (φt x t) t)
    (hφt_bdd : ∃ δ > (0 : ℝ), ∃ M : ℝ, Set.Icc (t₀ - δ) (t₀ + δ) ⊆ Set.Ioo t₁ t₂ ∧
      ∀ ⦃x t⦄, (x, t) ∈ movingOpen a b t₁ t₂ → t ∈ Set.Icc (t₀ - δ) (t₀ + δ) → |φt x t| ≤ M) :
    IntervalIntegrable (fun x ↦ φt x t₀) MeasureTheory.volume (a t₀) (b t₀) ∧
      HasDerivAt (fun t ↦ ∫ x in a t..b t, φ x t)
        (b' * φ (b t₀) t₀ - a' * φ (a t₀) t₀ + ∫ x in a t₀..b t₀, φt x t₀) t₀ := by
  obtain ⟨δ₀, hδ₀_pos, M, hδ₀_sub, hM_bdd⟩ := hφt_bdd
  have ht₀_slab : t₀ ∈ Set.Icc t₁ t₂ := ⟨ht₀.1.le, ht₀.2.le⟩
  let c : ℝ := (a t₀ + b t₀) / 2
  have hac₀ : a t₀ < c := by dsimp [c]; linarith [hab t₀ ht₀_slab]
  have hcb₀ : c < b t₀ := by dsimp [c]; linarith [hab t₀ ht₀_slab]
  obtain ⟨δa, hδa_pos, hδa⟩ := Metric.continuousAt_iff.mp
    (ha_cont.continuousAt (Icc_mem_nhds ht₀.1 ht₀.2)) ((c - a t₀) / 2) (by positivity)
  obtain ⟨δb, hδb_pos, hδb⟩ := Metric.continuousAt_iff.mp
    (hb_cont.continuousAt (Icc_mem_nhds ht₀.1 ht₀.2)) ((b t₀ - c) / 2) (by positivity)
  let δ : ℝ := min δ₀ (min (δa / 2) (δb / 2))
  have hδ_pos : 0 < δ := by positivity
  let s₁ : ℝ := t₀ - δ; let s₂ : ℝ := t₀ + δ
  have ht₀_s : t₀ ∈ Set.Ioo s₁ s₂ := ⟨by linarith, by linarith⟩
  have hsub_δ₀ : Set.Icc s₁ s₂ ⊆ Set.Icc (t₀ - δ₀) (t₀ + δ₀) :=
    have h1 : δ ≤ δ₀ := min_le_left _ _
    fun _ ht ↦ ⟨by linarith [ht.1, h1], by linarith [ht.2, h1]⟩
  have hsub_Ioo : Set.Icc s₁ s₂ ⊆ Set.Ioo t₁ t₂ := fun _ ht ↦ hδ₀_sub (hsub_δ₀ ht)
  have hsub_Icc : Set.Icc s₁ s₂ ⊆ Set.Icc t₁ t₂ :=
    fun _ ht ↦ ⟨(hsub_Ioo ht).1.le, (hsub_Ioo ht).2.le⟩
  have ha_lt_c : ∀ t ∈ Set.Icc s₁ s₂, a t < c := fun t ht ↦ by
    have hle : δ ≤ δa / 2 := (min_le_right _ _).trans (min_le_left _ _)
    have hdist : dist t t₀ < δa := by
      rw [Real.dist_eq]; exact abs_lt.mpr ⟨by linarith [ht.1, hle], by linarith [ht.2, hle]⟩
    have hlt := hδa hdist; rw [Real.dist_eq] at hlt; linarith [le_abs_self (a t - a t₀)]
  have hc_lt_b : ∀ t ∈ Set.Icc s₁ s₂, c < b t := fun t ht ↦ by
    have hle : δ ≤ δb / 2 := (min_le_right _ _).trans (min_le_right _ _)
    have hdist : dist t t₀ < δb := by
      rw [Real.dist_eq]; exact abs_lt.mpr ⟨by linarith [ht.1, hle], by linarith [ht.2, hle]⟩
    have hlt := hδb hdist; rw [Real.dist_eq] at hlt; linarith [neg_le_abs (b t - b t₀)]
  have hmem_R : ∀ ⦃x t⦄, t ∈ Set.Ioo s₁ s₂ → c ≤ x → x < b t →
      (x, t) ∈ movingOpen a b t₁ t₂ := fun x t ht hcx hxb ↦
    mem_movingOpen_iff.mpr ⟨(hsub_Ioo ⟨ht.1.le, ht.2.le⟩).1, (hsub_Ioo ⟨ht.1.le, ht.2.le⟩).2,
      (ha_lt_c t ⟨ht.1.le, ht.2.le⟩).trans_le hcx, hxb⟩
  have hR := hasDerivAt_const_to_moving_intervalIntegral (c := c) ht₀_s
    (hb_cont.mono hsub_Icc) hc_lt_b hb_deriv
    (hφ_cont.mono fun p hp ↦ mem_movingSlab_iff.mpr ⟨(hsub_Icc hp.1).1, (hsub_Icc hp.1).2,
      (ha_lt_c p.2 hp.1).le.trans hp.2.1, hp.2.2⟩)
    (hφt_cont.mono fun (p : ℝ × ℝ) hp ↦ hmem_R hp.1 hp.2.1 hp.2.2)
    (fun _ _ ht hcx hxb ↦ hφt_deriv (hmem_R ht hcx hxb))
    ⟨M, fun _ _ ht hcx hxb ↦ hM_bdd (hmem_R ht hcx hxb) (hsub_δ₀ ⟨ht.1.le, ht.2.le⟩)⟩
  have hmem_L : ∀ ⦃y t⦄, t ∈ Set.Ioo s₁ s₂ → -c ≤ y → y < -a t →
      (-y, t) ∈ movingOpen a b t₁ t₂ := fun y t ht hcy hya ↦
    mem_movingOpen_iff.mpr ⟨(hsub_Ioo ⟨ht.1.le, ht.2.le⟩).1, (hsub_Ioo ⟨ht.1.le, ht.2.le⟩).2,
      lt_neg.mp hya, (neg_le.mp hcy).trans_lt (hc_lt_b t ⟨ht.1.le, ht.2.le⟩)⟩
  have hL_raw := hasDerivAt_const_to_moving_intervalIntegral (c := -c) (b := fun t ↦ -a t)
    (ψ := fun y t ↦ φ (-y) t) (ψt := fun y t ↦ φt (-y) t) ht₀_s
    (ha_cont.neg.mono hsub_Icc) (fun t ht ↦ neg_lt_neg (ha_lt_c t ht)) ha_deriv.neg
    (hφ_cont.comp (continuous_fst.neg.prodMk continuous_snd).continuousOn fun p hp ↦
      mem_movingSlab_iff.mpr ⟨(hsub_Icc hp.1).1, (hsub_Icc hp.1).2,
        le_neg.mp hp.2.2, (neg_le.mp hp.2.1).trans (hc_lt_b p.2 hp.1).le⟩)
    (hφt_cont.comp (continuous_fst.neg.prodMk continuous_snd).continuousOn fun (p : ℝ × ℝ) hp ↦
      hmem_L hp.1 hp.2.1 hp.2.2)
    (fun _ _ ht hcy hya ↦ hφt_deriv (hmem_L ht hcy hya))
    ⟨M, fun _ _ ht hcy hya ↦ hM_bdd (hmem_L ht hcy hya) (hsub_δ₀ ⟨ht.1.le, ht.2.le⟩)⟩
  have hint_L : IntervalIntegrable (fun x ↦ φt x t₀) MeasureTheory.volume (a t₀) c :=
    (IntervalIntegrable.iff_comp_neg (a := a t₀) (b := c) (f := fun x ↦ φt x t₀)).mpr
      hL_raw.1.symm
  refine ⟨hint_L.trans hR.1, ?_⟩
  have hderiv_L : HasDerivAt (fun t ↦ ∫ x in a t..c, φ x t)
      (-a' * φ (a t₀) t₀ + ∫ x in a t₀..c, φt x t₀) t₀ := by
    have hfun : (fun t ↦ ∫ y in (-c)..(-a t), φ (-y) t) = fun t ↦ ∫ x in a t..c, φ x t := by
      ext t; simpa using intervalIntegral.integral_comp_neg (fun x ↦ φ x t) (a := -c) (b := -a t)
    have hval : ∫ y in (-c)..(-a t₀), φt (-y) t₀ = ∫ x in a t₀..c, φt x t₀ := by
      simpa using intervalIntegral.integral_comp_neg (fun x ↦ φt x t₀) (a := -c) (b := -a t₀)
    simpa [hfun, hval] using hL_raw.2
  have hsum : HasDerivAt (fun t ↦ (∫ x in a t..c, φ x t) + ∫ x in c..(b t), φ x t)
      (b' * φ (b t₀) t₀ - a' * φ (a t₀) t₀ + ∫ x in a t₀..b t₀, φt x t₀) t₀ := by
    convert hderiv_L.add hR.2 using 1
    linarith [intervalIntegral.integral_add_adjacent_intervals hint_L hR.1]
  refine hsum.congr_of_eventuallyEq ?_
  filter_upwards [Ioo_mem_nhds ht₀_s.1 ht₀_s.2] with t ht
  have ht_Icc : t ∈ Set.Icc s₁ s₂ := ⟨ht.1.le, ht.2.le⟩
  have hmem_t : ∀ x ∈ Set.Icc (a t) (b t), (x, t) ∈ movingSlab a b t₁ t₂ :=
    fun x hx ↦ mem_movingSlab_iff.mpr ⟨(hsub_Icc ht_Icc).1, (hsub_Icc ht_Icc).2, hx.1, hx.2⟩
  exact (intervalIntegral.integral_add_adjacent_intervals
    (intervalIntegrable_slice_Icc hφ_cont (ha_lt_c t ht_Icc).le
      fun x hx ↦ hmem_t x ⟨hx.1, hx.2.trans (hc_lt_b t ht_Icc).le⟩)
    (intervalIntegrable_slice_Icc hφ_cont (hc_lt_b t ht_Icc).le
      fun x hx ↦ hmem_t x ⟨(ha_lt_c t ht_Icc).le.trans hx.1, hx.2⟩)).symm

/-- Half-line `[0, ∞)` specialization of `hasDerivAt_moving_intervalIntegral`. -/
theorem hasDerivAt_moving_intervalIntegral_Ici {a b : ℝ → ℝ} {φ φt : ℝ → ℝ → ℝ}
    {t₀ a' b' : ℝ} (ht₀ : 0 < t₀)
    (ha_cont : ContinuousOn a (Set.Ici 0)) (hb_cont : ContinuousOn b (Set.Ici 0))
    (hab : ∀ t ∈ Set.Ici (0 : ℝ), a t < b t)
    (ha_deriv : HasDerivAt a a' t₀) (hb_deriv : HasDerivAt b b' t₀)
    (hφ_cont : ContinuousOn (Function.uncurry φ) {p | 0 ≤ p.2 ∧ a p.2 ≤ p.1 ∧ p.1 ≤ b p.2})
    (hφt_cont : ContinuousOn (Function.uncurry φt) {p | 0 < p.2 ∧ a p.2 < p.1 ∧ p.1 < b p.2})
    (hφt_deriv : ∀ ⦃x t⦄, 0 < t → a t < x → x < b t →
      HasDerivAt (fun τ ↦ φ x τ) (φt x t) t)
    (hφt_bdd : ∃ δ > (0 : ℝ), ∃ M : ℝ,
      ∀ ⦃x t⦄, 0 < t → a t < x → x < b t → t ∈ Set.Icc (t₀ - δ) (t₀ + δ) → |φt x t| ≤ M) :
    IntervalIntegrable (fun x ↦ φt x t₀) MeasureTheory.volume (a t₀) (b t₀) ∧
      HasDerivAt (fun t ↦ ∫ x in a t..b t, φ x t)
        (b' * φ (b t₀) t₀ - a' * φ (a t₀) t₀ + ∫ x in a t₀..b t₀, φt x t₀) t₀ := by
  let T : ℝ := t₀ + 1
  have hsub_Icc : Set.Icc 0 T ⊆ Set.Ici 0 := fun _ ht ↦ ht.1
  obtain ⟨δ, hδ_pos, M, hM⟩ := hφt_bdd
  let δ' : ℝ := min δ (min (t₀ / 2) (1 / 2))
  have h1 : δ' ≤ δ := min_le_left _ _
  have h2 : δ' ≤ t₀ / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have h3 : δ' ≤ 1 / 2 := (min_le_right _ _).trans (min_le_right _ _)
  exact hasDerivAt_moving_intervalIntegral (t₁ := 0) (t₂ := T) ⟨ht₀, by dsimp [T]; linarith⟩
    (ha_cont.mono hsub_Icc) (hb_cont.mono hsub_Icc) (fun t ht ↦ hab t (hsub_Icc ht))
    ha_deriv hb_deriv (hφ_cont.mono fun _ hp ↦ ⟨hp.1.1, hp.2⟩)
    (hφt_cont.mono fun _ hp ↦ ⟨hp.1.1, hp.2⟩)
    (fun _ _ hxt ↦ hφt_deriv hxt.1.1 hxt.2.1 hxt.2.2)
    ⟨δ', by positivity, M, fun t ht ↦ ⟨by linarith [ht.1], by dsimp [T]; linarith [ht.2]⟩,
      fun x t hxt ht_Icc ↦ hM hxt.1.1 hxt.2.1 hxt.2.2
        ⟨by linarith [ht_Icc.1], by linarith [ht_Icc.2]⟩⟩

/-! ### 4. Spatial flux FTC wrapper on `[a, b]` -/

/-- Fundamental theorem of calculus on `[a, b]` for a spatial flux `F` continuous on `[a, b]`,
differentiable on `(a, b)` with derivative `F'`, and `IntervalIntegrable` `F'` on `[a, b]`. -/
theorem integral_deriv_eq_sub_of_continuousOn {F F' : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hF_cont : ContinuousOn F (Set.Icc a b))
    (hF_deriv : ∀ x ∈ Set.Ioo a b, HasDerivAt F (F' x) x)
    (hF'_int : IntervalIntegrable F' MeasureTheory.volume a b) :
    ∫ x in a..b, F' x = F b - F a :=
  intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab hF_cont hF_deriv hF'_int

end Papers.arxiv_2310_07906
