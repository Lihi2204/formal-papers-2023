module

/- Source paper attribution (adapted work):
   Adapted from: Daniel Gonçalves, Danilo Royer, and Felipe Augusto Tasca,
   "Entropy of local homeomorphisms with applications to infinite alphabet shift spaces",
   arXiv:2301.09238 (published in Int. Math. Res. Not., 2023,
   https://doi.org/10.1093/imrn/rnad205), https://arxiv.org/abs/2301.09238.
   Copyright (c) 2023 Daniel Gonçalves, Danilo Royer, and Felipe Augusto Tasca,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without
   warranties (Section 5). Modifications: AI-generated Lean 4 formalization adapted
   from the source preprint; no endorsement by the original authors is implied.
-/

public import Papers.arxiv_2301_09238.CoverEntropy
public import Papers.arxiv_2301_09238.MetricEntropy

/-!
# Comparison of Topological and Metric Entropy for Deaconu–Renault Systems

This module completes the general comparison theory between open-cover topological entropy and
Bowen-type metric entropy for Deaconu–Renault systems: small-diameter finite open covers of
compact sets, topological conjugacy invariance of open-cover topological entropy (without uniform
continuity), the Lebesgue-number spanning bound on minimal subcover cardinalities, the global
inequality $h(\sigma) \le h_d(\sigma)$ between topological and metric entropy, and coincidence
$h(\sigma) = h_d(\sigma)$ for compact full-domain systems.

## Main declarations

* `Papers.arxiv_2301_09238.coverEntropyH_eq_cardLog`: identification of `Dynamics.coverEntropyH`
  with `Dynamics.cardLog` of `Dynamics.subcoverMincard`.
* `Papers.arxiv_2301_09238.exists_finite_isOpenCover_coverDiam_le`,
  `Papers.arxiv_2301_09238.exists_seq_finite_isOpenCover_coverDiam_tendsto_zero`: existence of
  finite open covers and vanishing-diameter sequences of finite open covers for compact subsets of
  a metric space.
* `Papers.arxiv_2301_09238.DR.dynSubset_image_of_isConjugacy`,
  `Papers.arxiv_2301_09238.DR.dynCover_coverPreimage_of_isConjugacy`,
  `Papers.arxiv_2301_09238.DR.coverEntropyRel_coverPreimage_of_isConjugacy`,
  `Papers.arxiv_2301_09238.DR.topologicalCompactEntropy_image_of_isConjugacy`,
  `Papers.arxiv_2301_09238.DR.topologicalEntropy_eq_of_isConjugacy`: invariance of open-cover
  topological entropy under arbitrary topological conjugacies.
* `Papers.arxiv_2301_09238.DR.subcoverMincard_dynCover_le_sspanCard`: Lebesgue-number spanning
  upper bound $N(\alpha_n, K_n) \le \mathrm{sspan}(n + 1, \delta / 8, \sigma, K)$.
* `Papers.arxiv_2301_09238.DR.coverEntropyRel_le_metricScaleEntropy`,
  `Papers.arxiv_2301_09238.DR.topologicalCompactEntropy_le_metricCompactEntropy`,
  `Papers.arxiv_2301_09238.DR.topologicalEntropy_le_metricEntropy`: topological cover entropy is
  bounded above by metric entropy ($h(\sigma, K) \le h_d(\sigma, K)$ and
  $h(\sigma) \le h_d(\sigma)$).
* `Papers.arxiv_2301_09238.DR.ssepCard_le_subcoverMincard_dynCover_of_dom_univ`,
  `Papers.arxiv_2301_09238.DR.topologicalEntropy_eq_metricEntropy_of_compactSpace`: reverse bound
  and exact coincidence $h(\sigma) = h_d(\sigma)$ on compact metric spaces with `S.dom = Set.univ`.

## Source correspondence

Section 6 of `main.tex` (and Section 7
`\label{entropy of finite graphs}` / `\label{andorinha}` compact full-domain bridge):

* `\label{lemma03}`: `Papers.arxiv_2301_09238.DR.subcoverMincard_dynCover_le_sspanCard`.
* `\label{zebra}`: `Papers.arxiv_2301_09238.DR.coverEntropyRel_le_metricScaleEntropy`,
  `Papers.arxiv_2301_09238.DR.topologicalCompactEntropy_le_metricCompactEntropy`,
  `Papers.arxiv_2301_09238.DR.topologicalEntropy_le_metricEntropy`.
* Supporting vanishing-diameter cover construction, topological conjugacy invariance, and compact
  full-domain coincidence: `Papers.arxiv_2301_09238.exists_finite_isOpenCover_coverDiam_le`,
  `Papers.arxiv_2301_09238.exists_seq_finite_isOpenCover_coverDiam_tendsto_zero`,
  `Papers.arxiv_2301_09238.DR.topologicalEntropy_eq_of_isConjugacy`,
  `Papers.arxiv_2301_09238.DR.topologicalEntropy_eq_metricEntropy_of_compactSpace`.

## Formalization Notes

* In `\label{lemma03}`, the proof uses open balls of radius $\delta / 2$, whose diameter may equal
  the Lebesgue number $\delta$ rather than being strictly smaller than $\delta$, and implicitly
  handles empty intersections $\mathcal{B}(\sigma^i(x), \delta / 2) \cap K = \emptyset$. Using
  radius $\delta / 3$ (still strictly exceeding $\delta / 4$) guarantees diameter strictly less
  than $\delta$, and nonempty $K$ provides a fallback cover element for empty intersections.
* In `\label{zebra}`, the proof cites `\label{lemma03}` with $sspan(n, \delta_m / 8, \sigma, K)$
  instead of $sspan(n + 1, \delta_m / 8, \sigma, K)$ and writes $\lim_{n \to \infty}$ in place of
  $\lim_{m \to \infty}$; shifting the index via $(n + 1) / n \to 1$ preserves the limit inequality.
-/

@[expose] public section

open ENNReal Filter Set TopologicalSpace Topology

namespace Papers.arxiv_2301_09238

open Dynamics PaperLib.Dynamics PaperLib.Dynamics.DeaconuRenaultMap

/-! ### 1. Cover-Log Bridge, Small-Diameter Open Covers, and `limsup` Shift Helpers -/

section Helpers

/-- Extended-real cover log entropy `Dynamics.coverEntropyH α Y` coincides with `Dynamics.cardLog`
of the minimal subcover cardinality `Dynamics.subcoverMincard Y α`. -/
theorem coverEntropyH_eq_cardLog {X : Type*} (α : Set (Set X)) (Y : Set X) :
    coverEntropyH α Y = cardLog (Dynamics.subcoverMincard Y α) := by
  rw [coverEntropyH_def, cardLog_def]
  cases Dynamics.subcoverMincard Y α <;> rfl

/-- Every compact subset `K` of a metric space admits a finite open cover `α` with
`Dynamics.coverDiam α ≤ ENNReal.ofReal ε` for any `ε > 0`. -/
theorem exists_finite_isOpenCover_coverDiam_le {X : Type*} [MetricSpace X] {K : Set X}
    (hK : IsCompact K) {ε : ℝ} (hε : 0 < ε) :
    ∃ α : Set (Set X), α.Finite ∧ Dynamics.IsOpenCover K α ∧ coverDiam α ≤ ENNReal.ofReal ε := by
  obtain ⟨t, _, ht_fin, ht_cov⟩ := hK.elim_finite_subcover_image (fun x _ ↦ Metric.isOpen_ball)
    fun x hx ↦ mem_biUnion hx (Metric.mem_ball_self (half_pos hε))
  let α : Set (Set X) := (fun x ↦ Metric.ball x (ε / 2)) '' t
  refine ⟨α, ht_fin.image _, ⟨?_, ?_⟩, coverDiam_le_iff.mpr ?_⟩
  · rintro _ ⟨x, _, rfl⟩; exact Metric.isOpen_ball
  · intro x hx
    obtain ⟨c, hct, hxc⟩ := mem_iUnion₂.mp (ht_cov hx)
    exact mem_sUnion.mpr ⟨Metric.ball c (ε / 2), ⟨c, hct, rfl⟩, hxc⟩
  · rintro _ ⟨x, _, rfl⟩
    refine Metric.ediam_le_of_forall_dist_le fun u hu v hv ↦ ?_
    have hux : dist u x ≤ ε / 2 := (Metric.mem_ball.mp hu).le
    have hxv : dist x v ≤ ε / 2 := (Metric.mem_ball'.mp hv).le
    linarith [dist_triangle u x v]

/-- Every compact subset `K` of a metric space admits a sequence of finite open covers `α m` with
`Dynamics.coverDiam (α m) ≤ ENNReal.ofReal (1 / (m + 1))` and `coverDiam (α m) → 0`. -/
theorem exists_seq_finite_isOpenCover_coverDiam_tendsto_zero {X : Type*} [MetricSpace X]
    {K : Set X} (hK : IsCompact K) :
    ∃ α : ℕ → Set (Set X),
      (∀ m, (α m).Finite ∧ Dynamics.IsOpenCover K (α m) ∧
        coverDiam (α m) ≤ ENNReal.ofReal (1 / ((m : ℝ) + 1))) ∧
      Tendsto (fun m ↦ coverDiam (α m)) atTop (𝓝 0) := by
  choose α hα_fin hα_cov hα_diam using
    fun m : ℕ ↦ exists_finite_isOpenCover_coverDiam_le hK (by positivity : (0 : ℝ) < 1 / (m + 1))
  refine ⟨α, fun m ↦ ⟨hα_fin m, hα_cov m, hα_diam m⟩, ?_⟩
  have hreal : Tendsto (fun m : ℕ ↦ (1 : ℝ) / ((m : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have henn : Tendsto (fun m : ℕ ↦ ENNReal.ofReal (1 / ((m : ℝ) + 1))) atTop (𝓝 0) := by
    simpa only [ENNReal.ofReal_zero] using ENNReal.tendsto_ofReal hreal
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds henn
    (fun _ ↦ zero_le) hα_diam

private lemma tendsto_natCast_add_one_div :
    Tendsto (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ≥0∞) / (n : ℝ≥0∞)) atTop (𝓝 1) := by
  have hreal : Tendsto (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ) / (n : ℝ)) atTop (𝓝 1) := by
    have h0 : Tendsto (fun n : ℕ ↦ (1 : ℝ) + 1 / (n : ℝ)) atTop (𝓝 (1 + 0)) :=
      tendsto_const_nhds.add tendsto_one_div_atTop_nhds_zero_nat
    rw [add_zero] at h0
    refine h0.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    push_cast; field_simp [hn_ne]
  have henn : Tendsto (fun n : ℕ ↦ ENNReal.ofReal (((n + 1 : ℕ) : ℝ) / (n : ℝ))) atTop (𝓝 1) := by
    simpa only [ENNReal.ofReal_one] using ENNReal.tendsto_ofReal hreal
  refine henn.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  rw [ENNReal.ofReal_div_of_pos (Nat.cast_pos.mpr hn), ENNReal.ofReal_natCast,
    ENNReal.ofReal_natCast]

private lemma tendsto_natCast_div_add_one :
    Tendsto (fun n : ℕ ↦ (n : ℝ≥0∞) / ((n + 1 : ℕ) : ℝ≥0∞)) atTop (𝓝 1) := by
  have hreal : Tendsto (fun n : ℕ ↦ (n : ℝ) / ((n + 1 : ℕ) : ℝ)) atTop (𝓝 1) := by
    simpa only [Nat.cast_add, Nat.cast_one] using tendsto_natCast_div_add_atTop (1 : ℝ)
  have henn : Tendsto (fun n : ℕ ↦ ENNReal.ofReal ((n : ℝ) / ((n + 1 : ℕ) : ℝ))) atTop (𝓝 1) := by
    simpa only [ENNReal.ofReal_one] using ENNReal.tendsto_ofReal hreal
  refine henn.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n _
  rw [ENNReal.ofReal_div_of_pos (by positivity : (0 : ℝ) < ((n + 1 : ℕ) : ℝ)),
    ENNReal.ofReal_natCast, ENNReal.ofReal_natCast]

private lemma limsup_div_le_of_le_succ {a b : ℕ → ℝ≥0∞} (hab : ∀ n, a n ≤ b (n + 1)) :
    Filter.limsup (fun n : ℕ ↦ a n / (n : ℝ≥0∞)) atTop ≤
      Filter.limsup (fun n : ℕ ↦ b n / (n : ℝ≥0∞)) atTop := by
  have hr_lim :
      Filter.limsup (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ≥0∞) / (n : ℝ≥0∞)) atTop = 1 :=
    tendsto_natCast_add_one_div.limsup_eq
  calc Filter.limsup (fun n : ℕ ↦ a n / (n : ℝ≥0∞)) atTop
      ≤ Filter.limsup (fun n : ℕ ↦ b (n + 1) / (n : ℝ≥0∞)) atTop :=
        Filter.limsup_le_limsup (Eventually.of_forall fun n ↦ ENNReal.div_le_div_right (hab n) _)
    _ = Filter.limsup (fun n : ℕ ↦
          (b (n + 1) / ((n + 1 : ℕ) : ℝ≥0∞)) * (((n + 1 : ℕ) : ℝ≥0∞) / (n : ℝ≥0∞))) atTop := by
        refine Filter.limsup_congr ?_
        filter_upwards [eventually_ge_atTop 1] with n _
        have hpos : (0 : ℝ≥0∞) < ((n + 1 : ℕ) : ℝ≥0∞) := by positivity
        rw [div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv, mul_assoc,
          ← mul_assoc (((n + 1 : ℕ) : ℝ≥0∞)⁻¹),
          ENNReal.inv_mul_cancel hpos.ne' (ENNReal.natCast_ne_top _), one_mul]
    _ ≤ Filter.limsup (fun n : ℕ ↦ b (n + 1) / ((n + 1 : ℕ) : ℝ≥0∞)) atTop *
          Filter.limsup (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ≥0∞) / (n : ℝ≥0∞)) atTop :=
        ENNReal.limsup_mul_le' (Or.inr (hr_lim ▸ ENNReal.one_ne_top))
          (Or.inr (hr_lim ▸ one_ne_zero))
    _ = Filter.limsup (fun n : ℕ ↦ b n / (n : ℝ≥0∞)) atTop := by
        rw [hr_lim, mul_one, Filter.limsup_nat_add (fun n : ℕ ↦ b n / (n : ℝ≥0∞)) 1]

private lemma limsup_succ_div_le {a b : ℕ → ℝ≥0∞} (hba : ∀ n, b (n + 1) ≤ a n) :
    Filter.limsup (fun n : ℕ ↦ b n / (n : ℝ≥0∞)) atTop ≤
      Filter.limsup (fun n : ℕ ↦ a n / (n : ℝ≥0∞)) atTop := by
  have hr_lim :
      Filter.limsup (fun n : ℕ ↦ (n : ℝ≥0∞) / ((n + 1 : ℕ) : ℝ≥0∞)) atTop = 1 :=
    tendsto_natCast_div_add_one.limsup_eq
  calc Filter.limsup (fun n : ℕ ↦ b n / (n : ℝ≥0∞)) atTop
      = Filter.limsup (fun n : ℕ ↦ b (n + 1) / ((n + 1 : ℕ) : ℝ≥0∞)) atTop :=
        (Filter.limsup_nat_add (fun n : ℕ ↦ b n / (n : ℝ≥0∞)) 1).symm
    _ ≤ Filter.limsup (fun n : ℕ ↦ a n / ((n + 1 : ℕ) : ℝ≥0∞)) atTop :=
        Filter.limsup_le_limsup (Eventually.of_forall fun n ↦ ENNReal.div_le_div_right (hba n) _)
    _ = Filter.limsup (fun n : ℕ ↦
          (a n / (n : ℝ≥0∞)) * ((n : ℝ≥0∞) / ((n + 1 : ℕ) : ℝ≥0∞))) atTop := by
        refine Filter.limsup_congr ?_
        filter_upwards [eventually_ge_atTop 1] with n hn
        have hpos : (0 : ℝ≥0∞) < (n : ℝ≥0∞) := Nat.cast_pos.mpr hn
        rw [div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv, mul_assoc,
          ← mul_assoc ((n : ℝ≥0∞)⁻¹),
          ENNReal.inv_mul_cancel hpos.ne' (ENNReal.natCast_ne_top _), one_mul]
    _ ≤ Filter.limsup (fun n : ℕ ↦ a n / (n : ℝ≥0∞)) atTop *
          Filter.limsup (fun n : ℕ ↦ (n : ℝ≥0∞) / ((n + 1 : ℕ) : ℝ≥0∞)) atTop :=
        ENNReal.limsup_mul_le' (Or.inr (hr_lim ▸ ENNReal.one_ne_top))
          (Or.inr (hr_lim ▸ one_ne_zero))
    _ = Filter.limsup (fun n : ℕ ↦ a n / (n : ℝ≥0∞)) atTop := by rw [hr_lim, mul_one]

end Helpers

namespace DR

/-! ### 2. Topological Conjugacy Invariance of Open-Cover Entropy -/

section ConjugacyInvariance

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

private lemma preimage_iterPreimage_of_isConjugacy {S : DeaconuRenaultMap X}
    {T : DeaconuRenaultMap Y} {φ : X ≃ₜ Y} (hconj : IsConjugacy S T φ) (k : ℕ) (B : Set Y) :
    S.iterPreimage k (φ ⁻¹' B) = φ ⁻¹' T.iterPreimage k B := by
  have h := congrArg (φ ⁻¹' ·) (hconj.image_iterPreimage k (φ ⁻¹' B))
  rwa [Set.preimage_image_eq _ φ.injective, Set.image_preimage_eq _ φ.surjective] at h

/-- A topological conjugacy `φ : X ≃ₜ Y` maps `DR.dynSubset S K n` onto
`DR.dynSubset T (φ '' K) n`. -/
theorem dynSubset_image_of_isConjugacy {S : DeaconuRenaultMap X} {T : DeaconuRenaultMap Y}
    {φ : X ≃ₜ Y} (hconj : IsConjugacy S T φ) (K : Set X) (n : ℕ) :
    φ '' DR.dynSubset S K n = DR.dynSubset T (φ '' K) n := by
  ext y; constructor
  · rintro ⟨x, hx, rfl⟩
    refine (DR.mem_dynSubset_iff T).mpr fun k ↦ ?_
    rw [← hconj.image_iterPreimage k.1 K]
    exact ⟨x, (DR.mem_dynSubset_iff S).mp hx k, rfl⟩
  · intro hy
    refine ⟨φ.symm y, (DR.mem_dynSubset_iff S).mpr fun k ↦ ?_, φ.apply_symm_apply y⟩
    have hmem : y ∈ φ '' S.iterPreimage k.1 K :=
      (hconj.image_iterPreimage k.1 K).symm ▸ (DR.mem_dynSubset_iff T).mp hy k
    obtain ⟨z, hz, hφz⟩ := hmem
    rwa [← hφz, φ.symm_apply_apply]

/-- Pulling back a cover `β` along a topological conjugacy `φ : X ≃ₜ Y` commutes with
`DR.dynCover S` and `DR.dynCover T`. -/
theorem dynCover_coverPreimage_of_isConjugacy {S : DeaconuRenaultMap X} {T : DeaconuRenaultMap Y}
    {φ : X ≃ₜ Y} (hconj : IsConjugacy S T φ) (β : Set (Set Y)) (n : ℕ) :
    DR.dynCover S (Dynamics.coverPreimage φ β) n =
      Dynamics.coverPreimage φ (DR.dynCover T β n) := by
  ext E; constructor
  · intro hE
    obtain ⟨A, hA, rfl⟩ := (DR.mem_dynCover_iff S).mp hE
    choose B hB_mem hB_eq using fun k : Fin (n + 1) ↦ Dynamics.mem_coverPreimage_iff.mp (hA k)
    refine Dynamics.mem_coverPreimage_iff.mpr
      ⟨⋂ k : Fin (n + 1), T.iterPreimage (k : ℕ) (B k),
        (DR.mem_dynCover_iff T).mpr ⟨B, hB_mem, rfl⟩, ?_⟩
    ext x; simp only [mem_preimage, mem_iInter]
    exact forall_congr' fun k ↦ by
      rw [← mem_preimage, ← preimage_iterPreimage_of_isConjugacy hconj, hB_eq k]
  · intro hE
    obtain ⟨F, hF, rfl⟩ := Dynamics.mem_coverPreimage_iff.mp hE
    obtain ⟨B, hB_mem, rfl⟩ := (DR.mem_dynCover_iff T).mp hF
    refine (DR.mem_dynCover_iff S).mpr
      ⟨fun k ↦ φ ⁻¹' B k, fun k ↦ ⟨B k, hB_mem k, rfl⟩, ?_⟩
    ext x; simp only [mem_preimage, mem_iInter]
    exact forall_congr' fun k ↦ by
      rw [← mem_preimage, preimage_iterPreimage_of_isConjugacy hconj]

/-- A topological conjugacy `φ : X ≃ₜ Y` preserves relative cover entropy under cover pullback. -/
theorem coverEntropyRel_coverPreimage_of_isConjugacy {S : DeaconuRenaultMap X}
    {T : DeaconuRenaultMap Y} {φ : X ≃ₜ Y} (hconj : IsConjugacy S T φ) (K : Set X)
    (β : Set (Set Y)) :
    DR.coverEntropyRel S (Dynamics.coverPreimage φ β) K = DR.coverEntropyRel T β (φ '' K) := by
  simp_rw [coverEntropyRel_def, coverEntropyH_eq_cardLog,
    dynCover_coverPreimage_of_isConjugacy hconj, Dynamics.subcoverMincard_coverPreimage,
    dynSubset_image_of_isConjugacy hconj]

private lemma topologicalCompactEntropy_image_le_of_isConjugacy {S : DeaconuRenaultMap X}
    {T : DeaconuRenaultMap Y} {φ : X ≃ₜ Y} (hconj : IsConjugacy S T φ) (K : Set X) :
    DR.topologicalCompactEntropy T (φ '' K) ≤ DR.topologicalCompactEntropy S K := by
  refine iSup₂_le fun β hβ ↦ ?_
  rw [← coverEntropyRel_coverPreimage_of_isConjugacy hconj K β]
  exact le_iSup_of_le (Dynamics.coverPreimage φ β)
    (le_iSup_of_le (hβ.coverPreimage φ.continuous) le_rfl)

/-- A topological conjugacy `φ : X ≃ₜ Y` preserves `topologicalCompactEntropy` on any image
`φ '' K` (`K : Set X`). -/
theorem topologicalCompactEntropy_image_of_isConjugacy {S : DeaconuRenaultMap X}
    {T : DeaconuRenaultMap Y} {φ : X ≃ₜ Y} (hconj : IsConjugacy S T φ) (K : Set X) :
    DR.topologicalCompactEntropy T (φ '' K) = DR.topologicalCompactEntropy S K := by
  refine le_antisymm (topologicalCompactEntropy_image_le_of_isConjugacy hconj K) ?_
  have hback := topologicalCompactEntropy_image_le_of_isConjugacy hconj.symm (φ '' K)
  have himg : φ.symm '' (φ '' K) = K := by ext x; simp
  rwa [himg] at hback

/-- Open-cover topological entropy `topologicalEntropy` is invariant under arbitrary topological
conjugacies (without uniform continuity assumptions). -/
theorem topologicalEntropy_eq_of_isConjugacy {S : DeaconuRenaultMap X} {T : DeaconuRenaultMap Y}
    {φ : X ≃ₜ Y} (hconj : IsConjugacy S T φ) :
    DR.topologicalEntropy S = DR.topologicalEntropy T := by
  refine le_antisymm (iSup₂_le fun K hK ↦ ?_) (iSup₂_le fun L hL ↦ ?_)
  · rw [← topologicalCompactEntropy_image_of_isConjugacy hconj K]
    exact le_iSup_of_le (φ '' K) (le_iSup_of_le (hK.image φ.continuous) le_rfl)
  · rw [← topologicalCompactEntropy_image_of_isConjugacy hconj.symm L]
    exact le_iSup_of_le (φ.symm '' L) (le_iSup_of_le (hL.image φ.symm.continuous) le_rfl)

end ConjugacyInvariance

/-! ### 3. Lebesgue-Number Spanning Bound (Lemma 6.17) and Global Entropy Comparison (Theorem 6.18)
-/

section Comparison

variable {X : Type*} [MetricSpace X] (S : DeaconuRenaultMap X)

/-- Lebesgue-number spanning bound: for a compact set `K ⊆ X`, an open cover `α` of `K` with
positive real Lebesgue number `δ`, and any `n : ℕ`, the minimal subcover cardinality of
`DR.dynSubset S K n` by `DR.dynCover S α n` is bounded above by
`DR.sspanCard S (n + 1) (δ / 8) K`. -/
theorem subcoverMincard_dynCover_le_sspanCard {K : Set X} (hK : IsCompact K) {α : Set (Set X)}
    (hα : Dynamics.IsOpenCover K α) {δ : ℝ} (hδ_pos : 0 < δ)
    (hδ_leb : IsLebesgueNumber K α (ENNReal.ofReal δ)) (n : ℕ) :
    Dynamics.subcoverMincard (DR.dynSubset S K n) (DR.dynCover S α n) ≤
      DR.sspanCard S (n + 1) (δ / 8) K := by
  classical
  rcases K.eq_empty_or_nonempty with rfl | ⟨x₀, hx₀⟩
  · rw [DR.dynSubset_empty S, Dynamics.subcoverMincard_empty]; exact zero_le
  obtain ⟨A₀, hA₀, _⟩ := mem_sUnion.mp (hα.2 hx₀)
  rcases eq_top_or_lt_top (DR.sspanCard S (n + 1) (δ / 8) K) with htop | hlt
  · rw [htop]; exact le_top
  have hspan_le :
      DR.spanCard S (n + 1) (δ / 4) (K ∩ S.iterDom n) ≤ DR.sspanCard S (n + 1) (δ / 8) K := by
    have h := DR.spanCard_inter_iterDom_le_sspanCard_half S (Nat.succ_pos n) (δ / 4) K
    simpa [show (δ / 4) / 2 = δ / 8 by ring] using h
  have hspan_lt : DR.spanCard S (n + 1) (δ / 4) (K ∩ S.iterDom n) < ⊤ := hspan_le.trans_lt hlt
  obtain ⟨B, hBspan, hBcard⟩ := DR.exists_isSpanning_encard_eq S hspan_lt
  have hBfin : B.Finite := Set.encard_lt_top_iff.mp (hBcard.symm ▸ hspan_lt)
  have hcover_pt : ∀ x : X, ∃ E ∈ DR.dynCover S α n,
      (x ∈ B → ∀ y ∈ DR.dynSubset S K n, DR.dynDist S (n + 1) y x ≤ δ / 4 → y ∈ E) := fun x ↦ by
    have hball_A : ∀ k : Fin (n + 1),
        ∃ A ∈ α, Metric.ball (S.toFun^[k.1] x) (δ / 3) ∩ K ⊆ A := fun k ↦ by
      rcases (Metric.ball (S.toFun^[k.1] x) (δ / 3) ∩ K).eq_empty_or_nonempty with hemp | hnemp
      · exact ⟨A₀, hA₀, hemp ▸ empty_subset _⟩
      · refine hδ_leb.2 _ inter_subset_right hnemp ?_
        have hediam_le : Metric.ediam (Metric.ball (S.toFun^[k.1] x) (δ / 3) ∩ K) ≤
            ENNReal.ofReal (2 * δ / 3) := by
          refine Metric.ediam_le_of_forall_dist_le fun u hu v hv ↦ ?_
          have hux : dist u (S.toFun^[k.1] x) ≤ δ / 3 := (Metric.mem_ball.mp hu.1).le
          have hxv : dist (S.toFun^[k.1] x) v ≤ δ / 3 := (Metric.mem_ball'.mp hv.1).le
          linarith [dist_triangle u (S.toFun^[k.1] x) v]
        exact hediam_le.trans_lt ((ENNReal.ofReal_lt_ofReal_iff hδ_pos).mpr (by linarith))
    choose A hAα hball_sub using hball_A
    refine ⟨⋂ k : Fin (n + 1), S.iterPreimage (k : ℕ) (A k),
      (DR.mem_dynCover_iff S).mpr ⟨A, hAα, rfl⟩, fun hxB y hyK hdyx ↦ mem_iInter.mpr fun k ↦ ?_⟩
    have hyk : y ∈ S.iterPreimage k.1 K := (DR.mem_dynSubset_iff S).mp hyK k
    have hx_dom : x ∈ S.iterDom k.1 :=
      S.iterDom_mono_le (Nat.le_of_lt_succ k.2) (hBspan.1 hxB).2
    have hdist_k : dist (S.toFun^[k.1] y) (S.toFun^[k.1] x) ≤ DR.dynDist S (n + 1) y x :=
      DR.dist_iter_le_dynDist S
        ((DR.mem_orbitDomainIndices S).mpr ⟨k.2, hyk.1⟩)
        ((DR.mem_orbitDomainIndices S).mpr ⟨k.2, hx_dom⟩)
    refine ⟨hyk.1, hball_sub k ⟨Metric.mem_ball.mpr ?_, hyk.2⟩⟩
    linarith
  choose! g hg_mem hg_cov using hcover_pt
  let G : Finset (Set X) := hBfin.toFinset.image g
  have hG_sub : (G : Set (Set X)) ⊆ DR.dynCover S α n := fun E hE ↦ by
    rcases Finset.mem_image.mp hE with ⟨x, _, rfl⟩; exact hg_mem x
  have hG_cov : DR.dynSubset S K n ⊆ ⋃ E ∈ G, E := fun y hyK ↦ by
    have hy0 : y ∈ K := by simpa using (DR.mem_dynSubset_iff S).mp hyK 0
    have hyn : y ∈ S.iterDom n := ((DR.mem_dynSubset_iff S).mp hyK (Fin.last n)).1
    obtain ⟨x, hxB, hdyx⟩ := hBspan.2 y ⟨hy0, hyn⟩
    exact mem_iUnion₂.mpr
      ⟨g x, Finset.mem_image_of_mem g (hBfin.mem_toFinset.mpr hxB), hg_cov x hxB y hyK hdyx⟩
  calc Dynamics.subcoverMincard (DR.dynSubset S K n) (DR.dynCover S α n)
      ≤ (G.card : ℕ∞) := Dynamics.subcoverMincard_le_card hG_sub hG_cov
    _ ≤ (hBfin.toFinset.card : ℕ∞) := WithTop.coe_le_coe.mpr Finset.card_image_le
    _ = B.encard := by rw [hBfin.encard_eq_coe_toFinset_card]
    _ = DR.spanCard S (n + 1) (δ / 4) (K ∩ S.iterDom n) := hBcard
    _ ≤ DR.sspanCard S (n + 1) (δ / 8) K := hspan_le

/-- Relative cover entropy for a compact set `K` and open cover `α` with Lebesgue number `δ > 0`
is bounded above by `DR.metricScaleEntropy S K (δ / 8)`. -/
theorem coverEntropyRel_le_metricScaleEntropy {K : Set X} (hK : IsCompact K)
    {α : Set (Set X)} (hα : Dynamics.IsOpenCover K α) {δ : ℝ} (hδ_pos : 0 < δ)
    (hδ_leb : IsLebesgueNumber K α (ENNReal.ofReal δ)) :
    DR.coverEntropyRel S α K ≤ DR.metricScaleEntropy S K (δ / 8) := by
  rw [coverEntropyRel_def, metricScaleEntropy_def]
  refine limsup_div_le_of_le_succ fun n ↦ ?_
  rw [coverEntropyH_eq_cardLog]
  exact cardLog_mono ((DR.subcoverMincard_dynCover_le_sspanCard S hK hα hδ_pos hδ_leb n).trans
    (DR.sspanCard_le_ssepCard S (by positivity) K))

/-- **Compact-set topological vs. metric entropy comparison**: for every compact set `K ⊆ X`,
`DR.topologicalCompactEntropy S K ≤ DR.metricCompactEntropy S K`. -/
theorem topologicalCompactEntropy_le_metricCompactEntropy {K : Set X} (hK : IsCompact K) :
    DR.topologicalCompactEntropy S K ≤ DR.metricCompactEntropy S K := by
  refine iSup₂_le fun α hα ↦ ?_
  obtain ⟨δ, hδ_pos, hδ_leb⟩ := exists_isLebesgueNumber_of_isCompact hK hα
  exact (DR.coverEntropyRel_le_metricScaleEntropy S hK hα hδ_pos hδ_leb).trans
    (le_iSup_of_le (δ / 8) (le_iSup_of_le (by positivity) le_rfl))

/-- Global topological vs. metric entropy comparison: for every metric Deaconu–Renault system
`(X, S)`, `DR.topologicalEntropy S ≤ DR.metricEntropy S`. -/
theorem topologicalEntropy_le_metricEntropy : DR.topologicalEntropy S ≤ DR.metricEntropy S :=
  iSup₂_le fun _ hK ↦
    (DR.topologicalCompactEntropy_le_metricCompactEntropy S hK).trans
      (DR.metricCompactEntropy_le_metricEntropy S hK)

end Comparison

/-! ### 4. Compact Full-Domain Coincidence (Finite-System Comparison Bridge) -/

section CompactFullDomain

variable {X : Type*} [MetricSpace X] (S : DeaconuRenaultMap X)

private lemma iterDom_eq_univ_of_dom_univ (hdom : S.dom = Set.univ) (m : ℕ) :
    S.iterDom m = Set.univ := by
  induction m with
  | zero => exact S.iterDom_zero
  | succ m ih => rw [S.iterDom_succ, hdom, ih, preimage_univ, inter_univ]

private lemma dynSubset_univ_of_dom_univ (hdom : S.dom = Set.univ) (n : ℕ) :
    DR.dynSubset S Set.univ n = Set.univ := by
  ext x; simp [DR.mem_dynSubset_iff S, DR.iterDom_eq_univ_of_dom_univ S hdom]

/-- On a full-domain system (`S.dom = Set.univ`), for `ε > 0`, any cover `α` with
`coverDiam α ≤ ENNReal.ofReal (ε / 2)` satisfies
`DR.ssepCard S (n + 1) ε Set.univ ≤
  Dynamics.subcoverMincard (DR.dynSubset S Set.univ n) (DR.dynCover S α n)`. -/
theorem ssepCard_le_subcoverMincard_dynCover_of_dom_univ (hdom : S.dom = Set.univ)
    {α : Set (Set X)} {ε : ℝ} (hε : 0 < ε) (hdiam : coverDiam α ≤ ENNReal.ofReal (ε / 2))
    (n : ℕ) :
    DR.ssepCard S (n + 1) ε Set.univ ≤
      Dynamics.subcoverMincard (DR.dynSubset S Set.univ n) (DR.dynCover S α n) := by
  classical
  rw [DR.ssepCard_eq_sepCard_inter_iterDom S, DR.iterDom_eq_univ_of_dom_univ S hdom, inter_univ,
    DR.dynSubset_univ_of_dom_univ S hdom]
  rcases eq_top_or_lt_top (Dynamics.subcoverMincard Set.univ (DR.dynCover S α n)) with htop | hlt
  · rw [htop]; exact le_top
  obtain ⟨G, hG_sub, hG_cov, hG_card⟩ :=
    (Dynamics.subcoverMincard_finite_iff Set.univ (DR.dynCover S α n)).mp hlt
  refine (DR.sepCard_le_iff S).mpr fun B hB ↦ ?_
  have hcov_pt : ∀ x : B, ∃ E, E ∈ G ∧ (x : X) ∈ E := fun x ↦ by
    obtain ⟨E, hEG, hxE⟩ := mem_iUnion₂.mp (hG_cov (mem_univ x.1))
    exact ⟨E, hEG, hxE⟩
  choose f hfG hxf using hcov_pt
  have hinj : Function.Injective (fun x : B ↦ (⟨f x, hfG x⟩ : G)) := fun x₁ x₂ heq ↦ by
    by_contra hne
    have hf_eq : f x₁ = f x₂ := congrArg Subtype.val heq
    obtain ⟨A, hAα, hE_eq⟩ := (DR.mem_dynCover_iff S).mp (hG_sub (hfG x₁))
    have hx₁E : (x₁ : X) ∈ ⋂ k : Fin (n + 1), S.iterPreimage (k : ℕ) (A k) := hE_eq ▸ hxf x₁
    have hx₂E : (x₂ : X) ∈ ⋂ k : Fin (n + 1), S.iterPreimage (k : ℕ) (A k) :=
      hE_eq ▸ hf_eq ▸ hxf x₂
    have hdyn_le : DR.dynDist S (n + 1) x₁.1 x₂.1 ≤ ε / 2 := by
      refine (DR.dynDist_le_iff S (Nat.succ_pos n)).mpr fun i hi₁ _ ↦ ?_
      have hi_lt : i < n + 1 := ((DR.mem_orbitDomainIndices S).mp hi₁).1
      have h1 : S.toFun^[i] x₁.1 ∈ A ⟨i, hi_lt⟩ :=
        (S.mem_iterPreimage.mp (mem_iInter.mp hx₁E ⟨i, hi_lt⟩)).2
      have h2 : S.toFun^[i] x₂.1 ∈ A ⟨i, hi_lt⟩ :=
        (S.mem_iterPreimage.mp (mem_iInter.mp hx₂E ⟨i, hi_lt⟩)).2
      have hed : edist (S.toFun^[i] x₁.1) (S.toFun^[i] x₂.1) ≤ ENNReal.ofReal (ε / 2) :=
        (Metric.edist_le_ediam_of_mem h1 h2).trans
          ((ediam_le_coverDiam (hAα ⟨i, hi_lt⟩)).trans hdiam)
      rw [edist_dist] at hed
      exact (ENNReal.ofReal_le_ofReal_iff (half_pos hε).le).mp hed
    have hgt := hB.2 x₁.1 x₁.2 x₂.1 x₂.2 fun h ↦ hne (Subtype.ext h)
    linarith
  have hcard : B.encard ≤ (G.card : ℕ∞) := by
    rw [← ENat.card_coe_set_eq B, ← Set.encard_coe_eq_coe_finsetCard, ← ENat.card_coe_set_eq]
    exact ENat.card_le_card_of_injective hinj
  exact hcard.trans_eq hG_card

/-- For a Deaconu–Renault system on a compact metric space with full domain `S.dom = Set.univ`,
topological cover entropy and metric entropy coincide:
`DR.topologicalEntropy S = DR.metricEntropy S`. -/
theorem topologicalEntropy_eq_metricEntropy_of_compactSpace [CompactSpace X]
    (hdom : S.dom = Set.univ) : DR.topologicalEntropy S = DR.metricEntropy S := by
  refine le_antisymm (DR.topologicalEntropy_le_metricEntropy S) ?_
  have hmetric_univ : DR.metricEntropy S = DR.metricCompactEntropy S Set.univ :=
    le_antisymm (iSup₂_le fun K _ ↦ DR.metricCompactEntropy_mono S (subset_univ K))
      (DR.metricCompactEntropy_le_metricEntropy S isCompact_univ)
  have htopo_univ : DR.topologicalEntropy S = DR.topologicalCompactEntropy S Set.univ := by
    have hdom_comp : IsCompact S.dom := hdom ▸ (isCompact_univ : IsCompact (Set.univ : Set X))
    simpa [hdom] using DR.topologicalEntropy_eq_topologicalCompactEntropy_dom S hdom_comp
  rw [hmetric_univ, htopo_univ]
  refine iSup₂_le fun ε hε ↦ ?_
  obtain ⟨α, _, hα_cov, hα_diam⟩ :=
    exists_finite_isOpenCover_coverDiam_le (K := (Set.univ : Set X)) isCompact_univ (half_pos hε)
  refine (?_ : DR.metricScaleEntropy S Set.univ ε ≤ DR.coverEntropyRel S α Set.univ).trans
    (le_iSup_of_le α (le_iSup_of_le hα_cov le_rfl))
  rw [metricScaleEntropy_def, coverEntropyRel_def]
  refine limsup_succ_div_le fun n ↦ ?_
  rw [coverEntropyH_eq_cardLog]
  exact cardLog_mono (DR.ssepCard_le_subcoverMincard_dynCover_of_dom_univ S hdom hε hα_diam n)

end CompactFullDomain

end DR

end Papers.arxiv_2301_09238
