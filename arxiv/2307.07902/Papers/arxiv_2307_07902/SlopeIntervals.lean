module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gerhard Schindl, "On the regularization of
   sequences and associated weight functions", arXiv:2307.07902 (v3),
   https://arxiv.org/abs/2307.07902, DOI: https://doi.org/10.36045/j.bbms.230808. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2307_07902.RegularizingGeom

/-!
# Geometric Regularization: Slope Intervals and Indices of Discontinuity

Complete formalization of Section 5.4 of Gerhard Schindl, *"On the regularization of sequences
and associated weight functions"* (`arXiv:2307.07902v3`) under standard Lean axioms.

## Main declarations

* **Interval structure and adjacency**: `ordConnected_slopeInterval`, `convex_slopeInterval`,
  `le_of_mem_slopeInterval_of_lt`, `mem_supportingSegment_of_mem_slopeInterval_eq`,
  `exists_Iic_subset_slopeInterval_zero`, `not_bddBelow_slopeInterval_zero`,
  `sInf_mem_slopeInterval`, `IsRegularizingFun.bddAbove_slopeInterval`,
  `principalSlope_prevPrincipalIndex_eq_sInf`, `slopeInterval_eq_Icc_of_not_isDiscontinuityIndex`,
  `slopeInterval_eq_Ico_of_isDiscontinuityIndex`,
  `slopeInterval_zero_eq_Iic_of_not_isDiscontinuityIndex`,
  `slopeInterval_zero_eq_Iio_of_isDiscontinuityIndex`.
* **Finite and infinite principal index regimes**:
  `IsRegularizingFun.slopeInterval_max_eq_of_finite`,
  `IsRegularizingFun.principalSlope_max_eq_of_finite`, `slopeInterval_top_max_eq_of_finite`,
  `principalSlope_top_max_eq_of_finite`, `slopeInterval_top_eq_empty_of_slopeLiminf_eq_bot`,
  `IsRegularizingFun.exists_le_sInf_slopeInterval_of_blowupPoint_eq_top`,
  `IsRegularizingFun.tendsto_sInf_slopeInterval_of_blowupPoint_eq_top`,
  `next_principalIndex_of_infinite`, `principalSlope_mono_of_infinite`,
  `IsRegularizingFun.tendsto_principalSlope_of_infinite`,
  `IsRegularizingFun.tendsto_principalSlope_sub_sInf_of_infinite`,
  `tendsto_principalSlope_top_of_infinite`, `tendsto_principalSlope_sub_sInf_top_of_infinite`.
* **Indices of discontinuity**: `not_isDiscontinuityIndex_zero`,
  `finite_isDiscontinuityIndex_of_finite_principalIndex`, `natCast_le_apply_sInf_slopeInterval`,
  `IsRegularizingFun.sInf_mem_prev_of_lt_apply`,
  `IsRegularizingFun.not_isDiscontinuityIndex_of_lt_apply`,
  `IsDiscontinuityIndex.apply_sInf_eq_natCast`,
  `not_isDiscontinuityIndex_iff_prev_mem_supportingSegment`,
  `isDiscontinuityIndex_of_apply_prev_eq_of_sInf_pos`,
  `not_isDiscontinuityIndex_of_sInf_prev_eq`,
  `mem_supportingSegment_of_sInf_slopeInterval_eq`, `not_isDiscontinuityIndex_top`.

## Source correspondence

* `arXiv:2307.07902v3`, Section 5.4 (`\label{discontsect}`, L851–911): slope intervals `I_i`
  properties `(a)`, `(b.1)`–`(b.5)`, indices of discontinuity `(c.1)`–`(c.4)` and `(d)`,
  finite-blow-up behavior `(a)`–`(b)`, and `φ = +∞` behavior `(a)`–`(c)`.

## Formalization Notes

None in Section 5.4.
-/

namespace Papers.arxiv_2307_07902

open Filter Topology
open scoped ENNReal

public section

/-! ### Section 5.4: Slope intervals `I(p)` -/

/-- Order-connectedness of `slopeInterval a φ p` when `φ` is monotone. -/
theorem ordConnected_slopeInterval {φ : ℝ → ℝ≥0∞} (hφ : Monotone φ) (a : ℕ → ℝ) (p : ℕ) :
    (slopeInterval a φ p).OrdConnected := by
  refine ⟨fun t₁ ht₁ t₂ ht₂ t ht ↦ ?_⟩
  rw [mem_slopeInterval_iff] at ht₁ ht₂ ⊢
  have ht_dom : t ∈ regularizingDomain a φ := by
    rw [mem_regularizingDomain_iff] at ht₂ ⊢
    rcases ht₂.1 with hfin | ⟨rfl, hlim⟩
    · exact Or.inl (lt_of_le_of_lt (hφ ht.2) hfin)
    · exact Or.inr ⟨rfl, lt_of_le_of_lt (EReal.coe_le_coe_iff.mpr ht.2) hlim⟩
  obtain ⟨hp_t₁, heq₁⟩ := point_mem_supportingSegment_iff.mp ht₁.2
  obtain ⟨-, heq₂⟩ := point_mem_supportingSegment_iff.mp ht₂.2
  have hp_t : (p : ℝ≥0∞) ≤ φ t := le_trans hp_t₁ (hφ ht.1)
  refine ⟨ht_dom, point_mem_supportingSegment_iff.mpr ⟨hp_t,
    le_antisymm ?_ (supportingIntercept_le ht_dom hp_t)⟩⟩
  rw [supportingIntercept_apply]
  have : Nonempty {q : ℕ // (q : ℝ≥0∞) ≤ φ t} := nonempty_stripeIndex φ t
  refine le_ciInf fun ⟨q, hq_t⟩ ↦ ?_
  rcases le_total p q with hpq | hqp
  · have h₂ : a p - (p : ℝ) * t₂ ≤ a q - (q : ℝ) * t₂ :=
      heq₂ ▸ supportingIntercept_le ht₂.1 (le_trans hq_t (hφ ht.2))
    linarith [mul_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr hpq)) (sub_nonneg.mpr ht.2)]
  · have h₁ : a p - (p : ℝ) * t₁ ≤ a q - (q : ℝ) * t₁ :=
      heq₁ ▸ supportingIntercept_le ht₁.1 (le_trans (Nat.cast_le.mpr hqp) hp_t₁)
    linarith [mul_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr hqp)) (sub_nonneg.mpr ht.1)]

/-- Convexity of `slopeInterval a φ p` when `φ` is monotone. -/
theorem convex_slopeInterval {φ : ℝ → ℝ≥0∞} (hφ : Monotone φ) (a : ℕ → ℝ) (p : ℕ) :
    Convex ℝ (slopeInterval a φ p) := (ordConnected_slopeInterval hφ a p).convex

/-- Slope order separation: if `p < r`, `t ∈ slopeInterval a φ p`, and `t' ∈ slopeInterval a φ r`
under monotone `φ`, then `t ≤ t'`. -/
theorem le_of_mem_slopeInterval_of_lt {a : ℕ → ℝ} {φ : ℝ → ℝ≥0∞} (hφ : Monotone φ) {p r : ℕ}
    (hpr : p < r) {t t' : ℝ} (ht : t ∈ slopeInterval a φ p) (ht' : t' ∈ slopeInterval a φ r) :
    t ≤ t' := by
  by_contra hlt; push Not at hlt
  rw [mem_slopeInterval_iff] at ht ht'
  obtain ⟨-, heq⟩ := point_mem_supportingSegment_iff.mp ht.2
  obtain ⟨hr_t', heq'⟩ := point_mem_supportingSegment_iff.mp ht'.2
  have h₁ : a p - (p : ℝ) * t ≤ a r - (r : ℝ) * t :=
    heq ▸ supportingIntercept_le ht.1 (le_trans hr_t' (hφ hlt.le))
  have h₂ : a r - (r : ℝ) * t' ≤ a p - (p : ℝ) * t' :=
    heq' ▸ supportingIntercept_le ht'.1 (le_trans (Nat.cast_le.mpr hpr.le) hr_t')
  linarith [mul_pos (sub_pos.mpr (Nat.cast_lt.mpr hpr)) (sub_pos.mpr hlt)]

/-- If `t ∈ slopeInterval a φ p` and `t' ∈ slopeInterval a φ r` satisfy `t = t'`, then both `S_p`
and `S_r` lie on the common supporting segment `D_t`. -/
theorem mem_supportingSegment_of_mem_slopeInterval_eq {a : ℕ → ℝ} {φ : ℝ → ℝ≥0∞} {p r : ℕ}
    {t t' : ℝ} (ht : t ∈ slopeInterval a φ p) (ht' : t' ∈ slopeInterval a φ r) (heq : t = t') :
    ((p : ℝ), a p) ∈ supportingSegment a φ t ∧ ((r : ℝ), a r) ∈ supportingSegment a φ t := by
  subst heq; exact ⟨(mem_slopeInterval_iff.mp ht).2, (mem_slopeInterval_iff.mp ht').2⟩

/-- Under `IsRegularizingFun φ` or `(φ = ⊤ ∧ slopeLiminf a ≠ ⊥)`, `slopeInterval a φ 0` contains
an entire left half-line `(-∞, t₀]`. -/
theorem exists_Iic_subset_slopeInterval_zero {a : ℕ → ℝ} {φ : ℝ → ℝ≥0∞}
    (hφ : IsRegularizingFun φ ∨ (φ = ⊤ ∧ slopeLiminf a ≠ ⊥)) :
    ∃ t₀ ∈ regularizingDomain a φ, Set.Iic t₀ ⊆ slopeInterval a φ 0 := by
  have hpair : (IsRegularizingFun φ ∨ φ = ⊤) ∧ (regularizingDomain a φ).Nonempty := by
    rcases hφ with hreg | ⟨rfl, hne⟩
    · exact ⟨Or.inl hreg, hreg.regularizingDomain_nonempty a⟩
    · exact ⟨Or.inr rfl, regularizingDomain_top_nonempty_iff.mpr hne⟩
  obtain ⟨t₀, ht₀_dom, hlow⟩ := exists_le_supportingSegment_eq_singleton_zero hpair.1 hpair.2
  refine ⟨t₀, ht₀_dom, fun t ht ↦ ?_⟩
  obtain ⟨ht_dom, hset, -⟩ := hlow t ht
  have hmem : 0 ∈ {p : ℕ | ((p : ℝ), a p) ∈ supportingSegment a φ t} := by rw [hset]; rfl
  have h0 : (((0 : ℕ) : ℝ), a 0) ∈ supportingSegment a φ t := hmem
  exact mem_slopeInterval_iff.mpr ⟨ht_dom, h0⟩

/-- Under `IsRegularizingFun φ` or `(φ = ⊤ ∧ slopeLiminf a ≠ ⊥)`, `slopeInterval a φ 0` is
nonempty. -/
theorem slopeInterval_zero_nonempty {a : ℕ → ℝ} {φ : ℝ → ℝ≥0∞}
    (hφ : IsRegularizingFun φ ∨ (φ = ⊤ ∧ slopeLiminf a ≠ ⊥)) :
    (slopeInterval a φ 0).Nonempty := by
  obtain ⟨t₀, _, hsub⟩ := exists_Iic_subset_slopeInterval_zero hφ; exact ⟨t₀, hsub le_rfl⟩

/-- Under `IsRegularizingFun φ` or `(φ = ⊤ ∧ slopeLiminf a ≠ ⊥)`, `slopeInterval a φ 0` is not
bounded below. -/
theorem not_bddBelow_slopeInterval_zero {a : ℕ → ℝ} {φ : ℝ → ℝ≥0∞}
    (hφ : IsRegularizingFun φ ∨ (φ = ⊤ ∧ slopeLiminf a ≠ ⊥)) :
    ¬ BddBelow (slopeInterval a φ 0) := by
  obtain ⟨t₀, _, hsub⟩ := exists_Iic_subset_slopeInterval_zero hφ
  rintro ⟨b, hb⟩
  have hmem := hsub (show min t₀ (b - 1) ≤ t₀ from min_le_left _ _)
  linarith [hb hmem, min_le_right t₀ (b - 1)]

/-- For `1 ≤ p` with `IsPrincipalIndex a φ p`, `slopeInterval a φ p` is nonempty. -/
theorem slopeInterval_nonempty_of_one_le {a : ℕ → ℝ} {φ : ℝ → ℝ≥0∞} {p : ℕ} (hp1 : 1 ≤ p)
    (hp : IsPrincipalIndex a φ p) : (slopeInterval a φ p).Nonempty := by
  rcases isPrincipalIndex_iff_zero_or_nonempty.mp hp with rfl | hne
  · omega
  · exact hne

/-- For `1 ≤ p` with `IsPrincipalIndex a φ p` (under `IsRegularizingFun φ ∨ φ = ⊤`),
`slopeInterval a φ p` is bounded below. -/
theorem bddBelow_slopeInterval_of_one_le {a : ℕ → ℝ} {φ : ℝ → ℝ≥0∞}
    (hφ : IsRegularizingFun φ ∨ φ = ⊤) {p : ℕ} (hp1 : 1 ≤ p) (hp : IsPrincipalIndex a φ p) :
    BddBelow (slopeInterval a φ p) := by
  obtain ⟨t₁, ht₁⟩ := slopeInterval_nonempty_of_one_le hp1 hp
  obtain ⟨t₀, _, hlow⟩ := exists_le_supportingSegment_eq_singleton_zero hφ
    ⟨t₁, (mem_slopeInterval_iff.mp ht₁).1⟩
  refine ⟨t₀, fun t ht ↦ ?_⟩
  by_contra hlt
  have hset := (hlow t (not_le.mp hlt).le).2.1
  have hp_mem : p ∈ {q : ℕ | ((q : ℝ), a q) ∈ supportingSegment a φ t} :=
    (mem_slopeInterval_iff.mp ht).2
  rw [hset, Set.mem_singleton_iff] at hp_mem; omega

/-- Left-closedness: for `1 ≤ p` with `IsPrincipalIndex a φ p` (under
`IsRegularizingFun φ ∨ φ = ⊤`), `sInf (slopeInterval a φ p)` belongs to `slopeInterval a φ p`. -/
theorem sInf_mem_slopeInterval {a : ℕ → ℝ} {φ : ℝ → ℝ≥0∞}
    (hφ : IsRegularizingFun φ ∨ φ = ⊤) {p : ℕ} (hp1 : 1 ≤ p) (hp : IsPrincipalIndex a φ p) :
    sInf (slopeInterval a φ p) ∈ slopeInterval a φ p := by
  set S := slopeInterval a φ p
  set τ := sInf S
  have hne : S.Nonempty := slopeInterval_nonempty_of_one_le hp1 hp
  have hbdd : BddBelow S := bddBelow_slopeInterval_of_one_le hφ hp1 hp
  have hmono : Monotone φ := monotone_of_reg_or_top hφ
  have ⟨t₁, ht₁⟩ := hne
  have hτ_le_t₁ : τ ≤ t₁ := csInf_le hbdd ht₁
  have ht₁_dom : t₁ ∈ regularizingDomain a φ := (mem_slopeInterval_iff.mp ht₁).1
  have hτ_dom : τ ∈ regularizingDomain a φ := by
    rw [mem_regularizingDomain_iff] at ht₁_dom ⊢
    rcases ht₁_dom with hfin | ⟨rfl, hlim⟩
    · exact Or.inl (lt_of_le_of_lt (hmono hτ_le_t₁) hfin)
    · exact Or.inr ⟨rfl, lt_of_le_of_lt (EReal.coe_le_coe_iff.mpr hτ_le_t₁) hlim⟩
  have hex_close : ∀ δ : ℝ, 0 < δ → ∃ t ∈ S, t < τ + δ := fun δ hδ ↦ by
    by_contra! hall; linarith [le_csInf hne hall]
  have hp_τ : (p : ℝ≥0∞) ≤ φ τ := by
    rcases hφ with hreg | rfl
    · by_contra hlt; push Not at hlt
      have hτ_lt : τ ∈ {t : ℝ | (t : EReal) < blowupPoint φ} := by
        rwa [← hreg.regularizingDomain_eq a]
      have hcont : ContinuousAt φ τ :=
        hreg.continuousOn.continuousAt ((isOpen_lt_ereal _).mem_nhds hτ_lt)
      obtain ⟨δ, hδ, hball⟩ :=
        Metric.eventually_nhds_iff.mp (hcont.eventually (Iio_mem_nhds hlt))
      obtain ⟨t, htS, ht_lt⟩ := hex_close δ hδ
      have hτ_le_t : τ ≤ t := csInf_le hbdd htS
      have hdist : dist t τ < δ := by rw [Real.dist_eq, abs_of_nonneg (by linarith)]; linarith
      exact not_le_of_gt (hball hdist)
        (point_mem_supportingSegment_iff.mp (mem_slopeInterval_iff.mp htS).2).1
    · exact le_top
  refine mem_slopeInterval_iff.mpr ⟨hτ_dom, point_mem_supportingSegment_iff.mpr ⟨hp_τ,
    le_antisymm ?_ (supportingIntercept_le hτ_dom hp_τ)⟩⟩
  rw [supportingIntercept_apply]
  have : Nonempty {q : ℕ // (q : ℝ≥0∞) ≤ φ τ} := nonempty_stripeIndex φ τ
  refine le_ciInf fun ⟨q, hq_τ⟩ ↦ ?_
  change a p - (p : ℝ) * τ ≤ a q - (q : ℝ) * τ
  by_contra hlt; push Not at hlt
  have hcont : ContinuousAt (fun s : ℝ ↦ (a p - (p : ℝ) * s) - (a q - (q : ℝ) * s)) τ := by
    fun_prop
  have hgap0 : (0 : ℝ) < (a p - (p : ℝ) * τ) - (a q - (q : ℝ) * τ) := by linarith
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp (hcont.eventually (Ioi_mem_nhds hgap0))
  obtain ⟨t, htS, ht_lt⟩ := hex_close δ hδ
  have hτ_le_t : τ ≤ t := csInf_le hbdd htS
  have hdist : dist t τ < δ := by rw [Real.dist_eq, abs_of_nonneg (by linarith)]; linarith
  obtain ⟨ht_dom, ht_seg⟩ := mem_slopeInterval_iff.mp htS
  have hle_t : a p - (p : ℝ) * t ≤ a q - (q : ℝ) * t :=
    (point_mem_supportingSegment_iff.mp ht_seg).2 ▸
      supportingIntercept_le ht_dom (le_trans hq_τ (hmono hτ_le_t))
  have hpos : 0 < (a p - (p : ℝ) * t) - (a q - (q : ℝ) * t) := hball hdist
  linarith

/-- Whenever a larger principal index `r > p` exists (under monotone `φ`), `slopeInterval a φ p`
is bounded above. -/
theorem bddAbove_slopeInterval_of_exists_gt {a : ℕ → ℝ} {φ : ℝ → ℝ≥0∞} (hφ : Monotone φ) {p : ℕ}
    (hex : ∃ r > p, IsPrincipalIndex a φ r) : BddAbove (slopeInterval a φ p) := by
  obtain ⟨r, hpr, hr⟩ := hex
  obtain ⟨t', ht'⟩ := slopeInterval_nonempty_of_one_le (by omega) hr
  exact ⟨t', fun t ht ↦ le_of_mem_slopeInterval_of_lt hφ hpr ht ht'⟩

/-- For any regularizing function `φ` and any index `p`, `slopeInterval a φ p` is bounded above.
-/
theorem IsRegularizingFun.bddAbove_slopeInterval {φ : ℝ → ℝ≥0∞} (hφ : IsRegularizingFun φ)
    (a : ℕ → ℝ) (p : ℕ) : BddAbove (slopeInterval a φ p) := by
  rcases hφ.blowupPoint_cases with ⟨hT, -⟩ | ⟨T₀, hT, -⟩
  · obtain ⟨r, hr, hpr⟩ := Set.infinite_iff_exists_gt.mp (hφ.infinite_principalIndex hT a) p
    exact bddAbove_slopeInterval_of_exists_gt hφ.monotone ⟨r, hpr, hr⟩
  · refine ⟨T₀, fun t ht ↦ le_of_lt ?_⟩
    have ht_dom := (mem_slopeInterval_iff.mp ht).1
    rwa [hφ.regularizingDomain_eq_Iio hT a] at ht_dom

/-- For `φ = ⊤` and finite `slopeLiminf a = a_ι`, `slopeInterval a ⊤ p` is bounded above. -/
theorem bddAbove_slopeInterval_top_of_slopeLiminf_eq_coe {a : ℕ → ℝ} {a_ι : ℝ}
    (ha : slopeLiminf a = (a_ι : EReal)) (p : ℕ) : BddAbove (slopeInterval a ⊤ p) :=
  ⟨a_ι, fun t ht ↦ by
    have ht_dom := (mem_slopeInterval_iff.mp ht).1
    rw [regularizingDomain_top, ha] at ht_dom
    exact (EReal.coe_lt_coe_iff.mp ht_dom).le⟩

private lemma mem_prev_of_lt_sInf {a : ℕ → ℝ} {φ : ℝ → ℝ≥0∞}
    (hφ : IsRegularizingFun φ ∨ φ = ⊤) {r : ℕ} (hr0 : 0 < r) (hr : IsPrincipalIndex a φ r)
    {t : ℝ} (ht_lt : t < sInf (slopeInterval a φ r))
    (hq_bound : prevPrincipalIndex a φ r ≠ 0 →
      ∃ s ∈ slopeInterval a φ (prevPrincipalIndex a φ r), s < t) :
    t ∈ slopeInterval a φ (prevPrincipalIndex a φ r) := by
  have hmono : Monotone φ := monotone_of_reg_or_top hφ
  have hτ_mem : sInf (slopeInterval a φ r) ∈ slopeInterval a φ r :=
    sInf_mem_slopeInterval hφ hr0 hr
  have hτ_dom : sInf (slopeInterval a φ r) ∈ regularizingDomain a φ :=
    (mem_slopeInterval_iff.mp hτ_mem).1
  have ht_dom : t ∈ regularizingDomain a φ := by
    rw [mem_regularizingDomain_iff] at hτ_dom ⊢
    rcases hτ_dom with hfin | ⟨rfl, hlim⟩
    · exact Or.inl (lt_of_le_of_lt (hmono ht_lt.le) hfin)
    · exact Or.inr ⟨rfl, lt_trans (EReal.coe_lt_coe_iff.mpr ht_lt) hlim⟩
  obtain ⟨k, hk_seg⟩ := supportingSegment_nonempty ht_dom
  have ht_k : t ∈ slopeInterval a φ k := mem_slopeInterval_iff.mpr ⟨ht_dom, hk_seg⟩
  have hk_lt_r : k < r := by
    by_contra hkr
    rcases eq_or_lt_of_le (not_lt.mp hkr) with heq | hgt
    · rw [← heq] at ht_k
      linarith [csInf_le (bddBelow_slopeInterval_of_one_le hφ hr0 hr) ht_k]
    · linarith [le_of_mem_slopeInterval_of_lt hmono hgt hτ_mem ht_k]
  set q := prevPrincipalIndex a φ r
  have hk_le_q : k ≤ q :=
    le_prevPrincipalIndex hk_lt_r (isPrincipalIndex_of_mem_slopeInterval ht_k)
  rcases eq_or_lt_of_le hk_le_q with rfl | hk_lt_q
  · exact ht_k
  · obtain ⟨s, hs_q, hs_lt⟩ := hq_bound (by omega)
    linarith [le_of_mem_slopeInterval_of_lt hmono hk_lt_q ht_k hs_q]

/-- If `0 = prevPrincipalIndex a φ r` for principal `r > 0`, then
`Set.Iio (sInf (slopeInterval a φ r)) ⊆ slopeInterval a φ 0`. -/
theorem Iio_subset_slopeInterval_zero_of_prevPrincipalIndex {a : ℕ → ℝ} {φ : ℝ → ℝ≥0∞}
    (hφ : IsRegularizingFun φ ∨ φ = ⊤) {r : ℕ} (hr0 : 0 < r) (hr : IsPrincipalIndex a φ r)
    (hq0 : prevPrincipalIndex a φ r = 0) :
    Set.Iio (sInf (slopeInterval a φ r)) ⊆ slopeInterval a φ 0 := fun t ht ↦ by
  rw [← hq0]; exact mem_prev_of_lt_sInf hφ hr0 hr ht fun hne ↦ absurd hq0 hne

/-- If `1 ≤ prevPrincipalIndex a φ r` for principal `r > 0`, then
`Set.Ico (sInf (slopeInterval a φ q)) (sInf (slopeInterval a φ r)) ⊆ slopeInterval a φ q`. -/
theorem Ico_subset_slopeInterval_of_prevPrincipalIndex {a : ℕ → ℝ} {φ : ℝ → ℝ≥0∞}
    (hφ : IsRegularizingFun φ ∨ φ = ⊤) {r : ℕ} (hr0 : 0 < r) (hr : IsPrincipalIndex a φ r)
    (hq1 : 1 ≤ prevPrincipalIndex a φ r) :
    Set.Ico (sInf (slopeInterval a φ (prevPrincipalIndex a φ r)))
      (sInf (slopeInterval a φ r)) ⊆ slopeInterval a φ (prevPrincipalIndex a φ r) := by
  have hq_inf := sInf_mem_slopeInterval hφ hq1 (isPrincipalIndex_prevPrincipalIndex a φ hr0)
  intro t ht
  rcases eq_or_lt_of_le ht.1 with heq | hgt
  · rwa [← heq]
  · exact mem_prev_of_lt_sInf hφ hr0 hr ht.2 fun _ ↦ ⟨_, hq_inf, hgt⟩

/-- Adjacency of consecutive principal slope intervals: for principal `r > 0` with predecessor
`q = prevPrincipalIndex a φ r`, `principalSlope a φ q = sInf (slopeInterval a φ r)`. -/
theorem principalSlope_prevPrincipalIndex_eq_sInf {a : ℕ → ℝ} {φ : ℝ → ℝ≥0∞}
    (hφ : IsRegularizingFun φ ∨ φ = ⊤) {r : ℕ} (hr0 : 0 < r) (hr : IsPrincipalIndex a φ r) :
    principalSlope a φ (prevPrincipalIndex a φ r) = sInf (slopeInterval a φ r) := by
  set q := prevPrincipalIndex a φ r
  set τ := sInf (slopeInterval a φ r)
  have hτ_mem : τ ∈ slopeInterval a φ r := sInf_mem_slopeInterval hφ hr0 hr
  have hupper : ∀ t ∈ slopeInterval a φ q, t ≤ τ := fun t ht ↦
    le_of_mem_slopeInterval_of_lt (monotone_of_reg_or_top hφ) (prevPrincipalIndex_lt a φ hr0)
      ht hτ_mem
  have hbdd : BddAbove (slopeInterval a φ q) := ⟨τ, hupper⟩
  rw [principalSlope_apply]
  rcases Nat.eq_zero_or_pos q with hq0 | hq1
  · have hsub : Set.Iio τ ⊆ slopeInterval a φ q :=
      hq0 ▸ Iio_subset_slopeInterval_zero_of_prevPrincipalIndex hφ hr0 hr hq0
    apply le_antisymm (csSup_le ⟨τ - 1, hsub (by simp)⟩ hupper)
    rw [← csSup_Iio (a := τ)]
    exact csSup_le ⟨τ - 1, by simp⟩ fun t ht ↦ le_csSup hbdd (hsub ht)
  · have hq_inf := sInf_mem_slopeInterval hφ hq1 (isPrincipalIndex_prevPrincipalIndex a φ hr0)
    apply le_antisymm (csSup_le ⟨_, hq_inf⟩ hupper)
    rcases eq_or_lt_of_le (hupper _ hq_inf) with heq | hlt
    · exact heq ▸ le_csSup hbdd hq_inf
    · rw [← csSup_Ico hlt]
      exact csSup_le ⟨_, Set.left_mem_Ico.mpr hlt⟩ fun t ht ↦
        le_csSup hbdd (Ico_subset_slopeInterval_of_prevPrincipalIndex hφ hr0 hr hq1 ht)

/-- When `1 ≤ q = prevPrincipalIndex a φ r` and `r` is not a discontinuity index,
`slopeInterval a φ q` is the closed interval `[sInf I(q), sInf I(r)]`. -/
theorem slopeInterval_eq_Icc_of_not_isDiscontinuityIndex {a : ℕ → ℝ} {φ : ℝ → ℝ≥0∞}
    (hφ : IsRegularizingFun φ ∨ φ = ⊤) {r : ℕ} (hr0 : 0 < r) (hr : IsPrincipalIndex a φ r)
    (hq1 : 1 ≤ prevPrincipalIndex a φ r) (hnd : ¬ IsDiscontinuityIndex a φ r) :
    slopeInterval a φ (prevPrincipalIndex a φ r) =
      Set.Icc (sInf (slopeInterval a φ (prevPrincipalIndex a φ r)))
        (sInf (slopeInterval a φ r)) := by
  set q := prevPrincipalIndex a φ r
  have hq_prin := isPrincipalIndex_prevPrincipalIndex a φ hr0
  have hbdd := bddBelow_slopeInterval_of_one_le hφ hq1 hq_prin
  have hτ_mem := sInf_mem_slopeInterval hφ hr0 hr
  have hτ_q : sInf (slopeInterval a φ r) ∈ slopeInterval a φ q := by
    by_contra hnot
    exact hnd (isDiscontinuityIndex_iff.mpr ⟨hr, hr0, hnot⟩)
  ext t
  refine ⟨fun ht ↦ ⟨csInf_le hbdd ht, le_of_mem_slopeInterval_of_lt (monotone_of_reg_or_top hφ)
    (prevPrincipalIndex_lt a φ hr0) ht hτ_mem⟩, fun ht ↦ ?_⟩
  rcases eq_or_lt_of_le ht.2 with rfl | hlt
  · exact hτ_q
  · exact Ico_subset_slopeInterval_of_prevPrincipalIndex hφ hr0 hr hq1 ⟨ht.1, hlt⟩

/-- When `1 ≤ q = prevPrincipalIndex a φ r` and `r` is a discontinuity index,
`slopeInterval a φ q` is the half-open interval `[sInf I(q), sInf I(r))`. -/
theorem slopeInterval_eq_Ico_of_isDiscontinuityIndex {a : ℕ → ℝ} {φ : ℝ → ℝ≥0∞}
    (hφ : IsRegularizingFun φ ∨ φ = ⊤) {r : ℕ} (hr0 : 0 < r) (hr : IsPrincipalIndex a φ r)
    (hq1 : 1 ≤ prevPrincipalIndex a φ r) (hd : IsDiscontinuityIndex a φ r) :
    slopeInterval a φ (prevPrincipalIndex a φ r) =
      Set.Ico (sInf (slopeInterval a φ (prevPrincipalIndex a φ r)))
        (sInf (slopeInterval a φ r)) := by
  set q := prevPrincipalIndex a φ r
  have hq_prin := isPrincipalIndex_prevPrincipalIndex a φ hr0
  have hbdd := bddBelow_slopeInterval_of_one_le hφ hq1 hq_prin
  have hτ_mem := sInf_mem_slopeInterval hφ hr0 hr
  have hτ_not : sInf (slopeInterval a φ r) ∉ slopeInterval a φ q :=
    (isDiscontinuityIndex_iff.mp hd).2.2
  ext t
  refine ⟨fun ht ↦ ⟨csInf_le hbdd ht, ?_⟩, fun ht ↦
    Ico_subset_slopeInterval_of_prevPrincipalIndex hφ hr0 hr hq1 ht⟩
  refine lt_of_le_of_ne (le_of_mem_slopeInterval_of_lt (monotone_of_reg_or_top hφ)
    (prevPrincipalIndex_lt a φ hr0) ht hτ_mem) ?_
  rintro rfl; exact hτ_not ht

/-- When `0 = prevPrincipalIndex a φ r` and `r` is not a discontinuity index,
`slopeInterval a φ 0` is `(-∞, sInf I(r)]`. -/
theorem slopeInterval_zero_eq_Iic_of_not_isDiscontinuityIndex {a : ℕ → ℝ} {φ : ℝ → ℝ≥0∞}
    (hφ : IsRegularizingFun φ ∨ φ = ⊤) {r : ℕ} (hr0 : 0 < r) (hr : IsPrincipalIndex a φ r)
    (hq0 : prevPrincipalIndex a φ r = 0) (hnd : ¬ IsDiscontinuityIndex a φ r) :
    slopeInterval a φ 0 = Set.Iic (sInf (slopeInterval a φ r)) := by
  have hτ_mem := sInf_mem_slopeInterval hφ hr0 hr
  have hτ_0 : sInf (slopeInterval a φ r) ∈ slopeInterval a φ 0 := by
    by_contra hnot
    exact hnd (isDiscontinuityIndex_iff.mpr ⟨hr, hr0, by rw [hq0]; exact hnot⟩)
  ext t
  refine ⟨fun ht ↦ le_of_mem_slopeInterval_of_lt (monotone_of_reg_or_top hφ) hr0 ht hτ_mem,
    fun ht ↦ ?_⟩
  rcases eq_or_lt_of_le ht with rfl | hlt
  · exact hτ_0
  · exact Iio_subset_slopeInterval_zero_of_prevPrincipalIndex hφ hr0 hr hq0 hlt

/-- When `0 = prevPrincipalIndex a φ r` and `r` is a discontinuity index, `slopeInterval a φ 0` is
`(-∞, sInf I(r))`. -/
theorem slopeInterval_zero_eq_Iio_of_isDiscontinuityIndex {a : ℕ → ℝ} {φ : ℝ → ℝ≥0∞}
    (hφ : IsRegularizingFun φ ∨ φ = ⊤) {r : ℕ} (hr0 : 0 < r) (hr : IsPrincipalIndex a φ r)
    (hq0 : prevPrincipalIndex a φ r = 0) (hd : IsDiscontinuityIndex a φ r) :
    slopeInterval a φ 0 = Set.Iio (sInf (slopeInterval a φ r)) := by
  have hτ_mem := sInf_mem_slopeInterval hφ hr0 hr
  have hτ_not : sInf (slopeInterval a φ r) ∉ slopeInterval a φ 0 := by
    simpa [hq0] using (isDiscontinuityIndex_iff.mp hd).2.2
  ext t
  refine ⟨fun ht ↦ lt_of_le_of_ne
    (le_of_mem_slopeInterval_of_lt (monotone_of_reg_or_top hφ) hr0 ht hτ_mem) ?_,
    fun ht ↦ Iio_subset_slopeInterval_zero_of_prevPrincipalIndex hφ hr0 hr hq0 ht⟩
  rintro rfl; exact hτ_not ht

private lemma max_slopeInterval_of_finite {a : ℕ → ℝ} {φ : ℝ → ℝ≥0∞} {L : ℝ}
    (hφ : IsRegularizingFun φ ∨ φ = ⊤) (hdom : regularizingDomain a φ = Set.Iio L)
    (hfin : {p : ℕ | IsPrincipalIndex a φ p}.Finite) :
    let p₀ := sSup {p : ℕ | IsPrincipalIndex a φ p}
    (p₀ = 0 → slopeInterval a φ 0 = Set.Iio L) ∧
      (1 ≤ p₀ → slopeInterval a φ p₀ = Set.Ico (sInf (slopeInterval a φ p₀)) L) ∧
      principalSlope a φ p₀ = L := by
  intro p₀
  have hmono : Monotone φ := monotone_of_reg_or_top hφ
  have hp₀_prin : IsPrincipalIndex a φ p₀ := isPrincipalIndex_sSup_of_finite hfin
  have hmax : ∀ k : ℕ, IsPrincipalIndex a φ k → k ≤ p₀ := fun k hk ↦ le_csSup hfin.bddAbove hk
  have h0_eq : p₀ = 0 → slopeInterval a φ 0 = Set.Iio L := fun hp₀0 ↦ by
    ext t
    refine ⟨fun ht ↦ hdom ▸ (mem_slopeInterval_iff.mp ht).1, fun htL ↦ ?_⟩
    have ht_dom : t ∈ regularizingDomain a φ := hdom.symm ▸ htL
    obtain ⟨k, hk_seg⟩ := supportingSegment_nonempty ht_dom
    have hk0 : k = 0 := by
      have := hmax k (isPrincipalIndex_iff.mpr (Or.inr ⟨t, ht_dom, hk_seg⟩)); omega
    exact hk0 ▸ mem_slopeInterval_iff.mpr ⟨ht_dom, hk_seg⟩
  have h1_eq : 1 ≤ p₀ → slopeInterval a φ p₀ = Set.Ico (sInf (slopeInterval a φ p₀)) L :=
    fun hp₀1 ↦ by
      have hinf_mem := sInf_mem_slopeInterval hφ hp₀1 hp₀_prin
      have hbdd := bddBelow_slopeInterval_of_one_le hφ hp₀1 hp₀_prin
      ext t
      refine ⟨fun ht ↦ ⟨csInf_le hbdd ht,
        Set.mem_Iio.mp (hdom ▸ (mem_slopeInterval_iff.mp ht).1)⟩, ?_⟩
      rintro ⟨ht_ge, htL⟩
      rcases eq_or_lt_of_le ht_ge with rfl | hgt
      · exact hinf_mem
      have ht_dom : t ∈ regularizingDomain a φ := hdom.symm ▸ htL
      obtain ⟨k, hk_seg⟩ := supportingSegment_nonempty ht_dom
      have ht_k : t ∈ slopeInterval a φ k := mem_slopeInterval_iff.mpr ⟨ht_dom, hk_seg⟩
      have hk_le : k ≤ p₀ := hmax k (isPrincipalIndex_of_mem_slopeInterval ht_k)
      have hp₀_le : p₀ ≤ k := by
        by_contra hlt
        linarith [le_of_mem_slopeInterval_of_lt hmono (not_le.mp hlt) ht_k hinf_mem]
      rwa [le_antisymm hp₀_le hk_le]
  refine ⟨h0_eq, h1_eq, ?_⟩
  rw [principalSlope_apply]
  rcases Nat.eq_zero_or_pos p₀ with hp₀0 | hp₀1
  · rw [hp₀0, h0_eq hp₀0, csSup_Iio]
  · have hlt_L : sInf (slopeInterval a φ p₀) < L := Set.mem_Iio.mp
      (hdom ▸ (mem_slopeInterval_iff.mp (sInf_mem_slopeInterval hφ hp₀1 hp₀_prin)).1)
    rw [h1_eq hp₀1, csSup_Ico hlt_L]

/-- For finite-blow-up `IsRegularizingFun φ` (`blowupPoint φ = T₀`) with finitely many principal
indices and largest principal index `p₀`, `slopeInterval a φ p₀` is `[sInf I(p₀), T₀)` (when
`1 ≤ p₀`) or `(-∞, T₀)` (when `p₀ = 0`). -/
theorem IsRegularizingFun.slopeInterval_max_eq_of_finite {φ : ℝ → ℝ≥0∞}
    (hφ : IsRegularizingFun φ) {T₀ : ℝ} (hT : blowupPoint φ = (T₀ : EReal)) {a : ℕ → ℝ}
    (hfin : {p : ℕ | IsPrincipalIndex a φ p}.Finite) :
    let p₀ := sSup {p : ℕ | IsPrincipalIndex a φ p}
    (p₀ = 0 → slopeInterval a φ 0 = Set.Iio T₀) ∧
      (1 ≤ p₀ → slopeInterval a φ p₀ = Set.Ico (sInf (slopeInterval a φ p₀)) T₀) := by
  have h := max_slopeInterval_of_finite (Or.inl hφ) (hφ.regularizingDomain_eq_Iio hT a) hfin
  exact ⟨h.1, h.2.1⟩

/-- For finite-blow-up `IsRegularizingFun φ` (`blowupPoint φ = T₀`) with finitely many principal
indices and largest principal index `p₀`, `principalSlope a φ p₀ = T₀`. -/
theorem IsRegularizingFun.principalSlope_max_eq_of_finite {φ : ℝ → ℝ≥0∞}
    (hφ : IsRegularizingFun φ) {T₀ : ℝ} (hT : blowupPoint φ = (T₀ : EReal)) {a : ℕ → ℝ}
    (hfin : {p : ℕ | IsPrincipalIndex a φ p}.Finite) :
    principalSlope a φ (sSup {p : ℕ | IsPrincipalIndex a φ p}) = T₀ :=
  (max_slopeInterval_of_finite (Or.inl hφ) (hφ.regularizingDomain_eq_Iio hT a) hfin).2.2

/-- For `φ = ⊤` with `slopeLiminf a = a_ι` and finitely many principal indices with largest
principal index `p₀`, `slopeInterval a ⊤ p₀` is `[sInf I(p₀), a_ι)` (when `1 ≤ p₀`) or
`(-∞, a_ι)` (when `p₀ = 0`). -/
theorem slopeInterval_top_max_eq_of_finite {a : ℕ → ℝ} {a_ι : ℝ}
    (ha : slopeLiminf a = (a_ι : EReal)) (hfin : {p : ℕ | IsPrincipalIndex a ⊤ p}.Finite) :
    let p₀ := sSup {p : ℕ | IsPrincipalIndex a ⊤ p}
    (p₀ = 0 → slopeInterval a ⊤ 0 = Set.Iio a_ι) ∧
      (1 ≤ p₀ → slopeInterval a ⊤ p₀ = Set.Ico (sInf (slopeInterval a ⊤ p₀)) a_ι) := by
  have hdom : regularizingDomain a ⊤ = Set.Iio a_ι := by
    rw [regularizingDomain_top, ha]; ext t; exact EReal.coe_lt_coe_iff
  have h := max_slopeInterval_of_finite (Or.inr rfl) hdom hfin
  exact ⟨h.1, h.2.1⟩

/-- For `φ = ⊤` with `slopeLiminf a = a_ι` and finitely many principal indices with largest
principal index `p₀`, `principalSlope a ⊤ p₀ = a_ι`. -/
theorem principalSlope_top_max_eq_of_finite {a : ℕ → ℝ} {a_ι : ℝ}
    (ha : slopeLiminf a = (a_ι : EReal)) (hfin : {p : ℕ | IsPrincipalIndex a ⊤ p}.Finite) :
    principalSlope a ⊤ (sSup {p : ℕ | IsPrincipalIndex a ⊤ p}) = a_ι := by
  have hdom : regularizingDomain a ⊤ = Set.Iio a_ι := by
    rw [regularizingDomain_top, ha]; ext t; exact EReal.coe_lt_coe_iff
  exact (max_slopeInterval_of_finite (Or.inr rfl) hdom hfin).2.2

/-- When `φ = ⊤` and `slopeLiminf a = ⊥`, all slope intervals `slopeInterval a ⊤ p` are empty in
`ℝ`. -/
theorem slopeInterval_top_eq_empty_of_slopeLiminf_eq_bot {a : ℕ → ℝ}
    (ha : slopeLiminf a = ⊥) (p : ℕ) : slopeInterval a ⊤ p = ∅ := by
  ext t; simp [mem_slopeInterval_iff, regularizingDomain_top, ha]

/-- For every `M ∈ regularizingDomain a φ`, all sufficiently large principal indices `p` satisfy
`M ≤ sInf (slopeInterval a φ p)`. -/
theorem exists_index_le_sInf_of_mem_domain {a : ℕ → ℝ} {φ : ℝ → ℝ≥0∞}
    (hφ : IsRegularizingFun φ ∨ φ = ⊤) {M : ℝ} (hM : M ∈ regularizingDomain a φ) :
    ∃ N : ℕ, ∀ p ≥ N, IsPrincipalIndex a φ p → M ≤ sInf (slopeInterval a φ p) := by
  obtain ⟨r, hr_seg⟩ := supportingSegment_nonempty hM
  refine ⟨r + 1, fun p hpN hp ↦ le_of_mem_slopeInterval_of_lt (monotone_of_reg_or_top hφ)
    (by omega : r < p) (mem_slopeInterval_iff.mpr ⟨hM, hr_seg⟩)
    (sInf_mem_slopeInterval hφ (by omega) hp)⟩

/-- When `blowupPoint φ = ⊤`, the entry slopes `sInf (slopeInterval a φ p)` satisfy
`M ≤ sInf (slopeInterval a φ p)` for all sufficiently large principal indices `p`. -/
theorem IsRegularizingFun.exists_le_sInf_slopeInterval_of_blowupPoint_eq_top {φ : ℝ → ℝ≥0∞}
    (hφ : IsRegularizingFun φ) (hT : blowupPoint φ = ⊤) (a : ℕ → ℝ) (M : ℝ) :
    ∃ N : ℕ, ∀ p ≥ N, IsPrincipalIndex a φ p → M ≤ sInf (slopeInterval a φ p) :=
  exists_index_le_sInf_of_mem_domain (Or.inl hφ)
    ((hφ.regularizingDomain_eq_univ hT a).symm ▸ Set.mem_univ M)

/-- When `blowupPoint φ = ⊤`, `sInf (slopeInterval a φ p) → +∞` along principal indices. -/
theorem IsRegularizingFun.tendsto_sInf_slopeInterval_of_blowupPoint_eq_top {φ : ℝ → ℝ≥0∞}
    (hφ : IsRegularizingFun φ) (hT : blowupPoint φ = ⊤) (a : ℕ → ℝ) :
    Tendsto (fun p : ℕ ↦ sInf (slopeInterval a φ p))
      (atTop ⊓ 𝓟 {p : ℕ | IsPrincipalIndex a φ p}) atTop := by
  refine tendsto_atTop.mpr fun M ↦ ?_
  rw [eventually_inf_principal, Filter.eventually_atTop]
  exact hφ.exists_le_sInf_slopeInterval_of_blowupPoint_eq_top hT a M

/-- When `{p : ℕ | IsPrincipalIndex a φ p}` is infinite, every principal index `q` has a unique
immediate successor principal index `r > q` with `prevPrincipalIndex a φ r = q`. -/
theorem next_principalIndex_of_infinite {a : ℕ → ℝ} {φ : ℝ → ℝ≥0∞}
    (hinf : {p : ℕ | IsPrincipalIndex a φ p}.Infinite) (q : ℕ) (hq : IsPrincipalIndex a φ q) :
    ∃ r > q, IsPrincipalIndex a φ r ∧ prevPrincipalIndex a φ r = q := by
  classical
  obtain ⟨k, hk, hqk⟩ := Set.infinite_iff_exists_gt.mp hinf q
  let F : Finset ℕ := (Finset.Icc (q + 1) k).filter fun r ↦ IsPrincipalIndex a φ r
  have hF : F.Nonempty := ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hqk, le_rfl⟩, hk⟩⟩
  let r := F.min' hF
  have hrF := Finset.min'_mem F hF
  have hr_prin : IsPrincipalIndex a φ r := (Finset.mem_filter.mp hrF).2
  have hqr : q < r := (Finset.mem_Icc.mp (Finset.mem_filter.mp hrF).1).1
  refine ⟨r, hqr, hr_prin, le_antisymm ?_ (le_prevPrincipalIndex hqr hq)⟩
  rw [prevPrincipalIndex_def]
  refine csSup_le ⟨0, Nat.pos_of_ne_zero (by omega), isPrincipalIndex_zero a φ⟩ fun m hm ↦ ?_
  by_contra hlt
  have hmF : m ∈ F := Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr
    ⟨not_le.mp hlt, le_trans hm.1.le (Finset.mem_Icc.mp (Finset.mem_filter.mp hrF).1).2⟩, hm.2⟩
  exact not_le_of_gt hm.1 (Finset.min'_le F m hmF)

/-- When `{p : ℕ | IsPrincipalIndex a φ p}` is infinite (under `IsRegularizingFun φ ∨ φ = ⊤`),
`principalSlope a φ` is monotone along principal indices. -/
theorem principalSlope_mono_of_infinite {a : ℕ → ℝ} {φ : ℝ → ℝ≥0∞}
    (hφ : IsRegularizingFun φ ∨ φ = ⊤) (hinf : {p : ℕ | IsPrincipalIndex a φ p}.Infinite)
    {p q : ℕ} (hp : IsPrincipalIndex a φ p) (hq : IsPrincipalIndex a φ q) (hpq : p ≤ q) :
    principalSlope a φ p ≤ principalSlope a φ q := by
  rcases eq_or_lt_of_le hpq with rfl | hlt
  · exact le_rfl
  obtain ⟨r₁, hpr₁, hr₁, hprev₁⟩ := next_principalIndex_of_infinite hinf p hp
  obtain ⟨r₂, hqr₂, hr₂, hprev₂⟩ := next_principalIndex_of_infinite hinf q hq
  rw [← hprev₁, principalSlope_prevPrincipalIndex_eq_sInf hφ (by omega) hr₁,
    ← hprev₂, principalSlope_prevPrincipalIndex_eq_sInf hφ (by omega) hr₂]
  have hr₁_le_q : r₁ ≤ q := by
    by_contra hgt; have := le_prevPrincipalIndex (not_le.mp hgt) hq; omega
  exact le_of_mem_slopeInterval_of_lt (monotone_of_reg_or_top hφ) (lt_of_le_of_lt hr₁_le_q hqr₂)
    (sInf_mem_slopeInterval hφ (by omega) hr₁) (sInf_mem_slopeInterval hφ (by omega) hr₂)

private lemma tendsto_principalSlope_of_domain_Iio {a : ℕ → ℝ} {φ : ℝ → ℝ≥0∞} {L : ℝ}
    (hφ : IsRegularizingFun φ ∨ φ = ⊤) (hdom : regularizingDomain a φ = Set.Iio L)
    (hinf : {p : ℕ | IsPrincipalIndex a φ p}.Infinite) :
    (∀ p : ℕ, IsPrincipalIndex a φ p → principalSlope a φ p < L) ∧
      Tendsto (principalSlope a φ) (atTop ⊓ 𝓟 {p : ℕ | IsPrincipalIndex a φ p}) (𝓝 L) := by
  have hlt_L : ∀ p : ℕ, IsPrincipalIndex a φ p → principalSlope a φ p < L := fun p hp ↦ by
    obtain ⟨r, hpr, hr, hprev⟩ := next_principalIndex_of_infinite hinf p hp
    rw [← hprev, principalSlope_prevPrincipalIndex_eq_sInf hφ (by omega) hr]
    exact Set.mem_Iio.mp (hdom ▸ (mem_slopeInterval_iff.mp
      (sInf_mem_slopeInterval hφ (by omega) hr)).1)
  refine ⟨hlt_L, Metric.tendsto_nhds.mpr fun ε hε ↦ ?_⟩
  have hM_dom : L - ε / 2 ∈ regularizingDomain a φ := by rw [hdom, Set.mem_Iio]; linarith
  obtain ⟨N, hN⟩ := exists_index_le_sInf_of_mem_domain hφ hM_dom
  rw [eventually_inf_principal, Filter.eventually_atTop]
  refine ⟨N, fun p hpN hp ↦ ?_⟩
  obtain ⟨r, hpr, hr, hprev⟩ := next_principalIndex_of_infinite hinf p hp
  have hlow : L - ε / 2 ≤ principalSlope a φ p := by
    rw [← hprev, principalSlope_prevPrincipalIndex_eq_sInf hφ (by omega) hr]
    exact hN r (by omega) hr
  have hhigh : principalSlope a φ p < L := hlt_L p hp
  rw [Real.dist_eq, abs_of_neg (by linarith)]; linarith

private lemma tendsto_principalSlope_sub_sInf_of_domain_Iio {a : ℕ → ℝ} {φ : ℝ → ℝ≥0∞} {L : ℝ}
    (hφ : IsRegularizingFun φ ∨ φ = ⊤) (hdom : regularizingDomain a φ = Set.Iio L)
    (hinf : {p : ℕ | IsPrincipalIndex a φ p}.Infinite) :
    Tendsto (fun p : ℕ ↦ principalSlope a φ p - sInf (slopeInterval a φ p))
      (atTop ⊓ 𝓟 {p : ℕ | IsPrincipalIndex a φ p}) (𝓝 0) := by
  have hlt := (tendsto_principalSlope_of_domain_Iio hφ hdom hinf).1
  refine Metric.tendsto_nhds.mpr fun ε hε ↦ ?_
  have hM_dom : L - ε / 2 ∈ regularizingDomain a φ := by rw [hdom, Set.mem_Iio]; linarith
  obtain ⟨N, hN⟩ := exists_index_le_sInf_of_mem_domain hφ hM_dom
  rw [eventually_inf_principal, Filter.eventually_atTop]
  refine ⟨max N 1, fun p hpN hp ↦ ?_⟩
  have hp1 : 1 ≤ p := le_trans (le_max_right N 1) hpN
  have hpN' : N ≤ p := le_trans (le_max_left N 1) hpN
  have hlow : L - ε / 2 ≤ sInf (slopeInterval a φ p) := hN p hpN' hp
  have hbdd : BddAbove (slopeInterval a φ p) := by
    obtain ⟨r, hr, hpr⟩ := Set.infinite_iff_exists_gt.mp hinf p
    exact bddAbove_slopeInterval_of_exists_gt (monotone_of_reg_or_top hφ) ⟨r, hpr, hr⟩
  have hle_sup : sInf (slopeInterval a φ p) ≤ principalSlope a φ p := by
    rw [principalSlope_apply]
    exact le_csSup hbdd (sInf_mem_slopeInterval hφ hp1 hp)
  have hhigh : principalSlope a φ p < L := hlt p hp
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (sub_nonneg.mpr hle_sup)]
  linarith

/-- When `blowupPoint φ = T₀` and there are infinitely many principal indices,
`principalSlope a φ` lies strictly below `T₀` and increases to `T₀` along principal indices. -/
theorem IsRegularizingFun.tendsto_principalSlope_of_infinite {φ : ℝ → ℝ≥0∞}
    (hφ : IsRegularizingFun φ) {T₀ : ℝ} (hT : blowupPoint φ = (T₀ : EReal)) {a : ℕ → ℝ}
    (hinf : {p : ℕ | IsPrincipalIndex a φ p}.Infinite) :
    (∀ p : ℕ, IsPrincipalIndex a φ p → principalSlope a φ p < T₀) ∧
      Tendsto (principalSlope a φ) (atTop ⊓ 𝓟 {p : ℕ | IsPrincipalIndex a φ p}) (𝓝 T₀) :=
  tendsto_principalSlope_of_domain_Iio (Or.inl hφ) (hφ.regularizingDomain_eq_Iio hT a) hinf

/-- When `blowupPoint φ = T₀` and there are infinitely many principal indices, the slope interval
lengths `principalSlope a φ p - sInf (slopeInterval a φ p)` tend to `0` along principal indices.
-/
theorem IsRegularizingFun.tendsto_principalSlope_sub_sInf_of_infinite {φ : ℝ → ℝ≥0∞}
    (hφ : IsRegularizingFun φ) {T₀ : ℝ} (hT : blowupPoint φ = (T₀ : EReal)) {a : ℕ → ℝ}
    (hinf : {p : ℕ | IsPrincipalIndex a φ p}.Infinite) :
    Tendsto (fun p : ℕ ↦ principalSlope a φ p - sInf (slopeInterval a φ p))
      (atTop ⊓ 𝓟 {p : ℕ | IsPrincipalIndex a φ p}) (𝓝 0) :=
  tendsto_principalSlope_sub_sInf_of_domain_Iio (Or.inl hφ)
    (hφ.regularizingDomain_eq_Iio hT a) hinf

/-- When `φ = ⊤`, `slopeLiminf a = a_ι`, and there are infinitely many principal indices,
`principalSlope a ⊤` lies strictly below `a_ι` and increases to `a_ι` along principal indices. -/
theorem tendsto_principalSlope_top_of_infinite {a : ℕ → ℝ} {a_ι : ℝ}
    (ha : slopeLiminf a = (a_ι : EReal)) (hinf : {p : ℕ | IsPrincipalIndex a ⊤ p}.Infinite) :
    (∀ p : ℕ, IsPrincipalIndex a ⊤ p → principalSlope a ⊤ p < a_ι) ∧
      Tendsto (principalSlope a ⊤) (atTop ⊓ 𝓟 {p : ℕ | IsPrincipalIndex a ⊤ p}) (𝓝 a_ι) := by
  have hdom : regularizingDomain a ⊤ = Set.Iio a_ι := by
    rw [regularizingDomain_top, ha]; ext t; exact EReal.coe_lt_coe_iff
  exact tendsto_principalSlope_of_domain_Iio (Or.inr rfl) hdom hinf

/-- When `φ = ⊤`, `slopeLiminf a = a_ι`, and there are infinitely many principal indices, the
slope interval lengths `principalSlope a ⊤ p - sInf (slopeInterval a ⊤ p)` tend to `0` along
principal indices. -/
theorem tendsto_principalSlope_sub_sInf_top_of_infinite {a : ℕ → ℝ} {a_ι : ℝ}
    (ha : slopeLiminf a = (a_ι : EReal)) (hinf : {p : ℕ | IsPrincipalIndex a ⊤ p}.Infinite) :
    Tendsto (fun p : ℕ ↦ principalSlope a ⊤ p - sInf (slopeInterval a ⊤ p))
      (atTop ⊓ 𝓟 {p : ℕ | IsPrincipalIndex a ⊤ p}) (𝓝 0) := by
  have hdom : regularizingDomain a ⊤ = Set.Iio a_ι := by
    rw [regularizingDomain_top, ha]; ext t; exact EReal.coe_lt_coe_iff
  exact tendsto_principalSlope_sub_sInf_of_domain_Iio (Or.inr rfl) hdom hinf

/-! ### Section 5.4: Indices of discontinuity -/

/-- `0` is never an index of discontinuity. -/
theorem not_isDiscontinuityIndex_zero (a : ℕ → ℝ) (φ : ℝ → ℝ≥0∞) :
    ¬ IsDiscontinuityIndex a φ 0 := by simp [isDiscontinuityIndex_iff]

/-- If there are only finitely many principal indices, then there are only finitely many indices
of discontinuity. -/
theorem finite_isDiscontinuityIndex_of_finite_principalIndex {a : ℕ → ℝ} {φ : ℝ → ℝ≥0∞}
    (hfin : {p : ℕ | IsPrincipalIndex a φ p}.Finite) :
    {p : ℕ | IsDiscontinuityIndex a φ p}.Finite :=
  hfin.subset fun _ hd ↦ (isDiscontinuityIndex_iff.mp hd).1

/-- For any principal index `r > 0` (under `IsRegularizingFun φ ∨ φ = ⊤`),
`(r : ℝ≥0∞) ≤ φ (sInf (slopeInterval a φ r))`. -/
theorem natCast_le_apply_sInf_slopeInterval {a : ℕ → ℝ} {φ : ℝ → ℝ≥0∞}
    (hφ : IsRegularizingFun φ ∨ φ = ⊤) {r : ℕ} (hr0 : 0 < r) (hr : IsPrincipalIndex a φ r) :
    (r : ℝ≥0∞) ≤ φ (sInf (slopeInterval a φ r)) :=
  (point_mem_supportingSegment_iff.mp
    (mem_slopeInterval_iff.mp (sInf_mem_slopeInterval hφ hr0 hr)).2).1

private lemma sInf_mem_prev_of_lt_apply_aux {a : ℕ → ℝ} {φ : ℝ → ℝ≥0∞}
    (hφ : IsRegularizingFun φ ∨ φ = ⊤) {r : ℕ} (hr0 : 0 < r) (hr : IsPrincipalIndex a φ r)
    (hlt : (r : ℝ≥0∞) < φ (sInf (slopeInterval a φ r))) :
    sInf (slopeInterval a φ r) ∈ slopeInterval a φ (prevPrincipalIndex a φ r) := by
  set q := prevPrincipalIndex a φ r
  set τ := sInf (slopeInterval a φ r)
  have hτ_mem : τ ∈ slopeInterval a φ r := sInf_mem_slopeInterval hφ hr0 hr
  have hτ_dom : τ ∈ regularizingDomain a φ := (mem_slopeInterval_iff.mp hτ_mem).1
  have hq_lt_r : q < r := prevPrincipalIndex_lt a φ hr0
  have hq_τ : (q : ℝ≥0∞) ≤ φ τ := le_trans (Nat.cast_le.mpr hq_lt_r.le) hlt.le
  have hsup_eq : sSup (slopeInterval a φ q) = τ := by
    rw [← principalSlope_apply, principalSlope_prevPrincipalIndex_eq_sInf hφ hr0 hr]
  have hq_ne : (slopeInterval a φ q).Nonempty := by
    rcases Nat.eq_zero_or_pos q with hq0 | hq1
    · rw [hq0]
      exact slopeInterval_zero_nonempty (hφ.imp id fun h ↦
        ⟨h, regularizingDomain_top_nonempty_iff.mp (h ▸ ⟨τ, hτ_dom⟩)⟩)
    · exact slopeInterval_nonempty_of_one_le hq1 (isPrincipalIndex_prevPrincipalIndex a φ hr0)
  have hev_φ : ∀ᶠ t : ℝ in 𝓝 τ, (r : ℝ≥0∞) ≤ φ t := by
    rcases hφ with hreg | rfl
    · have hτ_lt : τ ∈ {t : ℝ | (t : EReal) < blowupPoint φ} := by
        rwa [← hreg.regularizingDomain_eq a]
      have hcont : ContinuousAt φ τ :=
        hreg.continuousOn.continuousAt ((isOpen_lt_ereal _).mem_nhds hτ_lt)
      exact (hcont.eventually (Ioi_mem_nhds hlt)).mono fun _ ht ↦ ht.le
    · exact Filter.Eventually.of_forall fun _ ↦ le_top
  refine mem_slopeInterval_iff.mpr ⟨hτ_dom, point_mem_supportingSegment_iff.mpr ⟨hq_τ,
    le_antisymm ?_ (supportingIntercept_le hτ_dom hq_τ)⟩⟩
  rw [← (point_mem_supportingSegment_iff.mp (mem_slopeInterval_iff.mp hτ_mem).2).2]
  by_contra hgt; push Not at hgt
  have hcont : ContinuousAt (fun s : ℝ ↦ (a q - (q : ℝ) * s) - (a r - (r : ℝ) * s)) τ := by
    fun_prop
  have hgap0 : (0 : ℝ) < (a q - (q : ℝ) * τ) - (a r - (r : ℝ) * τ) := by linarith
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp
    (hev_φ.and (hcont.eventually (Ioi_mem_nhds hgap0)))
  obtain ⟨t, ht_q, ht_gt⟩ := exists_lt_of_lt_csSup hq_ne (by linarith : τ - δ < sSup _)
  have ht_le : t ≤ τ := le_of_mem_slopeInterval_of_lt (monotone_of_reg_or_top hφ) hq_lt_r ht_q
    hτ_mem
  have hdist : dist t τ < δ := by rw [Real.dist_eq, abs_of_nonpos (by linarith)]; linarith
  obtain ⟨hr_t, hpos⟩ := hball hdist
  obtain ⟨ht_dom, ht_seg⟩ := mem_slopeInterval_iff.mp ht_q
  have hle_t : a q - (q : ℝ) * t ≤ a r - (r : ℝ) * t :=
    (point_mem_supportingSegment_iff.mp ht_seg).2 ▸ supportingIntercept_le ht_dom hr_t
  have hpos' : 0 < (a q - (q : ℝ) * t) - (a r - (r : ℝ) * t) := hpos
  linarith

/-- For a regularizing function `φ` and principal index `r > 0`, if
`(r : ℝ≥0∞) < φ (sInf (slopeInterval a φ r))`, then `sInf (slopeInterval a φ r)` belongs to the
preceding slope interval `slopeInterval a φ (prevPrincipalIndex a φ r)`. -/
theorem IsRegularizingFun.sInf_mem_prev_of_lt_apply {φ : ℝ → ℝ≥0∞} (hφ : IsRegularizingFun φ)
    {a : ℕ → ℝ} {r : ℕ} (hr0 : 0 < r) (hr : IsPrincipalIndex a φ r)
    (hlt : (r : ℝ≥0∞) < φ (sInf (slopeInterval a φ r))) :
    sInf (slopeInterval a φ r) ∈ slopeInterval a φ (prevPrincipalIndex a φ r) :=
  sInf_mem_prev_of_lt_apply_aux (Or.inl hφ) hr0 hr hlt

/-- If `(r : ℝ≥0∞) < φ (sInf (slopeInterval a φ r))` for principal `r > 0`, then `r` is not an
index of discontinuity. -/
theorem IsRegularizingFun.not_isDiscontinuityIndex_of_lt_apply {φ : ℝ → ℝ≥0∞}
    (hφ : IsRegularizingFun φ) {a : ℕ → ℝ} {r : ℕ} (hr0 : 0 < r) (hr : IsPrincipalIndex a φ r)
    (hlt : (r : ℝ≥0∞) < φ (sInf (slopeInterval a φ r))) :
    ¬ IsDiscontinuityIndex a φ r :=
  fun hd ↦ (isDiscontinuityIndex_iff.mp hd).2.2 (hφ.sInf_mem_prev_of_lt_apply hr0 hr hlt)

/-- At every index of discontinuity `r` of a regularizing function `φ`,
`φ (sInf (slopeInterval a φ r)) = r`. -/
theorem IsDiscontinuityIndex.apply_sInf_eq_natCast {a : ℕ → ℝ} {φ : ℝ → ℝ≥0∞} {r : ℕ}
    (hφ : IsRegularizingFun φ) (hd : IsDiscontinuityIndex a φ r) :
    φ (sInf (slopeInterval a φ r)) = (r : ℝ≥0∞) := by
  obtain ⟨hr, hr0, hnot⟩ := isDiscontinuityIndex_iff.mp hd
  refine le_antisymm ?_ (natCast_le_apply_sInf_slopeInterval (Or.inl hφ) hr0 hr)
  by_contra hlt; exact hnot (hφ.sInf_mem_prev_of_lt_apply hr0 hr (not_le.mp hlt))

/-- For principal `r > 0` (under `IsRegularizingFun φ ∨ φ = ⊤`), `r` is not an index of
discontinuity iff `S_{prevPrincipalIndex a φ r}` lies on `D_τ` at
`τ = sInf (slopeInterval a φ r)`. -/
theorem not_isDiscontinuityIndex_iff_prev_mem_supportingSegment {a : ℕ → ℝ} {φ : ℝ → ℝ≥0∞}
    (hφ : IsRegularizingFun φ ∨ φ = ⊤) {r : ℕ} (hr0 : 0 < r) (hr : IsPrincipalIndex a φ r) :
    ¬ IsDiscontinuityIndex a φ r ↔
      (((prevPrincipalIndex a φ r : ℕ) : ℝ), a (prevPrincipalIndex a φ r)) ∈
        supportingSegment a φ (sInf (slopeInterval a φ r)) := by
  have hτ_dom : sInf (slopeInterval a φ r) ∈ regularizingDomain a φ :=
    (mem_slopeInterval_iff.mp (sInf_mem_slopeInterval hφ hr0 hr)).1
  simp only [isDiscontinuityIndex_iff, hr, hr0, true_and, not_not, mem_slopeInterval_iff, hτ_dom]

/-- If `r > 0` is principal with `a (prevPrincipalIndex a φ r) = a r` and positive entry slope
`0 < sInf (slopeInterval a φ r)`, then `r` is an index of discontinuity. -/
theorem isDiscontinuityIndex_of_apply_prev_eq_of_sInf_pos {a : ℕ → ℝ} {φ : ℝ → ℝ≥0∞}
    (hφ : IsRegularizingFun φ ∨ φ = ⊤) {r : ℕ} (hr0 : 0 < r) (hr : IsPrincipalIndex a φ r)
    (heq_val : a (prevPrincipalIndex a φ r) = a r) (hpos : 0 < sInf (slopeInterval a φ r)) :
    IsDiscontinuityIndex a φ r := by
  by_contra hnot
  have hprev_seg :=
    (not_isDiscontinuityIndex_iff_prev_mem_supportingSegment hφ hr0 hr).mp hnot
  have hr_seg := (mem_slopeInterval_iff.mp (sInf_mem_slopeInterval hφ hr0 hr)).2
  have h₁ := (point_mem_supportingSegment_iff.mp hprev_seg).2
  have h₂ := (point_mem_supportingSegment_iff.mp hr_seg).2
  linarith [mul_pos (sub_pos.mpr (Nat.cast_lt.mpr (prevPrincipalIndex_lt a φ hr0))) hpos]

/-- If `1 ≤ q = prevPrincipalIndex a φ r` and
`sInf (slopeInterval a φ q) = sInf (slopeInterval a φ r)`, then `r` is not an index of
discontinuity. -/
theorem not_isDiscontinuityIndex_of_sInf_prev_eq {a : ℕ → ℝ} {φ : ℝ → ℝ≥0∞}
    (hφ : IsRegularizingFun φ ∨ φ = ⊤) {r : ℕ} (hr0 : 0 < r)
    (hq1 : 1 ≤ prevPrincipalIndex a φ r)
    (heq : sInf (slopeInterval a φ (prevPrincipalIndex a φ r)) = sInf (slopeInterval a φ r)) :
    ¬ IsDiscontinuityIndex a φ r := by
  intro hd
  have hq_mem := sInf_mem_slopeInterval hφ hq1 (isPrincipalIndex_prevPrincipalIndex a φ hr0)
  exact (isDiscontinuityIndex_iff.mp hd).2.2 (heq ▸ hq_mem)

/-- If two principal indices `1 ≤ p ≤ r` have identical entry slopes
`sInf (slopeInterval a φ p) = sInf (slopeInterval a φ r)`, then every principal index `s` with
`p ≤ s ≤ r` lies on the common supporting segment `D_{sInf (slopeInterval a φ p)}`. -/
theorem mem_supportingSegment_of_sInf_slopeInterval_eq {a : ℕ → ℝ} {φ : ℝ → ℝ≥0∞}
    (hφ : IsRegularizingFun φ ∨ φ = ⊤) {p r s : ℕ} (hp1 : 1 ≤ p)
    (hp : IsPrincipalIndex a φ p) (hr : IsPrincipalIndex a φ r) (hs : IsPrincipalIndex a φ s)
    (hps : p ≤ s) (hsr : s ≤ r)
    (heq : sInf (slopeInterval a φ p) = sInf (slopeInterval a φ r)) :
    ((s : ℝ), a s) ∈ supportingSegment a φ (sInf (slopeInterval a φ p)) := by
  have hp_mem := sInf_mem_slopeInterval hφ hp1 hp
  have hs_mem := sInf_mem_slopeInterval hφ (by omega) hs
  have hr_mem := sInf_mem_slopeInterval hφ (by omega) hr
  have hmono := monotone_of_reg_or_top hφ
  have hle₁ : sInf (slopeInterval a φ p) ≤ sInf (slopeInterval a φ s) := by
    rcases eq_or_lt_of_le hps with rfl | hlt
    · exact le_rfl
    · exact le_of_mem_slopeInterval_of_lt hmono hlt hp_mem hs_mem
  have hle₂ : sInf (slopeInterval a φ s) ≤ sInf (slopeInterval a φ r) := by
    rcases eq_or_lt_of_le hsr with rfl | hlt
    · exact le_rfl
    · exact le_of_mem_slopeInterval_of_lt hmono hlt hs_mem hr_mem
  have heq_s : sInf (slopeInterval a φ s) = sInf (slopeInterval a φ p) :=
    le_antisymm (hle₂.trans heq.symm.le) hle₁
  exact heq_s ▸ (mem_slopeInterval_iff.mp hs_mem).2

/-- For `φ = ⊤`, there are no indices of discontinuity for any sequence `a : ℕ → ℝ`. -/
theorem not_isDiscontinuityIndex_top (a : ℕ → ℝ) (p : ℕ) : ¬ IsDiscontinuityIndex a ⊤ p := by
  intro hd
  obtain ⟨hp, hp0, hnot⟩ := isDiscontinuityIndex_iff.mp hd
  exact hnot (sInf_mem_prev_of_lt_apply_aux (Or.inr rfl) hp0 hp (ENNReal.natCast_lt_top p))

end

end Papers.arxiv_2307_07902
