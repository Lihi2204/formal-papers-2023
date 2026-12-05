module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gerhard Schindl, "On the regularization of
   sequences and associated weight functions", arXiv:2307.07902 (v1),
   https://arxiv.org/abs/2307.07902, DOI: https://doi.org/10.36045/j.bbms.230808. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2307_07902.SlopeIntervals
public import Papers.arxiv_2307_07902.ConvexMinorant
public import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Real.Sqrt

/-!
# Counting Function `m^φ` and Trace Function `A^φ`

Formalization of Sections 5.7–5.8 of Gerhard Schindl, *"On the regularization of sequences and
associated weight functions"* (`arXiv:2307.07902v1`) under standard Lean axioms, together with
counterexamples and sharp repairs for the two Section 5.8 discrepancies (Errata 5(a) and 5(b)).

## Main declarations

* **Counting function `m^φ`** (`regularizingCount`): `regularizingCount_mem_supportingSegment`,
  `regularizingCount_le_apply`, `regularizingCount_eq_iff`, `regularizingCount_eq_zero_of_lt_one`,
  `monotoneOn_regularizingCount`, right-endpoint limits `(xx.1)`–`(xx.4)` (including
  `almostAffineSeq1` and `linearSeq` instantiations), and local right-constancy / right-continuity
  `exists_Ico_eq_regularizingCount` and `continuousWithinAt_regularizingCount_Ici`.
* **Trace function `A^φ`** (`regularizingTrace`): `\label{Regulariz2}` / `\label{Regulariz2new}`
  formulas `regularizingTrace_eq_count_mul_sub` and `regularizingTrace_eq_ciSup`, limit at `-∞`,
  right-derivative `hasDerivWithinAt_regularizingTrace_Ici`, continuity iff non-discontinuity
  `continuousAt_regularizingTrace_iff_not_exists_isDiscontinuityIndex`, `continuousOn` for `φ = ⊤`,
  and right-endpoint limits.
* **Section 5.8 errata counterexamples and sharp repairs**:
  * Erratum 5(a): `not_strictMonoOn_regularizingTrace` and
    `not_strictMonoOn_regularizingTrace_exp`, repaired by `monotoneOn_regularizingTrace` and
    `strictMonoOn_regularizingTrace` on
    `{t ∈ regularizingDomain a φ | 1 ≤ regularizingCount a φ t}`.
  * Erratum 5(b): `sqrtNegSeq` (`p ↦ -√p`) has `slopeLiminf sqrtNegSeq = 0` and
    `Tendsto (regularizingTrace sqrtNegSeq ⊤) (𝓝[<] 0) atTop`, repaired by
    `bddAbove_image_regularizingTrace_top_iff` and
    `tendsto_regularizingTrace_top_nhdsLT_of_bddBelow`.

## Source correspondence

* `arXiv:2307.07902v1`, Section 5.7 (`\label{countfctsect}`, L989–1039):
  counting function `m^φ`, domains `(a)`–`(d)`, monotonicity `(x)`, limits `(xx.1)`–`(xx.4)`,
  right-continuity `(xxx)`.
* `arXiv:2307.07902v1`, Section 5.8 (`\label{tracefctsct}`, L1040–1097): trace function `A^φ`,
  monotonicity, right-continuity, jump
  discontinuities, right derivative, and endpoint limits.

## Formalization Notes

* `arXiv:2307.07902v1`, Section 5.8 (L1056): claims `A^φ` is strictly increasing on `J^φ`, whereas
  `A^φ(t) = -a 0` whenever `φ t < 1`; see `not_strictMonoOn_regularizingTrace` and
  `strictMonoOn_regularizingTrace`.
* `arXiv:2307.07902v1`, Section 5.8, Case `(d.2)` (L1068): claims `lim_{t → a_ι⁻} A^⊤(t) < +∞`,
  whereas `sqrtNegSeq` (`p ↦ -√p`) satisfies `a_ι = 0` and `lim_{t → 0⁻} A^⊤(t) = +∞`; see
  `tendsto_regularizingTrace_sqrtNegSeq_top_nhdsLT` and `bddAbove_image_regularizingTrace_top_iff`.
-/

namespace Papers.arxiv_2307_07902

open Filter Topology
open scoped ENNReal

public section

/-! ### Section 5.7: Counting function `m^φ` and natural domains -/

/-- For every `t ∈ regularizingDomain a φ`, the point `S_{m^φ(t)}` lies on
`supportingSegment a φ t`. -/
theorem regularizingCount_mem_supportingSegment {a : ℕ → ℝ} {φ : ℝ → ℝ≥0∞} {t : ℝ}
    (ht : t ∈ regularizingDomain a φ) :
    ((regularizingCount a φ t : ℝ), a (regularizingCount a φ t)) ∈ supportingSegment a φ t := by
  rw [regularizingCount_apply]
  exact Nat.sSup_mem (supportingSegment_nonempty ht) (supportingSegment_finite ht).bddAbove

/-- Any `p` with `S_p ∈ supportingSegment a φ t` (for `t ∈ regularizingDomain a φ`) satisfies
`p ≤ regularizingCount a φ t`. -/
theorem le_regularizingCount_of_mem_supportingSegment {a : ℕ → ℝ} {φ : ℝ → ℝ≥0∞} {t : ℝ}
    (ht : t ∈ regularizingDomain a φ) {p : ℕ}
    (hp : ((p : ℝ), a p) ∈ supportingSegment a φ t) : p ≤ regularizingCount a φ t := by
  rw [regularizingCount_apply]; exact le_csSup (supportingSegment_finite ht).bddAbove hp

/-- On `regularizingDomain a φ`, `(regularizingCount a φ t : ℝ≥0∞) ≤ φ t`. -/
theorem regularizingCount_le_apply {a : ℕ → ℝ} {φ : ℝ → ℝ≥0∞} {t : ℝ}
    (ht : t ∈ regularizingDomain a φ) : (regularizingCount a φ t : ℝ≥0∞) ≤ φ t :=
  (point_mem_supportingSegment_iff.mp (regularizingCount_mem_supportingSegment ht)).1

/-- For `t ∈ regularizingDomain a φ`, `t ∈ slopeInterval a φ (regularizingCount a φ t)`. -/
theorem mem_slopeInterval_regularizingCount {a : ℕ → ℝ} {φ : ℝ → ℝ≥0∞} {t : ℝ}
    (ht : t ∈ regularizingDomain a φ) : t ∈ slopeInterval a φ (regularizingCount a φ t) :=
  mem_slopeInterval_iff.mpr ⟨ht, regularizingCount_mem_supportingSegment ht⟩

/-- For `t ∈ regularizingDomain a φ`, `regularizingCount a φ t` is a principal index. -/
theorem isPrincipalIndex_regularizingCount {a : ℕ → ℝ} {φ : ℝ → ℝ≥0∞} {t : ℝ}
    (ht : t ∈ regularizingDomain a φ) : IsPrincipalIndex a φ (regularizingCount a φ t) :=
  isPrincipalIndex_of_mem_slopeInterval (mem_slopeInterval_regularizingCount ht)

/-- Characterization of `regularizingCount a φ t = q`: `t ∈ slopeInterval a φ q` and no strictly
larger index `r > q` has `t ∈ slopeInterval a φ r`. -/
theorem regularizingCount_eq_iff {a : ℕ → ℝ} {φ : ℝ → ℝ≥0∞} {t : ℝ}
    (ht : t ∈ regularizingDomain a φ) {q : ℕ} :
    regularizingCount a φ t = q ↔ t ∈ slopeInterval a φ q ∧ ∀ r > q, t ∉ slopeInterval a φ r := by
  constructor
  · rintro rfl
    refine ⟨mem_slopeInterval_regularizingCount ht, fun r hr hmem ↦ ?_⟩
    exact absurd (le_regularizingCount_of_mem_supportingSegment ht
      (mem_slopeInterval_iff.mp hmem).2) (not_le_of_gt hr)
  · rintro ⟨hq, hmax⟩
    refine le_antisymm ?_ (le_regularizingCount_of_mem_supportingSegment ht
      (mem_slopeInterval_iff.mp hq).2)
    by_contra hlt
    exact hmax _ (not_le.mp hlt) (mem_slopeInterval_regularizingCount ht)

/-- On the left part `t ∈ slopeInterval a φ q` with `t < principalSlope a φ q`,
`regularizingCount a φ t = q`. -/
theorem regularizingCount_eq_of_mem_slopeInterval_of_lt {a : ℕ → ℝ} {φ : ℝ → ℝ≥0∞}
    (hφ : IsRegularizingFun φ ∨ φ = ⊤) {q : ℕ} {t : ℝ} (ht : t ∈ slopeInterval a φ q)
    (hlt : t < principalSlope a φ q) : regularizingCount a φ t = q := by
  have ht_dom : t ∈ regularizingDomain a φ := (mem_slopeInterval_iff.mp ht).1
  refine (regularizingCount_eq_iff ht_dom).mpr ⟨ht, fun r hr ht_r ↦ ?_⟩
  have hmono := monotone_of_reg_or_top hφ
  have hle_t : principalSlope a φ q ≤ t := by
    rw [principalSlope_apply]
    exact csSup_le ⟨t, ht⟩ fun s hs ↦ le_of_mem_slopeInterval_of_lt hmono hr hs ht_r
  linarith

/-- If `t ∈ regularizingDomain a φ` and `t ∉ slopeInterval a φ 0`, then `1 ≤ m^φ(t)`. -/
theorem one_le_regularizingCount_of_not_mem_slopeInterval_zero {a : ℕ → ℝ} {φ : ℝ → ℝ≥0∞}
    {t : ℝ} (ht : t ∈ regularizingDomain a φ) (hnot : t ∉ slopeInterval a φ 0) :
    1 ≤ regularizingCount a φ t := by
  rw [Nat.one_le_iff_ne_zero]; intro h0; exact hnot (h0 ▸ mem_slopeInterval_regularizingCount ht)

/-- Whenever `φ t < 1`, `regularizingCount a φ t = 0`. -/
theorem regularizingCount_eq_zero_of_lt_one (a : ℕ → ℝ) {φ : ℝ → ℝ≥0∞} {t : ℝ} (h1 : φ t < 1) :
    regularizingCount a φ t = 0 := by
  rw [regularizingCount_apply, supportingSegment_points_eq_singleton_zero_of_lt_one a h1]; simp

/-- Small-`t` stabilization `(a)`: `regularizingCount a φ t = 0` for all sufficiently small `t`. -/
theorem exists_le_regularizingCount_eq_zero {a : ℕ → ℝ} {φ : ℝ → ℝ≥0∞}
    (hφ : IsRegularizingFun φ ∨ φ = ⊤) (hne : (regularizingDomain a φ).Nonempty) :
    ∃ t₀ ∈ regularizingDomain a φ, ∀ t ≤ t₀,
      t ∈ regularizingDomain a φ ∧ regularizingCount a φ t = 0 := by
  obtain ⟨t₀, ht₀, hlow⟩ := exists_le_supportingSegment_eq_singleton_zero hφ hne
  refine ⟨t₀, ht₀, fun t ht ↦ ?_⟩
  obtain ⟨ht_dom, hset, -⟩ := hlow t ht
  exact ⟨ht_dom, by rw [regularizingCount_apply, hset]; simp⟩

/-- `regularizingCount a φ t = 0` eventually as `t → -∞`. -/
theorem eventually_regularizingCount_eq_zero_atBot {a : ℕ → ℝ} {φ : ℝ → ℝ≥0∞}
    (hφ : IsRegularizingFun φ ∨ φ = ⊤) (hne : (regularizingDomain a φ).Nonempty) :
    ∀ᶠ t : ℝ in atBot, regularizingCount a φ t = 0 := by
  obtain ⟨t₀, -, hlow⟩ := exists_le_regularizingCount_eq_zero hφ hne
  exact (eventually_le_atBot t₀).mono fun t ht ↦ (hlow t ht).2

/-- `regularizingCount a φ t → 0` as `t → -∞` when `regularizingDomain a φ` is nonempty. -/
theorem tendsto_regularizingCount_atBot {a : ℕ → ℝ} {φ : ℝ → ℝ≥0∞}
    (hφ : IsRegularizingFun φ ∨ φ = ⊤) (hne : (regularizingDomain a φ).Nonempty) :
    Tendsto (regularizingCount a φ) atBot (𝓝 0) :=
  tendsto_const_nhds.congr'
    ((eventually_regularizingCount_eq_zero_atBot hφ hne).mono fun _ h ↦ h.symm)

/-- Domain characterization for `φ = ⊤` with `slopeLiminf a = ⊤`: `J^⊤ = Set.univ`. -/
theorem regularizingDomain_top_eq_univ (a : ℕ → ℝ) (ha : slopeLiminf a = ⊤) :
    regularizingDomain a ⊤ = Set.univ := by ext t; simp [regularizingDomain_top, ha]

/-- Domain characterization for `φ = ⊤` with finite `slopeLiminf a = a_ι`: `J^⊤ = Set.Iio a_ι`. -/
theorem regularizingDomain_top_eq_Iio (a : ℕ → ℝ) {a_ι : ℝ} (ha : slopeLiminf a = (a_ι : EReal)) :
    regularizingDomain a ⊤ = Set.Iio a_ι := by
  rw [regularizingDomain_top, ha]; ext t; exact EReal.coe_lt_coe_iff

/-- Domain characterization for `φ = ⊤` with `slopeLiminf a = ⊥`: `J^⊤ = ∅`. -/
theorem regularizingDomain_top_eq_empty (a : ℕ → ℝ) (ha : slopeLiminf a = ⊥) :
    regularizingDomain a ⊤ = ∅ := by ext t; simp [regularizingDomain_top, ha]

/-- Under monotone `φ`, `regularizingDomain a φ` is downward-closed in `ℝ`. -/
theorem mem_regularizingDomain_of_le {a : ℕ → ℝ} {φ : ℝ → ℝ≥0∞} (hφ : Monotone φ) {t₁ t₂ : ℝ}
    (ht₂ : t₂ ∈ regularizingDomain a φ) (hle : t₁ ≤ t₂) : t₁ ∈ regularizingDomain a φ := by
  rw [mem_regularizingDomain_iff] at ht₂ ⊢
  rcases ht₂ with hfin | ⟨rfl, hlim⟩
  · exact Or.inl (lt_of_le_of_lt (hφ hle) hfin)
  · exact Or.inr ⟨rfl, lt_of_le_of_lt (EReal.coe_le_coe_iff.mpr hle) hlim⟩

/-- `regularizingDomain a φ` is open whenever `IsRegularizingFun φ ∨ φ = ⊤`. -/
theorem isOpen_regularizingDomain_of_reg_or_top {a : ℕ → ℝ} {φ : ℝ → ℝ≥0∞}
    (hφ : IsRegularizingFun φ ∨ φ = ⊤) : IsOpen (regularizingDomain a φ) :=
  hφ.elim (fun h ↦ h.isOpen_regularizingDomain a) fun h ↦ h ▸ isOpen_regularizingDomain_top a

/-- `regularizingCount a φ` is monotone non-decreasing on `regularizingDomain a φ`. -/
theorem monotoneOn_regularizingCount {a : ℕ → ℝ} {φ : ℝ → ℝ≥0∞} (hφ : Monotone φ) :
    MonotoneOn (regularizingCount a φ) (regularizingDomain a φ) := by
  intro t₁ ht₁ t₂ ht₂ hle
  by_contra hlt
  have hord := le_of_mem_slopeInterval_of_lt hφ (not_le.mp hlt)
    (mem_slopeInterval_regularizingCount ht₂) (mem_slopeInterval_regularizingCount ht₁)
  rcases eq_or_lt_of_le hle with rfl | _
  · exact hlt le_rfl
  · linarith

/-- Strict increase of `m^φ`: if `t₁ < t₂` in `regularizingDomain a φ` and
`S_{m^φ(t₁)} ∉ D_{t₂}`, then `m^φ(t₁) < m^φ(t₂)`. -/
theorem regularizingCount_lt_of_not_mem_supportingSegment {a : ℕ → ℝ} {φ : ℝ → ℝ≥0∞}
    (hφ : Monotone φ) {t₁ t₂ : ℝ} (ht₁ : t₁ ∈ regularizingDomain a φ)
    (ht₂ : t₂ ∈ regularizingDomain a φ) (hlt : t₁ < t₂)
    (hnot : ((regularizingCount a φ t₁ : ℝ), a (regularizingCount a φ t₁)) ∉
      supportingSegment a φ t₂) :
    regularizingCount a φ t₁ < regularizingCount a φ t₂ := by
  refine lt_of_le_of_ne (monotoneOn_regularizingCount hφ ht₁ ht₂ hlt.le) fun heq ↦ hnot ?_
  rw [heq]; exact regularizingCount_mem_supportingSegment ht₂

private lemma le_regularizingCount_of_principal {a : ℕ → ℝ} {φ : ℝ → ℝ≥0∞} (hφ : Monotone φ)
    {p : ℕ} {t s : ℝ} (ht : t ∈ slopeInterval a φ p) (hs : s ∈ regularizingDomain a φ)
    (hts : t ≤ s) : p ≤ regularizingCount a φ s :=
  le_trans (le_regularizingCount_of_mem_supportingSegment (mem_slopeInterval_iff.mp ht).1
    (mem_slopeInterval_iff.mp ht).2)
    (monotoneOn_regularizingCount hφ (mem_slopeInterval_iff.mp ht).1 hs hts)

/-- For `IsRegularizingFun φ` with `blowupPoint φ = ⊤`, `m^φ(t) → +∞` as `t → +∞`. -/
theorem IsRegularizingFun.tendsto_regularizingCount_atTop {φ : ℝ → ℝ≥0∞}
    (hφ : IsRegularizingFun φ) (hT : blowupPoint φ = ⊤) (a : ℕ → ℝ) :
    Tendsto (regularizingCount a φ) atTop atTop := by
  rw [tendsto_atTop_atTop]; intro N
  obtain ⟨p, hp_prin, hp_gt⟩ := Set.infinite_iff_exists_gt.mp (hφ.infinite_principalIndex hT a) N
  obtain ⟨t, ht⟩ := slopeInterval_nonempty_of_one_le (by omega) hp_prin
  refine ⟨t, fun s hs ↦ hp_gt.le.trans (le_regularizingCount_of_principal hφ.monotone ht ?_ hs)⟩
  rw [hφ.regularizingDomain_eq_univ hT]; trivial

/-- For `φ = ⊤` with `slopeLiminf a = ⊤`, `m^⊤(t) → +∞` as `t → +∞`. -/
theorem tendsto_regularizingCount_top_atTop_of_slopeLiminf_eq_top {a : ℕ → ℝ}
    (ha : slopeLiminf a = ⊤) : Tendsto (regularizingCount a ⊤) atTop atTop := by
  rw [tendsto_atTop_atTop]; intro N
  obtain ⟨p, hp_prin, hp_gt⟩ :=
    Set.infinite_iff_exists_gt.mp (infinite_principalIndex_top_of_slopeLiminf_eq_top ha) N
  obtain ⟨t, ht⟩ := slopeInterval_nonempty_of_one_le (by omega) hp_prin
  refine ⟨t, fun s hs ↦ hp_gt.le.trans (le_regularizingCount_of_principal (φ := ⊤)
    monotone_const ht (by rw [regularizingDomain_top_eq_univ a ha]; trivial) hs)⟩

private lemma tendsto_regularizingCount_nhdsLT_atTop_iff_of_domain_Iio {a : ℕ → ℝ}
    {φ : ℝ → ℝ≥0∞} (hφ : IsRegularizingFun φ ∨ φ = ⊤) {L : ℝ}
    (hdom : regularizingDomain a φ = Set.Iio L) :
    Tendsto (regularizingCount a φ) (𝓝[<] L) atTop ↔
      {p : ℕ | IsPrincipalIndex a φ p}.Infinite := by
  constructor
  · intro hlim; by_contra hnot
    have hfin : {p : ℕ | IsPrincipalIndex a φ p}.Finite := Set.not_infinite.mp hnot
    let p₀ := sSup {p : ℕ | IsPrincipalIndex a φ p}
    obtain ⟨t, htL, ht_ge⟩ := (Filter.Eventually.and
      (self_mem_nhdsWithin : ∀ᶠ t : ℝ in 𝓝[<] L, t < L)
      (hlim.eventually (eventually_ge_atTop (p₀ + 1)))).exists
    have hle : regularizingCount a φ t ≤ p₀ :=
      le_csSup hfin.bddAbove (isPrincipalIndex_regularizingCount (hdom.symm ▸ htL))
    omega
  · intro hinf; rw [Filter.tendsto_atTop]; intro N
    rw [eventually_nhdsWithin_iff]
    obtain ⟨p, hp_prin, hp_gt⟩ := Set.infinite_iff_exists_gt.mp hinf N
    obtain ⟨t, ht⟩ := slopeInterval_nonempty_of_one_le (by omega) hp_prin
    have ht_lt : t < L := Set.mem_Iio.mp (hdom ▸ (mem_slopeInterval_iff.mp ht).1)
    filter_upwards [eventually_gt_nhds ht_lt] with s hs hsL
    exact hp_gt.le.trans
      (le_regularizingCount_of_principal (monotone_of_reg_or_top hφ) ht (hdom.symm ▸ hsL) hs.le)

private lemma tendsto_regularizingCount_nhdsLT_of_finite_of_domain_Iio {a : ℕ → ℝ}
    {φ : ℝ → ℝ≥0∞} (hφ : IsRegularizingFun φ ∨ φ = ⊤) {L : ℝ}
    (hdom : regularizingDomain a φ = Set.Iio L)
    (hfin : {p : ℕ | IsPrincipalIndex a φ p}.Finite) :
    Tendsto (regularizingCount a φ) (𝓝[<] L)
      (𝓝 (sSup {p : ℕ | IsPrincipalIndex a φ p})) := by
  obtain ⟨t₀, ht₀_lt, hseg⟩ :=
    mem_supportingSegment_max_of_finite (monotone_of_reg_or_top hφ) hdom hfin
  refine tendsto_const_nhds.congr' ?_
  rw [Filter.EventuallyEq, eventually_nhdsWithin_iff]
  filter_upwards [eventually_gt_nhds ht₀_lt] with t htt₀ htL
  have ht_dom : t ∈ regularizingDomain a φ := hdom.symm ▸ htL
  exact le_antisymm (le_regularizingCount_of_mem_supportingSegment ht_dom (hseg t htt₀ htL))
    (le_csSup hfin.bddAbove (isPrincipalIndex_regularizingCount ht_dom))

/-- Infinite left-limit characterization at `a_ι`: for `φ = ⊤` with `slopeLiminf a = a_ι`,
`m^⊤(t) → +∞` as `t → a_ι⁻` iff there are infinitely many principal indices. -/
theorem tendsto_regularizingCount_top_nhdsLT_atTop_iff {a : ℕ → ℝ} {a_ι : ℝ}
    (ha : slopeLiminf a = (a_ι : EReal)) :
    Tendsto (regularizingCount a ⊤) (𝓝[<] a_ι) atTop ↔
      {p : ℕ | IsPrincipalIndex a ⊤ p}.Infinite :=
  tendsto_regularizingCount_nhdsLT_atTop_iff_of_domain_Iio (Or.inr rfl)
    (regularizingDomain_top_eq_Iio a ha)

/-- Finite left limit at `a_ι`: for `φ = ⊤` with `slopeLiminf a = a_ι` and finitely many
principal indices, `m^⊤(t)` stabilizes to the largest principal index as `t → a_ι⁻`. -/
theorem tendsto_regularizingCount_top_nhdsLT_of_finite {a : ℕ → ℝ} {a_ι : ℝ}
    (ha : slopeLiminf a = (a_ι : EReal)) (hfin : {p : ℕ | IsPrincipalIndex a ⊤ p}.Finite) :
    Tendsto (regularizingCount a ⊤) (𝓝[<] a_ι)
      (𝓝 (sSup {p : ℕ | IsPrincipalIndex a ⊤ p})) :=
  tendsto_regularizingCount_nhdsLT_of_finite_of_domain_Iio (Or.inr rfl)
    (regularizingDomain_top_eq_Iio a ha) hfin

/-- For `almostAffineSeq1 c` (`c ≥ 0`), `m^⊤(t) = 1` on `(-1, c)`. -/
theorem regularizingCount_almostAffineSeq1_top_eq_one {c : ℝ} (_hc : 0 ≤ c) {t : ℝ}
    (ht1 : -1 < t) (ht2 : t < c) : regularizingCount (almostAffineSeq1 c) ⊤ t = 1 := by
  have ht_dom : t ∈ regularizingDomain (almostAffineSeq1 c) ⊤ := by
    rw [regularizingDomain_top_eq_Iio _ (slopeLiminf_almostAffineSeq1 c)]; exact ht2
  have hint : supportingIntercept (almostAffineSeq1 c) ⊤ t = -1 - t := by
    rw [supportingIntercept_apply]
    have : Nonempty {q : ℕ // (q : ℝ≥0∞) ≤ (⊤ : ℝ → ℝ≥0∞) t} := nonempty_stripeIndex ⊤ t
    refine le_antisymm ((ciInf_le (bddBelow_supportingIntercept_range ht_dom)
      ⟨1, le_top⟩).trans_eq (by simp)) (le_ciInf fun ⟨p, _⟩ ↦ ?_)
    match p with
    | 0 => simp; linarith
    | 1 => simp
    | n + 2 =>
      rw [almostAffineSeq1_of_two_le c (Nat.le_add_left 2 n)]
      have hpos : (0 : ℝ) < ((n + 2 : ℕ) : ℝ) := by positivity
      nlinarith
  refine le_antisymm ?_ (le_regularizingCount_of_mem_supportingSegment ht_dom
    (point_mem_supportingSegment_iff.mpr ⟨le_top, by rw [hint]; simp⟩))
  by_contra hgt; push Not at hgt
  let m := regularizingCount (almostAffineSeq1 c) ⊤ t
  have hm2 : 2 ≤ m := hgt
  have hseg := (point_mem_supportingSegment_iff.mp
    (regularizingCount_mem_supportingSegment ht_dom)).2
  change almostAffineSeq1 c m - (m : ℝ) * t =
    supportingIntercept (almostAffineSeq1 c) ⊤ t at hseg
  rw [hint, almostAffineSeq1_of_two_le c hm2] at hseg
  have hpos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  nlinarith

/-- Left limit `m^⊤(t) → 1` as `t → c⁻` for `almostAffineSeq1 c` (`c ≥ 0`). -/
theorem tendsto_regularizingCount_almostAffineSeq1_top {c : ℝ} (hc : 0 ≤ c) :
    Tendsto (regularizingCount (almostAffineSeq1 c) ⊤) (𝓝[<] c) (𝓝 1) := by
  refine tendsto_const_nhds.congr' ?_
  rw [Filter.EventuallyEq, eventually_nhdsWithin_iff]
  filter_upwards [eventually_gt_nhds (by linarith : (-1 : ℝ) < c)] with t ht1 ht2
  exact (regularizingCount_almostAffineSeq1_top_eq_one hc ht1 ht2).symm

/-- For `linearSeq c`, `m^⊤(t) = 0` for all `t < c`. -/
theorem regularizingCount_linearSeq_top_eq_zero (c : ℝ) {t : ℝ} (ht : t < c) :
    regularizingCount (linearSeq c) ⊤ t = 0 := by
  have ht_dom : t ∈ regularizingDomain (linearSeq c) ⊤ := by
    rw [regularizingDomain_top_eq_Iio _ (slopeLiminf_linearSeq c)]; exact ht
  have hint : supportingIntercept (linearSeq c) ⊤ t = 0 := by
    rw [supportingIntercept_apply]
    have : Nonempty {q : ℕ // (q : ℝ≥0∞) ≤ (⊤ : ℝ → ℝ≥0∞) t} := nonempty_stripeIndex ⊤ t
    refine le_antisymm ((ciInf_le (bddBelow_supportingIntercept_range ht_dom) ⟨0, le_top⟩).trans_eq
      (by simp)) (le_ciInf fun ⟨p, _⟩ ↦ ?_)
    simp only [linearSeq_apply]; nlinarith [Nat.cast_nonneg (α := ℝ) p]
  refine Nat.eq_zero_of_le_zero ?_
  by_contra hpos; push Not at hpos
  have hseg := (point_mem_supportingSegment_iff.mp
    (regularizingCount_mem_supportingSegment ht_dom)).2
  rw [hint, linearSeq_apply] at hseg
  have hm : (0 : ℝ) < (regularizingCount (linearSeq c) ⊤ t : ℝ) := Nat.cast_pos.mpr hpos
  nlinarith

/-- Left limit `m^⊤(t) → 0` as `t → c⁻` for `linearSeq c`. -/
theorem tendsto_regularizingCount_linearSeq_top (c : ℝ) :
    Tendsto (regularizingCount (linearSeq c) ⊤) (𝓝[<] c) (𝓝 0) := by
  refine tendsto_const_nhds.congr' ?_
  rw [Filter.EventuallyEq, eventually_nhdsWithin_iff]
  exact Filter.Eventually.of_forall fun t ht ↦
    (regularizingCount_linearSeq_top_eq_zero c ht).symm

/-- Infinite left-limit characterization at `T₀`: for finite-blow-up `IsRegularizingFun φ` with
`blowupPoint φ = T₀`, `m^φ(t) → +∞` as `t → T₀⁻` iff there are infinitely many principal indices.
-/
theorem IsRegularizingFun.tendsto_regularizingCount_nhdsLT_atTop_iff {φ : ℝ → ℝ≥0∞}
    (hφ : IsRegularizingFun φ) {T₀ : ℝ} (hT : blowupPoint φ = (T₀ : EReal)) (a : ℕ → ℝ) :
    Tendsto (regularizingCount a φ) (𝓝[<] T₀) atTop ↔
      {p : ℕ | IsPrincipalIndex a φ p}.Infinite :=
  tendsto_regularizingCount_nhdsLT_atTop_iff_of_domain_Iio (Or.inl hφ)
    (hφ.regularizingDomain_eq_Iio hT a)

/-- Slope criterion at `T₀⁻`: if `blowupPoint φ = T₀` and `slopeLiminf a < T₀`, then
`m^φ(t) → +∞` as `t → T₀⁻`. -/
theorem IsRegularizingFun.tendsto_regularizingCount_nhdsLT_of_slopeLiminf_lt {φ : ℝ → ℝ≥0∞}
    (hφ : IsRegularizingFun φ) {T₀ : ℝ} (hT : blowupPoint φ = (T₀ : EReal)) {a : ℕ → ℝ}
    (hlt : slopeLiminf a < (T₀ : EReal)) : Tendsto (regularizingCount a φ) (𝓝[<] T₀) atTop :=
  (hφ.tendsto_regularizingCount_nhdsLT_atTop_iff hT a).mpr
    (hφ.infinite_principalIndex_of_slopeLiminf_lt hT hlt)

/-- Finite left limit at `T₀⁻`: if `blowupPoint φ = T₀` and `{p | IsPrincipalIndex a φ p}` is
finite, then `m^φ(t)` converges to the largest principal index as `t → T₀⁻`. -/
theorem IsRegularizingFun.tendsto_regularizingCount_nhdsLT_of_finite {φ : ℝ → ℝ≥0∞}
    (hφ : IsRegularizingFun φ) {T₀ : ℝ} (hT : blowupPoint φ = (T₀ : EReal)) {a : ℕ → ℝ}
    (hfin : {p : ℕ | IsPrincipalIndex a φ p}.Finite) :
    Tendsto (regularizingCount a φ) (𝓝[<] T₀)
      (𝓝 (sSup {p : ℕ | IsPrincipalIndex a φ p})) :=
  tendsto_regularizingCount_nhdsLT_of_finite_of_domain_Iio (Or.inl hφ)
    (hφ.regularizingDomain_eq_Iio hT a) hfin

/-- Finite-blow-up instantiation with limit `0`: for `linearSeq c` with `T₀ ≤ c`,
`m^φ(t) = 0` on `(-∞, T₀)`, so `m^φ(t) → 0` as `t → T₀⁻`. -/
theorem IsRegularizingFun.tendsto_regularizingCount_linearSeq_nhdsLT_zero {φ : ℝ → ℝ≥0∞}
    (hφ : IsRegularizingFun φ) {T₀ c : ℝ} (hT : blowupPoint φ = (T₀ : EReal)) (hc : T₀ ≤ c) :
    Tendsto (regularizingCount (linearSeq c) φ) (𝓝[<] T₀) (𝓝 0) := by
  refine tendsto_const_nhds.congr' ?_
  rw [Filter.EventuallyEq, eventually_nhdsWithin_iff]
  refine Filter.Eventually.of_forall fun t ht ↦ ?_
  have ht_dom : t ∈ regularizingDomain (linearSeq c) φ :=
    (hφ.regularizingDomain_eq_Iio hT _).symm ▸ ht
  have hint : supportingIntercept (linearSeq c) φ t = 0 := by
    rw [supportingIntercept_apply]
    have : Nonempty {q : ℕ // (q : ℝ≥0∞) ≤ φ t} := nonempty_stripeIndex φ t
    refine le_antisymm ((ciInf_le (bddBelow_supportingIntercept_range ht_dom)
      ⟨0, by simp⟩).trans_eq (by simp)) (le_ciInf fun ⟨p, _⟩ ↦ ?_)
    simp only [linearSeq_apply]
    nlinarith [Nat.cast_nonneg (α := ℝ) p, show t < c from lt_of_lt_of_le ht hc]
  symm; refine Nat.eq_zero_of_le_zero ?_
  by_contra hpos; push Not at hpos
  have hseg := (point_mem_supportingSegment_iff.mp
    (regularizingCount_mem_supportingSegment ht_dom)).2
  rw [hint, linearSeq_apply] at hseg
  have hm : (0 : ℝ) < (regularizingCount (linearSeq c) φ t : ℝ) := Nat.cast_pos.mpr hpos
  nlinarith [show t < c from lt_of_lt_of_le ht hc]

/-- Local right-constancy of `m^φ`: at every `t ∈ regularizingDomain a φ` (for regularizing `φ`
or `φ = ⊤`), `m^φ` is constant on some `[t, t + δ) ⊆ regularizingDomain a φ`. -/
theorem exists_Ico_eq_regularizingCount {a : ℕ → ℝ} {φ : ℝ → ℝ≥0∞}
    (hφ : IsRegularizingFun φ ∨ φ = ⊤) {t : ℝ} (ht : t ∈ regularizingDomain a φ) :
    ∃ δ > 0, ∀ s ∈ Set.Ico t (t + δ),
      s ∈ regularizingDomain a φ ∧ regularizingCount a φ s = regularizingCount a φ t := by
  have hmono := monotone_of_reg_or_top hφ
  obtain ⟨r, hr_pos, hr_ball⟩ := Metric.isOpen_iff.mp
    (isOpen_regularizingDomain_of_reg_or_top hφ) t ht
  let t₁ : ℝ := t + r / 2
  have ht₁_lt : t < t₁ := by dsimp only [t₁]; linarith
  have ht₁_dom : t₁ ∈ regularizingDomain a φ := by
    refine hr_ball (Metric.mem_ball.mpr ?_)
    dsimp only [t₁]; rw [Real.dist_eq, abs_of_nonneg (by linarith)]; linarith
  let q := regularizingCount a φ t
  by_cases hex : ∃ s₀ ∈ Set.Ioc t t₁, regularizingCount a φ s₀ = q
  · obtain ⟨s₀, ⟨hs₀_gt, hs₀_le⟩, hs₀_eq⟩ := hex
    refine ⟨s₀ - t, sub_pos.mpr hs₀_gt, fun s ⟨hts, hss₀⟩ ↦ ?_⟩
    have hs_dom : s ∈ regularizingDomain a φ :=
      mem_regularizingDomain_of_le hmono ht₁_dom (le_trans (by linarith) hs₀_le)
    refine ⟨hs_dom, le_antisymm ?_ (monotoneOn_regularizingCount hmono ht hs_dom hts)⟩
    have hs₀_dom : s₀ ∈ regularizingDomain a φ := mem_regularizingDomain_of_le hmono ht₁_dom hs₀_le
    change regularizingCount a φ s ≤ q
    rw [← hs₀_eq]
    exact monotoneOn_regularizingCount hmono hs_dom hs₀_dom (by linarith)
  · exfalso
    let S : Set ℕ := {p : ℕ | ∃ s ∈ Set.Ioc t t₁, regularizingCount a φ s = p}
    have hS_ne : S.Nonempty := ⟨regularizingCount a φ t₁, t₁, ⟨ht₁_lt, le_rfl⟩, rfl⟩
    let p₀ := sInf S
    obtain ⟨s₀, ⟨hs₀_gt, hs₀_le⟩, hs₀_eq⟩ := Nat.sInf_mem hS_ne
    have hq_lt_p₀ : q < p₀ := by
      have hs₀_dom := mem_regularizingDomain_of_le hmono ht₁_dom hs₀_le
      have hge := monotoneOn_regularizingCount hmono ht hs₀_dom hs₀_gt.le
      rw [hs₀_eq] at hge
      refine lt_of_le_of_ne hge fun hne ↦ hex ⟨s₀, ⟨hs₀_gt, hs₀_le⟩, hs₀_eq.trans hne.symm⟩
    have hconst : ∀ s ∈ Set.Ioc t s₀, regularizingCount a φ s = p₀ := fun s ⟨hst, hss₀⟩ ↦ by
      have hs_dom := mem_regularizingDomain_of_le hmono ht₁_dom (hss₀.trans hs₀_le)
      have hs₀_dom := mem_regularizingDomain_of_le hmono ht₁_dom hs₀_le
      refine le_antisymm ?_ (Nat.sInf_le ⟨s, ⟨hst, hss₀.trans hs₀_le⟩, rfl⟩)
      change regularizingCount a φ s ≤ sInf S
      rw [← hs₀_eq]
      exact monotoneOn_regularizingCount hmono hs_dom hs₀_dom hss₀
    have hp₀_t : (p₀ : ℝ≥0∞) ≤ φ t := by
      rcases hφ with hreg | rfl
      · by_contra hlt; push Not at hlt
        have hcont : ContinuousAt φ t := hreg.continuousOn.continuousAt
          ((isOpen_lt_ereal _).mem_nhds ((hreg.regularizingDomain_eq a).symm ▸ ht))
        obtain ⟨s, hs, hs_lt⟩ := (Filter.Eventually.and (Ioo_mem_nhdsGT hs₀_gt)
          ((hcont.tendsto.mono_left nhdsWithin_le_nhds).eventually (Iio_mem_nhds hlt))).exists
        have hs_dom := mem_regularizingDomain_of_le hmono ht₁_dom (hs.2.le.trans hs₀_le)
        have hle_s : (p₀ : ℝ≥0∞) ≤ φ s :=
          hconst s ⟨hs.1, hs.2.le⟩ ▸ regularizingCount_le_apply hs_dom
        exact not_le_of_gt hs_lt hle_s
      · exact le_top
    have hle_t : a p₀ - (p₀ : ℝ) * t ≤ a q - (q : ℝ) * t := by
      have hcont : ContinuousAt (fun s : ℝ ↦ (a p₀ - (p₀ : ℝ) * s) - (a q - (q : ℝ) * s)) t := by
        fun_prop
      have hnonpos : ((a p₀ - (p₀ : ℝ) * t) - (a q - (q : ℝ) * t)) ≤ 0 := by
        refine le_of_tendsto (hcont.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi t))) ?_
        filter_upwards [Ioo_mem_nhdsGT hs₀_gt] with s hs
        have hs_dom := mem_regularizingDomain_of_le hmono ht₁_dom (hs.2.le.trans hs₀_le)
        have hm_eq : regularizingCount a φ s = p₀ := hconst s ⟨hs.1, hs.2.le⟩
        have hq_s : (q : ℝ≥0∞) ≤ φ s :=
          le_trans (Nat.cast_le.mpr hq_lt_p₀.le) (hm_eq ▸ regularizingCount_le_apply hs_dom)
        have hseg := (point_mem_supportingSegment_iff.mp
          (regularizingCount_mem_supportingSegment hs_dom)).2
        rw [hm_eq] at hseg
        linarith [supportingIntercept_le hs_dom hq_s]
      linarith
    have hq_seg := (point_mem_supportingSegment_iff.mp
      (regularizingCount_mem_supportingSegment ht)).2
    have hp₀_eq : a p₀ - (p₀ : ℝ) * t = supportingIntercept a φ t :=
      le_antisymm (hq_seg ▸ hle_t) (supportingIntercept_le ht hp₀_t)
    have hp₀_le_q : p₀ ≤ q := le_regularizingCount_of_mem_supportingSegment ht
      (point_mem_supportingSegment_iff.mpr ⟨hp₀_t, hp₀_eq⟩)
    omega

/-- `regularizingCount a φ` is continuous from the right on `regularizingDomain a φ`. -/
theorem continuousWithinAt_regularizingCount_Ici {a : ℕ → ℝ} {φ : ℝ → ℝ≥0∞}
    (hφ : IsRegularizingFun φ ∨ φ = ⊤) {t : ℝ} (ht : t ∈ regularizingDomain a φ) :
    ContinuousWithinAt (regularizingCount a φ) (Set.Ici t) t := by
  obtain ⟨δ, hδ, hconst⟩ := exists_Ico_eq_regularizingCount hφ ht
  refine continuousWithinAt_const.congr_of_eventuallyEq ?_ rfl
  filter_upwards [Ico_mem_nhdsGE (lt_add_of_pos_right t hδ)] with s hs
  exact (hconst s hs).2

/-! ### Section 5.8: Trace function `A^φ` and jump discontinuities -/

/-- Attainment formula for the trace function: on `regularizingDomain a φ`,
`A^φ(t) = m^φ(t) * t - a_{m^φ(t)}`. -/
theorem regularizingTrace_eq_count_mul_sub {a : ℕ → ℝ} {φ : ℝ → ℝ≥0∞} {t : ℝ}
    (ht : t ∈ regularizingDomain a φ) :
    regularizingTrace a φ t = (regularizingCount a φ t : ℝ) * t - a (regularizingCount a φ t) := by
  rw [regularizingTrace_apply,
    ← (point_mem_supportingSegment_iff.mp (regularizingCount_mem_supportingSegment ht)).2]
  ring

/-- Lower bound `p * t - a_p ≤ A^φ(t)` for every `t ∈ regularizingDomain a φ` and
`(p : ℝ≥0∞) ≤ φ t`. -/
theorem mul_sub_le_regularizingTrace {a : ℕ → ℝ} {φ : ℝ → ℝ≥0∞} {t : ℝ}
    (ht : t ∈ regularizingDomain a φ) {p : ℕ} (hp : (p : ℝ≥0∞) ≤ φ t) :
    (p : ℝ) * t - a p ≤ regularizingTrace a φ t := by
  rw [regularizingTrace_apply]; linarith [supportingIntercept_le ht hp]

/-- Supremum formula for the trace function: on `regularizingDomain a φ`,
`A^φ(t) = sup_{0 ≤ p ≤ φ(t)} (p t - a_p)`. -/
theorem regularizingTrace_eq_ciSup {a : ℕ → ℝ} {φ : ℝ → ℝ≥0∞} {t : ℝ}
    (ht : t ∈ regularizingDomain a φ) :
    regularizingTrace a φ t = ⨆ p : {q : ℕ // (q : ℝ≥0∞) ≤ φ t}, ((p : ℝ) * t - a p) := by
  refine (IsGreatest.csSup_eq ?_).symm
  refine ⟨⟨⟨regularizingCount a φ t, regularizingCount_le_apply ht⟩,
    (regularizingTrace_eq_count_mul_sub ht).symm⟩, ?_⟩
  rintro _ ⟨⟨p, hp⟩, rfl⟩
  exact mul_sub_le_regularizingTrace ht hp

/-- For `φ = ⊤` and `t ∈ regularizingDomain a ⊤`, `A^⊤(t) = (traceFun a t).toReal`. -/
theorem regularizingTrace_top_eq_traceFun_toReal {a : ℕ → ℝ} {t : ℝ}
    (ht : t ∈ regularizingDomain a ⊤) :
    regularizingTrace a ⊤ t = (traceFun a (t : EReal)).toReal := by
  have ht_sl : (t : EReal) < slopeLiminf a := by simpa [regularizingDomain_top] using ht
  rw [traceFun_toReal_eq_ciSup ht_sl, regularizingTrace_eq_ciSup ht, iSup, iSup]
  congr 1; ext y
  exact ⟨fun ⟨⟨p, _⟩, hy⟩ ↦ ⟨p, hy⟩, fun ⟨p, hy⟩ ↦ ⟨⟨p, le_top⟩, hy⟩⟩

/-- Whenever `φ t < 1`, `regularizingTrace a φ t = -a 0`. -/
theorem regularizingTrace_eq_neg_zero_of_lt_one (a : ℕ → ℝ) {φ : ℝ → ℝ≥0∞} {t : ℝ}
    (h1 : φ t < 1) : regularizingTrace a φ t = -a 0 := by
  rw [regularizingTrace_apply, supportingIntercept_of_lt_one a h1]

/-- For every `t ∈ slopeInterval a φ 0`, `regularizingTrace a φ t = -a 0`. -/
theorem regularizingTrace_eq_neg_zero_of_mem_slopeInterval_zero {a : ℕ → ℝ} {φ : ℝ → ℝ≥0∞}
    {t : ℝ} (ht : t ∈ slopeInterval a φ 0) : regularizingTrace a φ t = -a 0 := by
  have hseg := (point_mem_supportingSegment_iff.mp (mem_slopeInterval_iff.mp ht).2).2
  rw [regularizingTrace_apply, ← hseg]; simp

/-- Non-strictness on the full domain: whenever `regularizingDomain a φ` is nonempty (for
regularizing `φ` or `φ = ⊤`), `A^φ` is never strictly increasing on `regularizingDomain a φ`, as it
is constant equal to `-a 0` for all sufficiently small `t`. -/
theorem not_strictMonoOn_regularizingTrace {a : ℕ → ℝ} {φ : ℝ → ℝ≥0∞}
    (hφ : IsRegularizingFun φ ∨ φ = ⊤) (hne : (regularizingDomain a φ).Nonempty) :
    ¬ StrictMonoOn (regularizingTrace a φ) (regularizingDomain a φ) := by
  intro hstrict
  obtain ⟨t₀, _, hlow⟩ := exists_le_supportingSegment_eq_singleton_zero hφ hne
  have ht₁ := hlow (t₀ - 1) (by linarith)
  have ht₂ := hlow t₀ le_rfl
  have hlt : regularizingTrace a φ (t₀ - 1) < regularizingTrace a φ t₀ :=
    hstrict ht₁.1 ht₂.1 (by linarith)
  simp only [regularizingTrace_apply, ht₁.2.2, ht₂.2.2] at hlt
  exact lt_irrefl _ hlt

/-- Explicit non-strictness counterexample: for `φ(t) = ENNReal.ofReal (Real.exp t)` and any
`a : ℕ → ℝ`, `A^φ(-2) = -a 0 = A^φ(-1)` on `J^φ = Set.univ`. -/
theorem not_strictMonoOn_regularizingTrace_exp (a : ℕ → ℝ) :
    let φ : ℝ → ℝ≥0∞ := fun t ↦ ENNReal.ofReal (Real.exp t)
    regularizingTrace a φ (-2) = -a 0 ∧ regularizingTrace a φ (-1) = -a 0 ∧
      ¬ StrictMonoOn (regularizingTrace a φ) (regularizingDomain a φ) := by
  intro φ
  have h2 : φ (-2) < 1 := ENNReal.ofReal_lt_one.mpr (Real.exp_lt_one_iff.mpr (by norm_num))
  have h1 : φ (-1) < 1 := ENNReal.ofReal_lt_one.mpr (Real.exp_lt_one_iff.mpr (by norm_num))
  exact ⟨regularizingTrace_eq_neg_zero_of_lt_one a h2,
    regularizingTrace_eq_neg_zero_of_lt_one a h1,
    not_strictMonoOn_regularizingTrace (Or.inl isRegularizingFun_ofReal_exp)
      (isRegularizingFun_ofReal_exp.regularizingDomain_nonempty a)⟩

/-- For monotone `φ`, `A^φ` is monotone non-decreasing on `regularizingDomain a φ`. -/
theorem monotoneOn_regularizingTrace {a : ℕ → ℝ} {φ : ℝ → ℝ≥0∞} (hφ : Monotone φ) :
    MonotoneOn (regularizingTrace a φ) (regularizingDomain a φ) := by
  intro t₁ ht₁ t₂ ht₂ hle
  rw [regularizingTrace_eq_count_mul_sub ht₁]
  have hp : (regularizingCount a φ t₁ : ℝ≥0∞) ≤ φ t₂ :=
    le_trans (regularizingCount_le_apply ht₁) (hφ hle)
  have hmul : (regularizingCount a φ t₁ : ℝ) * t₁ ≤ (regularizingCount a φ t₁ : ℝ) * t₂ :=
    mul_le_mul_of_nonneg_left hle (Nat.cast_nonneg _)
  linarith [mul_sub_le_regularizingTrace ht₂ hp]

/-- For monotone `φ`, `A^φ` is strictly increasing on
`{t ∈ regularizingDomain a φ | 1 ≤ regularizingCount a φ t}`. -/
theorem strictMonoOn_regularizingTrace {a : ℕ → ℝ} {φ : ℝ → ℝ≥0∞} (hφ : Monotone φ) :
    StrictMonoOn (regularizingTrace a φ)
      {t ∈ regularizingDomain a φ | 1 ≤ regularizingCount a φ t} := by
  intro t₁ ⟨ht₁, hm₁⟩ t₂ ⟨ht₂, _⟩ hlt
  rw [regularizingTrace_eq_count_mul_sub ht₁]
  have hp : (regularizingCount a φ t₁ : ℝ≥0∞) ≤ φ t₂ :=
    le_trans (regularizingCount_le_apply ht₁) (hφ hlt.le)
  have hm_pos : (0 : ℝ) < (regularizingCount a φ t₁ : ℝ) := Nat.cast_pos.mpr hm₁
  have hmul : (regularizingCount a φ t₁ : ℝ) * t₁ < (regularizingCount a φ t₁ : ℝ) * t₂ :=
    mul_lt_mul_of_pos_left hlt hm_pos
  linarith [mul_sub_le_regularizingTrace ht₂ hp]

/-- For monotone `φ`, `A^φ` is strictly increasing on
`{t ∈ regularizingDomain a φ | t ∉ slopeInterval a φ 0}`. -/
theorem strictMonoOn_regularizingTrace_of_not_mem_slopeInterval_zero {a : ℕ → ℝ}
    {φ : ℝ → ℝ≥0∞} (hφ : Monotone φ) :
    StrictMonoOn (regularizingTrace a φ)
      {t ∈ regularizingDomain a φ | t ∉ slopeInterval a φ 0} :=
  (strictMonoOn_regularizingTrace hφ).mono fun _ ⟨ht, hnot⟩ ↦
    ⟨ht, one_le_regularizingCount_of_not_mem_slopeInterval_zero ht hnot⟩

/-- For `φ = ⊤` with `slopeInterval a ⊤ 0` bounded above, `A^⊤` is strictly increasing past
`sSup (slopeInterval a ⊤ 0)`. -/
theorem strictMonoOn_regularizingTrace_top_ge_sSup {a : ℕ → ℝ}
    (hbdd : BddAbove (slopeInterval a ⊤ 0)) :
    StrictMonoOn (regularizingTrace a ⊤)
      {t ∈ regularizingDomain a ⊤ | sSup (slopeInterval a ⊤ 0) ≤ t} := by
  intro t₁ ⟨ht₁, hle₁⟩ t₂ ⟨ht₂, _⟩ hlt
  have ht₂_not : t₂ ∉ slopeInterval a ⊤ 0 := fun hmem ↦
    not_le_of_gt (lt_of_le_of_lt hle₁ hlt) (le_csSup hbdd hmem)
  have hm₂ : 1 ≤ regularizingCount a ⊤ t₂ :=
    one_le_regularizingCount_of_not_mem_slopeInterval_zero ht₂ ht₂_not
  rcases eq_or_lt_of_le hle₁ with _ | hlt₁
  · by_cases ht₁_mem : t₁ ∈ slopeInterval a ⊤ 0
    · have hlt0 : supportingIntercept a ⊤ t₂ < a 0 := by
        refine lt_of_le_of_ne (by simpa using supportingIntercept_le ht₂ (p := 0) le_top) fun h ↦ ?_
        exact ht₂_not (mem_slopeInterval_iff.mpr ⟨ht₂, point_mem_supportingSegment_iff.mpr
          ⟨le_top, by simpa using h.symm⟩⟩)
      rw [regularizingTrace_eq_neg_zero_of_mem_slopeInterval_zero ht₁_mem, regularizingTrace_apply]
      linarith
    · exact strictMonoOn_regularizingTrace monotone_const
        ⟨ht₁, one_le_regularizingCount_of_not_mem_slopeInterval_zero ht₁ ht₁_mem⟩ ⟨ht₂, hm₂⟩ hlt
  · have ht₁_not : t₁ ∉ slopeInterval a ⊤ 0 := fun hmem ↦
      not_le_of_gt hlt₁ (le_csSup hbdd hmem)
    exact strictMonoOn_regularizingTrace monotone_const
      ⟨ht₁, one_le_regularizingCount_of_not_mem_slopeInterval_zero ht₁ ht₁_not⟩ ⟨ht₂, hm₂⟩ hlt

/-- Limit at `-∞`: `A^φ(t) → -a 0` as `t → -∞` when `regularizingDomain a φ` is nonempty. -/
theorem tendsto_regularizingTrace_atBot {a : ℕ → ℝ} {φ : ℝ → ℝ≥0∞}
    (hφ : IsRegularizingFun φ ∨ φ = ⊤) (hne : (regularizingDomain a φ).Nonempty) :
    Tendsto (regularizingTrace a φ) atBot (𝓝 (-a 0)) := by
  obtain ⟨t₀, -, hlow⟩ := exists_le_supportingSegment_eq_singleton_zero hφ hne
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_le_atBot t₀] with t ht
  rw [regularizingTrace_apply, (hlow t ht).2.2]

/-- Right-derivative of `A^φ`: on `regularizingDomain a φ`, `A^φ` has right-hand derivative
`m^φ(t)` at `t`. -/
theorem hasDerivWithinAt_regularizingTrace_Ici {a : ℕ → ℝ} {φ : ℝ → ℝ≥0∞}
    (hφ : IsRegularizingFun φ ∨ φ = ⊤) {t : ℝ} (ht : t ∈ regularizingDomain a φ) :
    HasDerivWithinAt (regularizingTrace a φ) (regularizingCount a φ t : ℝ) (Set.Ici t) t := by
  obtain ⟨δ, hδ, hconst⟩ := exists_Ico_eq_regularizingCount hφ ht
  let m : ℝ := (regularizingCount a φ t : ℝ)
  have haff :
      HasDerivWithinAt (fun s : ℝ ↦ m * s - a (regularizingCount a φ t)) (m * 1)
        (Set.Ici t) t :=
    ((hasDerivWithinAt_id t (Set.Ici t)).const_mul m).sub_const (a (regularizingCount a φ t))
  rw [mul_one] at haff
  refine haff.congr_of_eventuallyEq_of_mem ?_ Set.self_mem_Ici
  filter_upwards [Ico_mem_nhdsGE (lt_add_of_pos_right t hδ)] with s hs
  obtain ⟨hs_dom, hs_eq⟩ := hconst s hs
  rw [regularizingTrace_eq_count_mul_sub hs_dom, hs_eq]

/-- Right-continuity of `A^φ` on `regularizingDomain a φ`. -/
theorem continuousWithinAt_regularizingTrace_Ici {a : ℕ → ℝ} {φ : ℝ → ℝ≥0∞}
    (hφ : IsRegularizingFun φ ∨ φ = ⊤) {t : ℝ} (ht : t ∈ regularizingDomain a φ) :
    ContinuousWithinAt (regularizingTrace a φ) (Set.Ici t) t :=
  (hasDerivWithinAt_regularizingTrace_Ici hφ ht).continuousWithinAt

private lemma left_behavior_of_mem_domain {a : ℕ → ℝ} {φ : ℝ → ℝ≥0∞}
    (hφ : IsRegularizingFun φ ∨ φ = ⊤) {t : ℝ} (ht : t ∈ regularizingDomain a φ) :
    ContinuousWithinAt (regularizingTrace a φ) (Set.Iic t) t ∨
      ∃ r₀ : ℕ, IsDiscontinuityIndex a φ r₀ ∧ t = sInf (slopeInterval a φ r₀) ∧
        let q₀ := prevPrincipalIndex a φ r₀
        Tendsto (regularizingTrace a φ) (𝓝[<] t) (𝓝 ((q₀ : ℝ) * t - a q₀)) ∧
          (q₀ : ℝ) * t - a q₀ < regularizingTrace a φ t := by
  let S : Set ℕ := {r : ℕ | ((r : ℝ), a r) ∈ supportingSegment a φ t}
  let r₀ := sInf S
  have hr₀_seg : ((r₀ : ℝ), a r₀) ∈ supportingSegment a φ t :=
    Nat.sInf_mem (supportingSegment_nonempty ht)
  have hr₀_mem : t ∈ slopeInterval a φ r₀ := mem_slopeInterval_iff.mpr ⟨ht, hr₀_seg⟩
  have hr₀_prin : IsPrincipalIndex a φ r₀ := isPrincipalIndex_of_mem_slopeInterval hr₀_mem
  have hmono := monotone_of_reg_or_top hφ
  rcases Nat.eq_zero_or_pos r₀ with hr₀0 | hr₀1
  · left
    have hr₀_mem0 : t ∈ slopeInterval a φ 0 := hr₀0 ▸ hr₀_mem
    have hpair : IsRegularizingFun φ ∨ (φ = ⊤ ∧ slopeLiminf a ≠ ⊥) := by
      rcases hφ with hreg | rfl
      · exact Or.inl hreg
      · exact Or.inr ⟨rfl, regularizingDomain_top_nonempty_iff.mp ⟨t, ht⟩⟩
    obtain ⟨t₀, _, hsub0⟩ := exists_Iic_subset_slopeInterval_zero hpair
    refine continuousWithinAt_const.congr_of_eventuallyEq ?_
      (regularizingTrace_eq_neg_zero_of_mem_slopeInterval_zero hr₀_mem0)
    filter_upwards [self_mem_nhdsWithin] with s hs
    have hs0 : s ∈ slopeInterval a φ 0 := by
      rcases le_or_gt s t₀ with hst₀ | ht₀s
      · exact hsub0 hst₀
      · exact (ordConnected_slopeInterval hmono a 0).out (hsub0 le_rfl) hr₀_mem0
          ⟨ht₀s.le, Set.mem_Iic.mp hs⟩
    exact regularizingTrace_eq_neg_zero_of_mem_slopeInterval_zero hs0
  · let τ₀ := sInf (slopeInterval a φ r₀)
    have hτ₀_mem := sInf_mem_slopeInterval hφ hr₀1 hr₀_prin
    have hτ₀_le : τ₀ ≤ t := csInf_le (bddBelow_slopeInterval_of_one_le hφ hr₀1 hr₀_prin) hr₀_mem
    rcases lt_or_eq_of_le hτ₀_le with hlt | heq
    · left
      have heq_t : regularizingTrace a φ t = (r₀ : ℝ) * t - a r₀ := by
        rw [regularizingTrace_apply, ← (point_mem_supportingSegment_iff.mp hr₀_seg).2]; ring
      have haff : ContinuousWithinAt (fun s : ℝ ↦ (r₀ : ℝ) * s - a r₀) (Set.Iic t) t :=
        (continuous_const.mul continuous_id |>.sub continuous_const).continuousAt.continuousWithinAt
      refine haff.congr_of_eventuallyEq ?_ heq_t
      filter_upwards [Icc_mem_nhdsLE hlt] with s hs
      have hs_mem : s ∈ slopeInterval a φ r₀ :=
        (ordConnected_slopeInterval hmono a r₀).out hτ₀_mem hr₀_mem hs
      rw [regularizingTrace_apply,
        ← (point_mem_supportingSegment_iff.mp (mem_slopeInterval_iff.mp hs_mem).2).2]
      ring
    · right
      have heq' : sInf (slopeInterval a φ r₀) = t := heq
      let q₀ := prevPrincipalIndex a φ r₀
      have hq₀_lt : q₀ < r₀ := prevPrincipalIndex_lt a φ hr₀1
      have ht_not_q₀ : t ∉ slopeInterval a φ q₀ := fun hmem ↦
        not_le_of_gt hq₀_lt (Nat.sInf_le (mem_slopeInterval_iff.mp hmem).2)
      have hd : IsDiscontinuityIndex a φ r₀ :=
        isDiscontinuityIndex_iff.mpr ⟨hr₀_prin, hr₀1, heq' ▸ ht_not_q₀⟩
      refine ⟨r₀, hd, heq'.symm, ?_, ?_⟩
      · rcases Nat.eq_zero_or_pos q₀ with hq₀0 | hq₀1
        · have hsub : Set.Iio t ⊆ slopeInterval a φ q₀ := by
            rw [hq₀0, ← heq']
            exact Iio_subset_slopeInterval_zero_of_prevPrincipalIndex hφ hr₀1 hr₀_prin hq₀0
          have hlim : Tendsto (fun _ : ℝ ↦ (q₀ : ℝ) * t - a q₀) (𝓝[<] t)
              (𝓝 ((q₀ : ℝ) * t - a q₀)) := tendsto_const_nhds
          refine hlim.congr' ?_
          rw [Filter.EventuallyEq, eventually_nhdsWithin_iff]
          exact Filter.Eventually.of_forall fun s hs ↦ by
            have hs_seg := (point_mem_supportingSegment_iff.mp
              (mem_slopeInterval_iff.mp (hsub hs)).2).2
            rw [regularizingTrace_apply, ← hs_seg, hq₀0]; simp
        · have hq₀_prin := isPrincipalIndex_prevPrincipalIndex a φ hr₀1
          have hinf_q₀ := sInf_mem_slopeInterval hφ hq₀1 hq₀_prin
          have hinf_lt : sInf (slopeInterval a φ q₀) < t := lt_of_le_of_ne
            (le_of_mem_slopeInterval_of_lt hmono hq₀_lt hinf_q₀ hr₀_mem)
            fun h ↦ ht_not_q₀ (h ▸ hinf_q₀)
          have hsub : Set.Ico (sInf (slopeInterval a φ q₀)) t ⊆ slopeInterval a φ q₀ := by
            rw [← heq']
            exact Ico_subset_slopeInterval_of_prevPrincipalIndex hφ hr₀1 hr₀_prin hq₀1
          have hcont : Tendsto (fun s : ℝ ↦ (q₀ : ℝ) * s - a q₀) (𝓝[<] t)
              (𝓝 ((q₀ : ℝ) * t - a q₀)) :=
            (continuous_const.mul continuous_id |>.sub continuous_const).continuousAt.mono_left
              nhdsWithin_le_nhds
          refine hcont.congr' ?_
          rw [Filter.EventuallyEq, eventually_nhdsWithin_iff]
          filter_upwards [eventually_gt_nhds hinf_lt] with s hs_gt hs_lt
          have hs_seg := (point_mem_supportingSegment_iff.mp
            (mem_slopeInterval_iff.mp (hsub ⟨hs_gt.le, hs_lt⟩)).2).2
          rw [regularizingTrace_apply, ← hs_seg]; ring
      · have hq₀_le : (q₀ : ℝ≥0∞) ≤ φ t := le_trans (Nat.cast_le.mpr hq₀_lt.le)
          (point_mem_supportingSegment_iff.mp hr₀_seg).1
        refine lt_of_le_of_ne (mul_sub_le_regularizingTrace ht hq₀_le) fun heq_tr ↦ ?_
        apply ht_not_q₀
        refine mem_slopeInterval_iff.mpr ⟨ht, point_mem_supportingSegment_iff.mpr ⟨hq₀_le, ?_⟩⟩
        rw [regularizingTrace_apply] at heq_tr; linarith

/-- Jump discontinuity of `A^φ` at `t = sInf (slopeInterval a φ p)` whenever `p` is an index of
discontinuity: the left limit equals `q * t - a q` where `q = prevPrincipalIndex a φ p`, strictly
below `A^φ(t)`. -/
theorem tendsto_regularizingTrace_nhdsLT_of_isDiscontinuityIndex {a : ℕ → ℝ} {φ : ℝ → ℝ≥0∞}
    (hφ : IsRegularizingFun φ ∨ φ = ⊤) {p : ℕ} (hd : IsDiscontinuityIndex a φ p) :
    let t := sInf (slopeInterval a φ p)
    let q := prevPrincipalIndex a φ p
    Tendsto (regularizingTrace a φ) (𝓝[<] t) (𝓝 ((q : ℝ) * t - a q)) ∧
      (q : ℝ) * t - a q < regularizingTrace a φ t := by
  obtain ⟨hp, hp0, hnot⟩ := isDiscontinuityIndex_iff.mp hd
  set t := sInf (slopeInterval a φ p)
  set q := prevPrincipalIndex a φ p
  have ht_mem := sInf_mem_slopeInterval hφ hp0 hp
  have ht_dom : t ∈ regularizingDomain a φ := (mem_slopeInterval_iff.mp ht_mem).1
  have hmono := monotone_of_reg_or_top hφ
  have hq_lt : q < p := prevPrincipalIndex_lt a φ hp0
  have hq_le : (q : ℝ≥0∞) ≤ φ t :=
    le_trans (Nat.cast_le.mpr hq_lt.le) (natCast_le_apply_sInf_slopeInterval hφ hp0 hp)
  have hleft : Tendsto (regularizingTrace a φ) (𝓝[<] t) (𝓝 ((q : ℝ) * t - a q)) := by
    rcases Nat.eq_zero_or_pos q with hq0 | hq1
    · have hsub : Set.Iio t ⊆ slopeInterval a φ 0 :=
        Iio_subset_slopeInterval_zero_of_prevPrincipalIndex hφ hp0 hp hq0
      have hconst : Tendsto (fun _ : ℝ ↦ (q : ℝ) * t - a q) (𝓝[<] t)
          (𝓝 ((q : ℝ) * t - a q)) := tendsto_const_nhds
      refine hconst.congr' ?_
      rw [Filter.EventuallyEq, eventually_nhdsWithin_iff]
      exact Filter.Eventually.of_forall fun s hs ↦ by
        rw [regularizingTrace_eq_neg_zero_of_mem_slopeInterval_zero (hsub hs), hq0]; simp
    · have hq_prin := isPrincipalIndex_prevPrincipalIndex a φ hp0
      have hinf_q := sInf_mem_slopeInterval hφ hq1 hq_prin
      have hinf_lt : sInf (slopeInterval a φ q) < t := lt_of_le_of_ne
        (le_of_mem_slopeInterval_of_lt hmono hq_lt hinf_q ht_mem) fun h ↦ hnot (h ▸ hinf_q)
      have hsub := Ico_subset_slopeInterval_of_prevPrincipalIndex hφ hp0 hp hq1
      have hcont : Tendsto (fun s : ℝ ↦ (q : ℝ) * s - a q) (𝓝[<] t) (𝓝 ((q : ℝ) * t - a q)) :=
        (continuous_const.mul continuous_id |>.sub continuous_const).continuousAt.mono_left
          nhdsWithin_le_nhds
      refine hcont.congr' ?_
      rw [Filter.EventuallyEq, eventually_nhdsWithin_iff]
      filter_upwards [eventually_gt_nhds hinf_lt] with s hs_gt hs_lt
      have hs_seg := (point_mem_supportingSegment_iff.mp
        (mem_slopeInterval_iff.mp (hsub ⟨hs_gt.le, hs_lt⟩)).2).2
      rw [regularizingTrace_apply, ← hs_seg]; ring
  refine ⟨hleft, lt_of_le_of_ne (mul_sub_le_regularizingTrace ht_dom hq_le) fun heq ↦ ?_⟩
  apply hnot
  refine mem_slopeInterval_iff.mpr ⟨ht_dom, point_mem_supportingSegment_iff.mpr ⟨hq_le, ?_⟩⟩
  rw [regularizingTrace_apply] at heq; linarith

/-- Exact continuity characterization of `A^φ` on `regularizingDomain a φ`: `A^φ` is continuous
at `t ∈ J^φ` iff `t` is not `sInf (slopeInterval a φ p)` for any discontinuity index `p`. -/
theorem continuousAt_regularizingTrace_iff_not_exists_isDiscontinuityIndex {a : ℕ → ℝ}
    {φ : ℝ → ℝ≥0∞} (hφ : IsRegularizingFun φ ∨ φ = ⊤) {t : ℝ}
    (ht : t ∈ regularizingDomain a φ) :
    ContinuousAt (regularizingTrace a φ) t ↔
      ¬ ∃ p : ℕ, IsDiscontinuityIndex a φ p ∧ t = sInf (slopeInterval a φ p) := by
  constructor
  · rintro hcont ⟨p, hd, rfl⟩
    obtain ⟨hleft, hlt⟩ := tendsto_regularizingTrace_nhdsLT_of_isDiscontinuityIndex hφ hd
    have heq := tendsto_nhds_unique hleft (hcont.tendsto.mono_left nhdsWithin_le_nhds)
    linarith
  · intro hnot
    have hright := continuousWithinAt_regularizingTrace_Ici hφ ht
    rcases left_behavior_of_mem_domain hφ ht with hleft | ⟨r₀, hd, heq, _⟩
    · exact continuousAt_iff_continuous_left_right.mpr ⟨hleft, hright⟩
    · exact absurd ⟨r₀, hd, heq⟩ hnot

/-- At `t = sInf (slopeInterval a φ p)` (for principal `p ≥ 1`), `A^φ` is continuous at `t` iff `p`
is not an index of discontinuity. -/
theorem continuousAt_regularizingTrace_sInf_iff {a : ℕ → ℝ} {φ : ℝ → ℝ≥0∞}
    (hφ : IsRegularizingFun φ ∨ φ = ⊤) {p : ℕ} (hp0 : 0 < p) (hp : IsPrincipalIndex a φ p) :
    ContinuousAt (regularizingTrace a φ) (sInf (slopeInterval a φ p)) ↔
      ¬ IsDiscontinuityIndex a φ p := by
  set t := sInf (slopeInterval a φ p)
  have ht_mem := sInf_mem_slopeInterval hφ hp0 hp
  have ht_dom : t ∈ regularizingDomain a φ := (mem_slopeInterval_iff.mp ht_mem).1
  rw [continuousAt_regularizingTrace_iff_not_exists_isDiscontinuityIndex hφ ht_dom]
  refine ⟨fun hnot hd ↦ hnot ⟨p, hd, rfl⟩, ?_⟩
  rintro hnd ⟨r, hd, hr_eq⟩
  obtain ⟨hr_prin, hr0, hnot_r⟩ := isDiscontinuityIndex_iff.mp hd
  have hmono := monotone_of_reg_or_top hφ
  rcases lt_trichotomy r p with hrp | rfl | hpr
  · rcases hφ with hreg | rfl
    · have hlt : (r : ℝ≥0∞) < φ (sInf (slopeInterval a φ r)) := by
        rw [← hr_eq]
        exact lt_of_lt_of_le (Nat.cast_lt.mpr hrp)
          (natCast_le_apply_sInf_slopeInterval (Or.inl hreg) hp0 hp)
      exact hreg.not_isDiscontinuityIndex_of_lt_apply hr0 hr_prin hlt hd
    · exact not_isDiscontinuityIndex_top a r hd
  · exact hnd hd
  · let q := prevPrincipalIndex a φ r
    have hp_le_q : p ≤ q := le_prevPrincipalIndex hpr hp
    rcases eq_or_lt_of_le hp_le_q with rfl | hpq
    · exact hnot_r (hr_eq ▸ ht_mem)
    · have hq_prin : IsPrincipalIndex a φ q := isPrincipalIndex_prevPrincipalIndex a φ hr0
      obtain ⟨s, hs⟩ := slopeInterval_nonempty_of_one_le (by omega) hq_prin
      have hr_mem := sInf_mem_slopeInterval hφ hr0 hr_prin
      have hts : t ≤ s := le_of_mem_slopeInterval_of_lt hmono hpq ht_mem hs
      have hsr : s ≤ sInf (slopeInterval a φ r) :=
        le_of_mem_slopeInterval_of_lt hmono (prevPrincipalIndex_lt a φ hr0) hs hr_mem
      have hs_eq : s = sInf (slopeInterval a φ r) := le_antisymm hsr (hr_eq ▸ hts)
      exact hnot_r (hs_eq ▸ hs)

/-- For `φ = ⊤`, `A^⊤` is continuous everywhere on `regularizingDomain a ⊤`. -/
theorem continuousOn_regularizingTrace_top (a : ℕ → ℝ) :
    ContinuousOn (regularizingTrace a ⊤) (regularizingDomain a ⊤) := fun _ ht ↦
  ((continuousAt_regularizingTrace_iff_not_exists_isDiscontinuityIndex (Or.inr rfl) ht).mpr
    fun ⟨p, hd, _⟩ ↦ not_isDiscontinuityIndex_top a p hd).continuousWithinAt

/-- Right-endpoint limit when `blowupPoint φ = ⊤`: `A^φ(t) → +∞` as `t → +∞`. -/
theorem IsRegularizingFun.tendsto_regularizingTrace_atTop {φ : ℝ → ℝ≥0∞}
    (hφ : IsRegularizingFun φ) (hT : blowupPoint φ = ⊤) (a : ℕ → ℝ) :
    Tendsto (regularizingTrace a φ) atTop atTop := by
  obtain ⟨_, hlim⟩ := hφ.blowupPoint_cases.resolve_right
    (by rintro ⟨T₀, hT₀, -⟩; exact EReal.coe_ne_top T₀ (hT₀.symm.trans hT))
  have h1 : ∀ᶠ t : ℝ in atTop, (1 : ℝ≥0∞) ≤ φ t :=
    (hlim.eventually (Ioi_mem_nhds ENNReal.one_lt_top)).mono fun _ ht ↦ ht.le
  have hlin : Tendsto (fun t : ℝ ↦ (1 : ℝ) * t - a 1) atTop atTop := by
    simpa [sub_eq_add_neg] using tendsto_atTop_add_const_right atTop (-a 1) tendsto_id
  refine tendsto_atTop_mono' atTop ?_ hlin
  filter_upwards [h1] with t ht
  have ht_dom : t ∈ regularizingDomain a φ := by rw [hφ.regularizingDomain_eq_univ hT]; trivial
  simpa using mul_sub_le_regularizingTrace ht_dom (p := 1) (by simpa using ht)

/-- Right-endpoint limit when `φ = ⊤` and `slopeLiminf a = ⊤`: `A^⊤(t) → +∞` as `t → +∞`. -/
theorem tendsto_regularizingTrace_top_atTop_of_slopeLiminf_eq_top {a : ℕ → ℝ}
    (ha : slopeLiminf a = ⊤) : Tendsto (regularizingTrace a ⊤) atTop atTop := by
  have hlin : Tendsto (fun t : ℝ ↦ (1 : ℝ) * t - a 1) atTop atTop := by
    simpa [sub_eq_add_neg] using tendsto_atTop_add_const_right atTop (-a 1) tendsto_id
  refine tendsto_atTop_mono' atTop ?_ hlin
  filter_upwards with t
  have ht_dom : t ∈ regularizingDomain a ⊤ := by rw [regularizingDomain_top_eq_univ a ha]; trivial
  simpa using mul_sub_le_regularizingTrace ht_dom (p := 1) le_top

/-- Right-endpoint limit when `blowupPoint φ = T₀` and `{p | IsPrincipalIndex a φ p}` is
finite with maximum `p₀`: `A^φ(t) → p₀ * T₀ - a p₀` as `t → T₀⁻`. -/
theorem IsRegularizingFun.tendsto_regularizingTrace_nhdsLT_of_finite {φ : ℝ → ℝ≥0∞}
    (hφ : IsRegularizingFun φ) {T₀ : ℝ} (hT : blowupPoint φ = (T₀ : EReal)) {a : ℕ → ℝ}
    (hfin : {p : ℕ | IsPrincipalIndex a φ p}.Finite) :
    let p₀ := sSup {p : ℕ | IsPrincipalIndex a φ p}
    Tendsto (regularizingTrace a φ) (𝓝[<] T₀) (𝓝 ((p₀ : ℝ) * T₀ - a p₀)) := by
  intro p₀
  have hcont : Tendsto (fun t : ℝ ↦ (p₀ : ℝ) * t - a p₀) (𝓝[<] T₀)
      (𝓝 ((p₀ : ℝ) * T₀ - a p₀)) :=
    (continuous_const.mul continuous_id |>.sub continuous_const).continuousAt.mono_left
      nhdsWithin_le_nhds
  refine hcont.congr' ?_
  have hcount : ∀ᶠ t : ℝ in 𝓝[<] T₀, regularizingCount a φ t = p₀ :=
    (hφ.tendsto_regularizingCount_nhdsLT_of_finite hT hfin) (isOpen_discrete {p₀} |>.mem_nhds rfl)
  rw [eventually_nhdsWithin_iff] at hcount
  rw [Filter.EventuallyEq, eventually_nhdsWithin_iff]
  filter_upwards [hcount] with t hm htL
  have ht_dom : t ∈ regularizingDomain a φ := (hφ.regularizingDomain_eq_Iio hT a).symm ▸ htL
  rw [regularizingTrace_eq_count_mul_sub ht_dom, hm htL]

/-- Root-growth counterexample sequence `a_p = -√p`. -/
noncomputable def sqrtNegSeq (p : ℕ) : ℝ := -Real.sqrt (p : ℝ)

theorem sqrtNegSeq_def : sqrtNegSeq = fun p : ℕ ↦ -Real.sqrt (p : ℝ) := by rfl

@[simp, grind =]
theorem sqrtNegSeq_apply (p : ℕ) : sqrtNegSeq p = -Real.sqrt (p : ℝ) := by rfl

/-- `sqrtNegSeq` has finite lower asymptotic slope `slopeLiminf sqrtNegSeq = 0`. -/
theorem slopeLiminf_sqrtNegSeq : slopeLiminf sqrtNegSeq = (0 : EReal) := by
  have hreal : Tendsto (fun p : ℕ ↦ sqrtNegSeq p / (p : ℝ)) atTop (𝓝 0) := by
    have hinv : Tendsto (fun p : ℕ ↦ -(Real.sqrt (p : ℝ))⁻¹) atTop (𝓝 0) := by
      simpa using (tendsto_inv_atTop_zero.comp
        (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)).neg
    refine hinv.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with p hp
    have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp
    have hsq : Real.sqrt (p : ℝ) * Real.sqrt (p : ℝ) = (p : ℝ) := Real.mul_self_sqrt hp_pos.le
    have hne : Real.sqrt (p : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hp_pos).ne'
    rw [sqrtNegSeq_apply]
    calc
      -(Real.sqrt (p : ℝ))⁻¹ =
          -(Real.sqrt (p : ℝ) / (Real.sqrt (p : ℝ) * Real.sqrt (p : ℝ))) := by
        rw [div_mul_cancel_left₀ hne]
      _ = -Real.sqrt (p : ℝ) / (p : ℝ) := by rw [hsq, neg_div]
  rw [slopeLiminf_def]
  exact ((continuous_coe_real_ereal.tendsto 0).comp hreal).liminf_eq

/-- `regularizingDomain sqrtNegSeq ⊤ = Set.Iio 0`. -/
theorem regularizingDomain_sqrtNegSeq_top :
    regularizingDomain sqrtNegSeq ⊤ = Set.Iio 0 :=
  regularizingDomain_top_eq_Iio sqrtNegSeq slopeLiminf_sqrtNegSeq

/-- Counterexample showing `A^⊤(t)` can diverge at `a_ι⁻`: `sqrtNegSeq` has finite
`slopeLiminf = 0`, yet `A^⊤(t) → +∞` as `t → 0⁻`. -/
theorem tendsto_regularizingTrace_sqrtNegSeq_top_nhdsLT :
    Tendsto (regularizingTrace sqrtNegSeq ⊤) (𝓝[<] 0) atTop := by
  rw [Filter.tendsto_atTop]; intro M
  obtain ⟨K, hK⟩ := exists_nat_ge (max M 0 + 1)
  let N : ℕ := K * K
  have hK_pos : 1 ≤ K := by
    by_contra hlt; have h0 : K = 0 := by omega
    subst h0; simp at hK; linarith [le_max_right M 0]
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (Nat.mul_pos hK_pos hK_pos)
  have hsqrt : Real.sqrt (N : ℝ) = (K : ℝ) := by
    have hcast : (N : ℝ) = (K : ℝ) * (K : ℝ) := by push_cast [N]; rfl
    rw [hcast, Real.sqrt_mul_self (Nat.cast_nonneg K)]
  have hlt0 : (-1 : ℝ) / (N : ℝ) < 0 := div_neg_of_neg_of_pos (by norm_num) hN_pos
  rw [eventually_nhdsWithin_iff]
  filter_upwards [eventually_gt_nhds hlt0] with t ht_gt ht_lt
  have ht_dom : t ∈ regularizingDomain sqrtNegSeq ⊤ :=
    regularizingDomain_sqrtNegSeq_top.symm ▸ ht_lt
  have hle := mul_sub_le_regularizingTrace ht_dom (p := N) le_top
  rw [sqrtNegSeq_apply, hsqrt] at hle
  have hmul : -1 < (N : ℝ) * t := by
    have hlt := mul_lt_mul_of_pos_left ht_gt hN_pos
    rwa [mul_div_assoc', mul_div_cancel_left₀ (-1 : ℝ) hN_pos.ne'] at hlt
  linarith [le_max_left M 0]

/-- Consequently, `(regularizingTrace sqrtNegSeq ⊤) '' Set.Iio 0` is not bounded above. -/
theorem not_bddAbove_regularizingTrace_sqrtNegSeq_top :
    ¬ BddAbove ((regularizingTrace sqrtNegSeq ⊤) '' Set.Iio 0) := by
  rintro ⟨B, hB⟩
  obtain ⟨t, ht_lt, ht_ge⟩ := (Filter.Eventually.and
    (self_mem_nhdsWithin : ∀ᶠ t : ℝ in 𝓝[<] 0, t < 0)
    (tendsto_regularizingTrace_sqrtNegSeq_top_nhdsLT.eventually
      (eventually_ge_atTop (B + 1)))).exists
  linarith [hB ⟨t, ht_lt, rfl⟩]

/-- Boundedness criterion at `a_ι⁻`: for `φ = ⊤` with `slopeLiminf a = a_ι`, `A^⊤` is bounded
above on `Set.Iio a_ι` iff `{a_p - p * a_ι | p ∈ ℕ}` is bounded below. -/
theorem bddAbove_image_regularizingTrace_top_iff {a : ℕ → ℝ} {a_ι : ℝ}
    (ha : slopeLiminf a = (a_ι : EReal)) :
    BddAbove ((regularizingTrace a ⊤) '' Set.Iio a_ι) ↔
      BddBelow (Set.range fun p : ℕ ↦ a p - (p : ℝ) * a_ι) := by
  have hdom : regularizingDomain a ⊤ = Set.Iio a_ι := regularizingDomain_top_eq_Iio a ha
  constructor
  · rintro ⟨B, hB⟩
    refine ⟨-B, Set.forall_mem_range.mpr fun p ↦ ?_⟩
    have hcont : ContinuousAt (fun t : ℝ ↦ (p : ℝ) * t - a p) a_ι := by fun_prop
    have hle : (p : ℝ) * a_ι - a p ≤ B := by
      refine le_of_tendsto (hcont.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Iio a_ι))) ?_
      rw [eventually_nhdsWithin_iff]
      refine Filter.Eventually.of_forall fun t ht ↦ ?_
      exact le_trans (mul_sub_le_regularizingTrace (hdom.symm ▸ ht) le_top)
        (hB ⟨t, ht, rfl⟩)
    linarith
  · rintro ⟨c, hc⟩
    refine ⟨-c, ?_⟩
    rintro _ ⟨t, ht, rfl⟩
    have ht_dom : t ∈ regularizingDomain a ⊤ := hdom.symm ▸ ht
    rw [regularizingTrace_eq_count_mul_sub ht_dom]
    let m := regularizingCount a ⊤ t
    have hmc : c ≤ a m - (m : ℝ) * a_ι := hc ⟨m, rfl⟩
    have hmul : (m : ℝ) * t ≤ (m : ℝ) * a_ι :=
      mul_le_mul_of_nonneg_left ht.le (Nat.cast_nonneg m)
    linarith

/-- Sharp finite limit at `a_ι⁻`: when `slopeLiminf a = a_ι` and
`BddBelow (Set.range fun p ↦ a p - p * a_ι)`, `A^⊤(t) → -(⨅ p, a p - p * a_ι)` as `t → a_ι⁻`. -/
theorem tendsto_regularizingTrace_top_nhdsLT_of_bddBelow {a : ℕ → ℝ} {a_ι : ℝ}
    (ha : slopeLiminf a = (a_ι : EReal))
    (hbdd : BddBelow (Set.range fun p : ℕ ↦ a p - (p : ℝ) * a_ι)) :
    Tendsto (regularizingTrace a ⊤) (𝓝[<] a_ι)
      (𝓝 (-(⨅ p : ℕ, (a p - (p : ℝ) * a_ι)))) := by
  have hdom : regularizingDomain a ⊤ = Set.Iio a_ι := regularizingDomain_top_eq_Iio a ha
  let L : ℝ := -(⨅ p : ℕ, (a p - (p : ℝ) * a_ι))
  have hL_ge : ∀ p : ℕ, (p : ℝ) * a_ι - a p ≤ L := fun p ↦ by
    have hle := ciInf_le hbdd p; dsimp only [L]; linarith
  have hA_le : ∀ t < a_ι, regularizingTrace a ⊤ t ≤ L := fun t ht ↦ by
    have ht_dom : t ∈ regularizingDomain a ⊤ := hdom.symm ▸ ht
    rw [regularizingTrace_eq_count_mul_sub ht_dom]
    let m := regularizingCount a ⊤ t
    have hmul : (m : ℝ) * t ≤ (m : ℝ) * a_ι := mul_le_mul_of_nonneg_left ht.le (Nat.cast_nonneg m)
    linarith [hL_ge m]
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  have hsup_lt : (⨅ p : ℕ, (a p - (p : ℝ) * a_ι)) < -L + ε / 2 := by dsimp only [L]; linarith
  obtain ⟨p, hp_lt⟩ := exists_lt_of_ciInf_lt (f := fun p : ℕ ↦ a p - (p : ℝ) * a_ι) hsup_lt
  let δ : ℝ := ε / (2 * ((p : ℝ) + 1))
  refine ⟨δ, div_pos hε (by positivity), fun {t} ht_lt hdist ↦ ?_⟩
  have hta : a_ι - t < δ := by
    rw [Real.dist_eq, abs_of_neg (sub_neg.mpr ht_lt)] at hdist; linarith
  have hmul_p : (p : ℝ) * (a_ι - t) < ε / 2 := by
    have h1 : (p : ℝ) * (a_ι - t) ≤ ((p : ℝ) + 1) * (a_ι - t) :=
      mul_le_mul_of_nonneg_right (by linarith) (sub_pos.mpr ht_lt).le
    have h2 : ((p : ℝ) + 1) * δ = ε / 2 := by dsimp [δ]; field_simp
    nlinarith [show 0 < (p : ℝ) + 1 by positivity]
  have hlow := mul_sub_le_regularizingTrace (hdom.symm ▸ ht_lt) (p := p) le_top
  have hhigh := hA_le t ht_lt
  rw [Real.dist_eq, abs_of_nonpos (by linarith)]
  linarith

/-- Whenever `slopeLiminf a = a_ι` and `{p | IsPrincipalIndex a ⊤ p}.Finite`,
`{a p - p * a_ι | p ∈ ℕ}` is bounded below and `A^⊤(t) → p₀ * a_ι - a p₀` as `t → a_ι⁻`. -/
theorem bddBelow_range_sub_mul_of_finite {a : ℕ → ℝ} {a_ι : ℝ}
    (ha : slopeLiminf a = (a_ι : EReal)) (hfin : {p : ℕ | IsPrincipalIndex a ⊤ p}.Finite) :
    BddBelow (Set.range fun p : ℕ ↦ a p - (p : ℝ) * a_ι) := by
  obtain ⟨q, hline⟩ := (finite_principalIndex_top_iff_of_slopeLiminf_eq_coe ha).mp hfin
  let B : ℝ := (Finset.Iic q).inf' Finset.nonempty_Iic (fun p ↦ a p - (p : ℝ) * a_ι)
  refine ⟨B, Set.forall_mem_range.mpr fun p ↦ ?_⟩
  by_cases hp : p ≤ q
  · exact Finset.inf'_le (fun r ↦ a r - (r : ℝ) * a_ι) (Finset.mem_Iic.mpr hp)
  · have hq_ge : B ≤ a q - (q : ℝ) * a_ι :=
      Finset.inf'_le (fun r ↦ a r - (r : ℝ) * a_ι) (Finset.mem_Iic.mpr le_rfl)
    linarith [hline p (not_le.mp hp).le]

/-- When `slopeLiminf a = a_ι` and `{p | IsPrincipalIndex a ⊤ p}.Finite` with maximum `p₀`,
`A^⊤(t) → p₀ * a_ι - a p₀` as `t → a_ι⁻`. -/
theorem tendsto_regularizingTrace_top_nhdsLT_of_finite {a : ℕ → ℝ} {a_ι : ℝ}
    (ha : slopeLiminf a = (a_ι : EReal)) (hfin : {p : ℕ | IsPrincipalIndex a ⊤ p}.Finite) :
    let p₀ := sSup {p : ℕ | IsPrincipalIndex a ⊤ p}
    Tendsto (regularizingTrace a ⊤) (𝓝[<] a_ι) (𝓝 ((p₀ : ℝ) * a_ι - a p₀)) := by
  intro p₀
  have hcont : Tendsto (fun t : ℝ ↦ (p₀ : ℝ) * t - a p₀) (𝓝[<] a_ι)
      (𝓝 ((p₀ : ℝ) * a_ι - a p₀)) :=
    (continuous_const.mul continuous_id |>.sub continuous_const).continuousAt.mono_left
      nhdsWithin_le_nhds
  refine hcont.congr' ?_
  have hcount : ∀ᶠ t : ℝ in 𝓝[<] a_ι, regularizingCount a ⊤ t = p₀ :=
    (tendsto_regularizingCount_top_nhdsLT_of_finite ha hfin)
      (isOpen_discrete {p₀} |>.mem_nhds rfl)
  rw [eventually_nhdsWithin_iff] at hcount
  rw [Filter.EventuallyEq, eventually_nhdsWithin_iff]
  filter_upwards [hcount] with t hm ht_lt
  have ht_dom : t ∈ regularizingDomain a ⊤ := (regularizingDomain_top_eq_Iio a ha).symm ▸ ht_lt
  rw [regularizingTrace_eq_count_mul_sub ht_dom, hm ht_lt]

end

end Papers.arxiv_2307_07902
