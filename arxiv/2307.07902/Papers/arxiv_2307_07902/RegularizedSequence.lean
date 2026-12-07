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

public import Papers.arxiv_2307_07902.RegularizingTrace
public import Papers.arxiv_2307_07902.ConvexMinorant
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Regularized Sequences, Trace Reconstruction, and Kernel Comparison

Formalization of Sections 5.5, 5.6, and 5.9 (together with trace stability from Section 5.8) of
Gerhard Schindl, *"On the regularization of sequences and associated weight functions"*
(`arXiv:2307.07902v3`) under standard Lean axioms, together with counterexamples and sharp repairs
for the Section 5.5 and Section 5.6 discrepancies (Errata 3 and 4).

## Main declarations

* **Trace reconstruction (Section 5.9, Theorem 5.2 / `\label{Regulariz3-equ1}`)**:
  `regularizedSeq_eq_ciSup_regularizingTrace`, special cases `(ii)`–`(iv)`, attainment
  characterizations `regularizedSeq_attained_of_isPrincipalIndex` and
  `regularizedSeq_attained_iff_of_floorPrincipalIndex_lt`, `regularizedSeq_zero`, and a
  counterexample showing the stripe guard `(p : ℝ≥0∞) ≤ φ t` cannot be dropped in `(iv)`.
* **Geometric line segments `𝓛`, properties `(α)`, `(β)`, `(γ)`, and trace stability**:
  `mem_regularizedLineSet_iff_of_natCast`,
  `regularizedLineSet_eq_supportingSegment_of_not_isDiscontinuityIndex`,
  `supportingSegment_lt_regularizedLineSet_of_isDiscontinuityIndex`, `principalSlope_mono`,
  `regularizedSeq_le` (`(α)`), `regularizedSeq_idem` (`(β)`),
  `regularizedSeq_eq_self_of_isPrincipalIndex` (`(γ)` forward),
  `eqOn_regularizingTrace_regularizedSeq`,
  `slopeLiminf_regularizedSeq_top`, and `regularizingDomain_regularizedSeq_eq`.
* **Section 5.5 and 5.6 errata counterexamples and sharp repairs**:
  * Erratum 3: `discontinuityEqualCounterexample` (`0, Real.log 2, 0, n^2 + 10`) with
    `φ(t) = ENNReal.ofReal (Real.exp t)` satisfies `¬ IsPrincipalIndex ... 1` yet `a^φ_1 = a_1`;
    repaired by `regularizedSeq_eq_self_iff_of_principalSlope_mem`,
    `regularizedSeq_eq_self_iff_of_not_isDiscontinuityIndex`,
    `regularizedSeq_eq_self_iff_top_of_infinite`, and `regularizedSeq_eq_self_iff_cases`.
  * Erratum 4: `IsRegularizingFun.regularizedSeq_antitone` and
    `regularizedSeq_top_eq_convexMinorant`; `sqSeq` (`p ↦ p^2`) with `isRegularizingFun_inv_sub 0`
    gives `a^φ_1 = 0 < 1 = a^c_1`; repaired by `IsRegularizingFun.convexMinorant_le_regularizedSeq`
    under `⊥ < slopeLiminf a` and `slopeLiminf a ≤ blowupPoint φ`.

## Source correspondence

* `arXiv:2307.07902v3`, Section 5.9 (`\label{regsequfromtracesect}`, L1104–1155): reconstruction
  of `a^φ` from `A^φ`.
* `arXiv:2307.07902v3`, Section 5.5 (`\label{defregsect}`,
  L912–973) and Section 5.8 (`\label{tracefctstable}`, L1098–1103): line set `𝓛`, `(α)`–`(γ)`,
  and trace stability.
* `arXiv:2307.07902v3`, Section 5.6 (`\label{comparisonregequ}`, L974–988): comparison between
  regularizing functions.

## Formalization Notes

* `arXiv:2307.07902v3`, Section 5.5, property `(γ)` (L944, L972): claims `a^φ_p = a_p` iff `p` is
  a principal index, which fails when an intermediate `S_p` lies on a limiting jump segment `L_i`
  above a discontinuity index; see `discontinuityEqualCounterexample_props`.
* `arXiv:2307.07902v3`, Section 5.6, Eq. `(5.7)` (`\label{comparisonregequ}`, L981–984): claims
  `a^c ≤ a^φ ≤ a` unconditionally, which fails when `blowupPoint φ < slopeLiminf a`; see
  `regularizedSeq_sqSeq_inv_sub_zero` and `IsRegularizingFun.convexMinorant_le_regularizedSeq`.
-/

namespace Papers.arxiv_2307_07902

open Filter Topology
open scoped ENNReal

public section

/-! ### Auxiliary principal-index and domain infrastructure -/

private lemma next_principalIndex_of_exists_gt {a : ℕ → ℝ} {φ : ℝ → ℝ≥0∞} {q : ℕ}
    (hq : IsPrincipalIndex a φ q) (hex : ∃ k > q, IsPrincipalIndex a φ k) :
    ∃ r > q, IsPrincipalIndex a φ r ∧ prevPrincipalIndex a φ r = q := by
  classical
  obtain ⟨k, hqk, hk⟩ := hex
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

private lemma bddAbove_slopeInterval_of_reg_or_top {a : ℕ → ℝ} {φ : ℝ → ℝ≥0∞}
    (hφ : IsRegularizingFun φ ∨ φ = ⊤) (hne : (regularizingDomain a φ).Nonempty) (q : ℕ) :
    BddAbove (slopeInterval a φ q) := by
  rcases hφ with hreg | rfl
  · exact hreg.bddAbove_slopeInterval a q
  · induction hlim : slopeLiminf a with
    | bot =>
      exfalso
      obtain ⟨t, ht⟩ := hne
      rw [regularizingDomain_top_eq_empty a hlim] at ht
      exact Set.notMem_empty t ht
    | coe a_ι => exact bddAbove_slopeInterval_top_of_slopeLiminf_eq_coe hlim q
    | top =>
      obtain ⟨r, hr, hqr⟩ :=
        Set.infinite_iff_exists_gt.mp (infinite_principalIndex_top_of_slopeLiminf_eq_top hlim) q
      exact bddAbove_slopeInterval_of_exists_gt monotone_const ⟨r, hqr, hr⟩

private lemma slopeInterval_nonempty_of_isPrincipalIndex {a : ℕ → ℝ} {φ : ℝ → ℝ≥0∞}
    (hφ : IsRegularizingFun φ ∨ φ = ⊤) (hne : (regularizingDomain a φ).Nonempty) {q : ℕ}
    (hq : IsPrincipalIndex a φ q) : (slopeInterval a φ q).Nonempty := by
  rcases Nat.eq_zero_or_pos q with rfl | hq1
  · exact slopeInterval_zero_nonempty
      (hφ.imp id fun h ↦ ⟨h, regularizingDomain_top_nonempty_iff.mp (h ▸ hne)⟩)
  · exact slopeInterval_nonempty_of_one_le hq1 hq

private lemma exists_Iio_of_not_exists_principal_gt {a : ℕ → ℝ} {φ : ℝ → ℝ≥0∞}
    (hφ : IsRegularizingFun φ ∨ φ = ⊤) (hne : (regularizingDomain a φ).Nonempty) {q : ℕ}
    (hq : IsPrincipalIndex a φ q) (hno : ¬ ∃ r > q, IsPrincipalIndex a φ r) :
    ∃ L : ℝ, regularizingDomain a φ = Set.Iio L ∧ principalSlope a φ q = L ∧
      (q = 0 → slopeInterval a φ 0 = Set.Iio L) ∧
      (1 ≤ q → slopeInterval a φ q = Set.Ico (sInf (slopeInterval a φ q)) L) ∧
      Tendsto φ (𝓝[<] L) (𝓝 ⊤) := by
  have hfin : {k : ℕ | IsPrincipalIndex a φ k}.Finite := (Set.finite_Iic q).subset fun k hk ↦ by
    change IsPrincipalIndex a φ k at hk; by_contra hgt; exact hno ⟨k, not_le.mp hgt, hk⟩
  have hsup : sSup {k : ℕ | IsPrincipalIndex a φ k} = q :=
    le_antisymm (csSup_le ⟨0, isPrincipalIndex_zero a φ⟩ fun k hk ↦
      by_contra fun hgt ↦ hno ⟨k, not_le.mp hgt, hk⟩) (le_csSup hfin.bddAbove hq)
  rcases hφ with hreg | rfl
  · rcases hreg.blowupPoint_cases with ⟨hT, -⟩ | ⟨T₀, hT, hlim⟩
    · exfalso
      obtain ⟨k, hk, hqk⟩ := Set.infinite_iff_exists_gt.mp (hreg.infinite_principalIndex hT a) q
      exact hno ⟨k, hqk, hk⟩
    · have hp := hreg.principalSlope_max_eq_of_finite hT hfin
      have hsi := hreg.slopeInterval_max_eq_of_finite hT hfin
      rw [hsup] at hp hsi
      exact ⟨T₀, hreg.regularizingDomain_eq_Iio hT a, hp, hsi.1, hsi.2, hlim⟩
  · induction hlim : slopeLiminf a with
    | bot =>
      exfalso; obtain ⟨t, ht⟩ := hne
      rw [regularizingDomain_top_eq_empty a hlim] at ht; exact Set.notMem_empty t ht
    | coe a_ι =>
      have hp := principalSlope_top_max_eq_of_finite hlim hfin
      have hsi := slopeInterval_top_max_eq_of_finite hlim hfin
      rw [hsup] at hp hsi
      exact ⟨a_ι, regularizingDomain_top_eq_Iio a hlim, hp, hsi.1, hsi.2, tendsto_const_nhds⟩
    | top =>
      exfalso
      obtain ⟨k, hk, hqk⟩ :=
        Set.infinite_iff_exists_gt.mp (infinite_principalIndex_top_of_slopeLiminf_eq_top hlim) q
      exact hno ⟨k, hqk, hk⟩

private lemma exists_mem_regularizingDomain_natCast_le_of_reg_or_top {a : ℕ → ℝ} {φ : ℝ → ℝ≥0∞}
    (hφ : IsRegularizingFun φ ∨ φ = ⊤) (hne : (regularizingDomain a φ).Nonempty) (p : ℕ) :
    ∃ t ∈ regularizingDomain a φ, (p : ℝ≥0∞) ≤ φ t := by
  rcases hφ with hreg | rfl
  · exact hreg.exists_mem_regularizingDomain_natCast_le a p
  · obtain ⟨t, ht⟩ := hne; exact ⟨t, ht, le_top⟩

private lemma mul_sub_regularizingTrace_le_of_le {a : ℕ → ℝ} {φ₁ φ₂ : ℝ → ℝ≥0∞}
    (hφ₁ : IsRegularizingFun φ₁ ∨ φ₁ = ⊤) (hne₁ : (regularizingDomain a φ₁).Nonempty)
    (hle : φ₁ ≤ φ₂) {p : ℕ} {t : ℝ} (ht₁ : t ∈ regularizingDomain a φ₁)
    (ht₂ : t ∈ regularizingDomain a φ₂) (hp₂ : (p : ℝ≥0∞) ≤ φ₂ t) :
    (p : ℝ) * t - regularizingTrace a φ₂ t ≤ regularizedSeq a φ₁ p ∧
      (floorPrincipalIndex a φ₁ p < p → t ≠ principalSlope a φ₁ (floorPrincipalIndex a φ₁ p) →
        (p : ℝ) * t - regularizingTrace a φ₂ t < regularizedSeq a φ₁ p) := by
  set q := floorPrincipalIndex a φ₁ p
  set τ := principalSlope a φ₁ q
  have hq_le : q ≤ p := floorPrincipalIndex_le a φ₁ p
  have hq_prin : IsPrincipalIndex a φ₁ q := isPrincipalIndex_floorPrincipalIndex a φ₁ p
  rw [regularizedSeq_apply]
  change _ ≤ τ * ((p : ℝ) - (q : ℝ)) + a q ∧
    (q < p → t ≠ τ → _ < τ * ((p : ℝ) - (q : ℝ)) + a q)
  rcases le_or_gt t τ with htτ | hτt
  · have hq₂ : (q : ℝ≥0∞) ≤ φ₂ t := le_trans (Nat.cast_le.mpr hq_le) hp₂
    have htr := mul_sub_le_regularizingTrace ht₂ hq₂
    have hdiff_nonneg : (0 : ℝ) ≤ (p : ℝ) - (q : ℝ) :=
      sub_nonneg.mpr (Nat.cast_le.mpr hq_le)
    have hmul : t * ((p : ℝ) - (q : ℝ)) ≤ τ * ((p : ℝ) - (q : ℝ)) :=
      mul_le_mul_of_nonneg_right htτ hdiff_nonneg
    refine ⟨by linarith, fun hqp hne_t ↦ ?_⟩
    have hlt_tτ : t < τ := lt_of_le_of_ne htτ hne_t
    have hdiff_pos : (0 : ℝ) < (p : ℝ) - (q : ℝ) := sub_pos.mpr (Nat.cast_lt.mpr hqp)
    have hmul_lt : t * ((p : ℝ) - (q : ℝ)) < τ * ((p : ℝ) - (q : ℝ)) :=
      mul_lt_mul_of_pos_right hlt_tτ hdiff_pos
    linarith
  · have hex_gt : ∃ k > q, IsPrincipalIndex a φ₁ k := by
      by_contra hno
      obtain ⟨L, hdom, hτL, -, -, -⟩ :=
        exists_Iio_of_not_exists_principal_gt hφ₁ hne₁ hq_prin hno
      have htL : t < L := by rwa [hdom] at ht₁
      linarith
    obtain ⟨r, hqr, hr_prin, hprev⟩ := next_principalIndex_of_exists_gt hq_prin hex_gt
    have hpr : p < r := by
      by_contra hrp
      have := le_floorPrincipalIndex (not_lt.mp hrp) hr_prin
      omega
    have hτ_eq : τ = sInf (slopeInterval a φ₁ r) := by
      dsimp only [τ]; rw [← hprev, principalSlope_prevPrincipalIndex_eq_sInf hφ₁ (by omega) hr_prin]
    have hτ_mem : τ ∈ slopeInterval a φ₁ r := hτ_eq ▸ sInf_mem_slopeInterval hφ₁ (by omega) hr_prin
    have hτ_dom : τ ∈ regularizingDomain a φ₁ := (mem_slopeInterval_iff.mp hτ_mem).1
    have hτ_seg := point_mem_supportingSegment_iff.mp (mem_slopeInterval_iff.mp hτ_mem).2
    have hr_τ : (r : ℝ≥0∞) ≤ φ₁ τ := hτ_seg.1
    have hr₂ : (r : ℝ≥0∞) ≤ φ₂ t :=
      le_trans hr_τ (le_trans (monotone_of_reg_or_top hφ₁ hτt.le) (hle t))
    have htr := mul_sub_le_regularizingTrace ht₂ hr₂
    have hq_τ : (q : ℝ≥0∞) ≤ φ₁ τ := le_trans (Nat.cast_le.mpr hqr.le) hr_τ
    have hint_le : a r - (r : ℝ) * τ ≤ a q - (q : ℝ) * τ := by
      rw [hτ_seg.2]; exact supportingIntercept_le hτ_dom hq_τ
    have hdiff_pos : (0 : ℝ) < (r : ℝ) - (p : ℝ) := sub_pos.mpr (Nat.cast_lt.mpr hpr)
    have hmul_lt : ((r : ℝ) - (p : ℝ)) * τ < ((r : ℝ) - (p : ℝ)) * t :=
      mul_lt_mul_of_pos_left hτt hdiff_pos
    have hstrict : (p : ℝ) * t - regularizingTrace a φ₂ t < τ * ((p : ℝ) - (q : ℝ)) + a q := by
      linarith
    exact ⟨hstrict.le, fun _ _ ↦ hstrict⟩

/-! ### Section 5.9: Theorem 5.2 (`Regulariz3`) -/

/-- Upper bound in trace reconstruction: for every `t ∈ regularizingDomain a φ` with
`(p : ℝ≥0∞) ≤ φ t`, `(p : ℝ) * t - A^φ(t) ≤ a^φ_p`. -/
theorem mul_sub_regularizingTrace_le_regularizedSeq {a : ℕ → ℝ} {φ : ℝ → ℝ≥0∞}
    (hφ : IsRegularizingFun φ ∨ φ = ⊤) {t : ℝ} (ht : t ∈ regularizingDomain a φ) {p : ℕ}
    (hp : (p : ℝ≥0∞) ≤ φ t) :
    (p : ℝ) * t - regularizingTrace a φ t ≤ regularizedSeq a φ p :=
  (mul_sub_regularizingTrace_le_of_le hφ ⟨t, ht⟩ le_rfl ht ht hp).1

/-- Strict inequality off `principalSlope a φ (floorPrincipalIndex a φ p)` whenever `p` is not a
principal index. -/
theorem mul_sub_regularizingTrace_lt_of_ne_principalSlope {a : ℕ → ℝ} {φ : ℝ → ℝ≥0∞}
    (hφ : IsRegularizingFun φ ∨ φ = ⊤) {t : ℝ} (ht : t ∈ regularizingDomain a φ) {p : ℕ}
    (hp : (p : ℝ≥0∞) ≤ φ t) (hlt : floorPrincipalIndex a φ p < p)
    (hne : t ≠ principalSlope a φ (floorPrincipalIndex a φ p)) :
    (p : ℝ) * t - regularizingTrace a φ t < regularizedSeq a φ p :=
  (mul_sub_regularizingTrace_le_of_le hφ ⟨t, ht⟩ le_rfl ht ht hp).2 hlt hne

/-- Attainment at every `t ∈ slopeInterval a φ p`: `a^φ_p = p * t - A^φ(t)`. -/
theorem regularizedSeq_eq_mul_sub_trace_of_mem_slopeInterval {a : ℕ → ℝ} {φ : ℝ → ℝ≥0∞}
    {p : ℕ} {t : ℝ} (ht : t ∈ slopeInterval a φ p) :
    (p : ℝ≥0∞) ≤ φ t ∧ regularizedSeq a φ p = (p : ℝ) * t - regularizingTrace a φ t := by
  have hp_prin : IsPrincipalIndex a φ p := isPrincipalIndex_of_mem_slopeInterval ht
  have hseg := point_mem_supportingSegment_iff.mp (mem_slopeInterval_iff.mp ht).2
  refine ⟨hseg.1, ?_⟩
  rw [regularizedSeq_apply, floorPrincipalIndex_eq_self hp_prin, sub_self, mul_zero, zero_add,
    regularizingTrace_apply, ← hseg.2]
  ring

/-- For `q = floorPrincipalIndex a φ p` with immediate principal successor `r > q` that is not an
index of discontinuity, the reconstruction supremum is attained at
`τ = principalSlope a φ q = sInf (slopeInterval a φ r)`. -/
theorem regularizedSeq_eq_mul_sub_trace_at_principalSlope_of_not_isDiscontinuityIndex
    {a : ℕ → ℝ} {φ : ℝ → ℝ≥0∞} (hφ : IsRegularizingFun φ ∨ φ = ⊤) {p r : ℕ}
    (hr : IsPrincipalIndex a φ r) (hqr : floorPrincipalIndex a φ p < r)
    (hprev : prevPrincipalIndex a φ r = floorPrincipalIndex a φ p)
    (hnd : ¬ IsDiscontinuityIndex a φ r) :
    let τ := principalSlope a φ (floorPrincipalIndex a φ p)
    τ ∈ regularizingDomain a φ ∧ (p : ℝ≥0∞) ≤ φ τ ∧
      regularizedSeq a φ p = (p : ℝ) * τ - regularizingTrace a φ τ := by
  intro τ
  set q := floorPrincipalIndex a φ p
  have hpr : p < r := by
    by_contra hrp
    have := le_floorPrincipalIndex (not_lt.mp hrp) hr
    omega
  have hr0 : 0 < r := by omega
  have hτ_eq : τ = sInf (slopeInterval a φ r) := by
    change principalSlope a φ q = sInf (slopeInterval a φ r)
    rw [← hprev, principalSlope_prevPrincipalIndex_eq_sInf hφ hr0 hr]
  have hτ_q : τ ∈ slopeInterval a φ q := by
    by_contra hnot
    exact hnd (isDiscontinuityIndex_iff.mpr ⟨hr, hr0, by rwa [hprev, ← hτ_eq]⟩)
  have hτ_r : τ ∈ slopeInterval a φ r := hτ_eq ▸ sInf_mem_slopeInterval hφ hr0 hr
  have hτ_dom : τ ∈ regularizingDomain a φ := (mem_slopeInterval_iff.mp hτ_r).1
  have hp_τ : (p : ℝ≥0∞) ≤ φ τ := le_trans (Nat.cast_le.mpr hpr.le)
    (point_mem_supportingSegment_iff.mp (mem_slopeInterval_iff.mp hτ_r).2).1
  have hq_seg := (point_mem_supportingSegment_iff.mp (mem_slopeInterval_iff.mp hτ_q).2).2
  refine ⟨hτ_dom, hp_τ, ?_⟩
  rw [regularizedSeq_apply, regularizingTrace_apply, ← hq_seg]
  change τ * ((p : ℝ) - (q : ℝ)) + a q = (p : ℝ) * τ - -(a q - (q : ℝ) * τ)
  ring

private lemma eventually_mem_slopeInterval_and_le_nhdsLT_of_discontinuity {a : ℕ → ℝ}
    {φ : ℝ → ℝ≥0∞} (hφ : IsRegularizingFun φ ∨ φ = ⊤) (hne : (regularizingDomain a φ).Nonempty)
    {p : ℕ} (hq_lt : floorPrincipalIndex a φ p < p)
    (hcase : (∃ r > floorPrincipalIndex a φ p,
        IsPrincipalIndex a φ r ∧ prevPrincipalIndex a φ r = floorPrincipalIndex a φ p ∧
          IsDiscontinuityIndex a φ r) ∨
      ¬ ∃ r > floorPrincipalIndex a φ p, IsPrincipalIndex a φ r) :
    let q := floorPrincipalIndex a φ p
    let τ := principalSlope a φ q
    (∀ᶠ t : ℝ in 𝓝[<] τ, t ∈ slopeInterval a φ q ∧ (p : ℝ≥0∞) ≤ φ t) ∧
      Tendsto (fun t : ℝ ↦ (p : ℝ) * t - regularizingTrace a φ t) (𝓝[<] τ)
        (𝓝 (regularizedSeq a φ p)) := by
  intro q τ
  have hq_prin : IsPrincipalIndex a φ q := isPrincipalIndex_floorPrincipalIndex a φ p
  have hev_mem : ∀ᶠ t : ℝ in 𝓝[<] τ, t ∈ slopeInterval a φ q := by
    rcases hcase with ⟨r, hqr, hr_prin, hprev, hd⟩ | hno
    · have hτ_eq : τ = sInf (slopeInterval a φ r) := by
        dsimp only [τ, q]
        rw [← hprev, principalSlope_prevPrincipalIndex_eq_sInf hφ (by omega) hr_prin]
      rcases Nat.eq_zero_or_pos q with hq0 | hq1
      · have hsub : Set.Iio τ ⊆ slopeInterval a φ q := by
          rw [hq0, hτ_eq]
          exact Iio_subset_slopeInterval_zero_of_prevPrincipalIndex hφ (by omega) hr_prin
            (hprev.trans hq0)
        exact eventually_nhdsWithin_of_forall fun _ ht ↦ hsub ht
      · have hsInf_lt : sInf (slopeInterval a φ q) < τ := by
          have hle : sInf (slopeInterval a φ q) ≤ τ :=
            le_of_mem_slopeInterval_of_lt (monotone_of_reg_or_top hφ) hqr
              (sInf_mem_slopeInterval hφ hq1 hq_prin)
              (hτ_eq ▸ sInf_mem_slopeInterval hφ (by omega) hr_prin)
          refine lt_of_le_of_ne hle fun heq ↦ ?_
          exact not_isDiscontinuityIndex_of_sInf_prev_eq hφ (by omega) (hprev ▸ hq1)
            (by rw [hprev, heq, hτ_eq]) hd
        have hsub : Set.Ico (sInf (slopeInterval a φ q)) τ ⊆ slopeInterval a φ q := by
          dsimp only [q]
          rw [hτ_eq, ← hprev]
          exact Ico_subset_slopeInterval_of_prevPrincipalIndex hφ (by omega) hr_prin
            (hprev ▸ hq1)
        exact (eventually_nhdsWithin_iff.mpr
          ((eventually_ge_nhds hsInf_lt).mono fun _ hge hlt ↦ hsub ⟨hge, hlt⟩))
    · obtain ⟨L, hdom, hτL, h0, h1, _⟩ :=
        exists_Iio_of_not_exists_principal_gt hφ hne hq_prin hno
      have hτ_eq : τ = L := hτL
      rw [hτ_eq]
      rcases Nat.eq_zero_or_pos q with hq0 | hq1
      · exact eventually_nhdsWithin_of_forall fun _ ht ↦ by rw [hq0, h0 hq0]; exact ht
      · have hsInf_lt : sInf (slopeInterval a φ q) < L := by
          have hsInf_mem : sInf (slopeInterval a φ q) ∈ slopeInterval a φ q :=
            sInf_mem_slopeInterval hφ hq1 hq_prin
          have hlt_not : ¬ L ≤ sInf (slopeInterval a φ q) := by
            intro hle
            have hdom_mem := (mem_slopeInterval_iff.mp hsInf_mem).1
            rw [hdom] at hdom_mem
            exact absurd hdom_mem (not_lt_of_ge hle)
          exact not_le.mp hlt_not
        exact eventually_nhdsWithin_iff.mpr
          ((eventually_ge_nhds hsInf_lt).mono fun _ hge hlt ↦ by rw [h1 hq1]; exact ⟨hge, hlt⟩)
  have hev_φ : ∀ᶠ t : ℝ in 𝓝[<] τ, (p : ℝ≥0∞) ≤ φ t := by
    rcases hcase with ⟨r, hqr, hr_prin, hprev, -⟩ | hno
    · have hpr : p < r := by
        by_contra hrp
        have := le_floorPrincipalIndex (not_lt.mp hrp) hr_prin
        omega
      have hτ_eq : τ = sInf (slopeInterval a φ r) := by
        dsimp only [τ, q]
        rw [← hprev, principalSlope_prevPrincipalIndex_eq_sInf hφ (by omega) hr_prin]
      have hτ_mem : τ ∈ slopeInterval a φ r := hτ_eq ▸ sInf_mem_slopeInterval hφ (by omega) hr_prin
      have hlt_φ : (p : ℝ≥0∞) < φ τ := lt_of_lt_of_le (Nat.cast_lt.mpr hpr)
        (point_mem_supportingSegment_iff.mp (mem_slopeInterval_iff.mp hτ_mem).2).1
      rcases hφ with hreg | rfl
      · have hτ_dom : τ ∈ {t : ℝ | (t : EReal) < blowupPoint φ} :=
          (hreg.regularizingDomain_eq a).symm ▸ (mem_slopeInterval_iff.mp hτ_mem).1
        have hcont : ContinuousAt φ τ :=
          hreg.continuousOn.continuousAt ((isOpen_lt_ereal _).mem_nhds hτ_dom)
        exact (hcont.eventually (Ioi_mem_nhds hlt_φ)).filter_mono nhdsWithin_le_nhds |>.mono
          fun _ h ↦ h.le
      · exact Filter.Eventually.of_forall fun _ ↦ le_top
    · obtain ⟨L, _, hτL, -, -, hlim⟩ :=
        exists_Iio_of_not_exists_principal_gt hφ hne hq_prin hno
      have hτ_eq : τ = L := hτL
      rw [hτ_eq]
      exact (hlim.eventually (Ioi_mem_nhds (ENNReal.natCast_lt_top p))).mono fun _ h ↦ h.le
  have hev_both := hev_mem.and hev_φ
  refine ⟨hev_both, ?_⟩
  have hcont : Tendsto (fun t : ℝ ↦ t * ((p : ℝ) - (q : ℝ)) + a q) (𝓝[<] τ)
      (𝓝 (τ * ((p : ℝ) - (q : ℝ)) + a q)) :=
    ((continuous_id.mul continuous_const).add continuous_const).continuousAt.mono_left
      nhdsWithin_le_nhds
  rw [regularizedSeq_apply]
  change Tendsto (fun t : ℝ ↦ (p : ℝ) * t - regularizingTrace a φ t) (𝓝[<] τ)
    (𝓝 (τ * ((p : ℝ) - (q : ℝ)) + a q))
  refine hcont.congr' ?_
  filter_upwards [hev_mem] with t ht_q
  have hq_seg := (point_mem_supportingSegment_iff.mp (mem_slopeInterval_iff.mp ht_q).2).2
  rw [regularizingTrace_apply, ← hq_seg]
  ring

/-- Trace reconstruction: whenever `IsRegularizingFun φ ∨ φ = ⊤` and
`(regularizingDomain a φ).Nonempty`, `a^φ_p` is reconstructed from the trace function `A^φ` as
`sup_{t ∈ J^φ, p ≤ φ(t)} (p * t - A^φ(t))`. -/
theorem regularizedSeq_eq_ciSup_regularizingTrace {a : ℕ → ℝ} {φ : ℝ → ℝ≥0∞}
    (hφ : IsRegularizingFun φ ∨ φ = ⊤) (hne : (regularizingDomain a φ).Nonempty) (p : ℕ) :
    regularizedSeq a φ p =
      ⨆ t : {t : ℝ // t ∈ regularizingDomain a φ ∧ (p : ℝ≥0∞) ≤ φ t},
        (p : ℝ) * (t : ℝ) - regularizingTrace a φ (t : ℝ) := by
  obtain ⟨t₀, ht₀_dom, ht₀_p⟩ := exists_mem_regularizingDomain_natCast_le_of_reg_or_top hφ hne p
  let ι := {t : ℝ // t ∈ regularizingDomain a φ ∧ (p : ℝ≥0∞) ≤ φ t}
  have hι : Nonempty ι := ⟨⟨t₀, ht₀_dom, ht₀_p⟩⟩
  let f : ι → ℝ := fun t ↦ (p : ℝ) * (t : ℝ) - regularizingTrace a φ (t : ℝ)
  have hle : ∀ t : ι, f t ≤ regularizedSeq a φ p :=
    fun t ↦ mul_sub_regularizingTrace_le_regularizedSeq hφ t.2.1 t.2.2
  have hbdd : BddAbove (Set.range f) := ⟨regularizedSeq a φ p, by rintro _ ⟨t, rfl⟩; exact hle t⟩
  refine le_antisymm ?_ (ciSup_le hle)
  set q := floorPrincipalIndex a φ p
  have hq_prin : IsPrincipalIndex a φ q := isPrincipalIndex_floorPrincipalIndex a φ p
  rcases eq_or_lt_of_le (floorPrincipalIndex_le a φ p) with hqp | hqp
  · have hp_prin : IsPrincipalIndex a φ p := hqp ▸ hq_prin
    obtain ⟨t₁, ht₁⟩ := slopeInterval_nonempty_of_isPrincipalIndex hφ hne hp_prin
    obtain ⟨hp_t₁, heq₁⟩ := regularizedSeq_eq_mul_sub_trace_of_mem_slopeInterval ht₁
    rw [heq₁]
    exact le_ciSup hbdd ⟨t₁, (mem_slopeInterval_iff.mp ht₁).1, hp_t₁⟩
  · by_cases hex : ∃ r > q, IsPrincipalIndex a φ r
    · obtain ⟨r, hqr, hr_prin, hprev⟩ := next_principalIndex_of_exists_gt hq_prin hex
      by_cases hd : IsDiscontinuityIndex a φ r
      · obtain ⟨hev, hlim⟩ :=
          eventually_mem_slopeInterval_and_le_nhdsLT_of_discontinuity hφ hne hqp
            (Or.inl ⟨r, hqr, hr_prin, hprev, hd⟩)
        refine le_of_forall_lt_imp_le_of_dense fun y hy ↦ ?_
        obtain ⟨t, ⟨ht_q, hp_t⟩, hyt⟩ :=
          (hev.and (hlim.eventually (Ioi_mem_nhds hy))).exists
        exact le_trans hyt.le
          (le_ciSup hbdd ⟨t, (mem_slopeInterval_iff.mp ht_q).1, hp_t⟩)
      · obtain ⟨hτ_dom, hp_τ, heq⟩ :=
          regularizedSeq_eq_mul_sub_trace_at_principalSlope_of_not_isDiscontinuityIndex hφ hr_prin
            hqr hprev hd
        rw [heq]
        exact le_ciSup hbdd ⟨principalSlope a φ q, hτ_dom, hp_τ⟩
    · obtain ⟨hev, hlim⟩ :=
        eventually_mem_slopeInterval_and_le_nhdsLT_of_discontinuity hφ hne hqp (Or.inr hex)
      refine le_of_forall_lt_imp_le_of_dense fun y hy ↦ ?_
      obtain ⟨t, ⟨ht_q, hp_t⟩, hyt⟩ := (hev.and (hlim.eventually (Ioi_mem_nhds hy))).exists
      exact le_trans hyt.le (le_ciSup hbdd ⟨t, (mem_slopeInterval_iff.mp ht_q).1, hp_t⟩)

/-- Trace reconstruction for `φ = ⊤` with `slopeLiminf a = ⊤`:
`a^⊤_p = sup_{t ∈ ℝ} (p * t - A^⊤(t))`. -/
theorem regularizedSeq_top_eq_ciSup_of_slopeLiminf_eq_top {a : ℕ → ℝ} (ha : slopeLiminf a = ⊤)
    (p : ℕ) :
    regularizedSeq a ⊤ p = ⨆ t : ℝ, (p : ℝ) * t - regularizingTrace a ⊤ t := by
  have hne : (regularizingDomain a ⊤).Nonempty :=
    regularizingDomain_top_nonempty_iff.mpr (by rw [ha]; simp)
  rw [regularizedSeq_eq_ciSup_regularizingTrace (Or.inr rfl) hne p, iSup, iSup]
  congr 1; ext y
  refine ⟨fun ⟨⟨t, _⟩, ht⟩ ↦ ⟨t, ht⟩, fun ⟨t, ht⟩ ↦ ⟨⟨t, ?_, le_top⟩, ht⟩⟩
  rw [regularizingDomain_top_eq_univ a ha]; trivial

/-- Trace reconstruction for `φ = ⊤` with finite `slopeLiminf a = a_ι`:
`a^⊤_p = sup_{t < a_ι} (p * t - A^⊤(t))`. -/
theorem regularizedSeq_top_eq_ciSup_of_slopeLiminf_eq_coe {a : ℕ → ℝ} {a_ι : ℝ}
    (ha : slopeLiminf a = (a_ι : EReal)) (p : ℕ) :
    regularizedSeq a ⊤ p =
      ⨆ t : Set.Iio a_ι, (p : ℝ) * (t : ℝ) - regularizingTrace a ⊤ (t : ℝ) := by
  have hne : (regularizingDomain a ⊤).Nonempty :=
    regularizingDomain_top_nonempty_iff.mpr (by rw [ha]; exact EReal.coe_ne_bot a_ι)
  rw [regularizedSeq_eq_ciSup_regularizingTrace (Or.inr rfl) hne p, iSup, iSup]
  congr 1; ext y
  have hdom := regularizingDomain_top_eq_Iio a ha
  exact ⟨fun ⟨⟨t, ht, _⟩, hy⟩ ↦ ⟨⟨t, hdom ▸ ht⟩, hy⟩,
    fun ⟨⟨t, ht⟩, hy⟩ ↦ ⟨⟨t, hdom.symm ▸ ht, le_top⟩, hy⟩⟩

/-- Trace reconstruction for `IsRegularizingFun φ` with `blowupPoint φ = ⊤`:
`a^φ_p = sup_{t ∈ ℝ, p ≤ φ(t)} (p * t - A^φ(t))`. -/
theorem IsRegularizingFun.regularizedSeq_eq_ciSup_of_blowupPoint_eq_top {φ : ℝ → ℝ≥0∞}
    (hφ : IsRegularizingFun φ) (hT : blowupPoint φ = ⊤) (a : ℕ → ℝ) (p : ℕ) :
    regularizedSeq a φ p =
      ⨆ t : {t : ℝ // (p : ℝ≥0∞) ≤ φ t}, (p : ℝ) * (t : ℝ) - regularizingTrace a φ (t : ℝ) := by
  rw [regularizedSeq_eq_ciSup_regularizingTrace (Or.inl hφ) (hφ.regularizingDomain_nonempty a) p,
    iSup, iSup]
  congr 1; ext y
  have hdom := hφ.regularizingDomain_eq_univ hT a
  exact ⟨fun ⟨⟨t, _, hp⟩, hy⟩ ↦ ⟨⟨t, hp⟩, hy⟩,
    fun ⟨⟨t, hp⟩, hy⟩ ↦ ⟨⟨t, hdom.symm ▸ Set.mem_univ t, hp⟩, hy⟩⟩

/-- Trace reconstruction for `IsRegularizingFun φ` with finite `blowupPoint φ = T₀`:
`a^φ_p = sup_{t < T₀, p ≤ φ(t)} (p * t - A^φ(t))`. -/
theorem IsRegularizingFun.regularizedSeq_eq_ciSup_of_blowupPoint_eq_coe {φ : ℝ → ℝ≥0∞}
    (hφ : IsRegularizingFun φ) {T₀ : ℝ} (hT : blowupPoint φ = (T₀ : EReal)) (a : ℕ → ℝ)
    (p : ℕ) :
    regularizedSeq a φ p =
      ⨆ t : {t : ℝ // t < T₀ ∧ (p : ℝ≥0∞) ≤ φ t},
        (p : ℝ) * (t : ℝ) - regularizingTrace a φ (t : ℝ) := by
  rw [regularizedSeq_eq_ciSup_regularizingTrace (Or.inl hφ) (hφ.regularizingDomain_nonempty a) p,
    iSup, iSup]
  congr 1; ext y
  have hdom := hφ.regularizingDomain_eq_Iio hT a
  exact ⟨fun ⟨⟨t, ht, hp⟩, hy⟩ ↦ ⟨⟨t, by rwa [hdom] at ht, hp⟩, hy⟩,
    fun ⟨⟨t, ht, hp⟩, hy⟩ ↦ ⟨⟨t, by rw [hdom]; exact ht, hp⟩, hy⟩⟩

/-- Attainment at every principal index: there exists `t ∈ J^φ` with `(p : ℝ≥0∞) ≤ φ t` and
`p * t - A^φ(t) = a^φ_p`. -/
theorem regularizedSeq_attained_of_isPrincipalIndex {a : ℕ → ℝ} {φ : ℝ → ℝ≥0∞}
    (hφ : IsRegularizingFun φ ∨ φ = ⊤) (hne : (regularizingDomain a φ).Nonempty) {p : ℕ}
    (hp : IsPrincipalIndex a φ p) :
    ∃ t ∈ regularizingDomain a φ, (p : ℝ≥0∞) ≤ φ t ∧
      (p : ℝ) * t - regularizingTrace a φ t = regularizedSeq a φ p := by
  obtain ⟨t, ht⟩ := slopeInterval_nonempty_of_isPrincipalIndex hφ hne hp
  obtain ⟨hp_t, heq⟩ := regularizedSeq_eq_mul_sub_trace_of_mem_slopeInterval ht
  exact ⟨t, (mem_slopeInterval_iff.mp ht).1, hp_t, heq.symm⟩

/-- Non-attainment when `q = floorPrincipalIndex a φ p < p` and the immediate successor principal
index `r > q` is an index of discontinuity. -/
theorem mul_sub_regularizingTrace_lt_regularizedSeq_of_isDiscontinuityIndex {a : ℕ → ℝ}
    {φ : ℝ → ℝ≥0∞} (hφ : IsRegularizingFun φ ∨ φ = ⊤) {p r : ℕ}
    (hlt : floorPrincipalIndex a φ p < p)
    (hprev : prevPrincipalIndex a φ r = floorPrincipalIndex a φ p)
    (hd : IsDiscontinuityIndex a φ r) {t : ℝ} (ht : t ∈ regularizingDomain a φ)
    (hp : (p : ℝ≥0∞) ≤ φ t) :
    (p : ℝ) * t - regularizingTrace a φ t < regularizedSeq a φ p := by
  by_cases hne : t = principalSlope a φ (floorPrincipalIndex a φ p)
  · obtain ⟨hr_prin, hr0, hnot_q⟩ := isDiscontinuityIndex_iff.mp hd
    set q := floorPrincipalIndex a φ p
    set τ := principalSlope a φ q
    have hqr : q < r := hprev ▸ prevPrincipalIndex_lt a φ hr0
    have hpr : p < r := by
      by_contra hrp
      have := le_floorPrincipalIndex (not_lt.mp hrp) hr_prin
      omega
    have hτ_eq : τ = sInf (slopeInterval a φ r) := by
      dsimp only [τ]
      rw [← hprev, principalSlope_prevPrincipalIndex_eq_sInf hφ hr0 hr_prin]
    have hτ_mem : τ ∈ slopeInterval a φ r := hτ_eq ▸ sInf_mem_slopeInterval hφ hr0 hr_prin
    have hτ_dom : τ ∈ regularizingDomain a φ := (mem_slopeInterval_iff.mp hτ_mem).1
    have hq_τ : (q : ℝ≥0∞) ≤ φ τ := le_trans
      (Nat.cast_le.mpr (le_trans (floorPrincipalIndex_le a φ p) hpr.le))
      (point_mem_supportingSegment_iff.mp (mem_slopeInterval_iff.mp hτ_mem).2).1
    have hnot_mem : τ ∉ slopeInterval a φ q := by rwa [← hprev, hτ_eq]
    have hstrict : supportingIntercept a φ τ < a q - (q : ℝ) * τ := by
      refine lt_of_le_of_ne (supportingIntercept_le hτ_dom hq_τ) fun heq ↦ hnot_mem ?_
      exact mem_slopeInterval_iff.mpr
        ⟨hτ_dom, point_mem_supportingSegment_iff.mpr ⟨hq_τ, heq.symm⟩⟩
    rw [hne, regularizedSeq_apply, regularizingTrace_apply]
    change (p : ℝ) * τ - -supportingIntercept a φ τ < τ * ((p : ℝ) - (q : ℝ)) + a q
    linarith
  · exact mul_sub_regularizingTrace_lt_of_ne_principalSlope hφ ht hp hlt hne

/-- Non-attainment when `q = floorPrincipalIndex a φ p < p` and `q` is the largest principal index.
-/
theorem mul_sub_regularizingTrace_lt_regularizedSeq_of_not_exists_gt {a : ℕ → ℝ} {φ : ℝ → ℝ≥0∞}
    (hφ : IsRegularizingFun φ ∨ φ = ⊤) {p : ℕ} (hlt : floorPrincipalIndex a φ p < p)
    (hno : ¬ ∃ r > floorPrincipalIndex a φ p, IsPrincipalIndex a φ r) {t : ℝ}
    (ht : t ∈ regularizingDomain a φ) (hp : (p : ℝ≥0∞) ≤ φ t) :
    (p : ℝ) * t - regularizingTrace a φ t < regularizedSeq a φ p := by
  set q := floorPrincipalIndex a φ p
  obtain ⟨L, hdom, hqL, -, -, -⟩ :=
    exists_Iio_of_not_exists_principal_gt hφ ⟨t, ht⟩ (isPrincipalIndex_floorPrincipalIndex a φ p)
      hno
  have ht_lt : t < L := by rwa [hdom] at ht
  exact mul_sub_regularizingTrace_lt_of_ne_principalSlope hφ ht hp hlt (by rw [hqL]; exact ht_lt.ne)

/-- Exact attainment characterization in trace reconstruction for non-principal `p` (`q < p`): the
supremum over `{t ∈ J^φ | p ≤ φ(t)}` is attained iff `q` has an immediate successor principal index
`r > q` which is not an index of discontinuity. -/
theorem regularizedSeq_attained_iff_of_floorPrincipalIndex_lt {a : ℕ → ℝ} {φ : ℝ → ℝ≥0∞}
    (hφ : IsRegularizingFun φ ∨ φ = ⊤) {p : ℕ} (hlt : floorPrincipalIndex a φ p < p) :
    (∃ t ∈ regularizingDomain a φ, (p : ℝ≥0∞) ≤ φ t ∧
        (p : ℝ) * t - regularizingTrace a φ t = regularizedSeq a φ p) ↔
      ∃ r > floorPrincipalIndex a φ p, IsPrincipalIndex a φ r ∧
        prevPrincipalIndex a φ r = floorPrincipalIndex a φ p ∧ ¬ IsDiscontinuityIndex a φ r := by
  set q := floorPrincipalIndex a φ p
  have hq_prin : IsPrincipalIndex a φ q := isPrincipalIndex_floorPrincipalIndex a φ p
  constructor
  · rintro ⟨t, ht_dom, hp_t, heq⟩
    by_cases hex : ∃ r > q, IsPrincipalIndex a φ r
    · obtain ⟨r, hqr, hr_prin, hprev⟩ := next_principalIndex_of_exists_gt hq_prin hex
      refine ⟨r, hqr, hr_prin, hprev, fun hd ↦ ?_⟩
      exact absurd heq
        (mul_sub_regularizingTrace_lt_regularizedSeq_of_isDiscontinuityIndex hφ hlt hprev hd
          ht_dom hp_t).ne
    · exact absurd heq
        (mul_sub_regularizingTrace_lt_regularizedSeq_of_not_exists_gt hφ hlt hex ht_dom hp_t).ne
  · rintro ⟨r, hqr, hr_prin, hprev, hnd⟩
    obtain ⟨hτ_dom, hp_τ, heq⟩ :=
      regularizedSeq_eq_mul_sub_trace_at_principalSlope_of_not_isDiscontinuityIndex hφ hr_prin hqr
        hprev hnd
    exact ⟨principalSlope a φ q, hτ_dom, hp_τ, heq.symm⟩

/-- At `p = 0`, `regularizedSeq a φ 0 = a 0`. -/
theorem regularizedSeq_zero (a : ℕ → ℝ) (φ : ℝ → ℝ≥0∞) : regularizedSeq a φ 0 = a 0 := by
  simp [regularizedSeq_apply]

/-- For `p = 0`, `-A^φ(t) ≤ a^φ_0 = a 0` on `regularizingDomain a φ`. -/
theorem neg_regularizingTrace_le_regularizedSeq_zero {a : ℕ → ℝ} {φ : ℝ → ℝ≥0∞} {t : ℝ}
    (ht : t ∈ regularizingDomain a φ) : -regularizingTrace a φ t ≤ regularizedSeq a φ 0 := by
  rw [regularizedSeq_zero, regularizingTrace_apply, neg_neg]
  simpa using supportingIntercept_le ht (p := 0) (by simp)

/-- For `p = 0`, `(0 : ℝ) * t - A^φ(t) → a^φ_0` as `t → -∞`. -/
theorem tendsto_zero_mul_sub_regularizingTrace_atBot {a : ℕ → ℝ} {φ : ℝ → ℝ≥0∞}
    (hφ : IsRegularizingFun φ ∨ φ = ⊤) (hne : (regularizingDomain a φ).Nonempty) :
    Tendsto (fun t : ℝ ↦ ((0 : ℕ) : ℝ) * t - regularizingTrace a φ t) atBot
      (𝓝 (regularizedSeq a φ 0)) := by
  rw [regularizedSeq_zero]
  simpa using (tendsto_regularizingTrace_atBot hφ hne).neg

/-! ### Section 5.5 and Section 5.8 (`tracefctstable`): `𝓛`, `(α)`, `(β)`, `(γ)` and Erratum 3 -/

/-- A lattice point `(p, y)` with `p : ℕ` lies on `regularizedLineSet a φ` iff
`y = regularizedSeq a φ p`. -/
theorem mem_regularizedLineSet_iff_of_natCast {a : ℕ → ℝ} {φ : ℝ → ℝ≥0∞} {p : ℕ} {y : ℝ} :
    ((p : ℝ), y) ∈ regularizedLineSet a φ ↔ y = regularizedSeq a φ p := by
  rw [mem_regularizedLineSet_iff]
  constructor
  · rintro ⟨_, q, hq_prin, hqp, hnext, hy⟩
    dsimp only at hqp hnext hy
    have hqp' : q ≤ p := by exact_mod_cast hqp
    have hq_eq : q = floorPrincipalIndex a φ p := by
      refine le_antisymm (le_floorPrincipalIndex hqp' hq_prin) ?_
      by_contra hlt
      have hfloor_lt := hnext (floorPrincipalIndex a φ p) (not_le.mp hlt)
        (isPrincipalIndex_floorPrincipalIndex a φ p)
      have hfloor_le : (floorPrincipalIndex a φ p : ℝ) ≤ (p : ℝ) :=
        Nat.cast_le.mpr (floorPrincipalIndex_le a φ p)
      linarith
    rw [hy, regularizedSeq_apply, ← hq_eq]
  · intro hy
    refine ⟨Nat.cast_nonneg p, floorPrincipalIndex a φ p,
      isPrincipalIndex_floorPrincipalIndex a φ p,
      Nat.cast_le.mpr (floorPrincipalIndex_le a φ p), fun r hqr hr ↦ ?_, ?_⟩
    · exact Nat.cast_lt.mpr (by
        by_contra hrp; have := le_floorPrincipalIndex (not_lt.mp hrp) hr; omega)
    · rwa [regularizedSeq_apply] at hy

/-- Every regularized sequence point `(p, a^φ_p)` lies on `regularizedLineSet a φ`. -/
theorem natCast_regularizedSeq_mem_regularizedLineSet (a : ℕ → ℝ) (φ : ℝ → ℝ≥0∞) (p : ℕ) :
    ((p : ℝ), regularizedSeq a φ p) ∈ regularizedLineSet a φ :=
  mem_regularizedLineSet_iff_of_natCast.mpr rfl

/-- Geometric property `(II)` at non-discontinuity index `r`: when `¬ IsDiscontinuityIndex a φ r`
with `q = prevPrincipalIndex a φ r`, the line segment `L_q` coincides with the supporting segment
`D_{sInf I(r)}` on `[q, r)`. -/
theorem regularizedLineSet_eq_supportingSegment_of_not_isDiscontinuityIndex {a : ℕ → ℝ}
    {φ : ℝ → ℝ≥0∞} (hφ : IsRegularizingFun φ ∨ φ = ⊤) {r : ℕ} (hr0 : 0 < r)
    (hr : IsPrincipalIndex a φ r) (hnd : ¬ IsDiscontinuityIndex a φ r) :
    let q := prevPrincipalIndex a φ r
    let τ := sInf (slopeInterval a φ r)
    (∀ x : ℝ, principalSlope a φ q * (x - (q : ℝ)) + a q = τ * x + supportingIntercept a φ τ) ∧
      ∀ x ∈ Set.Ico (q : ℝ) (r : ℝ),
        (x, principalSlope a φ q * (x - (q : ℝ)) + a q) ∈ supportingSegment a φ τ := by
  intro q τ
  have hτ_r : τ ∈ slopeInterval a φ r := sInf_mem_slopeInterval hφ hr0 hr
  have hτ_q : τ ∈ slopeInterval a φ q := by
    by_contra hnot
    exact hnd (isDiscontinuityIndex_iff.mpr ⟨hr, hr0, hnot⟩)
  have hslope : principalSlope a φ q = τ := principalSlope_prevPrincipalIndex_eq_sInf hφ hr0 hr
  have hq_seg := (point_mem_supportingSegment_iff.mp (mem_slopeInterval_iff.mp hτ_q).2).2
  have hline : ∀ x : ℝ,
      principalSlope a φ q * (x - (q : ℝ)) + a q = τ * x + supportingIntercept a φ τ := by
    intro x; rw [hslope, ← hq_seg]; ring
  refine ⟨hline, fun x hx ↦ mem_supportingSegment_iff.mpr ⟨?_, hline x⟩⟩
  have hr_φ : (r : ℝ≥0∞) ≤ φ τ :=
    (point_mem_supportingSegment_iff.mp (mem_slopeInterval_iff.mp hτ_r).2).1
  have hx_nonneg : 0 ≤ x := le_trans (Nat.cast_nonneg q) hx.1
  have hx_le : ENNReal.ofReal x ≤ φ τ := le_trans
    (ENNReal.ofReal_le_ofReal hx.2.le) (by simpa [ENNReal.ofReal_natCast] using hr_φ)
  exact mem_stripeSet_iff.mpr ⟨hx_nonneg, hx_le⟩

/-- Geometric property `(II)` at discontinuity index `r`: when `IsDiscontinuityIndex a φ r` with
`q = prevPrincipalIndex a φ r`, the line `L_q` runs parallel to and strictly above `D_{sInf I(r)}`.
-/
theorem supportingSegment_lt_regularizedLineSet_of_isDiscontinuityIndex {a : ℕ → ℝ} {φ : ℝ → ℝ≥0∞}
    (hφ : IsRegularizingFun φ ∨ φ = ⊤) {r : ℕ} (hd : IsDiscontinuityIndex a φ r) (x : ℝ) :
    let q := prevPrincipalIndex a φ r
    let τ := sInf (slopeInterval a φ r)
    τ * x + supportingIntercept a φ τ < principalSlope a φ q * (x - (q : ℝ)) + a q := by
  obtain ⟨hr, hr0, hnot⟩ := isDiscontinuityIndex_iff.mp hd
  set q := prevPrincipalIndex a φ r
  set τ := sInf (slopeInterval a φ r)
  have hτ_r : τ ∈ slopeInterval a φ r := sInf_mem_slopeInterval hφ hr0 hr
  have hτ_dom : τ ∈ regularizingDomain a φ := (mem_slopeInterval_iff.mp hτ_r).1
  have hq_τ : (q : ℝ≥0∞) ≤ φ τ := le_trans
    (Nat.cast_le.mpr (prevPrincipalIndex_lt a φ hr0).le)
    (point_mem_supportingSegment_iff.mp (mem_slopeInterval_iff.mp hτ_r).2).1
  have hstrict : supportingIntercept a φ τ < a q - (q : ℝ) * τ := by
    refine lt_of_le_of_ne (supportingIntercept_le hτ_dom hq_τ) fun heq ↦ hnot ?_
    exact mem_slopeInterval_iff.mpr ⟨hτ_dom, point_mem_supportingSegment_iff.mpr ⟨hq_τ, heq.symm⟩⟩
  have hs := principalSlope_prevPrincipalIndex_eq_sInf hφ hr0 hr
  dsimp only [q, τ]
  rw [hs]
  change τ * x + supportingIntercept a φ τ < τ * (x - (q : ℝ)) + a q
  linarith

/-- Monotonicity of `principalSlope a φ` across all principal indices (both finite and infinite
regimes). -/
theorem principalSlope_mono {a : ℕ → ℝ} {φ : ℝ → ℝ≥0∞}
    (hφ : IsRegularizingFun φ ∨ φ = ⊤) (hne : (regularizingDomain a φ).Nonempty) {p q : ℕ}
    (hp : IsPrincipalIndex a φ p) (hq : IsPrincipalIndex a φ q) (hpq : p ≤ q) :
    principalSlope a φ p ≤ principalSlope a φ q := by
  rcases eq_or_lt_of_le hpq with rfl | hlt
  · exact le_rfl
  have hmono := monotone_of_reg_or_top hφ
  obtain ⟨r₁, hpr₁, hr₁, hprev₁⟩ := next_principalIndex_of_exists_gt hp ⟨q, hlt, hq⟩
  rw [← hprev₁, principalSlope_prevPrincipalIndex_eq_sInf hφ (by omega) hr₁]
  have hr₁_mem := sInf_mem_slopeInterval hφ (by omega) hr₁
  by_cases hex₂ : ∃ r > q, IsPrincipalIndex a φ r
  · obtain ⟨r₂, hqr₂, hr₂, hprev₂⟩ := next_principalIndex_of_exists_gt hq hex₂
    rw [← hprev₂, principalSlope_prevPrincipalIndex_eq_sInf hφ (by omega) hr₂]
    have hr₁_le_q : r₁ ≤ q := by
      by_contra hgt; have := le_prevPrincipalIndex (not_le.mp hgt) hq; omega
    exact le_of_mem_slopeInterval_of_lt hmono (lt_of_le_of_lt hr₁_le_q hqr₂) hr₁_mem
      (sInf_mem_slopeInterval hφ (by omega) hr₂)
  · obtain ⟨L, hdom, hqL, -, -, -⟩ := exists_Iio_of_not_exists_principal_gt hφ hne hq hex₂
    rw [hqL]
    have hlt_L : sInf (slopeInterval a φ r₁) < L := by
      have := (mem_slopeInterval_iff.mp hr₁_mem).1; rwa [hdom] at this
    exact hlt_L.le

/-- When `blowupPoint φ = ⊤`, `principalSlope a φ p → +∞` along principal indices. -/
theorem IsRegularizingFun.tendsto_principalSlope_atTop {φ : ℝ → ℝ≥0∞}
    (hφ : IsRegularizingFun φ) (hT : blowupPoint φ = ⊤) (a : ℕ → ℝ) :
    Tendsto (principalSlope a φ) (atTop ⊓ 𝓟 {p : ℕ | IsPrincipalIndex a φ p}) atTop := by
  have hmono_inf : Tendsto (fun p : ℕ ↦ sInf (slopeInterval a φ p))
      (atTop ⊓ 𝓟 {p : ℕ | IsPrincipalIndex a φ p}) atTop :=
    hφ.tendsto_sInf_slopeInterval_of_blowupPoint_eq_top hT a
  refine tendsto_atTop_mono' _ (eventually_inf_principal.mpr (Filter.eventually_atTop.mpr ?_))
    hmono_inf
  refine ⟨1, fun p hp1 hp ↦ ?_⟩
  rw [principalSlope_apply]
  exact le_csSup (hφ.bddAbove_slopeInterval a p) (sInf_mem_slopeInterval (Or.inl hφ) hp1 hp)

/-- When `φ = ⊤` and `slopeLiminf a = ⊤`, `principalSlope a ⊤ p → +∞` along principal indices. -/
theorem tendsto_principalSlope_top_atTop {a : ℕ → ℝ} (ha : slopeLiminf a = ⊤) :
    Tendsto (principalSlope a ⊤) (atTop ⊓ 𝓟 {p : ℕ | IsPrincipalIndex a ⊤ p}) atTop := by
  have hne : (regularizingDomain a ⊤).Nonempty :=
    regularizingDomain_top_nonempty_iff.mpr (by rw [ha]; simp)
  refine tendsto_atTop.mpr fun M ↦ ?_
  rw [eventually_inf_principal, Filter.eventually_atTop]
  obtain ⟨N, hN⟩ := exists_index_le_sInf_of_mem_domain (Or.inr rfl)
    (by rw [regularizingDomain_top_eq_univ a ha]; trivial : M ∈ regularizingDomain a ⊤)
  refine ⟨max N 1, fun p hp hp_prin ↦ ?_⟩
  have hp1 : 1 ≤ p := le_trans (le_max_right N 1) hp
  have hpN : N ≤ p := le_trans (le_max_left N 1) hp
  rw [principalSlope_apply]
  exact le_trans (hN p hpN hp_prin) (le_csSup
    (bddAbove_slopeInterval_of_reg_or_top (Or.inr rfl) hne p)
    (sInf_mem_slopeInterval (Or.inr rfl) hp1 hp_prin))

/-- Property `(α)`: `a^φ_p ≤ a_p` for all `p ∈ ℕ` whenever `IsRegularizingFun φ ∨ φ = ⊤` and
`(regularizingDomain a φ).Nonempty`. -/
theorem regularizedSeq_le {a : ℕ → ℝ} {φ : ℝ → ℝ≥0∞}
    (hφ : IsRegularizingFun φ ∨ φ = ⊤) (hne : (regularizingDomain a φ).Nonempty) (p : ℕ) :
    regularizedSeq a φ p ≤ a p := by
  obtain ⟨t₀, ht₀_dom, ht₀_p⟩ :=
    exists_mem_regularizingDomain_natCast_le_of_reg_or_top hφ hne p
  have : Nonempty {t : ℝ // t ∈ regularizingDomain a φ ∧ (p : ℝ≥0∞) ≤ φ t} :=
    ⟨⟨t₀, ht₀_dom, ht₀_p⟩⟩
  rw [regularizedSeq_eq_ciSup_regularizingTrace hφ hne p]
  refine ciSup_le fun ⟨t, ht_dom, hp_t⟩ ↦ ?_
  linarith [mul_sub_le_regularizingTrace ht_dom hp_t]

/-- Forward fixed-point property: every principal index satisfies `a^φ_p = a_p`. -/
theorem regularizedSeq_eq_self_of_isPrincipalIndex {a : ℕ → ℝ} {φ : ℝ → ℝ≥0∞} {p : ℕ}
    (hp : IsPrincipalIndex a φ p) : regularizedSeq a φ p = a p := by
  rw [regularizedSeq_apply, floorPrincipalIndex_eq_self hp, sub_self, mul_zero, zero_add]

/-- Counterexample sequence `0, log 2, 0, n^2 + 10` (for `n ≥ 3`). -/
noncomputable def discontinuityEqualCounterexample (p : ℕ) : ℝ :=
  match p with
  | 0 => 0
  | 1 => Real.log 2
  | 2 => 0
  | n + 3 => ((n + 3 : ℕ) : ℝ) ^ 2 + 10

theorem discontinuityEqualCounterexample_def :
    discontinuityEqualCounterexample = fun p : ℕ ↦
      match p with
      | 0 => 0
      | 1 => Real.log 2
      | 2 => 0
      | n + 3 => ((n + 3 : ℕ) : ℝ) ^ 2 + 10 := by rfl

@[simp, grind =]
theorem discontinuityEqualCounterexample_apply (p : ℕ) :
    discontinuityEqualCounterexample p =
      match p with
      | 0 => 0
      | 1 => Real.log 2
      | 2 => 0
      | n + 3 => ((n + 3 : ℕ) : ℝ) ^ 2 + 10 := by rfl

private lemma exp_kernel_lt_two_iff (t : ℝ) :
    ENNReal.ofReal (Real.exp t) < 2 ↔ t < Real.log 2 := by
  have h2 : (2 : ℝ≥0∞) = ENNReal.ofReal 2 := by norm_num
  rw [h2, ENNReal.ofReal_lt_ofReal_iff (by norm_num : (0 : ℝ) < 2),
    Real.lt_log_iff_exp_lt (by norm_num)]

private lemma two_le_exp_kernel_iff (t : ℝ) :
    (2 : ℝ≥0∞) ≤ ENNReal.ofReal (Real.exp t) ↔ Real.log 2 ≤ t := by
  rw [← not_lt, ← not_lt, not_iff_not]; exact exp_kernel_lt_two_iff t

private lemma exp_kernel_slopeInterval_zero_eq :
    slopeInterval discontinuityEqualCounterexample (fun t : ℝ ↦ ENNReal.ofReal (Real.exp t)) 0 =
      Set.Iio (Real.log 2) := by
  let a := discontinuityEqualCounterexample
  let φ : ℝ → ℝ≥0∞ := fun t ↦ ENNReal.ofReal (Real.exp t)
  ext t
  rw [mem_slopeInterval_iff]
  have ht_dom : t ∈ regularizingDomain a φ := by
    rw [isRegularizingFun_ofReal_exp.regularizingDomain_eq_univ blowupPoint_ofReal_exp]
    trivial
  refine ⟨fun ⟨_, hseg⟩ ↦ ?_, fun ht_lt ↦ ⟨ht_dom, point_mem_supportingSegment_iff.mpr
    ⟨by simp, le_antisymm ?_ (supportingIntercept_le ht_dom (by simp))⟩⟩⟩
  · by_contra hle
    have h2 : (2 : ℝ≥0∞) ≤ φ t := (two_le_exp_kernel_iff t).mpr (not_lt.mp hle)
    have h0 := (point_mem_supportingSegment_iff.mp hseg).2
    have hle2 := supportingIntercept_le ht_dom h2
    have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have ht_pos : 0 < t := lt_of_lt_of_le hlog2 (not_lt.mp hle)
    simp only [a, discontinuityEqualCounterexample_apply, Nat.cast_zero, zero_mul, sub_zero,
      Nat.cast_ofNat] at h0 hle2
    linarith
  · rw [supportingIntercept_apply]
    have : Nonempty {q : ℕ // (q : ℝ≥0∞) ≤ φ t} := nonempty_stripeIndex φ t
    refine le_ciInf fun ⟨p, hp⟩ ↦ ?_
    have hp_lt2 : p < 2 := by
      by_contra hp2
      have h2p : (2 : ℝ≥0∞) ≤ (p : ℝ≥0∞) := Nat.cast_le.mpr (not_lt.mp hp2)
      exact not_le_of_gt ((exp_kernel_lt_two_iff t).mpr ht_lt) (le_trans h2p hp)
    match p with
    | 0 => simp
    | 1 =>
      simp only [discontinuityEqualCounterexample_apply, Nat.cast_zero, zero_mul, sub_zero,
        Nat.cast_one, one_mul]
      linarith [Set.mem_Iio.mp ht_lt]
    | _ + 2 => omega

/-- For `a = discontinuityEqualCounterexample` and `φ(t) = ENNReal.ofReal (Real.exp t)`, index
`1` is NOT principal, index `2` IS a discontinuity index, yet `a^φ_1 = a_1 = log 2`, refuting the
converse fixed-point implication at principal indices. -/
theorem discontinuityEqualCounterexample_props :
    let a := discontinuityEqualCounterexample
    let φ : ℝ → ℝ≥0∞ := fun t ↦ ENNReal.ofReal (Real.exp t)
    ¬ IsPrincipalIndex a φ 1 ∧ IsPrincipalIndex a φ 2 ∧ IsDiscontinuityIndex a φ 2 ∧
      regularizedSeq a φ 1 = a 1 := by
  intro a φ
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hnot1 : ¬ IsPrincipalIndex a φ 1 := by
    intro hp1
    rcases isPrincipalIndex_iff.mp hp1 with h0 | ⟨t, ht_dom, ht_seg⟩
    · omega
    obtain ⟨h1_t, heq1⟩ := point_mem_supportingSegment_iff.mp ht_seg
    rcases lt_or_ge t (Real.log 2) with ht_lt | ht_ge
    · have hle0 := supportingIntercept_le ht_dom (p := 0) (by simp)
      simp only [a, discontinuityEqualCounterexample_apply, Nat.cast_one, one_mul, Nat.cast_zero,
        zero_mul, sub_zero] at heq1 hle0
      linarith
    · have h2_t : (2 : ℝ≥0∞) ≤ φ t := (two_le_exp_kernel_iff t).mpr ht_ge
      have hle2 := supportingIntercept_le ht_dom h2_t
      simp only [a, discontinuityEqualCounterexample_apply, Nat.cast_one, one_mul,
        Nat.cast_ofNat] at heq1 hle2
      linarith
  have hdom_log2 : Real.log 2 ∈ regularizingDomain a φ := by
    rw [isRegularizingFun_ofReal_exp.regularizingDomain_eq_univ blowupPoint_ofReal_exp]; trivial
  have h2_mem : Real.log 2 ∈ slopeInterval a φ 2 := by
    have h2_le : (2 : ℝ≥0∞) ≤ φ (Real.log 2) := (two_le_exp_kernel_iff _).mpr le_rfl
    refine mem_slopeInterval_iff.mpr ⟨hdom_log2, point_mem_supportingSegment_iff.mpr
      ⟨h2_le, le_antisymm ?_ (supportingIntercept_le hdom_log2 h2_le)⟩⟩
    rw [supportingIntercept_apply]
    have : Nonempty {q : ℕ // (q : ℝ≥0∞) ≤ φ (Real.log 2)} := nonempty_stripeIndex φ (Real.log 2)
    refine le_ciInf fun ⟨p, hp⟩ ↦ ?_
    have hp_lt3 : p < 3 := by
      by_contra hp3
      have h3p : (3 : ℝ≥0∞) ≤ (p : ℝ≥0∞) := Nat.cast_le.mpr (not_lt.mp hp3)
      have hlt3 : φ (Real.log 2) < 3 := by
        have h2eq : φ (Real.log 2) = 2 := by
          simp [φ, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
        rw [h2eq]; exact by norm_num
      exact not_le_of_gt hlt3 (le_trans h3p hp)
    match p with
    | 0 => simp [a]; linarith
    | 1 => simp [a]; linarith
    | 2 => simp [a]
    | _ + 3 => omega
  have h2_prin : IsPrincipalIndex a φ 2 := isPrincipalIndex_of_mem_slopeInterval h2_mem
  have hprev2 : prevPrincipalIndex a φ 2 = 0 := by
    rw [prevPrincipalIndex_def]
    refine le_antisymm (csSup_le ⟨0, by norm_num, isPrincipalIndex_zero a φ⟩ fun q hq ↦ ?_)
      (Nat.zero_le _)
    have hq_lt2 : q < 2 := hq.1
    rcases (by omega : q = 0 ∨ q = 1) with rfl | rfl
    · exact le_rfl
    · exact absurd hq.2 hnot1
  have hsInf2 : sInf (slopeInterval a φ 2) = Real.log 2 := by
    refine le_antisymm (csInf_le (isRegularizingFun_ofReal_exp.bddAbove_slopeInterval a 2 |>
      fun _ ↦ bddBelow_slopeInterval_of_one_le (Or.inl isRegularizingFun_ofReal_exp)
        (by norm_num) h2_prin) h2_mem) ?_
    refine le_csInf ⟨Real.log 2, h2_mem⟩ fun t ht ↦ ?_
    by_contra hlt
    have h2_t := (point_mem_supportingSegment_iff.mp (mem_slopeInterval_iff.mp ht).2).1
    exact absurd h2_t (not_le_of_gt ((exp_kernel_lt_two_iff t).mpr (not_le.mp hlt)))
  have hd2 : IsDiscontinuityIndex a φ 2 := by
    refine isDiscontinuityIndex_iff.mpr ⟨h2_prin, by norm_num, ?_⟩
    rw [hprev2, hsInf2, exp_kernel_slopeInterval_zero_eq, Set.mem_Iio]
    exact lt_irrefl _
  have hfloor1 : floorPrincipalIndex a φ 1 = 0 := by
    refine le_antisymm ?_ (Nat.zero_le _)
    by_contra hlt
    have hle1 : floorPrincipalIndex a φ 1 ≤ 1 := floorPrincipalIndex_le a φ 1
    have heq1 : floorPrincipalIndex a φ 1 = 1 := by omega
    exact hnot1 (heq1 ▸ isPrincipalIndex_floorPrincipalIndex a φ 1)
  have hslope0 : principalSlope a φ 0 = Real.log 2 := by
    rw [principalSlope_apply, exp_kernel_slopeInterval_zero_eq, csSup_Iio]
  refine ⟨hnot1, h2_prin, hd2, ?_⟩
  rw [regularizedSeq_apply, hfloor1, hslope0]
  simp [a]

/-- Refutation of the converse fixed-point implication (`a^φ_p = a_p → IsPrincipalIndex a φ p`)
in general. -/
theorem not_regularizedSeq_eq_self_iff_isPrincipalIndex :
    ¬ ∀ (a : ℕ → ℝ) (φ : ℝ → ℝ≥0∞), IsRegularizingFun φ →
      ∀ p : ℕ, regularizedSeq a φ p = a p ↔ IsPrincipalIndex a φ p := by
  intro hall
  obtain ⟨hnot1, -, -, heq1⟩ := discontinuityEqualCounterexample_props
  exact hnot1 ((hall discontinuityEqualCounterexample (fun t ↦ ENNReal.ofReal (Real.exp t))
    isRegularizingFun_ofReal_exp 1).mp heq1)

/-- Counterexample showing `(p : ℝ≥0∞) ≤ φ t` cannot be omitted in trace reconstruction: at
`p = 2` and `t = 1 / 2`, `p * t - A^φ(t) = 1 > 0 = a^φ_2`. -/
theorem discontinuityEqualCounterexample_omit_stripe_counterexample :
    let a := discontinuityEqualCounterexample
    let φ : ℝ → ℝ≥0∞ := fun t ↦ ENNReal.ofReal (Real.exp t)
    (1 / 2 : ℝ) ∈ regularizingDomain a φ ∧ φ (1 / 2) < 2 ∧
      regularizedSeq a φ 2 < (2 : ℝ) * (1 / 2) - regularizingTrace a φ (1 / 2) := by
  intro a φ
  have hexp_half : Real.exp (1 / 2 : ℝ) < 2 := by
    have hsq : (Real.exp (1 / 2 : ℝ)) ^ 2 = Real.exp 1 := by
      rw [sq, ← Real.exp_add]; ring_nf
    have hlt4 : (Real.exp (1 / 2 : ℝ)) ^ 2 < 2 ^ 2 := by
      rw [hsq]; exact lt_trans Real.exp_one_lt_three (by norm_num)
    nlinarith [Real.exp_pos (1 / 2 : ℝ)]
  have hlt_log2 : (1 / 2 : ℝ) < Real.log 2 := (Real.lt_log_iff_exp_lt (by norm_num)).mpr hexp_half
  have hmem0 : (1 / 2 : ℝ) ∈ slopeInterval a φ 0 := by
    rw [exp_kernel_slopeInterval_zero_eq]; exact hlt_log2
  have htr : regularizingTrace a φ (1 / 2) = 0 := by
    rw [regularizingTrace_eq_neg_zero_of_mem_slopeInterval_zero hmem0]; simp [a]
  obtain ⟨-, h2_prin, -, -⟩ := discontinuityEqualCounterexample_props
  have ha2 : regularizedSeq a φ 2 = 0 := by
    rw [regularizedSeq_eq_self_of_isPrincipalIndex h2_prin]; simp
  refine ⟨(mem_slopeInterval_iff.mp hmem0).1, (exp_kernel_lt_two_iff _).mpr hlt_log2, ?_⟩
  rw [htr, ha2]
  norm_num

/-- Sharp fixed-point characterization when `principalSlope a φ (floorPrincipalIndex a φ p)`
belongs to `slopeInterval a φ (floorPrincipalIndex a φ p)`: `a^φ_p = a_p ↔ IsPrincipalIndex a φ p`.
-/
theorem regularizedSeq_eq_self_iff_of_principalSlope_mem {a : ℕ → ℝ} {φ : ℝ → ℝ≥0∞}
    (hφ : IsRegularizingFun φ ∨ φ = ⊤) (hne : (regularizingDomain a φ).Nonempty) {p : ℕ}
    (hmem : principalSlope a φ (floorPrincipalIndex a φ p) ∈
      slopeInterval a φ (floorPrincipalIndex a φ p)) :
    regularizedSeq a φ p = a p ↔ IsPrincipalIndex a φ p := by
  refine ⟨fun heq ↦ ?_, regularizedSeq_eq_self_of_isPrincipalIndex⟩
  set q := floorPrincipalIndex a φ p
  set τ := principalSlope a φ q
  rcases eq_or_lt_of_le (floorPrincipalIndex_le a φ p) with hqp | hqp
  · exact hqp ▸ isPrincipalIndex_floorPrincipalIndex a φ p
  have hτ_dom : τ ∈ regularizingDomain a φ := (mem_slopeInterval_iff.mp hmem).1
  have hex : ∃ r > q, IsPrincipalIndex a φ r := by
    by_contra hno
    obtain ⟨L, hdom, hτL, -, -, -⟩ :=
      exists_Iio_of_not_exists_principal_gt hφ hne (isPrincipalIndex_floorPrincipalIndex a φ p) hno
    have htL : τ < L := by rwa [hdom] at hτ_dom
    exact absurd hτL htL.ne
  obtain ⟨r, hqr, hr_prin, hprev⟩ := next_principalIndex_of_exists_gt
    (isPrincipalIndex_floorPrincipalIndex a φ p) hex
  have hpr : p < r := by
    by_contra hrp; have := le_floorPrincipalIndex (not_lt.mp hrp) hr_prin; omega
  have hτ_eq_r : τ = sInf (slopeInterval a φ r) := by
    dsimp only [τ, q]
    rw [← hprev, principalSlope_prevPrincipalIndex_eq_sInf hφ (by omega) hr_prin]
  have hp_τ : (p : ℝ≥0∞) ≤ φ τ := le_trans (Nat.cast_le.mpr hpr.le)
    (hτ_eq_r ▸ natCast_le_apply_sInf_slopeInterval hφ (by omega) hr_prin)
  have hq_seg := (point_mem_supportingSegment_iff.mp (mem_slopeInterval_iff.mp hmem).2).2
  rw [regularizedSeq_apply] at heq
  change τ * ((p : ℝ) - (q : ℝ)) + a q = a p at heq
  have hp_seg : a p - (p : ℝ) * τ = supportingIntercept a φ τ := by linarith
  exact isPrincipalIndex_of_mem_slopeInterval
    (mem_slopeInterval_iff.mpr ⟨hτ_dom, point_mem_supportingSegment_iff.mpr ⟨hp_τ, hp_seg⟩⟩)

/-- Sharp fixed-point characterization when the immediate successor principal index `r > q` is
not an index of discontinuity: `a^φ_p = a_p ↔ IsPrincipalIndex a φ p`. -/
theorem regularizedSeq_eq_self_iff_of_not_isDiscontinuityIndex {a : ℕ → ℝ} {φ : ℝ → ℝ≥0∞}
    (hφ : IsRegularizingFun φ ∨ φ = ⊤) (hne : (regularizingDomain a φ).Nonempty) {p r : ℕ}
    (hr : IsPrincipalIndex a φ r) (hqr : floorPrincipalIndex a φ p < r)
    (hprev : prevPrincipalIndex a φ r = floorPrincipalIndex a φ p)
    (hnd : ¬ IsDiscontinuityIndex a φ r) :
    regularizedSeq a φ p = a p ↔ IsPrincipalIndex a φ p := by
  have hr0 : 0 < r := by omega
  have hτ_eq : principalSlope a φ (floorPrincipalIndex a φ p) = sInf (slopeInterval a φ r) := by
    rw [← hprev, principalSlope_prevPrincipalIndex_eq_sInf hφ hr0 hr]
  have hmem : principalSlope a φ (floorPrincipalIndex a φ p) ∈
      slopeInterval a φ (floorPrincipalIndex a φ p) := by
    by_contra hnot
    exact hnd (isDiscontinuityIndex_iff.mpr ⟨hr, hr0, by rwa [hprev, ← hτ_eq]⟩)
  exact regularizedSeq_eq_self_iff_of_principalSlope_mem hφ hne hmem

/-- Sharp fixed-point characterization for `φ = ⊤` with infinitely many principal indices:
`a^⊤_p = a_p ↔ IsPrincipalIndex a ⊤ p` for all `p : ℕ`. -/
theorem regularizedSeq_eq_self_iff_top_of_infinite {a : ℕ → ℝ}
    (hinf : {p : ℕ | IsPrincipalIndex a ⊤ p}.Infinite) (p : ℕ) :
    regularizedSeq a ⊤ p = a p ↔ IsPrincipalIndex a ⊤ p := by
  have hq_prin := isPrincipalIndex_floorPrincipalIndex a ⊤ p
  obtain ⟨r, hqr, hr_prin, hprev⟩ := next_principalIndex_of_infinite hinf _ hq_prin
  have hne : (regularizingDomain a ⊤).Nonempty := by
    obtain ⟨t, ht⟩ := slopeInterval_nonempty_of_one_le (by omega) hr_prin
    exact ⟨t, (mem_slopeInterval_iff.mp ht).1⟩
  exact regularizedSeq_eq_self_iff_of_not_isDiscontinuityIndex (Or.inr rfl) hne hr_prin hqr hprev
    (not_isDiscontinuityIndex_top a r)

/-- Sharp fixed-point characterization for `IsRegularizingFun φ` with `blowupPoint φ = ⊤` and no
indices of discontinuity: `a^φ_p = a_p ↔ IsPrincipalIndex a φ p` for all `p : ℕ`. -/
theorem regularizedSeq_eq_self_iff_of_blowupPoint_eq_top_of_no_discontinuity {φ : ℝ → ℝ≥0∞}
    (hφ : IsRegularizingFun φ) (hT : blowupPoint φ = ⊤) {a : ℕ → ℝ}
    (hnd : ∀ r : ℕ, ¬ IsDiscontinuityIndex a φ r) (p : ℕ) :
    regularizedSeq a φ p = a p ↔ IsPrincipalIndex a φ p := by
  obtain ⟨r, hqr, hr_prin, hprev⟩ :=
    next_principalIndex_of_infinite (hφ.infinite_principalIndex hT a) _
      (isPrincipalIndex_floorPrincipalIndex a φ p)
  exact regularizedSeq_eq_self_iff_of_not_isDiscontinuityIndex (Or.inl hφ)
    (hφ.regularizingDomain_nonempty a) hr_prin hqr hprev (hnd r)

/-- Exact general fixed-point characterization: `a^φ_p = a_p` holds iff `p` is principal, OR
`q < p` and `S_p` lies on the limiting line of slope `sInf I(r)` above a discontinuity index
`r > p`, OR `q` is the largest principal index on `J^φ = Set.Iio L` and `S_p` lies on the
limiting line of slope `L` through `S_q`. -/
theorem regularizedSeq_eq_self_iff_cases {a : ℕ → ℝ} {φ : ℝ → ℝ≥0∞}
    (hφ : IsRegularizingFun φ ∨ φ = ⊤) (hne : (regularizingDomain a φ).Nonempty) (p : ℕ) :
    let q := floorPrincipalIndex a φ p
    regularizedSeq a φ p = a p ↔
      IsPrincipalIndex a φ p ∨
        (q < p ∧
          ((∃ r > p, IsDiscontinuityIndex a φ r ∧ prevPrincipalIndex a φ r = q ∧
              a p = sInf (slopeInterval a φ r) * ((p : ℝ) - (q : ℝ)) + a q) ∨
            ((∀ r > q, ¬ IsPrincipalIndex a φ r) ∧
              ∃ L : ℝ, regularizingDomain a φ = Set.Iio L ∧
                a p = L * ((p : ℝ) - (q : ℝ)) + a q))) := by
  intro q
  have hq_prin : IsPrincipalIndex a φ q := isPrincipalIndex_floorPrincipalIndex a φ p
  constructor
  · intro heq
    by_cases hp : IsPrincipalIndex a φ p
    · exact Or.inl hp
    have hqp : q < p := lt_of_le_of_ne (floorPrincipalIndex_le a φ p) fun h ↦ hp (h ▸ hq_prin)
    refine Or.inr ⟨hqp, ?_⟩
    by_cases hex : ∃ r > q, IsPrincipalIndex a φ r
    · left
      obtain ⟨r, hqr, hr_prin, hprev⟩ := next_principalIndex_of_exists_gt hq_prin hex
      have hpr : p < r := by
        by_contra hrp; have := le_floorPrincipalIndex (not_lt.mp hrp) hr_prin; omega
      have hd : IsDiscontinuityIndex a φ r := by
        by_contra hd_not
        exact hp ((regularizedSeq_eq_self_iff_of_not_isDiscontinuityIndex hφ hne hr_prin hqr
          hprev hd_not).mp heq)
      have hτ : principalSlope a φ q = sInf (slopeInterval a φ r) := by
        rw [← hprev, principalSlope_prevPrincipalIndex_eq_sInf hφ (by omega) hr_prin]
      refine ⟨r, hpr, hd, hprev, ?_⟩
      rw [regularizedSeq_apply, hτ] at heq
      exact heq.symm
    · right
      push Not at hex
      obtain ⟨L, hdom, hqL, -, -, -⟩ := exists_Iio_of_not_exists_principal_gt hφ hne hq_prin
        (by rintro ⟨r, hqr, hr⟩; exact hex r hqr hr)
      refine ⟨hex, L, hdom, ?_⟩
      rw [regularizedSeq_apply, hqL] at heq
      exact heq.symm
  · rintro (hp | ⟨_, ⟨r, hpr, hd, hprev, ha_eq⟩ | ⟨hno, L, hdom, ha_eq⟩⟩)
    · exact regularizedSeq_eq_self_of_isPrincipalIndex hp
    · have hr0 : 0 < r := by omega
      have hτ : principalSlope a φ q = sInf (slopeInterval a φ r) := by
        rw [← hprev,
          principalSlope_prevPrincipalIndex_eq_sInf hφ hr0 (isDiscontinuityIndex_iff.mp hd).1]
      rw [regularizedSeq_apply]; change principalSlope a φ q * ((p : ℝ) - (q : ℝ)) + a q = a p
      rw [hτ, ha_eq]
    · obtain ⟨L', hdom', hqL', -, -, -⟩ := exists_Iio_of_not_exists_principal_gt hφ hne hq_prin
        (by rintro ⟨r, hqr, hr⟩; exact hno r hqr hr)
      have hLL' : L = L' := by
        by_contra hneL
        rcases lt_trichotomy L L' with hlt | rfl | hgt
        · have hmem : L ∈ Set.Iio L' := hlt
          rw [← hdom', hdom] at hmem; exact lt_irrefl L hmem
        · exact hneL rfl
        · have hmem : L' ∈ Set.Iio L := hgt
          rw [← hdom, hdom'] at hmem; exact lt_irrefl L' hmem
      rw [regularizedSeq_apply]; change principalSlope a φ q * ((p : ℝ) - (q : ℝ)) + a q = a p
      rw [hqL', ← hLL', ha_eq]

/-- Trace stability: `a^φ` and `a` yield the exact same trace function on
`regularizingDomain a φ`. -/
theorem eqOn_regularizingTrace_regularizedSeq {a : ℕ → ℝ} {φ : ℝ → ℝ≥0∞}
    (hφ : IsRegularizingFun φ ∨ φ = ⊤) :
    Set.EqOn (regularizingTrace (regularizedSeq a φ) φ) (regularizingTrace a φ)
      (regularizingDomain a φ) := by
  intro t ht
  have hk_prin := isPrincipalIndex_regularizingCount ht
  set k := regularizingCount a φ t
  have hk_le : (k : ℝ≥0∞) ≤ φ t := regularizingCount_le_apply ht
  have hk_eq : regularizedSeq a φ k = a k := regularizedSeq_eq_self_of_isPrincipalIndex hk_prin
  have htr_k : regularizingTrace a φ t = (k : ℝ) * t - a k :=
    regularizingTrace_eq_count_mul_sub ht
  have hinf_eq : supportingIntercept (regularizedSeq a φ) φ t = supportingIntercept a φ t := by
    rw [supportingIntercept_apply]
    have : Nonempty {p : ℕ // (p : ℝ≥0∞) ≤ φ t} := nonempty_stripeIndex φ t
    refine le_antisymm ?_ (le_ciInf fun ⟨p, hp⟩ ↦ ?_)
    · refine (ciInf_le ?_ ⟨k, hk_le⟩).trans_eq ?_
      · refine ⟨supportingIntercept a φ t, ?_⟩
        rintro _ ⟨⟨p, hp⟩, rfl⟩
        have hle := mul_sub_regularizingTrace_le_regularizedSeq hφ ht hp
        rw [regularizingTrace_apply] at hle; linarith
      · rw [hk_eq]
        exact (point_mem_supportingSegment_iff.mp (regularizingCount_mem_supportingSegment ht)).2
    · have hle := mul_sub_regularizingTrace_le_regularizedSeq hφ ht hp
      rw [regularizingTrace_apply] at hle; linarith
  rw [regularizingTrace_apply, regularizingTrace_apply, hinf_eq]

/-- For `φ = ⊤` with `slopeLiminf a ≠ ⊥`, taking `a^⊤` preserves `slopeLiminf`. -/
theorem slopeLiminf_regularizedSeq_top {a : ℕ → ℝ} (h : slopeLiminf a ≠ ⊥) :
    slopeLiminf (regularizedSeq a ⊤) = slopeLiminf a := by
  have hne : (regularizingDomain a ⊤).Nonempty := regularizingDomain_top_nonempty_iff.mpr h
  refine le_antisymm ?_ ?_
  · rw [slopeLiminf_def, slopeLiminf_def]
    refine Filter.liminf_le_liminf ?_ (by isBoundedDefault) (by isBoundedDefault)
    filter_upwards [eventually_ge_atTop 1] with p hp
    have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp
    exact EReal.coe_le_coe_iff.mpr
      (div_le_div_of_nonneg_right (regularizedSeq_le (Or.inr rfl) hne p) hp_pos.le)
  · by_contra hlt
    push Not at hlt
    obtain ⟨t, ht1, ht2⟩ := EReal.exists_between_coe_real hlt
    have ht_dom : t ∈ regularizingDomain a ⊤ := by rwa [regularizingDomain_top]
    have hlow : ∀ p : ℕ, supportingIntercept a ⊤ t ≤ regularizedSeq a ⊤ p - (p : ℝ) * t := by
      intro p
      have hle := mul_sub_regularizingTrace_le_regularizedSeq (Or.inr rfl) ht_dom (p := p) le_top
      rw [regularizingTrace_apply] at hle; linarith
    have hev : ∀ᶠ p : ℕ in atTop,
        ((t + supportingIntercept a ⊤ t / (p : ℝ) : ℝ) : EReal) ≤
          ((regularizedSeq a ⊤ p / (p : ℝ) : ℝ) : EReal) := by
      filter_upwards [eventually_ge_atTop 1] with p hp
      have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp
      rw [EReal.coe_le_coe_iff, add_div' _ _ _ hp_pos.ne', le_div_iff₀ hp_pos,
        div_mul_cancel₀ _ hp_pos.ne']
      linarith [hlow p]
    have htend : Tendsto (fun p : ℕ ↦ ((t + supportingIntercept a ⊤ t / (p : ℝ) : ℝ) : EReal))
        atTop (𝓝 (t : EReal)) := by
      have h0 : Tendsto (fun p : ℕ ↦ t + supportingIntercept a ⊤ t / (p : ℝ)) atTop (𝓝 (t + 0)) :=
        tendsto_const_nhds.add
          (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)
      rw [add_zero] at h0
      exact continuous_coe_real_ereal.continuousAt.tendsto.comp h0
    have ht_le : (t : EReal) ≤ slopeLiminf (regularizedSeq a ⊤) := by
      rw [slopeLiminf_def, ← htend.liminf_eq]
      exact Filter.liminf_le_liminf hev (by isBoundedDefault) (by isBoundedDefault)
    exact not_le_of_gt ht1 ht_le

/-- Taking the regularized sequence preserves `regularizingDomain` whenever
`IsRegularizingFun φ ∨ φ = ⊤` and `(regularizingDomain a φ).Nonempty`. -/
theorem regularizingDomain_regularizedSeq_eq {a : ℕ → ℝ} {φ : ℝ → ℝ≥0∞}
    (hφ : IsRegularizingFun φ ∨ φ = ⊤) (hne : (regularizingDomain a φ).Nonempty) :
    regularizingDomain (regularizedSeq a φ) φ = regularizingDomain a φ := by
  rcases hφ with hreg | rfl
  · rw [hreg.regularizingDomain_eq, hreg.regularizingDomain_eq]
  · have hbot : slopeLiminf a ≠ ⊥ := regularizingDomain_top_nonempty_iff.mp hne
    rw [regularizingDomain_top, regularizingDomain_top, slopeLiminf_regularizedSeq_top hbot]

/-- When `regularizingDomain a φ = Set.univ`, `regularizingTrace (regularizedSeq a φ) φ` agrees
globally on `ℝ` with `regularizingTrace a φ`. -/
theorem regularizingTrace_regularizedSeq_eq_of_domain_eq_univ {a : ℕ → ℝ} {φ : ℝ → ℝ≥0∞}
    (hφ : IsRegularizingFun φ ∨ φ = ⊤) (huniv : regularizingDomain a φ = Set.univ) :
    regularizingTrace (regularizedSeq a φ) φ = regularizingTrace a φ := by
  ext t
  exact eqOn_regularizingTrace_regularizedSeq hφ (huniv.symm ▸ Set.mem_univ t)

/-- Idempotence on nonempty domains: `(a^φ)^φ = a^φ` whenever `IsRegularizingFun φ ∨ φ = ⊤` and
`(regularizingDomain a φ).Nonempty`. -/
theorem regularizedSeq_idem {a : ℕ → ℝ} {φ : ℝ → ℝ≥0∞}
    (hφ : IsRegularizingFun φ ∨ φ = ⊤) (hne : (regularizingDomain a φ).Nonempty) :
    regularizedSeq (regularizedSeq a φ) φ = regularizedSeq a φ := by
  ext p
  have hdom := regularizingDomain_regularizedSeq_eq hφ hne
  have hne' : (regularizingDomain (regularizedSeq a φ) φ).Nonempty := hdom.symm ▸ hne
  rw [regularizedSeq_eq_ciSup_regularizingTrace hφ hne' p,
    regularizedSeq_eq_ciSup_regularizingTrace hφ hne p, iSup, iSup]
  congr 1; ext y
  constructor
  · rintro ⟨⟨t, ht, hp⟩, rfl⟩
    have ht' : t ∈ regularizingDomain a φ := hdom ▸ ht
    refine ⟨⟨t, ht', hp⟩, ?_⟩
    dsimp only
    rw [eqOn_regularizingTrace_regularizedSeq hφ ht']
  · rintro ⟨⟨t, ht, hp⟩, rfl⟩
    refine ⟨⟨t, hdom.symm ▸ ht, hp⟩, ?_⟩
    dsimp only
    rw [eqOn_regularizingTrace_regularizedSeq hφ ht]

/-! ### Section 5.6: Kernel comparison, equivalence with `a^c`, and Erratum 4 -/

/-- General kernel comparison: if `φ₁ ≤ φ₂` and `regularizingDomain a φ₂ ⊆ regularizingDomain a φ₁`,
then `a^{φ₂}_p ≤ a^{φ₁}_p`. -/
theorem regularizedSeq_antitone_of_subset {a : ℕ → ℝ} {φ₁ φ₂ : ℝ → ℝ≥0∞}
    (hφ₁ : IsRegularizingFun φ₁ ∨ φ₁ = ⊤) (hφ₂ : IsRegularizingFun φ₂ ∨ φ₂ = ⊤)
    (hle : φ₁ ≤ φ₂) (hdom : regularizingDomain a φ₂ ⊆ regularizingDomain a φ₁)
    (hne₂ : (regularizingDomain a φ₂).Nonempty) (p : ℕ) :
    regularizedSeq a φ₂ p ≤ regularizedSeq a φ₁ p := by
  have hne₁ : (regularizingDomain a φ₁).Nonempty := let ⟨t, ht⟩ := hne₂; ⟨t, hdom ht⟩
  obtain ⟨t₀, ht₀_dom, ht₀_p⟩ :=
    exists_mem_regularizingDomain_natCast_le_of_reg_or_top hφ₂ hne₂ p
  have : Nonempty {t : ℝ // t ∈ regularizingDomain a φ₂ ∧ (p : ℝ≥0∞) ≤ φ₂ t} :=
    ⟨⟨t₀, ht₀_dom, ht₀_p⟩⟩
  rw [regularizedSeq_eq_ciSup_regularizingTrace hφ₂ hne₂ p]
  refine ciSup_le fun ⟨t, ht₂, hp₂⟩ ↦ ?_
  exact (mul_sub_regularizingTrace_le_of_le hφ₁ hne₁ hle (hdom ht₂) ht₂ hp₂).1

/-- Kernel comparison for regularizing functions: `φ₁ ≤ φ₂` implies `a^{φ₂} ≤ a^{φ₁}`. -/
theorem IsRegularizingFun.regularizedSeq_antitone {φ₁ φ₂ : ℝ → ℝ≥0∞}
    (hφ₁ : IsRegularizingFun φ₁) (hφ₂ : IsRegularizingFun φ₂) (hle : φ₁ ≤ φ₂) (a : ℕ → ℝ)
    (p : ℕ) : regularizedSeq a φ₂ p ≤ regularizedSeq a φ₁ p := by
  refine regularizedSeq_antitone_of_subset (Or.inl hφ₁) (Or.inl hφ₂) hle ?_
    (hφ₂.regularizingDomain_nonempty a) p
  intro t ht
  rw [mem_regularizingDomain_iff] at ht ⊢
  rcases ht with hfin | ⟨htop, _⟩
  · exact Or.inl (lt_of_le_of_lt (hle t) hfin)
  · exact absurd htop hφ₂.ne_top

/-- Equivalence of `φ = ⊤` with the convex minorant: whenever `slopeLiminf a ≠ ⊥`,
`regularizedSeq a ⊤ = convexMinorant a`. -/
theorem regularizedSeq_top_eq_convexMinorant {a : ℕ → ℝ} (h : slopeLiminf a ≠ ⊥) :
    regularizedSeq a ⊤ = convexMinorant a := by
  ext p
  have hne : (regularizingDomain a ⊤).Nonempty := regularizingDomain_top_nonempty_iff.mpr h
  rw [regularizedSeq_eq_ciSup_regularizingTrace (Or.inr rfl) hne p,
    convexMinorant_eq_ciSup_traceFun h p, iSup, iSup]
  congr 1; ext y
  constructor
  · rintro ⟨⟨t, ht, -⟩, rfl⟩
    have ht_sl : (t : EReal) < slopeLiminf a := by simpa [regularizingDomain_top] using ht
    exact ⟨⟨t, ht_sl⟩, by dsimp only; rw [regularizingTrace_top_eq_traceFun_toReal ht]⟩
  · rintro ⟨⟨t, ht⟩, rfl⟩
    have ht_dom : t ∈ regularizingDomain a ⊤ := by simp [regularizingDomain_top, ht]
    exact ⟨⟨t, ht_dom, le_top⟩, by dsimp only; rw [regularizingTrace_top_eq_traceFun_toReal ht_dom]⟩

/-- Quadratic test sequence `a_p = p^2`. -/
def sqSeq (p : ℕ) : ℝ := (p : ℝ) ^ 2

theorem sqSeq_def : sqSeq = fun p : ℕ ↦ (p : ℝ) ^ 2 := by rfl

@[simp, grind =]
theorem sqSeq_apply (p : ℕ) : sqSeq p = (p : ℝ) ^ 2 := by rfl

/-- `sqSeq` is a convex sequence. -/
theorem isConvexSeq_sqSeq : IsConvexSeq sqSeq := by
  rw [isConvexSeq_iff]
  intro p hp
  simp only [sqSeq_apply]
  rw [Nat.cast_sub hp]
  push_cast
  nlinarith

/-- `convexMinorant sqSeq = sqSeq`. -/
theorem convexMinorant_sqSeq : convexMinorant sqSeq = sqSeq :=
  convexMinorant_eq_self_iff.mpr isConvexSeq_sqSeq

/-- `slopeLiminf sqSeq = ⊤`. -/
theorem slopeLiminf_sqSeq : slopeLiminf sqSeq = ⊤ := by
  refine slopeLiminf_eq_top_of_tendsto_div_atTop ?_
  refine tendsto_natCast_atTop_atTop.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with p hp
  have hp_ne : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [sqSeq_apply, sq, mul_div_cancel_right₀ _ hp_ne]

/-- Counterexample showing `a^c ≤ a^φ` can fail when `blowupPoint φ < slopeLiminf a`: with
finite-blow-up kernel `φ(t) = -1 / t` (`t < 0`), `sqSeq` satisfies
`a^φ_1 = 0 < 1 = a^c_1`. -/
theorem regularizedSeq_sqSeq_inv_sub_zero :
    let φ : ℝ → ℝ≥0∞ := fun t ↦ if t < 0 then ENNReal.ofReal (-1 / (t - 0)) else ⊤
    IsRegularizingFun φ ∧ regularizedSeq sqSeq φ 1 = 0 ∧ convexMinorant sqSeq 1 = 1 ∧
      regularizedSeq sqSeq φ 1 < convexMinorant sqSeq 1 := by
  intro φ
  have hφ : IsRegularizingFun φ := isRegularizingFun_inv_sub 0
  have hT : blowupPoint φ = (0 : EReal) := blowupPoint_inv_sub 0
  have hdom : regularizingDomain sqSeq φ = Set.Iio 0 := hφ.regularizingDomain_eq_Iio hT sqSeq
  have hI0 : slopeInterval sqSeq φ 0 = Set.Iio 0 := by
    ext t
    rw [mem_slopeInterval_iff]
    refine ⟨fun ⟨ht, _⟩ ↦ hdom ▸ ht, fun ht ↦ ?_⟩
    have ht_dom : t ∈ regularizingDomain sqSeq φ := hdom.symm ▸ ht
    refine ⟨ht_dom, point_mem_supportingSegment_iff.mpr
      ⟨by simp, le_antisymm ?_ (supportingIntercept_le ht_dom (by simp))⟩⟩
    rw [supportingIntercept_apply]
    have : Nonempty {q : ℕ // (q : ℝ≥0∞) ≤ φ t} := nonempty_stripeIndex φ t
    refine le_ciInf fun ⟨p, _⟩ ↦ ?_
    simp only [sqSeq_apply, Nat.cast_zero, zero_pow (by norm_num : 2 ≠ 0), zero_mul, sub_zero]
    have ht_neg : t < 0 := Set.mem_Iio.mp ht
    nlinarith [sq_nonneg (p : ℝ), mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg (α := ℝ) p)
      ht_neg.le]
  have hnot1 : ¬ IsPrincipalIndex sqSeq φ 1 := by
    intro hp1
    rcases isPrincipalIndex_iff.mp hp1 with h0 | ⟨t, ht_dom, ht_seg⟩
    · omega
    have ht_neg : t < 0 := by rwa [hdom] at ht_dom
    have heq := (point_mem_supportingSegment_iff.mp ht_seg).2
    have hle0 := supportingIntercept_le ht_dom (p := 0) (by simp)
    simp only [sqSeq_apply, Nat.cast_one, one_pow, one_mul, Nat.cast_zero, zero_pow
      (by norm_num : 2 ≠ 0), zero_mul, sub_zero] at heq hle0
    linarith
  have hfloor1 : floorPrincipalIndex sqSeq φ 1 = 0 := by
    refine le_antisymm ?_ (Nat.zero_le _)
    by_contra hlt
    have hle1 := floorPrincipalIndex_le sqSeq φ 1
    have heq1 : floorPrincipalIndex sqSeq φ 1 = 1 := by omega
    exact hnot1 (heq1 ▸ isPrincipalIndex_floorPrincipalIndex sqSeq φ 1)
  have hslope0 : principalSlope sqSeq φ 0 = 0 := by rw [principalSlope_apply, hI0, csSup_Iio]
  have hreg1 : regularizedSeq sqSeq φ 1 = 0 := by
    rw [regularizedSeq_apply, hfloor1, hslope0]; simp [sqSeq_apply]
  have hcm1 : convexMinorant sqSeq 1 = 1 := by rw [convexMinorant_sqSeq, sqSeq_apply]; norm_num
  exact ⟨hφ, hreg1, hcm1, by linarith⟩

/-- General failure of `a^c ≤ a^φ`: `convexMinorant a p ≤ regularizedSeq a φ p` does not hold
for arbitrary regularizing functions `φ`. -/
theorem not_convexMinorant_le_regularizedSeq :
    ¬ ∀ (a : ℕ → ℝ) (φ : ℝ → ℝ≥0∞), IsRegularizingFun φ → slopeLiminf a ≠ ⊥ →
      ∀ p : ℕ, convexMinorant a p ≤ regularizedSeq a φ p := by
  intro hall
  obtain ⟨hφ, -, -, hlt⟩ := regularizedSeq_sqSeq_inv_sub_zero
  have hsl : slopeLiminf sqSeq ≠ ⊥ := by rw [slopeLiminf_sqSeq]; simp
  exact not_le_of_gt hlt (hall sqSeq _ hφ hsl 1)

/-- Sharp comparison bound: whenever `⊥ < slopeLiminf a` and `slopeLiminf a ≤ blowupPoint φ`,
`a^⊤_p ≤ a^φ_p` for all `p : ℕ`. -/
theorem IsRegularizingFun.regularizedSeq_top_le {φ : ℝ → ℝ≥0∞} (hφ : IsRegularizingFun φ)
    {a : ℕ → ℝ} (hbot : ⊥ < slopeLiminf a) (hle : slopeLiminf a ≤ blowupPoint φ) (p : ℕ) :
    regularizedSeq a ⊤ p ≤ regularizedSeq a φ p := by
  have hne : (regularizingDomain a ⊤).Nonempty := regularizingDomain_top_nonempty_iff.mpr hbot.ne'
  refine regularizedSeq_antitone_of_subset (Or.inl hφ) (Or.inr rfl) (fun _ ↦ le_top) ?_ hne p
  intro t ht
  rw [regularizingDomain_top] at ht
  rw [hφ.regularizingDomain_eq a]
  exact lt_of_lt_of_le ht hle

/-- Sharp minorant comparison: whenever `⊥ < slopeLiminf a` and `slopeLiminf a ≤ blowupPoint φ`,
`a^c_p ≤ a^φ_p` for all `p : ℕ`. -/
theorem IsRegularizingFun.convexMinorant_le_regularizedSeq {φ : ℝ → ℝ≥0∞}
    (hφ : IsRegularizingFun φ) {a : ℕ → ℝ} (hbot : ⊥ < slopeLiminf a)
    (hle : slopeLiminf a ≤ blowupPoint φ) (p : ℕ) :
    convexMinorant a p ≤ regularizedSeq a φ p := by
  rw [← regularizedSeq_top_eq_convexMinorant hbot.ne']
  exact hφ.regularizedSeq_top_le hbot hle p

/-- Sharp minorant comparison when `blowupPoint φ = ⊤`: `a^c_p ≤ a^φ_p` holds whenever
`⊥ < slopeLiminf a`. -/
theorem IsRegularizingFun.convexMinorant_le_regularizedSeq_of_blowupPoint_eq_top {φ : ℝ → ℝ≥0∞}
    (hφ : IsRegularizingFun φ) (hT : blowupPoint φ = ⊤) {a : ℕ → ℝ}
    (hbot : ⊥ < slopeLiminf a) (p : ℕ) :
    convexMinorant a p ≤ regularizedSeq a φ p :=
  hφ.convexMinorant_le_regularizedSeq hbot (hT ▸ le_top) p

/-- Full two-sided inequality `a^c_p ≤ a^φ_p ≤ a_p` under `⊥ < slopeLiminf a` and
`slopeLiminf a ≤ blowupPoint φ`. -/
theorem IsRegularizingFun.convexMinorant_le_regularizedSeq_and_le {φ : ℝ → ℝ≥0∞}
    (hφ : IsRegularizingFun φ) {a : ℕ → ℝ} (hbot : ⊥ < slopeLiminf a)
    (hle : slopeLiminf a ≤ blowupPoint φ) (p : ℕ) :
    convexMinorant a p ≤ regularizedSeq a φ p ∧ regularizedSeq a φ p ≤ a p :=
  ⟨hφ.convexMinorant_le_regularizedSeq hbot hle p,
    regularizedSeq_le (Or.inl hφ) (hφ.regularizingDomain_nonempty a) p⟩

end

end Papers.arxiv_2307_07902
