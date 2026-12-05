module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael A. Jones, David McCune, Jennifer M.
   Wilson, "Proportional Consistency of Apportionment Methods", arXiv:2311.06969 (v1),
   https://arxiv.org/abs/2311.06969. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Fin.VecNotation
public import Papers.arxiv_2311_06969.QuotatoneFoundations

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Proportional Consistency Counterexamples for Quotatone Methods

This module formalizes the counterexamples showing that quotatone methods based on stationary
rounding rules (`s ∈ [0, 1]`) and on the Hill–Huntington rounding rule fail proportional
consistency, from Jones, McCune, and Wilson, *Proportional Consistency of Apportionment Methods*
(`arXiv:2311.06969v1`), working under standard Lean axioms.

## Main declarations

- `quotatoneCounterVec1`, `quotatoneCounterVec2`: five-state counterexample population profiles
  with positivity, antitone ordering, total population, and proportion lemmas.
- `limit1_stationary`, `paperLimit1_bound_insufficient`: vanishing of the two smallest states'
  allocations up to house size `36` for stationary quotatone methods (`s ∈ [1 / 2, 1]`), plus a
  verification that the source upper bound `18` for state 2 is insufficient at `s = 1 / 2` and
  requires the exact ceiling `15`.
- `quota1_eq_40`, `quota1_eq_30`, `quota1_not_isPropConsistent`: failure of proportional
  consistency for stationary quotatone methods with `s ∈ [1 / 2, 1]` using `λ = 3 / 4`.
- `limit2`, `limit2_stationary`, `limit2_hillHuntington`: upper bounds on state 3's allocation at
  house sizes `≤ 137` and `≤ 175` for stationary (`s ∈ [0, 1 / 2]`) and Hill–Huntington quotatone
  methods.
- `quota2_eq_175`, `quota2_eq_140`, `quota2_not_isPropConsistent` (plus specialized stationary
  and Hill–Huntington corollaries): failure of proportional consistency for stationary
  (`s ∈ [0, 1 / 2]`) and Hill–Huntington quotatone methods using `λ = 4 / 5`.

## Source correspondence

- Lemma 4 (`\label{limit1}`): `limit1_stationary` in the Stationary Quotatone Methods section.
- Proposition 11 (`\label{quota1}`): `quota1_eq_40`, `quota1_eq_30`, `quota1_not_isPropConsistent`
  in the Stationary Quotatone Methods section.
- Lemma 5 (`\label{limit2}`): `limit2`, `limit2_stationary`, `limit2_hillHuntington` in the
  Stationary Quotatone Methods section.
- Proposition 12 (`\label{quota2}`): `quota2_eq_175`, `quota2_eq_140`,
  `quota2_not_isPropConsistent` in the Stationary Quotatone Methods section.

## Formalization notes

- In the proof of Lemma 4 (`\label{limit1}`) in `arXiv:2311.06969v1`, the source writes
  `⌈36 p_2⌉ ≤ 18` and deduces `p_2 / (h_2 + s) > p_4 / s` for all `s ∈ [1 / 2, 1]`. In fact,
  `⌈36 p_2⌉ = 15`, and at `h_2 = 18`, `s = 1 / 2` the inequality fails
  (`paperLimit1_bound_insufficient`). Using the exact ceiling `15` restores the inequality and
  completes the proof.
-/

@[expose] public section

namespace Papers.arxiv_2311_06969

/-! ### Counterexample Population Profiles -/

/-- First five-state counterexample population profile `![48569, 41012, 8200, 1115, 1095]`. -/
def quotatoneCounterVec1 : Fin 5 → ℝ :=
  ![48569, 41012, 8200, 1115, 1095]

/-- Definitional unfolding of `quotatoneCounterVec1`. -/
theorem quotatoneCounterVec1_def :
    quotatoneCounterVec1 = ![48569, 41012, 8200, 1115, 1095] :=
  rfl

/-- All entries of `quotatoneCounterVec1` are positive. -/
theorem quotatoneCounterVec1_pos : ∀ i : Fin 5, 0 < quotatoneCounterVec1 i := by
  intro i
  fin_cases i <;> norm_num [quotatoneCounterVec1_def]

/-- `quotatoneCounterVec1` is antitone (nonincreasing). -/
theorem quotatoneCounterVec1_antitone : Antitone quotatoneCounterVec1 := by
  intro i j hij
  fin_cases i <;> fin_cases j <;>
    first | exact absurd hij (by decide) | norm_num [quotatoneCounterVec1_def]

/-- Total population of `quotatoneCounterVec1` is `99991`. -/
theorem totalPop_quotatoneCounterVec1 : totalPop quotatoneCounterVec1 = 99991 := by
  rw [totalPop_def, Fin.sum_univ_five]
  norm_num [quotatoneCounterVec1_def]

/-- Population proportion formula for `quotatoneCounterVec1`. -/
theorem popProp_quotatoneCounterVec1 (i : Fin 5) :
    popProp quotatoneCounterVec1 i = quotatoneCounterVec1 i / 99991 := by
  rw [popProp_def, totalPop_quotatoneCounterVec1]

private lemma popProp_v1_eq (i : Fin 5) :
    popProp quotatoneCounterVec1 i = ![48569, 41012, 8200, 1115, 1095] i / 99991 := by
  rw [popProp_quotatoneCounterVec1, quotatoneCounterVec1_def]

/-- Second five-state counterexample population profile `![57535, 56825, 4027, 3318, 3295]`. -/
def quotatoneCounterVec2 : Fin 5 → ℝ :=
  ![57535, 56825, 4027, 3318, 3295]

/-- Definitional unfolding of `quotatoneCounterVec2`. -/
theorem quotatoneCounterVec2_def :
    quotatoneCounterVec2 = ![57535, 56825, 4027, 3318, 3295] :=
  rfl

/-- All entries of `quotatoneCounterVec2` are positive. -/
theorem quotatoneCounterVec2_pos : ∀ i : Fin 5, 0 < quotatoneCounterVec2 i := by
  intro i
  fin_cases i <;> norm_num [quotatoneCounterVec2_def]

/-- `quotatoneCounterVec2` is antitone (nonincreasing). -/
theorem quotatoneCounterVec2_antitone : Antitone quotatoneCounterVec2 := by
  intro i j hij
  fin_cases i <;> fin_cases j <;>
    first | exact absurd hij (by decide) | norm_num [quotatoneCounterVec2_def]

/-- Total population of `quotatoneCounterVec2` is `125000`. -/
theorem totalPop_quotatoneCounterVec2 : totalPop quotatoneCounterVec2 = 125000 := by
  rw [totalPop_def, Fin.sum_univ_five]
  norm_num [quotatoneCounterVec2_def]

/-- Population proportion formula for `quotatoneCounterVec2`. -/
theorem popProp_quotatoneCounterVec2 (i : Fin 5) :
    popProp quotatoneCounterVec2 i = quotatoneCounterVec2 i / 125000 := by
  rw [popProp_def, totalPop_quotatoneCounterVec2]

private lemma popProp_v2_eq (i : Fin 5) :
    popProp quotatoneCounterVec2 i = ![57535, 56825, 4027, 3318, 3295] i / 125000 := by
  rw [popProp_quotatoneCounterVec2, quotatoneCounterVec2_def]

/-! ### Shared Quotatone Sequence and Priority Helpers -/

/-- If every allocation in `quotatoneMethod f v H` equals `h0`, the method returns `{h0}`. -/
theorem quotatone_eq_singleton_of_forall_eq {f : ℕ → ℝ} (hf : ∀ k, 0 ≤ f k)
    {n : ℕ} (hn : 0 < n) {v : Fin n → ℝ} (hv : ∀ i, 0 < v i) (H : ℕ) (h0 : Fin n → ℕ)
    (huniq : ∀ h ∈ quotatoneMethod f v H, h = h0) :
    quotatoneMethod f v H = {h0} := by
  ext h
  rw [Set.mem_singleton_iff]
  constructor
  · exact huniq h
  · rintro rfl
    obtain ⟨h', hh'⟩ := quotatoneMethod_nonempty (f := f) hn hv hf H
    rwa [← huniq h' hh']

/-- Every quotatone sequence is house monotone. -/
theorem isHouseMonotoneSeq_of_isQuotatoneSeq {f : ℕ → ℝ} {n : ℕ} {v : Fin n → ℝ}
    {seq : ℕ → Fin n → ℕ} (hseq : IsQuotatoneSeq f v seq) : IsHouseMonotoneSeq seq :=
  isHouseMonotoneSeq_of_isEligStepSeq (isEligStepSeq_of_isQuotatoneSeq hseq)

/-- At step `H`, the entries of a quotatone sequence sum to `H`. -/
theorem sum_eq_of_isQuotatoneSeq {f : ℕ → ℝ} {n : ℕ} {v : Fin n → ℝ}
    {seq : ℕ → Fin n → ℕ} (hseq : IsQuotatoneSeq f v seq) (H : ℕ) :
    ∑ i, seq H i = H :=
  quotatoneMethod_sum_eq ((mem_quotatoneMethod_iff f v H (seq H)).mpr ⟨seq, hseq, rfl⟩)

/-- Every stage `seq H` of a quotatone sequence satisfies quota. -/
theorem satisfiesQuota_of_isQuotatoneSeq {f : ℕ → ℝ} {n : ℕ} {v : Fin n → ℝ}
    (hn : 0 < n) (hv : ∀ i, 0 < v i) {seq : ℕ → Fin n → ℕ}
    (hseq : IsQuotatoneSeq f v seq) (H : ℕ) :
    SatisfiesQuotaAlloc v H (seq H) :=
  ((isEligStepSeq_iff_isHouseMonotone_and_satisfiesQuota hn hv seq).mp
    (isEligStepSeq_of_isQuotatoneSeq hseq)).2 H

/-- Lower quota bound `⌊quota v H i⌋₊ ≤ seq H i` for a quotatone sequence. -/
theorem floor_le_of_isQuotatoneSeq {f : ℕ → ℝ} {n : ℕ} {v : Fin n → ℝ}
    (hn : 0 < n) (hv : ∀ i, 0 < v i) {seq : ℕ → Fin n → ℕ}
    (hseq : IsQuotatoneSeq f v seq) (H : ℕ) (i : Fin n) :
    ⌊quota v H i⌋₊ ≤ seq H i := by
  rcases (satisfiesQuotaAlloc_def v H (seq H)).mp
    (satisfiesQuota_of_isQuotatoneSeq hn hv hseq H) i with hfl | hce
  · exact hfl.ge
  · rw [hce]; exact Nat.floor_le_ceil _

/-- Upper quota bound `seq H i ≤ ⌈quota v H i⌉₊` for a quotatone sequence. -/
theorem le_ceil_of_isQuotatoneSeq {f : ℕ → ℝ} {n : ℕ} {v : Fin n → ℝ}
    (hn : 0 < n) (hv : ∀ i, 0 < v i) {seq : ℕ → Fin n → ℕ}
    (hseq : IsQuotatoneSeq f v seq) (H : ℕ) (i : Fin n) :
    seq H i ≤ ⌈quota v H i⌉₊ := by
  rcases (satisfiesQuotaAlloc_def v H (seq H)).mp
    (satisfiesQuota_of_isQuotatoneSeq hn hv hseq H) i with hfl | hce
  · rw [hfl]; exact Nat.floor_le_ceil _
  · exact hce.le

/-- If `seq H j ≥ m + 1` in a quotatone sequence, there is a step `K < H` where state `j`
increments from `m` to `m + 1` as an eligible priority maximizer. -/
theorem exists_step_eq_of_le {f : ℕ → ℝ} {n : ℕ} {v : Fin n → ℝ}
    {seq : ℕ → Fin n → ℕ} (hseq : IsQuotatoneSeq f v seq) {H m : ℕ} {j : Fin n}
    (hle : m + 1 ≤ seq H j) :
    ∃ K < H, seq K j = m ∧ seq (K + 1) j = m + 1 ∧
      j ∈ eligibleSet v K (seq K) ∧
      ∀ r ∈ eligibleSet v K (seq K), v r * f (seq K j) ≤ v j * f (seq K r) := by
  induction H with
  | zero =>
      rw [hseq.1] at hle
      simp at hle
  | succ H ih =>
      by_cases hprev : m + 1 ≤ seq H j
      · obtain ⟨K, hKH, hK⟩ := ih hprev
        exact ⟨K, Nat.lt_succ_of_lt hKH, hK⟩
      · obtain ⟨i₀, hi₀, hmax, hupd⟩ := hseq.2 H
        have hlt : seq H j < seq (H + 1) j := by omega
        have hij : i₀ = j := by
          by_contra hne
          rw [hupd, Function.update_of_ne (Ne.symm hne)] at hlt
          exact lt_irrefl _ hlt
        subst hij
        rw [hupd, Function.update_self] at hle
        have hKj : seq H i₀ = m := by omega
        refine ⟨H, Nat.lt_succ_self H, hKj, ?_, hi₀, hmax⟩
        rw [hupd, Function.update_self, hKj]

/-- If every state `j ≠ i₀` is either ineligible at step `K` or strictly beaten in priority by
some eligible state `m`, then step `K` awards the next seat to `i₀`. -/
theorem step_winner_eq {f : ℕ → ℝ} {n : ℕ} {v : Fin n → ℝ}
    {seq : ℕ → Fin n → ℕ} (hseq : IsQuotatoneSeq f v seq) {K : ℕ} {i₀ : Fin n}
    (hne : ∀ j : Fin n, j ≠ i₀ →
      j ∉ eligibleSet v K (seq K) ∨
      ∃ m ∈ eligibleSet v K (seq K), v j * f (seq K m) < v m * f (seq K j)) :
    seq (K + 1) = Function.update (seq K) i₀ (seq K i₀ + 1) := by
  obtain ⟨i, hi, hmax, hupd⟩ := hseq.2 K
  have hii₀ : i = i₀ := by
    by_contra hne_i
    rcases hne i hne_i with hnot | ⟨m, hm, hlt⟩
    · exact hnot hi
    · exact absurd (hmax m hm) (not_le_of_gt hlt)
  rwa [hii₀] at hupd

/-- When `lowerEligibleSet v K h ≠ Finset.univ`, extracts the witnessing minimal lookahead horizon
`Nat.find h_ex` together with its ceiling bound. -/
theorem exists_alphaMin_le_ceil_of_lowerEligibleSet_ne_univ {n : ℕ} {v : Fin n → ℝ}
    {K : ℕ} {h : Fin n → ℕ} (hn : 0 < n) (hv : ∀ i, 0 < v i) (hsum : ∑ i, h i = K)
    (hne : lowerEligibleSet v K h ≠ Finset.univ) :
    ∃ h_ex : ∃ α : ℕ, 1 ≤ α ∧ α ≤ lowerDeficitSum v K α h,
      lowerEligibleSet v K h = lowerLookaheadSet v K (Nat.find h_ex) h ∧
      1 ≤ Nat.find h_ex ∧ Nat.find h_ex ≤ lowerDeficitSum v K (Nat.find h_ex) h ∧
      lowerLookaheadSet v K (Nat.find h_ex) h ≠ Finset.univ ∧
      ∃ m : Fin n, Nat.find h_ex ≤ ⌈((h m : ℝ) - quota v K m) / popProp v m⌉₊ := by
  obtain ⟨h_ex, hlook_ne⟩ := (lowerEligibleSet_ne_univ_iff v K h).mp hne
  have hspec := Nat.find_spec h_ex
  have hceil := alphaMin_le_max_ceil_of_lowerEligibleSet_ne_univ hn hv hsum h_ex hlook_ne
  exact ⟨h_ex, lowerEligibleSet_eq_of_exists h_ex, hspec.1, hspec.2, hlook_ne, hceil⟩

/-- When `h i ≤ quota v K i`, the lookahead ceiling `⌈(h i - quota v K i) / popProp v i⌉₊` is
`0`. -/
theorem ceil_sub_quota_div_eq_zero_of_le {n : ℕ} {v : Fin n → ℝ}
    (hv : ∀ i, 0 < v i) {K : ℕ} {h : Fin n → ℕ} {i : Fin n}
    (hle : (h i : ℝ) ≤ quota v K i) :
    ⌈((h i : ℝ) - quota v K i) / popProp v i⌉₊ = 0 :=
  Nat.ceil_eq_zero.mpr (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hle) (popProp_pos hv i).le)

/-- Upper-quota satisfaction `h i ≤ ⌈quota v K i⌉₊` bounds `(h i - quota v K i) / popProp v i`
strictly below `1 / popProp v i`. -/
theorem ceil_sub_quota_div_lt_inv_popProp {n : ℕ} {v : Fin n → ℝ}
    (hv : ∀ i, 0 < v i) {K : ℕ} {h : Fin n → ℕ} {i : Fin n}
    (hle : h i ≤ ⌈quota v K i⌉₊) :
    ((h i : ℝ) - quota v K i) / popProp v i < 1 / popProp v i := by
  refine div_lt_div_of_pos_right ?_ (popProp_pos hv i)
  have h1 : (h i : ℝ) ≤ (⌈quota v K i⌉₊ : ℝ) := Nat.cast_le.mpr hle
  have h2 : (⌈quota v K i⌉₊ : ℝ) < quota v K i + 1 := Nat.ceil_lt_add_one (quota_nonneg hv K i)
  linarith

/-- Convexity of affine priority comparisons: if `vi * (a + s) < vj * (b + s)` holds at both
endpoints of `Set.Icc s₀ s₁`, it holds throughout `Set.Icc s₀ s₁`. -/
theorem stationary_priority_lt_of_endpoints {vi vj : ℝ} {a b : ℕ} {s₀ s₁ s : ℝ}
    (hs₀₁ : s₀ < s₁) (hs : s ∈ Set.Icc s₀ s₁)
    (h0 : vi * ((a : ℝ) + s₀) < vj * ((b : ℝ) + s₀))
    (h1 : vi * ((a : ℝ) + s₁) < vj * ((b : ℝ) + s₁)) :
    vi * stationaryRule s a < vj * stationaryRule s b := by
  rw [stationaryRule_def, stationaryRule_def]
  have hden : 0 < s₁ - s₀ := sub_pos.mpr hs₀₁
  have hcomb :
      0 < (s₁ - s) * (vj * ((b : ℝ) + s₀) - vi * ((a : ℝ) + s₀)) +
        (s - s₀) * (vj * ((b : ℝ) + s₁) - vi * ((a : ℝ) + s₁)) := by
    rcases eq_or_lt_of_le hs.1 with rfl | hgt
    · rw [sub_self, zero_mul, add_zero]
      exact mul_pos hden (sub_pos.mpr h0)
    · have h1pos : 0 < (s - s₀) * (vj * ((b : ℝ) + s₁) - vi * ((a : ℝ) + s₁)) :=
        mul_pos (sub_pos.mpr hgt) (sub_pos.mpr h1)
      have h0nonneg : 0 ≤ (s₁ - s) * (vj * ((b : ℝ) + s₀) - vi * ((a : ℝ) + s₀)) :=
        mul_nonneg (sub_nonneg.mpr hs.2) (sub_pos.mpr h0).le
      linarith
  have hid :
      (s₁ - s) * (vj * ((b : ℝ) + s₀) - vi * ((a : ℝ) + s₀)) +
          (s - s₀) * (vj * ((b : ℝ) + s₁) - vi * ((a : ℝ) + s₁)) =
        (s₁ - s₀) * (vj * ((b : ℝ) + s) - vi * ((a : ℝ) + s)) := by
    ring
  rw [hid] at hcomb
  have hpos : 0 < vj * ((b : ℝ) + s) - vi * ((a : ℝ) + s) :=
    pos_of_mul_pos_right hcomb hden.le
  linarith

/-- Squared priority comparison criterion for `hillHuntingtonRule`. -/
theorem hh_priority_lt {vi vj : ℝ} {a b : ℕ} (hvi : 0 ≤ vi) (hvj : 0 ≤ vj)
    (hsq : vi ^ 2 * ((a : ℝ) * ((a : ℝ) + 1)) < vj ^ 2 * ((b : ℝ) * ((b : ℝ) + 1))) :
    vi * hillHuntingtonRule a < vj * hillHuntingtonRule b := by
  rw [hillHuntingtonRule_def, hillHuntingtonRule_def, ← Real.sqrt_sq hvi, ← Real.sqrt_sq hvj,
    ← Real.sqrt_mul (sq_nonneg vi), ← Real.sqrt_mul (sq_nonneg vj)]
  exact Real.sqrt_lt_sqrt (by positivity) hsq

/-- Every rule in the `limit2` family (`stationaryRule s` for `s ∈ [0, 1 / 2]` or
`hillHuntingtonRule`) takes nonnegative values. -/
theorem limit2Rule_nonneg {f : ℕ → ℝ}
    (hf : (∃ s ∈ Set.Icc (0 : ℝ) (1 / 2), f = stationaryRule s) ∨ f = hillHuntingtonRule) :
    ∀ k : ℕ, 0 ≤ f k := by
  rcases hf with ⟨s, hs, rfl⟩ | rfl
  · exact fun k ↦ le_trans (Nat.cast_nonneg k)
      ((isRoundingRule_stationaryRule ⟨hs.1, hs.2.trans (by norm_num)⟩).1 k).1
  · exact fun k ↦ le_trans (Nat.cast_nonneg k) (isRoundingRule_hillHuntingtonRule.1 k).1

/-- Every rule in the `limit2` family is monotone on `ℕ`. -/
theorem limit2Rule_mono {f : ℕ → ℝ}
    (hf : (∃ s ∈ Set.Icc (0 : ℝ) (1 / 2), f = stationaryRule s) ∨ f = hillHuntingtonRule) :
    Monotone f := by
  intro a b hab
  rcases hf with ⟨s, _, rfl⟩ | rfl
  · rw [stationaryRule_def, stationaryRule_def]
    exact add_le_add_left (Nat.cast_le.mpr hab) s
  · rw [hillHuntingtonRule_def, hillHuntingtonRule_def]
    refine Real.sqrt_le_sqrt ?_
    have habR : (a : ℝ) ≤ (b : ℝ) := Nat.cast_le.mpr hab
    nlinarith

/-- Every rule in the `limit2` family is strictly positive at arguments `k ≥ 1`. -/
theorem limit2Rule_pos_of_pos {f : ℕ → ℝ}
    (hf : (∃ s ∈ Set.Icc (0 : ℝ) (1 / 2), f = stationaryRule s) ∨ f = hillHuntingtonRule)
    {k : ℕ} (hk : 1 ≤ k) : 0 < f k := by
  have hkR : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  rcases hf with ⟨s, hs, rfl⟩ | rfl
  · rw [stationaryRule_def]; linarith [hs.1]
  · rw [hillHuntingtonRule_def]; positivity

/-- Unified priority inequality across `stationaryRule s` (`s ∈ [0, 1 / 2]`) and
`hillHuntingtonRule`. -/
theorem limit2Rule_priority_lt {f : ℕ → ℝ}
    (hf : (∃ s ∈ Set.Icc (0 : ℝ) (1 / 2), f = stationaryRule s) ∨ f = hillHuntingtonRule)
    {vi vj : ℝ} (hvi : 0 ≤ vi) (hvj : 0 ≤ vj) {a b : ℕ}
    (hs0 : vi * (a : ℝ) < vj * (b : ℝ))
    (hsHalf : vi * ((a : ℝ) + 1 / 2) < vj * ((b : ℝ) + 1 / 2))
    (hhh : vi ^ 2 * ((a : ℝ) * ((a : ℝ) + 1)) < vj ^ 2 * ((b : ℝ) * ((b : ℝ) + 1))) :
    vi * f a < vj * f b := by
  rcases hf with ⟨s, hs, rfl⟩ | rfl
  · exact stationary_priority_lt_of_endpoints (by norm_num) hs (by simpa using hs0) hsHalf
  · exact hh_priority_lt hvi hvj hhh

/-- For a monotone rounding rule positive on `k ≥ 1`, a larger state `i` (`v j < v i`) reaches
every positive seat count `m + 1` (`m ≥ 1`) no later than state `j`. -/
theorem seq_le_of_pop_lt {f : ℕ → ℝ} {n : ℕ} {v : Fin n → ℝ}
    (hn : 0 < n) (hv : ∀ i, 0 < v i) (hmono : Monotone f) (hfpos : ∀ k, 1 ≤ k → 0 < f k)
    {seq : ℕ → Fin n → ℕ} (hseq : IsQuotatoneSeq f v seq) {i j : Fin n} (hvji : v j < v i)
    {H m : ℕ} (hm : 1 ≤ m) (hle : m + 1 ≤ seq H j) :
    m + 1 ≤ seq H i := by
  obtain ⟨K, hKH, hKj, hK1j, hj_elig, hmax⟩ := exists_step_eq_of_le hseq hle
  have hceil_j : m + 1 ≤ ⌈quota v (K + 1) j⌉₊ := by
    calc
      m + 1 = seq (K + 1) j := hK1j.symm
      _ ≤ ⌈quota v (K + 1) j⌉₊ := le_ceil_of_isQuotatoneSeq hn hv hseq (K + 1) j
  have hlt_qj : (m : ℝ) < quota v (K + 1) j := Nat.lt_ceil.mp hceil_j
  have hpi_gt : popProp v j < popProp v i := by
    rw [popProp_def, popProp_def]
    exact div_lt_div_of_pos_right hvji (totalPop_pos hn hv)
  have hlt_qi : (m : ℝ) < quota v (K + 1) i := by
    have hK1 : (0 : ℝ) < ((K + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos K)
    rw [quota_def] at hlt_qj
    rw [quota_def]
    exact hlt_qj.trans (mul_lt_mul_of_pos_left hpi_gt hK1)
  have hKi : m + 1 ≤ seq K i := by
    by_contra hno
    have hle_m : seq K i ≤ m := by omega
    have hiU : i ∈ upperEligibleSet v K (seq K) := by
      rw [mem_upperEligibleSet_iff]
      have hcast : (seq K i : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr hle_m
      rw [quota_def] at hlt_qi
      push_cast at hlt_qi
      exact lt_of_le_of_lt hcast hlt_qi
    have hiL : i ∈ lowerEligibleSet v K (seq K) := by
      rw [mem_lowerEligibleSet_iff]
      intro h_ex
      have hjL := (mem_eligibleSet_iff v K (seq K) j).mp hj_elig |>.1
      rw [mem_lowerEligibleSet_iff] at hjL
      have hjL' := hjL h_ex
      rw [mem_lowerLookaheadSet_iff] at hjL' ⊢
      have hmul :
          ((K : ℝ) + (Nat.find h_ex : ℝ)) * popProp v j ≤
            ((K : ℝ) + (Nat.find h_ex : ℝ)) * popProp v i :=
        mul_le_mul_of_nonneg_left hpi_gt.le (by positivity)
      have hfl : m + 1 ≤ ⌊((K : ℝ) + (Nat.find h_ex : ℝ)) * popProp v i⌋₊ :=
        le_trans (by omega) (le_trans hjL' (Nat.floor_mono hmul))
      omega
    have hi_elig : i ∈ eligibleSet v K (seq K) :=
      (mem_eligibleSet_iff v K (seq K) i).mpr ⟨hiL, hiU⟩
    have hpri := hmax i hi_elig
    have hf_le : f (seq K i) ≤ f m := hmono hle_m
    have hfm : 0 < f m := hfpos m hm
    have hstrict : v j * f (seq K i) < v i * f (seq K j) := by
      rw [hKj]
      exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left hf_le (hv j).le)
        (mul_lt_mul_of_pos_right hvji hfm)
    linarith
  exact le_trans hKi (mono_of_isHouseMonotoneSeq (isHouseMonotoneSeq_of_isQuotatoneSeq hseq)
    hKH.le i)

/-! ### Stationary Quotatone Lower Bounds and Counterexample 1 -/

/-- For `s ∈ [1 / 2, 1]` and `quotatoneCounterVec1`, states 3 and 4 (0-indexed) receive `0` seats
for every house size `H ≤ 36`. -/
theorem limit1_stationary {s : ℝ} (hs : s ∈ Set.Icc (1 / 2 : ℝ) 1)
    {H : ℕ} (hH : H ≤ 36) {h : Fin 5 → ℕ}
    (hh : h ∈ quotatoneMethod (stationaryRule s) ![48569, 41012, 8200, 1115, 1095] H) :
    h 3 = 0 ∧ h 4 = 0 := by
  rw [← quotatoneCounterVec1_def, mem_quotatoneMethod_iff] at hh
  obtain ⟨seq, hseq, rfl⟩ := hh
  have hv := quotatoneCounterVec1_pos
  suffices hforall : ∀ K : ℕ, K ≤ 36 → seq K 3 = 0 ∧ seq K 4 = 0 from hforall H hH
  intro K hK
  induction K with
  | zero =>
      rw [hseq.1]
      simp
  | succ K ih =>
      have hK35 : K ≤ 35 := by omega
      obtain ⟨hK3, hK4⟩ := ih (by omega)
      by_contra hnot
      obtain ⟨i, hi_elig, hmax, hupd⟩ := hseq.2 K
      have hi34 : i = 3 ∨ i = 4 := by
        by_contra hne
        have hne3 : (3 : Fin 5) ≠ i := fun heq ↦ hne (Or.inl heq.symm)
        have hne4 : (4 : Fin 5) ≠ i := fun heq ↦ hne (Or.inr heq.symm)
        have h3eq : seq (K + 1) 3 = 0 := by rw [hupd, Function.update_of_ne hne3, hK3]
        have h4eq : seq (K + 1) 4 = 0 := by rw [hupd, Function.update_of_ne hne4, hK4]
        exact hnot ⟨h3eq, h4eq⟩
      have hKi_zero : seq K i = 0 := by
        rcases hi34 with rfl | rfl <;> assumption
      have hceil0 : seq K 0 ≤ 18 := by
        refine le_trans (le_ceil_of_isQuotatoneSeq (by decide) hv hseq K 0) (Nat.ceil_le.mpr ?_)
        rw [quota_def, popProp_v1_eq]
        have hKR : (K : ℝ) ≤ 35 := by exact_mod_cast hK35
        norm_num
        linarith
      have hceil1 : seq K 1 ≤ 15 := by
        refine le_trans (le_ceil_of_isQuotatoneSeq (by decide) hv hseq K 1) (Nat.ceil_le.mpr ?_)
        rw [quota_def, popProp_v1_eq]
        have hKR : (K : ℝ) ≤ 35 := by exact_mod_cast hK35
        norm_num
        linarith
      have hceil2 : seq K 2 ≤ 3 := by
        refine le_trans (le_ceil_of_isQuotatoneSeq (by decide) hv hseq K 2) (Nat.ceil_le.mpr ?_)
        rw [quota_def, popProp_v1_eq]
        have hKR : (K : ℝ) ≤ 35 := by exact_mod_cast hK35
        norm_num
        linarith
      have hvi_le : quotatoneCounterVec1 i ≤ 1115 := by
        rcases hi34 with rfl | rfl <;> norm_num [quotatoneCounterVec1_def]
      have hnot_elig012 : ∀ j : Fin 5, j = 0 ∨ j = 1 ∨ j = 2 →
          j ∉ eligibleSet quotatoneCounterVec1 K (seq K) := by
        intro j hj hj_elig
        have hpri := hmax j hj_elig
        have hlt : quotatoneCounterVec1 i * stationaryRule s (seq K j) <
            quotatoneCounterVec1 j * stationaryRule s (seq K i) := by
          rw [hKi_zero]
          have hs_half : (1 / 2 : ℝ) ≤ s := hs.1
          rcases hj with rfl | rfl | rfl
          · have hj0 : (seq K 0 : ℝ) ≤ 18 := by exact_mod_cast hceil0
            have hv0 : quotatoneCounterVec1 0 = 48569 := by norm_num [quotatoneCounterVec1_def]
            rw [stationaryRule_def, stationaryRule_def, hv0]
            have h0nonneg : (0 : ℝ) ≤ (seq K 0 : ℝ) + s := by linarith
            nlinarith
          · have hj1 : (seq K 1 : ℝ) ≤ 15 := by exact_mod_cast hceil1
            have hv1 : quotatoneCounterVec1 1 = 41012 := by norm_num [quotatoneCounterVec1_def]
            rw [stationaryRule_def, stationaryRule_def, hv1]
            have h1nonneg : (0 : ℝ) ≤ (seq K 1 : ℝ) + s := by linarith
            nlinarith
          · have hj2 : (seq K 2 : ℝ) ≤ 3 := by exact_mod_cast hceil2
            have hv2 : quotatoneCounterVec1 2 = 8200 := by norm_num [quotatoneCounterVec1_def]
            rw [stationaryRule_def, stationaryRule_def, hv2]
            have h2nonneg : (0 : ℝ) ≤ (seq K 2 : ℝ) + s := by linarith
            nlinarith
        linarith
      have hexU : ∃ j : Fin 5, (j = 0 ∨ j = 1 ∨ j = 2) ∧
          j ∈ upperEligibleSet quotatoneCounterVec1 K (seq K) := by
        by_contra hnoU
        push Not at hnoU
        have hge0 : ((K : ℝ) + 1) * popProp quotatoneCounterVec1 0 ≤ (seq K 0 : ℝ) := by
          have h := hnoU 0 (Or.inl rfl)
          rw [mem_upperEligibleSet_iff] at h
          exact le_of_not_gt h
        have hge1 : ((K : ℝ) + 1) * popProp quotatoneCounterVec1 1 ≤ (seq K 1 : ℝ) := by
          have h := hnoU 1 (Or.inr (Or.inl rfl))
          rw [mem_upperEligibleSet_iff] at h
          exact le_of_not_gt h
        have hge2 : ((K : ℝ) + 1) * popProp quotatoneCounterVec1 2 ≤ (seq K 2 : ℝ) := by
          have h := hnoU 2 (Or.inr (Or.inr rfl))
          rw [mem_upperEligibleSet_iff] at h
          exact le_of_not_gt h
        have hsum_K : seq K 0 + seq K 1 + seq K 2 = K := by
          have hsum := sum_eq_of_isQuotatoneSeq hseq K
          rw [Fin.sum_univ_five, hK3, hK4] at hsum
          omega
        have hsum_KR : (seq K 0 : ℝ) + (seq K 1 : ℝ) + (seq K 2 : ℝ) = (K : ℝ) := by
          exact_mod_cast hsum_K
        have hp012 : popProp quotatoneCounterVec1 0 + popProp quotatoneCounterVec1 1 +
            popProp quotatoneCounterVec1 2 = 97781 / 99991 := by
          simp only [popProp_v1_eq]
          norm_num
        have hKR : (K : ℝ) ≤ 35 := by exact_mod_cast hK35
        nlinarith
      obtain ⟨j, hj012, hjU⟩ := hexU
      have hj_notL : j ∉ lowerEligibleSet quotatoneCounterVec1 K (seq K) := by
        intro hjL
        exact hnot_elig012 j hj012 ((mem_eligibleSet_iff _ _ _ _).mpr ⟨hjL, hjU⟩)
      have hL_ne : lowerEligibleSet quotatoneCounterVec1 K (seq K) ≠ Finset.univ := by
        intro huniv
        rw [huniv] at hj_notL
        exact hj_notL (Finset.mem_univ j)
      obtain ⟨h_ex, hLeq, hα1, _, _, m, hm_le⟩ :=
        exists_alphaMin_le_ceil_of_lowerEligibleSet_ne_univ (by decide) hv
          (sum_eq_of_isQuotatoneSeq hseq K) hL_ne
      have hα_le13 : Nat.find h_ex ≤ 13 := by
        have hm012 : m = 0 ∨ m = 1 ∨ m = 2 := by
          fin_cases m <;> simp only [Fin.isValue] at hm_le ⊢
          · exact Or.inl rfl
          · exact Or.inr (Or.inl rfl)
          · exact Or.inr (Or.inr rfl)
          · have hle3 : ((seq K 3 : ℕ) : ℝ) ≤ quota quotatoneCounterVec1 K 3 := by
              rw [hK3, Nat.cast_zero]; exact quota_nonneg hv K 3
            have hz := ceil_sub_quota_div_eq_zero_of_le hv hle3
            exact absurd (hm_le.trans_eq hz) (by omega)
          · have hle4 : ((seq K 4 : ℕ) : ℝ) ≤ quota quotatoneCounterVec1 K 4 := by
              rw [hK4, Nat.cast_zero]; exact quota_nonneg hv K 4
            have hz := ceil_sub_quota_div_eq_zero_of_le hv hle4
            exact absurd (hm_le.trans_eq hz) (by omega)
        have hlt13 : ((seq K m : ℝ) - quota quotatoneCounterVec1 K m) /
            popProp quotatoneCounterVec1 m < 13 := by
          have h1 := ceil_sub_quota_div_lt_inv_popProp hv
            (le_ceil_of_isQuotatoneSeq (by decide) hv hseq K m)
          have h2 : 1 / popProp quotatoneCounterVec1 m < 13 := by
            rcases hm012 with rfl | rfl | rfl <;>
              · rw [popProp_v1_eq]; norm_num
          exact h1.trans h2
        exact le_trans hm_le (Nat.ceil_le.mpr hlt13.le)
      have hiL : i ∈ lowerLookaheadSet quotatoneCounterVec1 K (Nat.find h_ex) (seq K) := by
        have hiL0 := (mem_eligibleSet_iff _ _ _ _).mp hi_elig |>.1
        rwa [hLeq] at hiL0
      rw [mem_lowerLookaheadSet_iff, hKi_zero] at hiL
      have hlt_one : ((K : ℝ) + (Nat.find h_ex : ℝ)) * popProp quotatoneCounterVec1 i < 1 := by
        have hKα : (K : ℝ) + (Nat.find h_ex : ℝ) ≤ 48 := by
          have : K + Nat.find h_ex ≤ 48 := by omega
          exact_mod_cast this
        have hpi_le : popProp quotatoneCounterVec1 i ≤ 1115 / 99991 := by
          rw [popProp_quotatoneCounterVec1]
          exact div_le_div_of_nonneg_right hvi_le (by norm_num)
        nlinarith [popProp_pos hv i]
      have hfl0 : ⌊((K : ℝ) + (Nat.find h_ex : ℝ)) * popProp quotatoneCounterVec1 i⌋₊ = 0 :=
        Nat.floor_eq_zero.mpr hlt_one
      omega

/-- Erratum verification: for `quotatoneCounterVec1`, `⌈36 * popProp v 1⌉₊ = 15`, whereas at
`h₂ = 18` and `s = 1 / 2` the priority inequality `p₂ / (h₂ + s) > p₄ / s` reverses. -/
theorem paperLimit1_bound_insufficient :
    ⌈36 * popProp ![48569, 41012, 8200, 1115, 1095] 1⌉₊ = 15 ∧
      popProp ![48569, 41012, 8200, 1115, 1095] 1 / ((18 : ℝ) + 1 / 2) <
        popProp ![48569, 41012, 8200, 1115, 1095] 3 / (1 / 2) := by
  rw [← quotatoneCounterVec1_def]
  constructor
  · rw [Nat.ceil_eq_iff (by decide), popProp_v1_eq]
    norm_num
  · simp only [popProp_v1_eq]
    norm_num

private lemma lowerEligibleSet_eq_univ_of_bounds_v1 {K : ℕ} {h : Fin 5 → ℕ}
    (hK_lo : 24 ≤ K) (hK_hi : K ≤ 39) (hsum : ∑ i, h i = K) (hsmall : h 3 = 0 ∧ h 4 = 0)
    (hsat : SatisfiesQuotaAlloc quotatoneCounterVec1 K h)
    (hstep1 : ∀ i : Fin 5, ⌊((K : ℝ) + 1) * popProp quotatoneCounterVec1 i⌋₊ ≤ h i)
    (h2 : (K ≤ 38 → (h 2 : ℝ) ≤ ((K : ℝ) + 2) * popProp quotatoneCounterVec1 2) ∧ h 2 ≤ 4) :
    lowerEligibleSet quotatoneCounterVec1 K h = Finset.univ := by
  have hv := quotatoneCounterVec1_pos
  by_contra hne
  obtain ⟨h_ex, _, hα1, hα_le, _, m, hm_le⟩ :=
    exists_alphaMin_le_ceil_of_lowerEligibleSet_ne_univ (by decide) hv hsum hne
  let α := Nat.find h_ex
  have hα_le' : α ≤ lowerDeficitSum quotatoneCounterVec1 K α h := hα_le
  have hα_le13 : α ≤ 13 := by
    have hm012 : m = 0 ∨ m = 1 ∨ m = 2 := by
      fin_cases m <;> simp only [Fin.isValue] at hm_le ⊢
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr rfl)
      · have hle3 : ((h 3 : ℕ) : ℝ) ≤ quota quotatoneCounterVec1 K 3 := by
          rw [hsmall.1, Nat.cast_zero]; exact quota_nonneg hv K 3
        have hz := ceil_sub_quota_div_eq_zero_of_le hv hle3
        exact absurd (hm_le.trans_eq hz) (by omega)
      · have hle4 : ((h 4 : ℕ) : ℝ) ≤ quota quotatoneCounterVec1 K 4 := by
          rw [hsmall.2, Nat.cast_zero]; exact quota_nonneg hv K 4
        have hz := ceil_sub_quota_div_eq_zero_of_le hv hle4
        exact absurd (hm_le.trans_eq hz) (by omega)
    have hm_ceil : h m ≤ ⌈quota quotatoneCounterVec1 K m⌉₊ := by
      rcases (satisfiesQuotaAlloc_def _ _ _).mp hsat m with hfl | hce
      · rw [hfl]; exact Nat.floor_le_ceil _
      · exact hce.le
    have hlt13 : ((h m : ℝ) - quota quotatoneCounterVec1 K m) /
        popProp quotatoneCounterVec1 m < 13 := by
      have h1 := ceil_sub_quota_div_lt_inv_popProp hv hm_ceil
      have h2' : 1 / popProp quotatoneCounterVec1 m < 13 := by
        rcases hm012 with rfl | rfl | rfl <;>
          · rw [popProp_v1_eq]; norm_num
      exact h1.trans h2'
    exact le_trans hm_le (Nat.ceil_le.mpr hlt13.le)
  have hdef_lt : lowerDeficitSum quotatoneCounterVec1 K α h < α := by
    by_cases hα_eq1 : α = 1
    · rw [hα_eq1, lowerDeficitSum_eq_sum_univ]
      have hsum0 : ∑ i : Fin 5, (⌊((K : ℝ) + (1 : ℕ)) * popProp quotatoneCounterVec1 i⌋₊ - h i) =
          0 := by
        refine Finset.sum_eq_zero fun i _ ↦ ?_
        have hi := hstep1 i
        push_cast
        omega
      rw [hsum0]
      omega
    · have hα2 : 2 ≤ α := by omega
      have hKα : K + α ≤ 52 := by omega
      let L := lowerLookaheadSet quotatoneCounterVec1 K α h
      have h3not : (3 : Fin 5) ∉ L := by
        rw [mem_lowerLookaheadSet_iff]
        have hlt : ((K : ℝ) + (α : ℝ)) * popProp quotatoneCounterVec1 3 < 1 := by
          have hR : (K : ℝ) + (α : ℝ) ≤ 52 := by exact_mod_cast hKα
          rw [popProp_v1_eq]; norm_num at *; linarith
        rw [Nat.floor_eq_zero.mpr hlt]
        omega
      have h4not : (4 : Fin 5) ∉ L := by
        rw [mem_lowerLookaheadSet_iff]
        have hlt : ((K : ℝ) + (α : ℝ)) * popProp quotatoneCounterVec1 4 < 1 := by
          have hR : (K : ℝ) + (α : ℝ) ≤ 52 := by exact_mod_cast hKα
          rw [popProp_v1_eq]; norm_num at *; linarith
        rw [Nat.floor_eq_zero.mpr hlt]
        omega
      by_cases h01 : (0 : Fin 5) ∈ L ∨ (1 : Fin 5) ∈ L
      · have hdefR : ((lowerDeficitSum quotatoneCounterVec1 K α h : ℕ) : ℝ) ≤
            ∑ i ∈ L, (((K : ℝ) + (α : ℝ)) * popProp quotatoneCounterVec1 i - (h i : ℝ)) := by
          rw [lowerDeficitSum_def]
          push_cast
          refine Finset.sum_le_sum fun i hi ↦ ?_
          have hi' := (mem_lowerLookaheadSet_iff _ _ _ _ _).mp hi
          rw [Nat.cast_sub (by omega)]
          have hfl : (⌊((K : ℝ) + (α : ℝ)) * popProp quotatoneCounterVec1 i⌋₊ : ℝ) ≤
              ((K : ℝ) + (α : ℝ)) * popProp quotatoneCounterVec1 i :=
            Nat.floor_le (mul_nonneg (by positivity) (popProp_pos hv i).le)
          linarith
        have htot :
            ∑ i : Fin 5, (((K : ℝ) + (α : ℝ)) * popProp quotatoneCounterVec1 i - (h i : ℝ)) =
              (α : ℝ) := by
          rw [Finset.sum_sub_distrib, ← Finset.mul_sum, sum_popProp (by decide) hv, mul_one]
          have hsumR : ∑ i : Fin 5, (h i : ℝ) = (K : ℝ) := by exact_mod_cast hsum
          rw [hsumR]
          ring
        have hsdiff :
            ∑ i ∈ L, (((K : ℝ) + (α : ℝ)) * popProp quotatoneCounterVec1 i - (h i : ℝ)) +
              ∑ i ∈ Finset.univ \ L,
                (((K : ℝ) + (α : ℝ)) * popProp quotatoneCounterVec1 i - (h i : ℝ)) =
              (α : ℝ) := by
          rw [add_comm, Finset.sum_sdiff (Finset.subset_univ L), htot]
        have hrem_eq :
            ∑ i ∈ Finset.univ \ L,
              (((K : ℝ) + (α : ℝ)) * popProp quotatoneCounterVec1 i - (h i : ℝ)) =
            ∑ i : Fin 5, (if i ∈ L then 0 else
              ((K : ℝ) + (α : ℝ)) * popProp quotatoneCounterVec1 i - (h i : ℝ)) := by
          rw [Finset.sum_ite]
          simp [Finset.sdiff_eq_filter]
        have hceil_bound : ∀ i : Fin 5, (h i : ℝ) < quota quotatoneCounterVec1 K i + 1 := by
          intro i
          have hm_ceil : h i ≤ ⌈quota quotatoneCounterVec1 K i⌉₊ := by
            rcases (satisfiesQuotaAlloc_def _ _ _).mp hsat i with hfl | hce
            · rw [hfl]; exact Nat.floor_le_ceil _
            · exact hce.le
          exact lt_of_le_of_lt (Nat.cast_le.mpr hm_ceil)
            (Nat.ceil_lt_add_one (quota_nonneg hv K i))
        have hαR : (2 : ℝ) ≤ (α : ℝ) := by exact_mod_cast hα2
        have hKR_lo : (24 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK_lo
        have h0bound : (0 : Fin 5) ∉ L →
            (α : ℝ) * (48569 / 99991) - 1 ≤
              ((K : ℝ) + (α : ℝ)) * popProp quotatoneCounterVec1 0 - (h 0 : ℝ) := by
          intro _
          have h0 := hceil_bound 0
          rw [quota_def, popProp_v1_eq] at h0
          rw [popProp_v1_eq]
          norm_num at h0 ⊢
          linarith
        have h1bound : (1 : Fin 5) ∉ L →
            (α : ℝ) * (41012 / 99991) - 1 ≤
              ((K : ℝ) + (α : ℝ)) * popProp quotatoneCounterVec1 1 - (h 1 : ℝ) := by
          intro _
          have h1 := hceil_bound 1
          rw [quota_def, popProp_v1_eq] at h1
          rw [popProp_v1_eq]
          norm_num at h1 ⊢
          linarith
        have h34_val :
            ((K : ℝ) + (α : ℝ)) * popProp quotatoneCounterVec1 3 - (h 3 : ℝ) +
              (((K : ℝ) + (α : ℝ)) * popProp quotatoneCounterVec1 4 - (h 4 : ℝ)) =
            ((K : ℝ) + (α : ℝ)) * (2210 / 99991) := by
          rw [hsmall.1, hsmall.2, popProp_v1_eq, popProp_v1_eq]
          norm_num
          ring
        have h01_lb : -(1 - 2 * (41012 / 99991 : ℝ)) ≤
            (if (0 : Fin 5) ∈ L then 0 else
              ((K : ℝ) + (α : ℝ)) * popProp quotatoneCounterVec1 0 - (h 0 : ℝ)) +
            (if (1 : Fin 5) ∈ L then 0 else
              ((K : ℝ) + (α : ℝ)) * popProp quotatoneCounterVec1 1 - (h 1 : ℝ)) := by
          rcases h01 with h0in | h1in
          · rw [ite_eq_left_iff.mpr fun h ↦ absurd h0in h, zero_add]
            by_cases h1in : (1 : Fin 5) ∈ L
            · rw [ite_eq_left_iff.mpr fun h ↦ absurd h1in h]; norm_num
            · rw [ite_eq_right_iff.mpr fun h ↦ absurd h h1in]
              have h1 := h1bound h1in
              linarith
          · rw [ite_eq_left_iff.mpr fun h ↦ absurd h1in h, add_zero]
            by_cases h0in : (0 : Fin 5) ∈ L
            · rw [ite_eq_left_iff.mpr fun h ↦ absurd h0in h]; norm_num
            · rw [ite_eq_right_iff.mpr fun h ↦ absurd h h0in]
              have h0 := h0bound h0in
              linarith
        have hrem_pos : 0 < ∑ i ∈ Finset.univ \ L,
            (((K : ℝ) + (α : ℝ)) * popProp quotatoneCounterVec1 i - (h i : ℝ)) := by
          rw [hrem_eq, Fin.sum_univ_five,
            ite_eq_right_iff.mpr fun h ↦ absurd h h3not,
            ite_eq_right_iff.mpr fun h ↦ absurd h h4not]
          by_cases hK38 : K ≤ 38
          · have h2_lb : 0 ≤ (if (2 : Fin 5) ∈ L then 0 else
                ((K : ℝ) + (α : ℝ)) * popProp quotatoneCounterVec1 2 - (h 2 : ℝ)) := by
              by_cases h2L : (2 : Fin 5) ∈ L
              · rw [ite_eq_left_iff.mpr fun h ↦ absurd h2L h]
              · rw [ite_eq_right_iff.mpr fun h ↦ absurd h h2L]
                have := h2.1 hK38
                have hp2 : 0 ≤ popProp quotatoneCounterVec1 2 := (popProp_pos hv 2).le
                nlinarith
            linarith
          · have hK39 : K = 39 := by omega
            have hKR39 : (K : ℝ) = 39 := by exact_mod_cast hK39
            have h41 : (41 : ℝ) ≤ 39 + (α : ℝ) := by linarith
            have h2_lb : 41 * (8200 / 99991 : ℝ) - 4 ≤ (if (2 : Fin 5) ∈ L then 0 else
                ((K : ℝ) + (α : ℝ)) * popProp quotatoneCounterVec1 2 - (h 2 : ℝ)) := by
              by_cases h2L : (2 : Fin 5) ∈ L
              · rw [ite_eq_left_iff.mpr fun h ↦ absurd h2L h]
                norm_num
              · rw [ite_eq_right_iff.mpr fun h ↦ absurd h h2L, popProp_v1_eq, hKR39]
                have h2R : (h 2 : ℝ) ≤ 4 := by exact_mod_cast h2.2
                norm_num
                nlinarith
            have h34_lb : 41 * (2210 / 99991 : ℝ) ≤
                ((K : ℝ) + (α : ℝ)) * popProp quotatoneCounterVec1 3 - (h 3 : ℝ) +
                  (((K : ℝ) + (α : ℝ)) * popProp quotatoneCounterVec1 4 - (h 4 : ℝ)) := by
              rw [hKR39] at h34_val ⊢
              nlinarith
            linarith
        exact_mod_cast (show ((lowerDeficitSum quotatoneCounterVec1 K α h : ℕ) : ℝ) < (α : ℝ) by
          linarith)
      · push Not at h01
        have hsub : L ⊆ {2} := by
          intro i hi
          fin_cases i
          · exact absurd hi h01.1
          · exact absurd hi h01.2
          · exact Finset.mem_singleton_self 2
          · exact absurd hi h3not
          · exact absurd hi h4not
        by_cases h2in : (2 : Fin 5) ∈ L
        · have hdef_le : lowerDeficitSum quotatoneCounterVec1 K α h ≤
              ⌊((K : ℝ) + (α : ℝ)) * popProp quotatoneCounterVec1 2⌋₊ - h 2 := by
            rw [lowerDeficitSum_def]
            have hsum_le := Finset.sum_le_sum_of_subset (f := fun i ↦
                ⌊((K : ℝ) + (α : ℝ)) * popProp quotatoneCounterVec1 i⌋₊ - h i) hsub
            simpa using hsum_le
          have hfl_K : ⌊quota quotatoneCounterVec1 K 2⌋₊ ≤ h 2 := by
            rcases (satisfiesQuotaAlloc_def _ _ _).mp hsat 2 with hfl | hce
            · exact hfl.ge
            · rw [hce]; exact Nat.floor_le_ceil _
          have hlt_fl : (K : ℝ) * (8200 / 99991) < (h 2 : ℝ) + 1 := by
            have hcast : (⌊quota quotatoneCounterVec1 K 2⌋₊ : ℝ) + 1 ≤ (h 2 : ℝ) + 1 := by
              exact_mod_cast Nat.add_le_add_right hfl_K 1
            have hlt1 :=
              lt_of_lt_of_le (Nat.lt_floor_add_one (quota quotatoneCounterVec1 K 2)) hcast
            rwa [quota_def, popProp_v1_eq] at hlt1
          have h2in' := (mem_lowerLookaheadSet_iff _ _ _ _ _).mp h2in
          have hR : ((lowerDeficitSum quotatoneCounterVec1 K α h : ℕ) : ℝ) < (α : ℝ) := by
            have hle1 : ((lowerDeficitSum quotatoneCounterVec1 K α h : ℕ) : ℝ) ≤
                ((⌊((K : ℝ) + (α : ℝ)) * (8200 / 99991)⌋₊ - h 2 : ℕ) : ℝ) := by
              have hdef_le' : lowerDeficitSum quotatoneCounterVec1 K α h ≤
                  ⌊((K : ℝ) + (α : ℝ)) * (8200 / 99991)⌋₊ - h 2 := by
                have hp2 : popProp quotatoneCounterVec1 2 = 8200 / 99991 := by
                  rw [popProp_v1_eq]; norm_num
                rwa [← hp2]
              exact_mod_cast hdef_le'
            have hle_sub : h 2 ≤ ⌊((K : ℝ) + (α : ℝ)) * (8200 / 99991)⌋₊ := by
              have hp2 : popProp quotatoneCounterVec1 2 = 8200 / 99991 := by
                rw [popProp_v1_eq]; norm_num
              rw [hp2] at h2in'
              omega
            rw [Nat.cast_sub hle_sub] at hle1
            have hfl_le : (⌊((K : ℝ) + (α : ℝ)) * (8200 / 99991)⌋₊ : ℝ) ≤
                ((K : ℝ) + (α : ℝ)) * (8200 / 99991) :=
              Nat.floor_le (by positivity)
            have hαR : (2 : ℝ) ≤ (α : ℝ) := by exact_mod_cast hα2
            norm_num at hlt_fl hle1 hfl_le
            linarith
          exact_mod_cast hR
        · have hLempty : L = ∅ := by
            rw [Finset.eq_empty_iff_forall_notMem]
            intro i hi
            have h2eq := Finset.mem_singleton.mp (hsub hi)
            rw [h2eq] at hi
            exact h2in hi
          rw [lowerDeficitSum_def]
          change ∑ i ∈ L, (⌊((K : ℝ) + (α : ℝ)) * popProp quotatoneCounterVec1 i⌋₊ - h i) < α
          rw [hLempty, Finset.sum_empty]
          omega
  omega

private lemma v1_step_from_exact {s : ℝ} (hs : s ∈ Set.Icc (1 / 2 : ℝ) 1)
    {seq : ℕ → Fin 5 → ℕ} (hseq : IsQuotatoneSeq (stationaryRule s) quotatoneCounterVec1 seq)
    {K : ℕ} {hK : Fin 5 → ℕ} (heq : seq K = hK)
    (hK_lo : 24 ≤ K) (hK_hi : K ≤ 39) (hsumK : ∑ i, hK i = K) (hsmall : hK 3 = 0 ∧ hK 4 = 0)
    (hstep1 : ∀ i : Fin 5, ⌊((K : ℝ) + 1) * popProp quotatoneCounterVec1 i⌋₊ ≤ hK i)
    (h2 : (K ≤ 38 → (hK 2 : ℝ) ≤ ((K : ℝ) + 2) * popProp quotatoneCounterVec1 2) ∧ hK 2 ≤ 4)
    {i₀ : Fin 5}
    (hi₀U : (hK i₀ : ℝ) < ((K : ℝ) + 1) * popProp quotatoneCounterVec1 i₀)
    (hothers : ∀ j : Fin 5, j ≠ i₀ →
      ((K : ℝ) + 1) * popProp quotatoneCounterVec1 j ≤ (hK j : ℝ) ∨
        (quotatoneCounterVec1 j * ((hK i₀ : ℝ) + 1 / 2) <
          quotatoneCounterVec1 i₀ * ((hK j : ℝ) + 1 / 2) ∧
         quotatoneCounterVec1 j * ((hK i₀ : ℝ) + 1) <
          quotatoneCounterVec1 i₀ * ((hK j : ℝ) + 1))) :
    seq (K + 1) = Function.update hK i₀ (hK i₀ + 1) := by
  have hv := quotatoneCounterVec1_pos
  have hsat : SatisfiesQuotaAlloc quotatoneCounterVec1 K hK :=
    heq ▸ satisfiesQuota_of_isQuotatoneSeq (by decide) hv hseq K
  have hL : lowerEligibleSet quotatoneCounterVec1 K hK = Finset.univ :=
    lowerEligibleSet_eq_univ_of_bounds_v1 hK_lo hK_hi hsumK hsmall hsat hstep1 h2
  have hi₀_elig : i₀ ∈ eligibleSet quotatoneCounterVec1 K hK := by
    rw [mem_eligibleSet_iff, hL]
    exact ⟨Finset.mem_univ _, (mem_upperEligibleSet_iff _ _ _ _).mpr hi₀U⟩
  rw [← heq] at hi₀_elig ⊢
  refine step_winner_eq hseq fun j hj ↦ ?_
  rcases hothers j hj with hnotU | ⟨h0, h1⟩
  · left
    rw [mem_eligibleSet_iff, heq, mem_upperEligibleSet_iff]
    exact fun ⟨_, hu⟩ ↦ not_lt_of_ge hnotU hu
  · right
    refine ⟨i₀, hi₀_elig, ?_⟩
    rw [heq]
    exact stationary_priority_lt_of_endpoints (by norm_num) hs h0 h1

private lemma floor_le_of_lt_add_one {x : ℝ} {m : ℕ} (hx : x < (m : ℝ) + 1) : ⌊x⌋₊ ≤ m := by
  rw [← Nat.lt_add_one_iff, Nat.floor_lt' (Nat.add_one_ne_zero _)]
  push_cast
  exact hx

private lemma fin5_eq_of_components {a b : Fin 5 → ℕ}
    (h0 : a 0 = b 0) (h1 : a 1 = b 1) (h2 : a 2 = b 2) (h3 : a 3 = b 3) (h4 : a 4 = b 4) :
    a = b := by
  ext i
  fin_cases i
  · exact h0
  · exact h1
  · exact h2
  · exact h3
  · exact h4

private lemma v1_step_28_eq {s : ℝ} (hs : s ∈ Set.Icc (1 / 2 : ℝ) 1)
    {seq : ℕ → Fin 5 → ℕ} (hseq : IsQuotatoneSeq (stationaryRule s) quotatoneCounterVec1 seq) :
    seq 28 = ![14, 12, 2, 0, 0] := by
  have hv := quotatoneCounterVec1_pos
  have h24 : seq 24 = ![12, 10, 2, 0, 0] := by
    have h0 := le_ceil_of_isQuotatoneSeq (by decide) hv hseq 24 0
    have h1 := le_ceil_of_isQuotatoneSeq (by decide) hv hseq 24 1
    have h2 := le_ceil_of_isQuotatoneSeq (by decide) hv hseq 24 2
    have h34 := limit1_stationary hs (H := 24) (by decide) ((mem_quotatoneMethod_iff _ _ _ _).mpr
      ⟨seq, hseq, rfl⟩)
    have hsum := sum_eq_of_isQuotatoneSeq hseq 24
    have hc0 : ⌈quota quotatoneCounterVec1 24 0⌉₊ = 12 := by
      rw [Nat.ceil_eq_iff (by decide), quota_def, popProp_v1_eq]; norm_num
    have hc1 : ⌈quota quotatoneCounterVec1 24 1⌉₊ = 10 := by
      rw [Nat.ceil_eq_iff (by decide), quota_def, popProp_v1_eq]; norm_num
    have hc2 : ⌈quota quotatoneCounterVec1 24 2⌉₊ = 2 := by
      rw [Nat.ceil_eq_iff (by decide), quota_def, popProp_v1_eq]; norm_num
    rw [hc0] at h0; rw [hc1] at h1; rw [hc2] at h2
    rw [Fin.sum_univ_five, h34.1, h34.2] at hsum
    exact fin5_eq_of_components
      (by norm_num; omega) (by norm_num; omega) (by norm_num; omega)
      (by norm_num; omega) (by norm_num; omega)
  have h2_28 : ∀ K : ℕ, 24 ≤ K → K ≤ 28 → seq K 2 = 2 := by
    intro K hK_lo hK_hi
    induction K with
    | zero => omega
    | succ K ih =>
        by_cases hK23 : K < 24
        · have hK24 : K + 1 = 24 := by omega
          rw [hK24, h24]; rfl
        · have hK24 : 24 ≤ K := by omega
          have hK27 : K ≤ 27 := by omega
          have hK2 : seq K 2 = 2 := ih hK24 (by omega)
          have h34 := limit1_stationary hs (H := K) (by omega)
            ((mem_quotatoneMethod_iff _ _ _ _).mpr ⟨seq, hseq, rfl⟩)
          have hsum := sum_eq_of_isQuotatoneSeq hseq K
          have hsat := satisfiesQuota_of_isQuotatoneSeq (by decide) hv hseq K
          have h26 : K = 26 → seq 26 = ![13, 11, 2, 0, 0] := by
            intro hKe
            subst hKe
            have h0 := le_ceil_of_isQuotatoneSeq (by decide) hv hseq 26 0
            have h1 := le_ceil_of_isQuotatoneSeq (by decide) hv hseq 26 1
            have hc0 : ⌈quota quotatoneCounterVec1 26 0⌉₊ = 13 := by
              rw [Nat.ceil_eq_iff (by decide), quota_def, popProp_v1_eq]; norm_num
            have hc1 : ⌈quota quotatoneCounterVec1 26 1⌉₊ = 11 := by
              rw [Nat.ceil_eq_iff (by decide), quota_def, popProp_v1_eq]; norm_num
            rw [hc0] at h0; rw [hc1] at h1
            have hsum' := sum_eq_of_isQuotatoneSeq hseq 26
            rw [Fin.sum_univ_five, hK2, h34.1, h34.2] at hsum'
            exact fin5_eq_of_components
              (by norm_num; omega) (by norm_num; omega) (by norm_num; omega)
              (by norm_num; omega) (by norm_num; omega)
          have hfloor1 : ∀ i : Fin 5,
              ⌊((K : ℝ) + 1) * popProp quotatoneCounterVec1 i⌋₊ ≤ seq K i := by
            intro i
            fin_cases i
            · interval_cases K
              · rw [h24]; norm_num [popProp_v1_eq]
                exact floor_le_of_lt_add_one (by norm_num)
              · refine le_trans (floor_le_of_lt_add_one ?_)
                  (floor_le_of_isQuotatoneSeq (by decide) hv hseq 25 0)
                have hfl : ⌊quota quotatoneCounterVec1 25 0⌋₊ = 12 := by
                  rw [Nat.floor_eq_iff (quota_nonneg hv 25 0), quota_def, popProp_v1_eq]
                  norm_num
                rw [hfl, popProp_v1_eq]; norm_num
              · rw [h26 rfl, popProp_v1_eq]
                exact floor_le_of_lt_add_one (by norm_num)
              · refine le_trans (floor_le_of_lt_add_one ?_)
                  (floor_le_of_isQuotatoneSeq (by decide) hv hseq 27 0)
                have hfl : ⌊quota quotatoneCounterVec1 27 0⌋₊ = 13 := by
                  rw [Nat.floor_eq_iff (quota_nonneg hv 27 0), quota_def, popProp_v1_eq]
                  norm_num
                rw [hfl, popProp_v1_eq]; norm_num
            · interval_cases K
              · rw [h24]; norm_num [popProp_v1_eq]
                exact floor_le_of_lt_add_one (by norm_num)
              · refine le_trans (floor_le_of_lt_add_one ?_)
                  (floor_le_of_isQuotatoneSeq (by decide) hv hseq 25 1)
                have hfl : ⌊quota quotatoneCounterVec1 25 1⌋₊ = 10 := by
                  rw [Nat.floor_eq_iff (quota_nonneg hv 25 1), quota_def, popProp_v1_eq]
                  norm_num
                rw [hfl, popProp_v1_eq]; norm_num
              · rw [h26 rfl, popProp_v1_eq]
                exact floor_le_of_lt_add_one (by norm_num)
              · refine le_trans (floor_le_of_lt_add_one ?_)
                  (floor_le_of_isQuotatoneSeq (by decide) hv hseq 27 1)
                have hfl : ⌊quota quotatoneCounterVec1 27 1⌋₊ = 11 := by
                  rw [Nat.floor_eq_iff (quota_nonneg hv 27 1), quota_def, popProp_v1_eq]
                  norm_num
                rw [hfl, popProp_v1_eq]; norm_num
            · change ⌊((K : ℝ) + 1) * popProp quotatoneCounterVec1 2⌋₊ ≤ seq K 2
              rw [hK2]
              refine floor_le_of_lt_add_one ?_
              rw [popProp_v1_eq]
              have hKR : (K : ℝ) ≤ 27 := by exact_mod_cast hK27
              norm_num; linarith
            · change ⌊((K : ℝ) + 1) * popProp quotatoneCounterVec1 3⌋₊ ≤ seq K 3
              rw [h34.1, Nat.floor_eq_zero.mpr ?_]
              rw [popProp_v1_eq]
              have hKR : (K : ℝ) ≤ 27 := by exact_mod_cast hK27
              norm_num; linarith
            · change ⌊((K : ℝ) + 1) * popProp quotatoneCounterVec1 4⌋₊ ≤ seq K 4
              rw [h34.2, Nat.floor_eq_zero.mpr ?_]
              rw [popProp_v1_eq]
              have hKR : (K : ℝ) ≤ 27 := by exact_mod_cast hK27
              norm_num; linarith
          have h2bound : (K ≤ 38 → (seq K 2 : ℝ) ≤ ((K : ℝ) + 2) * popProp quotatoneCounterVec1 2) ∧
              seq K 2 ≤ 4 := by
            refine ⟨fun _ ↦ ?_, by omega⟩
            rw [hK2, popProp_v1_eq]
            have hKR : (24 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK24
            norm_num; linarith
          have hL := lowerEligibleSet_eq_univ_of_bounds_v1 hK24 (by omega) hsum h34 hsat
            hfloor1 h2bound
          have hexU : ∃ j : Fin 5, (j = 0 ∨ j = 1) ∧
              j ∈ upperEligibleSet quotatoneCounterVec1 K (seq K) := by
            by_contra hnoU
            push Not at hnoU
            have hge0 : ((K : ℝ) + 1) * popProp quotatoneCounterVec1 0 ≤ (seq K 0 : ℝ) := by
              have h := hnoU 0 (Or.inl rfl)
              rw [mem_upperEligibleSet_iff] at h
              exact le_of_not_gt h
            have hge1 : ((K : ℝ) + 1) * popProp quotatoneCounterVec1 1 ≤ (seq K 1 : ℝ) := by
              have h := hnoU 1 (Or.inr rfl)
              rw [mem_upperEligibleSet_iff] at h
              exact le_of_not_gt h
            have hsum_K : seq K 0 + seq K 1 + 2 = K := by
              rw [Fin.sum_univ_five, hK2, h34.1, h34.2] at hsum
              omega
            have hsum_KR : (seq K 0 : ℝ) + (seq K 1 : ℝ) = (K : ℝ) - 2 := by
              have : (seq K 0 : ℝ) + (seq K 1 : ℝ) + 2 = (K : ℝ) := by exact_mod_cast hsum_K
              linarith
            have hp01 : popProp quotatoneCounterVec1 0 + popProp quotatoneCounterVec1 1 =
                89581 / 99991 := by
              simp only [popProp_v1_eq]; norm_num
            have hKR : (K : ℝ) ≤ 27 := by exact_mod_cast hK27
            nlinarith
          obtain ⟨j, hj01, hjU⟩ := hexU
          have hj_elig : j ∈ eligibleSet quotatoneCounterVec1 K (seq K) := by
            rw [mem_eligibleSet_iff, hL]
            exact ⟨Finset.mem_univ _, hjU⟩
          have hpri_lt : quotatoneCounterVec1 2 * stationaryRule s (seq K j) <
              quotatoneCounterVec1 j * stationaryRule s (seq K 2) := by
            rw [hK2]
            rcases hj01 with rfl | rfl
            · have h0le : seq K 0 ≤ 14 := by
                refine le_trans (le_ceil_of_isQuotatoneSeq (by decide) hv hseq K 0)
                  (Nat.ceil_le.mpr ?_)
                rw [quota_def, popProp_v1_eq]
                have hKR : (K : ℝ) ≤ 27 := by exact_mod_cast hK27
                norm_num; linarith
              have h0R : (seq K 0 : ℝ) ≤ 14 := by exact_mod_cast h0le
              refine stationary_priority_lt_of_endpoints (by norm_num) hs ?_ ?_
              · norm_num [quotatoneCounterVec1_def]; linarith
              · norm_num [quotatoneCounterVec1_def]; linarith
            · have h1le : seq K 1 ≤ 12 := by
                refine le_trans (le_ceil_of_isQuotatoneSeq (by decide) hv hseq K 1)
                  (Nat.ceil_le.mpr ?_)
                rw [quota_def, popProp_v1_eq]
                have hKR : (K : ℝ) ≤ 27 := by exact_mod_cast hK27
                norm_num; linarith
              have h1R : (seq K 1 : ℝ) ≤ 12 := by exact_mod_cast h1le
              refine stationary_priority_lt_of_endpoints (by norm_num) hs ?_ ?_
              · norm_num [quotatoneCounterVec1_def]; linarith
              · norm_num [quotatoneCounterVec1_def]; linarith
          obtain ⟨i, _, hmax, hupd⟩ := hseq.2 K
          have hi_ne2 : i ≠ 2 := by
            rintro rfl
            exact absurd (hmax j hj_elig) (not_le_of_gt hpri_lt)
          rw [hupd, Function.update_of_ne hi_ne2.symm, hK2]
  have h28_2 : seq 28 2 = 2 := h2_28 28 (by decide) le_rfl
  have h34 := limit1_stationary hs (H := 28) (by decide) ((mem_quotatoneMethod_iff _ _ _ _).mpr
    ⟨seq, hseq, rfl⟩)
  have h0 := le_ceil_of_isQuotatoneSeq (by decide) hv hseq 28 0
  have h1 := le_ceil_of_isQuotatoneSeq (by decide) hv hseq 28 1
  have hc0 : ⌈quota quotatoneCounterVec1 28 0⌉₊ = 14 := by
    rw [Nat.ceil_eq_iff (by decide), quota_def, popProp_v1_eq]; norm_num
  have hc1 : ⌈quota quotatoneCounterVec1 28 1⌉₊ = 12 := by
    rw [Nat.ceil_eq_iff (by decide), quota_def, popProp_v1_eq]; norm_num
  rw [hc0] at h0; rw [hc1] at h1
  have hsum := sum_eq_of_isQuotatoneSeq hseq 28
  rw [Fin.sum_univ_five, h28_2, h34.1, h34.2] at hsum
  exact fin5_eq_of_components
    (by norm_num; omega) (by norm_num; omega) (by norm_num; omega)
    (by norm_num; omega) (by norm_num; omega)

/-! ### Counterexample 1: Stationary Rules with `s ∈ [1 / 2, 1]` -/

/-- For `s ∈ [1 / 2, 1]`, the quotatone method for `stationaryRule s` on `quotatoneCounterVec1`
at house size `40` returns uniquely `![20, 16, 4, 0, 0]`. -/
theorem quota1_eq_40 {s : ℝ} (hs : s ∈ Set.Icc (1 / 2 : ℝ) 1) :
    quotatoneMethod (stationaryRule s) ![48569, 41012, 8200, 1115, 1095] 40 =
      {![20, 16, 4, 0, 0]} := by
  rw [← quotatoneCounterVec1_def]
  have hv := quotatoneCounterVec1_pos
  have hf : ∀ k : ℕ, 0 ≤ stationaryRule s k := fun k ↦ by
    rw [stationaryRule_def]
    have hk : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    linarith [hs.1]
  refine quotatone_eq_singleton_of_forall_eq hf (by decide) hv 40 ![20, 16, 4, 0, 0] ?_
  intro h hh
  rw [mem_quotatoneMethod_iff] at hh
  obtain ⟨seq, hseq, rfl⟩ := hh
  have h36 : seq 36 = ![18, 15, 3, 0, 0] := by
    have h0 := le_ceil_of_isQuotatoneSeq (by decide) hv hseq 36 0
    have h1 := le_ceil_of_isQuotatoneSeq (by decide) hv hseq 36 1
    have h2 := le_ceil_of_isQuotatoneSeq (by decide) hv hseq 36 2
    have h34 := limit1_stationary hs (H := 36) (by decide) ((mem_quotatoneMethod_iff _ _ _ _).mpr
      ⟨seq, hseq, rfl⟩)
    have hc0 : ⌈quota quotatoneCounterVec1 36 0⌉₊ = 18 := by
      rw [Nat.ceil_eq_iff (by decide), quota_def, popProp_v1_eq]; norm_num
    have hc1 : ⌈quota quotatoneCounterVec1 36 1⌉₊ = 15 := by
      rw [Nat.ceil_eq_iff (by decide), quota_def, popProp_v1_eq]; norm_num
    have hc2 : ⌈quota quotatoneCounterVec1 36 2⌉₊ = 3 := by
      rw [Nat.ceil_eq_iff (by decide), quota_def, popProp_v1_eq]; norm_num
    rw [hc0] at h0; rw [hc1] at h1; rw [hc2] at h2
    have hsum := sum_eq_of_isQuotatoneSeq hseq 36
    rw [Fin.sum_univ_five, h34.1, h34.2] at hsum
    exact fin5_eq_of_components
      (by norm_num; omega) (by norm_num; omega) (by norm_num; omega)
      (by norm_num; omega) (by norm_num; omega)
  have h37 : seq 37 = ![18, 16, 3, 0, 0] := by
    have hstep := v1_step_from_exact hs hseq h36 (by decide) (by decide)
      (by norm_num [Fin.sum_univ_five]) ⟨rfl, rfl⟩
      (fun i ↦ by
        fin_cases i <;> refine floor_le_of_lt_add_one (by rw [popProp_v1_eq]; norm_num))
      ⟨fun _ ↦ by rw [popProp_v1_eq]; norm_num, by norm_num⟩
      (i₀ := 1) (by rw [popProp_v1_eq]; norm_num)
      (fun j hj ↦ by
        fin_cases j
        · left; rw [popProp_v1_eq]; norm_num
        · exact absurd rfl hj
        · right; norm_num [quotatoneCounterVec1_def]
        · right; norm_num [quotatoneCounterVec1_def]
        · right; norm_num [quotatoneCounterVec1_def])
    rw [hstep]; ext i; fin_cases i <;> rfl
  have h38 : seq 38 = ![19, 16, 3, 0, 0] := by
    have hstep := v1_step_from_exact hs hseq h37 (by decide) (by decide)
      (by norm_num [Fin.sum_univ_five]) ⟨rfl, rfl⟩
      (fun i ↦ by
        fin_cases i <;> refine floor_le_of_lt_add_one (by rw [popProp_v1_eq]; norm_num))
      ⟨fun _ ↦ by rw [popProp_v1_eq]; norm_num, by norm_num⟩
      (i₀ := 0) (by rw [popProp_v1_eq]; norm_num)
      (fun j hj ↦ by
        fin_cases j
        · exact absurd rfl hj
        · left; rw [popProp_v1_eq]; norm_num
        · right; norm_num [quotatoneCounterVec1_def]
        · right; norm_num [quotatoneCounterVec1_def]
        · right; norm_num [quotatoneCounterVec1_def])
    rw [hstep]; ext i; fin_cases i <;> rfl
  have h39 : seq 39 = ![19, 16, 4, 0, 0] := by
    have hstep := v1_step_from_exact hs hseq h38 (by decide) (by decide)
      (by norm_num [Fin.sum_univ_five]) ⟨rfl, rfl⟩
      (fun i ↦ by
        fin_cases i <;> refine floor_le_of_lt_add_one (by rw [popProp_v1_eq]; norm_num))
      ⟨fun _ ↦ by rw [popProp_v1_eq]; norm_num, by norm_num⟩
      (i₀ := 2) (by rw [popProp_v1_eq]; norm_num)
      (fun j hj ↦ by
        fin_cases j
        · left; rw [popProp_v1_eq]; norm_num
        · left; rw [popProp_v1_eq]; norm_num
        · exact absurd rfl hj
        · right; norm_num [quotatoneCounterVec1_def]
        · right; norm_num [quotatoneCounterVec1_def])
    rw [hstep]; ext i; fin_cases i <;> rfl
  have h40 : seq 40 = ![20, 16, 4, 0, 0] := by
    have hstep := v1_step_from_exact hs hseq h39 (by decide) (by decide)
      (by norm_num [Fin.sum_univ_five]) ⟨rfl, rfl⟩
      (fun i ↦ by
        fin_cases i <;> refine floor_le_of_lt_add_one (by rw [popProp_v1_eq]; norm_num))
      ⟨fun hle ↦ absurd hle (by decide), by norm_num⟩
      (i₀ := 0) (by rw [popProp_v1_eq]; norm_num)
      (fun j hj ↦ by
        fin_cases j
        · exact absurd rfl hj
        · right; norm_num [quotatoneCounterVec1_def]
        · left; rw [popProp_v1_eq]; norm_num
        · right; norm_num [quotatoneCounterVec1_def]
        · right; norm_num [quotatoneCounterVec1_def])
    rw [hstep]; ext i; fin_cases i <;> rfl
  exact h40

/-- For `s ∈ [1 / 2, 1]`, the quotatone method for `stationaryRule s` on `quotatoneCounterVec1`
at house size `30` returns uniquely `![15, 13, 2, 0, 0]`. -/
theorem quota1_eq_30 {s : ℝ} (hs : s ∈ Set.Icc (1 / 2 : ℝ) 1) :
    quotatoneMethod (stationaryRule s) ![48569, 41012, 8200, 1115, 1095] 30 =
      {![15, 13, 2, 0, 0]} := by
  rw [← quotatoneCounterVec1_def]
  have hv := quotatoneCounterVec1_pos
  have hf : ∀ k : ℕ, 0 ≤ stationaryRule s k := fun k ↦ by
    rw [stationaryRule_def]
    have hk : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    linarith [hs.1]
  refine quotatone_eq_singleton_of_forall_eq hf (by decide) hv 30 ![15, 13, 2, 0, 0] ?_
  intro h hh
  rw [mem_quotatoneMethod_iff] at hh
  obtain ⟨seq, hseq, rfl⟩ := hh
  have h28 := v1_step_28_eq hs hseq
  have h29 : seq 29 = ![15, 12, 2, 0, 0] := by
    have hstep := v1_step_from_exact hs hseq h28 (by decide) (by decide)
      (by norm_num [Fin.sum_univ_five]) ⟨rfl, rfl⟩
      (fun i ↦ by
        fin_cases i <;> refine floor_le_of_lt_add_one (by rw [popProp_v1_eq]; norm_num))
      ⟨fun _ ↦ by rw [popProp_v1_eq]; norm_num, by norm_num⟩
      (i₀ := 0) (by rw [popProp_v1_eq]; norm_num)
      (fun j hj ↦ by
        fin_cases j
        · exact absurd rfl hj
        · left; rw [popProp_v1_eq]; norm_num
        · right; norm_num [quotatoneCounterVec1_def]
        · right; norm_num [quotatoneCounterVec1_def]
        · right; norm_num [quotatoneCounterVec1_def])
    rw [hstep]; ext i; fin_cases i <;> rfl
  have h30 : seq 30 = ![15, 13, 2, 0, 0] := by
    have hstep := v1_step_from_exact hs hseq h29 (by decide) (by decide)
      (by norm_num [Fin.sum_univ_five]) ⟨rfl, rfl⟩
      (fun i ↦ by
        fin_cases i <;> refine floor_le_of_lt_add_one (by rw [popProp_v1_eq]; norm_num))
      ⟨fun _ ↦ by rw [popProp_v1_eq]; norm_num, by norm_num⟩
      (i₀ := 1) (by rw [popProp_v1_eq]; norm_num)
      (fun j hj ↦ by
        fin_cases j
        · left; rw [popProp_v1_eq]; norm_num
        · exact absurd rfl hj
        · right; norm_num [quotatoneCounterVec1_def]
        · right; norm_num [quotatoneCounterVec1_def]
        · right; norm_num [quotatoneCounterVec1_def])
    rw [hstep]; ext i; fin_cases i <;> rfl
  exact h30

/-- For `s ∈ [1 / 2, 1]`, the quotatone method associated with `stationaryRule s` is not
proportionally consistent. -/
theorem quota1_not_isPropConsistent {s : ℝ} (hs : s ∈ Set.Icc (1 / 2 : ℝ) 1) :
    ¬ IsPropConsistent (quotatoneMethod (stationaryRule s)) := by
  intro hpc
  rw [isPropConsistent_def] at hpc
  have h40 : ![20, 16, 4, 0, 0] ∈
      quotatoneMethod (stationaryRule s) quotatoneCounterVec1 40 := by
    rw [quotatoneCounterVec1_def, quota1_eq_40 hs]
    exact Set.mem_singleton _
  have h30 : ![15, 12, 3, 0, 0] ∈
      quotatoneMethod (stationaryRule s) quotatoneCounterVec1 30 := by
    refine hpc quotatoneCounterVec1 40 ![20, 16, 4, 0, 0] (by decide) quotatoneCounterVec1_pos
      quotatoneCounterVec1_antitone (by decide) h40 (3 / 4) 30 ![15, 12, 3, 0, 0]
      (by norm_num) (by norm_num) (by norm_num) fun i ↦ ?_
    fin_cases i <;> norm_num
  rw [quotatoneCounterVec1_def, quota1_eq_30 hs, Set.mem_singleton_iff] at h30
  have h1 := congrFun h30 1
  norm_num at h1


end Papers.arxiv_2311_06969
