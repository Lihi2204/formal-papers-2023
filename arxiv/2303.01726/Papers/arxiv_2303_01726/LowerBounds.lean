module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hiroto Fujimaru, Yuto Nakashima, Shunsuke
   Inenaga, "Tight bounds for the sensitivity of CDAWGs with left-end edits", arXiv:2303.01726,
   https://arxiv.org/abs/2303.01726. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2303_01726.AltWord

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Insert
import Mathlib.Data.Fintype.Card
import Mathlib.Order.Interval.Finset.Nat

/-!
# Lower Bounds on CDAWG Sensitivity with Left-End Edits (Sections 3.2, 4.2, 5.2, Appendix A)

This module proves the three additive sensitivity lower bounds for left-end insertion, deletion,
and substitution from Fujimaru, Nakashima, and Inenaga (`arXiv:2303.01726`) using the alternating
word engine from `AltWord.lean`.

## Main results

- `lowerbound_insertion` and `le_asLeftIns` (Theorem 2, `theo:lowerbound_insertion`,
  Appendix A.1): for $T_m = (ab)^m c (ab)^{m+1}$ and $T'_m = b T_m$,
  $\mathsf{e}(T'_m) - \mathsf{e}(T_m) = \mathsf{e}(T_m) - 2$.
- `lowerbound_deletion` and `le_asLeftDel` (Theorem 4, `theo:lowerbound_deletion`,
  Appendix A.2): for $T_m = (ab)^{m+1} c (ab)^m$ and $S_m = T_m[2..n]$,
  $\mathsf{e}(S_m) - \mathsf{e}(T_m) = \mathsf{e}(T_m) - 4$.
- `lowerbound_substitution` and `le_asLeftSub` (Theorem 6, `theo:lowerbound_substitution`,
  Appendix A.3): for $T_m = (ab)^{m+1} c (ab)^m$ and $T'_m = b T_m[2..n]$,
  $\mathsf{e}(T'_m) - \mathsf{e}(T_m) = \mathsf{e}(T_m) - 3$.
-/

public section

namespace Papers.arxiv_2303_01726

variable {α : Type*} [DecidableEq α]

omit [DecidableEq α] in
/-- Extract three pairwise distinct elements from any finite alphabet of cardinality `≥ 3`. -/
private theorem exists_three_distinct [Fintype α] (hσ : 3 ≤ Fintype.card α) :
    ∃ a b c : α, a ≠ b ∧ a ≠ c ∧ b ≠ c := by
  classical
  have h3 : 2 < (Finset.univ : Finset α).card := by rw [Finset.card_univ]; omega
  obtain ⟨a, _, b, _, hab⟩ := Finset.one_lt_card.mp (by omega : 1 < (Finset.univ : Finset α).card)
  have hne : (((Finset.univ : Finset α).erase a).erase b).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hemp
    have hle : (Finset.univ : Finset α).card ≤ 2 := by
      have hsub : (Finset.univ : Finset α) ⊆ {a, b} := by
        intro x hx
        by_contra hnot
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
        have : x ∈ ((Finset.univ : Finset α).erase a).erase b :=
          Finset.mem_erase.mpr ⟨hnot.2, Finset.mem_erase.mpr ⟨hnot.1, hx⟩⟩
        rw [hemp] at this
        exact Finset.notMem_empty x this
      simpa [Finset.card_pair hab] using Finset.card_le_card hsub
    omega
  obtain ⟨c, hc⟩ := hne
  have hcb : c ≠ b := (Finset.mem_erase.mp hc).1
  have hca : c ≠ a := (Finset.mem_erase.mp (Finset.mem_erase.mp hc).2).1
  exact ⟨a, b, c, hab, hca.symm, hcb.symm⟩

/-- Shared maximal-substring characterization for `altWord a b c r p q []` (`r ≤ 2`) whose proper
nonempty maximal substrings decompose into `{(ab)^i | 1 ≤ i ≤ m₁}` and `{b(ab)^i | i < m₂}`. -/
private theorem maximalSubstrings_altWord_two_families {a b c : α}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) {r p q m₁ m₂ : ℕ} (hr : r ≤ 2)
    (hab_le : ∀ i, 1 ≤ i → abPow a b i ∈ maximalSubstrings (altWord a b c r p q []) → i ≤ m₁)
    (hb_lt : ∀ i, b :: abPow a b i ∈ maximalSubstrings (altWord a b c r p q []) → i < m₂)
    (hab_mem : ∀ i ∈ Finset.Icc 1 m₁, abPow a b i ∈ maximalSubstrings (altWord a b c r p q []))
    (hb_mem : ∀ i ∈ Finset.range m₂,
      b :: abPow a b i ∈ maximalSubstrings (altWord a b c r p q [])) :
    maximalSubstrings (altWord a b c r p q []) =
      insert [] (insert (altWord a b c r p q [])
        ((Finset.Icc 1 m₁).image (abPow a b) ∪
          (Finset.range m₂).image (fun i ↦ b :: abPow a b i))) := by
  let W := altWord a b c r p q []
  ext u
  simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_image, Finset.mem_Icc,
    Finset.mem_range]
  constructor
  · intro hu
    by_cases hu0 : u = []
    · exact Or.inl hu0
    · by_cases huW : u = W
      · exact Or.inr (Or.inl huW)
      · right; right
        rcases mem_maximal_altWord_forms hab hac hbc hr (Or.inl rfl) hu hu0 huW with
          ⟨i, hi, rfl⟩ | ⟨i, rfl⟩
        · exact Or.inl ⟨i, ⟨hi, hab_le i hi hu⟩, rfl⟩
        · exact Or.inr ⟨i, hb_lt i hu, rfl⟩
  · rintro (rfl | rfl | ⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩)
    · exact nil_mem_maximalSubstrings W
    · exact self_mem_maximalSubstrings W
    · exact hab_mem i (Finset.mem_Icc.mpr hi)
    · exact hb_mem i (Finset.mem_range.mpr hi)

/-- Shared CDAWG-size sum decomposition for `altWord a b c r p q []` when its maximal substrings
decompose into `[], W`, `{(ab)^i | 1 ≤ i ≤ m₁}`, and `{b(ab)^i | i < m₂}`. -/
private theorem cdawgSize_altWord_two_families {a b c : α}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) {r p q m₁ m₂ : ℕ} (hpq : 1 ≤ p + q)
    (hM : maximalSubstrings (altWord a b c r p q []) =
      insert [] (insert (altWord a b c r p q [])
        ((Finset.Icc 1 m₁).image (abPow a b) ∪
          (Finset.range m₂).image (fun i ↦ b :: abPow a b i)))) :
    cdawgSize (altWord a b c r p q []) =
      3 + (∑ i ∈ Finset.Icc 1 m₁, outDegree (altWord a b c r p q []) (abPow a b i)) +
        (∑ i ∈ Finset.range m₂, outDegree (altWord a b c r p q []) (b :: abPow a b i)) := by
  let W := altWord a b c r p q []
  let S₁ := (Finset.Icc 1 m₁).image (abPow a b)
  let S₂ := (Finset.range m₂).image (fun i ↦ b :: abPow a b i)
  have hdisj : Disjoint S₁ S₂ := by
    rw [Finset.disjoint_left]
    intro u hu₁ hu₂
    rcases Finset.mem_image.mp hu₁ with ⟨i, _, rfl⟩
    rcases Finset.mem_image.mp hu₂ with ⟨j, _, heq⟩
    have := congrArg List.length heq; simp at this; omega
  have hnil_not : [] ∉ insert W (S₁ ∪ S₂) := by
    simp only [Finset.mem_insert, Finset.mem_union, S₁, S₂, Finset.mem_image, Finset.mem_Icc,
      Finset.mem_range, not_or, not_exists, not_and]
    refine ⟨?_, ⟨fun i hi heq ↦ ?_, fun i _ heq ↦ by simp at heq⟩⟩
    · intro h; have := congrArg List.length h; dsimp only [W] at this
      rw [length_altWord] at this; simp at this; omega
    · have := congrArg List.length heq; simp at this; omega
  have hW_not : W ∉ S₁ ∪ S₂ := by
    simp only [Finset.mem_union, S₁, S₂, Finset.mem_image, Finset.mem_Icc, Finset.mem_range,
      not_or, not_exists, not_and]
    refine ⟨fun i _ heq ↦ ?_, fun i _ heq ↦ ?_⟩
    · have hc_in : c ∈ W := c_mem_altWord a b c r p q []
      rw [← heq] at hc_in
      rcases mem_abPow hc_in with h | h <;> [exact hac h.symm; exact hbc h.symm]
    · have hc_in : c ∈ W := c_mem_altWord a b c r p q []
      rw [← heq] at hc_in
      simp only [List.mem_cons] at hc_in
      rcases hc_in with h | h
      · exact hbc h.symm
      · rcases mem_abPow h with h' | h' <;> [exact hac h'.symm; exact hbc h'.symm]
  rw [cdawgSize_eq_sum_outDegree, hM, Finset.sum_insert hnil_not, Finset.sum_insert hW_not,
    Finset.sum_union hdisj, outDegree_nil_altWord_nil hab hac hbc hpq, outDegree_self, zero_add]
  have hsum1 : ∑ u ∈ S₁, outDegree W u = ∑ i ∈ Finset.Icc 1 m₁, outDegree W (abPow a b i) := by
    rw [Finset.sum_image]
    intro i _ j _ heq; have := congrArg List.length heq; simp at this; omega
  have hsum2 : ∑ u ∈ S₂, outDegree W u =
      ∑ i ∈ Finset.range m₂, outDegree W (b :: abPow a b i) := by
    rw [Finset.sum_image]
    intro i _ j _ heq; have := congrArg List.length heq; simp at this; omega
  dsimp only [W] at hsum1 hsum2
  rw [hsum1, hsum2]
  omega

/-- For `1 ≤ i ≤ p` with `i < p ∨ i < q` and `r ≤ 2`, `abPow a b i` has out-degree `2`
(`rightExts = {a, c}`) in `altWord a b c r p q []`. -/
private theorem outDegree_abPow_altWord_nil_eq_two {a b c : α}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) {r p q i : ℕ} (hr : r ≤ 2)
    (hi1 : 1 ≤ i) (hip : i ≤ p) (hlt : i < p ∨ i < q) :
    outDegree (altWord a b c r p q []) (abPow a b i) = 2 := by
  rw [outDegree_eq_card_rightExts]
  have hre : rightExts (abPow a b i) (altWord a b c r p q []) = {a, c} := by
    ext x; simp only [Finset.mem_insert, Finset.mem_singleton]
    constructor
    · intro hx
      rcases mem_rightExts_abPow_altWord hab hac hbc hr hi1 (Or.inl rfl) hx with
        ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨hxnil, _⟩
      · exact Or.inl rfl
      · exact Or.inr rfl
      · simp at hxnil
    · rintro (hxa | hxc)
      · subst x
        rw [mem_rightExts]
        rcases hlt with hltp | hltq
        · rcases abPow_append_a_isPrefix_abPow a b hltp with ⟨s, hs⟩
          exact ⟨List.replicate r b, s ++ [c] ++ abPow a b q, by
            rw [altWord_eq, ← hs]; simp [List.append_assoc]⟩
        · rcases abPow_append_a_isPrefix_abPow a b hltq with ⟨s, hs⟩
          exact ⟨List.replicate r b ++ abPow a b p ++ [c], s, by
            rw [altWord_eq, ← hs]; simp [List.append_assoc]⟩
      · subst x
        rw [mem_rightExts]
        rcases abPow_isSuffix_abPow a b hip with ⟨p', hp'⟩
        exact ⟨List.replicate r b ++ p', abPow a b q, by
          rw [altWord_eq, ← hp']; simp [List.append_assoc]⟩
  rw [hre, Finset.card_pair hac]

/-- Common base size for `T = (ab)^p c (ab)^q` when `{p, q} = {m, m+1}` (`m ≥ 1`):
`M(T) = {[], T} ∪ {(ab)^i | 1 ≤ i ≤ m}` and `e(T) = 2m + 3`. -/
theorem cdawgSize_altWord_base {a b c : α} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    {m p q : ℕ} (hm : 1 ≤ m) (hpq : (p = m ∧ q = m + 1) ∨ (p = m + 1 ∧ q = m)) :
    cdawgSize (altWord a b c 0 p q []) = 2 * m + 3 := by
  let W := altWord a b c 0 p q []
  have hM : maximalSubstrings W =
      insert [] (insert W ((Finset.Icc 1 m).image (abPow a b))) := by
    ext u
    simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_Icc]
    constructor
    · intro hu
      by_cases hu0 : u = []
      · exact Or.inl hu0
      · by_cases huW : u = W
        · exact Or.inr (Or.inl huW)
        · right; right
          rcases mem_maximal_altWord_forms hab hac hbc (by omega) (Or.inl rfl) hu hu0 huW with
            ⟨i, hi, rfl⟩ | ⟨i, rfl⟩
          · refine ⟨i, ⟨hi, ?_⟩, rfl⟩
            by_contra hgt
            have hcase : (p < i ∧ q ≤ i) ∨ (q < i ∧ p ≤ i) := by
              rcases hpq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · exact Or.inl ⟨by omega, by omega⟩
              · exact Or.inr ⟨by omega, by omega⟩
            exact not_mem_maximal_abPow_of_gt hab hac hbc (Or.inl rfl) hi hcase hu
          · exact (not_mem_maximal_cons_b_of_r_zero hab hbc (by simp) hu).elim
    · rintro (rfl | rfl | ⟨i, ⟨hi1, him⟩, rfl⟩)
      · exact nil_mem_maximalSubstrings W
      · exact self_mem_maximalSubstrings W
      · have hip : i ≤ p := by rcases hpq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega
        have hlt_max : i < p ∨ i < q := by rcases hpq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega
        have hpref : abPow a b i <+: W := by
          rcases abPow_isPrefix_abPow a b hip with ⟨s, hs⟩
          exact ⟨s ++ [c] ++ abPow a b q, by
            dsimp only [W]; rw [altWord_eq]; simp [List.append_assoc, ← hs]⟩
        rw [mem_maximalSubstrings, mem_leftMaximal_iff, mem_rightMaximal_iff]
        refine ⟨⟨hpref.isInfix, Or.inl hpref⟩, ⟨hpref.isInfix, Or.inr ?_⟩⟩
        have ha_in : a ∈ rightExts (abPow a b i) W := by
          rw [mem_rightExts]
          rcases hlt_max with hltp | hltq
          · rcases abPow_append_a_isPrefix_abPow a b hltp with ⟨s, hs⟩
            exact ⟨[], s ++ [c] ++ abPow a b q, by
              dsimp only [W]; rw [altWord_eq]; simp [List.append_assoc, ← hs]⟩
          · rcases abPow_append_a_isPrefix_abPow a b hltq with ⟨s, hs⟩
            exact ⟨abPow a b p ++ [c], s, by
              dsimp only [W]; rw [altWord_eq]; simp [List.append_assoc, ← hs]⟩
        have hc_in : c ∈ rightExts (abPow a b i) W := by
          rw [mem_rightExts]
          rcases abPow_isSuffix_abPow a b hip with ⟨p', hp'⟩
          exact ⟨p', abPow a b q, by
            dsimp only [W]; rw [altWord_eq]; simp [List.append_assoc, ← hp']⟩
        have hsub : ({a, c} : Finset α) ⊆ rightExts (abPow a b i) W := by
          intro z hz
          simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with rfl | rfl <;> assumption
        simpa [Finset.card_pair hac] using Finset.card_le_card hsub
  have hd_ab : ∀ i ∈ Finset.Icc 1 m, outDegree W (abPow a b i) = 2 := by
    intro i hi
    rcases Finset.mem_Icc.mp hi with ⟨hi1, him⟩
    have hip : i ≤ p := by rcases hpq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega
    have hlt_max : i < p ∨ i < q := by rcases hpq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega
    rw [outDegree_eq_card_rightExts]
    have hre : rightExts (abPow a b i) W = {a, c} := by
      ext x
      simp only [Finset.mem_insert, Finset.mem_singleton]
      constructor
      · intro hx
        rcases mem_rightExts_abPow_altWord hab hac hbc (by omega) hi1 (Or.inl rfl) hx with
          ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨hxnil, _⟩
        · exact Or.inl rfl
        · exact Or.inr rfl
        · simp at hxnil
      · rintro (hxa | hxc)
        · subst x
          rw [mem_rightExts]
          rcases hlt_max with hltp | hltq
          · rcases abPow_append_a_isPrefix_abPow a b hltp with ⟨s, hs⟩
            exact ⟨[], s ++ [c] ++ abPow a b q, by
              dsimp only [W]; rw [altWord_eq]; simp [List.append_assoc, ← hs]⟩
          · rcases abPow_append_a_isPrefix_abPow a b hltq with ⟨s, hs⟩
            exact ⟨abPow a b p ++ [c], s, by
              dsimp only [W]; rw [altWord_eq]; simp [List.append_assoc, ← hs]⟩
        · subst x
          rw [mem_rightExts]
          rcases abPow_isSuffix_abPow a b hip with ⟨p', hp'⟩
          exact ⟨p', abPow a b q, by
            dsimp only [W]; rw [altWord_eq]; simp [List.append_assoc, ← hp']⟩
    rw [hre, Finset.card_pair hac]
  have hnil_not : [] ∉ insert W ((Finset.Icc 1 m).image (abPow a b)) := by
    simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_Icc, not_or, not_exists, not_and]
    refine ⟨?_, fun i hi heq ↦ ?_⟩
    · intro h; have := congrArg List.length h; dsimp only [W] at this
      rw [length_altWord] at this; simp at this; omega
    · have := congrArg List.length heq; simp at this; omega
  have hW_not : W ∉ (Finset.Icc 1 m).image (abPow a b) := by
    simp only [Finset.mem_image, Finset.mem_Icc, not_exists, not_and]
    intro i _ heq
    have hc_in : c ∈ W := by dsimp only [W]; rw [altWord_eq]; simp
    rw [← heq] at hc_in
    rcases mem_abPow hc_in with h | h <;> [exact hac h.symm; exact hbc h.symm]
  rw [cdawgSize_eq_sum_outDegree, hM, Finset.sum_insert hnil_not, Finset.sum_insert hW_not,
    outDegree_nil_altWord_nil hab hac hbc (by rcases hpq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega),
    outDegree_self, zero_add, Finset.sum_image]
  · rw [Finset.sum_congr rfl hd_ab, Finset.sum_const_nat (fun _ _ ↦ rfl), Nat.card_Icc]
    omega
  · intro i _ j _ heq
    have := congrArg List.length heq; simp at this; omega

/-- Helper: exact CDAWG size of `T' = b (ab)^m c (ab)^{m+1}` (Theorem 2 edited string):
`e(T') = 4m + 4`. -/
theorem cdawgSize_altWord_ins_edited {a b c : α} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    {m : ℕ} (hm : 1 ≤ m) :
    cdawgSize (altWord a b c 1 m (m + 1) []) = 4 * m + 4 := by
  let W := altWord a b c 1 m (m + 1) []
  have hM : maximalSubstrings W =
      insert [] (insert W ((Finset.Icc 1 m).image (abPow a b) ∪
        (Finset.range (m + 1)).image (fun i ↦ b :: abPow a b i))) := by
    apply maximalSubstrings_altWord_two_families hab hac hbc (by omega)
    · intro i hi hu
      by_contra hgt
      exact not_mem_maximal_abPow_of_gt hab hac hbc (Or.inl rfl) hi
        (Or.inl ⟨by omega, by omega⟩) hu
    · intro i hu
      by_contra hge
      have hc_not : c ∉ b :: abPow a b i := by
        simp only [List.mem_cons, not_or]
        refine ⟨hbc.symm, fun hc ↦ ?_⟩
        rcases mem_abPow hc with h | h <;> [exact hac h.symm; exact hbc h.symm]
      rcases isInfix_altWord_of_ab hc_not (fun _ _ ↦ by simp)
          (isInfix_of_mem_maximalSubstrings hu) with hL | hR
      · have hlen := hL.length_le; simp at hlen; omega
      · have hlen := hR.length_le; simp at hlen; omega
    · intro i hi
      rcases Finset.mem_Icc.mp hi with ⟨_, him⟩
      have hinf : abPow a b i <:+: W := by
        rcases abPow_isPrefix_abPow a b him with ⟨s, hs⟩
        exact ⟨[b], s ++ [c] ++ abPow a b (m + 1), by
          dsimp only [W]; rw [altWord_eq]; simp [List.append_assoc, ← hs]⟩
      rw [mem_maximalSubstrings, mem_leftMaximal_iff, mem_rightMaximal_iff]
      refine ⟨⟨hinf, Or.inr ?_⟩, ⟨hinf, Or.inr ?_⟩⟩
      · have hb_in : b ∈ leftExts (abPow a b i) W := by
          rw [mem_leftExts]
          rcases abPow_isPrefix_abPow a b him with ⟨s, hs⟩
          exact ⟨[], s ++ [c] ++ abPow a b (m + 1), by
            dsimp only [W]; rw [altWord_eq]; simp [List.append_assoc, ← hs]⟩
        have hc_in : c ∈ leftExts (abPow a b i) W := by
          rw [mem_leftExts]
          rcases abPow_isPrefix_abPow a b (show i ≤ m + 1 by omega) with ⟨s, hs⟩
          exact ⟨b :: abPow a b m, s, by
            dsimp only [W]; rw [altWord_eq, ← hs]; simp [List.append_assoc]⟩
        have hsub : ({b, c} : Finset α) ⊆ leftExts (abPow a b i) W := by
          intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with rfl | rfl <;> assumption
        simpa [Finset.card_pair hbc] using Finset.card_le_card hsub
      · have ha_in : a ∈ rightExts (abPow a b i) W := by
          rw [mem_rightExts]
          rcases abPow_append_a_isPrefix_abPow a b (show i < m + 1 by omega) with ⟨s, hs⟩
          exact ⟨b :: abPow a b m ++ [c], s, by
            dsimp only [W]; rw [altWord_eq, ← hs]; simp [List.append_assoc]⟩
        have hc_in : c ∈ rightExts (abPow a b i) W := by
          rw [mem_rightExts]
          rcases abPow_isSuffix_abPow a b him with ⟨p', hp'⟩
          exact ⟨b :: p', abPow a b (m + 1), by
            dsimp only [W]; rw [altWord_eq]; simp [List.append_assoc, ← hp']⟩
        have hsub : ({a, c} : Finset α) ⊆ rightExts (abPow a b i) W := by
          intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with rfl | rfl <;> assumption
        simpa [Finset.card_pair hac] using Finset.card_le_card hsub
    · intro i hi
      have hilt : i < m + 1 := Finset.mem_range.mp hi
      have hpref : b :: abPow a b i <+: W := by
        rcases abPow_isPrefix_abPow a b (show i ≤ m by omega) with ⟨s, hs⟩
        exact ⟨s ++ [c] ++ abPow a b (m + 1), by
          dsimp only [W]; rw [altWord_eq]; simp [List.append_assoc, ← hs]⟩
      have hsuf : b :: abPow a b i <:+ W := by
        rcases cons_b_abPow_isSuffix_abPow a b hilt with ⟨p', hp'⟩
        exact ⟨b :: abPow a b m ++ [c] ++ p', by
          dsimp only [W]; rw [altWord_eq, ← hp']; simp [List.append_assoc]⟩
      rw [mem_maximalSubstrings, mem_leftMaximal_iff, mem_rightMaximal_iff]
      exact ⟨⟨hpref.isInfix, Or.inl hpref⟩, ⟨hpref.isInfix, Or.inl hsuf⟩⟩
  have hd_S₁ : ∀ i ∈ Finset.Icc 1 m, outDegree W (abPow a b i) = 2 := fun i hi ↦ by
    rcases Finset.mem_Icc.mp hi with ⟨hi1, him⟩
    exact outDegree_abPow_altWord_nil_eq_two hab hac hbc (by omega) hi1 him (Or.inr (by omega))
  have hd_S₂_lt : ∀ i ∈ Finset.range m, outDegree W (b :: abPow a b i) = 2 := by
    intro i hi
    have hilt : i < m := Finset.mem_range.mp hi
    rw [outDegree_eq_card_rightExts]
    have hre : rightExts (b :: abPow a b i) W = {a, c} := by
      ext x; simp only [Finset.mem_insert, Finset.mem_singleton]
      constructor
      · intro hx
        rcases mem_rightExts_cons_b_abPow_altWord hab hac hbc (by omega) (Or.inl rfl) hx with
          ⟨rfl, _⟩ | ⟨_, hr2, _⟩ | ⟨rfl, _⟩ | ⟨hxnil, _⟩
        · exact Or.inl rfl
        · omega
        · exact Or.inr rfl
        · simp at hxnil
      · rintro (hxa | hxc)
        · subst x
          rw [mem_rightExts]
          rcases abPow_append_a_isPrefix_abPow a b hilt with ⟨s, hs⟩
          exact ⟨[], s ++ [c] ++ abPow a b (m + 1), by
            dsimp only [W]; rw [altWord_eq]; simp [List.append_assoc, ← hs]⟩
        · subst x
          rw [mem_rightExts]
          rcases cons_b_abPow_isSuffix_abPow a b hilt with ⟨q', hq'⟩
          exact ⟨b :: q', abPow a b (m + 1), by
            dsimp only [W]; rw [altWord_eq]; simp [List.append_assoc, ← hq']⟩
    rw [hre, Finset.card_pair hac]
  have hd_S₂_m : outDegree W (b :: abPow a b m) = 1 := by
    rw [outDegree_eq_card_rightExts]
    have hre : rightExts (b :: abPow a b m) W = {c} := by
      ext x; simp only [Finset.mem_singleton]
      constructor
      · intro hx
        rcases mem_rightExts_cons_b_abPow_altWord hab hac hbc (by omega) (Or.inl rfl) hx with
          ⟨_, hlt⟩ | ⟨_, hr2, _⟩ | ⟨rfl, _⟩ | ⟨hxnil, _⟩
        · omega
        · omega
        · rfl
        · simp at hxnil
      · intro hxc
        subst x
        rw [mem_rightExts]
        exact ⟨[], abPow a b (m + 1), by dsimp only [W]; rw [altWord_eq]; simp [List.append_assoc]⟩
    rw [hre, Finset.card_singleton]
  rw [cdawgSize_altWord_two_families hab hac hbc (by omega) hM]
  have hsum1 : ∑ i ∈ Finset.Icc 1 m, outDegree W (abPow a b i) = 2 * m := by
    rw [Finset.sum_congr rfl hd_S₁, Finset.sum_const_nat (fun _ _ ↦ rfl), Nat.card_Icc]; omega
  have hsum2 : ∑ i ∈ Finset.range (m + 1), outDegree W (b :: abPow a b i) = 2 * m + 1 := by
    rw [Finset.sum_range_succ, hd_S₂_m, Finset.sum_congr rfl hd_S₂_lt,
      Finset.sum_const_nat (fun _ _ ↦ rfl), Finset.card_range]
    omega
  dsimp only [W] at hsum1 hsum2
  rw [hsum1, hsum2]
  omega

/-- Theorem 2 (`theo:lowerbound_insertion`, `main.tex:475-480`, Appendix A.1):
for pairwise distinct `a, b, c` and any `m ≥ 1`, `T = (ab)^m c (ab)^{m+1}` and `T' = b :: T`
satisfy `|T| = 4m + 3`, `e(T) = 2m + 3`, `e(T') = 4m + 4`, and `e(T') - e(T) = e(T) - 2`. -/
theorem lowerbound_insertion {a b c : α} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    {m : ℕ} (hm : 1 ≤ m) :
    let T := altWord a b c 0 m (m + 1) []
    T.length = 4 * m + 3 ∧
      cdawgSize T = 2 * m + 3 ∧
      cdawgSize (b :: T) = 4 * m + 4 ∧
      (cdawgSize (b :: T) : ℤ) - (cdawgSize T : ℤ) = (cdawgSize T : ℤ) - 2 := by
  intro T
  have hlen : T.length = 4 * m + 3 := by dsimp only [T]; rw [altWord_eq]; simp; omega
  have h1 : cdawgSize T = 2 * m + 3 := cdawgSize_altWord_base hab hac hbc hm (Or.inl ⟨rfl, rfl⟩)
  have h2 : cdawgSize (b :: T) = 4 * m + 4 := by
    have heq : b :: T = altWord a b c 1 m (m + 1) [] := by
      dsimp only [T]; rw [altWord_eq, altWord_eq]; simp [List.append_assoc]
    rw [heq]
    exact cdawgSize_altWord_ins_edited hab hac hbc hm
  exact ⟨hlen, h1, h2, by omega⟩

/-- Sensitivity lower bound for `AS_LeftIns` (Theorem 2, `main.tex:479`): whenever `|α| ≥ 3`,
for every `m ≥ 1` with `n = 4m + 3` and `e = 2m + 3`, `e - 2 ≤ AS_LeftIns(e, n)`. -/
theorem le_asLeftIns [Fintype α] (hσ : 3 ≤ Fintype.card α) {m : ℕ} (hm : 1 ≤ m) :
    ((((2 * m + 3 : ℕ) : ℤ) - 2 : ℤ) : WithBot ℤ) ≤ asLeftIns α (4 * m + 3) (2 * m + 3) := by
  obtain ⟨a, b, c, hab, hac, hbc⟩ := exists_three_distinct hσ
  have hlb := lowerbound_insertion hab hac hbc hm
  rw [le_asLeftIns_iff]
  exact ⟨altWord a b c 0 m (m + 1) [], hlb.1, hlb.2.1, b, by omega⟩

/-- Helper: exact CDAWG size of `S = b (ab)^m c (ab)^m` (Theorem 4 edited string):
`e(S) = 4m + 2`. -/
theorem cdawgSize_altWord_del_edited {a b c : α} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    {m : ℕ} (hm : 1 ≤ m) :
    cdawgSize (altWord a b c 1 m m []) = 4 * m + 2 := by
  let W := altWord a b c 1 m m []
  have hM : maximalSubstrings W =
      insert [] (insert W ((Finset.Icc 1 m).image (abPow a b) ∪
        (Finset.range m).image (fun i ↦ b :: abPow a b i))) := by
    apply maximalSubstrings_altWord_two_families hab hac hbc (by omega)
    · intro i hi hu
      by_contra hgt
      have hc_not : c ∉ abPow a b i := by
        intro hc; rcases mem_abPow hc with h | h <;> [exact hac h.symm; exact hbc h.symm]
      rcases isInfix_altWord_of_ab hc_not (fun _ _ ↦ by simp)
          (isInfix_of_mem_maximalSubstrings hu) with hL | hR
      · rcases i with _ | i'
        · omega
        · have hlen := (isInfix_cons_a_replicate_b_append_abPow hab hL).length_le
          simp at hlen; omega
      · have hlen := hR.length_le; simp at hlen; omega
    · intro i hu
      by_contra hge
      rcases (mem_rightMaximal_iff.mp (mem_maximalSubstrings.mp hu).2).2 with hsuf | htwo
      · have := (suffix_bounds_altWord_nil hac hbc).2 i hsuf
        omega
      · have hsub : rightExts (b :: abPow a b i) W ⊆ {c} := by
          intro x hx
          simp only [Finset.mem_singleton]
          rcases mem_rightExts_cons_b_abPow_altWord hab hac hbc (by omega)
            (Or.inl rfl) hx with
            ⟨_, hlt⟩ | ⟨_, hr2, _⟩ | ⟨rfl, _⟩ | ⟨hxnil, _⟩
          · omega
          · omega
          · rfl
          · simp at hxnil
        have hle1 : (rightExts (b :: abPow a b i) W).card ≤ 1 := by
          simpa using Finset.card_le_card hsub
        dsimp only [W] at hle1
        omega
    · intro i hi
      rcases Finset.mem_Icc.mp hi with ⟨_, him⟩
      have hsuf : abPow a b i <:+ W := by
        rcases abPow_isSuffix_abPow a b him with ⟨p', hp'⟩
        exact ⟨b :: abPow a b m ++ [c] ++ p', by
          dsimp only [W]; rw [altWord_eq]; simp [List.append_assoc, ← hp']⟩
      rw [mem_maximalSubstrings, mem_leftMaximal_iff, mem_rightMaximal_iff]
      refine ⟨⟨hsuf.isInfix, Or.inr ?_⟩, ⟨hsuf.isInfix, Or.inl hsuf⟩⟩
      have hb_in : b ∈ leftExts (abPow a b i) W := by
        rw [mem_leftExts]
        rcases abPow_isPrefix_abPow a b him with ⟨s, hs⟩
        exact ⟨[], s ++ [c] ++ abPow a b m, by
          dsimp only [W]; rw [altWord_eq]; simp [List.append_assoc, ← hs]⟩
      have hc_in : c ∈ leftExts (abPow a b i) W := by
        rw [mem_leftExts]
        rcases abPow_isPrefix_abPow a b him with ⟨s, hs⟩
        exact ⟨b :: abPow a b m, s, by
          dsimp only [W]; rw [altWord_eq]; simp [List.append_assoc, ← hs]⟩
      have hsub : ({b, c} : Finset α) ⊆ leftExts (abPow a b i) W := by
        intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl <;> assumption
      simpa [Finset.card_pair hbc] using Finset.card_le_card hsub
    · intro i hi
      have hilt : i < m := Finset.mem_range.mp hi
      have hpref : b :: abPow a b i <+: W := by
        rcases abPow_isPrefix_abPow a b (show i ≤ m by omega) with ⟨s, hs⟩
        exact ⟨s ++ [c] ++ abPow a b m, by
          dsimp only [W]; rw [altWord_eq]; simp [List.append_assoc, ← hs]⟩
      have hsuf : b :: abPow a b i <:+ W := by
        rcases cons_b_abPow_isSuffix_abPow a b hilt with ⟨p', hp'⟩
        exact ⟨b :: abPow a b m ++ [c] ++ p', by
          dsimp only [W]; rw [altWord_eq]; simp [List.append_assoc, ← hp']⟩
      rw [mem_maximalSubstrings, mem_leftMaximal_iff, mem_rightMaximal_iff]
      exact ⟨⟨hpref.isInfix, Or.inl hpref⟩, ⟨hpref.isInfix, Or.inl hsuf⟩⟩
  have hd_S₁_lt : ∀ i ∈ Finset.Icc 1 (m - 1), outDegree W (abPow a b i) = 2 := fun i hi ↦ by
    rcases Finset.mem_Icc.mp hi with ⟨hi1, him⟩
    exact outDegree_abPow_altWord_nil_eq_two hab hac hbc (by omega) hi1
      (by omega) (Or.inl (by omega))
  have hd_S₁_m : outDegree W (abPow a b m) = 1 := by
    rw [outDegree_eq_card_rightExts]
    have hre : rightExts (abPow a b m) W = {c} := by
      ext x; simp only [Finset.mem_singleton]
      constructor
      · intro hx
        rcases mem_rightExts_abPow_altWord hab hac hbc (by omega) hm (Or.inl rfl) hx with
          ⟨_, hlt⟩ | ⟨rfl, _⟩ | ⟨hxnil, _⟩
        · omega
        · rfl
        · simp at hxnil
      · intro hxc
        subst x
        rw [mem_rightExts]
        exact ⟨[b], abPow a b m, by dsimp only [W]; rw [altWord_eq]; simp [List.append_assoc]⟩
    rw [hre, Finset.card_singleton]
  have hd_S₂ : ∀ i ∈ Finset.range m, outDegree W (b :: abPow a b i) = 2 := by
    intro i hi
    have hilt : i < m := Finset.mem_range.mp hi
    rw [outDegree_eq_card_rightExts]
    have hre : rightExts (b :: abPow a b i) W = {a, c} := by
      ext x; simp only [Finset.mem_insert, Finset.mem_singleton]
      constructor
      · intro hx
        rcases mem_rightExts_cons_b_abPow_altWord hab hac hbc (by omega) (Or.inl rfl) hx with
          ⟨rfl, _⟩ | ⟨_, hr2, _⟩ | ⟨rfl, _⟩ | ⟨hxnil, _⟩
        · exact Or.inl rfl
        · omega
        · exact Or.inr rfl
        · simp at hxnil
      · rintro (hxa | hxc)
        · subst x
          rw [mem_rightExts]
          rcases abPow_append_a_isPrefix_abPow a b hilt with ⟨s, hs⟩
          exact ⟨[], s ++ [c] ++ abPow a b m, by
            dsimp only [W]; rw [altWord_eq]; simp [List.append_assoc, ← hs]⟩
        · subst x
          rw [mem_rightExts]
          rcases cons_b_abPow_isSuffix_abPow a b hilt with ⟨q', hq'⟩
          exact ⟨b :: q', abPow a b m, by
            dsimp only [W]; rw [altWord_eq]; simp [List.append_assoc, ← hq']⟩
    rw [hre, Finset.card_pair hac]
  rw [cdawgSize_altWord_two_families hab hac hbc (by omega) hM]
  have hsum1 : ∑ i ∈ Finset.Icc 1 m, outDegree W (abPow a b i) = 2 * m - 1 := by
    have hIcc : Finset.Icc 1 m = insert m (Finset.Icc 1 (m - 1)) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hIcc, Finset.sum_insert (by simp; omega), hd_S₁_m, Finset.sum_congr rfl hd_S₁_lt,
      Finset.sum_const_nat (fun _ _ ↦ rfl), Nat.card_Icc]
    omega
  have hsum2 : ∑ i ∈ Finset.range m, outDegree W (b :: abPow a b i) = 2 * m := by
    rw [Finset.sum_congr rfl hd_S₂, Finset.sum_const_nat (fun _ _ ↦ rfl), Finset.card_range]
    omega
  dsimp only [W] at hsum1 hsum2
  rw [hsum1, hsum2]
  omega

/-- Theorem 4 (`theo:lowerbound_deletion`, `main.tex:586-591`, Appendix A.2):
for pairwise distinct `a, b, c` and any `m ≥ 1`, `T = (ab)^{m+1} c (ab)^m` and `S = T.tail`
satisfy `|T| = 4m + 3`, `e(T) = 2m + 3`, `e(S) = 4m + 2`, and `e(S) - e(T) = e(T) - 4`. -/
theorem lowerbound_deletion {a b c : α} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    {m : ℕ} (hm : 1 ≤ m) :
    let T := altWord a b c 0 (m + 1) m []
    T.length = 4 * m + 3 ∧
      T ≠ [] ∧
      cdawgSize T = 2 * m + 3 ∧
      cdawgSize T.tail = 4 * m + 2 ∧
      (cdawgSize T.tail : ℤ) - (cdawgSize T : ℤ) = (cdawgSize T : ℤ) - 4 := by
  intro T
  have hlen : T.length = 4 * m + 3 := by dsimp only [T]; rw [altWord_eq]; simp; omega
  have hne : T ≠ [] := by intro h; rw [h] at hlen; simp at hlen
  have h1 : cdawgSize T = 2 * m + 3 := cdawgSize_altWord_base hab hac hbc hm (Or.inr ⟨rfl, rfl⟩)
  have h2 : cdawgSize T.tail = 4 * m + 2 := by
    have heq : T.tail = altWord a b c 1 m m [] := by
      dsimp only [T]; rw [altWord_eq, altWord_eq]; simp [List.append_assoc]
    rw [heq]
    exact cdawgSize_altWord_del_edited hab hac hbc hm
  exact ⟨hlen, hne, h1, h2, by omega⟩

/-- Sensitivity lower bound for `AS_LeftDel` (Theorem 4, `main.tex:590`): whenever `|α| ≥ 3`,
for every `m ≥ 1` with `n = 4m + 3` and `e = 2m + 3`, `e - 4 ≤ AS_LeftDel(e, n)`. -/
theorem le_asLeftDel [Fintype α] (hσ : 3 ≤ Fintype.card α) {m : ℕ} (hm : 1 ≤ m) :
    ((((2 * m + 3 : ℕ) : ℤ) - 4 : ℤ) : WithBot ℤ) ≤ asLeftDel α (4 * m + 3) (2 * m + 3) := by
  obtain ⟨a, b, c, hab, hac, hbc⟩ := exists_three_distinct hσ
  have hlb := lowerbound_deletion hab hac hbc hm
  rw [le_asLeftDel_iff]
  exact ⟨altWord a b c 0 (m + 1) m [], hlb.1, hlb.2.2.1, hlb.2.1, by omega⟩

/-- Helper: exact CDAWG size of `T' = bb (ab)^m c (ab)^m` (Theorem 6 edited string):
`e(T') = 4m + 3`. -/
theorem cdawgSize_altWord_sub_edited {a b c : α} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    {m : ℕ} (hm : 1 ≤ m) :
    cdawgSize (altWord a b c 2 m m []) = 4 * m + 3 := by
  let W := altWord a b c 2 m m []
  have hM : maximalSubstrings W =
      insert [] (insert W ((Finset.Icc 1 m).image (abPow a b) ∪
        (Finset.range m).image (fun i ↦ b :: abPow a b i))) := by
    apply maximalSubstrings_altWord_two_families hab hac hbc (by omega)
    · intro i hi hu
      by_contra hgt
      have hc_not : c ∉ abPow a b i := by
        intro hc; rcases mem_abPow hc with h | h <;> [exact hac h.symm; exact hbc h.symm]
      rcases isInfix_altWord_of_ab hc_not (fun _ _ ↦ by simp)
          (isInfix_of_mem_maximalSubstrings hu) with hL | hR
      · rcases i with _ | i'
        · omega
        · have hlen := (isInfix_cons_a_replicate_b_append_abPow hab hL).length_le
          simp at hlen; omega
      · have hlen := hR.length_le; simp at hlen; omega
    · intro i hu
      by_contra hge
      rcases (mem_rightMaximal_iff.mp (mem_maximalSubstrings.mp hu).2).2 with hsuf | htwo
      · have := (suffix_bounds_altWord_nil hac hbc).2 i hsuf
        omega
      · have hsub : rightExts (b :: abPow a b i) W ⊆ {c} := by
          intro x hx
          simp only [Finset.mem_singleton]
          rcases mem_rightExts_cons_b_abPow_altWord hab hac hbc (by omega)
            (Or.inl rfl) hx with
            ⟨_, hlt⟩ | ⟨_, _, hi0⟩ | ⟨rfl, _⟩ | ⟨hxnil, _⟩
          · omega
          · omega
          · rfl
          · simp at hxnil
        have hle1 : (rightExts (b :: abPow a b i) W).card ≤ 1 := by
          simpa using Finset.card_le_card hsub
        dsimp only [W] at hle1
        omega
    · intro i hi
      rcases Finset.mem_Icc.mp hi with ⟨_, him⟩
      have hsuf : abPow a b i <:+ W := by
        rcases abPow_isSuffix_abPow a b him with ⟨p', hp'⟩
        exact ⟨b :: b :: abPow a b m ++ [c] ++ p', by
          dsimp only [W]; rw [altWord_eq]; simp [List.append_assoc, ← hp']⟩
      rw [mem_maximalSubstrings, mem_leftMaximal_iff, mem_rightMaximal_iff]
      refine ⟨⟨hsuf.isInfix, Or.inr ?_⟩, ⟨hsuf.isInfix, Or.inl hsuf⟩⟩
      have hb_in : b ∈ leftExts (abPow a b i) W := by
        rw [mem_leftExts]
        rcases abPow_isPrefix_abPow a b him with ⟨s, hs⟩
        exact ⟨[b], s ++ [c] ++ abPow a b m, by
          dsimp only [W]; rw [altWord_eq]; simp [List.append_assoc, ← hs]⟩
      have hc_in : c ∈ leftExts (abPow a b i) W := by
        rw [mem_leftExts]
        rcases abPow_isPrefix_abPow a b him with ⟨s, hs⟩
        exact ⟨b :: b :: abPow a b m, s, by
          dsimp only [W]; rw [altWord_eq]; simp [List.append_assoc, ← hs]⟩
      have hsub : ({b, c} : Finset α) ⊆ leftExts (abPow a b i) W := by
        intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl <;> assumption
      simpa [Finset.card_pair hbc] using Finset.card_le_card hsub
    · intro i hi
      have hilt : i < m := Finset.mem_range.mp hi
      have hsuf : b :: abPow a b i <:+ W := by
        rcases cons_b_abPow_isSuffix_abPow a b hilt with ⟨p', hp'⟩
        exact ⟨b :: b :: abPow a b m ++ [c] ++ p', by
          dsimp only [W]; rw [altWord_eq]; simp [List.append_assoc, ← hp']⟩
      rw [mem_maximalSubstrings, mem_leftMaximal_iff, mem_rightMaximal_iff]
      refine ⟨⟨hsuf.isInfix, Or.inr ?_⟩, ⟨hsuf.isInfix, Or.inl hsuf⟩⟩
      have hb_in : b ∈ leftExts (b :: abPow a b i) W := by
        rw [mem_leftExts]
        rcases abPow_isPrefix_abPow a b (show i ≤ m by omega) with ⟨s, hs⟩
        exact ⟨[], s ++ [c] ++ abPow a b m, by
          dsimp only [W]; rw [altWord_eq]; simp [List.append_assoc, ← hs]⟩
      have ha_in : a ∈ leftExts (b :: abPow a b i) W := by
        rw [mem_leftExts]
        rcases abPow_isPrefix_abPow a b (show i + 1 ≤ m by omega) with ⟨s, hs⟩
        exact ⟨b :: b :: abPow a b m ++ [c], s, by
          dsimp only [W]; rw [altWord_eq]; simp [List.append_assoc, ← hs]⟩
      have hsub : ({a, b} : Finset α) ⊆ leftExts (b :: abPow a b i) W := by
        intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl <;> assumption
      simpa [Finset.card_pair hab] using Finset.card_le_card hsub
  have hd_S₁_lt : ∀ i ∈ Finset.Icc 1 (m - 1), outDegree W (abPow a b i) = 2 := fun i hi ↦ by
    rcases Finset.mem_Icc.mp hi with ⟨hi1, him⟩
    exact outDegree_abPow_altWord_nil_eq_two hab hac hbc (by omega) hi1
      (by omega) (Or.inl (by omega))
  have hd_S₁_m : outDegree W (abPow a b m) = 1 := by
    rw [outDegree_eq_card_rightExts]
    have hre : rightExts (abPow a b m) W = {c} := by
      ext x; simp only [Finset.mem_singleton]
      constructor
      · intro hx
        rcases mem_rightExts_abPow_altWord hab hac hbc (by omega) hm (Or.inl rfl) hx with
          ⟨_, hlt⟩ | ⟨rfl, _⟩ | ⟨hxnil, _⟩
        · omega
        · rfl
        · simp at hxnil
      · intro hxc
        subst x
        rw [mem_rightExts]
        exact ⟨[b, b], abPow a b m, by dsimp only [W]; rw [altWord_eq]; simp [List.append_assoc]⟩
    rw [hre, Finset.card_singleton]
  have hd_S₂_zero : outDegree W [b] = 3 := by
    rw [outDegree_eq_card_rightExts]
    have hre : rightExts [b] W = {a, b, c} := by
      ext x; simp only [Finset.mem_insert, Finset.mem_singleton]
      constructor
      · intro hx
        rcases mem_rightExts_cons_b_abPow_altWord hab hac hbc (by omega)
          (Or.inl rfl) (i := 0) hx with
          ⟨rfl, _⟩ | ⟨rfl, _, _⟩ | ⟨rfl, _⟩ | ⟨hxnil, _⟩
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr rfl)
        · simp at hxnil
      · rintro (hxa | hxb | hxc)
        · subst x
          rw [mem_rightExts]
          rcases m with _ | m'
          · omega
          · exact ⟨[b], b :: abPow a b m' ++ [c] ++ abPow a b (m' + 1), by
              dsimp only [W]; rw [altWord_eq]; simp [List.append_assoc]⟩
        · subst x
          rw [mem_rightExts]
          exact ⟨[], abPow a b m ++ [c] ++ abPow a b m, by
            dsimp only [W]; rw [altWord_eq]; simp [List.append_assoc]⟩
        · subst x
          rw [mem_rightExts]
          rcases cons_b_abPow_isSuffix_abPow a b (i := 0) hm with ⟨q', hq'⟩
          exact ⟨b :: b :: q', abPow a b m, by
            dsimp only [W]; rw [altWord_eq]; simp [List.append_assoc, ← hq']⟩
    rw [hre, Finset.card_insert_of_notMem (by simp [hab, hac]), Finset.card_pair hbc]
  have hd_S₂_pos : ∀ i ∈ Finset.Icc 1 (m - 1), outDegree W (b :: abPow a b i) = 2 := by
    intro i hi
    rcases Finset.mem_Icc.mp hi with ⟨hi1, him⟩
    rw [outDegree_eq_card_rightExts]
    have hre : rightExts (b :: abPow a b i) W = {a, c} := by
      ext x; simp only [Finset.mem_insert, Finset.mem_singleton]
      constructor
      · intro hx
        rcases mem_rightExts_cons_b_abPow_altWord hab hac hbc (by omega) (Or.inl rfl) hx with
          ⟨rfl, _⟩ | ⟨_, _, hi0⟩ | ⟨rfl, _⟩ | ⟨hxnil, _⟩
        · exact Or.inl rfl
        · omega
        · exact Or.inr rfl
        · simp at hxnil
      · rintro (hxa | hxc)
        · subst x
          rw [mem_rightExts]
          rcases abPow_append_a_isPrefix_abPow a b (show i < m by omega) with ⟨s, hs⟩
          exact ⟨[b], s ++ [c] ++ abPow a b m, by
            dsimp only [W]; rw [altWord_eq]; simp [List.append_assoc, ← hs]⟩
        · subst x
          rw [mem_rightExts]
          rcases cons_b_abPow_isSuffix_abPow a b (show i < m by omega) with ⟨q', hq'⟩
          exact ⟨b :: b :: q', abPow a b m, by
            dsimp only [W]; rw [altWord_eq]; simp [List.append_assoc, ← hq']⟩
    rw [hre, Finset.card_pair hac]
  rw [cdawgSize_altWord_two_families hab hac hbc (by omega) hM]
  have hsum1 : ∑ i ∈ Finset.Icc 1 m, outDegree W (abPow a b i) = 2 * m - 1 := by
    have hIcc : Finset.Icc 1 m = insert m (Finset.Icc 1 (m - 1)) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hIcc, Finset.sum_insert (by simp; omega), hd_S₁_m, Finset.sum_congr rfl hd_S₁_lt,
      Finset.sum_const_nat (fun _ _ ↦ rfl), Nat.card_Icc]
    omega
  have hsum2 : ∑ i ∈ Finset.range m, outDegree W (b :: abPow a b i) = 2 * m + 1 := by
    have hrange : Finset.range m = insert 0 (Finset.Icc 1 (m - 1)) := by
      ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
    rw [hrange, Finset.sum_insert (by simp), abPow_zero, hd_S₂_zero,
      Finset.sum_congr rfl hd_S₂_pos, Finset.sum_const_nat (fun _ _ ↦ rfl), Nat.card_Icc]
    omega
  dsimp only [W] at hsum1 hsum2
  rw [hsum1, hsum2]
  omega

/-- Theorem 6 (`theo:lowerbound_substitution`, `main.tex:745-750`, Appendix A.3):
for pairwise distinct `a, b, c` and any `m ≥ 1`, `T = (ab)^{m+1} c (ab)^m` and
`T' = b :: T.tail = bb (ab)^m c (ab)^m` satisfy `|T| = 4m + 3`, `e(T) = 2m + 3`,
`e(T') = 4m + 3`, and `e(T') - e(T) = e(T) - 3`. -/
theorem lowerbound_substitution {a b c : α} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    {m : ℕ} (hm : 1 ≤ m) :
    let T := altWord a b c 0 (m + 1) m []
    T.length = 4 * m + 3 ∧
      T.head? = some a ∧
      cdawgSize T = 2 * m + 3 ∧
      cdawgSize (b :: T.tail) = 4 * m + 3 ∧
      (cdawgSize (b :: T.tail) : ℤ) - (cdawgSize T : ℤ) = (cdawgSize T : ℤ) - 3 := by
  intro T
  have hlen : T.length = 4 * m + 3 := by dsimp only [T]; rw [altWord_eq]; simp; omega
  have hhead : T.head? = some a := by dsimp only [T]; rw [altWord_eq]; simp
  have h1 : cdawgSize T = 2 * m + 3 := cdawgSize_altWord_base hab hac hbc hm (Or.inr ⟨rfl, rfl⟩)
  have h2 : cdawgSize (b :: T.tail) = 4 * m + 3 := by
    have heq : b :: T.tail = altWord a b c 2 m m [] := by
      dsimp only [T]; rw [altWord_eq, altWord_eq]; simp [List.append_assoc]
    rw [heq]
    exact cdawgSize_altWord_sub_edited hab hac hbc hm
  exact ⟨hlen, hhead, h1, h2, by omega⟩

/-- Sensitivity lower bound for `AS_LeftSub` (Theorem 6, `main.tex:749`): whenever `|α| ≥ 3`,
for every `m ≥ 1` with `n = 4m + 3` and `e = 2m + 3`, `e - 3 ≤ AS_LeftSub(e, n)`. -/
theorem le_asLeftSub [Fintype α] (hσ : 3 ≤ Fintype.card α) {m : ℕ} (hm : 1 ≤ m) :
    ((((2 * m + 3 : ℕ) : ℤ) - 3 : ℤ) : WithBot ℤ) ≤ asLeftSub α (4 * m + 3) (2 * m + 3) := by
  obtain ⟨a, b, c, hab, hac, hbc⟩ := exists_three_distinct hσ
  rcases lowerbound_substitution hab hac hbc hm with ⟨hlen, _, he1, he2, _⟩
  rw [le_asLeftSub_iff]
  let T := altWord a b c 0 (m + 1) m []
  have hTcons : T = a :: T.tail := by dsimp only [T]; rw [altWord_eq]; simp
  refine ⟨a, T.tail, by rwa [← hTcons], by rwa [← hTcons], b, hab.symm, ?_⟩
  rw [← hTcons]
  dsimp only [T] at he1 he2 ⊢
  omega

end Papers.arxiv_2303_01726
