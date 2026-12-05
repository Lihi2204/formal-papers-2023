module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Lisa Sauermann and Dmitrii Zakharov, "A Sharp Ramsey Theorem for Ordered Hypergraph Matchings",
arXiv:2309.04813, https://arxiv.org/abs/2309.04813 (Advances in Combinatorics 2025:6,
DOI: 10.19086/aic.2025.6). Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Mathlib.Combinatorics.Enumerative.Composition
public import Papers.arxiv_2309_04813.ChainContraction
public import Papers.arxiv_2309_04813.Defs
public import Papers.arxiv_2309_04813.Patterns

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Linarith

/-!
# Pattern Doubling and Class Bijections

Pattern-doubling bijection and product reindexing for the inductive proof of Theorem 4.1 in
Lisa Sauermann and Dmitrii Zakharov, *A Sharp Ramsey Theorem for Ordered Hypergraph Matchings*
(`arXiv:2309.04813`, `journal_version.tex`, Section 4, lines
581–590):

1. **Position collapse (`contractPos`)**: collapsing two positions `lo + 1` and `hi + 2` from
   `Fin (2 * (r' + 1))` onto `Fin (2 * r')`.
2. **Pattern doubling (`doublePattern`)**: duplicating the `j`-th occurrence of `A` and the
   `j`-th occurrence of `B` defines an injective map
   `doublePattern j : Pattern r' → Pattern (r' + 1)` that lifts
   `patternClass hr' (contractComp j c hb)` bijectively onto `patternClass hr c`.
3. **Product reindexing (`prod_patternClass_contractComp`,
   `prod_chainPatternUnion_contractChain`)**: reindexing products over pattern classes and
   maximal chain prefixes via `doublePattern`.

## Main declarations

- `contractPos`, `contractPos_le`, `contractPos_mid`, `contractPos_gt`.
- `doublePattern`, `doublePattern_letter_contractPos`, `doublePattern_letter_expand`,
  `doublePattern_injective`, `doublePattern_patternOfCompSign`,
  `mem_patternClass_iff_exists_doublePattern`, `prod_patternClass_contractComp`,
  `doublePattern_mem_chainPatternUnion`, `prod_chainPatternUnion_contractChain`.

## Source correspondence

All references are to `journal_version.tex`:
- Section 4 (Proof of Theorem 4.1, lines 581–586): `doublePattern`, `doublePattern_injective`,
  `mem_patternClass_iff_exists_doublePattern`, `prod_chainPatternUnion_contractChain`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2309_04813

open Finset

/-! ### Index contraction and expansion helpers -/

section Helpers

/-- Collapse two duplicated positions (`lo + 1` and `hi + 2`) in `Fin (2 * (r' + 1))` onto
`Fin (2 * r')`. -/
def contractPos {r' : ℕ} (lo hi : ℕ) (hlo : lo < 2 * r') (_hhi : hi < 2 * r')
    (k : Fin (2 * (r' + 1))) : Fin (2 * r') :=
  if h1 : k.1 ≤ lo then ⟨k.1, lt_of_le_of_lt h1 hlo⟩
  else if _h2 : k.1 ≤ hi + 1 then ⟨k.1 - 1, by omega⟩
  else ⟨k.1 - 2, by omega⟩

theorem contractPos_le {r' : ℕ} (lo hi : ℕ) (hlo : lo < 2 * r') (hhi : hi < 2 * r')
    {k : Fin (2 * (r' + 1))} (hk : k.1 ≤ lo) :
    contractPos lo hi hlo hhi k = ⟨k.1, lt_of_le_of_lt hk hlo⟩ := by
  dsimp only [contractPos]; rw [dite_eq_left hk]

theorem contractPos_mid {r' : ℕ} (lo hi : ℕ) (hlo : lo < 2 * r') (hhi : hi < 2 * r')
    {k : Fin (2 * (r' + 1))} (hk1 : ¬ k.1 ≤ lo) (hk2 : k.1 ≤ hi + 1) :
    contractPos lo hi hlo hhi k = ⟨k.1 - 1, by omega⟩ := by
  dsimp only [contractPos]; rw [dite_eq_right hk1, dite_eq_left hk2]

theorem contractPos_gt {r' : ℕ} (lo hi : ℕ) (hlo : lo < 2 * r') (hhi : hi < 2 * r')
    {k : Fin (2 * (r' + 1))} (hk1 : ¬ k.1 ≤ lo) (hk2 : ¬ k.1 ≤ hi + 1) :
    contractPos lo hi hlo hhi k = ⟨k.1 - 2, by omega⟩ := by
  dsimp only [contractPos]; rw [dite_eq_right hk1, dite_eq_right hk2]

private def expandPos {r' : ℕ} (lo hi : ℕ) (m : Fin (2 * r')) : Fin (2 * (r' + 1)) :=
  if m.1 ≤ lo then ⟨m.1, by omega⟩
  else if m.1 ≤ hi then ⟨m.1 + 1, by omega⟩
  else ⟨m.1 + 2, by omega⟩

private lemma expandPos_strictMono {r' : ℕ} (lo hi : ℕ) :
    StrictMono (expandPos (r' := r') lo hi) := by
  intro a b hab
  change a.1 < b.1 at hab
  change (expandPos lo hi a).1 < (expandPos lo hi b).1
  dsimp only [expandPos]
  by_cases ha1 : a.1 ≤ lo <;> by_cases hb1 : b.1 ≤ lo <;>
    by_cases ha2 : a.1 ≤ hi <;> by_cases hb2 : b.1 ≤ hi <;>
    simp only [ha1, hb1, ha2, hb2, ↓reduceIte] <;> omega

private lemma contractPos_expandPos {r' : ℕ} (lo hi : ℕ) (hlo : lo < 2 * r') (hhi : hi < 2 * r')
    (m : Fin (2 * r')) :
    contractPos lo hi hlo hhi (expandPos lo hi m) = m := by
  by_cases h1 : m.1 ≤ lo
  · have he : expandPos lo hi m = ⟨m.1, by omega⟩ := by
      dsimp only [expandPos]; rw [ite_eq_left h1]
    rw [he, contractPos_le lo hi hlo hhi h1]
  · by_cases h2 : m.1 ≤ hi
    · have he : expandPos lo hi m = ⟨m.1 + 1, by omega⟩ := by
        dsimp only [expandPos]; rw [ite_eq_right h1, ite_eq_left h2]
      rw [he, contractPos_mid lo hi hlo hhi (by dsimp only; omega) (by dsimp only; omega)]
      exact Fin.ext (by dsimp only; omega)
    · have he : expandPos lo hi m = ⟨m.1 + 2, by omega⟩ := by
        dsimp only [expandPos]; rw [ite_eq_right h1, ite_eq_right h2]
      rw [he, contractPos_gt lo hi hlo hhi (by dsimp only; omega) (by dsimp only; omega)]
      exact Fin.ext (by dsimp only; omega)

private def survPos {r' : ℕ} (lo hi : ℕ) (m : Fin (2 * r')) : Fin (2 * (r' + 1)) :=
  if m.1 < lo then ⟨m.1, by omega⟩
  else if m.1 < hi then ⟨m.1 + 1, by omega⟩
  else ⟨m.1 + 2, by omega⟩

private lemma survPos_strictMono {r' : ℕ} (lo hi : ℕ) :
    StrictMono (survPos (r' := r') lo hi) := by
  intro a b hab
  change a.1 < b.1 at hab
  change (survPos lo hi a).1 < (survPos lo hi b).1
  dsimp only [survPos]
  by_cases ha1 : a.1 < lo <;> by_cases hb1 : b.1 < lo <;>
    by_cases ha2 : a.1 < hi <;> by_cases hb2 : b.1 < hi <;>
    simp only [ha1, hb1, ha2, hb2, ↓reduceIte] <;> omega

private lemma contractPos_survPos {r' : ℕ} (lo hi : ℕ) (hlo : lo < 2 * r') (hhi : hi < 2 * r')
    (m : Fin (2 * r')) :
    contractPos lo hi hlo hhi (survPos lo hi m) = m := by
  by_cases h1 : m.1 < lo
  · have hs : survPos lo hi m = ⟨m.1, by omega⟩ := by
      dsimp only [survPos]; rw [ite_eq_left h1]
    rw [hs, contractPos_le lo hi hlo hhi (by dsimp only; omega)]
  · by_cases h2 : m.1 < hi
    · have hs : survPos lo hi m = ⟨m.1 + 1, by omega⟩ := by
        dsimp only [survPos]; rw [ite_eq_right h1, ite_eq_left h2]
      rw [hs, contractPos_mid lo hi hlo hhi (by dsimp only; omega) (by dsimp only; omega)]
      exact Fin.ext (by dsimp only; omega)
    · have hs : survPos lo hi m = ⟨m.1 + 2, by omega⟩ := by
        dsimp only [survPos]; rw [ite_eq_right h1, ite_eq_right h2]
      rw [hs, contractPos_gt lo hi hlo hhi (by dsimp only; omega) (by dsimp only; omega)]
      exact Fin.ext (by dsimp only; omega)

private lemma count_lt_orderEmbOfFin {n m : ℕ} (S : Finset (Fin n)) (hm : S.card = m)
    (j : Fin m) (P : Fin n → Bool) (b : Bool)
    (hS : S = Finset.univ.filter (fun k : Fin n ↦ P k = b)) :
    (Finset.univ.filter (fun k : Fin n ↦ k < S.orderEmbOfFin hm j ∧ P k = b)).card = j.1 := by
  let emb := S.orderEmbOfFin hm
  have himg : Finset.univ.filter (fun k : Fin n ↦ k < emb j ∧ P k = b) =
      (Finset.univ.filter (fun t : Fin m ↦ t < j)).map emb.toEmbedding := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
      RelEmbedding.coe_toEmbedding]
    constructor
    · rintro ⟨hk_lt, hkb⟩
      have hk_mem : k ∈ Set.range emb := by
        rw [Finset.range_orderEmbOfFin, hS]
        exact Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hkb⟩)
      rcases hk_mem with ⟨t, rfl⟩
      exact ⟨t, emb.lt_iff_lt.mp hk_lt, rfl⟩
    · rintro ⟨t, ht, rfl⟩
      have hmem : emb t ∈ S := Finset.orderEmbOfFin_mem S hm t
      rw [hS, Finset.mem_filter] at hmem
      exact ⟨emb.strictMono ht, hmem.2⟩
  rw [himg, Finset.card_map]
  have hval : (Finset.univ.filter (fun t : Fin m ↦ t < j)).image Fin.val = Finset.range j.1 := by
    ext x
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_range]
    exact ⟨fun ⟨t, ht, h⟩ ↦ h ▸ ht, fun hx ↦ ⟨⟨x, lt_trans hx j.isLt⟩, hx, rfl⟩⟩
  rw [← Finset.card_image_of_injective _ Fin.val_injective, hval, Finset.card_range]

end Helpers

/-! ### Doubling $r'$-patterns (`doublePattern`) and class bijections -/

section DoublePattern

/-- Doubling preserves the leading `A` letter of a pattern. -/
theorem doublePattern_starts_with_A {r' : ℕ} (j : Fin r') (P' : Pattern r') :
    let posA := (Finset.univ.filter (fun k : Fin (2 * r') ↦ P'.letter k = true)).orderEmbOfFin
      P'.count_A
    let posB := (Finset.univ.filter (fun k : Fin (2 * r') ↦ P'.letter k = false)).orderEmbOfFin
      P'.count_B
    let lo : ℕ := min (posA j).1 (posB j).1
    let hi : ℕ := max (posA j).1 (posB j).1
    ∀ hr2 : 0 < 2 * (r' + 1),
      P'.letter (contractPos lo hi (min_lt_of_left_lt (posA j).isLt)
        (max_lt (posA j).isLt (posB j).isLt) ⟨0, hr2⟩) = true := by
  intro posA posB lo hi hr2
  have h0_lt : 0 < 2 * r' := by have := j.isLt; omega
  rw [contractPos_le lo hi _ _ (Nat.zero_le lo)]
  exact P'.starts_with_A h0_lt

/-- Doubling inserts one additional `A` into the length-`2 * (r' + 1)` pattern. -/
theorem doublePattern_count_A {r' : ℕ} (j : Fin r') (P' : Pattern r') :
    let posA := (Finset.univ.filter (fun k : Fin (2 * r') ↦ P'.letter k = true)).orderEmbOfFin
      P'.count_A
    let posB := (Finset.univ.filter (fun k : Fin (2 * r') ↦ P'.letter k = false)).orderEmbOfFin
      P'.count_B
    let lo : ℕ := min (posA j).1 (posB j).1
    let hi : ℕ := max (posA j).1 (posB j).1
    let hlo_lt := min_lt_of_left_lt (posA j).isLt
    let hhi_lt := max_lt (posA j).isLt (posB j).isLt
    (Finset.univ.filter (fun k : Fin (2 * (r' + 1)) ↦
      P'.letter (contractPos lo hi hlo_lt hhi_lt k) = true)).card = r' + 1 := by
  intro posA posB lo hi hlo_lt hhi_lt
  let pA : Fin (2 * r') := posA j
  let pB : Fin (2 * r') := posB j
  have hne_pAB : pA.1 ≠ pB.1 := fun h ↦ by
    have hpA_t : P'.letter pA = true :=
      (Finset.mem_filter.mp (Finset.orderEmbOfFin_mem _ P'.count_A j)).2
    have hpB_f : P'.letter pB = false :=
      (Finset.mem_filter.mp (Finset.orderEmbOfFin_mem _ P'.count_B j)).2
    have htrue : P'.letter pB = true := (Fin.ext h) ▸ hpA_t
    rw [htrue] at hpB_f
    exact Bool.noConfusion hpB_f
  have hletter_xor : P'.letter ⟨lo, hlo_lt⟩ ≠ P'.letter ⟨hi, hhi_lt⟩ := by
    have hpA_t : P'.letter pA = true :=
      (Finset.mem_filter.mp (Finset.orderEmbOfFin_mem _ P'.count_A j)).2
    have hpB_f : P'.letter pB = false :=
      (Finset.mem_filter.mp (Finset.orderEmbOfFin_mem _ P'.count_B j)).2
    rcases lt_or_gt_of_ne hne_pAB with hlt | hlt
    · have hlo_eq : (⟨lo, hlo_lt⟩ : Fin (2 * r')) = pA := Fin.ext (min_eq_left hlt.le)
      have hhi_eq : (⟨hi, hhi_lt⟩ : Fin (2 * r')) = pB := Fin.ext (max_eq_right hlt.le)
      rw [hlo_eq, hhi_eq, hpA_t, hpB_f]; decide
    · have hlo_eq : (⟨lo, hlo_lt⟩ : Fin (2 * r')) = pB := Fin.ext (min_eq_right hlt.le)
      have hhi_eq : (⟨hi, hhi_lt⟩ : Fin (2 * r')) = pA := Fin.ext (max_eq_left hlt.le)
      rw [hlo_eq, hhi_eq, hpB_f, hpA_t]; decide
  let origSet := Finset.univ.filter (fun k : Fin (2 * r') ↦ P'.letter k = true)
  let expandIdx : Fin (2 * r') ↪ Fin (2 * (r' + 1)) :=
    ⟨expandPos lo hi, (expandPos_strictMono lo hi).injective⟩
  let insIdx : Fin (2 * (r' + 1)) :=
    if P'.letter ⟨lo, hlo_lt⟩ = true then ⟨lo + 1, by omega⟩ else ⟨hi + 2, by omega⟩
  have hins_not_mem : insIdx ∉ origSet.map expandIdx := by
    intro hmem
    rcases Finset.mem_map.mp hmem with ⟨m, _, hm⟩
    have hv : insIdx.1 = (expandPos lo hi m).1 := congrArg Fin.val hm.symm
    dsimp only [insIdx, expandPos] at hv
    by_cases hlo_t : P'.letter ⟨lo, hlo_lt⟩ = true <;> by_cases hm1 : m.1 ≤ lo <;>
      by_cases hm2 : m.1 ≤ hi <;>
      simp only [hlo_t, hm1, hm2, ↓reduceIte, Bool.false_eq_true] at hv <;> omega
  have hins_true : P'.letter (contractPos lo hi hlo_lt hhi_lt insIdx) = true := by
    dsimp only [insIdx]
    by_cases hlo_t : P'.letter ⟨lo, hlo_lt⟩ = true
    · rw [ite_eq_left hlo_t,
        contractPos_mid lo hi hlo_lt hhi_lt (by dsimp only; omega) (by dsimp only; omega)]
      simpa [Fin.ext_iff] using hlo_t
    · have hlo_f : P'.letter ⟨lo, hlo_lt⟩ = false := Bool.eq_false_iff.mpr hlo_t
      have hhi_t : P'.letter ⟨hi, hhi_lt⟩ = true :=
        Bool.eq_true_of_ne_false (fun h ↦ hletter_xor (hlo_f.trans h.symm))
      rw [ite_eq_right hlo_t,
        contractPos_gt lo hi hlo_lt hhi_lt (by dsimp only; omega) (by dsimp only; omega)]
      simpa [Fin.ext_iff] using hhi_t
  have hunion : Finset.univ.filter (fun k : Fin (2 * (r' + 1)) ↦
      P'.letter (contractPos lo hi hlo_lt hhi_lt k) = true) =
      insert insIdx (origSet.map expandIdx) := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_map, origSet]
    constructor
    · intro hk
      by_cases h1 : k.1 ≤ lo
      · right
        refine ⟨⟨k.1, lt_of_le_of_lt h1 hlo_lt⟩, ?_, Fin.ext ?_⟩
        · rwa [contractPos_le lo hi hlo_lt hhi_lt h1] at hk
        · dsimp only [expandIdx, Function.Embedding.coeFn_mk, expandPos]
          rw [ite_eq_left h1]
      · by_cases h2 : k.1 = lo + 1
        · left
          rw [contractPos_mid lo hi hlo_lt hhi_lt h1 (by omega)] at hk
          have hlo_t : P'.letter ⟨lo, hlo_lt⟩ = true := by
            rwa [show (⟨k.1 - 1, _⟩ : Fin (2 * r')) = ⟨lo, hlo_lt⟩ from
              Fin.ext (by dsimp only; omega)] at hk
          dsimp only [insIdx]; rw [ite_eq_left hlo_t]; exact Fin.ext h2
        · by_cases h3 : k.1 ≤ hi + 1
          · right
            refine ⟨⟨k.1 - 1, by omega⟩, ?_, Fin.ext ?_⟩
            · rwa [contractPos_mid lo hi hlo_lt hhi_lt h1 h3] at hk
            · dsimp only [expandIdx, Function.Embedding.coeFn_mk, expandPos]
              rw [ite_eq_right (by omega), ite_eq_left (by omega)]
              dsimp only; omega
          · by_cases h4 : k.1 = hi + 2
            · left
              rw [contractPos_gt lo hi hlo_lt hhi_lt h1 h3] at hk
              have hhi_t : P'.letter ⟨hi, hhi_lt⟩ = true := by
                rwa [show (⟨k.1 - 2, _⟩ : Fin (2 * r')) = ⟨hi, hhi_lt⟩ from
                  Fin.ext (by dsimp only; omega)] at hk
              have hlo_f : ¬ P'.letter ⟨lo, hlo_lt⟩ = true := fun h ↦
                hletter_xor (h.trans hhi_t.symm)
              dsimp only [insIdx]; rw [ite_eq_right hlo_f]; exact Fin.ext h4
            · right
              refine ⟨⟨k.1 - 2, by omega⟩, ?_, Fin.ext ?_⟩
              · rwa [contractPos_gt lo hi hlo_lt hhi_lt h1 h3] at hk
              · dsimp only [expandIdx, Function.Embedding.coeFn_mk, expandPos]
                rw [ite_eq_right (by omega), ite_eq_right (by omega)]
                dsimp only; omega
    · rintro (rfl | ⟨m, hm, rfl⟩)
      · exact hins_true
      · dsimp only [expandIdx, Function.Embedding.coeFn_mk]
        rwa [contractPos_expandPos lo hi hlo_lt hhi_lt m]
  rw [hunion, Finset.card_insert_of_notMem hins_not_mem, Finset.card_map,
    show origSet.card = r' from P'.count_A]

/-- Double the `j`-th occurrence of `A` and the `j`-th occurrence of `B` in a pattern
`P' : Pattern r'` to obtain a pattern `doublePattern j P' : Pattern (r' + 1)`.
Equivalently, `doublePattern j` inserts an `A` right adjacent to the `j`-th `A` and a `B` right
adjacent to the `j`-th `B`. -/
def doublePattern {r' : ℕ} (j : Fin r') (P' : Pattern r') : Pattern (r' + 1) :=
  let posA := (Finset.univ.filter (fun k : Fin (2 * r') ↦ P'.letter k = true)).orderEmbOfFin
    P'.count_A
  let posB := (Finset.univ.filter (fun k : Fin (2 * r') ↦ P'.letter k = false)).orderEmbOfFin
    P'.count_B
  let lo : ℕ := min (posA j).1 (posB j).1
  let hi : ℕ := max (posA j).1 (posB j).1
  { letter := fun k ↦
      P'.letter (contractPos lo hi (min_lt_of_left_lt (posA j).isLt)
        (max_lt (posA j).isLt (posB j).isLt) k)
    starts_with_A := doublePattern_starts_with_A j P'
    count_A := doublePattern_count_A j P' }

/-- Evaluation of `doublePattern j P'` via `contractPos`. -/
theorem doublePattern_letter_contractPos {r' : ℕ} (j : Fin r') (P' : Pattern r')
    (k : Fin (2 * (r' + 1))) :
    let posA := (Finset.univ.filter (fun k : Fin (2 * r') ↦ P'.letter k = true)).orderEmbOfFin
      P'.count_A
    let posB := (Finset.univ.filter (fun k : Fin (2 * r') ↦ P'.letter k = false)).orderEmbOfFin
      P'.count_B
    let lo : ℕ := min (posA j).1 (posB j).1
    let hi : ℕ := max (posA j).1 (posB j).1
    (doublePattern j P').letter k =
      P'.letter (contractPos lo hi (min_lt_of_left_lt (posA j).isLt)
        (max_lt (posA j).isLt (posB j).isLt) k) :=
  rfl

/-- Evaluational characterization of `doublePattern j P'` away from the two duplicated
positions `lo + 1` and `hi + 2`: reading at the expanded preimage indices recovers `P'.letter`. -/
theorem doublePattern_letter_expand {r' : ℕ} (j : Fin r') (P' : Pattern r')
    (m : Fin (2 * r')) :
    let posA := (Finset.univ.filter (fun k : Fin (2 * r') ↦ P'.letter k = true)).orderEmbOfFin
      P'.count_A
    let posB := (Finset.univ.filter (fun k : Fin (2 * r') ↦ P'.letter k = false)).orderEmbOfFin
      P'.count_B
    let lo : ℕ := min (posA j).1 (posB j).1
    let hi : ℕ := max (posA j).1 (posB j).1
    let idx : Fin (2 * (r' + 1)) :=
      if m.1 ≤ lo then ⟨m.1, by omega⟩
      else if m.1 ≤ hi then ⟨m.1 + 1, by omega⟩
      else ⟨m.1 + 2, by omega⟩
    (doublePattern j P').letter idx = P'.letter m := by
  intro posA posB lo hi idx
  rw [doublePattern_letter_contractPos]
  change P'.letter (contractPos lo hi _ _ (expandPos lo hi m)) = P'.letter m
  rw [contractPos_expandPos lo hi _ _ m]

private noncomputable def letterOmit {r' : ℕ} (j : Fin r') (P : Pattern (r' + 1)) :
    Fin (2 * r') → Bool := by
  classical
  let posA := (Finset.univ.filter (fun k : Fin (2 * (r' + 1)) ↦
    P.letter k = true)).orderEmbOfFin P.count_A
  let posB := (Finset.univ.filter (fun k : Fin (2 * (r' + 1)) ↦
    P.letter k = false)).orderEmbOfFin P.count_B
  let pA : Fin (2 * (r' + 1)) := posA ⟨j.1, by omega⟩
  let pB : Fin (2 * (r' + 1)) := posB ⟨j.1, by omega⟩
  have hne : pA.1 ≠ pB.1 := fun h ↦ by
    have ht : P.letter pA = true :=
      (Finset.mem_filter.mp (Finset.orderEmbOfFin_mem _ P.count_A ⟨j.1, by omega⟩)).2
    have hf : P.letter pB = false :=
      (Finset.mem_filter.mp (Finset.orderEmbOfFin_mem _ P.count_B ⟨j.1, by omega⟩)).2
    have htrue : P.letter pB = true := (Fin.ext h) ▸ ht
    rw [htrue] at hf; exact Bool.noConfusion hf
  let rem : Finset (Fin (2 * (r' + 1))) := Finset.univ \ {pA, pB}
  have hrem : rem.card = 2 * r' := by
    have hpair : ({pA, pB} : Finset (Fin (2 * (r' + 1)))).card = 2 :=
      Finset.card_pair (Fin.val_ne_iff.mp hne)
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin,
      hpair]
    omega
  exact fun m ↦ P.letter (rem.orderEmbOfFin hrem m)

private lemma doublePattern_pos_eq_qPos {r' : ℕ} (j : Fin r') (P' : Pattern r') (b : Bool)
    (hb' : (Finset.univ.filter (fun k : Fin (2 * r') ↦ P'.letter k = b)).card = r')
    (hb : (Finset.univ.filter (fun k : Fin (2 * (r' + 1)) ↦
      (doublePattern j P').letter k = b)).card = r' + 1) :
    let posA' := (Finset.univ.filter (fun k : Fin (2 * r') ↦ P'.letter k = true)).orderEmbOfFin
      P'.count_A
    let posB' := (Finset.univ.filter (fun k : Fin (2 * r') ↦ P'.letter k = false)).orderEmbOfFin
      P'.count_B
    let lo : ℕ := min (posA' j).1 (posB' j).1
    let hi : ℕ := max (posA' j).1 (posB' j).1
    let p' := (Finset.univ.filter (fun k : Fin (2 * r') ↦ P'.letter k = b)).orderEmbOfFin hb' j
    (Finset.univ.filter (fun k : Fin (2 * (r' + 1)) ↦
      (doublePattern j P').letter k = b)).orderEmbOfFin hb ⟨j.1, by omega⟩ =
      if p'.1 = lo then ⟨lo, by have := (posA' j).isLt; omega⟩
      else ⟨hi + 1, by have := (posA' j).isLt; have := (posB' j).isLt; omega⟩ := by
  intro posA' posB' lo hi p'
  let P := doublePattern j P'
  let pA' := posA' j
  let pB' := posB' j
  have hlo_lt : lo < 2 * r' := min_lt_of_left_lt pA'.isLt
  have hhi_lt : hi < 2 * r' := max_lt pA'.isLt pB'.isLt
  have hne' : pA'.1 ≠ pB'.1 := fun h ↦ by
    have ht : P'.letter pA' = true :=
      (Finset.mem_filter.mp (Finset.orderEmbOfFin_mem _ P'.count_A j)).2
    have hf : P'.letter pB' = false :=
      (Finset.mem_filter.mp (Finset.orderEmbOfFin_mem _ P'.count_B j)).2
    have htrue : P'.letter pB' = true := (Fin.ext h) ▸ ht
    rw [htrue] at hf; exact Bool.noConfusion hf
  let expandIdx : Fin (2 * r') ↪o Fin (2 * (r' + 1)) :=
    OrderEmbedding.ofStrictMono (expandPos lo hi) (expandPos_strictMono lo hi)
  let q : Fin (2 * (r' + 1)) :=
    if p'.1 = lo then ⟨lo, by omega⟩ else ⟨hi + 1, by omega⟩
  let posB_loc := (Finset.univ.filter (fun k : Fin (2 * (r' + 1)) ↦ P.letter k = b)).orderEmbOfFin
    hb
  have hp'_or : p'.1 = lo ∨ p'.1 = hi := by
    cases b
    · have hp'_eq : p' = pB' := rfl
      have : pB'.1 = lo ∨ pB'.1 = hi := by dsimp only [lo, hi]; omega
      exact hp'_eq ▸ this
    · have hp'_eq : p' = pA' := rfl
      have : pA'.1 = lo ∨ pA'.1 = hi := by dsimp only [lo, hi]; omega
      exact hp'_eq ▸ this
  have hp'_let : P'.letter p' = b :=
    (Finset.mem_filter.mp (Finset.orderEmbOfFin_mem _ hb' j)).2
  have hq_let : P.letter q = b := by
    dsimp only [P, q]
    rw [doublePattern_letter_contractPos]
    rcases hp'_or with hlo | hhi
    · rw [ite_eq_left hlo, contractPos_le lo hi hlo_lt hhi_lt (le_refl lo)]
      rwa [show (⟨lo, hlo_lt⟩ : Fin (2 * r')) = p' from Fin.ext hlo.symm]
    · rw [ite_eq_right (by omega : p'.1 ≠ lo),
        contractPos_mid lo hi hlo_lt hhi_lt (by dsimp only; omega) (by dsimp only; omega)]
      rwa [show (⟨hi + 1 - 1, _⟩ : Fin (2 * r')) = p' from Fin.ext (by dsimp only; omega)]
  have hcount_lt_p' :
      (Finset.univ.filter (fun m : Fin (2 * r') ↦ m < p' ∧ P'.letter m = b)).card = j.1 :=
    count_lt_orderEmbOfFin _ hb' j P'.letter b rfl
  have hcount_lt_q :
      (Finset.univ.filter (fun k : Fin (2 * (r' + 1)) ↦ k < q ∧ P.letter k = b)).card = j.1 := by
    have himg :
        (Finset.univ.filter (fun m : Fin (2 * r') ↦ m < p' ∧ P'.letter m = b)).map
          expandIdx.toEmbedding =
        Finset.univ.filter (fun k : Fin (2 * (r' + 1)) ↦ k < q ∧ P.letter k = b) := by
      ext k
      simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
        RelEmbedding.coe_toEmbedding]
      constructor
      · rintro ⟨m, ⟨hm_lt, hm_b⟩, rfl⟩
        have heq_let : P.letter (expandIdx m) = P'.letter m := doublePattern_letter_expand j P' m
        refine ⟨?_, heq_let.trans hm_b⟩
        change (expandPos lo hi m).1 < q.1
        dsimp only [expandPos, q]
        rcases hp'_or with hlo | hhi
        · rw [ite_eq_left hlo]
          have hm1 : m.1 < lo := hlo ▸ hm_lt
          rw [ite_eq_left hm1.le]; exact hm1
        · rw [ite_eq_right (by omega : p'.1 ≠ lo)]
          have hm1 : m.1 < hi := hhi ▸ hm_lt
          split_ifs <;> dsimp only <;> omega
      · rintro ⟨hk_lt, hk_b⟩
        dsimp only [P] at hk_b
        rw [doublePattern_letter_contractPos] at hk_b
        rcases hp'_or with hlo | hhi
        · have hq_val : q.1 = lo := by dsimp only [q]; rw [ite_eq_left hlo]
          have hk_m : k.1 < lo := hq_val ▸ hk_lt
          rw [contractPos_le lo hi hlo_lt hhi_lt hk_m.le] at hk_b
          refine ⟨⟨k.1, by omega⟩, ⟨hk_m.trans_eq hlo.symm, hk_b⟩, Fin.ext ?_⟩
          dsimp only [expandIdx, OrderEmbedding.coe_ofStrictMono, expandPos]
          rw [ite_eq_left hk_m.le]
        · have hq_val : q.1 = hi + 1 := by dsimp only [q]; rw [ite_eq_right (by omega : p'.1 ≠ lo)]
          have hk_m : k.1 < hi + 1 := hq_val ▸ hk_lt
          have hk_not_dup : k.1 ≠ lo + 1 := by
            intro hdup
            have hpA_t : P'.letter pA' = true :=
              (Finset.mem_filter.mp (Finset.orderEmbOfFin_mem _ P'.count_A j)).2
            have hpB_f : P'.letter pB' = false :=
              (Finset.mem_filter.mp (Finset.orderEmbOfFin_mem _ P'.count_B j)).2
            have hlo_ne : P'.letter ⟨lo, hlo_lt⟩ ≠ b := by
              have h1 : P'.letter ⟨lo, hlo_lt⟩ ≠ P'.letter p' := by
                cases b
                · have hp'_eq : p' = pB' := rfl
                  have hlo_eq : (⟨lo, hlo_lt⟩ : Fin (2 * r')) = pA' := by
                    ext; dsimp only [lo]
                    rcases lt_or_gt_of_ne hne' with h | h
                    · exact min_eq_left h.le
                    · exfalso; have hpv : p'.1 = pB'.1 := rfl
                      have : hi = max pA'.1 pB'.1 := rfl; omega
                  rw [hlo_eq, hp'_eq, hpA_t, hpB_f]; decide
                · have hp'_eq : p' = pA' := rfl
                  have hlo_eq : (⟨lo, hlo_lt⟩ : Fin (2 * r')) = pB' := by
                    ext; dsimp only [lo]
                    rcases lt_or_gt_of_ne hne' with h | h
                    · exfalso; have hpv : p'.1 = pA'.1 := rfl
                      have : hi = max pA'.1 pB'.1 := rfl; omega
                    · exact min_eq_right h.le
                  rw [hlo_eq, hp'_eq, hpB_f, hpA_t]; decide
              rwa [hp'_let] at h1
            rw [contractPos_mid lo hi hlo_lt hhi_lt (by omega) hk_m.le] at hk_b
            have hk_lo : (⟨k.1 - 1, by omega⟩ : Fin (2 * r')) = ⟨lo, hlo_lt⟩ :=
              Fin.ext (by dsimp only; omega)
            rw [hk_lo] at hk_b
            exact hlo_ne hk_b
          by_cases hk_le : k.1 ≤ lo
          · rw [contractPos_le lo hi hlo_lt hhi_lt hk_le] at hk_b
            refine ⟨⟨k.1, by omega⟩, ⟨?_, hk_b⟩, Fin.ext ?_⟩
            · change k.1 < p'.1; omega
            · dsimp only [expandIdx, OrderEmbedding.coe_ofStrictMono, expandPos]
              rw [ite_eq_left hk_le]
          · rw [contractPos_mid lo hi hlo_lt hhi_lt hk_le hk_m.le] at hk_b
            refine ⟨⟨k.1 - 1, by omega⟩, ⟨?_, hk_b⟩, Fin.ext ?_⟩
            · change k.1 - 1 < p'.1; omega
            · dsimp only [expandIdx, OrderEmbedding.coe_ofStrictMono, expandPos]
              rw [ite_eq_right (by omega), ite_eq_left (by omega)]
              dsimp only; omega
    rw [← himg, Finset.card_map, hcount_lt_p']
  have himg_posB :
      (Finset.univ.filter (fun k : Fin (2 * (r' + 1)) ↦
        k < posB_loc ⟨j.1, by omega⟩ ∧ P.letter k = b)).card = j.1 :=
    count_lt_orderEmbOfFin _ hb ⟨j.1, by omega⟩ P.letter b rfl
  rcases lt_trichotomy (posB_loc ⟨j.1, by omega⟩) q with hlt | heq_pq | hgt
  · exfalso
    have hsub : Finset.univ.filter (fun k : Fin (2 * (r' + 1)) ↦
          k < posB_loc ⟨j.1, by omega⟩ ∧ P.letter k = b) ⊂
        Finset.univ.filter (fun k : Fin (2 * (r' + 1)) ↦ k < q ∧ P.letter k = b) := by
      refine Finset.ssubset_iff_subset_ne.mpr ⟨?_, fun h ↦ ?_⟩
      · intro k hk; rcases Finset.mem_filter.mp hk with ⟨_, h1, h2⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1.trans hlt, h2⟩
      · have hm : posB_loc ⟨j.1, by omega⟩ ∈ Finset.univ.filter
            (fun k : Fin (2 * (r' + 1)) ↦ k < q ∧ P.letter k = b) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt,
            (Finset.mem_filter.mp (Finset.orderEmbOfFin_mem _ hb ⟨j.1, by omega⟩)).2⟩
        rw [← h] at hm; exact lt_irrefl _ (Finset.mem_filter.mp hm).2.1
    have := Finset.card_lt_card hsub; omega
  · exact heq_pq
  · exfalso
    have hsub : Finset.univ.filter (fun k : Fin (2 * (r' + 1)) ↦ k < q ∧ P.letter k = b) ⊂
        Finset.univ.filter (fun k : Fin (2 * (r' + 1)) ↦
          k < posB_loc ⟨j.1, by omega⟩ ∧ P.letter k = b) := by
      refine Finset.ssubset_iff_subset_ne.mpr ⟨?_, fun h ↦ ?_⟩
      · intro k hk; rcases Finset.mem_filter.mp hk with ⟨_, h1, h2⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1.trans hgt, h2⟩
      · have hm : q ∈ Finset.univ.filter (fun k : Fin (2 * (r' + 1)) ↦
            k < posB_loc ⟨j.1, by omega⟩ ∧ P.letter k = b) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt, hq_let⟩
        rw [← h] at hm; exact lt_irrefl _ (Finset.mem_filter.mp hm).2.1
    have := Finset.card_lt_card hsub; omega

private lemma letterOmit_doublePattern {r' : ℕ} (j : Fin r') (P' : Pattern r') :
    letterOmit j (doublePattern j P') = P'.letter := by
  classical
  let P := doublePattern j P'
  let posA' := (Finset.univ.filter (fun k : Fin (2 * r') ↦ P'.letter k = true)).orderEmbOfFin
    P'.count_A
  let posB' := (Finset.univ.filter (fun k : Fin (2 * r') ↦ P'.letter k = false)).orderEmbOfFin
    P'.count_B
  let pA' := posA' j
  let pB' := posB' j
  let lo : ℕ := min pA'.1 pB'.1
  let hi : ℕ := max pA'.1 pB'.1
  have hlo_lt : lo < 2 * r' := min_lt_of_left_lt pA'.isLt
  have hhi_lt : hi < 2 * r' := max_lt pA'.isLt pB'.isLt
  have hne' : pA'.1 ≠ pB'.1 := fun h ↦ by
    have ht : P'.letter pA' = true :=
      (Finset.mem_filter.mp (Finset.orderEmbOfFin_mem _ P'.count_A j)).2
    have hf : P'.letter pB' = false :=
      (Finset.mem_filter.mp (Finset.orderEmbOfFin_mem _ P'.count_B j)).2
    have htrue : P'.letter pB' = true := (Fin.ext h) ▸ ht
    rw [htrue] at hf; exact Bool.noConfusion hf
  let posA := (Finset.univ.filter (fun k : Fin (2 * (r' + 1)) ↦
    P.letter k = true)).orderEmbOfFin P.count_A
  let posB := (Finset.univ.filter (fun k : Fin (2 * (r' + 1)) ↦
    P.letter k = false)).orderEmbOfFin P.count_B
  let pA : Fin (2 * (r' + 1)) := posA ⟨j.1, by omega⟩
  let pB : Fin (2 * (r' + 1)) := posB ⟨j.1, by omega⟩
  have hp_pair : ({pA, pB} : Finset (Fin (2 * (r' + 1)))) =
      {⟨lo, by omega⟩, ⟨hi + 1, by omega⟩} := by
    have hpA_eq := doublePattern_pos_eq_qPos j P' true P'.count_A P.count_A
    have hpB_eq := doublePattern_pos_eq_qPos j P' false P'.count_B P.count_B
    change pA = _ at hpA_eq
    change pB = _ at hpB_eq
    rw [hpA_eq, hpB_eq]
    rcases lt_or_gt_of_ne hne' with hlt | hlt
    · have h1 : pA'.1 = lo := (min_eq_left hlt.le).symm
      have h2 : pB'.1 ≠ lo := by dsimp only [lo]; omega
      rw [ite_eq_left h1, ite_eq_right h2]
    · have h1 : pA'.1 ≠ lo := by dsimp only [lo]; omega
      have h2 : pB'.1 = lo := (min_eq_right hlt.le).symm
      rw [ite_eq_right h1, ite_eq_left h2, Finset.pair_comm]
  have hlo_le : lo ≤ hi := min_le_max
  have hsurv_mem : ∀ m : Fin (2 * r'), survPos lo hi m ∈ Finset.univ \ {pA, pB} := by
    intro m
    rw [Finset.mem_sdiff, hp_pair, Finset.mem_insert, Finset.mem_singleton]
    refine ⟨Finset.mem_univ _, ?_⟩
    rintro (h | h) <;>
      by_cases hm1 : m.1 < lo
    · have hs : survPos lo hi m = ⟨m.1, by omega⟩ := by
        dsimp only [survPos]; rw [ite_eq_left hm1]
      rw [hs] at h; have hv := congr_arg Fin.val h; dsimp only at hv; omega
    · by_cases hm2 : m.1 < hi
      · have hs : survPos lo hi m = ⟨m.1 + 1, by omega⟩ := by
          dsimp only [survPos]; rw [ite_eq_right hm1, ite_eq_left hm2]
        rw [hs] at h; have hv := congr_arg Fin.val h; dsimp only at hv; omega
      · have hs : survPos lo hi m = ⟨m.1 + 2, by omega⟩ := by
          dsimp only [survPos]; rw [ite_eq_right hm1, ite_eq_right hm2]
        rw [hs] at h; have hv := congr_arg Fin.val h; dsimp only at hv; omega
    · have hs : survPos lo hi m = ⟨m.1, by omega⟩ := by
        dsimp only [survPos]; rw [ite_eq_left hm1]
      rw [hs] at h; have hv := congr_arg Fin.val h; dsimp only at hv; omega
    · by_cases hm2 : m.1 < hi
      · have hs : survPos lo hi m = ⟨m.1 + 1, by omega⟩ := by
          dsimp only [survPos]; rw [ite_eq_right hm1, ite_eq_left hm2]
        rw [hs] at h; have hv := congr_arg Fin.val h; dsimp only at hv; omega
      · have hs : survPos lo hi m = ⟨m.1 + 2, by omega⟩ := by
          dsimp only [survPos]; rw [ite_eq_right hm1, ite_eq_right hm2]
        rw [hs] at h; have hv := congr_arg Fin.val h; dsimp only at hv; omega
  have hne_lohi : (⟨lo, by omega⟩ : Fin (2 * (r' + 1))) ≠ ⟨hi + 1, by omega⟩ :=
    Fin.ne_of_val_ne (by dsimp only; omega)
  have hsurv_card : (Finset.univ \ {pA, pB} : Finset (Fin (2 * (r' + 1)))).card = 2 * r' := by
    rw [hp_pair, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
      Fintype.card_fin, Finset.card_pair hne_lohi]
    omega
  have hemb_eq : ((Finset.univ \ {pA, pB} : Finset (Fin (2 * (r' + 1)))).orderEmbOfFin
      hsurv_card : Fin (2 * r') → Fin (2 * (r' + 1))) = survPos lo hi :=
    (Finset.orderEmbOfFin_unique hsurv_card hsurv_mem (survPos_strictMono lo hi)).symm
  funext m
  change P.letter ((Finset.univ \ {pA, pB} : Finset (Fin (2 * (r' + 1)))).orderEmbOfFin
    _ m) = P'.letter m
  have heq_f : ∀ h1 h2,
      ((Finset.univ \ {pA, pB} : Finset (Fin (2 * (r' + 1)))).orderEmbOfFin h1) m =
      ((Finset.univ \ {pA, pB} : Finset (Fin (2 * (r' + 1)))).orderEmbOfFin h2) m :=
    fun _ _ ↦ rfl
  rw [heq_f _ hsurv_card, congr_fun hemb_eq m]
  dsimp only [P]
  rw [doublePattern_letter_contractPos, contractPos_survPos lo hi hlo_lt hhi_lt m]

/-- `doublePattern j` is injective on `Pattern r'`. -/
theorem doublePattern_injective {r' : ℕ} (j : Fin r') :
    Function.Injective (doublePattern j) := by
  intro P₁ P₂ heq
  ext k
  have hl := congr_fun (letterOmit_doublePattern j P₁) k
  have hr := congr_fun (letterOmit_doublePattern j P₂) k
  have h12 : letterOmit j (doublePattern j P₁) = letterOmit j (doublePattern j P₂) := by rw [heq]
  rw [← hl, h12, hr]

private lemma patternOfCompSign_block_card {r' : ℕ} (hr' : 0 < r') (c' : Composition r')
    (τ' : {τ' : Fin c'.length → Bool // τ' ⟨0, c'.length_pos_iff.mpr hr'⟩ = true})
    (b : Bool) (i : Fin c'.length) :
    (Finset.univ.filter (fun k : Fin (2 * r') ↦
      (2 * c'.sizeUpTo i.1 ≤ k.1 ∧ k.1 < 2 * c'.sizeUpTo i.1 + 2 * c'.blocksFun i) ∧
      (patternOfCompSign hr' c' τ').letter k = b)).card = c'.blocksFun i := by
  let P' := patternOfCompSign hr' c' τ'
  have hsi_le : c'.sizeUpTo i.1 + c'.blocksFun i ≤ r' := by
    rw [← c'.sizeUpTo_succ' i]; exact c'.sizeUpTo_le _
  cases hτ : τ'.1 i
  · by_cases hbe : b = false
    · subst hbe
      let embHalf : Fin (c'.blocksFun i) ↪ Fin (2 * r') :=
        ⟨fun t ↦ ⟨2 * c'.sizeUpTo i.1 + t.1, by omega⟩,
          fun u v h ↦ Fin.ext (by have := congr_arg Fin.val h; dsimp only at this; omega)⟩
      have himg : Finset.univ.map embHalf =
          Finset.univ.filter (fun k : Fin (2 * r') ↦
            (2 * c'.sizeUpTo i.1 ≤ k.1 ∧ k.1 < 2 * c'.sizeUpTo i.1 + 2 * c'.blocksFun i) ∧
            P'.letter k = false) := by
        ext k
        simp only [Finset.mem_map, Finset.mem_univ, true_and, Finset.mem_filter]
        constructor
        · rintro ⟨t, rfl⟩
          have hv : (embHalf t).1 = 2 * c'.sizeUpTo i.1 + t.1 := rfl
          refine ⟨⟨by rw [hv]; omega, by rw [hv]; omega⟩, ?_⟩
          have hfst := patternOfCompSign_firstHalf hr' c' τ' i t.1 t.isLt (by omega)
          have heq : embHalf t = ⟨2 * c'.sizeUpTo i.1 + t.1, by omega⟩ := rfl
          rw [heq]; exact hfst.trans hτ
        · rintro ⟨⟨hk1, hk2⟩, hkb⟩
          have hfirst : k.1 < 2 * c'.sizeUpTo i.1 + c'.blocksFun i := by
            by_contra hge
            have hsec := patternOfCompSign_secondHalf hr' c' τ' i
              (k.1 - (2 * c'.sizeUpTo i.1 + c'.blocksFun i)) (by omega) (by omega)
            have hkeq : (⟨2 * c'.sizeUpTo i.1 + c'.blocksFun i +
                (k.1 - (2 * c'.sizeUpTo i.1 + c'.blocksFun i)), by omega⟩ : Fin (2 * r')) = k :=
              Fin.ext (by dsimp only; omega)
            rw [hkeq] at hsec
            change P'.letter k = !(τ'.1 i) at hsec
            rw [hsec, hτ] at hkb
            exact Bool.noConfusion hkb
          refine ⟨⟨k.1 - 2 * c'.sizeUpTo i.1, by omega⟩, Fin.ext ?_⟩
          exact show 2 * c'.sizeUpTo i.1 + (k.1 - 2 * c'.sizeUpTo i.1) = k.1 by omega
      rw [← himg, Finset.card_map, Finset.card_univ, Fintype.card_fin]
    · have hb_t : b = true := Bool.eq_true_of_ne_false hbe
      subst hb_t
      let embHalf : Fin (c'.blocksFun i) ↪ Fin (2 * r') :=
        ⟨fun t ↦ ⟨2 * c'.sizeUpTo i.1 + c'.blocksFun i + t.1, by omega⟩,
          fun u v h ↦ Fin.ext (by have := congr_arg Fin.val h; dsimp only at this; omega)⟩
      have himg : Finset.univ.map embHalf =
          Finset.univ.filter (fun k : Fin (2 * r') ↦
            (2 * c'.sizeUpTo i.1 ≤ k.1 ∧ k.1 < 2 * c'.sizeUpTo i.1 + 2 * c'.blocksFun i) ∧
            P'.letter k = true) := by
        ext k
        simp only [Finset.mem_map, Finset.mem_univ, true_and, Finset.mem_filter]
        constructor
        · rintro ⟨t, rfl⟩
          have hv : (embHalf t).1 = 2 * c'.sizeUpTo i.1 + c'.blocksFun i + t.1 := rfl
          refine ⟨⟨by rw [hv]; omega, by rw [hv]; omega⟩, ?_⟩
          have hsec := patternOfCompSign_secondHalf hr' c' τ' i t.1 t.isLt (by omega)
          have heq : embHalf t = ⟨2 * c'.sizeUpTo i.1 + c'.blocksFun i + t.1, by omega⟩ := rfl
          rw [heq]; exact hsec.trans (by rw [hτ]; rfl)
        · rintro ⟨⟨hk1, hk2⟩, hkb⟩
          have hsec_ge : 2 * c'.sizeUpTo i.1 + c'.blocksFun i ≤ k.1 := by
            by_contra hlt
            have hfst := patternOfCompSign_firstHalf hr' c' τ' i
              (k.1 - 2 * c'.sizeUpTo i.1) (by omega) (by omega)
            have hkeq : (⟨2 * c'.sizeUpTo i.1 + (k.1 - 2 * c'.sizeUpTo i.1),
                by omega⟩ : Fin (2 * r')) = k := Fin.ext (by dsimp only; omega)
            rw [hkeq] at hfst
            change P'.letter k = τ'.1 i at hfst
            rw [hfst, hτ] at hkb
            exact Bool.noConfusion hkb
          refine ⟨⟨k.1 - (2 * c'.sizeUpTo i.1 + c'.blocksFun i), by omega⟩, Fin.ext ?_⟩
          exact show 2 * c'.sizeUpTo i.1 + c'.blocksFun i +
            (k.1 - (2 * c'.sizeUpTo i.1 + c'.blocksFun i)) = k.1 by omega
      rw [← himg, Finset.card_map, Finset.card_univ, Fintype.card_fin]
  · by_cases hbe : b = true
    · subst hbe
      let embHalf : Fin (c'.blocksFun i) ↪ Fin (2 * r') :=
        ⟨fun t ↦ ⟨2 * c'.sizeUpTo i.1 + t.1, by omega⟩,
          fun u v h ↦ Fin.ext (by have := congr_arg Fin.val h; dsimp only at this; omega)⟩
      have himg : Finset.univ.map embHalf =
          Finset.univ.filter (fun k : Fin (2 * r') ↦
            (2 * c'.sizeUpTo i.1 ≤ k.1 ∧ k.1 < 2 * c'.sizeUpTo i.1 + 2 * c'.blocksFun i) ∧
            P'.letter k = true) := by
        ext k
        simp only [Finset.mem_map, Finset.mem_univ, true_and, Finset.mem_filter]
        constructor
        · rintro ⟨t, rfl⟩
          have hv : (embHalf t).1 = 2 * c'.sizeUpTo i.1 + t.1 := rfl
          refine ⟨⟨by rw [hv]; omega, by rw [hv]; omega⟩, ?_⟩
          have hfst := patternOfCompSign_firstHalf hr' c' τ' i t.1 t.isLt (by omega)
          have heq : embHalf t = ⟨2 * c'.sizeUpTo i.1 + t.1, by omega⟩ := rfl
          rw [heq]; exact hfst.trans hτ
        · rintro ⟨⟨hk1, hk2⟩, hkb⟩
          have hfirst : k.1 < 2 * c'.sizeUpTo i.1 + c'.blocksFun i := by
            by_contra hge
            have hsec := patternOfCompSign_secondHalf hr' c' τ' i
              (k.1 - (2 * c'.sizeUpTo i.1 + c'.blocksFun i)) (by omega) (by omega)
            have hkeq : (⟨2 * c'.sizeUpTo i.1 + c'.blocksFun i +
                (k.1 - (2 * c'.sizeUpTo i.1 + c'.blocksFun i)), by omega⟩ : Fin (2 * r')) = k :=
              Fin.ext (by dsimp only; omega)
            rw [hkeq] at hsec
            change P'.letter k = !(τ'.1 i) at hsec
            rw [hsec, hτ] at hkb
            exact Bool.noConfusion hkb
          refine ⟨⟨k.1 - 2 * c'.sizeUpTo i.1, by omega⟩, Fin.ext ?_⟩
          exact show 2 * c'.sizeUpTo i.1 + (k.1 - 2 * c'.sizeUpTo i.1) = k.1 by omega
      rw [← himg, Finset.card_map, Finset.card_univ, Fintype.card_fin]
    · have hb_f : b = false := Bool.eq_false_iff.mpr hbe
      subst hb_f
      let embHalf : Fin (c'.blocksFun i) ↪ Fin (2 * r') :=
        ⟨fun t ↦ ⟨2 * c'.sizeUpTo i.1 + c'.blocksFun i + t.1, by omega⟩,
          fun u v h ↦ Fin.ext (by have := congr_arg Fin.val h; dsimp only at this; omega)⟩
      have himg : Finset.univ.map embHalf =
          Finset.univ.filter (fun k : Fin (2 * r') ↦
            (2 * c'.sizeUpTo i.1 ≤ k.1 ∧ k.1 < 2 * c'.sizeUpTo i.1 + 2 * c'.blocksFun i) ∧
            P'.letter k = false) := by
        ext k
        simp only [Finset.mem_map, Finset.mem_univ, true_and, Finset.mem_filter]
        constructor
        · rintro ⟨t, rfl⟩
          have hv : (embHalf t).1 = 2 * c'.sizeUpTo i.1 + c'.blocksFun i + t.1 := rfl
          refine ⟨⟨by rw [hv]; omega, by rw [hv]; omega⟩, ?_⟩
          have hsec := patternOfCompSign_secondHalf hr' c' τ' i t.1 t.isLt (by omega)
          have heq : embHalf t = ⟨2 * c'.sizeUpTo i.1 + c'.blocksFun i + t.1, by omega⟩ := rfl
          rw [heq]; exact hsec.trans (by rw [hτ]; rfl)
        · rintro ⟨⟨hk1, hk2⟩, hkb⟩
          have hsec_ge : 2 * c'.sizeUpTo i.1 + c'.blocksFun i ≤ k.1 := by
            by_contra hlt
            have hfst := patternOfCompSign_firstHalf hr' c' τ' i
              (k.1 - 2 * c'.sizeUpTo i.1) (by omega) (by omega)
            have hkeq : (⟨2 * c'.sizeUpTo i.1 + (k.1 - 2 * c'.sizeUpTo i.1),
                by omega⟩ : Fin (2 * r')) = k := Fin.ext (by dsimp only; omega)
            rw [hkeq] at hfst
            change P'.letter k = τ'.1 i at hfst
            rw [hfst, hτ] at hkb
            exact Bool.noConfusion hkb
          refine ⟨⟨k.1 - (2 * c'.sizeUpTo i.1 + c'.blocksFun i), by omega⟩, Fin.ext ?_⟩
          exact show 2 * c'.sizeUpTo i.1 + c'.blocksFun i +
            (k.1 - (2 * c'.sizeUpTo i.1 + c'.blocksFun i)) = k.1 by omega
      rw [← himg, Finset.card_map, Finset.card_univ, Fintype.card_fin]

private lemma patternOfCompSign_pos_eq {r' : ℕ} (j : Fin r') (hr' : 0 < r') {hr : 0 < r' + 1}
    (c : Composition (r' + 1)) (hb : (⟨j.1 + 1, by omega⟩ : Fin (r' + 2)) ∉ c.boundaries)
    (τ : {τ : Fin c.length → Bool // τ ⟨0, c.length_pos_iff.mpr hr⟩ = true})
    (b : Bool) (hb_card :
      (Finset.univ.filter (fun k : Fin (2 * r') ↦
        (patternOfCompSign hr' (contractComp j c hb)
          ⟨fun i ↦ τ.1 ⟨i.1, (contractComp_length j c hb) ▸ i.isLt⟩, τ.2⟩).letter k = b)).card =
        r') :
    let c' := contractComp j c hb
    let τ' : {τ' : Fin c'.length → Bool // τ' ⟨0, c'.length_pos_iff.mpr hr'⟩ = true} :=
      ⟨fun i ↦ τ.1 ⟨i.1, (contractComp_length j c hb) ▸ i.isLt⟩, τ.2⟩
    let i₀c := c.index ⟨j.1, by omega⟩
    let i₀ : Fin c'.length := ⟨i₀c.1, (contractComp_length j c hb).symm ▸ i₀c.isLt⟩
    let t₀ := j.1 - c.sizeUpTo i₀c.1
    let posB := (Finset.univ.filter (fun k : Fin (2 * r') ↦
      (patternOfCompSign hr' c' τ').letter k = b)).orderEmbOfFin hb_card
    (posB j : ℕ) = if τ'.1 i₀ = b then 2 * c'.sizeUpTo i₀.1 + t₀
      else 2 * c'.sizeUpTo i₀.1 + c'.blocksFun i₀ + t₀ := by
  intro c' τ' i₀c i₀ t₀ posB
  let P' := patternOfCompSign hr' c' τ'
  have hlen : c'.length = c.length := contractComp_length j c hb
  have hj_lo : c.sizeUpTo i₀c.1 ≤ j.1 := c.sizeUpTo_index_le ⟨j.1, by omega⟩
  have hj_hi : j.1 < c.sizeUpTo (i₀c.1 + 1) := c.lt_sizeUpTo_index_succ ⟨j.1, by omega⟩
  have hsu_succ : c.sizeUpTo (i₀c.1 + 1) = c.sizeUpTo i₀c.1 + c.blocksFun i₀c :=
    c.sizeUpTo_succ' i₀c
  have hj1_hi : j.1 + 1 < c.sizeUpTo (i₀c.1 + 1) := by
    by_contra hge
    have heq : c.sizeUpTo (i₀c.1 + 1) = j.1 + 1 := by omega
    apply hb
    simp only [Composition.boundaries, Finset.mem_map, Finset.mem_univ, true_and,
      RelEmbedding.coe_toEmbedding]
    exact ⟨⟨i₀c.1 + 1, by omega⟩, Fin.ext heq⟩
  have hc'_size : c'.sizeUpTo i₀.1 = c.sizeUpTo i₀c.1 := by
    have hs := contractComp_sizeUpTo j c hb i₀c.1 (by omega)
    rwa [ite_eq_left hj_lo] at hs
  have hc'_blk : c'.blocksFun i₀ = c.blocksFun i₀c - 1 := by
    have hblk := contractComp_blocksFun j c hb i₀
    dsimp only at hblk
    have hcond : c.sizeUpTo i₀c.1 ≤ j.1 ∧ j.1 + 1 < c.sizeUpTo (i₀c.1 + 1) := ⟨hj_lo, hj1_hi⟩
    rwa [ite_eq_left hcond] at hblk
  have ht₀_lt : t₀ < c'.blocksFun i₀ := by dsimp only [t₀]; rw [hc'_blk]; omega
  have hsu_i0' : c'.sizeUpTo i₀.1 + c'.blocksFun i₀ ≤ r' := by
    rw [← c'.sizeUpTo_succ' i₀]; exact c'.sizeUpTo_le _
  let pExpected : Fin (2 * r') :=
    if τ'.1 i₀ = b then ⟨2 * c'.sizeUpTo i₀.1 + t₀, by omega⟩
    else ⟨2 * c'.sizeUpTo i₀.1 + c'.blocksFun i₀ + t₀, by omega⟩
  have hp_mem : pExpected ∈ Finset.univ.filter (fun k : Fin (2 * r') ↦ P'.letter k = b) := by
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    dsimp only [pExpected]
    split_ifs with hτ
    · rw [patternOfCompSign_firstHalf hr' c' τ' i₀ t₀ ht₀_lt, hτ]
    · have ht : τ'.1 i₀ = !b := by
        cases h1 : τ'.1 i₀ <;> cases b <;> first | exact absurd h1 hτ | rfl
      rw [patternOfCompSign_secondHalf hr' c' τ' i₀ t₀ ht₀_lt, ht]; simp
  have hlt_count :
      (Finset.univ.filter (fun k : Fin (2 * r') ↦ k < pExpected ∧ P'.letter k = b)).card = j.1 := by
    let J := Finset.univ.filter (fun i : Fin c'.length ↦ i.1 < i₀.1)
    let beforeInI := Finset.univ.filter (fun k : Fin (2 * r') ↦
      2 * c'.sizeUpTo i₀.1 ≤ k.1 ∧ k.1 < pExpected.1 ∧ P'.letter k = b)
    have hunion_k :
        Finset.univ.filter (fun k : Fin (2 * r') ↦ k < pExpected ∧ P'.letter k = b) =
        (J.biUnion fun i ↦ Finset.univ.filter (fun k : Fin (2 * r') ↦
          (2 * c'.sizeUpTo i.1 ≤ k.1 ∧ k.1 < 2 * c'.sizeUpTo i.1 + 2 * c'.blocksFun i) ∧
          P'.letter k = b)) ∪ beforeInI := by
      ext k
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
        Finset.mem_biUnion, J, beforeInI]
      constructor
      · rintro ⟨hk_lt, hk_b⟩
        by_cases hk_ge : 2 * c'.sizeUpTo i₀.1 ≤ k.1
        · exact Or.inr ⟨hk_ge, hk_lt, hk_b⟩
        · left
          let idx := c'.index ⟨k.1 / 2, by omega⟩
          have hidx_le := c'.sizeUpTo_index_le ⟨k.1 / 2, by omega⟩
          have hidx_hi := c'.lt_sizeUpTo_index_succ ⟨k.1 / 2, by omega⟩
          change c'.sizeUpTo idx.1 ≤ k.1 / 2 at hidx_le
          change k.1 / 2 < c'.sizeUpTo (idx.1 + 1) at hidx_hi
          rw [c'.sizeUpTo_succ' idx] at hidx_hi
          have hidx_lt : idx.1 < i₀.1 := by
            by_contra hge
            have := c'.monotone_sizeUpTo (by omega : i₀.1 ≤ idx.1)
            omega
          exact ⟨idx, hidx_lt, ⟨by omega, by omega⟩, hk_b⟩
      · rintro (⟨i, hi, ⟨hk1, hk2⟩, hk_b⟩ | ⟨_, hk2, hk_b⟩)
        · have hsu := c'.monotone_sizeUpTo (Nat.succ_le_of_lt hi)
          rw [c'.sizeUpTo_succ' i] at hsu
          have hp_ge : 2 * c'.sizeUpTo i₀.1 ≤ pExpected.1 := by
            dsimp only [pExpected]; split_ifs <;> dsimp only <;> omega
          exact ⟨by change k.1 < pExpected.1; omega, hk_b⟩
        · exact ⟨hk2, hk_b⟩
    have hdisj_un : Disjoint
        (J.biUnion fun i ↦ Finset.univ.filter (fun k : Fin (2 * r') ↦
          (2 * c'.sizeUpTo i.1 ≤ k.1 ∧ k.1 < 2 * c'.sizeUpTo i.1 + 2 * c'.blocksFun i) ∧
          P'.letter k = b)) beforeInI := by
      refine Finset.disjoint_left.mpr fun k h1 h2 ↦ ?_
      rcases Finset.mem_biUnion.mp h1 with ⟨i, hi, hki⟩
      have hi_lt : i.1 < i₀.1 := (Finset.mem_filter.mp hi).2
      have hk_hi := (Finset.mem_filter.mp hki).2.1.2
      have hk_lo := (Finset.mem_filter.mp h2).2.1
      have hsu := c'.monotone_sizeUpTo (Nat.succ_le_of_lt hi_lt)
      rw [c'.sizeUpTo_succ' i] at hsu; omega
    have hpw_J : (J : Set (Fin c'.length)).PairwiseDisjoint fun i ↦
        Finset.univ.filter (fun k : Fin (2 * r') ↦
          (2 * c'.sizeUpTo i.1 ≤ k.1 ∧ k.1 < 2 * c'.sizeUpTo i.1 + 2 * c'.blocksFun i) ∧
          P'.letter k = b) := by
      intro i₁ _ i₂ _ hne
      refine Finset.disjoint_left.mpr fun k h1 h2 ↦ ?_
      have h1' := (Finset.mem_filter.mp h1).2.1
      have h2' := (Finset.mem_filter.mp h2).2.1
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hlt
      · have hsu := c'.monotone_sizeUpTo (Nat.succ_le_of_lt hlt)
        rw [c'.sizeUpTo_succ' i₁] at hsu; omega
      · have hsu := c'.monotone_sizeUpTo (Nat.succ_le_of_lt hlt)
        rw [c'.sizeUpTo_succ' i₂] at hsu; omega
    have hsum_J : ∑ i ∈ J, c'.blocksFun i = c'.sizeUpTo i₀.1 := by
      have hsum_aux : ∀ n : ℕ, n ≤ c'.length →
          ∑ i ∈ Finset.univ.filter (fun i : Fin c'.length ↦ i.1 < n), c'.blocksFun i =
            c'.sizeUpTo n := by
        intro n hn
        induction n with
        | zero =>
          have hem : Finset.univ.filter (fun i : Fin c'.length ↦ i.1 < 0) = ∅ := by ext i; simp
          rw [hem, Finset.sum_empty, c'.sizeUpTo_zero]
        | succ n ihn =>
          have hins : Finset.univ.filter (fun i : Fin c'.length ↦ i.1 < n + 1) =
              insert ⟨n, hn⟩ (Finset.univ.filter (fun i : Fin c'.length ↦ i.1 < n)) := by
            ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
              Fin.ext_iff]; omega
          have hnm : (⟨n, hn⟩ : Fin c'.length) ∉
              Finset.univ.filter (fun i : Fin c'.length ↦ i.1 < n) := by simp
          rw [hins, Finset.sum_insert hnm, ihn (Nat.le_of_succ_le hn),
            c'.sizeUpTo_succ' ⟨n, hn⟩, add_comm]
      exact hsum_aux i₀.1 i₀.isLt.le
    have hcard_beforeInI : beforeInI.card = t₀ := by
      by_cases hτ : τ'.1 i₀ = b
      · have hp_val : pExpected.1 = 2 * c'.sizeUpTo i₀.1 + t₀ := by
          dsimp only [pExpected]; rw [ite_eq_left hτ]
        let embT : Fin t₀ ↪ Fin (2 * r') :=
          ⟨fun s ↦ ⟨2 * c'.sizeUpTo i₀.1 + s.1, by omega⟩,
            fun u v h ↦ Fin.ext (by have := congr_arg Fin.val h; dsimp only at this; omega)⟩
        have himg : Finset.univ.map embT = beforeInI := by
          ext k
          simp only [Finset.mem_map, Finset.mem_univ, true_and, beforeInI, Finset.mem_filter]
          constructor
          · rintro ⟨s, rfl⟩
            have hv : (embT s).1 = 2 * c'.sizeUpTo i₀.1 + s.1 := rfl
            refine ⟨by rw [hv]; omega, by rw [hv, hp_val]; exact Nat.add_lt_add_left s.isLt _, ?_⟩
            have hfst := patternOfCompSign_firstHalf hr' c' τ' i₀ s.1 (s.isLt.trans ht₀_lt)
              (by omega)
            have heq : embT s = ⟨2 * c'.sizeUpTo i₀.1 + s.1, by omega⟩ := rfl
            rw [heq]; exact hfst.trans hτ
          · rintro ⟨hk1, hk2, _⟩
            rw [hp_val] at hk2
            refine ⟨⟨k.1 - 2 * c'.sizeUpTo i₀.1, by omega⟩, Fin.ext ?_⟩
            exact show 2 * c'.sizeUpTo i₀.1 + (k.1 - 2 * c'.sizeUpTo i₀.1) = k.1 by omega
        rw [← himg, Finset.card_map, Finset.card_univ, Fintype.card_fin]
      · have hp_val : pExpected.1 = 2 * c'.sizeUpTo i₀.1 + c'.blocksFun i₀ + t₀ := by
          dsimp only [pExpected]; rw [ite_eq_right hτ]
        let embT : Fin t₀ ↪ Fin (2 * r') :=
          ⟨fun s ↦ ⟨2 * c'.sizeUpTo i₀.1 + c'.blocksFun i₀ + s.1, by omega⟩,
            fun u v h ↦ Fin.ext (by have := congr_arg Fin.val h; dsimp only at this; omega)⟩
        have himg : Finset.univ.map embT = beforeInI := by
          ext k
          simp only [Finset.mem_map, Finset.mem_univ, true_and, beforeInI, Finset.mem_filter]
          constructor
          · rintro ⟨s, rfl⟩
            have hv : (embT s).1 = 2 * c'.sizeUpTo i₀.1 + c'.blocksFun i₀ + s.1 := rfl
            refine ⟨by rw [hv]; omega, by rw [hv, hp_val]; exact Nat.add_lt_add_left s.isLt _, ?_⟩
            have hsec := patternOfCompSign_secondHalf hr' c' τ' i₀ s.1 (s.isLt.trans ht₀_lt)
              (by omega)
            have ht : Bool.not (τ'.1 i₀) = b := by
              cases h1 : τ'.1 i₀ <;> cases b <;> first | exact absurd h1 hτ | rfl
            have heq : embT s = ⟨2 * c'.sizeUpTo i₀.1 + c'.blocksFun i₀ + s.1, by omega⟩ := rfl
            rw [heq]; exact hsec.trans ht
          · rintro ⟨hk1, hk2, hk_b⟩
            rw [hp_val] at hk2
            have hk_sec : 2 * c'.sizeUpTo i₀.1 + c'.blocksFun i₀ ≤ k.1 := by
              by_contra hlt
              have hfst := patternOfCompSign_firstHalf hr' c' τ' i₀
                (k.1 - 2 * c'.sizeUpTo i₀.1) (by omega) (by omega)
              have hkeq : (⟨2 * c'.sizeUpTo i₀.1 + (k.1 - 2 * c'.sizeUpTo i₀.1),
                  by omega⟩ : Fin (2 * r')) = k := Fin.ext (by dsimp only; omega)
              rw [hkeq] at hfst
              change P'.letter k = τ'.1 i₀ at hfst
              rw [hfst] at hk_b
              exact hτ hk_b
            refine ⟨⟨k.1 - (2 * c'.sizeUpTo i₀.1 + c'.blocksFun i₀), by omega⟩, Fin.ext ?_⟩
            exact show 2 * c'.sizeUpTo i₀.1 + c'.blocksFun i₀ +
              (k.1 - (2 * c'.sizeUpTo i₀.1 + c'.blocksFun i₀)) = k.1 by omega
        rw [← himg, Finset.card_map, Finset.card_univ, Fintype.card_fin]
    rw [hunion_k, Finset.card_union_of_disjoint hdisj_un, Finset.card_biUnion hpw_J]
    dsimp only [P']
    simp_rw [patternOfCompSign_block_card hr' c' τ' b]
    rw [hsum_J, hcard_beforeInI, hc'_size]
    dsimp only [t₀]
    omega
  have himg_lt : (Finset.univ.filter (fun k : Fin (2 * r') ↦
      k < posB j ∧ P'.letter k = b)).card = j.1 :=
    count_lt_orderEmbOfFin _ hb_card j P'.letter b rfl
  have hpos_eq : posB j = pExpected := by
    rcases lt_trichotomy (posB j) pExpected with hlt | heq | hgt
    · exfalso
      have hsub : Finset.univ.filter (fun k : Fin (2 * r') ↦ k < posB j ∧ P'.letter k = b) ⊂
          Finset.univ.filter (fun k : Fin (2 * r') ↦ k < pExpected ∧ P'.letter k = b) := by
        refine Finset.ssubset_iff_subset_ne.mpr ⟨?_, fun heq ↦ ?_⟩
        · intro k hk; rcases Finset.mem_filter.mp hk with ⟨_, h1, h2⟩
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1.trans hlt, h2⟩
        · have hmem : posB j ∈ Finset.univ.filter (fun k : Fin (2 * r') ↦
              k < pExpected ∧ P'.letter k = b) :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt,
              (Finset.mem_filter.mp (Finset.orderEmbOfFin_mem _ hb_card j)).2⟩
          rw [← heq] at hmem; exact lt_irrefl _ (Finset.mem_filter.mp hmem).2.1
      have := Finset.card_lt_card hsub; omega
    · exact heq
    · exfalso
      have hsub : Finset.univ.filter (fun k : Fin (2 * r') ↦ k < pExpected ∧ P'.letter k = b) ⊂
          Finset.univ.filter (fun k : Fin (2 * r') ↦ k < posB j ∧ P'.letter k = b) := by
        refine Finset.ssubset_iff_subset_ne.mpr ⟨?_, fun heq ↦ ?_⟩
        · intro k hk; rcases Finset.mem_filter.mp hk with ⟨_, h1, h2⟩
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1.trans hgt, h2⟩
        · have hmem : pExpected ∈ Finset.univ.filter (fun k : Fin (2 * r') ↦
              k < posB j ∧ P'.letter k = b) :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt, (Finset.mem_filter.mp hp_mem).2⟩
          rw [← heq] at hmem; exact lt_irrefl _ (Finset.mem_filter.mp hmem).2.1
      have := Finset.card_lt_card hsub; omega
  rw [hpos_eq]; dsimp only [pExpected]; split_ifs <;> rfl

/-- Doubling the `j`-th `A` and `j`-th `B` maps `patternOfCompSign hr' (contractComp j c hb) τ'`
to `patternOfCompSign hr c τ` for the reindexed sign vector `τ`. -/
theorem doublePattern_patternOfCompSign {r' : ℕ} (j : Fin r') (hr' : 0 < r') {hr : 0 < r' + 1}
    (c : Composition (r' + 1)) (hb : (⟨j.1 + 1, by omega⟩ : Fin (r' + 2)) ∉ c.boundaries)
    (τ : {τ : Fin c.length → Bool // τ ⟨0, c.length_pos_iff.mpr hr⟩ = true}) :
    let c' := contractComp j c hb
    let τ' : {τ' : Fin c'.length → Bool // τ' ⟨0, c'.length_pos_iff.mpr hr'⟩ = true} :=
      ⟨fun i ↦ τ.1 ⟨i.1, (contractComp_length j c hb) ▸ i.isLt⟩, τ.2⟩
    doublePattern j (patternOfCompSign hr' c' τ') = patternOfCompSign hr c τ := by
  intro c' τ'
  classical
  have hlen : c'.length = c.length := contractComp_length j c hb
  let P' := patternOfCompSign hr' c' τ'
  let i₀c : Fin c.length := c.index ⟨j.1, by omega⟩
  have hj_lo : c.sizeUpTo i₀c.1 ≤ j.1 := c.sizeUpTo_index_le ⟨j.1, by omega⟩
  have hj_hi : j.1 < c.sizeUpTo (i₀c.1 + 1) := c.lt_sizeUpTo_index_succ ⟨j.1, by omega⟩
  have hsu_succ : c.sizeUpTo (i₀c.1 + 1) = c.sizeUpTo i₀c.1 + c.blocksFun i₀c :=
    c.sizeUpTo_succ' i₀c
  have hj1_hi : j.1 + 1 < c.sizeUpTo (i₀c.1 + 1) := by
    by_contra hge
    have heq : c.sizeUpTo (i₀c.1 + 1) = j.1 + 1 := by omega
    apply hb
    simp only [Composition.boundaries, Finset.mem_map, Finset.mem_univ, true_and,
      RelEmbedding.coe_toEmbedding]
    exact ⟨⟨i₀c.1 + 1, by omega⟩, Fin.ext heq⟩
  let i₀ : Fin c'.length := ⟨i₀c.1, hlen.symm ▸ i₀c.isLt⟩
  have hc'_block_lt : ∀ i : Fin c'.length, i.1 < i₀c.1 →
      c'.blocksFun i = c.blocksFun ⟨i.1, hlen ▸ i.isLt⟩ ∧
      c'.sizeUpTo i.1 = c.sizeUpTo i.1 := by
    intro i hi
    have hsi : c.sizeUpTo (i.1 + 1) ≤ c.sizeUpTo i₀c.1 :=
      c.monotone_sizeUpTo (Nat.succ_le_of_lt hi)
    have hsu_eq : c'.sizeUpTo i.1 = c.sizeUpTo i.1 := by
      have hs := contractComp_sizeUpTo j c hb i.1 (by omega)
      have hle : c.sizeUpTo i.1 ≤ j.1 :=
        le_trans (c.monotone_sizeUpTo (Nat.le_succ i.1)) (le_trans hsi hj_lo)
      rwa [ite_eq_left hle] at hs
    have hblk := contractComp_blocksFun j c hb i
    dsimp only at hblk
    have hnot : ¬ (c.sizeUpTo i.1 ≤ j.1 ∧ j.1 + 1 < c.sizeUpTo (i.1 + 1)) := fun h ↦ by omega
    rw [ite_eq_right hnot] at hblk
    exact ⟨hblk, hsu_eq⟩
  have hc'_block_eq :
      c'.blocksFun i₀ = c.blocksFun i₀c - 1 ∧
      c'.sizeUpTo i₀.1 = c.sizeUpTo i₀c.1 := by
    have hsu_eq : c'.sizeUpTo i₀.1 = c.sizeUpTo i₀c.1 := by
      have hs := contractComp_sizeUpTo j c hb i₀c.1 (by omega)
      rwa [ite_eq_left hj_lo] at hs
    have hblk := contractComp_blocksFun j c hb i₀
    dsimp only at hblk
    have hcond : c.sizeUpTo i₀c.1 ≤ j.1 ∧ j.1 + 1 < c.sizeUpTo (i₀c.1 + 1) := ⟨hj_lo, hj1_hi⟩
    rw [ite_eq_left hcond] at hblk
    exact ⟨hblk, hsu_eq⟩
  have hc'_block_gt : ∀ i : Fin c'.length, i₀c.1 < i.1 →
      c'.blocksFun i = c.blocksFun ⟨i.1, hlen ▸ i.isLt⟩ ∧
      c'.sizeUpTo i.1 = c.sizeUpTo i.1 - 1 := by
    intro i hi
    have hsi : c.sizeUpTo (i₀c.1 + 1) ≤ c.sizeUpTo i.1 :=
      c.monotone_sizeUpTo (Nat.succ_le_of_lt hi)
    have hnot_le : ¬ c.sizeUpTo i.1 ≤ j.1 := by omega
    have hsu_eq : c'.sizeUpTo i.1 = c.sizeUpTo i.1 - 1 := by
      have hs := contractComp_sizeUpTo j c hb i.1 (by omega)
      rwa [ite_eq_right hnot_le] at hs
    have hblk := contractComp_blocksFun j c hb i
    dsimp only at hblk
    have hnot : ¬ (c.sizeUpTo i.1 ≤ j.1 ∧ j.1 + 1 < c.sizeUpTo (i.1 + 1)) := fun h ↦ hnot_le h.1
    rw [ite_eq_right hnot] at hblk
    exact ⟨hblk, hsu_eq⟩
  let t₀ : ℕ := j.1 - c.sizeUpTo i₀c.1
  have hsu_i0' : c'.sizeUpTo i₀.1 + c'.blocksFun i₀ ≤ r' := by
    rw [← c'.sizeUpTo_succ' i₀]; exact c'.sizeUpTo_le _
  have hA := patternOfCompSign_pos_eq j hr' (hr := hr) c hb τ true P'.count_A
  have hB := patternOfCompSign_pos_eq j hr' (hr := hr) c hb τ false P'.count_B
  change ((Finset.univ.filter (fun k : Fin (2 * r') ↦ P'.letter k = true)).orderEmbOfFin
      P'.count_A j : ℕ) =
    if τ'.1 i₀ = true then 2 * c'.sizeUpTo i₀.1 + t₀
    else 2 * c'.sizeUpTo i₀.1 + c'.blocksFun i₀ + t₀ at hA
  change ((Finset.univ.filter (fun k : Fin (2 * r') ↦ P'.letter k = false)).orderEmbOfFin
      P'.count_B j : ℕ) =
    if τ'.1 i₀ = false then 2 * c'.sizeUpTo i₀.1 + t₀
    else 2 * c'.sizeUpTo i₀.1 + c'.blocksFun i₀ + t₀ at hB
  have hlo_eq : min ((Finset.univ.filter (fun k : Fin (2 * r') ↦ P'.letter k = true)).orderEmbOfFin
      P'.count_A j).1
      ((Finset.univ.filter (fun k : Fin (2 * r') ↦ P'.letter k = false)).orderEmbOfFin
      P'.count_B j).1 = 2 * c'.sizeUpTo i₀.1 + t₀ := by
    rw [hA, hB]
    cases hτ : τ'.1 i₀
    · simp only [Bool.false_eq_true, ↓reduceIte]; omega
    · simp only [↓reduceIte, Bool.true_eq_false]; omega
  have hhi_eq : max ((Finset.univ.filter (fun k : Fin (2 * r') ↦ P'.letter k = true)).orderEmbOfFin
      P'.count_A j).1
      ((Finset.univ.filter (fun k : Fin (2 * r') ↦ P'.letter k = false)).orderEmbOfFin
      P'.count_B j).1 = 2 * c'.sizeUpTo i₀.1 + c'.blocksFun i₀ + t₀ := by
    rw [hA, hB]
    cases hτ : τ'.1 i₀
    · simp only [Bool.false_eq_true, ↓reduceIte]; omega
    · simp only [↓reduceIte, Bool.true_eq_false]; omega
  ext k
  rw [doublePattern_letter_contractPos]
  have hi₀_size : c'.sizeUpTo i₀.1 = c.sizeUpTo i₀c.1 := hc'_block_eq.2
  have hi₀_blk : c'.blocksFun i₀ = c.blocksFun i₀c - 1 := hc'_block_eq.1
  have hsu_i0 : c.sizeUpTo i₀c.1 + c.blocksFun i₀c ≤ r' + 1 := by
    rw [← c.sizeUpTo_succ' i₀c]; exact c.sizeUpTo_le _
  have hτi₀ : τ'.1 i₀ = τ.1 i₀c := rfl
  by_cases h1 : k.1 < 2 * c.sizeUpTo i₀c.1
  · rw [contractPos_le _ _ _ _ (by rw [hlo_eq]; omega)]
    let ic : Fin c.length := c.index ⟨k.1 / 2, by omega⟩
    have hic_le := c.sizeUpTo_index_le ⟨k.1 / 2, by omega⟩
    have hic_hi := c.lt_sizeUpTo_index_succ ⟨k.1 / 2, by omega⟩
    change c.sizeUpTo ic.1 ≤ k.1 / 2 at hic_le
    change k.1 / 2 < c.sizeUpTo (ic.1 + 1) at hic_hi
    rw [c.sizeUpTo_succ' ic] at hic_hi
    have hic_lt : ic.1 < i₀c.1 := by
      by_contra hge
      have := c.monotone_sizeUpTo (by omega : i₀c.1 ≤ ic.1)
      omega
    let ic' : Fin c'.length := ⟨ic.1, hlen.symm ▸ hic_lt.trans i₀c.isLt⟩
    have hblk' := hc'_block_lt ic' hic_lt
    have hsu_ic' : c'.sizeUpTo ic'.1 = c.sizeUpTo ic.1 := hblk'.2
    have hblk_ic' : c'.blocksFun ic' = c.blocksFun ic := hblk'.1
    have hsu_ic_le : c.sizeUpTo ic.1 + c.blocksFun ic ≤ r' + 1 := by
      rw [← c.sizeUpTo_succ' ic]; exact c.sizeUpTo_le _
    have hsu_ic'_le : c'.sizeUpTo ic'.1 + c'.blocksFun ic' ≤ r' := by
      rw [← c'.sizeUpTo_succ' ic']; exact c'.sizeUpTo_le _
    by_cases hhalf : k.1 < 2 * c.sizeUpTo ic.1 + c.blocksFun ic
    · have h1L := patternOfCompSign_firstHalf hr' c' τ' ic' (k.1 - 2 * c'.sizeUpTo ic'.1)
        (by rw [hsu_ic', hblk_ic']; omega) (by rw [hsu_ic']; omega)
      have h1R := patternOfCompSign_firstHalf hr c τ ic (k.1 - 2 * c.sizeUpTo ic.1)
        (by omega) (by omega)
      have hkL : (⟨2 * c'.sizeUpTo ic'.1 + (k.1 - 2 * c'.sizeUpTo ic'.1),
          by rw [hsu_ic']; omega⟩ : Fin (2 * r')) = ⟨k.1, by omega⟩ :=
        Fin.ext (by dsimp only; rw [hsu_ic']; omega)
      have hkR : (⟨2 * c.sizeUpTo ic.1 + (k.1 - 2 * c.sizeUpTo ic.1),
          by omega⟩ : Fin (2 * (r' + 1))) = k := Fin.ext (by dsimp only; omega)
      rw [hkL] at h1L; rw [hkR] at h1R; exact h1L.trans h1R.symm
    · have h1L := patternOfCompSign_secondHalf hr' c' τ' ic'
        (k.1 - (2 * c'.sizeUpTo ic'.1 + c'.blocksFun ic'))
        (by rw [hsu_ic', hblk_ic']; omega) (by rw [hsu_ic', hblk_ic']; omega)
      have h1R := patternOfCompSign_secondHalf hr c τ ic
        (k.1 - (2 * c.sizeUpTo ic.1 + c.blocksFun ic)) (by omega) (by omega)
      have hkL : (⟨2 * c'.sizeUpTo ic'.1 + c'.blocksFun ic' +
          (k.1 - (2 * c'.sizeUpTo ic'.1 + c'.blocksFun ic')),
          by rw [hsu_ic', hblk_ic']; omega⟩ : Fin (2 * r')) = ⟨k.1, by omega⟩ :=
        Fin.ext (by dsimp only; rw [hsu_ic', hblk_ic']; omega)
      have hkR : (⟨2 * c.sizeUpTo ic.1 + c.blocksFun ic +
          (k.1 - (2 * c.sizeUpTo ic.1 + c.blocksFun ic)),
          by omega⟩ : Fin (2 * (r' + 1))) = k := Fin.ext (by dsimp only; omega)
      rw [hkL] at h1L; rw [hkR] at h1R; exact h1L.trans h1R.symm
  · by_cases h2 : k.1 < 2 * c.sizeUpTo i₀c.1 + 2 * c.blocksFun i₀c
    · by_cases hhalf_c : k.1 < 2 * c.sizeUpTo i₀c.1 + c.blocksFun i₀c
      · have hR := patternOfCompSign_firstHalf hr c τ i₀c (k.1 - 2 * c.sizeUpTo i₀c.1)
          (by omega) (by omega)
        have hkR : (⟨2 * c.sizeUpTo i₀c.1 + (k.1 - 2 * c.sizeUpTo i₀c.1),
            by omega⟩ : Fin (2 * (r' + 1))) = k := Fin.ext (by dsimp only; omega)
        rw [hkR] at hR; rw [hR]
        by_cases ha : k.1 ≤ 2 * c'.sizeUpTo i₀.1 + t₀
        · rw [contractPos_le _ _ _ _ (by rw [hlo_eq]; exact ha)]
          have hL := patternOfCompSign_firstHalf hr' c' τ' i₀ (k.1 - 2 * c'.sizeUpTo i₀.1)
            (by omega) (by omega)
          have hkL : (⟨2 * c'.sizeUpTo i₀.1 + (k.1 - 2 * c'.sizeUpTo i₀.1),
              by omega⟩ : Fin (2 * r')) = ⟨k.1, by omega⟩ := Fin.ext (by dsimp only; omega)
          rw [hkL] at hL; rw [hL, hτi₀]
        · rw [contractPos_mid _ _ _ _ (by rw [hlo_eq]; exact ha) (by rw [hhi_eq]; omega)]
          have hL := patternOfCompSign_firstHalf hr' c' τ' i₀ (k.1 - 1 - 2 * c'.sizeUpTo i₀.1)
            (by omega) (by omega)
          have hkL : (⟨2 * c'.sizeUpTo i₀.1 + (k.1 - 1 - 2 * c'.sizeUpTo i₀.1),
              by omega⟩ : Fin (2 * r')) = ⟨k.1 - 1, by omega⟩ := Fin.ext (by dsimp only; omega)
          rw [hkL] at hL; rw [hL, hτi₀]
      · have hR := patternOfCompSign_secondHalf hr c τ i₀c
          (k.1 - (2 * c.sizeUpTo i₀c.1 + c.blocksFun i₀c)) (by omega) (by omega)
        have hkR : (⟨2 * c.sizeUpTo i₀c.1 + c.blocksFun i₀c +
            (k.1 - (2 * c.sizeUpTo i₀c.1 + c.blocksFun i₀c)),
            by omega⟩ : Fin (2 * (r' + 1))) = k := Fin.ext (by dsimp only; omega)
        rw [hkR] at hR; rw [hR]
        by_cases hc : k.1 ≤ 2 * c'.sizeUpTo i₀.1 + c'.blocksFun i₀ + t₀ + 1
        · rw [contractPos_mid _ _ _ _ (by rw [hlo_eq]; omega) (by rw [hhi_eq]; exact hc)]
          have hL := patternOfCompSign_secondHalf hr' c' τ' i₀
            (k.1 - 1 - (2 * c'.sizeUpTo i₀.1 + c'.blocksFun i₀)) (by omega) (by omega)
          have hkL : (⟨2 * c'.sizeUpTo i₀.1 + c'.blocksFun i₀ +
              (k.1 - 1 - (2 * c'.sizeUpTo i₀.1 + c'.blocksFun i₀)),
              by omega⟩ : Fin (2 * r')) = ⟨k.1 - 1, by omega⟩ := Fin.ext (by dsimp only; omega)
          rw [hkL] at hL; rw [hL, hτi₀]
        · rw [contractPos_gt _ _ _ _ (by rw [hlo_eq]; omega) (by rw [hhi_eq]; exact hc)]
          have hL := patternOfCompSign_secondHalf hr' c' τ' i₀
            (k.1 - 2 - (2 * c'.sizeUpTo i₀.1 + c'.blocksFun i₀)) (by omega) (by omega)
          have hkL : (⟨2 * c'.sizeUpTo i₀.1 + c'.blocksFun i₀ +
              (k.1 - 2 - (2 * c'.sizeUpTo i₀.1 + c'.blocksFun i₀)),
              by omega⟩ : Fin (2 * r')) = ⟨k.1 - 2, by omega⟩ := Fin.ext (by dsimp only; omega)
          rw [hkL] at hL; rw [hL, hτi₀]
    · rw [contractPos_gt _ _ _ _ (by rw [hlo_eq]; omega) (by rw [hhi_eq]; omega)]
      let ic : Fin c.length := c.index ⟨k.1 / 2, by omega⟩
      have hic_le := c.sizeUpTo_index_le ⟨k.1 / 2, by omega⟩
      have hic_hi := c.lt_sizeUpTo_index_succ ⟨k.1 / 2, by omega⟩
      change c.sizeUpTo ic.1 ≤ k.1 / 2 at hic_le
      change k.1 / 2 < c.sizeUpTo (ic.1 + 1) at hic_hi
      rw [c.sizeUpTo_succ' ic] at hic_hi
      have hic_gt : i₀c.1 < ic.1 := by
        by_contra hle
        have := c.monotone_sizeUpTo (by omega : ic.1 + 1 ≤ i₀c.1 + 1)
        rw [c.sizeUpTo_succ' ic, c.sizeUpTo_succ' i₀c] at this
        omega
      let ic' : Fin c'.length := ⟨ic.1, hlen.symm ▸ ic.isLt⟩
      have hblk' := hc'_block_gt ic' hic_gt
      have hsu_ic' : c'.sizeUpTo ic'.1 = c.sizeUpTo ic.1 - 1 := hblk'.2
      have hblk_ic' : c'.blocksFun ic' = c.blocksFun ic := hblk'.1
      have hsu_ic_le : c.sizeUpTo ic.1 + c.blocksFun ic ≤ r' + 1 := by
        rw [← c.sizeUpTo_succ' ic]; exact c.sizeUpTo_le _
      have hsu_ic'_le : c'.sizeUpTo ic'.1 + c'.blocksFun ic' ≤ r' := by
        rw [← c'.sizeUpTo_succ' ic']; exact c'.sizeUpTo_le _
      have hsu_ge : 1 ≤ c.sizeUpTo ic.1 := by
        have hpos1 : 0 < c.sizeUpTo (i₀c.1 + 1) := by
          have := c.one_le_blocksFun i₀c
          rw [c.sizeUpTo_succ' i₀c]; omega
        exact Nat.succ_le_of_lt (lt_of_lt_of_le hpos1
          (c.monotone_sizeUpTo (Nat.succ_le_of_lt hic_gt)))
      by_cases hhalf : k.1 < 2 * c.sizeUpTo ic.1 + c.blocksFun ic
      · have hL := patternOfCompSign_firstHalf hr' c' τ' ic' (k.1 - 2 - 2 * c'.sizeUpTo ic'.1)
          (by rw [hsu_ic', hblk_ic']; omega) (by rw [hsu_ic']; omega)
        have hR := patternOfCompSign_firstHalf hr c τ ic (k.1 - 2 * c.sizeUpTo ic.1)
          (by omega) (by omega)
        have hkL : (⟨2 * c'.sizeUpTo ic'.1 + (k.1 - 2 - 2 * c'.sizeUpTo ic'.1),
            by rw [hsu_ic']; omega⟩ : Fin (2 * r')) = ⟨k.1 - 2, by omega⟩ :=
          Fin.ext (by dsimp only; rw [hsu_ic']; omega)
        have hkR : (⟨2 * c.sizeUpTo ic.1 + (k.1 - 2 * c.sizeUpTo ic.1),
            by omega⟩ : Fin (2 * (r' + 1))) = k := Fin.ext (by dsimp only; omega)
        rw [hkL] at hL; rw [hkR] at hR; exact hL.trans hR.symm
      · have hL := patternOfCompSign_secondHalf hr' c' τ' ic'
          (k.1 - 2 - (2 * c'.sizeUpTo ic'.1 + c'.blocksFun ic'))
          (by rw [hsu_ic', hblk_ic']; omega) (by rw [hsu_ic', hblk_ic']; omega)
        have hR := patternOfCompSign_secondHalf hr c τ ic
          (k.1 - (2 * c.sizeUpTo ic.1 + c.blocksFun ic)) (by omega) (by omega)
        have hkL : (⟨2 * c'.sizeUpTo ic'.1 + c'.blocksFun ic' +
            (k.1 - 2 - (2 * c'.sizeUpTo ic'.1 + c'.blocksFun ic')),
            by rw [hsu_ic', hblk_ic']; omega⟩ : Fin (2 * r')) = ⟨k.1 - 2, by omega⟩ :=
          Fin.ext (by dsimp only; rw [hsu_ic', hblk_ic']; omega)
        have hkR : (⟨2 * c.sizeUpTo ic.1 + c.blocksFun ic +
            (k.1 - (2 * c.sizeUpTo ic.1 + c.blocksFun ic)),
            by omega⟩ : Fin (2 * (r' + 1))) = k := Fin.ext (by dsimp only; omega)
        rw [hkL] at hL; rw [hkR] at hR; exact hL.trans hR.symm

/-- `doublePattern j` restricts to a bijection from `patternClass hr' (contractComp j c hb)`
onto `patternClass hr c`. -/
theorem mem_patternClass_iff_exists_doublePattern {r' : ℕ} (j : Fin r') (hr' : 0 < r')
    {hr : 0 < r' + 1} (c : Composition (r' + 1))
    (hb : (⟨j.1 + 1, by omega⟩ : Fin (r' + 2)) ∉ c.boundaries) (P : Pattern (r' + 1)) :
    P ∈ patternClass hr c ↔
      ∃ P' ∈ patternClass hr' (contractComp j c hb), doublePattern j P' = P := by
  constructor
  · intro hP
    rcases (mem_patternClass hr c P).mp hP with ⟨τ, rfl⟩
    let c' := contractComp j c hb
    let τ' : {τ' : Fin c'.length → Bool // τ' ⟨0, c'.length_pos_iff.mpr hr'⟩ = true} :=
      ⟨fun i ↦ τ.1 ⟨i.1, (contractComp_length j c hb) ▸ i.isLt⟩, τ.2⟩
    refine ⟨patternOfCompSign hr' c' τ', (mem_patternClass hr' c' _).mpr ⟨τ', rfl⟩, ?_⟩
    exact doublePattern_patternOfCompSign j hr' c hb τ
  · rintro ⟨P', hP', rfl⟩
    rcases (mem_patternClass hr' (contractComp j c hb) P').mp hP' with ⟨τ', rfl⟩
    let hlen := contractComp_length j c hb
    let τ : {τ : Fin c.length → Bool // τ ⟨0, c.length_pos_iff.mpr hr⟩ = true} :=
      ⟨fun i ↦ τ'.1 ⟨i.1, hlen.symm ▸ i.isLt⟩, τ'.2⟩
    refine (mem_patternClass hr c _).mpr ⟨τ, ?_⟩
    have hτ_eq : (⟨fun i ↦ τ.1 ⟨i.1, hlen ▸ i.isLt⟩, τ.2⟩ :
        {τ' : Fin (contractComp j c hb).length → Bool //
          τ' ⟨0, (contractComp j c hb).length_pos_iff.mpr hr'⟩ = true}) = τ' := by
      apply Subtype.ext; funext i; rfl
    have heq := @doublePattern_patternOfCompSign r' j hr' hr c hb τ
    dsimp only at heq
    rw [hτ_eq] at heq
    exact heq.symm

/-- Reindex a product over `patternClass hr c` onto `patternClass hr' (contractComp j c hb)` via
`doublePattern j`. -/
theorem prod_patternClass_contractComp {r' : ℕ} (j : Fin r') (hr' : 0 < r') {hr : 0 < r' + 1}
    (c : Composition (r' + 1)) (hb : (⟨j.1 + 1, by omega⟩ : Fin (r' + 2)) ∉ c.boundaries)
    (m : Pattern (r' + 1) → ℕ) :
    ∏ P ∈ patternClass hr c, m P =
      ∏ P' ∈ patternClass hr' (contractComp j c hb), m (doublePattern j P') := by
  have himg : (patternClass hr' (contractComp j c hb)).image (doublePattern j) =
      patternClass hr c := by
    ext P
    simp only [Finset.mem_image, mem_patternClass_iff_exists_doublePattern j hr' c hb P]
  rw [← himg, Finset.prod_image (fun _ _ _ _ h ↦ doublePattern_injective j h)]

/-- Doubling a pattern `P' ∈ chainPatternUnion hr' (contractChain hr' ch)` along
`contractIndex hr' ch` lands in the strict prefix `ch.seq 0, ..., ch.seq (r' - 1)` of
`chainPatternUnion hr ch`. -/
theorem doublePattern_mem_chainPatternUnion {r' : ℕ} (hr' : 0 < r') {hr : 0 < r' + 1}
    (ch : CompMaximalChain (r' + 1) hr) {P' : Pattern r'}
    (hP' : P' ∈ chainPatternUnion hr' (contractChain hr' ch)) :
    ∃ i : Fin r',
      doublePattern (contractIndex hr' ch) P' ∈
        patternClass hr (ch.seq ⟨i.1, by rw [Composition.single_length hr]; omega⟩) := by
  rcases (mem_chainPatternUnion hr' (contractChain hr' ch) P').mp hP' with ⟨k, hk⟩
  have hk_lt : k.1 < r' := by
    have hk' := k.isLt
    have hs1 : (Composition.single r' hr').length = 1 := Composition.single_length hr'
    omega
  have hk_lt1 : k.1 < r' + 1 - (Composition.single (r' + 1) hr).length + 1 := by
    rw [Composition.single_length hr]; omega
  have hb := contractIndex_notMem_boundaries hr' ch k.1 (by omega) hk_lt1
  have hseq : (contractChain hr' ch).seq k =
      contractComp (contractIndex hr' ch) (ch.seq ⟨k.1, hk_lt1⟩) hb := rfl
  rw [hseq] at hk
  refine ⟨⟨k.1, hk_lt⟩, ?_⟩
  exact (mem_patternClass_iff_exists_doublePattern (contractIndex hr' ch) hr'
    (ch.seq ⟨k.1, hk_lt1⟩) hb _).mpr ⟨P', hk, rfl⟩

/-- Along any maximal chain `ch` (`0 < r'`), the product over the strict prefix
`ch.seq 0, ..., ch.seq (r' - 1)` equals the product over
`chainPatternUnion hr' (contractChain hr' ch)` with `m` precomposed by
`doublePattern (contractIndex hr' ch)`. -/
theorem prod_chainPatternUnion_contractChain {r' : ℕ} (hr' : 0 < r') {hr : 0 < r' + 1}
    (ch : CompMaximalChain (r' + 1) hr) (m : Pattern (r' + 1) → ℕ) :
    (∏ i : Fin r', ∏ P ∈ patternClass hr (ch.seq ⟨i.1, by
        rw [Composition.single_length hr]; omega⟩), m P) =
      ∏ P' ∈ chainPatternUnion hr' (contractChain hr' ch),
        m (doublePattern (contractIndex hr' ch) P') := by
  let ch' := contractChain hr' ch
  let j := contractIndex hr' ch
  have hunion : chainPatternUnion hr' ch' =
      (Finset.univ : Finset (Fin r')).biUnion fun i ↦
        patternClass hr' (ch'.seq ⟨i.1, by rw [Composition.single_length hr']; omega⟩) := by
    ext P'
    simp only [mem_chainPatternUnion, Finset.mem_biUnion, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨k, hk⟩
      have hk_lt : k.1 < r' := by
        have hk' := k.isLt
        have hs1 : (Composition.single r' hr').length = 1 := Composition.single_length hr'
        omega
      exact ⟨⟨k.1, hk_lt⟩, by convert hk⟩
    · rintro ⟨i, hi⟩
      exact ⟨⟨i.1, by rw [Composition.single_length hr']; omega⟩, hi⟩
  have hpw : ((Finset.univ : Finset (Fin r')) : Set (Fin r')).PairwiseDisjoint
      fun i ↦ patternClass hr' (ch'.seq ⟨i.1, by
        rw [Composition.single_length hr']; omega⟩) := by
    intro a _ b _ hne
    refine disjoint_patternClass hr' fun heq ↦ hne ?_
    have ha := ch'.length_eq ⟨a.1, by rw [Composition.single_length hr']; omega⟩
    have hb := ch'.length_eq ⟨b.1, by rw [Composition.single_length hr']; omega⟩
    rw [heq] at ha
    exact Fin.ext (by dsimp only at ha hb; omega)
  rw [hunion, Finset.prod_biUnion hpw]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  have hk_lt : i.1 < r' + 1 - (Composition.single (r' + 1) hr).length + 1 := by
    rw [Composition.single_length hr]; omega
  have hb := contractIndex_notMem_boundaries hr' ch i.1 (by omega) hk_lt
  have hseq : ch'.seq ⟨i.1, by rw [Composition.single_length hr']; omega⟩ =
      contractComp j (ch.seq ⟨i.1, hk_lt⟩) hb := rfl
  rw [hseq, prod_patternClass_contractComp j hr' (ch.seq ⟨i.1, hk_lt⟩) hb m]

end DoublePattern

end Papers.arxiv_2309_04813
