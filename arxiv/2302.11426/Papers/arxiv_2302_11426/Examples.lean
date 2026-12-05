module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tai Dinh, Philippe Fournier-Viger, Huynh
   Van Hong, "Mining compact high utility sequential patterns", arXiv:2302.11426,
   https://arxiv.org/abs/2302.11426. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2302_11426.Algorithm

import Mathlib.Algebra.Order.Ring.Nat
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Nat.Basic

/-!
# Worked Examples, Case-1 Counterexamples, and Non-Vacuity Witnesses

This module instantiates the general theory on the concrete dataset from Tables 1–2 of
Tai Dinh, Philippe Fournier-Viger, and Huynh Van Hong,
*Mining compact high utility sequential patterns* (`arXiv:2302.11426`, `main.tex:114-445`),
verifies the worked examples and tables, proves public counterexamples under standard Lean axioms
for the four Case-1 literal discrepancies noted in `README.md`, and provides joint intended-domain
non-vacuity witnesses for the main theorems and Algorithm 1.

## Main definitions

* `PaperItem` — the seven items `a < b < c < d < e < f < g` of Table 1 (`main.tex:121-133`).
* `paperProfit`, `paperSeq1`..`paperSeq5`, `paperDB` — the exact external-utility table and
  five-sequence dataset of Tables 1–2 (`main.tex:121-163`).
* `smallDB` — a compact two-sequence dataset with multiple items, transactions, and occurrences
  for kernel-verified execution of `chuspAlgorithm`.

## Main results

* `example_seq4_size_length`, `example_table2_sequence_utilities`,
  `example_table3_utilityMatrix_s3`, `example_table4_remUtilityMatrix_s3`,
  `example6_endingMaxUtil`, `example7_seqUtilSet_c_b`, `example8_dbMaxUtil_c_b`,
  `example_table5_husps`, `example_swu_a_be` — verified worked examples from `main.tex:114-394`.
* `table6_abf_be_not_chusp`, `table6_g_is_chusp` — exact verification of the two Table 6
  discrepancies (`main.tex:328-345`).
* `nonStrictSubseq_counterexample`, `peu_not_upper_bound_self`,
  `peu_not_upper_bound_of_subseq`, `rsu_not_upper_bound_of_subseq` — public counterexample
  theorems for the Case-1 literal statements in Definitions 3, 21, 22, and Theorem 2.
* `smallDB_chuspAlgorithm_eval_sup2`, `smallDB_chuspAlgorithm_eval_sup1`,
  `joint_nonvacuity_witness` — concrete Algorithm 1 execution and joint intended-domain
  non-vacuity witness across Theorems 1–3, maximal closure, incremental ULS updates, and
  Algorithm 1 exactness.
-/

public section

namespace Papers.arxiv_2302_11426

/-! ### The seven-item alphabet and dataset of Tables 1–2 (`main.tex:121-163`) -/

/-- The seven retail items `a < b < c < d < e < f < g` from Table 1 (`main.tex:121-133`). -/
inductive PaperItem
  | a
  | b
  | c
  | d
  | e
  | f
  | g
  deriving DecidableEq, Repr

/-- Lexicographical rank of a `PaperItem`. -/
@[expose]
def PaperItem.toNat : PaperItem → ℕ
  | .a => 0
  | .b => 1
  | .c => 2
  | .d => 3
  | .e => 4
  | .f => 5
  | .g => 6

theorem PaperItem.toNat_injective : Function.Injective PaperItem.toNat := by
  intro x y h
  cases x <;> cases y <;> simp [PaperItem.toNat] at h <;> rfl

instance PaperItem.instLinearOrder : LinearOrder PaperItem where
  le x y := x.toNat ≤ y.toNat
  lt x y := x.toNat < y.toNat
  le_refl _ := le_rfl
  le_trans _ _ _ := Nat.le_trans
  le_antisymm _ _ h₁ h₂ := PaperItem.toNat_injective (Nat.le_antisymm h₁ h₂)
  le_total x y := Nat.le_total x.toNat y.toNat
  lt_iff_le_not_ge _ _ := Nat.lt_iff_le_and_not_ge
  toDecidableLE x y := inferInstanceAs (Decidable (x.toNat ≤ y.toNat))
  toDecidableEq := inferInstance
  toDecidableLT x y := inferInstanceAs (Decidable (x.toNat < y.toNat))

/-- Helper to construct a concrete `QItem PaperItem ℕ` with positive quantity. -/
@[expose]
def mkQItem (i : PaperItem) (q : ℕ) (hq : 0 < q := by decide) : QItem PaperItem ℕ :=
  ⟨i, q, hq⟩

/-- Helper to construct a concrete nonempty strictly sorted `Itemset PaperItem`. -/
@[expose]
def mkItemset (xs : List PaperItem)
    (hne : xs ≠ [] := by decide) (hsort : xs.Pairwise (· < ·) := by decide) :
    Itemset PaperItem :=
  ⟨xs, hne, hsort⟩

/-- Helper to construct a concrete nonempty strictly sorted `QItemset PaperItem ℕ`. -/
@[expose]
def mkQItemset (xs : List (QItem PaperItem ℕ))
    (hne : xs ≠ [] := by decide)
    (hsort : xs.Pairwise (fun a b ↦ a.item < b.item) := by decide) :
    QItemset PaperItem ℕ :=
  ⟨xs, hne, hsort⟩

/-- Helper to construct a concrete `Pattern PaperItem`. -/
@[expose]
def mkPattern (xs : List (Itemset PaperItem)) (hne : xs ≠ [] := by decide) :
    Pattern PaperItem :=
  ⟨xs, hne⟩

/-- Helper to construct a concrete `QSeq PaperItem ℕ`. -/
@[expose]
def mkQSeq (xs : List (QItemset PaperItem ℕ)) (hne : xs ≠ [] := by decide) :
    QSeq PaperItem ℕ :=
  ⟨xs, hne⟩

/-- Table 1 (`main.tex:121-133`): external utility (unit profit) of each item. -/
@[expose]
def paperProfit : PaperItem → ℕ
  | .a => 2
  | .b => 5
  | .c => 3
  | .d => 4
  | .e => 6
  | .f => 1
  | .g => 7

theorem paperProfit_pos (i : PaperItem) : 0 < paperProfit i := by
  cases i <;> decide

/-- Sequence `s₁` of Table 2 (`main.tex:143-145`). -/
@[expose]
def paperSeq1 : QSeq PaperItem ℕ :=
  mkQSeq [
    mkQItemset [mkQItem .a 5, mkQItem .c 2, mkQItem .g 5],
    mkQItemset [mkQItem .a 3, mkQItem .b 1, mkQItem .c 3, mkQItem .f 2],
    mkQItemset [mkQItem .b 3, mkQItem .d 2, mkQItem .e 2]
  ]

/-- Sequence `s₂` of Table 2 (`main.tex:147-149`). -/
@[expose]
def paperSeq2 : QSeq PaperItem ℕ :=
  mkQSeq [
    mkQItemset [mkQItem .c 2, mkQItem .e 1],
    mkQItemset [mkQItem .a 2, mkQItem .b 2, mkQItem .f 5],
    mkQItemset [mkQItem .b 2, mkQItem .c 1, mkQItem .e 4, mkQItem .g 6]
  ]

/-- Sequence `s₃` of Table 2 (`main.tex:151-154`). -/
@[expose]
def paperSeq3 : QSeq PaperItem ℕ :=
  mkQSeq [
    mkQItemset [mkQItem .a 1, mkQItem .b 1, mkQItem .e 3],
    mkQItemset [mkQItem .c 3, mkQItem .d 2, mkQItem .g 3],
    mkQItemset [mkQItem .b 2, mkQItem .e 1],
    mkQItemset [mkQItem .d 3]
  ]

/-- Sequence `s₄` of Table 2 (`main.tex:156-158`). -/
@[expose]
def paperSeq4 : QSeq PaperItem ℕ :=
  mkQSeq [
    mkQItemset [mkQItem .b 1, mkQItem .c 1, mkQItem .e 2, mkQItem .g 5],
    mkQItemset [mkQItem .a 3, mkQItem .b 2, mkQItem .e 4, mkQItem .f 2],
    mkQItemset [mkQItem .b 2, mkQItem .c 1, mkQItem .e 2]
  ]

/-- Sequence `s₅` of Table 2 (`main.tex:160`). -/
@[expose]
def paperSeq5 : QSeq PaperItem ℕ :=
  mkQSeq [
    mkQItemset [mkQItem .a 4, mkQItem .d 2, mkQItem .f 2, mkQItem .g 10]
  ]

/-- The 5-sequence dataset `SDB` of Tables 1–2 (`main.tex:121-163`). -/
@[expose]
def paperDB : SeqDB (Fin 5) PaperItem ℕ where
  profit := paperProfit
  profit_pos := paperProfit_pos
  seq
    | ⟨0, _⟩ => paperSeq1
    | ⟨1, _⟩ => paperSeq2
    | ⟨2, _⟩ => paperSeq3
    | ⟨3, _⟩ => paperSeq4
    | ⟨4, _⟩ => paperSeq5

/-! ### Worked patterns from Examples 6–8 and Tables 5–6 -/

/-- Pattern `⟨(b)(d)⟩` from Example 6 (`main.tex:265-267`). -/
@[expose]
def pat_b_d : Pattern PaperItem :=
  mkPattern [mkItemset [.b], mkItemset [.d]]

/-- Pattern `⟨(c)(b)⟩` from Examples 7–8 (`main.tex:273-283`). -/
@[expose]
def pat_c_b : Pattern PaperItem :=
  mkPattern [mkItemset [.c], mkItemset [.b]]

/-- Pattern `⟨(cg)⟩` from Tables 5–6 (`main.tex:301, 338`). -/
@[expose]
def pat_cg : Pattern PaperItem :=
  mkPattern [mkItemset [.c, .g]]

/-- Pattern `⟨(cg)(be)⟩` from Tables 5–6 (`main.tex:301, 340`). -/
@[expose]
def pat_cg_be : Pattern PaperItem :=
  mkPattern [mkItemset [.c, .g], mkItemset [.b, .e]]

/-- Pattern `⟨(g)(be)⟩` from Table 5 (`main.tex:304`). -/
@[expose]
def pat_g_be : Pattern PaperItem :=
  mkPattern [mkItemset [.g], mkItemset [.b, .e]]

/-- Pattern `⟨(cg)(abf)(be)⟩` from Tables 5–6 (`main.tex:302, 339`). -/
@[expose]
def pat_cg_abf_be : Pattern PaperItem :=
  mkPattern [mkItemset [.c, .g], mkItemset [.a, .b, .f], mkItemset [.b, .e]]

/-- Pattern `⟨(cg)(ab)(be)⟩` from Table 5 (`main.tex:304`). -/
@[expose]
def pat_cg_ab_be : Pattern PaperItem :=
  mkPattern [mkItemset [.c, .g], mkItemset [.a, .b], mkItemset [.b, .e]]

/-- Pattern `⟨(a)(be)⟩` from the SWU example (`main.tex:394`). -/
@[expose]
def pat_a_be : Pattern PaperItem :=
  mkPattern [mkItemset [.a], mkItemset [.b, .e]]

/-- Pattern `⟨(abf)(be)⟩` from Table 6 (`main.tex:335`). -/
@[expose]
def pat_abf_be : Pattern PaperItem :=
  mkPattern [mkItemset [.a, .b, .f], mkItemset [.b, .e]]

/-- Pattern `⟨(c)(abf)(be)⟩` from Table 6 (`main.tex:341`). -/
@[expose]
def pat_c_abf_be : Pattern PaperItem :=
  mkPattern [mkItemset [.c], mkItemset [.a, .b, .f], mkItemset [.b, .e]]

/-! ### Verification of Tables 2–5 and Examples 1–8 (`main.tex:114-394`) -/

/-- Definition 1 (`main.tex:167`): the size and length of `s₄` are `3` and `11`. -/
theorem example_seq4_size_length :
    paperSeq4.size = 3 ∧ paperSeq4.length = 11 := by
  decide

/-- Table 2 (`main.tex:135-163`) and Example 2 (`main.tex:185-187`): exact sequence utilities. -/
theorem example_table2_sequence_utilities :
    qSeqUtil paperProfit paperSeq1 = 108 ∧
    qSeqUtil paperProfit paperSeq2 = 110 ∧
    qSeqUtil paperProfit paperSeq3 = 91 ∧
    qSeqUtil paperProfit paperSeq4 = 122 ∧
    qSeqUtil paperProfit paperSeq5 = 88 := by
  decide

/-- Table 3 (`main.tex:195-217`): distinct items and utility matrix of `s₃`. -/
theorem example_table3_utilityMatrix_s3 :
    paperSeq3.distinctItems = [.a, .b, .c, .d, .e, .g] ∧
    (List.finRange paperSeq3.distinctItems.length).map (fun r ↦
      (List.finRange paperSeq3.size).map (fun c ↦
        utilityMatrix paperProfit paperSeq3 r c)) =
      [ [2, 0, 0, 0],
        [5, 0, 10, 0],
        [0, 9, 0, 0],
        [0, 8, 0, 12],
        [18, 0, 6, 0],
        [0, 21, 0, 0] ] := by
  decide

/-- Table 4 (`main.tex:219-240`) and Definition 6 (`main.tex:244`): remaining utility matrix of
`s₃`, including `ru(a₁, s₃) = 89`, `ru(b₁, s₃) = 84`, and `ru(b₃, s₃) = 18`. -/
theorem example_table4_remUtilityMatrix_s3 :
    (List.finRange paperSeq3.distinctItems.length).map (fun r ↦
      (List.finRange paperSeq3.size).map (fun c ↦
        remUtilityMatrix paperProfit paperSeq3 r c)) =
      [ [89, 0, 0, 0],
        [84, 0, 18, 0],
        [0, 57, 0, 0],
        [0, 49, 0, 0],
        [66, 0, 12, 0],
        [0, 28, 0, 0] ] := by
  decide

/-- Example 6 (`main.tex:265-267`): ending q-item maximum utilities of `⟨(b)(d)⟩` in `s₃`. -/
theorem example6_endingMaxUtil :
    endingMaxUtil paperProfit pat_b_d paperSeq3 ⟨1, by decide⟩ = 13 ∧
    endingMaxUtil paperProfit pat_b_d paperSeq3 ⟨3, by decide⟩ = 22 := by
  decide

/-- Example 7 (`main.tex:273-275`): sequence utility set `v(⟨(c)(b)⟩, s₁) = {11, 21, 24}`. -/
theorem example7_seqUtilSet_c_b :
    seqUtilSet paperProfit pat_c_b paperSeq1 = {11, 21, 24} := by
  decide

/-- Example 8 (`main.tex:281-283`): `u_max(⟨(c)(b)⟩) = 24 + 16 + 19 + 13 = 72`. -/
theorem example8_dbMaxUtil_c_b :
    seqMaxUtil paperProfit pat_c_b paperSeq1 = 24 ∧
    seqMaxUtil paperProfit pat_c_b paperSeq2 = 16 ∧
    seqMaxUtil paperProfit pat_c_b paperSeq3 = 19 ∧
    seqMaxUtil paperProfit pat_c_b paperSeq4 = 13 ∧
    seqMaxUtil paperProfit pat_c_b paperSeq5 = 0 ∧
    dbMaxUtil paperDB pat_c_b = 72 := by
  decide

/-- Table 5 (`main.tex:292-308`) and Definition 13 (`main.tex:312`): exact maximum utilities and
supports of all six HUSPs for `minUtil = 154`. -/
theorem example_table5_husps :
    dbMaxUtil paperDB (Pattern.singleton .g) = 203 ∧
    dbMaxUtil paperDB pat_cg_be = 186 ∧
    dbMaxUtil paperDB pat_g_be = 168 ∧
    dbMaxUtil paperDB pat_cg_abf_be = 159 ∧
    dbMaxUtil paperDB pat_cg_ab_be = 155 ∧
    dbMaxUtil paperDB pat_cg = 154 ∧
    IsHUSP paperDB 154 (Pattern.singleton .g) ∧
    IsHUSP paperDB 154 pat_cg_be ∧
    IsHUSP paperDB 154 pat_g_be ∧
    IsHUSP paperDB 154 pat_cg_abf_be ∧
    IsHUSP paperDB 154 pat_cg_ab_be ∧
    IsHUSP paperDB 154 pat_cg ∧
    support paperDB pat_cg = 4 ∧
    support paperDB pat_cg_be = 3 := by
  decide

/-- Exact value `SWU(⟨(a)(be)⟩) = 108 + 110 + 91 + 122 = 431` on Table 2 (`main.tex:394` prints
`91 + 96 + 82 + 114 = 383`, which sums four smaller numbers than Table 2's `su` column). -/
theorem example_swu_a_be : swu paperDB pat_a_be = 431 := by
  decide

/-! ### Verification of Table 6 discrepancies (`main.tex:328-345`) -/

/-- Table 6 (`main.tex:335`) lists `⟨(abf)(be)⟩` as a CHUSP for `minUtil = 130, minSup = 2`,
but it is not closed because `⟨(c)(abf)(be)⟩` is a strictly larger FHUSP with the same support `3`
and higher utility `148`. -/
theorem table6_abf_be_not_chusp :
    dbMaxUtil paperDB pat_abf_be = 133 ∧
    support paperDB pat_abf_be = 3 ∧
    dbMaxUtil paperDB pat_c_abf_be = 148 ∧
    support paperDB pat_c_abf_be = 3 ∧
    pat_abf_be < pat_c_abf_be ∧
    ¬ IsCHUSP paperDB 130 2 pat_abf_be := by
  have h1 : dbMaxUtil paperDB pat_abf_be = 133 := by decide
  have h2 : support paperDB pat_abf_be = 3 := by decide
  have h3 : dbMaxUtil paperDB pat_c_abf_be = 148 := by decide
  have h4 : support paperDB pat_c_abf_be = 3 := by decide
  have h5 : pat_abf_be < pat_c_abf_be := by decide
  refine ⟨h1, h2, h3, h4, h5, fun hch ↦ ?_⟩
  have hfh : IsFHUSP paperDB 130 2 pat_c_abf_be := by decide
  exact (isCHUSP_iff.mp hch).2 pat_c_abf_be hfh h5 (h2.trans h4.symm)

/-- Table 6 (`main.tex:329-345`) omits `⟨(g)⟩` for `minUtil = 130, minSup = 2`, even though
`⟨(g)⟩` has `u_max = 203 ≥ 130`, `supp = 5 ≥ 2`, and no proper supersequence occurs in all five
sequences of Table 2 (so `⟨(g)⟩` is a CHUSP). -/
theorem table6_g_is_chusp :
    dbMaxUtil paperDB (Pattern.singleton .g) = 203 ∧
    support paperDB (Pattern.singleton .g) = 5 ∧
    IsCHUSP paperDB 130 2 (Pattern.singleton .g) := by
  have hu : dbMaxUtil paperDB (Pattern.singleton .g) = 203 := by decide
  have hs : support paperDB (Pattern.singleton .g) = 5 := by decide
  refine ⟨hu, hs, ?_⟩
  rw [isCHUSP_iff]
  refine ⟨by decide, fun t' _ hlt hsupp ↦ ?_⟩
  have hcard : (sidSet paperDB t').card = Fintype.card (Fin 5) := by
    have hst' : support paperDB t' = 5 := hsupp.symm.trans hs
    simpa [support] using hst'
  have huniv : sidSet paperDB t' = Finset.univ := Finset.eq_univ_of_card _ hcard
  have hmem : ∀ sid : Fin 5, (paperDB.seq sid).ContainsPattern t' := fun sid ↦
    mem_sidSet.mp (huniv ▸ Finset.mem_univ sid)
  have hcontains5 : paperSeq5.ContainsPattern t' := hmem ⟨4, by decide⟩
  have hcontains3 : paperSeq3.ContainsPattern t' := hmem ⟨2, by decide⟩
  have hcontains1 : paperSeq1.ContainsPattern t' := hmem ⟨0, by decide⟩
  have hsize_le : t'.size ≤ 1 := by
    have hle5 : t' ≤ paperSeq5.toPattern := QSeq.containsPattern_iff.mp hcontains5
    have hsz : t'.size ≤ paperSeq5.toPattern.size := Pattern.size_le_of_le hle5
    have hsz5 : paperSeq5.toPattern.size = 1 := by decide
    exact hsz5 ▸ hsz
  have hsize_eq : t'.size = 1 := le_antisymm hsize_le t'.size_pos
  have hlen_pos : 0 < t'.itemsets.length := t'.size_eq_itemsets_length ▸ t'.size_pos
  have hX_gt : Itemset.singleton .g < t'.itemsets[0]'hlen_pos := by
    have hle_t : Pattern.singleton .g ≤ t' := le_of_lt hlt
    rcases Pattern.le_iff_exists_embedding.mp hle_t with ⟨f, _, hfsub⟩
    have hf0 : (f ⟨0, by decide⟩).val = 0 := by
      have := (f ⟨0, by decide⟩).isLt
      omega
    have hX_le : Itemset.singleton .g ≤ t'.itemsets[0]'hlen_pos := by
      have h0 := hfsub ⟨0, by decide⟩
      have heq : t'.itemsets[(f ⟨0, by decide⟩).val]'(f ⟨0, by decide⟩).isLt =
          t'.itemsets[0]'hlen_pos := by
        congr 1
      exact le_trans h0 (le_of_eq heq)
    refine lt_of_le_of_ne hX_le (fun heq ↦ (ne_of_lt hlt) ?_)
    apply Pattern.ext
    cases hts : t'.itemsets with
    | nil => exact False.elim (t'.nonempty hts)
    | cons X rest =>
      have hrest : rest = [] := by
        have hlen : (X :: rest).length = 1 := by
          have := t'.size_eq_itemsets_length.symm.trans hsize_eq
          rwa [hts] at this
        cases rest with
        | nil => rfl
        | cons _ _ => simp at hlen
      subst hrest
      have hXeq : Itemset.singleton .g = X := by simpa [hts] using heq
      rw [Pattern.singleton_itemsets, hXeq]
  set X : Itemset PaperItem := t'.itemsets[0]'hlen_pos
  have hg_mem : PaperItem.g ∈ X.items :=
    (Itemset.le_iff_subset.mp (le_of_lt hX_gt)) .g (by simp)
  have hex_ne : ∃ x ∈ X.items, x ≠ PaperItem.g := by
    by_contra hall
    push Not at hall
    have hsub : ∀ x ∈ X.items, x ∈ (Itemset.singleton .g).items := fun x hx ↦ by
      simp [hall x hx]
    exact not_le_of_gt hX_gt (Itemset.le_iff_subset.mpr hsub)
  rcases hex_ne with ⟨x, hxX, hxg⟩
  have hX_le5 : X ≤ (paperSeq5.itemsets[0]'(by decide)).toItemset := by
    rcases Pattern.le_iff_exists_embedding.mp (QSeq.containsPattern_iff.mp hcontains5) with
      ⟨f5, _, hf5sub⟩
    have h0 := hf5sub ⟨0, t'.size_pos⟩
    have hf50 : (f5 ⟨0, t'.size_pos⟩).val = 0 := by
      have hlt5 := (f5 ⟨0, t'.size_pos⟩).isLt
      have hsz5 : paperSeq5.toPattern.size = 1 := by decide
      omega
    have heq5 : paperSeq5.toPattern.itemsets[(f5 ⟨0, t'.size_pos⟩).val]'(f5 _).isLt =
        (paperSeq5.itemsets[0]'(by decide)).toItemset := by
      simp only [QSeq.toPattern_itemsets, List.getElem_map]
      congr 2
    exact le_trans h0 (le_of_eq heq5)
  have hx5 : x ∈ ([PaperItem.a, .d, .f, .g] : List PaperItem) := by
    have := Itemset.le_iff_subset.mp hX_le5 x hxX
    simpa [paperSeq5, mkQSeq, mkQItemset, mkQItem] using this
  have hpair_mem : ∀ (s : QSeq PaperItem ℕ), s.ContainsPattern t' →
      ∃ j : Fin s.size, PaperItem.g ∈ (s.itemsets[j]).toItemset.items ∧
        x ∈ (s.itemsets[j]).toItemset.items := by
    intro s hs'
    rcases Pattern.le_iff_exists_embedding.mp (QSeq.containsPattern_iff.mp hs') with
      ⟨fs, _, hfssub⟩
    have hsz : s.toPattern.size = s.size := s.toPattern_size
    have hltj : (fs ⟨0, t'.size_pos⟩).val < s.size := hsz ▸ (fs ⟨0, t'.size_pos⟩).isLt
    have h0 := hfssub ⟨0, t'.size_pos⟩
    have heq : (s.itemsets.map QItemset.toItemset)[(fs ⟨0, t'.size_pos⟩).val]'(by
        rw [List.length_map, ← s.size_eq_itemsets_length]; exact hltj) =
        (s.itemsets[(fs ⟨0, t'.size_pos⟩).val]'hltj).toItemset :=
      List.getElem_map _
    have hle' : X ≤ (s.itemsets[(fs ⟨0, t'.size_pos⟩).val]'hltj).toItemset :=
      le_trans h0 (le_of_eq heq)
    exact ⟨⟨(fs ⟨0, t'.size_pos⟩).val, hltj⟩,
      Itemset.le_iff_subset.mp hle' .g hg_mem,
      Itemset.le_iff_subset.mp hle' x hxX⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx5
  rcases hx5 with rfl | rfl | rfl | rfl
  · rcases hpair_mem paperSeq3 hcontains3 with ⟨j, hjg, hja⟩
    fin_cases j <;>
      simp [paperSeq3, mkQSeq, mkQItemset, mkQItem] at hjg hja
  · rcases hpair_mem paperSeq1 hcontains1 with ⟨j, hjg, hjd⟩
    fin_cases j <;>
      simp [paperSeq1, mkQSeq, mkQItemset, mkQItem] at hjg hjd
  · rcases hpair_mem paperSeq3 hcontains3 with ⟨j, hjg, hjf⟩
    fin_cases j <;>
      simp [paperSeq3, mkQSeq, mkQItemset, mkQItem] at hjg hjf
  · exact hxg rfl

/-! ### Public Case-1 counterexamples (`main.tex:176-179, 402-439`) -/

/-- Counterexample to the literal non-strict index inequality `1 ≤ j₁ ≤ ... ≤ jₙ ≤ n'` in
Definition 3 (`main.tex:176-179`): reusing the same transaction index allows a length-2 q-sequence
`⟨[(a, 1)][(a, 1)]⟩` to be a non-strict q-subsequence of `⟨[(a, 1)]⟩`, strictly exceeding the host
q-sequence's total utility (`2 > 1`) and violating strict q-subsequence containment. -/
theorem nonStrictSubseq_counterexample :
    ∃ (A B : QSeq PaperItem ℕ),
      A.IsNonStrictSubseq B ∧
      ¬ A.IsSubseq B ∧
      qSeqUtil (fun _ ↦ 1) B < qSeqUtil (fun _ ↦ 1) A := by
  let x : QItemset PaperItem ℕ := mkQItemset [mkQItem .a 1]
  let A : QSeq PaperItem ℕ := mkQSeq [x, x]
  let B : QSeq PaperItem ℕ := mkQSeq [x]
  refine ⟨A, B, ?_, ?_, ?_⟩
  · rw [QSeq.isNonStrictSubseq_iff]
    refine ⟨fun _ ↦ ⟨0, by decide⟩, fun _ _ _ ↦ le_rfl, fun k ↦ ?_⟩
    rw [QItemset.contains_iff]
    fin_cases k <;> exact List.Sublist.refl _
  · intro hsub
    rw [QSeq.isSubseq_iff] at hsub
    rcases hsub with ⟨f, hf, _⟩
    have hlt : f ⟨0, by decide⟩ < f ⟨1, by decide⟩ := hf (by decide)
    have h0 : (f ⟨0, by decide⟩).val < 1 := (f ⟨0, by decide⟩).isLt
    have h1 : (f ⟨1, by decide⟩).val < 1 := (f ⟨1, by decide⟩).isLt
    exact absurd hlt (by omega)
  · decide

/-- Counterexample 1 to the literal self-bound claim in Definition 21 (`main.tex:418`) and
Theorem 2 (`main.tex:436-439`): on a positive-utility single-transaction dataset `⟨[(a, 10)]⟩`
with `p ≡ 10`, the 1-item pattern `t = ⟨(a)⟩` has zero remaining utility, so
`PEU(t) = 0 < 100 = u_max(t)`, yet `t` is itself a CHUSP for `minUtil = 50, minSup = 1`. -/
theorem peu_not_upper_bound_self :
    ∃ (db : SeqDB (Fin 1) PaperItem ℕ) (t : Pattern PaperItem),
      peu db t = 0 ∧
      dbMaxUtil db t = 100 ∧
      peu db t < dbMaxUtil db t ∧
      IsCHUSP db 50 1 t := by
  let s : QSeq PaperItem ℕ := mkQSeq [mkQItemset [mkQItem .a 10]]
  let db : SeqDB (Fin 1) PaperItem ℕ :=
    { profit := fun _ ↦ 10
      profit_pos := fun _ ↦ by decide
      seq := fun _ ↦ s }
  let t : Pattern PaperItem := Pattern.singleton .a
  refine ⟨db, t, by decide, by decide, by decide, ?_⟩
  rw [isCHUSP_iff]
  refine ⟨by decide, fun t' hfh' hlt _ ↦ ?_⟩
  have hsupp_pos : 0 < support db t' :=
    lt_of_lt_of_le Nat.one_pos (isFHUSP_iff.mp hfh').2
  have hlen : t'.length ≤ maxSeqLength db := length_le_maxSeqLength_of_support_pos db hsupp_pos
  have hmax : maxSeqLength db = 1 := by decide
  have hlt_len : t.length < t'.length := Pattern.length_lt_of_lt hlt
  have ht_len : t.length = 1 := by decide
  omega

/-- Single-sequence dataset `⟨[(a, 10)][(b, 1)][(c, 1)]⟩` with unit profits, used to refute the
unrestricted supersequence claims for both `PEU` (`main.tex:418`) and `RSU` (`main.tex:434`). -/
@[expose]
def counterexampleDB : SeqDB (Fin 1) PaperItem ℕ where
  profit := fun _ ↦ 1
  profit_pos := fun _ ↦ by decide
  seq := fun _ ↦
    mkQSeq [
      mkQItemset [mkQItem .a 10],
      mkQItemset [mkQItem .b 1],
      mkQItemset [mkQItem .c 1]
    ]

/-- Counterexample 2 to the literal supersequence bound in Definition 21 (`main.tex:418`):
even when `PEU(t₁) > 0` (`ru > 0`) and `t₁ < t₂`, a non-descendant supersequence `t₂ = ⟨(a)(b)⟩`
prepended before `t₁ = ⟨(b)⟩` has `PEU(t₁) = 2 < 11 = u_max(t₂)`. -/
theorem peu_not_upper_bound_of_subseq :
    ∃ (t₁ t₂ : Pattern PaperItem),
      t₁ < t₂ ∧
      0 < peu counterexampleDB t₁ ∧
      peu counterexampleDB t₁ = 2 ∧
      dbMaxUtil counterexampleDB t₂ = 11 ∧
      peu counterexampleDB t₁ < dbMaxUtil counterexampleDB t₂ := by
  refine ⟨Pattern.singleton .b, mkPattern [mkItemset [.a], mkItemset [.b]],
    by decide, by decide, by decide, by decide, by decide⟩

/-- Counterexample to the literal supersequence bound in Definition 22 (`main.tex:434`):
for parent `t₀ = ⟨(b)⟩`, child `t = ⟨(b)(c)⟩` (`IsOneStepExt t₀ t`), and supersequence
`t₂ = ⟨(a)(b)(c)⟩` (`t < t₂`), we have `RSU(t₀, t) = 2 < 12 = u_max(t₂)`. -/
theorem rsu_not_upper_bound_of_subseq :
    ∃ (t₀ t t₂ : Pattern PaperItem),
      IsOneStepExt t₀ t ∧
      t < t₂ ∧
      rsu counterexampleDB t₀ t = 2 ∧
      dbMaxUtil counterexampleDB t₂ = 12 ∧
      rsu counterexampleDB t₀ t < dbMaxUtil counterexampleDB t₂ := by
  let t₀ : Pattern PaperItem := Pattern.singleton .b
  let t : Pattern PaperItem := t₀.sExtend .c
  let t₂ : Pattern PaperItem := mkPattern [mkItemset [.a], mkItemset [.b], mkItemset [.c]]
  refine ⟨t₀, t, t₂, isOneStepExt_iff.mpr (Or.inr ⟨.c, rfl⟩),
    by decide, by decide, by decide, by decide⟩

/-! ### Concrete Algorithm 1 execution and joint intended-domain non-vacuity witness -/

/-- A compact non-degenerate two-sequence dataset with three items, multi-transaction sequences,
and multiple occurrences per sequence, reusing Table 1's unit profits. -/
@[expose]
def smallDB : SeqDB (Fin 2) PaperItem ℕ where
  profit := paperProfit
  profit_pos := paperProfit_pos
  seq
    | ⟨0, _⟩ => mkQSeq [
        mkQItemset [mkQItem .a 2, mkQItem .b 1],
        mkQItemset [mkQItem .b 2, mkQItem .c 1]
      ]
    | ⟨1, _⟩ => mkQSeq [
        mkQItemset [mkQItem .a 1, mkQItem .b 2],
        mkQItemset [mkQItem .c 3]
      ]

/-- Pattern `⟨(ab)(c)⟩` on `smallDB`. -/
@[expose]
def pat_ab_c : Pattern PaperItem :=
  mkPattern [mkItemset [.a, .b], mkItemset [.c]]

/-- Pattern `⟨(ab)(bc)⟩` on `smallDB`. -/
@[expose]
def pat_ab_bc : Pattern PaperItem :=
  mkPattern [mkItemset [.a, .b], mkItemset [.b, .c]]

private theorem sort_allDbItems_smallDB :
    (allDbItems smallDB).sort (· ≤ ·) = [PaperItem.a, .b, .c] := by
  have hall : allDbItems smallDB = ({PaperItem.a, .b, .c} : Finset PaperItem) := by decide
  rw [hall]
  have h1 : (insert PaperItem.a ({PaperItem.b, .c} : Finset PaperItem)).sort (· ≤ ·) =
      PaperItem.a :: ({PaperItem.b, .c} : Finset PaperItem).sort (· ≤ ·) :=
    Finset.sort_insert (r := (· ≤ ·)) (by decide) (by decide)
  have h2 : (insert PaperItem.b ({PaperItem.c} : Finset PaperItem)).sort (· ≤ ·) =
      PaperItem.b :: ({PaperItem.c} : Finset PaperItem).sort (· ≤ ·) :=
    Finset.sort_insert (r := (· ≤ ·)) (by decide) (by decide)
  exact h1.trans (congrArg (PaperItem.a :: ·) (h2.trans
    (congrArg (PaperItem.b :: ·) (Finset.sort_singleton (r := (· ≤ ·)) PaperItem.c))))

/-- Kernel-verified execution of Algorithm 1 on `smallDB` with `minUtil = 15, minSup = 2`:
five distinct FHUSPs collapse to the single CHUSP `⟨(ab)(c)⟩` (`u_max = 33, supp = 2`). -/
theorem smallDB_chuspAlgorithm_eval_sup2 :
    chuspAlgorithm smallDB 15 2 = {pat_ab_c} ∧
    IsCHUSP smallDB 15 2 pat_ab_c := by
  have heq : chuspAlgorithm smallDB 15 2 = {pat_ab_c} := by
    rw [chuspAlgorithm_eq_of_sort_eq smallDB 15 2 sort_allDbItems_smallDB]
    decide
  refine ⟨heq, (mem_chuspAlgorithm_iff smallDB 15 2 (Or.inl (by decide)) pat_ab_c).mp ?_⟩
  rw [heq]
  exact Finset.mem_singleton_self pat_ab_c

/-- Kernel-verified execution of Algorithm 1 on `smallDB` with `minUtil = 20, minSup = 1`:
produces two distinct CHUSPs `⟨(ab)(c)⟩` (`supp = 2`) and `⟨(ab)(bc)⟩` (`supp = 1`) with
`⟨(ab)(c)⟩ < ⟨(ab)(bc)⟩`. -/
theorem smallDB_chuspAlgorithm_eval_sup1 :
    chuspAlgorithm smallDB 20 1 = {pat_ab_c, pat_ab_bc} ∧
    IsCHUSP smallDB 20 1 pat_ab_c ∧
    IsCHUSP smallDB 20 1 pat_ab_bc := by
  have heq : chuspAlgorithm smallDB 20 1 = {pat_ab_c, pat_ab_bc} := by
    rw [chuspAlgorithm_eq_of_sort_eq smallDB 20 1 sort_allDbItems_smallDB]
    decide
  refine ⟨heq,
    (mem_chuspAlgorithm_iff smallDB 20 1 (Or.inl (by decide)) pat_ab_c).mp (by
      rw [heq]; simp),
    (mem_chuspAlgorithm_iff smallDB 20 1 (Or.inl (by decide)) pat_ab_bc).mp (by
      rw [heq]; simp)⟩

/-- Joint intended-domain non-vacuity witness on the multi-sequence dataset `smallDB`
simultaneously inhabiting the hypotheses of Theorems 1–3 (`swu_antitone`,
`dbMaxUtil_le_peu_of_isProperDescendant`, `dbMaxUtil_le_rsu_of_isDescendant`,
`not_isCHUSP_of_support_lt_descendant`), maximal closure (`exists_isCHUSP_ge_of_isFHUSP`),
incremental ULS updates (`extendULS_iExt_buildULS`, `extendULS_sExt_buildULS`), and Algorithm 1
exactness (`mem_chuspAlgorithm_iff`). -/
theorem joint_nonvacuity_witness :
    let t₀ := Pattern.singleton PaperItem.a
    let t₁ := t₀.iExtend PaperItem.b (by decide)
    let t₂ := t₁.sExtend PaperItem.c
    t₀ ≤ t₁ ∧
    IsOneStepExt t₀ t₁ ∧
    IsProperDescendant t₀ t₂ ∧
    IsDescendant t₁ t₂ ∧
    swu smallDB t₁ ≤ swu smallDB t₀ ∧
    dbMaxUtil smallDB t₂ ≤ peu smallDB t₀ ∧
    dbMaxUtil smallDB t₂ ≤ rsu smallDB t₀ t₁ ∧
    (0 < (15 : ℕ) ∨ 1 ≤ (2 : ℕ)) ∧
    IsFHUSP smallDB 15 2 t₁ ∧
    0 < support smallDB t₁ ∧
    IsCHUSP smallDB 15 2 t₂ ∧
    t₂ ∈ chuspAlgorithm smallDB 15 2 ∧
    extendULS_iExt paperProfit (smallDB.seq ⟨0, by decide⟩) PaperItem.b
      (buildULS paperProfit t₀ (smallDB.seq ⟨0, by decide⟩)) =
      buildULS paperProfit t₁ (smallDB.seq ⟨0, by decide⟩) ∧
    extendULS_sExt paperProfit (smallDB.seq ⟨0, by decide⟩) PaperItem.c
      (buildULS paperProfit t₁ (smallDB.seq ⟨0, by decide⟩)) =
      buildULS paperProfit t₂ (smallDB.seq ⟨0, by decide⟩) := by
  intro t₀ t₁ t₂
  have hstep1 : IsOneStepExt t₀ t₁ :=
    isOneStepExt_iff.mpr (Or.inl ⟨PaperItem.b, by decide, rfl⟩)
  have hstep2 : IsOneStepExt t₁ t₂ :=
    isOneStepExt_iff.mpr (Or.inr ⟨PaperItem.c, rfl⟩)
  have hdesc12 : IsDescendant t₁ t₂ := isDescendant_of_isOneStepExt hstep2
  have hprop02 : IsProperDescendant t₀ t₂ :=
    isProperDescendant_of_isProperDescendant_of_isDescendant
      (isProperDescendant_of_isOneStepExt hstep1) hdesc12
  have hle01 : t₀ ≤ t₁ := le_of_lt (isOneStepExt_lt hstep1)
  have ht2eq : t₂ = pat_ab_c := by decide
  have hch2 : IsCHUSP smallDB 15 2 t₂ := ht2eq ▸ smallDB_chuspAlgorithm_eval_sup2.2
  refine ⟨hle01, hstep1, hprop02, hdesc12,
    swu_antitone smallDB hle01,
    dbMaxUtil_le_peu_of_isProperDescendant smallDB hprop02,
    dbMaxUtil_le_rsu_of_isDescendant smallDB (isProperDescendant_of_isOneStepExt hstep1) hdesc12,
    Or.inl (by decide),
    by decide,
    by decide,
    hch2,
    (mem_chuspAlgorithm_iff smallDB 15 2 (Or.inl (by decide)) t₂).mpr hch2,
    extendULS_iExt_buildULS t₀ (smallDB.seq ⟨0, by decide⟩) PaperItem.b (by decide),
    extendULS_sExt_buildULS t₁ (smallDB.seq ⟨0, by decide⟩) PaperItem.c⟩

end Papers.arxiv_2302_11426
