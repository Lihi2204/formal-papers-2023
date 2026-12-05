module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wallace Peaslee, Attila Sali, Jun Yan, "An
   intermediate case of exponential multivalued forbidden matrix configuration",
   arXiv:2312.11446, https://arxiv.org/abs/2312.11446. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Digraph.Tournament
public import Papers.arxiv_2312_11446.GoodChoiceReduction

import Mathlib.Data.Finset.Max
import Mathlib.Tactic

/-!
# Closure Digraph `D̄_B(X)`, Independence Blocks, and Preliminary Block Bound

This module formalizes the first half of Section 3.2 of Wallace Peaslee, Attila Sali, and Jun Yan,
*An intermediate case of exponential multivalued forbidden matrix configuration*
(`arXiv:2312.11446v1`), under standard Lean axioms:

- **Closure digraph (`ClosureDigraphAdj`, `closureDigraph`)**: obtained from `zeroImpDigraph B X`
  by closing under distinct-vertex transitivity (Rule 1), `matI` extension (Rule 2), and `matIc`
  extension (Rule 3), with looplessness `isLoopless_closureDigraph` and 0-implication soundness
  `closureDigraph_adj_imp_hasZeroImplication`.
- **Independence equivalence and blocks (`indepRel`, `blockOf`, `blockSet`)**: Lemma 3.5
  (`indepRel_equivalence`), Lemma 3.6 (`blocks_same_direction`), topological block ordering
  `exists_block_ordering`, and Lemma 3.7 (`block_not_matIc_before`, `block_not_matI_after`).
- **Preliminary valid-column upper bound (`valid01Count_le_card_add_blocks`)**: Lemma 3.8 bounding
  `c(B, X) ≤ |X| + b(B, X) + 1` via explicit block-wise upper sets `blockUpperSet`.

## Source correspondence

From `mainr_3.tex` (`arXiv:2312.11446v1`), Section 3.2:

- Rules 1–3 (`mainr_3.tex:346-352`): `ClosureDigraphAdj`, `closureDigraph`,
  `isLoopless_closureDigraph`, `closureDigraph_adj_imp_hasZeroImplication`.
- Lemma 3.5: `indepRel`, `indepRel_equivalence`.
- Lemma 3.6 & block ordering: `blocks_same_direction`,
  `IsBlockOrdering`, `exists_block_ordering`.
- Lemma 3.7: `block_not_matIc_before`, `block_not_matI_after`.
- Lemma 3.8: `nonSingletonBlockCount`,
  `valid01Count_le_card_add_blocks`.

## Formalization Notes

None.
-/

public section

open Finset Function Relation

namespace Papers.arxiv_2312_11446

section ClosureAndBlocks

private lemma card_triple {V : Type*} [DecidableEq V] {i j k : V}
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) : ({i, j, k} : Finset V).card = 3 :=
  Finset.card_eq_three.mpr ⟨i, j, k, hij, hik, hjk, rfl⟩

private lemma triple_swap12 {V : Type*} [DecidableEq V] (a b c : V) :
    ({a, b, c} : Finset V) = {b, a, c} := by ext w; simp; tauto

private lemma triple_rot {V : Type*} [DecidableEq V] (a b c : V) :
    ({a, b, c} : Finset V) = {b, c, a} := by ext w; simp; tauto

private lemma triple_rot' {V : Type*} [DecidableEq V] (a b c : V) :
    ({a, b, c} : Finset V) = {c, a, b} := by ext w; simp; tauto

private lemma triple_swap23 {V : Type*} [DecidableEq V] (a b c : V) :
    ({a, b, c} : Finset V) = {a, c, b} := by ext w; simp; tauto

private lemma triple_rev {V : Type*} [DecidableEq V] (a b c : V) :
    ({a, b, c} : Finset V) = {c, b, a} := by ext w; simp; tauto

private lemma exists_mem_ne_of_one_lt_card {V : Type*} {s : Finset V}
    (hs : 1 < s.card) (a : V) : ∃ b ∈ s, b ≠ a := by
  classical
  have hpos : 0 < (s.erase a).card := by
    by_cases ha : a ∈ s
    · rw [Finset.card_erase_of_mem ha]; omega
    · rw [Finset.erase_eq_of_notMem ha]; omega
  obtain ⟨b, hb⟩ := Finset.card_pos.1 hpos
  exact ⟨b, Finset.mem_of_mem_erase hb, Finset.ne_of_mem_erase hb⟩

private lemma fin2_eq_zero_or_one (x : Fin 2) : x = 0 ∨ x = 1 := by omega

/-- Inductive adjacency relation of the closure digraph `D̄_B(X)` generated from
`zeroImpDigraph B X` by distinct-vertex transitivity and propagation across `I` and `I^c`
triples. -/
inductive ClosureDigraphAdj {m : ℕ} (B : Choice (Fin m)) (X : Finset (Fin m)) :
    ↥X → ↥X → Prop
  /-- Every directed edge of `zeroImpDigraph B X` lies in `ClosureDigraphAdj B X`. -/
  | base {i j : ↥X} : (zeroImpDigraph B X).Adj i j → ClosureDigraphAdj B X i j
  /-- Transitivity on pairwise distinct vertices `i, j, k ∈ X`. -/
  | trans_ne {i j k : ↥X} : i ≠ j → i ≠ k → j ≠ k →
      ClosureDigraphAdj B X i j → ClosureDigraphAdj B X j k → ClosureDigraphAdj B X i k
  /-- If `B_{i,j,k} = I` on distinct `i, j, k ∈ X` and `i → j`, then `i → k`. -/
  | matI {i j k : ↥X} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
      (B.restrict X).matrixOfTriple i j k hij hik hjk = matI →
      ClosureDigraphAdj B X i j → ClosureDigraphAdj B X i k
  /-- If `B_{i,j,k} = I^c` on distinct `i, j, k ∈ X` and `i → j`, then `k → j`. -/
  | matIc {i j k : ↥X} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
      (B.restrict X).matrixOfTriple i j k hij hik hjk = matIc →
      ClosureDigraphAdj B X i j → ClosureDigraphAdj B X k j

/-- The closure digraph `D̄_B(X)` on vertex set `↥X`. -/
@[expose] def closureDigraph {m : ℕ} (B : Choice (Fin m)) (X : Finset (Fin m)) : Digraph ↥X where
  Adj := ClosureDigraphAdj B X

theorem closureDigraph_def {m : ℕ} (B : Choice (Fin m)) (X : Finset (Fin m)) :
    closureDigraph B X = ⟨ClosureDigraphAdj B X⟩ := rfl

@[simp, grind =]
theorem closureDigraph_adj {m : ℕ} (B : Choice (Fin m)) (X : Finset (Fin m)) (i j : ↥X) :
    (closureDigraph B X).Adj i j ↔ ClosureDigraphAdj B X i j := Iff.rfl

theorem zeroImpDigraph_le_closureDigraph {m : ℕ} (B : Choice (Fin m)) (X : Finset (Fin m)) :
    zeroImpDigraph B X ≤ closureDigraph B X :=
  fun _ _ hadj ↦ ClosureDigraphAdj.base hadj

/-- `closureDigraph B X` is loopless (Rules 1–3 never introduce loops). -/
theorem isLoopless_closureDigraph {m : ℕ} (B : Choice (Fin m)) (X : Finset (Fin m)) :
    (closureDigraph B X).IsLoopless := by
  have hne : ∀ {i j : ↥X}, ClosureDigraphAdj B X i j → i ≠ j := by
    intro i j h
    induction h with
    | base hadj => exact fun heq ↦ isLoopless_zeroImpDigraph B X _ (heq ▸ hadj)
    | trans_ne _ hik _ _ _ _ _ => exact hik
    | matI _ hik _ _ _ _ => exact hik
    | matIc _ _ hjk _ _ _ => exact hjk.symm
  exact fun i hi ↦ hne hi rfl

theorem closureDigraph_adj_trans_of_ne {m : ℕ} {B : Choice (Fin m)} {X : Finset (Fin m)}
    {i j k : ↥X} (hik : i ≠ k) (hij : (closureDigraph B X).Adj i j)
    (hjk : (closureDigraph B X).Adj j k) :
    (closureDigraph B X).Adj i k :=
  ClosureDigraphAdj.trans_ne ((isLoopless_closureDigraph B X).ne_of_adj hij) hik
    ((isLoopless_closureDigraph B X).ne_of_adj hjk) hij hjk

/-- Not-valid helper when `(B.restrict X).matrixOfTriple i j k = matI` and `c` has `1` at `k` and
`0` at `i, j`. -/
theorem not_mem_valid01Set_of_matI {m : ℕ} {B : Choice (Fin m)} {X : Finset (Fin m)}
    {i j k : ↥X} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (hI : (B.restrict X).matrixOfTriple i j k hij hik hjk = matI)
    {c : ↥X → Fin 2} (hci : c i = 0) (hcj : c j = 0) (hck : c k = 1) :
    c ∉ valid01Set B X := by
  intro hc
  have hfalse := ((B.restrict X).matrixOfTriple_eq_matI_iff hij hik hjk).1 hI ⟨k, by simp⟩
  have hs : ({i, j, k} : Finset ↥X).card = 3 := card_triple hij hik hjk
  obtain ⟨v, hv⟩ := (mem_valid01Set.1 hc) {i, j, k} hs ⟨k, by simp⟩
  apply hv
  rw [forbTripleVec_apply, hfalse]
  simp only [Bool.false_eq_true, ↓reduceIte]
  rcases (by simpa only [Finset.mem_insert, Finset.mem_singleton] using v.2 :
      v.1 = i ∨ v.1 = j ∨ v.1 = k) with hvi | hvj | hvk
  · have hne : v ≠ ⟨k, by simp⟩ := fun h ↦ hik (hvi.symm.trans (congrArg Subtype.val h))
    simp [hne, hvi, hci]
  · have hne : v ≠ ⟨k, by simp⟩ := fun h ↦ hjk (hvj.symm.trans (congrArg Subtype.val h))
    simp [hne, hvj, hcj]
  · have heq : v = ⟨k, by simp⟩ := Subtype.ext hvk
    simp [heq, hck]

/-- Not-valid helper when `(B.restrict X).matrixOfTriple i j k = matIc` and `c` has `0` at `k` and
`1` at `i, j`. -/
theorem not_mem_valid01Set_of_matIc {m : ℕ} {B : Choice (Fin m)} {X : Finset (Fin m)}
    {i j k : ↥X} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (hIc : (B.restrict X).matrixOfTriple i j k hij hik hjk = matIc)
    {c : ↥X → Fin 2} (hci : c i = 1) (hcj : c j = 1) (hck : c k = 0) :
    c ∉ valid01Set B X := by
  intro hc
  have htrue := ((B.restrict X).matrixOfTriple_eq_matIc_iff hij hik hjk).1 hIc ⟨k, by simp⟩
  have hs : ({i, j, k} : Finset ↥X).card = 3 := card_triple hij hik hjk
  obtain ⟨v, hv⟩ := (mem_valid01Set.1 hc) {i, j, k} hs ⟨k, by simp⟩
  apply hv
  rw [forbTripleVec_apply, htrue]
  simp only [↓reduceIte]
  rcases (by simpa only [Finset.mem_insert, Finset.mem_singleton] using v.2 :
      v.1 = i ∨ v.1 = j ∨ v.1 = k) with hvi | hvj | hvk
  · have hne : v ≠ ⟨k, by simp⟩ := fun h ↦ hik (hvi.symm.trans (congrArg Subtype.val h))
    simp [hne, hvi, hci]
  · have hne : v ≠ ⟨k, by simp⟩ := fun h ↦ hjk (hvj.symm.trans (congrArg Subtype.val h))
    simp [hne, hvj, hcj]
  · have heq : v = ⟨k, by simp⟩ := Subtype.ext hvk
    simp [heq, hck]

/-- Permutation invariance of `matrixOfTriple = matI`. -/
theorem matrixOfTriple_eq_matI_of_set_eq {V : Type*} [DecidableEq V] (B : Choice V)
    {i₁ j₁ k₁ i₂ j₂ k₂ : V}
    (hij₁ : i₁ ≠ j₁) (hik₁ : i₁ ≠ k₁) (hjk₁ : j₁ ≠ k₁)
    (hij₂ : i₂ ≠ j₂) (hik₂ : i₂ ≠ k₂) (hjk₂ : j₂ ≠ k₂)
    (hset : ({i₁, j₁, k₁} : Finset V) = {i₂, j₂, k₂}) :
    B.matrixOfTriple i₁ j₁ k₁ hij₁ hik₁ hjk₁ = matI ↔
      B.matrixOfTriple i₂ j₂ k₂ hij₂ hik₂ hjk₂ = matI := by
  rw [B.matrixOfTriple_eq_matI_iff hij₁ hik₁ hjk₁, B.matrixOfTriple_eq_matI_iff hij₂ hik₂ hjk₂]
  refine ⟨fun h u ↦ ?_, fun h u ↦ ?_⟩
  · let u' : ({i₁, j₁, k₁} : Finset V) := ⟨u.1, hset.symm ▸ u.2⟩
    exact (B.forbidsZeroAt_congr hset.symm _ _ (rfl : u.1 = u'.1)).trans (h u')
  · let u' : ({i₂, j₂, k₂} : Finset V) := ⟨u.1, hset ▸ u.2⟩
    exact (B.forbidsZeroAt_congr hset _ _ (rfl : u.1 = u'.1)).trans (h u')

/-- Permutation invariance of `matrixOfTriple = matIc`. -/
theorem matrixOfTriple_eq_matIc_of_set_eq {V : Type*} [DecidableEq V] (B : Choice V)
    {i₁ j₁ k₁ i₂ j₂ k₂ : V}
    (hij₁ : i₁ ≠ j₁) (hik₁ : i₁ ≠ k₁) (hjk₁ : j₁ ≠ k₁)
    (hij₂ : i₂ ≠ j₂) (hik₂ : i₂ ≠ k₂) (hjk₂ : j₂ ≠ k₂)
    (hset : ({i₁, j₁, k₁} : Finset V) = {i₂, j₂, k₂}) :
    B.matrixOfTriple i₁ j₁ k₁ hij₁ hik₁ hjk₁ = matIc ↔
      B.matrixOfTriple i₂ j₂ k₂ hij₂ hik₂ hjk₂ = matIc := by
  rw [B.matrixOfTriple_eq_matIc_iff hij₁ hik₁ hjk₁, B.matrixOfTriple_eq_matIc_iff hij₂ hik₂ hjk₂]
  refine ⟨fun h u ↦ ?_, fun h u ↦ ?_⟩
  · let u' : ({i₁, j₁, k₁} : Finset V) := ⟨u.1, hset.symm ▸ u.2⟩
    exact (B.forbidsZeroAt_congr hset.symm _ _ (rfl : u.1 = u'.1)).trans (h u')
  · let u' : ({i₂, j₂, k₂} : Finset V) := ⟨u.1, hset ▸ u.2⟩
    exact (B.forbidsZeroAt_congr hset _ _ (rfl : u.1 = u'.1)).trans (h u')

/-- Every directed edge of `closureDigraph B X` is a genuine 0-implication on `X`. -/
theorem closureDigraph_adj_imp_hasZeroImplication {m : ℕ} (B : Choice (Fin m))
    (X : Finset (Fin m)) {i j : ↥X} (hadj : (closureDigraph B X).Adj i j) :
    HasZeroImplication B X i j := by
  induction hadj with
  | base h => exact zeroImpDigraph_adj_imp_hasZeroImplication B X h
  | trans_ne _ hik _ _ _ ih1 ih2 =>
    exact ⟨hik, fun c hc hci ↦ ih2.2 c hc (ih1.2 c hc hci)⟩
  | matI hij hik hjk hI _ ih =>
    refine ⟨hik, fun c hc hci ↦ ?_⟩
    have hcj : c _ = 0 := ih.2 c hc hci
    rcases fin2_eq_zero_or_one (c _) with hck0 | hck1
    · exact hck0
    · exact (not_mem_valid01Set_of_matI hij hik hjk hI hci hcj hck1 hc).elim
  | @matIc a b d hab had hbd hIc _ ih =>
    refine ⟨hbd.symm, fun c hc hcd ↦ ?_⟩
    rcases fin2_eq_zero_or_one (c b) with hcb0 | hcb1
    · exact hcb0
    · rcases fin2_eq_zero_or_one (c a) with hca0 | hca1
      · have := ih.2 c hc hca0; rw [this] at hcb1; exact absurd hcb1 (by decide)
      · exact (not_mem_valid01Set_of_matIc hab had hbd hIc hca1 hcb1 hcd hc).elim

/-- Independence relation `i ~ j` on `↥X`: no directed edge between `i` and `j` in either direction
in `closureDigraph B X`. -/
@[expose] def indepRel {m : ℕ} (B : Choice (Fin m)) (X : Finset (Fin m)) (i j : ↥X) : Prop :=
  ¬ (closureDigraph B X).Adj i j ∧ ¬ (closureDigraph B X).Adj j i

theorem indepRel_iff {m : ℕ} (B : Choice (Fin m)) (X : Finset (Fin m)) (i j : ↥X) :
    indepRel B X i j ↔ ¬ (closureDigraph B X).Adj i j ∧ ¬ (closureDigraph B X).Adj j i := Iff.rfl

theorem indepRel_refl {m : ℕ} (B : Choice (Fin m)) (X : Finset (Fin m)) (i : ↥X) :
    indepRel B X i i :=
  ⟨isLoopless_closureDigraph B X i, isLoopless_closureDigraph B X i⟩

theorem indepRel_symm {m : ℕ} {B : Choice (Fin m)} {X : Finset (Fin m)} {i j : ↥X}
    (h : indepRel B X i j) : indepRel B X j i :=
  ⟨h.2, h.1⟩

private lemma matI_or_matIc_of_two_indep {m : ℕ} {B : Choice (Fin m)} {X : Finset (Fin m)}
    {i j k : ↥X} (hij_ne : i ≠ j) (hik_ne : i ≠ k) (hjk_ne : j ≠ k)
    (hij : indepRel B X i j) (hjk : indepRel B X j k) :
    (B.restrict X).matrixOfTriple i j k hij_ne hik_ne hjk_ne = matI ∨
      (B.restrict X).matrixOfTriple i j k hij_ne hik_ne hjk_ne = matIc := by
  classical
  have hij_v : i.1 ≠ j.1 := Subtype.coe_ne_coe.2 hij_ne
  have hik_v : i.1 ≠ k.1 := Subtype.coe_ne_coe.2 hik_ne
  have hjk_v : j.1 ≠ k.1 := Subtype.coe_ne_coe.2 hjk_ne
  let s : Finset (Fin m) := {i.1, j.1, k.1}
  have hs : s.card = 3 := card_triple hij_v hik_v hjk_v
  let sX : Finset ↥X := {i, j, k}
  have hsX : sX.card = 3 := card_triple hij_ne hik_ne hjk_ne
  have hmap : sX.map ⟨Subtype.val, Subtype.val_injective⟩ = s := by ext x; simp [s, sX]
  have hadj_of : ∀ (u v w : ↥X) (huv : u.1 ≠ v.1) (huw : u.1 ≠ w.1) (hvw : v.1 ≠ w.1)
      (hset : ({u.1, v.1, w.1} : Finset (Fin m)) = s),
      B.forbidsZeroAt s hs ⟨u.1, hset ▸ by simp⟩ = true →
      B.forbidsZeroAt s hs ⟨v.1, hset ▸ by simp⟩ = false →
      (closureDigraph B X).Adj u v := by
    intro u v w huv huw hvw hset h1 h2
    apply ClosureDigraphAdj.base
    rw [zeroImpDigraph_adj]
    change 0 < (Finset.univ.filter _).card
    rw [Finset.card_pos]
    exact ⟨w, Finset.mem_filter.2 ⟨Finset.mem_univ _, huv, huw, hvw,
      (B.forbidsZeroAt_congr hset (card_triple huv huw hvw) hs rfl).trans h1,
      (B.forbidsZeroAt_congr hset (card_triple huv huw hvw) hs rfl).trans h2⟩⟩
  cases hbi : B.forbidsZeroAt s hs ⟨i.1, by simp [s]⟩ <;>
    cases hbj : B.forbidsZeroAt s hs ⟨j.1, by simp [s]⟩ <;>
    cases hbk : B.forbidsZeroAt s hs ⟨k.1, by simp [s]⟩
  · left; rw [(B.restrict X).matrixOfTriple_eq_matI_iff]
    intro u; rw [Choice.restrict_forbidsZeroAt]
    let u₁ : ↥(sX.map ⟨Subtype.val, Subtype.val_injective⟩) :=
      ⟨u.1.1, Finset.mem_map.2 ⟨u.1, u.2, rfl⟩⟩
    let u₂ : ↥s := ⟨u.1.1, hmap ▸ u₁.2⟩
    rw [@Choice.forbidsZeroAt_congr _ B _ _ hmap (by simpa using hsX) hs u₁ u₂ rfl]
    rcases (by simpa only [sX, Finset.mem_insert, Finset.mem_singleton] using u.2 :
        u.1 = i ∨ u.1 = j ∨ u.1 = k) with h | h | h
    · simpa [u₂, h] using hbi
    · simpa [u₂, h] using hbj
    · simpa [u₂, h] using hbk
  · exact (hjk.2 (hadj_of k j i hjk_v.symm hik_v.symm hij_v.symm
      (triple_rev i.1 j.1 k.1).symm hbk hbj)).elim
  · exact (hij.2 (hadj_of j i k hij_v.symm hjk_v hik_v
      (triple_swap12 i.1 j.1 k.1).symm hbj hbi)).elim
  · exact (hij.2 (hadj_of j i k hij_v.symm hjk_v hik_v
      (triple_swap12 i.1 j.1 k.1).symm hbj hbi)).elim
  · exact (hij.1 (hadj_of i j k hij_v hik_v hjk_v rfl hbi hbj)).elim
  · exact (hij.1 (hadj_of i j k hij_v hik_v hjk_v rfl hbi hbj)).elim
  · exact (hjk.1 (hadj_of j k i hjk_v hij_v.symm hik_v.symm
      (triple_rot i.1 j.1 k.1).symm hbj hbk)).elim
  · right; rw [(B.restrict X).matrixOfTriple_eq_matIc_iff]
    intro u; rw [Choice.restrict_forbidsZeroAt]
    let u₁ : ↥(sX.map ⟨Subtype.val, Subtype.val_injective⟩) :=
      ⟨u.1.1, Finset.mem_map.2 ⟨u.1, u.2, rfl⟩⟩
    let u₂ : ↥s := ⟨u.1.1, hmap ▸ u₁.2⟩
    rw [@Choice.forbidsZeroAt_congr _ B _ _ hmap (by simpa using hsX) hs u₁ u₂ rfl]
    rcases (by simpa only [sX, Finset.mem_insert, Finset.mem_singleton] using u.2 :
        u.1 = i ∨ u.1 = j ∨ u.1 = k) with h | h | h
    · simpa [u₂, h] using hbi
    · simpa [u₂, h] using hbj
    · simpa [u₂, h] using hbk

/-- `indepRel B X` is an equivalence relation on `↥X`. -/
theorem indepRel_equivalence {m : ℕ} (B : Choice (Fin m)) (X : Finset (Fin m)) :
    Equivalence (indepRel B X) where
  refl := indepRel_refl B X
  symm := indepRel_symm
  trans {i j k} hij hjk := by
    rcases eq_or_ne i k with rfl | hik_eq
    · exact indepRel_refl B X i
    rcases eq_or_ne i j with rfl | hij_eq
    · exact hjk
    rcases eq_or_ne j k with rfl | hjk_eq
    · exact hij
    rcases matI_or_matIc_of_two_indep hij_eq hik_eq hjk_eq hij hjk with hI | hIc
    · refine ⟨fun hadj ↦ hij.1 ?_, fun hadj ↦ hjk.2 ?_⟩
      · have hI' := (matrixOfTriple_eq_matI_of_set_eq (B.restrict X) hij_eq hik_eq hjk_eq
          hik_eq hij_eq hjk_eq.symm (triple_swap23 i j k)).1 hI
        exact ClosureDigraphAdj.matI hik_eq hij_eq hjk_eq.symm hI' hadj
      · have hI' := (matrixOfTriple_eq_matI_of_set_eq (B.restrict X) hij_eq hik_eq hjk_eq
          hik_eq.symm hjk_eq.symm hij_eq (triple_rot' i j k)).1 hI
        exact ClosureDigraphAdj.matI hik_eq.symm hjk_eq.symm hij_eq hI' hadj
    · refine ⟨fun hadj ↦ hjk.1 ?_, fun hadj ↦ hij.2 ?_⟩
      · have hIc' := (matrixOfTriple_eq_matIc_of_set_eq (B.restrict X) hij_eq hik_eq hjk_eq
          hik_eq hij_eq hjk_eq.symm (triple_swap23 i j k)).1 hIc
        exact ClosureDigraphAdj.matIc hik_eq hij_eq hjk_eq.symm hIc' hadj
      · have hIc' := (matrixOfTriple_eq_matIc_of_set_eq (B.restrict X) hij_eq hik_eq hjk_eq
          hik_eq.symm hjk_eq.symm hij_eq (triple_rot' i j k)).1 hIc
        exact ClosureDigraphAdj.matIc hik_eq.symm hjk_eq.symm hij_eq hIc' hadj

/-- The equivalence class (block) of `i : ↥X` under `indepRel B X`. -/
@[expose] noncomputable def blockOf {m : ℕ} (B : Choice (Fin m)) (X : Finset (Fin m))
    (i : ↥X) : Finset ↥X := by
  classical exact Finset.univ.filter (indepRel B X i)

@[simp]
theorem mem_blockOf_iff {m : ℕ} {B : Choice (Fin m)} {X : Finset (Fin m)} {i j : ↥X} :
    j ∈ blockOf B X i ↔ indepRel B X i j := by
  classical simp [blockOf]

theorem self_mem_blockOf {m : ℕ} (B : Choice (Fin m)) (X : Finset (Fin m)) (i : ↥X) :
    i ∈ blockOf B X i :=
  mem_blockOf_iff.2 (indepRel_refl B X i)

theorem blockOf_nonempty {m : ℕ} (B : Choice (Fin m)) (X : Finset (Fin m)) (i : ↥X) :
    (blockOf B X i).Nonempty :=
  ⟨i, self_mem_blockOf B X i⟩

theorem blockOf_eq_iff {m : ℕ} {B : Choice (Fin m)} {X : Finset (Fin m)} {i j : ↥X} :
    blockOf B X i = blockOf B X j ↔ indepRel B X i j := by
  have heqv := indepRel_equivalence B X
  refine ⟨fun h ↦ mem_blockOf_iff.1 (h ▸ self_mem_blockOf B X j), fun hij ↦ ?_⟩
  ext k; simp only [mem_blockOf_iff]
  exact ⟨fun hik ↦ heqv.trans (heqv.symm hij) hik, fun hjk ↦ heqv.trans hij hjk⟩

/-- The `Finset` of all blocks of `closureDigraph B X`. -/
@[expose] noncomputable def blockSet {m : ℕ} (B : Choice (Fin m)) (X : Finset (Fin m)) :
    Finset (Finset ↥X) := by
  classical exact Finset.univ.image (blockOf B X)

@[simp]
theorem mem_blockSet_iff {m : ℕ} {B : Choice (Fin m)} {X : Finset (Fin m)} {D : Finset ↥X} :
    D ∈ blockSet B X ↔ ∃ i : ↥X, blockOf B X i = D := by
  classical simp [blockSet]

theorem blockOf_mem_blockSet {m : ℕ} (B : Choice (Fin m)) (X : Finset (Fin m)) (i : ↥X) :
    blockOf B X i ∈ blockSet B X :=
  mem_blockSet_iff.2 ⟨i, rfl⟩

theorem nonempty_of_mem_blockSet {m : ℕ} {B : Choice (Fin m)} {X : Finset (Fin m)}
    {D : Finset ↥X} (hD : D ∈ blockSet B X) : D.Nonempty := by
  obtain ⟨i, rfl⟩ := mem_blockSet_iff.1 hD
  exact blockOf_nonempty B X i

theorem eq_blockOf_of_mem_blockSet {m : ℕ} {B : Choice (Fin m)} {X : Finset (Fin m)}
    {D : Finset ↥X} (hD : D ∈ blockSet B X) {i : ↥X} (hi : i ∈ D) :
    D = blockOf B X i := by
  obtain ⟨i₀, rfl⟩ := mem_blockSet_iff.1 hD
  exact (blockOf_eq_iff.2 (mem_blockOf_iff.1 hi))

theorem indepRel_of_mem_blockSet {m : ℕ} {B : Choice (Fin m)} {X : Finset (Fin m)}
    {D : Finset ↥X} (hD : D ∈ blockSet B X) {i j : ↥X} (hi : i ∈ D) (hj : j ∈ D) :
    indepRel B X i j := by
  rw [eq_blockOf_of_mem_blockSet hD hi] at hj
  exact mem_blockOf_iff.1 hj

theorem pairwiseDisjoint_blockSet {m : ℕ} (B : Choice (Fin m)) (X : Finset (Fin m)) :
    (blockSet B X : Set (Finset ↥X)).PairwiseDisjoint id := by
  intro D₁ hD₁ D₂ hD₂ hne
  exact Finset.disjoint_left.2 fun x hx₁ hx₂ ↦
    hne ((eq_blockOf_of_mem_blockSet hD₁ hx₁).trans (eq_blockOf_of_mem_blockSet hD₂ hx₂).symm)

theorem biUnion_blockSet {m : ℕ} (B : Choice (Fin m)) (X : Finset (Fin m)) :
    (blockSet B X).biUnion id = Finset.univ := by
  ext x
  simp only [Finset.mem_biUnion, id_eq, Finset.mem_univ, iff_true]
  exact ⟨blockOf B X x, blockOf_mem_blockSet B X x, self_mem_blockOf B X x⟩

theorem adj_or_adj_of_ne_blockSet {m : ℕ} {B : Choice (Fin m)} {X : Finset (Fin m)}
    {D₁ D₂ : Finset ↥X} (hD₁ : D₁ ∈ blockSet B X) (hD₂ : D₂ ∈ blockSet B X)
    (hne : D₁ ≠ D₂) {i j : ↥X} (hi : i ∈ D₁) (hj : j ∈ D₂) :
    (closureDigraph B X).Adj i j ∨ (closureDigraph B X).Adj j i := by
  by_contra hnone
  push Not at hnone
  have hind : indepRel B X i j := hnone
  exact hne ((eq_blockOf_of_mem_blockSet hD₁ hi).trans
    ((blockOf_eq_iff.2 hind).trans (eq_blockOf_of_mem_blockSet hD₂ hj).symm))

/-- The number `b(B, X)` of blocks on `X` of size at least `2`. -/
@[expose] noncomputable def nonSingletonBlockCount {m : ℕ} (B : Choice (Fin m))
    (X : Finset (Fin m)) : ℕ :=
  ((blockSet B X).filter fun D ↦ 2 ≤ D.card).card

theorem nonSingletonBlockCount_def {m : ℕ} (B : Choice (Fin m)) (X : Finset (Fin m)) :
    nonSingletonBlockCount B X = ((blockSet B X).filter fun D ↦ 2 ≤ D.card).card := rfl

private lemma not_both_dir_vertex_of_two_le {m : ℕ} {B : Choice (Fin m)} {X : Finset (Fin m)}
    {D₁ D₂ : Finset ↥X} (hD₁ : D₁ ∈ blockSet B X) (hD₂ : D₂ ∈ blockSet B X)
    (hne : D₁ ≠ D₂) (hcard : 2 ≤ D₁.card) {b : ↥X} (hb : b ∈ D₂)
    {a₁ a₂ : ↥X} (ha₁ : a₁ ∈ D₁) (ha₂ : a₂ ∈ D₁)
    (h1 : (closureDigraph B X).Adj a₁ b) (h2 : (closureDigraph B X).Adj b a₂) : False := by
  rcases eq_or_ne a₁ a₂ with rfl | ha_ne
  · obtain ⟨a', ha'D₁, ha'_ne⟩ := exists_mem_ne_of_one_lt_card (by omega : 1 < D₁.card) a₁
    rcases adj_or_adj_of_ne_blockSet hD₁ hD₂ hne ha'D₁ hb with h' | h'
    · exact (indepRel_of_mem_blockSet hD₁ ha'D₁ ha₁).1
        (closureDigraph_adj_trans_of_ne ha'_ne h' h2)
    · exact (indepRel_of_mem_blockSet hD₁ ha₁ ha'D₁).1
        (closureDigraph_adj_trans_of_ne ha'_ne.symm h1 h')
  · exact (indepRel_of_mem_blockSet hD₁ ha₁ ha₂).1 (closureDigraph_adj_trans_of_ne ha_ne h1 h2)

/-- If `D₁ ≠ D₂` are blocks on `X` and at least one has size `≥ 2`, all `closureDigraph B X`
edges between `D₁` and `D₂` point in the same direction. -/
theorem blocks_same_direction {m : ℕ} {B : Choice (Fin m)} {X : Finset (Fin m)}
    {D₁ D₂ : Finset ↥X} (hD₁ : D₁ ∈ blockSet B X) (hD₂ : D₂ ∈ blockSet B X)
    (hne : D₁ ≠ D₂) (hcard : 2 ≤ D₁.card ∨ 2 ≤ D₂.card) :
    (∀ i ∈ D₁, ∀ j ∈ D₂, (closureDigraph B X).Adj i j ∧ ¬ (closureDigraph B X).Adj j i) ∨
    (∀ i ∈ D₁, ∀ j ∈ D₂, (closureDigraph B X).Adj j i ∧ ¬ (closureDigraph B X).Adj i j) := by
  have hno_opp : ∀ i₁ ∈ D₁, ∀ j₁ ∈ D₂, ∀ i₂ ∈ D₁, ∀ j₂ ∈ D₂,
      (closureDigraph B X).Adj i₁ j₁ → ¬ (closureDigraph B X).Adj j₂ i₂ := by
    intro i₁ hi₁ j₁ hj₁ i₂ hi₂ j₂ hj₂ h1 h2
    rcases hcard with hc1 | hc2
    · have hall_j₁ : ∀ a ∈ D₁, (closureDigraph B X).Adj a j₁ := fun a ha ↦
        (adj_or_adj_of_ne_blockSet hD₁ hD₂ hne ha hj₁).resolve_right fun hja ↦
          not_both_dir_vertex_of_two_le hD₁ hD₂ hne hc1 hj₁ hi₁ ha h1 hja
      have hall_j₂ : ∀ a ∈ D₁, (closureDigraph B X).Adj j₂ a := fun a ha ↦
        (adj_or_adj_of_ne_blockSet hD₁ hD₂ hne ha hj₂).resolve_left fun haj ↦
          not_both_dir_vertex_of_two_le hD₁ hD₂ hne hc1 hj₂ ha hi₂ haj h2
      have hj_ne : j₂ ≠ j₁ := fun heq ↦
        not_both_dir_vertex_of_two_le hD₁ hD₂ hne hc1 hj₁ hi₁ hi₁ h1 (heq ▸ hall_j₂ i₁ hi₁)
      exact (indepRel_of_mem_blockSet hD₂ hj₂ hj₁).1
        (closureDigraph_adj_trans_of_ne hj_ne (hall_j₂ i₁ hi₁) (hall_j₁ i₁ hi₁))
    · have hall_i₁ : ∀ b ∈ D₂, (closureDigraph B X).Adj i₁ b := fun b hb ↦
        (adj_or_adj_of_ne_blockSet hD₁ hD₂ hne hi₁ hb).resolve_right fun hbi ↦
          not_both_dir_vertex_of_two_le hD₂ hD₁ hne.symm hc2 hi₁ hb hj₁ hbi h1
      have hall_i₂ : ∀ b ∈ D₂, (closureDigraph B X).Adj b i₂ := fun b hb ↦
        (adj_or_adj_of_ne_blockSet hD₁ hD₂ hne hi₂ hb).resolve_left fun hib ↦
          not_both_dir_vertex_of_two_le hD₂ hD₁ hne.symm hc2 hi₂ hj₂ hb h2 hib
      have hi_ne : i₁ ≠ i₂ := fun heq ↦
        not_both_dir_vertex_of_two_le hD₂ hD₁ hne.symm hc2 hi₁ hj₁ hj₁ (heq ▸ hall_i₂ j₁ hj₁) h1
      exact (indepRel_of_mem_blockSet hD₁ hi₁ hi₂).1
        (closureDigraph_adj_trans_of_ne hi_ne (hall_i₁ j₁ hj₁) (hall_i₂ j₁ hj₁))
  obtain ⟨i₀, hi₀⟩ := nonempty_of_mem_blockSet hD₁
  obtain ⟨j₀, hj₀⟩ := nonempty_of_mem_blockSet hD₂
  rcases adj_or_adj_of_ne_blockSet hD₁ hD₂ hne hi₀ hj₀ with h1 | h2
  · left; intro i hi j hj
    have hnot : ¬ (closureDigraph B X).Adj j i := hno_opp i₀ hi₀ j₀ hj₀ i hi j hj h1
    exact ⟨(adj_or_adj_of_ne_blockSet hD₁ hD₂ hne hi hj).resolve_right hnot, hnot⟩
  · right; intro i hi j hj
    have hnot : ¬ (closureDigraph B X).Adj i j :=
      fun hij ↦ hno_opp i hi j hj i₀ hi₀ j₀ hj₀ hij h2
    exact ⟨(adj_or_adj_of_ne_blockSet hD₁ hD₂ hne hi hj).resolve_left hnot, hnot⟩

/-- A topological ordering `D : Fin t ≃ ↥(blockSet B X)` of the blocks on `X` such that every vertex
of an earlier block has a `closureDigraph B X` edge to every vertex of a later block. -/
@[expose] def IsBlockOrdering {m t : ℕ} (B : Choice (Fin m)) (X : Finset (Fin m))
    (D : Fin t ≃ ↥(blockSet B X)) : Prop :=
  ∀ ⦃γ₁ γ₂ : Fin t⦄, γ₁ < γ₂ →
    ∀ ⦃i : ↥X⦄, i ∈ (D γ₁).1 → ∀ ⦃j : ↥X⦄, j ∈ (D γ₂).1 → (closureDigraph B X).Adj i j

theorem isBlockOrdering_def {m t : ℕ} (B : Choice (Fin m)) (X : Finset (Fin m))
    (D : Fin t ≃ ↥(blockSet B X)) :
    IsBlockOrdering B X D =
      (∀ ⦃γ₁ γ₂ : Fin t⦄, γ₁ < γ₂ →
        ∀ ⦃i : ↥X⦄, i ∈ (D γ₁).1 → ∀ ⦃j : ↥X⦄, j ∈ (D γ₂).1 →
          (closureDigraph B X).Adj i j) := rfl

/-- Existence of a topological block ordering `D : Fin t ≃ ↥(blockSet B X)`. -/
theorem exists_block_ordering {m : ℕ} (B : Choice (Fin m)) (X : Finset (Fin m)) :
    ∃ (t : ℕ) (D : Fin t ≃ ↥(blockSet B X)), IsBlockOrdering B X D := by
  classical
  let W := ↥(blockSet B X)
  let BD : Digraph W := ⟨fun A₁ A₂ ↦ A₁ ≠ A₂ ∧
    ∀ i ∈ A₁.1, ∀ j ∈ A₂.1, (closureDigraph B X).Adj i j⟩
  have hBD_total : ∀ A₁ A₂ : W, A₁ ≠ A₂ → BD.Adj A₁ A₂ ∨ BD.Adj A₂ A₁ := by
    intro A₁ A₂ hne
    have hne_val : A₁.1 ≠ A₂.1 := Subtype.coe_ne_coe.2 hne
    by_cases hcard : 2 ≤ A₁.1.card ∨ 2 ≤ A₂.1.card
    · rcases blocks_same_direction A₁.2 A₂.2 hne_val hcard with h1 | h2
      · exact Or.inl ⟨hne, fun i hi j hj ↦ (h1 i hi j hj).1⟩
      · exact Or.inr ⟨hne.symm, fun j hj i hi ↦ (h2 i hi j hj).1⟩
    · push Not at hcard
      have hc1 : A₁.1.card = 1 := by
        have := Finset.card_pos.2 (nonempty_of_mem_blockSet A₁.2); omega
      have hc2 : A₂.1.card = 1 := by
        have := Finset.card_pos.2 (nonempty_of_mem_blockSet A₂.2); omega
      obtain ⟨i₀, hi₀⟩ := Finset.card_eq_one.1 hc1
      obtain ⟨j₀, hj₀⟩ := Finset.card_eq_one.1 hc2
      rcases adj_or_adj_of_ne_blockSet A₁.2 A₂.2 hne_val
        (hi₀ ▸ Finset.mem_singleton_self i₀) (hj₀ ▸ Finset.mem_singleton_self j₀) with h1 | h2
      · left; refine ⟨hne, fun i hi j hj ↦ ?_⟩
        rw [hi₀, Finset.mem_singleton] at hi; rw [hj₀, Finset.mem_singleton] at hj
        exact hi ▸ hj ▸ h1
      · right; refine ⟨hne.symm, fun j hj i hi ↦ ?_⟩
        rw [hi₀, Finset.mem_singleton] at hi; rw [hj₀, Finset.mem_singleton] at hj
        exact hi ▸ hj ▸ h2
  have hBD_trans : ∀ {A₁ A₂ A₃ : W}, A₁ ≠ A₃ → BD.Adj A₁ A₂ → BD.Adj A₂ A₃ → BD.Adj A₁ A₃ := by
    intro A₁ A₂ A₃ hne h12 h23
    refine ⟨hne, fun i hi k hk ↦ ?_⟩
    obtain ⟨j, hj⟩ := nonempty_of_mem_blockSet A₂.2
    have hik : i ≠ k := fun h ↦ hne (Subtype.ext
      ((eq_blockOf_of_mem_blockSet A₁.2 hi).trans
        (eq_blockOf_of_mem_blockSet A₃.2 (h ▸ hk)).symm))
    exact closureDigraph_adj_trans_of_ne hik (h12.2 i hi j hj) (h23.2 j hj k hk)
  let rk : W ≃ Fin (Fintype.card W) := Fintype.equivFin W
  let T : Digraph W := ⟨fun u v ↦
    (BD.Adj u v ∧ ¬ BD.Adj v u) ∨ (BD.Adj u v ∧ BD.Adj v u ∧ rk u < rk v)⟩
  have hT_le : T ≤ BD := fun _ _ h ↦ h.elim And.left And.left
  have hT_tourn : T.IsTournament := by
    rw [Digraph.isTournament_iff_isLoopless_and_forall_ne]
    refine ⟨fun u hu ↦ ?_, fun u v hne ↦ ?_⟩
    · rcases hu with ⟨h, _⟩ | ⟨h, _⟩ <;> exact h.1 rfl
    · constructor
      · rintro (⟨_, hn⟩ | ⟨_, _, hlt⟩) (⟨hvu, _⟩ | ⟨_, _, hgt⟩)
        · exact hn hvu
        · exact hn ‹_›
        · exact ‹¬ BD.Adj u v› ‹_›
        · exact lt_asymm hlt hgt
      · intro hn
        rcases hBD_total u v hne with huv | hvu
        · by_cases hvu' : BD.Adj v u
          · rcases lt_or_gt_of_ne (rk.injective.ne hne) with hlt | hgt
            · exact Or.inr ⟨huv, hvu', hlt⟩
            · exact (hn (Or.inr ⟨hvu', huv, hgt⟩)).elim
          · exact Or.inl ⟨huv, hvu'⟩
        · by_cases huv' : BD.Adj u v
          · rcases lt_or_gt_of_ne (rk.injective.ne hne) with hlt | hgt
            · exact Or.inr ⟨huv', hvu, hlt⟩
            · exact (hn (Or.inr ⟨hvu, huv', hgt⟩)).elim
          · exact (hn (Or.inl ⟨hvu, huv'⟩)).elim
  have hT_trans : IsTrans W T.Adj := ⟨fun u v w huv hvw ↦ by
    have huw_ne : u ≠ w := fun heq ↦
      (hT_tourn.adj_iff_not_adj (hT_tourn.isLoopless.ne_of_adj huv)).1 huv (heq ▸ hvw)
    have hBD_uw : BD.Adj u w := hBD_trans huw_ne (hT_le huv) (hT_le hvw)
    by_contra hnot_uw
    have hwu : T.Adj w u := (hT_tourn.adj_iff_not_adj huw_ne.symm).2 hnot_uw
    have hBD_wu : BD.Adj w u := hT_le hwu
    have hBD_vu : BD.Adj v u := hBD_trans (hT_tourn.isLoopless.ne_of_adj huv).symm
      (hT_le hvw) hBD_wu
    have hBD_wv : BD.Adj w v := hBD_trans (hT_tourn.isLoopless.ne_of_adj hvw).symm
      hBD_wu (hT_le huv)
    have h1 : rk u < rk v := huv.elim (fun h ↦ (h.2 hBD_vu).elim) (fun h ↦ h.2.2)
    have h2 : rk v < rk w := hvw.elim (fun h ↦ (h.2 hBD_wv).elim) (fun h ↦ h.2.2)
    have h3 : rk w < rk u := hwu.elim (fun h ↦ (h.2 hBD_uw).elim) (fun h ↦ h.2.2)
    exact lt_irrefl (rk u) ((h1.trans h2).trans h3)⟩
  have hT_acyc : T.IsAcyclic := by
    rw [Digraph.isAcyclic_iff]
    exact (hT_tourn.isTrans_iff_irrefl_transGen).1 hT_trans
  obtain ⟨σ, hσ⟩ := (Digraph.isAcyclic_iff_exists_equiv_fin).1 hT_acyc
  refine ⟨Fintype.card W, σ.symm, fun γ₁ γ₂ hlt i hi j hj ↦ ?_⟩
  have hne : σ.symm γ₁ ≠ σ.symm γ₂ := σ.symm.injective.ne hlt.ne
  rcases hT_tourn.adj_or_adj hne with hadj | hadj
  · exact (hT_le hadj).2 i hi j hj
  · exact absurd (by simpa using hσ hadj : γ₂ < γ₁) (not_lt_of_gt hlt)

theorem sum_card_of_equiv_blockSet {m t : ℕ} {B : Choice (Fin m)} {X : Finset (Fin m)}
    (D : Fin t ≃ ↥(blockSet B X)) :
    ∑ γ : Fin t, (D γ).1.card = X.card := by
  have hsum : ∑ A ∈ blockSet B X, A.card = X.card := by
    have h := Finset.card_biUnion (pairwiseDisjoint_blockSet B X)
    rw [biUnion_blockSet, Finset.card_univ, Fintype.card_coe] at h
    exact h.symm
  rw [← hsum]
  refine Finset.sum_bij (fun (γ : Fin t) _ ↦ (D γ).1)
    (fun γ _ ↦ (D γ).2)
    (fun _ _ _ _ h ↦ D.injective (Subtype.ext h))
    (fun A hA ↦ ⟨D.symm ⟨A, hA⟩, Finset.mem_univ _, by simp⟩)
    (fun _ _ ↦ rfl)

/-- The unique block index `γ : Fin t` containing `x : ↥X` under `D : Fin t ≃ ↥(blockSet B X)`. -/
@[expose] noncomputable def blockIdx {m t : ℕ} {B : Choice (Fin m)} {X : Finset (Fin m)}
    (D : Fin t ≃ ↥(blockSet B X)) (x : ↥X) : Fin t :=
  D.symm ⟨blockOf B X x, blockOf_mem_blockSet B X x⟩

@[simp]
theorem mem_block_iff_blockIdx_eq {m t : ℕ} {B : Choice (Fin m)} {X : Finset (Fin m)}
    (D : Fin t ≃ ↥(blockSet B X)) (x : ↥X) (γ : Fin t) :
    x ∈ (D γ).1 ↔ blockIdx D x = γ := by
  constructor
  · intro hx
    have heq : (D γ).1 = blockOf B X x := eq_blockOf_of_mem_blockSet (D γ).2 hx
    exact D.injective (by simp [blockIdx, Subtype.ext_iff, heq])
  · rintro rfl
    simp only [blockIdx, Equiv.apply_symm_apply, mem_blockOf_iff]
    exact indepRel_refl B X x

/-- If `i ≠ j` lie in block `D γ` and `k` lies in an earlier block `D β` (`β < γ`), then
`B_{k,i,j} ≠ I^c`. -/
theorem block_not_matIc_before {m t : ℕ} {B : Choice (Fin m)} {X : Finset (Fin m)}
    {D : Fin t ≃ ↥(blockSet B X)} (hD : IsBlockOrdering B X D)
    {β γ : Fin t} (hβγ : β < γ) {k i j : ↥X} (hk : k ∈ (D β).1)
    (hi : i ∈ (D γ).1) (hj : j ∈ (D γ).1) (hij : i ≠ j)
    (hki : k ≠ i) (hkj : k ≠ j) :
    (B.restrict X).matrixOfTriple k i j hki hkj hij ≠ matIc :=
  fun hIc ↦ (indepRel_of_mem_blockSet (D γ).2 hi hj).2
    (ClosureDigraphAdj.matIc hki hkj hij hIc (hD hβγ hk hi))

/-- If `i ≠ j` lie in block `D γ` and `k` lies in a later block `D β` (`γ < β`), then
`B_{i,j,k} ≠ I`. -/
theorem block_not_matI_after {m t : ℕ} {B : Choice (Fin m)} {X : Finset (Fin m)}
    {D : Fin t ≃ ↥(blockSet B X)} (hD : IsBlockOrdering B X D)
    {γ β : Fin t} (hγβ : γ < β) {i j k : ↥X} (hi : i ∈ (D γ).1) (hj : j ∈ (D γ).1)
    (hk : k ∈ (D β).1) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    (B.restrict X).matrixOfTriple i j k hij hik hjk ≠ matI := by
  intro hI
  have hI' := (matrixOfTriple_eq_matI_of_set_eq (B.restrict X) hij hik hjk
    hik hij hjk.symm (triple_swap23 i j k)).1 hI
  exact (indepRel_of_mem_blockSet (D γ).2 hi hj).1
    (ClosureDigraphAdj.matI hik hij hjk.symm hI' (hD hγβ hi hk))

end ClosureAndBlocks

section PreliminaryBlockBound

private lemma card_triple' {V : Type*} [DecidableEq V] {i j k : V}
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) : ({i, j, k} : Finset V).card = 3 :=
  Finset.card_eq_three.mpr ⟨i, j, k, hij, hik, hjk, rfl⟩

/-- The subset `C(B, X, γ)` of valid `(0,1)`-columns on `X` whose first `0` occurs in block
`D γ`. -/
@[expose] noncomputable def firstZeroSet {m t : ℕ} (B : Choice (Fin m)) (X : Finset (Fin m))
    (D : Fin t ≃ ↥(blockSet B X)) (γ : Fin t) : Finset (↥X → Fin 2) :=
  (valid01Set B X).filter fun c ↦
    (∀ β : Fin t, β < γ → ∀ x ∈ (D β).1, c x = 1) ∧ (∃ x ∈ (D γ).1, c x = 0)

@[simp]
theorem mem_firstZeroSet_iff {m t : ℕ} {B : Choice (Fin m)} {X : Finset (Fin m)}
    {D : Fin t ≃ ↥(blockSet B X)} {γ : Fin t} {c : ↥X → Fin 2} :
    c ∈ firstZeroSet B X D γ ↔
      c ∈ valid01Set B X ∧ (∀ β : Fin t, β < γ → ∀ x ∈ (D β).1, c x = 1) ∧
        (∃ x ∈ (D γ).1, c x = 0) :=
  Finset.mem_filter

theorem firstZeroSet_zero_after {m t : ℕ} {B : Choice (Fin m)} {X : Finset (Fin m)}
    {D : Fin t ≃ ↥(blockSet B X)} (hD : IsBlockOrdering B X D)
    {γ β : Fin t} (hγβ : γ < β) {c : ↥X → Fin 2} (hc : c ∈ firstZeroSet B X D γ)
    {y : ↥X} (hy : y ∈ (D β).1) : c y = 0 := by
  obtain ⟨hc_val, _, ⟨x, hx, hcx⟩⟩ := mem_firstZeroSet_iff.1 hc
  exact (closureDigraph_adj_imp_hasZeroImplication B X (hD hγβ hx hy)).2 c hc_val hcx

/-- Block `D γ` has at least three vertices and admits a column in `firstZeroSet B X D γ` with at
least two `0`s and at least two `1`s on `D γ`. -/
@[expose] def IsCase1Block {m t : ℕ} (B : Choice (Fin m)) (X : Finset (Fin m))
    (D : Fin t ≃ ↥(blockSet B X)) (γ : Fin t) : Prop :=
  3 ≤ (D γ).1.card ∧ ∃ c ∈ firstZeroSet B X D γ,
    2 ≤ ((D γ).1.filter fun x ↦ c x = 0).card ∧ 2 ≤ ((D γ).1.filter fun x ↦ c x = 1).card

theorem isCase1Block_def {m t : ℕ} (B : Choice (Fin m)) (X : Finset (Fin m))
    (D : Fin t ≃ ↥(blockSet B X)) (γ : Fin t) :
    IsCase1Block B X D γ =
      (3 ≤ (D γ).1.card ∧ ∃ c ∈ firstZeroSet B X D γ,
        2 ≤ ((D γ).1.filter fun x ↦ c x = 0).card ∧
        2 ≤ ((D γ).1.filter fun x ↦ c x = 1).card) := rfl

/-- Threshold column `1` on blocks `< γ` and `0` on blocks `≥ γ`. -/
@[expose] noncomputable def threshCol {m t : ℕ} {B : Choice (Fin m)} {X : Finset (Fin m)}
    (D : Fin t ≃ ↥(blockSet B X)) (γ : Fin t) : ↥X → Fin 2 :=
  fun x ↦ if blockIdx D x < γ then 1 else 0

theorem threshCol_apply {m t : ℕ} {B : Choice (Fin m)} {X : Finset (Fin m)}
    (D : Fin t ≃ ↥(blockSet B X)) (γ : Fin t) (x : ↥X) :
    threshCol D γ x = if blockIdx D x < γ then 1 else 0 := rfl

/-- Column that is `1` on blocks `< γ`, `0` at `u` and `1` on `(D γ).1 \ {u}`, and `0` on blocks
`> γ`. -/
@[expose] noncomputable def colSingleZero {m t : ℕ} {B : Choice (Fin m)} {X : Finset (Fin m)}
    (D : Fin t ≃ ↥(blockSet B X)) (γ : Fin t) (u : ↥X) : ↥X → Fin 2 :=
  fun x ↦ if blockIdx D x < γ then 1 else if blockIdx D x = γ ∧ x ≠ u then 1 else 0

theorem colSingleZero_apply {m t : ℕ} {B : Choice (Fin m)} {X : Finset (Fin m)}
    (D : Fin t ≃ ↥(blockSet B X)) (γ : Fin t) (u x : ↥X) :
    colSingleZero D γ u x =
      if blockIdx D x < γ then 1 else if blockIdx D x = γ ∧ x ≠ u then 1 else 0 := rfl

/-- Column that is `1` on blocks `< γ`, `1` at `u` and `0` on `(D γ).1 \ {u}`, and `0` on blocks
`> γ`. -/
@[expose] noncomputable def colSingleOne {m t : ℕ} {B : Choice (Fin m)} {X : Finset (Fin m)}
    (D : Fin t ≃ ↥(blockSet B X)) (γ : Fin t) (u : ↥X) : ↥X → Fin 2 :=
  fun x ↦ if blockIdx D x < γ then 1 else if blockIdx D x = γ ∧ x = u then 1 else 0

theorem colSingleOne_apply {m t : ℕ} {B : Choice (Fin m)} {X : Finset (Fin m)}
    (D : Fin t ≃ ↥(blockSet B X)) (γ : Fin t) (u x : ↥X) :
    colSingleOne D γ u x =
      if blockIdx D x < γ then 1 else if blockIdx D x = γ ∧ x = u then 1 else 0 := rfl

/-- The explicit upper-bound superset of `firstZeroSet B X D γ` for block `D γ`. -/
@[expose] noncomputable def blockUpperSet {m t : ℕ} (B : Choice (Fin m)) (X : Finset (Fin m))
    (D : Fin t ≃ ↥(blockSet B X)) (γ : Fin t) : Finset (↥X → Fin 2) := by
  classical
  exact if h1 : (D γ).1.card < 2 then
    {threshCol D γ}
  else if h2 : (D γ).1.card = 2 then
    insert (threshCol D γ) ((D γ).1.image (colSingleZero D γ))
  else if hc1 : IsCase1Block B X D γ then
    let c₀ := hc1.2.choose
    {threshCol D γ,
     fun x ↦ if blockIdx D x < γ then 1 else if blockIdx D x = γ then c₀ x else 0,
     fun x ↦ if blockIdx D x < γ then 1 else if blockIdx D x = γ then 1 - c₀ x else 0}
  else if ∃ c ∈ firstZeroSet B X D γ, ((D γ).1.filter fun x ↦ c x = 0).card = 1 then
    insert (threshCol D γ) ((D γ).1.image (colSingleZero D γ))
  else
    insert (threshCol D γ) ((D γ).1.image (colSingleOne D γ))

theorem blockUpperSet_const_one_before {m t : ℕ} {B : Choice (Fin m)} {X : Finset (Fin m)}
    (D : Fin t ≃ ↥(blockSet B X)) {γ β : Fin t} (hβγ : β < γ)
    {c : ↥X → Fin 2} (hc : c ∈ blockUpperSet B X D γ) {x : ↥X} (hx : x ∈ (D β).1) :
    c x = 1 := by
  classical
  have hidx : blockIdx D x = β := (mem_block_iff_blockIdx_eq D x β).1 hx
  have hlt : blockIdx D x < γ := hidx ▸ hβγ
  dsimp [blockUpperSet] at hc
  split_ifs at hc with h1 h2 hc1 hsingle
  · rw [Finset.mem_singleton.1 hc]; simp [threshCol, hlt]
  · rcases Finset.mem_insert.1 hc with rfl | himg
    · simp [threshCol, hlt]
    · obtain ⟨u, _, rfl⟩ := Finset.mem_image.1 himg; simp [colSingleZero, hlt]
  · simp only [Finset.mem_insert, Finset.mem_singleton] at hc
    rcases hc with rfl | rfl | rfl <;> simp [threshCol, hlt]
  · rcases Finset.mem_insert.1 hc with rfl | himg
    · simp [threshCol, hlt]
    · obtain ⟨u, _, rfl⟩ := Finset.mem_image.1 himg; simp [colSingleZero, hlt]
  · rcases Finset.mem_insert.1 hc with rfl | himg
    · simp [threshCol, hlt]
    · obtain ⟨u, _, rfl⟩ := Finset.mem_image.1 himg; simp [colSingleOne, hlt]

theorem blockUpperSet_exists_zero_on {m t : ℕ} {B : Choice (Fin m)} {X : Finset (Fin m)}
    (D : Fin t ≃ ↥(blockSet B X)) {γ : Fin t}
    {c : ↥X → Fin 2} (hc : c ∈ blockUpperSet B X D γ) :
    ∃ x ∈ (D γ).1, c x = 0 := by
  classical
  obtain ⟨x₀, hx₀⟩ := nonempty_of_mem_blockSet (D γ).2
  have hidx₀ : blockIdx D x₀ = γ := (mem_block_iff_blockIdx_eq D x₀ γ).1 hx₀
  dsimp [blockUpperSet] at hc
  split_ifs at hc with h1 h2 hc1 hsingle
  · rw [Finset.mem_singleton.1 hc]; exact ⟨x₀, hx₀, by simp [threshCol, hidx₀]⟩
  · rcases Finset.mem_insert.1 hc with rfl | himg
    · exact ⟨x₀, hx₀, by simp [threshCol, hidx₀]⟩
    · obtain ⟨u, hu, rfl⟩ := Finset.mem_image.1 himg
      have hu_idx : blockIdx D u = γ := (mem_block_iff_blockIdx_eq D u γ).1 hu
      exact ⟨u, hu, by simp [colSingleZero, hu_idx]⟩
  · simp only [Finset.mem_insert, Finset.mem_singleton] at hc
    rcases hc with rfl | rfl | rfl
    · exact ⟨x₀, hx₀, by simp [threshCol, hidx₀]⟩
    · obtain ⟨_, ⟨z, hz, hcz⟩⟩ := (mem_firstZeroSet_iff.1 hc1.2.choose_spec.1).2
      have hz_idx : blockIdx D z = γ := (mem_block_iff_blockIdx_eq D z γ).1 hz
      exact ⟨z, hz, by simp [hz_idx, hcz]⟩
    · have h1_pos : 0 < ((D γ).1.filter fun x ↦ hc1.2.choose x = 1).card := by
        have := hc1.2.choose_spec.2.2; omega
      obtain ⟨z, hz⟩ := Finset.card_pos.1 h1_pos
      obtain ⟨hzD, hcz⟩ := Finset.mem_filter.1 hz
      have hz_idx : blockIdx D z = γ := (mem_block_iff_blockIdx_eq D z γ).1 hzD
      exact ⟨z, hzD, by simp [hz_idx, hcz]⟩
  · rcases Finset.mem_insert.1 hc with rfl | himg
    · exact ⟨x₀, hx₀, by simp [threshCol, hidx₀]⟩
    · obtain ⟨u, hu, rfl⟩ := Finset.mem_image.1 himg
      have hu_idx : blockIdx D u = γ := (mem_block_iff_blockIdx_eq D u γ).1 hu
      exact ⟨u, hu, by simp [colSingleZero, hu_idx]⟩
  · rcases Finset.mem_insert.1 hc with rfl | himg
    · exact ⟨x₀, hx₀, by simp [threshCol, hidx₀]⟩
    · obtain ⟨u, hu, rfl⟩ := Finset.mem_image.1 himg
      obtain ⟨v, hvD, hvu⟩ := exists_mem_ne_of_one_lt_card (by omega : 1 < (D γ).1.card) u
      have hv_idx : blockIdx D v = γ := (mem_block_iff_blockIdx_eq D v γ).1 hvD
      exact ⟨v, hvD, by simp [colSingleOne, hv_idx, hvu]⟩

theorem blockUpperSet_const_zero_after {m t : ℕ} {B : Choice (Fin m)} {X : Finset (Fin m)}
    (D : Fin t ≃ ↥(blockSet B X)) {γ β : Fin t} (hγβ : γ < β)
    {c : ↥X → Fin 2} (hc : c ∈ blockUpperSet B X D γ) {x : ↥X} (hx : x ∈ (D β).1) :
    c x = 0 := by
  classical
  have hidx : blockIdx D x = β := (mem_block_iff_blockIdx_eq D x β).1 hx
  have hnlt : ¬ blockIdx D x < γ := hidx ▸ not_lt_of_gt hγβ
  have hne : blockIdx D x ≠ γ := hidx ▸ hγβ.ne'
  dsimp [blockUpperSet] at hc
  split_ifs at hc with h1 h2 hc1 hsingle
  · rw [Finset.mem_singleton.1 hc]; simp [threshCol, hnlt]
  · rcases Finset.mem_insert.1 hc with rfl | himg
    · simp [threshCol, hnlt]
    · obtain ⟨u, _, rfl⟩ := Finset.mem_image.1 himg; simp [colSingleZero, hnlt, hne]
  · simp only [Finset.mem_insert, Finset.mem_singleton] at hc
    rcases hc with rfl | rfl | rfl <;> simp [threshCol, hnlt, hne]
  · rcases Finset.mem_insert.1 hc with rfl | himg
    · simp [threshCol, hnlt]
    · obtain ⟨u, _, rfl⟩ := Finset.mem_image.1 himg; simp [colSingleZero, hnlt, hne]
  · rcases Finset.mem_insert.1 hc with rfl | himg
    · simp [threshCol, hnlt]
    · obtain ⟨u, _, rfl⟩ := Finset.mem_image.1 himg; simp [colSingleOne, hnlt, hne]

theorem threshCol_mem_blockUpperSet {m t : ℕ} (B : Choice (Fin m)) (X : Finset (Fin m))
    (D : Fin t ≃ ↥(blockSet B X)) (γ : Fin t) :
    threshCol D γ ∈ blockUpperSet B X D γ := by
  classical
  rw [blockUpperSet]; split_ifs <;> simp

theorem colSingleZero_mem_blockUpperSet_of_card_eq_two {m t : ℕ} {B : Choice (Fin m)}
    {X : Finset (Fin m)} (D : Fin t ≃ ↥(blockSet B X)) {γ : Fin t}
    (hcard : (D γ).1.card = 2) {u : ↥X} (hu : u ∈ (D γ).1) :
    colSingleZero D γ u ∈ blockUpperSet B X D γ := by
  classical
  rw [blockUpperSet]
  split_ifs with h1
  · omega
  · exact Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hu)

theorem singleZero_or_singleOne_mem_blockUpperSet {m t : ℕ} {B : Choice (Fin m)}
    {X : Finset (Fin m)} (D : Fin t ≃ ↥(blockSet B X)) {γ : Fin t}
    (hcard : 2 ≤ (D γ).1.card) (hnot_c1 : ¬ IsCase1Block B X D γ) :
    (∀ u ∈ (D γ).1, colSingleZero D γ u ∈ blockUpperSet B X D γ) ∨
    (∀ u ∈ (D γ).1, colSingleOne D γ u ∈ blockUpperSet B X D γ) := by
  classical
  by_cases h2 : (D γ).1.card = 2
  · left; exact fun u hu ↦ colSingleZero_mem_blockUpperSet_of_card_eq_two D h2 hu
  · rw [blockUpperSet]
    split_ifs with h1
    · omega
    · left; exact fun u hu ↦ Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hu)
    · right; exact fun u hu ↦ Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hu)

theorem card_blockUpperSet_le_of_lt_two {m t : ℕ} {B : Choice (Fin m)} {X : Finset (Fin m)}
    (D : Fin t ≃ ↥(blockSet B X)) {γ : Fin t} (hlt : (D γ).1.card < 2) :
    (blockUpperSet B X D γ).card ≤ (D γ).1.card := by
  classical
  have hpos : 1 ≤ (D γ).1.card := Finset.card_pos.2 (nonempty_of_mem_blockSet (D γ).2)
  rw [blockUpperSet]
  split_ifs
  rw [Finset.card_singleton]; omega

theorem card_blockUpperSet_le_of_isCase1Block {m t : ℕ} {B : Choice (Fin m)}
    {X : Finset (Fin m)} (D : Fin t ≃ ↥(blockSet B X)) {γ : Fin t}
    (hc1 : IsCase1Block B X D γ) :
    (blockUpperSet B X D γ).card ≤ (D γ).1.card := by
  classical
  have h3 : 3 ≤ (D γ).1.card := hc1.1
  rw [blockUpperSet]
  split_ifs with h1 h2
  · omega
  · omega
  · exact (Finset.card_insert_le _ _).trans
      ((Nat.add_le_add_right (Finset.card_insert_le _ _) 1).trans
        (by rw [Finset.card_singleton]; omega))

theorem card_blockUpperSet_le_succ {m t : ℕ} {B : Choice (Fin m)} {X : Finset (Fin m)}
    (D : Fin t ≃ ↥(blockSet B X)) (γ : Fin t) :
    (blockUpperSet B X D γ).card ≤ (D γ).1.card + 1 := by
  classical
  by_cases h1 : (D γ).1.card < 2
  · exact (card_blockUpperSet_le_of_lt_two D h1).trans (by omega)
  by_cases hc1 : IsCase1Block B X D γ
  · exact (card_blockUpperSet_le_of_isCase1Block D hc1).trans (by omega)
  · rw [blockUpperSet]
    split_ifs
    · exact (Finset.card_insert_le _ _).trans
        (Nat.add_le_add_right (Finset.card_image_le (f := colSingleZero D γ) (s := (D γ).1)) 1)
    · exact (Finset.card_insert_le _ _).trans
        (Nat.add_le_add_right (Finset.card_image_le (f := colSingleZero D γ) (s := (D γ).1)) 1)
    · exact (Finset.card_insert_le _ _).trans
        (Nat.add_le_add_right (Finset.card_image_le (f := colSingleOne D γ) (s := (D γ).1)) 1)

private lemma block_triple_matI_or_matIc {m : ℕ} {B : Choice (Fin m)} {X : Finset (Fin m)}
    {A : Finset ↥X} (hA : A ∈ blockSet B X) {i j k : ↥X}
    (hi : i ∈ A) (hj : j ∈ A) (hk : k ∈ A)
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    (B.restrict X).matrixOfTriple i j k hij hik hjk = matI ∨
      (B.restrict X).matrixOfTriple i j k hij hik hjk = matIc :=
  matI_or_matIc_of_two_indep hij hik hjk
    (indepRel_of_mem_blockSet hA hi hj) (indepRel_of_mem_blockSet hA hj hk)

private lemma firstZero_case1_mem {m t : ℕ} {B : Choice (Fin m)} {X : Finset (Fin m)}
    {D : Fin t ≃ ↥(blockSet B X)} {γ : Fin t} (hc1 : IsCase1Block B X D γ)
    {c : ↥X → Fin 2} (hc_val : c ∈ valid01Set B X)
    (hc_outside : ∀ x : ↥X, blockIdx D x ≠ γ → c x = if blockIdx D x < γ then 1 else 0)
    {z₀ : ↥X} (hz₀D : z₀ ∈ (D γ).1) (hcz₀ : c z₀ = 0) :
    let c₀ := hc1.2.choose
    c ∈ ({threshCol D γ,
      fun x ↦ if blockIdx D x < γ then 1 else if blockIdx D x = γ then c₀ x else 0,
      fun x ↦ if blockIdx D x < γ then 1 else if blockIdx D x = γ then 1 - c₀ x else 0} :
        Finset (↥X → Fin 2)) := by
  classical
  intro c₀
  obtain ⟨hc₀_mem, hL2, hR2⟩ := hc1.2.choose_spec
  have hc₀_val : c₀ ∈ valid01Set B X := (mem_firstZeroSet_iff.1 hc₀_mem).1
  let L := (D γ).1.filter fun x ↦ c₀ x = 0
  let R := (D γ).1.filter fun x ↦ c₀ x = 1
  change 2 ≤ L.card at hL2
  change 2 ≤ R.card at hR2
  have hIc_of_two_L : ∀ {i j k : ↥X} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k),
      i ∈ L → j ∈ L → k ∈ R →
      (B.restrict X).matrixOfTriple i j k hij hik hjk = matIc := by
    intro i j k hij hik hjk hiL hjL hkR
    rcases block_triple_matI_or_matIc (D γ).2 (Finset.mem_filter.1 hiL).1
      (Finset.mem_filter.1 hjL).1 (Finset.mem_filter.1 hkR).1 hij hik hjk with hI | hIc
    · exact (not_mem_valid01Set_of_matI hij hik hjk hI
        (Finset.mem_filter.1 hiL).2 (Finset.mem_filter.1 hjL).2
        (Finset.mem_filter.1 hkR).2 hc₀_val).elim
    · exact hIc
  have hI_of_two_R : ∀ {i j k : ↥X} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k),
      i ∈ R → j ∈ R → k ∈ L →
      (B.restrict X).matrixOfTriple i j k hij hik hjk = matI := by
    intro i j k hij hik hjk hiR hjR hkL
    rcases block_triple_matI_or_matIc (D γ).2 (Finset.mem_filter.1 hiR).1
      (Finset.mem_filter.1 hjR).1 (Finset.mem_filter.1 hkL).1 hij hik hjk with hI | hIc
    · exact hI
    · exact (not_mem_valid01Set_of_matIc hij hik hjk hIc
        (Finset.mem_filter.1 hiR).2 (Finset.mem_filter.1 hjR).2
        (Finset.mem_filter.1 hkL).2 hc₀_val).elim
  have hconst_L : ∀ i ∈ L, ∀ j ∈ L, c i = c j := by
    intro i hiL j hjL
    by_contra hne_val
    have hex : (c i = 0 ∧ c j = 1) ∨ (c j = 0 ∧ c i = 1) := by omega
    have hbad : ∀ a ∈ L, ∀ b ∈ L, c a = 0 → c b = 1 → False := by
      intro a haL b hbL hca hcb
      have hab : a ≠ b := fun h ↦ by rw [h, hcb] at hca; exact absurd hca (by decide)
      obtain ⟨r₁, hr₁R⟩ := Finset.card_pos.1 (by omega : 0 < R.card)
      obtain ⟨r₂, hr₂R, hr_ne⟩ := exists_mem_ne_of_one_lt_card (by omega : 1 < R.card) r₁
      have hR_zero : ∀ r ∈ R, c r = 0 := fun r hrR ↦ by
        have har : a ≠ r := fun h ↦ by
          have h0 := (Finset.mem_filter.1 haL).2; have h1 := (Finset.mem_filter.1 hrR).2
          rw [h, h1] at h0; exact absurd h0 (by decide)
        have hbr : b ≠ r := fun h ↦ by
          have h0 := (Finset.mem_filter.1 hbL).2; have h1 := (Finset.mem_filter.1 hrR).2
          rw [h, h1] at h0; exact absurd h0 (by decide)
        have hIc := hIc_of_two_L hab har hbr haL hbL hrR
        have hIc' := (matrixOfTriple_eq_matIc_of_set_eq (B.restrict X) hab har hbr
          hbr hab.symm har.symm (triple_rot a b r)).1 hIc
        rcases fin2_eq_zero_or_one (c r) with h0 | h1
        · exact h0
        · exact (not_mem_valid01Set_of_matIc hbr hab.symm har.symm hIc' hcb h1 hca hc_val).elim
      have hr₁b : r₁ ≠ b := fun h ↦ by
        have h1 := (Finset.mem_filter.1 hr₁R).2; have h0 := (Finset.mem_filter.1 hbL).2
        rw [h, h0] at h1; exact absurd h1 (by decide)
      have hr₂b : r₂ ≠ b := fun h ↦ by
        have h1 := (Finset.mem_filter.1 hr₂R).2; have h0 := (Finset.mem_filter.1 hbL).2
        rw [h, h0] at h1; exact absurd h1 (by decide)
      exact not_mem_valid01Set_of_matI hr_ne.symm hr₁b hr₂b
        (hI_of_two_R hr_ne.symm hr₁b hr₂b hr₁R hr₂R hbL)
        (hR_zero r₁ hr₁R) (hR_zero r₂ hr₂R) hcb hc_val
    rcases hex with ⟨h0, h1⟩ | ⟨h0, h1⟩
    · exact hbad i hiL j hjL h0 h1
    · exact hbad j hjL i hiL h0 h1
  have hconst_R : ∀ i ∈ R, ∀ j ∈ R, c i = c j := by
    intro i hiR j hjR
    by_contra hne_val
    have hex : (c i = 0 ∧ c j = 1) ∨ (c j = 0 ∧ c i = 1) := by omega
    have hbad : ∀ a ∈ R, ∀ b ∈ R, c a = 0 → c b = 1 → False := by
      intro a haR b hbR hca hcb
      have hab : a ≠ b := fun h ↦ by rw [h, hcb] at hca; exact absurd hca (by decide)
      obtain ⟨l₁, hl₁L⟩ := Finset.card_pos.1 (by omega : 0 < L.card)
      obtain ⟨l₂, hl₂L, hl_ne⟩ := exists_mem_ne_of_one_lt_card (by omega : 1 < L.card) l₁
      have hL_one : ∀ l ∈ L, c l = 1 := fun l hlL ↦ by
        have hal : a ≠ l := fun h ↦ by
          have h1 := (Finset.mem_filter.1 haR).2; have h0 := (Finset.mem_filter.1 hlL).2
          rw [h, h0] at h1; exact absurd h1 (by decide)
        have hbl : b ≠ l := fun h ↦ by
          have h1 := (Finset.mem_filter.1 hbR).2; have h0 := (Finset.mem_filter.1 hlL).2
          rw [h, h0] at h1; exact absurd h1 (by decide)
        have hI := hI_of_two_R hab hal hbl haR hbR hlL
        have hI' := (matrixOfTriple_eq_matI_of_set_eq (B.restrict X) hab hal hbl
          hal.symm hbl.symm hab (triple_rot' a b l)).1 hI
        rcases fin2_eq_zero_or_one (c l) with h0 | h1
        · exact (not_mem_valid01Set_of_matI hal.symm hbl.symm hab hI' h0 hca hcb hc_val).elim
        · exact h1
      have hl₁a : l₁ ≠ a := fun h ↦ by
        have h0 := (Finset.mem_filter.1 hl₁L).2; have h1 := (Finset.mem_filter.1 haR).2
        rw [h, h1] at h0; exact absurd h0 (by decide)
      have hl₂a : l₂ ≠ a := fun h ↦ by
        have h0 := (Finset.mem_filter.1 hl₂L).2; have h1 := (Finset.mem_filter.1 haR).2
        rw [h, h1] at h0; exact absurd h0 (by decide)
      exact not_mem_valid01Set_of_matIc hl_ne.symm hl₁a hl₂a
        (hIc_of_two_L hl_ne.symm hl₁a hl₂a hl₁L hl₂L haR)
        (hL_one l₁ hl₁L) (hL_one l₂ hl₂L) hca hc_val
    rcases hex with ⟨h0, h1⟩ | ⟨h0, h1⟩
    · exact hbad i hiR j hjR h0 h1
    · exact hbad j hjR i hiR h0 h1
  obtain ⟨l₀, hl₀L⟩ := Finset.card_pos.1 (by omega : 0 < L.card)
  obtain ⟨r₀, hr₀R⟩ := Finset.card_pos.1 (by omega : 0 < R.card)
  simp only [Finset.mem_insert, Finset.mem_singleton]
  rcases fin2_eq_zero_or_one (c l₀) with hcl0 | hcl1 <;>
    rcases fin2_eq_zero_or_one (c r₀) with hcr0 | hcr1
  · left; funext x
    by_cases hidx : blockIdx D x = γ
    · have hxD : x ∈ (D γ).1 := (mem_block_iff_blockIdx_eq D x γ).2 hidx
      rcases fin2_eq_zero_or_one (c₀ x) with hc₀0 | hc₀1
      · have hcx : c x = 0 := (hconst_L x (Finset.mem_filter.2 ⟨hxD, hc₀0⟩) l₀ hl₀L).trans hcl0
        simp [threshCol, hidx, hcx]
      · have hcx : c x = 0 := (hconst_R x (Finset.mem_filter.2 ⟨hxD, hc₀1⟩) r₀ hr₀R).trans hcr0
        simp [threshCol, hidx, hcx]
    · rw [hc_outside x hidx]; rfl
  · right; left; funext x
    by_cases hidx : blockIdx D x = γ
    · have hxD : x ∈ (D γ).1 := (mem_block_iff_blockIdx_eq D x γ).2 hidx
      rcases fin2_eq_zero_or_one (c₀ x) with hc₀0 | hc₀1
      · have hcx : c x = 0 := (hconst_L x (Finset.mem_filter.2 ⟨hxD, hc₀0⟩) l₀ hl₀L).trans hcl0
        simp only [hidx, lt_irrefl, ↓reduceIte, hcx, hc₀0]
      · have hcx : c x = 1 := (hconst_R x (Finset.mem_filter.2 ⟨hxD, hc₀1⟩) r₀ hr₀R).trans hcr1
        simp only [hidx, lt_irrefl, ↓reduceIte, hcx, hc₀1]
    · rw [hc_outside x hidx]; simp [hidx]
  · right; right; funext x
    by_cases hidx : blockIdx D x = γ
    · have hxD : x ∈ (D γ).1 := (mem_block_iff_blockIdx_eq D x γ).2 hidx
      rcases fin2_eq_zero_or_one (c₀ x) with hc₀0 | hc₀1
      · have hcx : c x = 1 := (hconst_L x (Finset.mem_filter.2 ⟨hxD, hc₀0⟩) l₀ hl₀L).trans hcl1
        simp only [hidx, lt_irrefl, ↓reduceIte, hcx, hc₀0, sub_zero]
      · have hcx : c x = 0 := (hconst_R x (Finset.mem_filter.2 ⟨hxD, hc₀1⟩) r₀ hr₀R).trans hcr0
        simp only [hidx, lt_irrefl, ↓reduceIte, hcx, hc₀1, sub_self]
    · rw [hc_outside x hidx]; simp [hidx]
  · exfalso
    rcases fin2_eq_zero_or_one (c₀ z₀) with hc₀0 | hc₀1
    · have := (hconst_L z₀ (Finset.mem_filter.2 ⟨hz₀D, hc₀0⟩) l₀ hl₀L).trans hcl1
      rw [hcz₀] at this; exact absurd this (by decide)
    · have := (hconst_R z₀ (Finset.mem_filter.2 ⟨hz₀D, hc₀1⟩) r₀ hr₀R).trans hcr1
      rw [hcz₀] at this; exact absurd this (by decide)

theorem firstZeroSet_subset_blockUpperSet {m t : ℕ} {B : Choice (Fin m)} {X : Finset (Fin m)}
    {D : Fin t ≃ ↥(blockSet B X)} (hD : IsBlockOrdering B X D) (γ : Fin t) :
    firstZeroSet B X D γ ⊆ blockUpperSet B X D γ := by
  classical
  intro c hc
  obtain ⟨hc_val, hbefore, ⟨z₀, hz₀D, hcz₀⟩⟩ := mem_firstZeroSet_iff.1 hc
  have hafter : ∀ β : Fin t, γ < β → ∀ x ∈ (D β).1, c x = 0 :=
    fun β hβ x hx ↦ firstZeroSet_zero_after hD hβ hc hx
  have hc_outside : ∀ x : ↥X, blockIdx D x ≠ γ →
      c x = if blockIdx D x < γ then 1 else 0 := fun x hne ↦ by
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · simp [hlt, hbefore (blockIdx D x) hlt x ((mem_block_iff_blockIdx_eq D x _).2 rfl)]
    · simp [not_lt_of_gt hgt, hafter (blockIdx D x) hgt x ((mem_block_iff_blockIdx_eq D x _).2 rfl)]
  let Zc := (D γ).1.filter fun x ↦ c x = 0
  let Oc := (D γ).1.filter fun x ↦ c x = 1
  have hZO_disj : Disjoint Zc Oc := Finset.disjoint_left.2 fun x hx0 hx1 ↦ by
    have h0 := (Finset.mem_filter.1 hx0).2; have h1 := (Finset.mem_filter.1 hx1).2
    rw [h0] at h1; exact absurd h1 (by decide)
  have hZO_union : Zc ∪ Oc = (D γ).1 := by
    ext x; simp only [Zc, Oc, Finset.mem_union, Finset.mem_filter]
    refine ⟨fun h ↦ h.elim And.left And.left, fun hx ↦ ?_⟩
    rcases fin2_eq_zero_or_one (c x) with h0 | h1
    · exact Or.inl ⟨hx, h0⟩
    · exact Or.inr ⟨hx, h1⟩
  have hZO_card : Zc.card + Oc.card = (D γ).1.card := by
    rw [← Finset.card_union_of_disjoint hZO_disj, hZO_union]
  have hZc_pos : 1 ≤ Zc.card :=
    Finset.card_pos.2 ⟨z₀, Finset.mem_filter.2 ⟨hz₀D, hcz₀⟩⟩
  have h_eq_thresh_of_Oc_empty : Oc.card = 0 → c = threshCol D γ := fun h0 ↦ by
    funext x
    by_cases hidx : blockIdx D x = γ
    · have hxD : x ∈ (D γ).1 := (mem_block_iff_blockIdx_eq D x γ).2 hidx
      have hcx0 : c x = 0 := by
        rcases fin2_eq_zero_or_one (c x) with hc0 | hc1
        · exact hc0
        · have hpos : 0 < Oc.card := Finset.card_pos.2 ⟨x, Finset.mem_filter.2 ⟨hxD, hc1⟩⟩
          omega
      simp [threshCol, hidx, hcx0]
    · rw [hc_outside x hidx]; rfl
  have h_eq_singleZero_of_Zc_one : Zc.card = 1 → ∃ u ∈ (D γ).1, c = colSingleZero D γ u := by
    intro h1
    obtain ⟨u, hu⟩ := Finset.card_eq_one.1 h1
    have hum : u ∈ Zc := hu ▸ Finset.mem_singleton_self u
    have huD : u ∈ (D γ).1 := (Finset.mem_filter.1 hum).1
    refine ⟨u, huD, funext fun x ↦ ?_⟩
    by_cases hidx : blockIdx D x = γ
    · have hxD : x ∈ (D γ).1 := (mem_block_iff_blockIdx_eq D x γ).2 hidx
      by_cases hxu : x = u
      · subst hxu; simp [colSingleZero, hidx, (Finset.mem_filter.1 hum).2]
      · have hcx1 : c x = 1 := by
          rcases fin2_eq_zero_or_one (c x) with hc0 | hc1
          · have : x ∈ Zc := Finset.mem_filter.2 ⟨hxD, hc0⟩
            rw [hu, Finset.mem_singleton] at this; exact (hxu this).elim
          · exact hc1
        simp [colSingleZero, hidx, hxu, hcx1]
    · rw [hc_outside x hidx]; simp [colSingleZero, hidx]
  have h_eq_singleOne_of_Oc_one : Oc.card = 1 → ∃ u ∈ (D γ).1, c = colSingleOne D γ u := by
    intro h1
    obtain ⟨u, hu⟩ := Finset.card_eq_one.1 h1
    have hum : u ∈ Oc := hu ▸ Finset.mem_singleton_self u
    have huD : u ∈ (D γ).1 := (Finset.mem_filter.1 hum).1
    refine ⟨u, huD, funext fun x ↦ ?_⟩
    by_cases hidx : blockIdx D x = γ
    · have hxD : x ∈ (D γ).1 := (mem_block_iff_blockIdx_eq D x γ).2 hidx
      by_cases hxu : x = u
      · subst hxu; simp [colSingleOne, hidx, (Finset.mem_filter.1 hum).2]
      · have hcx0 : c x = 0 := by
          rcases fin2_eq_zero_or_one (c x) with hc0 | hc1
          · exact hc0
          · have : x ∈ Oc := Finset.mem_filter.2 ⟨hxD, hc1⟩
            rw [hu, Finset.mem_singleton] at this; exact (hxu this).elim
        simp [colSingleOne, hidx, hxu, hcx0]
    · rw [hc_outside x hidx]; simp [colSingleOne, hidx]
  rw [blockUpperSet]
  split_ifs with h1 h2 hc1 hsingle
  · have hOc0 : Oc.card = 0 := by omega
    exact Finset.mem_singleton.2 (h_eq_thresh_of_Oc_empty hOc0)
  · rcases (by omega : Oc.card = 0 ∨ Zc.card = 1) with hOc0 | hZc1
    · exact h_eq_thresh_of_Oc_empty hOc0 ▸ Finset.mem_insert_self _ _
    · obtain ⟨u, huD, rfl⟩ := h_eq_singleZero_of_Zc_one hZc1
      exact Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ huD)
  · exact firstZero_case1_mem hc1 hc_val hc_outside hz₀D hcz₀
  · have h3 : 3 ≤ (D γ).1.card := by omega
    obtain ⟨c₁, hc₁_mem, hc₁_Z1⟩ := hsingle
    have hc₁_val : c₁ ∈ valid01Set B X := (mem_firstZeroSet_iff.1 hc₁_mem).1
    obtain ⟨i₀, hi₀⟩ := Finset.card_eq_one.1 hc₁_Z1
    have hi₀_mem : i₀ ∈ (D γ).1.filter fun x ↦ c₁ x = 0 := hi₀ ▸ Finset.mem_singleton_self i₀
    obtain ⟨hi₀D, hci₀0⟩ := Finset.mem_filter.1 hi₀_mem
    have hc₁_other : ∀ x ∈ (D γ).1, x ≠ i₀ → c₁ x = 1 := fun x hxD hne ↦ by
      rcases fin2_eq_zero_or_one (c₁ x) with h0 | h1
      · have : x ∈ (D γ).1.filter fun y ↦ c₁ y = 0 := Finset.mem_filter.2 ⟨hxD, h0⟩
        rw [hi₀, Finset.mem_singleton] at this; exact (hne this).elim
      · exact h1
    have hI_i₀ : ∀ {j k : ↥X} (hij : i₀ ≠ j) (hik : i₀ ≠ k) (hjk : j ≠ k),
        j ∈ (D γ).1 → k ∈ (D γ).1 →
        (B.restrict X).matrixOfTriple i₀ j k hij hik hjk = matI := by
      intro j k hij hik hjk hjD hkD
      rcases block_triple_matI_or_matIc (D γ).2 hi₀D hjD hkD hij hik hjk with hI | hIc
      · exact hI
      · have hIc' := (matrixOfTriple_eq_matIc_of_set_eq (B.restrict X) hij hik hjk
          hjk hij.symm hik.symm (triple_rot i₀ j k)).1 hIc
        exact (not_mem_valid01Set_of_matIc hjk hij.symm hik.symm hIc'
          (hc₁_other j hjD hij.symm) (hc₁_other k hkD hik.symm) hci₀0 hc₁_val).elim
    by_cases hOc0 : Oc.card = 0
    · exact h_eq_thresh_of_Oc_empty hOc0 ▸ Finset.mem_insert_self _ _
    · by_cases hZc1 : Zc.card = 1
      · obtain ⟨u, huD, rfl⟩ := h_eq_singleZero_of_Zc_one hZc1
        exact Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ huD)
      · exfalso
        have hZc2 : 2 ≤ Zc.card := by omega
        have hOc_lt2 : Oc.card < 2 := by
          by_contra hge2; exact hc1 ⟨h3, c, hc, hZc2, not_lt.1 hge2⟩
        have hOc1 : Oc.card = 1 := by omega
        obtain ⟨i', hi'⟩ := Finset.card_eq_one.1 hOc1
        have hi'_mem : i' ∈ Oc := hi' ▸ Finset.mem_singleton_self i'
        obtain ⟨hi'D, hci'1⟩ := Finset.mem_filter.1 hi'_mem
        have hc_zero_other : ∀ x ∈ (D γ).1, x ≠ i' → c x = 0 := fun x hxD hne ↦ by
          rcases fin2_eq_zero_or_one (c x) with h0 | h1
          · exact h0
          · have : x ∈ Oc := Finset.mem_filter.2 ⟨hxD, h1⟩
            rw [hi', Finset.mem_singleton] at this; exact (hne this).elim
        by_cases heq_i : i' = i₀
        · subst heq_i
          obtain ⟨j, hjZ⟩ := Finset.card_pos.1 (by omega : 0 < Zc.card)
          obtain ⟨k, hkZ, hjk⟩ := exists_mem_ne_of_one_lt_card (by omega : 1 < Zc.card) j
          have hjD := (Finset.mem_filter.1 hjZ).1
          have hkD := (Finset.mem_filter.1 hkZ).1
          have hij : i' ≠ j := fun h ↦ by
            have := (Finset.mem_filter.1 hjZ).2
            rw [← h, hci'1] at this; exact absurd this (by decide)
          have hik : i' ≠ k := fun h ↦ by
            have := (Finset.mem_filter.1 hkZ).2
            rw [← h, hci'1] at this; exact absurd this (by decide)
          have hI := hI_i₀ hij hik hjk.symm hjD hkD
          have hI' := (matrixOfTriple_eq_matI_of_set_eq (B.restrict X) hij hik hjk.symm
            hjk.symm hij.symm hik.symm (triple_rot i' j k)).1 hI
          exact not_mem_valid01Set_of_matI hjk.symm hij.symm hik.symm hI'
            (Finset.mem_filter.1 hjZ).2 (Finset.mem_filter.1 hkZ).2 hci'1 hc_val
        · have hcard_rem : 1 ≤ ((D γ).1 \ {i₀, i'}).card := by
            have hsub : {i₀, i'} ⊆ (D γ).1 :=
              Finset.insert_subset_iff.2 ⟨hi₀D, Finset.singleton_subset_iff.2 hi'D⟩
            rw [Finset.card_sdiff_of_subset hsub, Finset.card_pair (Ne.symm heq_i)]
            omega
          obtain ⟨j, hj⟩ := Finset.card_pos.1 hcard_rem
          obtain ⟨hjD, hjn⟩ := Finset.mem_sdiff.1 hj
          have hji₀ : i₀ ≠ j := fun h : i₀ = j ↦ hjn (by simp [h])
          have hji' : j ≠ i' := fun h : j = i' ↦ hjn (by simp [h])
          have hI := hI_i₀ hji₀ (Ne.symm heq_i) hji' hjD hi'D
          exact not_mem_valid01Set_of_matI hji₀ (Ne.symm heq_i) hji' hI
            (hc_zero_other i₀ hi₀D (Ne.symm heq_i)) (hc_zero_other j hjD hji') hci'1 hc_val
  · have h3 : 3 ≤ (D γ).1.card := by omega
    have hZc_ge2 : 2 ≤ Zc.card := by
      by_contra hlt2
      have hZc1 : Zc.card = 1 := by omega
      exact hsingle ⟨c, hc, hZc1⟩
    have hOc_lt2 : Oc.card < 2 := by
      by_contra hge2; exact hc1 ⟨h3, c, hc, hZc_ge2, not_lt.1 hge2⟩
    rcases (by omega : Oc.card = 0 ∨ Oc.card = 1) with hOc0 | hOc1
    · exact h_eq_thresh_of_Oc_empty hOc0 ▸ Finset.mem_insert_self _ _
    · obtain ⟨u, huD, rfl⟩ := h_eq_singleOne_of_Oc_one hOc1
      exact Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ huD)

/-- Partition of `valid01Set B X` into `{fun _ ↦ 1}` and `firstZeroSet B X D γ` (`γ : Fin t`). -/
theorem valid01Set_subset_insert_biUnion_blockUpperSet {m t : ℕ} {B : Choice (Fin m)}
    {X : Finset (Fin m)} {D : Fin t ≃ ↥(blockSet B X)} (hD : IsBlockOrdering B X D) :
    valid01Set B X ⊆
      insert (fun _ : ↥X ↦ (1 : Fin 2)) (Finset.univ.biUnion (blockUpperSet B X D)) := by
  classical
  intro c hc
  let Z : Finset (Fin t) := Finset.univ.filter fun γ ↦ ∃ x ∈ (D γ).1, c x = 0
  by_cases hZ : Z.Nonempty
  · let γ₀ : Fin t := Z.min' hZ
    have hγ₀_mem : γ₀ ∈ Z := Finset.min'_mem Z hZ
    have hc_first : c ∈ firstZeroSet B X D γ₀ := by
      refine mem_firstZeroSet_iff.2 ⟨hc, fun β hβ x hx ↦ ?_, (Finset.mem_filter.1 hγ₀_mem).2⟩
      rcases fin2_eq_zero_or_one (c x) with h0 | h1
      · exact absurd (Finset.min'_le Z β (Finset.mem_filter.2 ⟨Finset.mem_univ _, x, hx, h0⟩))
          (not_le_of_gt hβ)
      · exact h1
    exact Finset.mem_insert_of_mem (Finset.mem_biUnion.2 ⟨γ₀, Finset.mem_univ _,
      firstZeroSet_subset_blockUpperSet hD γ₀ hc_first⟩)
  · apply Finset.mem_insert.2; left
    funext x
    rcases fin2_eq_zero_or_one (c x) with h0 | h1
    · exact (hZ ⟨blockIdx D x, Finset.mem_filter.2 ⟨Finset.mem_univ _, x,
        (mem_block_iff_blockIdx_eq D x _).2 rfl, h0⟩⟩).elim
    · exact h1

theorem pairwiseDisjoint_blockUpperSet {m t : ℕ} (B : Choice (Fin m)) (X : Finset (Fin m))
    (D : Fin t ≃ ↥(blockSet B X)) :
    ((Finset.univ : Finset (Fin t)) : Set (Fin t)).PairwiseDisjoint (blockUpperSet B X D) := by
  intro γ₁ _ γ₂ _ hne
  refine Finset.disjoint_left.2 fun c hc₁ hc₂ ↦ ?_
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · obtain ⟨x, hx, hcx0⟩ := blockUpperSet_exists_zero_on D hc₁
    have hcx1 := blockUpperSet_const_one_before D hlt hc₂ hx
    rw [hcx0] at hcx1; exact absurd hcx1 (by decide)
  · obtain ⟨x, hx, hcx0⟩ := blockUpperSet_exists_zero_on D hc₂
    have hcx1 := blockUpperSet_const_one_before D hgt hc₁ hx
    rw [hcx0] at hcx1; exact absurd hcx1 (by decide)

theorem allOne_notMem_biUnion_blockUpperSet {m t : ℕ} (B : Choice (Fin m)) (X : Finset (Fin m))
    (D : Fin t ≃ ↥(blockSet B X)) :
    (fun _ : ↥X ↦ (1 : Fin 2)) ∉ Finset.univ.biUnion (blockUpperSet B X D) := by
  intro hm
  obtain ⟨γ, _, hc⟩ := Finset.mem_biUnion.1 hm
  obtain ⟨_, _, h0⟩ := blockUpperSet_exists_zero_on D hc
  exact absurd h0 (by decide)

/-- For every choice `B` on `Fin m` and `X ⊆ [m]`, `c(B, X) ≤ |X| + b(B, X) + 1`. -/
theorem valid01Count_le_card_add_blocks {m : ℕ} (B : Choice (Fin m)) (X : Finset (Fin m)) :
    valid01Count B X ≤ X.card + nonSingletonBlockCount B X + 1 := by
  classical
  obtain ⟨t, D, hD⟩ := exists_block_ordering B X
  let U := insert (fun _ : ↥X ↦ (1 : Fin 2)) (Finset.univ.biUnion (blockUpperSet B X D))
  have hsub := valid01Set_subset_insert_biUnion_blockUpperSet hD
  have hU_card : U.card = 1 + ∑ γ : Fin t, (blockUpperSet B X D γ).card := by
    rw [Finset.card_insert_of_notMem (allOne_notMem_biUnion_blockUpperSet B X D),
      Finset.card_biUnion (pairwiseDisjoint_blockUpperSet B X D), add_comm]
  have hb_eq : nonSingletonBlockCount B X =
      (Finset.univ.filter fun γ : Fin t ↦ 2 ≤ (D γ).1.card).card := by
    rw [nonSingletonBlockCount_def]
    refine Finset.card_bij (fun A hA ↦ D.symm ⟨A, (Finset.mem_filter.1 hA).1⟩)
      (fun A hA ↦ by simp [(Finset.mem_filter.1 hA).2])
      (fun A₁ hA₁ A₂ hA₂ h ↦ by
        have := congrArg D h; simpa [Subtype.ext_iff] using this)
      (fun γ hγ ↦ ⟨(D γ).1, Finset.mem_filter.2 ⟨(D γ).2, (Finset.mem_filter.1 hγ).2⟩,
        by simp⟩)
  have hsum_le : ∑ γ : Fin t, (blockUpperSet B X D γ).card ≤
      (∑ γ : Fin t, (D γ).1.card) + nonSingletonBlockCount B X := by
    rw [hb_eq, Finset.card_filter, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun γ _ ↦ ?_
    by_cases h2 : 2 ≤ (D γ).1.card
    · simp only [h2, ↓reduceIte]; exact card_blockUpperSet_le_succ D γ
    · simp only [h2, ↓reduceIte, add_zero]
      exact card_blockUpperSet_le_of_lt_two D (not_le.1 h2)
  change (valid01Set B X).card ≤ _
  calc
    (valid01Set B X).card ≤ U.card := Finset.card_le_card hsub
    _ = 1 + ∑ γ : Fin t, (blockUpperSet B X D γ).card := hU_card
    _ ≤ 1 + ((∑ γ : Fin t, (D γ).1.card) + nonSingletonBlockCount B X) :=
      Nat.add_le_add_left hsum_le 1
    _ = X.card + nonSingletonBlockCount B X + 1 := by
      rw [sum_card_of_equiv_blockSet D]; omega

end PreliminaryBlockBound

end Papers.arxiv_2312_11446
