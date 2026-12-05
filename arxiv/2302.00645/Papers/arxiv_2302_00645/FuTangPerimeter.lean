module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hunter Waldron, "A combinatorial proof of a
   partition perimeter inequality", arXiv:2302.00645, https://arxiv.org/abs/2302.00645. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Enumerative.RestrictedComposition.Basic
public import Papers.arxiv_2302_00645.Defs

import PaperLib.Combinatorics.Enumerative.RestrictedComposition.HuangIdentity

/-!
# Munagi, Huang, Fu–Tang, and Straub Perimeter Theorems for Waldron (2023)

Section 2 composition and perimeter bijections from Hunter Waldron's *A Combinatorial Proof of a
Partition Perimeter Inequality* (`arXiv:2302.00645`, standard Lean axioms), together with shared
last-block shifting and perimeter-equivalence helpers reused by the Fu–Tang refinement modules:

- `munagi_composition_theorem`, `huang_composition_theorem`: Munagi's (2012) and Huang's (2020)
  restricted composition identities.
- `blocks_ne_nil`, `shiftLastComp`, `shiftLastEquiv`, `perimFinsetEquiv`, `shiftLastSubtypeEquiv`:
  shared composition shifting and `Composition.perimeterEquiv` subtype equivalences.
- `fu_tang_perimeter_theorem` and `straub_perimeter_theorem`:
  fixed-perimeter partition identities via Munagi's theorem and `Composition.perimeterEquiv`.

## Source correspondence

- `draft.tex:72-75`: `straub_perimeter_theorem`.
- `draft.tex:104-109, 386-392`:
  `fu_tang_perimeter_theorem`.
- `draft.tex:380-384`:
  `munagi_composition_theorem`.
- `draft.tex:397-404`:
  `huang_composition_theorem`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2302_00645

open scoped Finset

/-! ### Munagi and Huang Composition Theorems -/

/-- **Munagi's composition theorem** (`draft.tex:380-384`, ): for all
`n, m ≥ 1`, there are as many compositions of `n` with parts `≡ 1 [MOD m]` as compositions of
`n + m - 1` with parts `≥ m`. -/
theorem munagi_composition_theorem (n m : ℕ) (hn : 1 ≤ n) (hm : 1 ≤ m) :
    #{c : Composition n | ∀ x ∈ c.blocks, x ≡ 1 [MOD m]} =
      #{c : Composition (n + m - 1) | ∀ x ∈ c.blocks, m ≤ x} :=
  Composition.card_modEq_one_eq_card_ge n m hn hm

/-- **Huang's composition theorem** (`draft.tex:397-404`, ): for all
`n, m ≥ 1` and `k ≥ 0`, `Composition.huangLeft n m k` and `Composition.huangRight n m k` are
equinumerous. -/
theorem huang_composition_theorem (n m k : ℕ) (hn : 1 ≤ n) (hm : 1 ≤ m) :
    (Composition.huangLeft n m k).card = (Composition.huangRight n m k).card :=
  Composition.card_huangLeft_eq_card_huangRight n m k hn hm

/-! ### Shifting the Last Block and Perimeter Equivalences -/

/-- A composition of `n ≥ 1` has a nonempty block list. -/
theorem blocks_ne_nil {n : ℕ} (hn : 1 ≤ n) (c : Composition n) : c.blocks ≠ [] := by
  rw [ne_eq, c.blocks_eq_nil]; omega

/-- Shift the last block of a composition `c : Composition n` (`1 ≤ n`) up by `m`, producing a
composition of `n + m`. -/
def shiftLastComp {n : ℕ} (hn : 1 ≤ n) (m : ℕ) (c : Composition n) : Composition (n + m) where
  blocks := c.blocks.dropLast ++ [c.blocks.getLast (blocks_ne_nil hn c) + m]
  blocks_pos hi := by
    simp only [List.mem_append, List.mem_singleton] at hi
    rcases hi with hi | rfl
    · exact c.blocks_pos (List.dropLast_subset _ hi)
    · have h1 := c.one_le_blocks (List.getLast_mem (blocks_ne_nil hn c)); omega
  blocks_sum := by
    have hs := congrArg List.sum (List.dropLast_append_getLast (blocks_ne_nil hn c))
    simp only [List.sum_append, List.sum_singleton] at hs ⊢; have := c.blocks_sum; omega

/-- Block list of `shiftLastComp hn m c`: appends `c.blocks.getLast + m` to `c.blocks.dropLast`.
-/
@[simp]
theorem shiftLastComp_blocks {n : ℕ} (hn : 1 ≤ n) (m : ℕ) (c : Composition n) :
    (shiftLastComp hn m c).blocks =
      c.blocks.dropLast ++ [c.blocks.getLast (blocks_ne_nil hn c) + m] := by rfl

private def unshiftLastComp {n m : ℕ} (c' : Composition (n + m)) (hne : c'.blocks ≠ [])
    (hm : m + 1 ≤ c'.blocks.getLast hne) : Composition n where
  blocks := c'.blocks.dropLast ++ [c'.blocks.getLast hne - m]
  blocks_pos hi := by
    simp only [List.mem_append, List.mem_singleton] at hi
    rcases hi with hi | rfl
    · exact c'.blocks_pos (List.dropLast_subset _ hi)
    · omega
  blocks_sum := by
    have hs := congrArg List.sum (List.dropLast_append_getLast hne)
    simp only [List.sum_append, List.sum_singleton] at hs ⊢; have := c'.blocks_sum; omega

/-- Shifting the last block preserves the length of a composition. -/
theorem shiftLastComp_length {n : ℕ} (hn : 1 ≤ n) (m : ℕ) (c : Composition n) :
    (shiftLastComp hn m c).length = c.length := by
  have hpos : 0 < c.blocks.length := c.length_pos_of_pos hn
  simp only [shiftLastComp_blocks, Composition.length, List.length_append, List.length_dropLast,
    List.length_singleton]
  omega

/-- Every non-final block of `shiftLastComp hn m c` coincides with the corresponding block of `c`.
-/
theorem shiftLastComp_getElem_lt {n : ℕ} (hn : 1 ≤ n) (m : ℕ) (c : Composition n)
    {i : ℕ} (hi : i + 1 < c.length) :
    (shiftLastComp hn m c).blocks[i]'(by
        rw [Composition.blocks_length, shiftLastComp_length]; exact Nat.lt_of_succ_lt hi) =
      c.blocks[i]'(c.blocks_length.symm ▸ Nat.lt_of_succ_lt hi) := by
  have hdl : i < c.blocks.dropLast.length := by rw [List.length_dropLast, c.blocks_length]; omega
  simp only [shiftLastComp_blocks, List.getElem_append_left hdl, List.getElem_dropLast]

/-- The final block of `shiftLastComp hn m c` equals the final block of `c` plus `m`. -/
theorem shiftLastComp_getLast {n : ℕ} (hn : 1 ≤ n) (m : ℕ) (c : Composition n) :
    (shiftLastComp hn m c).blocks.getLast (blocks_ne_nil (by omega) _) =
      c.blocks.getLast (blocks_ne_nil hn c) + m := by
  simp only [shiftLastComp_blocks, List.getLast_append_singleton]

/-- Equivalence between `Composition n` (`1 ≤ n`) and compositions of `n + (m + 1) - 1` whose
last block is at least `m + 1`. -/
def shiftLastEquiv {n : ℕ} (hn : 1 ≤ n) (m : ℕ) :
    Composition n ≃
      { c' : Composition (n + (m + 1) - 1) //
        ∃ hne : c'.blocks ≠ [], m + 1 ≤ c'.blocks.getLast hne } where
  toFun c :=
    ⟨shiftLastComp hn m c, blocks_ne_nil (by omega) _, by
      rw [shiftLastComp_getLast hn m c]
      have h1 := c.one_le_blocks (List.getLast_mem (blocks_ne_nil hn c)); omega⟩
  invFun c' := unshiftLastComp c'.1 c'.2.1 c'.2.2
  left_inv c := by
    ext1; simp [shiftLastComp, unshiftLastComp, List.dropLast_append_getLast]
  right_inv c' := by
    ext1; ext1
    have hm : m ≤ c'.1.blocks.getLast c'.2.1 := Nat.le_of_succ_le c'.2.2
    simp [shiftLastComp, unshiftLastComp, Nat.sub_add_cancel hm, List.dropLast_append_getLast]

private lemma toSigmaPartition_perimeterEquiv_symm {n : ℕ}
    (p : { p : Σ m : ℕ, Nat.Partition m // p.2.perimeter = n }) :
    ((Composition.perimeterEquiv n).symm p).toSigmaPartition = p.1 := by
  have h := (Composition.perimeterEquiv n).apply_symm_apply p
  rw [Composition.perimeterEquiv_apply] at h; exact congrArg Subtype.val h

private lemma perimeterEquiv_symm_toSigmaPartition {n : ℕ} (c : Composition n) :
    (Composition.perimeterEquiv n).symm
      ⟨c.toSigmaPartition, c.perimeter_toSigmaPartition⟩ = c := by
  rw [← Composition.perimeterEquiv_apply]
  exact (Composition.perimeterEquiv n).symm_apply_apply c

/-- Transport a finset `S` of partitions of fixed perimeter `n` characterized by `P` across
`Composition.perimeterEquiv n` to the subtype of `Composition n` satisfying `Q`. -/
def perimFinsetEquiv {n : ℕ} (S : Finset (Σ s : ℕ, Nat.Partition s))
    (P : (Σ s : ℕ, Nat.Partition s) → Prop) (Q : Composition n → Prop)
    (hS : ∀ p, p ∈ S ↔ p.2.perimeter = n ∧ P p)
    (hPQ : ∀ c : Composition n, P c.toSigmaPartition ↔ Q c) :
    S ≃ { c : Composition n // Q c } where
  toFun p :=
    have hp := (hS p.1).mp p.2
    let c := (Composition.perimeterEquiv n).symm ⟨p.1, hp.1⟩
    ⟨c, (hPQ c).mp ((toSigmaPartition_perimeterEquiv_symm ⟨p.1, hp.1⟩).symm ▸ hp.2)⟩
  invFun c :=
    ⟨c.1.toSigmaPartition, (hS _).mpr ⟨c.1.perimeter_toSigmaPartition, (hPQ c.1).mpr c.2⟩⟩
  left_inv p := by
    ext1; exact toSigmaPartition_perimeterEquiv_symm ⟨p.1, ((hS p.1).mp p.2).1⟩
  right_inv c := by ext1; exact perimeterEquiv_symm_toSigmaPartition c.1

/-- Equivalence between `{ c : Composition n // P c }` and
`{ c' : Composition (n + (m + 1) - 1) // Q c' }` induced by `shiftLastEquiv` when `Q` forces the
last block to be at least `m + 1`. -/
def shiftLastSubtypeEquiv {n : ℕ} (hn : 1 ≤ n) (m : ℕ)
    (P : Composition n → Prop) (Q : Composition (n + (m + 1) - 1) → Prop)
    (hPQ : ∀ c, P c ↔ Q (shiftLastComp hn m c))
    (hQ_last : ∀ c', Q c' → ∀ hne : c'.blocks ≠ [], m + 1 ≤ c'.blocks.getLast hne) :
    { c : Composition n // P c } ≃ { c' : Composition (n + (m + 1) - 1) // Q c' } where
  toFun c := ⟨(shiftLastEquiv hn m c.1).1, (hPQ c.1).mp c.2⟩
  invFun c' :=
    have hne' := blocks_ne_nil (by omega) c'.1
    have hlast' := hQ_last c'.1 c'.2 hne'
    let c := (shiftLastEquiv hn m).symm ⟨c'.1, hne', hlast'⟩
    have hshift : shiftLastComp hn m c = c'.1 :=
      congrArg Subtype.val ((shiftLastEquiv hn m).apply_symm_apply ⟨c'.1, hne', hlast'⟩)
    ⟨c, (hPQ c).mpr (hshift ▸ c'.2)⟩
  left_inv c := by ext1; exact (shiftLastEquiv hn m).symm_apply_apply c.1
  right_inv c' := by
    ext1
    have hne' := blocks_ne_nil (by omega) c'.1
    have hlast' := hQ_last c'.1 c'.2 hne'
    dsimp only
    exact congrArg Subtype.val ((shiftLastEquiv hn m).apply_symm_apply ⟨c'.1, hne', hlast'⟩)

/-! ### Fu–Tang and Straub Perimeter Theorems -/

private lemma toPartitionRowLens_modEq_one_iff {n : ℕ} (hn : 1 ≤ n) (M : ℕ) (c : Composition n) :
    (∀ x ∈ c.toPartitionRowLens, x ≡ 1 [MOD M]) ↔ (∀ x ∈ c.blocks, x ≡ 1 [MOD M]) := by
  have hw_len := c.length_toPartitionRowLens; have hsorted := c.toPartitionRowLens_sortedGE
  constructor
  · intro hw x hx; rcases List.mem_iff_getElem.mp hx with ⟨i, hi, rfl⟩
    have hic : i < c.length := c.blocks_length ▸ hi
    by_cases hlast : i + 1 < c.length
    · rw [← c.getElem_toPartitionRowLens_sub_succ hlast]
      have hwi := hw _ (List.getElem_mem (hw_len.symm ▸ Nat.lt_of_succ_lt hlast))
      have hws := hw _ (List.getElem_mem (hw_len.symm ▸ hlast))
      have hle := List.pairwise_iff_getElem.mp hsorted.pairwise i (i + 1)
        (hw_len.symm ▸ Nat.lt_of_succ_lt hlast) (hw_len.symm ▸ hlast) (Nat.lt_succ_self i)
      have hadd := (by rw [Nat.sub_add_cancel hle, zero_add]; exact hwi.trans hws.symm :
        (c.toPartitionRowLens[i]'(hw_len.symm ▸ Nat.lt_of_succ_lt hlast) -
          c.toPartitionRowLens[i + 1]'(hw_len.symm ▸ hlast)) +
          c.toPartitionRowLens[i + 1]'(hw_len.symm ▸ hlast) ≡
          0 + c.toPartitionRowLens[i + 1]'(hw_len.symm ▸ hlast) [MOD M])
      simpa using (Nat.ModEq.add_right_cancel' _ hadd).add_right 1
    · have heq : i = c.length - 1 := by omega
      subst heq; rw [← c.getElem_toPartitionRowLens_last hn]; exact hw _ (List.getElem_mem _)
  · intro hc x hx; rcases List.mem_iff_getElem.mp hx with ⟨i, hi, rfl⟩
    rw [c.getElem_toPartitionRowLens (hw_len ▸ hi)]
    have hsum : ∑ j ∈ Finset.Ico i c.length, (c.blocks.getD j 0 - 1) ≡ 0 [MOD M] := by
      have hs := Finset.sum_nat_mod (Finset.Ico i c.length) M (fun j ↦ c.blocks.getD j 0 - 1)
      have hterm : ∑ j ∈ Finset.Ico i c.length, (c.blocks.getD j 0 - 1) % M = 0 := by
        refine Finset.sum_eq_zero fun j hj ↦ ?_
        have hjl : j < c.blocks.length := by
          rw [c.blocks_length]; exact (Finset.mem_Ico.mp hj).2
        rw [List.getD_eq_getElem _ _ hjl]
        have hm : c.blocks[j] ∈ c.blocks := List.getElem_mem hjl
        have h0 := Nat.ModEq.add_right_cancel' 1 (by
          simpa [Nat.sub_add_cancel (c.one_le_blocks hm)] using hc _ hm :
            (c.blocks[j] - 1) + 1 ≡ 0 + 1 [MOD M])
        rwa [Nat.ModEq, Nat.zero_mod] at h0
      rw [Nat.ModEq, hs, hterm, Nat.zero_mod]
    simpa using hsum.add_left 1

private lemma hasMinGap_toSigmaPartition_iff {n : ℕ} (m : ℕ) (c : Composition n) :
    HasMinGap m c.toSigmaPartition ↔
      ∀ i (hi : i + 1 < c.length),
        m + 1 ≤ c.blocks[i]'(c.blocks_length.symm ▸ Nat.lt_of_succ_lt hi) := by
  rw [hasMinGap_iff]
  simp only [Composition.toSigmaPartition_parts_sort, Composition.length_toPartitionRowLens]
  refine forall₂_congr fun i hi ↦ ?_; have := c.getElem_toPartitionRowLens_sub_succ hi; omega

private lemma shiftLastComp_all_ge_iff {n : ℕ} (hn : 1 ≤ n) (m : ℕ) (c : Composition n) :
    (∀ x ∈ (shiftLastComp hn m c).blocks, m + 1 ≤ x) ↔
      (∀ i (hi : i + 1 < c.length),
        m + 1 ≤ c.blocks[i]'(c.blocks_length.symm ▸ Nat.lt_of_succ_lt hi)) := by
  constructor
  · intro hall i hi
    rw [← shiftLastComp_getElem_lt hn m c hi]
    exact hall _ (List.getElem_mem _)
  · intro hgap x hx; rcases List.mem_iff_getElem.mp hx with ⟨i, hi, rfl⟩
    have hil : i < c.length := by
      rw [Composition.blocks_length, shiftLastComp_length] at hi; exact hi
    by_cases hlast : i + 1 < c.length
    · rw [shiftLastComp_getElem_lt hn m c hlast]; exact hgap i hlast
    · have heq : i = c.length - 1 := by omega
      have hgl : (shiftLastComp hn m c).blocks[i]'hi =
          (shiftLastComp hn m c).blocks.getLast (blocks_ne_nil (by omega) _) := by
        rw [List.getLast_eq_getElem]; congr 1
        rw [Composition.blocks_length, shiftLastComp_length]; omega
      rw [hgl, shiftLastComp_getLast hn m c]
      have h1 := c.one_le_blocks (List.getLast_mem (blocks_ne_nil hn c)); omega

/-- **Fu–Tang perimeter theorem** (`draft.tex:104-109, 386-392`, ):
for all `m, n ≥ 1`, partitions with perimeter `n` and parts `≡ 1 [MOD m + 1]` are equinumerous
with partitions with perimeter `n` and adjacent gaps `≥ m`. -/
theorem fu_tang_perimeter_theorem (m n : ℕ) (hm : 1 ≤ m) (hn : 1 ≤ n) :
    (perimModEqOne n m).card = (perimMinGap n m).card := by
  have eL := perimFinsetEquiv (perimModEqOne n m)
    (fun p ↦ ∀ x ∈ p.2.parts, x ≡ 1 [MOD m + 1]) (fun c ↦ ∀ x ∈ c.blocks, x ≡ 1 [MOD m + 1])
    (fun _ ↦ mem_perimModEqOne) fun c ↦ by
      rw [Composition.toSigmaPartition_snd_parts]
      simpa using toPartitionRowLens_modEq_one_iff hn (m + 1) c
  have eR₁ := perimFinsetEquiv (perimMinGap n m) (HasMinGap m)
    (fun c ↦ HasMinGap m c.toSigmaPartition) (fun _ ↦ mem_perimMinGap) (fun _ ↦ Iff.rfl)
  have eR₂ := shiftLastSubtypeEquiv hn m (fun c ↦ HasMinGap m c.toSigmaPartition)
    (fun c' ↦ ∀ x ∈ c'.blocks, m + 1 ≤ x)
    (fun c ↦ (hasMinGap_toSigmaPartition_iff m c).trans (shiftLastComp_all_ge_iff hn m c).symm)
    (fun _ hc' _ ↦ hc' _ (List.getLast_mem _))
  rw [← Fintype.card_coe, ← Fintype.card_coe, Fintype.card_congr eL,
    Fintype.card_congr (eR₁.trans eR₂), Fintype.card_subtype, Fintype.card_subtype]
  exact munagi_composition_theorem n (m + 1) hn (by omega)

/-- **Straub's perimeter theorem** (`draft.tex:72-75`): for all `n ≥ 1`, there are as many
partitions with perimeter `n` and odd parts as partitions with perimeter `n` and distinct parts. -/
theorem straub_perimeter_theorem (n : ℕ) (hn : 1 ≤ n) :
    (perimOddParts n).card = (perimDistinctParts n).card := by
  have hodd : perimOddParts n = perimModEqOne n 1 := by ext p; simp [Nat.odd_iff, Nat.ModEq]
  rw [hodd, ← perimMinGap_one_eq_perimDistinctParts n]
  exact fu_tang_perimeter_theorem 1 n le_rfl hn

end Papers.arxiv_2302_00645
