module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Todd Bichoupan,
   "Minimal Posets with Prescribed Maximal Chain Cardinalities",
   arXiv:2305.17541 (v1), https://arxiv.org/abs/2305.17541.
   Original paper copyright (c) 2023 Todd Bichoupan, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized
   in Lean 4; no endorsement by the original author is implied.
   See README.md. -/

public import CslibFrontier.Computability.Complexity.Classes.NP
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat
public import PaperLib.Computability.Complexity.KarpReduction.Basic
public import PaperLib.Computability.Complexity.Partition
public import Papers.arxiv_2305_17541.CompressedDigraph
public import Papers.arxiv_2305_17541.MaximalChains
public import Papers.arxiv_2305_17541.ValidationNPVerifier

import CslibFrontier.Computability.Complexity.Classes.NP.Witness
import Papers.arxiv_2305_17541.Validation
import Papers.arxiv_2305_17541.ValidationNPSound
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Fold
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeBinaryPrimitives
import CslibFrontier.Tactic.PolyTime
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Data.Finset.Sort
import Mathlib.Tactic.FinCases
import PaperLib.Computability.Complexity.PolynomialTime.BinaryNat
import PaperLib.Computability.Complexity.PolynomialTime.CslibBridge
import Papers.arxiv_2305_17541.TrivialBounds

/-!
# Formal NP Membership of the Minimal Poset Cardinality Problem

This module completes the formalization of the NP-membership claim from Section 7 (Validation)
of Todd Bichoupan, *"Minimal Posets with Prescribed Maximal Chain Cardinalities"*
(`arXiv:2305.17541v1`):

Given a nonempty finite multiset `S` of positive integers (`as : List ℕ` in binary) and a positive
integer `t`, deciding whether there exists a finite poset `P` with `|P| ≤ t` and
`maxChainCardMultiset P = S` belongs unconditionally to `NP` in both `Cslib`'s multi-tape binary
Turing-machine model (`Cslib.Complexity.NP`) and `PaperLib`'s multi-stack Turing-machine model
(`Computability.InNP Computability.encodeBinaryNatList`).

All results hold under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `Papers.arxiv_2305_17541.minPosetCardLanguage`,
  `Papers.arxiv_2305_17541.minPosetCardBoundedLanguage`:
  the binary-encoded decision languages for Section 7 (`arXiv:2305.17541v1`).
- `Papers.arxiv_2305_17541.verifyValidation_sound`,
  `Papers.arxiv_2305_17541.verifyValidation_complete`:
  soundness and polynomial-size completeness of `verifyValidation`.
- `Papers.arxiv_2305_17541.minPosetCardLanguage_mem_cslibNP`,
  `Papers.arxiv_2305_17541.minPosetCardLanguage_inNP`,
  `Papers.arxiv_2305_17541.minPosetCardBoundedLanguage_mem_cslibNP`,
  `Papers.arxiv_2305_17541.minPosetCardBoundedLanguage_inNP`,
  `Papers.arxiv_2305_17541.length_encList_nat_le_multisetBitSize`,
  `Papers.arxiv_2305_17541.minPosetCardBoundedLanguage_poly_in_multisetBitSize`:
  unconditional `NP` membership and polynomial-in-`multisetBitSize` (`size(S)`) bounds.
-/

public section

namespace Papers.arxiv_2305_17541

open Finset Function Relation Turing.MultiTapeTM
open scoped Matrix Polynomial

/-! ### 1. Decision Languages -/

/-- The decision language of Bichoupan (`arXiv:2305.17541v1`, Section 7): encoded as `t :: as`
via `Computability.encodeBinaryNatList`, an instance belongs to `minPosetCardLanguage` iff `as` is
a nonempty list of positive integers, `1 ≤ t`, and there exists a finite poset `P` of cardinality at
most `t` whose multiset of maximal chain cardinalities equals `Multiset.ofList as`. -/
@[nolint defsWithUnderscore, expose] def minPosetCardLanguage : Set (List ℕ) :=
  {xs : List ℕ | ∃ (t : ℕ) (as : List ℕ), xs = t :: as ∧
    1 ≤ as.length ∧ (∀ a ∈ as, 1 ≤ a) ∧ 1 ≤ t ∧
    ∃ (P : Type) (_ : PartialOrder P) (_ : Fintype P),
      Fintype.card P ≤ t ∧ maxChainCardMultiset P = Multiset.ofList as}

/-- Definitional unfolding of `minPosetCardLanguage`. -/
lemma minPosetCardLanguage_def :
    minPosetCardLanguage =
      {xs : List ℕ | ∃ (t : ℕ) (as : List ℕ), xs = t :: as ∧
        1 ≤ as.length ∧ (∀ a ∈ as, 1 ≤ a) ∧ 1 ≤ t ∧
        ∃ (P : Type) (_ : PartialOrder P) (_ : Fintype P),
          Fintype.card P ≤ t ∧ maxChainCardMultiset P = Multiset.ofList as} := rfl

/-- Membership characterization for `minPosetCardLanguage`. -/
@[simp, grind =]
lemma mem_minPosetCardLanguage_iff {xs : List ℕ} :
    xs ∈ minPosetCardLanguage ↔
      ∃ (t : ℕ) (as : List ℕ), xs = t :: as ∧
        1 ≤ as.length ∧ (∀ a ∈ as, 1 ≤ a) ∧ 1 ≤ t ∧
        ∃ (P : Type) (_ : PartialOrder P) (_ : Fintype P),
          Fintype.card P ≤ t ∧ maxChainCardMultiset P = Multiset.ofList as := Iff.rfl

/-- Restricted decision language from Section 7 requiring `t ≤ max(S) + |S| - 1`. -/
@[nolint defsWithUnderscore, expose]
def minPosetCardBoundedLanguage : Set (List ℕ) :=
  {xs ∈ minPosetCardLanguage |
    xs.headD 0 ≤ (Multiset.ofList xs.tail).sup + xs.tail.length - 1}

/-- Definitional unfolding of `minPosetCardBoundedLanguage`. -/
lemma minPosetCardBoundedLanguage_def :
    minPosetCardBoundedLanguage =
      {xs ∈ minPosetCardLanguage |
        xs.headD 0 ≤ (Multiset.ofList xs.tail).sup + xs.tail.length - 1} := rfl

/-- Membership characterization for `minPosetCardBoundedLanguage`. -/
@[simp, grind =]
lemma mem_minPosetCardBoundedLanguage_iff {xs : List ℕ} :
    xs ∈ minPosetCardBoundedLanguage ↔
      xs ∈ minPosetCardLanguage ∧
        xs.headD 0 ≤ (Multiset.ofList xs.tail).sup + xs.tail.length - 1 := Iff.rfl

/-! ### 2. Soundness of `verifyValidation` -/

/-- **Soundness of `verifyValidation`**: every instance-witness pair accepted by `verifyValidation`
verifies `xs ∈ minPosetCardLanguage`. -/
theorem verifyValidation_sound (xs : List ℕ) (w : ValidationWitness)
    (h : verifyValidation (xs, w) = true) : xs ∈ minPosetCardLanguage :=
  exists_poset_of_verifyValidation xs w h

/-! ### 3. Completeness and Polynomial Witness Size Bound -/

private lemma encNat_eq_encodeBinaryNat (n : ℕ) :
    encNat n = Computability.encodeBinaryNat n := by
  rw [encNat_apply, Computability.encodeBinaryNat_def]

private lemma encNat_length_le_encList {x : ℕ} :
    ∀ {l : List ℕ}, x ∈ l → (encNat x).length ≤ (encList encNat l).length
  | [], h => by simp at h
  | y :: ys, h => by
    rw [encList_cons, List.length_append, length_frame]
    rcases List.mem_cons.mp h with rfl | hmem
    · omega
    · have := encNat_length_le_encList hmem; omega

private lemma length_le_encList_nat :
    ∀ l : List ℕ, l.length ≤ (encList encNat l).length
  | [] => by simp
  | x :: xs => by
    rw [encList_cons, List.length_append, length_frame, List.length_cons]
    have := length_le_encList_nat xs
    omega

private lemma length_encList_le {α : Type} (enc : α ↪ List Bool) (l : List α) (B : ℕ)
    (hB : ∀ x ∈ l, (enc x).length ≤ B) :
    (encList enc l).length ≤ l.length * (2 * B + 1) := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    rw [encList_cons, List.length_append, length_frame, List.length_cons, Nat.add_mul, one_mul]
    have hx := hB x (by simp)
    have hxs := ih fun y hy ↦ hB y (by simp [hy])
    omega

private lemma length_encodeBinaryNat_flatMap (n : ℕ) :
    ((Computability.encodeBinaryNat n).map (fun b ↦ [true, b].length)).sum =
      2 * (encNat n).length := by
  rw [← encNat_eq_encodeBinaryNat]
  induction encNat n with
  | nil => simp
  | cons b bs _ => simp [List.map_cons, List.sum_cons]; omega

private lemma length_encList_nat_le_encodeBinaryNatList :
    ∀ xs : List ℕ, (encList encNat xs).length ≤ (Computability.encodeBinaryNatList xs).length
  | [] => by simp
  | x :: xs => by
    rw [encList_cons, Computability.encodeBinaryNatList_cons, List.length_append,
      List.length_append, List.length_append, length_frame, List.length_flatMap,
      length_encodeBinaryNat_flatMap]
    have ih := length_encList_nat_le_encodeBinaryNatList xs
    simp only [List.length_cons, List.length_nil]
    omega

private lemma compressedPolyAdjMatrix_fixed_point {P : Type*} [PartialOrder P] [Fintype P]
    [DecidableEq P] {S : Multiset ℕ} (hS : S ≠ 0) (hpos : ∀ x ∈ S, 0 < x)
    (hPS : maxChainCardMultiset P = S) (hPcard : Fintype.card P ≤ S.sup + S.card - 1)
    {M : Finset P} (hM : M ∈ maximalChains P) (hMcard : M.card = S.sup) :
    let L₀ := ∑ r ∈ Finset.Iic (3 * S.card - 1), (compressedPolyAdjMatrix M) ^ r
    L₀ = 1 + compressedPolyAdjMatrix M * L₀ := by
  classical
  dsimp only
  set A := compressedPolyAdjMatrix M
  set m := 3 * S.card - 1
  have hm1 : 1 ≤ S.card := Multiset.card_pos.mpr hS
  have hnil : A ^ (m + 1) = 0 :=
    compressedPolyAdjMatrix_pow_eq_zero_of_three_mul_card_sub_one_le hS hpos hPS hPcard hM hMcard
      (hPS ▸ show 3 * S.card - 1 ≤ m + 1 by omega)
  have hmul : A * (∑ r ∈ Finset.Iic m, A ^ r) = ∑ r ∈ Finset.Iic m, A ^ (r + 1) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun r _ ↦ (pow_succ' A r).symm
  have hshift :
      (1 : Matrix (CompressedVertex M) (CompressedVertex M) (Polynomial ℕ)) +
        ∑ r ∈ Finset.Iic m, A ^ (r + 1) =
      ∑ r ∈ Finset.Iic (m + 1), A ^ r := by
    have hIic : Finset.Iic (m + 1) = insert 0 ((Finset.Iic m).image (· + 1)) := by
      ext r
      simp only [Finset.mem_Iic, Finset.mem_insert, Finset.mem_image]
      constructor
      · intro hr
        cases r with
        | zero => exact Or.inl rfl
        | succ r => exact Or.inr ⟨r, by omega, rfl⟩
      · rintro (rfl | ⟨r, hr, rfl⟩) <;> omega
    rw [hIic, Finset.sum_insert (by simp), pow_zero,
      Finset.sum_image (fun _ _ _ _ h ↦ by omega)]
  have hsplit : ∑ r ∈ Finset.Iic (m + 1), A ^ r = (∑ r ∈ Finset.Iic m, A ^ r) + A ^ (m + 1) := by
    have hIic : Finset.Iic (m + 1) = insert (m + 1) (Finset.Iic m) := by
      ext r; simp only [Finset.mem_Iic, Finset.mem_insert]; omega
    rw [hIic, Finset.sum_insert (by simp), add_comm]
  rw [hmul, hshift, hsplit, hnil, add_zero]

private lemma spine_nonSpine_partition_card {P : Type*} [PartialOrder P] [Fintype P]
    [DecidableRel ((· < ·) : P → P → Prop)]
    {M : Finset P} {s : ℕ} (e_sp : Fin s ≃o ↥(compressedSpine M))
    (hs1 : 1 ≤ s) :
    (∑ i : Fin (s - 1),
      (M.filter fun z ↦
        (e_sp ⟨i.1, Nat.lt_of_lt_of_le i.isLt (Nat.sub_le s 1)⟩).1 < z ∧
          z < (e_sp ⟨i.1 + 1, Nat.add_lt_of_lt_sub i.isLt⟩).1).card) ≤
      M.card - (compressedSpine M).card := by
  classical
  set f : Fin (s - 1) → Finset P := fun i ↦
    M.filter fun z ↦
      (e_sp ⟨i.1, Nat.lt_of_lt_of_le i.isLt (Nat.sub_le s 1)⟩).1 < z ∧
        z < (e_sp ⟨i.1 + 1, Nat.add_lt_of_lt_sub i.isLt⟩).1
  have hsub : (Finset.univ.biUnion f) ⊆ M \ compressedSpine M := by
    intro z hz
    rw [Finset.mem_biUnion] at hz
    obtain ⟨i, _, hzi⟩ := hz
    obtain ⟨hzM, hzl, hzr⟩ := Finset.mem_filter.mp hzi
    refine Finset.mem_sdiff.mpr ⟨hzM, fun hzsp ↦ ?_⟩
    set r := e_sp.symm ⟨z, hzsp⟩
    have hr1 : (⟨i.1, by omega⟩ : Fin s) < r := by
      rw [← e_sp.lt_iff_lt, e_sp.apply_symm_apply]; exact hzl
    have hr2 : r < (⟨i.1 + 1, by omega⟩ : Fin s) := by
      rw [← e_sp.lt_iff_lt, e_sp.apply_symm_apply]; exact hzr
    change i.1 < r.1 at hr1
    change r.1 < i.1 + 1 at hr2
    omega
  have hsum : (∑ i : Fin (s - 1), (f i).card) = (Finset.univ.biUnion f).card := by
    refine (Finset.card_biUnion fun i _ j _ hij ↦ ?_).symm
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro z hzi hzj
    obtain ⟨_, hzi1, hzi2⟩ := Finset.mem_filter.mp hzi
    obtain ⟨_, hzj1, hzj2⟩ := Finset.mem_filter.mp hzj
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with hlt | hlt
    · have hle : e_sp ⟨i.1 + 1, by omega⟩ ≤ e_sp ⟨j.1, by omega⟩ :=
        e_sp.monotone (Fin.mk_le_mk.mpr hlt)
      exact lt_asymm (lt_of_lt_of_le hzi2 hle) hzj1
    · have hle : e_sp ⟨j.1 + 1, by omega⟩ ≤ e_sp ⟨i.1, by omega⟩ :=
        e_sp.monotone (Fin.mk_le_mk.mpr hlt)
      exact lt_asymm (lt_of_lt_of_le hzj2 hle) hzi1
  have hdiff : (M \ compressedSpine M).card = M.card - (compressedSpine M).card :=
    Finset.card_sdiff_of_subset (compressedSpine_subset M)
  have hle_diff := Finset.card_le_card hsub
  rw [← hsum] at hle_diff
  exact hle_diff.trans_eq hdiff

private lemma finite_chain_exists_least {P : Type*} [PartialOrder P]
    (B : Finset P) (hBne : B.Nonempty) (hBch : IsChain (· ≤ ·) (B : Set P)) :
    ∃ z ∈ B, ∀ w ∈ B, z ≤ w := by
  classical
  let _ : LinearOrder B :=
    { (inferInstance : PartialOrder B) with
      le_total := fun a b ↦ hBch.total a.2 b.2
      toDecidableLE := Classical.decRel _
      toDecidableEq := Classical.decEq _
      toDecidableLT := Classical.decRel _ }
  have hne : (Finset.univ : Finset B).Nonempty :=
    ⟨⟨hBne.choose, hBne.choose_spec⟩, Finset.mem_univ _⟩
  let z := Finset.univ.min' hne
  exact ⟨z.1, z.2, fun w hw ↦ Finset.univ.min'_le (⟨w, hw⟩ : B) (Finset.mem_univ _)⟩

private lemma finite_chain_exists_greatest {P : Type*} [PartialOrder P]
    (B : Finset P) (hBne : B.Nonempty) (hBch : IsChain (· ≤ ·) (B : Set P)) :
    ∃ z ∈ B, ∀ w ∈ B, w ≤ z := by
  classical
  let _ : LinearOrder B :=
    { (inferInstance : PartialOrder B) with
      le_total := fun a b ↦ hBch.total a.2 b.2
      toDecidableLE := Classical.decRel _
      toDecidableEq := Classical.decEq _
      toDecidableLT := Classical.decRel _ }
  have hne : (Finset.univ : Finset B).Nonempty :=
    ⟨⟨hBne.choose, hBne.choose_spec⟩, Finset.mem_univ _⟩
  let z := Finset.univ.max' hne
  exact ⟨z.1, z.2, fun w hw ↦ Finset.univ.le_max' (⟨w, hw⟩ : B) (Finset.mem_univ _)⟩

private theorem verifyValidation_complete_nontriv (t : ℕ) (as : List ℕ)
    (has_len : 1 ≤ as.length) (has_pos : ∀ a ∈ as, 1 ≤ a) (ht : 1 ≤ t)
    (P : Type) [PartialOrder P] [Fintype P] (hPcard : Fintype.card P ≤ t)
    (hPms : maxChainCardMultiset P = Multiset.ofList as)
    (hnot : ¬ ((Multiset.ofList as).sup + as.length ≤ t + 1)) :
    ∃ w : ValidationWitness,
      verifyValidation (t :: as, w) = true ∧
        (encValidationWitness w).length ≤
          (Polynomial.C 300 * (Polynomial.X + 1) ^ 4).eval (encList encNat (t :: as)).length := by
  classical
  set S : Multiset ℕ := Multiset.ofList as
  have hS : S ≠ 0 := Multiset.card_pos.mp (by simpa [S] using Nat.succ_le_iff.mp has_len)
  have hposS : ∀ x ∈ S, 0 < x := fun x hx ↦ has_pos x (Multiset.mem_coe.mp hx)
  have hS_sup_mem : S.sup ∈ S := sup_mem_of_ne_zero hS
  have hm_pos : 0 < S.sup := hposS S.sup hS_sup_mem
  have hcardS : S.card = as.length := Multiset.coe_card as
  have hPcard_bound : Fintype.card P ≤ S.sup + S.card - 1 := by
    have : S.sup + S.card ≤ t + 1 → False := by simpa [S] using hnot
    omega
  obtain ⟨M, hM, hMcard⟩ := exists_mem_maximalChains_card_eq_sup (P := P)
  rw [hPms] at hMcard
  have hMne : M.Nonempty := Finset.card_pos.mp (hMcard ▸ hm_pos)
  let _ : Nonempty P := ⟨hMne.choose⟩
  obtain ⟨⟨y₀, hy₀, hy₀_min⟩, ⟨y₁, hy₁, hy₁_max⟩⟩ :=
    exists_isLeast_and_isGreatest_of_mem_maximalChains hM
  have hy₀_sp : y₀ ∈ compressedSpine M := mem_compressedSpine_iff.mpr ⟨hy₀.1, .inl hy₀⟩
  have hy₁_sp : y₁ ∈ compressedSpine M := mem_compressedSpine_iff.mpr ⟨hy₁.1, .inr (.inl hy₁)⟩
  set k := Fintype.card (CompressedVertex M)
  let idx : CompressedVertex M ≃ Fin k := Fintype.equivFin (CompressedVertex M)
  have hk1 : 1 ≤ k := by
    have : Nonempty (CompressedVertex M) := ⟨⟨y₀, Finset.mem_union_left _ hy₀_sp⟩⟩
    exact Fintype.card_pos
  have hk3 : k ≤ 3 * as.length - 1 := by
    have hle := card_compressedSpine_union_compl_le hS hposS hPms hPcard_bound hM hMcard
    rw [hPms, hcardS] at hle
    dsimp only [k]
    rw [Fintype.card_coe]
    convert hle
  let adjBits : List Bool := (List.finRange (k * k)).map fun p ↦
    decide (idx.symm ⟨p.1 / k, Nat.div_lt_of_lt_mul p.2⟩ ≤
      idx.symm ⟨p.1 % k, Nat.mod_lt p.1 (by omega)⟩)
  have hadj_get : ∀ {u v : ℕ} (hu : u < k) (hv : v < k),
      witLe k adjBits u v = decide (idx.symm ⟨u, hu⟩ ≤ idx.symm ⟨v, hv⟩) := by
    intro u v hu hv
    have hidx : u * k + v < k * k := by nlinarith
    have hlen : u * k + v < adjBits.length := by simp [adjBits, hidx]
    rw [witLe_eq, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlen, Option.getD_some]
    simp only [adjBits, List.getElem_map, List.getElem_finRange]
    have hdiv : (u * k + v) / k = u := by
      rw [Nat.mul_comm u k, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hv, add_zero]
    have hmod : (u * k + v) % k = v := by
      rw [Nat.add_comm (u * k) v, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hv]
    rw [Bool.eq_iff_iff, decide_eq_true_eq, decide_eq_true_eq]
    exact iff_of_eq
      (congrArg₂ (· ≤ ·) (congrArg idx.symm (Fin.ext hdiv)) (congrArg idx.symm (Fin.ext hmod)))
  have hchain_M : IsChain (· ≤ ·) (M : Set P) := isChain_of_mem_maximalChains hM
  let _ : LinearOrder ↥(compressedSpine M) :=
    { (inferInstance : PartialOrder ↥(compressedSpine M)) with
      le_total := fun a b ↦ hchain_M.total (compressedSpine_subset M a.2)
        (compressedSpine_subset M b.2)
      toDecidableLE := Classical.decRel _
      toDecidableEq := Classical.decEq _
      toDecidableLT := Classical.decRel _ }
  set s_len := (compressedSpine M).card
  have hs1 : 1 ≤ s_len := Finset.card_pos.mpr ⟨y₀, hy₀_sp⟩
  have hsp_card : (Finset.univ : Finset ↥(compressedSpine M)).card = s_len := by
    rw [Finset.card_univ, Fintype.card_coe]
  let e_raw := (Finset.univ : Finset ↥(compressedSpine M)).orderIsoOfFin hsp_card
  let e_sp : Fin s_len ≃o ↥(compressedSpine M) :=
    { toFun := fun i ↦ (e_raw i).1
      invFun := fun x ↦ e_raw.symm ⟨x, Finset.mem_univ x⟩
      left_inv := fun i ↦ e_raw.symm_apply_apply i
      right_inv := fun x ↦ congrArg Subtype.val (e_raw.apply_symm_apply ⟨x, Finset.mem_univ x⟩)
      map_rel_iff' := fun {_ _} ↦ e_raw.map_rel_iff }
  have he_sp_zero : e_sp ⟨0, by omega⟩ = ⟨y₀, hy₀_sp⟩ := by
    refine le_antisymm ?_ (hy₀.2 (compressedSpine_subset M (e_sp ⟨0, by omega⟩).2))
    have h0 : (⟨0, by omega⟩ : Fin s_len) ≤ e_sp.symm ⟨y₀, hy₀_sp⟩ :=
      Fin.mk_le_mk.mpr (Nat.zero_le _)
    have h1 := e_sp.monotone h0
    rwa [e_sp.apply_symm_apply] at h1
  have he_sp_last : e_sp ⟨s_len - 1, by omega⟩ = ⟨y₁, hy₁_sp⟩ := by
    refine le_antisymm (hy₁.2 (compressedSpine_subset M (e_sp ⟨s_len - 1, by omega⟩).2)) ?_
    have h0 : e_sp.symm ⟨y₁, hy₁_sp⟩ ≤ (⟨s_len - 1, by omega⟩ : Fin s_len) := by
      exact Nat.le_sub_one_of_lt (e_sp.symm ⟨y₁, hy₁_sp⟩).isLt
    have h1 := e_sp.monotone h0
    rwa [e_sp.apply_symm_apply] at h1
  let spV (i : Fin s_len) : CompressedVertex M :=
    ⟨(e_sp i).1, Finset.mem_union_left _ (e_sp i).2⟩
  let spList : List ℕ := (List.finRange s_len).map fun i ↦ (idx (spV i)).1
  have hsp_len : spList.length = s_len := by simp [spList]
  have hsp_get : ∀ {i : ℕ} (hi : i < s_len),
      spList.getD i 0 = (idx (spV ⟨i, hi⟩)).1 := fun {i} hi ↦ by
    have hlen : i < spList.length := by rw [hsp_len]; exact hi
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlen, Option.getD_some]
    simp [spList]
  have hsp_lt_k : ∀ u ∈ spList, u < k := by
    intro u hu
    simp only [spList, List.mem_map, List.mem_finRange] at hu
    rcases hu with ⟨i, _, rfl⟩
    exact (idx (spV i)).isLt
  have hsp_inj : ∀ i < spList.length - 1, ∀ j < spList.length - 1,
      spList.getD i 0 = spList.getD j 0 → i = j := by
    intro i hi j hj heq
    rw [hsp_len] at hi hj
    rw [hsp_get (by omega), hsp_get (by omega)] at heq
    have hV : spV ⟨i, by omega⟩ = spV ⟨j, by omega⟩ := idx.injective (Fin.ext heq)
    have hE : e_sp ⟨i, by omega⟩ = e_sp ⟨j, by omega⟩ :=
      Subtype.ext (congrArg (Subtype.val : CompressedVertex M → P) hV)
    exact congrArg Fin.val (e_sp.injective hE)
  let weights : List ℕ := (List.finRange (s_len - 1)).map fun i ↦
    compressedEdgeWeight M (e_sp ⟨i.1, by omega⟩).1 (e_sp ⟨i.1 + 1, by omega⟩).1
  have hwt_len : weights.length = s_len - 1 := by simp [weights]
  have hwt_get : ∀ {i : ℕ} (hi : i < s_len - 1),
      weights.getD i 0 =
        compressedEdgeWeight M (e_sp ⟨i, by omega⟩).1 (e_sp ⟨i + 1, by omega⟩).1 :=
    fun {i} hi ↦ by
      have hlen : i < weights.length := by rw [hwt_len]; exact hi
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlen, Option.getD_some]
      simp [weights]
  have hstep_adj : ∀ {i : ℕ} (hi : i < s_len - 1),
      (compressedStepDigraph M).Adj (spV ⟨i, by omega⟩) (spV ⟨i + 1, by omega⟩) := by
    intro i hi
    refine (compressedStepDigraph_adj M _ _).mpr
      (.inr ⟨(e_sp ⟨i, by omega⟩).2, (e_sp ⟨i + 1, by omega⟩).2, ?_, ?_⟩)
    · exact e_sp.strictMono (Fin.mk_lt_mk.mpr (Nat.lt_succ_self i))
    · rintro z hz ⟨hz1, hz2⟩
      have h1 : (⟨i, by omega⟩ : Fin s_len) < e_sp.symm ⟨z, hz⟩ := by
        rw [← e_sp.lt_iff_lt, e_sp.apply_symm_apply]; exact hz1
      have h2 : e_sp.symm ⟨z, hz⟩ < (⟨i + 1, by omega⟩ : Fin s_len) := by
        rw [← e_sp.lt_iff_lt, e_sp.apply_symm_apply]; exact hz2
      change i < (e_sp.symm ⟨z, hz⟩).1 at h1
      change (e_sp.symm ⟨z, hz⟩).1 < i + 1 at h2
      omega
  have hwt_bounds : ∀ wt ∈ weights, 1 ≤ wt ∧ wt ≤ S.sup := by
    intro wt hwt
    simp only [weights, List.mem_map, List.mem_finRange] at hwt
    rcases hwt with ⟨i, _, rfl⟩
    have hadj := hstep_adj i.isLt
    exact ⟨(compressedEdgeWeight_bounds_of_step_adj hMne hadj).1,
      compressedEdgeWeight_le_sup_of_step_adj hS hposS hMcard hadj⟩
  have hwt_eq_add : ∀ i : Fin (s_len - 1),
      compressedEdgeWeight M (e_sp ⟨i.1, by omega⟩).1 (e_sp ⟨i.1 + 1, by omega⟩).1 =
        1 + (M.filter fun z ↦
          (e_sp ⟨i.1, by omega⟩).1 < z ∧ z < (e_sp ⟨i.1 + 1, by omega⟩).1).card := by
    intro i
    set uP := (e_sp ⟨i.1, by omega⟩).1
    set vP := (e_sp ⟨i.1 + 1, by omega⟩).1
    have hlt : uP < vP := e_sp.strictMono (Fin.mk_lt_mk.mpr (Nat.lt_succ_self i.1))
    by_cases hcov : uP ⋖ vP
    · rw [compressedEdgeWeight_of_covBy M hcov]
      have hemp : (M.filter fun z ↦ uP < z ∧ z < vP) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro z _ hz
        exact hcov.2 hz.1 hz.2
      rw [hemp, Finset.card_empty, add_zero]
    · convert compressedEdgeWeight_of_not_covBy M (e_sp _).2 (e_sp _).2 hlt hcov
  have hcard_sum : k + weights.sum ≤ t + weights.length := by
    have hk_eq : k = (compressedSpine M).card + (Finset.univ \ M).card := by
      have hdisj : Disjoint (compressedSpine M) (Finset.univ \ M) :=
        Finset.disjoint_left.mpr fun x hx1 hx2 ↦
          (Finset.mem_sdiff.mp hx2).2 (compressedSpine_subset M hx1)
      dsimp only [k]
      rw [Fintype.card_coe]
      convert Finset.card_union_of_disjoint hdisj
    have hP_eq : Fintype.card P = M.card + (Finset.univ \ M).card := by
      have h := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ M)
      rw [Finset.card_univ] at h
      omega
    have hwt_sum_eq : weights.sum =
        ∑ i : Fin (s_len - 1),
          compressedEdgeWeight M (e_sp ⟨i.1, by omega⟩).1 (e_sp ⟨i.1 + 1, by omega⟩).1 :=
      (Fin.sum_univ_def fun i : Fin (s_len - 1) ↦
        compressedEdgeWeight M (e_sp ⟨i.1, by omega⟩).1 (e_sp ⟨i.1 + 1, by omega⟩).1).symm
    have hpart := spine_nonSpine_partition_card e_sp hs1
    rw [hwt_sum_eq]
    simp_rw [hwt_eq_add, Finset.sum_add_distrib, Finset.sum_const, Finset.card_fin, smul_eq_mul,
      mul_one, hwt_len]
    have hsp_le_M : (compressedSpine M).card ≤ M.card :=
      Finset.card_le_card (compressedSpine_subset M)
    have hpart' : (∑ i : Fin (s_len - 1),
        (M.filter fun z ↦ (e_sp ⟨i.1, by omega⟩).1 < z ∧
          z < (e_sp ⟨i.1 + 1, by omega⟩).1).card) ≤ M.card - (compressedSpine M).card := by
      convert hpart
    omega
  have hmin_iff : ∀ {u : ℕ} (hu : u < k),
      witIsMin k adjBits u = true ↔ Minimal ⊤ (idx.symm ⟨u, hu⟩) := by
    intro u hu
    rw [witIsMin_iff]
    constructor
    · intro h
      refine ⟨trivial, fun z _ hzu ↦ ?_⟩
      by_contra hnot_le
      have hne : idx z ≠ ⟨u, hu⟩ := fun heq ↦ by
        have hz : z = idx.symm ⟨u, hu⟩ := by
          rw [← heq, idx.symm_apply_apply]
        exact hnot_le (le_of_eq hz.symm)
      have hlt : (idx z).1 ≠ u := fun h' ↦ hne (Fin.ext h')
      have hwit : witLe k adjBits (idx z).1 u = true := by
        rw [hadj_get (idx z).isLt hu, decide_eq_true_eq, idx.symm_apply_apply]
        exact hzu
      exact h (idx z).1 (idx z).isLt ⟨hwit, hlt⟩
    · intro hmin z hz ⟨hwit, hne⟩
      rw [hadj_get hz hu, decide_eq_true_eq] at hwit
      have hle : idx.symm ⟨u, hu⟩ ≤ idx.symm ⟨z, hz⟩ := hmin.le_of_le trivial hwit
      have heq : idx.symm ⟨z, hz⟩ = idx.symm ⟨u, hu⟩ := le_antisymm hwit hle
      exact hne (congrArg Fin.val (idx.symm.injective heq))
  have hmax_iff : ∀ {v : ℕ} (hv : v < k),
      witIsMax k adjBits v = true ↔ Maximal ⊤ (idx.symm ⟨v, hv⟩) := by
    intro v hv
    rw [witIsMax_iff]
    constructor
    · intro h
      refine ⟨trivial, fun z _ hvz ↦ ?_⟩
      by_contra hnot_le
      have hne : ⟨v, hv⟩ ≠ idx z := fun heq ↦ by
        have hz : idx.symm ⟨v, hv⟩ = z := by rw [heq, idx.symm_apply_apply]
        exact hnot_le (le_of_eq hz.symm)
      have hlt : v ≠ (idx z).1 := fun h' ↦ hne (Fin.ext h')
      have hwit : witLe k adjBits v (idx z).1 = true := by
        rw [hadj_get hv (idx z).isLt, decide_eq_true_eq, idx.symm_apply_apply]
        exact hvz
      exact h (idx z).1 (idx z).isLt ⟨hwit, hlt⟩
    · intro hmax z hz ⟨hwit, hne⟩
      rw [hadj_get hv hz, decide_eq_true_eq] at hwit
      have hle : idx.symm ⟨z, hz⟩ ≤ idx.symm ⟨v, hv⟩ := hmax.le_of_ge trivial hwit
      have heq : idx.symm ⟨v, hv⟩ = idx.symm ⟨z, hz⟩ := le_antisymm hwit hle
      exact hne (congrArg Fin.val (idx.symm.injective heq))
  have hsp_min : witIsMin k adjBits (spList.getD 0 0) = true := by
    rw [hsp_get (by omega)]
    have hlt := (idx (spV ⟨0, by omega⟩)).isLt
    rw [hmin_iff hlt]
    have hsub :
        idx.symm ⟨(idx (spV ⟨0, by omega⟩)).1, hlt⟩ = ⟨y₀, Finset.mem_union_left _ hy₀_sp⟩ := by
      have : spV ⟨0, by omega⟩ = ⟨y₀, Finset.mem_union_left _ hy₀_sp⟩ := by
        dsimp only [spV]; rw [he_sp_zero]
      rw [← this]; exact idx.symm_apply_apply _
    rw [hsub, minimal_compressedVertex_iff hM]
    exact hy₀_min
  have hsp_max : witIsMax k adjBits (spList.getD (spList.length - 1) 0) = true := by
    rw [hsp_len, hsp_get (by omega)]
    have hlt := (idx (spV ⟨s_len - 1, by omega⟩)).isLt
    rw [hmax_iff hlt]
    have hsub : idx.symm ⟨(idx (spV ⟨s_len - 1, by omega⟩)).1, hlt⟩ =
        ⟨y₁, Finset.mem_union_left _ hy₁_sp⟩ := by
      have : spV ⟨s_len - 1, by omega⟩ = ⟨y₁, Finset.mem_union_left _ hy₁_sp⟩ := by
        dsimp only [spV]; rw [he_sp_last]
      rw [← this]; exact idx.symm_apply_apply _
    rw [hsub, maximal_compressedVertex_iff hM]
    exact hy₁_max
  have hsteps_ok : ∀ i < spList.length - 1,
      let u := spList.getD i 0
      let v := spList.getD (i + 1) 0
      let wt := weights.getD i 0
      witLe k adjBits u v = true ∧ u ≠ v ∧
        (2 ≤ wt ∨ ∀ z < k, ¬ (witLe k adjBits u z = true ∧ u ≠ z ∧
          witLe k adjBits z v = true ∧ z ≠ v)) := by
    intro i hi
    rw [hsp_len] at hi
    dsimp only
    rw [hsp_get (by omega), hsp_get (by omega), hwt_get hi]
    set u' := spV ⟨i, by omega⟩
    set v' := spV ⟨i + 1, by omega⟩
    have hu_lt : (idx u').1 < k := (idx u').isLt
    have hv_lt : (idx v').1 < k := (idx v').isLt
    have huv_lt : u'.1 < v'.1 := e_sp.strictMono (Fin.mk_lt_mk.mpr (Nat.lt_succ_self i))
    have hle_uv : witLe k adjBits (idx u').1 (idx v').1 = true := by
      rw [hadj_get hu_lt hv_lt, decide_eq_true_eq, idx.symm_apply_apply, idx.symm_apply_apply]
      exact huv_lt.le
    have hne_uv : (idx u').1 ≠ (idx v').1 := fun heq ↦ by
      have : u' = v' := idx.injective (Fin.ext heq)
      exact huv_lt.ne (congrArg Subtype.val this)
    refine ⟨hle_uv, hne_uv, ?_⟩
    by_cases hcov : u'.1 ⋖ v'.1
    · refine Or.inr fun z hz ⟨h1, h2, h3, h4⟩ ↦ ?_
      rw [hadj_get hu_lt hz, decide_eq_true_eq, idx.symm_apply_apply] at h1
      rw [hadj_get hz hv_lt, decide_eq_true_eq, idx.symm_apply_apply] at h3
      have hne1 : u' ≠ idx.symm ⟨z, hz⟩ := fun h ↦ h2 (by
        have := congrArg (fun x ↦ (idx x).1) h
        simpa [u'] using this)
      have hne2 : idx.symm ⟨z, hz⟩ ≠ v' := fun h ↦ h4 (by
        have := congrArg (fun x ↦ (idx x).1) h
        simpa [v'] using this)
      exact hcov.2 (lt_of_le_of_ne h1 (fun h ↦ hne1 (Subtype.ext h)))
        (lt_of_le_of_ne h3 (fun h ↦ hne2 (Subtype.ext h)))
    · refine Or.inl ?_
      rw [compressedEdgeWeight_of_not_covBy M (e_sp _).2 (e_sp _).2 huv_lt hcov]
      have hex : ∃ z₀ : P, u'.1 < z₀ ∧ z₀ < v'.1 := by
        by_contra hnone
        push Not at hnone
        exact hcov ⟨huv_lt, fun c hc1 hc2 ↦ (hnone c hc1) hc2⟩
      obtain ⟨z₀, hz1, hz2⟩ := hex
      set B : Finset P := M.filter fun z ↦ u'.1 < z ∧ z < v'.1
      have hBne : B.Nonempty := by
        by_contra hBemp
        rw [Finset.not_nonempty_iff_eq_empty] at hBemp
        have hz₀_chain : IsChain (· ≤ ·) (insert z₀ (M : Set P)) := by
          refine hchain_M.insert fun w hw _ ↦ ?_
          rcases hchain_M.total hw (compressedSpine_subset M (e_sp ⟨i, by omega⟩).2) with
            hle_wu | hle_uw
          · exact Or.inr (hle_wu.trans hz1.le)
          · rcases hchain_M.total hw (compressedSpine_subset M (e_sp ⟨i + 1, by omega⟩).2) with
              hle_wv | hle_vw
            · rcases eq_or_lt_of_le hle_uw with rfl | hlt_uw
              · exact Or.inr hz1.le
              · rcases eq_or_lt_of_le hle_wv with rfl | hlt_wv
                · exact Or.inl hz2.le
                · exfalso
                  have hwB : w ∈ B := Finset.mem_filter.mpr ⟨hw, hlt_uw, hlt_wv⟩
                  simp [hBemp] at hwB
            · exact Or.inl (hz2.le.trans hle_vw)
        have hz₀M : z₀ ∈ M := by
          have hmem : z₀ ∈ (M : Set P) := by
            rw [(mem_maximalChains_iff.mp hM).2 hz₀_chain (Set.subset_insert z₀ _)]
            exact Set.mem_insert z₀ _
          exact hmem
        have hz₀B : z₀ ∈ B := Finset.mem_filter.mpr ⟨hz₀M, hz1, hz2⟩
        simp [hBemp] at hz₀B
      have hB1 : 1 ≤ B.card := Finset.card_pos.mpr hBne
      have hB_eq : B.card =
          (let _ := Classical.propDecidable; M.filter fun z ↦ u'.1 < z ∧ z < v'.1).card :=
        congrArg Finset.card (by ext z; simp [B])
      rw [← hB_eq]
      omega
  set L₀ : Matrix (CompressedVertex M) (CompressedVertex M) (Polynomial ℕ) :=
    ∑ r ∈ Finset.Iic (3 * as.length - 1), compressedPolyAdjMatrix M ^ r
  have hcert := compressedValidationCertificate_sparse_bounds hS hposS hPms hPcard_bound hM hMcard
  have hL₀_sup : ∀ u' v' : CompressedVertex M,
      (L₀ u' v').support.card ≤ as.length ∧
      (∀ d ∈ (L₀ u' v').support, d < S.sup) ∧
      (∀ d : ℕ, (L₀ u' v').coeff d ≤ as.length) := by
    intro u' v'
    have h := hcert.2.2 u' v'
    refine ⟨by simpa [L₀, S] using h.1, fun d hd ↦ ?_, fun d ↦ ?_⟩
    · exact h.2.2.1 d (by simpa [L₀, S] using hd)
    · exact (h.2.2.2 d).trans_eq (by simp [S])
  let polyEntry : CompressedVertex M → CompressedVertex M → List (ℕ × ℕ) := fun u' v' ↦
    ((L₀ u' v').support.sort (· ≤ ·)).map fun d ↦ (d, (L₀ u' v').coeff d)
  have hpolyEntry_eval : ∀ u' v' : CompressedVertex M,
      sparseListToPoly (polyEntry u' v') = L₀ u' v' := by
    intro u' v'
    rw [sparseListToPoly_eq_sum]
    dsimp only [polyEntry]
    rw [List.map_map, Function.comp_def]
    dsimp only
    have hsum_nodup : ∀ (l : List ℕ) (hl : l.Nodup) (g : ℕ → Polynomial ℕ),
        (l.map g).sum = ∑ d ∈ l.toFinset, g d := fun l hl g ↦ by
      induction l with
      | nil => simp
      | cons a t ih =>
        rw [List.nodup_cons] at hl
        rw [List.map_cons, List.sum_cons, List.toFinset_cons,
          Finset.sum_insert (by simp [hl.1]), ih hl.2]
    rw [hsum_nodup _ (Finset.sort_nodup _ _)]
    have htf : ((L₀ u' v').support.sort (· ≤ ·)).toFinset = (L₀ u' v').support := by
      ext; simp
    rw [htf]
    exact Polynomial.sum_monomial_eq (L₀ u' v')
  let polyTable : List (List (ℕ × ℕ)) :=
    (List.finRange (k * k)).map fun p ↦
      polyEntry (idx.symm ⟨p.1 / k, Nat.div_lt_of_lt_mul p.2⟩)
        (idx.symm ⟨p.1 % k, Nat.mod_lt p.1 (by omega)⟩)
  have hpt_len : polyTable.length = k * k := by simp [polyTable]
  have hpt_get : ∀ {u v : ℕ} (hu : u < k) (hv : v < k),
      polyTable.getD (u * k + v) [] = polyEntry (idx.symm ⟨u, hu⟩) (idx.symm ⟨v, hv⟩) := by
    intro u v hu hv
    have hidx : u * k + v < k * k := by nlinarith
    have hlen : u * k + v < polyTable.length := by rw [hpt_len]; exact hidx
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlen, Option.getD_some]
    simp only [polyTable, List.getElem_map, List.getElem_finRange]
    have hdiv : (u * k + v) / k = u := by
      rw [Nat.mul_comm u k, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hv, add_zero]
    have hmod : (u * k + v) % k = v := by
      rw [Nat.add_comm (u * k) v, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hv]
    exact congrArg₂ polyEntry (congrArg idx.symm (Fin.ext hdiv)) (congrArg idx.symm (Fin.ext hmod))
  have hpt_wf : ∀ p ∈ polyTable, p.length ≤ as.length ∧
      (∀ dc ∈ p, dc.1 < S.sup ∧ 1 ≤ dc.2 ∧ dc.2 ≤ as.length) ∧
      ∀ i < p.length - 1, (p.getD i (0, 0)).1 < (p.getD (i + 1) (0, 0)).1 := by
    intro p hp
    simp only [polyTable, List.mem_map, List.mem_finRange] at hp
    rcases hp with ⟨q, _, rfl⟩
    set u' := idx.symm ⟨q.1 / k, Nat.div_lt_of_lt_mul q.2⟩
    set v' := idx.symm ⟨q.1 % k, Nat.mod_lt q.1 (by omega)⟩
    have hL := hL₀_sup u' v'
    refine ⟨?_, ?_, ?_⟩
    · simp only [polyEntry, List.length_map, Finset.length_sort]; exact hL.1
    · intro dc hdc
      simp only [polyEntry, List.mem_map, Finset.mem_sort] at hdc
      rcases hdc with ⟨d, hd, rfl⟩
      have hnz : (L₀ u' v').coeff d ≠ 0 := Polynomial.mem_support_iff.mp hd
      exact ⟨hL.2.1 d hd, Nat.pos_of_ne_zero hnz, hL.2.2 d⟩
    · intro i hi
      simp only [polyEntry, List.length_map, Finset.length_sort] at hi
      have hlen1 : i < (polyEntry u' v').length := by
        simp only [polyEntry, List.length_map, Finset.length_sort]; omega
      have hlen2 : i + 1 < (polyEntry u' v').length := by
        simp only [polyEntry, List.length_map, Finset.length_sort]; omega
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlen1, Option.getD_some,
        List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlen2, Option.getD_some]
      simp only [polyEntry, List.getElem_map]
      have hpw := List.pairwise_iff_getElem.mp (Finset.pairwise_sort (L₀ u' v').support (· ≤ ·))
      have hnd := List.nodup_iff_injective_getElem.mp
        (Finset.sort_nodup (L₀ u' v').support (· ≤ ·))
      have hle := hpw i (i + 1) (by rw [Finset.length_sort]; omega)
        (by rw [Finset.length_sort]; omega) (Nat.lt_succ_self i)
      refine lt_of_le_of_ne hle fun heq ↦ ?_
      have hidx_eq := congrArg Fin.val
        (@hnd ⟨i, by rw [Finset.length_sort]; omega⟩
          ⟨i + 1, by rw [Finset.length_sort]; omega⟩ heq)
      dsimp only at hidx_eq
      omega
  have hEdge_iff : ∀ {u v : ℕ} (hu : u < k) (hv : v < k),
      witHasEdge k adjBits spList u v = true ↔
        (compressedStepDigraph M).Adj (idx.symm ⟨u, hu⟩) (idx.symm ⟨v, hv⟩) := by
    intro u v hu hv
    rw [witHasEdge_iff]
    set u' := idx.symm ⟨u, hu⟩
    set v' := idx.symm ⟨v, hv⟩
    constructor
    · rintro (⟨i, hi, hu_sp, hv_sp⟩ | ⟨hle, hne, hno⟩)
      · rw [hsp_len] at hi
        have hi_s : i < s_len := Nat.lt_of_lt_of_le hi (Nat.sub_le s_len 1)
        have hi1_s : i + 1 < s_len := Nat.add_lt_of_lt_sub hi
        have hu_eq : u' = spV ⟨i, hi_s⟩ := by
          apply idx.injective; apply Fin.ext
          have hu1 : (idx u').1 = u := by simp [u']
          rw [hu1, ← hu_sp, hsp_get hi_s]
        have hv_eq : v' = spV ⟨i + 1, hi1_s⟩ := by
          apply idx.injective; apply Fin.ext
          have hv1 : (idx v').1 = v := by simp [v']
          rw [hv1, ← hv_sp, hsp_get hi1_s]
        rw [hu_eq, hv_eq]
        exact hstep_adj hi
      · rw [hadj_get hu hv, decide_eq_true_eq] at hle
        have hlt_uv : u'.1 < v'.1 := lt_of_le_of_ne hle fun h ↦
          hne (congrArg Fin.val (idx.symm.injective (Subtype.ext h)))
        have hnoV : ∀ z' : CompressedVertex M, ¬ (u'.1 < z'.1 ∧ z'.1 < v'.1) := by
          intro z' ⟨hz1, hz2⟩
          have hz_lt := (idx z').isLt
          have hz_le1 : witLe k adjBits u (idx z').1 = true := by
            rw [hadj_get hu hz_lt, decide_eq_true_eq, idx.symm_apply_apply]; exact hz1.le
          have hz_le2 : witLe k adjBits (idx z').1 v = true := by
            rw [hadj_get hz_lt hv, decide_eq_true_eq, idx.symm_apply_apply]; exact hz2.le
          have hne1 : u ≠ (idx z').1 := fun h ↦ hz1.ne (by
            have h' := congrArg (fun x : Fin k ↦ (idx.symm x).1)
              (Fin.ext h : (⟨u, hu⟩ : Fin k) = idx z')
            simpa [u'] using h')
          have hne2 : (idx z').1 ≠ v := fun h ↦ hz2.ne (by
            have h' := congrArg (fun x : Fin k ↦ (idx.symm x).1)
              (Fin.ext h : idx z' = (⟨v, hv⟩ : Fin k))
            simpa [v'] using h')
          exact hno (idx z').1 hz_lt ⟨hz_le1, hne1, hz_le2, hne2⟩
        by_cases hsp_both : u'.1 ∈ compressedSpine M ∧ v'.1 ∈ compressedSpine M
        · exact (compressedStepDigraph_adj M u' v').mpr (.inr ⟨hsp_both.1, hsp_both.2, hlt_uv,
            fun z hz ⟨h1, h2⟩ ↦ hnoV ⟨z, Finset.mem_union_left _ hz⟩ ⟨h1, h2⟩⟩)
        · refine (compressedStepDigraph_adj M u' v').mpr (.inl ⟨hlt_uv, fun c hc1 hc2 ↦ ?_⟩)
          by_cases hcM : c ∈ M
          · set B := M.filter fun z ↦ u'.1 < z ∧ z < v'.1
            have hBne : B.Nonempty := ⟨c, Finset.mem_filter.mpr ⟨hcM, hc1, hc2⟩⟩
            have hBchain : IsChain (· ≤ ·) (B : Set P) :=
              hchain_M.mono (Finset.filter_subset _ _)
            by_cases huM : u'.1 ∈ M
            · have hv_notM : v'.1 ∉ M := fun hvM ↦ by
                have hu_sp : u'.1 ∈ compressedSpine M := by
                  rcases Finset.mem_union.mp u'.2 with h1 | h2
                  · exact h1
                  · exact absurd huM (Finset.mem_sdiff.mp h2).2
                have hv_sp : v'.1 ∈ compressedSpine M := by
                  rcases Finset.mem_union.mp v'.2 with h1 | h2
                  · exact h1
                  · exact absurd hvM (Finset.mem_sdiff.mp h2).2
                exact hsp_both ⟨hu_sp, hv_sp⟩
              obtain ⟨z₂, hz₂_mem, hz₂_max⟩ := finite_chain_exists_greatest B hBne hBchain
              obtain ⟨hz₂M, hz₂_gt, hz₂_lt⟩ := Finset.mem_filter.mp hz₂_mem
              have hcov_z₂v : z₂ ⋖ v'.1 := by
                refine ⟨hz₂_lt, fun w hw1 hw2 ↦ ?_⟩
                by_cases hwM : w ∈ M
                · have hwB : w ∈ B := Finset.mem_filter.mpr ⟨hwM, hz₂_gt.trans hw1, hw2⟩
                  exact not_lt_of_ge (hz₂_max w hwB) hw1
                · exact hnoV ⟨w, Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,
                    hwM⟩)⟩ ⟨hz₂_gt.trans hw1, hw2⟩
              have hz₂_sp : z₂ ∈ compressedSpine M :=
                mem_compressedSpine_iff.mpr ⟨hz₂M, .inr (.inr ⟨v'.1,
                  Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hv_notM⟩, .inr hcov_z₂v⟩)⟩
              exact hnoV ⟨z₂, Finset.mem_union_left _ hz₂_sp⟩ ⟨hz₂_gt, hz₂_lt⟩
            · obtain ⟨z₁, hz₁_mem, hz₁_min⟩ := finite_chain_exists_least B hBne hBchain
              obtain ⟨hz₁M, hz₁_gt, hz₁_lt⟩ := Finset.mem_filter.mp hz₁_mem
              have hcov_uz₁ : u'.1 ⋖ z₁ := by
                refine ⟨hz₁_gt, fun w hw1 hw2 ↦ ?_⟩
                by_cases hwM : w ∈ M
                · have hwB : w ∈ B := Finset.mem_filter.mpr ⟨hwM, hw1, hw2.trans hz₁_lt⟩
                  exact not_lt_of_ge (hz₁_min w hwB) hw2
                · exact hnoV ⟨w, Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,
                    hwM⟩)⟩ ⟨hw1, hw2.trans hz₁_lt⟩
              have hz₁_sp : z₁ ∈ compressedSpine M :=
                mem_compressedSpine_iff.mpr ⟨hz₁M, .inr (.inr ⟨u'.1,
                  Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, huM⟩, .inl hcov_uz₁⟩)⟩
              exact hnoV ⟨z₁, Finset.mem_union_left _ hz₁_sp⟩ ⟨hz₁_gt, hz₁_lt⟩
          · exact hnoV ⟨c, Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,
              hcM⟩)⟩ ⟨hc1, hc2⟩
    · intro hadj
      rcases (compressedStepDigraph_adj M u' v').mp hadj with hcov | ⟨hu_sp, hv_sp, hlt, hno⟩
      · refine Or.inr ⟨?_, ?_, fun z hz ⟨h1, h2, h3, h4⟩ ↦ ?_⟩
        · rw [hadj_get hu hv, decide_eq_true_eq]; exact hcov.lt.le
        · intro heq
          have : u' = v' := by simp [u', v', heq]
          exact hcov.ne (congrArg Subtype.val this)
        · rw [hadj_get hu hz, decide_eq_true_eq] at h1
          rw [hadj_get hz hv, decide_eq_true_eq] at h3
          have hne1 : u' ≠ idx.symm ⟨z, hz⟩ := fun h ↦ h2 (by
            have := congrArg (fun x ↦ (idx x).1) h
            simpa [u'] using this)
          have hne2 : idx.symm ⟨z, hz⟩ ≠ v' := fun h ↦ h4 (by
            have := congrArg (fun x ↦ (idx x).1) h
            simpa [v'] using this)
          exact hcov.2 (lt_of_le_of_ne h1 fun h ↦ hne1 (Subtype.ext h))
            (lt_of_le_of_ne h3 fun h ↦ hne2 (Subtype.ext h))
      · refine Or.inl ?_
        set i := e_sp.symm ⟨u'.1, hu_sp⟩
        set j := e_sp.symm ⟨v'.1, hv_sp⟩
        have hij : i < j := by
          rw [← e_sp.lt_iff_lt, e_sp.apply_symm_apply, e_sp.apply_symm_apply]
          exact hlt
        have hij1 : j.1 = i.1 + 1 := by
          by_contra hne
          have hlt2 : i.1 + 1 < j.1 := by omega
          set m : Fin s_len := ⟨i.1 + 1, by omega⟩
          have him : i < m := Fin.mk_lt_mk.mpr (Nat.lt_succ_self i.1)
          have hmj : m < j := Fin.mk_lt_mk.mpr hlt2
          have h1 : u'.1 < (e_sp m).1 := by
            have := Subtype.coe_lt_coe.mpr (e_sp.strictMono him)
            rwa [e_sp.apply_symm_apply] at this
          have h2 : (e_sp m).1 < v'.1 := by
            have := Subtype.coe_lt_coe.mpr (e_sp.strictMono hmj)
            rwa [e_sp.apply_symm_apply] at this
          exact hno (e_sp m).1 (e_sp m).2 ⟨h1, h2⟩
        have hi_lt : i.1 < spList.length - 1 := by rw [hsp_len]; omega
        refine ⟨i.1, hi_lt, ?_, ?_⟩
        · rw [hsp_get (by omega)]
          have : spV ⟨i.1, by omega⟩ = u' := by
            refine Subtype.ext ?_
            dsimp only [spV]
            have : (⟨i.1, by omega⟩ : Fin s_len) = i := Fin.ext rfl
            rw [this, e_sp.apply_symm_apply]
          rw [this]
          simp [u']
        · rw [hsp_get (by omega)]
          have : spV ⟨i.1 + 1, by omega⟩ = v' := by
            refine Subtype.ext ?_
            dsimp only [spV]
            have : (⟨i.1 + 1, by omega⟩ : Fin s_len) = j := Fin.ext hij1.symm
            rw [this, e_sp.apply_symm_apply]
          rw [this]
          simp [v']
  have hWeight_eq : ∀ {u v : ℕ} (hu : u < k) (hv : v < k),
      (compressedStepDigraph M).Adj (idx.symm ⟨u, hu⟩) (idx.symm ⟨v, hv⟩) →
        witEdgeWeight spList weights u v =
          compressedEdgeWeight M (idx.symm ⟨u, hu⟩).1 (idx.symm ⟨v, hv⟩).1 := by
    intro u v hu hv hadj
    by_cases hsp : ∃ i < spList.length - 1, spList.getD i 0 = u ∧ spList.getD (i + 1) 0 = v
    · obtain ⟨i, hi, hu_sp, hv_sp⟩ := hsp
      have hwt_sp := witEdgeWeight_of_spine (weights := weights) hsp_inj hi
      rw [hu_sp, hv_sp] at hwt_sp
      rw [hwt_sp]
      rw [hsp_len] at hi
      rw [hwt_get hi]
      have hi_s : i < s_len := Nat.lt_of_lt_of_le hi (Nat.sub_le s_len 1)
      have hi1_s : i + 1 < s_len := Nat.add_lt_of_lt_sub hi
      have hu_eq : idx.symm ⟨u, hu⟩ = spV ⟨i, hi_s⟩ := by
        apply idx.injective; apply Fin.ext
        rw [idx.apply_symm_apply]
        change u = (idx (spV ⟨i, hi_s⟩)).1
        rw [← hu_sp, hsp_get hi_s]
      have hv_eq : idx.symm ⟨v, hv⟩ = spV ⟨i + 1, hi1_s⟩ := by
        apply idx.injective; apply Fin.ext
        rw [idx.apply_symm_apply]
        change v = (idx (spV ⟨i + 1, hi1_s⟩)).1
        rw [← hv_sp, hsp_get hi1_s]
      rw [hu_eq, hv_eq]
    · rw [witEdgeWeight_of_not_spine spList weights u v hsp]
      set u' := idx.symm ⟨u, hu⟩
      set v' := idx.symm ⟨v, hv⟩
      rcases (compressedStepDigraph_adj M u' v').mp hadj with hcov | ⟨hu_sp, hv_sp, hlt, hno⟩
      · exact (compressedEdgeWeight_of_covBy M hcov).symm
      · exfalso
        apply hsp
        set i := e_sp.symm ⟨u'.1, hu_sp⟩
        set j := e_sp.symm ⟨v'.1, hv_sp⟩
        have hij : i < j := by
          rw [← e_sp.lt_iff_lt, e_sp.apply_symm_apply, e_sp.apply_symm_apply]
          exact hlt
        have hij1 : j.1 = i.1 + 1 := by
          by_contra hne
          have hlt2 : i.1 + 1 < j.1 := by omega
          set m : Fin s_len := ⟨i.1 + 1, by omega⟩
          have him : i < m := Fin.mk_lt_mk.mpr (Nat.lt_succ_self i.1)
          have hmj : m < j := Fin.mk_lt_mk.mpr hlt2
          have h1 : u'.1 < (e_sp m).1 := by
            have := Subtype.coe_lt_coe.mpr (e_sp.strictMono him)
            rwa [e_sp.apply_symm_apply] at this
          have h2 : (e_sp m).1 < v'.1 := by
            have := Subtype.coe_lt_coe.mpr (e_sp.strictMono hmj)
            rwa [e_sp.apply_symm_apply] at this
          exact hno (e_sp m).1 (e_sp m).2 ⟨h1, h2⟩
        refine ⟨i.1, by rw [hsp_len]; omega, ?_, ?_⟩
        · rw [hsp_get (by omega)]
          have : spV ⟨i.1, by omega⟩ = u' := Subtype.ext (by
            dsimp only [spV]
            have : (⟨i.1, by omega⟩ : Fin s_len) = i := Fin.ext rfl
            rw [this, e_sp.apply_symm_apply])
          rw [this]; simp [u']
        · rw [hsp_get (by omega)]
          have : spV ⟨i.1 + 1, by omega⟩ = v' := Subtype.ext (by
            dsimp only [spV]
            have : (⟨i.1 + 1, by omega⟩ : Fin s_len) = j := Fin.ext hij1.symm
            rw [this, e_sp.apply_symm_apply])
          rw [this]; simp [v']
  have hfp_eq : ∀ u < k, ∀ v < k,
      sparseListToPoly (polyTable.getD (u * k + v) []) =
        (if u = v then 1 else 0) +
          ∑ x ∈ Finset.range k,
            if witHasEdge k adjBits spList u x = true then
              Polynomial.monomial (witEdgeWeight spList weights u x) 1 *
                sparseListToPoly (polyTable.getD (x * k + v) [])
            else 0 := by
    intro u hu v hv
    set u' := idx.symm ⟨u, hu⟩
    set v' := idx.symm ⟨v, hv⟩
    rw [hpt_get hu hv, hpolyEntry_eval u' v']
    have hfp_mat := compressedPolyAdjMatrix_fixed_point hS hposS hPms hPcard_bound hM hMcard
    have hfp : L₀ u' v' = (1 + compressedPolyAdjMatrix M * L₀) u' v' :=
      congrArg (fun M' ↦ M' u' v') hfp_mat
    rw [Matrix.add_apply, Matrix.mul_apply] at hfp
    have hdiag : (1 : Matrix (CompressedVertex M) (CompressedVertex M) (Polynomial ℕ)) u' v' =
        if u = v then 1 else 0 := by
      by_cases huv : u = v
      · subst huv; simp [u', v']
      · have hne : u' ≠ v' := fun h ↦ huv (congrArg Fin.val (idx.symm.injective h))
        simp [hne, huv]
    rw [hfp, hdiag]
    congr 1
    rw [← Fin.sum_univ_eq_sum_range, ← Equiv.sum_comp idx.symm]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    have hx := x.isLt
    have hsub : idx.symm ⟨x.1, hx⟩ = idx.symm x := congrArg idx.symm (Fin.ext rfl)
    by_cases hed : witHasEdge k adjBits spList u x.1 = true
    · have hadj : (compressedStepDigraph M).Adj u' (idx.symm x) :=
        hsub ▸ (hEdge_iff hu hx).mp hed
      simp only [hed, ↓reduceIte, compressedPolyAdjMatrix_apply_of_adj hadj,
        hWeight_eq hu hx (hsub.symm ▸ hadj), hpt_get hx hv, hpolyEntry_eval, u', v', hsub]
    · have hnadj : ¬ (compressedStepDigraph M).Adj u' (idx.symm x) := fun h ↦
        hed ((hEdge_iff hu hx).mpr (hsub.symm ▸ h))
      simp only [hed, Bool.false_eq_true, ↓reduceIte,
        compressedPolyAdjMatrix_apply_of_not_adj hnadj, zero_mul]
  have hcnt_eq : ∀ a : ℕ, 1 ≤ a →
      (∑ u ∈ Finset.range k, if witIsMin k adjBits u = true then
        ∑ v ∈ Finset.range k, if witIsMax k adjBits v = true then
          (sparseListToPoly (polyTable.getD (u * k + v) [])).coeff (a - 1)
        else 0
      else 0) = as.count a := by
    intro a ha
    rw [← Fin.sum_univ_eq_sum_range]
    simp_rw [← Fin.sum_univ_eq_sum_range]
    have hrew : (∑ x : Fin k, if witIsMin k adjBits x.1 = true then
          ∑ v : Fin k, if witIsMax k adjBits v.1 = true then
            (sparseListToPoly (polyTable.getD (x.1 * k + v.1) [])).coeff (a - 1) else 0
          else 0) =
        ∑ u' ∈ minimalElements (CompressedVertex M),
          ∑ v' ∈ maximalElements (CompressedVertex M), (L₀ u' v').coeff (a - 1) := by
      rw [← Finset.sum_filter (s := Finset.univ)
          (p := fun x : Fin k ↦ witIsMin k adjBits x.1 = true),
        Finset.sum_bij (fun x _ ↦ idx.symm x)
          (fun x hx ↦ by
            rw [Finset.mem_filter] at hx
            rw [mem_minimalElements_iff]
            exact (hmin_iff x.isLt).mp (by simpa using hx.2))
          (fun _ _ _ _ h ↦ idx.symm.injective h)
          (fun u' hu' ↦ ⟨idx u', Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            by
              have hlt := (idx u').isLt
              have hsub : idx.symm ⟨(idx u').1, hlt⟩ = u' := by
                have : (⟨(idx u').1, hlt⟩ : Fin k) = idx u' := Fin.ext rfl
                rw [this, idx.symm_apply_apply]
              rw [hmin_iff hlt, hsub]
              exact mem_minimalElements_iff.mp hu'⟩, idx.symm_apply_apply u'⟩)
          (fun x hx ↦ ?_)]
      rw [← Finset.sum_filter (s := Finset.univ)
          (p := fun y : Fin k ↦ witIsMax k adjBits y.1 = true),
        Finset.sum_bij (fun y _ ↦ idx.symm y)
          (fun y hy ↦ by
            rw [Finset.mem_filter] at hy
            rw [mem_maximalElements_iff]
            exact (hmax_iff y.isLt).mp (by simpa using hy.2))
          (fun _ _ _ _ h ↦ idx.symm.injective h)
          (fun v' hv' ↦ ⟨idx v', Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            by
              have hlt := (idx v').isLt
              have hsub : idx.symm ⟨(idx v').1, hlt⟩ = v' := by
                have : (⟨(idx v').1, hlt⟩ : Fin k) = idx v' := Fin.ext rfl
                rw [this, idx.symm_apply_apply]
              rw [hmax_iff hlt, hsub]
              exact mem_maximalElements_iff.mp hv'⟩, idx.symm_apply_apply v'⟩)
          (fun y hy ↦ ?_)]
      have hx_sub : idx.symm ⟨x.1, x.isLt⟩ = idx.symm x := congrArg idx.symm (Fin.ext rfl)
      have hy_sub : idx.symm ⟨y.1, y.isLt⟩ = idx.symm y := congrArg idx.symm (Fin.ext rfl)
      rw [hpt_get x.isLt y.isLt, hx_sub, hy_sub, hpolyEntry_eval]
    rw [hrew]
    have hsum := sum_minimalElements_maximalElements_validationPolyZero_coeff
      hM (hPms ▸ hMcard) (hPms ▸ hPcard_bound) (a - 1)
    dsimp only at hsum
    rw [hPms] at hsum
    change (∑ u' ∈ minimalElements (CompressedVertex M),
      ∑ v' ∈ maximalElements (CompressedVertex M), (L₀ u' v').coeff (a - 1)) = _ at hsum
    rw [hsum, show a - 1 + 1 = a by omega]
    exact Multiset.coe_count a as
  have hsp_card_le_k : s_len ≤ k := by
    have hcard_le : (compressedSpine M).card ≤
        (let _ := Classical.decEq P; compressedSpine M ∪ (Finset.univ \ M)).card :=
      Finset.card_le_card Finset.subset_union_left
    have hk_eq : k = (let _ := Classical.decEq P; compressedSpine M ∪ (Finset.univ \ M)).card := by
      change (Finset.univ : Finset (CompressedVertex M)).card = _
      exact Fintype.card_coe _
    exact hk_eq ▸ hcard_le
  let w : ValidationWitness := (k, adjBits, spList, weights, polyTable)
  refine ⟨w, ?_, ?_⟩
  · rw [verifyValidation_eq_true_iff]
    refine ⟨t, as, rfl, has_len, has_pos, ht, Or.inr ?_⟩
    refine ⟨hk1, hk3, ?_, ?_, ?_, ?_, ?_, hsp_lt_k, ?_, hwt_bounds, hcard_sum,
      hsp_min, hsp_max, hsteps_ok, hpt_len, hpt_wf, hfp_eq, hcnt_eq⟩
    · intro u hu
      rw [hadj_get hu hu, decide_eq_true_eq]
    · intro u hu v hv h1 h2
      rw [hadj_get hu hv, decide_eq_true_eq] at h1
      rw [hadj_get hv hu, decide_eq_true_eq] at h2
      exact congrArg Fin.val (idx.symm.injective (le_antisymm h1 h2))
    · intro u hu v hv z hz h1 h2
      rw [hadj_get hu hv, decide_eq_true_eq] at h1
      rw [hadj_get hv hz, decide_eq_true_eq] at h2
      rw [hadj_get hu hz, decide_eq_true_eq]
      exact h1.trans h2
    · rw [hsp_len]; exact hs1
    · rw [hsp_len]; exact hsp_card_le_k
    · rw [hwt_len, hsp_len]
  · set L := (encList encNat (t :: as)).length
    have hL_ge_1 : 1 ≤ L := by
      have := length_le_encList_nat (t :: as)
      simp only [List.length_cons] at this
      omega
    have hn_le_L : as.length ≤ L := by
      have := length_le_encList_nat (t :: as)
      simp only [List.length_cons] at this
      omega
    have hm_mem_as : S.sup ∈ as := Multiset.mem_coe.mp hS_sup_mem
    have hm_len_le_L : (encNat S.sup).length ≤ L :=
      encNat_length_le_encList (List.mem_cons_of_mem t hm_mem_as)
    have hk_le : k ≤ 3 * L := by omega
    have hadj_len : adjBits.length ≤ 9 * L * L := by
      simp only [adjBits, List.length_map, List.length_finRange]
      exact (Nat.mul_le_mul hk_le hk_le).trans_eq (by ring)
    have hsp_len_le : spList.length ≤ 3 * L := by rw [hsp_len]; omega
    have hsp_enc_le : (encList encUnary spList).length ≤ 3 * L * (6 * L + 1) := by
      have h1 := length_encList_le encUnary spList (3 * L) fun u hu ↦ by
        rw [encUnary_apply, List.length_replicate]
        exact (hsp_lt_k u hu).le.trans hk_le
      rw [show 2 * (3 * L) + 1 = 6 * L + 1 by omega] at h1
      exact h1.trans (Nat.mul_le_mul_right _ hsp_len_le)
    have hwt_len_le : weights.length ≤ 3 * L := by omega
    have hwt_enc_le : (encList encNat weights).length ≤ 3 * L * (2 * L + 1) := by
      have h1 := length_encList_le encNat weights L fun wt hwt ↦ by
        have hle_sup := (hwt_bounds wt hwt).2
        rw [encNat_eq_encodeBinaryNat]
        refine (Computability.length_encodeBinaryNat_mono hle_sup).trans ?_
        rw [← encNat_eq_encodeBinaryNat]
        exact hm_len_le_L
      exact h1.trans (Nat.mul_le_mul_right _ hwt_len_le)
    have hpt_len_le : polyTable.length ≤ 9 * L * L := by
      rw [hpt_len]
      exact (Nat.mul_le_mul hk_le hk_le).trans_eq (by ring)
    have hpt_enc_le :
        (encList (encList (encPair encNat encUnary)) polyTable).length ≤
          9 * L * L * (2 * (L * (6 * L + 3)) + 1) := by
      have h0 := length_encList_le (encList (encPair encNat encUnary)) polyTable (L * (6 * L + 3))
        fun p hp ↦ by
          have hwf := hpt_wf p hp
          have h1 := length_encList_le (encPair encNat encUnary) p (3 * L + 1) fun dc hdc ↦ by
            have hdc_b := hwf.2.1 dc hdc
            rw [length_encPair, encUnary_apply, List.length_replicate]
            have hdc1 : (encNat dc.1).length ≤ L := by
              rw [encNat_eq_encodeBinaryNat]
              refine (Computability.length_encodeBinaryNat_mono hdc_b.1.le).trans ?_
              rw [← encNat_eq_encodeBinaryNat]
              exact hm_len_le_L
            have hdc2 : dc.2 ≤ L := hdc_b.2.2.trans hn_le_L
            omega
          rw [show 2 * (3 * L + 1) + 1 = 6 * L + 3 by omega] at h1
          exact h1.trans (Nat.mul_le_mul_right _ (hwf.1.trans hn_le_L))
      exact h0.trans (Nat.mul_le_mul_right _ hpt_len_le)
    rw [length_encValidationWitness]
    have hL2 : L ≤ L * L := Nat.le_mul_self L
    have hL3 : L * L ≤ L * L * L := by
      simpa [one_mul] using (Nat.mul_le_mul_right (L * L) hL_ge_1).trans_eq (by ring)
    have hL4 : L * L * L ≤ L * L * L * L := by
      simpa [one_mul] using Nat.mul_le_mul_left (L * L * L) hL_ge_1
    have hL_14 : L ≤ L * L * L * L := hL2.trans (hL3.trans hL4)
    have hL_24 : L * L ≤ L * L * L * L := hL3.trans hL4
    have htot_le :
        2 * k + 1 + (2 * adjBits.length + 1 + (2 * (encList encUnary spList).length + 1 +
          (2 * (encList encNat weights).length + 1 +
            (encList (encList (encPair encNat encUnary)) polyTable).length))) ≤
          300 * (L * L * L * L) := by
      have h_adj : adjBits.length ≤ 9 * (L * L * L * L) :=
        (hadj_len.trans_eq (by ring)).trans (Nat.mul_le_mul_left 9 hL_24)
      have h_sp : (encList encUnary spList).length ≤ 21 * (L * L * L * L) := by
        have h1 : (encList encUnary spList).length ≤ 18 * (L * L) + 3 * L :=
          hsp_enc_le.trans_eq (by ring)
        omega
      have h_wt : (encList encNat weights).length ≤ 9 * (L * L * L * L) := by
        have h1 : (encList encNat weights).length ≤ 6 * (L * L) + 3 * L :=
          hwt_enc_le.trans_eq (by ring)
        omega
      have h_pt : (encList (encList (encPair encNat encUnary)) polyTable).length ≤
          171 * (L * L * L * L) := by
        have h1 : (encList (encList (encPair encNat encUnary)) polyTable).length ≤
            108 * (L * L * L * L) + 54 * (L * L * L) + 9 * (L * L) :=
          hpt_enc_le.trans_eq (by ring)
        omega
      omega
    simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_add,
      Polynomial.eval_X, Polynomial.eval_one]
    have hpow4 : L * L * L * L ≤ (L + 1) ^ 4 := by
      have h2 : L * L ≤ (L + 1) * (L + 1) :=
        Nat.mul_le_mul (Nat.le_add_right L 1) (Nat.le_add_right L 1)
      calc L * L * L * L = (L * L) * (L * L) := by ring
        _ ≤ ((L + 1) * (L + 1)) * ((L + 1) * (L + 1)) := Nat.mul_le_mul h2 h2
        _ = (L + 1) ^ 4 := by ring
    exact htot_le.trans (Nat.mul_le_mul_left 300 hpow4)

/-- **Polynomial-size completeness of `verifyValidation`**: there exists a fixed polynomial `p`
such that every `xs ∈ minPosetCardLanguage` admits an accepted witness `w` whose binary encoding
has length at most `p.eval (encList encNat xs).length`. -/
theorem verifyValidation_complete :
    ∃ p : Polynomial ℕ, ∀ xs ∈ minPosetCardLanguage,
      ∃ w : ValidationWitness,
        verifyValidation (xs, w) = true ∧
          (encValidationWitness w).length ≤ p.eval (encList encNat xs).length := by
  refine ⟨Polynomial.C 300 * (Polynomial.X + 1) ^ 4, fun xs hxs ↦ ?_⟩
  rcases hxs with ⟨t, as, rfl, has_len, has_pos, ht, P, hPO, hFT, hPcard, hPms⟩
  by_cases htriv : (Multiset.ofList as).sup + as.length ≤ t + 1
  · refine ⟨(1, [true], [0], [], [[]]), ?_, ?_⟩
    · rw [verifyValidation_eq_true_iff]
      exact ⟨t, as, rfl, has_len, has_pos, ht, Or.inl htriv⟩
    · have hc : (encValidationWitness (1, [true], [0], [], [[]])).length ≤ 300 := by decide
      have h1 : 1 ≤ (Polynomial.X + 1 : Polynomial ℕ).eval (encList encNat (t :: as)).length := by
        simp
      have hpow : 1 ≤ ((Polynomial.X + 1 : Polynomial ℕ).eval
          (encList encNat (t :: as)).length) ^ 4 :=
        Nat.one_le_pow 4 _ h1
      simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow]
      exact hc.trans (by simpa using Nat.mul_le_mul_left 300 hpow)
  · exact verifyValidation_complete_nontriv t as has_len has_pos ht P hPcard hPms htriv

/-! ### 4. NP Membership and Non-Vacuity Witnesses -/

private def maxNatPairNP (a b : ℕ) : ℕ := if decide (a ≤ b) then b else a

private def maxNatListNP (as : List ℕ) : ℕ := as.foldl maxNatPairNP 0

private def isBoundedInstance (xs : List ℕ) : Bool :=
  decide (xs.getD 0 0 ≤ maxNatListNP (xs.drop 1) + ((xs.drop 1).length - 1))

private lemma maxNatListNP_eq_sup (as : List ℕ) :
    maxNatListNP as = (Multiset.ofList as).sup := by
  have hfold : ∀ (l : List ℕ) (init : ℕ),
      l.foldl maxNatPairNP init = max init (Multiset.ofList l).sup := by
    intro l
    induction l with
    | nil => intro init; simp
    | cons x xs ih =>
      intro init
      rw [List.foldl_cons, ih]
      rw [show Multiset.ofList (x :: xs) = x ::ₘ Multiset.ofList xs from rfl, Multiset.sup_cons]
      unfold maxNatPairNP
      simp only [decide_eq_true_eq, Nat.max_def]
      split_ifs <;> omega
  simp [maxNatListNP, hfold]

private lemma isBoundedInstance_eq_true_iff (xs : List ℕ) :
    isBoundedInstance xs = true ↔
      xs.headD 0 ≤ (Multiset.ofList xs.tail).sup + xs.tail.length - 1 := by
  unfold isBoundedInstance
  simp only [decide_eq_true_eq, maxNatListNP_eq_sup]
  have hhead : xs.getD 0 0 = xs.headD 0 := by cases xs <;> rfl
  have htail : xs.drop 1 = xs.tail := by cases xs <;> rfl
  rw [hhead, htail]
  cases hts : xs.tail with
  | nil => simp
  | cons a as => simp

private lemma computableInPolyTime_isBoundedInstance :
    ComputableInPolyTime isBoundedInstance (encList encNat) encBool := by
  have hmax_step : ComputableInPolyTime (fun p : ℕ × ℕ ↦ maxNatPairNP p.1 p.2)
      (encPair encNat encNat) encNat := by
    unfold maxNatPairNP
    exact ComputableInPolyTime.ite'
      ComputableInPolyTime.binary_le
      (ComputableInPolyTime.snd encNat encNat)
      (ComputableInPolyTime.fst encNat encNat)
  have hmax : ComputableInPolyTime maxNatListNP (encList encNat) encNat := by
    refine ComputableInPolyTime.foldl'
      (encIn := encList encNat) (encA := encNat) (encB := encNat)
      ComputableInPolyTime.id' (ComputableInPolyTime.const 0) hmax_step
      (B := fun l ↦ (encList encNat l).length)
      (PolyBounded.of_forall_le 1 1 fun l ↦ by simp) fun l i hi ↦ ?_
    have hmem : ∀ (ys : List ℕ) (init : ℕ),
        ys.foldl maxNatPairNP init = init ∨ ys.foldl maxNatPairNP init ∈ ys := by
      intro ys
      induction ys with
      | nil => intro init; exact .inl rfl
      | cons z zs ih =>
        intro init
        rw [List.foldl_cons]
        rcases ih (maxNatPairNP init z) with h | h
        · rw [h]; unfold maxNatPairNP; split_ifs
          · exact .inr List.mem_cons_self
          · exact .inl rfl
        · exact .inr (List.mem_cons_of_mem z h)
    rcases hmem (l.take i) 0 with h | h
    · simp [h]
    · exact encNat_length_le_encList (List.mem_of_mem_take h)
  have hdrop : ComputableInPolyTime (fun xs : List ℕ ↦ xs.drop 1) (encList encNat)
      (encList encNat) :=
    ComputableInPolyTime.listDropWithInput ComputableInPolyTime.id' (ComputableInPolyTime.const 1)
  have hhead : ComputableInPolyTime (fun xs : List ℕ ↦ xs.getD 0 0) (encList encNat) encNat :=
    ComputableInPolyTime.listGetDWithInput ComputableInPolyTime.id' (ComputableInPolyTime.const 0) 0
  have hsub : ComputableInPolyTime (fun xs : List ℕ ↦ (xs.drop 1).length - 1)
      (encList encNat) encUnary :=
    ComputableInPolyTime.unary_sub'
      ((ComputableInPolyTime.length_list encNat).comp hdrop)
      (ComputableInPolyTime.const 1)
  have hrhs : ComputableInPolyTime
      (fun xs : List ℕ ↦ maxNatListNP (xs.drop 1) + ((xs.drop 1).length - 1))
      (encList encNat) encNat :=
    ComputableInPolyTime.binary_add.comp
      ((hmax.comp hdrop).prod (ComputableInPolyTime.unary_to_binary.comp hsub))
  unfold isBoundedInstance
  exact ComputableInPolyTime.binary_le' hhead hrhs

private lemma computableInPolyTime_evalPoly_unary (p : Polynomial ℕ) :
    ComputableInPolyTime (fun n ↦ p.eval n) encUnary encUnary := by
  have hpart : ∀ d : ℕ, ComputableInPolyTime
      (fun n ↦ ∑ i ∈ Finset.range d, p.coeff i * n ^ i) encUnary encUnary := by
    intro d
    induction d with
    | zero =>
      simpa using (ComputableInPolyTime.const 0 :
        ComputableInPolyTime (fun _ : ℕ ↦ 0) encUnary encUnary)
    | succ d ih =>
      have hpow : ∀ k : ℕ, ComputableInPolyTime (fun n ↦ n ^ k) encUnary encUnary := by
        intro k
        induction k with
        | zero => simpa using ComputableInPolyTime.const 1
        | succ k ihk =>
          simpa [pow_succ] using ComputableInPolyTime.unary_mul' ihk ComputableInPolyTime.id'
      have hterm := ComputableInPolyTime.unary_mul'
        (ComputableInPolyTime.const (p.coeff d)) (hpow d)
      simpa [Finset.sum_range_succ] using ComputableInPolyTime.unary_add' ih hterm
  simpa [Polynomial.eval_eq_sum_range] using hpart (p.natDegree + 1)

private theorem cslibNP_to_paperLib_inNP {A : Set (List ℕ)}
    (hA : A ∈ Cslib.Complexity.NP (encList encNat)) :
    Computability.InNP Computability.encodeBinaryNatList A := by
  have _ : PaperLib.Computability.HasCslibEncoding Computability.encodeBinaryNatList
      (encList encNat) :=
    PaperLib.Computability.HasCslibEncoding.of_framedList fun xs ↦ by
      rw [Computability.encodeBinaryNatList_def]
      simp_rw [encNat_eq_encodeBinaryNat]
  obtain ⟨p, V, hV_poly, hV_ver⟩ := hA
  let V' : List ℕ × List Bool → Bool :=
    fun x ↦ decide (x.2.length = p.eval (encList encNat x.1).length) && V x
  have hlen_bits : ComputableInPolyTime List.length encBits encUnary :=
    (ComputableInPolyTime.length encBool).comp ComputableInPolyTime.bitsToList
  have hlen_xs : ComputableInPolyTime (fun x : List ℕ × List Bool ↦ (encList encNat x.1).length)
      (encPair (encList encNat) encBits) encUnary :=
    hlen_bits.comp (ComputableInPolyTime.encoding_comp (ComputableInPolyTime.fst _ _))
  have hlen_w : ComputableInPolyTime (fun x : List ℕ × List Bool ↦ x.2.length)
      (encPair (encList encNat) encBits) encUnary :=
    hlen_bits.comp (ComputableInPolyTime.snd (encList encNat) encBits)
  have heval : ComputableInPolyTime
      (fun x : List ℕ × List Bool ↦ p.eval (encList encNat x.1).length)
      (encPair (encList encNat) encBits) encUnary :=
    (computableInPolyTime_evalPoly_unary p).comp hlen_xs
  have hV'_poly_cslib :
      ComputableInPolyTime V' (encPair (encList encNat) encBits) encBool :=
    ComputableInPolyTime.bool_and' (ComputableInPolyTime.unary_beq hlen_w heval) hV_poly
  have hV'_poly :
      _root_.Computability.ComputableInPolyTime
        (_root_.Computability.encodeProdList Computability.encodeBinaryNatList id)
        _root_.Computability.encodeBool V' :=
    PaperLib.Computability.computableInPolyTime_of_cslib hV'_poly_cslib
  rw [Computability.inNP_iff]
  refine ⟨p, V', hV'_poly, fun xs ↦ ?_⟩
  rw [hV_ver xs]
  constructor
  · rintro ⟨w, hw, hVw⟩
    have hlen_le : (encList encNat xs).length ≤ (Computability.encodeBinaryNatList xs).length :=
      length_encList_nat_le_encodeBinaryNatList xs
    have hpeval : p.eval (encList encNat xs).length ≤
        p.eval (Computability.encodeBinaryNatList xs).length := by
      have hmono : ∀ a b : ℕ, a ≤ b → p.eval a ≤ p.eval b := fun a b hab ↦ by
        rw [Polynomial.eval_eq_sum_range, Polynomial.eval_eq_sum_range]
        exact Finset.sum_le_sum fun i _ ↦
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hab i)
      exact hmono _ _ hlen_le
    refine ⟨w, hw.le.trans hpeval, ?_⟩
    simp [V', hw, hVw]
  · rintro ⟨w, _, hV'w⟩
    simp only [V', Bool.and_eq_true, decide_eq_true_eq] at hV'w
    exact ⟨w, hV'w.1, hV'w.2⟩

/-- **Unconditional NP membership (`Cslib` multi-tape model)**: the minimal poset cardinality
decision problem (`arXiv:2305.17541v1`, Section 7) belongs to
`Cslib.Complexity.NP (encList encNat)`. -/
theorem minPosetCardLanguage_mem_cslibNP :
    minPosetCardLanguage ∈ Cslib.Complexity.NP (encList encNat) := by
  obtain ⟨p, hp⟩ := verifyValidation_complete
  exact Cslib.Complexity.mem_NP_of_check decoderValidationWitness
    computableInPolyTime_verifyValidation verifyValidation_sound hp

/-- **Unconditional NP membership (`PaperLib` multi-stack TM model)**:
`minPosetCardLanguage` belongs to `Computability.InNP Computability.encodeBinaryNatList`. -/
theorem minPosetCardLanguage_inNP :
    Computability.InNP Computability.encodeBinaryNatList minPosetCardLanguage :=
  cslibNP_to_paperLib_inNP minPosetCardLanguage_mem_cslibNP

/-- **Unconditional NP membership of the bounded Section 7 language (`Cslib` model)**:
`minPosetCardBoundedLanguage ∈ Cslib.Complexity.NP (encList encNat)`. -/
theorem minPosetCardBoundedLanguage_mem_cslibNP :
    minPosetCardBoundedLanguage ∈ Cslib.Complexity.NP (encList encNat) := by
  obtain ⟨p, V, hV_poly, hV_ver⟩ := minPosetCardLanguage_mem_cslibNP
  have hguard := Cslib.Complexity.IsVerifier.guard (c := isBoundedInstance) hV_ver
  have hset : {a | isBoundedInstance a = true ∧ a ∈ minPosetCardLanguage} =
      minPosetCardBoundedLanguage := by
    ext xs
    simp only [Set.mem_ofPred_eq, mem_minPosetCardBoundedLanguage_iff,
      isBoundedInstance_eq_true_iff]
    exact and_comm
  rw [hset] at hguard
  exact Cslib.Complexity.mem_NP.mpr ⟨p, fun x ↦ isBoundedInstance x.1 && V x,
    ComputableInPolyTime.bool_and'
      (computableInPolyTime_isBoundedInstance.comp (ComputableInPolyTime.fst _ _)) hV_poly,
    hguard⟩

/-- **Unconditional NP membership of the bounded Section 7 language (`PaperLib` TM model)**:
`minPosetCardBoundedLanguage` belongs to `Computability.InNP Computability.encodeBinaryNatList`. -/
theorem minPosetCardBoundedLanguage_inNP :
    Computability.InNP Computability.encodeBinaryNatList minPosetCardBoundedLanguage :=
  cslibNP_to_paperLib_inNP minPosetCardBoundedLanguage_mem_cslibNP

private lemma length_encNat_eq_log_add_one {n : ℕ} (hn : 1 ≤ n) :
    (encNat n).length = Nat.log 2 n + 1 := by
  rw [encNat_eq_encodeBinaryNat]
  have hle : (Computability.encodeBinaryNat n).length ≤ Nat.log 2 n + 1 :=
    Computability.length_encodeBinaryNat_le n
  have hpow : n < 2 ^ (Computability.encodeBinaryNat n).length :=
    Computability.lt_two_pow_length_encodeBinaryNat n
  have hlog : Nat.log 2 n < (Computability.encodeBinaryNat n).length :=
    (Nat.log_lt_iff_lt_pow one_lt_two (by omega)).mpr hpow
  omega

/-- For any bounded Section 7 instance `t :: as` (`1 ≤ as.length`, positive entries, and
`t ≤ max(S) + |S| - 1`), both `encList encNat (t :: as)` and `encodeBinaryNatList (t :: as)` have
bit-length linearly bounded in `multisetBitSize (Multiset.ofList as)`. -/
theorem length_encList_nat_le_multisetBitSize {t : ℕ} {as : List ℕ}
    (has_len : 1 ≤ as.length) (has_pos : ∀ a ∈ as, 1 ≤ a)
    (ht : t ≤ (Multiset.ofList as).sup + as.length - 1) :
    (encList encNat (t :: as)).length ≤ 5 * multisetBitSize (Multiset.ofList as) + 5 ∧
      (Computability.encodeBinaryNatList (t :: as)).length ≤
        6 * multisetBitSize (Multiset.ofList as) + 6 := by
  set S : Multiset ℕ := Multiset.ofList as
  have hS : S ≠ 0 := Multiset.card_pos.mp (by simp only [S, Multiset.coe_card]; omega)
  have hposS : ∀ x ∈ S, 0 < x := fun x hx ↦ has_pos x (Multiset.mem_coe.mp hx)
  have hm_pos : 0 < S.sup := hposS S.sup (sup_mem_of_ne_zero hS)
  have hbit_eq : multisetBitSize S = (as.map fun a ↦ Nat.log 2 a + 1).sum := by
    rw [multisetBitSize_eq_sum_log_add_one hposS]; rfl
  have hbit_lb : as.length + Nat.log 2 S.sup ≤ multisetBitSize S := by
    simpa [S] using (multisetBitSize_bounds hS hposS).1
  have ht_enc : (encNat t).length ≤ multisetBitSize S + 2 := by
    rcases Nat.eq_zero_or_pos t with rfl | ht_pos
    · simp
    · rw [length_encNat_eq_log_add_one ht_pos]
      have htle : t ≤ 2 * max S.sup as.length := by omega
      have hm1 : 1 ≤ max S.sup as.length := le_trans hm_pos (le_max_left _ _)
      have hlog_t : Nat.log 2 t ≤ Nat.log 2 (max S.sup as.length) + 1 :=
        (Nat.log_mono_right htle).trans_eq
          (by rw [mul_comm, Nat.log_mul_base one_lt_two (by omega)])
      have hlog_n : Nat.log 2 as.length ≤ as.length :=
        (Nat.log_lt_of_lt_pow (by omega) (Nat.lt_pow_self one_lt_two)).le
      have hlog_max : Nat.log 2 (max S.sup as.length) ≤ Nat.log 2 S.sup + as.length := by
        rcases le_total S.sup as.length with h | h <;>
          [rw [max_eq_right h]; rw [max_eq_left h]] <;> omega
      omega
  have hind : ∀ l : List ℕ, (∀ a ∈ l, 1 ≤ a) →
      (encList encNat l).length ≤ 3 * (l.map fun a ↦ Nat.log 2 a + 1).sum ∧
      (Computability.encodeBinaryNatList l).length ≤ 4 * (l.map fun a ↦ Nat.log 2 a + 1).sum := by
    intro l hl; induction l with
    | nil => simp
    | cons a l ih =>
      have hlen := length_encNat_eq_log_add_one (hl a (by simp))
      have ihl := ih fun b hb ↦ hl b (by simp [hb])
      rw [encList_cons, List.length_append, length_frame, Computability.encodeBinaryNatList_cons,
        List.length_append, List.length_append, List.length_flatMap,
        length_encodeBinaryNat_flatMap, List.map_cons, List.sum_cons]
      simp only [List.length_cons, List.length_nil]
      omega
  have has12 := hind as has_pos
  rw [← hbit_eq] at has12
  rw [encList_cons, List.length_append, length_frame, Computability.encodeBinaryNatList_cons,
    List.length_append, List.length_append, List.length_flatMap, length_encodeBinaryNat_flatMap]
  simp only [List.length_cons, List.length_nil]
  omega

/-- **Polynomial-in-`size(S)` Turing-machine verification (`main.tex:228-230`)**:
there exist a deterministic binary Turing-machine verifier `V` deciding
`minPosetCardBoundedLanguage` and fixed polynomials `B_wit`, `B_time`, `B_space` in
`multisetBitSize (Multiset.ofList as)` (`size(S)`) bounding the certificate length, step count,
and work-tape space on every bounded instance `t :: as` (`t ≤ max(S) + |S| - 1`). -/
theorem minPosetCardBoundedLanguage_poly_in_multisetBitSize :
    ∃ (p : Polynomial ℕ) (V : List ℕ × List Bool → Bool) (t_fn s_fn : ℕ → ℕ)
      (B_wit B_time B_space : Polynomial ℕ),
      Cslib.PolynomiallyBounded t_fn ∧ Cslib.PolynomiallyBounded s_fn ∧
      ComputableInTimeAndSpaceOfLength V (encPair (encList encNat) encBits) encBool t_fn s_fn ∧
      Cslib.Complexity.IsVerifier (encList encNat) p V minPosetCardBoundedLanguage ∧
      ∀ (t : ℕ) (as : List ℕ), 1 ≤ as.length → (∀ a ∈ as, 1 ≤ a) → 1 ≤ t →
        t ≤ (Multiset.ofList as).sup + as.length - 1 →
        ∀ w : List Bool, w.length = p.eval (encList encNat (t :: as)).length →
          w.length ≤ B_wit.eval (multisetBitSize (Multiset.ofList as)) ∧
          t_fn ((encPair (encList encNat) encBits) (t :: as, w)).length ≤
            B_time.eval (multisetBitSize (Multiset.ofList as)) ∧
          s_fn ((encPair (encList encNat) encBits) (t :: as, w)).length ≤
            B_space.eval (multisetBitSize (Multiset.ofList as)) := by
  obtain ⟨p, V, t_fn, s_fn, ht_poly, hs_poly, hcomp, hvis⟩ :=
    Cslib.Complexity.mem_NP_iff_exists_computableInTimeAndSpaceOfLength.mp
      minPosetCardBoundedLanguage_mem_cslibNP
  obtain ⟨ct, dt, hct⟩ := Cslib.polynomiallyBounded_iff_le.mp ht_poly
  obtain ⟨cs, ds, hcs⟩ := Cslib.polynomiallyBounded_iff_le.mp hs_poly
  let lin : Polynomial ℕ := Polynomial.C 5 * Polynomial.X + Polynomial.C 5
  let B_wit : Polynomial ℕ := p.comp lin
  let B_in : Polynomial ℕ := Polynomial.C 2 * lin + B_wit + Polynomial.C 2
  let B_time : Polynomial ℕ := Polynomial.C ct * B_in ^ dt
  let B_space : Polynomial ℕ := Polynomial.C cs * B_in ^ ds
  have hpoly_mono : ∀ (q : Polynomial ℕ) {a b : ℕ}, a ≤ b → q.eval a ≤ q.eval b := by
    intro q a b hab
    rw [Polynomial.eval_eq_sum_range, Polynomial.eval_eq_sum_range]
    exact Finset.sum_le_sum fun i _ ↦ Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hab i)
  refine ⟨p, V, t_fn, s_fn, B_wit, B_time, B_space, ht_poly, hs_poly, hcomp, hvis,
    fun t as has_len has_pos _ ht_le w hw ↦ ?_⟩
  set mbs := multisetBitSize (Multiset.ofList as)
  have hL : (encList encNat (t :: as)).length ≤ lin.eval mbs := by
    simpa [lin, mbs] using (length_encList_nat_le_multisetBitSize has_len has_pos ht_le).1
  have hw_le : w.length ≤ B_wit.eval mbs := by
    rw [hw]
    simpa [B_wit, Polynomial.eval_comp] using hpoly_mono p hL
  have hpair_le : ((encPair (encList encNat) encBits) (t :: as, w)).length + 1 ≤ B_in.eval mbs := by
    rw [length_encPair, encBits_apply]
    simp only [B_in, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C]
    omega
  refine ⟨hw_le, ?_, ?_⟩
  · refine (hct _).trans ?_
    simpa [B_time] using Nat.mul_le_mul_left ct (Nat.pow_le_pow_left hpair_le dt)
  · refine (hcs _).trans ?_
    simpa [B_space] using Nat.mul_le_mul_left cs (Nat.pow_le_pow_left hpair_le ds)

/-- Concrete positive witness for `minPosetCardBoundedLanguage` (Figure 1, `TrivialUpperPoset`). -/
example : ([9, 2, 3, 3, 5, 5] : List ℕ) ∈ minPosetCardBoundedLanguage := by
  refine ⟨⟨9, [2, 3, 3, 5, 5], rfl, by decide, by decide, by decide,
    TrivialUpperPoset figUBMultiset, inferInstance, inferInstance, ?_, ?_⟩, by decide⟩
  · rw [card_trivialUpperPoset_figUB]
  · rw [maxChainCardMultiset_trivialUpperPoset_figUB, figUBMultiset_def]
    rfl

/-- Concrete negative witness showing nontriviality of `minPosetCardLanguage` (`[2, 2, 3]`). -/
example : ([2, 2, 3] : List ℕ) ∉ minPosetCardLanguage := by
  rintro ⟨t, as, hxs, -, -, -, P, hPO, hFT, hcard, hms⟩
  cases hxs
  have hlb := @trivial_lower_bound P hPO hFT _ hms
  have hsup : (Multiset.ofList [2, 3]).sup = 3 := by decide
  omega

end Papers.arxiv_2305_17541

