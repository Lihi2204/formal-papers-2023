module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lito Goldmann, Leon Kellerhals, Tomohiro
   Koana, "Structural Parameterizations of the Biclique-Free Vertex Deletion Problem",
   arXiv:2308.00501v1, https://arxiv.org/abs/2308.00501, DOI:
   https://doi.org/10.46298/dmtcs.13018. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/


public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
public import Papers.arxiv_2308_00501.GraphPrimitives

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import Mathlib.Data.List.GetD
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Eppstein $O^*(2^d)$ Biclique Scanning and Biclique Finding

This module implements Eppstein-style maximal-biclique scanning in degeneracy orderings together
with the `findBiclique` witness finder.

## Main definitions

* `Papers.«arxiv-2308.00501».subsetByMask`, `commonNeighbors`: bitmask subset extraction and common
  neighborhoods.
* `Papers.«arxiv-2308.00501».scanStep`, `scanBicliques`: division-free `(r, mask)` odometer over
  all `r < n`, `mask < 2 ^ d`.
* `Papers.«arxiv-2308.00501».addNewFromList`, `findBicliqueStep`, `findBiclique`.

## Main results

* `Papers.«arxiv-2308.00501».exists_biclique_of_pair_mem`, `exists_biclique_of_pair`,
  `exists_degen_mask_of_isBiclique`: Eppstein soundness and completeness.
* `Papers.«arxiv-2308.00501».scanStep_pos`, `scanStep_invariant`, `scanBicliques_of_visit_inv`:
  exact coverage and invariant induction for `scanBicliques`.
* `Papers.«arxiv-2308.00501».findBiclique_spec`: exact soundness and completeness of `findBiclique`.
-/

public section

namespace Papers.arxiv_2308_00501

open Cslib.Complexity SimpleGraph Turing.MultiTapeTM ComputableInPolyTime

/-! ### Eppstein $O^*(2^d)$ biclique enumeration primitives -/

/-- Extract the sublist of `L` selected by the set bits of `mask`. -/
def subsetByMask (L : List ℕ) (mask : ℕ) : List ℕ :=
  (L.zipIdx.filter (fun p => mask.testBit p.2)).map Prod.fst

/-- All declared vertices of `G` adjacent to every vertex in `A`. -/
def commonNeighbors (G : Graph) (A : List ℕ) : List ℕ :=
  G.distinctVertices.filter (fun v => A.all (fun a => G.adjBool a v))

/-- `subsetByMask L mask` is a sublist of `L`. -/
theorem subsetByMask_sublist (L : List ℕ) (mask : ℕ) : (subsetByMask L mask).Sublist L := by
  have h := List.Sublist.map Prod.fst
    (List.filter_sublist (p := fun p : ℕ × ℕ => mask.testBit p.2) (l := L.zipIdx))
  simpa [subsetByMask] using h

/-- `subsetByMask L mask` preserves duplicate-freeness. -/
theorem nodup_subsetByMask {L : List ℕ} (hnd : L.Nodup) (mask : ℕ) :
    (subsetByMask L mask).Nodup :=
  hnd.sublist (subsetByMask_sublist L mask)

/-- Membership in `subsetByMask L mask`. -/
theorem mem_subsetByMask_iff {L : List ℕ} {mask v : ℕ} :
    v ∈ subsetByMask L mask ↔ ∃ k < L.length, L[k]? = some v ∧ mask.testBit k = true := by
  simp only [subsetByMask, List.mem_map, List.mem_filter, List.mem_zipIdx_iff_getElem?]
  constructor
  · rintro ⟨⟨a, k⟩, ⟨hget, hbit⟩, rfl⟩
    have hget' : L[k]? = some a := by simpa using hget
    exact ⟨k, (List.getElem?_eq_some_iff.mp hget').1, hget', hbit⟩
  · rintro ⟨k, _, hget, hbit⟩
    exact ⟨(v, k), ⟨by simpa using hget, hbit⟩, rfl⟩

/-- Any subset of a duplicate-free list `L` is realized by `subsetByMask L mask` for some
`mask < 2 ^ L.length`. -/
theorem exists_mask_subsetByMask {L : List ℕ} (_hnd : L.Nodup) (P : ℕ → Prop) :
    ∃ mask < 2 ^ L.length, ∀ v, v ∈ subsetByMask L mask ↔ v ∈ L ∧ P v := by
  classical
  let S : Finset ℕ := (Finset.range L.length).filter (fun k => P (L.getD k 0))
  have hex : ∀ (T : Finset ℕ), (∀ k ∈ T, k < L.length) →
      ∃ mask < 2 ^ L.length, ∀ k, mask.testBit k = decide (k ∈ T) := by
    intro T
    induction T using Finset.induction_on with
    | empty =>
      intro _
      exact ⟨0, Nat.two_pow_pos L.length, fun k => by simp⟩
    | insert a s ha ih =>
      intro hlt
      obtain ⟨m, hm, hbit⟩ := ih (fun k hk => hlt k (Finset.mem_insert_of_mem hk))
      have ha_lt : a < L.length := hlt a (Finset.mem_insert_self a s)
      have hpow_lt : 2 ^ a < 2 ^ L.length := Nat.pow_lt_pow_right (by omega) ha_lt
      refine ⟨2 ^ a ||| m, Nat.or_lt_two_pow hpow_lt hm, fun k => ?_⟩
      rw [Nat.testBit_or, Nat.testBit_two_pow, hbit k]
      by_cases hka : k = a
      · subst hka; simp
      · simp [hka, Ne.symm hka]
  obtain ⟨mask, hmask_lt, hbit⟩ :=
    hex S (fun k hk => Finset.mem_range.mp (Finset.mem_filter.mp hk).1)
  refine ⟨mask, hmask_lt, fun v => ?_⟩
  rw [mem_subsetByMask_iff]
  constructor
  · rintro ⟨k, hk, hget, htb⟩
    rw [hbit k, decide_eq_true_eq] at htb
    have hvL : v ∈ L := List.mem_of_getElem? hget
    have hgetD : L.getD k 0 = v := by simp [List.getD_eq_getElem?_getD, hget]
    exact ⟨hvL, hgetD ▸ (Finset.mem_filter.mp htb).2⟩
  · rintro ⟨hvL, hPv⟩
    obtain ⟨k, hget⟩ := List.mem_iff_getElem?.mp hvL
    obtain ⟨hk, hval⟩ := List.getElem?_eq_some_iff.mp hget
    refine ⟨k, hk, hget, ?_⟩
    rw [hbit k, decide_eq_true_eq, Finset.mem_filter, Finset.mem_range]
    refine ⟨hk, ?_⟩
    simpa [List.getD_eq_getElem?_getD, hget] using hPv

/-- Membership in `commonNeighbors G A`. -/
theorem mem_commonNeighbors_iff {G : Graph} {A : List ℕ} {v : ℕ} :
    v ∈ commonNeighbors G A ↔ v ∈ G.vertices ∧ ∀ a ∈ A, G.adjBool a v = true := by
  simp [commonNeighbors, Graph.mem_distinctVertices]

/-- `commonNeighbors G A` is duplicate-free. -/
theorem nodup_commonNeighbors (G : Graph) (A : List ℕ) : (commonNeighbors G A).Nodup :=
  (Graph.nodup_distinctVertices G).filter _

/-- `subsetByMask` is polynomial-time computable. -/
theorem computableInPolyTime_subsetByMask :
    ComputableInPolyTime (fun p : List ℕ × ℕ => subsetByMask p.1 p.2)
      (encPair (encList encNat) encNat) (encList encNat) := by
  let encIn := encPair (encList encNat) encNat
  have hzip : ComputableInPolyTime (fun p : List ℕ × ℕ => p.1.zipIdx)
      encIn (encList (encPair encNat encUnary)) :=
    (zipIdx encNat).comp (fst (encList encNat) encNat)
  have hfilt : ComputableInPolyTime
      (fun p : List ℕ × ℕ => p.1.zipIdx.filter (fun q => p.2.testBit q.2))
      encIn (encList (encPair encNat encUnary)) :=
    filterWithInput (test := fun p q => p.2.testBit q.2) hzip
      (binary_testBit
        ((snd (encList encNat) encNat).comp (fst encIn (encPair encNat encUnary)))
        ((snd encNat encUnary).comp (snd encIn (encPair encNat encUnary))))
  unfold subsetByMask
  exact (map (fst encNat encUnary)).comp hfilt

/-- `commonNeighbors` is polynomial-time computable. -/
theorem computableInPolyTime_commonNeighbors :
    ComputableInPolyTime (fun p : Graph × List ℕ => commonNeighbors p.1 p.2)
      (encPair encGraph (encList encNat)) (encList encNat) := by
  unfold commonNeighbors
  fun_prop

/-- Soundness of a biclique candidate pair `(A, B)`: if `A` and `B` are duplicate-free lists of
declared vertices of `G` with all pairs adjacent, `A.length = i`, and `j ≤ B.length`, then
`(A, T)` forms a `K_{i, j}` in `G.induced`, and we can pin any chosen `v ∈ B` into `T`. -/
theorem exists_biclique_of_pair_mem {G : Graph} {i j : ℕ} {A B : List ℕ}
    (hAnd : A.Nodup) (hBnd : B.Nodup)
    (hA : ∀ a ∈ A, a ∈ G.vertices) (hB : ∀ b ∈ B, b ∈ G.vertices)
    (hadj : ∀ a ∈ A, ∀ b ∈ B, G.adjBool a b = true)
    (hAi : A.length = i) (hBj : j ≤ B.length) {v : ℕ} (hv : v ∈ B) (hj : 1 ≤ j) :
    ∃ S T : Finset { u // u ∈ G.vertices },
      IsBiclique G.induced i j S T ∧
      (∀ x, x ∈ S ↔ x.1 ∈ A) ∧
      (∀ y ∈ T, y.1 ∈ B) ∧
      ⟨v, hB v hv⟩ ∈ T := by
  classical
  let B' : List ℕ := v :: (B.filter (fun w => decide (w ≠ v))).take (j - 1)
  have hB'sub : ∀ w ∈ B', w ∈ B := by
    intro w hw
    rcases List.mem_cons.mp hw with rfl | hw'
    · exact hv
    · exact (List.mem_filter.mp (List.mem_of_mem_take hw')).1
  have hB'nd : B'.Nodup := by
    rw [List.nodup_cons]
    refine ⟨?_, (hBnd.filter _).take⟩
    intro hv'
    have := List.mem_filter.mp (List.mem_of_mem_take hv')
    simp at this
  have hfilt_len : (B.filter (fun w => decide (w ≠ v))).length = B.length - 1 := by
    have hsum := List.length_eq_length_filter_add (fun w => decide (w ≠ v)) (l := B)
    have hcount : (B.filter (fun w => !decide (w ≠ v))).length = 1 := by
      have heq : B.filter (fun w => !decide (w ≠ v)) = B.filter (· == v) := by
        congr 1; funext w; by_cases hwv : w = v <;> simp [hwv]
      rw [heq, ← List.countP_eq_length_filter, ← List.count_eq_countP, List.Nodup.count hBnd]
      simp [hv]
    omega
  have hB'len : B'.length = j := by
    simp only [B', List.length_cons, List.length_take, hfilt_len]
    omega
  let S : Finset { u // u ∈ G.vertices } := Finset.univ.filter (fun x => x.1 ∈ A)
  let T : Finset { u // u ∈ G.vertices } := Finset.univ.filter (fun x => x.1 ∈ B')
  have hScard : S.card = i := by
    have himg : S.image Subtype.val = A.toFinset := by
      ext u
      simp only [Finset.mem_image, S, Finset.mem_filter, Finset.mem_univ, true_and,
        List.mem_toFinset]
      exact ⟨fun ⟨x, hx, hxu⟩ => hxu ▸ hx, fun hu => ⟨⟨u, hA u hu⟩, hu, rfl⟩⟩
    rw [← Finset.card_image_of_injective S Subtype.val_injective, himg,
      List.toFinset_card_of_nodup hAnd, hAi]
  have hTcard : T.card = j := by
    have himg : T.image Subtype.val = B'.toFinset := by
      ext u
      simp only [Finset.mem_image, T, Finset.mem_filter, Finset.mem_univ, true_and,
        List.mem_toFinset]
      exact ⟨fun ⟨x, hx, hxu⟩ => hxu ▸ hx, fun hu => ⟨⟨u, hB u (hB'sub u hu)⟩, hu, rfl⟩⟩
    rw [← Finset.card_image_of_injective T Subtype.val_injective, himg,
      List.toFinset_card_of_nodup hB'nd, hB'len]
  have hdisj : Disjoint S T := by
    rw [Finset.disjoint_left]
    intro x hxS hxT
    have hxA : x.1 ∈ A := (Finset.mem_filter.mp hxS).2
    have hxB : x.1 ∈ B := hB'sub x.1 (Finset.mem_filter.mp hxT).2
    have htrue := hadj x.1 hxA x.1 hxB
    simp at htrue
  refine ⟨S, T, isBiclique_iff.mpr ⟨hdisj, hScard, hTcard, ?_⟩, ?_, ?_, ?_⟩
  · intro s hs t ht
    have hsA : s.1 ∈ A := (Finset.mem_filter.mp hs).2
    have htB : t.1 ∈ B := hB'sub t.1 (Finset.mem_filter.mp ht).2
    exact (Graph.adjBool_eq_true_iff G s.1 t.1).mp (hadj s.1 hsA t.1 htB)
  · intro x; simp [S]
  · intro y hy; exact hB'sub y.1 (Finset.mem_filter.mp hy).2
  · simp [T, B']

/-- Soundness of a biclique candidate pair `(A, B)` without pinning a vertex of `B`. -/
theorem exists_biclique_of_pair {G : Graph} {i j : ℕ} {A B : List ℕ}
    (hAnd : A.Nodup) (hBnd : B.Nodup)
    (hA : ∀ a ∈ A, a ∈ G.vertices) (hB : ∀ b ∈ B, b ∈ G.vertices)
    (hadj : ∀ a ∈ A, ∀ b ∈ B, G.adjBool a b = true)
    (hAi : A.length = i) (hBj : j ≤ B.length) (hj : 1 ≤ j) :
    ∃ S T : Finset { u // u ∈ G.vertices },
      IsBiclique G.induced i j S T ∧
      (∀ x, x ∈ S ↔ x.1 ∈ A) ∧
      (∀ y ∈ T, y.1 ∈ B) := by
  have hBne : B ≠ [] := by intro h; rw [h] at hBj; simp at hBj; omega
  obtain ⟨v, rest, rfl⟩ := List.exists_cons_of_ne_nil hBne
  obtain ⟨S, T, hST, hS, hT, _⟩ :=
    exists_biclique_of_pair_mem hAnd hBnd hA hB hadj hAi hBj (List.mem_cons_self ..) hj
  exact ⟨S, T, hST, hS, hT⟩

/-- **Eppstein completeness**: every biclique `(S, T)` of `G.induced` (with `1 ≤ i, 1 ≤ j`) is
captured by some pair `(r, mask)` with `r < (degenOrder G).length` and
`mask < 2 ^ degenBound G (degenOrder G)`. -/
theorem exists_degen_mask_of_isBiclique {G : Graph} {i j : ℕ}
    {S T : Finset { u // u ∈ G.vertices }}
    (hi : 1 ≤ i) (_hj : 1 ≤ j) (hST : IsBiclique G.induced i j S T) :
    ∃ r < (degenOrder G).length, ∃ mask < 2 ^ degenBound G (degenOrder G),
      let A := subsetByMask (laterNeighbors G (degenOrder G) r) mask
      let B := commonNeighbors G A
      (A.length = i ∧ j ≤ B.length ∧ (∀ x, x ∈ S ↔ x.1 ∈ A) ∧ (∀ y ∈ T, y.1 ∈ B)) ∨
      (A.length = j ∧ i ≤ B.length ∧ (∀ y, y ∈ T ↔ y.1 ∈ A) ∧ (∀ x ∈ S, x.1 ∈ B)) := by
  classical
  set ord := degenOrder G
  have hnd : ord.Nodup := nodup_degenOrder G
  have hmem_ord : ∀ x : { u // u ∈ G.vertices }, x.1 ∈ ord := fun x =>
    mem_degenOrder_iff.mpr x.2
  have hidx_lt : ∀ x : { u // u ∈ G.vertices }, ord.idxOf x.1 < ord.length := fun x =>
    List.idxOf_lt_length_of_mem (hmem_ord x)
  have hget_idx : ∀ x : { u // u ∈ G.vertices }, ord.getD (ord.idxOf x.1) 0 = x.1 := fun x => by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (hidx_lt x), Option.getD_some]
    exact List.getElem_idxOf (hidx_lt x)
  have hidx_inj : Function.Injective (fun x : { u // u ∈ G.vertices } => ord.idxOf x.1) := by
    intro x y hxy
    dsimp only at hxy
    apply Subtype.ext
    rw [← hget_idx x, ← hget_idx y, hxy]
  obtain ⟨_, hScard, hTcard, hadjST⟩ := isBiclique_iff.mp hST
  have hST_ne : (S ∪ T).Nonempty := by
    obtain ⟨s, hs⟩ := Finset.card_pos.mp (by rw [hScard]; omega)
    exact ⟨s, Finset.mem_union_left T hs⟩
  let idxs : Finset ℕ := (S ∪ T).image (fun x => ord.idxOf x.1)
  have hidxs_ne : idxs.Nonempty := hST_ne.image _
  let r : ℕ := idxs.min' hidxs_ne
  obtain ⟨u, huST, hur⟩ := Finset.mem_image.mp (Finset.min'_mem idxs hidxs_ne)
  have hr_eq : r = ord.idxOf u.1 := hur.symm
  have hr_lt : r < ord.length := by rw [hr_eq]; exact hidx_lt u
  have hr_min : ∀ w ∈ S ∪ T, r ≤ ord.idxOf w.1 := fun w hw =>
    Finset.min'_le idxs (ord.idxOf w.1) (Finset.mem_image_of_mem _ hw)
  have hget_r : ord.getD r 0 = u.1 := by rw [hr_eq]; exact hget_idx u
  have hmem_later : ∀ w ∈ S ∪ T, G.induced.Adj u w → w.1 ∈ laterNeighbors G ord r := by
    intro w hw hadj
    have hne_idx : r ≠ ord.idxOf w.1 := by
      intro heq
      have : u = w := hidx_inj (hur.trans heq)
      exact hadj.ne this
    have hlt_idx : r < ord.idxOf w.1 := lt_of_le_of_ne (hr_min w hw) hne_idx
    rw [mem_laterNeighbors_iff, hget_r]
    refine ⟨?_, (Graph.adjBool_eq_true_iff G u.1 w.1).mpr hadj⟩
    rw [List.mem_iff_getElem]
    refine ⟨ord.idxOf w.1 - (r + 1), by rw [List.length_drop]; have := hidx_lt w; omega, ?_⟩
    rw [List.getElem_drop]
    have heq : r + 1 + (ord.idxOf w.1 - (r + 1)) = ord.idxOf w.1 := by omega
    simp only [heq]
    exact List.getElem_idxOf (hidx_lt w)
  have hlat_nd : (laterNeighbors G ord r).Nodup := nodup_laterNeighbors hnd r
  have hlat_le : (laterNeighbors G ord r).length ≤ degenBound G ord :=
    length_laterNeighbors_le_degenBound G ord r hr_lt
  rcases Finset.mem_union.mp huST with huS | huT
  · -- Case 2: `u ∈ S`, so `T ⊆ laterNeighbors G ord r`
    obtain ⟨mask, hmask_lt, hmask⟩ :=
      exists_mask_subsetByMask hlat_nd (fun v => ∃ t ∈ T, t.1 = v)
    refine ⟨r, hr_lt, mask, hmask_lt.trans_le (Nat.pow_le_pow_right (by omega) hlat_le), Or.inr ?_⟩
    set A := subsetByMask (laterNeighbors G ord r) mask
    set B := commonNeighbors G A
    have hA_iff : ∀ y : { u // u ∈ G.vertices }, y ∈ T ↔ y.1 ∈ A := by
      intro y
      rw [hmask y.1]
      constructor
      · intro hy
        exact ⟨hmem_later y (Finset.mem_union_right S hy) (hadjST u huS y hy), ⟨y, hy, rfl⟩⟩
      · rintro ⟨_, ⟨t, ht, hty⟩⟩
        exact Subtype.ext hty ▸ ht
    have hA_len : A.length = j := by
      have himg : T.image Subtype.val = A.toFinset := by
        ext v
        simp only [Finset.mem_image, List.mem_toFinset]
        constructor
        · rintro ⟨y, hy, rfl⟩; exact (hA_iff y).mp hy
        · intro hv
          have hv' := (hmask v).mp hv
          obtain ⟨t, ht, rfl⟩ := hv'.2
          exact ⟨t, ht, rfl⟩
      rw [← List.toFinset_card_of_nodup (nodup_subsetByMask hlat_nd mask), ← himg,
        Finset.card_image_of_injective T Subtype.val_injective, hTcard]
    have hS_sub_B : ∀ x ∈ S, x.1 ∈ B := by
      intro x hx
      rw [mem_commonNeighbors_iff]
      refine ⟨x.2, fun a ha => ?_⟩
      obtain ⟨t, ht, rfl⟩ := ((hmask a).mp ha).2
      exact (Graph.adjBool_eq_true_iff G t.1 x.1).mpr (hadjST x hx t ht).symm
    have hB_ge : i ≤ B.length := by
      have hinj : S.image Subtype.val ⊆ B.toFinset := by
        intro v hv
        obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hv
        exact List.mem_toFinset.mpr (hS_sub_B x hx)
      calc i = S.card := hScard.symm
        _ = (S.image Subtype.val).card :=
          (Finset.card_image_of_injective S Subtype.val_injective).symm
        _ ≤ B.toFinset.card := Finset.card_le_card hinj
        _ ≤ B.length := List.toFinset_card_le B
    exact ⟨hA_len, hB_ge, hA_iff, hS_sub_B⟩
  · -- Case 1: `u ∈ T`, so `S ⊆ laterNeighbors G ord r`
    obtain ⟨mask, hmask_lt, hmask⟩ :=
      exists_mask_subsetByMask hlat_nd (fun v => ∃ s ∈ S, s.1 = v)
    refine ⟨r, hr_lt, mask, hmask_lt.trans_le (Nat.pow_le_pow_right (by omega) hlat_le), Or.inl ?_⟩
    set A := subsetByMask (laterNeighbors G ord r) mask
    set B := commonNeighbors G A
    have hA_iff : ∀ x : { u // u ∈ G.vertices }, x ∈ S ↔ x.1 ∈ A := by
      intro x
      rw [hmask x.1]
      constructor
      · intro hx
        exact ⟨hmem_later x (Finset.mem_union_left T hx) (hadjST x hx u huT).symm,
          ⟨x, hx, rfl⟩⟩
      · rintro ⟨_, ⟨s, hs, hsx⟩⟩
        exact Subtype.ext hsx ▸ hs
    have hA_len : A.length = i := by
      have himg : S.image Subtype.val = A.toFinset := by
        ext v
        simp only [Finset.mem_image, List.mem_toFinset]
        constructor
        · rintro ⟨x, hx, rfl⟩; exact (hA_iff x).mp hx
        · intro hv
          have hv' := (hmask v).mp hv
          obtain ⟨s, hs, rfl⟩ := hv'.2
          exact ⟨s, hs, rfl⟩
      rw [← List.toFinset_card_of_nodup (nodup_subsetByMask hlat_nd mask), ← himg,
        Finset.card_image_of_injective S Subtype.val_injective, hScard]
    have hT_sub_B : ∀ y ∈ T, y.1 ∈ B := by
      intro y hy
      rw [mem_commonNeighbors_iff]
      refine ⟨y.2, fun a ha => ?_⟩
      obtain ⟨s, hs, rfl⟩ := ((hmask a).mp ha).2
      exact (Graph.adjBool_eq_true_iff G s.1 y.1).mpr (hadjST s hs y hy)
    have hB_ge : j ≤ B.length := by
      have hinj : T.image Subtype.val ⊆ B.toFinset := by
        intro v hv
        obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hv
        exact List.mem_toFinset.mpr (hT_sub_B y hy)
      calc j = T.card := hTcard.symm
        _ = (T.image Subtype.val).card :=
          (Finset.card_image_of_injective T Subtype.val_injective).symm
        _ ≤ B.toFinset.card := Finset.card_le_card hinj
        _ ≤ B.length := List.toFinset_card_le B
    exact ⟨hA_len, hB_ge, hA_iff, hT_sub_B⟩

/-! ### Generic odometer scan over all `(r, mask)` pairs in $O^*(2^d)$ time -/

/-- One step of the division-free `(r, mask)` odometer over all pairs
`r < ord.length`, `mask < 2 ^ d`. -/
def scanStep {α : Type} (G : Graph) (ord : List ℕ) (d : ℕ)
    (f : List ℕ → List ℕ → α → α) (st : ℕ × ℕ × α) : ℕ × ℕ × α :=
  let r := st.1
  let mask := st.2.1
  let acc := st.2.2
  let A := subsetByMask (laterNeighbors G ord r) mask
  let B := commonNeighbors G A
  let acc' := f A B acc
  if mask + 1 < 2 ^ d then (r, mask + 1, acc') else (r + 1, 0, acc')

/-- Run `f` across all `(r, mask)` pairs with `r < (degenOrder G).length` and
`mask < 2 ^ degenBound G (degenOrder G)`. -/
def scanBicliques {α : Type} (G : Graph) (f : List ℕ → List ℕ → α → α) (init : α) : α :=
  let ord := degenOrder G
  let d := degenBound G ord
  ((scanStep G ord d f)^[ord.length * 2 ^ d] (0, 0, init)).2.2

/-- Exact odometer position after `t` steps of `scanStep`. -/
theorem scanStep_pos {α : Type} (G : Graph) (ord : List ℕ) (d : ℕ)
    (f : List ℕ → List ℕ → α → α) (init : α) (t : ℕ) :
    let st := (scanStep G ord d f)^[t] (0, 0, init)
    st.1 = t / 2 ^ d ∧ st.2.1 = t % 2 ^ d := by
  have hpos : 0 < 2 ^ d := Nat.two_pow_pos d
  induction t with
  | zero => simp
  | succ t ih =>
    rw [Function.iterate_succ_apply']
    obtain ⟨hr, hm⟩ := ih
    set st := (scanStep G ord d f)^[t] (0, 0, init)
    dsimp only [scanStep]
    rw [hr, hm]
    have hlt : t % 2 ^ d < 2 ^ d := Nat.mod_lt t hpos
    split_ifs with hnext
    · have hdiv := Nat.div_add_mod t (2 ^ d)
      have hdecomp : t + 1 = (t % 2 ^ d + 1) + 2 ^ d * (t / 2 ^ d) := by omega
      refine ⟨?_, ?_⟩
      · rw [hdecomp, Nat.add_mul_div_left _ _ hpos, Nat.div_eq_of_lt hnext, Nat.zero_add]
      · rw [hdecomp, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hnext]
    · have heq : t % 2 ^ d + 1 = 2 ^ d := by omega
      have hdiv := Nat.div_add_mod t (2 ^ d)
      have ht1 : t + 1 = (t / 2 ^ d + 1) * 2 ^ d := by
        calc t + 1 = 2 ^ d * (t / 2 ^ d) + (t % 2 ^ d + 1) := by omega
          _ = 2 ^ d * (t / 2 ^ d) + 2 ^ d := by rw [heq]
          _ = (t / 2 ^ d + 1) * 2 ^ d := by ring
      refine ⟨?_, ?_⟩
      · rw [ht1, Nat.mul_div_cancel _ hpos]
      · rw [ht1, Nat.mul_mod_left]

/-- Induction principle for invariants maintained across every `(r, mask)` step of `scanStep`. -/
theorem scanStep_invariant {α : Type} (G : Graph) (ord : List ℕ) (d : ℕ)
    (f : List ℕ → List ℕ → α → α) (init : α) (P : α → Prop)
    (hinit : P init)
    (hstep : ∀ r < ord.length, ∀ mask < 2 ^ d, ∀ acc, P acc →
      P (f (subsetByMask (laterNeighbors G ord r) mask)
        (commonNeighbors G (subsetByMask (laterNeighbors G ord r) mask)) acc)) :
    ∀ t ≤ ord.length * 2 ^ d, P (((scanStep G ord d f)^[t] (0, 0, init)).2.2) := by
  intro t ht
  induction t with
  | zero => exact hinit
  | succ t ih =>
    rw [Function.iterate_succ_apply']
    have hpos := scanStep_pos G ord d f init t
    have hlt_t : t < ord.length * 2 ^ d := Nat.lt_of_succ_le ht
    have hr_lt : t / 2 ^ d < ord.length := by
      exact Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])
    have hm_lt : t % 2 ^ d < 2 ^ d := Nat.mod_lt t (Nat.two_pow_pos d)
    have hprev := ih (Nat.le_of_succ_le ht)
    dsimp only [scanStep]
    rw [hpos.1, hpos.2]
    split_ifs <;> exact hstep _ hr_lt _ hm_lt _ hprev

/-- Invariant principle specialized directly to `scanBicliques G f init`. -/
theorem scanBicliques_invariant {α : Type} (G : Graph)
    (f : List ℕ → List ℕ → α → α) (init : α) (P : α → Prop)
    (hinit : P init)
    (hstep : ∀ r < (degenOrder G).length, ∀ mask < 2 ^ degenBound G (degenOrder G), ∀ acc, P acc →
      P (f (subsetByMask (laterNeighbors G (degenOrder G) r) mask)
        (commonNeighbors G (subsetByMask (laterNeighbors G (degenOrder G) r) mask)) acc)) :
    P (scanBicliques G f init) :=
  scanStep_invariant G (degenOrder G) (degenBound G (degenOrder G)) f init P hinit hstep _ le_rfl

/-- Monotonicity/coverage lemma with a maintained invariant `P`: if `P` holds along every step of
`scanStep`, `Q` is preserved by `f` on `P`-states, and `Q` is established when visiting `(r, mask)`
from any `P`-state, then `Q` holds on `scanBicliques G f init`. -/
theorem scanBicliques_of_visit_inv {α : Type} (G : Graph)
    (f : List ℕ → List ℕ → α → α) (init : α) (P Q : α → Prop)
    (hP_init : P init)
    (hP_step : ∀ r < (degenOrder G).length, ∀ mask < 2 ^ degenBound G (degenOrder G),
      ∀ acc, P acc → P (f (subsetByMask (laterNeighbors G (degenOrder G) r) mask)
        (commonNeighbors G (subsetByMask (laterNeighbors G (degenOrder G) r) mask)) acc))
    (hmono : ∀ A B acc, P acc → Q acc → Q (f A B acc))
    {r mask : ℕ} (hr : r < (degenOrder G).length)
    (hmask : mask < 2 ^ degenBound G (degenOrder G))
    (hhit : ∀ acc, P acc → Q (f (subsetByMask (laterNeighbors G (degenOrder G) r) mask)
      (commonNeighbors G (subsetByMask (laterNeighbors G (degenOrder G) r) mask)) acc)) :
    Q (scanBicliques G f init) := by
  set ord := degenOrder G
  set d := degenBound G ord
  have hpos2 : 0 < 2 ^ d := Nat.two_pow_pos d
  have hP_all := scanStep_invariant G ord d f init P hP_init hP_step
  let t₀ := r * 2 ^ d + mask
  have ht₀_lt : t₀ + 1 ≤ ord.length * 2 ^ d := by
    have hr1 : (r + 1) * 2 ^ d ≤ ord.length * 2 ^ d := Nat.mul_le_mul_right _ hr
    calc t₀ + 1 = r * 2 ^ d + (mask + 1) := by omega
      _ ≤ r * 2 ^ d + 2 ^ d := Nat.add_le_add_left hmask _
      _ = (r + 1) * 2 ^ d := by ring
      _ ≤ ord.length * 2 ^ d := hr1
  have hhit_t₀ : Q (((scanStep G ord d f)^[t₀ + 1] (0, 0, init)).2.2) := by
    rw [Function.iterate_succ_apply']
    have hpos := scanStep_pos G ord d f init t₀
    have hP_t₀ := hP_all t₀ (by omega)
    have hdiv : t₀ / 2 ^ d = r := by
      rw [show t₀ = mask + 2 ^ d * r by dsimp only [t₀]; ring,
        Nat.add_mul_div_left _ _ hpos2, Nat.div_eq_of_lt hmask, Nat.zero_add]
    have hmod : t₀ % 2 ^ d = mask := by
      rw [show t₀ = mask + 2 ^ d * r by dsimp only [t₀]; ring,
        Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hmask]
    dsimp only [scanStep]
    rw [hpos.1, hpos.2, hdiv, hmod]
    split_ifs <;> exact hhit _ hP_t₀
  have hstep_Q : ∀ k, t₀ + 1 + k ≤ ord.length * 2 ^ d →
      Q (((scanStep G ord d f)^[t₀ + 1 + k] (0, 0, init)).2.2) := by
    intro k
    induction k with
    | zero => intro _; simpa using hhit_t₀
    | succ k ih =>
      intro hk
      rw [show t₀ + 1 + (k + 1) = (t₀ + 1 + k) + 1 by omega, Function.iterate_succ_apply']
      have hPrevP := hP_all (t₀ + 1 + k) (by omega)
      have hPrevQ := ih (by omega)
      dsimp only [scanStep]
      split_ifs <;> exact hmono _ _ _ hPrevP hPrevQ
  have hfinal := hstep_Q (ord.length * 2 ^ d - (t₀ + 1)) (by omega)
  have heq : t₀ + 1 + (ord.length * 2 ^ d - (t₀ + 1)) = ord.length * 2 ^ d := by omega
  rw [heq] at hfinal
  exact hfinal

/-- Monotonicity/coverage lemma without an auxiliary invariant. -/
theorem scanBicliques_of_visit {α : Type} (G : Graph)
    (f : List ℕ → List ℕ → α → α) (init : α) (Q : α → Prop)
    (hmono : ∀ A B acc, Q acc → Q (f A B acc))
    {r mask : ℕ} (hr : r < (degenOrder G).length)
    (hmask : mask < 2 ^ degenBound G (degenOrder G))
    (hhit : ∀ acc, Q (f (subsetByMask (laterNeighbors G (degenOrder G) r) mask)
      (commonNeighbors G (subsetByMask (laterNeighbors G (degenOrder G) r) mask)) acc)) :
    Q (scanBicliques G f init) :=
  scanBicliques_of_visit_inv G f init (fun _ => True) Q trivial
    (fun _ _ _ _ _ _ => trivial) (fun A B acc _ h => hmono A B acc h) hr hmask
    (fun acc _ => hhit acc)

/-- Padded single step of `scanStep`: advances `scanStep G ord d f` while `st.1 < ord.length` and
remains idle once all `ord.length * 2 ^ d` pairs have been scanned. -/
def paddedScanStep {α : Type} (G : Graph) (ord : List ℕ) (d : ℕ)
    (f : List ℕ → List ℕ → α → α) (st : ℕ × ℕ × α) : ℕ × ℕ × α :=
  if st.1 < ord.length then scanStep G ord d f st else st

/-- For `t ≤ ord.length * 2 ^ d`, `paddedScanStep` agrees identically with `scanStep`. -/
theorem paddedScanStep_iterate_le {α : Type} (G : Graph) (ord : List ℕ) (d : ℕ)
    (f : List ℕ → List ℕ → α → α) (init : α) {t : ℕ} (ht : t ≤ ord.length * 2 ^ d) :
    (paddedScanStep G ord d f)^[t] (0, 0, init) = (scanStep G ord d f)^[t] (0, 0, init) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih (Nat.le_of_succ_le ht)]
    have hpos := scanStep_pos G ord d f init t
    have hr : t / 2 ^ d < ord.length :=
      Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact Nat.lt_of_succ_le ht)
    dsimp only [paddedScanStep]
    rw [hpos.1]
    simp [hr]

/-- Once `t ≥ ord.length * 2 ^ d`, `paddedScanStep` stays frozen at the completed scan state. -/
theorem paddedScanStep_iterate_ge {α : Type} (G : Graph) (ord : List ℕ) (d : ℕ)
    (f : List ℕ → List ℕ → α → α) (init : α) {t : ℕ} (ht : ord.length * 2 ^ d ≤ t) :
    (paddedScanStep G ord d f)^[t] (0, 0, init) =
      (scanStep G ord d f)^[ord.length * 2 ^ d] (0, 0, init) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le ht
  induction k with
  | zero => simpa using paddedScanStep_iterate_le G ord d f init le_rfl
  | succ k ih =>
    rw [← Nat.add_assoc, Function.iterate_succ_apply', ih (Nat.le_add_right _ _)]
    have hpos := scanStep_pos G ord d f init (ord.length * 2 ^ d)
    have hr : (ord.length * 2 ^ d) / 2 ^ d = ord.length :=
      Nat.mul_div_cancel _ (Nat.two_pow_pos d)
    dsimp only [paddedScanStep]
    rw [hpos.1, hr]
    simp

/-- For any `t ≥ (degenOrder G).length * 2 ^ degenBound G (degenOrder G)`, the accumulator after
`t` steps of `paddedScanStep` equals `scanBicliques G f init`. -/
theorem paddedScanStep_eq_scanBicliques {α : Type} (G : Graph)
    (f : List ℕ → List ℕ → α → α) (init : α) {t : ℕ}
    (ht : (degenOrder G).length * 2 ^ degenBound G (degenOrder G) ≤ t) :
    ((paddedScanStep G (degenOrder G) (degenBound G (degenOrder G)) f)^[t] (0, 0, init)).2.2 =
      scanBicliques G f init := by
  rw [paddedScanStep_iterate_ge G (degenOrder G) (degenBound G (degenOrder G)) f init ht]
  rfl

/-- At every step `t`, `paddedScanStep` keeps `r ≤ ord.length` and `mask < 2 ^ d`. -/
theorem paddedScanStep_pos_le {α : Type} (G : Graph) (ord : List ℕ) (d : ℕ)
    (f : List ℕ → List ℕ → α → α) (init : α) (t : ℕ) :
    let st := (paddedScanStep G ord d f)^[t] (0, 0, init)
    st.1 ≤ ord.length ∧ st.2.1 < 2 ^ d := by
  by_cases ht : t ≤ ord.length * 2 ^ d
  · dsimp only
    rw [paddedScanStep_iterate_le G ord d f init ht]
    have hpos := scanStep_pos G ord d f init t
    refine ⟨?_, by rw [hpos.2]; exact Nat.mod_lt _ (Nat.two_pow_pos d)⟩
    rw [hpos.1]
    exact Nat.div_le_of_le_mul (by rwa [Nat.mul_comm])
  · dsimp only
    rw [paddedScanStep_iterate_ge G ord d f init (Nat.le_of_not_ge ht)]
    have hpos := scanStep_pos G ord d f init (ord.length * 2 ^ d)
    rw [hpos.1, hpos.2, Nat.mul_div_cancel _ (Nat.two_pow_pos d), Nat.mul_mod_left]
    exact ⟨le_rfl, Nat.two_pow_pos d⟩

/-- Any invariant maintained by `scanStep` holds at every step `t : ℕ` of `paddedScanStep`. -/
theorem paddedScanStep_invariant {α : Type} (G : Graph) (ord : List ℕ) (d : ℕ)
    (f : List ℕ → List ℕ → α → α) (init : α) (P : α → Prop)
    (hinit : P init)
    (hstep : ∀ r < ord.length, ∀ mask < 2 ^ d, ∀ acc, P acc →
      P (f (subsetByMask (laterNeighbors G ord r) mask)
        (commonNeighbors G (subsetByMask (laterNeighbors G ord r) mask)) acc))
    (t : ℕ) :
    P (((paddedScanStep G ord d f)^[t] (0, 0, init)).2.2) := by
  by_cases ht : t ≤ ord.length * 2 ^ d
  · rw [paddedScanStep_iterate_le G ord d f init ht]
    exact scanStep_invariant G ord d f init P hinit hstep t ht
  · rw [paddedScanStep_iterate_ge G ord d f init (Nat.le_of_not_ge ht)]
    exact scanStep_invariant G ord d f init P hinit hstep _ le_rfl

/-- `paddedScanStep` is polynomial-time computable whenever the fold callback `f` is. -/
theorem computableInPolyTime_paddedScanStep {P α : Type}
    {encP : P ↪ List Bool} {encA : α ↪ List Bool}
    {f : P → List ℕ → List ℕ → α → α}
    (hf : ComputableInPolyTime
      (fun q : P × (List ℕ × List ℕ × α) => f q.1 q.2.1 q.2.2.1 q.2.2.2)
      (encPair encP (encPair (encList encNat) (encPair (encList encNat) encA))) encA) :
    ComputableInPolyTime
      (fun q : (P × (Graph × List ℕ × ℕ)) × (ℕ × ℕ × α) =>
        paddedScanStep q.1.2.1 q.1.2.2.1 q.1.2.2.2 (f q.1.1) q.2)
      (encPair (encPair encP (encPair encGraph (encPair (encList encNat) encUnary)))
        (encPair encUnary (encPair encNat encA)))
      (encPair encUnary (encPair encNat encA)) := by
  let encSt := encPair encUnary (encPair encNat encA)
  let encIn := encPair (encPair encP (encPair encGraph (encPair (encList encNat) encUnary))) encSt
  have hP : ComputableInPolyTime (fun q : (P × (Graph × List ℕ × ℕ)) × (ℕ × ℕ × α) => q.1.1)
      encIn encP := ((fst encP _).comp (fst _ encSt)).of_enc_eq fun _ => rfl
  have hG : ComputableInPolyTime (fun q : (P × (Graph × List ℕ × ℕ)) × (ℕ × ℕ × α) => q.1.2.1)
      encIn encGraph :=
    ((fst encGraph _).comp ((snd encP _).comp (fst _ encSt))).of_enc_eq fun _ => rfl
  have hord : ComputableInPolyTime (fun q : (P × (Graph × List ℕ × ℕ)) × (ℕ × ℕ × α) => q.1.2.2.1)
      encIn (encList encNat) :=
    ((fst (encList encNat) encUnary).comp
      ((snd encGraph _).comp ((snd encP _).comp (fst _ encSt)))).of_enc_eq fun _ => rfl
  have hd : ComputableInPolyTime (fun q : (P × (Graph × List ℕ × ℕ)) × (ℕ × ℕ × α) => q.1.2.2.2)
      encIn encUnary :=
    ((snd (encList encNat) encUnary).comp
      ((snd encGraph _).comp ((snd encP _).comp (fst _ encSt)))).of_enc_eq fun _ => rfl
  have hst : ComputableInPolyTime (fun q : (P × (Graph × List ℕ × ℕ)) × (ℕ × ℕ × α) => q.2)
      encIn encSt := snd _ encSt
  have hr : ComputableInPolyTime (fun q : (P × (Graph × List ℕ × ℕ)) × (ℕ × ℕ × α) => q.2.1)
      encIn encUnary := ((fst encUnary _).comp hst).of_enc_eq fun _ => rfl
  have hmask : ComputableInPolyTime (fun q : (P × (Graph × List ℕ × ℕ)) × (ℕ × ℕ × α) => q.2.2.1)
      encIn encNat := ((fst encNat encA).comp ((snd encUnary _).comp hst)).of_enc_eq fun _ => rfl
  have hacc : ComputableInPolyTime (fun q : (P × (Graph × List ℕ × ℕ)) × (ℕ × ℕ × α) => q.2.2.2)
      encIn encA := ((snd encNat encA).comp ((snd encUnary _).comp hst)).of_enc_eq fun _ => rfl
  have hlat : ComputableInPolyTime
      (fun q : (P × (Graph × List ℕ × ℕ)) × (ℕ × ℕ × α) => laterNeighbors q.1.2.1 q.1.2.2.1 q.2.1)
      encIn (encList encNat) :=
    (computableInPolyTime_laterNeighbors.comp ((hG.prod hord).prod hr)).of_enc_eq fun _ => rfl
  have hA : ComputableInPolyTime
      (fun q : (P × (Graph × List ℕ × ℕ)) × (ℕ × ℕ × α) =>
        subsetByMask (laterNeighbors q.1.2.1 q.1.2.2.1 q.2.1) q.2.2.1)
      encIn (encList encNat) :=
    (computableInPolyTime_subsetByMask.comp (hlat.prod hmask)).of_enc_eq fun _ => rfl
  have hB : ComputableInPolyTime
      (fun q : (P × (Graph × List ℕ × ℕ)) × (ℕ × ℕ × α) =>
        commonNeighbors q.1.2.1 (subsetByMask (laterNeighbors q.1.2.1 q.1.2.2.1 q.2.1) q.2.2.1))
      encIn (encList encNat) :=
    (computableInPolyTime_commonNeighbors.comp (hG.prod hA)).of_enc_eq fun _ => rfl
  have hacc' : ComputableInPolyTime
      (fun q : (P × (Graph × List ℕ × ℕ)) × (ℕ × ℕ × α) =>
        f q.1.1 (subsetByMask (laterNeighbors q.1.2.1 q.1.2.2.1 q.2.1) q.2.2.1)
          (commonNeighbors q.1.2.1 (subsetByMask (laterNeighbors q.1.2.1 q.1.2.2.1 q.2.1) q.2.2.1))
          q.2.2.2)
      encIn encA :=
    (hf.comp (hP.prod (hA.prod (hB.prod hacc)))).of_enc_eq fun _ => rfl
  have hpow2d : ComputableInPolyTime
      (fun q : (P × (Graph × List ℕ × ℕ)) × (ℕ × ℕ × α) => 2 ^ q.1.2.2.2)
      encIn encNat := (binary_two_pow.comp hd).of_enc_eq fun _ => rfl
  have hmask1 : ComputableInPolyTime
      (fun q : (P × (Graph × List ℕ × ℕ)) × (ℕ × ℕ × α) => q.2.2.1 + 1)
      encIn encNat := (binary_add.comp (hmask.prod (const 1))).of_enc_eq fun _ => rfl
  have hcond_m : ComputableInPolyTime
      (fun q : (P × (Graph × List ℕ × ℕ)) × (ℕ × ℕ × α) => decide (q.2.2.1 + 1 < 2 ^ q.1.2.2.2))
      encIn encBool := (binary_lt.comp (hmask1.prod hpow2d)).of_enc_eq fun _ => rfl
  have hr1 : ComputableInPolyTime
      (fun q : (P × (Graph × List ℕ × ℕ)) × (ℕ × ℕ × α) => q.2.1 + 1)
      encIn encUnary := (unary_add.comp (hr.prod (const 1))).of_enc_eq fun _ => rfl
  have hscan : ComputableInPolyTime
      (fun q : (P × (Graph × List ℕ × ℕ)) × (ℕ × ℕ × α) =>
        scanStep q.1.2.1 q.1.2.2.1 q.1.2.2.2 (f q.1.1) q.2)
      encIn encSt := by
    unfold scanStep
    exact (ComputableInPolyTime.ite hcond_m
      (hr.prod (hmask1.prod hacc'))
      (hr1.prod ((const 0).prod hacc'))).of_enc_eq fun q => by
        by_cases h : q.2.2.1 + 1 < 2 ^ q.1.2.2.2 <;>
          (simp only [h, decide_true, decide_false, Bool.false_eq_true, ↓reduceIte]; rfl)
  have hcond_r : ComputableInPolyTime
      (fun q : (P × (Graph × List ℕ × ℕ)) × (ℕ × ℕ × α) => decide (q.2.1 < q.1.2.2.1.length))
      encIn encBool := (unary_lt.comp (hr.prod ((length_list encNat).comp hord))).of_enc_eq
        fun _ => rfl
  unfold paddedScanStep
  exact (ComputableInPolyTime.ite hcond_r hscan hst).of_enc_eq fun q => by
    by_cases h : q.2.1 < q.1.2.2.1.length <;>
      (simp only [h, decide_true, decide_false, Bool.false_eq_true, ↓reduceIte]; rfl)

/-! ### Four concrete $O^*(2^d)$ biclique primitives -/

/-- Prepend elements of `S` not yet present in `X`, deduplicating as elements are added. -/
def addNewFromList (X S : List ℕ) : List ℕ :=
  S.foldl (fun acc v => if acc.any (· == v) then acc else v :: acc) X

/-- `addNewFromList X S` equals `pref ++ X` for a duplicate-free list `pref` of elements of `S`
not originally in `X`, with `pref.length ≤ S.length`. -/
theorem exists_prefix_addNewFromList (X S : List ℕ) :
    ∃ pref : List ℕ, addNewFromList X S = pref ++ X ∧
      pref.Nodup ∧ (∀ v ∈ pref, v ∈ S ∧ v ∉ X) ∧ pref.length ≤ S.length := by
  have hfold : ∀ (xs acc : List ℕ),
      ∃ pref : List ℕ, xs.foldl (fun a v => if a.any (· == v) then a else v :: a) acc =
        pref ++ acc ∧ pref.Nodup ∧ (∀ v ∈ pref, v ∈ xs ∧ v ∉ acc) ∧ pref.length ≤ xs.length := by
    intro xs
    induction xs with
    | nil =>
      intro acc
      exact ⟨[], rfl, List.nodup_nil, (fun _ h => by cases h), Nat.zero_le _⟩
    | cons u xs ih =>
      intro acc
      dsimp only [List.foldl_cons]
      by_cases hu : acc.any (· == u) = true
      · simp only [hu, ↓reduceIte]
        obtain ⟨pref, heq, hnd, hmem, hlen⟩ := ih acc
        exact ⟨pref, heq, hnd, fun v hv => ⟨List.mem_cons_of_mem _ (hmem v hv).1, (hmem v hv).2⟩,
          hlen.trans (Nat.le_succ _)⟩
      · have huf := Bool.eq_false_iff.mpr hu
        simp only [huf, Bool.false_eq_true, ↓reduceIte]
        have hu_not : u ∉ acc := by
          intro h; apply hu; simp [List.any_eq_true, h]
        obtain ⟨pref, heq, hnd, hmem, hlen⟩ := ih (u :: acc)
        refine ⟨pref ++ [u], by simpa [List.append_assoc] using heq, ?_, ?_, ?_⟩
        · rw [List.nodup_append]
          refine ⟨hnd, List.nodup_singleton u, fun a ha b hb => ?_⟩
          have hbu : b = u := List.mem_singleton.mp hb
          subst hbu
          intro hab
          exact (hmem a ha).2 (hab ▸ List.mem_cons_self ..)
        · intro v hv
          rcases List.mem_append.mp hv with hp | h1
          · exact ⟨List.mem_cons_of_mem _ (hmem v hp).1,
              fun h => (hmem v hp).2 (List.mem_cons_of_mem _ h)⟩
          · have hvu : v = u := List.mem_singleton.mp h1
            subst hvu
            exact ⟨List.mem_cons_self .., hu_not⟩
        · simp only [List.length_append, List.length_cons, List.length_nil]
          omega
  exact hfold S X

/-- Membership in `addNewFromList X S`. -/
theorem mem_addNewFromList_iff {X S : List ℕ} {v : ℕ} :
    v ∈ addNewFromList X S ↔ v ∈ X ∨ v ∈ S := by
  have hfold : ∀ (xs acc : List ℕ),
      v ∈ xs.foldl (fun a u => if a.any (· == u) then a else u :: a) acc ↔ v ∈ acc ∨ v ∈ xs := by
    intro xs
    induction xs with
    | nil => intro acc; simp
    | cons u xs ih =>
      intro acc
      dsimp only [List.foldl_cons]
      rw [ih]
      by_cases hu : acc.any (· == u) = true
      · simp only [hu, ↓reduceIte]
        have hu_mem : u ∈ acc := by
          obtain ⟨w, hw, hwu⟩ := List.any_eq_true.mp hu
          exact (beq_iff_eq.mp hwu) ▸ hw
        simp only [List.mem_cons]
        constructor
        · rintro (h | h)
          · exact Or.inl h
          · exact Or.inr (Or.inr h)
        · rintro (h | rfl | h)
          · exact Or.inl h
          · exact Or.inl hu_mem
          · exact Or.inr h
      · have huf := Bool.eq_false_iff.mpr hu
        simp only [huf, Bool.false_eq_true, ↓reduceIte, List.mem_cons]
        tauto
  exact hfold S X

/-- `addNewFromList` preserves duplicate-freeness (even if `S` has duplicates). -/
theorem nodup_addNewFromList {X S : List ℕ} (hX : X.Nodup) (_hS : S.Nodup := by trivial) :
    (addNewFromList X S).Nodup := by
  obtain ⟨pref, heq, hnd, hmem, _⟩ := exists_prefix_addNewFromList X S
  rw [heq, List.nodup_append]
  exact ⟨hnd, hX, fun a ha b hb hab => (hmem a ha).2 (hab ▸ hb)⟩

/-- Length bound for `addNewFromList`. -/
theorem length_addNewFromList_le (X S : List ℕ) :
    (addNewFromList X S).length ≤ X.length + S.length := by
  obtain ⟨pref, heq, _, _, hlen⟩ := exists_prefix_addNewFromList X S
  rw [heq, List.length_append]
  omega

/-- `addNewFromList` is monotone in length. -/
theorem length_le_addNewFromList (X S : List ℕ) :
    X.length ≤ (addNewFromList X S).length := by
  obtain ⟨pref, heq, _, _, _⟩ := exists_prefix_addNewFromList X S
  rw [heq, List.length_append]
  omega

/-- `addNewFromList` is polynomial-time computable. -/
theorem computableInPolyTime_addNewFromList :
    ComputableInPolyTime (fun p : List ℕ × List ℕ => addNewFromList p.1 p.2)
      (encPair (encList encNat) (encList encNat)) (encList encNat) := by
  let encIn := encPair (encList encNat) (encList encNat)
  let encQ := encPair (encPair encIn (encList encNat)) encNat
  have hstep : ComputableInPolyTime
      (fun q : ((List ℕ × List ℕ) × List ℕ) × ℕ =>
        if q.1.2.any (· == q.2) then q.1.2 else q.2 :: q.1.2)
      encQ (encList encNat) := by
    have hacc := (snd encIn (encList encNat)).comp (fst _ encNat)
    have hv := snd (encPair encIn (encList encNat)) encNat
    have hcond := anyWithInput (test := fun q x => x == q.2) hacc
      (ComputableInPolyTime.beq (snd _ encNat) (hv.comp (fst _ encNat)))
    exact ComputableInPolyTime.ite hcond hacc ((cons encNat).comp (hv.prod hacc))
  unfold addNewFromList
  refine foldlWith (encA := encNat) (encL := encList encNat) (encP := encIn)
    (encB := encList encNat) (par := id) (list := Prod.snd) (init := Prod.fst)
    (step := fun _ acc v => if acc.any (· == v) then acc else v :: acc)
    id' (snd (encList encNat) (encList encNat)) (fst (encList encNat) (encList encNat))
    hstep PolyBounded.self ?_
  intro p k _
  obtain ⟨pref, heq, hnd, hmem, _⟩ := exists_prefix_addNewFromList p.1 (p.2.take k)
  change (encList encNat (addNewFromList p.1 (p.2.take k))).length ≤ _
  rw [heq, encList_append, List.length_append]
  have hpref : (encList encNat pref).length ≤ (encList encNat p.2).length :=
    length_encList_nodup_subset_le hnd fun v hv => List.mem_of_mem_take (hmem v hv).1
  rw [length_encPair]
  omega

/-- Step function for `findBiclique`: records the first `K_{i, j}` vertex list of length `i + j`. -/
def findBicliqueStep (i j : ℕ) (A B : List ℕ) (acc : Option (List ℕ)) : Option (List ℕ) :=
  match acc with
  | some L => some L
  | none =>
    if A.length == i && j ≤ B.length then some (A ++ B.take j)
    else if A.length == j && i ≤ B.length then some (B.take i ++ A)
    else none

/-- Find the vertex list (of length `i + j`) of some `K_{i, j}` in `G`, or `none` if `G` is
`K_{i, j}`-free. -/
def findBiclique (G : Graph) (i j : ℕ) : Option (List ℕ) :=
  scanBicliques G (findBicliqueStep i j) none

/-- Soundness and completeness of `findBiclique` (for `1 ≤ i`, `1 ≤ j`). -/
theorem findBiclique_spec {G : Graph} {i j : ℕ} (hi : 1 ≤ i) (hj : 1 ≤ j) :
    (∀ L, findBiclique G i j = some L →
      L.Nodup ∧ L.length = i + j ∧ (∀ v ∈ L, v ∈ G.vertices) ∧
      ∃ S T : Finset { u // u ∈ G.vertices },
        IsBiclique G.induced i j S T ∧ ∀ x, x ∈ S ∪ T ↔ x.1 ∈ L) ∧
    (findBiclique G i j = none ↔ IsBicliqueFree G.induced i j) := by
  have hsound : ∀ L, findBiclique G i j = some L →
      L.Nodup ∧ L.length = i + j ∧ (∀ v ∈ L, v ∈ G.vertices) ∧
      ∃ S T : Finset { u // u ∈ G.vertices },
        IsBiclique G.induced i j S T ∧ ∀ x, x ∈ S ∪ T ↔ x.1 ∈ L := by
    have hinv := scanStep_invariant G (degenOrder G) (degenBound G (degenOrder G))
      (findBicliqueStep i j) none
      (fun acc => ∀ L, acc = some L →
        L.Nodup ∧ L.length = i + j ∧ (∀ v ∈ L, v ∈ G.vertices) ∧
        ∃ S T : Finset { u // u ∈ G.vertices },
          IsBiclique G.induced i j S T ∧ ∀ x, x ∈ S ∪ T ↔ x.1 ∈ L)
      (fun _ h => by cases h)
      (fun r hr mask _ acc hacc => by
        cases acc with
        | some L₀ => exact hacc
        | none =>
          set A := subsetByMask (laterNeighbors G (degenOrder G) r) mask
          set B := commonNeighbors G A
          have hlat_nd : (laterNeighbors G (degenOrder G) r).Nodup :=
            nodup_laterNeighbors (nodup_degenOrder G) r
          have hAnd : A.Nodup := nodup_subsetByMask hlat_nd mask
          have hBnd : B.Nodup := nodup_commonNeighbors G A
          have hA : ∀ a ∈ A, a ∈ G.vertices := fun a ha => by
            have h1 : a ∈ laterNeighbors G (degenOrder G) r := (subsetByMask_sublist _ _).subset ha
            have h2 : a ∈ (degenOrder G).drop (r + 1) := (mem_laterNeighbors_iff.mp h1).1
            exact mem_degenOrder_iff.mp (List.mem_of_mem_drop h2)
          have hB : ∀ b ∈ B, b ∈ G.vertices := fun b hb => (mem_commonNeighbors_iff.mp hb).1
          have hadj : ∀ a ∈ A, ∀ b ∈ B, G.adjBool a b = true := fun a ha b hb =>
            (mem_commonNeighbors_iff.mp hb).2 a ha
          intro L hL
          dsimp only [findBicliqueStep] at hL
          split_ifs at hL with h1 h2
          · simp only [Option.some.injEq] at hL
            subst hL
            have hAi : A.length = i := by simpa using (Bool.and_eq_true _ _ |>.mp h1).1
            have hBj : j ≤ B.length := by simpa using (Bool.and_eq_true _ _ |>.mp h1).2
            have hdisjAB : ∀ a ∈ A, ∀ b ∈ B.take j, a ≠ b := fun a ha b hb heq => by
              have htr := hadj a ha b (List.mem_of_mem_take hb)
              rw [heq] at htr; simp at htr
            have hndL : (A ++ B.take j).Nodup :=
              List.nodup_append.mpr ⟨hAnd, hBnd.take, hdisjAB⟩
            have hlenL : (A ++ B.take j).length = i + j := by
              rw [List.length_append, hAi, List.length_take, Nat.min_eq_left hBj]
            have hmemL : ∀ v ∈ A ++ B.take j, v ∈ G.vertices := fun v hv => by
              rcases List.mem_append.mp hv with h | h
              · exact hA v h
              · exact hB v (List.mem_of_mem_take h)
            have hBT_adj : ∀ a ∈ A, ∀ b ∈ B.take j, G.adjBool a b = true := fun a ha b hb =>
              hadj a ha b (List.mem_of_mem_take hb)
            obtain ⟨S, T, hST, hS, hT⟩ := exists_biclique_of_pair hAnd hBnd.take hA
              (fun b hb => hB b (List.mem_of_mem_take hb)) hBT_adj hAi
              (by rw [List.length_take, Nat.min_eq_left hBj]) hj
            have hT_eq : ∀ x : { u // u ∈ G.vertices }, x ∈ T ↔ x.1 ∈ B.take j := by
              classical
              have hsub : T.image Subtype.val ⊆ (B.take j).toFinset := by
                intro v hv
                obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hv
                exact List.mem_toFinset.mpr (hT y hy)
              have hcard_eq : (T.image Subtype.val).card = (B.take j).toFinset.card := by
                rw [Finset.card_image_of_injective T Subtype.val_injective,
                  (isBiclique_iff.mp hST).2.2.1,
                  List.toFinset_card_of_nodup hBnd.take, List.length_take, Nat.min_eq_left hBj]
              have heq := Finset.eq_of_subset_of_card_le hsub hcard_eq.ge
              intro x
              constructor
              · intro hx; exact hT x hx
              · intro hx
                have hmem : x.1 ∈ T.image Subtype.val := heq ▸ List.mem_toFinset.mpr hx
                obtain ⟨y, hy, hyx⟩ := Finset.mem_image.mp hmem
                exact Subtype.ext hyx ▸ hy
            refine ⟨hndL, hlenL, hmemL, S, T, hST, fun x => ?_⟩
            rw [Finset.mem_union, List.mem_append, hS x, hT_eq x]
          · simp only [Option.some.injEq] at hL
            subst hL
            have hAj : A.length = j := by simpa using (Bool.and_eq_true _ _ |>.mp h2).1
            have hBi : i ≤ B.length := by simpa using (Bool.and_eq_true _ _ |>.mp h2).2
            have hdisjBA : ∀ b ∈ B.take i, ∀ a ∈ A, b ≠ a := fun b hb a ha heq => by
              have htr := hadj a ha b (List.mem_of_mem_take hb)
              rw [heq] at htr; simp at htr
            have hndL : (B.take i ++ A).Nodup :=
              List.nodup_append.mpr ⟨hBnd.take, hAnd, hdisjBA⟩
            have hlenL : (B.take i ++ A).length = i + j := by
              rw [List.length_append, List.length_take, Nat.min_eq_left hBi, hAj]
            have hmemL : ∀ v ∈ B.take i ++ A, v ∈ G.vertices := fun v hv => by
              rcases List.mem_append.mp hv with h | h
              · exact hB v (List.mem_of_mem_take h)
              · exact hA v h
            have hBT_adj : ∀ a ∈ A, ∀ b ∈ B.take i, G.adjBool a b = true := fun a ha b hb =>
              hadj a ha b (List.mem_of_mem_take hb)
            obtain ⟨T, S, hTS, hT, hS⟩ := exists_biclique_of_pair hAnd hBnd.take hA
              (fun b hb => hB b (List.mem_of_mem_take hb)) hBT_adj hAj
              (by rw [List.length_take, Nat.min_eq_left hBi]) hi
            have hS_eq : ∀ x : { u // u ∈ G.vertices }, x ∈ S ↔ x.1 ∈ B.take i := by
              classical
              have hsub : S.image Subtype.val ⊆ (B.take i).toFinset := by
                intro v hv
                obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hv
                exact List.mem_toFinset.mpr (hS y hy)
              have hcard_eq : (S.image Subtype.val).card = (B.take i).toFinset.card := by
                rw [Finset.card_image_of_injective S Subtype.val_injective,
                  (isBiclique_iff.mp hTS).2.2.1,
                  List.toFinset_card_of_nodup hBnd.take, List.length_take, Nat.min_eq_left hBi]
              have heq := Finset.eq_of_subset_of_card_le hsub hcard_eq.ge
              intro x
              constructor
              · intro hx; exact hS x hx
              · intro hx
                have hmem : x.1 ∈ S.image Subtype.val := heq ▸ List.mem_toFinset.mpr hx
                obtain ⟨y, hy, hyx⟩ := Finset.mem_image.mp hmem
                exact Subtype.ext hyx ▸ hy
            refine ⟨hndL, hlenL, hmemL, S, T, hTS.symm, fun x => ?_⟩
            rw [Finset.mem_union, List.mem_append, hS_eq x, hT x])
    exact hinv ((degenOrder G).length * 2 ^ degenBound G (degenOrder G)) le_rfl
  refine ⟨hsound, ?_⟩
  rw [isBicliqueFree_iff]
  constructor
  · intro hnone hhas
    obtain ⟨S, T, hST⟩ := hasBiclique_iff.mp hhas
    obtain ⟨r, hr, mask, hmask, hcase⟩ := exists_degen_mask_of_isBiclique hi hj hST
    have hsome : (findBiclique G i j).isSome = true := by
      refine scanBicliques_of_visit G (findBicliqueStep i j) none (fun o => o.isSome = true)
        (fun A B acc h => by cases acc with | none => simp at h | some L => rfl)
        hr hmask (fun acc => ?_)
      cases acc with
      | some L => rfl
      | none =>
        dsimp only [findBicliqueStep]
        rcases hcase with ⟨h1, h2, _, _⟩ | ⟨h1, h2, _, _⟩
        · have hcond : ((subsetByMask (laterNeighbors G (degenOrder G) r) mask).length == i &&
              decide (j ≤ (commonNeighbors G
                (subsetByMask (laterNeighbors G (degenOrder G) r) mask)).length)) = true := by
            simp [h1, h2]
          simp [hcond]
        · have hcond2 : ((subsetByMask (laterNeighbors G (degenOrder G) r) mask).length == j &&
              decide (i ≤ (commonNeighbors G
                (subsetByMask (laterNeighbors G (degenOrder G) r) mask)).length)) = true := by
            simp [h1, h2]
          simp only [hcond2, ↓reduceIte]
          split_ifs <;> rfl
    rw [hnone] at hsome
    simp at hsome
  · intro hfree
    cases h : findBiclique G i j with
    | none => rfl
    | some L =>
      obtain ⟨_, _, _, S, T, hST, _⟩ := hsound L h
      exact (hfree (hasBiclique_iff.mpr ⟨S, T, hST⟩)).elim


/-- `findBicliqueStep` is polynomial-time computable. -/
theorem computableInPolyTime_findBicliqueStep :
    ComputableInPolyTime
      (fun p : (ℕ × ℕ) × (List ℕ × List ℕ × Option (List ℕ)) =>
        findBicliqueStep p.1.1 p.1.2 p.2.1 p.2.2.1 p.2.2.2)
      (encPair (encPair encUnary encUnary)
        (encPair (encList encNat) (encPair (encList encNat) (encOption (encList encNat)))))
      (encOption (encList encNat)) := by
  let encIn := encPair (encPair encUnary encUnary)
    (encPair (encList encNat) (encPair (encList encNat) (encOption (encList encNat))))
  have heq : (fun p : (ℕ × ℕ) × (List ℕ × List ℕ × Option (List ℕ)) =>
        findBicliqueStep p.1.1 p.1.2 p.2.1 p.2.2.1 p.2.2.2) =
      fun p => if p.2.2.2.isSome then p.2.2.2
        else if p.2.1.length == p.1.1 && decide (p.1.2 ≤ p.2.2.1.length) then
          some (p.2.1 ++ p.2.2.1.take p.1.2)
        else if p.2.1.length == p.1.2 && decide (p.1.1 ≤ p.2.2.1.length) then
          some (p.2.2.1.take p.1.1 ++ p.2.1)
        else none := by
    funext ⟨⟨i, j⟩, ⟨A, B, acc⟩⟩
    cases acc <;> rfl
  rw [heq]
  have hi : ComputableInPolyTime (fun p : (ℕ × ℕ) × _ => p.1.1) encIn encUnary :=
    (fst encUnary encUnary).comp (fst _ _)
  have hj : ComputableInPolyTime (fun p : (ℕ × ℕ) × _ => p.1.2) encIn encUnary :=
    (snd encUnary encUnary).comp (fst _ _)
  have hA : ComputableInPolyTime (fun p : (ℕ × ℕ) × _ => p.2.1) encIn (encList encNat) :=
    (fst (encList encNat) _).comp (snd _ _)
  have hB : ComputableInPolyTime (fun p : (ℕ × ℕ) × _ => p.2.2.1) encIn (encList encNat) :=
    (fst (encList encNat) _).comp ((snd (encList encNat) _).comp (snd _ _))
  have hacc : ComputableInPolyTime (fun p : (ℕ × ℕ) × _ => p.2.2.2)
      encIn (encOption (encList encNat)) :=
    (snd (encList encNat) _).comp ((snd (encList encNat) _).comp (snd _ _))
  have hAlen : ComputableInPolyTime (fun p : (ℕ × ℕ) × _ => p.2.1.length) encIn encUnary :=
    (length_list encNat).comp hA
  have hBlen : ComputableInPolyTime (fun p : (ℕ × ℕ) × _ => p.2.2.1.length) encIn encUnary :=
    (length_list encNat).comp hB
  have hc1 : ComputableInPolyTime
      (fun p : (ℕ × ℕ) × _ => p.2.1.length == p.1.1 && decide (p.1.2 ≤ p.2.2.1.length))
      encIn encBool :=
    bool_and.comp ((unary_beq hAlen hi).prod (unary_le.comp (hj.prod hBlen)))
  have hc2 : ComputableInPolyTime
      (fun p : (ℕ × ℕ) × _ => p.2.1.length == p.1.2 && decide (p.1.1 ≤ p.2.2.1.length))
      encIn encBool :=
    bool_and.comp ((unary_beq hAlen hj).prod (unary_le.comp (hi.prod hBlen)))
  have hb1 : ComputableInPolyTime
      (fun p : (ℕ × ℕ) × _ => some (p.2.1 ++ p.2.2.1.take p.1.2))
      encIn (encOption (encList encNat)) :=
    (optionSome (encList encNat)).comp
      ((listAppend encNat).comp (hA.prod (listTakeWithInput hB hj)))
  have hb2 : ComputableInPolyTime
      (fun p : (ℕ × ℕ) × _ => some (p.2.2.1.take p.1.1 ++ p.2.1))
      encIn (encOption (encList encNat)) :=
    (optionSome (encList encNat)).comp
      ((listAppend encNat).comp ((listTakeWithInput hB hi).prod hA))
  exact ComputableInPolyTime.ite (optionIsSome hacc) hacc
    (ComputableInPolyTime.ite hc1 hb1 (ComputableInPolyTime.ite hc2 hb2 (const none)))


end Papers.arxiv_2308_00501
