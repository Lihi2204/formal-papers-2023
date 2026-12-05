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

public import PaperLib.Combinatorics.Digraph.Basic
public import Papers.arxiv_2312_11446.Choices

import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Zero Implications and the Directed Multigraph `D_B(X)`

This module formalizes Section 2.2 of Wallace Peaslee, Attila Sali, and Jun Yan, *An intermediate
case of exponential multivalued forbidden matrix configuration* (`arXiv:2312.11446v1`):

- **Definition 2.4 (`HasZeroImplication`)**: `0`-implication on support `X` under
  choice `B`, and its equivalence with valid `r`-columns (`r ≥ 3`).
- **Definition 2.5 (`zeroImpDigraph`)**: the directed multigraph `D_B(X)` with edge
  multiplicities `zeroImpMult`, total edge count `zeroImpEdgeCount`, soundness
  (`zeroImpDigraph_adj_imp_hasZeroImplication`), and exact edge count `2 * |X|.choose 3`
  for good choices (`zeroImpEdgeCount_eq_of_isGood`).
- **Figure 2 (`ExampleZeroImplications.tex`)**: `exampleGoodChoice5` on 5 vertices with 20 directed
  edges.

## Source correspondence

From `mainr_3.tex` (`arXiv:2312.11446v1`), Section 2.2 and Figure 2.

## Formalization Notes

None.
-/

public section

open Finset Function

namespace Papers.arxiv_2312_11446

section ZeroImplication

private lemma fin2_cases (x : Fin 2) : x = 0 ∨ x = 1 := by omega

private lemma card_triple {V : Type*} [DecidableEq V] {i j k : V}
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) : ({i, j, k} : Finset V).card = 3 := by
  rw [Finset.card_insert_of_notMem (by simp [hij, hik]), Finset.card_pair hjk]

/-- There is a *0-implication* from `i` to `j` on `X` under `B` if `i ≠ j` and every valid
`(0,1)`-column on `X` having `0` at `i` also has `0` at `j`. -/
@[expose] def HasZeroImplication {m : ℕ} (B : Choice (Fin m)) (X : Finset (Fin m))
    (i j : ↥X) : Prop :=
  i ≠ j ∧ ∀ c ∈ valid01Set B X, c i = 0 → c j = 0

/-- Equivalence between `HasZeroImplication` and implication on `validSupportSet B r X` for
`3 ≤ r` (the standing multivalued range of Definition 2.4). -/
theorem hasZeroImplication_iff_validSupportSet {m r : ℕ} (hr : 3 ≤ r) (B : Choice (Fin m))
    (X : Finset (Fin m)) (i j : ↥X) :
    HasZeroImplication B X i j ↔
      i ≠ j ∧ ∀ c ∈ validSupportSet B r X, (c i.1).1 = 0 → (c j.1).1 = 0 := by
  classical
  refine and_congr_right fun _ ↦ ⟨fun h c hc hci ↦ ?_, fun h f hf hfi ↦ ?_⟩
  · have hcm := mem_validSupportSet.1 hc
    let f : ↥X → Fin 2 := fun x ↦
      ⟨(c x.1).1, mem_support01.1 (hcm.2 ▸ x.2)⟩
    have hvc : IsValidCol (B.restrict X) f := fun s hs u ↦ by
      have hres := (isValidCol_iff_restrict_support01 B c).1 hcm.1
      have hsub : ∀ x : ↥X, x.1 ∈ support01 c := fun x ↦ hcm.2 ▸ x.2
      let emb : ↥X ↪ ↥(support01 c) :=
        ⟨fun x ↦ ⟨x.1, hsub x⟩, fun _ _ heq ↦
          Subtype.ext (congrArg (fun z : ↥(support01 c) ↦ z.1) heq)⟩
      let s' : Finset ↥(support01 c) := s.map emb
      have hs' : s'.card = 3 := by simpa [s'] using hs
      obtain ⟨v, hv⟩ := hres s' hs'
        ⟨⟨u.1.1, hsub u.1⟩, Finset.mem_map.2 ⟨u.1, u.2, rfl⟩⟩
      obtain ⟨v0, hv0, hv_eq⟩ := Finset.mem_map.1 v.2
      refine ⟨⟨v0, hv0⟩, fun heq ↦ hv ?_⟩
      have hlt : (c v.1.1).1 < 2 := mem_support01.1 v.1.2
      simp only [hlt, ↓reduceDIte]
      have hmap : s'.map ⟨Subtype.val, Subtype.val_injective⟩ =
          s.map ⟨Subtype.val, Subtype.val_injective⟩ := by
        rw [Finset.map_map]; rfl
      have hfb : (B.restrict (support01 c)).forbidsZeroAt s' hs'
          ⟨⟨u.1.1, hsub u.1⟩, Finset.mem_map.2 ⟨u.1, u.2, rfl⟩⟩ =
          (B.restrict X).forbidsZeroAt s hs u :=
        B.forbidsZeroAt_congr hmap (by simpa [s'] using hs) (by simpa using hs) rfl
      have hv_val : (v0.1 : Fin m) = (v.1.1 : Fin m) :=
        congrArg (fun z : ↥(support01 c) ↦ z.1) hv_eq
      have hvu : (v = ⟨⟨u.1.1, hsub u.1⟩, Finset.mem_map.2 ⟨u.1, u.2, rfl⟩⟩) ↔
          (⟨v0, hv0⟩ = u) :=
        ⟨fun h ↦ Subtype.ext (Subtype.ext
           (hv_val.trans (congrArg (fun z : s' ↦ (z.1.1 : Fin m)) h))),
         fun h ↦ Subtype.ext (Subtype.ext
           (hv_val.symm.trans (congrArg (fun z : s ↦ (z.1.1 : Fin m)) h)))⟩
      simp only [forbTripleVec_apply, hfb, hvu] at heq ⊢
      have hf_eq : (f v0).1 = (c v0.1).1 := rfl
      rw [hf_eq, hv_val] at heq
      exact heq
    exact congrArg Fin.val (h f (mem_valid01Set.2 hvc) (Fin.ext hci))
  · let c : Fin m → Fin r := fun k ↦
      if hk : k ∈ X then Fin.castLE (by omega : 2 ≤ r) (f ⟨k, hk⟩) else ⟨2, by omega⟩
    have hsupp : support01 c = X := by
      ext k; simp only [mem_support01, c]
      split_ifs with hk
      · simpa [hk] using (f ⟨k, hk⟩).2
      · refine ⟨fun hlt ↦ ?_, fun hk' ↦ (hk hk').elim⟩
        dsimp only at hlt; omega
    have hvc : IsValidCol B c := (isValidCol_iff_restrict_support01 B c).2 fun s hs u ↦ by
      have hsub : ∀ x : ↥(support01 c), x.1 ∈ X := fun x ↦ hsupp ▸ x.2
      let emb : ↥(support01 c) ↪ ↥X :=
        ⟨fun x ↦ ⟨x.1, hsub x⟩, fun _ _ heq ↦
          Subtype.ext (congrArg (fun z : ↥X ↦ z.1) heq)⟩
      let s' : Finset ↥X := s.map emb
      have hs' : s'.card = 3 := by simpa [s'] using hs
      obtain ⟨v, hv⟩ := (mem_valid01Set.1 hf) s' hs'
        ⟨⟨u.1.1, hsub u.1⟩, Finset.mem_map.2 ⟨u.1, u.2, rfl⟩⟩
      obtain ⟨v0, hv0, hv_eq⟩ := Finset.mem_map.1 v.2
      refine ⟨⟨v0, hv0⟩, fun heq ↦ hv ?_⟩
      have hlt : (c v0.1).1 < 2 := mem_support01.1 v0.2
      simp only [hlt, ↓reduceDIte] at heq
      have hmap : s'.map ⟨Subtype.val, Subtype.val_injective⟩ =
          s.map ⟨Subtype.val, Subtype.val_injective⟩ := by
        rw [Finset.map_map]; rfl
      have hfb : (B.restrict X).forbidsZeroAt s' hs'
          ⟨⟨u.1.1, hsub u.1⟩, Finset.mem_map.2 ⟨u.1, u.2, rfl⟩⟩ =
          (B.restrict (support01 c)).forbidsZeroAt s hs u :=
        B.forbidsZeroAt_congr hmap (by simpa [s'] using hs) (by simpa using hs) rfl
      have hv_val : (v0.1 : Fin m) = (v.1.1 : Fin m) := congrArg (fun z : ↥X ↦ z.1) hv_eq
      have hvu : (v = ⟨⟨u.1.1, hsub u.1⟩, Finset.mem_map.2 ⟨u.1, u.2, rfl⟩⟩) ↔
          (⟨v0, hv0⟩ = u) :=
        ⟨fun h ↦ Subtype.ext (Subtype.ext
           (hv_val.trans (congrArg (fun z : s' ↦ (z.1.1 : Fin m)) h))),
         fun h ↦ Subtype.ext (Subtype.ext
           (hv_val.symm.trans (congrArg (fun z : s ↦ (z.1.1 : Fin m)) h)))⟩
      simp only [forbTripleVec_apply, hfb, hvu] at heq ⊢
      have hcv0 : (c v0.1).1 = (f ⟨v0.1, hsub v0⟩).1 := by
        simp only [c, hsub v0, ↓reduceDIte, Fin.val_castLE]
      have hv_sub : (⟨v0.1, hsub v0⟩ : ↥X) = v.1 := hv_eq
      rw [← hv_sub, ← hcv0]
      exact heq
    have hc_mem : c ∈ validSupportSet B r X := mem_validSupportSet.2 ⟨hvc, hsupp⟩
    have hci : (c i.1).1 = 0 := by
      simp only [c, i.2, ↓reduceDIte, Fin.val_castLE, hfi, Fin.val_zero]
    have hcj := h c hc_mem hci
    have hcj' : (c j.1).1 = (f j).1 := by simp only [c, j.2, ↓reduceDIte, Fin.val_castLE]
    exact Fin.ext (hcj'.symm.trans hcj)

/-- The multiplicity of the directed edge `i → j` in `D_B(X)`: the number of `k ∈ X` distinct
from `i` and `j` such that on `{i, j, k}`, `B` forbids `0` at `i` and `1` at `j`. -/
@[expose] noncomputable def zeroImpMult {m : ℕ} (B : Choice (Fin m)) (X : Finset (Fin m))
    (i j : ↥X) : ℕ := by
  classical
  exact (Finset.univ.filter fun k : ↥X ↦
    ∃ (hij : i.1 ≠ j.1) (hik : i.1 ≠ k.1) (hjk : j.1 ≠ k.1),
      let s : Finset (Fin m) := {i.1, j.1, k.1}
      let hs : s.card = 3 := Finset.card_eq_three.mpr ⟨i.1, j.1, k.1, hij, hik, hjk, rfl⟩
      B.forbidsZeroAt s hs ⟨i.1, by simp [s]⟩ = true ∧
      B.forbidsZeroAt s hs ⟨j.1, by simp [s]⟩ = false).card

/-- The underlying directed graph `D_B(X)` of 0-implications on `X`. -/
@[expose] noncomputable def zeroImpDigraph {m : ℕ} (B : Choice (Fin m)) (X : Finset (Fin m)) :
    Digraph ↥X where
  Adj i j := 0 < zeroImpMult B X i j

/-- Adjacency in `zeroImpDigraph B X` iff positive edge multiplicity. -/
@[simp, grind =]
theorem zeroImpDigraph_adj {m : ℕ} (B : Choice (Fin m)) (X : Finset (Fin m)) (i j : ↥X) :
    (zeroImpDigraph B X).Adj i j ↔ 0 < zeroImpMult B X i j := Iff.rfl

/-- `zeroImpDigraph B X` is loopless. -/
theorem isLoopless_zeroImpDigraph {m : ℕ} (B : Choice (Fin m)) (X : Finset (Fin m)) :
    (zeroImpDigraph B X).IsLoopless := fun _ hi ↦ by
  classical
  rw [zeroImpDigraph_adj, zeroImpMult, Finset.card_pos] at hi
  obtain ⟨_, hk⟩ := hi
  exact (Finset.mem_filter.1 hk).2.choose rfl

/-- Total number of directed edges (counted with multiplicity) in `D_B(X)`. -/
@[expose] noncomputable def zeroImpEdgeCount {m : ℕ} (B : Choice (Fin m))
    (X : Finset (Fin m)) : ℕ :=
  ∑ i : ↥X, ∑ j : ↥X, zeroImpMult B X i j

/-- Every directed edge of `D_B(X)` induces a 0-implication on `X`. -/
theorem zeroImpDigraph_adj_imp_hasZeroImplication {m : ℕ} (B : Choice (Fin m))
    (X : Finset (Fin m)) {i j : ↥X} (hadj : (zeroImpDigraph B X).Adj i j) :
    HasZeroImplication B X i j := by
  classical
  rw [zeroImpDigraph_adj, zeroImpMult, Finset.card_pos] at hadj
  obtain ⟨k, hk⟩ := hadj
  obtain ⟨hij, hik, hjk, htrue, hfalse⟩ := (Finset.mem_filter.1 hk).2
  refine ⟨fun heq ↦ hij (congrArg Subtype.val heq), fun c hc hci ↦ ?_⟩
  have hcvalid := mem_valid01Set.1 hc
  let s : Finset ↥X := {i, j, k}
  have hs : s.card = 3 := card_triple (fun h ↦ hij (congrArg Subtype.val h))
    (fun h ↦ hik (congrArg Subtype.val h)) (fun h ↦ hjk (congrArg Subtype.val h))
  have hmap : s.map ⟨Subtype.val, Subtype.val_injective⟩ = {i.1, j.1, k.1} := by ext x; simp [s]
  by_contra hcj1; have hcj : c j = 1 := by omega
  rcases fin2_cases (c k) with hck | hck
  · obtain ⟨v, hv⟩ := hcvalid s hs ⟨j, by simp [s]⟩
    apply hv
    have hfb : (B.restrict X).forbidsZeroAt s hs ⟨j, by simp [s]⟩ = false :=
      (B.forbidsZeroAt_congr hmap (by simpa using hs) (card_triple hij hik hjk) rfl).trans hfalse
    simp only [forbTripleVec_apply, hfb]
    have hvmem : v.1 = i ∨ v.1 = j ∨ v.1 = k := by
      simpa only [Finset.mem_insert, Finset.mem_singleton] using
        (show v.1 ∈ ({i, j, k} : Finset ↥X) from v.2)
    rcases hvmem with hvi | hvj | hvk
    · have hne : v ≠ ⟨j, by simp [s]⟩ := fun h ↦
        hij (congrArg Subtype.val (hvi.symm.trans (congrArg Subtype.val h)))
      simp [hne, hvi, hci]
    · have heqv : v = ⟨j, by simp [s]⟩ := Subtype.ext hvj
      simp [heqv, hcj]
    · have hne : v ≠ ⟨j, by simp [s]⟩ := fun h ↦
        hjk (congrArg Subtype.val (hvk.symm.trans (congrArg Subtype.val h))).symm
      simp [hne, hvk, hck]
  · obtain ⟨v, hv⟩ := hcvalid s hs ⟨i, by simp [s]⟩
    apply hv
    have hfb : (B.restrict X).forbidsZeroAt s hs ⟨i, by simp [s]⟩ = true :=
      (B.forbidsZeroAt_congr hmap (by simpa using hs) (card_triple hij hik hjk) rfl).trans htrue
    simp only [forbTripleVec_apply, hfb]
    have hvmem : v.1 = i ∨ v.1 = j ∨ v.1 = k := by
      simpa only [Finset.mem_insert, Finset.mem_singleton] using
        (show v.1 ∈ ({i, j, k} : Finset ↥X) from v.2)
    rcases hvmem with hvi | hvj | hvk
    · have heqv : v = ⟨i, by simp [s]⟩ := Subtype.ext hvi
      simp [heqv, hci]
    · have hne : v ≠ ⟨i, by simp [s]⟩ := fun h ↦
        hij (congrArg Subtype.val (hvj.symm.trans (congrArg Subtype.val h))).symm
      simp [hne, hvj, hcj]
    · have hne : v ≠ ⟨i, by simp [s]⟩ := fun h ↦
        hik (congrArg Subtype.val (hvk.symm.trans (congrArg Subtype.val h))).symm
      simp [hne, hvk, hck]

/-- For a good choice `B`, `D_B(X)` has exactly `2 * X.card.choose 3` directed edges (counted with
multiplicity). -/
theorem zeroImpEdgeCount_eq_of_isGood {m : ℕ} {B : Choice (Fin m)} (hB : B.IsGood)
    (X : Finset (Fin m)) :
    zeroImpEdgeCount B X = 2 * X.card.choose 3 := by
  classical
  let P : ↥X × ↥X × ↥X → Prop := fun t ↦
    ∃ (hij : t.1.1 ≠ t.2.1.1) (hik : t.1.1 ≠ t.2.2.1) (hjk : t.2.1.1 ≠ t.2.2.1),
      let s : Finset (Fin m) := {t.1.1, t.2.1.1, t.2.2.1}
      B.forbidsZeroAt s (card_triple hij hik hjk) ⟨t.1.1, by simp [s]⟩ = true ∧
      B.forbidsZeroAt s (card_triple hij hik hjk) ⟨t.2.1.1, by simp [s]⟩ = false
  let E : Finset (↥X × ↥X × ↥X) := Finset.univ.filter P
  have hEcard : zeroImpEdgeCount B X = E.card := by
    rw [zeroImpEdgeCount]
    simp only [zeroImpMult, Finset.card_filter, E]
    rw [← Finset.sum_product', Finset.univ_product_univ, ← Finset.sum_product']
    have hprod2 : ((Finset.univ : Finset (↥X × ↥X)) ×ˢ (Finset.univ : Finset ↥X)) =
        (Finset.univ : Finset (↥X × ↥X × ↥X)).map
          ⟨fun t ↦ ((t.1, t.2.1), t.2.2), fun _ _ h ↦
            Prod.ext (congrArg (·.1.1) h) (Prod.ext (congrArg (·.1.2) h) (congrArg (·.2) h))⟩ := by
      ext ⟨⟨a, b⟩, c⟩
      simp only [Finset.mem_product, Finset.mem_univ, and_self, Finset.mem_map, true_and, true_iff]
      exact ⟨(a, b, c), rfl⟩
    rw [hprod2, Finset.sum_map]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    refine if_congr Iff.rfl rfl rfl
  let toSet : (↥X × ↥X × ↥X) → Finset (Fin m) := fun t ↦ {t.1.1, t.2.1.1, t.2.2.1}
  have hfib := Finset.card_eq_sum_card_fiberwise (f := toSet) (s := E)
    (t := X.powersetCard 3) fun t ht ↦ by
      obtain ⟨hij, hik, hjk, _⟩ := (Finset.mem_filter.1 ht).2
      exact Finset.mem_powersetCard.2 ⟨fun z hz ↦ by
        simp only [toSet, Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl | rfl <;> exact Subtype.coe_prop _, card_triple hij hik hjk⟩
  rw [hEcard, hfib]
  trans ∑ _s ∈ X.powersetCard 3, 2
  · refine Finset.sum_congr rfl fun s hs ↦ ?_
    obtain ⟨hsX, hscard⟩ := Finset.mem_powersetCard.1 hs
    let T := s.attach.filter fun u ↦ B.forbidsZeroAt s hscard u = true
    let F := s.attach.filter fun u ↦ B.forbidsZeroAt s hscard u = false
    have hTF_disj : Disjoint T F := Finset.disjoint_left.2 fun u hT hF ↦ by
      have ht := (Finset.mem_filter.1 hT).2
      have hf := (Finset.mem_filter.1 hF).2
      rw [ht] at hf; exact Bool.noConfusion hf
    have hTF_union : T ∪ F = s.attach := Finset.ext fun u ↦ by
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_attach, true_and, iff_true, T, F]
      cases B.forbidsZeroAt s hscard u <;> simp
    have hTF_sum : T.card + F.card = 3 := by
      rw [← Finset.card_union_of_disjoint hTF_disj, hTF_union, Finset.card_attach, hscard]
    obtain ⟨⟨uT, huT⟩, ⟨uF, huF⟩⟩ := hB s hscard
    have hTpos : 1 ≤ T.card :=
      Finset.card_pos.2 ⟨uT, Finset.mem_filter.2 ⟨Finset.mem_attach _ _, huT⟩⟩
    have hFpos : 1 ≤ F.card :=
      Finset.card_pos.2 ⟨uF, Finset.mem_filter.2 ⟨Finset.mem_attach _ _, huF⟩⟩
    have hTF_mul : T.card * F.card = 2 := by
      rcases (by omega : (T.card = 1 ∧ F.card = 2) ∨ (T.card = 2 ∧ F.card = 1)) with
        ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp [h1, h2]
    rw [← hTF_mul, ← Finset.card_product]
    refine Finset.card_bij
      (fun t ht ↦
        (⟨t.1.1, by have h := (Finset.mem_filter.1 ht).2; rw [← h]; simp [toSet]⟩,
         ⟨t.2.1.1, by have h := (Finset.mem_filter.1 ht).2; rw [← h]; simp [toSet]⟩))
      ?_ ?_ ?_
    · intro t ht
      obtain ⟨htE, hts⟩ := Finset.mem_filter.1 ht
      obtain ⟨hij, hik, hjk, htr, hfl⟩ := (Finset.mem_filter.1 htE).2
      have hu1 : (⟨t.1.1, by rw [← hts]; simp [toSet]⟩ : s) ∈ T :=
        Finset.mem_filter.2 ⟨Finset.mem_attach _ _,
          (B.forbidsZeroAt_congr hts (card_triple hij hik hjk) hscard rfl).symm.trans htr⟩
      have hu2 : (⟨t.2.1.1, by rw [← hts]; simp [toSet]⟩ : s) ∈ F :=
        Finset.mem_filter.2 ⟨Finset.mem_attach _ _,
          (B.forbidsZeroAt_congr hts (card_triple hij hik hjk) hscard rfl).symm.trans hfl⟩
      exact Finset.mem_product.2 ⟨hu1, hu2⟩
    · intro t₁ ht₁ t₂ ht₂ heq
      obtain ⟨ht₁E, hts₁⟩ := Finset.mem_filter.1 ht₁
      obtain ⟨ht₂E, hts₂⟩ := Finset.mem_filter.1 ht₂
      obtain ⟨hij₁, hik₁, hjk₁, _⟩ := (Finset.mem_filter.1 ht₁E).2
      obtain ⟨hij₂, hik₂, hjk₂, _⟩ := (Finset.mem_filter.1 ht₂E).2
      have h1 : t₁.1 = t₂.1 := Subtype.ext (congrArg (fun p : s × s ↦ p.1.1) heq)
      have h2 : t₁.2.1 = t₂.2.1 := Subtype.ext (congrArg (fun p : s × s ↦ p.2.1) heq)
      have hk_eq : t₁.2.2 = t₂.2.2 := by
        have hk1 : t₁.2.2.1 ∈ s \ {t₁.1.1, t₁.2.1.1} := Finset.mem_sdiff.2
          ⟨by rw [← hts₁]; simp [toSet], by simp [hik₁.symm, hjk₁.symm]⟩
        have hk2 : t₂.2.2.1 ∈ s \ {t₁.1.1, t₁.2.1.1} := Finset.mem_sdiff.2
          ⟨by rw [← hts₂]; simp [toSet], by
            have h1' : t₁.1.1 = t₂.1.1 := congrArg Subtype.val h1
            have h2' : t₁.2.1.1 = t₂.2.1.1 := congrArg Subtype.val h2
            simp [h1', h2', hik₂.symm, hjk₂.symm]⟩
        have hcard1 : (s \ {t₁.1.1, t₁.2.1.1}).card = 1 := by
          have hsub : {t₁.1.1, t₁.2.1.1} ⊆ s := by
            intro x hx; rw [← hts₁]
            rcases Finset.mem_insert.1 hx with rfl | hx'
            · simp [toSet]
            · rw [Finset.mem_singleton.1 hx']; simp [toSet]
          rw [Finset.card_sdiff_of_subset hsub, hscard, Finset.card_pair hij₁]
        obtain ⟨w, hw⟩ := Finset.card_eq_one.1 hcard1
        rw [hw, Finset.mem_singleton] at hk1 hk2
        exact Subtype.ext (hk1.trans hk2.symm)
      exact Prod.ext h1 (Prod.ext h2 hk_eq)
    · rintro ⟨u, v⟩ huv
      obtain ⟨huT, hvF⟩ := Finset.mem_product.1 huv
      have hu_tr : B.forbidsZeroAt s hscard u = true := (Finset.mem_filter.1 huT).2
      have hv_fl : B.forbidsZeroAt s hscard v = false := (Finset.mem_filter.1 hvF).2
      have huv_ne : u.1 ≠ v.1 := fun heq ↦ by
        have hv' : v = u := Subtype.ext heq.symm
        rw [hv', hu_tr] at hv_fl; exact Bool.noConfusion hv_fl
      have hcard1 : (s \ {u.1, v.1}).card = 1 := by
        have hsub : {u.1, v.1} ⊆ s :=
          Finset.insert_subset_iff.2 ⟨u.2, Finset.singleton_subset_iff.2 v.2⟩
        rw [Finset.card_sdiff_of_subset hsub, hscard, Finset.card_pair huv_ne]
      obtain ⟨w, hw⟩ := Finset.card_eq_one.1 hcard1
      have hwm : w ∈ s \ {u.1, v.1} := hw ▸ Finset.mem_singleton_self w
      obtain ⟨hws, hwn⟩ := Finset.mem_sdiff.1 hwm
      have huw : u.1 ≠ w := fun h ↦ hwn (by simp [h])
      have hvw : v.1 ≠ w := fun h ↦ hwn (by simp [h])
      have hseq : ({u.1, v.1, w} : Finset (Fin m)) = s := by
        refine Finset.eq_of_subset_of_card_le (fun x hx ↦ ?_)
          (by rw [card_triple huv_ne huw hvw, hscard])
        rcases Finset.mem_insert.1 hx with rfl | hx'
        · exact u.2
        · rcases Finset.mem_insert.1 hx' with rfl | hx''
          · exact v.2
          · rw [Finset.mem_singleton.1 hx'']; exact hws
      have hP : P (⟨u.1, hsX u.2⟩, ⟨v.1, hsX v.2⟩, ⟨w, hsX hws⟩) :=
        ⟨huv_ne, huw, hvw,
          (B.forbidsZeroAt_congr hseq (card_triple huv_ne huw hvw) hscard rfl).trans hu_tr,
          (B.forbidsZeroAt_congr hseq (card_triple huv_ne huw hvw) hscard rfl).trans hv_fl⟩
      exact ⟨(⟨u.1, hsX u.2⟩, ⟨v.1, hsX v.2⟩, ⟨w, hsX hws⟩),
        Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _, hP⟩, hseq⟩, rfl⟩
  · simp [Finset.card_powersetCard, mul_comm]

/-- The 5-vertex good choice from Figure 2 (`ExampleZeroImplications.tex`), where `{0,1,2}` has
`A₁` (`0 → 1, 0 → 2`), triples split across `{0,1,2}` and `{3,4}` direct from `{0,1,2}` to
`{3,4}`, and `{i,3,4}` (`i < 3`) directs `i → 3, i → 4`. -/
@[expose] def exampleGoodChoice5 : Choice (Fin 5) where
  forbidsZeroAt s _ u :=
    if (s.filter fun x : Fin 5 ↦ x.1 < 3).card = 3 then decide (u.1 = 0) else decide (u.1 < 3)

/-- `exampleGoodChoice5` is a good choice. -/
theorem isGood_exampleGoodChoice5 : exampleGoodChoice5.IsGood := by
  intro s hs
  obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := Finset.card_eq_three.1 hs
  by_cases h3 : (({a, b, c} : Finset (Fin 5)).filter fun x ↦ x.1 < 3).card = 3
  · have hfilt : (({a, b, c} : Finset (Fin 5)).filter fun x ↦ x.1 < 3) = {a, b, c} :=
      Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _)
        (by rw [h3, card_triple hab hac hbc])
    have ha_mem : a ∈ ({a, b, c} : Finset (Fin 5)).filter fun x ↦ x.1 < 3 := by rw [hfilt]; simp
    have hb_mem : b ∈ ({a, b, c} : Finset (Fin 5)).filter fun x ↦ x.1 < 3 := by rw [hfilt]; simp
    have hc_mem : c ∈ ({a, b, c} : Finset (Fin 5)).filter fun x ↦ x.1 < 3 := by rw [hfilt]; simp
    have ha : a.1 < 3 := (Finset.mem_filter.1 ha_mem).2
    have hb : b.1 < 3 := (Finset.mem_filter.1 hb_mem).2
    have hc : c.1 < 3 := (Finset.mem_filter.1 hc_mem).2
    have hset : ({a, b, c} : Finset (Fin 5)) = {0, 1, 2} := by
      refine Finset.eq_of_subset_of_card_le (fun x hx ↦ ?_)
        (by rw [card_triple hab hac hbc]; decide)
      rcases Finset.mem_insert.1 hx with hxa | hx1
      · rw [hxa]; fin_cases a <;> simp at ha ⊢
      · rcases Finset.mem_insert.1 hx1 with hxb | hx2
        · rw [hxb]; fin_cases b <;> simp at hb ⊢
        · rw [Finset.mem_singleton.1 hx2]; fin_cases c <;> simp at hc ⊢
    exact ⟨⟨⟨0, hset ▸ by simp⟩, by simp [exampleGoodChoice5, h3]⟩,
      ⟨⟨1, hset ▸ by simp⟩, by simp [exampleGoodChoice5, h3]⟩⟩
  · have hpos1 : ∃ u ∈ ({a, b, c} : Finset (Fin 5)), u.1 < 3 := by
      by_contra hnone; push Not at hnone
      have ha3 : 3 ≤ a.1 := hnone a (by simp)
      have hb3 : 3 ≤ b.1 := hnone b (by simp)
      have hc3 : 3 ≤ c.1 := hnone c (by simp)
      omega
    have hpos2 : ∃ v ∈ ({a, b, c} : Finset (Fin 5)), 3 ≤ v.1 := by
      by_contra hnone; push Not at hnone
      apply h3
      have hsub : ({a, b, c} : Finset (Fin 5)) ⊆
          ({a, b, c} : Finset (Fin 5)).filter fun x ↦ x.1 < 3 :=
        fun x hx ↦ Finset.mem_filter.2 ⟨hx, hnone x hx⟩
      have hcard_le : ({a, b, c} : Finset (Fin 5)).card ≤
          (({a, b, c} : Finset (Fin 5)).filter fun x ↦ x.1 < 3).card :=
        Finset.card_le_card hsub
      rw [card_triple hab hac hbc] at hcard_le
      exact le_antisymm ((Finset.card_filter_le _ _).trans_eq (card_triple hab hac hbc)) hcard_le
    obtain ⟨u, hu, hu3⟩ := hpos1
    obtain ⟨v, hv, hv3⟩ := hpos2
    exact ⟨⟨⟨u, hu⟩, by
        simp only [exampleGoodChoice5, h3, ↓reduceIte, decide_eq_true_eq]
        exact hu3⟩,
      ⟨⟨v, hv⟩, by
        simp only [exampleGoodChoice5, h3, ↓reduceIte, decide_eq_false_iff_not]
        omega⟩⟩

/-- On `Finset.univ : Finset (Fin 5)`, `exampleGoodChoice5` produces `20` directed edges. -/
theorem zeroImpEdgeCount_exampleGoodChoice5 :
    zeroImpEdgeCount exampleGoodChoice5 Finset.univ = 20 := by
  rw [zeroImpEdgeCount_eq_of_isGood isGood_exampleGoodChoice5]; decide

end ZeroImplication

end Papers.arxiv_2312_11446
