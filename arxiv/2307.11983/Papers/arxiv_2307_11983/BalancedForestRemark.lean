module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiutao Zhu, Yaojun Chen, "Extremal Problems
   for a Matching and Any Other Graph", arXiv:2307.11983 (v1), https://arxiv.org/abs/2307.11983,
   DOI: https://doi.org/10.1002/jgt.23210. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2307_11983.Defs

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Exact Value of $\mathrm{ex}(p - 1, \mathcal{F}[p - 1])$ for Balanced Forests

This module proves the Bushaw–Kettle covering dichotomy determining
$\mathrm{ex}(p - 1, \mathcal{F}[p - 1]) \in \{0, \binom{p - 1}{2}\}$ for balanced forests on
$2p$ vertices ($p \ge 2$) under standard Lean axioms.

## Main declarations

- `exists_hasMatchingOfSize_or_isCovering_of_isAcyclic`
- `remark9_balancedForest_coveringExtremal_of_hasMatchingOfSize`
- `exists_covering_one_edge_of_not_hasMatchingOfSize`
- `remark9_balancedForest_coveringExtremal_eq_zero_of_not_hasMatchingOfSize`

## Source correspondence

Corresponds to `arXiv:2307.11983v1` (`main.tex`, Section 4):
- Remark 2 (`main.tex:268–270`, citing Bushaw–Kettle Lemmas 3.4 and 3.5):
  `remark9_balancedForest_coveringExtremal_of_hasMatchingOfSize`,
  `exists_covering_one_edge_of_not_hasMatchingOfSize`,
  `remark9_balancedForest_coveringExtremal_eq_zero_of_not_hasMatchingOfSize`.

## Formalization Notes

None in this module.
-/

public section

namespace Papers.arxiv_2307_11983

open Finset SimpleGraph

section Remark9

/-- No graph admitting a matching of size `k + 1` can have a vertex covering of size at most `k`. -/
theorem not_isCovering_of_hasMatchingOfSize_succ {W : Type*} {F : SimpleGraph W} {k : ℕ}
    (hm : F.HasMatchingOfSize (k + 1)) {S : Finset W} (hS : IsCovering F S) : ¬ S.card ≤ k := by
  classical
  intro hle
  obtain ⟨M, hM, hMcard⟩ := hm
  have hex : ∀ e : M, ∃ v ∈ S, v ∈ e.1 := fun ⟨e, he⟩ ↦ by
    induction e using Sym2.ind with | _ u v =>
    rcases isCovering_iff.mp hS (F.mem_edgeSet.mp (hM.1 he)) with hu | hv
    exacts [⟨u, hu, Sym2.mem_mk_left u v⟩, ⟨v, hv, Sym2.mem_mk_right u v⟩]
  choose f hfS hfe using hex
  have hcard_le : Fintype.card M ≤ S.card := by
    simpa [Fintype.card_coe] using Fintype.card_le_of_injective (fun e : M ↦ (⟨f e, hfS e⟩ : S))
      fun e₁ e₂ h ↦ Subtype.ext (hM.eq_of_mem e₁.2 e₂.2 (hfe e₁)
        ((show f e₁ = f e₂ from congrArg Subtype.val h) ▸ hfe e₂))
  rw [Fintype.card_coe, hMcard] at hcard_le
  omega

/-- Every nonempty, non-edgeless finite forest has a degree-1 leaf vertex. -/
theorem exists_unique_adj_of_isAcyclic_ne_bot {W : Type*} [Finite W] {F : SimpleGraph W}
    (hF : F.IsAcyclic) (hne : F ≠ ⊥) : ∃ w u : W, F.Adj w u ∧ ∀ z : W, F.Adj w z → z = u := by
  classical
  have := Fintype.ofFinite W
  obtain ⟨a, b, hab⟩ : ∃ a b : W, F.Adj a b := by
    by_contra hno
    push Not at hno
    exact hne (SimpleGraph.ext (funext fun a ↦ funext fun b ↦
      propext ⟨fun h ↦ (hno a b h).elim, False.elim⟩))
  let C := F.connectedComponentMk a
  have hnt : Nontrivial C.supp := ⟨⟨⟨a, rfl⟩, ⟨b, (ConnectedComponent.sound hab.reachable).symm⟩,
    fun h ↦ hab.ne (congrArg Subtype.val h)⟩⟩
  obtain ⟨⟨w, hw⟩, hdeg⟩ := (hF.isTree_connectedComponent C).exists_vert_degree_one_of_nontrivial
  obtain ⟨⟨u, _⟩, hadj_wu, huniq⟩ := degree_eq_one_iff_existsUnique_adj.mp hdeg
  exact ⟨w, u, hadj_wu, fun z hwz ↦ congrArg Subtype.val
    (huniq ⟨z, (ConnectedComponent.sound hwz.reachable).symm.trans hw⟩ hwz)⟩

/-- **König's theorem for finite forests**: every finite acyclic graph `F` either admits a matching
of size `k + 1` or admits a vertex covering of size at most `k`. -/
theorem exists_hasMatchingOfSize_or_isCovering_of_isAcyclic :
    ∀ (n : ℕ) {W : Type*} [Fintype W] {F : SimpleGraph W},
      Fintype.card W = n → F.IsAcyclic → ∀ k : ℕ,
        F.HasMatchingOfSize (k + 1) ∨ ∃ S : Finset W, IsCovering F S ∧ S.card ≤ k := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro W _ F hcard hF k
    classical
    by_cases hbot : F = ⊥
    · subst hbot
      exact Or.inr ⟨∅, by simp [isCovering_iff], Nat.zero_le k⟩
    obtain ⟨w, u, hwu, huniq⟩ := exists_unique_adj_of_isAcyclic_ne_bot hF hbot
    cases k with
    | zero => exact Or.inl ⟨{s(w, u)}, ⟨by simp [hwu], by simp⟩, Finset.card_singleton _⟩
    | succ m =>
      have h2le : 2 ≤ Fintype.card W := by
        simpa [Finset.card_pair hwu.ne'] using Finset.card_le_univ ({u, w} : Finset W)
      let U' : Set W := (↑({u, w} : Finset W) : Set W)ᶜ
      rcases ih (n - 2) (by omega)
        (by rw [Fintype.card_congr (Equiv.subtypeEquivRight
              (q := fun x ↦ ¬ x ∈ ({u, w} : Finset W)) fun x ↦ by simp [U']),
            Fintype.card_subtype_compl (fun x ↦ x ∈ ({u, w} : Finset W)),
            Fintype.card_coe, Finset.card_pair hwu.ne', hcard])
        (hF.induce U') m with ⟨M', hM', hM'card⟩ | ⟨S', hS'cov, hS'card⟩
      · left
        let emb : Sym2 U' ↪ Sym2 W :=
          ⟨Sym2.map Subtype.val, Sym2.map.injective Subtype.val_injective⟩
        have hmemU' {e' : Sym2 U'} {z : W} (hz : z ∈ emb e') : z ∈ U' := by
          rcases Sym2.mem_map.mp hz with ⟨z', _, rfl⟩
          exact z'.2
        have hdisj_wu {e' : Sym2 U'} : Disjoint (s(w, u) : Set W) (emb e' : Set W) :=
          Set.disjoint_left.mpr fun z hz₁ hz₂ ↦ by
            rcases Sym2.mem_iff.mp hz₁ with rfl | rfl <;> exact hmemU' hz₂ (by simp)
        refine ⟨insert s(w, u) (M'.map emb), ⟨fun e he ↦ ?_, fun e₁ he₁ e₂ he₂ hne ↦ ?_⟩, ?_⟩
        · rcases Finset.mem_insert.mp (Finset.mem_coe.mp he) with rfl | heM
          · exact hwu
          rcases Finset.mem_map.mp heM with ⟨e', he', rfl⟩
          induction e' using Sym2.ind
          exact hM'.1 he'
        · rcases Finset.mem_insert.mp (Finset.mem_coe.mp he₁) with rfl | he₁M <;>
            rcases Finset.mem_insert.mp (Finset.mem_coe.mp he₂) with rfl | he₂M
          · exact (hne rfl).elim
          · rcases Finset.mem_map.mp he₂M with ⟨e', _, rfl⟩; exact hdisj_wu
          · rcases Finset.mem_map.mp he₁M with ⟨e', _, rfl⟩; exact hdisj_wu.symm
          · rcases Finset.mem_map.mp he₁M with ⟨e₁', he₁', rfl⟩
            rcases Finset.mem_map.mp he₂M with ⟨e₂', he₂', rfl⟩
            refine Set.disjoint_left.mpr fun z hz₁ hz₂ ↦ ?_
            have hzU' := hmemU' hz₁
            have hlift {e' : Sym2 U'} (hz : z ∈ emb e') : (⟨z, hzU'⟩ : U') ∈ e' := by
              rcases Sym2.mem_map.mp hz with ⟨z', hz', hzz'⟩
              exact (Subtype.ext hzz' : z' = ⟨z, hzU'⟩) ▸ hz'
            exact Set.disjoint_left.mp
              (hM'.2 he₁' he₂' fun h ↦ hne (congrArg emb h)) (hlift hz₁) (hlift hz₂)
        · rw [Finset.card_insert_of_notMem, Finset.card_map, hM'card]
          rw [Finset.mem_map]
          rintro ⟨e', -, heq⟩
          exact hmemU' (heq ▸ Sym2.mem_mk_left w u) (by simp)
      · right
        refine ⟨insert u (S'.map (Function.Embedding.subtype _)), fun x y hxy ↦ ?_,
          (Finset.card_insert_le _ _).trans (by rw [Finset.card_map]; omega)⟩
        by_cases hxu : x = u; · subst hxu; exact Or.inl (by simp)
        by_cases hyu : y = u; · subst hyu; exact Or.inr (by simp)
        by_cases hxw : x = w; · exact (hyu (huniq y (hxw ▸ hxy))).elim
        by_cases hyw : y = w; · exact (hxu (huniq x (hyw ▸ hxy.symm))).elim
        have hxU' : x ∈ U' := by simp [U', hxu, hxw]
        have hyU' : y ∈ U' := by simp [U', hyu, hyw]
        rcases isCovering_iff.mp hS'cov (show (F.induce U').Adj
            ⟨x, hxU'⟩ ⟨y, hyU'⟩ from hxy) with hxS' | hyS'
        exacts [Or.inl (Finset.mem_coe.mpr (Finset.mem_insert_of_mem
          (Finset.mem_map.mpr ⟨⟨x, hxU'⟩, hxS', rfl⟩))), Or.inr (Finset.mem_coe.mpr
          (Finset.mem_insert_of_mem (Finset.mem_map.mpr ⟨⟨y, hyU'⟩, hyS', rfl⟩)))]

private lemma not_exists_isIndepCovering_pred_of_isBalancedForest {W : Type*} [Fintype W]
    {F : SimpleGraph W} (hF : IsBalancedForest F) {p : ℕ} (hp : 2 ≤ p)
    (hcard : Fintype.card W = 2 * p) : ¬ ∃ S : Finset W, IsIndepCovering F S ∧ S.card ≤ p - 1 := by
  apply not_isCovering_of_lt_minIndepCovering
  rw [hF.minIndepCovering_eq, hcard, show 2 * p / 2 = p by omega]
  exact Nat.cast_lt.mpr (by omega)

/-- For any balanced forest `F` on `2 * p` vertices (`p ≥ 2`), every graph in
`coveringFamily F (p - 1)` has at least one edge, so `⊥` is `coveringFamily F (p - 1)`-free. -/
theorem isFamilyFree_coveringFamily_bot {W : Type*} [Fintype W] {F : SimpleGraph W}
    (hF : IsBalancedForest F) {p : ℕ} (hp : 2 ≤ p) (hcard : Fintype.card W = 2 * p) :
    IsFamilyFree (coveringFamily F (p - 1)) (⊥ : SimpleGraph (Fin (p - 1))) := by
  classical
  intro K hK ⟨g⟩
  by_cases hex : ∃ S : Finset W, IsCovering F S ∧ S.card ≤ p - 1
  · rw [coveringFamily_of_exists F (p - 1) hex] at hK
    rcases hK with ⟨S, ⟨hScov, hScard⟩, rfl⟩
    let g' := g.comp (toFinGraphIso (F.induce (S : Set W))).toCopy
    exact not_exists_isIndepCovering_pred_of_isBalancedForest hF hp hcard
      ⟨S, ⟨hScov, fun u hu v hv _ hadj ↦
        g'.toHom.map_adj (show (F.induce (S : Set W)).Adj ⟨u, hu⟩ ⟨v, hv⟩ from hadj)⟩, hScard⟩
  · rw [coveringFamily_of_not_exists F (p - 1) hex] at hK
    rcases hK with rfl
    exact g.toHom.map_adj
      (show (⊤ : SimpleGraph (Fin ((p - 1) + 1))).Adj ⟨0, by omega⟩ ⟨1, by omega⟩ from by simp)

/-- When a finite graph `F` admits a matching of size `p` (`2 ≤ p`),
$\mathrm{ex}(p - 1, \mathcal{F}[p - 1]) = \binom{p - 1}{2}$. -/
theorem remark9_balancedForest_coveringExtremal_of_hasMatchingOfSize {W : Type*} [Fintype W]
    {F : SimpleGraph W} {p : ℕ} (hp : 2 ≤ p) (hmatch : F.HasMatchingOfSize p) :
    familyExtremalNumber (p - 1) (coveringFamily F (p - 1)) = (p - 1).choose 2 := by
  classical
  have hnot : ¬ ∃ S : Finset W, IsCovering F S ∧ S.card ≤ p - 1 := fun ⟨S, hScov, hScard⟩ ↦
    not_isCovering_of_hasMatchingOfSize_succ (by rwa [show (p - 1) + 1 = p by omega]) hScov hScard
  have htop_card : #(⊤ : SimpleGraph (Fin (p - 1))).edgeFinset = (p - 1).choose 2 := by
    simpa [Fintype.card_fin] using (card_edgeFinset_top_eq_card_choose_two (V := Fin (p - 1)))
  refine le_antisymm ?_ ?_
  · rw [familyExtremalNumber_le_iff_of_card_eq (Fintype.card_fin (p - 1))]
    exact fun H _ _ ↦ (Finset.card_le_card (edgeFinset_mono le_top)).trans (le_of_eq htop_card)
  · have hfree : IsFamilyFree (coveringFamily F (p - 1)) (⊤ : SimpleGraph (Fin (p - 1))) := by
      rw [coveringFamily_of_not_exists F (p - 1) hnot, isFamilyFree_singleton]
      rintro ⟨f⟩
      have hle := Fintype.card_le_of_injective f f.injective
      simp at hle
    exact htop_card ▸ card_edgeFinset_le_familyExtremalNumber (Fintype.card_fin (p - 1)) hfree

private lemma fin_two_ne_eq_of_ne {a b x : Fin 2} (hab : a ≠ b) (hxa : x ≠ a) : x = b := by
  fin_cases a <;> fin_cases b <;> fin_cases x <;> simp_all

private lemma isBridge_of_isAcyclic {W : Type*} {T : SimpleGraph W} (hT : T.IsAcyclic)
    {u v : W} (huv : T.Adj u v) : ¬ (T.deleteEdges {s(u, v)}).Reachable u v :=
  isBridge_iff.mp (isAcyclic_iff_forall_isBridge.mp hT huv)

private lemma exists_covering_one_edge_of_isBalancedTree_not_pm {W : Type*} [Fintype W]
    {T : SimpleGraph W} (hT : IsBalancedTree T) (q : ℕ) (hcard : Fintype.card W = 2 * q)
    (hnomatch : ¬ T.HasMatchingOfSize q) :
    ∃ S : Finset W, IsCovering T S ∧ S.card ≤ q - 1 ∧
      ∃ u v : W, u ∈ S ∧ v ∈ S ∧ T.Adj u v ∧
        ∀ x ∈ S, ∀ y ∈ S, T.Adj x y → (x = u ∧ y = v) ∨ (x = v ∧ y = u) := by
  classical
  obtain ⟨c, _⟩ := hT.2
  have hcol_q : ∀ k : Fin 2, #{w : W | c w = k} = q := fun k ↦ by
    have := hT.card_colorClass_eq_half c
    rw [hcard, show 2 * q / 2 = q by omega] at this
    rcases Fin.exists_fin_two.mp ⟨k, rfl⟩ with rfl | rfl
    · exact this.1
    · exact this.2
  have hcol_ne_iff {k : Fin 2} (w : W) : c w ≠ k ↔ c w = 1 - k := by
    rcases Fin.exists_fin_two.mp ⟨k, rfl⟩ with rfl | rfl <;>
      rcases Fin.exists_fin_two.mp ⟨c w, rfl⟩ with h | h <;> simp [h]
  let side (u v : W) : Finset W :=
    Finset.univ.filter fun w ↦ (T.deleteEdges {s(u, v)}).Reachable w u
  have hside_disj {u v : W} (huv : T.Adj u v) : Disjoint (side u v) (side v u) :=
    Finset.disjoint_left.mpr fun w hwu hwv ↦
      isBridge_of_isAcyclic hT.1.isAcyclic huv
        ((Finset.mem_filter.mp hwu).2.symm.trans (by
          simpa [Sym2.eq_swap] using (Finset.mem_filter.mp hwv).2))
  have hside_union {u v : W} (huv : T.Adj u v) : side u v ∪ side v u = Finset.univ := by
    ext w
    simp only [Finset.mem_union, Finset.mem_univ, iff_true, side, Finset.mem_filter, true_and]
    obtain ⟨p⟩ := hT.1.connected w u
    have hpath : ∀ {a b : W} (r : T.Walk a b), b = u →
        (T.deleteEdges {s(u, v)}).Reachable a u ∨ (T.deleteEdges {s(v, u)}).Reachable a v := by
      intro a b r
      induction r with
      | nil => rintro rfl; exact Or.inl (Reachable.refl _)
      | @cons x y z hxy r' ih =>
        intro hz
        by_cases heq : s(x, y) = s(u, v)
        · rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact Or.inl (Reachable.refl _)
          · exact Or.inr (Reachable.refl _)
        · have hadj1 : (T.deleteEdges {s(u, v)}).Adj x y :=
            deleteEdges_adj.mpr ⟨hxy, fun h ↦ heq (Set.mem_singleton_iff.mp h)⟩
          have hadj2 : (T.deleteEdges {s(v, u)}).Adj x y :=
            deleteEdges_adj.mpr ⟨hxy, fun h ↦ heq (by
              simpa [Sym2.eq_swap] using Set.mem_singleton_iff.mp h)⟩
          rcases ih hz with h1 | h2
          · exact Or.inl (hadj1.reachable.trans h1)
          · exact Or.inr (hadj2.reachable.trans h2)
    exact hpath p rfl
  have hside_cross {u v x y : W} (huv : T.Adj u v) (hx : x ∈ side u v) (hy : y ∈ side v u)
      (hxy : T.Adj x y) : (x = u ∧ y = v) ∨ (x = v ∧ y = u) := by
    by_contra hne
    have hse : s(x, y) ≠ s(u, v) := fun h ↦ hne (Sym2.eq_iff.mp h)
    have hadj_del : (T.deleteEdges {s(u, v)}).Adj x y :=
      deleteEdges_adj.mpr ⟨hxy, fun h ↦ hse (Set.mem_singleton_iff.mp h)⟩
    have hreach : (T.deleteEdges {s(u, v)}).Reachable u v :=
      ((Finset.mem_filter.mp hx).2.symm.trans hadj_del.reachable).trans
        (by simpa [Sym2.eq_swap] using (Finset.mem_filter.mp hy).2)
    exact isBridge_of_isAcyclic hT.1.isAcyclic huv hreach
  let diff (u v : W) : ℤ :=
    (#{w ∈ side u v | c w = c u} : ℤ) - (#{w ∈ side u v | c w ≠ c u} : ℤ)
  have hcol_split {u v : W} (huv : T.Adj u v) (k : Fin 2) :
      #{w ∈ side u v | c w = k} + #{w ∈ side v u | c w = k} = q := by
    rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter_filter (hside_disj huv)),
      ← Finset.filter_union, hside_union huv]
    exact hcol_q k
  have hdiff_symm {u v : W} (huv : T.Adj u v) : diff u v = diff v u := by
    have hcne : c u ≠ c v := c.valid huv
    have hcu : c v = 1 - c u := (hcol_ne_iff v).mp hcne.symm
    have hcv : c u = 1 - c v := (hcol_ne_iff u).mp hcne
    have h1 := hcol_split huv (c u)
    have h2 := hcol_split huv (c v)
    have hne1 : #{w ∈ side u v | c w ≠ c u} = #{w ∈ side u v | c w = c v} := by
      congr 1; ext w; simp [hcol_ne_iff, hcu]
    have hne2 : #{w ∈ side v u | c w ≠ c v} = #{w ∈ side v u | c w = c u} := by
      congr 1; ext w; simp [hcol_ne_iff, hcv]
    dsimp only [diff]
    rw [hne1, hne2]
    omega
  by_cases hneg : ∃ u v : W, T.Adj u v ∧ diff u v < 0
  · obtain ⟨u, v, huv, hlt⟩ := hneg
    let S₁ := (side u v).filter fun w ↦ c w = c u
    let S₂ := (side v u).filter fun w ↦ c w = c v
    have hdisjS : Disjoint S₁ S₂ := Finset.disjoint_filter_filter (hside_disj huv)
    have huS : u ∈ S₁ ∪ S₂ := Finset.mem_union_left _
      (Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ u, Reachable.refl u⟩, rfl⟩)
    have hvS : v ∈ S₁ ∪ S₂ := Finset.mem_union_right _
      (Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ v, Reachable.refl v⟩, rfl⟩)
    have hScard : (S₁ ∪ S₂).card ≤ q - 1 := by
      rw [Finset.card_union_of_disjoint hdisjS]
      have h2 := hcol_split huv (c v)
      have hcu : c v = 1 - c u := (hcol_ne_iff v).mp (c.valid huv).symm
      have hne1 : #{w ∈ side u v | c w ≠ c u} = #{w ∈ side u v | c w = c v} := by
        congr 1; ext w; simp [hcol_ne_iff, hcu]
      dsimp only [diff] at hlt
      rw [hne1] at hlt
      dsimp only [S₁, S₂]
      omega
    have hScov : IsCovering T (S₁ ∪ S₂) := by
      intro x y hxy
      have hxu : x ∈ side u v ∨ x ∈ side v u := by
        rw [← Finset.mem_union, hside_union huv]; exact Finset.mem_univ x
      have hyu : y ∈ side u v ∨ y ∈ side v u := by
        rw [← Finset.mem_union, hside_union huv]; exact Finset.mem_univ y
      rcases hxu with hx1 | hx2 <;> rcases hyu with hy1 | hy2
      · by_cases hcx : c x = c u
        · exact Or.inl (Finset.mem_coe.mpr (Finset.mem_union_left _
            (Finset.mem_filter.mpr ⟨hx1, hcx⟩)))
        · have hcy : c y = c u :=
            (fin_two_ne_eq_of_ne (c.valid hxy) (Ne.symm hcx)).symm
          exact Or.inr (Finset.mem_coe.mpr (Finset.mem_union_left _
            (Finset.mem_filter.mpr ⟨hy1, hcy⟩)))
      · rcases hside_cross huv hx1 hy2 hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact Or.inl (Finset.mem_coe.mpr huS)
        · exact Or.inl (Finset.mem_coe.mpr hvS)
      · rcases hside_cross huv hy1 hx2 hxy.symm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact Or.inl (Finset.mem_coe.mpr hvS)
        · exact Or.inl (Finset.mem_coe.mpr huS)
      · by_cases hcx : c x = c v
        · exact Or.inl (Finset.mem_coe.mpr (Finset.mem_union_right _
            (Finset.mem_filter.mpr ⟨hx2, hcx⟩)))
        · have hcy : c y = c v :=
            (fin_two_ne_eq_of_ne (c.valid hxy) (Ne.symm hcx)).symm
          exact Or.inr (Finset.mem_coe.mpr (Finset.mem_union_right _
            (Finset.mem_filter.mpr ⟨hy2, hcy⟩)))
    refine ⟨S₁ ∪ S₂, hScov, hScard, u, v, huS, hvS, huv, fun x hx y hy hxy ↦ ?_⟩
    rcases Finset.mem_union.mp hx with hx1 | hx2 <;> rcases Finset.mem_union.mp hy with hy1 | hy2
    · exact (c.valid hxy
        ((Finset.mem_filter.mp hx1).2.trans (Finset.mem_filter.mp hy1).2.symm)).elim
    · exact hside_cross huv (Finset.mem_filter.mp hx1).1 (Finset.mem_filter.mp hy2).1 hxy
    · rcases hside_cross huv (Finset.mem_filter.mp hy1).1 (Finset.mem_filter.mp hx2).1 hxy.symm
        with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact Or.inr ⟨rfl, rfl⟩
      · exact Or.inl ⟨rfl, rfl⟩
    · exact (c.valid hxy
        ((Finset.mem_filter.mp hx2).2.trans (Finset.mem_filter.mp hy2).2.symm)).elim
  · exfalso
    push Not at hneg
    have hpart_erase (a : W) :
        (T.neighborFinset a).biUnion (fun b ↦ side b a) = Finset.univ.erase a := by
      ext w
      simp only [Finset.mem_biUnion, mem_neighborFinset, Finset.mem_erase, Finset.mem_univ,
        and_true, side, Finset.mem_filter, true_and]
      constructor
      · rintro ⟨b, hab, hreach⟩ rfl
        exact isBridge_of_isAcyclic hT.1.isAcyclic hab (by simpa [Sym2.eq_swap] using hreach)
      · intro hwa
        obtain ⟨p⟩ := hT.1.connected a w
        have hp_ne : ¬ p.toPath.1.Nil := fun hnil ↦ hwa (Walk.Nil.eq hnil).symm
        cases hp : p.toPath.1 with
        | nil => exact (hp_ne (hp ▸ Walk.Nil.nil)).elim
        | @cons _ b _ hab r =>
          refine ⟨b, hab, ?_⟩
          have ha_not : a ∉ r.support := by
            have hnd := (hp ▸ p.toPath.2).support_nodup
            rw [Walk.support_cons, List.nodup_cons] at hnd
            exact hnd.1
          have hr_del : (T.deleteEdges {s(b, a)}).Reachable b w :=
            ⟨r.transfer (T.deleteEdges {s(b, a)}) fun e he ↦ by
              rw [SimpleGraph.edgeSet_deleteEdges]
              exact ⟨r.edges_subset_edgeSet he, fun hmem ↦ by
                rw [Set.mem_singleton_iff] at hmem
                have hae : a ∈ e := hmem ▸ Sym2.mem_mk_right b a
                exact ha_not (Walk.mem_support_of_mem_edges he hae)⟩⟩
          exact hr_del.symm
    have hdisj_nbr (a : W) :
        ((T.neighborFinset a : Set W)).PairwiseDisjoint (fun b ↦ side b a) := by
      intro b₁ hb₁ b₂ hb₂ hne
      have hab₁ : T.Adj a b₁ := (mem_neighborFinset T a b₁).mp hb₁
      have hab₂ : T.Adj a b₂ := (mem_neighborFinset T a b₂).mp hb₂
      refine Finset.disjoint_left.mpr fun w hw₁ hw₂ ↦ ?_
      have hreach1 : (T.deleteEdges {s(b₁, a)}).Reachable w b₁ := (Finset.mem_filter.mp hw₁).2
      have hreach2 : (T.deleteEdges {s(b₂, a)}).Reachable w b₂ := (Finset.mem_filter.mp hw₂).2
      have havoid : ∀ {b x y : W} (hab : T.Adj a b) (r : (T.deleteEdges {s(b, a)}).Walk x y),
          y = b → a ∉ r.support := by
        intro b x y hab r hy ha_mem
        rcases hy with rfl
        have hreach_ab : (T.deleteEdges {s(y, a)}).Reachable a y := ⟨r.dropUntil a ha_mem⟩
        exact isBridge_of_isAcyclic hT.1.isAcyclic hab (by simpa [Sym2.eq_swap] using hreach_ab)
      obtain ⟨r₁⟩ := hreach1
      obtain ⟨r₂⟩ := hreach2
      have hr₁_noa : a ∉ r₁.support := havoid hab₁ r₁ rfl
      have hr₂_noa : a ∉ r₂.support := havoid hab₂ r₂ rfl
      have htransfer {b : W} (r : (T.deleteEdges {s(b, a)}).Walk w b) (hno : a ∉ r.support) :
          (T.deleteEdges {s(a, b₁)}).Reachable w b :=
        ⟨(r.mapLe (T.deleteEdges_le _)).transfer (T.deleteEdges {s(a, b₁)}) fun e he ↦ by
          rw [SimpleGraph.edgeSet_deleteEdges]
          exact ⟨(r.mapLe (T.deleteEdges_le _)).edges_subset_edgeSet he, fun hmem ↦ by
            rw [Set.mem_singleton_iff] at hmem
            have hae : a ∈ e := hmem ▸ Sym2.mem_mk_left a b₁
            exact hno (by simpa using Walk.mem_support_of_mem_edges he hae)⟩⟩
      have hreach_b1b2 : (T.deleteEdges {s(a, b₁)}).Reachable b₁ b₂ :=
        (htransfer r₁ hr₁_noa).symm.trans (htransfer r₂ hr₂_noa)
      have hab2_del : (T.deleteEdges {s(a, b₁)}).Adj a b₂ :=
        deleteEdges_adj.mpr ⟨hab₂, fun h ↦ hne (by
          rcases Sym2.eq_iff.mp (Set.mem_singleton_iff.mp h) with ⟨_, h2⟩ | ⟨h1, _⟩
          · exact h2.symm
          · exact (hab₁.ne h1).elim)⟩
      exact isBridge_of_isAcyclic hT.1.isAcyclic hab₁ (hab2_del.reachable.trans hreach_b1b2.symm)
    have hsum_diff (a : W) : ∑ b ∈ T.neighborFinset a, diff b a = 1 := by
      have h1 : ∀ b ∈ T.neighborFinset a,
          diff b a = (#{w ∈ side b a | c w ≠ c a} : ℤ) - (#{w ∈ side b a | c w = c a} : ℤ) := by
        intro b hb
        have hcne : c a ≠ c b := c.valid ((mem_neighborFinset T a b).mp hb)
        have hcb : c b = 1 - c a := (hcol_ne_iff b).mp hcne.symm
        have heq1 : #{w ∈ side b a | c w = c b} = #{w ∈ side b a | c w ≠ c a} := by
          congr 1; ext w; simp [hcol_ne_iff, hcb]
        have heq2 : #{w ∈ side b a | c w ≠ c b} = #{w ∈ side b a | c w = c a} := by
          congr 1; ext w
          simp only [Finset.mem_filter, and_congr_right_iff]
          intro _
          exact ⟨fun h ↦ fin_two_ne_eq_of_ne hcne.symm h, fun h ↦ h ▸ hcne⟩
        dsimp only [diff]
        rw [heq1, heq2]
      rw [Finset.sum_congr rfl h1, Finset.sum_sub_distrib]
      have hsum_filt (P : W → Prop) [DecidablePred P] :
          ∑ b ∈ T.neighborFinset a, #{w ∈ side b a | P w} =
            #{w ∈ Finset.univ.erase a | P w} := by
        rw [← hpart_erase a, Finset.filter_biUnion, Finset.card_biUnion]
        intro b₁ hb₁ b₂ hb₂ hne
        exact Finset.disjoint_filter_filter (hdisj_nbr a hb₁ hb₂ hne)
      rw [← Nat.cast_sum, ← Nat.cast_sum, hsum_filt (fun w ↦ c w ≠ c a),
        hsum_filt (fun w ↦ c w = c a)]
      have hne_a : #{w ∈ Finset.univ.erase a | c w ≠ c a} = q := by
        have heq : (Finset.univ.erase a).filter (fun w ↦ c w ≠ c a) =
            Finset.univ.filter (fun w ↦ c w = 1 - c a) := by
          ext w
          simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true, true_and,
            hcol_ne_iff]
          exact ⟨fun h ↦ h.2, fun h ↦ ⟨fun hwa ↦ by
            subst hwa; exact (hcol_ne_iff w).mpr h rfl, h⟩⟩
        rw [heq, hcol_q (1 - c a)]
      have heq_a : #{w ∈ Finset.univ.erase a | c w = c a} = q - 1 := by
        have heq : (Finset.univ.erase a).filter (fun w ↦ c w = c a) =
            (Finset.univ.filter (fun w ↦ c w = c a)).erase a := by
          ext w; simp [and_comm]
        have ha_mem : a ∈ Finset.univ.filter (fun w ↦ c w = c a) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ a, rfl⟩
        rw [heq, Finset.card_erase_of_mem ha_mem, hcol_q (c a)]
      have hq_pos : 1 ≤ q := by
        have := hT.even_card_and_two_le.2; omega
      rw [hne_a, heq_a]
      omega
    have hex_uniq (a : W) : ∃! b : W, T.Adj a b ∧ diff a b = 1 := by
      have hsum := hsum_diff a
      have hex : ∃ b ∈ T.neighborFinset a, diff b a = 1 := by
        by_contra hno
        push Not at hno
        have hle : ∑ b ∈ T.neighborFinset a, diff b a ≤ 0 ∨
            2 ≤ ∑ b ∈ T.neighborFinset a, diff b a := by
          by_cases hall0 : ∀ b ∈ T.neighborFinset a, diff b a = 0
          · left; rw [Finset.sum_eq_zero hall0]
          · right
            push Not at hall0
            obtain ⟨b₀, hb₀, hne0⟩ := hall0
            have hge2 : 2 ≤ diff b₀ a := by
              have h0 := hneg b₀ a ((mem_neighborFinset T a b₀).mp hb₀).symm
              have h1 := hno b₀ hb₀
              omega
            have hrest : 0 ≤ ∑ b ∈ (T.neighborFinset a).erase b₀, diff b a :=
              Finset.sum_nonneg fun b hb ↦
                hneg b a ((mem_neighborFinset T a b).mp (Finset.mem_of_mem_erase hb)).symm
            rw [← Finset.add_sum_erase _ _ hb₀]
            omega
        omega
      obtain ⟨b₀, hb₀, hdb₀⟩ := hex
      have hab₀ : T.Adj a b₀ := (mem_neighborFinset T a b₀).mp hb₀
      refine ⟨b₀, ⟨hab₀, (hdiff_symm hab₀).trans hdb₀⟩, fun b ⟨hab, hdb⟩ ↦ ?_⟩
      by_contra hne
      have hb_mem : b ∈ (T.neighborFinset a).erase b₀ :=
        Finset.mem_erase.mpr ⟨hne, (mem_neighborFinset T a b).mpr hab⟩
      have hdb_eq : diff b a = 1 := (hdiff_symm hab.symm).trans hdb
      have hrest : 1 ≤ ∑ x ∈ (T.neighborFinset a).erase b₀, diff x a := by
        rw [← Finset.add_sum_erase _ _ hb_mem, hdb_eq]
        have := Finset.sum_nonneg (s := ((T.neighborFinset a).erase b₀).erase b)
          (f := fun x ↦ diff x a) fun x hx ↦
          hneg x a ((mem_neighborFinset T a x).mp
            (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hx))).symm
        omega
      rw [← Finset.add_sum_erase _ _ hb₀, hdb₀] at hsum
      omega
    let M : Finset (Sym2 W) := T.edgeFinset.filter fun e ↦
      ∃ u v : W, e = s(u, v) ∧ T.Adj u v ∧ diff u v = 1
    have hM_match : T.IsMatchingSet (M : Set (Sym2 W)) := by
      refine ⟨fun e he ↦ mem_edgeFinset.mp (Finset.mem_filter.mp (Finset.mem_coe.mp he)).1,
        fun e₁ he₁ e₂ he₂ hne ↦ Set.disjoint_left.mpr fun a ha₁ ha₂ ↦ hne ?_⟩
      obtain ⟨u₁, v₁, rfl, huv₁, hd₁⟩ := (Finset.mem_filter.mp (Finset.mem_coe.mp he₁)).2
      obtain ⟨u₂, v₂, rfl, huv₂, hd₂⟩ := (Finset.mem_filter.mp (Finset.mem_coe.mp he₂)).2
      obtain ⟨b, _, hb_uniq⟩ := hex_uniq a
      have he1 : s(u₁, v₁) = s(a, b) := by
        rcases Sym2.mem_iff.mp ha₁ with rfl | rfl
        · rw [hb_uniq v₁ ⟨huv₁, hd₁⟩]
        · rw [Sym2.eq_swap, hb_uniq u₁ ⟨huv₁.symm, (hdiff_symm huv₁).symm.trans hd₁⟩]
      have he2 : s(u₂, v₂) = s(a, b) := by
        rcases Sym2.mem_iff.mp ha₂ with rfl | rfl
        · rw [hb_uniq v₂ ⟨huv₂, hd₂⟩]
        · rw [Sym2.eq_swap, hb_uniq u₂ ⟨huv₂.symm, (hdiff_symm huv₂).symm.trans hd₂⟩]
      exact he1.trans he2.symm
    have hverts : edgeMatchingVerts M = Finset.univ := by
      ext a
      simp only [Finset.mem_univ, iff_true, mem_edgeMatchingVerts_iff]
      obtain ⟨b, ⟨hab, hdb⟩, _⟩ := hex_uniq a
      exact ⟨s(a, b), Finset.mem_filter.mpr
        ⟨mem_edgeFinset.mpr hab, a, b, rfl, hab, hdb⟩, Sym2.mem_mk_left a b⟩
    have hMcard : M.card = q := by
      have h2 := hM_match.card_edgeMatchingVerts
      rw [hverts, Finset.card_univ, hcard] at h2
      omega
    exact hnomatch ⟨M, hM_match, hMcard⟩

/-- Bushaw–Kettle covering lemma: if a balanced forest `F` on `2 * p` vertices (`2 ≤ p`) has no
matching of size `p`, then `F` admits a vertex covering `S` of size at most `p - 1` inducing a
single edge. -/
theorem exists_covering_one_edge_of_not_hasMatchingOfSize {W : Type*} [Fintype W]
    {F : SimpleGraph W} (hF : IsBalancedForest F) {p : ℕ} (hp : 2 ≤ p)
    (hcard : Fintype.card W = 2 * p) (hnomatch : ¬ F.HasMatchingOfSize p) :
    ∃ S : Finset W, IsCovering F S ∧ S.card ≤ p - 1 ∧
      ∃ u v : W, u ∈ S ∧ v ∈ S ∧ F.Adj u v ∧
        ∀ x ∈ S, ∀ y ∈ S, F.Adj x y → (x = u ∧ y = v) ∨ (x = v ∧ y = u) := by
  classical
  have hcomp_even (C : F.ConnectedComponent) : ∃ q : ℕ, Fintype.card C.supp = 2 * q := by
    obtain ⟨q, hq⟩ := (hF.2 C).even_card_and_two_le.1
    exact ⟨q, by omega⟩
  have hsum_comp : ∑ C : F.ConnectedComponent, Fintype.card C.supp = 2 * p := by
    have h1 : ∑ C : F.ConnectedComponent,
        (Finset.univ.filter fun w : W ↦ w ∈ C.supp).card = Fintype.card W := by
      rw [← Finset.card_biUnion (fun C₁ _ C₂ _ hne ↦ Finset.disjoint_left.mpr fun w h1 h2 ↦
        hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)),
        show (Finset.univ.biUnion fun C : F.ConnectedComponent ↦
          Finset.univ.filter fun w : W ↦ w ∈ C.supp) = Finset.univ by
            ext w; simp only [Finset.mem_biUnion, Finset.mem_univ, Finset.mem_filter, true_and,
              iff_true]; exact ⟨F.connectedComponentMk w, rfl⟩,
        Finset.card_univ]
    rw [← hcard, ← h1]
    exact Finset.sum_congr rfl fun C _ ↦ Fintype.card_of_subtype _ fun _ ↦ by simp
  have hex_bad : ∃ C : F.ConnectedComponent,
      ¬ (F.induce C.supp).HasMatchingOfSize (Fintype.card C.supp / 2) := by
    by_contra hall
    push Not at hall
    choose Mc hMc_match hMc_card using hall
    let lift (C : F.ConnectedComponent) : Sym2 C.supp ↪ Sym2 W :=
      ⟨Sym2.map Subtype.val, Sym2.map.injective Subtype.val_injective⟩
    let M : Finset (Sym2 W) := Finset.univ.biUnion fun C ↦ (Mc C).map (lift C)
    have hdisj_M :
        ((Finset.univ : Finset F.ConnectedComponent) : Set F.ConnectedComponent).PairwiseDisjoint
          (fun C ↦ (Mc C).map (lift C)) := fun C₁ _ C₂ _ hne ↦
      Finset.disjoint_left.mpr fun e he₁ he₂ ↦ by
        rcases Finset.mem_map.mp he₁ with ⟨e₁, -, rfl⟩
        rcases Finset.mem_map.mp he₂ with ⟨e₂, -, heq⟩
        induction e₁ using Sym2.ind with | _ a₁ b₁ =>
        induction e₂ using Sym2.ind with | _ a₂ b₂ =>
        rcases Sym2.eq_iff.mp heq with ⟨h1, _⟩ | ⟨h1, _⟩
        · exact hne (a₁.2.symm.trans (h1 ▸ a₂.2))
        · exact hne (b₁.2.symm.trans (h1 ▸ a₂.2))
    have hM_match : F.IsMatchingSet (M : Set (Sym2 W)) := by
      refine ⟨fun e he ↦ ?_, fun e₁ he₁ e₂ he₂ hne ↦ ?_⟩
      · rcases Finset.mem_biUnion.mp (Finset.mem_coe.mp he) with ⟨C, -, heC⟩
        rcases Finset.mem_map.mp heC with ⟨e', he', rfl⟩
        induction e' using Sym2.ind
        exact (hMc_match C).1 he'
      · rcases Finset.mem_biUnion.mp (Finset.mem_coe.mp he₁) with ⟨C₁, -, he₁C⟩
        rcases Finset.mem_biUnion.mp (Finset.mem_coe.mp he₂) with ⟨C₂, -, he₂C⟩
        rcases Finset.mem_map.mp he₁C with ⟨e₁', he₁', rfl⟩
        rcases Finset.mem_map.mp he₂C with ⟨e₂', he₂', rfl⟩
        refine Set.disjoint_left.mpr fun x hx₁ hx₂ ↦ ?_
        rcases Sym2.mem_map.mp hx₁ with ⟨x₁, hx₁', rfl⟩
        rcases Sym2.mem_map.mp hx₂ with ⟨x₂, hx₂', hx21⟩
        have hCeq : C₁ = C₂ := x₁.2.symm.trans (hx21 ▸ x₂.2)
        subst hCeq
        have hx_eq : x₁ = x₂ := Subtype.ext hx21.symm
        exact Set.disjoint_left.mp
          ((hMc_match C₁).2 he₁' he₂' fun h ↦ hne (congrArg (lift C₁) h)) hx₁' (hx_eq ▸ hx₂')
    have hM_card : M.card = p := by
      rw [Finset.card_biUnion hdisj_M]
      have h2 : 2 * ∑ C : F.ConnectedComponent, ((Mc C).map (lift C)).card = 2 * p := by
        rw [Finset.mul_sum, ← hsum_comp]
        refine Finset.sum_congr rfl fun C _ ↦ ?_
        rw [Finset.card_map, hMc_card C]
        obtain ⟨q, hq⟩ := hcomp_even C
        omega
      omega
    exact hnomatch ⟨M, hM_match, hM_card⟩
  obtain ⟨C₀, hC₀_bad⟩ := hex_bad
  obtain ⟨q₀, hq₀⟩ := hcomp_even C₀
  have hq₀_div : Fintype.card C₀.supp / 2 = q₀ := by omega
  rw [hq₀_div] at hC₀_bad
  obtain ⟨S₀, hS₀_cov, hS₀_card, u₀, v₀, hu₀S, hv₀S, huv₀, hS₀_uniq⟩ :=
    exists_covering_one_edge_of_isBalancedTree_not_pm (hF.2 C₀) q₀ hq₀ hC₀_bad
  have hS_other (C : F.ConnectedComponent) : ∃ SC : Finset C.supp,
      IsCovering (F.induce C.supp) SC ∧ SC.card = Fintype.card C.supp / 2 ∧
        (F.induce C.supp).IsIndepSet (SC : Set C.supp) := by
    obtain ⟨cC, _⟩ := (hF.2 C).2
    refine ⟨Finset.univ.filter fun x ↦ cC x = 0, ?_, (hF.2 C).card_colorClass_eq_half cC |>.1, ?_⟩
    · intro x y hxy
      by_cases hx0 : cC x = 0
      · exact Or.inl (Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ x, hx0⟩))
      · have hy0 : cC y = 0 :=
          (fin_two_ne_eq_of_ne (cC.valid hxy) (Ne.symm hx0)).symm
        exact Or.inr (Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ y, hy0⟩))
    · intro x hx y hy _ hxy
      exact cC.valid hxy ((Finset.mem_filter.mp hx).2.trans (Finset.mem_filter.mp hy).2.symm)
  choose SC hSC_cov hSC_card hSC_ind using hS_other
  let S_of (C : F.ConnectedComponent) : Finset W :=
    if hC : C = C₀ then S₀.map (Function.Embedding.subtype _)
    else (SC C).map (Function.Embedding.subtype _)
  let S : Finset W := Finset.univ.biUnion S_of
  have hdisj_S :
      ((Finset.univ : Finset F.ConnectedComponent) : Set F.ConnectedComponent).PairwiseDisjoint
        S_of :=
    fun C₁ _ C₂ _ hne ↦ Finset.disjoint_left.mpr fun w hw₁ hw₂ ↦ by
      have hm1 : w ∈ C₁.supp := by
        dsimp only [S_of] at hw₁
        split_ifs at hw₁ with h1
        · subst h1; rcases Finset.mem_map.mp hw₁ with ⟨x, _, rfl⟩; exact x.2
        · rcases Finset.mem_map.mp hw₁ with ⟨x, _, rfl⟩; exact x.2
      have hm2 : w ∈ C₂.supp := by
        dsimp only [S_of] at hw₂
        split_ifs at hw₂ with h2
        · subst h2; rcases Finset.mem_map.mp hw₂ with ⟨x, _, rfl⟩; exact x.2
        · rcases Finset.mem_map.mp hw₂ with ⟨x, _, rfl⟩; exact x.2
      exact hne (hm1.symm.trans hm2)
  have hScard : S.card ≤ p - 1 := by
    rw [Finset.card_biUnion hdisj_S, ← Finset.add_sum_erase _ _ (Finset.mem_univ C₀)]
    have hS0 : (S_of C₀).card ≤ q₀ - 1 := by simp [S_of, hS₀_card]
    have hq₀_le : 2 * q₀ ≤ 2 * p := by
      have := Finset.single_le_sum (f := fun C : F.ConnectedComponent ↦ Fintype.card C.supp)
        (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ C₀)
      omega
    have hrest : 2 * ∑ C ∈ Finset.univ.erase C₀, (S_of C).card = 2 * p - 2 * q₀ := by
      have h1 : ∑ C ∈ Finset.univ.erase C₀, Fintype.card C.supp = 2 * p - 2 * q₀ := by
        have := Finset.add_sum_erase Finset.univ (fun C : F.ConnectedComponent ↦
          Fintype.card C.supp) (Finset.mem_univ C₀)
        rw [hsum_comp, hq₀] at this
        omega
      rw [Finset.mul_sum, ← h1]
      refine Finset.sum_congr rfl fun C hC ↦ ?_
      have hne : C ≠ C₀ := (Finset.mem_erase.mp hC).1
      simp only [S_of, hne, ↓reduceDIte, Finset.card_map, hSC_card C]
      obtain ⟨q, hq⟩ := hcomp_even C
      omega
    have hq₀_pos : 1 ≤ q₀ := by have := (hF.2 C₀).even_card_and_two_le.2; omega
    omega
  have hScov : IsCovering F S := by
    intro x y hxy
    let C := F.connectedComponentMk x
    have hyC : y ∈ C.supp := ConnectedComponent.sound hxy.symm.reachable
    by_cases hC : C = C₀
    · subst hC
      rcases isCovering_iff.mp hS₀_cov (show (F.induce C.supp).Adj ⟨x, rfl⟩ ⟨y, hyC⟩ from hxy)
        with hx0 | hy0
      · exact Or.inl (Finset.mem_coe.mpr (Finset.mem_biUnion.mpr
          ⟨C, Finset.mem_univ C, by simp [S_of, C, hx0]⟩))
      · exact Or.inr (Finset.mem_coe.mpr (Finset.mem_biUnion.mpr
          ⟨C, Finset.mem_univ C, by
            simp only [S_of, ↓reduceDIte, Finset.mem_map, Function.Embedding.coe_subtype]
            exact ⟨⟨y, hyC⟩, hy0, rfl⟩⟩))
    · rcases isCovering_iff.mp (hSC_cov C) (show (F.induce C.supp).Adj ⟨x, rfl⟩ ⟨y, hyC⟩ from hxy)
        with hx0 | hy0
      · exact Or.inl (Finset.mem_coe.mpr (Finset.mem_biUnion.mpr
          ⟨C, Finset.mem_univ C, by simp [S_of, hC, C, hx0]⟩))
      · exact Or.inr (Finset.mem_coe.mpr (Finset.mem_biUnion.mpr
          ⟨C, Finset.mem_univ C, by
            simp only [S_of, hC, ↓reduceDIte, Finset.mem_map, Function.Embedding.coe_subtype]
            exact ⟨⟨y, hyC⟩, hy0, rfl⟩⟩))
  refine ⟨S, hScov, hScard, u₀.1, v₀.1,
    Finset.mem_biUnion.mpr ⟨C₀, Finset.mem_univ C₀, by
      simp only [S_of, ↓reduceDIte, Finset.mem_map, Function.Embedding.coe_subtype]
      exact ⟨u₀, hu₀S, rfl⟩⟩,
    Finset.mem_biUnion.mpr ⟨C₀, Finset.mem_univ C₀, by
      simp only [S_of, ↓reduceDIte, Finset.mem_map, Function.Embedding.coe_subtype]
      exact ⟨v₀, hv₀S, rfl⟩⟩, huv₀, ?_⟩
  intro x hx y hy hxy
  rcases Finset.mem_biUnion.mp hx with ⟨Cx, -, hxC⟩
  rcases Finset.mem_biUnion.mp hy with ⟨Cy, -, hyC⟩
  have hmx : x ∈ Cx.supp := by
    dsimp only [S_of] at hxC; split_ifs at hxC with h1
    · subst h1; rcases Finset.mem_map.mp hxC with ⟨a, _, rfl⟩; exact a.2
    · rcases Finset.mem_map.mp hxC with ⟨a, _, rfl⟩; exact a.2
  have hmy : y ∈ Cy.supp := by
    dsimp only [S_of] at hyC; split_ifs at hyC with h2
    · subst h2; rcases Finset.mem_map.mp hyC with ⟨a, _, rfl⟩; exact a.2
    · rcases Finset.mem_map.mp hyC with ⟨a, _, rfl⟩; exact a.2
  have hCxy : Cx = Cy := hmx.symm.trans ((ConnectedComponent.sound hxy.reachable).trans hmy)
  subst hCxy
  by_cases hC0 : Cx = C₀
  · subst hC0
    simp only [S_of, ↓reduceDIte, Finset.mem_map, Function.Embedding.coe_subtype] at hxC hyC
    rcases hxC with ⟨a, haS, rfl⟩
    rcases hyC with ⟨b, hbS, rfl⟩
    rcases hS₀_uniq a haS b hbS hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inl ⟨rfl, rfl⟩
    · exact Or.inr ⟨rfl, rfl⟩
  · simp only [S_of, hC0, ↓reduceDIte, Finset.mem_map, Function.Embedding.coe_subtype] at hxC hyC
    rcases hxC with ⟨a, haS, rfl⟩
    rcases hyC with ⟨b, hbS, rfl⟩
    exact (hSC_ind Cx haS hbS (fun h ↦ hxy.ne (congrArg Subtype.val h)) hxy).elim

/-- When a balanced forest `F` on `2 * p` vertices (`2 ≤ p`) has no matching of size `p`, `F`
admits a vertex covering `S` of size at most `p - 1` inducing a single edge, so
$\mathrm{ex}(p - 1, \mathcal{F}[p - 1]) = 0$. -/
theorem remark9_balancedForest_coveringExtremal_eq_zero_of_not_hasMatchingOfSize
    {W : Type*} [Fintype W] {F : SimpleGraph W} (hF : IsBalancedForest F) {p : ℕ} (hp : 2 ≤ p)
    (hcard : Fintype.card W = 2 * p) (hnomatch : ¬ F.HasMatchingOfSize p) :
    familyExtremalNumber (p - 1) (coveringFamily F (p - 1)) = 0 := by
  classical
  obtain ⟨S, hScov, hScard, u, v, huS, hvS, huv, huniq⟩ :=
    exists_covering_one_edge_of_not_hasMatchingOfSize hF hp hcard hnomatch
  have hmem : toFinGraph (F.induce (S : Set W)) ∈ coveringFamily F (p - 1) := by
    rw [coveringFamily_of_exists F (p - 1) ⟨S, hScov, hScard⟩]
    exact ⟨S, ⟨hScov, hScard⟩, rfl⟩
  apply le_antisymm _ (Nat.zero_le _)
  rw [familyExtremalNumber_le_iff_of_card_eq (Fintype.card_fin (p - 1))]
  intro H _ hH
  have hH_free : (F.induce (S : Set W)).Free H :=
    (free_congr (toFinGraphIso (F.induce (S : Set W))) .refl).mpr (hH _ hmem)
  have hempty : H.edgeFinset = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]
    intro e he
    induction e using Sym2.ind with | _ a b =>
    have hab : H.Adj a b := mem_edgeFinset.mp he
    have hrest_le : ((S.erase u).erase v).card ≤ ((Finset.univ.erase a).erase b).card := by
      have hv_in : v ∈ S.erase u := Finset.mem_erase.mpr ⟨huv.ne', hvS⟩
      have hb_in : b ∈ (Finset.univ : Finset (Fin (p - 1))).erase a :=
        Finset.mem_erase.mpr ⟨hab.ne', Finset.mem_univ b⟩
      rw [Finset.card_erase_of_mem hv_in, Finset.card_erase_of_mem huS,
        Finset.card_erase_of_mem hb_in, Finset.card_erase_of_mem (Finset.mem_univ a),
        Finset.card_univ, Fintype.card_fin]
      omega
    let emb : ((S.erase u).erase v) ↪ ((Finset.univ.erase a).erase b) :=
      (Fintype.equivFin _).toEmbedding.trans
        ((Fin.castLEEmb (by simpa only [Fintype.card_coe] using hrest_le)).trans
          (Fintype.equivFin _).symm.toEmbedding)
    let f : S → Fin (p - 1) := fun x ↦
      if hxu : x.1 = u then a else if hxv : x.1 = v then b
      else (emb ⟨x.1, Finset.mem_erase.mpr ⟨hxv, Finset.mem_erase.mpr ⟨hxu, x.2⟩⟩⟩).1
    have hfinj : Function.Injective f := fun x y hxy ↦ by
      apply Subtype.ext
      by_cases hxu : x.1 = u <;> by_cases hyu : y.1 = u
      · exact hxu.trans hyu.symm
      · by_cases hyv : y.1 = v
        · exfalso; simp only [f, hxu, hyv, huv.ne', ↓reduceDIte] at hxy; exact hab.ne hxy
        · exfalso; simp only [f, hxu, hyu, hyv, ↓reduceDIte] at hxy
          exact (Finset.mem_erase.mp (Finset.mem_erase.mp (emb _).2).2).1 hxy.symm
      · by_cases hxv : x.1 = v
        · exfalso; simp only [f, hyu, hxv, huv.ne', ↓reduceDIte] at hxy; exact hab.ne' hxy
        · exfalso; simp only [f, hxu, hyu, hxv, ↓reduceDIte] at hxy
          exact (Finset.mem_erase.mp (Finset.mem_erase.mp (emb _).2).2).1 hxy
      · by_cases hxv : x.1 = v <;> by_cases hyv : y.1 = v
        · exact hxv.trans hyv.symm
        · exfalso; simp only [f, hyu, hxv, hyv, huv.ne', ↓reduceDIte] at hxy
          exact (Finset.mem_erase.mp (emb _).2).1 hxy.symm
        · exfalso; simp only [f, hxu, hxv, hyv, huv.ne', ↓reduceDIte] at hxy
          exact (Finset.mem_erase.mp (emb _).2).1 hxy
        · simp only [f, hxu, hyu, hxv, hyv, ↓reduceDIte] at hxy
          exact congrArg (Subtype.val : ((S.erase u).erase v) → W) (emb.injective (Subtype.ext hxy))
    refine hH_free ⟨⟨⟨f, fun {x y} hxy ↦ ?_⟩, hfinj⟩⟩
    rcases huniq x.1 x.2 y.1 y.2 hxy with ⟨hx, hy⟩ | ⟨hx, hy⟩
    · simp only [f, hx, hy, huv.ne', ↓reduceDIte]; exact hab
    · simp only [f, hx, hy, huv.ne', ↓reduceDIte]; exact hab.symm
  simp [hempty]

end Remark9

end Papers.arxiv_2307_11983

end
