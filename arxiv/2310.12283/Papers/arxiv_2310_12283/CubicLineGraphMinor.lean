module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Linsong Wei, Yuqi Xu, Weihua Yang, Yunxia
   Zhang, "A Characterization of $4$-Connected Graphs with no $ K_{3,3}+v $-Minor",
   arXiv:2310.12283, https://arxiv.org/abs/2310.12283. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2310_12283.Defs

import PaperLib.Combinatorics.GraphMinor.FourConnectedChain
import Papers.arxiv_2310_12283.ExceptionalGraphs

/-!
# $(K_{3,3}+v)$-Minor-Freeness of $L(K_{3,3})$

This module proves that the line graph `(completeBipartiteGraph (Fin 3) (Fin 3)).lineGraph`
($L(K_{3,3})$) excludes `SimpleGraph.k33PlusV` as a minor under standard Lean axioms:

1. **`not_isMinor_k33PlusV_lineGraph_completeBipartiteGraph_fin3`**: identifying $L(K_{3,3})$
   with the $3 \times 3$ rook's graph, any $K_{3,3}+v$ minor contracts through an edge to the
   $8$-vertex graph `rookContractOne`, and contracting one further edge yields either `gamma1`
   (already minor-free) or a $7$-vertex graph certified minor-free by `fin7BlocksK33PlusV`.
-/

public section

namespace Papers.arxiv_2310_12283

open SimpleGraph

private lemma exists_adj_in_diff_of_connected {V : Type*} {G : SimpleGraph V}
    {S : Set V} {v₀ : V} (hv₀ : v₀ ∈ S) (hne : (S \ {v₀}).Nonempty)
    (hconn : (G.induce S).Connected) : ∃ z ∈ S \ {v₀}, G.Adj v₀ z := by
  obtain ⟨x, hxS, hxv⟩ := hne
  obtain ⟨⟨z, hzS⟩, hadj⟩ := (hconn.preconnected ⟨v₀, hv₀⟩ ⟨x, hxS⟩).nonempty_neighborSet_left
    (fun h ↦ hxv (Set.mem_singleton_iff.mpr (congrArg Subtype.val h).symm))
  exact ⟨z, ⟨hzS, (show G.Adj v₀ z from hadj).ne.symm⟩, hadj⟩

private lemma exists_adj_isMinor_contractEdge_of_lt_card {W V : Type*}
    [Fintype W] [Nonempty W] [Fintype V] {H : SimpleGraph W} {G : SimpleGraph V}
    (hconn : G.Connected) (hlt : Fintype.card W < Fintype.card V) (hmin : IsMinor H G) :
    ∃ x y : V, G.Adj x y ∧ IsMinor H (G.contractEdge s(x, y)) := by
  classical
  obtain ⟨B, hB⟩ := (isMinor_iff H G).mp hmin
  by_cases hex : ∃ w₀, 2 ≤ (B w₀).ncard
  · obtain ⟨w₀, hw₀⟩ := hex
    obtain ⟨x, hx, y, hy, hxy⟩ := (Set.one_lt_ncard (Set.toFinite (B w₀))).mp (by omega)
    obtain ⟨z, hz, hadj⟩ := exists_adj_in_diff_of_connected hx ⟨y, hy, hxy.symm⟩ (hB.connected w₀)
    exact ⟨x, z, hadj, isMinor_contractEdge_of_branch_pair hB hx hz.1⟩
  · push Not at hex; let supp : Set V := ⋃ w, B w
    have hcard_supp : supp.toFinset.card ≤ Fintype.card W := by
      have heq : supp.toFinset = Finset.univ.biUnion (fun w ↦ (B w).toFinset) := by
        ext x; simp [supp]
      rw [heq]; refine (Finset.card_biUnion_le).trans ?_
      calc ∑ w : W, (B w).toFinset.card ≤ ∑ _w : W, 1 := Finset.sum_le_sum fun w _ ↦ by
            have := hex w; rw [← Set.ncard_coe_finset, Set.coe_toFinset]; omega
        _ = Fintype.card W := by simp
    obtain ⟨z, hz⟩ : ∃ z : V, z ∉ supp := by
      by_contra! hall
      have huniv : supp.toFinset = Finset.univ :=
        Finset.eq_univ_iff_forall.mpr fun z ↦ Set.mem_toFinset.mpr (hall z)
      rw [huniv, Finset.card_univ] at hcard_supp; omega
    obtain ⟨w₀⟩ := ‹Nonempty W›; obtain ⟨x₀, hx₀⟩ := hB.nonempty w₀
    obtain ⟨p⟩ := hconn.preconnected x₀ z
    have hstep : ∀ {a b : V}, G.Walk a b → a ∈ supp → b ∉ supp →
        ∃ x ∈ supp, ∃ y ∉ supp, G.Adj x y := fun q ↦ by
      induction q with
      | nil => intro ha hb; exact (hb ha).elim
      | @cons a c _ hac _ ih =>
        intro ha hb
        by_cases hc : c ∈ supp
        · exact ih hc hb
        · exact ⟨a, ha, c, hc, hac⟩
    obtain ⟨x, hx_supp, y, hy_supp, hxy⟩ := hstep p (Set.mem_iUnion.mpr ⟨w₀, hx₀⟩) hz
    obtain ⟨w₁, hxw₁⟩ := Set.mem_iUnion.mp hx_supp
    let B' : W → Set V := fun w ↦ if w = w₁ then insert y (B w₁) else B w
    refine ⟨x, y, hxy, isMinor_contractEdge_of_branch_pair (w₀ := w₁)
      ((isMinorModel_iff H G B').mpr
        ⟨fun w ↦ ?_, fun w ↦ ?_, fun u v huv ↦ ?_, fun u v huv ↦ ?_⟩)
      (by simp [B', hxw₁]) (by simp [B'])⟩
    · dsimp only [B']
      split_ifs
      · exact Set.insert_nonempty y (B w₁)
      · exact hB.nonempty w
    · by_cases hw : w = w₁
      · have hB'w : B' w = insert y (B w₁) := by
          dsimp only [B']; rw [ite_eq_left_iff.mpr fun h ↦ (h hw).elim]
        rw [hB'w, connected_iff]
        refine ⟨fun ⟨a, ha⟩ ⟨b, hb⟩ ↦ ?_, ⟨⟨y, Set.mem_insert y _⟩⟩⟩
        have hto_x : ∀ (c : V) (hc : c ∈ insert y (B w₁)),
            (G.induce (insert y (B w₁))).Reachable ⟨x, Set.mem_insert_of_mem y hxw₁⟩ ⟨c, hc⟩ :=
          fun c hc ↦ by
            rcases Set.mem_insert_iff.mp hc with hcy | hcB
            · refine Adj.reachable (G := G.induce (insert y (B w₁))) ?_
              change G.Adj x c
              rw [hcy]; exact hxy
            · exact Reachable.map
                ({ toFun := fun v ↦ ⟨v.1, Set.mem_insert_of_mem y v.2⟩
                   map_rel' := fun h ↦ h } :
                  G.induce (B w₁) →g G.induce (insert y (B w₁)))
                ((hB.connected w₁).preconnected ⟨x, hxw₁⟩ ⟨c, hcB⟩)
        exact (hto_x a ha).symm.trans (hto_x b hb)
      · have hB'w : B' w = B w := by
          dsimp only [B']; rw [ite_eq_right_iff.mpr fun h ↦ (hw h).elim]
        rw [hB'w]; exact hB.connected w
    · dsimp only [B']; refine Set.disjoint_left.mpr fun c hc₁ hc₂ ↦ ?_
      have hnot_y : ∀ w, c ∈ B w → c ≠ y := fun w hcw hcy ↦
        hy_supp (Set.mem_iUnion.mpr ⟨w, hcy ▸ hcw⟩)
      split_ifs at hc₁ with h1 <;> split_ifs at hc₂ with h2
      · exact huv (h1.trans h2.symm)
      · rcases Set.mem_insert_iff.mp hc₁ with rfl | hc₁'
        · exact hnot_y v hc₂ rfl
        · exact Set.disjoint_left.mp (hB.disjoint (h1 ▸ huv)) hc₁' hc₂
      · rcases Set.mem_insert_iff.mp hc₂ with rfl | hc₂'
        · exact hnot_y u hc₁ rfl
        · exact Set.disjoint_left.mp (hB.disjoint (h2 ▸ huv)) hc₁ hc₂'
      · exact Set.disjoint_left.mp (hB.disjoint huv) hc₁ hc₂
    · obtain ⟨a, ha, b, hb, hab⟩ := hB.exists_adj huv
      refine ⟨a, ?_, b, ?_, hab⟩
      · dsimp only [B']; split_ifs with hw
        · exact Set.mem_insert_of_mem y (hw ▸ ha)
        · exact ha
      · dsimp only [B']; split_ifs with hw
        · exact Set.mem_insert_of_mem y (hw ▸ hb)
        · exact hb

private def rookThree' : SimpleGraph (Fin 3 × Fin 3) where
  Adj p q := (p.1 = q.1 ∧ p.2 ≠ q.2) ∨ (p.1 ≠ q.1 ∧ p.2 = q.2)
  symm := ⟨fun _ _ h ↦ h.elim (fun ⟨h1, h2⟩ ↦ Or.inl ⟨h1.symm, h2.symm⟩)
    (fun ⟨h1, h2⟩ ↦ Or.inr ⟨h1.symm, h2.symm⟩)⟩
  loopless := ⟨fun _ h ↦ h.elim (fun ⟨_, h2⟩ ↦ h2 rfl) (fun ⟨h1, _⟩ ↦ h1 rfl)⟩

private instance instDecidableRelRookThree'Adj : DecidableRel rookThree'.Adj :=
  fun p q ↦ decidable_of_iff
    ((p.1 = q.1 ∧ p.2 ≠ q.2) ∨ (p.1 ≠ q.1 ∧ p.2 = q.2)) Iff.rfl

private def pairOfEndsK33' : (Fin 3 ⊕ Fin 3) → (Fin 3 ⊕ Fin 3) → Fin 3 × Fin 3
  | .inl i, .inr j => (i, j)
  | .inr j, .inl i => (i, j)
  | _, _ => (0, 0)

private def rookThreeIsoLineGraphK33' :
    rookThree' ≃g (completeBipartiteGraph (Fin 3) (Fin 3)).lineGraph where
  toFun p := ⟨s(.inl p.1, .inr p.2), by simp⟩
  invFun e := Sym2.lift ⟨pairOfEndsK33', fun u w ↦ by
    rcases u with i | j <;> rcases w with i' | j' <;> rfl⟩ e.1
  left_inv _ := rfl
  right_inv := by
    rintro ⟨s, hs⟩; apply Subtype.ext
    induction s using Sym2.ind with
    | _ u w => rcases u with i | j <;> rcases w with i' | j' <;>
      [simp at hs; rfl; exact Sym2.eq_swap; simp at hs]
  map_rel_iff' {p q} := by
    rw [lineGraph_adj_iff_exists]; rcases p with ⟨i₁, j₁⟩; rcases q with ⟨i₂, j₂⟩
    change (Subtype.mk s(Sum.inl i₁, Sum.inr j₁) _ ≠ Subtype.mk s(Sum.inl i₂, Sum.inr j₂) _ ∧
      ∃ v, v ∈ s(Sum.inl i₁, Sum.inr j₁) ∧ v ∈ s(Sum.inl i₂, Sum.inr j₂)) ↔
      (i₁ = i₂ ∧ j₁ ≠ j₂) ∨ (i₁ ≠ i₂ ∧ j₁ = j₂)
    rw [ne_eq, Subtype.mk.injEq, Sym2.eq_iff]
    refine ⟨fun ⟨hne, v, hv1, hv2⟩ ↦ ?_, fun h ↦ ?_⟩
    · rcases Sym2.mem_iff.mp hv1 with rfl | rfl <;> rcases Sym2.mem_iff.mp hv2 with h2 | h2
      · injection h2 with hi
        exact Or.inl ⟨hi, fun hj ↦ hne (Or.inl ⟨congrArg Sum.inl hi, congrArg Sum.inr hj⟩)⟩
      · simp at h2
      · simp at h2
      · injection h2 with hj
        exact Or.inr ⟨fun hi ↦ hne (Or.inl ⟨congrArg Sum.inl hi, congrArg Sum.inr hj⟩), hj⟩
    · rcases h with ⟨rfl, hj⟩ | ⟨hi, rfl⟩
      · exact ⟨by simp [hj], .inl i₁, Sym2.mem_mk_left _ _, Sym2.mem_mk_left _ _⟩
      · exact ⟨by simp [hi], .inr j₁, Sym2.mem_mk_right _ _, Sym2.mem_mk_right _ _⟩

private def rookCol1 : Fin 3 × Fin 3 → Fin 8
  | (0, 0) | (0, 1) => 0 | (0, 2) => 1 | (1, 0) => 2 | (1, 1) => 3
  | (1, 2) => 4 | (2, 0) => 5 | (2, 1) => 6 | (2, 2) => 7

private def rookSec1 : Fin 8 → Fin 3 × Fin 3
  | 0 => (0, 0) | 1 => (0, 2) | 2 => (1, 0) | 3 => (1, 1)
  | 4 => (1, 2) | 5 => (2, 0) | 6 => (2, 1) | 7 => (2, 2)

private def rookContractOneBool (u v : Fin 8) : Bool :=
  decide (u ≠ v) &&
    (List.finRange 3).any fun a₁ ↦ (List.finRange 3).any fun b₁ ↦
      (List.finRange 3).any fun a₂ ↦ (List.finRange 3).any fun b₂ ↦
        decide (rookCol1 (a₁, b₁) = u ∧ rookCol1 (a₂, b₂) = v ∧ rookThree'.Adj (a₁, b₁) (a₂, b₂))

private def rookContractOne : SimpleGraph (Fin 8) where
  Adj u v := rookContractOneBool u v = true
  symm := ⟨fun u v h ↦ by revert u v h; decide⟩
  loopless := ⟨fun u h ↦ by revert u h; decide⟩

private instance instDecidableRelRookContractOneAdj : DecidableRel rookContractOne.Adj :=
  fun u v ↦ decidable_of_iff (rookContractOneBool u v = true) Iff.rfl

private noncomputable def rookContractZeroOneIso :
    rookThree'.contractEdge s((0, 0), (0, 1)) ≃g rookContractOne := by
  have hcol : ∀ p q : Fin 3 × Fin 3,
      (edgeSetoid s((0, 0), (0, 1))).r p q → rookCol1 p = rookCol1 q := fun p q h ↦ by
    rcases h with rfl | h
    · rfl
    · rcases Sym2.eq_iff.mp h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl
  have hproj_eq : ∀ p q : Fin 3 × Fin 3,
      contractProj s((0, 0), (0, 1)) p = contractProj s((0, 0), (0, 1)) q ↔
        rookCol1 p = rookCol1 q := fun ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ ↦ by
    rw [contractProj_eq_iff]
    fin_cases a₁ <;> fin_cases b₁ <;> fin_cases a₂ <;> fin_cases b₂ <;> decide
  have hadj_iff : ∀ u v : Fin 8, rookContractOne.Adj u v ↔
      u ≠ v ∧ ∃ p q : Fin 3 × Fin 3, rookCol1 p = u ∧ rookCol1 q = v ∧ rookThree'.Adj p q := by
    intro u v; change rookContractOneBool u v = true ↔ _
    simp only [rookContractOneBool, Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true,
      List.mem_finRange, true_and]
    exact ⟨fun ⟨hne, a₁, b₁, a₂, b₂, h⟩ ↦ ⟨hne, (a₁, b₁), (a₂, b₂), h⟩,
      fun ⟨hne, p, q, h⟩ ↦ ⟨hne, p.1, p.2, q.1, q.2, h⟩⟩
  refine
    { toFun := Quotient.lift rookCol1 hcol
      invFun := fun u ↦ contractProj s((0, 0), (0, 1)) (rookSec1 u)
      left_inv := Quotient.ind fun ⟨a, b⟩ ↦ by
        change contractProj s((0, 0), (0, 1)) (rookSec1 (rookCol1 (a, b))) =
          contractProj s((0, 0), (0, 1)) (a, b)
        rw [contractProj_eq_iff]; fin_cases a <;> fin_cases b <;> decide
      right_inv := fun u ↦ by fin_cases u <;> rfl
      map_rel_iff' := fun {c₁ c₂} ↦ Quotient.ind₂ (fun p₁ p₂ ↦ by
        change rookContractOne.Adj (rookCol1 p₁) (rookCol1 p₂) ↔
          (rookThree'.contractEdge s((0, 0), (0, 1))).Adj
            (contractProj _ p₁) (contractProj _ p₂)
        rw [hadj_iff, contractEdge_adj_iff]
        simp only [ne_eq, hproj_eq]
        exact ⟨fun ⟨hne, p, q, hp, hq, hadj⟩ ↦ ⟨hne, p, q, hadj, hp, hq⟩,
          fun ⟨hne, p, q, hadj, hp, hq⟩ ↦ ⟨hne, p, q, hp, hq, hadj⟩⟩) c₁ c₂ }

private def fin8Col (a b x : Fin 8) : Fin 7 :=
  if hx : x.val < b.val then ⟨x.val, by have := b.isLt; omega⟩
  else if x = b then ⟨a.val % 7, Nat.mod_lt _ (by decide)⟩
  else ⟨x.val - 1, by have := x.isLt; omega⟩

private def rookContractTwoBool (a b : Fin 8) (u v : Fin 7) : Bool :=
  decide (u ≠ v) &&
    (List.finRange 8).any fun x ↦ (List.finRange 8).any fun y ↦
      decide (fin8Col a b x = u ∧ fin8Col a b y = v ∧ rookContractOneBool x y = true)

private def rookContractTwo (a b : Fin 8) : SimpleGraph (Fin 7) where
  Adj u v := rookContractTwoBool a b u v = true
  symm := ⟨fun u v h ↦ by revert a b u v h; decide⟩
  loopless := ⟨fun u h ↦ by revert a b u h; decide⟩

private lemma rookContractTwo_adj_iff (a b : Fin 8) (u v : Fin 7) :
    (rookContractTwo a b).Adj u v ↔
      u ≠ v ∧ ∃ x y : Fin 8, fin8Col a b x = u ∧ fin8Col a b y = v ∧ rookContractOne.Adj x y := by
  change rookContractTwoBool a b u v = true ↔ _
  simp only [rookContractTwoBool, Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true,
    List.mem_finRange, true_and]
  rfl

private instance instDecidableRelRookContractTwoAdj (a b : Fin 8) :
    DecidableRel (rookContractTwo a b).Adj :=
  fun u v ↦ decidable_of_iff (rookContractTwoBool a b u v = true) Iff.rfl

private noncomputable def rookContractOneEdgeIso {a b : Fin 8} (hab : a < b) :
    rookContractOne.contractEdge s(a, b) ≃g rookContractTwo a b := by
  have ha_lt_7 : a.val < 7 := by have := b.isLt; have : a.val < b.val := hab; omega
  have hcol_val : ∀ x : Fin 8, (fin8Col a b x).val =
      if x.val < b.val then x.val else if x = b then a.val else x.val - 1 := fun x ↦ by
    dsimp only [fin8Col]
    by_cases hx : x.val < b.val
    · simp [hx]
    · by_cases hxb : x = b
      · simp [hxb, Nat.mod_eq_of_lt ha_lt_7]
      · simp [hx, hxb]
  have hcol_ab : fin8Col a b a = fin8Col a b b := by
    apply Fin.ext; rw [hcol_val, hcol_val]
    have hab_val : a.val < b.val := hab
    simp [hab_val]
  have hcol : ∀ x y : Fin 8,
      (edgeSetoid s(a, b)).r x y → fin8Col a b x = fin8Col a b y := fun x y h ↦ by
    rcases h with rfl | h
    · rfl
    · rcases Sym2.eq_iff.mp h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hcol_ab
      · exact hcol_ab.symm
  let sec : Fin 7 → Fin 8 := fun u ↦
    if u.val < b.val then ⟨u.val, by omega⟩ else ⟨u.val + 1, by have := u.isLt; omega⟩
  have hright : ∀ u : Fin 7, fin8Col a b (sec u) = u := fun u ↦ by
    apply Fin.ext; rw [hcol_val (sec u)]
    have hsec_val : (sec u).val = if u.val < b.val then u.val else u.val + 1 := by
      dsimp only [sec]; split_ifs <;> rfl
    simp only [Fin.ext_iff, hsec_val]
    have hu := u.isLt; have hbm := b.isLt; have hab_val : a.val < b.val := hab
    split_ifs <;> omega
  have hproj_eq : ∀ x y : Fin 8,
      contractProj s(a, b) x = contractProj s(a, b) y ↔ fin8Col a b x = fin8Col a b y := by
    intro x y; rw [contractProj_eq_iff]
    refine ⟨?_, ?_⟩
    · rintro (rfl | h)
      · rfl
      · rcases Sym2.eq_iff.mp h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact hcol_ab
        · exact hcol_ab.symm
    · intro h
      have hv := congrArg Fin.val h
      simp only [hcol_val x, hcol_val y, Fin.ext_iff] at hv
      have hab_val : a.val < b.val := hab
      have hxm := x.isLt; have hym := y.isLt; have hbm := b.isLt
      by_cases h1 : x = a ∧ y = b
      · exact Or.inr (Sym2.eq_iff.mpr (Or.inl h1))
      · by_cases h2 : x = b ∧ y = a
        · exact Or.inr (Sym2.eq_iff.mpr (Or.inr h2))
        · refine Or.inl (Fin.ext ?_)
          have h1' : ¬ (x.val = a.val ∧ y.val = b.val) := fun ⟨e1, e2⟩ ↦
            h1 ⟨Fin.ext e1, Fin.ext e2⟩
          have h2' : ¬ (x.val = b.val ∧ y.val = a.val) := fun ⟨e1, e2⟩ ↦
            h2 ⟨Fin.ext e1, Fin.ext e2⟩
          split_ifs at hv <;> omega
  refine
    { toFun := Quotient.lift (fin8Col a b) hcol
      invFun := fun u ↦ contractProj s(a, b) (sec u)
      left_inv := Quotient.ind fun x ↦ (hproj_eq _ _).mpr (hright (fin8Col a b x))
      right_inv := hright
      map_rel_iff' := fun {c₁ c₂} ↦ Quotient.ind₂ (fun x₁ x₂ ↦ by
        change (rookContractTwo a b).Adj (fin8Col a b x₁) (fin8Col a b x₂) ↔
          (rookContractOne.contractEdge s(a, b)).Adj (contractProj _ x₁) (contractProj _ x₂)
        rw [rookContractTwo_adj_iff, contractEdge_adj_iff]
        simp only [ne_eq, hproj_eq]
        exact ⟨fun ⟨hne, x, y, hx, hy, hadj⟩ ↦ ⟨hne, x, y, hadj, hx, hy⟩,
          fun ⟨hne, x, y, hadj, hx, hy⟩ ↦ ⟨hne, x, y, hx, hy, hadj⟩⟩) c₁ c₂ }

private def fin7BlocksK33PlusV (H : SimpleGraph (Fin 7)) [DecidableRel H.Adj] : Bool :=
  (List.finRange 7).all fun w ↦
    decide (H.degree w < 4) || decide (H.edgeFinset.card < H.degree w + 9) ||
    (decide (H.edgeFinset.card = H.degree w + 9) &&
      (List.finRange 7).any fun a ↦ (List.finRange 7).any fun b ↦
        (List.finRange 7).any fun c ↦
          decide (a < b ∧ b < c ∧ a ≠ w ∧ b ≠ w ∧ c ≠ w ∧
            H.Adj a b ∧ H.Adj b c ∧ H.Adj a c)) ||
    (decide (H.edgeFinset.card = H.degree w + 10) &&
      (List.finRange 7).all fun u₀ ↦ (List.finRange 7).all fun v₀ ↦ decide (¬ u₀ < v₀) ||
        (List.finRange 7).any fun a ↦ (List.finRange 7).any fun b ↦
          (List.finRange 7).any fun c ↦
            decide (a < b ∧ b < c ∧ a ≠ w ∧ b ≠ w ∧ c ≠ w ∧
              H.Adj a b ∧ H.Adj b c ∧ H.Adj a c ∧
              s(a, b) ≠ s(u₀, v₀) ∧ s(b, c) ≠ s(u₀, v₀) ∧ s(a, c) ≠ s(u₀, v₀)))

private lemma not_isMinor_k33PlusV_of_fin7Blocks {H : SimpleGraph (Fin 7)} [DecidableRel H.Adj]
    (hblock : fin7BlocksK33PlusV H = true) : ¬ IsMinor k33PlusV H := by
  classical
  intro hmin
  obtain ⟨B, hB⟩ := (isMinor_iff _ _).mp hmin
  let f : Option (Fin 3 ⊕ Fin 3) → Fin 7 := fun u ↦ (hB.nonempty u).some
  have hf_mem : ∀ u, f u ∈ B u := fun u ↦ (hB.nonempty u).some_mem
  have hf_bij : Function.Bijective f := (Fintype.bijective_iff_injective_and_card f).mpr
    ⟨fun u v huv ↦ by_contra fun hne ↦ Set.disjoint_left.mp (hB.disjoint hne)
      (hf_mem u) (huv ▸ hf_mem v), by decide⟩
  have hf_eq : ∀ u x, x ∈ B u → x = f u := fun u x hx ↦ by
    obtain ⟨v, rfl⟩ := hf_bij.2 x
    exact congrArg f (by_contra fun hne ↦ Set.disjoint_left.mp (hB.disjoint hne) (hf_mem v) hx)
  let e : Option (Fin 3 ⊕ Fin 3) ≃ Fin 7 := Equiv.ofBijective f hf_bij
  have hadj : ∀ u v, k33PlusV.Adj u v → H.Adj (e u) (e v) := fun u v huv ↦ by
    obtain ⟨x, hx, y, hy, hxy⟩ := hB.exists_adj huv; change H.Adj (f u) (f v)
    rwa [← hf_eq u x hx, ← hf_eq v y hy]
  let w : Fin 7 := e none
  have hdeg_w : 4 ≤ H.degree w := by
    have hsub : (k33PlusV.neighborFinset none).map e.toEmbedding ⊆ H.neighborFinset w := by
      intro y hy; rcases Finset.mem_map.mp hy with ⟨z, hz, rfl⟩
      exact (H.mem_neighborFinset _ _).mpr (hadj none z ((k33PlusV.mem_neighborFinset _ _).mp hz))
    have hc4 : (k33PlusV.neighborFinset none).card = 4 := by decide
    have hle := Finset.card_le_card hsub
    rwa [Finset.card_map, hc4, H.card_neighborFinset_eq_degree] at hle
  let K33 := completeBipartiteGraph (Fin 3) (Fin 3)
  let Kf : Finset (Sym2 (Fin 7)) := K33.edgeFinset.map
    (Function.Embedding.sym2Map
      ⟨fun u ↦ e (some u), fun _ _ h ↦ Option.some_injective _ (e.injective h)⟩)
  let Ew : Finset (Sym2 (Fin 7)) := H.edgeFinset.filter (fun s ↦ w ∈ s)
  let Er : Finset (Sym2 (Fin 7)) := H.edgeFinset.filter (fun s ↦ w ∉ s)
  have hpart :=
    Finset.card_filter_add_card_filter_not (s := H.edgeFinset) (fun s ↦ w ∈ s)
  have hEw_card : Ew.card = H.degree w := by
    rw [← H.card_neighborFinset_eq_degree, ← Fintype.card_coe Ew,
      ← Fintype.card_coe (H.neighborFinset w)]
    refine (Fintype.card_congr (α := ↥(H.neighborFinset w)) (β := ↥Ew)
      { toFun := fun y ↦ ⟨s(w, y.1), Finset.mem_filter.mpr
          ⟨H.mem_edgeFinset.mpr ((H.mem_neighborFinset w y.1).mp y.2), Sym2.mem_mk_left w y.1⟩⟩
        invFun := fun s ↦ ⟨Sym2.Mem.other (Finset.mem_filter.mp s.2).2,
          (H.mem_neighborFinset w _).mpr
            (H.mem_edgeSet.mp ((Sym2.other_spec (Finset.mem_filter.mp s.2).2).symm ▸
              H.mem_edgeFinset.mp (Finset.mem_filter.mp s.2).1))⟩
        left_inv := fun y ↦ Subtype.ext <| by
          rcases Sym2.eq_iff.mp (Sym2.other_spec (Sym2.mem_mk_left w y.1)) with
            ⟨_, h⟩ | ⟨h1, _⟩
          · exact h
          · exact ((H.ne_of_adj ((H.mem_neighborFinset w y.1).mp y.2)) h1).elim
        right_inv := fun s ↦
          Subtype.ext (Sym2.other_spec (Finset.mem_filter.mp s.2).2) }).symm
  have hKf_sub : Kf ⊆ Er := fun s hs ↦ by
    rcases Finset.mem_map.mp hs with ⟨s₀, hs₀, rfl⟩
    induction s₀ using Sym2.ind with
    | _ u v =>
      refine Finset.mem_filter.mpr ⟨H.mem_edgeFinset.mpr
        (hadj (some u) (some v) (k33PlusV_adj_some_some.mpr (K33.mem_edgeFinset.mp hs₀))),
        fun hmem ↦ ?_⟩
      change w ∈ s(e (some u), e (some v)) at hmem
      rcases Sym2.mem_iff.mp hmem with h1 | h2 <;>
        exact Option.some_ne_none _ (e.injective ‹_›).symm
  have hKf_card : Kf.card = 9 := by
    rw [Finset.card_map, ← Fintype.card_coe K33.edgeFinset]
    have h9 : (9 : ℕ) = Fintype.card (Fin 3 × Fin 3) := by simp
    rw [h9]
    refine (Fintype.card_of_bijective (f := fun p : Fin 3 × Fin 3 ↦
      (⟨s(.inl p.1, .inr p.2), K33.mem_edgeFinset.mpr (by simp [K33])⟩ : ↥K33.edgeFinset))
      ⟨?_, ?_⟩).symm
    · rintro ⟨p₁, p₂⟩ ⟨q₁, q₂⟩ hpq
      have heq := congrArg Subtype.val hpq
      dsimp only at heq
      rcases Sym2.eq_iff.mp heq with ⟨h1, h2⟩ | ⟨h1, _⟩
      · cases h1; cases h2; rfl
      · cases h1
    · rintro ⟨s₀, hs₀⟩
      induction s₀ using Sym2.ind with
      | _ u v =>
        have huv : K33.Adj u v := K33.mem_edgeFinset.mp hs₀
        rcases u with i | i <;> rcases v with j | j
        · simp [K33] at huv
        · exact ⟨(i, j), rfl⟩
        · exact ⟨(j, i), Subtype.ext Sym2.eq_swap⟩
        · simp [K33] at huv
  have hEr_ge : 9 ≤ Er.card := hKf_card ▸ Finset.card_le_card hKf_sub
  have hnot_tri_Kf : ∀ a b c : Fin 7, ¬ (s(a, b) ∈ Kf ∧ s(b, c) ∈ Kf ∧ s(a, c) ∈ Kf) := by
    rintro a b c ⟨hab, hbc, hac⟩
    have hmem_adj : ∀ {x y : Fin 7}, s(x, y) ∈ Kf →
        ∃ u v : Fin 3 ⊕ Fin 3, e (some u) = x ∧ e (some v) = y ∧ K33.Adj u v :=
      fun {x y} hxy ↦ by
        rcases Finset.mem_map.mp hxy with ⟨s₀, hs₀, heq⟩
        induction s₀ using Sym2.ind with
        | _ u v =>
          have huv := K33.mem_edgeFinset.mp hs₀
          change s(e (some u), e (some v)) = s(x, y) at heq
          rcases Sym2.eq_iff.mp heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact ⟨u, v, h1, h2, huv⟩
          · exact ⟨v, u, h2, h1, huv.symm⟩
    obtain ⟨u₁, v₁, hu₁, hv₁, h12⟩ := hmem_adj hab
    obtain ⟨u₂, v₂, hu₂, hv₂, h23⟩ := hmem_adj hbc
    obtain ⟨u₃, v₃, hu₃, hv₃, h13⟩ := hmem_adj hac
    have eq1 : v₁ = u₂ := Option.some_injective _ (e.injective (hv₁.trans hu₂.symm))
    have eq2 : u₁ = u₃ := Option.some_injective _ (e.injective (hu₁.trans hu₃.symm))
    have eq3 : v₂ = v₃ := Option.some_injective _ (e.injective (hv₂.trans hv₃.symm))
    subst eq1 eq2 eq3
    rcases u₁ with _ | _ <;> rcases v₁ with _ | _ <;> rcases v₂ with _ | _ <;>
      simp [K33] at h12 h23 h13
  have hpart' : H.degree w + Er.card = H.edgeFinset.card := hEw_card ▸ hpart
  have hw_spec := (List.all_eq_true.mp hblock) w (List.mem_finRange w)
  simp only [Bool.or_eq_true, Bool.and_eq_true, List.any_eq_true, List.all_eq_true,
    decide_eq_true_eq] at hw_spec
  rcases hw_spec with ((hlt4 | hlt9) | ⟨heq9, a, _, b, _, c, _, htri⟩) | ⟨heq10, hall_uv⟩
  · omega
  · omega
  · have hEr_eq : Kf = Er := Finset.eq_of_subset_of_card_le hKf_sub (by omega)
    rcases htri with ⟨_, _, haw, hbw, hcw, hab, hbc, hac⟩
    exact hnot_tri_Kf a b c
      ⟨hEr_eq ▸ Finset.mem_filter.mpr
        ⟨H.mem_edgeFinset.mpr hab, by simp [Sym2.mem_iff, haw.symm, hbw.symm]⟩,
       hEr_eq ▸ Finset.mem_filter.mpr
        ⟨H.mem_edgeFinset.mpr hbc, by simp [Sym2.mem_iff, hbw.symm, hcw.symm]⟩,
       hEr_eq ▸ Finset.mem_filter.mpr
        ⟨H.mem_edgeFinset.mpr hac, by simp [Sym2.mem_iff, haw.symm, hcw.symm]⟩⟩
  · have hsdiff1 : (Er \ Kf).card = 1 := by rw [Finset.card_sdiff_of_subset hKf_sub]; omega
    obtain ⟨f₀, hf₀⟩ := Finset.card_eq_one.mp hsdiff1
    induction f₀ using Sym2.ind with
    | _ x₀ y₀ =>
      have hne_xy : x₀ ≠ y₀ := H.ne_of_adj (H.mem_edgeFinset.mp (Finset.mem_filter.mp
        (Finset.mem_sdiff.mp (hf₀ ▸ Finset.mem_singleton_self _)).1).1)
      obtain ⟨u₀, v₀, huv_lt, hsym_eq⟩ : ∃ u₀ v₀ : Fin 7, u₀ < v₀ ∧ s(u₀, v₀) = s(x₀, y₀) := by
        rcases lt_or_gt_of_ne hne_xy with hlt | hgt
        · exact ⟨x₀, y₀, hlt, rfl⟩
        · exact ⟨y₀, x₀, hgt, Sym2.eq_swap⟩
      rcases hall_uv u₀ (List.mem_finRange u₀) v₀ (List.mem_finRange v₀) with
          hnlt | ⟨a, _, b, _, c, _, htri⟩
      · exact hnlt huv_lt
      · rcases htri with ⟨_, _, haw, hbw, hcw, hab, hbc, hac, hn1, hn2, hn3⟩
        have hmem_Kf : ∀ {p q : Fin 7}, p ≠ w → q ≠ w → H.Adj p q →
            s(p, q) ≠ s(u₀, v₀) → s(p, q) ∈ Kf := fun {p q} hpw hqw hpq hne_pq ↦ by
          by_contra hnot
          have hsdiff : s(p, q) ∈ Er \ Kf := Finset.mem_sdiff.mpr
            ⟨Finset.mem_filter.mpr ⟨H.mem_edgeFinset.mpr hpq,
              by simp [Sym2.mem_iff, hpw.symm, hqw.symm]⟩, hnot⟩
          rw [hf₀, Finset.mem_singleton, ← hsym_eq] at hsdiff; exact hne_pq hsdiff
        exact hnot_tri_Kf a b c
          ⟨hmem_Kf haw hbw hab hn1, hmem_Kf hbw hcw hbc hn2, hmem_Kf haw hcw hac hn3⟩

private lemma not_isMinor_k33PlusV_rookContractTwo_zero_one :
    ¬ IsMinor k33PlusV (rookContractTwo 0 1) := by
  let g : Fin 7 → Fin 7 := ![3, 0, 1, 2, 6, 5, 4]
  have h1 : ∀ u v : Fin 7, (rookContractTwo 0 1).Adj u v ↔ gamma1.Adj (g u) (g v) := by
    decide
  have hg_bij : Function.Bijective g := by decide
  let iso : rookContractTwo 0 1 ≃g gamma1 :=
    { toEquiv := Equiv.ofBijective g hg_bij
      map_rel_iff' := fun {u v} ↦ (h1 u v).symm }
  exact fun hmin ↦ not_isMinor_k33PlusV_gamma1 ((Iso.isMinor_congr_right iso).mp hmin)

private lemma isoContractEdge_of_iso {V W : Type*} {G₁ : SimpleGraph V} {G₂ : SimpleGraph W}
    (g : G₁ ≃g G₂) (x y : V) :
    Nonempty (G₁.contractEdge s(x, y) ≃g G₂.contractEdge s(g x, g y)) := by
  refine ⟨{
    toFun := Quotient.lift (fun u ↦ contractProj s(g x, g y) (g u)) fun u v h ↦ by
      rw [contractProj_eq_iff]; rcases h with rfl | h
      · exact Or.inl rfl
      · rcases Sym2.eq_iff.mp h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
          [exact Or.inr rfl; exact Or.inr Sym2.eq_swap]
    invFun := Quotient.lift (fun u ↦ contractProj s(x, y) (g.symm u)) fun u v h ↦ by
      rw [contractProj_eq_iff]; rcases h with rfl | h
      · exact Or.inl rfl
      · rcases Sym2.eq_iff.mp h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [Sym2.eq_swap]
    left_inv := Quotient.ind fun u ↦ by simp [contractProj_def]
    right_inv := Quotient.ind fun u ↦ by simp [contractProj_def]
    map_rel_iff' := fun {c₁ c₂} ↦ Quotient.ind₂ (fun u₁ u₂ ↦ by
      have heq : ∀ p q, contractProj s(g x, g y) (g p) = contractProj s(g x, g y) (g q) ↔
          contractProj s(x, y) p = contractProj s(x, y) q := fun p q ↦ by
        simp [contractProj_eq_iff, g.injective.eq_iff]
      change (G₂.contractEdge s(g x, g y)).Adj (contractProj _ (g u₁)) (contractProj _ (g u₂)) ↔
        (G₁.contractEdge s(x, y)).Adj (contractProj _ u₁) (contractProj _ u₂)
      rw [contractEdge_adj_iff, contractEdge_adj_iff, ne_eq, heq]
      exact ⟨fun ⟨hne, p, q, hpq, hp, hq⟩ ↦ ⟨hne, g.symm p, g.symm q,
          g.symm.map_rel_iff.mpr hpq, (heq _ _).mp (by simpa using hp),
          (heq _ _).mp (by simpa using hq)⟩,
        fun ⟨hne, p, q, hpq, hp, hq⟩ ↦ ⟨hne, g p, g q, g.map_rel_iff.mpr hpq,
          (heq _ _).mpr hp, (heq _ _).mpr hq⟩⟩) c₁ c₂ }⟩

/-- The line graph `(completeBipartiteGraph (Fin 3) (Fin 3)).lineGraph` ($L(K_{3,3})$) excludes
$K_{3,3}+v$ as a minor. -/
theorem not_isMinor_k33PlusV_lineGraph_completeBipartiteGraph_fin3 :
    ¬ IsMinor k33PlusV (completeBipartiteGraph (Fin 3) (Fin 3)).lineGraph := by
  intro hmin_L
  have hmin : IsMinor k33PlusV rookThree' :=
    (Iso.isMinor_congr_right rookThreeIsoLineGraphK33').mpr hmin_L
  have h4r : rookThree'.IsVertexConnected 4 :=
    rookThreeIsoLineGraphK33'.isVertexConnected_iff.mp
      SimpleGraph.not_isFourConnectedChain_lineGraph_completeBipartiteGraph_fin3.1
  have hconn_r : rookThree'.Connected := h4r.connected (by norm_cast)
  obtain ⟨p, q, hpq, hmin_c1⟩ :=
    exists_adj_isMinor_contractEdge_of_lt_card hconn_r (by decide) hmin
  have hauto_edge : ∃ g : rookThree' ≃g rookThree', g p = (0, 0) ∧ g q = (0, 1) := by
    let mkPerm : ∀ a b : Fin 3, Equiv.Perm (Fin 3) := fun a b ↦
      (Equiv.swap a 0).trans (Equiv.swap (Equiv.swap a 0 b) 1)
    have hmk0 : ∀ {a b : Fin 3}, a ≠ b → mkPerm a b a = 0 :=
      fun {a b} h ↦ by revert a b h; decide
    have hmk1 : ∀ {a b : Fin 3}, a ≠ b → mkPerm a b b = 1 :=
      fun {a b} h ↦ by revert a b h; decide
    let prodIso : ∀ σ₁ σ₂ : Equiv.Perm (Fin 3), rookThree' ≃g rookThree' := fun σ₁ σ₂ ↦
      { toEquiv := Equiv.prodCongr σ₁ σ₂
        map_rel_iff' := fun {x y} ↦ by
          simp [rookThree', σ₁.injective.eq_iff, σ₂.injective.eq_iff] }
    let swapIso : rookThree' ≃g rookThree' :=
      { toEquiv := Equiv.prodComm (Fin 3) (Fin 3)
        map_rel_iff' := fun {x y} ↦ by simp [rookThree']; tauto }
    rcases hpq with ⟨hrow, hcol⟩ | ⟨hrow, hcol⟩
    · exact ⟨prodIso (Equiv.swap p.1 0) (mkPerm p.2 q.2),
        Prod.ext (Equiv.swap_apply_left p.1 0) (hmk0 hcol),
        Prod.ext (hrow ▸ Equiv.swap_apply_left p.1 0) (hmk1 hcol)⟩
    · exact ⟨swapIso.trans (prodIso (Equiv.swap p.2 0) (mkPerm p.1 q.1)),
        Prod.ext (Equiv.swap_apply_left p.2 0) (hmk0 hrow),
        Prod.ext (hcol ▸ Equiv.swap_apply_left p.2 0) (hmk1 hrow)⟩
  obtain ⟨g, hgp, hgq⟩ := hauto_edge
  obtain ⟨iso1⟩ := isoContractEdge_of_iso g p q
  rw [hgp, hgq] at iso1
  have hmin1 : IsMinor k33PlusV rookContractOne :=
    (Iso.isMinor_congr_right (iso1.trans rookContractZeroOneIso)).mp hmin_c1
  have hconn1 : rookContractOne.Connected := rookContractZeroOneIso.connected_iff.mp
    ((show rookThree'.Adj (0, 0) (0, 1) from
      Or.inl ⟨rfl, by decide⟩).connected_contractEdge_iff.mpr hconn_r)
  obtain ⟨x, y, hxy, hmin_c2⟩ :=
    exists_adj_isMinor_contractEdge_of_lt_card hconn1 (by decide) hmin1
  obtain ⟨a, b, hab_lt, hsym, hadj_ab⟩ :
      ∃ a b : Fin 8, a < b ∧ s(x, y) = s(a, b) ∧ rookContractOne.Adj a b := by
    rcases lt_or_gt_of_ne hxy.ne with hlt | hgt
    · exact ⟨x, y, hlt, rfl, hxy⟩
    · exact ⟨y, x, hgt, Sym2.eq_swap, hxy.symm⟩
  rw [hsym] at hmin_c2
  have hmin2 : IsMinor k33PlusV (rookContractTwo a b) :=
    (Iso.isMinor_congr_right (rookContractOneEdgeIso hab_lt)).mp hmin_c2
  by_cases h01 : a = 0 ∧ b = 1
  · rcases h01 with ⟨rfl, rfl⟩; exact not_isMinor_k33PlusV_rookContractTwo_zero_one hmin2
  · have hcheck : ∀ u v : Fin 8, u < v → rookContractOne.Adj u v → ¬ (u = 0 ∧ v = 1) →
        fin7BlocksK33PlusV (rookContractTwo u v) = true := by decide
    exact not_isMinor_k33PlusV_of_fin7Blocks (hcheck a b hab_lt hadj_ab h01) hmin2

end Papers.arxiv_2310_12283
