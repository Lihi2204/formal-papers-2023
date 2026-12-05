module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Omer Angel, Jacob Richey, Yinon Spinka,
   Amir Yehudayoff, "Random walks on regular trees can not be slowed down", arXiv:2302.00760,
   https://arxiv.org/abs/2302.00760, DOI: https://doi.org/10.1214/24-ejp1109. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2302_00760/README.md.
-/

public import Papers.arxiv_2302_00760.Defs
public import PaperLib.Analysis.Convex.Majorization

import PaperLib.Probability.TreeHeatKernel.Boundary

/-!
# Isoperimetric Inequalities and Quasi-Ball Majorization on Regular Trees

This module formalizes Section 2 (and the quasi-ball preservation property of $K_i$ from
Section 3) of Angel–Richey–Spinka–Yehudayoff (`arXiv:2302.00760`), establishing sharp
isoperimetric identities and majorization inequalities for multiplicity level sets $K_i(J)$ on
locally finite $d$-regular trees ($d \ge 2$).

## Main declarations

* `Papers.arxiv_2302_00760.prop_iso_exact`: exact closed-neighborhood formula
  $|N(J)| = (d - 1)|J| + \kappa_1(J) + \kappa_2(J)$.
* `Papers.arxiv_2302_00760.prop_iso`: isolated/connected vertex isoperimetric lower bound.
* `Papers.arxiv_2302_00760.ballFinset_eq_quasiBall`,
  `Papers.arxiv_2302_00760.treeBallInt_isQuasiBall`: every rooted ball is a quasi-ball.
* `Papers.arxiv_2302_00760.isQuasiBall_kSet`,
  `Papers.arxiv_2302_00760.card_kSet_quasiBall_one`,
  `Papers.arxiv_2302_00760.kSet_quasiBall_two_eq`,
  `Papers.arxiv_2302_00760.card_kSet_quasiBall_two`,
  `Papers.arxiv_2302_00760.card_kSet_quasiBall_of_ge_three`,
  `Papers.arxiv_2302_00760.sum_card_kSet_eq`.
* `Papers.arxiv_2302_00760.kSet_majorizedBy_quasiBall`: dominance $(|K_i(J)|) \succ (|K_i(B)|)$.

## Source correspondence

* `permuted-RW-20.tex`:
  * `\label{prop:iso-exact}`: `Papers.arxiv_2302_00760.prop_iso_exact`.
  * `\label{prop:iso}`: `Papers.arxiv_2302_00760.prop_iso`.
  * `\label{P:ki-mi-inequality}`: `Papers.arxiv_2302_00760.kSet_majorizedBy_quasiBall`.
  * `\label{obs:quasi-ball}`: `Papers.arxiv_2302_00760.isQuasiBall_kSet`.

## Formalization Notes

None. (In the proof of Proposition `P:ki-mi-inequality`, writing $|B| = |B_n| + a(d - 1) + c$
shifts $(|B| - 2)/(d - 1)$ at $n = 0$ because $|B_0| = 1$ whereas $|B_n| - 2 = (d - 1)|B_{n-1}|$
holds for $n \ge 1$; all theorem statements hold unconditionally using $(|B| - 2)/(d - 1)$ and
$(|B| - 2) \bmod (d - 1)$.)
-/

public section

open scoped BigOperators
open Finset SimpleGraph

namespace Papers.arxiv_2302_00760

/-! ### 1. Induced Component Recurrences and Exact Isoperimetry -/

section Isoperimetry

private lemma card_connectedComponent_induce_erase_of_isolated {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) (J : Finset V) {v : V} (hv : v ∈ J)
    (hisol : ∀ u ∈ J.erase v, ¬ G.Adj v u) :
    Nat.card (G.induce (J : Set V)).ConnectedComponent =
      Nat.card (G.induce (J.erase v : Set V)).ConnectedComponent + 1 := by
  let J' : Finset V := J.erase v
  let G' : SimpleGraph ↥(J' : Set V) := G.induce (J' : Set V)
  let GJ : SimpleGraph ↥(J : Set V) := G.induce (J : Set V)
  let ι : G' →g GJ :=
    { toFun := fun x ↦ ⟨x.1, Finset.mem_coe.mpr (Finset.mem_of_mem_erase x.2)⟩
      map_rel' := fun h ↦ h }
  let f : ↥(J : Set V) → G'.ConnectedComponent ⊕ Unit := fun x ↦
    if hx : x.1 = v then Sum.inr ()
    else Sum.inl (G'.connectedComponentMk
      ⟨x.1, Finset.mem_coe.mpr (Finset.mem_erase.mpr ⟨hx, x.2⟩)⟩)
  have hadj_f : ∀ {a b : ↥(J : Set V)}, GJ.Adj a b → f a = f b := by
    intro a b hab
    have hG : G.Adj a.1 b.1 := hab
    by_cases ha : a.1 = v <;> by_cases hb : b.1 = v
    · simp [f, ha, hb]
    · exact absurd (ha ▸ hG) (hisol b.1 (Finset.mem_erase.mpr ⟨hb, b.2⟩))
    · exact absurd (hb ▸ hG.symm) (hisol a.1 (Finset.mem_erase.mpr ⟨ha, a.2⟩))
    · simp only [f, ha, hb, ↓reduceDIte, Sum.inl.injEq]
      exact ConnectedComponent.connectedComponentMk_eq_of_adj hG
  have hwalk_f : ∀ {a b : ↥(J : Set V)}, GJ.Walk a b → f a = f b := fun p ↦ by
    induction p with
    | nil => rfl
    | cons h _ ih => exact (hadj_f h).trans ih
  let e : G'.ConnectedComponent ⊕ Unit ≃ GJ.ConnectedComponent :=
    { toFun := Sum.elim (ConnectedComponent.map ι)
        (fun _ ↦ GJ.connectedComponentMk ⟨v, Finset.mem_coe.mpr hv⟩)
      invFun := ConnectedComponent.lift f (fun _ _ p _ ↦ hwalk_f p)
      left_inv := by
        rintro (c | ⟨⟩)
        · refine c.ind fun x ↦ ?_
          have hx : x.1 ≠ v := (Finset.mem_erase.mp (Finset.mem_coe.mp x.2)).1
          simp [ι, f, hx]
        · simp [f]
      right_inv := ConnectedComponent.ind fun x ↦ by
        by_cases hx : x.1 = v
        · simp only [ConnectedComponent.lift_mk, f, hx, ↓reduceDIte, Sum.elim_inr]
          exact congrArg GJ.connectedComponentMk (Subtype.ext hx.symm)
        · simp only [ConnectedComponent.lift_mk, f, hx, ↓reduceDIte, Sum.elim_inl,
            ConnectedComponent.map_mk]
          rfl }
  have hfin : Finite G'.ConnectedComponent := inferInstance
  have hunit : Nat.card Unit = 1 := Nat.card_unique
  rw [Nat.card_congr e.symm, Nat.card_sum, hunit]

private lemma card_connectedComponent_induce_erase_of_reachable {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) (J : Finset V) {v u₀ : V} (hv : v ∈ J) (hu₀ : u₀ ∈ J.erase v)
    (hadj₀ : G.Adj v u₀)
    (hreach : ∀ u, ∀ hu : u ∈ J.erase v, G.Adj v u →
      (G.induce (J.erase v : Set V)).Reachable
        ⟨u₀, Finset.mem_coe.mpr hu₀⟩ ⟨u, Finset.mem_coe.mpr hu⟩) :
    Nat.card (G.induce (J : Set V)).ConnectedComponent =
      Nat.card (G.induce (J.erase v : Set V)).ConnectedComponent := by
  let J' : Finset V := J.erase v
  let G' : SimpleGraph ↥(J' : Set V) := G.induce (J' : Set V)
  let GJ : SimpleGraph ↥(J : Set V) := G.induce (J : Set V)
  let ι : G' →g GJ :=
    { toFun := fun x ↦ ⟨x.1, Finset.mem_coe.mpr (Finset.mem_of_mem_erase x.2)⟩
      map_rel' := fun h ↦ h }
  let rep : ↥(J : Set V) → ↥(J' : Set V) := fun x ↦
    if hx : x.1 = v then ⟨u₀, Finset.mem_coe.mpr hu₀⟩
    else ⟨x.1, Finset.mem_coe.mpr (Finset.mem_erase.mpr ⟨hx, x.2⟩)⟩
  have hadj_rep : ∀ {a b : ↥(J : Set V)}, GJ.Adj a b → G'.Reachable (rep a) (rep b) := by
    intro a b hab
    have hG : G.Adj a.1 b.1 := hab
    by_cases ha : a.1 = v <;> by_cases hb : b.1 = v
    · exact absurd (ha ▸ hb ▸ hG) (G.loopless.irrefl _)
    · simpa [rep, ha, hb] using hreach b.1 (Finset.mem_erase.mpr ⟨hb, b.2⟩) (ha ▸ hG)
    · simpa [rep, ha, hb] using (hreach a.1 (Finset.mem_erase.mpr ⟨ha, a.2⟩) (hb ▸ hG.symm)).symm
    · simp only [rep, ha, hb, ↓reduceDIte]
      exact Adj.reachable hG
  have hwalk_rep : ∀ {a b : ↥(J : Set V)}, GJ.Walk a b →
      G'.connectedComponentMk (rep a) = G'.connectedComponentMk (rep b) := fun p ↦ by
    induction p with
    | nil => rfl
    | cons h _ ih => exact (ConnectedComponent.sound (hadj_rep h)).trans ih
  let e : G'.ConnectedComponent ≃ GJ.ConnectedComponent :=
    { toFun := ConnectedComponent.map ι
      invFun := ConnectedComponent.lift (fun x ↦ G'.connectedComponentMk (rep x))
        (fun _ _ p _ ↦ hwalk_rep p)
      left_inv := ConnectedComponent.ind fun x ↦ by
        have hx : x.1 ≠ v := (Finset.mem_erase.mp (Finset.mem_coe.mp x.2)).1
        simp [ι, rep, hx]
      right_inv := ConnectedComponent.ind fun x ↦ by
        by_cases hx : x.1 = v
        · simp only [ConnectedComponent.lift_mk, rep, hx, ↓reduceDIte, ConnectedComponent.map_mk]
          have hvu : GJ.Adj ⟨v, Finset.mem_coe.mpr hv⟩ ⟨u₀, Finset.mem_coe.mpr
              (Finset.mem_of_mem_erase hu₀)⟩ := hadj₀
          exact (ConnectedComponent.connectedComponentMk_eq_of_adj hvu).symm.trans
            (congrArg GJ.connectedComponentMk (Subtype.ext hx.symm))
        · simp [ι, rep, hx] }
  exact Nat.card_congr e.symm

private lemma card_pair_sub_eq {V : Type*} [DecidableEq V] {S : Finset V} {v p : V}
    (hvp : p ≠ v) (hsub : S ⊆ {v, p}) :
    S.card = (if v ∈ S then 1 else 0) + (if p ∈ S then 1 else 0) := by
  by_cases hv : v ∈ S <;> by_cases hp : p ∈ S
  · have hEq : S = {v, p} := Finset.Subset.antisymm hsub
      (Finset.insert_subset_iff.mpr ⟨hv, Finset.singleton_subset_iff.mpr hp⟩)
    simp [hEq, hvp.symm]
  · have hEq : S = {v} := Finset.Subset.antisymm (fun x hx ↦
      (Finset.mem_insert.mp (hsub hx)).elim Finset.mem_singleton.mpr
        fun hx' ↦ absurd ((Finset.mem_singleton.mp hx') ▸ hx) hp)
      (Finset.singleton_subset_iff.mpr hv)
    simp [hEq, hvp]
  · have hEq : S = {p} := Finset.Subset.antisymm (fun x hx ↦
      (Finset.mem_insert.mp (hsub hx)).elim (fun hx' ↦ absurd (hx' ▸ hx) hv) id)
      (Finset.singleton_subset_iff.mpr hp)
    simp [hEq, hvp.symm]
  · have hEq : S = ∅ := Finset.eq_empty_of_forall_notMem fun x hx ↦
      (Finset.mem_insert.mp (hsub hx)).elim (fun hx' ↦ hv (hx' ▸ hx))
        fun hx' ↦ hp ((Finset.mem_singleton.mp hx') ▸ hx)
    simp [hEq]

private lemma card_insert_inter_eq {V : Type*} [DecidableEq V] {x : V} {A B : Finset V}
    (hx : x ∉ A) :
    (insert x A ∩ B).card = (if x ∈ B then 1 else 0) + (A ∩ B).card := by
  by_cases hxB : x ∈ B
  · have hinter : insert x A ∩ B = insert x (A ∩ B) := by
      ext y; simp only [Finset.mem_inter, Finset.mem_insert]
      exact ⟨fun ⟨hy, hyB⟩ ↦ hy.elim Or.inl (fun h ↦ Or.inr ⟨h, hyB⟩),
        fun hy ↦ hy.elim (fun h ↦ ⟨Or.inl h, h ▸ hxB⟩) (fun h ↦ ⟨Or.inr h.1, h.2⟩)⟩
    rw [hinter, Finset.card_insert_of_notMem (fun h ↦ hx (Finset.mem_inter.mp h).1)]
    simp only [hxB, ↓reduceIte]; omega
  · have hinter : insert x A ∩ B = A ∩ B := by
      ext y; simp only [Finset.mem_inter, Finset.mem_insert]
      exact ⟨fun ⟨hy, hyB⟩ ↦ ⟨hy.resolve_left (fun h ↦ hxB (h ▸ hyB)), hyB⟩,
        fun ⟨hyA, hyB⟩ ↦ ⟨Or.inr hyA, hyB⟩⟩
    rw [hinter]
    simp only [hxB, ↓reduceIte, zero_add]

private lemma card_closedNhd_inter_eq_of_ne {V : Type*} {T : SimpleGraph V} [DecidableEq V]
    [T.LocallyFinite] (hTree : T.IsTree) {v₀ u : V} (hu : u ≠ v₀) (B : Finset V) :
    (closedNhd T u ∩ B).card =
      (if hTree.treeParent v₀ u ∈ B then 1 else 0) + (if u ∈ B then 1 else 0) +
        (hTree.childrenFinset v₀ u ∩ B).card := by
  let p := hTree.treeParent v₀ u
  have hp_child : hTree.IsChild v₀ p u := hTree.isChild_treeParent hu
  have hch_eq : closedNhd T u = insert p (insert u (hTree.childrenFinset v₀ u)) := by
    ext w
    simp only [mem_closedNhd_iff, Finset.mem_insert, hTree.mem_childrenFinset_iff]
    constructor
    · rintro (rfl | hadj)
      · exact Or.inr (Or.inl rfl)
      · rcases (hTree.adj_iff_isChild_or_isChild (o := v₀)).mp hadj with hc | hp
        · exact Or.inr (Or.inr hc)
        · exact Or.inl (hTree.isAncestor_treeParent_of_isChild hp).symm
    · rintro (rfl | rfl | hc)
      · exact Or.inr hp_child.adj.symm
      · exact Or.inl rfl
      · exact Or.inr hc.adj
  have hp_not_mem_ch : p ∉ hTree.childrenFinset v₀ u := fun hmem ↦ by
    have h1 := hp_child.vertexLength_eq
    have h2 := (hTree.mem_childrenFinset_iff.mp hmem).vertexLength_eq
    omega
  have hu_not_mem_ch : u ∉ hTree.childrenFinset v₀ u := fun hmem ↦
    (hTree.mem_childrenFinset_iff.mp hmem).ne rfl
  have hp_not_ins : p ∉ insert u (hTree.childrenFinset v₀ u) := by
    simp [hp_child.ne, hp_not_mem_ch]
  rw [hch_eq, card_insert_inter_eq hp_not_ins, card_insert_inter_eq hu_not_mem_ch, add_assoc]

/-- **Exact vertex-neighborhood isoperimetry on regular trees** (`prop:iso-exact`, L349-352):
for every finite subset `J` of a locally finite `d`-regular tree (`d ≥ 2`),
`|N(J)| = (d - 1)|J| + κ₁(J) + κ₂(J)`. -/
theorem prop_iso_exact {V : Type*} (T : SimpleGraph V) [DecidableEq V] [T.LocallyFinite]
    (hTree : T.IsTree) {d : ℕ} (hd : 2 ≤ d) (hReg : T.IsRegularOfDegree d) (J : Finset V) :
    (closedNhdSet T J).card = (d - 1) * J.card + compCount1 T J + compCount2 T J := by
  classical
  suffices h : ∀ n : ℕ, ∀ J : Finset V, J.card = n →
      (closedNhdSet T J).card = (d - 1) * J.card + compCount1 T J + compCount2 T J from
    h J.card J rfl
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro J hJn
    rcases J.eq_empty_or_nonempty with rfl | ⟨v₀, hv₀⟩
    · have hem : IsEmpty ↥((∅ : Finset V) : Set V) := ⟨fun x ↦ Finset.notMem_empty x.1 x.2⟩
      have hc1 : compCount1 T (∅ : Finset V) = 0 := compCount1_def T ∅ ▸ Nat.card_of_isEmpty
      have hc2 : compCount2 T (∅ : Finset V) = 0 := compCount2_def T ∅ ▸ Nat.card_of_isEmpty
      simp [closedNhdSet_def, hc1, hc2]
    · obtain ⟨v, hvJ, hvmax⟩ := Finset.exists_max_image J (fun u ↦ T.dist v₀ u) ⟨v₀, hv₀⟩
      let J' : Finset V := J.erase v
      rcases J'.eq_empty_or_nonempty with hJ'em | hJ'ne
      · have hJsing : J = {v} := by
          ext u; rw [Finset.mem_singleton]
          refine ⟨fun hu ↦ ?_, fun hu ↦ hu ▸ hvJ⟩
          by_contra huv
          have huJ' : u ∈ J' := Finset.mem_erase.mpr ⟨huv, hu⟩
          rw [hJ'em] at huJ'; exact Finset.notMem_empty u huJ'
        subst hJsing
        have hN : closedNhdSet T {v} = closedNhd T v := by
          rw [closedNhdSet_def, Finset.singleton_biUnion]
        have hc1 : compCount1 T ({v} : Finset V) = 1 := by
          rw [compCount1_def, card_connectedComponent_eq_one_iff]
          exact {
            preconnected := fun x y ↦ by
              rw [Subtype.ext
                ((Finset.mem_singleton.mp x.2).trans (Finset.mem_singleton.mp y.2).symm)]
            nonempty := ⟨⟨v, Finset.mem_coe.mpr (Finset.mem_singleton_self v)⟩⟩ }
        have hc2 : compCount2 T ({v} : Finset V) = 1 := by
          rw [compCount2_def, card_connectedComponent_eq_one_iff]
          exact {
            preconnected := fun x y ↦ by
              rw [Subtype.ext
                ((Finset.mem_singleton.mp x.2).trans (Finset.mem_singleton.mp y.2).symm)]
            nonempty := ⟨⟨v, Finset.mem_coe.mpr (Finset.mem_singleton_self v)⟩⟩ }
        rw [hN, card_closedNhd_of_regular T hReg v, Finset.card_singleton, hc1, hc2]; omega
      · have hv_ne : v ≠ v₀ := by
          intro hvv₀
          obtain ⟨w, hw⟩ := hJ'ne
          obtain ⟨hwv, hwJ⟩ := Finset.mem_erase.mp hw
          have hle : T.dist v₀ w ≤ T.dist v₀ v := hvmax w hwJ
          rw [hvv₀, T.dist_self] at hle
          exact hwv (((hTree.connected.dist_eq_zero_iff.mp
            (Nat.eq_zero_of_le_zero hle)).symm).trans hvv₀.symm)
        let p := hTree.treeParent v₀ v
        have hp_child : hTree.IsChild v₀ p v := hTree.isChild_treeParent hv_ne
        have hp_adj : T.Adj p v := hp_child.adj
        have hp_ne : p ≠ v := hp_child.ne
        have hnot_child_J' : ∀ u ∈ J', ¬ hTree.IsChild v₀ v u := by
          intro u hu hc
          have hle : T.dist v₀ u ≤ T.dist v₀ v := hvmax u (Finset.mem_of_mem_erase hu)
          have hdist := (hTree.isChild_iff_adj_and_dist_eq.mp hc).2
          omega
        have hsub_inter : closedNhd T v ∩ closedNhdSet T J' ⊆ {v, p} := by
          intro x hx
          rw [Finset.mem_inter, mem_closedNhd_iff, mem_closedNhdSet_iff] at hx
          rcases hx with ⟨hxv, u, huJ', hxu⟩
          rcases hxv with rfl | hadjvx
          · exact Finset.mem_insert_self _ _
          · rcases (hTree.adj_iff_isChild_or_isChild (o := v₀)).mp hadjvx with hvc | hpc
            · exfalso
              have hx_dist : T.dist v₀ x = T.dist v₀ v + 1 :=
                (hTree.isChild_iff_adj_and_dist_eq.mp hvc).2
              rcases (mem_closedNhd_iff T).mp hxu with rfl | hadjux
              · exact hnot_child_J' x huJ' hvc
              · rcases (hTree.adj_iff_isChild_or_isChild (o := v₀)).mp hadjux with huc | hxc
                · exact (Finset.mem_erase.mp huJ').1 (huc.unique_parent hvc)
                · have hu_dist : T.dist v₀ u = T.dist v₀ x + 1 :=
                    (hTree.isChild_iff_adj_and_dist_eq.mp hxc).2
                  have hle : T.dist v₀ u ≤ T.dist v₀ v := hvmax u (Finset.mem_of_mem_erase huJ')
                  omega
            · exact Finset.mem_insert_of_mem
                (Finset.mem_singleton.mpr (hTree.isAncestor_treeParent_of_isChild hpc).symm)
        let N₁ : Finset V := closedNhd T v ∩ J'
        let N₂ : Finset V := closedNhd T p ∩ J'
        have hv_mem_iff : v ∈ closedNhd T v ∩ closedNhdSet T J' ↔ N₁.Nonempty := by
          simp only [Finset.mem_inter, self_mem_closedNhd, true_and, mem_closedNhdSet_iff,
            Finset.Nonempty, N₁]
          exact ⟨fun ⟨u, hu, hvu⟩ ↦ ⟨u, (mem_closedNhd_symm T).mp hvu, hu⟩,
            fun ⟨u, huv, hu⟩ ↦ ⟨u, hu, (mem_closedNhd_symm T).mpr huv⟩⟩
        have hp_mem_iff : p ∈ closedNhd T v ∩ closedNhdSet T J' ↔ N₂.Nonempty := by
          have hp_mem : p ∈ closedNhd T v := (mem_closedNhd_iff T).mpr (Or.inr hp_adj.symm)
          simp only [Finset.mem_inter, hp_mem, true_and, mem_closedNhdSet_iff, Finset.Nonempty, N₂]
          exact ⟨fun ⟨u, hu, hpu⟩ ↦ ⟨u, (mem_closedNhd_symm T).mp hpu, hu⟩,
            fun ⟨u, hpu, hu⟩ ↦ ⟨u, hu, (mem_closedNhd_symm T).mpr hpu⟩⟩
        have hinter_card : (closedNhd T v ∩ closedNhdSet T J').card =
            (if N₁.Nonempty then 1 else 0) + (if N₂.Nonempty then 1 else 0) := by
          rw [card_pair_sub_eq hp_ne hsub_inter]
          simp only [hv_mem_iff, hp_mem_iff]
        have hN₁_sub : N₁ ⊆ {p} := by
          intro u hu
          rw [Finset.mem_inter, mem_closedNhd_iff] at hu
          rcases hu with ⟨rfl | hadjvu, huJ'⟩
          · exact absurd rfl (Finset.mem_erase.mp huJ').1
          · rcases (hTree.adj_iff_isChild_or_isChild (o := v₀)).mp hadjvu with hc | hpc
            · exact absurd hc (hnot_child_J' u huJ')
            · exact Finset.mem_singleton.mpr (hTree.isAncestor_treeParent_of_isChild hpc).symm
        have hc1_rec : compCount1 T J + (if N₁.Nonempty then 1 else 0) = compCount1 T J' + 1 := by
          rw [compCount1_def, compCount1_def]
          by_cases hN₁ : N₁.Nonempty
          · obtain ⟨u₀, hu₀⟩ := id hN₁
            have hu₀_eq : u₀ = p := Finset.mem_singleton.mp (hN₁_sub hu₀)
            subst hu₀_eq
            have heq := card_connectedComponent_induce_erase_of_reachable T J hvJ
              (Finset.mem_inter.mp hu₀).2 hp_adj.symm fun u huJ' hadjvu ↦ by
                have hu_mem : u ∈ N₁ := Finset.mem_inter.mpr
                  ⟨(mem_closedNhd_iff T).mpr (Or.inr hadjvu), huJ'⟩
                obtain rfl : u = p := Finset.mem_singleton.mp (hN₁_sub hu_mem)
                exact Reachable.refl _
            simp only [hN₁, ↓reduceIte, J']
            exact congrArg (· + 1) heq
          · have heq := card_connectedComponent_induce_erase_of_isolated T J hvJ fun u huJ' hadj ↦
              hN₁ ⟨u, Finset.mem_inter.mpr ⟨(mem_closedNhd_iff T).mpr (Or.inr hadj), huJ'⟩⟩
            simp only [hN₁, ↓reduceIte, J']
            exact heq
        have hadj2_iff : ∀ u ∈ J', (distLeTwoGraph T).Adj v u ↔ u ∈ N₂ := by
          intro u huJ'
          rw [distLeTwoGraph_adj]
          constructor
          · rintro ⟨hvu, hdist⟩
            refine Finset.mem_inter.mpr ⟨?_, huJ'⟩
            obtain ⟨pw, hplen⟩ := hTree.connected.exists_walk_length_eq_dist v u
            rw [← hplen] at hdist
            cases pw with
            | nil => exact absurd rfl hvu
            | @cons _ z _ hvz p1 =>
              cases p1 with
              | nil =>
                rcases (hTree.adj_iff_isChild_or_isChild (o := v₀)).mp hvz with hc | hpc
                · exact absurd hc (hnot_child_J' u huJ')
                · exact (hTree.isAncestor_treeParent_of_isChild hpc) ▸ self_mem_closedNhd T p
              | @cons _ w _ hzw p2 =>
                cases p2 with
                | nil =>
                  rcases (hTree.adj_iff_isChild_or_isChild (o := v₀)).mp hvz with hc | hpc
                  · exfalso
                    have hz_dist : T.dist v₀ z = T.dist v₀ v + 1 :=
                      (hTree.isChild_iff_adj_and_dist_eq.mp hc).2
                    rcases (hTree.adj_iff_isChild_or_isChild (o := v₀)).mp hzw with hzc | hwc
                    · have hu_dist : T.dist v₀ u = T.dist v₀ z + 1 :=
                        (hTree.isChild_iff_adj_and_dist_eq.mp hzc).2
                      have hle : T.dist v₀ u ≤ T.dist v₀ v := hvmax u (Finset.mem_of_mem_erase huJ')
                      omega
                    · exact hvu (hwc.unique_parent hc).symm
                  · rw [← hTree.isAncestor_treeParent_of_isChild hpc] at hzw
                    exact (mem_closedNhd_iff T).mpr (Or.inr hzw)
                | cons _ _ =>
                  simp only [Walk.length_cons] at hdist
                  omega
          · intro huN₂
            refine ⟨(Finset.mem_erase.mp huJ').1.symm, ?_⟩
            rcases (mem_closedNhd_iff T).mp (Finset.mem_inter.mp huN₂).1 with rfl | hadjpu
            · exact (T.dist_eq_one_iff_adj.mpr hp_adj.symm).le.trans (by omega)
            · have htri := hTree.connected.dist_triangle (u := v) (v := p) (w := u)
              rw [T.dist_eq_one_iff_adj.mpr hp_adj.symm, T.dist_eq_one_iff_adj.mpr hadjpu] at htri
              exact htri
        have hc2_rec : compCount2 T J + (if N₂.Nonempty then 1 else 0) = compCount2 T J' + 1 := by
          rw [compCount2_def, compCount2_def]
          by_cases hN₂ : N₂.Nonempty
          · obtain ⟨u₀, hu₀⟩ := id hN₂
            have hu₀J' : u₀ ∈ J' := (Finset.mem_inter.mp hu₀).2
            have hadj₀ : (distLeTwoGraph T).Adj v u₀ := (hadj2_iff u₀ hu₀J').mpr hu₀
            have heq := card_connectedComponent_induce_erase_of_reachable (distLeTwoGraph T) J hvJ
              hu₀J' hadj₀ fun u huJ' hadjvu ↦ by
                by_cases huu₀ : u = u₀
                · subst huu₀; exact Reachable.refl _
                · have huN₂ : u ∈ N₂ := (hadj2_iff u huJ').mp hadjvu
                  have h1 : T.dist u₀ p ≤ 1 := by
                    rcases (mem_closedNhd_iff T).mp (Finset.mem_inter.mp hu₀).1 with rfl | h
                    · simp
                    · exact (T.dist_eq_one_iff_adj.mpr h.symm).le
                  have h2 : T.dist p u ≤ 1 := by
                    rcases (mem_closedNhd_iff T).mp (Finset.mem_inter.mp huN₂).1 with rfl | h
                    · simp
                    · exact (T.dist_eq_one_iff_adj.mpr h).le
                  have hdist : T.dist u₀ u ≤ 2 :=
                    (hTree.connected.dist_triangle (u := u₀) (v := p) (w := u)).trans (by omega)
                  exact Adj.reachable ((distLeTwoGraph_adj T).mpr ⟨Ne.symm huu₀, hdist⟩)
            simp only [hN₂, ↓reduceIte, J']
            exact congrArg (· + 1) heq
          · have heq := card_connectedComponent_induce_erase_of_isolated (distLeTwoGraph T) J hvJ
              fun u huJ' hadj ↦ hN₂ ⟨u, (hadj2_iff u huJ').mp hadj⟩
            simp only [hN₂, ↓reduceIte, J']
            exact heq
        have hN_union : closedNhdSet T J = closedNhd T v ∪ closedNhdSet T J' := by
          ext w
          simp only [mem_closedNhdSet_iff, Finset.mem_union, J', Finset.mem_erase]
          exact ⟨fun ⟨u, huJ, hwu⟩ ↦
            if huv : u = v then Or.inl (huv ▸ hwu) else Or.inr ⟨u, ⟨huv, huJ⟩, hwu⟩,
            fun h ↦ h.elim (fun hwv ↦ ⟨v, hvJ, hwv⟩) fun ⟨u, ⟨_, huJ⟩, hwu⟩ ↦ ⟨u, huJ, hwu⟩⟩
        have hcard_union := Finset.card_union_add_card_inter (closedNhd T v) (closedNhdSet T J')
        rw [← hN_union, card_closedNhd_of_regular T hReg v, hinter_card] at hcard_union
        have hcard_J' : J'.card + 1 = J.card := Finset.card_erase_add_one hvJ
        have hih := ih J'.card (by omega) J' rfl
        have hmul : (d - 1) * J.card = (d - 1) * J'.card + (d - 1) := by
          rw [← hcard_J', Nat.mul_add, Nat.mul_one]
        omega

private lemma one_le_compCount2_of_nonempty {V : Type*} (T : SimpleGraph V) {J : Finset V}
    (hJ : J.Nonempty) : 1 ≤ compCount2 T J := by
  rw [compCount2_def]
  obtain ⟨v, hv⟩ := hJ
  have hne : Nonempty ((distLeTwoGraph T).induce (J : Set V)).ConnectedComponent :=
    ⟨((distLeTwoGraph T).induce (J : Set V)).connectedComponentMk ⟨v, hv⟩⟩
  have hfin : Finite ((distLeTwoGraph T).induce (J : Set V)).ConnectedComponent := inferInstance
  exact Nat.card_pos

private lemma card_isoPoints_add_ite_le_compCount1 {V : Type*} (T : SimpleGraph V) [DecidableEq V]
    [T.LocallyFinite] (J : Finset V) :
    (isoPoints T J).card + (if (connPoints T J).Nonempty then 1 else 0) ≤ compCount1 T J := by
  classical
  rw [compCount1_def]
  let GJ := T.induce (J : Set V)
  have hfin : Finite GJ.ConnectedComponent := inferInstance
  have hfintype : Fintype GJ.ConnectedComponent := Fintype.ofFinite _
  have hiso_sub : isoPoints T J ⊆ J := fun v hv ↦ ((mem_isoPoints_iff T).mp hv).1
  have hiso_reach : ∀ {u : V} (hu : u ∈ isoPoints T J) {y : ↥(J : Set V)},
      GJ.Reachable ⟨u, hiso_sub hu⟩ y → y = ⟨u, hiso_sub hu⟩ := by
    intro u hu y hr
    obtain ⟨p⟩ := hr
    cases p with
    | nil => rfl
    | cons hadj _ =>
      have hu_eq := ((mem_isoPoints_iff T).mp hu).2
      have hy_mem : _ ∈ closedNhd T u ∩ J :=
        Finset.mem_inter.mpr ⟨(mem_closedNhd_iff T).mpr (Or.inr hadj), Subtype.prop _⟩
      rw [hu_eq, Finset.mem_singleton] at hy_mem
      exact absurd (Subtype.ext hy_mem.symm) hadj.ne
  by_cases hcon : (connPoints T J).Nonempty
  · obtain ⟨w, hw⟩ := id hcon
    have hwJ : w ∈ J := ((mem_connPoints_iff T).mp hw).1
    have hw_not_iso : w ∉ isoPoints T J := fun h ↦
      ((mem_connPoints_iff T).mp hw).2 ((mem_isoPoints_iff T).mp h).2
    let φ : Option (↥(isoPoints T J : Finset V)) → GJ.ConnectedComponent := fun x ↦
      match x with
      | none => GJ.connectedComponentMk ⟨w, hwJ⟩
      | some u => GJ.connectedComponentMk ⟨u.1, hiso_sub u.2⟩
    have hφ_inj : Function.Injective φ := by
      rintro (u₁ | u₁) (u₂ | u₂) heq
      · rfl
      · exfalso
        have hwu : w = u₂.1 :=
          congrArg Subtype.val (hiso_reach u₂.2 (ConnectedComponent.exact heq.symm))
        rw [hwu] at hw_not_iso
        exact hw_not_iso u₂.2
      · exfalso
        have hwu : w = u₁.1 :=
          congrArg Subtype.val (hiso_reach u₁.2 (ConnectedComponent.exact heq))
        rw [hwu] at hw_not_iso
        exact hw_not_iso u₁.2
      · exact congrArg some (Subtype.ext
          (congrArg Subtype.val (hiso_reach u₁.2 (ConnectedComponent.exact heq))).symm)
    have hcard := Fintype.card_le_of_injective φ hφ_inj
    rw [Fintype.card_option, Fintype.card_coe, ← Nat.card_eq_fintype_card] at hcard
    simpa only [hcon, ↓reduceIte] using hcard
  · let φ : ↥(isoPoints T J : Finset V) → GJ.ConnectedComponent := fun u ↦
      GJ.connectedComponentMk ⟨u.1, hiso_sub u.2⟩
    have hφ_inj : Function.Injective φ := fun u₁ u₂ heq ↦
      Subtype.ext (congrArg Subtype.val (hiso_reach u₁.2 (ConnectedComponent.exact heq))).symm
    have hcard := Fintype.card_le_of_injective φ hφ_inj
    rw [Fintype.card_coe, ← Nat.card_eq_fintype_card] at hcard
    simpa only [hcon, ↓reduceIte, add_zero] using hcard

/-- **Vertex isoperimetric lower bound separating isolated and connected vertices**
(`prop:iso`, L386-394): for every nonempty finite subset `J`,
`|N(J)| ≥ 1 + d|J|` when `con(J) = ∅`, and
`|N(J)| ≥ 2 + d|iso(J)| + (d - 1)|con(J)|` when `con(J) ≠ ∅`. -/
theorem prop_iso {V : Type*} (T : SimpleGraph V) [DecidableEq V] [T.LocallyFinite]
    (hTree : T.IsTree) {d : ℕ} (hd : 2 ≤ d) (hReg : T.IsRegularOfDegree d) {J : Finset V}
    (hJ : J.Nonempty) :
    (if connPoints T J = ∅ then 1 + d * J.card
      else 2 + d * (isoPoints T J).card + (d - 1) * (connPoints T J).card) ≤
      (closedNhdSet T J).card := by
  have hex := prop_iso_exact T hTree hd hReg J
  have hc1 := card_isoPoints_add_ite_le_compCount1 T J
  have hc2 := one_le_compCount2_of_nonempty T hJ
  have hpart := card_isoPoints_add_connPoints T J
  by_cases hcon : connPoints T J = ∅
  · have hnot : ¬ (connPoints T J).Nonempty := Finset.not_nonempty_iff_eq_empty.mpr hcon
    simp only [hnot, ↓reduceIte, add_zero] at hc1
    simp only [hcon, ↓reduceIte]
    rw [hcon, Finset.card_empty, add_zero] at hpart
    have hd_eq : (d - 1) * J.card + J.card = d * J.card := by
      have : (d - 1) + 1 = d := by omega
      rw [← Nat.add_one_mul, this]
    omega
  · have hne : (connPoints T J).Nonempty := Finset.nonempty_iff_ne_empty.mpr hcon
    simp only [hne, ↓reduceIte] at hc1
    simp only [hcon, ↓reduceIte]
    have hmul : (d - 1) * J.card =
        (d - 1) * (isoPoints T J).card + (d - 1) * (connPoints T J).card := by
      rw [← hpart, Nat.mul_add]
    have hiso_mul : (d - 1) * (isoPoints T J).card + (isoPoints T J).card =
        d * (isoPoints T J).card := by
      have : (d - 1) + 1 = d := by omega
      rw [← Nat.add_one_mul, this]
    rw [hmul] at hex
    rw [← hiso_mul]
    omega

/-- Every connected point of `J` has at least `2` points of `J` in its closed neighborhood,
so `connPoints T J ⊆ kSet T 2 J`. -/
theorem connPoints_subset_kSet_two {V : Type*} (T : SimpleGraph V) [DecidableEq V]
    [T.LocallyFinite] (J : Finset V) :
    connPoints T J ⊆ kSet T 2 J := by
  intro v hv
  rw [mem_connPoints_iff] at hv
  rw [mem_kSet_iff T (by omega)]
  have hsub : {v} ⊂ closedNhd T v ∩ J := Finset.ssubset_iff_subset_ne.mpr
    ⟨fun x hx ↦ by
      rw [Finset.mem_singleton.mp hx, Finset.mem_inter]
      exact ⟨self_mem_closedNhd T v, hv.1⟩, fun h ↦ hv.2 h.symm⟩
  have hlt := Finset.card_lt_card hsub
  rw [Finset.card_singleton] at hlt
  omega

end Isoperimetry

/-! ### 2. Balls, Quasi-Ball Preservation, and Exact Multiplicity Counts -/

section QuasiBallsAndKSets

private lemma cpo_dist_mono {V : Type*} {T : SimpleGraph V} {hTree : T.IsTree} {v₀ : V}
    {vseq : ℕ ≃ V} (hv : IsChildrenPreservingOrder T hTree v₀ vseq) {i j : ℕ} (hij : i ≤ j) :
    T.dist v₀ (vseq i) ≤ T.dist v₀ (vseq j) :=
  (isChildrenPreservingOrder_def T hTree v₀ vseq).mp hv |>.1 hij

private lemma cpo_child_lt {V : Type*} {T : SimpleGraph V} {hTree : T.IsTree} {v₀ : V}
    {vseq : ℕ ≃ V} (hv : IsChildrenPreservingOrder T hTree v₀ vseq) {u w cu cw : V}
    (hd : T.dist v₀ u = T.dist v₀ w) (huw : vseq.symm u < vseq.symm w)
    (hcu : hTree.IsChild v₀ u cu) (hcw : hTree.IsChild v₀ w cw) :
    vseq.symm cu < vseq.symm cw :=
  ((isChildrenPreservingOrder_def T hTree v₀ vseq).mp hv).2 hd huw hcu hcw

private lemma cpo_symm_lt_of_dist_lt {V : Type*} {T : SimpleGraph V} {hTree : T.IsTree} {v₀ : V}
    {vseq : ℕ ≃ V} (hv : IsChildrenPreservingOrder T hTree v₀ vseq) {u v : V}
    (hlt : T.dist v₀ u < T.dist v₀ v) : vseq.symm u < vseq.symm v := by
  by_contra hle
  push Not at hle
  have h := cpo_dist_mono hv hle
  rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply] at h
  omega

private lemma cpo_treeParent_mem_quasiBall {V : Type*} {T : SimpleGraph V} {hTree : T.IsTree}
    {v₀ : V} {vseq : ℕ ≃ V} (hv : IsChildrenPreservingOrder T hTree v₀ vseq) {s : ℕ} {v : V}
    (hv_ne : v ≠ v₀) (hvB : v ∈ quasiBall vseq s) :
    hTree.treeParent v₀ v ∈ quasiBall vseq s := by
  rw [mem_quasiBall_iff] at hvB ⊢
  have h1 := hTree.vertexLength_treeParent_add_one hv_ne
  rw [vertexLength_def, vertexLength_def] at h1
  exact (cpo_symm_lt_of_dist_lt hv (by omega)).trans hvB

private lemma cpo_children_subset_quasiBall {V : Type*} {T : SimpleGraph V} [T.LocallyFinite]
    {hTree : T.IsTree} {v₀ : V} {vseq : ℕ ≃ V}
    (hv : IsChildrenPreservingOrder T hTree v₀ vseq) {s : ℕ} {u v cv : V}
    (huv : vseq.symm u < vseq.symm v) (hcv : hTree.IsChild v₀ v cv)
    (hcvB : cv ∈ quasiBall vseq s) : hTree.childrenFinset v₀ u ⊆ quasiBall vseq s := by
  intro cu hcu
  rw [hTree.mem_childrenFinset_iff] at hcu
  rw [mem_quasiBall_iff] at hcvB ⊢
  have hdist_uv : T.dist v₀ u ≤ T.dist v₀ v := by
    have h := cpo_dist_mono hv huv.le
    simpa using h
  rcases lt_or_eq_of_le hdist_uv with hlt | heq
  · have h1 := (hTree.isChild_iff_adj_and_dist_eq.mp hcu).2
    have h2 := (hTree.isChild_iff_adj_and_dist_eq.mp hcv).2
    exact (cpo_symm_lt_of_dist_lt hv (by omega)).trans hcvB
  · exact (cpo_child_lt hv heq huv hcu hcv).trans hcvB

private lemma isQuasiBall_of_downwardClosed {V : Type*} (vseq : ℕ ≃ V) (S : Finset V)
    (hdown : ∀ {u v : V}, v ∈ S → vseq.symm u < vseq.symm v → u ∈ S) :
    IsQuasiBall vseq S := by
  classical
  rw [isQuasiBall_iff]
  refine ⟨S.card, ?_⟩
  have hsub : S ⊆ quasiBall vseq S.card := by
    intro v hv
    rw [mem_quasiBall_iff]
    by_contra hge
    push Not at hge
    have hrange : Finset.range (vseq.symm v + 1) ⊆ S.map vseq.symm.toEmbedding := by
      intro i hi
      rw [Finset.mem_range] at hi
      rw [Finset.mem_map, Equiv.coe_toEmbedding]
      refine ⟨vseq i, ?_, Equiv.symm_apply_apply _ _⟩
      rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp hi) with hlt | rfl
      · exact hdown hv (by simpa using hlt)
      · simpa using hv
    have hcard := Finset.card_le_card hrange
    rw [Finset.card_range, Finset.card_map] at hcard
    omega
  exact Finset.eq_of_subset_of_card_le hsub (by rw [card_quasiBall])

/-- Every finite rooted ball `hTree.ballFinset v₀ n` equals the quasi-ball of its cardinality
under any children-preserving ordering `vseq`. -/
theorem ballFinset_eq_quasiBall {V : Type*} (T : SimpleGraph V) [T.LocallyFinite]
    (hTree : T.IsTree) {v₀ : V} {vseq : ℕ ≃ V}
    (hv : IsChildrenPreservingOrder T hTree v₀ vseq) (n : ℕ) :
    hTree.ballFinset v₀ n = quasiBall vseq (hTree.ballFinset v₀ n).card := by
  have hqb : IsQuasiBall vseq (hTree.ballFinset v₀ n) := by
    refine isQuasiBall_of_downwardClosed vseq _ fun {u v} hmem hlt ↦ ?_
    rw [hTree.mem_ballFinset_iff, vertexLength_def] at hmem ⊢
    have hle := cpo_dist_mono hv hlt.le
    rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply] at hle
    exact hle.trans hmem
  obtain ⟨s, hs⟩ := isQuasiBall_iff.mp hqb
  have hsc : (hTree.ballFinset v₀ n).card = s := by rw [hs, card_quasiBall]
  rwa [hsc]

/-- Every integer-indexed ball `treeBallInt T hTree v₀ z` (including `z < 0`) is a quasi-ball. -/
theorem treeBallInt_isQuasiBall {V : Type*} (T : SimpleGraph V) [T.LocallyFinite]
    (hTree : T.IsTree) {v₀ : V} {vseq : ℕ ≃ V}
    (hv : IsChildrenPreservingOrder T hTree v₀ vseq) (z : ℤ) :
    IsQuasiBall vseq (treeBallInt T hTree v₀ z) := by
  rw [treeBallInt_def]
  split_ifs with hz
  · rw [isQuasiBall_iff]
    exact ⟨(hTree.ballFinset v₀ z.toNat).card, ballFinset_eq_quasiBall T hTree hv z.toNat⟩
  · rw [isQuasiBall_iff]
    exact ⟨0, (quasiBall_zero vseq).symm⟩

private lemma card_childrenFinset_of_ne_regular {V : Type*} {T : SimpleGraph V}
    [T.LocallyFinite] {d : ℕ} (hTree : T.IsTree) (hReg : T.IsRegularOfDegree d)
    {v₀ u : V} (hu : u ≠ v₀) :
    (hTree.childrenFinset v₀ u).card = d - 1 := by
  classical
  have hdeg := (T.card_neighborFinset_eq_degree u).trans (hReg u)
  have hpar_not : hTree.treeParent v₀ u ∉ hTree.childrenFinset v₀ u := fun hc ↦ by
    have h1 := (hTree.isChild_treeParent hu).vertexLength_eq
    have h2 := (hTree.mem_childrenFinset_iff.mp hc).vertexLength_eq
    omega
  have hunion : T.neighborFinset u =
      insert (hTree.treeParent v₀ u) (hTree.childrenFinset v₀ u) := by
    ext w
    simp only [mem_neighborFinset, Finset.mem_insert, hTree.mem_childrenFinset_iff]
    exact ⟨fun hadj ↦ ((hTree.adj_iff_isChild_or_isChild (o := v₀)).mp hadj).elim Or.inr
      fun hp ↦ Or.inl (hTree.isAncestor_treeParent_of_isChild hp).symm,
      fun h ↦ h.elim (fun h' ↦ h' ▸ (hTree.adj_treeParent hu).symm) IsTree.IsChild.adj⟩
  rw [hunion, Finset.card_insert_of_notMem hpar_not] at hdeg
  omega

private lemma ballFinset_one_eq_closedNhd {V : Type*} {T : SimpleGraph V} [DecidableEq V]
    [T.LocallyFinite] (hTree : T.IsTree) (v₀ : V) :
    hTree.ballFinset v₀ 1 = closedNhd T v₀ := by
  ext w
  rw [hTree.mem_ballFinset_iff, vertexLength_def, mem_closedNhd_iff]
  constructor
  · intro hle
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hle with h0 | h1
    · exact Or.inl (hTree.connected.dist_eq_zero_iff.mp h0).symm
    · exact Or.inr (T.dist_eq_one_iff_adj.mp h1)
  · rintro (rfl | hadj)
    · simp
    · exact (T.dist_eq_one_iff_adj.mpr hadj).le

private lemma card_ballFinset_one_eq_add_one {V : Type*} {T : SimpleGraph V}
    [T.LocallyFinite] (hTree : T.IsTree) {d : ℕ} (hd : 2 ≤ d)
    (hReg : T.IsRegularOfDegree d) (v₀ : V) :
    (hTree.ballFinset v₀ 1).card = d + 1 := by
  classical
  obtain ⟨q, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : d ≠ 0)
  have hsp := SimpleGraph.card_treeSphere T hTree hReg v₀ 1
  simp only [one_ne_zero, ↓reduceIte, Nat.sub_self, pow_zero, mul_one] at hsp
  have hsplit : hTree.ballFinset v₀ 1 = insert v₀ (hTree.levelFinset v₀ 1) := by
    ext w
    rw [hTree.mem_ballFinset_iff, vertexLength_def, Finset.mem_insert,
      hTree.mem_levelFinset_iff, eq_comm, ← hTree.connected.dist_eq_zero_iff]
    omega
  have hnot : v₀ ∉ hTree.levelFinset v₀ 1 := by
    rw [hTree.mem_levelFinset_iff, T.dist_self]
    omega
  rw [hsplit, Finset.card_insert_of_notMem hnot, hsp]

private lemma closedNhd_root_eq_quasiBall {V : Type*} {T : SimpleGraph V} [DecidableEq V]
    [T.LocallyFinite] (hTree : T.IsTree) {d : ℕ} (hd : 2 ≤ d)
    (hReg : T.IsRegularOfDegree d) {v₀ : V} {vseq : ℕ ≃ V}
    (hv : IsChildrenPreservingOrder T hTree v₀ vseq) :
    closedNhd T v₀ = quasiBall vseq (d + 1) := by
  have hb := ballFinset_eq_quasiBall T hTree hv 1
  rw [card_ballFinset_one_eq_add_one hTree hd hReg v₀,
    ballFinset_one_eq_closedNhd hTree v₀] at hb
  exact hb

private lemma antitone_card_closedNhd_inter_quasiBall {V : Type*} (T : SimpleGraph V)
    [DecidableEq V] [T.LocallyFinite] (hTree : T.IsTree) {d : ℕ} (hd : 2 ≤ d)
    (hReg : T.IsRegularOfDegree d) {v₀ : V} {vseq : ℕ ≃ V}
    (hv : IsChildrenPreservingOrder T hTree v₀ vseq) (s : ℕ) :
    Antitone (fun i : ℕ ↦ (closedNhd T (vseq i) ∩ quasiBall vseq s).card) := by
  refine antitone_nat_of_succ_le fun i ↦ ?_
  let B := quasiBall vseq s
  have hle_lt : ∀ {u v : V}, vseq.symm u < vseq.symm v →
      (closedNhd T v ∩ B).card ≤ (closedNhd T u ∩ B).card := by
    intro u v huv
    have hv₀_eq : vseq 0 = v₀ := isChildrenPreservingOrder_zero T hv
    have hv_ne : v ≠ v₀ := fun h ↦ by
      rw [h, ← hv₀_eq, Equiv.symm_apply_apply] at huv
      omega
    rcases Nat.eq_zero_or_pos s with rfl | hspos
    · simp [B]
    · by_cases hu0 : u = v₀
      · rcases hu0.symm with rfl
        by_cases hsd : d + 1 ≤ s
        · have hsub : closedNhd T v₀ ⊆ B := by
            rw [closedNhd_root_eq_quasiBall hTree hd hReg hv]
            exact quasiBall_mono vseq hsd
          rw [Finset.inter_eq_left.mpr hsub, card_closedNhd_of_regular T hReg v₀]
          exact (Finset.card_le_card Finset.inter_subset_left).trans_eq
            (card_closedNhd_of_regular T hReg v)
        · have hsd' : s ≤ d := by omega
          have hsub : B ⊆ closedNhd T v₀ := by
            rw [closedNhd_root_eq_quasiBall hTree hd hReg hv]
            exact quasiBall_mono vseq (by omega)
          rw [Finset.inter_eq_right.mpr hsub, card_quasiBall]
          have hch_empty : hTree.childrenFinset v₀ v ∩ B = ∅ := by
            rw [Finset.eq_empty_iff_forall_notMem]
            intro c hc
            rw [Finset.mem_inter, hTree.mem_childrenFinset_iff] at hc
            have hc1 : c ∈ hTree.ballFinset v₀ 1 := by
              rw [ballFinset_one_eq_closedNhd hTree v₀]
              exact hsub hc.2
            rw [hTree.mem_ballFinset_iff, vertexLength_def] at hc1
            have hc_dist := (hTree.isChild_iff_adj_and_dist_eq.mp hc.1).2
            have hv_pos : 0 < T.dist v₀ v := hTree.connected.pos_dist_of_ne hv_ne.symm
            omega
          rw [card_closedNhd_inter_eq_of_ne hTree hv_ne B, hch_empty, Finset.card_empty, add_zero]
          rcases Nat.eq_or_lt_of_le hspos with rfl | hs2
          · have hv_nmem : v ∉ B := by
              rw [mem_quasiBall_iff]
              have hv_symm : 0 < vseq.symm v := by
                by_contra h0
                have h0' : vseq.symm v = 0 := by omega
                exact hv_ne (vseq.symm.injective (by simpa [← hv₀_eq] using h0'))
              omega
            simp only [hv_nmem, ↓reduceIte, add_zero]
            split_ifs <;> omega
          · split_ifs <;> omega
      · have hdist_le : T.dist v₀ u ≤ T.dist v₀ v := by
          have := cpo_dist_mono hv huv.le; simpa using this
        have hp_le : vseq.symm (hTree.treeParent v₀ u) ≤ vseq.symm (hTree.treeParent v₀ v) := by
          rcases lt_or_eq_of_le hdist_le with hlt | heq
          · have h1 := hTree.vertexLength_treeParent_add_one hu0
            have h2 := hTree.vertexLength_treeParent_add_one hv_ne
            rw [vertexLength_def, vertexLength_def] at h1 h2
            exact (cpo_symm_lt_of_dist_lt hv (by omega)).le
          · by_contra hgt
            push Not at hgt
            have hp_eq : T.dist v₀ (hTree.treeParent v₀ v) = T.dist v₀ (hTree.treeParent v₀ u) := by
              have h1 := hTree.vertexLength_treeParent_add_one hu0
              have h2 := hTree.vertexLength_treeParent_add_one hv_ne
              rw [vertexLength_def, vertexLength_def] at h1 h2
              omega
            have hlt' := cpo_child_lt hv hp_eq hgt (hTree.isChild_treeParent hv_ne)
              (hTree.isChild_treeParent hu0)
            omega
        have hpar_le : (if hTree.treeParent v₀ v ∈ B then 1 else 0) ≤
            (if hTree.treeParent v₀ u ∈ B then 1 else 0) := by
          by_cases hpv : hTree.treeParent v₀ v ∈ B
          · have hpu : hTree.treeParent v₀ u ∈ B :=
              mem_quasiBall_iff.mpr (hp_le.trans_lt (mem_quasiBall_iff.mp hpv))
            simp only [hpv, hpu, ↓reduceIte, le_rfl]
          · simp only [hpv, ↓reduceIte, Nat.zero_le]
        have hmem_le : (if v ∈ B then 1 else 0) ≤ (if u ∈ B then 1 else 0) := by
          by_cases hvB : v ∈ B
          · have huB : u ∈ B := mem_quasiBall_iff.mpr (huv.trans (mem_quasiBall_iff.mp hvB))
            simp only [hvB, huB, ↓reduceIte, le_rfl]
          · simp only [hvB, ↓reduceIte, Nat.zero_le]
        have hch_le : (hTree.childrenFinset v₀ v ∩ B).card ≤
            (hTree.childrenFinset v₀ u ∩ B).card := by
          rcases (hTree.childrenFinset v₀ v ∩ B).eq_empty_or_nonempty with hem | ⟨cv, hcv⟩
          · rw [hem, Finset.card_empty]; exact Nat.zero_le _
          · rw [Finset.mem_inter, hTree.mem_childrenFinset_iff] at hcv
            have hcu_all := cpo_children_subset_quasiBall hv huv hcv.1 hcv.2
            rw [Finset.inter_eq_left.mpr hcu_all, card_childrenFinset_of_ne_regular hTree hReg hu0]
            exact (Finset.card_le_card Finset.inter_subset_left).trans_eq
              (card_childrenFinset_of_ne_regular hTree hReg hv_ne)
        rw [card_closedNhd_inter_eq_of_ne hTree hv_ne B,
          card_closedNhd_inter_eq_of_ne hTree hu0 B]
        exact Nat.add_le_add (Nat.add_le_add hpar_le hmem_le) hch_le
  exact hle_lt (by simp)

/-- **Quasi-ball preservation** (`obs:quasi-ball`, L507-529): for every quasi-ball `B` and every
`i : ℕ`, `kSet T i B` is a quasi-ball. -/
theorem isQuasiBall_kSet {V : Type*} (T : SimpleGraph V) [DecidableEq V] [T.LocallyFinite]
    (hTree : T.IsTree) {d : ℕ} (hd : 2 ≤ d) (hReg : T.IsRegularOfDegree d)
    {v₀ : V} {vseq : ℕ ≃ V} (hv : IsChildrenPreservingOrder T hTree v₀ vseq)
    {B : Finset V} (hB : IsQuasiBall vseq B) (i : ℕ) :
    IsQuasiBall vseq (kSet T i B) := by
  obtain ⟨s, rfl⟩ := isQuasiBall_iff.mp hB
  refine isQuasiBall_of_downwardClosed vseq _ fun {u v} hvmem huv ↦ ?_
  have hi_le : max 1 i ≤ (closedNhd T v ∩ quasiBall vseq s).card := by
    rcases Nat.eq_zero_or_pos i with rfl | hipos
    · rw [kSet_def, Finset.mem_filter, mem_closedNhdSet_iff] at hvmem
      obtain ⟨w, hwB, hvw⟩ := hvmem.1
      rw [Nat.max_eq_left (Nat.zero_le 1), Finset.one_le_card]
      exact ⟨w, Finset.mem_inter.mpr ⟨(mem_closedNhd_symm T).mp hvw, hwB⟩⟩
    · rw [mem_kSet_iff T hipos] at hvmem
      rwa [Nat.max_eq_right hipos]
  have hle := antitone_card_closedNhd_inter_quasiBall T hTree hd hReg hv s huv.le
  dsimp only at hle
  rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply] at hle
  have hu_ge : max 1 i ≤ (closedNhd T u ∩ quasiBall vseq s).card := hi_le.trans hle
  rcases Nat.eq_zero_or_pos i with rfl | hipos
  · rw [Nat.max_eq_left (Nat.zero_le 1)] at hu_ge
    have hu1 : u ∈ kSet T 1 (quasiBall vseq s) := (mem_kSet_iff T le_rfl).mpr hu_ge
    rw [kSet_def, Finset.mem_filter]
    rw [kSet_one] at hu1
    exact ⟨hu1, Nat.zero_le _⟩
  · rw [Nat.max_eq_right hipos] at hu_ge
    exact (mem_kSet_iff T hipos).mpr hu_ge

/-- Double-counting identity for `kSet`: for any finite subset `J`,
`∑ i ∈ Icc 1 (d + 1), |K_i(J)| = (d + 1)|J|`. -/
theorem sum_card_kSet_eq {V : Type*} (T : SimpleGraph V) [DecidableEq V] [T.LocallyFinite]
    {d : ℕ} (hReg : T.IsRegularOfDegree d) (J : Finset V) :
    ∑ i ∈ Finset.Icc 1 (d + 1), (kSet T i J).card = (d + 1) * J.card := by
  classical
  have hcard_eq : ∀ i ∈ Finset.Icc 1 (d + 1),
      (kSet T i J).card =
        ∑ v ∈ closedNhdSet T J, if i ≤ (closedNhd T v ∩ J).card then 1 else 0 := by
    intro i _; rw [kSet_def, Finset.card_filter]
  rw [Finset.sum_congr rfl hcard_eq, Finset.sum_comm]
  have hinner : ∀ v ∈ closedNhdSet T J,
      (∑ i ∈ Finset.Icc 1 (d + 1), if i ≤ (closedNhd T v ∩ J).card then 1 else 0) =
        (closedNhd T v ∩ J).card := by
    intro v _
    have hle : (closedNhd T v ∩ J).card ≤ d + 1 :=
      (Finset.card_le_card Finset.inter_subset_left).trans_eq (card_closedNhd_of_regular T hReg v)
    rw [← Finset.card_filter]
    have hfilt : (Finset.Icc 1 (d + 1)).filter (fun i ↦ i ≤ (closedNhd T v ∩ J).card) =
        Finset.Icc 1 (closedNhd T v ∩ J).card := by
      ext i; simp only [Finset.mem_filter, Finset.mem_Icc]; omega
    rw [hfilt, Nat.card_Icc]; omega
  rw [Finset.sum_congr rfl hinner]
  have hinter_eq : ∀ v ∈ closedNhdSet T J,
      (closedNhd T v ∩ J).card = ∑ u ∈ J, if v ∈ closedNhd T u then 1 else 0 := by
    intro v _
    rw [← Finset.card_filter]
    congr 1; ext u; simp only [Finset.mem_inter, Finset.mem_filter, mem_closedNhd_symm T]; tauto
  rw [Finset.sum_congr rfl hinter_eq, Finset.sum_comm]
  have houter : ∀ u ∈ J,
      (∑ v ∈ closedNhdSet T J, if v ∈ closedNhd T u then 1 else 0) = d + 1 := by
    intro u hu
    rw [← Finset.card_filter]
    have hfilt : (closedNhdSet T J).filter (fun v ↦ v ∈ closedNhd T u) = closedNhd T u := by
      ext v; simp only [Finset.mem_filter, mem_closedNhdSet_iff, and_iff_right_iff_imp]
      exact fun hv ↦ ⟨u, hu, hv⟩
    rw [hfilt, card_closedNhd_of_regular T hReg u]
  rw [Finset.sum_congr rfl houter, Finset.sum_const, smul_eq_mul, mul_comm]

private lemma isConnected_induce_quasiBall {V : Type*} (T : SimpleGraph V)
    (hTree : T.IsTree) {v₀ : V} {vseq : ℕ ≃ V}
    (hv : IsChildrenPreservingOrder T hTree v₀ vseq) {s : ℕ} (hs : 1 ≤ s) :
    (T.induce (quasiBall vseq s : Set V)).Connected ∧
      ((distLeTwoGraph T).induce (quasiBall vseq s : Set V)).Connected := by
  have hv₀_eq : vseq 0 = v₀ := isChildrenPreservingOrder_zero T hv
  have hv₀_mem : v₀ ∈ quasiBall vseq s := by
    rw [mem_quasiBall_iff, ← hv₀_eq, Equiv.symm_apply_apply]; omega
  have hreach1 : ∀ n : ℕ, ∀ v : V, T.dist v₀ v = n → ∀ hvB : v ∈ quasiBall vseq s,
      (T.induce (quasiBall vseq s : Set V)).Reachable
        ⟨v₀, Finset.mem_coe.mpr hv₀_mem⟩ ⟨v, Finset.mem_coe.mpr hvB⟩ := by
    intro n
    induction n with
    | zero =>
      intro v hdv hvB
      obtain rfl : v = v₀ := (hTree.connected.dist_eq_zero_iff.mp hdv).symm
      exact Reachable.refl _
    | succ n ih =>
      intro v hdv hvB
      have hne : v ≠ v₀ := fun h ↦ by rw [h, T.dist_self] at hdv; omega
      have hp_dist : T.dist v₀ (hTree.treeParent v₀ v) = n := by
        have h1 := hTree.vertexLength_treeParent_add_one hne
        rw [vertexLength_def, vertexLength_def] at h1
        omega
      have hp_mem := cpo_treeParent_mem_quasiBall hv hne hvB
      have hadj : (T.induce (quasiBall vseq s : Set V)).Adj
          ⟨hTree.treeParent v₀ v, Finset.mem_coe.mpr hp_mem⟩ ⟨v, Finset.mem_coe.mpr hvB⟩ :=
        hTree.adj_treeParent hne
      exact (ih (hTree.treeParent v₀ v) hp_dist hp_mem).trans (Adj.reachable hadj)
  have hreach2 : ∀ v : V, ∀ hvB : v ∈ quasiBall vseq s,
      ((distLeTwoGraph T).induce (quasiBall vseq s : Set V)).Reachable
        ⟨v₀, Finset.mem_coe.mpr hv₀_mem⟩ ⟨v, Finset.mem_coe.mpr hvB⟩ := by
    intro v hvB
    obtain ⟨p⟩ := hreach1 (T.dist v₀ v) v rfl hvB
    let ι : T.induce (quasiBall vseq s : Set V) →g
        (distLeTwoGraph T).induce (quasiBall vseq s : Set V) :=
      { toFun := id
        map_rel' := fun hab ↦ (distLeTwoGraph_adj T).mpr
          ⟨fun h ↦ hab.ne (Subtype.ext h), (T.dist_eq_one_iff_adj.mpr hab).le.trans (by omega)⟩ }
    exact ⟨p.map ι⟩
  refine ⟨{ preconnected := fun a b ↦ (hreach1 _ a.1 rfl a.2).symm.trans (hreach1 _ b.1 rfl b.2)
            nonempty := ⟨⟨v₀, Finset.mem_coe.mpr hv₀_mem⟩⟩ },
    { preconnected := fun a b ↦ (hreach2 a.1 a.2).symm.trans (hreach2 b.1 b.2)
      nonempty := ⟨⟨v₀, Finset.mem_coe.mpr hv₀_mem⟩⟩ }⟩

/-- Exact size of `K₁(B) = N(B)` for any nonempty quasi-ball `B`:
`|K₁(B)| = (d - 1)|B| + 2`. -/
theorem card_kSet_quasiBall_one {V : Type*} (T : SimpleGraph V) [DecidableEq V]
    [T.LocallyFinite] (hTree : T.IsTree) {d : ℕ} (hd : 2 ≤ d) (hReg : T.IsRegularOfDegree d)
    {v₀ : V} {vseq : ℕ ≃ V} (hv : IsChildrenPreservingOrder T hTree v₀ vseq)
    {B : Finset V} (hB : IsQuasiBall vseq B) (hBne : B.Nonempty) :
    (kSet T 1 B).card = (d - 1) * B.card + 2 := by
  obtain ⟨s, rfl⟩ := isQuasiBall_iff.mp hB
  have hs : 1 ≤ s := by
    have := hBne.card_pos; rwa [card_quasiBall] at this
  have hconn := isConnected_induce_quasiBall T hTree hv hs
  have hc1 : compCount1 T (quasiBall vseq s) = 1 := by
    rw [compCount1_def, card_connectedComponent_eq_one_iff]; exact hconn.1
  have hc2 : compCount2 T (quasiBall vseq s) = 1 := by
    rw [compCount2_def, card_connectedComponent_eq_one_iff]; exact hconn.2
  rw [kSet_one, prop_iso_exact T hTree hd hReg, hc1, hc2]

/-- For every quasi-ball `B` with `1 < |B|`, `K₂(B) = B`. -/
theorem kSet_quasiBall_two_eq {V : Type*} (T : SimpleGraph V) [DecidableEq V] [T.LocallyFinite]
    (hTree : T.IsTree) {d : ℕ} (hd : 2 ≤ d) (hReg : T.IsRegularOfDegree d)
    {v₀ : V} {vseq : ℕ ≃ V} (hv : IsChildrenPreservingOrder T hTree v₀ vseq)
    {B : Finset V} (hB : IsQuasiBall vseq B) (hB2 : 1 < B.card) :
    kSet T 2 B = B := by
  obtain ⟨s, rfl⟩ := isQuasiBall_iff.mp hB
  rw [card_quasiBall] at hB2
  have hv₀_eq : vseq 0 = v₀ := isChildrenPreservingOrder_zero T hv
  ext v
  rw [mem_kSet_iff T (by omega)]
  constructor
  · intro hv2
    by_contra hv_nmem
    rw [mem_quasiBall_iff] at hv_nmem
    have hv_ne : v ≠ v₀ := fun h ↦ by
      rw [h, ← hv₀_eq, Equiv.symm_apply_apply] at hv_nmem; omega
    have hsub : closedNhd T v ∩ quasiBall vseq s ⊆ {hTree.treeParent v₀ v} := by
      intro w hw
      rw [Finset.mem_inter, mem_closedNhd_iff, mem_quasiBall_iff] at hw
      rw [Finset.mem_singleton]
      rcases hw.1 with rfl | hadj
      · exact absurd hw.2 hv_nmem
      · rcases (hTree.adj_iff_isChild_or_isChild (o := v₀)).mp hadj with hvc | hpc
        · exfalso
          have hle := cpo_dist_mono hv (hw.2.le.trans (not_lt.mp hv_nmem))
          rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply] at hle
          have hdist := (hTree.isChild_iff_adj_and_dist_eq.mp hvc).2
          omega
        · exact (hTree.isAncestor_treeParent_of_isChild hpc).symm
    have hcard := (Finset.card_le_card hsub).trans_eq (Finset.card_singleton _)
    omega
  · intro hv_mem
    by_cases hv0 : v = v₀
    · rcases hv0.symm with rfl
      have hv1_mem : vseq 1 ∈ quasiBall vseq s := by
        rw [mem_quasiBall_iff, Equiv.symm_apply_apply]; exact hB2
      have hv1_nhd : vseq 1 ∈ closedNhd T v₀ := by
        rw [closedNhd_root_eq_quasiBall hTree hd hReg hv, mem_quasiBall_iff, Equiv.symm_apply_apply]
        omega
      have hv1_ne : vseq 1 ≠ v₀ := fun h ↦ by
        have h0 : (1 : ℕ) = 0 := vseq.injective (h.trans hv₀_eq.symm); omega
      have hsub : {v₀, vseq 1} ⊆ closedNhd T v₀ ∩ quasiBall vseq s := fun w hw ↦ by
        rcases Finset.mem_insert.mp hw with hw0 | hw1
        · rw [hw0]; exact Finset.mem_inter.mpr ⟨self_mem_closedNhd T v₀, hv_mem⟩
        · rw [Finset.mem_singleton.mp hw1]; exact Finset.mem_inter.mpr ⟨hv1_nhd, hv1_mem⟩
      exact (Finset.card_pair hv1_ne.symm).symm.trans_le (Finset.card_le_card hsub)
    · have hp_child := hTree.isChild_treeParent hv0
      have hp_mem := cpo_treeParent_mem_quasiBall hv hv0 hv_mem
      have hsub : {v, hTree.treeParent v₀ v} ⊆ closedNhd T v ∩ quasiBall vseq s := fun w hw ↦ by
        rcases Finset.mem_insert.mp hw with hw0 | hw1
        · rw [hw0]; exact Finset.mem_inter.mpr ⟨self_mem_closedNhd T v, hv_mem⟩
        · rw [Finset.mem_singleton.mp hw1]
          exact Finset.mem_inter.mpr ⟨(mem_closedNhd_iff T).mpr (Or.inr hp_child.adj.symm), hp_mem⟩
      exact (Finset.card_pair hp_child.ne.symm).symm.trans_le (Finset.card_le_card hsub)

/-- Exact size of `K₂(B)` for any quasi-ball `B` with `1 < |B|`: `|K₂(B)| = |B|`. -/
theorem card_kSet_quasiBall_two {V : Type*} (T : SimpleGraph V) [DecidableEq V]
    [T.LocallyFinite] (hTree : T.IsTree) {d : ℕ} (hd : 2 ≤ d) (hReg : T.IsRegularOfDegree d)
    {v₀ : V} {vseq : ℕ ≃ V} (hv : IsChildrenPreservingOrder T hTree v₀ vseq)
    {B : Finset V} (hB : IsQuasiBall vseq B) (hB2 : 1 < B.card) :
    (kSet T 2 B).card = B.card := by
  rw [kSet_quasiBall_two_eq T hTree hd hReg hv hB hB2]

private lemma card_kSet_three_le_last_add_one {V : Type*} (T : SimpleGraph V) [DecidableEq V]
    [T.LocallyFinite] (hTree : T.IsTree) {d : ℕ} (hd : 2 ≤ d) (hReg : T.IsRegularOfDegree d)
    {v₀ : V} {vseq : ℕ ≃ V} (hv : IsChildrenPreservingOrder T hTree v₀ vseq)
    {B : Finset V} (hB : IsQuasiBall vseq B) :
    (kSet T 3 B).card ≤ (kSet T (d + 1) B).card + 1 := by
  obtain ⟨s, rfl⟩ := isQuasiBall_iff.mp hB
  have hv₀_eq : vseq 0 = v₀ := isChildrenPreservingOrder_zero T hv
  by_cases hsd : s ≤ d
  · have hsub : kSet T 3 (quasiBall vseq s) ⊆ {v₀} := by
      intro v hv3
      rw [Finset.mem_singleton]
      by_contra hv_ne
      rw [mem_kSet_iff T (by omega)] at hv3
      have hch_em : hTree.childrenFinset v₀ v ∩ quasiBall vseq s = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro c hc
        rw [Finset.mem_inter, hTree.mem_childrenFinset_iff] at hc
        have hc1 : c ∈ hTree.ballFinset v₀ 1 := by
          rw [ballFinset_one_eq_closedNhd hTree v₀, closedNhd_root_eq_quasiBall hTree hd hReg hv]
          exact quasiBall_mono vseq (by omega) hc.2
        rw [hTree.mem_ballFinset_iff, vertexLength_def] at hc1
        have hc_dist := (hTree.isChild_iff_adj_and_dist_eq.mp hc.1).2
        have hv_pos : 0 < T.dist v₀ v := hTree.connected.pos_dist_of_ne (Ne.symm hv_ne)
        omega
      rw [card_closedNhd_inter_eq_of_ne hTree hv_ne, hch_em, Finset.card_empty, add_zero] at hv3
      split_ifs at hv3 <;> omega
    exact (Finset.card_le_card hsub).trans (by rw [Finset.card_singleton]; omega)
  · have hds : d + 1 ≤ s := by omega
    have hv₀_in : v₀ ∈ kSet T (d + 1) (quasiBall vseq s) := by
      rw [mem_kSet_iff T (by omega)]
      have hsub : closedNhd T v₀ ⊆ quasiBall vseq s := by
        rw [closedNhd_root_eq_quasiBall hTree hd hReg hv]; exact quasiBall_mono vseq hds
      rw [Finset.inter_eq_left.mpr hsub, card_closedNhd_of_regular T hReg v₀]
    have hstep : ∀ {u v : V}, vseq.symm u < vseq.symm v →
        v ∈ kSet T 3 (quasiBall vseq s) → u ∈ kSet T (d + 1) (quasiBall vseq s) := by
      intro u v huv hv3
      by_cases hu0 : u = v₀
      · exact hu0 ▸ hv₀_in
      · have hv_ne : v ≠ v₀ := fun h ↦ by
          rw [h, ← hv₀_eq, Equiv.symm_apply_apply] at huv; omega
        rw [mem_kSet_iff T (by omega), card_closedNhd_inter_eq_of_ne hTree hv_ne] at hv3
        have hch_pos : 0 < (hTree.childrenFinset v₀ v ∩ quasiBall vseq s).card := by
          split_ifs at hv3 <;> omega
        obtain ⟨cv, hcv⟩ := Finset.card_pos.mp hch_pos
        rw [Finset.mem_inter, hTree.mem_childrenFinset_iff] at hcv
        have hcu_all := cpo_children_subset_quasiBall hv huv hcv.1 hcv.2
        have hch_ne : (hTree.childrenFinset v₀ u).Nonempty := by
          rw [← Finset.card_pos, card_childrenFinset_of_ne_regular hTree hReg hu0]; omega
        obtain ⟨cu₀, hcu₀⟩ := hch_ne
        have hcu₀B : cu₀ ∈ quasiBall vseq s := hcu_all hcu₀
        rw [mem_quasiBall_iff] at hcu₀B
        have h1 := (hTree.isChild_iff_adj_and_dist_eq.mp (hTree.mem_childrenFinset_iff.mp hcu₀)).2
        have hu_mem : u ∈ quasiBall vseq s := by
          rw [mem_quasiBall_iff]; exact (cpo_symm_lt_of_dist_lt hv (by omega)).trans hcu₀B
        have hpu_mem := cpo_treeParent_mem_quasiBall hv hu0 hu_mem
        have hsub : closedNhd T u ⊆ quasiBall vseq s := fun w hw ↦ by
          rcases (mem_closedNhd_iff T).mp hw with rfl | hadj
          · exact hu_mem
          · rcases (hTree.adj_iff_isChild_or_isChild (o := v₀)).mp hadj with hc | hp
            · exact hcu_all (hTree.mem_childrenFinset_iff.mpr hc)
            · rwa [← hTree.isAncestor_treeParent_of_isChild hp]
        rw [mem_kSet_iff T (by omega), Finset.inter_eq_left.mpr hsub,
          card_closedNhd_of_regular T hReg u]
    have hqb3 := isQuasiBall_kSet T hTree hd hReg hv (isQuasiBall_quasiBall vseq s) 3
    obtain ⟨m, hm⟩ := isQuasiBall_iff.mp hqb3
    have hm_card : (kSet T 3 (quasiBall vseq s)).card = m := by rw [hm, card_quasiBall]
    rw [hm_card]
    rcases Nat.eq_zero_or_pos m with rfl | hmpos
    · omega
    · have hsub : quasiBall vseq (m - 1) ⊆ kSet T (d + 1) (quasiBall vseq s) := fun u hu ↦ by
        rw [mem_quasiBall_iff] at hu
        have hlast : vseq (m - 1) ∈ kSet T 3 (quasiBall vseq s) := by
          rw [hm, mem_quasiBall_iff, Equiv.symm_apply_apply]; omega
        exact hstep (by simpa using hu) hlast
      have hcard := Finset.card_le_card hsub
      rw [card_quasiBall] at hcard
      omega

/-- Exact size of `K_i(B)` (`3 ≤ i ≤ d + 1`) for any quasi-ball `B` with `1 < |B|`:
setting `Q = (|B| - 2) / (d - 1)` and `c = (|B| - 2) % (d - 1)`,
`|K_i(B)| = Q + 1` for `3 ≤ i ≤ c + 2` and `|K_i(B)| = Q` for `c + 3 ≤ i ≤ d + 1`. -/
theorem card_kSet_quasiBall_of_ge_three {V : Type*} (T : SimpleGraph V) [DecidableEq V]
    [T.LocallyFinite] (hTree : T.IsTree) {d : ℕ} (hd : 2 ≤ d) (hReg : T.IsRegularOfDegree d)
    {v₀ : V} {vseq : ℕ ≃ V} (hv : IsChildrenPreservingOrder T hTree v₀ vseq)
    {B : Finset V} (hB : IsQuasiBall vseq B) (hB2 : 1 < B.card)
    {i : ℕ} (hi3 : 3 ≤ i) (hid : i ≤ d + 1) :
    (kSet T i B).card =
      if i ≤ (B.card - 2) % (d - 1) + 2 then (B.card - 2) / (d - 1) + 1
      else (B.card - 2) / (d - 1) := by
  let m : ℕ → ℕ := fun j ↦ (kSet T j B).card
  let Q := (B.card - 2) / (d - 1)
  let c := (B.card - 2) % (d - 1)
  have hsum_all := sum_card_kSet_eq T hReg B
  have hIcc_split : Finset.Icc 1 (d + 1) =
      insert 1 (insert 2 (Finset.Icc 3 (d + 1))) := by
    ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  rw [hIcc_split, Finset.sum_insert (by simp), Finset.sum_insert (by simp)] at hsum_all
  have hm1 := card_kSet_quasiBall_one T hTree hd hReg hv hB (Finset.card_pos.mp (by omega))
  have hm2 := card_kSet_quasiBall_two T hTree hd hReg hv hB hB2
  have hsum3 : ∑ j ∈ Finset.Icc 3 (d + 1), m j = B.card - 2 := by
    have hmul : (d + 1) * B.card = (d - 1) * B.card + 2 * B.card := by
      rw [show d + 1 = (d - 1) + 2 by omega, Nat.add_mul]
    rw [hm1, hm2, hmul] at hsum_all
    dsimp only [m]; omega
  have hm_anti : ∀ {a b : ℕ}, a ≤ b → m b ≤ m a := fun hab ↦
    Finset.card_le_card (kSet_antitone T hab B)
  have hm3_le := card_kSet_three_le_last_add_one T hTree hd hReg hv hB
  let S : Finset ℕ := (Finset.Icc 3 (d + 1)).filter (fun j ↦ m j = m (d + 1) + 1)
  have hsum_S : ∑ j ∈ Finset.Icc 3 (d + 1), m j = (d - 1) * m (d + 1) + S.card := by
    have hcongr : ∀ j ∈ Finset.Icc 3 (d + 1),
        m j = m (d + 1) + (if j ∈ S then 1 else 0) := fun j hj ↦ by
      rw [Finset.mem_Icc] at hj
      have hlo : m (d + 1) ≤ m j := hm_anti hj.2
      have hhi : m j ≤ m (d + 1) + 1 := (hm_anti hj.1).trans hm3_le
      rcases lt_or_eq_of_le (Nat.le_of_lt_succ (by omega : m j < m (d + 1) + 2)) with h1 | h1
      · have hnS : j ∉ S := by simp only [S, Finset.mem_filter, Finset.mem_Icc]; omega
        simp only [hnS, ↓reduceIte, add_zero]; omega
      · have hS : j ∈ S := by simp only [S, Finset.mem_filter, Finset.mem_Icc]; exact ⟨hj, h1⟩
        simp only [hS, ↓reduceIte, h1]
    rw [Finset.sum_congr rfl hcongr, Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul,
      Nat.card_Icc, show d + 1 + 1 - 3 = d - 1 by omega, ← Finset.card_filter]
    have hfilt : (Finset.Icc 3 (d + 1)).filter (fun j ↦ j ∈ S) = S := by
      ext j; simp only [Finset.mem_filter, and_iff_right_iff_imp]
      exact fun hj ↦ (Finset.mem_filter.mp hj).1
    rw [hfilt]
  have hS_lt : S.card < d - 1 := by
    have hss : S ⊂ Finset.Icc 3 (d + 1) := Finset.ssubset_iff_subset_ne.mpr
      ⟨Finset.filter_subset _ _, fun h ↦ by
        have hd_mem : d + 1 ∈ Finset.Icc 3 (d + 1) := Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩
        rw [← h, Finset.mem_filter] at hd_mem; omega⟩
    have hlt := Finset.card_lt_card hss; rw [Nat.card_Icc] at hlt; omega
  have hdiv_mod : (d - 1) * Q + c = B.card - 2 := Nat.div_add_mod (B.card - 2) (d - 1)
  have hc_lt : c < d - 1 := Nat.mod_lt (B.card - 2) (by omega)
  have heq_sum : (d - 1) * m (d + 1) + S.card = (d - 1) * Q + c := by rw [← hsum_S, hsum3, hdiv_mod]
  have hm_last_eq : m (d + 1) = Q := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have h1 : (d - 1) * m (d + 1) + S.card < (d - 1) * (m (d + 1) + 1) := by
        rw [Nat.mul_add, Nat.mul_one]; omega
      have h2 : (d - 1) * (m (d + 1) + 1) ≤ (d - 1) * Q := Nat.mul_le_mul_left (d - 1) hlt
      omega
    · have h1 : (d - 1) * Q + c < (d - 1) * (Q + 1) := by rw [Nat.mul_add, Nat.mul_one]; omega
      have h2 : (d - 1) * (Q + 1) ≤ (d - 1) * m (d + 1) := Nat.mul_le_mul_left (d - 1) hgt
      omega
  have hS_card : S.card = c := by rw [hm_last_eq] at heq_sum; omega
  have hS_eq : S = Finset.Icc 3 (c + 2) := by
    have hsub : S ⊆ Finset.Icc 3 (c + 2) := fun j hj ↦ by
      rw [Finset.mem_Icc]; have hj_Icc := Finset.mem_Icc.mp (Finset.mem_filter.mp hj).1
      refine ⟨hj_Icc.1, ?_⟩
      by_contra hgt
      have hIcc_sub : Finset.Icc 3 j ⊆ S := fun k hk ↦ by
        rw [Finset.mem_Icc] at hk; simp only [S, Finset.mem_filter, Finset.mem_Icc]
        exact ⟨⟨hk.1, hk.2.trans hj_Icc.2⟩,
          le_antisymm ((hm_anti hk.1).trans hm3_le) ((Finset.mem_filter.mp hj).2 ▸ hm_anti hk.2)⟩
      have hle := Finset.card_le_card hIcc_sub; rw [Nat.card_Icc, hS_card] at hle; omega
    refine Finset.eq_of_subset_of_card_le hsub ?_; rw [Nat.card_Icc, hS_card]; omega
  change m i = if i ≤ c + 2 then Q + 1 else Q
  have hi_mem : i ∈ Finset.Icc 3 (d + 1) := Finset.mem_Icc.mpr ⟨hi3, hid⟩
  by_cases hic : i ≤ c + 2
  · have hiS : i ∈ S := by rw [hS_eq, Finset.mem_Icc]; exact ⟨hi3, hic⟩
    simp only [hic, ↓reduceIte, ← hm_last_eq]; exact (Finset.mem_filter.mp hiS).2
  · have hnS : i ∉ S := by rw [hS_eq, Finset.mem_Icc]; omega
    simp only [hic, ↓reduceIte, ← hm_last_eq]
    have hlo : m (d + 1) ≤ m i := hm_anti hid
    have hhi : m i ≤ m (d + 1) + 1 := (hm_anti hi3).trans hm3_le
    simp only [S, Finset.mem_filter, hi_mem, true_and] at hnS; omega

end QuasiBallsAndKSets

/-! ### 3. Majorization Inequality for Level-Set Cardinalities -/

section Majorization

/-- **Majorization of multiplicity level-set sizes by a quasi-ball** (`P:ki-mi-inequality`,
L337-342): for any finite `J` and any quasi-ball `B` with `|B| = |J|`,
`(|K₁(B)|, ..., |K_{d+1}(B)|) ≺ (|K₁(J)|, ..., |K_{d+1}(J)|)`. -/
theorem kSet_majorizedBy_quasiBall {V : Type*} (T : SimpleGraph V) [DecidableEq V]
    [T.LocallyFinite] (hTree : T.IsTree) {d : ℕ} (hd : 2 ≤ d)
    (hReg : T.IsRegularOfDegree d) {v₀ : V} {vseq : ℕ ≃ V}
    (hv : IsChildrenPreservingOrder T hTree v₀ vseq) {J B : Finset V}
    (hB : IsQuasiBall vseq B) (hcard : B.card = J.card) :
    TauCeti.MajorizedBy
      (fun i : Fin (d + 1) ↦ ((kSet T (i.1 + 1) B).card : ℝ))
      (fun i : Fin (d + 1) ↦ ((kSet T (i.1 + 1) J).card : ℝ)) := by
  let m : Fin (d + 1) → ℝ := fun i ↦ ((kSet T (i.1 + 1) B).card : ℝ)
  let k : Fin (d + 1) → ℝ := fun i ↦ ((kSet T (i.1 + 1) J).card : ℝ)
  have hanti_m : Antitone m := fun i j hij ↦
    Nat.cast_le.mpr (Finset.card_le_card (kSet_antitone T (Nat.add_le_add_right hij 1) B))
  have hanti_k : Antitone k := fun i j hij ↦
    Nat.cast_le.mpr (Finset.card_le_card (kSet_antitone T (Nat.add_le_add_right hij 1) J))
  have hsum_nat : ∀ X : Finset V,
      ∑ i : Fin (d + 1), (kSet T (i.1 + 1) X).card = (d + 1) * X.card := fun X ↦ by
    have hbij : ∑ i : Fin (d + 1), (kSet T (i.1 + 1) X).card =
        ∑ j ∈ Finset.Icc 1 (d + 1), (kSet T j X).card :=
      Finset.sum_bij (fun i _ ↦ i.1 + 1)
        (fun i _ ↦ Finset.mem_Icc.mpr ⟨Nat.succ_pos _, Nat.succ_le_succ (Nat.lt_succ_iff.mp i.2)⟩)
        (fun _ _ _ _ h ↦ Fin.ext (Nat.succ.inj h))
        (fun j hj ↦ ⟨⟨j - 1, by have := Finset.mem_Icc.mp hj; omega⟩,
          Finset.mem_univ _, Nat.sub_add_cancel (Finset.mem_Icc.mp hj).1⟩)
        (fun _ _ ↦ rfl)
    rw [hbij, sum_card_kSet_eq T hReg X]
  have hsum_real : ∑ i : Fin (d + 1), m i = ∑ i : Fin (d + 1), k i := by
    simp only [m, k]; norm_cast; rw [hsum_nat B, hsum_nat J, hcard]
  have hpart_nat : ∀ r : ℕ, 1 ≤ r → r ≤ d + 1 →
      ∑ i ∈ Finset.Icc 1 r, (kSet T i B).card ≤ ∑ i ∈ Finset.Icc 1 r, (kSet T i J).card := by
    rcases Nat.lt_trichotomy J.card 1 with hJ0 | hJ1 | hJ2
    · have hJem : J = ∅ := Finset.card_eq_zero.mp (by omega)
      have hBem : B = ∅ := Finset.card_eq_zero.mp (by omega)
      subst hJem hBem; exact fun _ _ _ ↦ le_rfl
    · obtain ⟨u, rfl⟩ := Finset.card_eq_one.mp hJ1
      obtain ⟨w, hw⟩ := Finset.card_eq_one.mp (hcard.trans hJ1)
      subst hw
      have hk_sing : ∀ (x : V) (i : ℕ), 1 ≤ i →
          (kSet T i ({x} : Finset V)).card = if i = 1 then d + 1 else 0 := fun x i hi ↦ by
        rcases Nat.eq_or_lt_of_le hi with rfl | hi2
        · have hN : closedNhdSet T ({x} : Finset V) = closedNhd T x := by
            rw [closedNhdSet_def, Finset.singleton_biUnion]
          simp [kSet_one, hN, card_closedNhd_of_regular T hReg x]
        · have hem : kSet T i ({x} : Finset V) = ∅ := by
            rw [Finset.eq_empty_iff_forall_notMem]
            intro v hv; rw [mem_kSet_iff T hi] at hv
            have hle : (closedNhd T v ∩ ({x} : Finset V)).card ≤ 1 :=
              (Finset.card_le_card Finset.inter_subset_right).trans_eq (Finset.card_singleton x)
            omega
          simp [hem, show i ≠ 1 by omega]
      intro r _ _
      refine Finset.sum_le_sum fun i hi ↦ ?_
      have hi1 : 1 ≤ i := (Finset.mem_Icc.mp hi).1
      rw [hk_sing w i hi1, hk_sing u i hi1]
    · have hB2 : 1 < B.card := by omega
      have hBne : B.Nonempty := Finset.card_pos.mp (by omega)
      have hJne : J.Nonempty := Finset.card_pos.mp (by omega)
      have hr1 : (kSet T 1 B).card ≤ (kSet T 1 J).card := by
        rw [card_kSet_quasiBall_one T hTree hd hReg hv hB hBne, kSet_one,
          prop_iso_exact T hTree hd hReg J, hcard]
        have hc1 : 1 ≤ compCount1 T J := by
          rw [compCount1_def]; obtain ⟨u, hu⟩ := hJne
          have hne : Nonempty (T.induce (J : Set V)).ConnectedComponent :=
            ⟨(T.induce (J : Set V)).connectedComponentMk ⟨u, hu⟩⟩
          have hfin : Finite (T.induce (J : Set V)).ConnectedComponent := inferInstance
          exact Nat.card_pos
        have hc2 := one_le_compCount2_of_nonempty T hJne
        omega
      have hr2 : (kSet T 1 B).card + (kSet T 2 B).card ≤
          (kSet T 1 J).card + (kSet T 2 J).card := by
        rw [card_kSet_quasiBall_one T hTree hd hReg hv hB hBne,
          card_kSet_quasiBall_two T hTree hd hReg hv hB hB2, hcard]
        have hd_eq : (d - 1) * J.card + 2 + J.card = d * J.card + 2 := by
          rw [add_right_comm, ← Nat.add_one_mul, show (d - 1) + 1 = d by omega]
        rw [hd_eq]
        by_cases hk2 : (kSet T 2 J).card = 0
        · have hk2_em : kSet T 2 J = ∅ := Finset.card_eq_zero.mp hk2
          have hzero : ∀ i, 2 ≤ i → (kSet T i J).card = 0 := fun i hi ↦ by
            have hsub := kSet_antitone T hi J
            rw [hk2_em, Finset.subset_empty] at hsub; rw [hsub, Finset.card_empty]
          have hIcc_split : Finset.Icc 1 (d + 1) = insert 1 (Finset.Icc 2 (d + 1)) := by
            ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
          have hsum_eq := sum_card_kSet_eq T hReg J
          rw [hIcc_split, Finset.sum_insert (by simp)] at hsum_eq
          have htail : ∑ i ∈ Finset.Icc 2 (d + 1), (kSet T i J).card = 0 :=
            Finset.sum_eq_zero fun i hi ↦ hzero i (Finset.mem_Icc.mp hi).1
          rw [htail, add_zero] at hsum_eq; rw [hsum_eq, hk2, add_zero, Nat.add_one_mul]; omega
        · have hiso := prop_iso T hTree hd hReg hJne
          rw [← kSet_one] at hiso
          by_cases hcon : connPoints T J = ∅
          · simp only [hcon, ↓reduceIte] at hiso; omega
          · simp only [hcon, ↓reduceIte] at hiso
            have hcon_le : (connPoints T J).card ≤ (kSet T 2 J).card :=
              Finset.card_le_card (connPoints_subset_kSet_two T J)
            have hpart := card_isoPoints_add_connPoints T J
            have hmul : d * (isoPoints T J).card + (d - 1) * (connPoints T J).card +
                (connPoints T J).card = d * J.card := by
              rw [add_assoc, ← Nat.add_one_mul, show (d - 1) + 1 = d by omega, ← Nat.mul_add, hpart]
            omega
      intro r
      induction r with
      | zero => intro h; omega
      | succ r ih =>
        intro hr1_le hrd
        rcases (by omega : r = 0 ∨ r = 1 ∨ (2 ≤ r ∧ r ≤ d)) with rfl | rfl | ⟨hr2, hrd'⟩
        · simpa using hr1
        · have h12 : Finset.Icc 1 2 = insert 1 {2} := by decide
          simpa [h12] using hr2
        · have hih := ih (by omega) (by omega)
          rcases Nat.eq_or_lt_of_le hrd with heq | hr_lt_d1
          · rw [heq, sum_card_kSet_eq T hReg B, sum_card_kSet_eq T hReg J, hcard]
          · have hr_le_d : r + 1 ≤ d + 1 := by omega
            let Sk := ∑ i ∈ Finset.Icc 1 r, (kSet T i J).card
            let Sm := ∑ i ∈ Finset.Icc 1 r, (kSet T i B).card
            let w := d + 1 - r
            have hw_pos : 0 < w := by omega
            have hIcc_r : Finset.Icc 1 (r + 1) = insert (r + 1) (Finset.Icc 1 r) := by
              ext i; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
            have hIcc_all : Finset.Icc 1 (d + 1) = Finset.Icc 1 r ∪ Finset.Icc (r + 1) (d + 1) := by
              ext i; simp only [Finset.mem_Icc, Finset.mem_union]; omega
            have hdisj_r : Disjoint (Finset.Icc 1 r) (Finset.Icc (r + 1) (d + 1)) := by
              rw [Finset.disjoint_left]; intro i hi1 hi2; rw [Finset.mem_Icc] at hi1 hi2; omega
            have htail_k : ∑ i ∈ Finset.Icc (r + 1) (d + 1), (kSet T i J).card ≤
                w * (kSet T (r + 1) J).card := by
              have hle : ∑ i ∈ Finset.Icc (r + 1) (d + 1), (kSet T i J).card ≤
                  ∑ _i ∈ Finset.Icc (r + 1) (d + 1), (kSet T (r + 1) J).card :=
                Finset.sum_le_sum fun i hi ↦
                  Finset.card_le_card (kSet_antitone T (Finset.mem_Icc.mp hi).1 J)
              rw [Finset.sum_const, Nat.card_Icc, smul_eq_mul] at hle
              simpa [w, show d + 1 + 1 - (r + 1) = w by omega] using hle
            have hsum_k_all := sum_card_kSet_eq T hReg J
            have hsum_m_all := sum_card_kSet_eq T hReg B
            rw [hIcc_all, Finset.sum_union hdisj_r] at hsum_k_all hsum_m_all
            rw [hcard] at hsum_m_all
            have hw1 : w - 1 + 1 = w := by omega
            have hmul_split : w * Sk + w * (kSet T (r + 1) J).card =
                (w - 1) * Sk + (Sk + w * (kSet T (r + 1) J).card) := by
              have := Nat.add_one_mul (w - 1) Sk; rw [hw1] at this; omega
            have hmul_m : w * Sm + ∑ i ∈ Finset.Icc (r + 1) (d + 1), (kSet T i B).card =
                (w - 1) * Sm + (d + 1) * J.card := by
              have := Nat.add_one_mul (w - 1) Sm; rw [hw1] at this; omega
            have hmul_le_sub : (w - 1) * Sm ≤ (w - 1) * Sk := Nat.mul_le_mul_left (w - 1) hih
            have hSk_step : w * Sm + ∑ i ∈ Finset.Icc (r + 1) (d + 1), (kSet T i B).card ≤
                w * (Sk + (kSet T (r + 1) J).card) := by rw [hmul_m, Nat.mul_add, hmul_split]; omega
            let Q := (B.card - 2) / (d - 1)
            let c := (B.card - 2) % (d - 1)
            have hc_lt : c < d - 1 := Nat.mod_lt (B.card - 2) (by omega)
            have hm_r1 := card_kSet_quasiBall_of_ge_three T hTree hd hReg hv hB hB2
              (by omega : 3 ≤ r + 1) hr_le_d
            have htail_m : ∑ i ∈ Finset.Icc (r + 1) (d + 1), (kSet T i B).card =
                w * Q + (if r + 1 ≤ c + 2 then c + 2 - r else 0) := by
              have hcongr : ∀ i ∈ Finset.Icc (r + 1) (d + 1),
                  (kSet T i B).card = Q + (if i ≤ c + 2 then 1 else 0) := fun i hi ↦ by
                rw [card_kSet_quasiBall_of_ge_three T hTree hd hReg hv hB hB2
                  (le_trans (by omega : 3 ≤ r + 1) (Finset.mem_Icc.mp hi).1)
                  (Finset.mem_Icc.mp hi).2]
                split_ifs <;> rfl
              rw [Finset.sum_congr rfl hcongr, Finset.sum_add_distrib, Finset.sum_const,
                Nat.card_Icc, smul_eq_mul, show d + 1 + 1 - (r + 1) = w by omega,
                ← Finset.card_filter]
              have hfilt : (Finset.Icc (r + 1) (d + 1)).filter (fun i ↦ i ≤ c + 2) =
                  if r + 1 ≤ c + 2 then Finset.Icc (r + 1) (c + 2) else ∅ := by
                split_ifs with hrc
                · ext i; simp only [Finset.mem_filter, Finset.mem_Icc]
                  exact ⟨fun h ↦ ⟨h.1.1, h.2⟩, fun h ↦ ⟨⟨h.1, h.2.trans (by omega)⟩, h.2⟩⟩
                · rw [Finset.filter_eq_empty_iff]; intro i hi; rw [Finset.mem_Icc] at hi; omega
              rw [hfilt]; split_ifs with hrc
              · rw [Nat.card_Icc]; omega
              · rw [Finset.card_empty]
            simp only [hIcc_r, Finset.sum_insert (show r + 1 ∉ Finset.Icc 1 r by simp)]
            change (kSet T (r + 1) B).card + Sm ≤ (kSet T (r + 1) J).card + Sk
            rw [hm_r1]
            change (if r + 1 ≤ c + 2 then Q + 1 else Q) + Sm ≤ (kSet T (r + 1) J).card + Sk
            rw [htail_m] at hSk_step
            by_cases hrc : r + 1 ≤ c + 2
            · simp only [hrc, ↓reduceIte] at hSk_step ⊢
              have hstrict : w * (Sm + Q) < w * (Sk + (kSet T (r + 1) J).card) := by
                rw [Nat.mul_add]; exact lt_of_lt_of_le (by omega) hSk_step
              have hlt_cancel := Nat.lt_of_mul_lt_mul_left hstrict; omega
            · simp only [hrc, ↓reduceIte, add_zero] at hSk_step ⊢
              rw [← Nat.mul_add] at hSk_step
              have hle_cancel := Nat.le_of_mul_le_mul_left hSk_step hw_pos; omega
  rw [TauCeti.majorizedBy_iff_weaklySubmajorizedBy_and_sum_eq,
    TauCeti.weaklySubmajorizedBy_iff_forall_fin,
    TauCeti.decSort_eq_self_of_antitone hanti_m,
    TauCeti.decSort_eq_self_of_antitone hanti_k]
  refine ⟨fun r ↦ ?_, hsum_real⟩
  have hIic : ∀ X : Finset V,
      ∑ i ∈ Finset.Iic r, ((kSet T (i.1 + 1) X).card : ℝ) =
        ((∑ j ∈ Finset.Icc 1 (r.1 + 1), (kSet T j X).card : ℕ) : ℝ) := by
    intro X; norm_cast
    refine Finset.sum_bij (fun i _ ↦ i.1 + 1)
      (fun i hi ↦ Finset.mem_Icc.mpr ⟨Nat.succ_pos _, Nat.add_le_add_right
        (Fin.le_def.mp (Finset.mem_Iic.mp hi)) 1⟩)
      (fun _ _ _ _ h ↦ Fin.ext (Nat.succ.inj h))
      (fun j hj ↦ ⟨⟨j - 1, by have := Finset.mem_Icc.mp hj; omega⟩,
        Finset.mem_Iic.mpr (Fin.le_def.mpr (by dsimp; have := Finset.mem_Icc.mp hj; omega)),
        Nat.sub_add_cancel (Finset.mem_Icc.mp hj).1⟩)
      (fun _ _ ↦ rfl)
  rw [hIic B, hIic J]
  exact Nat.cast_le.mpr
    (hpart_nat (r.1 + 1) (Nat.succ_pos _) (Nat.succ_le_succ (Nat.lt_succ_iff.mp r.2)))

end Majorization

end Papers.arxiv_2302_00760
