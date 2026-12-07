module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maël Dumas, Anthony Perez, "An improved
   kernelization algorithm for Trivially Perfect Editing", arXiv:2306.16899v2,
   https://arxiv.org/abs/2306.16899. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2306_16899.Defs

import Mathlib.Tactic.Linarith

/-!
# Universal Clique Decompositions and Forests

This module formalizes Definition 1 (`def:ucd`) of Dumas and Perez (2023),
*"An improved kernelization algorithm for Trivially Perfect Editing"* (`arXiv:2306.16899v2`):

* `RootedForest`: rooted forests with parent function, depth, and ancestor relation `IsAnc`.
* `UniversalCliqueForest` and `UniversalCliqueDecomposition`: Definition 1 (`def:ucd`) for
  general and connected graphs.
* `UniversalCliqueForest.exists_two_children`: every non-leaf node has at least two children.
* `exists_ucf_of_isTriviallyPerfect`, `isTriviallyPerfect_of_ucf`, and
  `isTriviallyPerfect_iff_exists_ucd`: full characterization of finite trivially perfect graphs
  via universal clique decompositions and forests ([DFP+15]).
-/

public section

namespace Papers.arxiv_2306_16899

open SimpleGraph

universe u

/-- A rooted forest on a node type `ι`, specified by a parent function `parent : ι → Option ι`
with a depth function strictly decreasing along `parent`. -/
structure RootedForest (ι : Type u) where
  /-- Parent of each node (`none` for roots). -/
  parent : ι → Option ι
  /-- Depth of each node (0 for roots, `depth p + 1` for child of `p`). -/
  depth : ι → ℕ
  /-- Roots have depth 0. -/
  depth_root : ∀ t, parent t = none → depth t = 0
  /-- Non-roots have strictly greater depth than their parent. -/
  depth_parent : ∀ t p, parent t = some p → depth t = depth p + 1

/-- Ancestor relation in a rooted forest: `IsAnc F a b` means `a` is an ancestor of `b`
(reflexive-transitive closure of `parent`). -/
inductive RootedForest.IsAnc {ι : Type u} (F : RootedForest ι) : ι → ι → Prop
  | refl (t : ι) : F.IsAnc t t
  | step {a b p : ι} : F.parent b = some p → F.IsAnc a p → F.IsAnc a b

theorem RootedForest.IsAnc.trans {ι : Type u} {F : RootedForest ι} {a b c : ι}
    (hab : F.IsAnc a b) (hbc : F.IsAnc b c) : F.IsAnc a c := by
  induction hbc with
  | refl => exact hab
  | step hp _ ih => exact .step hp ih

theorem RootedForest.IsAnc.depth_le {ι : Type u} {F : RootedForest ι} {a b : ι}
    (h : F.IsAnc a b) : F.depth a ≤ F.depth b := by
  induction h with
  | refl => exact le_rfl
  | step hp _ ih => rw [F.depth_parent _ _ hp]; omega

theorem RootedForest.IsAnc.antisymm {ι : Type u} {F : RootedForest ι} {a b : ι}
    (hab : F.IsAnc a b) (hba : F.IsAnc b a) : a = b := by
  cases hab with
  | refl => rfl
  | step hp h =>
    have h1 := h.depth_le
    have h2 := hba.depth_le
    have h3 := F.depth_parent _ _ hp
    omega

theorem RootedForest.IsAnc.total_of_common_desc {ι : Type u} {F : RootedForest ι} {a b c : ι}
    (hac : F.IsAnc a c) (hbc : F.IsAnc b c) : F.IsAnc a b ∨ F.IsAnc b a := by
  induction hac with
  | refl => exact Or.inr hbc
  | step hp h ih =>
    cases hbc with
    | refl => exact Or.inl (.step hp h)
    | step hp' hbp' =>
      rw [hp] at hp'
      exact ih (Option.some.inj hp' ▸ hbp')

/-- Every node in a rooted forest descends from a unique root. -/
theorem RootedForest.exists_root_anc {ι : Type u} (F : RootedForest ι) (t : ι) :
    ∃ r, F.parent r = none ∧ F.IsAnc r t := by
  suffices ∀ d, ∀ s, F.depth s = d → ∃ r, F.parent r = none ∧ F.IsAnc r s from this _ t rfl
  intro d
  induction d using Nat.strongRecOn with
  | ind d ihd =>
    intro s hs
    cases hp : F.parent s with
    | none => exact ⟨s, hp, .refl s⟩
    | some p =>
      have hpd : F.depth p < d := by rw [← hs, F.depth_parent s p hp]; omega
      obtain ⟨r, hr, hrp⟩ := ihd _ hpd p rfl
      exact ⟨r, hr, .step hp hrp⟩

/-- The subtree rooted at `t`: all descendants of `t`. -/
@[expose] def RootedForest.subtree {ι : Type u} (F : RootedForest ι) (t : ι) : Set ι :=
  {s | F.IsAnc t s}

/-- **Definition 1** (`def:ucd`, generalized to a forest for possibly disconnected graphs):
A *universal clique forest* of `G` consists of a rooted forest `F` on `ι` and a partition
`bag : ι → Set V` of `V` into disjoint nonempty subsets such that:
1. every edge `{v, w}` connects vertices whose bags are comparable (ancestor/descendant) in `F`,
2. for every node `t`, `bag t` is the universal clique of `G[⋃ s ∈ subtree t, bag s]`. -/
structure UniversalCliqueForest {V : Type u} (G : SimpleGraph V) (ι : Type u) where
  /-- Underlying rooted forest. -/
  forest : RootedForest ι
  /-- Bag assigned to each node of the forest. -/
  bag : ι → Set V
  /-- Every bag is nonempty. -/
  bag_nonempty : ∀ t, (bag t).Nonempty
  /-- Bags are pairwise disjoint. -/
  bag_disjoint : Pairwise fun s t ↦ Disjoint (bag s) (bag t)
  /-- Bags cover the entire vertex set `V`. -/
  bag_cover : ∀ v : V, ∃ t : ι, v ∈ bag t
  /-- Edges only run between comparable nodes (on a root-to-leaf path). -/
  adj_comparable : ∀ {s t : ι} {v w : V}, v ∈ bag s → w ∈ bag t → G.Adj v w →
    forest.IsAnc s t ∨ forest.IsAnc t s
  /-- Each `bag t` is the universal clique of the subgraph induced by `subtree t`. -/
  bag_eq_universal : ∀ t : ι,
    bag t = {v : V | ∃ s, forest.IsAnc t s ∧ v ∈ bag s ∧
      ∀ w, (∃ r, forest.IsAnc t r ∧ w ∈ bag r) → w ≠ v → G.Adj v w}

/-- **Definition 1** (`def:ucd`): A *universal clique decomposition* (UCD) of a connected graph `G`
is a universal clique forest with a single root. -/
structure UniversalCliqueDecomposition {V : Type u} (G : SimpleGraph V) (ι : Type u)
    extends UniversalCliqueForest G ι where
  /-- Unique root of the tree. -/
  root : ι
  /-- `root` is an ancestor of every node in the tree. -/
  isAnc_root : ∀ t : ι, forest.IsAnc root t

/-- In a universal clique forest, `v ∈ bag s` and `w ∈ bag t` are adjacent iff `v ≠ w` and `s, t`
are comparable in the forest. -/
theorem UniversalCliqueForest.adj_iff {V : Type u} {G : SimpleGraph V} {ι : Type u}
    (U : UniversalCliqueForest G ι) {s t : ι} {v w : V} (hv : v ∈ U.bag s) (hw : w ∈ U.bag t) :
    G.Adj v w ↔ v ≠ w ∧ (U.forest.IsAnc s t ∨ U.forest.IsAnc t s) := by
  constructor
  · intro h
    exact ⟨h.ne, U.adj_comparable hv hw h⟩
  · rintro ⟨hne, hst | hts⟩
    · have hv' : v ∈ {x : V | ∃ r, U.forest.IsAnc s r ∧ x ∈ U.bag r ∧
        ∀ y, (∃ r', U.forest.IsAnc s r' ∧ y ∈ U.bag r') → y ≠ x → G.Adj x y} :=
        U.bag_eq_universal s ▸ hv
      rcases hv' with ⟨_, _, _, hall⟩
      exact hall w ⟨t, hst, hw⟩ hne.symm
    · have hw' : w ∈ {x : V | ∃ r, U.forest.IsAnc t r ∧ x ∈ U.bag r ∧
        ∀ y, (∃ r', U.forest.IsAnc t r' ∧ y ∈ U.bag r') → y ≠ x → G.Adj x y} :=
        U.bag_eq_universal t ▸ hw
      rcases hw' with ⟨_, _, _, hall⟩
      exact (hall v ⟨s, hts, hv⟩ hne).symm

/-- Every non-leaf node in a universal clique forest has at least two distinct children. -/
theorem UniversalCliqueForest.exists_two_children {V : Type u} {G : SimpleGraph V} {ι : Type u}
    (U : UniversalCliqueForest G ι) {t c₁ : ι} (hc₁ : U.forest.parent c₁ = some t) :
    ∃ c₂ : ι, c₂ ≠ c₁ ∧ U.forest.parent c₂ = some t := by
  by_contra h
  push Not at h
  obtain ⟨v, hv⟩ := U.bag_nonempty c₁
  have hdesc : ∀ r : ι, U.forest.IsAnc t r → r = t ∨ U.forest.IsAnc c₁ r := by
    intro r htr
    induction htr with
    | refl => exact Or.inl rfl
    | @step r' p hp _ ih =>
      rcases ih with rfl | hcp
      · right
        have hr'eq : r' = c₁ := by
          by_contra hne
          exact h r' hne hp
        rw [hr'eq]; exact .refl c₁
      · exact Or.inr (.step hp hcp)
  have hv_univ : v ∈ U.bag t := by
    rw [U.bag_eq_universal t]
    refine ⟨c₁, .step hc₁ (.refl t), hv, fun w ⟨r, htr, hwr⟩ hwv ↦ ?_⟩
    rcases hdesc r htr with hrt | hcr
    · rw [hrt] at hwr
      exact (U.adj_iff hv hwr).mpr ⟨hwv.symm, Or.inr (.step hc₁ (.refl t))⟩
    · exact (U.adj_iff hv hwr).mpr ⟨hwv.symm, Or.inl hcr⟩
  have hne : c₁ ≠ t := by
    intro heq
    have := U.forest.depth_parent c₁ t hc₁
    rw [heq] at this; omega
  exact Set.disjoint_left.mp (U.bag_disjoint hne) hv hv_univ

/-- Every graph admitting a universal clique forest is trivially perfect. -/
theorem isTriviallyPerfect_of_ucf {V : Type u} {G : SimpleGraph V} {ι : Type u}
    (U : UniversalCliqueForest G ι) : IsTriviallyPerfect G := by
  rw [isTriviallyPerfect_iff_isP4C4Free]
  have hget : ∀ v : V, ∃ t, v ∈ U.bag t := U.bag_cover
  constructor
  · intro a b c d ⟨hab, hbc, hcd, hac, had, hbd⟩
    obtain ⟨ta, hta⟩ := hget a; obtain ⟨tb, htb⟩ := hget b
    obtain ⟨tc, htc⟩ := hget c; obtain ⟨td, htd⟩ := hget d
    have hab_c := U.adj_comparable hta htb hab
    have hbc_c := U.adj_comparable htb htc hbc
    have hcd_c := U.adj_comparable htc htd hcd
    have hne_ac : a ≠ c := fun h ↦ by subst h; exact had hcd
    have hne_ad : a ≠ d := fun h ↦ by subst h; exact hac hcd.symm
    have hne_bd : b ≠ d := fun h ↦ by subst h; exact had hab
    have hnc_ac : ¬ (U.forest.IsAnc ta tc ∨ U.forest.IsAnc tc ta) := fun h ↦
      hac ((U.adj_iff hta htc).mpr ⟨hne_ac, h⟩)
    have hnc_bd : ¬ (U.forest.IsAnc tb td ∨ U.forest.IsAnc td tb) := fun h ↦
      hbd ((U.adj_iff htb htd).mpr ⟨hne_bd, h⟩)
    rcases hab_c with hab_l | hab_r <;> rcases hbc_c with hbc_l | hbc_r
    · exact hnc_ac (Or.inl (hab_l.trans hbc_l))
    · exact hnc_ac (RootedForest.IsAnc.total_of_common_desc hab_l hbc_r)
    · rcases hcd_c with hcd_l | hcd_r
      · exact hnc_bd (Or.inl (hbc_l.trans hcd_l))
      · exact hnc_bd (RootedForest.IsAnc.total_of_common_desc hbc_l hcd_r)
    · exact hnc_ac (Or.inr (hbc_r.trans hab_r))
  · intro a b c d ⟨hab, hbc, hcd, _, hac, hbd, hne_ac, hne_bd⟩
    obtain ⟨ta, hta⟩ := hget a; obtain ⟨tb, htb⟩ := hget b
    obtain ⟨tc, htc⟩ := hget c; obtain ⟨td, htd⟩ := hget d
    have hab_c := U.adj_comparable hta htb hab
    have hbc_c := U.adj_comparable htb htc hbc
    have hcd_c := U.adj_comparable htc htd hcd
    have hnc_ac : ¬ (U.forest.IsAnc ta tc ∨ U.forest.IsAnc tc ta) := fun h ↦
      hac ((U.adj_iff hta htc).mpr ⟨hne_ac, h⟩)
    have hnc_bd : ¬ (U.forest.IsAnc tb td ∨ U.forest.IsAnc td tb) := fun h ↦
      hbd ((U.adj_iff htb htd).mpr ⟨hne_bd, h⟩)
    rcases hab_c with hab_l | hab_r <;> rcases hbc_c with hbc_l | hbc_r
    · exact hnc_ac (Or.inl (hab_l.trans hbc_l))
    · exact hnc_ac (RootedForest.IsAnc.total_of_common_desc hab_l hbc_r)
    · rcases hcd_c with hcd_l | hcd_r
      · exact hnc_bd (Or.inl (hbc_l.trans hcd_l))
      · exact hnc_bd (RootedForest.IsAnc.total_of_common_desc hbc_l hcd_r)
    · exact hnc_ac (Or.inr (hbc_r.trans hab_r))

/-- Every finite trivially perfect graph admits a universal clique forest on a finite index type. -/
theorem exists_ucf_of_isTriviallyPerfect {V : Type u} [Finite V] (G : SimpleGraph V)
    (hG : IsTriviallyPerfect G) :
    ∃ (n : ℕ), Nonempty (UniversalCliqueForest G (ULift.{u} (Fin n))) := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  suffices ∀ m : ℕ, ∀ {W : Type u} [Fintype W] (H : SimpleGraph W),
      Fintype.card W = m → IsTriviallyPerfect H →
      ∃ n : ℕ, Nonempty (UniversalCliqueForest H (ULift.{u} (Fin n))) from
    this (Fintype.card V) G rfl hG
  intro m
  induction m using Nat.strongRecOn with
  | ind m ih =>
    intro W _ H hcard hH
    by_cases hempty : IsEmpty W
    · refine ⟨0, ⟨{
        forest := {
          parent := fun i ↦ i.down.elim0
          depth := fun i ↦ i.down.elim0
          depth_root := fun i ↦ i.down.elim0
          depth_parent := fun i ↦ i.down.elim0 }
        bag := fun i ↦ i.down.elim0
        bag_nonempty := fun i ↦ i.down.elim0
        bag_disjoint := fun i ↦ i.down.elim0
        bag_cover := fun v ↦ (hempty.false v).elim
        adj_comparable := fun {s} ↦ s.down.elim0
        bag_eq_universal := fun i ↦ i.down.elim0 }⟩⟩
    · have : Nonempty W := not_isEmpty_iff.mp hempty
      by_cases hconn : H.Connected
      · obtain ⟨u₀, hu₀⟩ := exists_universal_of_connected_isTriviallyPerfect hconn hH
        let U : Set W := universalClique H
        have hu₀U : u₀ ∈ U := hu₀
        let R : Set W := Uᶜ
        have hlt : Fintype.card R < m := by
          subst hcard
          exact Fintype.card_lt_of_injective_of_notMem (Subtype.val : R → W)
            Subtype.coe_injective (b := u₀) fun ⟨x, hx⟩ ↦ x.2 (hx ▸ hu₀U)
        obtain ⟨n', ⟨U'⟩⟩ := ih _ hlt (H.induce R) rfl (hH.induce_set R)
        let r0 : ULift.{u} (Fin (n' + 1)) := ⟨0⟩
        let lift : ULift.{u} (Fin n') → ULift.{u} (Fin (n' + 1)) := fun i ↦ ⟨i.down.succ⟩
        let f : RootedForest (ULift.{u} (Fin (n' + 1))) := {
          parent := fun t ↦ Fin.cases none (fun i ↦
            match U'.forest.parent ⟨i⟩ with
            | none => some r0
            | some p => some (lift p)) t.down
          depth := fun t ↦ Fin.cases 0 (fun i ↦ U'.forest.depth ⟨i⟩ + 1) t.down
          depth_root := fun ⟨t⟩ ht ↦ by
            cases t using Fin.cases with
            | zero => rfl
            | succ i =>
              simp only [Fin.cases_succ] at ht
              cases hpar : U'.forest.parent ⟨i⟩ <;> simp [hpar] at ht
          depth_parent := fun ⟨t⟩ ⟨p⟩ ht ↦ by
            cases t using Fin.cases with
            | zero => simp at ht
            | succ i =>
              simp only [Fin.cases_succ] at ht ⊢
              cases hpar : U'.forest.parent ⟨i⟩ with
              | none =>
                simp only [hpar, Option.some.injEq] at ht
                have hp0 : p = 0 := congrArg ULift.down ht.symm
                rw [hp0]
                simp [U'.forest.depth_root ⟨i⟩ hpar]
              | some q =>
                simp only [hpar, Option.some.injEq] at ht
                have hpq : p = q.down.succ := congrArg ULift.down ht.symm
                rw [hpq]
                simp [U'.forest.depth_parent ⟨i⟩ q hpar] }
        have hisAnc_r0 : ∀ t, f.IsAnc r0 t := by
          intro ⟨t⟩
          cases t using Fin.cases with
          | zero => exact .refl r0
          | succ i =>
            suffices ∀ d, ∀ j : Fin n', U'.forest.depth ⟨j⟩ = d → f.IsAnc r0 ⟨j.succ⟩ from
              this _ i rfl
            intro d
            induction d using Nat.strongRecOn with
            | ind d ihd =>
              intro j hj
              cases hpar : U'.forest.parent ⟨j⟩ with
              | none => exact .step (p := r0) (by simp [f, hpar]) (.refl r0)
              | some q =>
                have hqd : U'.forest.depth q < d := by
                  rw [← hj, U'.forest.depth_parent ⟨j⟩ q hpar]; omega
                exact .step (p := lift q) (by simp [f, hpar]) (ihd _ hqd q.down rfl)
        have hisAnc_lift : ∀ {a b : ULift.{u} (Fin n')},
            f.IsAnc (lift a) (lift b) ↔ U'.forest.IsAnc a b := by
          intro a b
          constructor
          · intro h
            generalize ha : lift a = x at h
            generalize hb : lift b = y at h
            induction h generalizing b with
            | refl =>
              have : a = b := by
                have := congrArg (fun z : ULift (Fin (n' + 1)) ↦ z.down) (ha.trans hb.symm)
                exact ULift.ext (Fin.succ_injective n' this)
              exact this ▸ .refl a
            | @step y' p hp hxp ih =>
              subst hb
              simp only [f, lift, Fin.cases_succ] at hp
              cases hpar : U'.forest.parent b with
              | none =>
                simp only [hpar, Option.some.injEq] at hp
                subst hp
                have hdp := hxp.depth_le
                subst ha
                simp [f, r0, lift] at hdp
              | some q =>
                simp only [hpar, Option.some.injEq] at hp
                exact .step hpar (ih hp)
          · intro h
            induction h with
            | refl => exact .refl _
            | step hp _ ih => exact .step (by simp [f, lift, hp]) ih
        refine ⟨n' + 1, ⟨{
          forest := f
          bag := fun t ↦ Fin.cases U (fun i ↦ Subtype.val '' U'.bag ⟨i⟩) t.down
          bag_nonempty := fun ⟨t⟩ ↦ by
            cases t using Fin.cases with
            | zero => exact ⟨u₀, hu₀U⟩
            | succ i =>
              obtain ⟨x, hx⟩ := U'.bag_nonempty ⟨i⟩
              exact ⟨x.1, x, hx, rfl⟩
          bag_disjoint := fun ⟨s⟩ ⟨t⟩ hst ↦ by
            cases s using Fin.cases <;> cases t using Fin.cases
            · exact (hst rfl).elim
            · rw [Set.disjoint_left]
              rintro v hvU ⟨⟨w, hwR⟩, _, rfl⟩
              exact hwR hvU
            · rw [Set.disjoint_left]
              rintro v ⟨⟨w, hwR⟩, _, rfl⟩ hvU
              exact hwR hvU
            · next i j =>
              have hij : (⟨i⟩ : ULift (Fin n')) ≠ ⟨j⟩ := fun h ↦
                hst (congrArg (fun z : ULift (Fin n') ↦ (⟨z.down.succ⟩ : ULift (Fin (n' + 1)))) h)
              exact Set.disjoint_image_of_injective Subtype.val_injective (U'.bag_disjoint hij)
          bag_cover := fun v ↦ by
            by_cases hv : v ∈ U
            · exact ⟨r0, hv⟩
            · obtain ⟨i, hi⟩ := U'.bag_cover ⟨v, hv⟩
              exact ⟨lift i, ⟨v, hv⟩, hi, rfl⟩
          adj_comparable := by
            rintro ⟨s⟩ ⟨t⟩ v w hv hw hvw
            cases s using Fin.cases with
            | zero => exact Or.inl (hisAnc_r0 ⟨t⟩)
            | succ i =>
              cases t using Fin.cases with
              | zero => exact Or.inr (hisAnc_r0 ⟨i.succ⟩)
              | succ j =>
                rcases hv with ⟨v', hv', rfl⟩
                rcases hw with ⟨w', hw', rfl⟩
                exact (U'.adj_comparable hv' hw' hvw).imp hisAnc_lift.mpr hisAnc_lift.mpr
          bag_eq_universal := fun ⟨t⟩ ↦ by
            cases t using Fin.cases with
            | zero =>
              ext v
              simp only [Fin.cases_zero, Set.mem_ofPred_eq]
              constructor
              · intro hvU
                exact ⟨r0, .refl r0, hvU, fun w _ hwv ↦ hvU w hwv⟩
              · rintro ⟨_, _, _, hall⟩ w hwv
                by_cases hwU : w ∈ U
                · exact hall w ⟨r0, .refl r0, hwU⟩ hwv
                · obtain ⟨i, hi⟩ := U'.bag_cover ⟨w, hwU⟩
                  exact hall w ⟨lift i, hisAnc_r0 _, ⟨w, hwU⟩, hi, rfl⟩ hwv
            | succ i =>
              ext v
              simp only [Fin.cases_succ, Set.mem_ofPred_eq]
              constructor
              · rintro ⟨v', hv', rfl⟩
                refine ⟨lift ⟨i⟩, .refl _, ⟨v', hv', rfl⟩, fun w ⟨⟨r⟩, hir, hwr⟩ hwv ↦ ?_⟩
                cases r using Fin.cases with
                | zero =>
                  have hd := hir.depth_le
                  simp [f] at hd
                | succ j =>
                  rcases hwr with ⟨w', hw', rfl⟩
                  have hij : U'.forest.IsAnc ⟨i⟩ ⟨j⟩ := hisAnc_lift.mp hir
                  exact (U'.adj_iff hv' hw').mpr ⟨fun h ↦ hwv (congrArg Subtype.val h).symm,
                    Or.inl hij⟩
              · rintro ⟨⟨s⟩, his, hvs, hall⟩
                cases s using Fin.cases with
                | zero =>
                  have hd := his.depth_le
                  simp [f] at hd
                | succ j =>
                  rcases hvs with ⟨v', hv', rfl⟩
                  have hij : U'.forest.IsAnc ⟨i⟩ ⟨j⟩ := hisAnc_lift.mp his
                  refine ⟨v', ?_, rfl⟩
                  rw [U'.bag_eq_universal ⟨i⟩]
                  refine ⟨⟨j⟩, hij, hv', fun w' ⟨r', hir', hwr'⟩ hwv ↦ ?_⟩
                  exact hall w'.1 ⟨lift r', hisAnc_lift.mpr hir', w', hwr', rfl⟩
                    (Subtype.coe_ne_coe.mpr hwv) }⟩⟩
      · obtain ⟨w₀⟩ := (inferInstance : Nonempty W)
        let A : Set W := (H.connectedComponentMk w₀).supp
        have hAne : A.Nonempty := ⟨w₀, rfl⟩
        have hAcne : Aᶜ.Nonempty := by
          by_contra hnot
          have hcov : ∀ x : W, x ∈ A := fun x ↦ by
            by_contra hx; exact hnot ⟨x, hx⟩
          exact hconn ⟨fun x y ↦ ConnectedComponent.exact ((hcov x).trans (hcov y).symm)⟩
        have hno : ∀ {x y : W}, x ∈ A → y ∉ A → ¬ H.Adj x y := fun hx hy hxy ↦
          hy ((H.connectedComponentMk w₀).mem_supp_of_adj_mem_supp hx hxy)
        obtain ⟨a₀, ha₀⟩ := hAne
        obtain ⟨b₀, hb₀⟩ := hAcne
        have hltA : Fintype.card A < m := by
          subst hcard
          exact Fintype.card_lt_of_injective_of_notMem (Subtype.val : A → W)
            Subtype.coe_injective (b := b₀) fun ⟨x, hx⟩ ↦ hb₀ (hx ▸ x.2)
        have hltAc : Fintype.card ↥Aᶜ < m := by
          subst hcard
          exact Fintype.card_lt_of_injective_of_notMem (Subtype.val : ↥Aᶜ → W)
            Subtype.coe_injective (b := a₀) fun ⟨x, hx⟩ ↦ x.2 (hx ▸ ha₀)
        obtain ⟨n1, ⟨U1⟩⟩ := ih _ hltA (H.induce A) rfl (hH.induce_set A)
        obtain ⟨n2, ⟨U2⟩⟩ := ih _ hltAc (H.induce Aᶜ) rfl (hH.induce_set Aᶜ)
        let eSum : ULift.{u} (Fin (n1 + n2)) ≃ ULift.{u} (Fin n1) ⊕ ULift.{u} (Fin n2) :=
          Equiv.ulift.trans ((finSumFinEquiv.symm).trans
            (Equiv.sumCongr Equiv.ulift.symm Equiv.ulift.symm))
        let f : RootedForest (ULift.{u} (Fin (n1 + n2))) := {
          parent := fun t ↦ match eSum t with
            | .inl i => (U1.forest.parent i).map (fun p ↦ eSum.symm (.inl p))
            | .inr j => (U2.forest.parent j).map (fun p ↦ eSum.symm (.inr p))
          depth := fun t ↦ match eSum t with
            | .inl i => U1.forest.depth i
            | .inr j => U2.forest.depth j
          depth_root := fun t ht ↦ by
            cases he : eSum t with
            | inl i =>
              simp only [he, Option.map_eq_none_iff] at ht ⊢
              exact U1.forest.depth_root i ht
            | inr j =>
              simp only [he, Option.map_eq_none_iff] at ht ⊢
              exact U2.forest.depth_root j ht
          depth_parent := fun t p ht ↦ by
            cases he : eSum t with
            | inl i =>
              simp only [he, Option.map_eq_some_iff] at ht ⊢
              rcases ht with ⟨q, hq, rfl⟩
              simpa using U1.forest.depth_parent i q hq
            | inr j =>
              simp only [he, Option.map_eq_some_iff] at ht ⊢
              rcases ht with ⟨q, hq, rfl⟩
              simpa using U2.forest.depth_parent j q hq }
        have hisAnc_inl : ∀ {a b : ULift.{u} (Fin n1)},
            f.IsAnc (eSum.symm (.inl a)) (eSum.symm (.inl b)) ↔ U1.forest.IsAnc a b := by
          intro a b
          constructor
          · intro h
            generalize hx : eSum.symm (.inl a) = x at h
            generalize hy : eSum.symm (.inl b) = y at h
            induction h generalizing b with
            | refl =>
              have := eSum.symm.injective (hx.trans hy.symm)
              exact Sum.inl.inj this ▸ .refl a
            | @step y' p hp _ ih =>
              subst hy
              simp only [f, Equiv.apply_symm_apply, Option.map_eq_some_iff] at hp
              rcases hp with ⟨q, hq, rfl⟩
              exact .step hq (ih rfl)
          · intro h
            induction h with
            | refl => exact .refl _
            | step hp _ ih => exact .step (by simp [f, hp]) ih
        have hisAnc_inr : ∀ {a b : ULift.{u} (Fin n2)},
            f.IsAnc (eSum.symm (.inr a)) (eSum.symm (.inr b)) ↔ U2.forest.IsAnc a b := by
          intro a b
          constructor
          · intro h
            generalize hx : eSum.symm (.inr a) = x at h
            generalize hy : eSum.symm (.inr b) = y at h
            induction h generalizing b with
            | refl =>
              have := eSum.symm.injective (hx.trans hy.symm)
              exact Sum.inr.inj this ▸ .refl a
            | @step y' p hp _ ih =>
              subst hy
              simp only [f, Equiv.apply_symm_apply, Option.map_eq_some_iff] at hp
              rcases hp with ⟨q, hq, rfl⟩
              exact .step hq (ih rfl)
          · intro h
            induction h with
            | refl => exact .refl _
            | step hp _ ih => exact .step (by simp [f, hp]) ih
        have hno_anc_lr : ∀ {a : ULift.{u} (Fin n1)} {b : ULift.{u} (Fin n2)},
            ¬ f.IsAnc (eSum.symm (.inl a)) (eSum.symm (.inr b)) := by
          intro a b h
          generalize hx : eSum.symm (.inl a) = x at h
          generalize hy : eSum.symm (.inr b) = y at h
          induction h generalizing b with
          | refl =>
            have h' := eSum.symm.injective (hx.trans hy.symm)
            cases h'
          | @step y' p hp _ ih =>
            subst hy
            simp only [f, Equiv.apply_symm_apply, Option.map_eq_some_iff] at hp
            rcases hp with ⟨q, _, rfl⟩
            exact ih rfl
        have hno_anc_rl : ∀ {a : ULift.{u} (Fin n2)} {b : ULift.{u} (Fin n1)},
            ¬ f.IsAnc (eSum.symm (.inr a)) (eSum.symm (.inl b)) := by
          intro a b h
          generalize hx : eSum.symm (.inr a) = x at h
          generalize hy : eSum.symm (.inl b) = y at h
          induction h generalizing b with
          | refl =>
            have h' := eSum.symm.injective (hx.trans hy.symm)
            cases h'
          | @step y' p hp _ ih =>
            subst hy
            simp only [f, Equiv.apply_symm_apply, Option.map_eq_some_iff] at hp
            rcases hp with ⟨q, _, rfl⟩
            exact ih rfl
        refine ⟨n1 + n2, ⟨{
          forest := f
          bag := fun t ↦ match eSum t with
            | .inl i => Subtype.val '' U1.bag i
            | .inr j => Subtype.val '' U2.bag j
          bag_nonempty := fun t ↦ by
            cases he : eSum t with
            | inl i => obtain ⟨x, hx⟩ := U1.bag_nonempty i; exact ⟨x.1, x, hx, rfl⟩
            | inr j => obtain ⟨x, hx⟩ := U2.bag_nonempty j; exact ⟨x.1, x, hx, rfl⟩
          bag_disjoint := fun s t hst ↦ by
            dsimp only
            cases hs : eSum s <;> cases ht : eSum t
            · next i j =>
              have hij : i ≠ j := fun h ↦ hst (eSum.injective (by rw [hs, ht, h]))
              exact Set.disjoint_image_of_injective Subtype.val_injective (U1.bag_disjoint hij)
            · rw [Set.disjoint_left]
              rintro _ ⟨x, _, rfl⟩ ⟨y, _, hy⟩; exact y.2 (hy ▸ x.2)
            · rw [Set.disjoint_left]
              rintro _ ⟨x, _, rfl⟩ ⟨y, _, hy⟩; exact x.2 (hy ▸ y.2)
            · next i j =>
              have hij : i ≠ j := fun h ↦ hst (eSum.injective (by rw [hs, ht, h]))
              exact Set.disjoint_image_of_injective Subtype.val_injective (U2.bag_disjoint hij)
          bag_cover := fun v ↦ by
            by_cases hv : v ∈ A
            · obtain ⟨i, hi⟩ := U1.bag_cover ⟨v, hv⟩
              exact ⟨eSum.symm (.inl i), by simp [hi, hv]⟩
            · obtain ⟨j, hj⟩ := U2.bag_cover ⟨v, hv⟩
              exact ⟨eSum.symm (.inr j), by simp [hj, hv]⟩
          adj_comparable := by
            intro s t v w hv hw hvw
            have hs' : s = eSum.symm (eSum s) := (eSum.symm_apply_apply s).symm
            have ht' : t = eSum.symm (eSum t) := (eSum.symm_apply_apply t).symm
            cases hs : eSum s <;> cases ht : eSum t
            · simp only [hs] at hv; simp only [ht] at hw
              rcases hv with ⟨v', hv', rfl⟩; rcases hw with ⟨w', hw', rfl⟩
              rw [hs', ht', hs, ht]
              exact (U1.adj_comparable hv' hw' hvw).imp hisAnc_inl.mpr hisAnc_inl.mpr
            · simp only [hs] at hv; simp only [ht] at hw
              rcases hv with ⟨v', _, rfl⟩; rcases hw with ⟨w', _, rfl⟩
              exact (hno v'.2 w'.2 hvw).elim
            · simp only [hs] at hv; simp only [ht] at hw
              rcases hv with ⟨v', _, rfl⟩; rcases hw with ⟨w', _, rfl⟩
              exact (hno w'.2 v'.2 hvw.symm).elim
            · simp only [hs] at hv; simp only [ht] at hw
              rcases hv with ⟨v', hv', rfl⟩; rcases hw with ⟨w', hw', rfl⟩
              rw [hs', ht', hs, ht]
              exact (U2.adj_comparable hv' hw' hvw).imp hisAnc_inr.mpr hisAnc_inr.mpr
          bag_eq_universal := fun t ↦ by
            have ht' : t = eSum.symm (eSum t) := (eSum.symm_apply_apply t).symm
            cases ht : eSum t with
            | inl i =>
              ext v
              simp only [Set.mem_ofPred_eq]
              constructor
              · rintro ⟨v', hv', rfl⟩
                refine ⟨t, .refl t, by simp [ht, hv'], fun w ⟨r, htr, hwr⟩ hwv ↦ ?_⟩
                have hr' : r = eSum.symm (eSum r) := (eSum.symm_apply_apply r).symm
                cases hr : eSum r with
                | inl j =>
                  simp only [hr] at hwr
                  rcases hwr with ⟨w', hw', rfl⟩
                  rw [ht', ht, hr', hr] at htr
                  exact (U1.adj_iff hv' hw').mpr
                    ⟨fun h ↦ hwv (congrArg Subtype.val h).symm, Or.inl (hisAnc_inl.mp htr)⟩
                | inr j =>
                  rw [ht', ht, hr', hr] at htr
                  exact (hno_anc_lr htr).elim
              · rintro ⟨s, hts, hvs, hall⟩
                have hs' : s = eSum.symm (eSum s) := (eSum.symm_apply_apply s).symm
                cases hs : eSum s with
                | inl j =>
                  simp only [hs] at hvs
                  rcases hvs with ⟨v', hv', rfl⟩
                  rw [ht', ht, hs', hs] at hts
                  refine ⟨v', ?_, rfl⟩
                  rw [U1.bag_eq_universal i]
                  refine ⟨j, hisAnc_inl.mp hts, hv', fun w' ⟨r', hir', hwr'⟩ hwv ↦ ?_⟩
                  exact hall w'.1 ⟨eSum.symm (.inl r'), by rw [ht', ht]; exact hisAnc_inl.mpr hir',
                    by simp [hwr']⟩ (Subtype.coe_ne_coe.mpr hwv)
                | inr j =>
                  rw [ht', ht, hs', hs] at hts
                  exact (hno_anc_lr hts).elim
            | inr i =>
              ext v
              simp only [Set.mem_ofPred_eq]
              constructor
              · rintro ⟨v', hv', rfl⟩
                have hv'2 : v'.1 ∉ A := v'.2
                refine ⟨t, .refl t, by simp [ht, hv', hv'2], fun w ⟨r, htr, hwr⟩ hwv ↦ ?_⟩
                have hr' : r = eSum.symm (eSum r) := (eSum.symm_apply_apply r).symm
                cases hr : eSum r with
                | inl j =>
                  rw [ht', ht, hr', hr] at htr
                  exact (hno_anc_rl htr).elim
                | inr j =>
                  simp only [hr] at hwr
                  rcases hwr with ⟨w', hw', rfl⟩
                  rw [ht', ht, hr', hr] at htr
                  exact (U2.adj_iff hv' hw').mpr
                    ⟨fun h ↦ hwv (congrArg Subtype.val h).symm, Or.inl (hisAnc_inr.mp htr)⟩
              · rintro ⟨s, hts, hvs, hall⟩
                have hs' : s = eSum.symm (eSum s) := (eSum.symm_apply_apply s).symm
                cases hs : eSum s with
                | inl j =>
                  rw [ht', ht, hs', hs] at hts
                  exact (hno_anc_rl hts).elim
                | inr j =>
                  simp only [hs] at hvs
                  rcases hvs with ⟨v', hv', rfl⟩
                  rw [ht', ht, hs', hs] at hts
                  refine ⟨v', ?_, rfl⟩
                  rw [U2.bag_eq_universal i]
                  refine ⟨j, hisAnc_inr.mp hts, hv', fun w' ⟨r', hir', hwr'⟩ hwv ↦ ?_⟩
                  have hw'2 : w'.1 ∉ A := w'.2
                  exact hall w'.1 ⟨eSum.symm (.inr r'), by rw [ht', ht]; exact hisAnc_inr.mpr hir',
                    by simp [hwr', hw'2]⟩ (Subtype.coe_ne_coe.mpr hwv) }⟩⟩

/-- Connected finite graphs are trivially perfect iff they admit a universal clique decomposition
([DFP+15], Section 2). -/
theorem isTriviallyPerfect_iff_exists_ucd {V : Type u} [Finite V] [Nonempty V]
    {G : SimpleGraph V} (hconn : G.Connected) :
    IsTriviallyPerfect G ↔
      ∃ n : ℕ, Nonempty (UniversalCliqueDecomposition G (ULift.{u} (Fin n))) := by
  constructor
  · intro hG
    obtain ⟨n, ⟨U⟩⟩ := exists_ucf_of_isTriviallyPerfect G hG
    obtain ⟨v₀⟩ := (inferInstance : Nonempty V)
    obtain ⟨t₀, ht₀⟩ := U.bag_cover v₀
    obtain ⟨r₀, hr₀, _⟩ := U.forest.exists_root_anc t₀
    have hall_root : ∀ t, U.forest.IsAnc r₀ t := by
      intro t
      obtain ⟨r, hr, hrt⟩ := U.forest.exists_root_anc t
      suffices r = r₀ by exact this ▸ hrt
      obtain ⟨u, hu⟩ := U.bag_nonempty r₀
      obtain ⟨w, hw⟩ := U.bag_nonempty r
      obtain ⟨p⟩ := hconn u w
      have hsame_root : ∀ {x y : V} (q : G.Walk x y) {tx ty rx ry},
          x ∈ U.bag tx → y ∈ U.bag ty →
          U.forest.parent rx = none → U.forest.IsAnc rx tx →
          U.forest.parent ry = none → U.forest.IsAnc ry ty → rx = ry := by
        intro x y q
        induction q with
        | nil =>
          intro tx ty rx ry hx hy hrx hrxtx hry hryty
          have htxty : tx = ty := by
            by_contra hne
            exact Set.disjoint_left.mp (U.bag_disjoint hne) hx hy
          subst htxty
          rcases RootedForest.IsAnc.total_of_common_desc hrxtx hryty with h | h
          · cases h with
            | refl => rfl
            | step hp _ => rw [hry] at hp; cases hp
          · cases h with
            | refl => rfl
            | step hp _ => rw [hrx] at hp; cases hp
        | @cons x y z hxy q ih =>
          intro tx tz rx rz hx hz hrx hrxtx hrz hrztz
          obtain ⟨ty, hy⟩ := U.bag_cover y
          obtain ⟨ry, hry, hryty⟩ := U.forest.exists_root_anc ty
          have h1 : rx = ry := by
            rcases U.adj_comparable hx hy hxy with h | h
            · rcases RootedForest.IsAnc.total_of_common_desc (hrxtx.trans h) hryty with h' | h'
              · cases h' with
                | refl => rfl
                | step hp _ => rw [hry] at hp; cases hp
              · cases h' with
                | refl => rfl
                | step hp _ => rw [hrx] at hp; cases hp
            · rcases RootedForest.IsAnc.total_of_common_desc hrxtx (hryty.trans h) with h' | h'
              · cases h' with
                | refl => rfl
                | step hp _ => rw [hry] at hp; cases hp
              · cases h' with
                | refl => rfl
                | step hp _ => rw [hrx] at hp; cases hp
          exact h1.trans (ih hy hz hry hryty hrz hrztz)
      exact (hsame_root p hu hw hr₀ (.refl r₀) hr (.refl r)).symm
    exact ⟨n, ⟨{ toUniversalCliqueForest := U, root := r₀, isAnc_root := hall_root }⟩⟩
  · rintro ⟨n, ⟨U⟩⟩
    exact isTriviallyPerfect_of_ucf U.toUniversalCliqueForest

end Papers.arxiv_2306_16899
