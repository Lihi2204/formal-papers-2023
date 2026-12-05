module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joseph Slote, "Parity vs. AC0 with simple
   quantum preprocessing", arXiv:2311.13679, https://arxiv.org/abs/2311.13679. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.DecisionTree.Switching
public import Papers.arxiv_2311_13679.BernoulliSwitching
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Canonical Common Decision Trees and the Multi-Switching Lemma

Razborov-style invertible encoding for canonical common decision trees of DNF families,
yielding both the counting and Bernoulli forms of the Multi-Switching Lemma
(`multiSwitching_card_le`, `multiSwitching_bernoulli_le`).
-/

public section

namespace Papers.arxiv_2311_13679

open Finset Cslib Cslib.BitString Cslib.DecisionTree Cslib.Logic.PL
open scoped BigOperators

/-! ### Multi-Switching Lemma (Razborov encoding for canonical common decision trees) -/

/-- Graft a list of distinct free variables `V` as a complete decision tree of depth `V.length`,
updating the path restriction along each branch. -/
def graftAssign {ι α : Type*} [DecidableEq ι] :
    List ι → (PartialAssignment ι → DecisionTree ι α) → PartialAssignment ι →
      DecisionTree ι α
  | [], k, ρ => k ρ
  | v :: vs, k, ρ =>
    .node v (graftAssign vs k (Function.update ρ v (some false)))
      (graftAssign vs k (Function.update ρ v (some true)))

theorem depth_graftAssign_le {ι α : Type*} [DecidableEq ι] (V : List ι)
    (k : PartialAssignment ι → DecisionTree ι α) (ρ : PartialAssignment ι) {d : ℕ}
    (hk : ∀ a : ι → Bool, (k (ρ.assign V.toFinset a)).depth ≤ d) :
    (graftAssign V k ρ).depth ≤ V.length + d := by
  induction V generalizing ρ with
  | nil =>
    have h0 := hk (fun _ => false)
    have hempty : ρ.assign ∅ (fun _ => false) = ρ := by funext i; simp
    simpa [graftAssign, hempty] using h0
  | cons v vs ih =>
    simp only [graftAssign, DecisionTree.depth_node, List.length_cons]
    have hstep (b : Bool) : (graftAssign vs k (Function.update ρ v (some b))).depth ≤
        vs.length + d := by
      refine ih (Function.update ρ v (some b)) fun a => ?_
      have heq : PartialAssignment.assign (Function.update ρ v (some b)) vs.toFinset a =
          ρ.assign (v :: vs).toFinset (fun j => if j ∈ vs then a j else b) := by
        funext j
        by_cases hj : j ∈ vs
        · simp [hj]
        · by_cases hjv : j = v
          · subst hjv; simp [hj]
          · simp [hj, hjv]
      rw [heq]
      exact hk _
    have h0 := hstep false
    have h1 := hstep true
    omega

theorem memLeaf_graftAssign_iff {ι α : Type*} [DecidableEq ι] (V : List ι) (hnd : V.Nodup)
    (k : PartialAssignment ι → DecisionTree ι α) (ρ : PartialAssignment ι) (a : α) :
    MemLeaf a (graftAssign V k ρ) ↔ ∃ x : ι → Bool, MemLeaf a (k (ρ.assign V.toFinset x)) := by
  induction V generalizing ρ with
  | nil =>
    have hempty (x : ι → Bool) : ρ.assign ∅ x = ρ := by funext i; simp
    simp [graftAssign, hempty]
  | cons v vs ih =>
    obtain ⟨hv, hvs⟩ := List.nodup_cons.mp hnd
    simp only [graftAssign, memLeaf_node, ih hvs]
    have hupd (b : Bool) (x : ι → Bool) :
        PartialAssignment.assign (Function.update ρ v (some b)) vs.toFinset x =
          ρ.assign (v :: vs).toFinset (Function.update x v b) := by
      funext j
      by_cases hj : j ∈ vs
      · have hjv : j ≠ v := fun h => hv (h ▸ hj)
        simp [hj, hjv]
      · by_cases hjv : j = v
        · subst hjv; simp [hj]
        · simp [hj, hjv]
    constructor
    · rintro (⟨x, hx⟩ | ⟨x, hx⟩)
      · exact ⟨Function.update x v false, by rwa [← hupd false x]⟩
      · exact ⟨Function.update x v true, by rwa [← hupd true x]⟩
    · rintro ⟨x, hx⟩
      cases hxv : x v
      · left; refine ⟨x, ?_⟩
        rw [hupd false x, ← hxv, Function.update_eq_self]
        exact hx
      · right; refine ⟨x, ?_⟩
        rw [hupd true x, ← hxv, Function.update_eq_self]
        exact hx

theorem isPathTree_graftAssign {ι : Type*} [Fintype ι] [DecidableEq ι] (V : List ι)
    (hnd : V.Nodup) (k : PartialAssignment ι → DecisionTree ι (PartialAssignment ι))
    (ρ : PartialAssignment ι) (hV : V.toFinset ⊆ ρ.free)
    (hk : ∀ x : ι → Bool, IsPathTree (ρ.assign V.toFinset x) (k (ρ.assign V.toFinset x))) :
    IsPathTree ρ (graftAssign V k ρ) := by
  induction V generalizing ρ with
  | nil =>
    have h0 := hk (fun _ => false)
    have hempty : ρ.assign ∅ (fun _ => false) = ρ := by funext i; simp
    simpa [graftAssign, hempty] using h0
  | cons v vs ih =>
    obtain ⟨hv, hvs⟩ := List.nodup_cons.mp hnd
    have hvfree : ρ v = none :=
      PartialAssignment.mem_free.mp (hV (List.mem_toFinset.mpr List.mem_cons_self))
    have hsub (b : Bool) : vs.toFinset ⊆ PartialAssignment.free (Function.update ρ v (some b)) := by
      intro j hj
      have hjv : j ≠ v := fun h => hv (h ▸ List.mem_toFinset.mp hj)
      have hjfree : ρ j = none := PartialAssignment.mem_free.mp
        (hV (List.mem_toFinset.mpr (List.mem_cons_of_mem _ (List.mem_toFinset.mp hj))))
      rw [PartialAssignment.mem_free]
      simp [hjv, hjfree]
    have hupd (b : Bool) (x : ι → Bool) :
        PartialAssignment.assign (Function.update ρ v (some b)) vs.toFinset x =
          ρ.assign (v :: vs).toFinset (Function.update x v b) := by
      funext j
      by_cases hj : j ∈ vs
      · have hjv : j ≠ v := fun h => hv (h ▸ hj)
        simp [hj, hjv]
      · by_cases hjv : j = v
        · subst hjv; simp [hj]
        · simp [hj, hjv]
    refine IsPathTree.node hvfree
      (ih hvs _ (hsub false) fun x => by rw [hupd false x]; exact hk _)
      (ih hvs _ (hsub true) fun x => by rw [hupd true x]; exact hk _)

/-- Collect complete canonical-tree stages of a DNF `F` on `(ρ, x₀)` until at least `s` variables
have been collected (or `F` finishes). Never stops mid-term! -/
def fullStages {ι : Type*} [Fintype ι] [DecidableEq ι] (F : DNF ι) (s : ℕ)
    (ρ : PartialAssignment ι) (x₀ : ι → Bool) : List ι :=
  if s = 0 then []
  else if h : F.queried ρ = [] then []
  else
    have := DNF.card_free_assign_lt h x₀
    F.queried ρ ++ fullStages F (s - (F.queried ρ).length)
      (ρ.assign (F.queried ρ).toFinset x₀) x₀
termination_by #ρ.free
decreasing_by exact this

private theorem fullStages_zero {ι : Type*} [Fintype ι] [DecidableEq ι] (F : DNF ι)
    (ρ : PartialAssignment ι) (x₀ : ι → Bool) : fullStages F 0 ρ x₀ = [] := by
  rw [fullStages, ite_eq_left rfl]

private theorem fullStages_of_pos {ι : Type*} [Fintype ι] [DecidableEq ι] (F : DNF ι)
    {s : ℕ} (hs : s ≠ 0) {ρ : PartialAssignment ι} (hq : F.queried ρ ≠ []) (x₀ : ι → Bool) :
    fullStages F s ρ x₀ =
      F.queried ρ ++ fullStages F (s - (F.queried ρ).length)
        (ρ.assign (F.queried ρ).toFinset x₀) x₀ := by
  rw [fullStages, ite_eq_right hs, dite_eq_right hq]

private theorem toFinset_fullStages_subset_free {ι : Type*} [Fintype ι] [DecidableEq ι]
    (F : DNF ι) (s : ℕ) (ρ : PartialAssignment ι) (x₀ : ι → Bool) :
    (fullStages F s ρ x₀).toFinset ⊆ ρ.free := by
  by_cases hs : s = 0
  · subst hs; simp [fullStages_zero]
  by_cases hq : F.queried ρ = []
  · rw [fullStages, ite_eq_right hs, dite_eq_left hq]; simp
  rw [fullStages_of_pos F hs hq, List.toFinset_append]
  refine Finset.union_subset DNF.toFinset_queried_subset_free ?_
  have hsub := toFinset_fullStages_subset_free F (s - (F.queried ρ).length)
    (ρ.assign (F.queried ρ).toFinset x₀) x₀
  rw [PartialAssignment.free_assign] at hsub
  exact hsub.trans Finset.sdiff_subset
termination_by #ρ.free
decreasing_by exact DNF.card_free_assign_lt hq x₀

private theorem nodup_fullStages {ι : Type*} [Fintype ι] [DecidableEq ι]
    {F : DNF ι} (hnd : ∀ t ∈ F, (t.map Prod.fst).Nodup) (s : ℕ) (ρ : PartialAssignment ι)
    (x₀ : ι → Bool) : (fullStages F s ρ x₀).Nodup := by
  by_cases hs : s = 0
  · subst hs; simp [fullStages_zero]
  by_cases hq : F.queried ρ = []
  · rw [fullStages, ite_eq_right hs, dite_eq_left hq]; simp
  rw [fullStages_of_pos F hs hq, List.nodup_append]
  have hq_nd : (F.queried ρ).Nodup := by
    unfold DNF.queried
    cases ht : F.firstTerm ρ with
    | none => simp
    | some t =>
      have htF : t ∈ F := List.mem_of_find?_eq_some ht
      simpa [Term.freeVars] using
        ((List.filter_sublist (l := t)).map Prod.fst).nodup (hnd t htF)
  refine ⟨hq_nd, nodup_fullStages hnd _ _ _, fun a ha b hb hab => ?_⟩
  subst hab
  have hb_free := toFinset_fullStages_subset_free F (s - (F.queried ρ).length)
    (ρ.assign (F.queried ρ).toFinset x₀) x₀ (List.mem_toFinset.mpr hb)
  rw [PartialAssignment.free_assign, Finset.mem_sdiff] at hb_free
  exact hb_free.2 (List.mem_toFinset.mpr ha)
termination_by #ρ.free
decreasing_by exact DNF.card_free_assign_lt hq x₀

private theorem le_length_fullStages {ι : Type*} [Fintype ι] [DecidableEq ι]
    (F : DNF ι) {s : ℕ} {ρ : PartialAssignment ι} {x₀ : ι → Bool}
    (hs : s ≤ F.pathLength ρ x₀) : s ≤ (fullStages F s ρ x₀).length := by
  by_cases hs0 : s = 0
  · omega
  have hq : F.queried ρ ≠ [] := by
    intro hnil
    rw [DNF.pathLength_of_queried_eq_nil hnil] at hs
    omega
  rw [fullStages_of_pos F hs0 hq, List.length_append]
  rw [DNF.pathLength_of_queried_ne_nil hq] at hs
  have ih := le_length_fullStages F (s := s - (F.queried ρ).length)
    (ρ := ρ.assign (F.queried ρ).toFinset x₀) (x₀ := x₀) (by omega)
  omega
termination_by #ρ.free
decreasing_by exact DNF.card_free_assign_lt hq x₀

private theorem length_fullStages_le_pathLength {ι : Type*} [Fintype ι] [DecidableEq ι]
    (F : DNF ι) (s : ℕ) (ρ : PartialAssignment ι) (x₀ : ι → Bool) :
    (fullStages F s ρ x₀).length ≤ F.pathLength ρ x₀ := by
  by_cases hs0 : s = 0
  · subst hs0; simp [fullStages_zero]
  by_cases hq : F.queried ρ = []
  · rw [fullStages, ite_eq_right hs0, dite_eq_left hq]; simp
  rw [fullStages_of_pos F hs0 hq, List.length_append, DNF.pathLength_of_queried_ne_nil hq]
  exact Nat.add_le_add_left (length_fullStages_le_pathLength F _ _ _) _
termination_by #ρ.free
decreasing_by exact DNF.card_free_assign_lt hq x₀

private theorem card_free_assign_fullStages_lt {ι : Type*} [Fintype ι] [DecidableEq ι]
    (F : DNF ι) {s : ℕ} (hs1 : 1 ≤ s) {ρ : PartialAssignment ι} {x₀ : ι → Bool}
    (hs : s ≤ F.pathLength ρ x₀) (a : ι → Bool) :
    #(ρ.assign (fullStages F s ρ x₀).toFinset a).free < #ρ.free := by
  rw [PartialAssignment.free_assign]
  have hlen : 1 ≤ (fullStages F s ρ x₀).length := hs1.trans (le_length_fullStages F hs)
  have hne : fullStages F s ρ x₀ ≠ [] := fun h => by simp [h] at hlen
  obtain ⟨v, hv⟩ := List.exists_mem_of_ne_nil _ hne
  exact Finset.card_lt_card (Finset.sdiff_ssubset (toFinset_fullStages_subset_free F s ρ x₀)
    ⟨v, List.mem_toFinset.mpr hv⟩)

/-- First formula index in `Fin M` having a canonical path of length at least `q` under `ρ`. -/
noncomputable def firstDeep {ι : Type*} [Fintype ι] [DecidableEq ι] {M : ℕ}
    (Fs : Fin M → DNF ι) (q : ℕ) (ρ : PartialAssignment ι) : Option (Fin M) :=
  (List.finRange M).find? fun i =>
    @decide (∃ x, q ≤ (Fs i).pathLength ρ x) (Classical.propDecidable _)

private theorem exists_pathLength_of_firstDeep_eq_some {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : ℕ} {Fs : Fin M → DNF ι} {q : ℕ} {ρ : PartialAssignment ι} {i : Fin M}
    (h : firstDeep Fs q ρ = some i) : ∃ x, q ≤ (Fs i).pathLength ρ x := by
  have hs := List.find?_some h
  simpa using hs

private theorem forall_pathLength_lt_of_firstDeep_eq_none {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : ℕ} {Fs : Fin M → DNF ι} {q : ℕ} {ρ : PartialAssignment ι}
    (h : firstDeep Fs q ρ = none) (i : Fin M) (x : ι → Bool) : (Fs i).pathLength ρ x < q := by
  have hn := List.find?_eq_none.mp h i (List.mem_finRange i)
  have hnot : ¬ ∃ y, q ≤ (Fs i).pathLength ρ y := by simpa using hn
  exact Nat.lt_of_not_le fun hle => hnot ⟨x, hle⟩

/-- Chosen witness input `x₀` when `firstDeep Fs q ρ = some i`. -/
private noncomputable def deepWitness {ι : Type*} [Fintype ι] [DecidableEq ι] {M : ℕ}
    (Fs : Fin M → DNF ι) (q : ℕ) (ρ : PartialAssignment ι) {i : Fin M}
    (h : firstDeep Fs q ρ = some i) : ι → Bool :=
  Classical.choose (exists_pathLength_of_firstDeep_eq_some h)

private theorem deepWitness_spec {ι : Type*} [Fintype ι] [DecidableEq ι] {M : ℕ}
    (Fs : Fin M → DNF ι) (q : ℕ) (ρ : PartialAssignment ι) {i : Fin M}
    (h : firstDeep Fs q ρ = some i) :
    q ≤ (Fs i).pathLength ρ (deepWitness Fs q ρ h) :=
  Classical.choose_spec (exists_pathLength_of_firstDeep_eq_some h)

/-- Canonical common decision tree for a family `Fs : Fin M → DNF ι`: repeatedly finds the first
deep formula `i`, queries `fullStages (Fs i) q ρ x₀`, and recurses on every branch. -/
noncomputable def commonTree {ι : Type*} [Fintype ι] [DecidableEq ι] {M : ℕ}
    (Fs : Fin M → DNF ι) (q : ℕ) (ρ : PartialAssignment ι) :
    DecisionTree ι (PartialAssignment ι) :=
  match h : firstDeep Fs q ρ with
  | none => .leaf ρ
  | some i =>
    let x₀ := deepWitness Fs q ρ h
    let V := fullStages (Fs i) q ρ x₀
    graftAssign V (fun ρ' =>
      if _ : #ρ'.free < #ρ.free then commonTree Fs q ρ' else .leaf ρ') ρ
termination_by #ρ.free
decreasing_by assumption

/-- Number of queries made by `commonTree Fs q ρ` along input `x`. -/
noncomputable def commonPathLength {ι : Type*} [Fintype ι] [DecidableEq ι] {M : ℕ}
    (Fs : Fin M → DNF ι) (q : ℕ) (hq : 1 ≤ q) (ρ : PartialAssignment ι) (x : ι → Bool) : ℕ :=
  match h : firstDeep Fs q ρ with
  | none => 0
  | some i =>
    let x₀ := deepWitness Fs q ρ h
    let V := fullStages (Fs i) q ρ x₀
    have := card_free_assign_fullStages_lt (Fs i) hq (deepWitness_spec Fs q ρ h) x
    V.length + commonPathLength Fs q hq (ρ.assign V.toFinset x) x
termination_by #ρ.free
decreasing_by exact this

private theorem commonTree_of_none {ι : Type*} [Fintype ι] [DecidableEq ι] {M : ℕ}
    {Fs : Fin M → DNF ι} {q : ℕ} {ρ : PartialAssignment ι}
    (h : firstDeep Fs q ρ = none) : commonTree Fs q ρ = .leaf ρ := by
  rw [commonTree]; split <;> simp_all

private theorem commonTree_of_some {ι : Type*} [Fintype ι] [DecidableEq ι] {M : ℕ}
    {Fs : Fin M → DNF ι} {q : ℕ} {ρ : PartialAssignment ι} {i : Fin M}
    (h : firstDeep Fs q ρ = some i) :
    commonTree Fs q ρ =
      graftAssign (fullStages (Fs i) q ρ (deepWitness Fs q ρ h))
        (fun ρ' => if #ρ'.free < #ρ.free then commonTree Fs q ρ' else .leaf ρ') ρ := by
  rw [commonTree]
  generalize_proofs
  split
  · rename_i hn; exact False.elim (Option.some_ne_none _ (h.symm.trans hn))
  · rename_i i' hi'
    have hii : i' = i := Option.some.inj (hi'.symm.trans h)
    subst hii
    rfl

private theorem commonPathLength_of_none {ι : Type*} [Fintype ι] [DecidableEq ι] {M : ℕ}
    {Fs : Fin M → DNF ι} {q : ℕ} {hq : 1 ≤ q} {ρ : PartialAssignment ι}
    (h : firstDeep Fs q ρ = none) (x : ι → Bool) : commonPathLength Fs q hq ρ x = 0 := by
  rw [commonPathLength]; split <;> simp_all

private theorem commonPathLength_of_some {ι : Type*} [Fintype ι] [DecidableEq ι] {M : ℕ}
    {Fs : Fin M → DNF ι} {q : ℕ} {hq : 1 ≤ q} {ρ : PartialAssignment ι} {i : Fin M}
    (h : firstDeep Fs q ρ = some i) (x : ι → Bool) :
    commonPathLength Fs q hq ρ x =
      (fullStages (Fs i) q ρ (deepWitness Fs q ρ h)).length +
        commonPathLength Fs q hq
          (ρ.assign (fullStages (Fs i) q ρ (deepWitness Fs q ρ h)).toFinset x) x := by
  rw [commonPathLength]
  split
  · rename_i hn; exact False.elim (Option.some_ne_none _ (h.symm.trans hn))
  · rename_i i' hi'
    have hii : i' = i := Option.some.inj (hi'.symm.trans h)
    subst hii
    rfl

private theorem commonPathLength_congr {ι : Type*} [Fintype ι] [DecidableEq ι] {M : ℕ}
    {Fs : Fin M → DNF ι} {q : ℕ} {hq : 1 ≤ q} {ρ : PartialAssignment ι} {x y : ι → Bool}
    (hxy : ∀ j ∈ ρ.free, x j = y j) :
    commonPathLength Fs q hq ρ x = commonPathLength Fs q hq ρ y := by
  cases h : firstDeep Fs q ρ with
  | none => rw [commonPathLength_of_none h, commonPathLength_of_none h]
  | some i =>
    set V := fullStages (Fs i) q ρ (deepWitness Fs q ρ h)
    have hVsub := toFinset_fullStages_subset_free (Fs i) q ρ (deepWitness Fs q ρ h)
    have hass : ρ.assign V.toFinset x = ρ.assign V.toFinset y := by
      funext j
      by_cases hj : j ∈ V.toFinset
      · simp [hj, hxy j (hVsub hj)]
      · simp [hj]
    rw [commonPathLength_of_some h, commonPathLength_of_some h, hass]
    congr 1
    exact commonPathLength_congr fun j hj => by
      rw [PartialAssignment.free_assign, Finset.mem_sdiff] at hj
      exact hxy j hj.1
termination_by #ρ.free
decreasing_by exact card_free_assign_fullStages_lt (Fs i) hq (deepWitness_spec Fs q ρ h) y

/-- `commonTree` is a valid `IsPathTree` starting from `ρ`. -/
theorem isPathTree_commonTree {ι : Type*} [Fintype ι] [DecidableEq ι] {M : ℕ}
    {Fs : Fin M → DNF ι} (hnd : ∀ i, ∀ t ∈ Fs i, (t.map Prod.fst).Nodup)
    (q : ℕ) (hq : 1 ≤ q) (ρ : PartialAssignment ι) :
    IsPathTree ρ (commonTree Fs q ρ) := by
  cases h : firstDeep Fs q ρ with
  | none => rw [commonTree_of_none h]; exact IsPathTree.leaf ρ
  | some i =>
    rw [commonTree_of_some h]
    set V := fullStages (Fs i) q ρ (deepWitness Fs q ρ h)
    refine isPathTree_graftAssign V (nodup_fullStages (hnd i) _ _ _) _ ρ
      (toFinset_fullStages_subset_free _ _ _ _) fun x => ?_
    have hlt := card_free_assign_fullStages_lt (Fs i) hq (deepWitness_spec Fs q ρ h) x
    rw [ite_eq_left hlt]
    exact isPathTree_commonTree hnd q hq (ρ.assign V.toFinset x)
termination_by #ρ.free
decreasing_by exact hlt

/-- Every leaf `π` of `commonTree Fs q ρ` makes every `Fs i` have decision tree complexity
strictly less than `q`. -/
theorem complexity_lt_of_memLeaf_commonTree {ι : Type*} [Fintype ι] [DecidableEq ι] {M : ℕ}
    {Fs : Fin M → DNF ι} (hnd : ∀ i, ∀ t ∈ Fs i, (t.map Prod.fst).Nodup)
    (q : ℕ) (hq : 1 ≤ q) (ρ : PartialAssignment ι) {π : PartialAssignment ι}
    (hπ : MemLeaf π (commonTree Fs q ρ)) (i : Fin M) :
    DecisionTree.complexity (fun x => DNF.eval (π.fill x) (Fs i)) < q := by
  cases h : firstDeep Fs q ρ with
  | none =>
    rw [commonTree_of_none h] at hπ
    have hEq : π = ρ := (memLeaf_leaf π ρ).mp hπ
    subst hEq
    exact DNF.complexity_lt_of_forall_pathLength_lt
      (forall_pathLength_lt_of_firstDeep_eq_none h i)
  | some j =>
    rw [commonTree_of_some h] at hπ
    set V := fullStages (Fs j) q ρ (deepWitness Fs q ρ h)
    rw [memLeaf_graftAssign_iff V (nodup_fullStages (hnd j) _ _ _)] at hπ
    obtain ⟨x, hx⟩ := hπ
    have hlt := card_free_assign_fullStages_lt (Fs j) hq (deepWitness_spec Fs q ρ h) x
    rw [ite_eq_left hlt] at hx
    exact complexity_lt_of_memLeaf_commonTree hnd q hq (ρ.assign V.toFinset x) hx i
termination_by #ρ.free
decreasing_by exact hlt

/-- The depth of `commonTree Fs q ρ` is at most the maximum `commonPathLength` over inputs. -/
theorem depth_commonTree_le {ι : Type*} [Fintype ι] [DecidableEq ι] {M : ℕ}
    (Fs : Fin M → DNF ι) (q : ℕ) (hq : 1 ≤ q) (ρ : PartialAssignment ι) :
    (commonTree Fs q ρ).depth ≤ Finset.univ.sup (commonPathLength Fs q hq ρ) := by
  cases h : firstDeep Fs q ρ with
  | none => simp [commonTree_of_none h]
  | some i =>
    rw [commonTree_of_some h]
    set V := fullStages (Fs i) q ρ (deepWitness Fs q ρ h)
    have hV : V.length ≤ Finset.univ.sup (commonPathLength Fs q hq ρ) :=
      Finset.le_sup_of_le (Finset.mem_univ fun _ => false)
        ((commonPathLength_of_some h _).symm ▸ Nat.le_add_right _ _)
    refine (depth_graftAssign_le V _ ρ
      (d := Finset.univ.sup (commonPathLength Fs q hq ρ) - V.length) fun a => ?_).trans
      (by omega)
    have hlt := card_free_assign_fullStages_lt (Fs i) hq (deepWitness_spec Fs q ρ h) a
    rw [ite_eq_left hlt]
    refine (depth_commonTree_le Fs q hq (ρ.assign V.toFinset a)).trans ?_
    obtain ⟨y, -, hy⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
      (commonPathLength Fs q hq (ρ.assign V.toFinset a))
    rw [hy]
    let x : ι → Bool := fun j => if j ∈ V then a j else y j
    have hxa : ρ.assign V.toFinset x = ρ.assign V.toFinset a := by
      funext j; by_cases hj : j ∈ V <;> simp [x, hj]
    have hpath : commonPathLength Fs q hq ρ x =
        V.length + commonPathLength Fs q hq (ρ.assign V.toFinset a) y := by
      rw [commonPathLength_of_some h, hxa]
      congr 1
      refine commonPathLength_congr fun j hj => ?_
      rw [PartialAssignment.free_assign, Finset.mem_sdiff] at hj
      have hjV : j ∉ V := fun hv => hj.2 (List.mem_toFinset.mpr hv)
      simp [x, hjV]
    have hsup := Finset.le_sup (f := commonPathLength Fs q hq ρ) (Finset.mem_univ x)
    omega
termination_by #ρ.free
decreasing_by exact hlt

/-- If `(commonTree Fs q ρ).depth ≥ t`, then some input `x` has
`commonPathLength Fs q hq ρ x ≥ t`. -/
theorem exists_commonPathLength_ge_of_le_depth {ι : Type*} [Fintype ι] [DecidableEq ι] {M : ℕ}
    (Fs : Fin M → DNF ι) (q : ℕ) (hq : 1 ≤ q) (ρ : PartialAssignment ι) {t : ℕ}
    (ht : t ≤ (commonTree Fs q ρ).depth) :
    ∃ x : ι → Bool, t ≤ commonPathLength Fs q hq ρ x := by
  by_contra h
  push Not at h
  rcases eq_or_ne t 0 with rfl | ht0
  · exact absurd (h (fun _ => false)) (Nat.not_lt_zero _)
  have hsup : Finset.univ.sup (commonPathLength Fs q hq ρ) < t :=
    (Finset.sup_lt_iff (Nat.pos_of_ne_zero ht0)).mpr fun x _ => h x
  exact absurd (ht.trans (depth_commonTree_le Fs q hq ρ)) (not_le.mpr hsup)

/-! #### Razborov Multi-Switching encoder and decoder -/

/-- Code symbol for Multi-Switching: `(posInTerm, x0Bit, xBit, stageEnd, chunkEnd)`. -/
abbrev MultiCodeSym := ℕ × Bool × Bool × Bool × Bool

/-- Encode one stage `W` of a term `t` in Multi-Switching. -/
private def stageCodeMulti {ι : Type*} [DecidableEq ι] (t : Term ι) (x₀ x : ι → Bool)
    (isLastStage : Bool) : List ι → List MultiCodeSym
  | [] => []
  | v :: W =>
    ((t.map Prod.fst).idxOf v, x₀ v, x v, W.isEmpty, W.isEmpty && isLastStage) ::
      stageCodeMulti t x₀ x isLastStage W

private theorem length_stageCodeMulti {ι : Type*} [DecidableEq ι] (t : Term ι) (x₀ x : ι → Bool)
    (isLast : Bool) (W : List ι) : (stageCodeMulti t x₀ x isLast W).length = W.length := by
  induction W <;> simp_all [stageCodeMulti]

private theorem fst_lt_of_mem_stageCodeMulti {ι : Type*} [DecidableEq ι] {t : Term ι}
    {x₀ x : ι → Bool} {isLast : Bool} {W : List ι} (hW : ∀ v ∈ W, v ∈ t.map Prod.fst)
    {e : MultiCodeSym} (he : e ∈ stageCodeMulti t x₀ x isLast W) : e.1 < t.length := by
  induction W with
  | nil => simp [stageCodeMulti] at he
  | cons v W ih =>
    rcases List.mem_cons.mp he with rfl | he
    · simpa using List.idxOf_lt_length_iff.mpr (hW v List.mem_cons_self)
    · exact ih (fun w hw => hW w (List.mem_cons_of_mem _ hw)) he

/-- Encode all full stages of `fullStages F s ρ x₀` on top of a base restriction `θ_base`. -/
private def encodeFullStages {ι : Type*} [Fintype ι] [DecidableEq ι] (F : DNF ι) (s : ℕ)
    (ρ : PartialAssignment ι) (x₀ x : ι → Bool) (θ_base : PartialAssignment ι) :
    PartialAssignment ι × List MultiCodeSym :=
  if s = 0 then (θ_base, [])
  else if h : F.queried ρ = [] then (θ_base, [])
  else
    have := DNF.card_free_assign_lt h x₀
    let W := F.queried ρ
    let t := (F.firstTerm ρ).getD []
    let ρ' := ρ.assign W.toFinset x₀
    let isLast := decide (s ≤ W.length ∨ F.queried ρ' = [])
    let recRes := encodeFullStages F (s - W.length) ρ' x₀ x θ_base
    (recRes.1.assign W.toFinset t.satisfying,
      stageCodeMulti t x₀ x isLast W ++ recRes.2)
termination_by #ρ.free
decreasing_by exact this

/-- Lift a single-DNF Razborov code (for the final truncated chunk) into `MultiCodeSym` with
`chunkEnd = false`. -/
private def liftFinalCode (c : List (ℕ × Bool × Bool)) : List MultiCodeSym :=
  c.map fun ⟨j, b, e⟩ => (j, b, false, e, false)

/-- Multi-Switching encoder: encodes `(t, ρ, x)` into `(θ, idxs, code)`. -/
private noncomputable def multiEncode {ι : Type*} [Fintype ι] [DecidableEq ι] {M : ℕ}
    (Fs : Fin M → DNF ι) (q : ℕ) (hq : 1 ≤ q) (t : ℕ) (ρ : PartialAssignment ι) (x : ι → Bool) :
    PartialAssignment ι × List (Fin M) × List MultiCodeSym :=
  if t = 0 then (ρ, [], [])
  else
    match h : firstDeep Fs q ρ with
    | none => (ρ, [], [])
    | some i =>
      let x₀ := deepWitness Fs q ρ h
      let V := fullStages (Fs i) q ρ x₀
      if t ≤ V.length then
        let res := (Fs i).encode t ρ x₀
        (res.1, [i], liftFinalCode res.2)
      else
        have := card_free_assign_fullStages_lt (Fs i) hq (deepWitness_spec Fs q ρ h) x
        let recRes := multiEncode Fs q hq (t - V.length) (ρ.assign V.toFinset x) x
        let chunk := encodeFullStages (Fs i) q ρ x₀ x recRes.1
        (chunk.1, i :: recRes.2.1, chunk.2 ++ recRes.2.2)
termination_by #ρ.free
decreasing_by exact this

/-- Multi-Switching decoder replaying chunks and overwriting each completed chunk's variables with
`x` to restore `θ_rest` identically before recursing and unassigning the chunk variables. -/
private def multiDecodeAux {ι : Type*} [DecidableEq ι] {M : ℕ} (Fs : Fin M → DNF ι) :
    Option (Fin M) → Option (Term ι) → PartialAssignment ι → List (ι × Bool) →
      List (Fin M) → List MultiCodeSym → PartialAssignment ι
  | _, _, θ, Vacc, _, [] => θ.unassign (Vacc.map Prod.fst).toFinset
  | curIdx, curTerm, θ, Vacc, idxs, (j, b₀, b_x, stageEnd, chunkEnd) :: rest =>
    match curIdx, idxs with
    | none, [] => θ
    | none, i :: idxs' =>
      let t := curTerm.getD (((Fs i).firstTerm θ).getD [])
      match (t.map Prod.fst)[j]? with
      | none => θ
      | some v =>
        let θ₁ := Function.update θ v (some b₀)
        let Vacc₁ := (v, b_x) :: Vacc
        if chunkEnd then
          let θ₂ := Vacc₁.foldl
            (fun (acc : PartialAssignment ι) (p : ι × Bool) => Function.update acc p.1 (some p.2))
            θ₁
          (multiDecodeAux Fs none none θ₂ [] idxs' rest).unassign (Vacc₁.map Prod.fst).toFinset
        else
          multiDecodeAux Fs (some i) (if stageEnd then none else some t) θ₁ Vacc₁ idxs' rest
    | some i, idxs' =>
      let t := curTerm.getD (((Fs i).firstTerm θ).getD [])
      match (t.map Prod.fst)[j]? with
      | none => θ
      | some v =>
        let θ₁ := Function.update θ v (some b₀)
        let Vacc₁ := (v, b_x) :: Vacc
        if chunkEnd then
          let θ₂ := Vacc₁.foldl
            (fun (acc : PartialAssignment ι) (p : ι × Bool) => Function.update acc p.1 (some p.2))
            θ₁
          (multiDecodeAux Fs none none θ₂ [] idxs' rest).unassign (Vacc₁.map Prod.fst).toFinset
        else
          multiDecodeAux Fs (some i) (if stageEnd then none else some t) θ₁ Vacc₁ idxs' rest

/-- Top-level Multi-Switching decoder. -/
private def multiDecode {ι : Type*} [DecidableEq ι] {M : ℕ} (Fs : Fin M → DNF ι)
    (θ : PartialAssignment ι) (idxs : List (Fin M)) (code : List MultiCodeSym) :
    PartialAssignment ι :=
  multiDecodeAux Fs none none θ [] idxs code

private theorem foldl_update_eq_assign {ι : Type*} [DecidableEq ι] (L : List (ι × Bool))
    (x : ι → Bool) (hLx : ∀ p ∈ L, p.2 = x p.1) (θ : PartialAssignment ι) :
    L.foldl (fun (acc : PartialAssignment ι) (p : ι × Bool) => Function.update acc p.1 (some p.2))
        θ =
      θ.assign (L.map Prod.fst).toFinset x := by
  induction L generalizing θ with
  | nil => funext a; simp
  | cons p L ih =>
    simp only [List.foldl_cons]
    rw [ih (fun q hq => hLx q (List.mem_cons_of_mem _ hq))]
    have hp : p.2 = x p.1 := hLx p List.mem_cons_self
    funext a
    by_cases ha : a ∈ L.map Prod.fst
    · simp [ha]
    · by_cases hap : a = p.1
      · subst hap; simp [ha, hp]
      · simp [ha, hap]

/-- Helper: `encodeFullStages` only modifies coordinates in `fullStages`. -/
private theorem encodeFullStages_eq_outside {ι : Type*} [Fintype ι] [DecidableEq ι]
    (F : DNF ι) (s : ℕ) (ρ : PartialAssignment ι) (x₀ x : ι → Bool)
    (θ_base : PartialAssignment ι) {v : ι} (hv : v ∉ fullStages F s ρ x₀) :
    (encodeFullStages F s ρ x₀ x θ_base).1 v = θ_base v := by
  by_cases hs : s = 0
  · subst hs; simp [encodeFullStages]
  by_cases hq : F.queried ρ = []
  · rw [encodeFullStages, ite_eq_right hs, dite_eq_left hq]
  rw [fullStages_of_pos F hs hq, List.mem_append, not_or] at hv
  rw [encodeFullStages, ite_eq_right hs, dite_eq_right hq]
  dsimp only
  rw [PartialAssignment.assign_of_notMem (by simpa using hv.1)]
  exact encodeFullStages_eq_outside F _ _ x₀ x θ_base hv.2
termination_by #ρ.free
decreasing_by exact DNF.card_free_assign_lt hq x₀

/-- Helper: assigning coordinates disjoint from `fullStages` commutes with `encodeFullStages`. -/
private theorem encodeFullStages_assign_disjoint {ι : Type*} [Fintype ι] [DecidableEq ι]
    (F : DNF ι) (s : ℕ) (ρ : PartialAssignment ι) (x₀ x : ι → Bool)
    (θ_base : PartialAssignment ι) (S : Finset ι) (a : ι → Bool)
    (hdisj : Disjoint S (fullStages F s ρ x₀).toFinset) :
    (encodeFullStages F s ρ x₀ x (θ_base.assign S a)).1 =
      (encodeFullStages F s ρ x₀ x θ_base).1.assign S a := by
  by_cases hs : s = 0
  · subst hs; simp [encodeFullStages]
  by_cases hq : F.queried ρ = []
  · conv_lhs => rw [encodeFullStages]
    conv_rhs => rw [encodeFullStages]
    simp only [hs, ↓reduceIte, hq, ↓reduceDIte]
  rw [fullStages_of_pos F hs hq, List.toFinset_append, Finset.disjoint_union_right] at hdisj
  conv_lhs => rw [encodeFullStages]
  conv_rhs => rw [encodeFullStages]
  simp only [hs, ↓reduceIte, hq, ↓reduceDIte]
  rw [encodeFullStages_assign_disjoint F _ _ x₀ x θ_base S a hdisj.2]
  funext j
  by_cases hjW : j ∈ (F.queried ρ).toFinset
  · have hjS : j ∉ S := Finset.disjoint_right.mp hdisj.1 hjW
    simp [hjW, hjS]
  · by_cases hjS : j ∈ S <;> simp [hjW, hjS]
termination_by #ρ.free
decreasing_by exact DNF.card_free_assign_lt hq x₀

/-- Helper: the code produced by `encodeFullStages` does not depend on `θ_base`. -/
private theorem encodeFullStages_snd_indep {ι : Type*} [Fintype ι] [DecidableEq ι]
    (F : DNF ι) (s : ℕ) (ρ : PartialAssignment ι) (x₀ x : ι → Bool)
    (θ₁ θ₂ : PartialAssignment ι) :
    (encodeFullStages F s ρ x₀ x θ₁).2 = (encodeFullStages F s ρ x₀ x θ₂).2 := by
  by_cases hs : s = 0
  · subst hs; simp [encodeFullStages]
  by_cases hq : F.queried ρ = []
  · conv_lhs => rw [encodeFullStages]
    conv_rhs => rw [encodeFullStages]
    simp only [hs, ↓reduceIte, hq, ↓reduceDIte]
  conv_lhs => rw [encodeFullStages]
  conv_rhs => rw [encodeFullStages]
  simp only [hs, ↓reduceIte, hq, ↓reduceDIte]
  congr 1
  exact encodeFullStages_snd_indep F _ _ x₀ x θ₁ θ₂
termination_by #ρ.free
decreasing_by exact DNF.card_free_assign_lt hq x₀

/-- Helper: `firstTerm` is preserved when all free variables of the first term are satisfied. -/
private theorem firstTerm_eq_of_assign_satisfying {ι : Type*} [DecidableEq ι]
    {F : DNF ι} (hnd : ∀ t ∈ F, (t.map Prod.fst).Nodup)
    {ρ θ : PartialAssignment ι} {t : Term ι} (ht : F.firstTerm ρ = some t)
    (hext : ∀ u ∉ (F.queried ρ).toFinset, ∀ b, ρ u = some b → θ u = some b) :
    F.firstTerm (θ.assign (F.queried ρ).toFinset t.satisfying) = some t := by
  have hext' : (θ.assign (F.queried ρ).toFinset t.satisfying).Extends ρ := by
    intro u b hu
    have huW : u ∉ (F.queried ρ).toFinset := fun h => by
      simp [DNF.free_of_mem_queried (List.mem_toFinset.mp h)] at hu
    rw [PartialAssignment.assign_of_notMem huW]
    exact hext u huW b hu
  have hnotFals : ¬ t.FalsifiedBy (θ.assign (F.queried ρ).toFinset t.satisfying) := by
    rintro ⟨l, hl, hfl⟩
    have hsat : t.satisfying l.1 = l.2 := by
      have htnd := hnd t (List.mem_of_find?_eq_some ht)
      clear ht hext hext' hfl
      induction t with
      | nil => simp at hl
      | cons a t ih =>
        obtain ⟨w, c⟩ := a
        obtain ⟨hat, htnd'⟩ := List.nodup_cons.mp htnd
        rcases List.mem_cons.mp hl with rfl | hl'
        · simp [Term.satisfying]
        · simpa [Term.satisfying, List.lookup_cons, beq_eq_false_iff_ne.mpr fun h =>
            hat (List.mem_map.mpr ⟨l, hl', h⟩)] using ih hl' htnd'
    cases hρl : ρ l.1 with
    | none =>
      have hlW : l.1 ∈ (F.queried ρ).toFinset := by
        rw [List.mem_toFinset, DNF.queried, ht]
        simp only [Option.map_some, Option.getD_some, Term.mem_freeVars]
        exact ⟨l.2, hl, hρl⟩
      simp [hlW, hsat] at hfl
    | some c =>
      have hnotF : ¬ t.FalsifiedBy ρ := by simpa using List.find?_some ht
      have hθl := hext' l.1 c hρl
      rw [hfl] at hθl
      have hcl : c = !l.2 := Option.some.inj hθl.symm
      exact hnotF ⟨l, hl, hcl ▸ hρl⟩
  rw [DNF.firstTerm, List.find?_eq_some_iff_append] at ht ⊢
  obtain ⟨-, as, bs, rfl, has⟩ := ht
  refine ⟨by simp [hnotFals], as, bs, rfl, fun a ha => ?_⟩
  have haρ : a.FalsifiedBy ρ := by simpa using has a ha
  simpa using haρ.mono hext'

/-- Replaying one stage of `stageCodeMulti` inside `multiDecodeAux`. -/
private theorem multiDecodeAux_stageCodeMulti {ι : Type*} [DecidableEq ι] {M : ℕ}
    (Fs : Fin M → DNF ι) (i : Fin M) {t : Term ι} {W : List ι}
    (hW : ∀ v ∈ W, v ∈ t.map Prod.fst) (hne : W ≠ []) (x₀ x : ι → Bool)
    (isLast : Bool) (θ : PartialAssignment ι) (Vacc : List (ι × Bool))
    (hVacc : ∀ p ∈ Vacc, p.2 = x p.1) (idxs : List (Fin M))
    (rest : List MultiCodeSym) :
    multiDecodeAux Fs (some i) (some t) θ Vacc idxs (stageCodeMulti t x₀ x isLast W ++ rest) =
      if isLast then
        (multiDecodeAux Fs none none
          ((θ.assign W.toFinset x₀).assign ((Vacc.map Prod.fst).toFinset ∪ W.toFinset) x)
          [] idxs rest).unassign ((Vacc.map Prod.fst).toFinset ∪ W.toFinset)
      else
        multiDecodeAux Fs (some i) none (θ.assign W.toFinset x₀)
          (W.reverse.map (fun v => (v, x v)) ++ Vacc) idxs rest := by
  induction W generalizing θ Vacc with
  | nil => exact absurd rfl hne
  | cons v W ih =>
    have hv := List.getElem?_idxOf (hW v List.mem_cons_self)
    simp only [stageCodeMulti, List.cons_append, multiDecodeAux, Option.getD_some, hv]
    have hass (W : List ι) :
        PartialAssignment.assign (Function.update θ v (some (x₀ v))) W.toFinset x₀ =
          θ.assign (v :: W).toFinset x₀ := by
      funext a
      by_cases ha : a ∈ W
      · simp [ha]
      · by_cases hav : a = v
        · subst hav; simp [ha]
        · simp [ha, hav]
    cases W with
    | nil =>
      simp only [List.isEmpty_nil, Bool.true_and, List.nil_append, stageCodeMulti,
        List.toFinset_cons, List.toFinset_nil, insert_empty_eq]
      cases isLast
      · simp only [Bool.false_eq_true, ↓reduceIte, List.reverse_cons, List.reverse_nil,
          List.nil_append, List.map_cons, List.map_nil, List.singleton_append]
        have h1 : Function.update θ v (some (x₀ v)) = θ.assign {v} x₀ := by
          funext a; by_cases ha : a = v <;> simp [ha]
        rw [h1]
      · simp only [↓reduceIte]
        have hfold := foldl_update_eq_assign ((v, x v) :: Vacc) x
          (fun p hp => by
            rcases List.mem_cons.mp hp with rfl | hp'
            · rfl
            · exact hVacc p hp')
          (Function.update θ v (some (x₀ v)))
        rw [hfold]
        have h1 : Function.update θ v (some (x₀ v)) = θ.assign {v} x₀ := by
          funext a; by_cases ha : a = v <;> simp [ha]
        have h2 : (((v, x v) :: Vacc).map Prod.fst).toFinset =
            (Vacc.map Prod.fst).toFinset ∪ {v} := by
          simp [Finset.union_singleton]
        rw [h1, h2]
    | cons w W =>
      simp only [List.isEmpty_cons, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
      have hVacc' : ∀ p ∈ (v, x v) :: Vacc, p.2 = x p.1 := fun p hp => by
        rcases List.mem_cons.mp hp with rfl | hp'
        · rfl
        · exact hVacc p hp'
      rw [ih (fun u hu => hW u (List.mem_cons_of_mem _ hu)) (List.cons_ne_nil _ _)
        (Function.update θ v (some (x₀ v))) ((v, x v) :: Vacc) hVacc']
      rw [hass (w :: W)]
      cases isLast
      · simp only [Bool.false_eq_true, ↓reduceIte]
        congr 1
        rw [List.reverse_cons (a := v), List.map_append, List.map_cons, List.map_nil,
          List.append_assoc, List.singleton_append]
      · simp only [↓reduceIte]
        have hset : (((v, x v) :: Vacc).map Prod.fst).toFinset ∪ (w :: W).toFinset =
            (Vacc.map Prod.fst).toFinset ∪ (v :: w :: W).toFinset := by
          ext a
          simp only [List.map_cons, List.toFinset_cons, Finset.mem_union, Finset.mem_insert]
          tauto
        rw [hset]

/-- Decoding a full chunk encoded by `encodeFullStages` restores `θ_base.assign V.toFinset x`
and unassigns `V.toFinset` upon return. -/
private theorem multiDecodeAux_encodeFullStages {ι : Type*} [Fintype ι] [DecidableEq ι] {M : ℕ}
    (Fs : Fin M → DNF ι) (i : Fin M) (hnd : ∀ t ∈ Fs i, (t.map Prod.fst).Nodup)
    {s : ℕ} (hs1 : 1 ≤ s) {ρ : PartialAssignment ι} {x₀ x : ι → Bool}
    (hs : s ≤ (Fs i).pathLength ρ x₀) (θ_base : PartialAssignment ι)
    (hext : ∀ u ∉ (fullStages (Fs i) s ρ x₀).toFinset, ∀ b, ρ u = some b → θ_base u = some b)
    (Vacc : List (ι × Bool)) (hVacc : ∀ p ∈ Vacc, p.2 = x p.1)
    (idxs : List (Fin M)) (rest : List MultiCodeSym) :
    multiDecodeAux Fs (some i) none (encodeFullStages (Fs i) s ρ x₀ x θ_base).1 Vacc idxs
      ((encodeFullStages (Fs i) s ρ x₀ x θ_base).2 ++ rest) =
      (multiDecodeAux Fs none none
        (θ_base.assign ((Vacc.map Prod.fst).toFinset ∪ (fullStages (Fs i) s ρ x₀).toFinset) x)
        [] idxs rest).unassign
          ((Vacc.map Prod.fst).toFinset ∪ (fullStages (Fs i) s ρ x₀).toFinset) := by
  have hs0 : s ≠ 0 := by omega
  have hq : (Fs i).queried ρ ≠ [] := by
    intro hnil; rw [DNF.pathLength_of_queried_eq_nil hnil] at hs; omega
  obtain ⟨t, ht⟩ : ∃ t, (Fs i).firstTerm ρ = some t := by
    cases hf : (Fs i).firstTerm ρ with
    | none => simp [DNF.queried, hf] at hq
    | some t => exact ⟨t, rfl⟩
  set W := (Fs i).queried ρ
  set ρ' := ρ.assign W.toFinset x₀
  have hWsub : ∀ v ∈ W, v ∈ t.map Prod.fst := fun v hv => by
    dsimp only [W] at hv
    rw [DNF.queried, ht] at hv
    simp only [Option.map_some, Option.getD_some, Term.mem_freeVars] at hv
    obtain ⟨b, hb, -⟩ := hv
    exact List.mem_map.mpr ⟨(v, b), hb, rfl⟩
  rw [encodeFullStages, ite_eq_right hs0, dite_eq_right hq]
  dsimp only
  rw [ht, Option.getD_some, List.append_assoc]
  set recRes := encodeFullStages (Fs i) (s - W.length) ρ' x₀ x θ_base
  have hft : (Fs i).firstTerm (recRes.1.assign W.toFinset t.satisfying) = some t := by
    refine firstTerm_eq_of_assign_satisfying hnd ht fun u huW b hρu => ?_
    have hu_not_full : u ∉ fullStages (Fs i) s ρ x₀ := by
      intro hu
      exact absurd (PartialAssignment.mem_free.mp
        (toFinset_fullStages_subset_free _ _ _ _ (List.mem_toFinset.mpr hu))) (by simp [hρu])
    have hu_not_rest : u ∉ fullStages (Fs i) (s - W.length) ρ' x₀ := by
      rw [fullStages_of_pos (Fs i) hs0 hq, List.mem_append] at hu_not_full
      exact fun h => hu_not_full (Or.inr h)
    rw [encodeFullStages_eq_outside _ _ _ _ _ _ hu_not_rest]
    exact hext u (by simpa using hu_not_full) b hρu
  have hne_code : stageCodeMulti t x₀ x (decide (s ≤ W.length ∨ (Fs i).queried ρ' = [])) W ++
      (recRes.2 ++ rest) ≠ [] := by
    intro hemp
    have hlen := congrArg List.length hemp
    simp only [List.length_append, length_stageCodeMulti, List.length_nil] at hlen
    exact hq (List.eq_nil_of_length_eq_zero (by omega))
  obtain ⟨sym, tail, hcons⟩ := List.exists_cons_of_ne_nil hne_code
  have hnone_to_some :
      multiDecodeAux Fs (some i) none (recRes.1.assign W.toFinset t.satisfying) Vacc idxs
        (stageCodeMulti t x₀ x (decide (s ≤ W.length ∨ (Fs i).queried ρ' = [])) W ++
          (recRes.2 ++ rest)) =
      multiDecodeAux Fs (some i) (some t) (recRes.1.assign W.toFinset t.satisfying) Vacc idxs
        (stageCodeMulti t x₀ x (decide (s ≤ W.length ∨ (Fs i).queried ρ' = [])) W ++
          (recRes.2 ++ rest)) := by
    rw [hcons]
    rcases sym with ⟨j, b₀, b_x, se, ce⟩
    dsimp only [multiDecodeAux]
    rw [hft]
    rfl
  rw [hnone_to_some, multiDecodeAux_stageCodeMulti Fs i hWsub hq x₀ x _ _ Vacc hVacc idxs]
  rw [PartialAssignment.assign_assign]
  by_cases hlast : s ≤ W.length ∨ (Fs i).queried ρ' = []
  · simp only [hlast, decide_true, ↓reduceIte]
    have hrest_nil : fullStages (Fs i) (s - W.length) ρ' x₀ = [] := by
      rcases hlast with hle | hnil
      · rw [Nat.sub_eq_zero_of_le hle, fullStages_zero]
      · by_cases hs' : s - W.length = 0
        · rw [hs', fullStages_zero]
        · rw [fullStages, ite_eq_right hs', dite_eq_left hnil]
    have hrec_eq : recRes = (θ_base, []) := by
      dsimp only [recRes]
      rcases hlast with hle | hnil
      · rw [Nat.sub_eq_zero_of_le hle, encodeFullStages, ite_eq_left rfl]
      · by_cases hs' : s - W.length = 0
        · rw [hs', encodeFullStages, ite_eq_left rfl]
        · rw [encodeFullStages, ite_eq_right hs', dite_eq_left hnil]
    rw [hrec_eq, List.nil_append, fullStages_of_pos (Fs i) hs0 hq, hrest_nil, List.append_nil]
    have hover : (θ_base.assign W.toFinset x₀).assign
        ((Vacc.map Prod.fst).toFinset ∪ W.toFinset) x =
        θ_base.assign ((Vacc.map Prod.fst).toFinset ∪ W.toFinset) x := by
      funext a
      by_cases ha : a ∈ (Vacc.map Prod.fst).toFinset ∪ W.toFinset
      · simp [ha]
      · have haW : a ∉ W.toFinset := fun h => ha (Finset.mem_union_right _ h)
        simp [ha, haW]
    rw [hover]
  · simp only [hlast, decide_false, Bool.false_eq_true, ↓reduceIte]
    push Not at hlast
    have hdisj : Disjoint W.toFinset (fullStages (Fs i) (s - W.length) ρ' x₀).toFinset := by
      refine Finset.disjoint_right.mpr fun u hu => ?_
      have huf := toFinset_fullStages_subset_free _ _ _ _ hu
      rw [PartialAssignment.free_assign, Finset.mem_sdiff] at huf
      exact huf.2
    have hcomm := encodeFullStages_assign_disjoint (Fs i) (s - W.length) ρ' x₀ x θ_base
      W.toFinset x₀ hdisj
    rw [← hcomm]
    have hs' : s - W.length ≤ (Fs i).pathLength ρ' x₀ := by
      have hp := DNF.pathLength_of_queried_ne_nil hq (x := x₀)
      change (Fs i).pathLength ρ x₀ = W.length + (Fs i).pathLength ρ' x₀ at hp
      omega
    have hext' : ∀ u ∉ (fullStages (Fs i) (s - W.length) ρ' x₀).toFinset, ∀ b,
        ρ' u = some b → (θ_base.assign W.toFinset x₀) u = some b := by
      intro u hu b hρ'u
      by_cases huW : u ∈ W.toFinset
      · simp only [ρ', PartialAssignment.assign_of_mem huW] at hρ'u
        simp [huW, hρ'u]
      · simp only [ρ', PartialAssignment.assign_of_notMem huW] at hρ'u
        rw [PartialAssignment.assign_of_notMem huW]
        have hu_full : u ∉ (fullStages (Fs i) s ρ x₀).toFinset := by
          rw [fullStages_of_pos (Fs i) hs0 hq, List.toFinset_append, Finset.mem_union]
          exact fun h => h.elim huW hu
        exact hext u hu_full b hρ'u
    have hVacc' : ∀ p ∈ W.reverse.map (fun v => (v, x v)) ++ Vacc, p.2 = x p.1 := by
      intro p hp
      rcases List.mem_append.mp hp with hpW | hpV
      · obtain ⟨v, _, rfl⟩ := List.mem_map.mp hpW; rfl
      · exact hVacc p hpV
    have hsnd : recRes.2 =
        (encodeFullStages (Fs i) (s - W.length) ρ' x₀ x (θ_base.assign W.toFinset x₀)).2 :=
      encodeFullStages_snd_indep (Fs i) (s - W.length) ρ' x₀ x θ_base (θ_base.assign W.toFinset x₀)
    rw [hsnd, multiDecodeAux_encodeFullStages Fs i hnd (by omega) hs'
      (θ_base.assign W.toFinset x₀) hext' _ hVacc' idxs rest]
    have hset1 : (((W.reverse.map fun v => (v, x v)) ++ Vacc).map Prod.fst).toFinset ∪
        (fullStages (Fs i) (s - W.length) ρ' x₀).toFinset =
        (Vacc.map Prod.fst).toFinset ∪ (fullStages (Fs i) s ρ x₀).toFinset := by
      rw [fullStages_of_pos (Fs i) hs0 hq, List.toFinset_append]
      ext a
      simp only [List.map_append, List.map_map, Function.comp_def, List.map_id',
        List.toFinset_append, List.toFinset_reverse, Finset.mem_union]
      tauto
    rw [hset1]
    congr 2
    funext a
    by_cases ha : a ∈ (Vacc.map Prod.fst).toFinset ∪ (fullStages (Fs i) s ρ x₀).toFinset
    · simp [ha]
    · have haW : a ∉ W.toFinset := fun hw => ha (Finset.mem_union_right _ (by
        rw [fullStages_of_pos (Fs i) hs0 hq, List.toFinset_append]
        exact Finset.mem_union_left _ hw))
      simp [ha, haW]
termination_by #ρ.free
decreasing_by exact DNF.card_free_assign_lt hq x₀

/-- Decoding a lifted single-DNF final code inside `multiDecodeAux` matches `DNF.decodeAux`. -/
private theorem multiDecodeAux_liftFinalCode {ι : Type*} [DecidableEq ι] {M : ℕ}
    (Fs : Fin M → DNF ι) (i : Fin M) (curTerm : Option (Term ι)) (θ : PartialAssignment ι)
    (Vacc : List (ι × Bool)) (idxs : List (Fin M)) (c : List (ℕ × Bool × Bool)) :
    multiDecodeAux Fs (some i) curTerm θ Vacc idxs (liftFinalCode c) =
      (Fs i).decodeAux curTerm θ (Vacc.map Prod.fst).toFinset c := by
  induction c generalizing curTerm θ Vacc with
  | nil => rfl
  | cons sym c ih =>
    rcases sym with ⟨j, b, e⟩
    simp only [liftFinalCode, List.map_cons, multiDecodeAux, DNF.decodeAux]
    cases (List.map Prod.fst (curTerm.getD (((Fs i).firstTerm θ).getD [])))[j]? with
    | none => rfl
    | some v =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      change multiDecodeAux Fs (some i) _ _ ((v, false) :: Vacc) idxs (liftFinalCode c) = _
      rw [ih]
      simp

/-- `DNF.encode` always returns an extension of `ρ`. -/
private theorem dnf_encode_extends {ι : Type*} [Fintype ι] [DecidableEq ι] (F : DNF ι)
    (s : ℕ) (ρ : PartialAssignment ι) (x₀ : ι → Bool) :
    (F.encode s ρ x₀).1.Extends ρ := by
  intro u b hu
  by_cases hq : F.queried ρ = []
  · rw [DNF.encode, dite_eq_left hq]; exact hu
  have huW : u ∉ (F.queried ρ).toFinset := fun hmem => by
    simp [DNF.free_of_mem_queried (List.mem_toFinset.mp hmem)] at hu
  rw [DNF.encode, dite_eq_right hq]
  by_cases hs : s ≤ (F.queried ρ).length
  · rw [ite_eq_left hs]; dsimp only
    rw [PartialAssignment.assign_of_notMem fun hmem =>
      huW (List.mem_toFinset.mpr (List.mem_of_mem_take (List.mem_toFinset.mp hmem)))]
    exact hu
  · rw [ite_eq_right hs]; dsimp only
    rw [PartialAssignment.assign_of_notMem huW]
    exact dnf_encode_extends F (s - (F.queried ρ).length)
      (ρ.assign (F.queried ρ).toFinset x₀) x₀ u b (by simp [huW, hu])
termination_by #ρ.free
decreasing_by exact DNF.card_free_assign_lt hq x₀

/-- `multiEncode` returns an extension of `ρ`. -/
private theorem multiEncode_extends {ι : Type*} [Fintype ι] [DecidableEq ι] {M : ℕ}
    (Fs : Fin M → DNF ι) (q : ℕ) (hq : 1 ≤ q) (t : ℕ) (ρ : PartialAssignment ι) (x : ι → Bool) :
    (multiEncode Fs q hq t ρ x).1.Extends ρ := by
  by_cases ht : t = 0
  · rw [multiEncode, ite_eq_left ht]
  cases h : firstDeep Fs q ρ with
  | none =>
    rw [multiEncode, ite_eq_right ht]
    split
    · exact PartialAssignment.Extends.refl _
    · rename_i i hi; exact False.elim (Option.some_ne_none _ (hi.symm.trans h))
  | some i =>
    rw [multiEncode, ite_eq_right ht]
    split
    · rename_i hn; exact False.elim (Option.some_ne_none _ (h.symm.trans hn))
    · rename_i i' hi'
      have hii : i' = i := Option.some.inj (hi'.symm.trans h)
      subst i'
      set x₀ := deepWitness Fs q ρ hi'
      set V := fullStages (Fs i) q ρ x₀
      by_cases htV : t ≤ V.length
      · rw [ite_eq_left htV]
        exact dnf_encode_extends (Fs i) t ρ x₀
      · rw [ite_eq_right htV]
        dsimp only
        have hrec := multiEncode_extends Fs q hq (t - V.length) (ρ.assign V.toFinset x) x
        intro u b hu
        have huV : u ∉ V := fun hmem => by
          have := toFinset_fullStages_subset_free (Fs i) q ρ x₀ (List.mem_toFinset.mpr hmem)
          simp [PartialAssignment.mem_free, hu] at this
        rw [encodeFullStages_eq_outside _ _ _ _ _ _ huV]
        exact hrec u b (by simp [huV, hu])
termination_by #ρ.free
decreasing_by exact card_free_assign_fullStages_lt (Fs i) hq (deepWitness_spec Fs q ρ hi') x

/-- Length of a single-DNF Razborov code equals `s` when `s ≤ F.pathLength ρ x₀`. -/
private theorem length_dnf_encode {ι : Type*} [Fintype ι] [DecidableEq ι] (F : DNF ι)
    {s : ℕ} {ρ : PartialAssignment ι} {x₀ : ι → Bool} (hs : s ≤ F.pathLength ρ x₀) :
    (F.encode s ρ x₀).2.length = s := by
  by_cases hq : F.queried ρ = []
  · rw [DNF.pathLength_of_queried_eq_nil hq] at hs
    rw [DNF.encode, dite_eq_left hq]; simp [Nat.le_zero.mp hs]
  rw [DNF.encode, dite_eq_right hq]
  by_cases hle : s ≤ (F.queried ρ).length
  · simp [hle]
  · rw [ite_eq_right hle]
    dsimp only
    rw [List.length_append, Term.length_stageCode]
    rw [DNF.pathLength_of_queried_ne_nil hq] at hs
    rw [length_dnf_encode F (s := s - (F.queried ρ).length) (by omega)]
    omega
termination_by #ρ.free
decreasing_by exact DNF.card_free_assign_lt hq x₀

/-- **Invertibility of Razborov's Multi-Switching encoding**: for any `ρ` with a common path of
length at least `t`, `multiDecode` recovers `ρ` identically (ignoring trailing index padding). -/
private theorem multiDecode_multiEncode {ι : Type*} [Fintype ι] [DecidableEq ι] {M : ℕ}
    {Fs : Fin M → DNF ι} (hnd : ∀ i, ∀ t ∈ Fs i, (t.map Prod.fst).Nodup)
    (q : ℕ) (hq : 1 ≤ q) {t : ℕ} {ρ : PartialAssignment ι} {x : ι → Bool}
    (ht : t ≤ commonPathLength Fs q hq ρ x) (pad : List (Fin M)) :
    multiDecode Fs (multiEncode Fs q hq t ρ x).1
      ((multiEncode Fs q hq t ρ x).2.1 ++ pad) (multiEncode Fs q hq t ρ x).2.2 = ρ := by
  by_cases ht0 : t = 0
  · rw [multiEncode, ite_eq_left ht0]; simp [multiDecode, multiDecodeAux]
  cases h : firstDeep Fs q ρ with
  | none =>
    rw [commonPathLength_of_none h] at ht; omega
  | some i =>
    rw [multiEncode, ite_eq_right ht0]
    split
    · rename_i hn; exact False.elim (Option.some_ne_none _ (h.symm.trans hn))
    · rename_i i' hi'
      have hii : i' = i := Option.some.inj (hi'.symm.trans h)
      subst i'
      set x₀ := deepWitness Fs q ρ hi'
      set V := fullStages (Fs i) q ρ x₀
      by_cases htV : t ≤ V.length
      · rw [ite_eq_left htV]
        dsimp only [List.singleton_append, multiDecode]
        have htp : t ≤ (Fs i).pathLength ρ x₀ :=
          htV.trans (length_fullStages_le_pathLength (Fs i) q ρ x₀)
        have hcne : ((Fs i).encode t ρ x₀).2 ≠ [] := fun hnil => by
          have := length_dnf_encode (Fs i) htp
          rw [hnil, List.length_nil] at this; omega
        obtain ⟨⟨j, b, e⟩, c', hc'⟩ := List.exists_cons_of_ne_nil hcne
        have hpop : multiDecodeAux Fs none none ((Fs i).encode t ρ x₀).1 [] (i :: pad)
            (liftFinalCode ((Fs i).encode t ρ x₀).2) =
            multiDecodeAux Fs (some i) none ((Fs i).encode t ρ x₀).1 [] pad
              (liftFinalCode ((Fs i).encode t ρ x₀).2) := by
          rw [hc']; rfl
        rw [hpop, multiDecodeAux_liftFinalCode]
        simpa [DNF.decode] using DNF.decode_encode (hnd i) htp
      · rw [ite_eq_right htV]
        dsimp only [List.cons_append, multiDecode]
        set recRes := multiEncode Fs q hq (t - V.length) (ρ.assign V.toFinset x) x
        set chunk := encodeFullStages (Fs i) q ρ x₀ x recRes.1
        have hne_c : chunk.2 ++ recRes.2.2 ≠ [] := by
          have hq' : (Fs i).queried ρ ≠ [] := by
            intro hnil
            have := deepWitness_spec Fs q ρ hi'
            rw [DNF.pathLength_of_queried_eq_nil hnil] at this; omega
          have hne_ch : chunk.2 ≠ [] := by
            dsimp only [chunk]
            rw [encodeFullStages, ite_eq_right (by omega : q ≠ 0), dite_eq_right hq']
            intro hnil
            have hlen := congrArg List.length hnil
            simp only [List.length_append, length_stageCodeMulti, List.length_nil] at hlen
            exact hq' (List.eq_nil_of_length_eq_zero (by omega))
          exact List.append_ne_nil_of_left_ne_nil hne_ch _
        obtain ⟨sym, tail, hcons⟩ := List.exists_cons_of_ne_nil hne_c
        have hpop : multiDecodeAux Fs none none chunk.1 [] (i :: (recRes.2.1 ++ pad))
            (chunk.2 ++ recRes.2.2) =
            multiDecodeAux Fs (some i) none chunk.1 [] (recRes.2.1 ++ pad)
              (chunk.2 ++ recRes.2.2) := by
          rw [hcons]; rcases sym with ⟨j, b₀, b_x, se, ce⟩; rfl
        rw [hpop]
        have hrec_ext := multiEncode_extends Fs q hq (t - V.length) (ρ.assign V.toFinset x) x
        have hext : ∀ u ∉ V.toFinset, ∀ b, ρ u = some b → recRes.1 u = some b := by
          intro u huV b hρu
          exact hrec_ext u b (by simp [huV, hρu])
        rw [multiDecodeAux_encodeFullStages Fs i (hnd i) hq (deepWitness_spec Fs q ρ hi')
          recRes.1 hext [] (fun _ h => by simp at h) (recRes.2.1 ++ pad) recRes.2.2]
        simp only [List.map_nil, List.toFinset_nil, Finset.empty_union]
        have hrec_same : recRes.1.assign V.toFinset x = recRes.1 :=
          PartialAssignment.assign_eq_self fun u hu => hrec_ext u (x u) (by simp [hu])
        rw [hrec_same]
        have ht_rec : t - V.length ≤ commonPathLength Fs q hq (ρ.assign V.toFinset x) x := by
          rw [commonPathLength_of_some hi'] at ht
          change t ≤ V.length + commonPathLength Fs q hq (ρ.assign V.toFinset x) x at ht
          omega
        have ih := multiDecode_multiEncode hnd q hq ht_rec pad
        rw [multiDecode] at ih
        rw [ih]
        have hu := PartialAssignment.unassign_union_assign (Q := ∅)
          (toFinset_fullStages_subset_free (Fs i) q ρ x₀) x
        simpa using hu
termination_by #ρ.free
decreasing_by exact card_free_assign_fullStages_lt (Fs i) hq (deepWitness_spec Fs q ρ hi') x

/-- Number of free variables after a single-DNF Razborov encoding. -/
private theorem card_free_dnf_encode {ι : Type*} [Fintype ι] [DecidableEq ι] {F : DNF ι}
    (hnd : ∀ t ∈ F, (t.map Prod.fst).Nodup) {s : ℕ} {ρ : PartialAssignment ι} {x₀ : ι → Bool}
    (hs : s ≤ F.pathLength ρ x₀) : #(F.encode s ρ x₀).1.free = #ρ.free - s := by
  by_cases hq : F.queried ρ = []
  · rw [DNF.pathLength_of_queried_eq_nil hq] at hs
    rw [DNF.encode, dite_eq_left hq, Nat.le_zero.mp hs, Nat.sub_zero]
  have hqnd : (F.queried ρ).Nodup := by
    unfold DNF.queried
    cases ht : F.firstTerm ρ with
    | none => simp
    | some t =>
      simpa [Term.freeVars] using
        ((List.filter_sublist (l := t)).map Prod.fst).nodup (hnd t (List.mem_of_find?_eq_some ht))
  rw [DNF.encode, dite_eq_right hq]
  by_cases hle : s ≤ (F.queried ρ).length
  · rw [ite_eq_left hle]
    dsimp only
    have hsub : ((F.queried ρ).take s).toFinset ⊆ ρ.free := fun u hu =>
      DNF.toFinset_queried_subset_free (List.mem_toFinset.mpr
        (List.mem_of_mem_take (List.mem_toFinset.mp hu)))
    rw [PartialAssignment.free_assign, Finset.card_sdiff_of_subset hsub,
      List.toFinset_card_of_nodup ((List.take_sublist _ _).nodup hqnd), List.length_take,
      min_eq_left hle]
  · rw [ite_eq_right hle]
    dsimp only
    rw [PartialAssignment.free_assign]
    have hlen : (F.queried ρ).length ≤ #ρ.free :=
      (List.toFinset_card_of_nodup hqnd).symm.trans_le
        (Finset.card_le_card DNF.toFinset_queried_subset_free)
    have hrec_ext := dnf_encode_extends F (s - (F.queried ρ).length)
      (ρ.assign (F.queried ρ).toFinset x₀) x₀
    rw [Finset.sdiff_eq_self_of_disjoint (Finset.disjoint_left.mpr fun u hu huW => by
      have hfix := hrec_ext u (x₀ u) (by simp [huW])
      simp [PartialAssignment.mem_free, hfix] at hu)]
    rw [DNF.pathLength_of_queried_ne_nil hq] at hs
    rw [card_free_dnf_encode hnd (by omega), PartialAssignment.free_assign,
      Finset.card_sdiff_of_subset DNF.toFinset_queried_subset_free,
      List.toFinset_card_of_nodup hqnd]
    omega
termination_by #ρ.free
decreasing_by exact DNF.card_free_assign_lt hq x₀

/-- `encodeFullStages` preserves `#θ_base.free` when `θ_base` already fixes `fullStages`. -/
private theorem free_encodeFullStages_eq {ι : Type*} [Fintype ι] [DecidableEq ι] (F : DNF ι)
    (s : ℕ) (ρ : PartialAssignment ι) (x₀ x : ι → Bool) (θ_base : PartialAssignment ι)
    (hfix : ∀ v ∈ fullStages F s ρ x₀, θ_base v ≠ none) :
    (encodeFullStages F s ρ x₀ x θ_base).1.free = θ_base.free := by
  by_cases hs0 : s = 0
  · subst hs0; simp [encodeFullStages]
  by_cases hq : F.queried ρ = []
  · rw [encodeFullStages, ite_eq_right hs0, dite_eq_left hq]
  rw [fullStages_of_pos F hs0 hq] at hfix
  rw [encodeFullStages, ite_eq_right hs0, dite_eq_right hq]
  dsimp only
  rw [PartialAssignment.free_assign,
    free_encodeFullStages_eq F _ _ x₀ x θ_base (fun v hv => hfix v (List.mem_append_right _ hv))]
  exact Finset.sdiff_eq_self_of_disjoint (Finset.disjoint_left.mpr fun v hv hvW =>
    hfix v (List.mem_append_left _ (List.mem_toFinset.mp hvW)) (PartialAssignment.mem_free.mp hv))
termination_by #ρ.free
decreasing_by exact DNF.card_free_assign_lt hq x₀

/-- `encodeFullStages` produces a code of length `(fullStages F s ρ x₀).length`, with all term
positions bounded by `w`. -/
private theorem encodeFullStages_code_props {ι : Type*} [Fintype ι] [DecidableEq ι] {F : DNF ι}
    {w : ℕ} (hw : ∀ t ∈ F, t.length ≤ w) (s : ℕ) (ρ : PartialAssignment ι) (x₀ x : ι → Bool)
    (θ_base : PartialAssignment ι) :
    (encodeFullStages F s ρ x₀ x θ_base).2.length = (fullStages F s ρ x₀).length ∧
      ∀ e ∈ (encodeFullStages F s ρ x₀ x θ_base).2, e.1 < w := by
  by_cases hs0 : s = 0
  · subst hs0; simp [encodeFullStages, fullStages_zero]
  by_cases hq : F.queried ρ = []
  · rw [encodeFullStages, ite_eq_right hs0, dite_eq_left hq, fullStages, ite_eq_right hs0,
      dite_eq_left hq]
    simp
  obtain ⟨t, ht⟩ : ∃ t, F.firstTerm ρ = some t := by
    cases hf : F.firstTerm ρ with
    | none => simp [DNF.queried, hf] at hq
    | some t => exact ⟨t, rfl⟩
  have htw : t.length ≤ w := hw t (List.mem_of_find?_eq_some ht)
  have hWsub : ∀ v ∈ F.queried ρ, v ∈ t.map Prod.fst := fun v hv => by
    rw [DNF.queried, ht] at hv
    simp only [Option.map_some, Option.getD_some, Term.mem_freeVars] at hv
    obtain ⟨b, hb, -⟩ := hv
    exact List.mem_map.mpr ⟨(v, b), hb, rfl⟩
  have ih := encodeFullStages_code_props hw (s - (F.queried ρ).length)
    (ρ.assign (F.queried ρ).toFinset x₀) x₀ x θ_base
  rw [encodeFullStages, ite_eq_right hs0, dite_eq_right hq, fullStages_of_pos F hs0 hq]
  dsimp only
  rw [ht, Option.getD_some]
  refine ⟨by rw [List.length_append, List.length_append, length_stageCodeMulti, ih.1],
    fun e he => ?_⟩
  rcases List.mem_append.mp he with he1 | he2
  · exact (fst_lt_of_mem_stageCodeMulti hWsub he1).trans_le htw
  · exact ih.2 e he2
termination_by #ρ.free
decreasing_by exact DNF.card_free_assign_lt hq x₀

/-- All term positions in a single-DNF Razborov code are bounded by `w`. -/
private theorem fst_lt_of_mem_dnf_encode {ι : Type*} [Fintype ι] [DecidableEq ι] {F : DNF ι}
    {w : ℕ} (hw : ∀ t ∈ F, t.length ≤ w) (s : ℕ) (ρ : PartialAssignment ι) (x₀ : ι → Bool)
    {e : ℕ × Bool × Bool} (he : e ∈ (F.encode s ρ x₀).2) : e.1 < w := by
  by_cases hq : F.queried ρ = []
  · rw [DNF.encode, dite_eq_left hq] at he; simp at he
  obtain ⟨t, ht⟩ : ∃ t, F.firstTerm ρ = some t := by
    cases hf : F.firstTerm ρ with
    | none => simp [DNF.queried, hf] at hq
    | some t => exact ⟨t, rfl⟩
  have htw := hw t (List.mem_of_find?_eq_some ht)
  have hWsub : ∀ v ∈ F.queried ρ, v ∈ t.map Prod.fst := fun v hv => by
    rw [DNF.queried, ht] at hv
    simp only [Option.map_some, Option.getD_some, Term.mem_freeVars] at hv
    obtain ⟨b, hb, -⟩ := hv
    exact List.mem_map.mpr ⟨(v, b), hb, rfl⟩
  have hsc : ∀ (W : List ι), (∀ v ∈ W, v ∈ t.map Prod.fst) →
      ∀ u ∈ t.stageCode x₀ W, u.1 < t.length := by
    intro W hW u hu
    induction W with
    | nil => simp [Term.stageCode] at hu
    | cons v W ihW =>
      rcases List.mem_cons.mp hu with rfl | hu'
      · simpa using List.idxOf_lt_length_iff.mpr (hW v List.mem_cons_self)
      · exact ihW (fun a ha => hW a (List.mem_cons_of_mem _ ha)) hu'
  rw [DNF.encode, dite_eq_right hq] at he
  by_cases hle : s ≤ (F.queried ρ).length
  · rw [ite_eq_left hle, ht, Option.getD_some] at he
    exact (hsc _ (fun v hv => hWsub v (List.mem_of_mem_take hv)) e he).trans_le htw
  · rw [ite_eq_right hle, ht, Option.getD_some] at he
    rcases List.mem_append.mp he with he1 | he2
    · exact (hsc _ hWsub e he1).trans_le htw
    · exact fst_lt_of_mem_dnf_encode hw _ _ x₀ he2
termination_by #ρ.free
decreasing_by exact DNF.card_free_assign_lt hq x₀

/-- Combinatorial size and validity bounds for `multiEncode`. -/
private theorem multiEncode_props {ι : Type*} [Fintype ι] [DecidableEq ι] {M w : ℕ}
    {Fs : Fin M → DNF ι} (hw : ∀ i, ∀ t ∈ Fs i, t.length ≤ w)
    (hnd : ∀ i, ∀ t ∈ Fs i, (t.map Prod.fst).Nodup)
    (q : ℕ) (hq : 1 ≤ q) {t : ℕ} {ρ : PartialAssignment ι} {x : ι → Bool}
    (ht : t ≤ commonPathLength Fs q hq ρ x) :
    #(multiEncode Fs q hq t ρ x).1.free = #ρ.free - t ∧
      (multiEncode Fs q hq t ρ x).2.1.length ≤ 1 + t / q ∧
      (multiEncode Fs q hq t ρ x).2.2.length = t ∧
      (∀ e ∈ (multiEncode Fs q hq t ρ x).2.2, e.1 < w) ∧
      t ≤ #ρ.free := by
  by_cases ht0 : t = 0
  · subst ht0
    rw [multiEncode, ite_eq_left rfl]
    simp
  cases h : firstDeep Fs q ρ with
  | none =>
    rw [commonPathLength_of_none h] at ht; omega
  | some i =>
    rw [multiEncode, ite_eq_right ht0]
    split
    · rename_i hn; exact False.elim (Option.some_ne_none _ (h.symm.trans hn))
    · rename_i i' hi'
      have hii : i' = i := Option.some.inj (hi'.symm.trans h)
      subst i'
      set x₀ := deepWitness Fs q ρ hi'
      set V := fullStages (Fs i) q ρ x₀
      have hVfree : V.length ≤ #ρ.free := by
        rw [← List.toFinset_card_of_nodup (nodup_fullStages (hnd i) q ρ x₀)]
        exact Finset.card_le_card (toFinset_fullStages_subset_free (Fs i) q ρ x₀)
      by_cases htV : t ≤ V.length
      · rw [ite_eq_left htV]
        dsimp only
        have htp : t ≤ (Fs i).pathLength ρ x₀ :=
          htV.trans (length_fullStages_le_pathLength (Fs i) q ρ x₀)
        refine ⟨card_free_dnf_encode (hnd i) htp, by simp,
          by rw [liftFinalCode, List.length_map]; exact length_dnf_encode (Fs i) htp,
          fun e he => ?_, htV.trans hVfree⟩
        obtain ⟨⟨j, b, ef⟩, hmem, rfl⟩ := List.mem_map.mp he
        exact fst_lt_of_mem_dnf_encode (hw i) t ρ x₀ hmem
      · rw [ite_eq_right htV]
        dsimp only
        have ht_rec : t - V.length ≤ commonPathLength Fs q hq (ρ.assign V.toFinset x) x := by
          rw [commonPathLength_of_some hi'] at ht
          change t ≤ V.length + commonPathLength Fs q hq (ρ.assign V.toFinset x) x at ht
          omega
        have ih := multiEncode_props hw hnd q hq ht_rec
        set recRes := multiEncode Fs q hq (t - V.length) (ρ.assign V.toFinset x) x
        have hrec_ext := multiEncode_extends Fs q hq (t - V.length) (ρ.assign V.toFinset x) x
        have hfix : ∀ v ∈ V, recRes.1 v ≠ none := fun v hv => by
          have h : recRes.1 v = some (x v) := hrec_ext v (x v) (by simp [hv])
          simp [h]
        have hfree_eq := free_encodeFullStages_eq (Fs i) q ρ x₀ x recRes.1 hfix
        have hVcard : #V.toFinset = V.length :=
          List.toFinset_card_of_nodup (nodup_fullStages (hnd i) q ρ x₀)
        have hVfree_assign : #(ρ.assign V.toFinset x).free = #ρ.free - V.length := by
          rw [PartialAssignment.free_assign,
            Finset.card_sdiff_of_subset (toFinset_fullStages_subset_free (Fs i) q ρ x₀), hVcard]
        have hqV : q ≤ V.length := le_length_fullStages (Fs i) (deepWitness_spec Fs q ρ hi')
        have hdiv : 1 + (t - V.length) / q ≤ t / q := by
          have h1 : (t - V.length) / q ≤ (t - q) / q := Nat.div_le_div_right (by omega)
          have h2 : (t - q) / q + 1 = t / q := by
            have := Nat.add_div_right (t - q) (by omega : 0 < q)
            rw [Nat.sub_add_cancel (by omega)] at this
            omega
          omega
        have hcp := encodeFullStages_code_props (hw i) q ρ x₀ x recRes.1
        have hcp1 : (encodeFullStages (Fs i) q ρ x₀ x recRes.1).2.length = V.length := hcp.1
        refine ⟨?_, ?_, ?_, ?_, ?_⟩
        · rw [hfree_eq, ih.1, hVfree_assign]; omega
        · simp only [List.length_cons]
          have := ih.2.1; omega
        · rw [List.length_append, hcp1, ih.2.2.1]; omega
        · intro e he
          rcases List.mem_append.mp he with he1 | he2
          · exact hcp.2 e he1
          · exact ih.2.2.2.1 e he2
        · have := ih.2.2.2.2; omega
termination_by #ρ.free
decreasing_by exact card_free_assign_fullStages_lt (Fs i) hq (deepWitness_spec Fs q ρ hi') x


/-- **Counting Multi-Switching Lemma**: for `1 ≤ M` width-`w` `Nodup` DNFs `Fs : Fin M → DNF ι`
and `1 ≤ q`, among extensions of `π` leaving `ℓ` variables free, at most
`#(π.extensions (ℓ - t)) * M ^ (1 + t / q) * (16 * w) ^ t` have a common canonical path of length
at least `t`. -/
theorem multiSwitching_card_le {ι : Type*} [Fintype ι] [DecidableEq ι] {M w : ℕ} (hM : 1 ≤ M)
    {Fs : Fin M → DNF ι} (hw : ∀ i, ∀ t ∈ Fs i, t.length ≤ w)
    (hnd : ∀ i, ∀ t ∈ Fs i, (t.map Prod.fst).Nodup)
    (q : ℕ) (hq : 1 ≤ q) (π : PartialAssignment ι) (ℓ t : ℕ) :
    ((Finset.filter (fun ρ => @decide (∃ x, t ≤ commonPathLength Fs q hq ρ x)
        (Classical.propDecidable _) = true) (π.extensions ℓ)).card : ℝ) ≤
      ((π.extensions (ℓ - t)).card : ℝ) * (M : ℝ) ^ (1 + t / q) * ((16 * w : ℕ) : ℝ) ^ t := by
  classical
  let K := 1 + t / q
  let i₀ : Fin M := ⟨0, hM⟩
  let I : Finset (List (Fin M)) :=
    (Fintype.piFinset fun _ : Fin K => (Finset.univ : Finset (Fin M))).image List.ofFn
  let SymSet : Finset MultiCodeSym :=
    Finset.range w ×ˢ ((Finset.univ : Finset Bool) ×ˢ
      ((Finset.univ : Finset Bool) ×ˢ
        ((Finset.univ : Finset Bool) ×ˢ (Finset.univ : Finset Bool))))
  let C : Finset (List MultiCodeSym) :=
    (Fintype.piFinset fun _ : Fin t => SymSet).image List.ofFn
  have hI : I.card ≤ M ^ K := by
    refine Finset.card_image_le.trans ?_
    simp
  have hSym : SymSet.card = 16 * w := by
    simp only [SymSet, Finset.card_product, Finset.card_range, Finset.card_univ, Fintype.card_bool]
    ring
  have hC : C.card ≤ (16 * w) ^ t := by
    refine Finset.card_image_le.trans ?_
    simp [Fintype.card_piFinset, hSym]
  have hnat : (Finset.filter (fun ρ => @decide (∃ x, t ≤ commonPathLength Fs q hq ρ x)
      (Classical.propDecidable _) = true) (π.extensions ℓ)).card ≤
      (π.extensions (ℓ - t)).card * M ^ K * (16 * w) ^ t := by
    calc
      (Finset.filter (fun ρ => @decide (∃ x, t ≤ commonPathLength Fs q hq ρ x)
          (Classical.propDecidable _) = true) (π.extensions ℓ)).card
        ≤ (((π.extensions (ℓ - t) ×ˢ I) ×ˢ C).image
            fun p => multiDecode Fs p.1.1 p.1.2 p.2).card := by
          refine Finset.card_le_card fun ρ hρ => ?_
          obtain ⟨hρext, hex⟩ := Finset.mem_filter.mp hρ
          have hex' : ∃ x, t ≤ commonPathLength Fs q hq ρ x := by simpa using hex
          obtain ⟨x, hx⟩ := hex'
          obtain ⟨hext, hcard⟩ := PartialAssignment.mem_extensions.mp hρext
          have hprops := multiEncode_props hw hnd q hq hx
          set res := multiEncode Fs q hq t ρ x
          set pad := List.replicate (K - res.2.1.length) i₀
          refine Finset.mem_image.mpr ⟨((res.1, res.2.1 ++ pad), res.2.2), ?_,
            multiDecode_multiEncode hnd q hq hx pad⟩
          refine Finset.mem_product.mpr ⟨Finset.mem_product.mpr ⟨?_, ?_⟩, ?_⟩
          · refine PartialAssignment.mem_extensions.mpr
              ⟨(multiEncode_extends Fs q hq t ρ x).trans hext, ?_⟩
            rw [hprops.1, hcard]
          · have hlen : (res.2.1 ++ pad).length = K := by
              rw [List.length_append, List.length_replicate]
              have := hprops.2.1; omega
            refine Finset.mem_image.mpr ⟨fun k : Fin K => (res.2.1 ++ pad)[k.1]'(by omega),
              Fintype.mem_piFinset.mpr fun _ => Finset.mem_univ _, ?_⟩
            refine List.ext_getElem (by simp [hlen]) fun j hj1 hj2 => by simp
          · have hlen : res.2.2.length = t := hprops.2.2.1
            refine Finset.mem_image.mpr ⟨fun k : Fin t => res.2.2[k.1]'(by omega),
              Fintype.mem_piFinset.mpr fun k => ?_, ?_⟩
            · have hklt : k.1 < res.2.2.length := by have := k.2; omega
              have hmem := hprops.2.2.2.1 _ (List.getElem_mem hklt)
              simp only [SymSet, Finset.mem_product, Finset.mem_range, Finset.mem_univ, and_true]
              exact hmem
            · refine List.ext_getElem (by simp [hlen]) fun j hj1 hj2 => by simp
      _ ≤ ((π.extensions (ℓ - t) ×ˢ I) ×ˢ C).card := Finset.card_image_le
      _ = (π.extensions (ℓ - t)).card * I.card * C.card := by simp [Finset.card_product]
      _ ≤ (π.extensions (ℓ - t)).card * M ^ K * (16 * w) ^ t := by
          exact Nat.mul_le_mul (Nat.mul_le_mul_left _ hI) hC
  exact_mod_cast hnat

/-- **Bernoulli Multi-Switching Lemma**: for any family `Fs : Fin M → DNF ι` of `M ≤ 2 ^ q`
width-`w` `Nodup` DNFs (`1 ≤ q`), any base restriction `π`, any `0 ≤ p ≤ 1 / 2`, and any `t : ℕ`,
`Pr_{ρ₂ ~ R_p}[depth(commonTree Fs q (π ∘ ρ₂)) ≥ t] ≤ 2 ^ q * (128 * p * w) ^ t`. -/
theorem multiSwitching_bernoulli_le {ι : Type*} [Fintype ι] [DecidableEq ι] {M w q : ℕ}
    (hq : 1 ≤ q) (hM : M ≤ 2 ^ q) {Fs : Fin M → DNF ι}
    (hw : ∀ i, ∀ t ∈ Fs i, t.length ≤ w) (hnd : ∀ i, ∀ t ∈ Fs i, (t.map Prod.fst).Nodup)
    (π : PartialAssignment ι) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1 / 2) (t : ℕ) :
    bernoulliProb p (fun ρ₂ => t ≤ (commonTree Fs q (compRestriction π ρ₂)).depth) ≤
      (2 : ℝ) ^ q * (128 * p * w) ^ t := by
  have hp_le1 : p ≤ 1 := by linarith
  rcases eq_or_ne M 0 with rfl | hM0
  · have hdepth0 : ∀ ρ : PartialAssignment ι, (commonTree Fs q ρ).depth = 0 := by
      intro ρ
      have hnone : firstDeep Fs q ρ = none := by
        simp [firstDeep]
      rw [commonTree_of_none hnone]
      rfl
    rcases eq_or_ne t 0 with rfl | ht0
    · simp only [pow_zero, mul_one]
      have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ q := one_le_pow₀ (by norm_num)
      exact (bernoulliProb_le_one hp0 hp_le1 _).trans h1
    · have hzero : bernoulliProb p (fun ρ₂ =>
          t ≤ (commonTree Fs q (compRestriction π ρ₂)).depth) = 0 := by
        rw [bernoulliProb_eq_sum]
        refine Finset.sum_eq_zero fun ρ₂ hρ₂ => ?_
        have hle : t ≤ (commonTree Fs q (compRestriction π ρ₂)).depth :=
          ((@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp hρ₂).2
        rw [hdepth0] at hle
        omega
      rw [hzero]
      positivity
  · have hM1 : 1 ≤ M := Nat.one_le_iff_ne_zero.mpr hM0
    have hstep1 : bernoulliProb p (fun ρ₂ =>
        t ≤ (commonTree Fs q (compRestriction π ρ₂)).depth) ≤
        bernoulliProb p (fun ρ₂ =>
          ∃ x, t ≤ commonPathLength Fs q hq (compRestriction π ρ₂) x) :=
      bernoulliProb_mono hp0 hp_le1 fun ρ₂ hρ₂ =>
        exists_commonPathLength_ge_of_le_depth Fs q hq _ hρ₂
    have hstep2 := bernoulliProb_compRestriction_le_of_card_le π hp0 hp1
      (M := (M : ℝ) ^ (1 + t / q)) (B := ((16 * w : ℕ) : ℝ)) (t := t)
      (by positivity) (by positivity)
      (fun θ => ∃ x, t ≤ commonPathLength Fs q hq θ x)
      (fun θ _ ⟨x, hx⟩ => (multiEncode_props hw hnd q hq hx).2.2.2.2)
      (fun ℓ _ => by
        simpa [mul_comm, mul_left_comm, mul_assoc] using
          multiSwitching_card_le hM1 hw hnd q hq π ℓ t)
    have hMpow : (M : ℝ) ^ (1 + t / q) ≤ (2 : ℝ) ^ q * (2 : ℝ) ^ t := by
      have hMle : (M : ℝ) ≤ (2 : ℝ) ^ q := by exact_mod_cast hM
      calc
        (M : ℝ) ^ (1 + t / q) ≤ ((2 : ℝ) ^ q) ^ (1 + t / q) :=
          pow_le_pow_left₀ (Nat.cast_nonneg M) hMle _
        _ = (2 : ℝ) ^ q * (2 : ℝ) ^ (q * (t / q)) := by
            rw [pow_add, pow_one, ← pow_mul]
        _ ≤ (2 : ℝ) ^ q * (2 : ℝ) ^ t := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            exact pow_le_pow_right₀ (by norm_num) (Nat.mul_div_le t q)
    calc
      bernoulliProb p (fun ρ₂ => t ≤ (commonTree Fs q (compRestriction π ρ₂)).depth)
        ≤ (M : ℝ) ^ (1 + t / q) * (4 * p * ((16 * w : ℕ) : ℝ)) ^ t := hstep1.trans hstep2
      _ ≤ ((2 : ℝ) ^ q * (2 : ℝ) ^ t) * (4 * p * ((16 * w : ℕ) : ℝ)) ^ t :=
          mul_le_mul_of_nonneg_right hMpow (by positivity)
      _ = (2 : ℝ) ^ q * (128 * p * w) ^ t := by
          rw [mul_assoc, ← mul_pow]
          push_cast
          ring

end Papers.arxiv_2311_13679
