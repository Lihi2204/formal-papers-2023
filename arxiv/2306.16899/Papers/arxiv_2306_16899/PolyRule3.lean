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

public import CslibFrontier.Computability.Complexity.Problems.Graph.Matching.Endpoint
public import Papers.arxiv_2306_16899.PolyRules12

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List.Size
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeLoops
import Mathlib.Data.List.GetD
import Mathlib.Tactic.Linarith

/-!
# Executable Polynomial-Time Rule 3

This module implements executable, polynomial-time **Rule 3** (`stepRule3`) via pair-generated
module candidates (`minModule`, `disconnModule`) and `Cslib.Complexity.Graph.maximumMatching` on
the complement graph `compGraph`, proving:

* polynomial-time computability (`computableInPolyTime_stepRule3`),
* sublist monotonicity (`stepRule3_sublist`, `stepRule3_length_lt_of_ne`),
* soundness for `HasKEditing`, `HasKDeletion`, and `HasKCompletion` via Lemma 3 (`stepRule3_safe`),
* completeness (`stepRule3_fixed_iff`: `stepRule3 G (min n k) vs = vs ↔ ReducedRule3 ...`).
-/

public section

namespace Papers.arxiv_2306_16899

open SimpleGraph Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

attribute [local instance] fintypeMemList

/-! ### Module closure (`minModule`) and disconnected TP-module candidates (`disconnModule`) -/

/-- One module-closure step inside `vs`: add every vertex of `vs` that distinguishes two vertices
of `S`. -/
@[expose] def modCloseStep (G : Cslib.Complexity.Graph) (vs S : List ℕ) : List ℕ :=
  vs.filter fun x => S.contains x || (S.any (G.adjBool x) && S.any fun y => !G.adjBool x y)

theorem modCloseStep_sublist (G : Cslib.Complexity.Graph) (vs S : List ℕ) :
    (modCloseStep G vs S).Sublist vs :=
  List.filter_sublist

theorem modCloseStep_iter_sublist (G : Cslib.Complexity.Graph) (vs S : List ℕ)
    (hS : S.Sublist vs) (t : ℕ) : ((modCloseStep G vs)^[t] S).Sublist vs := by
  induction t generalizing S with
  | zero => exact hS
  | succ t ih => exact ih _ (modCloseStep_sublist G vs S)

@[fun_prop]
theorem computableInPolyTime_modCloseStep :
    ComputableInPolyTime (fun p : (Cslib.Complexity.Graph × List ℕ) × List ℕ =>
      modCloseStep p.1.1 p.1.2 p.2)
      (encPair (encPair encGraph (encList encNat)) (encList encNat)) (encList encNat) := by
  unfold modCloseStep
  have h1 : ComputableInPolyTime
      (fun q : ((Cslib.Complexity.Graph × List ℕ) × List ℕ) × ℕ => q.1.2.contains q.2)
      (encPair (encPair (encPair encGraph (encList encNat)) (encList encNat)) encNat) encBool := by
    fun_prop
  have h2 : ComputableInPolyTime
      (fun q : ((Cslib.Complexity.Graph × List ℕ) × List ℕ) × ℕ =>
        q.1.2.any (q.1.1.1.adjBool q.2))
      (encPair (encPair (encPair encGraph (encList encNat)) (encList encNat)) encNat) encBool :=
    ComputableInPolyTime.anyWith
      (encP := encPair encGraph encNat)
      (par := fun q : ((Cslib.Complexity.Graph × List ℕ) × List ℕ) × ℕ => (q.1.1.1, q.2))
      (list := fun q : ((Cslib.Complexity.Graph × List ℕ) × List ℕ) × ℕ => q.1.2)
      (test := fun r : (Cslib.Complexity.Graph × ℕ) × ℕ => r.1.1.adjBool r.1.2 r.2)
      (by fun_prop) (by fun_prop) (by fun_prop)
  have h3 : ComputableInPolyTime
      (fun q : ((Cslib.Complexity.Graph × List ℕ) × List ℕ) × ℕ =>
        q.1.2.any fun y => !q.1.1.1.adjBool q.2 y)
      (encPair (encPair (encPair encGraph (encList encNat)) (encList encNat)) encNat) encBool :=
    ComputableInPolyTime.anyWith
      (encP := encPair encGraph encNat)
      (par := fun q : ((Cslib.Complexity.Graph × List ℕ) × List ℕ) × ℕ => (q.1.1.1, q.2))
      (list := fun q : ((Cslib.Complexity.Graph × List ℕ) × List ℕ) × ℕ => q.1.2)
      (test := fun r : (Cslib.Complexity.Graph × ℕ) × ℕ => !r.1.1.adjBool r.1.2 r.2)
      (by fun_prop) (by fun_prop) (by fun_prop)
  exact ComputableInPolyTime.filterWith
    (encP := encPair (encPair encGraph (encList encNat)) (encList encNat))
    (par := fun p : (Cslib.Complexity.Graph × List ℕ) × List ℕ => p)
    (list := fun p : (Cslib.Complexity.Graph × List ℕ) × List ℕ => p.1.2)
    (test := fun q : ((Cslib.Complexity.Graph × List ℕ) × List ℕ) × ℕ =>
      q.1.2.contains q.2 || (q.1.2.any (q.1.1.1.adjBool q.2) &&
        q.1.2.any fun y => !q.1.1.1.adjBool q.2 y))
    (ComputableInPolyTime.bool_or.comp (h1.prod (ComputableInPolyTime.bool_and.comp (h2.prod h3))))
    (by fun_prop) (by fun_prop)

/-- Smallest module of `G[vs]` containing `{u, v}`. -/
@[expose] def minModule (G : Cslib.Complexity.Graph) (vs : List ℕ) (u v : ℕ) : List ℕ :=
  (modCloseStep G vs)^[vs.length] (vs.filter fun x => decide (x = u) || decide (x = v))

theorem minModule_sublist (G : Cslib.Complexity.Graph) (vs : List ℕ) (u v : ℕ) :
    (minModule G vs u v).Sublist vs :=
  modCloseStep_iter_sublist G vs _ List.filter_sublist vs.length

theorem minModule_subset_of_isModule (G : Cslib.Complexity.Graph) {vs : List ℕ} {u v : ℕ}
    {M : Set {x : ℕ // x ∈ vs}} (hM : (inducedVerts G vs).IsModule M)
    (hu : ∃ hu' : u ∈ vs, ⟨u, hu'⟩ ∈ M) (hv : ∃ hv' : v ∈ vs, ⟨v, hv'⟩ ∈ M) :
    ∀ w ∈ minModule G vs u v, ∃ hw : w ∈ vs, ⟨w, hw⟩ ∈ M := by
  have hiter : ∀ t : ℕ, ∀ w ∈ (modCloseStep G vs)^[t]
      (vs.filter fun x => decide (x = u) || decide (x = v)),
      ∃ hw : w ∈ vs, ⟨w, hw⟩ ∈ M := by
    intro t
    induction t with
    | zero =>
      intro w hw
      simp only [Function.iterate_zero, id_eq, List.mem_filter, Bool.or_eq_true,
        decide_eq_true_eq] at hw
      rcases hw.2 with rfl | rfl
      · exact hu
      · exact hv
    | succ t ih =>
      intro w hw
      rw [Function.iterate_succ_apply'] at hw
      simp only [modCloseStep, List.mem_filter, Bool.or_eq_true, List.contains_iff_mem,
        Bool.and_eq_true, List.any_eq_true, Graph.adjBool_eq_true_iff,
        Bool.not_eq_true', Graph.adjBool_eq_false_iff] at hw
      rcases hw with ⟨hwvs, hprev | ⟨⟨a, ha, hwa⟩, ⟨b, hb, hwb⟩⟩⟩
      · exact ih w hprev
      · refine ⟨hwvs, ?_⟩
        by_contra hwM
        obtain ⟨havs, haM⟩ := ih a ha
        obtain ⟨hbvs, hbM⟩ := ih b hb
        exact hwb ((hM hwM haM hbM).mp hwa)
  exact hiter vs.length

theorem mem_modCloseStep_mono (G : Cslib.Complexity.Graph) (vs S : List ℕ) (hS : S.Sublist vs)
    {x : ℕ} (hx : x ∈ S) : x ∈ modCloseStep G vs S := by
  simp only [modCloseStep, List.mem_filter, Bool.or_eq_true, List.contains_iff_mem]
  exact ⟨hS.subset hx, Or.inl hx⟩

theorem mem_modCloseStep_iter_mono (G : Cslib.Complexity.Graph) (vs S : List ℕ) (hS : S.Sublist vs)
    (t : ℕ) {x : ℕ} (hx : x ∈ S) : x ∈ (modCloseStep G vs)^[t] S := by
  induction t with
  | zero => exact hx
  | succ t ih =>
    rw [Function.iterate_succ_apply']
    exact mem_modCloseStep_mono G vs _ (modCloseStep_iter_sublist G vs S hS t) ih

theorem isModule_minModule (G : Cslib.Complexity.Graph) {vs : List ℕ} (hnd : vs.Nodup) (u v : ℕ) :
    (inducedVerts G vs).IsModule {x : {w : ℕ // w ∈ vs} | x.1 ∈ minModule G vs u v} := by
  let S₀ := vs.filter fun x => decide (x = u) || decide (x = v)
  have hS₀ : S₀.Sublist vs := List.filter_sublist
  have hmono : ∀ t : ℕ, ((modCloseStep G vs)^[t] S₀).length ≤
      ((modCloseStep G vs)^[t + 1] S₀).length := fun t ↦ by
    have hnd1 := hnd.sublist (modCloseStep_iter_sublist G vs S₀ hS₀ t)
    have hnd2 := hnd.sublist (modCloseStep_iter_sublist G vs S₀ hS₀ (t + 1))
    rw [← List.toFinset_card_of_nodup hnd1, ← List.toFinset_card_of_nodup hnd2]
    refine Finset.card_le_card fun x hx ↦ List.mem_toFinset.mpr ?_
    rw [Function.iterate_succ_apply']
    exact mem_modCloseStep_mono G vs _ (modCloseStep_iter_sublist G vs S₀ hS₀ t)
      (List.mem_toFinset.mp hx)
  have hfix_prop : ∀ t : ℕ,
      ((modCloseStep G vs)^[t] S₀).length = ((modCloseStep G vs)^[t + 1] S₀).length →
      (modCloseStep G vs)^[t + 1] S₀ = (modCloseStep G vs)^[t] S₀ := fun t heq ↦ by
    have hnd1 := hnd.sublist (modCloseStep_iter_sublist G vs S₀ hS₀ t)
    have hnd2 := hnd.sublist (modCloseStep_iter_sublist G vs S₀ hS₀ (t + 1))
    have hsub : ((modCloseStep G vs)^[t] S₀).toFinset ⊆
        ((modCloseStep G vs)^[t + 1] S₀).toFinset := fun x hx ↦
      List.mem_toFinset.mpr (by
        rw [Function.iterate_succ_apply']
        exact mem_modCloseStep_mono G vs _ (modCloseStep_iter_sublist G vs S₀ hS₀ t)
          (List.mem_toFinset.mp hx))
    have hfeq : ((modCloseStep G vs)^[t] S₀).toFinset =
        ((modCloseStep G vs)^[t + 1] S₀).toFinset :=
      Finset.eq_of_subset_of_card_le hsub (by
        rw [List.toFinset_card_of_nodup hnd1, List.toFinset_card_of_nodup hnd2]; omega)
    exact eq_of_sublist_nodup hnd (modCloseStep_iter_sublist G vs S₀ hS₀ (t + 1))
      (modCloseStep_iter_sublist G vs S₀ hS₀ t) fun x ↦ by
        rw [← List.mem_toFinset, ← List.mem_toFinset, hfeq]
  have hex_fix : ∃ t ≤ vs.length,
      (modCloseStep G vs)^[t + 1] S₀ = (modCloseStep G vs)^[t] S₀ := by
    by_contra hno; push Not at hno
    have hstrict : ∀ t ≤ vs.length, t ≤ ((modCloseStep G vs)^[t] S₀).length := by
      intro t ht
      induction t with
      | zero => exact Nat.zero_le _
      | succ t ih =>
        have hlt : ((modCloseStep G vs)^[t] S₀).length <
            ((modCloseStep G vs)^[t + 1] S₀).length := by
          have hle := hmono t
          have hne : ((modCloseStep G vs)^[t] S₀).length ≠
              ((modCloseStep G vs)^[t + 1] S₀).length := fun heq ↦
            hno t (by omega) (hfix_prop t heq)
          omega
        have := ih (by omega); omega
    have h1 := hstrict vs.length le_rfl
    have h2 : ((modCloseStep G vs)^[vs.length] S₀).length <
        ((modCloseStep G vs)^[vs.length + 1] S₀).length := by
      have hle := hmono vs.length
      have hne : ((modCloseStep G vs)^[vs.length] S₀).length ≠
          ((modCloseStep G vs)^[vs.length + 1] S₀).length := fun heq ↦
        hno vs.length le_rfl (hfix_prop vs.length heq)
      omega
    have h3 : ((modCloseStep G vs)^[vs.length + 1] S₀).length ≤ vs.length :=
      (modCloseStep_iter_sublist G vs S₀ hS₀ (vs.length + 1)).length_le
    omega
  obtain ⟨t, ht, hfix⟩ := hex_fix
  have hstay : ∀ m : ℕ, (modCloseStep G vs)^[t + m] S₀ = (modCloseStep G vs)^[t] S₀ := by
    intro m; induction m with
    | zero => rfl
    | succ m ih =>
      rw [← Nat.add_assoc, Function.iterate_succ_apply' (f := modCloseStep G vs), ih,
        ← Function.iterate_succ_apply' (f := modCloseStep G vs), hfix]
  have hmin_fix : modCloseStep G vs (minModule G vs u v) = minModule G vs u v := by
    have heq1 : minModule G vs u v = (modCloseStep G vs)^[t] S₀ := by
      unfold minModule
      rw [show vs.length = t + (vs.length - t) by omega, hstay]
    rw [heq1, ← Function.iterate_succ_apply' (f := modCloseStep G vs), hfix]
  intro ⟨x, hx⟩ hxM ⟨a, ha⟩ ⟨b, hb⟩ haM hbM
  simp only [Set.mem_ofPred_eq] at hxM haM hbM
  simp only [inducedVerts_adj]
  constructor <;> intro hadj
  · by_contra hnot
    have hx_in : x ∈ modCloseStep G vs (minModule G vs u v) := by
      simp only [modCloseStep, List.mem_filter, Bool.or_eq_true, Bool.and_eq_true,
        List.any_eq_true, Graph.adjBool_eq_true_iff, Bool.not_eq_true', Graph.adjBool_eq_false_iff]
      exact ⟨hx, Or.inr ⟨⟨a, haM, hadj⟩, ⟨b, hbM, hnot⟩⟩⟩
    rw [hmin_fix] at hx_in; exact hxM hx_in
  · by_contra hnot
    have hx_in : x ∈ modCloseStep G vs (minModule G vs u v) := by
      simp only [modCloseStep, List.mem_filter, Bool.or_eq_true, Bool.and_eq_true,
        List.any_eq_true, Graph.adjBool_eq_true_iff, Bool.not_eq_true', Graph.adjBool_eq_false_iff]
      exact ⟨hx, Or.inr ⟨⟨b, hbM, hadj⟩, ⟨a, haM, hnot⟩⟩⟩
    rw [hmin_fix] at hx_in; exact hxM hx_in

@[fun_prop]
theorem computableInPolyTime_minModule :
    ComputableInPolyTime (fun p : ((Cslib.Complexity.Graph × List ℕ) × ℕ) × ℕ =>
      minModule p.1.1.1 p.1.1.2 p.1.2 p.2)
      (encPair (encPair (encPair encGraph (encList encNat)) encNat) encNat) (encList encNat) := by
  unfold minModule
  have hinit : ComputableInPolyTime
      (fun p : ((Cslib.Complexity.Graph × List ℕ) × ℕ) × ℕ =>
        p.1.1.2.filter fun x => decide (x = p.1.2) || decide (x = p.2))
      (encPair (encPair (encPair encGraph (encList encNat)) encNat) encNat) (encList encNat) :=
    ComputableInPolyTime.filterWith
      (encP := encPair encNat encNat)
      (par := fun p : ((Cslib.Complexity.Graph × List ℕ) × ℕ) × ℕ => (p.1.2, p.2))
      (list := fun p : ((Cslib.Complexity.Graph × List ℕ) × ℕ) × ℕ => p.1.1.2)
      (test := fun q : (ℕ × ℕ) × ℕ => decide (q.2 = q.1.1) || decide (q.2 = q.1.2))
      (by fun_prop) (by fun_prop) (by fun_prop)
  have hcount : ComputableInPolyTime
      (fun p : ((Cslib.Complexity.Graph × List ℕ) × ℕ) × ℕ => p.1.1.2.length)
      (encPair (encPair (encPair encGraph (encList encNat)) encNat) encNat) encUnary :=
    (ComputableInPolyTime.length_list encNat).comp (by fun_prop)
  refine ComputableInPolyTime.iterateWith
    (encPar := encPair encGraph (encList encNat))
    (encState := encList encNat)
    (par := fun p : ((Cslib.Complexity.Graph × List ℕ) × ℕ) × ℕ => p.1.1)
    (count := fun p : ((Cslib.Complexity.Graph × List ℕ) × ℕ) × ℕ => p.1.1.2.length)
    (init := fun p : ((Cslib.Complexity.Graph × List ℕ) × ℕ) × ℕ =>
      p.1.1.2.filter fun x => decide (x = p.1.2) || decide (x = p.2))
    (step := fun q S => modCloseStep q.1 q.2 S)
    (by fun_prop) hcount hinit computableInPolyTime_modCloseStep
    (bound := fun p : ((Cslib.Complexity.Graph × List ℕ) × ℕ) × ℕ =>
      (encList encNat p.1.1.2).length) ?_ ?_
  · have h : ComputableInPolyTime
        (fun p : ((Cslib.Complexity.Graph × List ℕ) × ℕ) × ℕ => p.1.1.2)
        (encPair (encPair (encPair encGraph (encList encNat)) encNat) encNat) (encList encNat) := by
      fun_prop
    exact h.polyBounded_length
  · intro p i _
    exact length_encList_sublist encNat
      (modCloseStep_iter_sublist p.1.1.1 p.1.1.2 _ List.filter_sublist i)

/-- Maximal disconnected TP-module candidate for a pair `(u, v)`: let `S` be the common neighbors
of `u` and `v` in `vs`, and take all vertices in `R = vs \ S` whose component in `G[R]` is TP and
complete to `S`. -/
@[expose] def disconnModule (G : Cslib.Complexity.Graph) (vs : List ℕ) (u v : ℕ) : List ℕ :=
  let S := vs.filter fun x => G.adjBool u x && G.adjBool v x
  let R := vs.filter fun x => !S.contains x
  R.filter fun w =>
    let C := compOf G R w
    isTPBool G C && S.all fun x => C.all (G.adjBool x)

theorem disconnModule_sublist (G : Cslib.Complexity.Graph) (vs : List ℕ) (u v : ℕ) :
    (disconnModule G vs u v).Sublist vs :=
  List.filter_sublist.trans List.filter_sublist

/-- Helper for `disconnModule`: filter `R` to components that are TP and complete to `S`. -/
private def disconnModuleFilter (G : Cslib.Complexity.Graph) (S R : List ℕ) : List ℕ :=
  R.filter fun w =>
    let C := compOf G R w
    isTPBool G C && S.all fun x => C.all (G.adjBool x)

private theorem computableInPolyTime_disconnModuleFilter :
    ComputableInPolyTime (fun p : (Cslib.Complexity.Graph × List ℕ) × List ℕ =>
      disconnModuleFilter p.1.1 p.1.2 p.2)
      (encPair (encPair encGraph (encList encNat)) (encList encNat)) (encList encNat) := by
  unfold disconnModuleFilter
  have hallC : ComputableInPolyTime
      (fun r : (Cslib.Complexity.Graph × List ℕ) × ℕ => r.1.2.all (r.1.1.adjBool r.2))
      (encPair (encPair encGraph (encList encNat)) encNat) encBool :=
    ComputableInPolyTime.allWith
      (encP := encPair encGraph encNat)
      (par := fun r : (Cslib.Complexity.Graph × List ℕ) × ℕ => (r.1.1, r.2))
      (list := fun r : (Cslib.Complexity.Graph × List ℕ) × ℕ => r.1.2)
      (test := fun s : (Cslib.Complexity.Graph × ℕ) × ℕ => s.1.1.adjBool s.1.2 s.2)
      (by fun_prop) (by fun_prop) (by fun_prop)
  let encP := encPair (encPair encGraph (encList encNat)) (encList encNat)
  have hC : ComputableInPolyTime
      (fun q : ((Cslib.Complexity.Graph × List ℕ) × List ℕ) × ℕ => compOf q.1.1.1 q.1.2 q.2)
      (encPair encP encNat) (encList encNat) :=
    computableInPolyTime_compOf.comp
      ((((ComputableInPolyTime.fst _ _).comp ((ComputableInPolyTime.fst _ _).comp
          (ComputableInPolyTime.fst _ _))).prod
        ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _))).prod
        (ComputableInPolyTime.snd _ _))
  have hG : ComputableInPolyTime
      (fun q : ((Cslib.Complexity.Graph × List ℕ) × List ℕ) × ℕ => q.1.1.1)
      (encPair encP encNat) encGraph := by fun_prop
  have htp : ComputableInPolyTime
      (fun q : ((Cslib.Complexity.Graph × List ℕ) × List ℕ) × ℕ =>
        isTPBool q.1.1.1 (compOf q.1.1.1 q.1.2 q.2)) (encPair encP encNat) encBool :=
    computableInPolyTime_isTPBool.comp (hG.prod hC)
  have hcomp : ComputableInPolyTime
      (fun q : ((Cslib.Complexity.Graph × List ℕ) × List ℕ) × ℕ =>
        q.1.1.2.all fun x => (compOf q.1.1.1 q.1.2 q.2).all (q.1.1.1.adjBool x))
      (encPair encP encNat) encBool :=
    ComputableInPolyTime.allWith
      (encP := encPair encGraph (encList encNat))
      (par := fun q : ((Cslib.Complexity.Graph × List ℕ) × List ℕ) × ℕ =>
        (q.1.1.1, compOf q.1.1.1 q.1.2 q.2))
      (list := fun q : ((Cslib.Complexity.Graph × List ℕ) × List ℕ) × ℕ => q.1.1.2)
      hallC (hG.prod hC) (by fun_prop)
  exact ComputableInPolyTime.filterWith
    (encP := encP)
    (par := fun p : (Cslib.Complexity.Graph × List ℕ) × List ℕ => p)
    (list := fun p : (Cslib.Complexity.Graph × List ℕ) × List ℕ => p.2)
    (ComputableInPolyTime.bool_and.comp (htp.prod hcomp))
    (by fun_prop) (by fun_prop)

/-- Helper: filtering out elements contained in a second list is polytime. -/
private theorem computableInPolyTime_filterNotContains :
    ComputableInPolyTime (fun p : List ℕ × List ℕ => p.1.filter fun v => !p.2.contains v)
      (encPair (encList encNat) (encList encNat)) (encList encNat) :=
  ComputableInPolyTime.filterWith
    (encP := encList encNat)
    (par := fun p : List ℕ × List ℕ => p.2)
    (list := fun p : List ℕ × List ℕ => p.1)
    (test := fun q : List ℕ × ℕ => !q.1.contains q.2)
    (ComputableInPolyTime.bool_not.comp
      (ComputableInPolyTime.contains
        (ComputableInPolyTime.fst _ _) (ComputableInPolyTime.snd _ _)))
    (ComputableInPolyTime.snd _ _) (ComputableInPolyTime.fst _ _)

@[fun_prop]
theorem computableInPolyTime_disconnModule :
    ComputableInPolyTime (fun p : ((Cslib.Complexity.Graph × List ℕ) × ℕ) × ℕ =>
      disconnModule p.1.1.1 p.1.1.2 p.1.2 p.2)
      (encPair (encPair (encPair encGraph (encList encNat)) encNat) encNat) (encList encNat) := by
  let encIn := encPair (encPair (encPair encGraph (encList encNat)) encNat) encNat
  have hG : ComputableInPolyTime
      (fun p : ((Cslib.Complexity.Graph × List ℕ) × ℕ) × ℕ => p.1.1.1) encIn encGraph := by
    fun_prop
  have hvs : ComputableInPolyTime
      (fun p : ((Cslib.Complexity.Graph × List ℕ) × ℕ) × ℕ => p.1.1.2)
      encIn (encList encNat) := by fun_prop
  have hS : ComputableInPolyTime
      (fun p : ((Cslib.Complexity.Graph × List ℕ) × ℕ) × ℕ =>
        p.1.1.2.filter fun x => p.1.1.1.adjBool p.1.2 x && p.1.1.1.adjBool p.2 x)
      encIn (encList encNat) :=
    ComputableInPolyTime.filterWith
      (encP := encPair (encPair encGraph encNat) encNat)
      (par := fun p : ((Cslib.Complexity.Graph × List ℕ) × ℕ) × ℕ => ((p.1.1.1, p.1.2), p.2))
      (list := fun p : ((Cslib.Complexity.Graph × List ℕ) × ℕ) × ℕ => p.1.1.2)
      (test := fun q : ((Cslib.Complexity.Graph × ℕ) × ℕ) × ℕ =>
        q.1.1.1.adjBool q.1.1.2 q.2 && q.1.1.1.adjBool q.1.2 q.2)
      (by fun_prop) (by fun_prop) hvs
  have hR : ComputableInPolyTime
      (fun p : ((Cslib.Complexity.Graph × List ℕ) × ℕ) × ℕ =>
        let S := p.1.1.2.filter fun x => p.1.1.1.adjBool p.1.2 x && p.1.1.1.adjBool p.2 x
        p.1.1.2.filter fun x => !S.contains x) encIn (encList encNat) :=
    computableInPolyTime_filterNotContains.comp (hvs.prod hS)
  have hres := computableInPolyTime_disconnModuleFilter.comp ((hG.prod hS).prod hR)
  convert hres using 1
  funext p
  rfl

/-! ### Complement graph (`compGraph`) and Rule 3 (`stepRule3`) -/

/-- Complement graph on a vertex list `M`, with strictly oriented edges `u < v` and non-adjacent in
`G`. -/
@[expose] def compGraph (G : Cslib.Complexity.Graph) (M : List ℕ) : Cslib.Complexity.Graph :=
  ⟨M, M.flatMap fun u => (M.filter fun v => decide (u < v) && !G.adjBool u v).map fun v => (u, v)⟩

theorem compGraph_adj_iff (G : Cslib.Complexity.Graph) {M : List ℕ} {u v : ℕ}
    (hu : u ∈ M) (hv : v ∈ M) :
    (compGraph G M).toSimpleGraph.Adj u v ↔ u ≠ v ∧ ¬ G.toSimpleGraph.Adj u v := by
  have hmem : ∀ x y, (x, y) ∈ (compGraph G M).edges ↔
      x ∈ M ∧ y ∈ M ∧ x < y ∧ ¬ G.toSimpleGraph.Adj x y := by
    intro x y
    simp only [compGraph, List.mem_flatMap, List.mem_map, List.mem_filter, Bool.and_eq_true,
      decide_eq_true_eq, Bool.not_eq_true', Graph.adjBool_eq_false_iff, Prod.mk.injEq]
    constructor
    · rintro ⟨a, ha, b, ⟨hb, hlt, hna⟩, rfl, rfl⟩; exact ⟨ha, hb, hlt, hna⟩
    · rintro ⟨hx, hy, hlt, hna⟩; exact ⟨x, hx, y, ⟨hy, hlt, hna⟩, rfl, rfl⟩
  rw [Graph.toSimpleGraph_adj, hmem, hmem]
  constructor
  · rintro ⟨hne, ⟨_, _, _, hna⟩ | ⟨_, _, _, hna⟩⟩
    · exact ⟨hne, hna⟩
    · exact ⟨hne, fun h ↦ hna h.symm⟩
  · rintro ⟨hne, hna⟩
    refine ⟨hne, ?_⟩
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact Or.inl ⟨hu, hv, hlt, hna⟩
    · exact Or.inr ⟨hv, hu, hgt, fun h ↦ hna h.symm⟩

@[fun_prop]
theorem computableInPolyTime_compGraph :
    ComputableInPolyTime (fun p : Cslib.Complexity.Graph × List ℕ => compGraph p.1 p.2)
      (encPair encGraph (encList encNat)) encGraph := by
  unfold compGraph
  refine encGraph_mk_polyTime (by fun_prop) ?_
  have htest : ComputableInPolyTime
      (fun r : (Cslib.Complexity.Graph × ℕ) × ℕ =>
        decide (r.1.2 < r.2) && !r.1.1.adjBool r.1.2 r.2)
      (encPair (encPair encGraph encNat) encNat) encBool :=
    ComputableInPolyTime.bool_and.comp
      ((ComputableInPolyTime.binary_lt' (by fun_prop) (by fun_prop)).prod
        (ComputableInPolyTime.bool_not.comp (by fun_prop)))
  have hfilt : ComputableInPolyTime
      (fun q : (Cslib.Complexity.Graph × List ℕ) × ℕ =>
        q.1.2.filter fun v => decide (q.2 < v) && !q.1.1.adjBool q.2 v)
      (encPair (encPair encGraph (encList encNat)) encNat) (encList encNat) :=
    ComputableInPolyTime.filterWith
      (encP := encPair encGraph encNat)
      (par := fun q : (Cslib.Complexity.Graph × List ℕ) × ℕ => (q.1.1, q.2))
      (list := fun q : (Cslib.Complexity.Graph × List ℕ) × ℕ => q.1.2)
      htest (by fun_prop) (by fun_prop)
  have hmap : ComputableInPolyTime
      (fun q : (Cslib.Complexity.Graph × List ℕ) × ℕ =>
        (q.1.2.filter fun v => decide (q.2 < v) && !q.1.1.adjBool q.2 v).map fun v => (q.2, v))
      (encPair (encPair encGraph (encList encNat)) encNat) (encList (encPair encNat encNat)) :=
    ComputableInPolyTime.mapWith
      (encP := encNat)
      (par := fun q : (Cslib.Complexity.Graph × List ℕ) × ℕ => q.2)
      (list := fun q : (Cslib.Complexity.Graph × List ℕ) × ℕ =>
        q.1.2.filter fun v => decide (q.2 < v) && !q.1.1.adjBool q.2 v)
      (f := fun r : ℕ × ℕ => (r.1, r.2))
      (by fun_prop) (by fun_prop) hfilt
  exact ComputableInPolyTime.flatMapWith
    (encP := encPair encGraph (encList encNat))
    (par := fun p : Cslib.Complexity.Graph × List ℕ => p)
    (list := fun p : Cslib.Complexity.Graph × List ℕ => p.2)
    hmap (by fun_prop) (by fun_prop)

/-- Executable Rule 3 trigger test for a candidate module `M` of `G[vs]`. -/
@[expose] def rule3Triggers (G : Cslib.Complexity.Graph) (k_cap : ℕ) (vs M : List ℕ) : Bool :=
  isModuleBool G vs M && isTPBool G M && decide (2 * (k_cap + 1) < M.length) &&
    decide (k_cap + 1 ≤ (compGraph G M).maximumMatching.length)

/-- Vertices deleted when `M` triggers Rule 3: `M` minus the endpoints of the first `k_cap + 1`
edges of `(compGraph G M).maximumMatching`. -/
@[expose] def rule3Del (G : Cslib.Complexity.Graph) (k_cap : ℕ) (M : List ℕ) : List ℕ :=
  let kept := ((compGraph G M).maximumMatching.take (k_cap + 1)).flatMap fun e => [e.1, e.2]
  M.filter fun v => !kept.contains v

/-- All pair-generated module candidates for Rule 3. -/
@[expose] def rule3Candidates (G : Cslib.Complexity.Graph) (vs : List ℕ) : List (List ℕ) :=
  vs.flatMap fun u => vs.flatMap fun v => [minModule G vs u v, disconnModule G vs u v]

/-- One step of **Rule 3**. -/
@[expose] def stepRule3 (G : Cslib.Complexity.Graph) (k_cap : ℕ) (vs : List ℕ) : List ℕ :=
  match (rule3Candidates G vs).find? (rule3Triggers G k_cap vs) with
  | some M =>
    let del := rule3Del G k_cap M
    vs.filter fun v => !del.contains v
  | none => vs

theorem rule3Candidates_sublist (G : Cslib.Complexity.Graph) (vs : List ℕ) {M : List ℕ}
    (hM : M ∈ rule3Candidates G vs) : M.Sublist vs := by
  simp only [rule3Candidates, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at hM
  rcases hM with ⟨u, _, v, _, rfl | rfl⟩
  · exact minModule_sublist G vs u v
  · exact disconnModule_sublist G vs u v

theorem stepRule3_sublist (G : Cslib.Complexity.Graph) (k_cap : ℕ) (vs : List ℕ) :
    (stepRule3 G k_cap vs).Sublist vs := by
  unfold stepRule3
  cases (rule3Candidates G vs).find? (rule3Triggers G k_cap vs) with
  | none => exact List.Sublist.refl vs
  | some M => exact List.filter_sublist

/-- Extracting an anti-matching of size `r` from `r` edges of `(compGraph G M).maximumMatching`. -/
private theorem exists_antiMatching_of_maximumMatching (G : Cslib.Complexity.Graph)
    {vs M : List ℕ} (hM : M.Sublist vs) (r : ℕ)
    (hr : r ≤ (compGraph G M).maximumMatching.length) :
    let kept := ((compGraph G M).maximumMatching.take r).flatMap fun e => [e.1, e.2]
    ∃ D : Finset (Sym2 {v : ℕ // v ∈ vs}),
      IsAntiMatching (inducedVerts G vs) D ∧
      (∀ e ∈ D, ∀ x ∈ e, x.1 ∈ M) ∧
      D.card = r ∧
      ∀ x : {v : ℕ // v ∈ vs}, x ∈ antiMatchingVerts D ↔ x.1 ∈ kept := by
  classical
  intro kept
  let CG := compGraph G M
  have hmatch : CG.maximumMatchingSubgraph.IsMatching :=
    (Graph.maximumMatchingSubgraph_isMaximumMatching CG).1
  let pos := CG.maximumMatchingPositions.take r
  have hpos_len : pos.length = r := by
    have h1 : CG.maximumMatching.length = CG.maximumMatchingPositions.length := by
      simp [Graph.maximumMatching, Graph.edgesAtPositions]
    rw [List.length_take, ← h1]; exact min_eq_left hr
  have hpos_nd : pos.Nodup := (Graph.nodup_maximumMatchingPositions CG).take
  have hpos_mem : ∀ i ∈ pos, i ∈ CG.maximumMatchingPositions := fun _ hi ↦ List.mem_of_mem_take hi
  have hpos_in_sub : ∀ i ∈ pos, i ∈ Graph.positions CG.maximumMatchingSubgraph := fun i hi ↦ by
    have hlt : ∀ j ∈ CG.maximumMatchingPositions.toFinset, j < CG.edgeList.length := fun _ hj ↦
      Graph.maximumMatchingPositions_lt (List.mem_toFinset.mp hj)
    rw [Graph.maximumMatchingSubgraph, Graph.positions_matchingOfPositions hlt]
    exact List.mem_toFinset.mpr (hpos_mem i hi)
  have hedge_info : ∀ i ∈ pos,
      let e := CG.edgeList.getD i (0, 0)
      e.1 ∈ M ∧ e.2 ∈ M ∧ e.1 ≠ e.2 ∧ ¬ G.toSimpleGraph.Adj e.1 e.2 := by
    intro i hi
    have he_mem : CG.edgeList.getD i (0, 0) ∈ CG.maximumMatching :=
      List.mem_map.mpr ⟨i, hpos_mem i hi, rfl⟩
    obtain ⟨he_edges, hne, h1M, h2M⟩ := Graph.of_mem_maximumMatching he_mem
    have hadj : CG.toSimpleGraph.Adj (CG.edgeList.getD i (0, 0)).1
        (CG.edgeList.getD i (0, 0)).2 :=
      Graph.toSimpleGraph_adj.mpr ⟨hne, Or.inl he_edges⟩
    exact ⟨h1M, h2M, hne, ((compGraph_adj_iff G h1M h2M).mp hadj).2⟩
  let f : {i // i ∈ pos.toFinset} → Sym2 {v : ℕ // v ∈ vs} := fun ⟨i, hi⟩ ↦
    let hi' := List.mem_toFinset.mp hi
    let e := CG.edgeList.getD i (0, 0)
    s(⟨e.1, hM.subset (hedge_info i hi').1⟩, ⟨e.2, hM.subset (hedge_info i hi').2.1⟩)
  let D : Finset (Sym2 {v : ℕ // v ∈ vs}) := pos.toFinset.attach.image f
  have hdisj_pos : ∀ i ∈ pos, ∀ j ∈ pos, i ≠ j →
      let ei := CG.edgeList.getD i (0, 0)
      let ej := CG.edgeList.getD j (0, 0)
      ei.1 ≠ ej.1 ∧ ei.1 ≠ ej.2 ∧ ei.2 ≠ ej.1 ∧ ei.2 ≠ ej.2 := by
    intro i hi j hj hne
    have hpi := hpos_in_sub i hi
    have hpj := hpos_in_sub j hj
    have hinfo_i := hedge_info i hi
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro heq
      rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD] at heq
      exact hne (Graph.positions_unique hmatch _ hinfo_i.1 i hpi j hpj
        (by simp [Graph.incident]) (by simp [Graph.incident, ← heq]))
    · intro heq
      rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD] at heq
      exact hne (Graph.positions_unique hmatch _ hinfo_i.1 i hpi j hpj
        (by simp [Graph.incident]) (by simp [Graph.incident, ← heq]))
    · intro heq
      rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD] at heq
      exact hne (Graph.positions_unique hmatch _ hinfo_i.2.1 i hpi j hpj
        (by simp [Graph.incident]) (by simp [Graph.incident, ← heq]))
    · intro heq
      rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD] at heq
      exact hne (Graph.positions_unique hmatch _ hinfo_i.2.1 i hpi j hpj
        (by simp [Graph.incident]) (by simp [Graph.incident, ← heq]))
  have hf_inj : Function.Injective f := by
    rintro ⟨i, hi⟩ ⟨j, hj⟩ heq
    by_contra hne
    have hne' : i ≠ j := fun h ↦ hne (Subtype.ext h)
    have hdisj := hdisj_pos i (List.mem_toFinset.mp hi) j (List.mem_toFinset.mp hj) hne'
    simp only [f, Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk, Subtype.mk.injEq] at heq
    rcases heq with ⟨h1, _⟩ | ⟨h1, _⟩
    · exact hdisj.1 h1
    · exact hdisj.2.1 h1
  have hD_card : D.card = r := by
    rw [Finset.card_image_of_injective _ hf_inj, Finset.card_attach,
      List.toFinset_card_of_nodup hpos_nd, hpos_len]
  have hD_am : IsAntiMatching (inducedVerts G vs) D := by
    refine ⟨?_, ?_⟩
    · intro e he
      rcases Finset.mem_image.mp he with ⟨⟨i, hi⟩, _, rfl⟩
      refine ⟨?_, ?_⟩
      · simp only [f, Sym2.mk_isDiag_iff, Subtype.mk.injEq]
        exact (hedge_info i (List.mem_toFinset.mp hi)).2.2.1
      · exact (hedge_info i (List.mem_toFinset.mp hi)).2.2.2
    · intro e₁ he₁ e₂ he₂ hne x hx₁ hx₂
      rcases Finset.mem_image.mp he₁ with ⟨⟨i, hi⟩, _, rfl⟩
      rcases Finset.mem_image.mp he₂ with ⟨⟨j, hj⟩, _, rfl⟩
      have hij : i ≠ j := fun h ↦
        hne (congrArg f (show (⟨i, hi⟩ : {x // x ∈ pos.toFinset}) = ⟨j, hj⟩ from Subtype.ext h))
      have hdisj := hdisj_pos i (List.mem_toFinset.mp hi) j (List.mem_toFinset.mp hj) hij
      simp only [f, Sym2.mem_iff] at hx₁ hx₂
      rcases hx₁ with rfl | rfl <;> rcases hx₂ with h | h
      · exact hdisj.1 (congrArg Subtype.val h)
      · exact hdisj.2.1 (congrArg Subtype.val h)
      · exact hdisj.2.2.1 (congrArg Subtype.val h)
      · exact hdisj.2.2.2 (congrArg Subtype.val h)
  have hDM : ∀ e ∈ D, ∀ x ∈ e, x.1 ∈ M := by
    intro e he x hx
    rcases Finset.mem_image.mp he with ⟨⟨i, hi⟩, _, rfl⟩
    simp only [f, Sym2.mem_iff] at hx
    rcases hx with rfl | rfl
    · exact (hedge_info i (List.mem_toFinset.mp hi)).1
    · exact (hedge_info i (List.mem_toFinset.mp hi)).2.1
  have hverts : ∀ x : {v : ℕ // v ∈ vs}, x ∈ antiMatchingVerts D ↔ x.1 ∈ kept := by
    intro x
    rw [mem_antiMatchingVerts]
    simp only [D, Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists, List.mem_toFinset,
      kept, Graph.maximumMatching, Graph.edgesAtPositions, ← List.map_take, List.mem_flatMap,
      List.mem_map, List.mem_cons, List.not_mem_nil, or_false]
    constructor
    · rintro ⟨_, ⟨i, hi, rfl⟩, hx⟩
      refine ⟨CG.edgeList.getD i (0, 0), ⟨i, hi, rfl⟩, ?_⟩
      simp only [f, Sym2.mem_iff] at hx
      rcases hx with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr rfl
    · rintro ⟨_, ⟨i, hi, rfl⟩, h1 | h2⟩
      · refine ⟨f ⟨i, List.mem_toFinset.mpr hi⟩, ⟨i, hi, rfl⟩, ?_⟩
        simp only [f, Sym2.mem_iff]; left; exact Subtype.ext h1
      · refine ⟨f ⟨i, List.mem_toFinset.mpr hi⟩, ⟨i, hi, rfl⟩, ?_⟩
        simp only [f, Sym2.mem_iff]; right; exact Subtype.ext h2
  exact ⟨D, hD_am, hDM, hD_card, hverts⟩

theorem stepRule3_length_lt_of_ne (G : Cslib.Complexity.Graph) (k_cap : ℕ) {vs : List ℕ}
    (hnd : vs.Nodup) (hne : stepRule3 G k_cap vs ≠ vs) :
    (stepRule3 G k_cap vs).length < vs.length := by
  unfold stepRule3 at hne ⊢
  cases hfind : (rule3Candidates G vs).find? (rule3Triggers G k_cap vs) with
  | none => rw [hfind] at hne; exact (hne rfl).elim
  | some M =>
    dsimp only
    have hM_mem := List.mem_of_find?_eq_some hfind
    have hM_sub : M.Sublist vs := rule3Candidates_sublist G vs hM_mem
    have htrig := List.find?_some hfind
    simp only [rule3Triggers, Bool.and_eq_true, decide_eq_true_eq] at htrig
    obtain ⟨⟨⟨_, _⟩, hM_gt⟩, hmat_ge⟩ := htrig
    let kept := ((compGraph G M).maximumMatching.take (k_cap + 1)).flatMap fun e => [e.1, e.2]
    have hkept_len : kept.length = 2 * (k_cap + 1) := by
      simp only [kept, List.length_flatMap, List.length_cons, List.length_nil, Nat.reduceAdd,
        List.map_const', List.sum_replicate, smul_eq_mul, List.length_take, min_eq_left hmat_ge]
      omega
    have hdel_ne : ∃ u ∈ M, u ∉ kept := by
      by_contra hno; push Not at hno
      have hsub : M.toFinset ⊆ kept.toFinset := fun x hx ↦
        List.mem_toFinset.mpr (hno x (List.mem_toFinset.mp hx))
      have h1 := Finset.card_le_card hsub
      rw [List.toFinset_card_of_nodup (hnd.sublist hM_sub)] at h1
      have h2 := List.toFinset_card_le kept
      omega
    obtain ⟨u, huM, hu_not⟩ := hdel_ne
    have hu_del : u ∈ rule3Del G k_cap M := by
      simp only [rule3Del, List.mem_filter, Bool.not_eq_true', Bool.eq_false_iff, ne_eq,
        List.contains_iff_mem]
      exact ⟨huM, hu_not⟩
    exact length_filter_not_contains_lt (hM_sub.subset huM) hu_del

theorem stepRule3_safe (G : Cslib.Complexity.Graph) {n k : ℕ} {vs : List ℕ}
    (hlen : vs.length ≤ n) :
    let k_cap := min n k
    (HasKEditing (inducedVerts G vs) k ↔ HasKEditing (inducedVerts G (stepRule3 G k_cap vs)) k) ∧
    (HasKDeletion (inducedVerts G vs) k ↔ HasKDeletion (inducedVerts G (stepRule3 G k_cap vs)) k) ∧
    (HasKCompletion (inducedVerts G vs) k ↔
      HasKCompletion (inducedVerts G (stepRule3 G k_cap vs)) k) := by
  intro k_cap
  unfold stepRule3
  cases hfind : (rule3Candidates G vs).find? (rule3Triggers G k_cap vs) with
  | none => exact ⟨Iff.rfl, Iff.rfl, Iff.rfl⟩
  | some M =>
    have hM_sub : M.Sublist vs := rule3Candidates_sublist G vs (List.mem_of_find?_eq_some hfind)
    have htrig := List.find?_some hfind
    simp only [rule3Triggers, Bool.and_eq_true, decide_eq_true_eq] at htrig
    obtain ⟨⟨⟨hmod_b, htp_b⟩, hM_gt⟩, hmat_ge⟩ := htrig
    have hM_le : M.length ≤ vs.length := hM_sub.length_le
    have hk_eq : k_cap = k := by simp only [k_cap]; omega
    let Mset : Set {v : ℕ // v ∈ vs} := {x | x.1 ∈ M}
    have hmod : (inducedVerts G vs).IsModule Mset :=
      (isModuleBool_eq_true_iff G hM_sub.subset).mp hmod_b
    have hisoM : inducedVerts G M ≃g (inducedVerts G vs).induce Mset := {
      toFun := fun x ↦ ⟨⟨x.1, hM_sub.subset x.2⟩, x.2⟩
      invFun := fun y ↦ ⟨y.1.1, y.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_rel_iff' := Iff.rfl }
    have htp : IsTriviallyPerfect ((inducedVerts G vs).induce Mset) :=
      ((isTPBool_eq_true_iff G M).mp htp_b).of_embedding hisoM.symm.toEmbedding
    obtain ⟨D, hD_am, hDM, hDcard, hDverts⟩ :=
      exists_antiMatching_of_maximumMatching G hM_sub (k_cap + 1) hmat_ge
    have hsafe := lem_moduleTP (k := k) hmod htp hD_am hDM (by omega)
    have hdel_eq : (Mset \ (antiMatchingVerts D : Set {v : ℕ // v ∈ vs}))ᶜ =
        ({x : {v : ℕ // v ∈ vs} | x.1 ∈ rule3Del G k_cap M}ᶜ) := by
      ext x
      simp only [Mset, rule3Del, Set.mem_compl_iff, Set.mem_sdiff, Set.mem_ofPred_eq,
        Finset.mem_coe, hDverts x, List.mem_filter, Bool.not_eq_true', Bool.eq_false_iff,
        ne_eq, List.contains_iff_mem]
    have hiso_rem : (inducedVerts G vs).induce
        (Mset \ (antiMatchingVerts D : Set {v : ℕ // v ∈ vs}))ᶜ ≃g
        inducedVerts G (vs.filter fun v => !(rule3Del G k_cap M).contains v) := by
      rw [hdel_eq]
      exact isoInducedFilterNotContains G vs (rule3Del G k_cap M)
    have htr := hasKProblems_iff_of_iso hiso_rem k
    exact ⟨hsafe.1.trans htr.1, hsafe.2.1.trans htr.2.1, hsafe.2.2.trans htr.2.2⟩

/-- Helper: any `(k + 1)`-anti-matching in `G[M]` gives
`k + 1 ≤ (compGraph G M).maximumMatching.length`. -/
private theorem le_maximumMatching_of_antiMatching (G : Cslib.Complexity.Graph)
    {vs M : List ℕ} (hM_sub : M.Sublist vs) {r : ℕ}
    {D : Finset (Sym2 {v : ℕ // v ∈ vs})} (hD : IsAntiMatching (inducedVerts G vs) D)
    (hDM : ∀ e ∈ D, ∀ x ∈ e, x.1 ∈ M) (hDcard : r ≤ D.card) :
    r ≤ (compGraph G M).maximumMatching.length := by
  classical
  let CG := compGraph G M
  let S : CG.induced.Subgraph := {
    verts := {x : {v : ℕ // v ∈ M} | ∃ e ∈ D, (⟨x.1, hM_sub.subset x.2⟩ : {v // v ∈ vs}) ∈ e}
    Adj := fun x y ↦ s(⟨x.1, hM_sub.subset x.2⟩, ⟨y.1, hM_sub.subset y.2⟩) ∈ D
    adj_sub := fun {x y} h ↦ by
      have hne : x.1 ≠ y.1 := fun heq ↦
        (hD.1 _ h).1 (Sym2.mk_isDiag_iff.mpr (Subtype.ext heq))
      have hna : ¬ G.toSimpleGraph.Adj x.1 y.1 := (hD.1 _ h).2
      exact (compGraph_adj_iff G x.2 y.2).mpr ⟨hne, hna⟩
    edge_vert := fun {x y} h ↦ ⟨_, h, Sym2.mem_mk_left _ _⟩
    symm := ⟨fun {x y} h ↦ by rwa [Sym2.eq_swap]⟩ }
  have hS_match : S.IsMatching := by
    rintro x ⟨e, heD, hxe⟩
    rcases e with ⟨a, b⟩
    have haM : a.1 ∈ M := hDM s(a, b) heD a (Sym2.mem_mk_left _ _)
    have hbM : b.1 ∈ M := hDM s(a, b) heD b (Sym2.mem_mk_right _ _)
    have huniq : ∀ y : {v // v ∈ M}, S.Adj x y →
        ∀ z : {v // v ∈ M}, S.Adj x z → y = z := by
      intro y hxy z hxz
      let xv : {v // v ∈ vs} := ⟨x.1, hM_sub.subset x.2⟩
      let yv : {v // v ∈ vs} := ⟨y.1, hM_sub.subset y.2⟩
      let zv : {v // v ∈ vs} := ⟨z.1, hM_sub.subset z.2⟩
      have heq_e : s(xv, yv) = s(xv, zv) := by
        by_contra hne
        exact hD.2 hxy hxz hne xv (Sym2.mem_mk_left _ _) (Sym2.mem_mk_left _ _)
      simp only [Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk,
        xv, yv, zv, Subtype.mk.injEq] at heq_e
      rcases heq_e with ⟨_, hyz⟩ | ⟨hxy', hxz'⟩
      · exact Subtype.ext hyz
      · exact Subtype.ext (hxz'.trans hxy')
    simp only [Sym2.mem_iff] at hxe
    rcases hxe with hx_eq | hx_eq
    · refine ⟨⟨b.1, hbM⟩, ?_, fun y hy ↦ huniq y hy ⟨b.1, hbM⟩ ?_⟩
      · change s(⟨x.1, hM_sub.subset x.2⟩, ⟨b.1, hM_sub.subset hbM⟩) ∈ D
        have : (⟨x.1, hM_sub.subset x.2⟩ : {v // v ∈ vs}) = a := hx_eq
        rw [this]; exact heD
      · change s(⟨x.1, hM_sub.subset x.2⟩, ⟨b.1, hM_sub.subset hbM⟩) ∈ D
        have : (⟨x.1, hM_sub.subset x.2⟩ : {v // v ∈ vs}) = a := hx_eq
        rw [this]; exact heD
    · refine ⟨⟨a.1, haM⟩, ?_, fun y hy ↦ huniq y hy ⟨a.1, haM⟩ ?_⟩
      · change s(⟨x.1, hM_sub.subset x.2⟩, ⟨a.1, hM_sub.subset haM⟩) ∈ D
        have : (⟨x.1, hM_sub.subset x.2⟩ : {v // v ∈ vs}) = b := hx_eq
        rw [this, Sym2.eq_swap]; exact heD
      · change s(⟨x.1, hM_sub.subset x.2⟩, ⟨a.1, hM_sub.subset haM⟩) ∈ D
        have : (⟨x.1, hM_sub.subset x.2⟩ : {v // v ∈ vs}) = b := hx_eq
        rw [this, Sym2.eq_swap]; exact heD
  have hcard_eq : D.card ≤ S.edgeSet.ncard := by
    let g : Sym2 {v // v ∈ M} → Sym2 {v // v ∈ vs} :=
      Sym2.map fun x ↦ ⟨x.1, hM_sub.subset x.2⟩
    have hg_inj : Function.Injective g := Sym2.map.injective fun _ _ h ↦
      Subtype.ext (Subtype.mk.inj h)
    have hD_sub : (D : Set (Sym2 {v // v ∈ vs})) ⊆ g '' S.edgeSet := by
      intro e he
      rcases e with ⟨a, b⟩
      have haM : a.1 ∈ M := hDM s(a, b) he a (Sym2.mem_mk_left _ _)
      have hbM : b.1 ∈ M := hDM s(a, b) he b (Sym2.mem_mk_right _ _)
      refine ⟨s(⟨a.1, haM⟩, ⟨b.1, hbM⟩), ?_, ?_⟩
      · exact he
      · simp [g, Sym2.map_mk]
    calc D.card = (D : Set _).ncard := (Set.ncard_coe_finset D).symm
      _ ≤ (g '' S.edgeSet).ncard := Set.ncard_le_ncard hD_sub (Set.toFinite _)
      _ = S.edgeSet.ncard := Set.ncard_image_of_injective _ hg_inj
  exact (hDcard.trans hcard_eq).trans (Graph.maximumMatching_cardinality CG S hS_match)

/-- Completeness helper: if `M` is a disconnected TP module of `G[vs]` containing a
`(k+1)`-anti-matching `D` with `|M| > 2(k+1)`, then `disconnModule G vs u v` triggers Rule 3 for
some `u, v ∈ vs`. -/
private theorem exists_disconnModule_triggers (G : Cslib.Complexity.Graph)
    {vs : List ℕ} (hnd : vs.Nodup) {k_cap : ℕ}
    {M : Set {v : ℕ // v ∈ vs}} (hM_mod : (inducedVerts G vs).IsModule M)
    (hM_tp : IsTriviallyPerfect ((inducedVerts G vs).induce M))
    (hM_disc : ¬ ((inducedVerts G vs).induce M).Connected)
    {D : Finset (Sym2 {v : ℕ // v ∈ vs})} (hD : IsAntiMatching (inducedVerts G vs) D)
    (hDM : ∀ e ∈ D, ∀ x ∈ e, x ∈ M) (hDcard : k_cap + 1 ≤ D.card)
    (hM_gt : 2 * (k_cap + 1) < M.ncard) :
    ∃ u ∈ vs, ∃ v ∈ vs, rule3Triggers G k_cap vs (disconnModule G vs u v) = true := by
  classical
  have hM_ne : M.Nonempty := Set.nonempty_of_ncard_ne_zero (by omega)
  have : Nonempty M := Set.Nonempty.to_subtype hM_ne
  have hex_uv : ∃ u : M, ∃ v : M, ¬ ((inducedVerts G vs).induce M).Reachable u v := by
    by_contra hno; push Not at hno
    exact hM_disc ⟨hno⟩
  obtain ⟨⟨u, huM⟩, ⟨v, hvM⟩, hnot_reach⟩ := hex_uv
  let S := vs.filter fun x => G.adjBool u.1 x && G.adjBool v.1 x
  let R := vs.filter fun x => !S.contains x
  let Mstar := disconnModule G vs u.1 v.1
  have hMstar_def : Mstar = R.filter fun w =>
      let C := compOf G R w
      isTPBool G C && S.all fun x => C.all (G.adjBool x) := rfl
  have hS_spec : ∀ x (hx : x ∈ vs), x ∈ S ↔
      (⟨x, hx⟩ : {w // w ∈ vs}) ∉ M ∧ ∀ m ∈ M, G.toSimpleGraph.Adj m.1 x := by
    intro x hx
    simp only [S, List.mem_filter, Bool.and_eq_true, Graph.adjBool_eq_true_iff]
    constructor
    · rintro ⟨_, hux, hvx⟩
      have hxM : (⟨x, hx⟩ : {w // w ∈ vs}) ∉ M := fun hxM' ↦
        hnot_reach ((SimpleGraph.Adj.reachable (G := (inducedVerts G vs).induce M)
          (u := ⟨u, huM⟩) (v := ⟨⟨x, hx⟩, hxM'⟩) hux).trans
          (SimpleGraph.Adj.reachable (G := (inducedVerts G vs).induce M)
            (u := ⟨⟨x, hx⟩, hxM'⟩) (v := ⟨v, hvM⟩) hvx.symm))
      refine ⟨hxM, fun m hmM ↦ ?_⟩
      exact ((hM_mod hxM huM hmM).mp hux.symm).symm
    · rintro ⟨_, hall⟩
      exact ⟨hx, hall u huM, hall v hvM⟩
  have hM_sub_R : ∀ m ∈ M, m.1 ∈ R := by
    intro m hmM
    simp only [R, List.mem_filter, Bool.not_eq_true', Bool.eq_false_iff, ne_eq,
      List.contains_iff_mem]
    exact ⟨m.2, fun hS ↦ ((hS_spec m.1 m.2).mp hS).1 hmM⟩
  have hC_sub_M : ∀ m ∈ M, ∀ w ∈ compOf G R m.1,
      ∃ hw : w ∈ vs, (⟨w, hw⟩ : {v // v ∈ vs}) ∈ M := by
    intro m hmM w hw
    obtain ⟨hwR, ⟨p⟩⟩ := (mem_compOf_iff G (hM_sub_R m hmM)).mp hw
    have hwalk : ∀ {a b : {x // x ∈ R}} (q : (inducedVerts G R).Walk a b),
        (⟨a.1, (List.filter_sublist.subset a.2)⟩ : {v // v ∈ vs}) ∈ M →
        (⟨b.1, (List.filter_sublist.subset b.2)⟩ : {v // v ∈ vs}) ∈ M := by
      intro a b q
      induction q with
      | nil => exact id
      | @cons a b c hab _ ih =>
        intro haM
        have hbvs : b.1 ∈ vs := List.filter_sublist.subset b.2
        have hbM : (⟨b.1, hbvs⟩ : {v // v ∈ vs}) ∈ M := by
          by_contra hbnot
          have hS_b : b.1 ∈ S := (hS_spec b.1 hbvs).mpr ⟨hbnot, fun m' hm' ↦
            ((hM_mod hbnot haM hm').mp hab.symm).symm⟩
          have hbR := (List.mem_filter.mp b.2).2
          simp [hS_b] at hbR
        exact ih hbM
    exact ⟨List.filter_sublist.subset hwR, hwalk p hmM⟩
  have hM_sub_Mstar : ∀ m ∈ M, m.1 ∈ Mstar := by
    intro m hmM
    have hmR : m.1 ∈ R := hM_sub_R m hmM
    rw [hMstar_def, List.mem_filter]
    simp only [Bool.and_eq_true, List.all_eq_true, Graph.adjBool_eq_true_iff]
    refine ⟨hmR, ?_, ?_⟩
    · rw [isTPBool_eq_true_iff]
      let emb : inducedVerts G (compOf G R m.1) ↪g (inducedVerts G vs).induce M := {
        toFun := fun x ↦ ⟨⟨x.1, (hC_sub_M m hmM x.1 x.2).1⟩, (hC_sub_M m hmM x.1 x.2).2⟩
        inj' := fun _ _ h ↦ Subtype.ext (congrArg (fun z ↦ z.1.1) h)
        map_rel_iff' := Iff.rfl }
      exact hM_tp.of_embedding emb
    · intro x hxS w hwC
      have hxvs : x ∈ vs := List.filter_sublist.subset hxS
      obtain ⟨hwvs, hwM⟩ := hC_sub_M m hmM w hwC
      exact (((hS_spec x hxvs).mp hxS).2 ⟨w, hwvs⟩ hwM).symm
  have hMstar_sub : Mstar.Sublist vs := disconnModule_sublist G vs u.1 v.1
  have hMstar_mod : (inducedVerts G vs).IsModule {x : {w // w ∈ vs} | x.1 ∈ Mstar} := by
    intro ⟨x, hx⟩ hxM ⟨a, ha⟩ ⟨b, hb⟩ haM hbM
    simp only [Set.mem_ofPred_eq] at hxM haM hbM
    simp only [inducedVerts_adj]
    by_cases hxS : x ∈ S
    · have hadj : ∀ w ∈ Mstar, G.toSimpleGraph.Adj x w := fun w hw ↦ by
        rw [hMstar_def, List.mem_filter] at hw
        simp only [Bool.and_eq_true, List.all_eq_true, Graph.adjBool_eq_true_iff] at hw
        exact hw.2.2 x hxS w ((mem_compOf_iff G hw.1).mpr ⟨hw.1, SimpleGraph.Reachable.refl _⟩)
      exact iff_of_true (hadj a haM) (hadj b hbM)
    · have hxR : x ∈ R := List.mem_filter.mpr ⟨hx, by simp [hxS]⟩
      have hna : ∀ w ∈ Mstar, ¬ G.toSimpleGraph.Adj x w := fun w hw hxw ↦ by
        rw [hMstar_def, List.mem_filter] at hw
        have hcomp_eq : ∀ z, z ∈ compOf G R x ↔ z ∈ compOf G R w := fun z ↦ by
          simp only [mem_compOf_iff G hxR, mem_compOf_iff G hw.1]
          exact ⟨fun ⟨hz, hr⟩ ↦ ⟨hz, (SimpleGraph.Adj.reachable (G := inducedVerts G R)
              (u := ⟨w, hw.1⟩) (v := ⟨x, hxR⟩) hxw.symm).trans hr⟩,
            fun ⟨hz, hr⟩ ↦ ⟨hz, (SimpleGraph.Adj.reachable (G := inducedVerts G R)
              (u := ⟨x, hxR⟩) (v := ⟨w, hw.1⟩) hxw).trans hr⟩⟩
        have hCeq : compOf G R x = compOf G R w :=
          eq_of_sublist_nodup (hnd.sublist List.filter_sublist)
            (compOf_sublist G R x) (compOf_sublist G R w) hcomp_eq
        have hx_in : x ∈ Mstar := by
          rw [hMstar_def, List.mem_filter]
          exact ⟨hxR, hCeq ▸ hw.2⟩
        exact hxM hx_in
      exact iff_of_false (hna a haM) (hna b hbM)
  have hMstar_tp : IsTriviallyPerfect (inducedVerts G Mstar) := by
    rw [isTriviallyPerfect_iff_isP4C4Free]
    have hcomp_tp : ∀ w ∈ Mstar, IsTriviallyPerfect (inducedVerts G (compOf G R w)) := fun w hw ↦ by
      rw [hMstar_def, List.mem_filter] at hw
      simp only [Bool.and_eq_true] at hw
      exact (isTPBool_eq_true_iff G _).mp hw.2.1
    have hmem_R : ∀ w ∈ Mstar, w ∈ R := fun w hw ↦ (List.mem_filter.mp (hMstar_def ▸ hw)).1
    refine ⟨?_, ?_⟩
    · rintro ⟨a, ha⟩ ⟨b, hb⟩ ⟨c, hc⟩ ⟨d, hd⟩ ⟨hab, hbc, hcd, hac, had, hbd⟩
      have hta := isTriviallyPerfect_iff_isP4C4Free.mp (hcomp_tp a ha)
      have haR := hmem_R a ha; have hbR := hmem_R b hb
      have hcR := hmem_R c hc; have hdR := hmem_R d hd
      have r_ab : (inducedVerts G R).Reachable ⟨a, haR⟩ ⟨b, hbR⟩ := SimpleGraph.Adj.reachable hab
      have r_bc : (inducedVerts G R).Reachable ⟨b, hbR⟩ ⟨c, hcR⟩ := SimpleGraph.Adj.reachable hbc
      have r_cd : (inducedVerts G R).Reachable ⟨c, hcR⟩ ⟨d, hdR⟩ := SimpleGraph.Adj.reachable hcd
      have haC : a ∈ compOf G R a := (mem_compOf_iff G haR).mpr ⟨haR, SimpleGraph.Reachable.refl _⟩
      have hbC : b ∈ compOf G R a := (mem_compOf_iff G haR).mpr ⟨hbR, r_ab⟩
      have hcC : c ∈ compOf G R a := (mem_compOf_iff G haR).mpr ⟨hcR, r_ab.trans r_bc⟩
      have hdC : d ∈ compOf G R a := (mem_compOf_iff G haR).mpr ⟨hdR, (r_ab.trans r_bc).trans r_cd⟩
      exact hta.1 ⟨a, haC⟩ ⟨b, hbC⟩ ⟨c, hcC⟩ ⟨d, hdC⟩ ⟨hab, hbc, hcd, hac, had, hbd⟩
    · rintro ⟨a, ha⟩ ⟨b, hb⟩ ⟨c, hc⟩ ⟨d, hd⟩ ⟨hab, hbc, hcd, hda, hac, hbd, hne_ac, hne_bd⟩
      have hta := isTriviallyPerfect_iff_isP4C4Free.mp (hcomp_tp a ha)
      have haR := hmem_R a ha; have hbR := hmem_R b hb
      have hcR := hmem_R c hc; have hdR := hmem_R d hd
      have r_ab : (inducedVerts G R).Reachable ⟨a, haR⟩ ⟨b, hbR⟩ := SimpleGraph.Adj.reachable hab
      have r_bc : (inducedVerts G R).Reachable ⟨b, hbR⟩ ⟨c, hcR⟩ := SimpleGraph.Adj.reachable hbc
      have r_cd : (inducedVerts G R).Reachable ⟨c, hcR⟩ ⟨d, hdR⟩ := SimpleGraph.Adj.reachable hcd
      have haC : a ∈ compOf G R a := (mem_compOf_iff G haR).mpr ⟨haR, SimpleGraph.Reachable.refl _⟩
      have hbC : b ∈ compOf G R a := (mem_compOf_iff G haR).mpr ⟨hbR, r_ab⟩
      have hcC : c ∈ compOf G R a := (mem_compOf_iff G haR).mpr ⟨hcR, r_ab.trans r_bc⟩
      have hdC : d ∈ compOf G R a := (mem_compOf_iff G haR).mpr ⟨hdR, (r_ab.trans r_bc).trans r_cd⟩
      exact hta.2 ⟨a, haC⟩ ⟨b, hbC⟩ ⟨c, hcC⟩ ⟨d, hdC⟩
        ⟨hab, hbc, hcd, hda, hac, hbd,
          fun h ↦ hne_ac (Subtype.ext (Subtype.mk.inj h)),
          fun h ↦ hne_bd (Subtype.ext (Subtype.mk.inj h))⟩
  have hMstar_gt : 2 * (k_cap + 1) < Mstar.length := by
    have hle : M.ncard ≤ ({x : {w // w ∈ vs} | x.1 ∈ Mstar} : Set _).ncard :=
      Set.ncard_le_ncard (fun x hx ↦ hM_sub_Mstar x hx) (Set.toFinite _)
    rw [ncard_sublist_eq_length hMstar_sub hnd] at hle
    omega
  have hmat_ge : k_cap + 1 ≤ (compGraph G Mstar).maximumMatching.length :=
    le_maximumMatching_of_antiMatching G hMstar_sub hD
      (fun e he x hx ↦ hM_sub_Mstar x (hDM e he x hx)) hDcard
  refine ⟨u.1, u.2, v.1, v.2, ?_⟩
  simp only [rule3Triggers, Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨⟨⟨(isModuleBool_eq_true_iff G hMstar_sub.subset).mpr hMstar_mod,
    (isTPBool_eq_true_iff G Mstar).mpr hMstar_tp⟩, hMstar_gt⟩, hmat_ge⟩

theorem stepRule3_fixed_iff (G : Cslib.Complexity.Graph) {n k : ℕ} {vs : List ℕ}
    (hnd : vs.Nodup) (hlen : vs.length ≤ n) :
    stepRule3 G (min n k) vs = vs ↔ ReducedRule3 (inducedVerts G vs) k := by
  classical
  set k_cap := min n k
  constructor
  · intro hfix M hM_mod hM_tp D hD hDM hDcard
    have hM_le_vs : M.ncard ≤ vs.length := by
      have h1 : M.ncard ≤ (Set.univ : Set {v : ℕ // v ∈ vs}).ncard :=
        Set.ncard_le_ncard (Set.subset_univ _) (Set.toFinite _)
      rw [Set.ncard_univ, Nat.card_eq_fintype_card, card_subtype_mem_list hnd] at h1
      exact h1
    have hVD_sub_M : (antiMatchingVerts D : Set {v // v ∈ vs}) ⊆ M := fun x hx ↦ by
      obtain ⟨e, heD, hxe⟩ := mem_antiMatchingVerts.mp hx
      exact hDM e heD x hxe
    have hVD_card : (antiMatchingVerts D : Set {v // v ∈ vs}).ncard = 2 * D.card := by
      rw [Set.ncard_coe_finset, card_antiMatchingVerts hD]
    -- Show `M ⊆ V(D)` by showing `M.ncard ≤ 2 * D.card` (actually `M.ncard ≤ (V(D)).ncard`).
    suffices hle : M.ncard ≤ (antiMatchingVerts D : Set {v // v ∈ vs}).ncard by
      exact (Set.eq_of_subset_of_ncard_le hVD_sub_M hle (Set.toFinite _)).symm.subset
    by_contra hgt; push Not at hgt
    have hk_eq : k_cap = k := by
      have : 2 * D.card < M.ncard := hVD_card ▸ hgt
      omega
    have hM_gt : 2 * (k_cap + 1) < M.ncard := by
      have : 2 * D.card < M.ncard := hVD_card ▸ hgt
      omega
    have hno_trig : ∀ M' ∈ rule3Candidates G vs, rule3Triggers G k_cap vs M' = false := by
      intro M' hM'
      by_contra htrue
      simp only [Bool.not_eq_false] at htrue
      have hsome : ((rule3Candidates G vs).find? (rule3Triggers G k_cap vs)).isSome = true :=
        List.find?_isSome.mpr ⟨M', hM', htrue⟩
      cases hfind : (rule3Candidates G vs).find? (rule3Triggers G k_cap vs) with
      | none => simp [hfind] at hsome
      | some M'' =>
        have hM''_sub := rule3Candidates_sublist G vs (List.mem_of_find?_eq_some hfind)
        have htrig'' := List.find?_some hfind
        simp only [rule3Triggers, Bool.and_eq_true, decide_eq_true_eq] at htrig''
        obtain ⟨⟨⟨_, _⟩, hgt''⟩, hmat''⟩ := htrig''
        let kept := ((compGraph G M'').maximumMatching.take (k_cap + 1)).flatMap
          fun e => [e.1, e.2]
        have hkept_len : kept.length = 2 * (k_cap + 1) := by
          simp only [kept, List.length_flatMap, List.length_cons, List.length_nil, Nat.reduceAdd,
            List.map_const', List.sum_replicate, smul_eq_mul, List.length_take, min_eq_left hmat'']
          omega
        have hdel_ne : ∃ w ∈ M'', w ∉ kept := by
          by_contra hno; push Not at hno
          have h1 := Finset.card_le_card (s := M''.toFinset) (t := kept.toFinset)
            fun x hx ↦ List.mem_toFinset.mpr (hno x (List.mem_toFinset.mp hx))
          rw [List.toFinset_card_of_nodup (hnd.sublist hM''_sub)] at h1
          have h2 := List.toFinset_card_le kept; omega
        obtain ⟨w, hwM'', hw_not⟩ := hdel_ne
        have hw_del : w ∈ rule3Del G k_cap M'' := by
          simp only [rule3Del, List.mem_filter, Bool.not_eq_true', Bool.eq_false_iff, ne_eq,
            List.contains_iff_mem]
          exact ⟨hwM'', hw_not⟩
        have hlt' := length_filter_not_contains_lt (hM''_sub.subset hwM'') hw_del
        have heq' : vs.filter (fun v => !(rule3Del G k_cap M'').contains v) = vs := by
          simpa [stepRule3, hfind] using hfix
        rw [heq'] at hlt'; omega
    by_cases hconn : ((inducedVerts G vs).induce M).Connected
    · let U : Set {v : ℕ // v ∈ vs} :=
        {u ∈ M | ∀ m ∈ M, m ≠ u → (inducedVerts G vs).Adj u m}
      have hM_ne : M.Nonempty := Set.nonempty_of_ncard_ne_zero (by omega)
      have : Nonempty M := Set.Nonempty.to_subtype hM_ne
      have hU_ne : U.Nonempty := by
        obtain ⟨⟨u, huM⟩, hu_univ⟩ := exists_universal_of_connected_isTriviallyPerfect hconn hM_tp
        exact ⟨u, huM, fun m hmM hne ↦ hu_univ ⟨m, hmM⟩ (fun h ↦ hne (congrArg Subtype.val h))⟩
      let M' : Set {v : ℕ // v ∈ vs} := M \ U
      have hDM' : ∀ e ∈ D, ∀ x ∈ e, x ∈ M' := by
        intro e he x hx
        refine ⟨hDM e he x hx, fun hxU ↦ ?_⟩
        rcases e with ⟨a, b⟩
        have hne : a ≠ b := fun h ↦ (hD.1 s(a, b) he).1 (Sym2.mk_isDiag_iff.mpr h)
        have hna : ¬ (inducedVerts G vs).Adj a b := (hD.1 s(a, b) he).2
        simp only [Sym2.mem_iff] at hx
        rcases hx with rfl | rfl
        · exact hna (hxU.2 b (hDM s(x, b) he b (Sym2.mem_mk_right _ _)) hne.symm)
        · exact hna ((hxU.2 a (hDM s(a, x) he a (Sym2.mem_mk_left _ _)) hne).symm)
      have hM'_mod : (inducedVerts G vs).IsModule M' := by
        intro x hxM' a b haM' hbM'
        by_cases hxM : x ∈ M
        · have hxU : x ∈ U := by by_contra hxnot; exact hxM' ⟨hxM, hxnot⟩
          exact iff_of_true
            (hxU.2 a haM'.1 (fun h ↦ haM'.2 (h ▸ hxU)))
            (hxU.2 b hbM'.1 (fun h ↦ hbM'.2 (h ▸ hxU)))
        · exact hM_mod hxM haM'.1 hbM'.1
      have hM'_tp : IsTriviallyPerfect ((inducedVerts G vs).induce M') := by
        let emb : (inducedVerts G vs).induce M' ↪g (inducedVerts G vs).induce M := {
          toFun := fun x ↦ ⟨x.1, x.2.1⟩
          inj' := fun _ _ h ↦ Subtype.ext (Subtype.mk.inj h)
          map_rel_iff' := Iff.rfl }
        exact hM_tp.of_embedding emb
      have hM'_ge : 2 * (k_cap + 1) ≤ M'.ncard := by
        have hsub : (antiMatchingVerts D : Set {v // v ∈ vs}) ⊆ M' := fun x hx ↦ by
          obtain ⟨e, heD, hxe⟩ := mem_antiMatchingVerts.mp hx
          exact hDM' e heD x hxe
        have h1 := Set.ncard_le_ncard hsub (Set.toFinite _)
        rw [Set.ncard_coe_finset, card_antiMatchingVerts hD] at h1
        omega
      have hM'_ne : M'.Nonempty := Set.nonempty_of_ncard_ne_zero (by omega)
      have : Nonempty M' := Set.Nonempty.to_subtype hM'_ne
      have hM'_disc : ¬ ((inducedVerts G vs).induce M').Connected := by
        intro hc'
        obtain ⟨⟨w, hwM'⟩, hw_univ⟩ := exists_universal_of_connected_isTriviallyPerfect hc' hM'_tp
        apply hwM'.2
        refine ⟨hwM'.1, fun m hmM hne ↦ ?_⟩
        by_cases hmU : m ∈ U
        · exact (hmU.2 w hwM'.1 hne.symm).symm
        · exact hw_univ ⟨m, hmM, hmU⟩ (fun h ↦ hne (congrArg Subtype.val h))
      by_cases hM'_gt : 2 * (k_cap + 1) < M'.ncard
      · obtain ⟨u, hu, v, hv, htr⟩ := exists_disconnModule_triggers G hnd hM'_mod hM'_tp hM'_disc
          hD hDM' (by omega) hM'_gt
        have hmem : disconnModule G vs u v ∈ rule3Candidates G vs := by
          simp only [rule3Candidates, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false]
          exact ⟨u, hu, v, hv, Or.inr rfl⟩
        rw [hno_trig _ hmem] at htr; cases htr
      · obtain ⟨u, huU⟩ := hU_ne
        have hex_disc : ∃ v₁ : M', ∃ v₂ : M',
            ¬ ((inducedVerts G vs).induce M').Reachable v₁ v₂ := by
          by_contra hno; push Not at hno
          exact hM'_disc ⟨hno⟩
        obtain ⟨⟨v₁, hv₁M'⟩, ⟨v₂, hv₂M'⟩, hnot_r⟩ := hex_disc
        let T : Set {v : ℕ // v ∈ vs} := insert u M'
        have hT_mod : (inducedVerts G vs).IsModule T := by
          intro x hxT a b haT hbT
          by_cases hxM : x ∈ M
          · have hxU : x ∈ U := by by_contra hnot; exact hxT (Or.inr ⟨hxM, hnot⟩)
            have haM : a ∈ M := haT.elim (· ▸ huU.1) (·.1)
            have hbM : b ∈ M := hbT.elim (· ▸ huU.1) (·.1)
            exact iff_of_true (hxU.2 a haM (fun h ↦ hxT (h ▸ haT)))
              (hxU.2 b hbM (fun h ↦ hxT (h ▸ hbT)))
          · exact hM_mod hxM (haT.elim (· ▸ huU.1) (·.1)) (hbT.elim (· ▸ huU.1) (·.1))
        let MM := minModule G vs u.1 v₁.1
        have hMM_sub : MM.Sublist vs := minModule_sublist G vs u.1 v₁.1
        have hMM_mod : (inducedVerts G vs).IsModule {x : {w // w ∈ vs} | x.1 ∈ MM} :=
          isModule_minModule G hnd u.1 v₁.1
        have hMM_sub_T : ∀ w ∈ MM, ∃ hw : w ∈ vs, (⟨w, hw⟩ : {v // v ∈ vs}) ∈ T :=
          minModule_subset_of_isModule G hT_mod ⟨u.2, Or.inl rfl⟩ ⟨v₁.2, Or.inr hv₁M'⟩
        have hu_in_MM : u.1 ∈ MM :=
          mem_modCloseStep_iter_mono G vs _ List.filter_sublist vs.length
            (List.mem_filter.mpr ⟨u.2, by simp⟩)
        have hv₁_in_MM : v₁.1 ∈ MM :=
          mem_modCloseStep_iter_mono G vs _ List.filter_sublist vs.length
            (List.mem_filter.mpr ⟨v₁.2, by simp⟩)
        have hM'_sub_MM : ∀ w ∈ M', w.1 ∈ MM := by
          intro w hwM'
          have hna_v₁v₂ : ¬ (inducedVerts G vs).Adj v₁ v₂ := fun h ↦
            hnot_r (SimpleGraph.Adj.reachable (G := (inducedVerts G vs).induce M')
              (u := ⟨v₁, hv₁M'⟩) (v := ⟨v₂, hv₂M'⟩) h)
          have hv₂_in_MM : v₂.1 ∈ MM := by
            by_contra hv₂_not
            have h1 := (hMM_mod hv₂_not hu_in_MM hv₁_in_MM).mp
              (huU.2 v₂ hv₂M'.1 (fun h ↦ hv₂M'.2 (h ▸ huU))).symm
            exact hna_v₁v₂ h1.symm
          by_contra hw_not
          have huw : (inducedVerts G vs).Adj w u :=
            (huU.2 w hwM'.1 (fun h ↦ hwM'.2 (h ▸ huU))).symm
          have hwv₁ : (inducedVerts G vs).Adj w v₁ :=
            (hMM_mod hw_not hu_in_MM hv₁_in_MM).mp huw
          have hwv₂ : (inducedVerts G vs).Adj w v₂ :=
            (hMM_mod hw_not hu_in_MM hv₂_in_MM).mp huw
          exact hnot_r ((SimpleGraph.Adj.reachable (G := (inducedVerts G vs).induce M')
            (u := ⟨v₁, hv₁M'⟩) (v := ⟨w, hwM'⟩) hwv₁.symm).trans
            (SimpleGraph.Adj.reachable (G := (inducedVerts G vs).induce M')
              (u := ⟨w, hwM'⟩) (v := ⟨v₂, hv₂M'⟩) hwv₂))
        have hMM_tp : IsTriviallyPerfect (inducedVerts G MM) := by
          let emb : inducedVerts G MM ↪g (inducedVerts G vs).induce M := {
            toFun := fun x ↦ ⟨⟨x.1, (hMM_sub_T x.1 x.2).1⟩,
              (hMM_sub_T x.1 x.2).2.elim (· ▸ huU.1) (·.1)⟩
            inj' := fun _ _ h ↦ Subtype.ext (congrArg (fun z ↦ z.1.1) h)
            map_rel_iff' := Iff.rfl }
          exact hM_tp.of_embedding emb
        have hMM_gt : 2 * (k_cap + 1) < MM.length := by
          have hT_sub_MM : T ⊆ {x : {w // w ∈ vs} | x.1 ∈ MM} := fun x hx ↦
            hx.elim (· ▸ hu_in_MM) (hM'_sub_MM x)
          have h1 := Set.ncard_le_ncard hT_sub_MM (Set.toFinite _)
          rw [ncard_sublist_eq_length hMM_sub hnd] at h1
          have hT_card : T.ncard = M'.ncard + 1 :=
            Set.ncard_insert_of_notMem (fun h ↦ h.2 huU) (Set.toFinite _)
          omega
        have hmat_ge : k_cap + 1 ≤ (compGraph G MM).maximumMatching.length :=
          le_maximumMatching_of_antiMatching G hMM_sub hD
            (fun e he x hx ↦ hM'_sub_MM x (hDM' e he x hx)) (by omega)
        have htr : rule3Triggers G k_cap vs MM = true := by
          simp only [rule3Triggers, Bool.and_eq_true, decide_eq_true_eq]
          exact ⟨⟨⟨(isModuleBool_eq_true_iff G hMM_sub.subset).mpr hMM_mod,
            (isTPBool_eq_true_iff G MM).mpr hMM_tp⟩, hMM_gt⟩, hmat_ge⟩
        have hmem : MM ∈ rule3Candidates G vs := by
          simp only [rule3Candidates, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false]
          exact ⟨u.1, u.2, v₁.1, v₁.2, Or.inl rfl⟩
        rw [hno_trig _ hmem] at htr; cases htr
    · obtain ⟨u, hu, v, hv, htr⟩ := exists_disconnModule_triggers G hnd hM_mod hM_tp hconn
        hD hDM (by omega) hM_gt
      have hmem : disconnModule G vs u v ∈ rule3Candidates G vs := by
        simp only [rule3Candidates, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false]
        exact ⟨u, hu, v, hv, Or.inr rfl⟩
      rw [hno_trig _ hmem] at htr; cases htr
  · intro hR3
    unfold stepRule3
    cases hfind : (rule3Candidates G vs).find? (rule3Triggers G k_cap vs) with
    | none => rfl
    | some M =>
      exfalso
      have hM_sub := rule3Candidates_sublist G vs (List.mem_of_find?_eq_some hfind)
      have htrig := List.find?_some hfind
      simp only [rule3Triggers, Bool.and_eq_true, decide_eq_true_eq] at htrig
      obtain ⟨⟨⟨hmod_b, htp_b⟩, hM_gt⟩, hmat_ge⟩ := htrig
      have hM_le : M.length ≤ vs.length := hM_sub.length_le
      have hk_eq : k_cap = k := by omega
      let Mset : Set {v : ℕ // v ∈ vs} := {x | x.1 ∈ M}
      have hmod := (isModuleBool_eq_true_iff G hM_sub.subset).mp hmod_b
      have hisoM : inducedVerts G M ≃g (inducedVerts G vs).induce Mset := {
        toFun := fun x ↦ ⟨⟨x.1, hM_sub.subset x.2⟩, x.2⟩
        invFun := fun y ↦ ⟨y.1.1, y.2⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl
        map_rel_iff' := Iff.rfl }
      have htp : IsTriviallyPerfect ((inducedVerts G vs).induce Mset) :=
        ((isTPBool_eq_true_iff G M).mp htp_b).of_embedding hisoM.symm.toEmbedding
      obtain ⟨D, hD_am, hDM, hDcard, _⟩ :=
        exists_antiMatching_of_maximumMatching G hM_sub (k_cap + 1) hmat_ge
      have hsub := hR3 Mset hmod htp D hD_am hDM (by omega)
      have hle := Set.ncard_le_ncard hsub (Set.toFinite _)
      rw [ncard_sublist_eq_length hM_sub hnd, Set.ncard_coe_finset,
        card_antiMatchingVerts hD_am, hDcard] at hle
      omega

@[fun_prop]
theorem computableInPolyTime_rule3Triggers :
    ComputableInPolyTime (fun p : ((Cslib.Complexity.Graph × ℕ) × List ℕ) × List ℕ =>
      rule3Triggers p.1.1.1 p.1.1.2 p.1.2 p.2)
      (encPair (encPair (encPair encGraph encUnary) (encList encNat)) (encList encNat))
      encBool := by
  unfold rule3Triggers
  let encIn := encPair (encPair (encPair encGraph encUnary) (encList encNat)) (encList encNat)
  have hG : ComputableInPolyTime
      (fun p : ((Cslib.Complexity.Graph × ℕ) × List ℕ) × List ℕ => p.1.1.1) encIn encGraph := by
    fun_prop
  have hvs : ComputableInPolyTime
      (fun p : ((Cslib.Complexity.Graph × ℕ) × List ℕ) × List ℕ => p.1.2)
      encIn (encList encNat) := by fun_prop
  have hM : ComputableInPolyTime
      (fun p : ((Cslib.Complexity.Graph × ℕ) × List ℕ) × List ℕ => p.2)
      encIn (encList encNat) := by fun_prop
  have hmod : ComputableInPolyTime
      (fun p : ((Cslib.Complexity.Graph × ℕ) × List ℕ) × List ℕ =>
        isModuleBool p.1.1.1 p.1.2 p.2) encIn encBool :=
    computableInPolyTime_isModuleBool.comp ((hG.prod hvs).prod hM)
  have htp : ComputableInPolyTime
      (fun p : ((Cslib.Complexity.Graph × ℕ) × List ℕ) × List ℕ => isTPBool p.1.1.1 p.2)
      encIn encBool :=
    computableInPolyTime_isTPBool.comp (hG.prod hM)
  have hk1 : ComputableInPolyTime
      (fun p : ((Cslib.Complexity.Graph × ℕ) × List ℕ) × List ℕ => p.1.1.2 + 1) encIn encUnary :=
    ComputableInPolyTime.unary_add' (by fun_prop) (ComputableInPolyTime.const 1)
  have h2k1 : ComputableInPolyTime
      (fun p : ((Cslib.Complexity.Graph × ℕ) × List ℕ) × List ℕ => 2 * (p.1.1.2 + 1))
      encIn encUnary :=
    ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const 2) hk1
  have hMlen : ComputableInPolyTime
      (fun p : ((Cslib.Complexity.Graph × ℕ) × List ℕ) × List ℕ => p.2.length) encIn encUnary :=
    (ComputableInPolyTime.length_list encNat).comp hM
  have hgt : ComputableInPolyTime
      (fun p : ((Cslib.Complexity.Graph × ℕ) × List ℕ) × List ℕ =>
        decide (2 * (p.1.1.2 + 1) < p.2.length)) encIn encBool :=
    ComputableInPolyTime.unary_lt' h2k1 hMlen
  have hmat : ComputableInPolyTime
      (fun p : ((Cslib.Complexity.Graph × ℕ) × List ℕ) × List ℕ =>
        (compGraph p.1.1.1 p.2).maximumMatching) encIn Graph.encMatching :=
    Graph.computableInPolyTime_maximumMatching.comp
      (computableInPolyTime_compGraph.comp (hG.prod hM))
  have hmatlen : ComputableInPolyTime
      (fun p : ((Cslib.Complexity.Graph × ℕ) × List ℕ) × List ℕ =>
        (compGraph p.1.1.1 p.2).maximumMatching.length) encIn encUnary :=
    (ComputableInPolyTime.length_list (encPair encNat encNat)).comp hmat
  have hle : ComputableInPolyTime
      (fun p : ((Cslib.Complexity.Graph × ℕ) × List ℕ) × List ℕ =>
        decide (p.1.1.2 + 1 ≤ (compGraph p.1.1.1 p.2).maximumMatching.length)) encIn encBool :=
    ComputableInPolyTime.unary_le' hk1 hmatlen
  exact ComputableInPolyTime.bool_and.comp
    ((ComputableInPolyTime.bool_and.comp
      ((ComputableInPolyTime.bool_and.comp (hmod.prod htp)).prod hgt)).prod hle)

@[fun_prop]
theorem computableInPolyTime_rule3Del :
    ComputableInPolyTime (fun p : (Cslib.Complexity.Graph × ℕ) × List ℕ =>
      rule3Del p.1.1 p.1.2 p.2)
      (encPair (encPair encGraph encUnary) (encList encNat)) (encList encNat) := by
  let encIn := encPair (encPair encGraph encUnary) (encList encNat)
  have hG : ComputableInPolyTime
      (fun p : (Cslib.Complexity.Graph × ℕ) × List ℕ => p.1.1) encIn encGraph := by fun_prop
  have hM : ComputableInPolyTime
      (fun p : (Cslib.Complexity.Graph × ℕ) × List ℕ => p.2) encIn (encList encNat) := by fun_prop
  have hmat : ComputableInPolyTime
      (fun p : (Cslib.Complexity.Graph × ℕ) × List ℕ => (compGraph p.1.1 p.2).maximumMatching)
      encIn Graph.encMatching :=
    Graph.computableInPolyTime_maximumMatching.comp
      (computableInPolyTime_compGraph.comp (hG.prod hM))
  have hk1 : ComputableInPolyTime
      (fun p : (Cslib.Complexity.Graph × ℕ) × List ℕ => p.1.2 + 1) encIn encUnary :=
    ComputableInPolyTime.unary_add' (by fun_prop) (ComputableInPolyTime.const 1)
  have htake : ComputableInPolyTime
      (fun p : (Cslib.Complexity.Graph × ℕ) × List ℕ =>
        (compGraph p.1.1 p.2).maximumMatching.take (p.1.2 + 1)) encIn Graph.encMatching :=
    ComputableInPolyTime.listTakeWithInput hmat hk1
  have hpair2 : ComputableInPolyTime
      (fun q : ((Cslib.Complexity.Graph × ℕ) × List ℕ) × (ℕ × ℕ) => [q.2.1, q.2.2])
      (encPair encIn (encPair encNat encNat)) (encList encNat) :=
    (ComputableInPolyTime.cons encNat).comp
      ((by fun_prop : ComputableInPolyTime
        (fun q : ((Cslib.Complexity.Graph × ℕ) × List ℕ) × (ℕ × ℕ) => q.2.1) _ _).prod
        ((ComputableInPolyTime.cons encNat).comp
          ((by fun_prop : ComputableInPolyTime
            (fun q : ((Cslib.Complexity.Graph × ℕ) × List ℕ) × (ℕ × ℕ) => q.2.2) _ _).prod
            (ComputableInPolyTime.const []))))
  have hkept : ComputableInPolyTime
      (fun p : (Cslib.Complexity.Graph × ℕ) × List ℕ =>
        ((compGraph p.1.1 p.2).maximumMatching.take (p.1.2 + 1)).flatMap fun e => [e.1, e.2])
      encIn (encList encNat) :=
    ComputableInPolyTime.flatMapWithInput htake hpair2
  have hres := computableInPolyTime_filterNotContains.comp (hM.prod hkept)
  convert hres using 1
  funext p
  rfl

@[fun_prop]
theorem computableInPolyTime_rule3Candidates :
    ComputableInPolyTime (fun p : Cslib.Complexity.Graph × List ℕ => rule3Candidates p.1 p.2)
      (encPair encGraph (encList encNat)) (encList (encList encNat)) := by
  unfold rule3Candidates
  have hpair : ComputableInPolyTime
      (fun q : ((Cslib.Complexity.Graph × List ℕ) × ℕ) × ℕ =>
        [minModule q.1.1.1 q.1.1.2 q.1.2 q.2, disconnModule q.1.1.1 q.1.1.2 q.1.2 q.2])
      (encPair (encPair (encPair encGraph (encList encNat)) encNat) encNat)
      (encList (encList encNat)) :=
    (ComputableInPolyTime.cons (encList encNat)).comp
      (computableInPolyTime_minModule.prod
        ((ComputableInPolyTime.cons (encList encNat)).comp
          (computableInPolyTime_disconnModule.prod (ComputableInPolyTime.const []))))
  have hinner : ComputableInPolyTime
      (fun q : (Cslib.Complexity.Graph × List ℕ) × ℕ =>
        q.1.2.flatMap fun v => [minModule q.1.1 q.1.2 q.2 v, disconnModule q.1.1 q.1.2 q.2 v])
      (encPair (encPair encGraph (encList encNat)) encNat) (encList (encList encNat)) :=
    ComputableInPolyTime.flatMapWith
      (encP := encPair (encPair encGraph (encList encNat)) encNat)
      (par := fun q : (Cslib.Complexity.Graph × List ℕ) × ℕ => q)
      (list := fun q : (Cslib.Complexity.Graph × List ℕ) × ℕ => q.1.2)
      hpair (by fun_prop) (by fun_prop)
  exact ComputableInPolyTime.flatMapWith
    (encP := encPair encGraph (encList encNat))
    (par := fun p : Cslib.Complexity.Graph × List ℕ => p)
    (list := fun p : Cslib.Complexity.Graph × List ℕ => p.2)
    hinner (by fun_prop) (by fun_prop)

private theorem stepRule3_eq_elim :
    (fun p : (Cslib.Complexity.Graph × ℕ) × List ℕ =>
        ((rule3Candidates p.1.1 p.2).find? (fun M => rule3Triggers p.1.1 p.1.2 p.2 M)).elim p.2
          (fun M => p.2.filter fun v => !(rule3Del p.1.1 p.1.2 M).contains v)) =
      (fun p : (Cslib.Complexity.Graph × ℕ) × List ℕ => stepRule3 p.1.1 p.1.2 p.2) := by
  funext p
  unfold stepRule3
  generalize (rule3Candidates p.1.1 p.2).find? (rule3Triggers p.1.1 p.1.2 p.2) = opt
  cases opt <;> rfl

theorem computableInPolyTime_stepRule3 :
    ComputableInPolyTime (fun p : (Cslib.Complexity.Graph × ℕ) × List ℕ =>
      stepRule3 p.1.1 p.1.2 p.2)
      (encPair (encPair encGraph encUnary) (encList encNat)) (encList encNat) :=
  let hG := (ComputableInPolyTime.fst encGraph encUnary).comp
    (ComputableInPolyTime.fst (encPair encGraph encUnary) (encList encNat))
  let hvs := ComputableInPolyTime.snd (encPair encGraph encUnary) (encList encNat)
  let hcand := computableInPolyTime_rule3Candidates.comp (hG.prod hvs)
  let hfind := ComputableInPolyTime.findWithInput
    (test := fun (p : (Cslib.Complexity.Graph × ℕ) × List ℕ) M =>
      rule3Triggers p.1.1 p.1.2 p.2 M)
    hcand computableInPolyTime_rule3Triggers
  let hqvs := hvs.comp
    (ComputableInPolyTime.fst (encPair (encPair encGraph encUnary) (encList encNat))
      (encList encNat))
  let hqGk := (ComputableInPolyTime.fst (encPair encGraph encUnary) (encList encNat)).comp
    (ComputableInPolyTime.fst (encPair (encPair encGraph encUnary) (encList encNat))
      (encList encNat))
  let hqM := ComputableInPolyTime.snd (encPair (encPair encGraph encUnary) (encList encNat))
    (encList encNat)
  let hqdel := computableInPolyTime_rule3Del.comp (hqGk.prod hqM)
  let hbody := computableInPolyTime_filterNotContains.comp (hqvs.prod hqdel)
  let hres := hfind.optionElimWithInput
    (body := fun (p : (Cslib.Complexity.Graph × ℕ) × List ℕ) M =>
      p.2.filter fun v => !(rule3Del p.1.1 p.1.2 M).contains v) hvs hbody
  Eq.mp (congrArg (fun f => ComputableInPolyTime f
    (encPair (encPair encGraph encUnary) (encList encNat)) (encList encNat))
    stepRule3_eq_elim) hres

end Papers.arxiv_2306_16899

end
