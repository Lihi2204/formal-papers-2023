module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Waldo Galvez, Dylan Hyatt-Denesik, Afrouz
   Jabal Ameli, Laura Sanita, "Node Connectivity Augmentation of Highly Connected Graphs",
   arXiv:2311.17010, https://arxiv.org/abs/2311.17010. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Complexity.Classes.P
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.IntBinary
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Option
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Unary
public import Mathlib.Combinatorics.SimpleGraph.Finite
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Int.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Eq
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List.Size
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeLoops
import Mathlib.Data.List.GetD

/-!
# Canonical Encodings and Polynomial-Time Combinators

Shared encodings (`encAdjTable`, `encIntTable`, `encNatTable`, `encEdge`, `encEdgeList`), table
accessors (`adjAt`, `intCostAt`, `natCostAt`, `tableSimpleGraph`), encoding length bounds, and
reusable `Turing.MultiTapeTM.ComputableInPolyTime` combinators (`List.set`, `List.contains`,
`List.erase`, `List.consecutivePairs`, unary division/modulo/summation) used across the
polynomial-time algorithm certificates for `arXiv:2311.17010`.

## Main definitions

* `Papers.arxiv_2311_17010.encAdjTable`, `encIntTable`, `encNatTable`, `encEdge`, `encEdgeList`:
  standard encodings for Boolean adjacency matrices, binary `ℤ`/`ℕ` cost matrices, and unary edge
  lists.
* `Papers.arxiv_2311_17010.adjAt`, `intCostAt`, `natCostAt`, `tableSimpleGraph`: table accessors
  and the loopless simple graph induced by a Boolean adjacency table.

## Main results

* `Papers.arxiv_2311_17010.computableInPolyTime_adjAt`, `computableInPolyTime_intCostAt`,
  `computableInPolyTime_natCostAt`, `computableInPolyTime_unary_div'`,
  `computableInPolyTime_unary_mod'`, `computableInPolyTime_listSet`,
  `computableInPolyTime_listContains`, `computableInPolyTime_listErase`,
  `computableInPolyTime_consecutivePairs`, `computableInPolyTime_unary_sum`.
* `Papers.arxiv_2311_17010.length_encList_unary_le`, `length_encEdgeList_le`.
-/

public section

namespace Papers.arxiv_2311_17010

open Turing.MultiTapeTM ComputableInPolyTime

/-! ### Canonical Encodings and Table Accessors -/

/-- Row-major Boolean adjacency matrix encoding. -/
abbrev encAdjTable : List (List Bool) ↪ List Bool :=
  encList (encList encBool)

/-- Row-major binary integer (`ℤ`) cost matrix encoding. -/
abbrev encIntTable : List (List ℤ) ↪ List Bool :=
  encList (encList encIntBin)

/-- Row-major binary natural (`ℕ`) cost matrix encoding. -/
abbrev encNatTable : List (List ℕ) ↪ List Bool :=
  encList (encList encNat)

/-- Encoding of an edge `(u, v) : ℕ × ℕ` with unary vertex indices. -/
abbrev encEdge : ℕ × ℕ ↪ List Bool :=
  encPair encUnary encUnary

/-- Encoding of a list of edges with unary vertex indices. -/
abbrev encEdgeList : List (ℕ × ℕ) ↪ List Bool :=
  encList encEdge

/-- Read entry `(u, v)` of a Boolean adjacency table, defaulting out-of-bounds to `false`. -/
@[expose] def adjAt (a : List (List Bool)) (u v : ℕ) : Bool :=
  (a.getD u []).getD v false

/-- Read entry `(u, v)` of a binary `ℤ` cost table, defaulting out-of-bounds to `0`. -/
@[expose] def intCostAt (c : List (List ℤ)) (u v : ℕ) : ℤ :=
  (c.getD u []).getD v 0

/-- Read entry `(u, v)` of a binary `ℕ` cost table, defaulting out-of-bounds to `0`. -/
@[expose] def natCostAt (c : List (List ℕ)) (u v : ℕ) : ℕ :=
  (c.getD u []).getD v 0

/-- Symmetrized loopless simple graph on `Fin a.length` defined by a Boolean adjacency table `a`. -/
@[expose] def tableSimpleGraph (a : List (List Bool)) : SimpleGraph (Fin a.length) where
  Adj u v := u ≠ v ∧ (adjAt a u.1 v.1 = true ∨ adjAt a v.1 u.1 = true)
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- Decidable adjacency instance for `tableSimpleGraph a`. -/
instance instDecidableRelTableSimpleGraphAdj (a : List (List Bool)) :
    DecidableRel (tableSimpleGraph a).Adj :=
  fun u v => inferInstanceAs (Decidable (u ≠ v ∧ (adjAt a u.1 v.1 = true ∨ adjAt a v.1 u.1 = true)))

/-! ### Reusable Polynomial-Time Combinators -/

/-- `adjAt` is computable in polynomial time. -/
theorem computableInPolyTime_adjAt {γ : Type} {encIn : γ ↪ List Bool}
    {a : γ → List (List Bool)} {u v : γ → ℕ}
    (ha : ComputableInPolyTime a encIn encAdjTable)
    (hu : ComputableInPolyTime u encIn encUnary)
    (hv : ComputableInPolyTime v encIn encUnary) :
    ComputableInPolyTime (fun x => adjAt (a x) (u x) (v x)) encIn encBool :=
  listGetDWithInput (listGetDWithInput ha hu []) hv false

/-- `intCostAt` is computable in polynomial time. -/
theorem computableInPolyTime_intCostAt {γ : Type} {encIn : γ ↪ List Bool}
    {c : γ → List (List ℤ)} {u v : γ → ℕ}
    (hc : ComputableInPolyTime c encIn encIntTable)
    (hu : ComputableInPolyTime u encIn encUnary)
    (hv : ComputableInPolyTime v encIn encUnary) :
    ComputableInPolyTime (fun x => intCostAt (c x) (u x) (v x)) encIn encIntBin :=
  listGetDWithInput (listGetDWithInput hc hu []) hv 0

/-- `natCostAt` is computable in polynomial time. -/
theorem computableInPolyTime_natCostAt {γ : Type} {encIn : γ ↪ List Bool}
    {c : γ → List (List ℕ)} {u v : γ → ℕ}
    (hc : ComputableInPolyTime c encIn encNatTable)
    (hu : ComputableInPolyTime u encIn encUnary)
    (hv : ComputableInPolyTime v encIn encUnary) :
    ComputableInPolyTime (fun x => natCostAt (c x) (u x) (v x)) encIn encNat :=
  listGetDWithInput (listGetDWithInput hc hu []) hv 0

/-- Unary Euclidean division `a / b` is computable in polynomial time. -/
theorem computableInPolyTime_unary_div' {γ : Type} {encIn : γ ↪ List Bool}
    {left right : γ → ℕ}
    (hleft : ComputableInPolyTime left encIn encUnary)
    (hright : ComputableInPolyTime right encIn encUnary) :
    ComputableInPolyTime (fun x => left x / right x) encIn encUnary := by
  have hdiv : ComputableInPolyTime (fun x => left x / right x) encIn encNat :=
    binary_div' (unary_to_binary.comp hleft) (unary_to_binary.comp hright)
  have hmin : ComputableInPolyTime (fun x => min (left x) (left x / right x)) encIn encUnary :=
    binary_min_unary' hleft hdiv
  have hEq : (fun x => min (left x) (left x / right x)) = fun x => left x / right x :=
    funext fun x => min_eq_right (Nat.div_le_self (left x) (right x))
  rwa [hEq] at hmin

/-- Unary Euclidean remainder `a % b` is computable in polynomial time. -/
theorem computableInPolyTime_unary_mod' {γ : Type} {encIn : γ ↪ List Bool}
    {left right : γ → ℕ}
    (hleft : ComputableInPolyTime left encIn encUnary)
    (hright : ComputableInPolyTime right encIn encUnary) :
    ComputableInPolyTime (fun x => left x % right x) encIn encUnary := by
  have hmod : ComputableInPolyTime (fun x => left x % right x) encIn encNat :=
    binary_mod' (unary_to_binary.comp hleft) (unary_to_binary.comp hright)
  have hmin : ComputableInPolyTime (fun x => min (left x) (left x % right x)) encIn encUnary :=
    binary_min_unary' hleft hmod
  have hEq : (fun x => min (left x) (left x % right x)) = fun x => left x % right x :=
    funext fun x => min_eq_right (Nat.mod_le (left x) (right x))
  rwa [hEq] at hmin

/-- Pointwise list update `List.set` is computable in polynomial time. -/
theorem computableInPolyTime_listSet {γ α : Type} {encIn : γ ↪ List Bool} {encA : α ↪ List Bool}
    {list : γ → List α} {idx : γ → ℕ} {val : γ → α}
    (hlist : ComputableInPolyTime list encIn (encList encA))
    (hidx : ComputableInPolyTime idx encIn encUnary)
    (hval : ComputableInPolyTime val encIn encA) :
    ComputableInPolyTime (fun x => (list x).set (idx x) (val x)) encIn (encList encA) := by
  have hmap : ComputableInPolyTime (fun x =>
      (list x).zipIdx.map fun p => if p.2 == idx x then val x else p.1) encIn (encList encA) := by
    refine mapWithInput ((zipIdx encA).comp hlist) ?_
    exact ite (unary_beq (snd encA encUnary |>.comp (snd encIn _)) (hidx.comp (fst encIn _)))
      (hval.comp (fst encIn _)) ((fst encA encUnary).comp (snd encIn _))
  have hEq : (fun x => (list x).zipIdx.map fun p => if p.2 == idx x then val x else p.1) =
      fun x => (list x).set (idx x) (val x) := by
    funext x
    have haux : ∀ (l : List α) (i k : ℕ) (v : α),
        (l.zipIdx k).map (fun p => if p.2 == i then v else p.1) =
          if k ≤ i then l.set (i - k) v else l := by
      intro l
      induction l with
      | nil => intro i k v; simp
      | cons a t ih =>
        intro i k v
        simp only [List.zipIdx_cons, List.map_cons]
        by_cases hki : k ≤ i
        · simp only [hki, ↓reduceIte]
          by_cases hkeq : k = i
          · subst hkeq
            have hsub : k - k = 0 := Nat.sub_self k
            rw [hsub, List.set_cons_zero]
            simp only [beq_self_eq_true, ↓reduceIte]
            congr 1
            rw [ih k (k + 1) v]; simp
          · have hlt : k < i := lt_of_le_of_ne hki hkeq
            have hsub : i - k = (i - (k + 1)) + 1 := by omega
            rw [hsub, List.set_cons_succ, beq_false_of_ne hkeq]
            simp only [Bool.false_eq_true, ↓reduceIte]
            congr 1
            rw [ih i (k + 1) v]; simp [show k + 1 ≤ i by omega]
        · have hne : k ≠ i := by omega
          rw [beq_false_of_ne hne]
          simp only [hki, Bool.false_eq_true, ↓reduceIte]
          congr 1
          rw [ih i (k + 1) v]; simp [show ¬(k + 1 ≤ i) by omega]
    simpa using haux (list x) (idx x) 0 (val x)
  rwa [hEq] at hmap

/-- List membership test `List.contains` is computable in polynomial time. -/
theorem computableInPolyTime_listContains {γ α : Type} [BEq α] [LawfulBEq α]
    {encIn : γ ↪ List Bool} {encA : α ↪ List Bool}
    {list : γ → List α} {val : γ → α}
    (hlist : ComputableInPolyTime list encIn (encList encA))
    (hval : ComputableInPolyTime val encIn encA) :
    ComputableInPolyTime (fun x => (list x).contains (val x)) encIn encBool := by
  have hany : ComputableInPolyTime (fun x => (list x).any fun a => val x == a) encIn encBool :=
    anyWithInput hlist (beq (hval.comp (fst encIn encA)) (snd encIn encA))
  have hEq : (fun x => (list x).any fun a => val x == a) =
      fun x => (list x).contains (val x) := by
    funext x
    induction list x with
    | nil => rfl
    | cons a t ih => simp only [List.any_cons, List.contains_cons, ih]
  rwa [hEq] at hany

/-- First-occurrence erasure `List.erase` is computable in polynomial time. -/
theorem computableInPolyTime_listErase {γ α : Type} [BEq α] [LawfulBEq α]
    {encIn : γ ↪ List Bool} {encA : α ↪ List Bool}
    {list : γ → List α} {val : γ → α}
    (hlist : ComputableInPolyTime list encIn (encList encA))
    (hval : ComputableInPolyTime val encIn encA) :
    ComputableInPolyTime (fun x => (list x).erase (val x)) encIn (encList encA) := by
  have hfind : ComputableInPolyTime (fun x =>
      (list x).zipIdx.find? fun p => p.1 == val x) encIn (encOption (encPair encA encUnary)) :=
    findWithInput ((zipIdx encA).comp hlist)
      (beq ((fst encA encUnary).comp (snd encIn _)) (hval.comp (fst encIn _)))
  have helim : ComputableInPolyTime (fun x =>
      ((list x).zipIdx.find? fun p => p.1 == val x).elim (list x) fun p =>
        (list x).take p.2 ++ (list x).drop (p.2 + 1)) encIn (encList encA) :=
    optionElimWithInput hfind hlist
      (listAppend'
        (listTakeWithInput (hlist.comp (fst encIn _)) ((snd encA encUnary).comp (snd encIn _)))
        (listDropWithInput (hlist.comp (fst encIn _))
          (unary_succ.comp ((snd encA encUnary).comp (snd encIn _)))))
  have hEq : (fun x => ((list x).zipIdx.find? fun p => p.1 == val x).elim (list x) fun p =>
      (list x).take p.2 ++ (list x).drop (p.2 + 1)) = fun x => (list x).erase (val x) := by
    funext x
    have haux : ∀ (l : List α) (a : α) (k : ℕ),
        ((l.zipIdx k).find? fun p => p.1 == a).elim l (fun p =>
          l.take (p.2 - k) ++ l.drop (p.2 - k + 1)) = l.erase a := by
      intro l a
      induction l with
      | nil => intro k; simp
      | cons b t ih =>
        intro k
        simp only [List.zipIdx_cons, List.find?_cons, List.erase_cons]
        cases hba : (b == a) with
        | true =>
          simp only [Option.elim_some, Nat.sub_self, List.take_zero, List.nil_append,
            List.drop_succ_cons, List.drop_zero, ↓reduceIte]
        | false =>
          have ihk := ih (k + 1)
          cases hf : (t.zipIdx (k + 1)).find? (fun p => p.1 == a) with
          | none =>
            simp only [hf, Option.elim_none, Bool.false_eq_true, ↓reduceIte] at ihk ⊢
            exact congrArg (b :: ·) ihk
          | some p =>
            have hmem := List.mem_of_find?_eq_some hf
            have hge : k + 1 ≤ p.2 := by
              obtain ⟨i, hi, hp⟩ := List.getElem_of_mem hmem
              have hp2 := congrArg Prod.snd hp
              simp only [List.getElem_zipIdx] at hp2
              omega
            simp only [hf, Option.elim_some] at ihk ⊢
            have hsub : p.2 - k = (p.2 - (k + 1)) + 1 := by omega
            rw [hsub, List.take_succ_cons, List.drop_succ_cons, List.cons_append, ihk]
            simp only [Bool.false_eq_true, ↓reduceIte]
    simpa using haux (list x) (val x) 0
  rwa [hEq] at helim

/-- Consecutive pairs `List.consecutivePairs` is computable in polynomial time. -/
theorem computableInPolyTime_consecutivePairs {γ α : Type}
    {encIn : γ ↪ List Bool} {encA : α ↪ List Bool}
    {list : γ → List α} (hlist : ComputableInPolyTime list encIn (encList encA)) :
    ComputableInPolyTime (fun x => (list x).consecutivePairs)
      encIn (encList (encPair encA encA)) := by
  have hzip : ComputableInPolyTime (fun x => (list x).zip (list x).tail)
      encIn (encList (encPair encA encA)) :=
    (zip encA encA).comp (hlist.prod ((listTail encA).comp hlist))
  have hEq : (fun x => (list x).zip (list x).tail) = fun x => (list x).consecutivePairs := by
    funext x; cases list x <;> rfl
  rwa [hEq] at hzip

/-- Sum of a list of unary natural numbers (`List.sum`) is computable in polynomial time. -/
theorem computableInPolyTime_unary_sum :
    ComputableInPolyTime (List.sum (α := ℕ)) (encList encUnary) encUnary := by
  have hfold_eq : ∀ (m : List ℕ) (acc : ℕ), m.foldl (· + ·) acc = acc + m.sum := by
    intro m
    induction m with
    | nil => intro acc; simp
    | cons a t ih => intro acc; simp [ih, Nat.add_assoc]
  have hfold := foldl' (encIn := encList encUnary) (encA := encUnary) (encB := encUnary)
    (list := id) (init := fun _ => 0) (step := fun a b => a + b)
    id' (const 0) unary_add (B := fun l => (encList encUnary l).length) .self (fun l i _ => by
      simp only [encUnary_apply, List.length_replicate, hfold_eq, Nat.zero_add]
      have hsum_le : ∀ m : List ℕ, m.sum ≤ (encList encUnary m).length := by
        intro m
        induction m with
        | nil => simp
        | cons a t ih =>
          rw [List.sum_cons, encList_cons, List.length_append, length_frame,
            encUnary_apply, List.length_replicate]
          omega
      exact (hsum_le (l.take i)).trans
        (length_encList_sublist encUnary (List.take_sublist i l)))
  have hEq : (fun x : List ℕ => (id x).foldl (fun a b => a + b) 0) = List.sum := by
    funext l; simp [hfold_eq]
  rwa [hEq] at hfold

/-- Bound on encoded length of a list of unary numbers bounded by `B`. -/
theorem length_encList_unary_le (l : List ℕ) (n B : ℕ)
    (h1 : l.length ≤ n) (h2 : ∀ x ∈ l, x ≤ B) :
    (encList encUnary l).length ≤ n * (2 * B + 1) :=
  (length_encList_le encUnary l (b := B) fun x hx => by
    simpa [encUnary_apply] using h2 x hx).trans (Nat.mul_le_mul_right _ h1)

/-- Bound on encoded length of a list of unary edge pairs bounded by `B`. -/
theorem length_encEdgeList_le (l : List (ℕ × ℕ)) (n B : ℕ)
    (h1 : l.length ≤ n) (h2 : ∀ e ∈ l, e.1 ≤ B ∧ e.2 ≤ B) :
    (encEdgeList l).length ≤ n * (2 * (3 * B + 1) + 1) :=
  (length_encList_le encEdge l (b := 3 * B + 1) fun e he => by
    have ⟨h1, h2⟩ := h2 e he
    simp only [encEdge, length_encPair, encUnary_apply, List.length_replicate]
    omega).trans (Nat.mul_le_mul_right _ h1)

/-- Bound on encoded length of a list of optional unary numbers bounded by `B`. -/
theorem length_encList_optUnary_le (l : List (Option ℕ)) (n B : ℕ)
    (h1 : l.length ≤ n) (h2 : ∀ o ∈ l, ∀ x, o = some x → x ≤ B) :
    (encList (encOption encUnary) l).length ≤ n * (2 * (B + 1) + 1) :=
  (length_encList_le (encOption encUnary) l (b := B + 1) fun o ho => by
    cases o with
    | none => simp [encOption_none]
    | some x =>
      have hx := h2 (some x) ho x rfl
      simp only [encOption_some, List.length_cons, encUnary_apply, List.length_replicate]
      omega).trans (Nat.mul_le_mul_right _ h1)

/-- Bound on encoded length of a list of optional unary edges bounded by `B`. -/
theorem length_encList_optEdge_le (l : List (Option (ℕ × ℕ))) (n B : ℕ)
    (h1 : l.length ≤ n) (h2 : ∀ o ∈ l, ∀ e, o = some e → e.1 ≤ B ∧ e.2 ≤ B) :
    (encList (encOption encEdge) l).length ≤ n * (2 * (3 * B + 2) + 1) :=
  (length_encList_le (encOption encEdge) l (b := 3 * B + 2) fun o ho => by
    cases o with
    | none => simp [encOption_none]
    | some e =>
      have ⟨h1, h2⟩ := h2 (some e) ho e rfl
      simp only [encOption_some, List.length_cons, encEdge, length_encPair,
        encUnary_apply, List.length_replicate]
      omega).trans (Nat.mul_le_mul_right _ h1)

/-- Bound on encoded length of a list of binary integers with `z.natAbs.size ≤ B`. -/
theorem length_encList_intBin_le (l : List ℤ) (n B : ℕ)
    (h1 : l.length ≤ n) (h2 : ∀ z ∈ l, z.natAbs.size ≤ B) :
    (encList encIntBin l).length ≤ n * (2 * (B + 1) + 1) :=
  (length_encList_le encIntBin l (b := B + 1) fun z hz => by
    rw [length_encIntBin]; have := h2 z hz; omega).trans (Nat.mul_le_mul_right _ h1)

/-! ### Semantic Characterization Lemmas -/

theorem encEdge_apply (e : ℕ × ℕ) :
    encEdge e = encPair encUnary encUnary e :=
  rfl

theorem length_encEdge (e : ℕ × ℕ) :
    (encEdge e).length = 2 * e.1 + 1 + e.2 := by
  simp only [encEdge, length_encPair, encUnary_apply, List.length_replicate]

theorem encEdgeList_apply (E : List (ℕ × ℕ)) :
    encEdgeList E = encList encEdge E :=
  rfl

theorem adjAt_eq (a : List (List Bool)) (u v : ℕ) :
    adjAt a u v = (a.getD u []).getD v false :=
  rfl

theorem intCostAt_eq (c : List (List ℤ)) (u v : ℕ) :
    intCostAt c u v = (c.getD u []).getD v 0 :=
  rfl

theorem natCostAt_eq (c : List (List ℕ)) (u v : ℕ) :
    natCostAt c u v = (c.getD u []).getD v 0 :=
  rfl

theorem tableSimpleGraph_adj (a : List (List Bool)) (u v : Fin a.length) :
    (tableSimpleGraph a).Adj u v ↔
      u ≠ v ∧ (adjAt a u.1 v.1 = true ∨ adjAt a v.1 u.1 = true) :=
  Iff.rfl

end Papers.arxiv_2311_17010
