module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rahul Kumar Gautam, Anjeneya Swami Kare, S.
   Durga Bhavani, "Approximation Algorithms for the Graph Burning on Cactus and Directed Trees",
   arXiv:2307.08505, https://arxiv.org/abs/2307.08505. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2307_08505.Defs
public import CslibFrontier.Computability.Complexity.Problems.UGraph
public import CslibFrontier.Computability.Machines.Turing.MultiTape.PolyTime
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Option
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Pair
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Unary

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List.Size
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeLoops
import Mathlib.Tactic.Linarith

/-!
# Shared Polynomial-Time Graph Encoding & List Combinators (`arXiv:2307.08505`)

Shared `Turing.MultiTapeTM.ComputableInPolyTime` conversions from `Cslib.Complexity.DigraphInstance`
and `Cslib.Complexity.UGraphInstance` to row-major `List (List Bool)` adjacency matrices, together
with reusable polynomial-time combinators for `List.findSome?`, `List.set`, `List.replicate`,
`List.erase`, and encoding-length bounds (such as `list_length_le_encList_unary`) used by both
`PolyTimeDirected` and `PolyTimeCactus`.
-/

public section

namespace Papers.arxiv_2307_08505

open Cslib Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

/-! ### Graph instance conversions (`DigraphInstance` / `UGraphInstance` → `List (List Bool)`) -/

/-- Encoded row-major Boolean adjacency matrix (`List (List Bool)`). -/
abbrev encBoolMatrix : List (List Bool) ↪ List Bool :=
  encList (encList encBool)

/-- Underlying `Digraph (Fin G.n)` of a complexity-theoretic `DigraphInstance`. -/
@[expose] def digraphOfInstance (G : DigraphInstance) : Digraph (Fin G.n) where
  Adj a b := G.Adj a b

lemma digraphOfInstance_adj (G : DigraphInstance) (u v : Fin G.n) :
    (digraphOfInstance G).Adj u v ↔ G.Adj u v :=
  Iff.rfl

/-- Row-major `List (List Bool)` adjacency matrix extracted from `G : DigraphInstance`. -/
@[expose] def digraphInstanceToAdj (G : DigraphInstance) : List (List Bool) :=
  (List.range G.n).map fun u ↦
    (List.range G.n).map fun v ↦ G.encode.getD (G.n + 1 + (u * G.n + v)) false

lemma digraphInstanceToAdj_length (G : DigraphInstance) :
    (digraphInstanceToAdj G).length = G.n := by
  simp [digraphInstanceToAdj]

lemma digraphInstanceToAdj_getD (G : DigraphInstance) (u v : Fin G.n) :
    ((digraphInstanceToAdj G).getD u.val []).getD v.val false = true ↔ G.Adj u v := by
  unfold digraphInstanceToAdj
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
    List.getElem?_map, List.getElem?_range u.isLt]
  simp only [Option.map_some, Option.getD_some]
  rw [List.getElem?_map, List.getElem?_range v.isLt]
  simp only [Option.map_some, Option.getD_some]
  rw [List.getD_eq_getElem?_getD, G.getElem?_encode_matrix u.isLt v.isLt, Option.getD_some]
  rfl

/-- Row-major `List (List Bool)` adjacency matrix extracted from `G : UGraphInstance`. -/
@[expose] def ugraphInstanceToAdj (G : UGraphInstance) : List (List Bool) :=
  digraphInstanceToAdj G.toDigraph

lemma ugraphInstanceToAdj_length (G : UGraphInstance) :
    (ugraphInstanceToAdj G).length = G.n := by
  simp [ugraphInstanceToAdj, digraphInstanceToAdj, UGraphInstance.toDigraph]

lemma ugraphInstanceToAdj_getD (G : UGraphInstance) (u v : Fin G.n) :
    ((ugraphInstanceToAdj G).getD u.val []).getD v.val false = true ↔ G.graph.Adj u v := by
  unfold ugraphInstanceToAdj digraphInstanceToAdj
  change (((List.range G.n).map fun a ↦ (List.range G.n).map fun b ↦
      G.encode.getD (G.n + 1 + (a * G.n + b)) false).getD u.val []).getD v.val false = true ↔
    G.graph.Adj u v
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
    List.getElem?_map, List.getElem?_range u.isLt]
  simp only [Option.map_some, Option.getD_some]
  rw [List.getElem?_map, List.getElem?_range v.isLt]
  simp only [Option.map_some, Option.getD_some]
  rw [List.getD_eq_getElem?_getD, G.getElem?_encode_matrix u.isLt v.isLt, Option.getD_some]
  rfl

private lemma idxOf_false_replicate_true_append (n : ℕ) (rest : List Bool) :
    (List.replicate n true ++ false :: rest).idxOf false = n := by
  induction n with
  | zero => simp
  | succ k ih =>
    simp only [List.replicate_succ, List.cons_append, List.idxOf_cons]
    simp [ih]

private lemma digraphInstance_n_eq_idxOf (G : DigraphInstance) :
    G.n = G.encode.idxOf false :=
  (idxOf_false_replicate_true_append G.n _).symm

theorem computableInPolyTime_digraphInstance_encode :
    ComputableInPolyTime (fun G : DigraphInstance ↦ G.encode) encDigraph encBits :=
  of_enc_eq (id' (encIn := encDigraph)) fun _ ↦ rfl

theorem computableInPolyTime_digraphInstance_n :
    ComputableInPolyTime (fun G : DigraphInstance ↦ G.n) encDigraph encUnary := by
  have hcode : ComputableInPolyTime (fun G : DigraphInstance ↦ G.encode)
      encDigraph (encList encBool) :=
    bitsToList.comp computableInPolyTime_digraphInstance_encode
  have hidx : ComputableInPolyTime (fun G : DigraphInstance ↦ G.encode.idxOf false)
      encDigraph encUnary :=
    idxOfWithInput hcode (const false)
  exact hidx.of_enc_eq fun G ↦ by rw [digraphInstance_n_eq_idxOf]

theorem computableInPolyTime_digraphInstanceToAdj :
    ComputableInPolyTime digraphInstanceToAdj encDigraph encBoolMatrix := by
  have hcode : ComputableInPolyTime (fun G : DigraphInstance ↦ G.encode)
      encDigraph (encList encBool) :=
    bitsToList.comp computableInPolyTime_digraphInstance_encode
  have hn := computableInPolyTime_digraphInstance_n
  unfold digraphInstanceToAdj
  refine mapWithInput (range.comp hn) ?_
  refine mapWithInput (range.comp (hn.comp (fst encDigraph encUnary))) ?_
  let Q := encPair (encPair encDigraph encUnary) encUnary
  have hG : ComputableInPolyTime (fun p : (DigraphInstance × ℕ) × ℕ ↦ p.1.1) Q encDigraph :=
    (fst encDigraph encUnary).comp (fst _ _)
  have hu : ComputableInPolyTime (fun p : (DigraphInstance × ℕ) × ℕ ↦ p.1.2) Q encUnary :=
    (snd encDigraph encUnary).comp (fst _ _)
  have hv : ComputableInPolyTime (fun p : (DigraphInstance × ℕ) × ℕ ↦ p.2) Q encUnary :=
    snd _ _
  have hnG : ComputableInPolyTime (fun p : (DigraphInstance × ℕ) × ℕ ↦ p.1.1.n) Q encUnary :=
    hn.comp hG
  have hpos : ComputableInPolyTime
      (fun p : (DigraphInstance × ℕ) × ℕ ↦ p.1.1.n + 1 + (p.1.2 * p.1.1.n + p.2)) Q encUnary :=
    unary_add.comp ((unary_add.comp (hnG.prod (const 1))).prod
      (unary_add.comp ((unary_mul.comp (hu.prod hnG)).prod hv)))
  exact listGetDWithInput (hcode.comp hG) hpos false

theorem computableInPolyTime_ugraphInstanceToAdj :
    ComputableInPolyTime ugraphInstanceToAdj encUGraph encBoolMatrix :=
  computableInPolyTime_digraphInstanceToAdj.comp
    (of_enc_eq (id' (encIn := encUGraph)) fun _ ↦ rfl)

/-! ### Reusable `ComputableInPolyTime` list combinators -/

private lemma foldl_firstSome_some {β : Type} (a : β) :
    ∀ ys : List (Option β), ys.foldl (fun acc o ↦ acc.elim o some) (some a) = some a
  | [] => rfl
  | _ :: ys => foldl_firstSome_some a ys

private lemma findSome_eq_foldl_map {α β : Type} (f : α → Option β) :
    ∀ xs : List α,
      xs.findSome? f = (xs.map f).foldl (fun acc o ↦ acc.elim o some) none
  | [] => rfl
  | x :: xs => by
    simp only [List.findSome?_cons, List.map_cons, List.foldl_cons, Option.elim_none]
    cases f x with
    | none => exact findSome_eq_foldl_map f xs
    | some b => exact (foldl_firstSome_some b (xs.map f)).symm

private lemma foldl_firstSome_eq_or_mem {β : Type} :
    ∀ (ys : List (Option β)) (acc : Option β),
      let r := ys.foldl (fun a o ↦ a.elim o some) acc
      r = acc ∨ r ∈ ys
  | [], _ => Or.inl rfl
  | y :: ys, acc => by
    cases acc with
    | none =>
      simp only [List.foldl_cons, Option.elim_none]
      rcases foldl_firstSome_eq_or_mem ys y with h | h
      · exact Or.inr (by rw [h]; exact List.mem_cons_self)
      · exact Or.inr (List.mem_cons_of_mem y h)
    | some a =>
      simp only [List.foldl_cons, Option.elim_some, foldl_firstSome_some]
      exact Or.inl trivial

/-- Polynomial-time certificate for `List.findSome?` with captured input. -/
theorem computableInPolyTime_findSomeWithInput {γ α β : Type}
    {encIn : γ ↪ List Bool} {encA : α ↪ List Bool} {encB : β ↪ List Bool}
    {list : γ → List α} {f : γ → α → Option β}
    (hlist : ComputableInPolyTime list encIn (encList encA))
    (hf : ComputableInPolyTime (fun p : γ × α ↦ f p.1 p.2)
      (encPair encIn encA) (encOption encB)) :
    ComputableInPolyTime (fun x ↦ (list x).findSome? (f x)) encIn (encOption encB) := by
  have hmap : ComputableInPolyTime (fun x ↦ (list x).map (f x)) encIn (encList (encOption encB)) :=
    mapWithInput hlist hf
  have hstep : ComputableInPolyTime
      (fun p : Option β × Option β ↦ p.1.elim p.2 some)
      (encPair (encOption encB) (encOption encB)) (encOption encB) :=
    optionElimWithInput (body := fun _ a ↦ some a) (fst _ _) (snd _ _)
      ((optionSome encB).comp (snd _ _))
  have hfold : ComputableInPolyTime
      (fun x ↦ ((list x).map (f x)).foldl (fun acc o ↦ acc.elim o some) none)
      encIn (encOption encB) := by
    refine foldl' (encA := encOption encB) (encB := encOption encB)
      (encL := encList (encOption encB)) hmap (const none) hstep
      hmap.polyBounded_length fun x i _ ↦ ?_
    rcases foldl_firstSome_eq_or_mem (((list x).map (f x)).take i) none with h | h
    · rw [h]; simp
    · exact SizedListEncoding.length_elem_le ((list x).map (f x)) _ (List.mem_of_mem_take h)
  exact hfold.of_enc_eq fun x ↦ by rw [findSome_eq_foldl_map]

/-- Polynomial-time certificate for `List.set` on any framed list encoding with a default value. -/
theorem computableInPolyTime_listSetWithInput {γ α : Type}
    {encIn : γ ↪ List Bool} {encA : α ↪ List Bool} (d : α)
    {list : γ → List α} {idx : γ → ℕ} {val : γ → α}
    (hlist : ComputableInPolyTime list encIn (encList encA))
    (hidx : ComputableInPolyTime idx encIn encUnary)
    (hval : ComputableInPolyTime val encIn encA) :
    ComputableInPolyTime (fun x ↦ (list x).set (idx x) (val x)) encIn (encList encA) := by
  have hmap : ComputableInPolyTime
      (fun x ↦ (List.range (list x).length).map fun i ↦
        if i == idx x then val x else (list x).getD i d)
      encIn (encList encA) := by
    refine mapWithInput (range.comp ((length_list encA).comp hlist)) ?_
    exact ite (unary_beq (snd encIn encUnary) (hidx.comp (fst _ _)))
      (hval.comp (fst _ _))
      (listGetDWithInput (hlist.comp (fst _ _)) (snd _ _) d)
  exact hmap.of_enc_eq fun x ↦ by
    congr 1
    apply List.ext_getElem (by simp)
    intro i h1 h2
    simp only [List.getElem_set, List.getElem_map, List.getElem_range]
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simpa using h1), Option.getD_some]
    by_cases h : idx x = i
    · subst h; simp
    · have hne : (i == idx x) = false := beq_false_of_ne (Ne.symm h)
      simp [h, hne]

private lemma listReplicate_eq_map_range {α : Type} (k : ℕ) (a : α) :
    List.replicate k a = (List.range k).map fun _ ↦ a := by
  apply List.ext_getElem (by simp)
  intro i _ _
  simp

/-- Polynomial-time certificate for `List.replicate` with unary count and constant element. -/
theorem computableInPolyTime_listReplicateConst {γ α : Type}
    {encIn : γ ↪ List Bool} {encA : α ↪ List Bool}
    {count : γ → ℕ} (a : α)
    (hcount : ComputableInPolyTime count encIn encUnary) :
    ComputableInPolyTime (fun x ↦ List.replicate (count x) a) encIn (encList encA) := by
  have hmap : ComputableInPolyTime (fun x ↦ (List.range (count x)).map fun _ ↦ a)
      encIn (encList encA) :=
    mapWithInput (range.comp hcount) (const a)
  exact hmap.of_enc_eq fun x ↦ by rw [listReplicate_eq_map_range]

private def eraseStepNat (v : ℕ) (acc : Bool × List ℕ) (a : ℕ) : Bool × List ℕ :=
  if !acc.1 && (a == v) then (true, acc.2) else (acc.1, acc.2 ++ [a])

private lemma foldl_eraseStepNat_true (v : ℕ) :
    ∀ (xs acc : List ℕ), (xs.foldl (eraseStepNat v) (true, acc)).2 = acc ++ xs
  | [], acc => by simp
  | x :: xs, acc => by
    simp only [List.foldl_cons, eraseStepNat, Bool.not_true, Bool.false_and, Bool.false_eq_true,
      ↓reduceIte, foldl_eraseStepNat_true, List.append_assoc, List.singleton_append]

private lemma foldl_eraseStepNat_false (v : ℕ) :
    ∀ (xs acc : List ℕ), (xs.foldl (eraseStepNat v) (false, acc)).2 = acc ++ xs.erase v
  | [], acc => by simp
  | x :: xs, acc => by
    simp only [List.foldl_cons, eraseStepNat, Bool.not_false, Bool.true_and, List.erase_cons]
    by_cases h : x == v
    · simp only [h, ↓reduceIte, foldl_eraseStepNat_true]
    · simp only [h, Bool.false_eq_true, ↓reduceIte, foldl_eraseStepNat_false,
        List.append_assoc, List.singleton_append]

private lemma foldl_eraseStepNat_sublist (v : ℕ) :
    ∀ (xs : List ℕ) (st : Bool × List ℕ),
      List.Sublist (xs.foldl (eraseStepNat v) st).2 (st.2 ++ xs)
  | [], st => by simp
  | x :: xs, st => by
    simp only [List.foldl_cons, eraseStepNat]
    split_ifs
    · exact (foldl_eraseStepNat_sublist v xs (true, st.2)).trans
        (List.Sublist.append_left (List.sublist_cons_self x xs) st.2)
    · have h := foldl_eraseStepNat_sublist v xs (st.1, st.2 ++ [x])
      simpa [List.append_assoc] using h

/-- Polynomial-time certificate for `List.erase` on `List ℕ` (`encList encUnary`). -/
theorem computableInPolyTime_listEraseNatWithInput {γ : Type}
    {encIn : γ ↪ List Bool} {list : γ → List ℕ} {val : γ → ℕ}
    (hlist : ComputableInPolyTime list encIn (encList encUnary))
    (hval : ComputableInPolyTime val encIn encUnary) :
    ComputableInPolyTime (fun x ↦ (list x).erase (val x)) encIn (encList encUnary) := by
  let Q := encPair (encPair encUnary (encPair encBool (encList encUnary))) encUnary
  have hv : ComputableInPolyTime (fun p : (ℕ × (Bool × List ℕ)) × ℕ ↦ p.1.1) Q encUnary :=
    (fst encUnary _).comp (fst _ _)
  have hf : ComputableInPolyTime (fun p : (ℕ × (Bool × List ℕ)) × ℕ ↦ p.1.2.1) Q encBool :=
    (fst encBool _).comp ((snd encUnary _).comp (fst _ _))
  have hl : ComputableInPolyTime (fun p : (ℕ × (Bool × List ℕ)) × ℕ ↦ p.1.2.2) Q
      (encList encUnary) :=
    (snd encBool _).comp ((snd encUnary _).comp (fst _ _))
  have ha : ComputableInPolyTime (fun p : (ℕ × (Bool × List ℕ)) × ℕ ↦ p.2) Q encUnary :=
    snd _ _
  have hstep : ComputableInPolyTime
      (fun p : (ℕ × (Bool × List ℕ)) × ℕ ↦ eraseStepNat p.1.1 p.1.2 p.2)
      Q (encPair encBool (encList encUnary)) := by
    unfold eraseStepNat
    have hcond := bool_and' (bool_not.comp hf) (unary_beq ha hv)
    have happ := (listAppend encUnary).comp (hl.prod ((cons encUnary).comp (ha.prod (const []))))
    exact ite hcond ((const true).prod hl) (hf.prod happ)
  have hB : PolyBounded (fun x ↦ (encIn x).length)
      (fun x ↦ 3 + (encList encUnary (list x)).length) :=
    (PolyBounded.const 3).add hlist.polyBounded_length
  have hfold : ComputableInPolyTime
      (fun x ↦ (list x).foldl (eraseStepNat (val x)) (false, []))
      encIn (encPair encBool (encList encUnary)) := by
    refine foldlWith (encA := encUnary) (encB := encPair encBool (encList encUnary))
      (encL := encList encUnary) (encP := encUnary)
      hval hlist (const (false, [])) hstep hB fun x i _ ↦ ?_
    rw [length_encPair]
    have hsub := foldl_eraseStepNat_sublist (val x) ((list x).take i) (false, [])
    simp only [List.nil_append] at hsub
    have hlen : (encList encUnary
        (((list x).take i).foldl (eraseStepNat (val x)) (false, [])).2).length ≤
        (encList encUnary (list x)).length :=
      length_encList_sublist encUnary (hsub.trans (List.take_sublist i (list x)))
    simp only [encBool_apply, List.length_singleton]
    omega
  exact hfold.snd'.of_enc_eq fun x ↦ by
    simp only [foldl_eraseStepNat_false, List.nil_append]

/-! ### Encoding-length bounds -/

lemma length_encList_bool_le (l : List Bool) :
    (encList encBool l).length ≤ 3 * l.length := by
  have h := length_encList_le encBool l (b := 1) fun _ _ ↦ by
    simp only [encBool_apply, List.length_singleton, le_refl]
  omega

lemma length_encList_unary_le (l : List ℕ) {M : ℕ} (h : ∀ x ∈ l, x ≤ M) :
    (encList encUnary l).length ≤ l.length * (2 * M + 1) :=
  length_encList_le encUnary l fun x hx ↦ by
    simpa only [encUnary_apply, List.length_replicate] using h x hx

lemma list_length_le_encBoolMatrix (adj : List (List Bool)) :
    adj.length ≤ (encBoolMatrix adj).length :=
  SizedListEncoding.length_le (encA := encList encBool) (encL := encBoolMatrix) adj

lemma list_length_le_encList_unary (l : List ℕ) :
    l.length ≤ (encList encUnary l).length :=
  SizedListEncoding.length_le (encA := encUnary) (encL := encList encUnary) l

lemma mem_le_encList_unary (l : List ℕ) {x : ℕ} (hx : x ∈ l) :
    x ≤ (encList encUnary l).length := by
  have h := SizedListEncoding.length_elem_le (encA := encUnary) (encL := encList encUnary) l x hx
  simpa only [encUnary_apply, List.length_replicate] using h

end Papers.arxiv_2307_08505
