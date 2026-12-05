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

public import Papers.arxiv_2311_17010.PolyTimeBasic
public import Papers.arxiv_2311_17010.WeightedMatchingDefs
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Int.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Eq
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List.Size

/-!
# Additional Polynomial-Time List, Option, and Integer Combinators

Reusable `Turing.MultiTapeTM.ComputableInPolyTime` combinators (`List.head?`, `List.getLastD`,
`List.findSome?`, `List.takeWhile`, `List.filterMap`, `rotateLeft`, `Option.bind`/`map`/`getD`,
`min`/`max` on unary `ℕ` and binary `ℤ`, integer Euclidean division by `2`) and encoding-length
lemmas (`length_encList_set_le`, `length_encList_rotateLeft`) used by the polynomial-time
certificates for Edmonds' weighted matching, Minimum `N`-Edge Cover, degree reduction, and the
low-degree solver.

## Main results

* `Papers.arxiv_2311_17010.computableInPolyTime_intBin_div2`,
  `computableInPolyTime_intBin_min'`, `computableInPolyTime_unary_min'`,
  `computableInPolyTime_unary_max'`.
* `Papers.arxiv_2311_17010.computableInPolyTime_listHead?`,
  `computableInPolyTime_listGetLastD`, `computableInPolyTime_listFindSomeWithInput`,
  `computableInPolyTime_listTakeWhileWithInput`, `computableInPolyTime_listFilterMapWithInput`,
  `computableInPolyTime_rotateLeft`.
* `Papers.arxiv_2311_17010.length_encList_set_le`, `length_encList_rotateLeft`.
-/

public section

namespace Papers.arxiv_2311_17010

open Turing.MultiTapeTM ComputableInPolyTime

/-! ### Encoding-Length Bounds for `List.set` and `rotateLeft` -/

/-- Replacing one list entry grows `encList` length by at most `2 * (encA val).length + 1`. -/
theorem length_encList_set_le {α : Type} (encA : α ↪ List Bool) (l : List α) (idx : ℕ) (val : α) :
    (encList encA (l.set idx val)).length ≤
      (encList encA l).length + (2 * (encA val).length + 1) := by
  induction l generalizing idx with
  | nil => simp
  | cons a t ih =>
    cases idx with
    | zero =>
      simp only [List.set_cons_zero, encList_cons, List.length_append, length_frame]
      omega
    | succ k =>
      simp only [List.set_cons_succ, encList_cons, List.length_append]
      have h := ih k
      omega

/-- Appending lists adds their `encList` lengths. -/
theorem length_encList_append {α : Type} (encA : α ↪ List Bool) (l₁ l₂ : List α) :
    (encList encA (l₁ ++ l₂)).length =
      (encList encA l₁).length + (encList encA l₂).length := by
  induction l₁ with
  | nil => simp [encList_nil]
  | cons a t ih =>
    simp only [List.cons_append, encList_cons, List.length_append, ih]
    omega

/-- Cyclic left rotation preserves `encList` encoded length exactly. -/
theorem length_encList_rotateLeft {α : Type} (encA : α ↪ List Bool) (l : List α) (j : ℕ) :
    (encList encA (rotateLeft l j)).length = (encList encA l).length := by
  simp only [rotateLeft_eq]
  rw [length_encList_append, Nat.add_comm, ← length_encList_append, List.take_append_drop]

/-! ### Option Combinators -/

/-- `Option.getD` with computed fallback is computable in polynomial time. -/
theorem computableInPolyTime_optionGetDWithInput {γ α : Type}
    {encIn : γ ↪ List Bool} {encA : α ↪ List Bool}
    {opt : γ → Option α} {fallback : γ → α}
    (hopt : ComputableInPolyTime opt encIn (encOption encA))
    (hfallback : ComputableInPolyTime fallback encIn encA) :
    ComputableInPolyTime (fun x => (opt x).getD (fallback x)) encIn encA := by
  have h := optionElimWithInput (body := fun _ a => a) hopt hfallback (snd encIn encA)
  have hEq : (fun x => (opt x).elim (fallback x) fun a => a) =
      fun x => (opt x).getD (fallback x) := by
    funext x; cases opt x <;> rfl
  rwa [hEq] at h

/-- `Option.map` with captured input is computable in polynomial time. -/
theorem computableInPolyTime_optionMapWithInput {γ α β : Type}
    {encIn : γ ↪ List Bool} {encA : α ↪ List Bool} {encB : β ↪ List Bool}
    {opt : γ → Option α} {f : γ → α → β}
    (hopt : ComputableInPolyTime opt encIn (encOption encA))
    (hf : ComputableInPolyTime (fun p : γ × α => f p.1 p.2) (encPair encIn encA) encB) :
    ComputableInPolyTime (fun x => (opt x).map (f x)) encIn (encOption encB) := by
  have h := optionElimWithInput (body := fun x a => some (f x a))
    hopt (const none) ((optionSome encB).comp hf)
  have hEq : (fun x => (opt x).elim none fun a => some (f x a)) =
      fun x => (opt x).map (f x) := by
    funext x; cases opt x <;> rfl
  rwa [hEq] at h

/-- `Option.bind` with captured input is computable in polynomial time. -/
theorem computableInPolyTime_optionBindWithInput {γ α β : Type}
    {encIn : γ ↪ List Bool} {encA : α ↪ List Bool} {encB : β ↪ List Bool}
    {opt : γ → Option α} {f : γ → α → Option β}
    (hopt : ComputableInPolyTime opt encIn (encOption encA))
    (hf : ComputableInPolyTime (fun p : γ × α => f p.1 p.2) (encPair encIn encA) (encOption encB)) :
    ComputableInPolyTime (fun x => (opt x).bind (f x)) encIn (encOption encB) := by
  have h := optionElimWithInput (body := f) hopt (const none) hf
  have hEq : (fun x => (opt x).elim none (f x)) = fun x => (opt x).bind (f x) := by
    funext x; cases opt x <;> rfl
  rwa [hEq] at h

/-! ### Arithmetic Combinators (`min`, `max`, Integer Division by `2`) -/

/-- Unary `min` is computable in polynomial time. -/
theorem computableInPolyTime_unary_min' {γ : Type} {encIn : γ ↪ List Bool}
    {a b : γ → ℕ}
    (ha : ComputableInPolyTime a encIn encUnary)
    (hb : ComputableInPolyTime b encIn encUnary) :
    ComputableInPolyTime (fun x => min (a x) (b x)) encIn encUnary := by
  have h := ite (unary_le' ha hb) ha hb
  have hEq : (fun x => if decide (a x ≤ b x) = true then a x else b x) =
      fun x => min (a x) (b x) := by
    funext x; by_cases hle : a x ≤ b x
    · simp [hle]
    · simp [hle, le_of_not_ge hle]
  rwa [hEq] at h

/-- Unary `max` is computable in polynomial time. -/
theorem computableInPolyTime_unary_max' {γ : Type} {encIn : γ ↪ List Bool}
    {a b : γ → ℕ}
    (ha : ComputableInPolyTime a encIn encUnary)
    (hb : ComputableInPolyTime b encIn encUnary) :
    ComputableInPolyTime (fun x => max (a x) (b x)) encIn encUnary := by
  have h := ite (unary_le' ha hb) hb ha
  have hEq : (fun x => if decide (a x ≤ b x) = true then b x else a x) =
      fun x => max (a x) (b x) := by
    funext x; by_cases hle : a x ≤ b x
    · simp [hle]
    · simp [hle, le_of_not_ge hle]
  rwa [hEq] at h

/-- Binary integer `min` is computable in polynomial time. -/
theorem computableInPolyTime_intBin_min' {γ : Type} {encIn : γ ↪ List Bool}
    {a b : γ → ℤ}
    (ha : ComputableInPolyTime a encIn encIntBin)
    (hb : ComputableInPolyTime b encIn encIntBin) :
    ComputableInPolyTime (fun x => min (a x) (b x)) encIn encIntBin := by
  have h := ite (intBin_le' ha hb) ha hb
  have hEq : (fun x => if decide (a x ≤ b x) = true then a x else b x) =
      fun x => min (a x) (b x) := by
    funext x; by_cases hle : a x ≤ b x
    · simp [hle]
    · simp [hle, le_of_not_ge hle]
  rwa [hEq] at h

/-- Binary integer Euclidean division by `2` (`fun z : ℤ => z / 2`) is computable in polynomial
time. -/
theorem computableInPolyTime_intBin_div2 :
    ComputableInPolyTime (fun z : ℤ => z / 2) encIntBin encIntBin := by
  have hneg : ComputableInPolyTime (fun z : ℤ => decide (z < 0)) encIntBin encBool :=
    intBin_isNeg
  have habs : ComputableInPolyTime Int.natAbs encIntBin encNat := intBin_natAbs
  have hqPos : ComputableInPolyTime (fun z : ℤ => z.natAbs / 2) encIntBin encNat :=
    binary_div' habs (const 2)
  have hqNeg : ComputableInPolyTime (fun z : ℤ => (z.natAbs + 1) / 2) encIntBin encNat :=
    binary_div' (binary_add' habs (const 1)) (const 2)
  have hmag : ComputableInPolyTime (fun z : ℤ =>
      if decide (z < 0) = true then (z.natAbs + 1) / 2 else z.natAbs / 2) encIntBin encNat :=
    ite hneg hqNeg hqPos
  have h := intBin_signMagnitude' hneg hmag
  have hEq : (fun z : ℤ =>
      if decide (z < 0) = true then
        -((if decide (z < 0) = true then (z.natAbs + 1) / 2 else z.natAbs / 2 : ℕ) : ℤ)
      else ((if decide (z < 0) = true then (z.natAbs + 1) / 2 else z.natAbs / 2 : ℕ) : ℤ)) =
      fun z : ℤ => z / 2 := by
    funext z
    by_cases hlt : z < 0
    · simp only [hlt, decide_true, ↓reduceIte]
      omega
    · simp only [hlt, decide_false, Bool.false_eq_true, ↓reduceIte]
      omega
  rwa [hEq] at h

/-! ### List Combinators (`head?`, `getLastD`, `findSome?`, `takeWhile`, `filterMap`) -/

/-- `List.head?` is computable in polynomial time. -/
theorem computableInPolyTime_listHead? {α : Type} (encA : α ↪ List Bool) :
    ComputableInPolyTime (List.head? (α := α)) (encList encA) (encOption encA) := by
  have hmap : ComputableInPolyTime (fun l : List α => l.map some)
      (encList encA) (encList (encOption encA)) :=
    mapWithInput id' ((optionSome encA).comp (snd (encList encA) encA))
  have h := (headD (encA := encOption encA) (encL := encList (encOption encA)) none).comp hmap
  have hEq : ((fun l : List (Option α) => l.headD none) ∘ fun l : List α => l.map some) =
      List.head? := by
    funext l; cases l <;> rfl
  rwa [hEq] at h

/-- `List.getLastD` with computed fallback is computable in polynomial time. -/
theorem computableInPolyTime_listGetLastD {γ α : Type}
    {encIn : γ ↪ List Bool} {encA : α ↪ List Bool}
    {list : γ → List α} {fallback : γ → α}
    (hlist : ComputableInPolyTime list encIn (encList encA))
    (hfallback : ComputableInPolyTime fallback encIn encA) :
    ComputableInPolyTime (fun x => (list x).getLastD (fallback x)) encIn encA := by
  have h := listHeadDWithInput ((listReverse encA).comp hlist) hfallback
  dsimp only [Function.comp_def] at h
  have hEq : (fun x => (list x).reverse.headD (fallback x)) =
      fun x => (list x).getLastD (fallback x) := by
    funext x
    have hhd : ∀ {l₁ l₂ : List α} {d : α}, l₁ ≠ [] → (l₁ ++ l₂).headD d = l₁.headD d := by
      intro l₁ l₂ d hne; cases l₁ with | nil => exact absurd rfl hne | cons _ _ => rfl
    have haux : ∀ (l : List α) (d : α), l.reverse.headD d = l.getLastD d := by
      intro l d
      induction l generalizing d with
      | nil => rfl
      | cons a t ih =>
        cases t with
        | nil => rfl
        | cons b r =>
          rw [List.reverse_cons, hhd (by simp)]
          exact ih d
    exact haux (list x) (fallback x)
  rwa [hEq] at h

/-- `List.findSome?` with captured input is computable in polynomial time. -/
theorem computableInPolyTime_listFindSomeWithInput {γ α β : Type}
    {encIn : γ ↪ List Bool} {encA : α ↪ List Bool} {encB : β ↪ List Bool}
    {list : γ → List α} {f : γ → α → Option β}
    (hlist : ComputableInPolyTime list encIn (encList encA))
    (hf : ComputableInPolyTime (fun p : γ × α => f p.1 p.2)
      (encPair encIn encA) (encOption encB)) :
    ComputableInPolyTime (fun x => (list x).findSome? (f x)) encIn (encOption encB) := by
  have hmap : ComputableInPolyTime (fun x => (list x).map (f x))
      encIn (encList (encOption encB)) :=
    mapWithInput hlist hf
  have hfil : ComputableInPolyTime (fun x => ((list x).map (f x)).filter Option.isSome)
      encIn (encList (encOption encB)) :=
    (filter (optionIsSome (id' (encIn := encOption encB)))).comp hmap
  have h := (headD (encA := encOption encB) (encL := encList (encOption encB)) none).comp hfil
  have hEq : ((fun l : List (Option β) => l.headD none) ∘
      fun x => ((list x).map (f x)).filter Option.isSome) =
      fun x => (list x).findSome? (f x) := by
    funext x
    have haux : ∀ l : List α,
        ((l.map (f x)).filter Option.isSome).headD none = l.findSome? (f x) := by
      intro l
      induction l with
      | nil => rfl
      | cons a t ih =>
        simp only [List.map_cons, List.filter_cons, List.findSome?_cons]
        cases f x a with
        | none => simpa using ih
        | some b => rfl
    exact haux (list x)
  rwa [hEq] at h

/-- `List.filterMap` with captured input is computable in polynomial time. -/
theorem computableInPolyTime_listFilterMapWithInput {γ α β : Type}
    {encIn : γ ↪ List Bool} {encA : α ↪ List Bool} {encB : β ↪ List Bool}
    {list : γ → List α} {f : γ → α → Option β}
    (hlist : ComputableInPolyTime list encIn (encList encA))
    (hf : ComputableInPolyTime (fun p : γ × α => f p.1 p.2)
      (encPair encIn encA) (encOption encB)) :
    ComputableInPolyTime (fun x => (list x).filterMap (f x)) encIn (encList encB) := by
  have hfm : ComputableInPolyTime (fun x =>
      (list x).flatMap fun a => (f x a).elim [] fun b => [b]) encIn (encList encB) := by
    refine flatMapWithInput hlist ?_
    exact optionElimWithInput (body := fun _ b => [b]) hf (const [])
      (cons' (snd (encPair encIn encA) encB) (const []))
  have hEq : (fun x => (list x).flatMap fun a => (f x a).elim [] fun b => [b]) =
      fun x => (list x).filterMap (f x) := by
    funext x
    have haux : ∀ l : List α,
        (l.flatMap fun a => (f x a).elim [] fun b => [b]) = l.filterMap (f x) := by
      intro l
      induction l with
      | nil => rfl
      | cons a t ih =>
        simp only [List.flatMap_cons, List.filterMap_cons, ih]
        cases f x a <;> simp
    exact haux (list x)
  rwa [hEq] at hfm

/-- `List.takeWhile` with captured input is computable in polynomial time. -/
theorem computableInPolyTime_listTakeWhileWithInput {γ α : Type}
    {encIn : γ ↪ List Bool} {encA : α ↪ List Bool}
    {list : γ → List α} {p : γ → α → Bool}
    (hlist : ComputableInPolyTime list encIn (encList encA))
    (hp : ComputableInPolyTime (fun q : γ × α => p q.1 q.2) (encPair encIn encA) encBool) :
    ComputableInPolyTime (fun x => (list x).takeWhile (p x)) encIn (encList encA) := by
  have hfind : ComputableInPolyTime (fun x =>
      (list x).zipIdx.find? fun q => !(p x q.1))
      encIn (encOption (encPair encA encUnary)) :=
    findWithInput ((zipIdx encA).comp hlist)
      (bool_not.comp (hp.comp
        ((fst encIn (encPair encA encUnary)).prod
          ((fst encA encUnary).comp (snd encIn (encPair encA encUnary))))))
  have h := optionElimWithInput (body := fun x q => (list x).take q.2) hfind hlist
    (listTakeWithInput (hlist.comp (fst encIn (encPair encA encUnary)))
      ((snd encA encUnary).comp (snd encIn (encPair encA encUnary))))
  have hEq : (fun x => ((list x).zipIdx.find? fun q => !(p x q.1)).elim (list x) fun q =>
      (list x).take q.2) = fun x => (list x).takeWhile (p x) := by
    funext x
    have haux : ∀ (l : List α) (k : ℕ),
        ((l.zipIdx k).find? fun q => !(p x q.1)).elim l (fun q => l.take (q.2 - k)) =
          l.takeWhile (p x) := by
      intro l
      induction l with
      | nil => intro k; simp
      | cons a t ih =>
        intro k
        simp only [List.zipIdx_cons, List.find?_cons, List.takeWhile_cons]
        cases hpa : p x a with
        | false =>
          simp only [Bool.not_false, Option.elim_some, Nat.sub_self, List.take_zero,
            Bool.false_eq_true, ↓reduceIte]
        | true =>
          simp only [Bool.not_true, ↓reduceIte]
          have ihk := ih (k + 1)
          cases hf : (t.zipIdx (k + 1)).find? (fun q => !(p x q.1)) with
          | none =>
            simp only [hf, Option.elim_none] at ihk ⊢
            exact congrArg (a :: ·) ihk
          | some q =>
            have hmem := List.mem_of_find?_eq_some hf
            have hge : k + 1 ≤ q.2 := by
              obtain ⟨i, hi, hq⟩ := List.getElem_of_mem hmem
              have hq2 := congrArg Prod.snd hq
              simp only [List.getElem_zipIdx] at hq2
              omega
            simp only [hf, Option.elim_some] at ihk ⊢
            have hsub : q.2 - k = (q.2 - (k + 1)) + 1 := by omega
            rw [hsub, List.take_succ_cons, ihk]
    simpa using haux (list x) 0
  rwa [hEq] at h

/-- `rotateLeft` is computable in polynomial time. -/
theorem computableInPolyTime_rotateLeft {γ α : Type}
    {encIn : γ ↪ List Bool} {encA : α ↪ List Bool}
    {list : γ → List α} {j : γ → ℕ}
    (hlist : ComputableInPolyTime list encIn (encList encA))
    (hj : ComputableInPolyTime j encIn encUnary) :
    ComputableInPolyTime (fun x => rotateLeft (list x) (j x)) encIn (encList encA) :=
  listAppend' (listDropWithInput hlist hj) (listTakeWithInput hlist hj)

end Papers.arxiv_2311_17010
