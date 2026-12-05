module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shiri Chechik, Shay Mozes, Oren Weimann,
   "Õptimal Fault-Tolerant Reachability Labeling in Planar Graphs", arXiv:2307.07222,
   https://arxiv.org/abs/2307.07222. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2307_07222.LabelEncoding
public import CslibFrontier.Computability.Machines.Turing.MultiTape.PolyTime

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Fold
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain

/-!
# Polynomial-Time Helpers for Sub-Queries

This module proves polynomial-time computability on deterministic multi-tape Turing machines
(`Turing.MultiTapeTM.ComputableInPolyTime`) for the constituent pure-data query routines used by
`fullDecode`: common prefix, Section 4.1 auxiliary and Section 4.2 secondary queries, Thorup's
non-faulty query, Section 3.1 Corollary 1 query (`cor41Query`), and Section 3.2 entry-recovery
query (`entryQuery`).

## Main results

* `Papers.arxiv_2307_07222.secondaryQuery_polyTime`
* `Papers.arxiv_2307_07222.thorupQuery_polyTime`
* `Papers.arxiv_2307_07222.cor41Query_polyTime`
* `Papers.arxiv_2307_07222.entryQuery_polyTime`

## References

* Shiri Chechik, Shay Mozes, Oren Weimann,
  *"Õptimal Fault-Tolerant Reachability Labeling in Planar Graphs"*, arXiv:2307.07222 (2023).
-/

public section

namespace Papers.arxiv_2307_07222

open Turing.MultiTapeTM

section PolyTimeHelpers

open ComputableInPolyTime

lemma polyTime_bool_not {α : Type} {enc : α ↪ List Bool} {f : α → Bool}
    (hf : ComputableInPolyTime f enc encBool) :
    ComputableInPolyTime (fun x ↦ !f x) enc encBool :=
  (of_finite (fun b : Bool ↦ !b)).comp hf

lemma polyTime_bool_and {α : Type} {enc : α ↪ List Bool} {f g : α → Bool}
    (hf : ComputableInPolyTime f enc encBool) (hg : ComputableInPolyTime g enc encBool) :
    ComputableInPolyTime (fun x ↦ f x && g x) enc encBool :=
  (of_finite (fun p : Bool × Bool ↦ p.1 && p.2)).comp (hf.prod hg)

lemma polyTime_bool_or {α : Type} {enc : α ↪ List Bool} {f g : α → Bool}
    (hf : ComputableInPolyTime f enc encBool) (hg : ComputableInPolyTime g enc encBool) :
    ComputableInPolyTime (fun x ↦ f x || g x) enc encBool :=
  (of_finite (fun p : Bool × Bool ↦ p.1 || p.2)).comp (hf.prod hg)

lemma polyTime_beq {α β : Type} [BEq β] [LawfulBEq β] {encA : α ↪ List Bool}
    {encB : β ↪ List Bool} {f g : α → β}
    (hf : ComputableInPolyTime f encA encB) (hg : ComputableInPolyTime g encA encB) :
    ComputableInPolyTime (fun x ↦ f x == g x) encA encBool := by
  let _ : DecidableEq β := fun a b ↦ decidable_of_iff ((a == b) = true) beq_iff_eq
  convert decide_eq' hf hg using 1
  funext x; rw [Bool.eq_iff_iff]; simp

lemma polyTime_bne {α β : Type} [BEq β] [LawfulBEq β] {encA : α ↪ List Bool}
    {encB : β ↪ List Bool} {f g : α → β}
    (hf : ComputableInPolyTime f encA encB) (hg : ComputableInPolyTime g encA encB) :
    ComputableInPolyTime (fun x ↦ f x != g x) encA encBool :=
  polyTime_bool_not (polyTime_beq hf hg)

lemma ite_decide_eq {α : Type} (p : Prop) {d₁ : Decidable p} [d₂ : Decidable p]
    {d₃ : Decidable (@decide p d₁ = true)} (a b : α) :
    @ite α (@decide p d₁ = true) d₃ a b = @ite α p d₂ a b := by
  by_cases hp : p <;> simp [hp]

private lemma optMinPayload_eq_or {α : Type} (a b : Option (ℕ × α)) :
    optMinPayload a b = a ∨ optMinPayload a b = b := by
  cases a with
  | none => simp
  | some p =>
    rcases p with ⟨i, pa⟩
    cases b with
    | none => simp
    | some q =>
      rcases q with ⟨j, pb⟩
      simp only [optMinPayload_some_some]
      split_ifs <;> simp

lemma optionElimWithInput' {α β γ : Type} {encA : α ↪ List Bool}
    {encB : β ↪ List Bool} {encC : γ ↪ List Bool}
    {o : α → Option β} {d : α → γ} {g : α × β → γ}
    (ho : ComputableInPolyTime o encA (encOption encB))
    (hd : ComputableInPolyTime d encA encC)
    (hg : ComputableInPolyTime g (encPair encA encB) encC) :
    ComputableInPolyTime (fun x ↦ (o x).elim (d x) (fun b ↦ g (x, b))) encA encC :=
  optionElimWithInput (body := fun a b ↦ g (a, b)) ho hd hg

lemma optionMapWithInput' {α β γ : Type} {encA : α ↪ List Bool}
    {encB : β ↪ List Bool} {encC : γ ↪ List Bool}
    {o : α → Option β} {g : α × β → γ}
    (ho : ComputableInPolyTime o encA (encOption encB))
    (hg : ComputableInPolyTime g (encPair encA encB) encC) :
    ComputableInPolyTime (fun x ↦ (o x).map (fun b ↦ g (x, b))) encA (encOption encC) :=
  optionMapWithInput (f := fun a b ↦ g (a, b)) ho hg

lemma findWithInput' {α β : Type} {encA : α ↪ List Bool} {encB : β ↪ List Bool}
    {l : α → List β} {p : α × β → Bool}
    (hl : ComputableInPolyTime l encA (encList encB))
    (hp : ComputableInPolyTime p (encPair encA encB) encBool) :
    ComputableInPolyTime (fun x ↦ (l x).find? (fun b ↦ p (x, b))) encA (encOption encB) :=
  findWithInput (test := fun a b ↦ p (a, b)) hl hp

lemma anyWithInput' {α β : Type} {encA : α ↪ List Bool} {encB : β ↪ List Bool}
    {l : α → List β} {p : α × β → Bool}
    (hl : ComputableInPolyTime l encA (encList encB))
    (hp : ComputableInPolyTime p (encPair encA encB) encBool) :
    ComputableInPolyTime (fun x ↦ (l x).any (fun b ↦ p (x, b))) encA encBool :=
  anyWithInput (test := fun a b ↦ p (a, b)) hl hp

lemma filterWithInput' {α β : Type} {encA : α ↪ List Bool} {encB : β ↪ List Bool}
    {l : α → List β} {p : α × β → Bool}
    (hl : ComputableInPolyTime l encA (encList encB))
    (hp : ComputableInPolyTime p (encPair encA encB) encBool) :
    ComputableInPolyTime (fun x ↦ (l x).filter (fun b ↦ p (x, b))) encA (encList encB) :=
  filterWithInput (test := fun a b ↦ p (a, b)) hl hp

private lemma flatMapWithInput' {α β γ : Type} {encA : α ↪ List Bool}
    {encB : β ↪ List Bool} {encC : γ ↪ List Bool}
    {l : α → List β} {g : α × β → List γ}
    (hl : ComputableInPolyTime l encA (encList encB))
    (hg : ComputableInPolyTime g (encPair encA encB) (encList encC)) :
    ComputableInPolyTime (fun x ↦ (l x).flatMap (fun b ↦ g (x, b))) encA (encList encC) :=
  flatMapWithInput (f := fun a b ↦ g (a, b)) hl hg

private lemma polyTime_optionBindWithInput {α β γ : Type} {encA : α ↪ List Bool}
    {encB : β ↪ List Bool} {encC : γ ↪ List Bool}
    {o : α → Option β} {f : α × β → Option γ}
    (ho : ComputableInPolyTime o encA (encOption encB))
    (hf : ComputableInPolyTime f (encPair encA encB) (encOption encC)) :
    ComputableInPolyTime (fun a ↦ (o a).bind (fun b ↦ f (a, b))) encA (encOption encC) := by
  have h := optionElimWithInput' ho (const (encOut := encOption encC) none) hf
  convert h using 1; funext a; cases o a <;> rfl

/-- Polynomial-time `Option` pattern match with access to the ambient input. -/
lemma optionMatchWithInput' {α β γ : Type} {encA : α ↪ List Bool}
    {encB : β ↪ List Bool} {encC : γ ↪ List Bool}
    {o : α → Option β} {n : α → γ} {s : α × β → γ}
    (ho : ComputableInPolyTime o encA (encOption encB))
    (hn : ComputableInPolyTime n encA encC)
    (hs : ComputableInPolyTime s (encPair encA encB) encC) :
    ComputableInPolyTime (fun x ↦ match o x with | none => n x | some b => s (x, b))
      encA encC := by
  convert optionElimWithInput' ho hn hs using 1
  funext x; cases o x <;> rfl

/-- Polynomial-time conditional branching on a decidable predicate. -/
lemma ite_prop' {α β : Type} {encA : α ↪ List Bool} {encB : β ↪ List Bool}
    {P : α → Prop} [∀ x, Decidable (P x)] {t e : α → β}
    (hc : ComputableInPolyTime (fun x ↦ decide (P x)) encA encBool)
    (ht : ComputableInPolyTime t encA encB)
    (he : ComputableInPolyTime e encA encB) :
    ComputableInPolyTime (fun x ↦ if P x then t x else e x) encA encB := by
  convert ite' hc ht he using 1
  funext x; by_cases h : P x <;> simp [h]

/-- Generic polynomial-time selector fold: if `step (par x) acc a` always returns either `acc` or
`cand (par x) a`, then `foldl (step (par x)) (init x) (list x)` is computable in polynomial time. -/
private lemma polyTime_foldl_select {γ α β π : Type} {encIn : γ ↪ List Bool}
    {encA : α ↪ List Bool} {encB : β ↪ List Bool} {encP : π ↪ List Bool}
    {par : γ → π} {list : γ → List α} {init : γ → β}
    {step : π → β → α → β} {cand : π → α → β}
    (hpar : ComputableInPolyTime par encIn encP)
    (hlist : ComputableInPolyTime list encIn (encList encA))
    (hinit : ComputableInPolyTime init encIn encB)
    (hstep : ComputableInPolyTime (fun q : (π × β) × α ↦ step q.1.1 q.1.2 q.2)
      (encPair (encPair encP encB) encA) encB)
    (hcand : ComputableInPolyTime (fun q : π × α ↦ cand q.1 q.2) (encPair encP encA) encB)
    (hpick : ∀ p acc a, step p acc a = acc ∨ step p acc a = cand p a) :
    ComputableInPolyTime (fun x ↦ (list x).foldl (step (par x)) (init x)) encIn encB := by
  obtain ⟨cI, dI, hI⟩ := hinit.polyBounded_length.exists_le
  obtain ⟨cP, dP, hP⟩ := hpar.polyBounded_length.exists_le
  obtain ⟨cL, dL, hL⟩ := hlist.polyBounded_length.exists_le
  obtain ⟨cC, dC, hC⟩ := hcand.polyBounded_length.exists_le
  let B : γ → ℕ := fun x ↦
    cI * ((encIn x).length + 1) ^ dI +
    cC * (2 * (cP * ((encIn x).length + 1) ^ dP) + 1 + cL * ((encIn x).length + 1) ^ dL + 1) ^ dC
  have hB : PolyBounded (fun x ↦ (encIn x).length) B := by
    let P : ℕ → ℕ := fun n ↦
      cI * (n + 1) ^ dI + cC * (2 * (cP * (n + 1) ^ dP) + 1 + cL * (n + 1) ^ dL + 1) ^ dC
    have hPp : Cslib.PolynomiallyBounded P := by dsimp [P]; fun_prop
    obtain ⟨C, d, hCd⟩ := Cslib.polynomiallyBounded_iff_le.mp hPp
    exact PolyBounded.of_forall_le C d fun x ↦ hCd _
  refine foldlWith (encA := encA) (encL := encList encA) (encB := encB) (encP := encP)
    hpar hlist hinit hstep hB fun x i _ ↦ ?_
  have hreach : ∀ (l : List α), (∀ a ∈ l, a ∈ list x) →
      l.foldl (step (par x)) (init x) = init x ∨
        ∃ a ∈ list x, l.foldl (step (par x)) (init x) = cand (par x) a := by
    intro l hl
    suffices ∀ acc, (acc = init x ∨ ∃ a ∈ list x, acc = cand (par x) a) →
        l.foldl (step (par x)) acc = init x ∨
          ∃ a ∈ list x, l.foldl (step (par x)) acc = cand (par x) a from
      this (init x) (Or.inl rfl)
    induction l with
    | nil => intro acc hacc; exact hacc
    | cons y tl ih =>
      intro acc hacc
      refine ih (fun a ha ↦ hl a (List.mem_cons_of_mem _ ha)) (step (par x) acc y) ?_
      rcases hpick (par x) acc y with h1 | h2
      · rw [h1]; exact hacc
      · exact Or.inr ⟨y, hl y (List.mem_cons_self ..), h2⟩
  rcases hreach ((list x).take i) (fun a ha ↦ List.mem_of_mem_take ha) with heq | ⟨a, ha, heq⟩
  · rw [heq]; exact le_trans (hI x) (Nat.le_add_right _ _)
  · rw [heq]
    have ha_len : (encA a).length ≤ (encList encA (list x)).length :=
      length_le_encList_of_mem encA ha
    have hpair_le : (encPair encP encA (par x, a)).length ≤
        2 * (cP * ((encIn x).length + 1) ^ dP) + 1 + cL * ((encIn x).length + 1) ^ dL := by
      rw [length_encPair]; dsimp only
      have := hP x; have := hL x; omega
    have hc_le : (encB (cand (par x) a)).length ≤
        cC * (2 * (cP * ((encIn x).length + 1) ^ dP) + 1 +
          cL * ((encIn x).length + 1) ^ dL + 1) ^ dC :=
      le_trans (hC (par x, a)) (Nat.mul_le_mul_left cC (Nat.pow_le_pow_left (by omega) dC))
    exact le_trans hc_le (Nat.le_add_left _ _)

private def cpStep (state : List Bool × Bool × List Bool) (a : Bool) :
    List Bool × Bool × List Bool :=
  if state.2.1 && !state.1.isEmpty && (state.1.headD false == a) then
    (state.1.tail, true, state.2.2 ++ [a])
  else
    ([], false, state.2.2)

private lemma cpStep_foldl (p q acc : List Bool) (m : Bool) :
    (p.foldl cpStep (q, m, acc)).2.2 = if m then acc ++ commonPrefix p q else acc := by
  induction p generalizing q acc m with
  | nil => cases m <;> simp [commonPrefix_nil_left]
  | cons a as ih =>
    cases m with
    | false =>
      simp only [List.foldl_cons, cpStep, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
      simpa using ih [] acc false
    | true =>
      cases q with
      | nil =>
        simp only [List.foldl_cons, cpStep, List.isEmpty_nil, Bool.not_true, Bool.and_false,
          Bool.false_and, Bool.false_eq_true, ↓reduceIte, commonPrefix_nil_right, List.append_nil]
        simpa using ih [] acc false
      | cons b bs =>
        simp only [List.foldl_cons, cpStep, List.isEmpty_cons, Bool.not_false, Bool.true_and,
          List.headD_cons, List.tail_cons, commonPrefix_cons_cons]
        by_cases hab : a = b
        · subst hab
          simp only [beq_self_eq_true, ↓reduceIte, ih bs (acc ++ [a]) true, List.append_assoc,
            List.singleton_append]
        · have hba : (b == a) = false := beq_false_of_ne (Ne.symm hab)
          simp only [hba, hab, Bool.false_eq_true, ↓reduceIte, List.append_nil]
          simpa using ih [] acc false

private lemma cpStep_lengths (p q acc : List Bool) (m : Bool) :
    (p.foldl cpStep (q, m, acc)).1.length ≤ q.length ∧
    (p.foldl cpStep (q, m, acc)).2.2.length ≤ acc.length + p.length := by
  induction p generalizing q acc m with
  | nil => simp
  | cons a as ih =>
    simp only [List.foldl_cons, cpStep, List.length_cons]
    split_ifs with h
    · obtain ⟨h1, h2⟩ := ih q.tail (acc ++ [a]) true
      simp only [List.length_tail, List.length_append, List.length_singleton] at h1 h2
      omega
    · obtain ⟨h1, h2⟩ := ih [] acc false
      simp only [List.length_nil] at h1; omega

lemma commonPrefix_polyTime :
    ComputableInPolyTime (fun p : PieceId × PieceId ↦ commonPrefix p.1 p.2)
      (encPair encBits encBits) encBits := by
  let encSt := encPair encBits (encPair encBool encBits)
  have hstep : ComputableInPolyTime (fun q : (List Bool × Bool × List Bool) × Bool ↦
      cpStep q.1 q.2) (encPair encSt encBool) encSt := by
    unfold cpStep
    have hq := fst encSt encBool
    have ha := snd encSt encBool
    have hr := (fst encBits (encPair encBool encBits)).comp hq
    have hm := (fst encBool encBits).comp ((snd encBits (encPair encBool encBits)).comp hq)
    have hacc := (snd encBool encBits).comp ((snd encBits (encPair encBool encBits)).comp hq)
    have hcond := polyTime_bool_and (polyTime_bool_and hm (polyTime_bool_not (bitsIsEmpty.comp hr)))
      (polyTime_beq ((headD (encA := encBool) (encL := encBits) false).comp hr) ha)
    have hthen := ((tail (encA := encBool) (encL := encBits)).comp hr).prod
      ((const (encOut := encBool) true).prod
        (bitsAppend hacc (bitsCons ha (const (encOut := encBits) []))))
    have helse := (const (encOut := encBits) ([] : List Bool)).prod
      ((const (encOut := encBool) false).prod hacc)
    exact ite' hcond hthen helse
  have hinit : ComputableInPolyTime (fun p : PieceId × PieceId ↦ (p.2, true, ([] : List Bool)))
      (encPair encBits encBits) encSt :=
    (snd encBits encBits).prod
      ((const (encOut := encBool) true).prod (const (encOut := encBits) []))
  have hfold := foldl' (encA := encBool) (encL := encBits) (encB := encSt)
    (fst encBits encBits) hinit hstep
    (B := fun p : PieceId × PieceId ↦ 2 * (encPair encBits encBits p).length + 8)
    (PolyBounded.of_forall_le 8 1 fun p ↦ by simp; omega)
    (fun p i _ ↦ by
      obtain ⟨h1, h2⟩ := cpStep_lengths (p.1.take i) p.2 [] true
      simp only [encSt, length_encPair, encBits_apply, encBool_apply, List.length_singleton,
        List.length_nil, zero_add, List.length_take] at h1 h2 ⊢
      omega)
  have hout := ((snd encBool encBits).comp ((snd encBits (encPair encBool encBits)).comp hfold))
  convert hout using 1
  funext p; simp [cpStep_foldl]

private lemma isPrefix_polyTime {α : Type} {enc : α ↪ List Bool} {f g : α → PieceId}
    (hf : ComputableInPolyTime f enc encBits) (hg : ComputableInPolyTime g enc encBits) :
    ComputableInPolyTime (fun x ↦ decide (f x <+: g x)) enc encBool := by
  have h := decide_eq' (commonPrefix_polyTime.comp (hf.prod hg)) hf
  convert h using 1
  funext x
  rw [decide_eq_decide]
  exact ⟨commonPrefix_eq_left_of_isPrefix, fun heq ↦ heq ▸ commonPrefix_isPrefix_right _ _⟩

private lemma mem_list_polyTime {α β : Type} [DecidableEq β] {encA : α ↪ List Bool}
    {encB : β ↪ List Bool} {x : α → β} {l : α → List β}
    (hx : ComputableInPolyTime x encA encB) (hl : ComputableInPolyTime l encA (encList encB)) :
    ComputableInPolyTime (fun a ↦ decide (x a ∈ l a)) encA encBool := by
  have h := anyWithInput' hl (decide_eq' (snd encA encB) (hx.comp (fst encA encB)))
  convert h using 1
  funext a
  rw [Bool.eq_iff_iff, decide_eq_true_iff, List.any_eq_true]
  simp only [decide_eq_true_eq, Function.comp_apply]
  exact ⟨fun hm ↦ ⟨x a, hm, rfl⟩, fun ⟨y, hy, heq⟩ ↦ heq ▸ hy⟩

lemma optLeBool_polyTime {α : Type} {enc : α ↪ List Bool} {f g : α → Option ℕ}
    (hf : ComputableInPolyTime f enc (encOption encNat))
    (hg : ComputableInPolyTime g enc (encOption encNat)) :
    ComputableInPolyTime (fun x ↦ optLeBool (f x) (g x)) enc encBool := by
  have h := optionElimWithInput' hf (const (encOut := encBool) false)
    (optionElimWithInput' (hg.comp (fst enc encNat)) (const (encOut := encBool) false)
      (binary_le' ((snd enc encNat).comp (fst (encPair enc encNat) encNat))
        (snd (encPair enc encNat) encNat)))
  convert h using 1
  funext x
  simp only [Function.comp_apply]
  cases f x <;> cases g x <;> simp

private lemma optMin_polyTime {α : Type} {enc : α ↪ List Bool} {f g : α → Option ℕ}
    (hf : ComputableInPolyTime f enc (encOption encNat))
    (hg : ComputableInPolyTime g enc (encOption encNat)) :
    ComputableInPolyTime (fun x ↦ optMin (f x) (g x)) enc (encOption encNat) := by
  have h := optionElimWithInput' hf hg
    (optionElimWithInput' (hg.comp (fst enc encNat))
      ((optionSome encNat).comp (snd enc encNat))
      ((optionSome encNat).comp
        (ite' (binary_le' ((snd enc encNat).comp (fst (encPair enc encNat) encNat))
            (snd (encPair enc encNat) encNat))
          ((snd enc encNat).comp (fst (encPair enc encNat) encNat))
          (snd (encPair enc encNat) encNat))))
  convert h using 1
  funext x
  simp only [Function.comp_apply]
  cases f x <;> cases g x <;> simp [min_def]

lemma optRevLeBool_polyTime {α : Type} {enc : α ↪ List Bool}
    {f g : α → Option ℕ} {len : α → ℕ}
    (hf : ComputableInPolyTime f enc (encOption encNat))
    (hg : ComputableInPolyTime g enc (encOption encNat))
    (hlen : ComputableInPolyTime len enc encNat) :
    ComputableInPolyTime (fun x ↦ optRevLeBool (f x) (g x) (len x)) enc encBool := by
  have h := optionElimWithInput' hf (const (encOut := encBool) false)
    (optionElimWithInput' (hg.comp (fst enc encNat)) (const (encOut := encBool) false)
      (binary_le'
        (binary_add'
          (binary_add' ((snd enc encNat).comp (fst (encPair enc encNat) encNat))
            (snd (encPair enc encNat) encNat))
          (const (encOut := encNat) 1))
        (hlen.comp ((fst enc encNat).comp (fst (encPair enc encNat) encNat)))))
  convert h using 1
  funext x
  simp only [Function.comp_apply]
  cases f x <;> cases g x <;> rfl

private lemma inOptInterval_polyTime {α : Type} {enc : α ↪ List Bool}
    {iv : α → Option (ℕ × ℕ)} {i : α → ℕ}
    (hiv : ComputableInPolyTime iv enc (encOption (encPair encNat encNat)))
    (hi : ComputableInPolyTime i enc encNat) :
    ComputableInPolyTime (fun x ↦ inOptInterval (iv x) (i x)) enc encBool := by
  have h := optionElimWithInput' hiv (const (encOut := encBool) false)
    (polyTime_bool_and
      (binary_le' ((fst encNat encNat).comp (snd enc (encPair encNat encNat)))
        (hi.comp (fst enc (encPair encNat encNat))))
      (binary_le' (hi.comp (fst enc (encPair encNat encNat)))
        ((snd encNat encNat).comp (snd enc (encPair encNat encNat)))))
  convert h using 1
  funext x
  simp only [Function.comp_apply]
  cases iv x with
  | none => exact inOptInterval_none _
  | some ab => rcases ab with ⟨a, b⟩; simp [inOptInterval_some]

private lemma optMinPayload_polyTime {α β : Type} {enc : α ↪ List Bool} {encB : β ↪ List Bool}
    {f g : α → Option (ℕ × β)}
    (hf : ComputableInPolyTime f enc (encOption (encPair encNat encB)))
    (hg : ComputableInPolyTime g enc (encOption (encPair encNat encB))) :
    ComputableInPolyTime (fun x ↦ optMinPayload (f x) (g x)) enc (encOption (encPair encNat encB))
      := by
  let encP := encPair encNat encB
  have h := optionElimWithInput' hf hg
    (optionElimWithInput' (hg.comp (fst enc encP))
      ((optionSome encP).comp (snd enc encP))
      ((optionSome encP).comp
        (ite' (binary_le'
            ((fst encNat encB).comp ((snd enc encP).comp (fst (encPair enc encP) encP)))
            ((fst encNat encB).comp (snd (encPair enc encP) encP)))
          ((snd enc encP).comp (fst (encPair enc encP) encP))
          (snd (encPair enc encP) encP))))
  convert h using 1
  funext x
  simp only [Function.comp_apply]
  cases f x with
  | none => simp
  | some p =>
    rcases p with ⟨i, pa⟩
    cases g x with
    | none => simp
    | some q =>
      rcases q with ⟨j, pb⟩
      simp only [optMinPayload_some_some, Option.elim_some, ite_decide_eq]
      split_ifs <;> rfl

end PolyTimeHelpers

section QueryPolyTimeAux

open ComputableInPolyTime

lemma equivPathIdSymm_polyTime :
    ComputableInPolyTime equivPathId.symm (encPair encBool (encPair encBits encNat)) encPathId :=
  of_eq fun ⟨b, _, _⟩ ↦ by cases b <;> rfl

private lemma equivCrossing_polyTime :
    ComputableInPolyTime equivCrossing encCrossing
      (encPair encNat (encPair (encOption encNat) (encOption encNat))) := of_eq fun _ ↦ rfl

private lemma equivSec_polyTime :
    ComputableInPolyTime equivSec encSec (encPair encNat (encPair encAuxChain (encPair encAuxChain
      (encPair (encOption encCrossing) (encPair (encOption encCrossing)
        (encPair (encOption encCrossing) (encOption encCrossing))))))) := of_eq fun _ ↦ rfl

private lemma equivThorup_polyTime :
    ComputableInPolyTime equivThorup encThorup (encPair encBits (encList (encPair encBits
      (encPair encNat (encPair (encOption encNat) (encOption encNat)))))) := of_eq fun _ ↦ rfl

private lemma equivCor41SEntry_polyTime :
    ComputableInPolyTime equivCor41SEntry encCor41SEntry (encPair encBits (encPair encNat
      (encPair encPathId (encPair (encOption encNat) (encPair encBool (encOption encNat)))))) :=
  of_eq fun _ ↦ rfl

private lemma equivCor41FEntry_polyTime :
    ComputableInPolyTime equivCor41FEntry encCor41FEntry (encPair encBits (encPair encNat
      (encPair encPathId (encPair encBool (encPair (encOption encNat) (encOption encNat)))))) :=
  of_eq fun _ ↦ rfl

private lemma equivCor41S_polyTime :
    ComputableInPolyTime equivCor41SLabel encCor41SLabel (encPair encNat (encPair (encList encBits)
      (encPair (encList (encPair encNat (encPair encPathId (encOption encNat))))
        (encPair (encList (encPair encPathId (encOption encNat)))
          (encPair (encList (encPair encBits (encPair encPathId (encOption encNat))))
            (encList encCor41SEntry)))))) := of_eq fun _ ↦ rfl

private lemma equivCor41F_polyTime :
    ComputableInPolyTime equivCor41FLabel encCor41FLabel (encPair encNat (encPair (encList encBits)
      (encPair (encList (encPair encNat (encPair encPathId (encOption encNat))))
        (encPair (encList (encPair encPathId (encOption encNat)))
          (encList encCor41FEntry))))) := of_eq fun _ ↦ rfl

private lemma equivClaimZSEntry_polyTime {α : Type} (encA : α ↪ List Bool) :
    ComputableInPolyTime (equivClaimZSEntry α) (encClaimZSEntry encA)
      (encPair encBits (encPair encBool (encPair encNat (encPair encBits (encPair encNat
        (encPair (encOption (encPair encNat encA))
          (encPair (encOption (encPair (encPair encNat encNat) encA))
            (encOption (encPair (encPair encNat encNat) encA))))))))) := of_eq fun _ ↦ rfl

private lemma equivClaimZFEntry_polyTime {α : Type} (encA : α ↪ List Bool) :
    ComputableInPolyTime (equivClaimZFEntry α) (encClaimZFEntry encA)
      (encPair encBits (encPair encNat (encOption (encPair encNat encA)))) := of_eq fun _ ↦ rfl

private lemma equivEntryS_polyTime {α : Type} (encA : α ↪ List Bool) :
    ComputableInPolyTime (equivEntrySLabel α) (encEntrySLabel encA)
      (encPair encNat (encPair encBits (encPair (encList encBits)
        (encPair (encList (encPair encBits (encPair encBool (encPair encNat
          (encOption (encPair encNat encA))))))
          (encPair (encList (encPair encNat (encPair encBits (encPair encBool (encPair encNat
            (encOption (encPair encNat encA)))))))
            (encList (encClaimZSEntry encA))))))) := of_eq fun _ ↦ rfl

private lemma equivEntryF_polyTime {α : Type} (encA : α ↪ List Bool) :
    ComputableInPolyTime (equivEntryFLabel α) (encEntryFLabel encA)
      (encPair encNat (encPair encBits (encPair (encList encBits)
        (encPair encNat (encPair encNat
          (encPair (encList (encPair encNat (encPair encBool (encOption (encPair encNat encA)))))
            (encList (encClaimZFEntry encA)))))))) := of_eq fun _ ↦ rfl

lemma equivDir_polyTime :
    ComputableInPolyTime equivDirLabel encDirLabel encDirFlat := of_eq fun _ ↦ rfl

lemma equivSingleSlice_polyTime :
    ComputableInPolyTime equivSingleSlice encSingleSlice
      (encPair encDirLabel (encPair encDirLabel encThorup)) := of_eq fun _ ↦ rfl

lemma equivSmallSlice_polyTime :
    ComputableInPolyTime equivSmallSlice encSmallSlice
      (encPair encNat (encPair (encList (encPair encNat (encPair encNat encBool)))
        (encList (encPair encNat encBool)))) := of_eq fun _ ↦ rfl

lemma equivSlice_polyTime :
    ComputableInPolyTime equivSliceLabel encSliceLabel
      (encPair (encOption encSmallSlice) (encOption encSingleSlice)) := of_eq fun _ ↦ rfl

lemma equivFull_polyTime :
    ComputableInPolyTime equivFullLabel encFullLabel
      (encPair encNat (encPair encNat (encList (encPair encNat encSliceLabel)))) :=
  of_eq fun _ ↦ rfl

private lemma laminarQuery_polyTime :
    ComputableInPolyTime
      (fun p : (AuxChainTy × AuxChainTy) × (ℕ × ℕ) ↦ laminarQuery p.1.1 p.1.2 p.2.1 p.2.2)
      (encPair (encPair encAuxChain encAuxChain) (encPair encNat encNat))
      (encOption (encPair encNat encNat)) := by
  let encIn := encPair (encPair encAuxChain encAuxChain) (encPair encNat encNat)
  let encD := encPair encNat encNat
  have hcb : ComputableInPolyTime (fun p : (AuxChainTy × AuxChainTy) × (ℕ × ℕ) ↦ p.1.1)
      encIn encAuxChain := (fst encAuxChain encAuxChain).comp (fst _ _)
  have hcf : ComputableInPolyTime (fun p : (AuxChainTy × AuxChainTy) × (ℕ × ℕ) ↦ p.1.2)
      encIn encAuxChain := (snd encAuxChain encAuxChain).comp (fst _ _)
  have hb : ComputableInPolyTime (fun p : (AuxChainTy × AuxChainTy) × (ℕ × ℕ) ↦ p.2.1)
      encIn encNat := (fst encNat encNat).comp (snd _ _)
  have hf : ComputableInPolyTime (fun p : (AuxChainTy × AuxChainTy) × (ℕ × ℕ) ↦ p.2.2)
      encIn encNat := (snd encNat encNat).comp (snd _ _)
  have hmap1 : ComputableInPolyTime (fun p : (AuxChainTy × AuxChainTy) × (ℕ × ℕ) ↦
      p.1.1.map Prod.fst) encIn (encList encD) :=
    mapWith (fst encD (encOption encD) |>.comp (snd encBool (encPair encD (encOption encD))))
      (const (encOut := encBool) true) hcb
  have hfm : ComputableInPolyTime (fun p : (AuxChainTy × AuxChainTy) × (ℕ × ℕ) ↦
      p.1.2.filterMap Prod.snd) encIn (encList encD) := by
    let encE := encPair encD (encOption encD)
    have hflat : ComputableInPolyTime (fun p : (AuxChainTy × AuxChainTy) × (ℕ × ℕ) ↦
        p.1.2.flatMap fun x ↦ x.2.elim [] fun d ↦ [d]) encIn (encList encD) :=
      flatMapWithInput' hcf
        (optionElimWithInput'
          ((snd encD (encOption encD)).comp (snd encIn encE))
          (const (encOut := encList encD) [])
          ((cons encD).comp ((snd (encPair encIn encE) encD).prod
            (const (encOut := encList encD) []))))
    convert hflat using 1
    funext p
    induction p.1.2 with
    | nil => rfl
    | cons x xs ih => rcases x with ⟨a, o⟩; cases o <;> simp [ih]
  have hcands : ComputableInPolyTime (fun p : (AuxChainTy × AuxChainTy) × (ℕ × ℕ) ↦
      p.1.1.map Prod.fst ++ p.1.2.filterMap Prod.snd) encIn (encList encD) :=
    (listAppend encD).comp (hmap1.prod hfm)
  have hvalid : ComputableInPolyTime (fun p : (AuxChainTy × AuxChainTy) × (ℕ × ℕ) ↦
      (p.1.1.map Prod.fst ++ p.1.2.filterMap Prod.snd).filter fun d ↦
        intervalContains d p.2.1 && !intervalContains d p.2.2) encIn (encList encD) := by
    have hd1 := (fst encNat encNat).comp (snd encIn encD)
    have hd2 := (snd encNat encNat).comp (snd encIn encD)
    have hpb := hb.comp (fst encIn encD)
    have hpf := hf.comp (fst encIn encD)
    have hpred := polyTime_bool_and
      (polyTime_bool_and (binary_le' hd1 hpb) (binary_le' hpb hd2))
      (polyTime_bool_not (polyTime_bool_and (binary_le' hd1 hpf) (binary_le' hpf hd2)))
    have h := filterWithInput' hcands hpred
    convert h using 1
    funext p; congr 1
  have hchoose : ComputableInPolyTime (fun q : (Unit × Option (ℕ × ℕ)) × (ℕ × ℕ) ↦
      chooseLargerInterval q.1.2 (some q.2))
      (encPair (encPair encUnit (encOption encD)) encD) (encOption encD) := by
    let encQ := encPair (encPair encUnit (encOption encD)) encD
    have hacc := (snd encUnit (encOption encD)).comp (fst (encPair encUnit (encOption encD)) encD)
    have hd2 := snd (encPair encUnit (encOption encD)) encD
    have h := optionMatchWithInput' hacc ((optionSome encD).comp hd2)
      (ite_prop' (binary_lt'
          (binary_sub' ((snd encNat encNat).comp (snd encQ encD))
            ((fst encNat encNat).comp (snd encQ encD)))
          (binary_sub' ((snd encNat encNat).comp (hd2.comp (fst encQ encD)))
            ((fst encNat encNat).comp (hd2.comp (fst encQ encD)))))
        ((optionSome encD).comp (hd2.comp (fst encQ encD)))
        ((optionSome encD).comp (snd encQ encD)))
    convert h using 1
    funext ⟨⟨_, acc⟩, d2⟩
    cases acc <;> rfl
  exact polyTime_foldl_select (encP := encUnit) (encA := encD) (encB := encOption encD)
    (par := fun _ ↦ ())
    (init := fun _ ↦ none) (step := fun _ acc d ↦ chooseLargerInterval acc (some d))
    (cand := fun _ d ↦ some d) (const (encOut := encUnit) ()) hvalid
    (const (encOut := encOption encD) none) hchoose
    ((optionSome encD).comp (snd encUnit encD))
    (fun _ acc d ↦ by
      cases acc with
      | none => exact Or.inr rfl
      | some a =>
        by_cases hlt : a.2 - a.1 < d.2 - d.1
        · right; change (if a.2 - a.1 < d.2 - d.1 then some d else some a) = _; simp only [hlt,
            ↓reduceIte]
        · left; change (if a.2 - a.1 < d.2 - d.1 then some d else some a) = _; simp only [hlt,
            ↓reduceIte])

private lemma auxQuery_polyTime {α : Type} {enc : α ↪ List Bool}
    {lb lf : α → ℕ × AuxChainTy}
    (hlb : ComputableInPolyTime lb enc (encPair encNat encAuxChain))
    (hlf : ComputableInPolyTime lf enc (encPair encNat encAuxChain)) :
    ComputableInPolyTime (fun x ↦ auxQuery (lb x) (lf x)) enc encNat := by
  have hlq := laminarQuery_polyTime.comp
    ((((snd encNat encAuxChain).comp hlb).prod ((snd encNat encAuxChain).comp hlf)).prod
      (((fst encNat encAuxChain).comp hlb).prod ((fst encNat encAuxChain).comp hlf)))
  have h := optionMatchWithInput' hlq ((fst encNat encAuxChain).comp hlb)
    (ite_prop' (binary_le' ((fst encNat encNat).comp (snd enc (encPair encNat encNat)))
        (((fst encNat encAuxChain).comp hlb).comp (fst enc (encPair encNat encNat))))
      ((fst encNat encNat).comp (snd enc (encPair encNat encNat)))
      (((fst encNat encAuxChain).comp hlb).comp (fst enc (encPair encNat encNat))))
  convert h using 1
  funext x
  dsimp only [Function.comp_apply]
  cases hq : laminarQuery (lb x).2 (lf x).2 (lb x).1 (lf x).1 with
  | none =>
    change (match laminarQuery (lb x).2 (lf x).2 (lb x).1 (lf x).1 with
      | none => (lb x).1 | some d => min d.1 (lb x).1) = _
    rw [hq]
  | some d =>
    change (match laminarQuery (lb x).2 (lf x).2 (lb x).1 (lf x).1 with
      | none => (lb x).1 | some d => min d.1 (lb x).1) = _
    rw [hq]; exact min_def d.1 (lb x).1

lemma secondaryQuery_polyTime :
    ComputableInPolyTime (fun p : (SecondaryVertexLabel × SecondaryVertexLabel) × Bool ↦
        secondaryQuery p.1.1 p.1.2 p.2)
      (encPair (encPair encSec encSec) encBool) (encOption encNat) := by
  let encIn := encPair (encPair encSec encSec) encBool
  have hlb_f := equivSec_polyTime.comp
    ((fst encSec encSec).comp (fst (encPair encSec encSec) encBool))
  have hlf_f := equivSec_polyTime.comp
    ((snd encSec encSec).comp (fst (encPair encSec encSec) encBool))
  have hwa : ComputableInPolyTime (fun p : (SecondaryVertexLabel × SecondaryVertexLabel) × Bool ↦
      p.2) encIn encBool := snd _ _
  have hlb_idx := hlb_f.fst'; have hlb_fwd := hlb_f.snd'.fst'; have hlb_rev := hlb_f.snd'.snd'.fst'
  have hlf_idx := hlf_f.fst'; have hlf_fwd := hlf_f.snd'.fst'; have hlf_rev := hlf_f.snd'.snd'.fst'
  have hlf_bL := hlf_f.snd'.snd'.snd'.fst'; have hlf_bR := hlf_f.snd'.snd'.snd'.snd'.fst'
  have hlf_wL := hlf_f.snd'.snd'.snd'.snd'.snd'.fst'
  have hlf_wR := hlf_f.snd'.snd'.snd'.snd'.snd'.snd'
  have hcrossCand : ∀ {p' : _ → ℕ} {entry : _ → Option CrossingEntry},
      ComputableInPolyTime p' encIn encNat →
      ComputableInPolyTime entry encIn (encOption encCrossing) →
      ComputableInPolyTime (fun x ↦ match entry x with
        | none => none
        | some e => if p' x ≤ e.testEnd then (if x.2 then e.firstAfter else e.firstBefore)
          else none) encIn (encOption encNat) := fun {p' entry} hp' hent ↦ by
    have he := equivCrossing_polyTime.comp (snd encIn encCrossing)
    have h := optionMatchWithInput' hent (const (encOut := encOption encNat) none)
      (ite_prop' (binary_le' (hp'.comp (fst encIn encCrossing)) he.fst')
        (ite' (hwa.comp (fst encIn encCrossing)) he.snd'.snd' he.snd'.fst')
        (const (encOut := encOption encNat) none))
    convert h using 1
    funext x; cases entry x <;> rfl
  have hpFwd := auxQuery_polyTime (hlb_idx.prod hlb_fwd) (hlf_idx.prod hlf_fwd)
  have hpRev := auxQuery_polyTime (hlb_idx.prod hlb_rev) (hlf_idx.prod hlf_rev)
  have hbestFwd := optMin_polyTime (hcrossCand hpFwd hlf_bL) (hcrossCand hpFwd hlf_bR)
  have hbestRev := optMin_polyTime (hcrossCand hpRev hlf_wL) (hcrossCand hpRev hlf_wR)
  have hthen := ite' hwa (optMin_polyTime ((optionSome encNat).comp hpFwd) hbestFwd) hbestFwd
  have helse := ite' hwa hbestRev (optMin_polyTime ((optionSome encNat).comp hpRev) hbestRev)
  exact ite_prop' (binary_lt' hlf_idx hlb_idx) hthen helse

lemma thorupQuery_polyTime :
    ComputableInPolyTime (fun p : ThorupLabel × ThorupLabel ↦ thorupQuery p.1 p.2)
      (encPair encThorup encThorup) encBool := by
  let encIn := encPair encThorup encThorup
  let encE := encPair encBits (encPair encNat (encPair (encOption encNat) (encOption encNat)))
  have hlu := equivThorup_polyTime.comp (fst encThorup encThorup)
  have hlv := equivThorup_polyTime.comp (snd encThorup encThorup)
  have hlca := commonPrefix_polyTime.comp (hlu.fst'.prod hlv.fst')
  have hp := fst encIn encE
  have he := snd encIn encE
  have hpre := isPrefix_polyTime he.fst' (hlca.comp hp)
  have hfnd : ComputableInPolyTime (fun q : (ThorupLabel × ThorupLabel) × _ ↦
      lookupThorupEntry q.1.2.entries q.2.1 q.2.2.1)
      (encPair encIn encE) (encOption (encPair (encOption encNat) (encOption encNat))) :=
    optionMapWithInput'
      (findWithInput' (hlv.snd'.comp hp)
        (polyTime_bool_and
          (polyTime_beq (snd (encPair encIn encE) encE).fst' (he.fst'.comp (fst _ _)))
          (polyTime_beq (snd (encPair encIn encE) encE).snd'.fst' (he.snd'.fst'.comp (fst _ _)))))
      (snd (encPair encIn encE) encE).snd'.snd'
  have hmatch := optionMatchWithInput' hfnd (const (encOut := encBool) false)
    (optLeBool_polyTime (he.snd'.snd'.fst'.comp (fst _ _)) (snd _ _).snd')
  have hstep : ComputableInPolyTime (fun q : (ThorupLabel × ThorupLabel) × _ ↦
      decide (q.2.1 <+: commonPrefix q.1.1.homeId q.1.2.homeId) &&
        match lookupThorupEntry q.1.2.entries q.2.1 q.2.2.1 with
        | none => false
        | some (_, lv_last) => optLeBool q.2.2.2.1 lv_last) (encPair encIn encE) encBool := by
    have h := polyTime_bool_and hpre hmatch
    convert h using 1
    funext ⟨⟨lu, lv⟩, e⟩
    dsimp only [Function.comp_apply]
    cases lookupThorupEntry lv.entries e.1 e.2.1 <;> rfl
  exact anyWithInput' hlu.snd' hstep

private lemma selectHsf_polyTime :
    ComputableInPolyTime (fun p : (List PieceId × List PieceId) × PieceId ↦
        selectHsf p.1.1 p.1.2 p.2)
      (encPair (encPair (encList encBits) (encList encBits)) encBits)
      (encOption (encPair encBits encBool)) := by
  let encIn := encPair (encPair (encList encBits) (encList encBits)) encBits
  have hS : ComputableInPolyTime (fun p : (List PieceId × List PieceId) × PieceId ↦ p.1.1)
      encIn (encList encBits) :=
    (fst (encList encBits) (encList encBits)).comp
      (fst (encPair (encList encBits) (encList encBits)) encBits)
  have hF : ComputableInPolyTime (fun p : (List PieceId × List PieceId) × PieceId ↦ p.1.2)
      encIn (encList encBits) :=
    (snd (encList encBits) (encList encBits)).comp
      (fst (encPair (encList encBits) (encList encBits)) encBits)
  have hhtf := snd (encPair (encList encBits) (encList encBits)) encBits
  have hcommon : ComputableInPolyTime (fun p : (List PieceId × List PieceId) × PieceId ↦
      p.1.1.filter fun w ↦ decide (w ∈ p.1.2 ∧ p.2 <+: w)) encIn (encList encBits) := by
    have h := filterWithInput' hS
      (polyTime_bool_and
        (mem_list_polyTime (snd encIn encBits) (hF.comp (fst encIn encBits)))
        (isPrefix_polyTime (hhtf.comp (fst encIn encBits)) (snd encIn encBits)))
    convert h using 1
    funext ⟨⟨ancS, ancF⟩, htf⟩
    congr 1; funext w; rw [Bool.eq_iff_iff]; simp
  have hstep : ComputableInPolyTime (fun q : (Unit × Option PieceId) × PieceId ↦
      q.1.2.elim (some q.2) fun a ↦ if q.2.length > a.length then some q.2 else some a)
      (encPair (encPair encUnit (encOption encBits)) encBits) (encOption encBits) := by
    let encQ := encPair (encPair encUnit (encOption encBits)) encBits
    have hacc := (snd encUnit (encOption encBits)).comp
      (fst (encPair encUnit (encOption encBits)) encBits)
    have hw := snd (encPair encUnit (encOption encBits)) encBits
    have h := optionElimWithInput' hacc ((optionSome encBits).comp hw)
      (ite' (unary_lt' (length_bits.comp (snd encQ encBits))
          (length_bits.comp (hw.comp (fst encQ encBits))))
        ((optionSome encBits).comp (hw.comp (fst encQ encBits)))
        ((optionSome encBits).comp (snd encQ encBits)))
    convert h using 1
    funext ⟨⟨_, acc⟩, w⟩
    simp only [Function.comp_apply]
    cases acc with
    | none => rfl
    | some a => simp only [Option.elim_some, ite_decide_eq]
  have hbest := polyTime_foldl_select (encP := encUnit) (encA := encBits)
    (encB := encOption encBits) (par := fun _ ↦ ()) (init := fun _ ↦ none)
    (step := fun _ acc w ↦ acc.elim (some w) fun a ↦
      if w.length > a.length then some w else some a)
    (cand := fun _ w ↦ some w) (const (encOut := encUnit) ()) hcommon
    (const (encOut := encOption encBits) none) hstep
    ((optionSome encBits).comp (snd encUnit encBits))
    (fun _ acc w ↦ by
      cases acc with
      | none => exact Or.inr rfl
      | some a => simp only [Option.elim_some]; split_ifs <;> [right; left] <;> rfl)
  have hout := optionElimWithInput' hbest
    (const (encOut := encOption (encPair encBits encBool)) none)
    (ite'
      (mem_list_polyTime (bitsAppend (snd encIn encBits) (const (encOut := encBits) [true]))
        (hS.comp (fst encIn encBits)))
      ((optionSome (encPair encBits encBool)).comp
        ((snd encIn encBits).prod (const (encOut := encBool) true)))
      (ite'
        (mem_list_polyTime (bitsAppend (snd encIn encBits) (const (encOut := encBits) [false]))
          (hS.comp (fst encIn encBits)))
        ((optionSome (encPair encBits encBool)).comp
          ((snd encIn encBits).prod (const (encOut := encBool) false)))
        (const (encOut := encOption (encPair encBits encBool)) none)))
  convert hout using 1
  funext ⟨⟨ancS, ancF⟩, htf⟩
  let stepRaw : Option PieceId → PieceId → Option PieceId := fun acc w ↦
    match acc with
    | none => some w
    | some a => if w.length > a.length then some w else some a
  let stepElim : Option (List Bool) → List Bool → Option (List Bool) := fun acc w ↦
    acc.elim (some w) fun a ↦ if w.length > a.length then some w else some a
  have hsel : selectHsf ancS ancF htf =
      ((ancS.filter fun w ↦ decide (w ∈ ancF ∧ htf <+: w)).foldl stepElim none).elim none
        fun hsf' ↦
          if hsf' ++ [true] ∈ ancS then some (hsf', true)
          else if hsf' ++ [false] ∈ ancS then some (hsf', false)
          else none := by
    have hraw : selectHsf ancS ancF htf =
        match (ancS.filter fun w ↦ decide (w ∈ ancF ∧ htf <+: w)).foldl stepRaw none with
        | none => none
        | some hsf' =>
          if hsf' ++ [true] ∈ ancS then some (hsf', true)
          else if hsf' ++ [false] ∈ ancS then some (hsf', false)
          else none := rfl
    rw [hraw]
    have hstep_eq : stepRaw = stepElim := by funext acc w; cases acc <;> rfl
    rw [hstep_eq]
    cases (ancS.filter fun w ↦ decide (w ∈ ancF ∧ htf <+: w)).foldl stepElim none <;> rfl
  change selectHsf ancS ancF htf = _
  rw [hsel]
  dsimp only [Function.comp_apply]
  change (((ancS.filter fun w ↦ decide (w ∈ ancF ∧ htf <+: w)).foldl stepElim none).elim none _) =
    (((ancS.filter fun w ↦ decide (w ∈ ancF ∧ htf <+: w)).foldl stepElim none).elim none _)
  cases (ancS.filter fun w ↦ decide (w ∈ ancF ∧ htf <+: w)).foldl stepElim none with
  | none => rfl
  | some b =>
    simp only [Option.elim_some]
    by_cases h1 : b ++ [true] ∈ ancS <;> by_cases h2 : b ++ [false] ∈ ancS <;> simp [h1, h2]

lemma cor41Query_polyTime :
    ComputableInPolyTime (fun p : (Cor41SLabel × Cor41FLabel) × PathId ↦
        cor41Query p.1.1 p.1.2 p.2)
      (encPair (encPair encCor41SLabel encCor41FLabel) encPathId) (encOption encNat) := by
  let encIn := encPair (encPair encCor41SLabel encCor41FLabel) encPathId
  have hls := equivCor41S_polyTime.comp
    ((fst encCor41SLabel encCor41FLabel).comp
      (fst (encPair encCor41SLabel encCor41FLabel) encPathId))
  have hlf := equivCor41F_polyTime.comp
    ((snd encCor41SLabel encCor41FLabel).comp
      (fst (encPair encCor41SLabel encCor41FLabel) encPathId))
  have hpid := snd (encPair encCor41SLabel encCor41FLabel) encPathId
  have hls_v := hls.fst'; have hls_anc := hls.snd'.fst'; have hls_exp := hls.snd'.snd'.fst'
  have hls_fg := hls.snd'.snd'.snd'.fst'; have hls_fip := hls.snd'.snd'.snd'.snd'.fst'
  have hls_pe := hls.snd'.snd'.snd'.snd'.snd'
  have hlf_v := hlf.fst'; have hlf_anc := hlf.snd'.fst'; have hlf_exp := hlf.snd'.snd'.fst'
  have hlf_fg := hlf.snd'.snd'.snd'.fst'; have hlf_pe := hlf.snd'.snd'.snd'.snd'
  have hf_expS := findWithInput' hls_exp
    (polyTime_bool_and
      (polyTime_beq (snd _ _).fst' (hlf_v.comp (fst _ _)))
      (polyTime_beq (snd _ _).snd'.fst' (hpid.comp (fst _ _))))
  have hf_expF := findWithInput' hlf_exp
    (polyTime_bool_and
      (polyTime_beq (snd _ _).fst' (hls_v.comp (fst _ _)))
      (polyTime_beq (snd _ _).snd'.fst' (hpid.comp (fst _ _))))
  have hfs := polyTime_optionBindWithInput
    (findWithInput' hls_fg (polyTime_beq (snd _ _).fst' (hpid.comp (fst _ _))))
    (snd _ _).snd'
  have hff := polyTime_optionBindWithInput
    (findWithInput' hlf_fg (polyTime_beq (snd _ _).fst' (hpid.comp (fst _ _))))
    (snd _ _).snd'
  have hbranchY : ComputableInPolyTime (fun q : ((Cor41SLabel × Cor41FLabel) × PathId) × ℕ ↦
      match selectHsf q.1.1.1.ancPieces q.1.1.2.ancPieces [] with
      | none => none
      | some (hsf', b_s) =>
        let hsf := hsf' ++ [b_s]
        let fLocal := (q.1.1.1.firstInPiece.find? fun e ↦
          e.1 == hsf && e.2.1 == q.1.2).bind (fun e ↦ e.2.2)
        if fLocal == some q.2 then some q.2
        else
          let active := q.1.1.1.pairEntries.filter fun e ↦
            e.hsf == hsf && e.targetPid == q.1.2 && e.inI
          let certY := active.any fun es ↦
            match q.1.1.2.pairEntries.find? fun ef ↦
                ef.hsf == hsf && ef.psfIdx == es.psfIdx && ef.targetPid == q.1.2 with
            | none => false
            | some ef => !ef.fOnS || optLeBool es.firstInHsf ef.ftPrefixEnd
          if certY then some q.2
          else
            match active with
            | [] => none
            | es :: _ =>
              let candB := match q.1.1.2.pairEntries.find? fun ef ↦
                  ef.hsf == hsf && ef.psfIdx == es.psfIdx && ef.targetPid == q.1.2 with
                | none => none
                | some ef => ef.firstFromU
              optMin es.firstAvoidS candB)
      (encPair encIn encNat) (encOption encNat) := by
    let encQ := encPair encIn encNat
    have hsel := selectHsf_polyTime.comp
      ((((hls_anc.comp (fst encIn encNat)).prod (hlf_anc.comp (fst encIn encNat)))).prod
        (const (encOut := encBits) []))
    let encR := encPair encQ (encPair encBits encBool)
    have hq := fst encQ (encPair encBits encBool)
    have hhb := snd encQ (encPair encBits encBool)
    have hhsf := bitsAppend hhb.fst' (bitsCons hhb.snd' (const (encOut := encBits) []))
    have hqp := (fst encIn encNat).comp hq
    have hy := (snd encIn encNat).comp hq
    have hfLocal := polyTime_optionBindWithInput
      (findWithInput' (hls_fip.comp hqp)
        (polyTime_bool_and
          (polyTime_beq (snd _ _).fst' (hhsf.comp (fst _ _)))
          (polyTime_beq (snd _ _).snd'.fst' ((hpid.comp hqp).comp (fst _ _)))))
      (snd _ _).snd'.snd'
    have hactive : ComputableInPolyTime (fun r : (_ × (PieceId × Bool)) ↦
        r.1.1.1.1.pairEntries.filter fun e ↦
          e.hsf == (r.2.1 ++ [r.2.2]) && e.targetPid == r.1.1.2 && e.inI)
        encR (encList encCor41SEntry) := by
      have he := equivCor41SEntry_polyTime.comp (snd encR encCor41SEntry)
      exact filterWithInput' (hls_pe.comp hqp)
        (polyTime_bool_and
          (polyTime_bool_and (polyTime_beq he.fst' (hhsf.comp (fst _ _)))
            (polyTime_beq he.snd'.snd'.fst' ((hpid.comp hqp).comp (fst _ _))))
          he.snd'.snd'.snd'.snd'.fst')
    have hfindEF : ComputableInPolyTime (fun p : (_ × (PieceId × Bool)) × Cor41SEntry ↦
        p.1.1.1.1.2.pairEntries.find? fun ef ↦
          ef.hsf == (p.1.2.1 ++ [p.1.2.2]) && ef.psfIdx == p.2.psfIdx && ef.targetPid == p.1.1.1.2)
        (encPair encR encCor41SEntry) (encOption encCor41FEntry) := by
      have hef := equivCor41FEntry_polyTime.comp (snd (encPair encR encCor41SEntry) encCor41FEntry)
      have hes := equivCor41SEntry_polyTime.comp
        ((snd encR encCor41SEntry).comp (fst (encPair encR encCor41SEntry) encCor41FEntry))
      exact findWithInput' ((hlf_pe.comp hqp).comp (fst encR encCor41SEntry))
        (polyTime_bool_and
          (polyTime_bool_and (polyTime_beq hef.fst' ((hhsf.comp (fst _ _)).comp (fst _ _)))
            (polyTime_beq hef.snd'.fst' hes.snd'.fst'))
          (polyTime_beq hef.snd'.snd'.fst' (((hpid.comp hqp).comp (fst _ _)).comp (fst _ _))))
    have hcertY : ComputableInPolyTime (fun r : (_ × (PieceId × Bool)) ↦
        (r.1.1.1.1.pairEntries.filter fun e ↦
            e.hsf == (r.2.1 ++ [r.2.2]) && e.targetPid == r.1.1.2 && e.inI).any fun es ↦
          match r.1.1.1.2.pairEntries.find? fun ef ↦
              ef.hsf == (r.2.1 ++ [r.2.2]) && ef.psfIdx == es.psfIdx && ef.targetPid == r.1.1.2 with
          | none => false
          | some ef => !ef.fOnS || optLeBool es.firstInHsf ef.ftPrefixEnd) encR encBool := by
      have hbody : ComputableInPolyTime (fun q : (_ × (PieceId × Bool)) × Cor41SEntry ↦
          match q.1.1.1.1.2.pairEntries.find? fun ef ↦
              ef.hsf == (q.1.2.1 ++ [q.1.2.2]) && ef.psfIdx == q.2.psfIdx &&
                ef.targetPid == q.1.1.1.2 with
          | none => false
          | some ef => !ef.fOnS || optLeBool q.2.firstInHsf ef.ftPrefixEnd)
          (encPair encR encCor41SEntry) encBool := by
        have h := optionMatchWithInput' hfindEF (const (encOut := encBool) false)
          (polyTime_bool_or
            (polyTime_bool_not
              (equivCor41FEntry_polyTime.comp
                (snd (encPair encR encCor41SEntry) encCor41FEntry)).snd'.snd'.snd'.fst')
            (optLeBool_polyTime
              ((equivCor41SEntry_polyTime.comp
                ((snd encR encCor41SEntry).comp
                  (fst (encPair encR encCor41SEntry) encCor41FEntry))).snd'.snd'.snd'.fst')
              ((equivCor41FEntry_polyTime.comp
                (snd (encPair encR encCor41SEntry) encCor41FEntry)).snd'.snd'.snd'.snd'.fst')))
        convert h using 1
        funext ⟨r, es⟩
        cases r.1.1.1.2.pairEntries.find? _ <;> rfl
      exact anyWithInput' hactive hbody
    have hcase2 : ComputableInPolyTime (fun r : (_ × (PieceId × Bool)) ↦
        match (r.1.1.1.1.pairEntries.filter fun e ↦
            e.hsf == (r.2.1 ++ [r.2.2]) && e.targetPid == r.1.1.2 && e.inI) with
        | [] => none
        | es :: _ =>
          let candB := match r.1.1.1.2.pairEntries.find? fun ef ↦
              ef.hsf == (r.2.1 ++ [r.2.2]) && ef.psfIdx == es.psfIdx && ef.targetPid == r.1.1.2 with
            | none => none
            | some ef => ef.firstFromU
          optMin es.firstAvoidS candB) encR (encOption encNat) := by
      have hhd := (head? encCor41SEntry).comp hactive
      have h := optionMatchWithInput' hhd (const (encOut := encOption encNat) none)
        (optMin_polyTime
          ((equivCor41SEntry_polyTime.comp (snd encR encCor41SEntry)).snd'.snd'.snd'.snd'.snd')
          (optionMatchWithInput' hfindEF (const (encOut := encOption encNat) none)
            ((equivCor41FEntry_polyTime.comp (snd _ _)).snd'.snd'.snd'.snd'.snd')))
      convert h using 1
      funext r
      dsimp only [Function.comp_apply]
      cases r.1.1.1.1.pairEntries.filter _ with
      | nil => rfl
      | cons es _ =>
        dsimp only [List.head?_cons]
        cases r.1.1.1.2.pairEntries.find? _ <;> rfl
    have hres := ite' (polyTime_beq hfLocal ((optionSome encNat).comp hy))
      ((optionSome encNat).comp hy)
      (ite' hcertY ((optionSome encNat).comp hy) hcase2)
    have h := optionMatchWithInput' hsel (const (encOut := encOption encNat) none) hres
    convert h using 1
    funext ⟨⟨⟨ls, lf⟩, pid⟩, y⟩
    have heS : equivCor41SLabel ls =
        (ls.vertId, ls.ancPieces, ls.explicit, ls.firstGlobal, ls.firstInPiece, ls.pairEntries) :=
      rfl
    have heF : equivCor41FLabel lf =
        (lf.vertId, lf.ancPieces, lf.explicit, lf.firstGlobal, lf.pairEntries) := rfl
    simp only [Function.comp_apply, heS, heF]
    cases selectHsf ls.ancPieces lf.ancPieces [] with
    | none => rfl
    | some p => rcases p with ⟨hsf', b_s⟩; rfl
  have hmain := optionMatchWithInput' hf_expS
    (optionMatchWithInput' hf_expF
      (ite' (polyTime_bne hfs hff) hfs
        (optionMatchWithInput' hfs (const (encOut := encOption encNat) none) hbranchY))
      (snd _ _).snd'.snd')
    (snd _ _).snd'.snd'
  convert hmain using 1
  funext ⟨⟨ls, lf⟩, pid⟩
  have heS : equivCor41SLabel ls =
      (ls.vertId, ls.ancPieces, ls.explicit, ls.firstGlobal, ls.firstInPiece, ls.pairEntries) := rfl
  have heF : equivCor41FLabel lf =
      (lf.vertId, lf.ancPieces, lf.explicit, lf.firstGlobal, lf.pairEntries) := rfl
  have hq : cor41Query ls lf pid =
      match ls.explicit.find? fun e ↦ e.1 == lf.vertId && e.2.1 == pid with
      | some e => e.2.2
      | none =>
        match lf.explicit.find? fun e ↦ e.1 == ls.vertId && e.2.1 == pid with
        | some e => e.2.2
        | none =>
          let fs := (ls.firstGlobal.find? fun e ↦ e.1 == pid).bind Prod.snd
          let ff := (lf.firstGlobal.find? fun e ↦ e.1 == pid).bind Prod.snd
          if fs != ff then fs else
          match fs with
          | none => none
          | some y =>
            match selectHsf ls.ancPieces lf.ancPieces [] with
            | none => none
            | some (hsf', b_s) =>
              let hsf := hsf' ++ [b_s]
              let fLocal := (ls.firstInPiece.find? fun e ↦
                e.1 == hsf && e.2.1 == pid).bind (fun e ↦ e.2.2)
              if fLocal == some y then some y
              else
                let active := ls.pairEntries.filter fun e ↦
                  e.hsf == hsf && e.targetPid == pid && e.inI
                let certY := active.any fun es ↦
                  match lf.pairEntries.find? fun ef ↦
                      ef.hsf == hsf && ef.psfIdx == es.psfIdx && ef.targetPid == pid with
                  | none => false
                  | some ef => !ef.fOnS || optLeBool es.firstInHsf ef.ftPrefixEnd
                if certY then some y
                else
                  match active with
                  | [] => none
                  | es :: _ =>
                    let candB := match lf.pairEntries.find? fun ef ↦
                        ef.hsf == hsf && ef.psfIdx == es.psfIdx && ef.targetPid == pid with
                      | none => none
                      | some ef => ef.firstFromU
                    optMin es.firstAvoidS candB := rfl
  simp only [Function.comp_apply, hq, heS, heF]
  cases ls.explicit.find? _ with
  | some _ => rfl
  | none =>
    cases lf.explicit.find? _ with
    | some _ => rfl
    | none =>
      split_ifs
      · rfl
      · cases (ls.firstGlobal.find? fun e ↦ e.1 == pid).bind Prod.snd <;> rfl

lemma entryQuery_polyTime {α : Type} (encA : α ↪ List Bool) :
    ComputableInPolyTime (fun p : (EntrySLabel α × EntryFLabel α) × Bool ↦
        entryQuery p.1.1 p.1.2 p.2)
      (encPair (encPair (encEntrySLabel encA) (encEntryFLabel encA)) encBool)
      (encPair (encOption (encPair encNat encA)) (encOption (encPair encNat encA))) := by
  let encS := encEntrySLabel encA
  let encF := encEntryFLabel encA
  let encIn := encPair (encPair encS encF) encBool
  let encP := encPair encNat encA
  let encOptP := encOption encP
  let encZS := encClaimZSEntry encA
  let encZF := encClaimZFEntry encA
  have hls := (equivEntryS_polyTime encA).comp
    ((fst encS encF).comp (fst (encPair encS encF) encBool))
  have hlf := (equivEntryF_polyTime encA).comp
    ((snd encS encF).comp (fst (encPair encS encF) encBool))
  have hbs := snd (encPair encS encF) encBool
  have hls_v := hls.fst'; have hls_anc := hls.snd'.snd'.fst'
  have hls_fa := hls.snd'.snd'.snd'.fst'; have hls_exp := hls.snd'.snd'.snd'.snd'.fst'
  have hls_z := hls.snd'.snd'.snd'.snd'.snd'
  have hlf_v := hlf.fst'; have hlf_htf := hlf.snd'.fst'; have hlf_anc := hlf.snd'.snd'.fst'
  have hlf_j := hlf.snd'.snd'.snd'.fst'; have hlf_fi := hlf.snd'.snd'.snd'.snd'.fst'
  have hlf_exp := hlf.snd'.snd'.snd'.snd'.snd'.fst'
  have hlf_z := hlf.snd'.snd'.snd'.snd'.snd'.snd'
  have hb1 : ComputableInPolyTime (fun p : (EntrySLabel α × EntryFLabel α) × Bool ↦
      (entryQuery p.1.1 p.1.2 p.2).1) encIn encOptP := by
    have hbind := polyTime_optionBindWithInput
      (findWithInput' hls_fa
        (polyTime_bool_and
          (polyTime_bool_and (polyTime_beq (snd _ _).fst' (hlf_htf.comp (fst _ _)))
            (polyTime_beq (snd _ _).snd'.fst' (hbs.comp (fst _ _))))
          (polyTime_beq (snd _ _).snd'.snd'.fst' (hlf_j.comp (fst _ _)))))
      (snd _ _).snd'.snd'.snd'
    have h := optionMatchWithInput' hbind (const (encOut := encOptP) none)
      (ite_prop' (binary_lt' (snd encIn encP).fst' (hlf_fi.comp (fst encIn encP)))
        ((optionSome encP).comp (snd encIn encP)) (const (encOut := encOptP) none))
    convert h using 1
    funext ⟨⟨ls, lf⟩, b_s⟩
    have heS : equivEntrySLabel α ls =
        (ls.vertId, ls.homeId, ls.ancPieces, ls.firstAll, ls.explicit, ls.zEntries) := rfl
    have heF : equivEntryFLabel α lf =
        (lf.vertId, lf.homeId, lf.ancPieces, lf.sepIdx, lf.posOnPath, lf.explicit, lf.zEntries) :=
      rfl
    have hq : (entryQuery ls lf b_s).1 =
        match (ls.firstAll.find? fun e ↦
            e.1 == lf.homeId && e.2.1 == b_s && e.2.2.1 == lf.sepIdx).bind (fun e ↦ e.2.2.2) with
        | none => none
        | some (i, p) => if i < lf.posOnPath then some (i, p) else none := rfl
    simp only [Function.comp_apply, hq, heS, heF]
    cases (ls.firstAll.find? _).bind _ <;> rfl
  have hb2 : ComputableInPolyTime (fun p : (EntrySLabel α × EntryFLabel α) × Bool ↦
      (entryQuery p.1.1 p.1.2 p.2).2) encIn encOptP := by
    have hf_expS := findWithInput' hls_exp
      (polyTime_bool_and
        (polyTime_bool_and
          (polyTime_bool_and (polyTime_beq (snd _ _).fst' (hlf_v.comp (fst _ _)))
            (polyTime_beq (snd _ _).snd'.fst' (hlf_htf.comp (fst _ _))))
          (polyTime_beq (snd _ _).snd'.snd'.fst' (hbs.comp (fst _ _))))
        (polyTime_beq (snd _ _).snd'.snd'.snd'.fst' (hlf_j.comp (fst _ _))))
    have hf_expF := findWithInput' hlf_exp
      (polyTime_bool_and
        (polyTime_beq (snd _ _).fst' (hls_v.comp (fst _ _)))
        (polyTime_beq (snd _ _).snd'.fst' (hbs.comp (fst _ _))))
    have hsel := selectHsf_polyTime.comp
      ((hls_anc.prod hlf_anc).prod
        (bitsAppend hlf_htf (bitsCons hbs (const (encOut := encBits) []))))
    let candFn : (((EntrySLabel α × EntryFLabel α) × Bool) × (PieceId × Bool)) →
        ClaimZSEntry α → Option (ℕ × α) := fun q es ↦
      let fi := q.1.1.2.posOnPath; let hsf := q.2.1 ++ [q.2.2]
      let cDir := match es.directCand with
        | none => none | some (idx, p) => if fi < idx then some (idx, p) else none
      let vf := (q.1.1.2.zEntries.find? fun ef ↦
        ef.hsf == hsf && ef.psfIdx == es.psfIdx).bind ClaimZFEntry.firstZAfter
      let cInt := match vf with
        | none => none
        | some (vidx, vp) =>
          if inOptInterval (es.int1.map Prod.fst) vidx ||
              inOptInterval (es.int2.map Prod.fst) vidx then some (vidx, vp)
          else
            let c1 := match es.int1 with
              | none => none | some ((a1, _), p1) => if fi < a1 then some (a1, p1) else none
            let c2 := match es.int2 with
              | none => none | some ((a2, _), p2) => if fi < a2 then some (a2, p2) else none
            optMinPayload c1 c2
      optMinPayload cDir cInt
    have hfoldBranch : ComputableInPolyTime (fun q : ((EntrySLabel α × EntryFLabel α) × Bool) ×
        (PieceId × Bool) ↦
        let cands := q.1.1.1.zEntries.filter fun e ↦
          e.htf == q.1.1.2.homeId && e.childBit == q.1.2 && e.sepIdx == q.1.1.2.sepIdx &&
            e.hsf == (q.2.1 ++ [q.2.2])
        cands.foldl (fun acc es ↦ optMinPayload acc (candFn q es)) none)
        (encPair encIn (encPair encBits encBool)) encOptP := by
      let encQ := encPair encIn (encPair encBits encBool)
      have hqIn := fst encIn (encPair encBits encBool)
      have hhsf := bitsAppend (snd encIn (encPair encBits encBool)).fst'
        (bitsCons (snd encIn (encPair encBits encBool)).snd' (const (encOut := encBits) []))
      have hcands : ComputableInPolyTime (fun q : _ × (PieceId × Bool) ↦
          q.1.1.1.zEntries.filter fun e ↦
            e.htf == q.1.1.2.homeId && e.childBit == q.1.2 && e.sepIdx == q.1.1.2.sepIdx &&
              e.hsf == (q.2.1 ++ [q.2.2])) encQ (encList encZS) := by
        have he := (equivClaimZSEntry_polyTime encA).comp (snd encQ encZS)
        exact filterWithInput' (hls_z.comp hqIn)
          (polyTime_bool_and
            (polyTime_bool_and
              (polyTime_bool_and (polyTime_beq he.fst' ((hlf_htf.comp hqIn).comp (fst _ _)))
                (polyTime_beq he.snd'.fst' ((hbs.comp hqIn).comp (fst _ _))))
              (polyTime_beq he.snd'.snd'.fst' ((hlf_j.comp hqIn).comp (fst _ _))))
            (polyTime_beq he.snd'.snd'.snd'.fst' (hhsf.comp (fst _ _))))
      have hcandOf : ComputableInPolyTime (fun r : (_ × (PieceId × Bool)) × ClaimZSEntry α ↦
          candFn r.1 r.2) (encPair encQ encZS) encOptP := by
        let encR := encPair encQ encZS
        have hrq := fst encQ encZS
        have hes := (equivClaimZSEntry_polyTime encA).comp (snd encQ encZS)
        have hfi := (hlf_fi.comp hqIn).comp hrq
        have hcDir : ComputableInPolyTime (fun r : _ × ClaimZSEntry α ↦
            match r.2.directCand with
            | none => none
            | some (idx, p) => if r.1.1.1.2.posOnPath < idx then some (idx, p) else none)
            encR encOptP := by
          have h := optionMatchWithInput' hes.snd'.snd'.snd'.snd'.snd'.fst'
            (const (encOut := encOptP) none)
            (ite_prop' (binary_lt' (hfi.comp (fst encR encP)) (snd encR encP).fst')
              ((optionSome encP).comp (snd encR encP)) (const (encOut := encOptP) none))
          convert h using 1
          funext r
          have heZS : equivClaimZSEntry α r.2 = (r.2.htf, r.2.childBit, r.2.sepIdx, r.2.hsf,
              r.2.psfIdx, r.2.directCand, r.2.int1, r.2.int2) := rfl
          have heF : equivEntryFLabel α r.1.1.1.2 = (r.1.1.1.2.vertId, r.1.1.1.2.homeId,
              r.1.1.1.2.ancPieces, r.1.1.1.2.sepIdx, r.1.1.1.2.posOnPath, r.1.1.1.2.explicit,
              r.1.1.1.2.zEntries) := rfl
          simp only [Function.comp_apply, heZS, heF]
          cases r.2.directCand <;> rfl
        have hvf : ComputableInPolyTime (fun r : _ × ClaimZSEntry α ↦
            (r.1.1.1.2.zEntries.find? fun ef ↦
              ef.hsf == (r.1.2.1 ++ [r.1.2.2]) && ef.psfIdx == r.2.psfIdx).bind
              ClaimZFEntry.firstZAfter) encR encOptP := by
          have hef := (equivClaimZFEntry_polyTime encA).comp (snd encR encZF)
          exact polyTime_optionBindWithInput
            (findWithInput' ((hlf_z.comp hqIn).comp hrq)
              (polyTime_bool_and
                (polyTime_beq hef.fst' ((hhsf.comp hrq).comp (fst _ _)))
                (polyTime_beq hef.snd'.fst' (hes.snd'.snd'.snd'.snd'.fst'.comp (fst _ _)))))
            hef.snd'.snd'
        have hint1 := hes.snd'.snd'.snd'.snd'.snd'.snd'.fst'
        have hint2 := hes.snd'.snd'.snd'.snd'.snd'.snd'.snd'
        have hcInt : ComputableInPolyTime (fun r : _ × ClaimZSEntry α ↦
            match (r.1.1.1.2.zEntries.find? fun ef ↦
              ef.hsf == (r.1.2.1 ++ [r.1.2.2]) && ef.psfIdx == r.2.psfIdx).bind
              ClaimZFEntry.firstZAfter with
            | none => none
            | some (vidx, vp) =>
              if inOptInterval (r.2.int1.map Prod.fst) vidx ||
                  inOptInterval (r.2.int2.map Prod.fst) vidx then some (vidx, vp)
              else
                let c1 := match r.2.int1 with
                  | none => none
                  | some ((a1, _), p1) => if r.1.1.1.2.posOnPath < a1 then some (a1, p1) else none
                let c2 := match r.2.int2 with
                  | none => none
                  | some ((a2, _), p2) => if r.1.1.1.2.posOnPath < a2 then some (a2, p2) else none
                optMinPayload c1 c2) encR encOptP := by
          have h1 := optionMatchWithInput' (hint1.comp (fst encR encP))
            (const (encOut := encOptP) none)
            (ite_prop' (binary_lt' ((hfi.comp (fst encR encP)).comp (fst _ _)) (snd _ _).fst'.fst')
              ((optionSome encP).comp ((snd _ _).fst'.fst'.prod (snd _ _).snd'))
              (const (encOut := encOptP) none))
          have h2 := optionMatchWithInput' (hint2.comp (fst encR encP))
            (const (encOut := encOptP) none)
            (ite_prop' (binary_lt' ((hfi.comp (fst encR encP)).comp (fst _ _)) (snd _ _).fst'.fst')
              ((optionSome encP).comp ((snd _ _).fst'.fst'.prod (snd _ _).snd'))
              (const (encOut := encOptP) none))
          have hin1 := inOptInterval_polyTime
            (optionMapWithInput' (hint1.comp (fst encR encP)) (snd _ _).fst')
            (snd encR encP).fst'
          have hin2 := inOptInterval_polyTime
            (optionMapWithInput' (hint2.comp (fst encR encP)) (snd _ _).fst')
            (snd encR encP).fst'
          have h := optionMatchWithInput' hvf (const (encOut := encOptP) none)
            (ite' (polyTime_bool_or hin1 hin2) ((optionSome encP).comp (snd encR encP))
              (optMinPayload_polyTime h1 h2))
          convert h using 1
          funext r
          have heZS : equivClaimZSEntry α r.2 = (r.2.htf, r.2.childBit, r.2.sepIdx, r.2.hsf,
              r.2.psfIdx, r.2.directCand, r.2.int1, r.2.int2) := rfl
          have heF : equivEntryFLabel α r.1.1.1.2 = (r.1.1.1.2.vertId, r.1.1.1.2.homeId,
              r.1.1.1.2.ancPieces, r.1.1.1.2.sepIdx, r.1.1.1.2.posOnPath, r.1.1.1.2.explicit,
              r.1.1.1.2.zEntries) := rfl
          simp only [Function.comp_apply, heZS, heF]
          cases (r.1.1.1.2.zEntries.find? _).bind _ with
          | none => rfl
          | some vp =>
            dsimp only
            split_ifs
            · rfl
            · congr 1
              · cases r.2.int1 <;> rfl
              · cases r.2.int2 <;> rfl
        exact optMinPayload_polyTime hcDir hcInt
      have hstep : ComputableInPolyTime
          (fun p : ((((EntrySLabel α × EntryFLabel α) × Bool) × (PieceId × Bool)) ×
            Option (ℕ × α)) × ClaimZSEntry α ↦ optMinPayload p.1.2 (candFn p.1.1 p.2))
          (encPair (encPair encQ encOptP) encZS) encOptP :=
        optMinPayload_polyTime
          ((snd encQ encOptP).comp (fst (encPair encQ encOptP) encZS))
          (hcandOf.comp (((fst encQ encOptP).comp (fst _ _)).prod (snd _ _)))
      exact polyTime_foldl_select (encP := encQ) (encA := encZS) (encB := encOptP)
        (step := fun q acc es ↦ optMinPayload acc (candFn q es))
        id' hcands (const (encOut := encOptP) none) hstep hcandOf
        (fun _ acc _ ↦ optMinPayload_eq_or acc _)
    have h := optionMatchWithInput' hf_expS
      (optionMatchWithInput' hf_expF
        (optionMatchWithInput' hsel (const (encOut := encOptP) none) hfoldBranch)
        (snd _ _).snd'.snd')
      (snd _ _).snd'.snd'.snd'.snd'
    convert h using 1
    funext ⟨⟨ls, lf⟩, b_s⟩
    have heS : equivEntrySLabel α ls =
        (ls.vertId, ls.homeId, ls.ancPieces, ls.firstAll, ls.explicit, ls.zEntries) := rfl
    have heF : equivEntryFLabel α lf =
        (lf.vertId, lf.homeId, lf.ancPieces, lf.sepIdx, lf.posOnPath, lf.explicit, lf.zEntries) :=
      rfl
    have hq : (entryQuery ls lf b_s).2 =
        match ls.explicit.find? fun e ↦
            e.1 == lf.vertId && e.2.1 == lf.homeId && e.2.2.1 == b_s && e.2.2.2.1 == lf.sepIdx with
        | some e => e.2.2.2.2
        | none =>
          match lf.explicit.find? fun e ↦ e.1 == ls.vertId && e.2.1 == b_s with
          | some e => e.2.2
          | none =>
            match selectHsf ls.ancPieces lf.ancPieces (lf.homeId ++ [b_s]) with
            | none => none
            | some (hsf', b_c) =>
              let hsf := hsf' ++ [b_c]
              let cands := ls.zEntries.filter fun e ↦
                e.htf == lf.homeId && e.childBit == b_s && e.sepIdx == lf.sepIdx && e.hsf == hsf
              cands.foldl
                (fun acc es ↦ optMinPayload acc (candFn (((ls, lf), b_s), (hsf', b_c)) es))
                none := rfl
    simp only [Function.comp_apply, hq, heS, heF]
    cases ls.explicit.find? _ with
    | some _ => rfl
    | none =>
      cases lf.explicit.find? _ with
      | some _ => rfl
      | none => cases selectHsf ls.ancPieces lf.ancPieces (lf.homeId ++ [b_s]) <;> rfl
  exact hb1.prod hb2

end QueryPolyTimeAux

end Papers.arxiv_2307_07222
