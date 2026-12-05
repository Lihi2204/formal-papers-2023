module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Nowak, Vlad Rusu, "While Loops in
   Coq", arXiv:2309.13802, https://arxiv.org/abs/2309.13802, DOI:
   https://doi.org/10.4204/EPTCS.389.8. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2309_13802.PartialRecursion

/-!
# Monadic Hoare Logic, Partial Correctness, and Termination

This module formalizes Section 4 (*Partial Correctness*, `main.tex`, lines 702–829) and
Section 5 (*Termination*, `main.tex`, lines 830–873) of David Nowak and Vlad Rusu,
*While Loops in Coq* (`arXiv:2309.13802`), together with the running example `length`
(`main.tex`, lines 230–241).

We define monadic Hoare triples (`HoareTriple`, `main.tex:713–716`), prove structural Hoare
rules for monadic operations, fuel-bounded `while` loops (`while_fuel_triple`,
`main.tex:743–746`), and general `while` loops (`while_triple`, `main.tex:728–731`). We then
formalize the linked-list length program `lengthProg` and the inductive list-length relation
`Length` (`main.tex:778–783`), establishing its weakest-precondition triple (`length_wp`),
its partial-correctness corollaries (`length_correct1`, `length_correct2`), termination for
well-formed linked lists (`while_terminates`, `length_terminates`), non-termination for
ill-formed/cyclic lists (`length_eq_none_of_not_length`), and concrete acyclic and cyclic
linked-list witnesses.

## Main definitions

- `Papers.arxiv_2309_13802.HoareTriple`: monadic partial-correctness triple
  `∀ s s' a, P s → m s = some (a, s') → Q a s'`.
- `Papers.arxiv_2309_13802.lengthCond`, `lengthBody`, `lengthProg`: linked-list length
  imperative program (`main.tex:230–241`).
- `Papers.arxiv_2309_13802.Length`: inductive linked-list length predicate
  (`main.tex:778–783`).

## Main results

- `Papers.arxiv_2309_13802.while_fuel_triple`: Hoare triple for fuel-bounded `while` loops
  (`main.tex:743–746`).
- `Papers.arxiv_2309_13802.while_triple`: Hoare triple for `while` loops (`main.tex:728–731`).
- `Papers.arxiv_2309_13802.length_wp`: weakest-precondition Hoare triple for `lengthProg`
  (`main.tex:761–766`).
- `Papers.arxiv_2309_13802.length_correct1`, `length_correct2`: partial-correctness
  corollaries (`main.tex:814–815`, `826–827`).
- `Papers.arxiv_2309_13802.while_terminates`, `length_terminates`: termination of the loop
  and of `lengthProg` on well-formed lists (`main.tex:840–846`, `862–866`).
- `Papers.arxiv_2309_13802.length_eq_none_of_not_length`: divergence of `lengthProg` when no
  finite linked-list length exists (`main.tex:872`).
-/

public section

namespace Papers.arxiv_2309_13802

universe u v w

section HoareLogic

/-- Monadic Hoare triple `{{ P }} m {{ Q }}` for partial correctness (`main.tex:713–716`):
whenever precondition `P s` holds and `m s` terminates with `some (a, s')`, postcondition
`Q a s'` holds. -/
def HoareTriple {T : Type u} {A : Type v}
    (P : T → Prop) (m : Program T A) (Q : A → T → Prop) : Prop :=
  ∀ s s' a, P s → m s = some (a, s') → Q a s'

/-- Unfolding characterization of `HoareTriple`. -/
theorem hoareTriple_iff {T : Type u} {A : Type v}
    {P : T → Prop} {m : Program T A} {Q : A → T → Prop} :
    HoareTriple P m Q ↔ ∀ s s' a, P s → m s = some (a, s') → Q a s' := by
  rw [HoareTriple]

/-- Rule of consequence for `HoareTriple`. -/
theorem hoare_consequence {T : Type u} {A : Type v}
    {P P' : T → Prop} {Q Q' : A → T → Prop} {m : Program T A}
    (hpre : ∀ s, P' s → P s) (hpost : ∀ a s', Q a s' → Q' a s')
    (h : HoareTriple P m Q) : HoareTriple P' m Q' := by
  intro s s' a hp hm
  exact hpost a s' (h s s' a (hpre s hp) hm)

/-- Hoare rule for lifting a `Reader` computation into `Program`. -/
theorem hoare_readerToProgram {T : Type u} {A : Type v}
    (m : Reader T A) (Q : A → T → Prop) :
    HoareTriple (fun s ↦ Q (m s) s) (readerToProgram m) Q := by
  intro s s' a hp hm
  rw [readerToProgram_apply] at hm
  injection hm with hm'
  injection hm' with ha hs
  subst ha
  subst hs
  exact hp

/-- Hoare rule for `pbind`. -/
theorem hoare_pbind {T : Type u} {A : Type v} {B : Type w}
    {P : T → Prop} {R : A → T → Prop} {Q : B → T → Prop}
    {m : Program T A} {f : A → Program T B}
    (hm : HoareTriple P m R) (hf : ∀ a, HoareTriple (R a) (f a) Q) :
    HoareTriple P (pbind m f) Q := by
  intro s s'' b hp hbm
  obtain ⟨a, s', hms, hfs'⟩ := pbind_eq_some_iff.mp hbm
  exact hf a s' s'' b (hm s s' a hp hms) hfs'

/-- Hoare rule for sequential composition `pseq`. -/
theorem hoare_pseq {T : Type u} {A : Type v} {B : Type w}
    {P R : T → Prop} {Q : B → T → Prop}
    {m : Program T A} {f : Program T B}
    (hm : HoareTriple P m (fun _ s' ↦ R s')) (hf : HoareTriple R f Q) :
    HoareTriple P (pseq m f) Q := by
  intro s s'' b hp hpm
  obtain ⟨a, s', hms, hfs'⟩ := pseq_eq_some_iff.mp hpm
  exact hf s' s'' b (hm s s' a hp hms) hfs'

/-- Hoare rule for `put`. -/
theorem hoare_put {T : Type u} (s₀ : T) (Q : Unit → T → Prop) :
    HoareTriple (fun _ ↦ Q () s₀) (put s₀) Q := by
  intro s s' a hp hm
  rw [put_apply] at hm
  injection hm with hm'
  injection hm' with ha hs
  subst ha
  subst hs
  exact hp

/-- Lemma `while_fuel_triple` (`main.tex:743–746`): Hoare triple for fuel-constrained `while`
loops, proved by induction on `fuel`. -/
theorem while_fuel_triple {T : Type u} (fuel : ℕ)
    (cond : Reader T Bool) (body : Program T Unit) (I : T → Prop) :
    HoareTriple (fun s ↦ I s ∧ cond s = true) body (fun _ s' ↦ I s') →
    HoareTriple I (whileFuel fuel cond body) (fun _ s' ↦ cond s' = false ∧ I s') := by
  intro hbody
  induction fuel with
  | zero =>
    intro s s' a _ hm
    rw [whileFuel_zero] at hm
    cases hm
  | succ n ih =>
    intro s s' a hi hm
    rw [whileFuel_succ, whileFunctional_apply, pbind_readerToProgram] at hm
    cases hcs : cond s with
    | false =>
      simp only [hcs, Bool.false_eq_true, ↓reduceIte, readerToProgram_apply, ret_apply] at hm
      injection hm with hm'
      injection hm' with _ hs
      subst hs
      exact ⟨hcs, hi⟩
    | true =>
      simp only [hcs, ↓reduceIte] at hm
      obtain ⟨_, s₁, hb, hw⟩ := pseq_eq_some_iff.mp hm
      exact ih s₁ s' a (hbody s s₁ () ⟨hi, hcs⟩ hb) hw

/-- Lemma `while_triple` (`main.tex:728–731`): Hoare triple for `whileLoop`, derived from
`while_fuel_triple` and `while_iff_while_fuel`. -/
theorem while_triple {T : Type u}
    (cond : Reader T Bool) (body : Program T Unit) (I : T → Prop) :
    HoareTriple (fun s ↦ I s ∧ cond s = true) body (fun _ s' ↦ I s') →
    HoareTriple I (whileLoop cond body) (fun _ s' ↦ cond s' = false ∧ I s') := by
  intro hbody s s' a hi hm
  obtain ⟨fuel, hfuel⟩ := (while_iff_while_fuel cond body s (a, s')).mp hm
  exact while_fuel_triple fuel cond body I hbody s s' a hi hfuel

end HoareLogic

section LinkedListLength

/-- Loop condition `do curr ← read_reg1; ret (curr != 0)` of the linked-list length program
(`main.tex:233`). -/
def lengthCond : Reader MachineState Bool :=
  rbind readReg1 (fun curr ↦ ret (curr != 0))

/-- Evaluation of `lengthCond`. -/
theorem lengthCond_apply (s : MachineState) : lengthCond s = (s.reg1 != 0) := by
  rw [lengthCond, rbind_apply, readReg1_apply, ret_apply]

/-- Loop body of the linked-list length program (`main.tex:235–238`): increment `reg2`, read
the current address from `reg1`, look up the next address in `memory`, and store it in `reg1`. -/
def lengthBody : Program MachineState Unit :=
  pseq incrReg2
    (pbind (readerToProgram readReg1)
      (fun curr ↦ pbind (readerToProgram (readAddr curr)) (fun next ↦ writeReg1 next)))

/-- Evaluation of `lengthBody`. -/
theorem lengthBody_apply (s : MachineState) :
    lengthBody s =
      some ((), { reg1 := s.memory s.reg1, reg2 := s.reg2 + 1, memory := s.memory }) := by
  rw [lengthBody, pseq_apply, pbind_eq_of_some (incrReg2_apply s)]
  rw [pbind_readerToProgram, readReg1_apply, pbind_readerToProgram, readAddr_apply,
    writeReg1_apply]

/-- Linked-list length program `length` (`main.tex:230–241`). -/
noncomputable def lengthProg (addr : ℕ) : Program MachineState ℕ :=
  pseq (writeReg1 addr)
    (pseq (writeReg2 0)
      (pseq (whileLoop lengthCond lengthBody)
        (pbind (readerToProgram readReg2) (fun res ↦ readerToProgram (ret res)))))

/-- Evaluation of `lengthProg` in terms of its `whileLoop` execution. -/
theorem lengthProg_apply (addr : ℕ) (s : MachineState) :
    lengthProg addr s =
      pseq (whileLoop lengthCond lengthBody)
        (pbind (readerToProgram readReg2) (fun res ↦ readerToProgram (ret res)))
        { reg1 := addr, reg2 := 0, memory := s.memory } := by
  rw [lengthProg, pseq_apply, pbind_eq_of_some (writeReg1_apply addr s),
    pseq_apply, pbind_eq_of_some (writeReg2_apply 0 _)]

/-- Inductive predicate `Length s addr len` (`main.tex:778–783`): in state `s`, the linked list
starting at address `addr` in `s.memory` terminates at `0` (`null`) with length `len`. -/
inductive Length (s : MachineState) : ℕ → ℕ → Prop
  /-- The null address `0` represents the empty list of length `0`. -/
  | length_nil : ∀ addr, addr = 0 → Length s addr 0
  /-- A non-null address `addr` pointing to a list of length `len` has length `len + 1`. -/
  | length_cons : ∀ addr len, addr ≠ 0 → Length s (s.memory addr) len → Length s addr (len + 1)

/-- `Length` depends only on the `memory` field of `MachineState`. -/
theorem Length.of_memory_eq {s₁ s₂ : MachineState} (hmem : s₁.memory = s₂.memory)
    {addr len : ℕ} (h : Length s₁ addr len) : Length s₂ addr len := by
  induction h with
  | length_nil a ha => exact Length.length_nil a ha
  | length_cons a l ha _ ih =>
    rw [hmem] at ih
    exact Length.length_cons a l ha ih

/-- Determinism of `Length`: at a given state and starting address, the list length is unique. -/
theorem Length.deterministic {s : MachineState} {addr len₁ len₂ : ℕ}
    (h₁ : Length s addr len₁) (h₂ : Length s addr len₂) : len₁ = len₂ := by
  induction h₁ generalizing len₂ with
  | length_nil a ha =>
    cases h₂ with
    | length_nil _ _ => rfl
    | length_cons _ _ hne _ => exact absurd ha hne
  | length_cons a l ha _ ih =>
    cases h₂ with
    | length_nil _ h0 => exact absurd h0 ha
    | length_cons _ l₂ _ h₂' =>
      rw [ih h₂']

/-- Lemma `length_wp` (`main.tex:761–766`): weakest-precondition Hoare triple for
`lengthProg`. -/
theorem length_wp (addr : ℕ) (P : ℕ → MachineState → Prop) :
    HoareTriple
      (fun s ↦ ∀ len, Length s addr len →
        P len { reg1 := 0, reg2 := len, memory := s.memory })
      (lengthProg addr) P := by
  let inv : MachineState → Prop := fun s ↦
    ∀ len, Length s s.reg1 len →
      P (len + s.reg2) { reg1 := 0, reg2 := len + s.reg2, memory := s.memory }
  have hbody :
      HoareTriple (fun s ↦ inv s ∧ lengthCond s = true) lengthBody (fun _ s' ↦ inv s') := by
    intro s s' _ ⟨hinv, hcond⟩ hb
    rw [lengthBody_apply] at hb
    injection hb with hb'
    injection hb' with _ hs'
    subst hs'
    rw [lengthCond_apply] at hcond
    have hne : s.reg1 ≠ 0 := by simpa using hcond
    intro len hlen
    dsimp only at hlen
    have hlen_s : Length s (s.memory s.reg1) len :=
      Length.of_memory_eq
        (s₁ := { reg1 := s.memory s.reg1, reg2 := s.reg2 + 1, memory := s.memory })
        (s₂ := s) rfl hlen
    have hcons : Length s s.reg1 (len + 1) :=
      Length.length_cons s.reg1 len hne hlen_s
    have hp := hinv (len + 1) hcons
    have harith : len + 1 + s.reg2 = len + (s.reg2 + 1) := by omega
    simpa only [harith] using hp
  have hwhile := while_triple lengthCond lengthBody inv hbody
  intro s s' a hp hprog
  rw [lengthProg, pseq_apply, pbind_eq_of_some (writeReg1_apply addr s),
    pseq_apply, pbind_eq_of_some (writeReg2_apply 0 _)] at hprog
  obtain ⟨_, s₁, hw, hfinal⟩ := pseq_eq_some_iff.mp hprog
  have hinv₀ : inv { reg1 := addr, reg2 := 0, memory := s.memory } := by
    intro len hlen
    dsimp only at hlen
    have hlen_s : Length s addr len :=
      Length.of_memory_eq (s₁ := { reg1 := addr, reg2 := 0, memory := s.memory }) (s₂ := s) rfl hlen
    simpa only [Nat.add_zero] using hp len hlen_s
  obtain ⟨hcond_false, hinv₁⟩ := hwhile _ s₁ () hinv₀ hw
  rw [lengthCond_apply] at hcond_false
  have hreg1 : s₁.reg1 = 0 := by simpa using hcond_false
  have hlen₀ : Length s₁ s₁.reg1 0 := Length.length_nil s₁.reg1 hreg1
  have hp₁ := hinv₁ 0 hlen₀
  rw [Nat.zero_add] at hp₁
  have hs₁_eq : { reg1 := 0, reg2 := s₁.reg2, memory := s₁.memory } = s₁ := by
    ext
    · exact hreg1.symm
    · rfl
    · rfl
  rw [hs₁_eq] at hp₁
  rw [pbind_readerToProgram, readReg2_apply, readerToProgram_apply, ret_apply] at hfinal
  injection hfinal with hf'
  injection hf' with ha hs'
  subst ha
  subst hs'
  exact hp₁

/-- Lemma `length_correct1` (`main.tex:814–815`): whenever `lengthProg addr` terminates from
state `s0`, the final value of `reg2` is the length of the linked list starting at `addr`. -/
theorem length_correct1 (s0 : MachineState) (addr : ℕ) :
    HoareTriple (fun s ↦ s = s0) (lengthProg addr) (fun _ s' ↦ Length s0 addr s'.reg2) := by
  refine hoare_consequence ?_ (fun _ _ h ↦ h)
    (length_wp addr (fun _ s' ↦ Length s0 addr s'.reg2))
  rintro s rfl len hlen
  exact hlen

/-- Lemma `length_correct2` (`main.tex:826–827`): if the linked list starting at `addr` has
length `len`, then `lengthProg addr` returns `len` whenever it terminates. -/
theorem length_correct2 (len : ℕ) (addr : ℕ) :
    HoareTriple (fun s ↦ Length s addr len) (lengthProg addr) (fun n _ ↦ n = len) := by
  refine hoare_consequence ?_ (fun _ _ h ↦ h) (length_wp addr (fun n _ ↦ n = len))
  intro s hlen len' hlen'
  exact Length.deterministic hlen' hlen

/-- Lemma `while_terminates` (`main.tex:840–846`): if the linked list at `addr` has length
`len`, then starting the `while` loop with `reg1 := addr` and `reg2 := n` terminates in state
`{ reg1 := 0, reg2 := n + len, memory := s.memory }`. -/
theorem while_terminates :
    ∀ len s addr, Length s addr len →
      ∀ n,
        whileLoop lengthCond lengthBody { reg1 := addr, reg2 := n, memory := s.memory } =
          some ((), { reg1 := 0, reg2 := n + len, memory := s.memory }) := by
  intro len s addr hlen
  induction hlen with
  | length_nil a ha =>
    intro n
    subst ha
    rw [while_unfold, pbind_readerToProgram, lengthCond_apply]
    simp [readerToProgram_apply, ret_apply]
  | length_cons a l hne _ ih =>
    intro n
    rw [while_unfold, pbind_readerToProgram, lengthCond_apply]
    have hcond : (a != 0) = true := by simpa using hne
    simp only [hcond, ↓reduceIte, pseq_apply]
    rw [pbind_eq_of_some (lengthBody_apply _)]
    dsimp only
    rw [ih (n + 1)]
    have harith : n + 1 + l = n + (l + 1) := by omega
    rw [harith]

/-- Lemma `length_terminates` (`main.tex:862–866`): if `Length s addr len` holds, then
`lengthProg addr s` terminates with `some (len, { reg1 := 0, reg2 := len, memory := s.memory })`. -/
theorem length_terminates :
    ∀ s len addr, Length s addr len →
      lengthProg addr s = some (len, { reg1 := 0, reg2 := len, memory := s.memory }) := by
  intro s len addr hlen
  rw [lengthProg, pseq_apply, pbind_eq_of_some (writeReg1_apply addr s),
    pseq_apply, pbind_eq_of_some (writeReg2_apply 0 _), pseq_apply]
  have hw := while_terminates len s addr hlen 0
  rw [Nat.zero_add] at hw
  rw [pbind_eq_of_some hw, pbind_readerToProgram, readReg2_apply,
    readerToProgram_apply, ret_apply]

/-- Non-termination characterization (`main.tex:872`): if no finite linked list starts at
`addr` in `s.memory` (for instance, when the links form a cycle), then `lengthProg addr s`
evaluates to `none`. -/
theorem length_eq_none_of_not_length (s : MachineState) (addr : ℕ)
    (hno : ¬ ∃ len : ℕ, Length s addr len) :
    lengthProg addr s = none := by
  cases hres : lengthProg addr s with
  | none => rfl
  | some p =>
    rcases p with ⟨a, s'⟩
    have hlen : Length s addr s'.reg2 := length_correct1 s addr s s' a rfl hres
    exact absurd ⟨s'.reg2, hlen⟩ hno

end LinkedListLength

section ConcreteWitnesses

/-- Concrete acyclic linked-list witness (`1 → 5 → 2 → 0`, length `3`): `Length` holds and
`lengthProg 1` terminates returning `3`. -/
theorem length_terminates_acyclic_witness :
    let mem : ℕ → ℕ := fun a ↦ if a = 1 then 5 else if a = 5 then 2 else 0
    let s : MachineState := { reg1 := 99, reg2 := 7, memory := mem }
    Length s 1 3 ∧ lengthProg 1 s = some (3, { reg1 := 0, reg2 := 3, memory := mem }) := by
  intro mem s
  have h0 : Length s 0 0 := Length.length_nil 0 rfl
  have h2 : Length s 2 1 := Length.length_cons 2 0 (by decide) h0
  have h5 : Length s 5 2 := Length.length_cons 5 1 (by decide) h2
  have h1 : Length s 1 3 := Length.length_cons 1 2 (by decide) h5
  exact ⟨h1, length_terminates s 3 1 h1⟩

/-- Concrete cyclic linked-list witness (`1 → 2 → 1`): no finite `Length` exists and
`lengthProg 1` diverges (`none`), matching `main.tex:270`, `872`. -/
theorem length_diverges_cyclic_witness :
    let mem : ℕ → ℕ := fun a ↦ if a = 1 then 2 else if a = 2 then 1 else 0
    let s : MachineState := { reg1 := 0, reg2 := 0, memory := mem }
    (¬ ∃ len : ℕ, Length s 1 len) ∧ lengthProg 1 s = none := by
  intro mem s
  have hno : ∀ len : ℕ, ¬ Length s 1 len ∧ ¬ Length s 2 len := by
    intro len
    induction len with
    | zero =>
      constructor <;> intro h <;> cases h with
      | length_nil _ h0 => cases h0
    | succ n ih =>
      constructor
      · intro h
        cases h with
        | length_cons _ _ _ hnext =>
          exact ih.2 hnext
      · intro h
        cases h with
        | length_cons _ _ _ hnext =>
          exact ih.1 hnext
  have hnot : ¬ ∃ len : ℕ, Length s 1 len := by
    rintro ⟨len, hlen⟩
    exact (hno len).1 hlen
  exact ⟨hnot, length_eq_none_of_not_length s 1 hnot⟩

end ConcreteWitnesses

end Papers.arxiv_2309_13802
