module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Victor Mitrana, Mihaela Păun, "On the
   Degree of Extension of Some Models Defining Non-Regular Languages", arXiv:2309.02749,
   https://arxiv.org/abs/2309.02749, DOI: https://doi.org/10.4204/EPTCS.386.3. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2309_02749.CFGDefs

/-!
# Section 3 (Part 7a): Pushdown Automata, Push Complexity, and `PUSH_λ = PUSH_f`

Formalization of the pushdown automaton model, push complexity measures `push_Γ(w)` and `push_Γ(n)`,
the classes `PUSH_λ(f)` and `PUSH_f(f)`, and the equality `PUSH_λ(f) = PUSH_f(f)` in Section 3 of
Victor Mitrana and Mihaela Păun, *"On the Degree of Extension of Some Models Defining Non-Regular
Languages"* (`arXiv:2309.02749`, `main.tex:256-292`).

## Main definitions

* `Papers.arxiv_2309_02749.PDA`: nondeterministic pushdown automaton `(Q, V, U, δ, q₀, Z₀, F)`.
* `Papers.arxiv_2309_02749.PDA.Run`: multi-step computation tracking the exact number of push
  moves (`|α| ≥ 2`).
* `Papers.arxiv_2309_02749.PDA.langEmpty`, `Papers.arxiv_2309_02749.PDA.langFinal`: languages
  accepted by empty stack and by final state.
* `Papers.arxiv_2309_02749.PDA.pushWordEmpty`, `Papers.arxiv_2309_02749.PDA.pushEmpty`,
  `Papers.arxiv_2309_02749.PDA.pushWordFinal`, `Papers.arxiv_2309_02749.PDA.pushFinal`:
  word- and length-level push complexity (`main.tex:263-274`).
* `Papers.arxiv_2309_02749.PUSH_lambda`, `Papers.arxiv_2309_02749.PUSH_f`: push complexity
  classes (`main.tex:276-288`).

## Main results

* `push_lambda_eq_push_f` (`main.tex:290-292`): `PUSH_λ(f) = PUSH_f(f)`.
-/

public section

namespace Papers.arxiv_2309_02749

/-! ### Pushdown automata and push complexity (`main.tex:256-288`) -/

/-- A nondeterministic pushdown automaton `Γ = (Q, V, U, δ, q₀, Z₀, F)` (`main.tex:256-259`),
where `trans q a A` is the finite set of pairs `(s, α)` reachable from state `q` on input
`a ∈ V ∪ {ε}` with stack top `A`. The top of the stack is the head of the `List U`. -/
@[ext]
structure PDA (Q V U : Type*) where
  /-- Initial control state `q₀`. -/
  start : Q
  /-- Initial stack symbol `Z₀`. -/
  initStack : U
  /-- Set of accepting states `F`. -/
  accept : Set Q
  /-- Transition function `δ : Q × (V ∪ {ε}) × U → P_f(Q × U*)`. -/
  trans : Q → Option V → U → Finset (Q × List U)

namespace PDA

variable {Q V U : Type*}

/-- A transition replacement `α` is a *push move* iff `|α| ≥ 2` (`main.tex:258`). -/
@[expose] def IsPushMove (α : List U) : Prop := 2 ≤ α.length

/-- A transition replacement `α` is a *pop move* iff `α = []` (`main.tex:258`). -/
@[expose] def IsPopMove (α : List U) : Prop := α = []

/-- A transition replacement `α` is a *neutral move* iff `|α| = 1` (`main.tex:259`). -/
@[expose] def IsNeutralMove (α : List U) : Prop := α.length = 1

/-- Push-move cost indicator: `1` if `2 ≤ α.length`, else `0`. -/
@[expose] def pushCost (α : List U) : ℕ := if 2 ≤ α.length then 1 else 0

/-- Conditional formula for `PDA.pushCost`. -/
theorem pushCost_eq_ite (α : List U) : pushCost α = if 2 ≤ α.length then 1 else 0 := rfl

/-- Multi-step computation of `P` from `(q, w, γ)` to `(q', w', γ')` performing exactly `k` push
moves (`main.tex:260-262`). -/
inductive Run (P : PDA Q V U) : Q → List V → List U → Q → List V → List U → ℕ → Prop
  | refl (q : Q) (w : List V) (γ : List U) : P.Run q w γ q w γ 0
  | step_eps {q s q' : Q} {w w' : List V} {A : U} {α γ γ' : List U} {k : ℕ}
      (htr : (s, α) ∈ P.trans q none A)
      (hrest : P.Run s w (α ++ γ) q' w' γ' k) :
      P.Run q w (A :: γ) q' w' γ' (k + pushCost α)
  | step_read {q s q' : Q} {a : V} {w w' : List V} {A : U} {α γ γ' : List U} {k : ℕ}
      (htr : (s, α) ∈ P.trans q (some a) A)
      (hrest : P.Run s w (α ++ γ) q' w' γ' k) :
      P.Run q (a :: w) (A :: γ) q' w' γ' (k + pushCost α)

/-- Concatenation of PDA runs adds their push-move counts. -/
theorem Run.trans {P : PDA Q V U} {q₁ q₂ q₃ : Q} {w₁ w₂ w₃ : List V} {γ₁ γ₂ γ₃ : List U}
    {k₁ k₂ : ℕ} (h₁ : P.Run q₁ w₁ γ₁ q₂ w₂ γ₂ k₁) (h₂ : P.Run q₂ w₂ γ₂ q₃ w₃ γ₃ k₂) :
    P.Run q₁ w₁ γ₁ q₃ w₃ γ₃ (k₁ + k₂) := by
  induction h₁ with
  | refl => simpa using h₂
  | step_eps htr _ ih =>
    have := Run.step_eps htr (ih h₂)
    rwa [Nat.add_right_comm] at this
  | step_read htr _ ih =>
    have := Run.step_read htr (ih h₂)
    rwa [Nat.add_right_comm] at this

/-- Appending an unread input suffix `u` preserves a PDA run. -/
theorem Run.append_input {P : PDA Q V U} {q₁ q₂ : Q} {w₁ w₂ : List V} {γ₁ γ₂ : List U} {k : ℕ}
    (h : P.Run q₁ w₁ γ₁ q₂ w₂ γ₂ k) (u : List V) :
    P.Run q₁ (w₁ ++ u) γ₁ q₂ (w₂ ++ u) γ₂ k := by
  induction h with
  | refl => exact Run.refl _ _ _
  | step_eps htr _ ih => exact Run.step_eps htr ih
  | step_read htr _ ih => simpa only [List.cons_append] using Run.step_read htr ih

/-- Appending an untouched stack bottom `δ` preserves a PDA run. -/
theorem Run.append_stack {P : PDA Q V U} {q₁ q₂ : Q} {w₁ w₂ : List V} {γ₁ γ₂ : List U} {k : ℕ}
    (h : P.Run q₁ w₁ γ₁ q₂ w₂ γ₂ k) (δ : List U) :
    P.Run q₁ w₁ (γ₁ ++ δ) q₂ w₂ (γ₂ ++ δ) k := by
  induction h with
  | refl => exact Run.refl _ _ _
  | step_eps htr _ ih =>
    have h' := Run.step_eps htr (by simpa only [List.append_assoc] using ih)
    simpa only [List.cons_append] using h'
  | step_read htr _ ih =>
    have h' := Run.step_read htr (by simpa only [List.append_assoc] using ih)
    simpa only [List.cons_append] using h'

/-- No transitions are possible from an empty stack. -/
theorem Run.empty_stack_inv {P : PDA Q V U} {q₁ q₂ : Q} {w₁ w₂ : List V} {γ₂ : List U} {k : ℕ}
    (h : P.Run q₁ w₁ [] q₂ w₂ γ₂ k) : q₁ = q₂ ∧ w₁ = w₂ ∧ γ₂ = [] ∧ k = 0 := by
  match h with
  | .refl _ _ _ => exact ⟨rfl, rfl, rfl, rfl⟩

/-- Language accepted by `P` with empty stack (`main.tex:260-262`). -/
def langEmpty (P : PDA Q V U) : Language V :=
  { w | ∃ q k, P.Run P.start w [P.initStack] q [] [] k }

/-- Characterization of `PDA.langEmpty`. -/
theorem mem_langEmpty_iff (P : PDA Q V U) (w : List V) :
    w ∈ P.langEmpty ↔ ∃ q k, P.Run P.start w [P.initStack] q [] [] k := Iff.rfl

/-- Language accepted by `P` with final states (`main.tex:283-288`). -/
def langFinal (P : PDA Q V U) : Language V :=
  { w | ∃ q ∈ P.accept, ∃ γ k, P.Run P.start w [P.initStack] q [] γ k }

/-- Characterization of `PDA.langFinal`. -/
theorem mem_langFinal_iff (P : PDA Q V U) (w : List V) :
    w ∈ P.langFinal ↔ ∃ q ∈ P.accept, ∃ γ k, P.Run P.start w [P.initStack] q [] γ k := Iff.rfl

/-- Word-level empty-stack push complexity `push_Γ(w)` (`main.tex:263-271`). -/
noncomputable def pushWordEmpty (P : PDA Q V U) (w : List V) : ℕ :=
  sInf { k | ∃ q, P.Run P.start w [P.initStack] q [] [] k }

/-- Word-level final-state push complexity (`main.tex:283-288`). -/
noncomputable def pushWordFinal (P : PDA Q V U) (w : List V) : ℕ :=
  sInf { k | ∃ q ∈ P.accept, ∃ γ, P.Run P.start w [P.initStack] q [] γ k }

/-- Words outside `P.langEmpty` have `pushWordEmpty = 0`. -/
theorem pushWordEmpty_eq_zero_of_not_mem (P : PDA Q V U) {w : List V} (hw : w ∉ P.langEmpty) :
    P.pushWordEmpty w = 0 := by
  have hempty : { k | ∃ q, P.Run P.start w [P.initStack] q [] [] k } = ∅ := by
    ext k; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    rintro ⟨q, hr⟩; exact hw ⟨q, k, hr⟩
  simp [pushWordEmpty, hempty]

/-- Any empty-stack accepting run bounds `pushWordEmpty`. -/
theorem pushWordEmpty_le_of_run (P : PDA Q V U) {w : List V} {q : Q} {k : ℕ}
    (hr : P.Run P.start w [P.initStack] q [] [] k) : P.pushWordEmpty w ≤ k :=
  Nat.sInf_le ⟨q, hr⟩

/-- Every word in `P.langEmpty` admits an accepting run achieving `pushWordEmpty`. -/
theorem exists_run_pushWordEmpty (P : PDA Q V U) {w : List V} (hw : w ∈ P.langEmpty) :
    ∃ q, P.Run P.start w [P.initStack] q [] [] (P.pushWordEmpty w) := by
  rcases hw with ⟨q, k, hr⟩
  exact Nat.sInf_mem (s := { k | ∃ q, P.Run P.start w [P.initStack] q [] [] k }) ⟨k, q, hr⟩

/-- Words outside `P.langFinal` have `pushWordFinal = 0`. -/
theorem pushWordFinal_eq_zero_of_not_mem (P : PDA Q V U) {w : List V} (hw : w ∉ P.langFinal) :
    P.pushWordFinal w = 0 := by
  have hempty : { k | ∃ q ∈ P.accept, ∃ γ, P.Run P.start w [P.initStack] q [] γ k } = ∅ := by
    ext k; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    rintro ⟨q, hq, γ, hr⟩; exact hw ⟨q, hq, γ, k, hr⟩
  simp [pushWordFinal, hempty]

/-- Any final-state accepting run bounds `pushWordFinal`. -/
theorem pushWordFinal_le_of_run (P : PDA Q V U) {w : List V} {q : Q} {γ : List U} {k : ℕ}
    (hq : q ∈ P.accept) (hr : P.Run P.start w [P.initStack] q [] γ k) : P.pushWordFinal w ≤ k :=
  Nat.sInf_le ⟨q, hq, γ, hr⟩

/-- Every word in `P.langFinal` admits an accepting run achieving `pushWordFinal`. -/
theorem exists_run_pushWordFinal (P : PDA Q V U) {w : List V} (hw : w ∈ P.langFinal) :
    ∃ q ∈ P.accept, ∃ γ, P.Run P.start w [P.initStack] q [] γ (P.pushWordFinal w) := by
  rcases hw with ⟨q, hq, γ, k, hr⟩
  exact Nat.sInf_mem
    (s := { k | ∃ q ∈ P.accept, ∃ γ, P.Run P.start w [P.initStack] q [] γ k }) ⟨k, q, hq, γ, hr⟩

/-- Length-level empty-stack push complexity `push_Γ(n) = max { push_Γ(w) | |w| = n }`
(`main.tex:272-274`). -/
noncomputable def pushEmpty (P : PDA Q V U) (n : ℕ) : ℕ :=
  sSup { k | ∃ w : List V, w.length = n ∧ P.pushWordEmpty w = k }

/-- Length-level final-state push complexity (`main.tex:283-288`). -/
noncomputable def pushFinal (P : PDA Q V U) (n : ℕ) : ℕ :=
  sSup { k | ∃ w : List V, w.length = n ∧ P.pushWordFinal w = k }

private lemma finite_lists_length_eq [Finite V] (n : ℕ) :
    { w : List V | w.length = n }.Finite := by
  have : Fintype V := Fintype.ofFinite V
  refine Set.Finite.of_surjOn (fun f : Fin n → V ↦ List.ofFn f) ?_
    (Set.toFinite (Set.univ : Set (Fin n → V)))
  intro w hw
  have hlen : w.length = n := hw
  exact ⟨fun i ↦ w[i.val]'(by omega), Set.mem_univ _, by
    apply List.ext_getElem (by simp [hlen]); intro i _ _; simp⟩

/-- For finite `V`, the empty-stack push set at length `n` is bounded above. -/
theorem bddAbove_pushEmpty_set [Finite V] (P : PDA Q V U) (n : ℕ) :
    BddAbove { k | ∃ w : List V, w.length = n ∧ P.pushWordEmpty w = k } :=
  ((finite_lists_length_eq (V := V) n).image P.pushWordEmpty).bddAbove

/-- For finite `V`, the final-state push set at length `n` is bounded above. -/
theorem bddAbove_pushFinal_set [Finite V] (P : PDA Q V U) (n : ℕ) :
    BddAbove { k | ∃ w : List V, w.length = n ∧ P.pushWordFinal w = k } :=
  ((finite_lists_length_eq (V := V) n).image P.pushWordFinal).bddAbove

/-- Word empty-stack push complexity is bounded by length push complexity. -/
theorem pushWordEmpty_le_pushEmpty [Finite V] (P : PDA Q V U) (w : List V) :
    P.pushWordEmpty w ≤ P.pushEmpty w.length :=
  le_csSup (P.bddAbove_pushEmpty_set w.length) ⟨w, rfl, rfl⟩

/-- Word final-state push complexity is bounded by length push complexity. -/
theorem pushWordFinal_le_pushFinal [Finite V] (P : PDA Q V U) (w : List V) :
    P.pushWordFinal w ≤ P.pushFinal w.length :=
  le_csSup (P.bddAbove_pushFinal_set w.length) ⟨w, rfl, rfl⟩

/-- Characterization of `P.pushEmpty n ≤ c`. -/
theorem pushEmpty_le_iff [Finite V] (P : PDA Q V U) {n c : ℕ} :
    P.pushEmpty n ≤ c ↔ ∀ w : List V, w.length = n → P.pushWordEmpty w ≤ c := by
  constructor
  · intro h w hw; exact le_trans (hw ▸ P.pushWordEmpty_le_pushEmpty w) h
  · intro h
    by_cases hne : { k | ∃ w : List V, w.length = n ∧ P.pushWordEmpty w = k }.Nonempty
    · exact csSup_le hne (by rintro k ⟨w, hw, rfl⟩; exact h w hw)
    · rw [pushEmpty, Set.not_nonempty_iff_eq_empty.mp hne]; simp

/-- Characterization of `P.pushFinal n ≤ c`. -/
theorem pushFinal_le_iff [Finite V] (P : PDA Q V U) {n c : ℕ} :
    P.pushFinal n ≤ c ↔ ∀ w : List V, w.length = n → P.pushWordFinal w ≤ c := by
  constructor
  · intro h w hw; exact le_trans (hw ▸ P.pushWordFinal_le_pushFinal w) h
  · intro h
    by_cases hne : { k | ∃ w : List V, w.length = n ∧ P.pushWordFinal w = k }.Nonempty
    · exact csSup_le hne (by rintro k ⟨w, hw, rfl⟩; exact h w hw)
    · rw [pushFinal, Set.not_nonempty_iff_eq_empty.mp hne]; simp

end PDA

/-- Push complexity class `PUSH_λ(f)` under empty-stack acceptance (`main.tex:277-281`). -/
def PUSH_lambda {V : Type*} (f : ℕ → ℕ) : Set (Language V) :=
  { L | ∃ (Q U : Type) (_ : Fintype Q) (_ : Fintype U) (P : PDA Q V U),
    P.langEmpty = L ∧ IsBigO P.pushEmpty f }

/-- Push complexity class `PUSH_f(f)` under final-state acceptance (`main.tex:283-288`). -/
def PUSH_f {V : Type*} (f : ℕ → ℕ) : Set (Language V) :=
  { L | ∃ (Q U : Type) (_ : Fintype Q) (_ : Fintype U) (P : PDA Q V U),
    P.langFinal = L ∧ IsBigO P.pushFinal f }

/-- Characterization of `PUSH_lambda`. -/
theorem mem_push_lambda_iff {V : Type*} {f : ℕ → ℕ} {L : Language V} :
    L ∈ PUSH_lambda f ↔ ∃ (Q U : Type) (_ : Fintype Q) (_ : Fintype U) (P : PDA Q V U),
      P.langEmpty = L ∧ IsBigO P.pushEmpty f := Iff.rfl

/-- Characterization of `PUSH_f`. -/
theorem mem_push_f_iff {V : Type*} {f : ℕ → ℕ} {L : Language V} :
    L ∈ PUSH_f f ↔ ∃ (Q U : Type) (_ : Fintype Q) (_ : Fintype U) (P : PDA Q V U),
      P.langFinal = L ∧ IsBigO P.pushFinal f := Iff.rfl

/-! ### Exact equivalence `PUSH_λ(f) = PUSH_f(f)` (`main.tex:290-292`) -/

section PushEquiv

private def markBottom {U : Type*} : List U → List (U × Bool)
  | [] => []
  | [A] => [(A, false)]
  | A :: B :: rest => (A, true) :: markBottom (B :: rest)

private lemma markBottom_length {U : Type*} (l : List U) : (markBottom l).length = l.length := by
  induction l with
  | nil => rfl
  | cons A rest ih =>
    cases rest with
    | nil => rfl
    | cons B rs => simp [markBottom, ih]

private lemma markBottom_pushCost {U : Type*} (l : List U) :
    PDA.pushCost (markBottom l) = PDA.pushCost l := by
  simp [PDA.pushCost, markBottom_length]

private lemma markBottom_cons_ne_nil {U : Type*} (A : U) {rest : List U} (h : rest ≠ []) :
    markBottom (A :: rest) = (A, true) :: markBottom rest := by
  cases rest with
  | nil => exact absurd rfl h
  | cons B bs => rfl

private lemma markBottom_append_ne_nil {U : Type*} (l₁ : List U) {l₂ : List U} (h₂ : l₂ ≠ []) :
    markBottom (l₁ ++ l₂) = l₁.map (·, true) ++ markBottom l₂ := by
  induction l₁ with
  | nil => simp
  | cons A rs ih =>
    rw [List.cons_append, markBottom_cons_ne_nil A (List.append_ne_nil_of_right_ne_nil rs h₂),
      ih, List.map_cons, List.cons_append]

private noncomputable def pdaFinalToEmpty {Q V U : Type*} (P : PDA Q V U) :
    PDA (Option Q) V (U × Bool) where
  start := some P.start
  initStack := (P.initStack, false)
  accept := Set.univ
  trans st a sym := by
    classical
    exact match st, a, sym with
    | none, none, _ => {(none, [])}
    | none, some _, _ => ∅
    | some q, a, (A, true) =>
        ((P.trans q a A).image fun p ↦ (some p.1, p.2.map (·, true))) ∪
          (if a = none ∧ q ∈ P.accept then {(none, [])} else ∅)
    | some q, a, (A, false) =>
        (((P.trans q a A).filter fun p ↦ p.2 ≠ []).image fun p ↦ (some p.1, markBottom p.2)) ∪
          (if (∃ s ∈ P.accept, (s, []) ∈ P.trans q a A) ∨ (a = none ∧ q ∈ P.accept) then
            {(none, [])} else ∅)

private lemma pdaFinalToEmpty_drain {Q V U : Type*} (P : PDA Q V U) (σ : List (U × Bool)) :
    (pdaFinalToEmpty P).Run none [] σ none [] [] 0 := by
  induction σ with
  | nil => exact PDA.Run.refl _ _ _
  | cons sym rest ih =>
    have htr : (none, ([] : List (U × Bool))) ∈ (pdaFinalToEmpty P).trans none none sym := by
      simp [pdaFinalToEmpty]
    simpa [PDA.pushCost] using PDA.Run.step_eps htr ih

private lemma pdaFinalToEmpty_none_inv_aux {Q V U : Type*} (P : PDA Q V U)
    {st st' : Option Q} {w w' : List V} {σ σ' : List (U × Bool)} {k : ℕ}
    (h : (pdaFinalToEmpty P).Run st w σ st' w' σ' k) :
    st = none → w' = [] → σ' = [] → w = [] ∧ k = 0 := by
  induction h with
  | refl => intro _ hw' _; exact ⟨hw', rfl⟩
  | step_eps htr _ ih =>
    intro hst hw' hσ'
    subst hst
    simp only [pdaFinalToEmpty, Finset.mem_singleton, Prod.mk.injEq] at htr
    rcases htr with ⟨rfl, rfl⟩
    rcases ih rfl hw' hσ' with ⟨rfl, rfl⟩
    exact ⟨rfl, rfl⟩
  | step_read htr _ _ =>
    intro hst _ _; subst hst; simp [pdaFinalToEmpty] at htr

private lemma pdaFinalToEmpty_none_inv {Q V U : Type*} (P : PDA Q V U)
    {w : List V} {σ : List (U × Bool)} {st' : Option Q} {k : ℕ}
    (h : (pdaFinalToEmpty P).Run none w σ st' [] [] k) : w = [] ∧ k = 0 :=
  pdaFinalToEmpty_none_inv_aux P h rfl rfl rfl

private lemma pdaFinalToEmpty_complete_aux {Q V U : Type*} (P : PDA Q V U)
    {q qf : Q} {w w' : List V} {γ γf : List U} {k : ℕ}
    (hr : P.Run q w γ qf w' γf k) :
    w' = [] → γ ≠ [] → qf ∈ P.accept →
      (pdaFinalToEmpty P).Run (some q) w (markBottom γ) none [] [] k := by
  induction hr with
  | refl q w γ =>
    intro hw' hγ hqf
    subst hw'
    cases γ with
    | nil => exact absurd rfl hγ
    | cons A rest =>
      cases rest with
      | nil =>
        have htr : (none, ([] : List (U × Bool))) ∈
            (pdaFinalToEmpty P).trans (some q) none (A, false) := by
          classical
          simp [pdaFinalToEmpty, hqf]
        simpa [markBottom, PDA.pushCost] using PDA.Run.step_eps htr (PDA.Run.refl _ _ _)
      | cons B bs =>
        have htr : (none, ([] : List (U × Bool))) ∈
            (pdaFinalToEmpty P).trans (some q) none (A, true) := by
          classical
          simp [pdaFinalToEmpty, hqf]
        simpa [markBottom, PDA.pushCost] using
          PDA.Run.step_eps htr (pdaFinalToEmpty_drain P (markBottom (B :: bs)))
  | @step_eps q s q' w w' A α γ γ' k htr hrest ih =>
    intro hw' _ hqf
    subst hw'
    by_cases hγne : γ = []
    · subst hγne
      simp only [List.append_nil] at hrest ih
      by_cases hαne : α = []
      · subst hαne
        rcases hrest.empty_stack_inv with ⟨rfl, rfl, _, rfl⟩
        have htr' : (none, ([] : List (U × Bool))) ∈
            (pdaFinalToEmpty P).trans (some q) none (A, false) := by
          classical
          simp only [pdaFinalToEmpty, Finset.mem_union]
          right; rw [ite_eq_left (Or.inl ⟨s, hqf, htr⟩)]; simp
        simpa [markBottom, PDA.pushCost] using PDA.Run.step_eps htr' (PDA.Run.refl _ _ _)
      · have htr' : (some s, markBottom α) ∈
            (pdaFinalToEmpty P).trans (some q) none (A, false) := by
          classical
          simp only [pdaFinalToEmpty, Finset.mem_union, Finset.mem_image, Finset.mem_filter]
          left; exact ⟨(s, α), ⟨htr, hαne⟩, rfl⟩
        simpa [markBottom, markBottom_pushCost] using
          PDA.Run.step_eps htr' (by simpa using ih trivial hαne hqf)
    · have htr' : (some s, α.map (·, true)) ∈
          (pdaFinalToEmpty P).trans (some q) none (A, true) := by
        classical
        simp only [pdaFinalToEmpty, Finset.mem_union, Finset.mem_image]
        left; exact ⟨(s, α), htr, rfl⟩
      have hcost : PDA.pushCost (α.map (·, true)) = PDA.pushCost α := by simp [PDA.pushCost]
      have hrun := PDA.Run.step_eps htr' (by
        rw [← markBottom_append_ne_nil α hγne]
        exact ih rfl (List.append_ne_nil_of_right_ne_nil α hγne) hqf)
      rw [markBottom_cons_ne_nil A hγne, ← hcost]
      exact hrun
  | @step_read q s q' a w w' A α γ γ' k htr hrest ih =>
    intro hw' _ hqf
    subst hw'
    by_cases hγne : γ = []
    · subst hγne
      simp only [List.append_nil] at hrest ih
      by_cases hαne : α = []
      · subst hαne
        rcases hrest.empty_stack_inv with ⟨rfl, rfl, _, rfl⟩
        have htr' : (none, ([] : List (U × Bool))) ∈
            (pdaFinalToEmpty P).trans (some q) (some a) (A, false) := by
          classical
          simp only [pdaFinalToEmpty, Finset.mem_union]
          right; rw [ite_eq_left (Or.inl ⟨s, hqf, htr⟩)]; simp
        simpa [markBottom, PDA.pushCost] using PDA.Run.step_read htr' (PDA.Run.refl _ _ _)
      · have htr' : (some s, markBottom α) ∈
            (pdaFinalToEmpty P).trans (some q) (some a) (A, false) := by
          classical
          simp only [pdaFinalToEmpty, Finset.mem_union, Finset.mem_image, Finset.mem_filter]
          left; exact ⟨(s, α), ⟨htr, hαne⟩, rfl⟩
        simpa [markBottom, markBottom_pushCost] using
          PDA.Run.step_read htr' (by simpa using ih trivial hαne hqf)
    · have htr' : (some s, α.map (·, true)) ∈
          (pdaFinalToEmpty P).trans (some q) (some a) (A, true) := by
        classical
        simp only [pdaFinalToEmpty, Finset.mem_union, Finset.mem_image]
        left; exact ⟨(s, α), htr, rfl⟩
      have hcost : PDA.pushCost (α.map (·, true)) = PDA.pushCost α := by simp [PDA.pushCost]
      have hrun := PDA.Run.step_read htr' (by
        rw [← markBottom_append_ne_nil α hγne]
        exact ih rfl (List.append_ne_nil_of_right_ne_nil α hγne) hqf)
      rw [markBottom_cons_ne_nil A hγne, ← hcost]
      exact hrun

private lemma pdaFinalToEmpty_complete {Q V U : Type*} (P : PDA Q V U)
    {q qf : Q} {w : List V} {γ γf : List U} {k : ℕ}
    (hγ : γ ≠ []) (hqf : qf ∈ P.accept) (hr : P.Run q w γ qf [] γf k) :
    (pdaFinalToEmpty P).Run (some q) w (markBottom γ) none [] [] k :=
  pdaFinalToEmpty_complete_aux P hr rfl hγ hqf

private lemma pdaFinalToEmpty_sound_aux {Q V U : Type*} (P : PDA Q V U)
    {st st' : Option Q} {w w' : List V} {σ σ' : List (U × Bool)} {k : ℕ}
    (hr : (pdaFinalToEmpty P).Run st w σ st' w' σ' k) :
    w' = [] → σ' = [] →
      ∀ {q : Q} {γ : List U}, st = some q → γ ≠ [] → σ = markBottom γ →
        ∃ qf ∈ P.accept, ∃ γf, P.Run q w γ qf [] γf k := by
  induction hr with
  | refl =>
    intro _ hσ' q γ _ hγ hσ
    subst hσ'
    cases γ with
    | nil => exact absurd rfl hγ
    | cons A rest => cases rest <;> simp [markBottom] at hσ
  | @step_eps st₁ s st₂ w w' sym β rest σ' k htr hrest ih =>
    intro hw' hσ' q γ hst hγ hσ
    subst hw' hσ' hst
    cases γ with
    | nil => exact absurd rfl hγ
    | cons A tail =>
      cases tail with
      | nil =>
        simp only [markBottom, List.cons.injEq] at hσ
        rcases hσ with ⟨rfl, rfl⟩
        classical
        simp only [pdaFinalToEmpty, Finset.mem_union, Finset.mem_image, Finset.mem_filter] at htr
        rcases htr with ⟨⟨s₀, α⟩, ⟨htr₀, hαne⟩, hmk⟩ | hfin
        · rcases Prod.mk.inj hmk with ⟨rfl, rfl⟩
          rcases ih rfl rfl rfl hαne (by simp) with ⟨qf, hqf, γf, hrun⟩
          exact ⟨qf, hqf, γf,
            by simpa [markBottom_pushCost] using PDA.Run.step_eps htr₀ (by simpa using hrun)⟩
        · split_ifs at hfin with hcond
          · rcases Prod.mk.inj (Finset.mem_singleton.mp hfin) with ⟨rfl, rfl⟩
            rcases pdaFinalToEmpty_none_inv P hrest with ⟨rfl, rfl⟩
            rcases hcond with ⟨s₀, hs₀, htr₀⟩ | ⟨_, hq⟩
            · exact ⟨s₀, hs₀, [],
                by simpa [PDA.pushCost] using PDA.Run.step_eps htr₀ (PDA.Run.refl _ _ _)⟩
            · exact ⟨q, hq, [A], by simpa [PDA.pushCost] using PDA.Run.refl q [] [A]⟩
          · simp at hfin
      | cons B bs =>
        simp only [markBottom, List.cons.injEq] at hσ
        rcases hσ with ⟨rfl, rfl⟩
        classical
        simp only [pdaFinalToEmpty, Finset.mem_union, Finset.mem_image] at htr
        rcases htr with ⟨⟨s₀, α⟩, htr₀, hmk⟩ | hfin
        · rcases Prod.mk.inj hmk with ⟨rfl, rfl⟩
          have hne : α ++ B :: bs ≠ [] := List.append_ne_nil_of_right_ne_nil _ (by simp)
          have hmb : α.map (·, true) ++ markBottom (B :: bs) = markBottom (α ++ B :: bs) :=
            (markBottom_append_ne_nil α (by simp)).symm
          rcases ih rfl rfl rfl hne hmb with ⟨qf, hqf, γf, hrun⟩
          have hcost : PDA.pushCost (α.map (·, true)) = PDA.pushCost α := by simp [PDA.pushCost]
          exact ⟨qf, hqf, γf, by rw [hcost]; exact PDA.Run.step_eps htr₀ hrun⟩
        · split_ifs at hfin with hcond
          · rcases Prod.mk.inj (Finset.mem_singleton.mp hfin) with ⟨rfl, rfl⟩
            rcases pdaFinalToEmpty_none_inv P hrest with ⟨rfl, rfl⟩
            exact ⟨q, hcond.2, A :: B :: bs, by simpa [PDA.pushCost] using PDA.Run.refl _ _ _⟩
          · simp at hfin
  | @step_read st₁ s st₂ a w w' sym β rest σ' k htr hrest ih =>
    intro hw' hσ' q γ hst hγ hσ
    subst hw' hσ' hst
    cases γ with
    | nil => exact absurd rfl hγ
    | cons A tail =>
      cases tail with
      | nil =>
        simp only [markBottom, List.cons.injEq] at hσ
        rcases hσ with ⟨rfl, rfl⟩
        classical
        simp only [pdaFinalToEmpty, Finset.mem_union, Finset.mem_image, Finset.mem_filter] at htr
        rcases htr with ⟨⟨s₀, α⟩, ⟨htr₀, hαne⟩, hmk⟩ | hfin
        · rcases Prod.mk.inj hmk with ⟨rfl, rfl⟩
          rcases ih rfl rfl rfl hαne (by simp) with ⟨qf, hqf, γf, hrun⟩
          exact ⟨qf, hqf, γf,
            by simpa [markBottom_pushCost] using PDA.Run.step_read htr₀ (by simpa using hrun)⟩
        · simp only [Option.some_ne_none, false_and, or_false] at hfin
          by_cases hcond : ∃ s ∈ P.accept, (s, []) ∈ P.trans q (some a) A
          · rw [ite_eq_left hcond] at hfin
            rcases Prod.mk.inj (Finset.mem_singleton.mp hfin) with ⟨rfl, rfl⟩
            rcases pdaFinalToEmpty_none_inv P hrest with ⟨rfl, rfl⟩
            rcases hcond with ⟨s₀, hs₀, htr₀⟩
            exact ⟨s₀, hs₀, [],
              by simpa [PDA.pushCost] using PDA.Run.step_read htr₀ (PDA.Run.refl _ _ _)⟩
          · rw [ite_eq_right hcond] at hfin; simp at hfin
      | cons B bs =>
        simp only [markBottom, List.cons.injEq] at hσ
        rcases hσ with ⟨rfl, rfl⟩
        classical
        simp only [pdaFinalToEmpty, Finset.mem_union, Finset.mem_image] at htr
        rcases htr with ⟨⟨s₀, α⟩, htr₀, hmk⟩ | hfin
        · rcases Prod.mk.inj hmk with ⟨rfl, rfl⟩
          have hne : α ++ B :: bs ≠ [] := List.append_ne_nil_of_right_ne_nil _ (by simp)
          have hmb : α.map (·, true) ++ markBottom (B :: bs) = markBottom (α ++ B :: bs) :=
            (markBottom_append_ne_nil α (by simp)).symm
          rcases ih rfl rfl rfl hne hmb with ⟨qf, hqf, γf, hrun⟩
          have hcost : PDA.pushCost (α.map (·, true)) = PDA.pushCost α := by simp [PDA.pushCost]
          exact ⟨qf, hqf, γf, by rw [hcost]; exact PDA.Run.step_read htr₀ hrun⟩
        · simp only [Option.some_ne_none, false_and, ite_false, Finset.notMem_empty] at hfin

private lemma pdaFinalToEmpty_sound {Q V U : Type*} (P : PDA Q V U)
    {st' : Option Q} {q : Q} {w : List V} {γ : List U} {k : ℕ}
    (hγ : γ ≠ []) (hr : (pdaFinalToEmpty P).Run (some q) w (markBottom γ) st' [] [] k) :
    ∃ qf ∈ P.accept, ∃ γf, P.Run q w γ qf [] γf k :=
  pdaFinalToEmpty_sound_aux P hr rfl rfl rfl hγ rfl

private noncomputable def pdaEmptyToFinal {Q V U : Type*} (P : PDA Q V U) :
    PDA (Option Q) V (U × Bool) where
  start := some P.start
  initStack := (P.initStack, false)
  accept := {none}
  trans st a sym := by
    classical
    exact match st, a, sym with
    | none, _, _ => ∅
    | some q, a, (A, true) =>
        (P.trans q a A).image fun p ↦ (some p.1, p.2.map (·, true))
    | some q, a, (A, false) =>
        (((P.trans q a A).filter fun p ↦ p.2 ≠ []).image fun p ↦ (some p.1, markBottom p.2)) ∪
          (if ∃ s, (s, []) ∈ P.trans q a A then {(none, [])} else ∅)

private lemma pdaEmptyToFinal_complete_aux {Q V U : Type*} (P : PDA Q V U)
    {q qf : Q} {w w' : List V} {γ γ' : List U} {k : ℕ}
    (hr : P.Run q w γ qf w' γ' k) :
    w' = [] → γ' = [] → γ ≠ [] →
      (pdaEmptyToFinal P).Run (some q) w (markBottom γ) none [] [] k := by
  induction hr with
  | refl => intro _ hγ' hγ; exact absurd hγ' hγ
  | @step_eps q s q' w w' A α γ γ' k htr hrest ih =>
    intro hw' hγ' _
    subst hw' hγ'
    by_cases hγne : γ = []
    · subst hγne
      simp only [List.append_nil] at hrest ih
      by_cases hαne : α = []
      · subst hαne
        rcases hrest.empty_stack_inv with ⟨rfl, rfl, _, rfl⟩
        have htr' : (none, ([] : List (U × Bool))) ∈
            (pdaEmptyToFinal P).trans (some q) none (A, false) := by
          classical
          simp only [pdaEmptyToFinal, Finset.mem_union]
          right; rw [ite_eq_left ⟨s, htr⟩]; simp
        simpa [markBottom, PDA.pushCost] using PDA.Run.step_eps htr' (PDA.Run.refl _ _ _)
      · have htr' : (some s, markBottom α) ∈
            (pdaEmptyToFinal P).trans (some q) none (A, false) := by
          classical
          simp only [pdaEmptyToFinal, Finset.mem_union, Finset.mem_image, Finset.mem_filter]
          left; exact ⟨(s, α), ⟨htr, hαne⟩, rfl⟩
        simpa [markBottom, markBottom_pushCost] using
          PDA.Run.step_eps htr' (by simpa using ih trivial trivial hαne)
    · have htr' : (some s, α.map (·, true)) ∈
          (pdaEmptyToFinal P).trans (some q) none (A, true) := by
        classical
        simp only [pdaEmptyToFinal, Finset.mem_image]
        exact ⟨(s, α), htr, rfl⟩
      have hcost : PDA.pushCost (α.map (·, true)) = PDA.pushCost α := by simp [PDA.pushCost]
      have hrun := PDA.Run.step_eps htr' (by
        rw [← markBottom_append_ne_nil α hγne]
        exact ih rfl rfl (List.append_ne_nil_of_right_ne_nil α hγne))
      rw [markBottom_cons_ne_nil A hγne, ← hcost]
      exact hrun
  | @step_read q s q' a w w' A α γ γ' k htr hrest ih =>
    intro hw' hγ' _
    subst hw' hγ'
    by_cases hγne : γ = []
    · subst hγne
      simp only [List.append_nil] at hrest ih
      by_cases hαne : α = []
      · subst hαne
        rcases hrest.empty_stack_inv with ⟨rfl, rfl, _, rfl⟩
        have htr' : (none, ([] : List (U × Bool))) ∈
            (pdaEmptyToFinal P).trans (some q) (some a) (A, false) := by
          classical
          simp only [pdaEmptyToFinal, Finset.mem_union]
          right; rw [ite_eq_left ⟨s, htr⟩]; simp
        simpa [markBottom, PDA.pushCost] using PDA.Run.step_read htr' (PDA.Run.refl _ _ _)
      · have htr' : (some s, markBottom α) ∈
            (pdaEmptyToFinal P).trans (some q) (some a) (A, false) := by
          classical
          simp only [pdaEmptyToFinal, Finset.mem_union, Finset.mem_image, Finset.mem_filter]
          left; exact ⟨(s, α), ⟨htr, hαne⟩, rfl⟩
        simpa [markBottom, markBottom_pushCost] using
          PDA.Run.step_read htr' (by simpa using ih trivial trivial hαne)
    · have htr' : (some s, α.map (·, true)) ∈
          (pdaEmptyToFinal P).trans (some q) (some a) (A, true) := by
        classical
        simp only [pdaEmptyToFinal, Finset.mem_image]
        exact ⟨(s, α), htr, rfl⟩
      have hcost : PDA.pushCost (α.map (·, true)) = PDA.pushCost α := by simp [PDA.pushCost]
      have hrun := PDA.Run.step_read htr' (by
        rw [← markBottom_append_ne_nil α hγne]
        exact ih rfl rfl (List.append_ne_nil_of_right_ne_nil α hγne))
      rw [markBottom_cons_ne_nil A hγne, ← hcost]
      exact hrun

private lemma pdaEmptyToFinal_complete {Q V U : Type*} (P : PDA Q V U)
    {q qf : Q} {w : List V} {γ : List U} {k : ℕ}
    (hγ : γ ≠ []) (hr : P.Run q w γ qf [] [] k) :
    (pdaEmptyToFinal P).Run (some q) w (markBottom γ) none [] [] k :=
  pdaEmptyToFinal_complete_aux P hr rfl rfl hγ

private lemma pdaEmptyToFinal_sound_aux {Q V U : Type*} (P : PDA Q V U)
    {st st' : Option Q} {w w' : List V} {σ σf : List (U × Bool)} {k : ℕ}
    (hr : (pdaEmptyToFinal P).Run st w σ st' w' σf k) :
    st' = none → w' = [] →
      ∀ {q : Q} {γ : List U}, st = some q → γ ≠ [] → σ = markBottom γ →
        ∃ qf, P.Run q w γ qf [] [] k := by
  induction hr with
  | refl => intro hst' _ q _ hst _ _; rw [hst] at hst'; cases hst'
  | @step_eps st₁ s st₂ w w' sym β rest σ' k htr hrest ih =>
    intro hst' hw' q γ hst hγ hσ
    subst hst' hw' hst
    cases γ with
    | nil => exact absurd rfl hγ
    | cons A tail =>
      cases tail with
      | nil =>
        simp only [markBottom, List.cons.injEq] at hσ
        rcases hσ with ⟨rfl, rfl⟩
        classical
        simp only [pdaEmptyToFinal, Finset.mem_union, Finset.mem_image, Finset.mem_filter] at htr
        rcases htr with ⟨⟨s₀, α⟩, ⟨htr₀, hαne⟩, hmk⟩ | hfin
        · rcases Prod.mk.inj hmk with ⟨rfl, rfl⟩
          rcases ih rfl rfl rfl hαne (by simp) with ⟨qf, hrun⟩
          exact ⟨qf,
            by simpa [markBottom_pushCost] using PDA.Run.step_eps htr₀ (by simpa using hrun)⟩
        · split_ifs at hfin with hcond
          · rcases Prod.mk.inj (Finset.mem_singleton.mp hfin) with ⟨rfl, rfl⟩
            rcases hrest.empty_stack_inv with ⟨_, rfl, _, rfl⟩
            rcases hcond with ⟨s₀, htr₀⟩
            exact ⟨s₀, by simpa [PDA.pushCost] using PDA.Run.step_eps htr₀ (PDA.Run.refl _ _ _)⟩
          · simp at hfin
      | cons B bs =>
        simp only [markBottom, List.cons.injEq] at hσ
        rcases hσ with ⟨rfl, rfl⟩
        classical
        simp only [pdaEmptyToFinal, Finset.mem_image] at htr
        rcases htr with ⟨⟨s₀, α⟩, htr₀, hmk⟩
        rcases Prod.mk.inj hmk with ⟨rfl, rfl⟩
        have hne : α ++ B :: bs ≠ [] := List.append_ne_nil_of_right_ne_nil _ (by simp)
        have hmb : α.map (·, true) ++ markBottom (B :: bs) = markBottom (α ++ B :: bs) :=
          (markBottom_append_ne_nil α (by simp)).symm
        rcases ih rfl rfl rfl hne hmb with ⟨qf, hrun⟩
        have hcost : PDA.pushCost (α.map (·, true)) = PDA.pushCost α := by simp [PDA.pushCost]
        exact ⟨qf, by rw [hcost]; exact PDA.Run.step_eps htr₀ hrun⟩
  | @step_read st₁ s st₂ a w w' sym β rest σ' k htr hrest ih =>
    intro hst' hw' q γ hst hγ hσ
    subst hst' hw' hst
    cases γ with
    | nil => exact absurd rfl hγ
    | cons A tail =>
      cases tail with
      | nil =>
        simp only [markBottom, List.cons.injEq] at hσ
        rcases hσ with ⟨rfl, rfl⟩
        classical
        simp only [pdaEmptyToFinal, Finset.mem_union, Finset.mem_image, Finset.mem_filter] at htr
        rcases htr with ⟨⟨s₀, α⟩, ⟨htr₀, hαne⟩, hmk⟩ | hfin
        · rcases Prod.mk.inj hmk with ⟨rfl, rfl⟩
          rcases ih rfl rfl rfl hαne (by simp) with ⟨qf, hrun⟩
          exact ⟨qf,
            by simpa [markBottom_pushCost] using PDA.Run.step_read htr₀ (by simpa using hrun)⟩
        · split_ifs at hfin with hcond
          · rcases Prod.mk.inj (Finset.mem_singleton.mp hfin) with ⟨rfl, rfl⟩
            rcases hrest.empty_stack_inv with ⟨_, rfl, _, rfl⟩
            rcases hcond with ⟨s₀, htr₀⟩
            exact ⟨s₀, by simpa [PDA.pushCost] using PDA.Run.step_read htr₀ (PDA.Run.refl _ _ _)⟩
          · simp at hfin
      | cons B bs =>
        simp only [markBottom, List.cons.injEq] at hσ
        rcases hσ with ⟨rfl, rfl⟩
        classical
        simp only [pdaEmptyToFinal, Finset.mem_image] at htr
        rcases htr with ⟨⟨s₀, α⟩, htr₀, hmk⟩
        rcases Prod.mk.inj hmk with ⟨rfl, rfl⟩
        have hne : α ++ B :: bs ≠ [] := List.append_ne_nil_of_right_ne_nil _ (by simp)
        have hmb : α.map (·, true) ++ markBottom (B :: bs) = markBottom (α ++ B :: bs) :=
          (markBottom_append_ne_nil α (by simp)).symm
        rcases ih rfl rfl rfl hne hmb with ⟨qf, hrun⟩
        have hcost : PDA.pushCost (α.map (·, true)) = PDA.pushCost α := by simp [PDA.pushCost]
        exact ⟨qf, by rw [hcost]; exact PDA.Run.step_read htr₀ hrun⟩

private lemma pdaEmptyToFinal_sound {Q V U : Type*} (P : PDA Q V U)
    {q : Q} {w : List V} {γ : List U} {σf : List (U × Bool)} {k : ℕ}
    (hγ : γ ≠ []) (hr : (pdaEmptyToFinal P).Run (some q) w (markBottom γ) none [] σf k) :
    ∃ qf, P.Run q w γ qf [] [] k :=
  pdaEmptyToFinal_sound_aux P hr rfl rfl rfl hγ rfl

/-- **Equality `PUSH_λ(f) = PUSH_f(f)` (`main.tex:290-292`)**: empty-stack and final-state push
complexity classes coincide identically. -/
theorem push_lambda_eq_push_f {V : Type*} (f : ℕ → ℕ) :
    PUSH_lambda (V := V) f = PUSH_f (V := V) f := by
  ext L
  constructor
  · rintro ⟨Q, U, _, _, P, rfl, hbig⟩
    refine ⟨Option Q, U × Bool, inferInstance, inferInstance, pdaEmptyToFinal P, ?_, ?_⟩
    · ext w
      simp only [PDA.mem_langFinal_iff, PDA.mem_langEmpty_iff]
      constructor
      · rintro ⟨st, hst, γf, k, hr⟩
        have hst' : st = none := Set.mem_singleton_iff.mp hst
        subst hst'
        rcases pdaEmptyToFinal_sound P (γ := [P.initStack]) (by simp) hr with ⟨qf, hrun⟩
        exact ⟨qf, k, hrun⟩
      · rintro ⟨qf, k, hr⟩
        exact ⟨none, rfl, [], k, pdaEmptyToFinal_complete P (γ := [P.initStack]) (by simp) hr⟩
    · have hw : ∀ w : List V, (pdaEmptyToFinal P).pushWordFinal w = P.pushWordEmpty w := by
        intro w
        unfold PDA.pushWordFinal PDA.pushWordEmpty
        congr 1; ext m
        simp only [Set.mem_ofPred_eq]
        constructor
        · rintro ⟨st, hst, γf, hr⟩
          have hst' : st = none := Set.mem_singleton_iff.mp hst
          subst hst'
          exact pdaEmptyToFinal_sound P (γ := [P.initStack]) (by simp) hr
        · rintro ⟨qf, hr⟩
          exact ⟨none, rfl, [], pdaEmptyToFinal_complete P (γ := [P.initStack]) (by simp) hr⟩
      have hpush : (pdaEmptyToFinal P).pushFinal = P.pushEmpty := by
        funext n; unfold PDA.pushFinal PDA.pushEmpty; simp only [hw]
      rwa [hpush]
  · rintro ⟨Q, U, _, _, P, rfl, hbig⟩
    refine ⟨Option Q, U × Bool, inferInstance, inferInstance, pdaFinalToEmpty P, ?_, ?_⟩
    · ext w
      simp only [PDA.mem_langEmpty_iff, PDA.mem_langFinal_iff]
      constructor
      · rintro ⟨st', k, hr⟩
        rcases pdaFinalToEmpty_sound P (γ := [P.initStack]) (by simp) hr with ⟨qf, hqf, γf, hrun⟩
        exact ⟨qf, hqf, γf, k, hrun⟩
      · rintro ⟨qf, hqf, γf, k, hr⟩
        exact ⟨none, k, pdaFinalToEmpty_complete P (γ := [P.initStack]) (by simp) hqf hr⟩
    · have hw : ∀ w : List V, (pdaFinalToEmpty P).pushWordEmpty w = P.pushWordFinal w := by
        intro w
        unfold PDA.pushWordEmpty PDA.pushWordFinal
        congr 1; ext m
        simp only [Set.mem_ofPred_eq]
        constructor
        · rintro ⟨st', hr⟩
          exact pdaFinalToEmpty_sound P (γ := [P.initStack]) (by simp) hr
        · rintro ⟨qf, hqf, γf, hr⟩
          exact ⟨none, pdaFinalToEmpty_complete P (γ := [P.initStack]) (by simp) hqf hr⟩
      have hpush : (pdaFinalToEmpty P).pushEmpty = P.pushFinal := by
        funext n; unfold PDA.pushEmpty PDA.pushFinal; simp only [hw]
      rwa [hpush]

end PushEquiv

end Papers.arxiv_2309_02749
