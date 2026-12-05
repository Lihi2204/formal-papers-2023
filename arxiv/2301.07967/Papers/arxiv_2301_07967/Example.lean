module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lara Bargmann, Heike Wehrheim, "View-Based
   Axiomatic Reasoning for PSO (Extended Version)", arXiv:2301.07967,
   https://arxiv.org/abs/2301.07967. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2301_07967.PPSO

/-!
# Owicki–Gries Proof Outlines and Message Passing Example (Section 5)

This module formalizes Section 5 of Lara Bargmann and Heike Wehrheim,
*View-Based Axiomatic Reasoning for PSO (Extended Version)* (`arXiv:2301.07967`):

- Owicki–Gries Hoare triples (`HoareTriple`), sequential and concurrent proof outlines
  (`ThreadOutline`, `ConcurrentOutline`), local correctness, global correctness
  (interference-freedom), and validity (`Definition def:correct`, `main.tex:676-685`), together
  with operational soundness (`validProofOutline_sound`) over the combined semantics
  `CombinedStep`.
- The worked interference triple (`mpFence_worked_interference`, `main.tex:743-783`).
- The Figure 10 proof outline for Message Passing with a fence (`mpFenceOutline`,
  `main.tex:688-728`) and **Lemma `th:proofoutline`** (`mpFence_proofOutline_valid`,
  `main.tex:739-741`), proving validity under any memory model satisfying `SatisfiesFences`.
- End-to-end correctness of MP-with-fence on both Prophetic PSO (`mpFence_correct_on_ppso`) and
  architectural PSO (`mpFence_correct_on_pso`), plus the weak outcome `r₁ = 1 ∧ r₂ = 0` for
  MP-without-fence on PSO (`mpNoFence_weak_outcome_on_pso`, `fig:mp`, `main.tex:276-296, 328-331`).
- Concrete unconditional non-degenerate joint non-vacuity witnesses (`nonvacuity_fences_ppso`,
  `nonvacuity_mpFence_ppso`).
-/

public section

namespace Papers.arxiv_2301_07967

universe u v w z s

/-! ### Multi-Step Combined Semantics and Program Traces -/

section CombinedExecution

variable {Tid : Type u} {VarG : Type v} {VarL : Type w} {Val : Type z} {State : Type s}

/-- Multi-step execution of the combined program-and-memory semantics (`CombinedStep`). -/
inductive CombinedSteps [DecidableEq Tid] [DecidableEq VarL]
    (ts : TransitionSystem Tid (Act VarG VarL Val) State) :
    (Tid → Com VarG VarL Val) → (Tid → VarL → Val) → State →
    (Tid → Com VarG VarL Val) → (Tid → VarL → Val) → State → Prop where
  | refl (prog : Tid → Com VarG VarL Val) (lst : Tid → VarL → Val) (σ : State) :
      CombinedSteps ts prog lst σ prog lst σ
  | step {prog prog₁ prog₂ : Tid → Com VarG VarL Val} {lst lst₁ lst₂ : Tid → VarL → Val}
      {σ σ₁ σ₂ : State} {t : Tid} {a : ActExt VarG VarL Val} :
      CombinedStep ts prog lst σ t a prog₁ lst₁ σ₁ →
      CombinedSteps ts prog₁ lst₁ σ₁ prog₂ lst₂ σ₂ →
      CombinedSteps ts prog lst σ prog₂ lst₂ σ₂

theorem CombinedSteps.trans [DecidableEq Tid] [DecidableEq VarL]
    {ts : TransitionSystem Tid (Act VarG VarL Val) State}
    {prog₀ prog₁ prog₂ : Tid → Com VarG VarL Val}
    {lst₀ lst₁ lst₂ : Tid → VarL → Val} {σ₀ σ₁ σ₂ : State}
    (h₁ : CombinedSteps ts prog₀ lst₀ σ₀ prog₁ lst₁ σ₁)
    (h₂ : CombinedSteps ts prog₁ lst₁ σ₁ prog₂ lst₂ σ₂) :
    CombinedSteps ts prog₀ lst₀ σ₀ prog₂ lst₂ σ₂ := by
  induction h₁ with
  | refl => exact h₂
  | step hstep _ ih => exact .step hstep (ih h₂)

/-- Memory-independent program execution extracting the sequence `μs : List (Tid × Act)` of
memory actions emitted along `ParStep` steps. -/
inductive ProgTrace [DecidableEq Tid] [DecidableEq VarL] :
    (Tid → Com VarG VarL Val) → (Tid → VarL → Val) → List (Tid × Act VarG VarL Val) →
    (Tid → Com VarG VarL Val) → (Tid → VarL → Val) → Prop where
  | refl (prog : Tid → Com VarG VarL Val) (lst : Tid → VarL → Val) :
      ProgTrace prog lst [] prog lst
  | silent {prog prog₁ prog₂ : Tid → Com VarG VarL Val} {lst lst₁ lst₂ : Tid → VarL → Val}
      {t : Tid} {μs : List (Tid × Act VarG VarL Val)} :
      ParStep prog lst t .tau prog₁ lst₁ →
      ProgTrace prog₁ lst₁ μs prog₂ lst₂ →
      ProgTrace prog lst μs prog₂ lst₂
  | localAssign {prog prog₁ prog₂ : Tid → Com VarG VarL Val} {lst lst₁ lst₂ : Tid → VarL → Val}
      {t : Tid} {r : VarL} {v : Val} {μs : List (Tid × Act VarG VarL Val)} :
      ParStep prog lst t (.loc r v) prog₁ lst₁ →
      ProgTrace prog₁ lst₁ μs prog₂ lst₂ →
      ProgTrace prog lst μs prog₂ lst₂
  | memory {prog prog₁ prog₂ : Tid → Com VarG VarL Val} {lst lst₁ lst₂ : Tid → VarL → Val}
      {t : Tid} {a : Act VarG VarL Val} {μs : List (Tid × Act VarG VarL Val)} :
      ParStep prog lst t (.mem a) prog₁ lst₁ →
      ProgTrace prog₁ lst₁ μs prog₂ lst₂ →
      ProgTrace prog lst ((t, a) :: μs) prog₂ lst₂

/-- Decomposition of `CombinedSteps` into a memory-independent `ProgTrace` and a matching
multi-step memory execution `ts.toLTS.MTr`. -/
theorem combinedSteps_iff_progTrace_and_mtr [DecidableEq Tid] [DecidableEq VarL]
    {ts : TransitionSystem Tid (Act VarG VarL Val) State}
    {prog₀ prog' : Tid → Com VarG VarL Val} {lst₀ lst' : Tid → VarL → Val} {σ₀ σ' : State} :
    CombinedSteps ts prog₀ lst₀ σ₀ prog' lst' σ' ↔
      ∃ μs, ProgTrace prog₀ lst₀ μs prog' lst' ∧ ts.toLTS.MTr σ₀ μs σ' := by
  constructor
  · intro h
    induction h with
    | refl prog lst σ => exact ⟨[], .refl prog lst, .refl⟩
    | step hstep _ ih =>
      obtain ⟨μs, hpt, hmtr⟩ := ih
      cases hstep with
      | silent hp => exact ⟨μs, .silent hp hpt, hmtr⟩
      | localAssign hp => exact ⟨μs, .localAssign hp hpt, hmtr⟩
      | memory hp hT =>
        exact ⟨(_, _) :: μs, .memory hp hpt, .stepL ((ts.T_iff _ _ _ _).mp hT) hmtr⟩
  · rintro ⟨μs, hpt, hmtr⟩
    induction hpt generalizing σ₀ with
    | refl =>
      have heq : σ₀ = σ' := hmtr.nil_eq
      subst heq
      exact .refl _ _ _
    | silent hp _ ih => exact .step (.silent hp) (ih hmtr)
    | localAssign hp _ ih => exact .step (.localAssign hp) (ih hmtr)
    | memory hp _ ih =>
      rw [Cslib.LTS.MTr.cons_iff] at hmtr
      obtain ⟨σ₁, htr, hmtr'⟩ := hmtr
      exact .step (.memory hp ((ts.T_iff _ _ _ _).mpr htr)) (ih hmtr')

end CombinedExecution

/-! ### Owicki–Gries Hoare Triples and Proof Outlines (Definition `def:correct`) -/

section OwickiGries

variable {Tid : Type u} {VarG : Type v} {VarL : Type w} {Val : Type z} {State : Type s}

/-- Lift a memory-state assertion `P : Set State` to a combined-state assertion on `(lst, σ)`. -/
def liftMem (P : Set State) : Set ((Tid → VarL → Val) × State) :=
  {st | st.2 ∈ P}

theorem mem_liftMem_iff (P : Set State) (st : (Tid → VarL → Val) × State) :
    st ∈ (liftMem P : Set ((Tid → VarL → Val) × State)) ↔ st.2 ∈ P := Iff.rfl

/-- Combined-state transition relation induced by thread `t` executing basic command `c`. -/
def BasicComStep [DecidableEq Tid] [DecidableEq VarL]
    (ts : TransitionSystem Tid (Act VarG VarL Val) State)
    (t : Tid) (c : BasicCom VarG VarL Val) :
    ((Tid → VarL → Val) × State) → ((Tid → VarL → Val) × State) → Prop :=
  fun st st' ↦
    match c with
    | .skip => st' = st
    | .fnc => LiftedMemStep ts t .fence st st'
    | .assignReg r e =>
        st'.2 = st.2 ∧ st'.1 = Function.update st.1 t (Function.update (st.1 t) r (e.eval (st.1 t)))
    | .load r x => ∃ v, LiftedMemStep ts t (.rd x r v) st st'
    | .store x e => LiftedMemStep ts t (.wr x (e.eval (st.1 t))) st st'

theorem basicComStep_skip_iff [DecidableEq Tid] [DecidableEq VarL]
    (ts : TransitionSystem Tid (Act VarG VarL Val) State) (t : Tid)
    (st st' : (Tid → VarL → Val) × State) :
    BasicComStep ts t .skip st st' ↔ st' = st := Iff.rfl

theorem basicComStep_fnc_iff [DecidableEq Tid] [DecidableEq VarL]
    (ts : TransitionSystem Tid (Act VarG VarL Val) State) (t : Tid)
    (st st' : (Tid → VarL → Val) × State) :
    BasicComStep ts t .fnc st st' ↔ LiftedMemStep ts t .fence st st' := Iff.rfl

theorem basicComStep_load_iff [DecidableEq Tid] [DecidableEq VarL]
    (ts : TransitionSystem Tid (Act VarG VarL Val) State) (t : Tid) (r : VarL) (x : VarG)
    (st st' : (Tid → VarL → Val) × State) :
    BasicComStep ts t (.load r x) st st' ↔ ∃ v, LiftedMemStep ts t (.rd x r v) st st' := Iff.rfl

theorem basicComStep_store_iff [DecidableEq Tid] [DecidableEq VarL]
    (ts : TransitionSystem Tid (Act VarG VarL Val) State) (t : Tid) (x : VarG) (e : Rhs VarL Val)
    (st st' : (Tid → VarL → Val) × State) :
    BasicComStep ts t (.store x e) st st' ↔
      LiftedMemStep ts t (.wr x (e.eval (st.1 t))) st st' := Iff.rfl

/-- Hoare triple `{P} com_t {Q}` (`main.tex:677`): `P ⊆ wlp (BasicComStep ts t com) Q`,
equivalent to `P ⊆ wlp (LiftedMemStep ts t a) Q` for every action `a` belonging to `com_t`. -/
def HoareTriple [DecidableEq Tid] [DecidableEq VarL]
    (ts : TransitionSystem Tid (Act VarG VarL Val) State)
    (t : Tid) (P : Set ((Tid → VarL → Val) × State)) (c : BasicCom VarG VarL Val)
    (Q : Set ((Tid → VarL → Val) × State)) : Prop :=
  P ⊆ wlp (BasicComStep ts t c) Q

theorem hoareTriple_iff [DecidableEq Tid] [DecidableEq VarL]
    (ts : TransitionSystem Tid (Act VarG VarL Val) State)
    (t : Tid) (P : Set ((Tid → VarL → Val) × State)) (c : BasicCom VarG VarL Val)
    (Q : Set ((Tid → VarL → Val) × State)) :
    HoareTriple ts t P c Q ↔ ∀ st ∈ P, ∀ st', BasicComStep ts t c st st' → st' ∈ Q := by
  simp only [HoareTriple, Set.subset_def, mem_wlp_iff]

theorem hoareTriple_store_val_iff [DecidableEq Tid] [DecidableEq VarL]
    (ts : TransitionSystem Tid (Act VarG VarL Val) State)
    (t : Tid) (P Q : Set ((Tid → VarL → Val) × State)) (x : VarG) (v : Val) :
    HoareTriple ts t P (.store x (.val v)) Q ↔
      P ⊆ wlp (LiftedMemStep ts t (.wr x v)) Q := by
  simp only [HoareTriple, Set.subset_def, mem_wlp_iff, basicComStep_store_iff, Rhs.eval_val]

theorem hoareTriple_fnc_iff [DecidableEq Tid] [DecidableEq VarL]
    (ts : TransitionSystem Tid (Act VarG VarL Val) State)
    (t : Tid) (P Q : Set ((Tid → VarL → Val) × State)) :
    HoareTriple ts t P .fnc Q ↔ P ⊆ wlp (LiftedMemStep ts t .fence) Q := by
  simp only [HoareTriple, Set.subset_def, mem_wlp_iff, basicComStep_fnc_iff]

theorem hoareTriple_load_iff [DecidableEq Tid] [DecidableEq VarL]
    (ts : TransitionSystem Tid (Act VarG VarL Val) State)
    (t : Tid) (P Q : Set ((Tid → VarL → Val) × State)) (r : VarL) (x : VarG) :
    HoareTriple ts t P (.load r x) Q ↔
      ∀ v, P ⊆ wlp (LiftedMemStep ts t (.rd x r v)) Q := by
  simp only [HoareTriple, Set.subset_def, mem_wlp_iff, basicComStep_load_iff]
  constructor
  · intro h v st hP st' hstep; exact h st hP st' ⟨v, hstep⟩
  · rintro h st hP st' ⟨v, hstep⟩; exact h v st hP st' hstep

/-- Sequential proof outline for a single thread: a list of `(pre-assertion, basic command)` pairs
together with the thread's final post-assertion. -/
@[ext]
structure ThreadOutline (Tid : Type u) (VarG : Type v) (VarL : Type w) (Val : Type z)
    (State : Type s) where
  /-- Annotated basic commands `(P_i, com_i)`. -/
  steps : List (Set ((Tid → VarL → Val) × State) × BasicCom VarG VarL Val)
  /-- Final post-assertion after all commands terminate. -/
  post : Set ((Tid → VarL → Val) × State)

namespace ThreadOutline

/-- Assertion at program counter index `i` (`steps[i].1` for `i < steps.length`, else `post`). -/
def preAt (o : ThreadOutline Tid VarG VarL Val State) (i : ℕ) :
    Set ((Tid → VarL → Val) × State) :=
  if h : i < o.steps.length then o.steps[i].1 else o.post

/-- Pre-assertion at the entry of a thread outline (`preAt 0`). -/
def pre (o : ThreadOutline Tid VarG VarL Val State) : Set ((Tid → VarL → Val) × State) :=
  o.preAt 0

/-- All assertions occurring in a thread's proof outline (all step pre-assertions and `post`). -/
def assertions (o : ThreadOutline Tid VarG VarL Val State) :
    Set (Set ((Tid → VarL → Val) × State)) :=
  {R | ∃ i ≤ o.steps.length, R = o.preAt i}

theorem preAt_mem_assertions (o : ThreadOutline Tid VarG VarL Val State) {i : ℕ}
    (hi : i ≤ o.steps.length) : o.preAt i ∈ o.assertions :=
  ⟨i, hi, rfl⟩

/-- Compile a list of annotated basic commands into a sequential `Com`. -/
def stepsToCom :
    List (Set ((Tid → VarL → Val) × State) × BasicCom VarG VarL Val) → Com VarG VarL Val
  | [] => .basic .skip
  | [(_, c)] => .basic c
  | (_, c) :: s :: rest => .seq (.basic c) (stepsToCom (s :: rest))

/-- Underlying sequential command `Com` of a thread proof outline. -/
def toCom (o : ThreadOutline Tid VarG VarL Val State) : Com VarG VarL Val :=
  stepsToCom o.steps

/-- Local correctness of thread `t` in a proof outline (`Definition def:correct`,
`main.tex:682`): `{P} com_t {Q}` holds for every annotated command in `t`. -/
def LocallyCorrect [DecidableEq Tid] [DecidableEq VarL]
    (ts : TransitionSystem Tid (Act VarG VarL Val) State)
    (t : Tid) (o : ThreadOutline Tid VarG VarL Val State) : Prop :=
  ∀ i P c, o.steps[i]? = some (P, c) →
    HoareTriple ts t P c (o.preAt (i + 1))

theorem locallyCorrect_iff [DecidableEq Tid] [DecidableEq VarL]
    (ts : TransitionSystem Tid (Act VarG VarL Val) State)
    (t : Tid) (o : ThreadOutline Tid VarG VarL Val State) :
    o.LocallyCorrect ts t ↔
      ∀ i P c, o.steps[i]? = some (P, c) →
        HoareTriple ts t P c (o.preAt (i + 1)) := Iff.rfl

end ThreadOutline

/-- A concurrent proof outline assigns a sequential `ThreadOutline` to every thread `t ∈ Tid`. -/
abbrev ConcurrentOutline (Tid : Type u) (VarG : Type v) (VarL : Type w) (Val : Type z)
    (State : Type s) :=
  Tid → ThreadOutline Tid VarG VarL Val State

namespace ConcurrentOutline

/-- Underlying concurrent program `Π : Tid → Com` of a concurrent proof outline. -/
def toProg (co : ConcurrentOutline Tid VarG VarL Val State) : Tid → Com VarG VarL Val :=
  fun t ↦ (co t).toCom

/-- Global correctness / interference-freedom (`Definition def:correct`, `main.tex:684`):
for every pair of distinct threads `t ≠ t'`, every assertion `R` in thread `t`'s outline, and
every annotated command `com` with pre-assertion `P` in thread `t'`, `{R ∩ P} com_{t'} {R}`. -/
def GloballyCorrect [DecidableEq Tid] [DecidableEq VarL]
    (ts : TransitionSystem Tid (Act VarG VarL Val) State)
    (co : ConcurrentOutline Tid VarG VarL Val State) : Prop :=
  ∀ t t', t ≠ t' → ∀ R ∈ (co t).assertions, ∀ (i : ℕ) P c,
    (co t').steps[i]? = some (P, c) → HoareTriple ts t' (R ∩ P) c R

theorem globallyCorrect_iff [DecidableEq Tid] [DecidableEq VarL]
    (ts : TransitionSystem Tid (Act VarG VarL Val) State)
    (co : ConcurrentOutline Tid VarG VarL Val State) :
    co.GloballyCorrect ts ↔
      ∀ t t', t ≠ t' → ∀ R ∈ (co t).assertions, ∀ (i : ℕ) P c,
        (co t').steps[i]? = some (P, c) → HoareTriple ts t' (R ∩ P) c R := Iff.rfl

/-- Validity of a concurrent proof outline (`Definition def:correct`, `main.tex:678-685`):
every thread is locally correct and the outline is globally correct. -/
def Valid [DecidableEq Tid] [DecidableEq VarL]
    (ts : TransitionSystem Tid (Act VarG VarL Val) State)
    (co : ConcurrentOutline Tid VarG VarL Val State) : Prop :=
  (∀ t, (co t).LocallyCorrect ts t) ∧ co.GloballyCorrect ts

theorem valid_iff [DecidableEq Tid] [DecidableEq VarL]
    (ts : TransitionSystem Tid (Act VarG VarL Val) State)
    (co : ConcurrentOutline Tid VarG VarL Val State) :
    co.Valid ts ↔ (∀ t, (co t).LocallyCorrect ts t) ∧ co.GloballyCorrect ts := Iff.rfl

end ConcurrentOutline

/-! #### Operational Soundness of Owicki–Gries Proof Outlines -/

/-- Remaining command of thread outline `o` at program counter `(i, pendingSkip)`. -/
private def pcCom (o : ThreadOutline Tid VarG VarL Val State) : ℕ × Bool → Com VarG VarL Val
  | (i, false) => ThreadOutline.stepsToCom (o.steps.drop i)
  | (i, true) => .seq (.basic .skip) (ThreadOutline.stepsToCom (o.steps.drop (i + 1)))

/-- Active assertion of thread outline `o` at program counter `(i, pendingSkip)`. -/
private def pcAssert (o : ThreadOutline Tid VarG VarL Val State) :
    ℕ × Bool → Set ((Tid → VarL → Val) × State)
  | (i, false) => o.preAt i
  | (i, true) => o.preAt (i + 1)

private theorem pcAssert_mem_assertions (o : ThreadOutline Tid VarG VarL Val State)
    {p : ℕ × Bool} (hp : (p.2 = false ∧ p.1 ≤ o.steps.length) ∨
      (p.2 = true ∧ p.1 + 1 ≤ o.steps.length)) :
    pcAssert o p ∈ o.assertions := by
  rcases p with ⟨i, b⟩
  rcases hp with ⟨rfl, hi⟩ | ⟨rfl, hi⟩
  · exact o.preAt_mem_assertions hi
  · exact o.preAt_mem_assertions hi

/-- Helper: a single `CombinedStep` on a basic command `c` induces `BasicComStep ts t c` and
leaves `c' = .basic .skip`. -/
private theorem basicComStep_of_localStep [DecidableEq Tid] [DecidableEq VarL]
    {ts : TransitionSystem Tid (Act VarG VarL Val) State}
    {prog prog' : Tid → Com VarG VarL Val} {lst lst' : Tid → VarL → Val} {σ σ' : State}
    {t : Tid} {a : ActExt VarG VarL Val} {c : BasicCom VarG VarL Val} {c' : Com VarG VarL Val}
    {ls' : VarL → Val}
    (hstep : CombinedStep ts prog lst σ t a prog' lst' σ')
    (hloc : LocalStep (.basic c) (lst t) a c' ls')
    (hlst' : lst' = Function.update lst t ls') :
    c' = .basic .skip ∧ BasicComStep ts t c (lst, σ) (lst', σ') := by
  cases hloc with
  | exp r e =>
    cases hstep with
    | silent _ => exact ⟨rfl, rfl, by simpa [Rhs.eval_expr] using hlst'⟩
  | locVal r v =>
    cases hstep with
    | localAssign _ => exact ⟨rfl, rfl, by simpa [Rhs.eval_val] using hlst'⟩
  | write x e =>
    cases hstep with
    | memory _ hT =>
      refine ⟨rfl, ?_⟩
      rw [basicComStep_store_iff, liftedMemStep_wr_iff]
      exact ⟨hT, by rw [hlst', Function.update_eq_self]⟩
  | read r x v =>
    cases hstep with
    | memory _ hT =>
      refine ⟨rfl, ?_⟩
      rw [basicComStep_load_iff]
      exact ⟨v, (liftedMemStep_rd_iff ..).mpr ⟨hT, hlst'⟩⟩
  | fence =>
    cases hstep with
    | memory _ hT =>
      refine ⟨rfl, ?_⟩
      rw [basicComStep_fnc_iff, liftedMemStep_fence_iff]
      exact ⟨hT, by rw [hlst', Function.update_eq_self]⟩

private theorem not_localStep_skip [DecidableEq VarL]
    {ls ls' : VarL → Val} {a : ActExt VarG VarL Val} {c' : Com VarG VarL Val} :
    ¬ LocalStep (.basic .skip : Com VarG VarL Val) ls a c' ls' := by
  intro h; cases h

/-- Single-step invariant preservation for a valid `ConcurrentOutline`. -/
private theorem validProofOutline_step [DecidableEq Tid] [DecidableEq VarL]
    {ts : TransitionSystem Tid (Act VarG VarL Val) State}
    {co : ConcurrentOutline Tid VarG VarL Val State} (hval : co.Valid ts)
    {pc : Tid → ℕ × Bool}
    (hbound : ∀ t, ((pc t).2 = false ∧ (pc t).1 ≤ (co t).steps.length) ∨
      ((pc t).2 = true ∧ (pc t).1 + 1 ≤ (co t).steps.length))
    {lst lst' : Tid → VarL → Val} {σ σ' : State} {t' : Tid} {a : ActExt VarG VarL Val}
    {prog' : Tid → Com VarG VarL Val}
    (hinv : ∀ t, (lst, σ) ∈ pcAssert (co t) (pc t))
    (hstep : CombinedStep ts (fun t ↦ pcCom (co t) (pc t)) lst σ t' a prog' lst' σ') :
    ∃ pc' : Tid → ℕ × Bool,
      prog' = (fun t ↦ pcCom (co t) (pc' t)) ∧
      (∀ t, ((pc' t).2 = false ∧ (pc' t).1 ≤ (co t).steps.length) ∨
        ((pc' t).2 = true ∧ (pc' t).1 + 1 ≤ (co t).steps.length)) ∧
      (∀ t, (lst', σ') ∈ pcAssert (co t) (pc' t)) := by
  have hpar : ParStep (fun t ↦ pcCom (co t) (pc t)) lst t' a prog' lst' := by
    cases hstep with
    | silent hp => exact hp
    | localAssign hp => exact hp
    | memory hp _ => exact hp
  cases hpar with
  | @par c' ls' hloc =>
    have hpc' := hbound t'
    rcases h_eq : pc t' with ⟨i, b⟩
    rw [h_eq] at hpc' hloc
    cases b with
    | true =>
      have hi1 : i + 1 ≤ (co t').steps.length := by
        rcases hpc' with ⟨h, _⟩ | ⟨_, hi⟩
        · cases h
        · exact hi
      dsimp only [pcCom] at hloc
      cases hloc with
      | seqLeft hsub => exact absurd hsub not_localStep_skip
      | skipSeq =>
        cases hstep with
        | silent _ =>
          refine ⟨Function.update pc t' (i + 1, false), ?_, ?_, ?_⟩
          · funext t
            by_cases ht : t = t'
            · subst ht; simp [pcCom]
            · simp [Function.update_of_ne ht]
          · intro t
            by_cases ht : t = t'
            · subst ht; left; simp [hi1]
            · rw [Function.update_of_ne ht]; exact hbound t
          · intro t
            by_cases ht : t = t'
            · subst ht
              have h0 := hinv t
              rw [h_eq] at h0
              simpa [pcAssert, Function.update_eq_self] using h0
            · rw [Function.update_of_ne ht]
              simpa [Function.update_eq_self] using hinv t
    | false =>
      have hi : i ≤ (co t').steps.length := by
        rcases hpc' with ⟨_, hi⟩ | ⟨h, _⟩
        · exact hi
        · cases h
      dsimp only [pcCom] at hloc
      cases hdrop : (co t').steps.drop i with
      | nil =>
        rw [hdrop] at hloc
        exact absurd hloc not_localStep_skip
      | cons hd tl =>
        have hi_lt : i < (co t').steps.length := by
          by_contra hge
          rw [List.drop_eq_nil_of_le (Nat.le_of_not_lt hge)] at hdrop
          cases hdrop
        have hhd_eq : hd = (co t').steps[i] := by
          have hget := congrArg (fun l ↦ l[0]?) hdrop
          simp [List.getElem?_drop, hi_lt] at hget
          exact hget.symm
        have hP_eq : (co t').preAt i = (co t').steps[i].1 := by
          simp [ThreadOutline.preAt, hi_lt]
        have hP_holds : (lst, σ) ∈ (co t').steps[i].1 := by
          have h0 := hinv t'
          rw [h_eq] at h0
          dsimp only [pcAssert] at h0
          rwa [hP_eq] at h0
        cases tl with
        | nil =>
          have hlen_eq : i + 1 = (co t').steps.length := by
            have h := congrArg List.length hdrop
            simp at h; omega
          rw [hdrop] at hloc
          dsimp only [ThreadOutline.stepsToCom] at hloc
          obtain ⟨rfl, hbstep⟩ := basicComStep_of_localStep hstep hloc rfl
          rw [hhd_eq] at hbstep
          refine ⟨Function.update pc t' (i + 1, false), ?_, ?_, ?_⟩
          · funext t
            by_cases ht : t = t'
            · subst ht
              simp [pcCom, List.drop_eq_nil_of_le (Nat.le_of_eq hlen_eq.symm),
                ThreadOutline.stepsToCom]
            · simp [Function.update_of_ne ht]
          · intro t
            by_cases ht : t = t'
            · subst ht; left; simp [Nat.le_of_eq hlen_eq]
            · rw [Function.update_of_ne ht]; exact hbound t
          · intro t
            by_cases ht : t = t'
            · subst ht
              simp only [Function.update_self, pcAssert]
              exact (hoareTriple_iff ..).mp (hval.1 t i _ _ (List.getElem?_eq_getElem hi_lt))
                _ hP_holds _ hbstep
            · rw [Function.update_of_ne ht]
              exact (hoareTriple_iff ..).mp
                (hval.2 t t' ht _ (pcAssert_mem_assertions (co t) (hbound t)) i _ _
                  (List.getElem?_eq_getElem hi_lt))
                _ ⟨hinv t, hP_holds⟩ _ hbstep
        | cons s rest =>
          rcases hd with ⟨hdP, hdc⟩
          have hi1_lt : i + 1 < (co t').steps.length := by
            have h := congrArg List.length hdrop
            simp at h; omega
          have hdrop_succ : (co t').steps.drop (i + 1) = s :: rest := by
            have h1 := List.drop_add_one_eq_tail_drop (l := (co t').steps) (i := i)
            rw [hdrop] at h1
            exact h1
          rw [hdrop] at hloc
          dsimp only [ThreadOutline.stepsToCom] at hloc
          cases hloc with
          | skipSeq =>
            cases hstep with
            | silent _ =>
              have hc_skip : (co t').steps[i].2 = .skip := (congrArg Prod.snd hhd_eq).symm
              have hbstep : BasicComStep ts t' (co t').steps[i].2 (lst, σ)
                  (Function.update lst t' (lst t'), σ) := by
                rw [hc_skip, basicComStep_skip_iff, Function.update_eq_self]
              refine ⟨Function.update pc t' (i + 1, false), ?_, ?_, ?_⟩
              · funext t
                by_cases ht : t = t'
                · subst ht; simp [pcCom, hdrop_succ]
                · simp [Function.update_of_ne ht]
              · intro t
                by_cases ht : t = t'
                · subst ht; left; simp [Nat.le_of_lt hi1_lt]
                · rw [Function.update_of_ne ht]; exact hbound t
              · intro t
                by_cases ht : t = t'
                · subst ht
                  simp only [Function.update_self, pcAssert]
                  exact (hoareTriple_iff ..).mp (hval.1 t i _ _ (List.getElem?_eq_getElem hi_lt))
                    _ hP_holds _ hbstep
                · rw [Function.update_of_ne ht, Function.update_eq_self]
                  exact hinv t
          | seqLeft hsub =>
            obtain ⟨rfl, hbstep⟩ := basicComStep_of_localStep hstep hsub rfl
            have hc_eq : hdc = (co t').steps[i].2 := congrArg Prod.snd hhd_eq
            rw [hc_eq] at hbstep
            refine ⟨Function.update pc t' (i, true), ?_, ?_, ?_⟩
            · funext t
              by_cases ht : t = t'
              · subst ht; simp [pcCom, hdrop_succ]
              · simp [Function.update_of_ne ht]
            · intro t
              by_cases ht : t = t'
              · subst ht; right; simp [Nat.le_of_lt hi1_lt]
              · rw [Function.update_of_ne ht]; exact hbound t
            · intro t
              by_cases ht : t = t'
              · subst ht
                simp only [Function.update_self, pcAssert]
                exact (hoareTriple_iff ..).mp (hval.1 t i _ _ (List.getElem?_eq_getElem hi_lt))
                  _ hP_holds _ hbstep
              · rw [Function.update_of_ne ht]
                exact (hoareTriple_iff ..).mp
                  (hval.2 t t' ht _ (pcAssert_mem_assertions (co t) (hbound t)) i _ _
                    (List.getElem?_eq_getElem hi_lt))
                  _ ⟨hinv t, hP_holds⟩ _ hbstep

/-- **Operational soundness of Owicki–Gries proof outlines**:
if a concurrent proof outline `co` is valid on `ts`, and an initial combined state `(lst₀, σ₀)`
satisfies every thread's pre-assertion `(co t).pre`, then every terminated execution along
`CombinedSteps` satisfies every thread's post-assertion `(co t).post`. -/
theorem validProofOutline_sound [DecidableEq Tid] [DecidableEq VarL]
    {ts : TransitionSystem Tid (Act VarG VarL Val) State}
    {co : ConcurrentOutline Tid VarG VarL Val State}
    (hval : co.Valid ts)
    {lst₀ lst' : Tid → VarL → Val} {σ₀ σ' : State} {prog' : Tid → Com VarG VarL Val}
    (hpre : ∀ t, (lst₀, σ₀) ∈ (co t).pre)
    (hexec : CombinedSteps ts co.toProg lst₀ σ₀ prog' lst' σ')
    (hterm : ∀ t, prog' t = .basic .skip) :
    ∀ t, (lst', σ') ∈ (co t).post := by
  suffices h : ∀ {prog prog' : Tid → Com VarG VarL Val} {lst lst' : Tid → VarL → Val}
      {σ σ' : State}, CombinedSteps ts prog lst σ prog' lst' σ' →
      ∀ pc : Tid → ℕ × Bool,
        prog = (fun t ↦ pcCom (co t) (pc t)) →
        (∀ t, ((pc t).2 = false ∧ (pc t).1 ≤ (co t).steps.length) ∨
          ((pc t).2 = true ∧ (pc t).1 + 1 ≤ (co t).steps.length)) →
        (∀ t, (lst, σ) ∈ pcAssert (co t) (pc t)) →
        ∃ pc' : Tid → ℕ × Bool,
          prog' = (fun t ↦ pcCom (co t) (pc' t)) ∧
          (∀ t, ((pc' t).2 = false ∧ (pc' t).1 ≤ (co t).steps.length) ∨
            ((pc' t).2 = true ∧ (pc' t).1 + 1 ≤ (co t).steps.length)) ∧
          (∀ t, (lst', σ') ∈ pcAssert (co t) (pc' t)) by
    obtain ⟨pc', hprog', hbound', hinv'⟩ :=
      h hexec (fun _ ↦ (0, false)) (funext fun _ ↦ rfl)
        (fun _ ↦ Or.inl ⟨rfl, Nat.zero_le _⟩) hpre
    intro t
    have hpt := hterm t
    rw [hprog'] at hpt
    dsimp only at hpt
    have hbt := hbound' t
    have hit := hinv' t
    rcases hpc : pc' t with ⟨i, b⟩
    rw [hpc] at hpt hbt hit
    cases b with
    | true => cases hpt
    | false =>
      have hi : i ≤ (co t).steps.length := by
        rcases hbt with ⟨_, hi⟩ | ⟨h, _⟩
        · exact hi
        · cases h
      dsimp only [pcCom] at hpt
      dsimp only [pcAssert] at hit
      cases hdrop : (co t).steps.drop i with
      | nil =>
        have hge : (co t).steps.length ≤ i := List.drop_eq_nil_iff.mp hdrop
        have heq : i = (co t).steps.length := le_antisymm hi hge
        subst heq
        simpa [ThreadOutline.preAt] using hit
      | cons hd tl =>
        cases tl with
        | cons _ _ =>
          rw [hdrop] at hpt
          cases hpt
        | nil =>
          rcases hd with ⟨hdP, hdc⟩
          rw [hdrop] at hpt
          dsimp only [ThreadOutline.stepsToCom] at hpt
          have hc_skip : hdc = .skip := by cases hpt; rfl
          have hi_lt : i < (co t).steps.length := by
            by_contra hge
            rw [List.drop_eq_nil_of_le (Nat.le_of_not_lt hge)] at hdrop
            cases hdrop
          have hlen_eq : i + 1 = (co t).steps.length := by
            have hl := congrArg List.length hdrop
            simp at hl; omega
          have hhd_eq : (hdP, hdc) = (co t).steps[i] := by
            have hget := congrArg (fun l ↦ l[0]?) hdrop
            simp [List.getElem?_drop, hi_lt] at hget
            exact hget.symm
          have hP : (lst', σ') ∈ (co t).steps[i].1 := by
            simpa [ThreadOutline.preAt, hi_lt] using hit
          have hbstep : BasicComStep ts t (co t).steps[i].2 (lst', σ') (lst', σ') := by
            rw [← congrArg Prod.snd hhd_eq, hc_skip, basicComStep_skip_iff]
          have hpost := (hoareTriple_iff ..).mp (hval.1 t i _ _ (List.getElem?_eq_getElem hi_lt))
            _ hP _ hbstep
          simpa [ThreadOutline.preAt, hlen_eq] using hpost
  intro prog prog' lst lst' σ σ' hex
  induction hex with
  | refl => intro pc hprog hbound hinv; exact ⟨pc, hprog, hbound, hinv⟩
  | step hstep _ ih =>
    intro pc hprog hbound hinv
    subst hprog
    obtain ⟨pc₁, hprog₁, hbound₁, hinv₁⟩ := validProofOutline_step hval hbound hinv hstep
    exact ih pc₁ hprog₁ hbound₁ hinv₁

end OwickiGries

/-! ### Figure 10 Proof Outline and Lemma `th:proofoutline` (Section 5) -/

section MPWithFence

variable {Tid : Type u} {VarG : Type v} {VarL : Type w} {Val : Type z} {State : Type s}

/-- Helper: memory-only Hoare triple for `x := v` follows from `wlp (ts.T t (wr x v))`. -/
private theorem hoareTriple_liftMem_store [DecidableEq Tid] [DecidableEq VarL]
    {ts : TransitionSystem Tid (Act VarG VarL Val) State}
    {t : Tid} {x : VarG} {v : Val} {P Q : Set State}
    (h : P ⊆ wlp (ts.T t (.wr x v)) Q) :
    HoareTriple ts t (liftMem P) (.store x (.val v)) (liftMem Q) := by
  rw [hoareTriple_store_val_iff]
  rintro ⟨lst, σ⟩ hP
  rw [mem_wlp_iff]
  rintro ⟨lst', σ'⟩ hstep
  obtain ⟨hT, _⟩ := (liftedMemStep_wr_iff ..).mp hstep
  exact mem_wlp_iff.mp (h hP) σ' hT

/-- Helper: memory-only Hoare triple for `fnc` follows from `wlp (ts.T t .fence)`. -/
private theorem hoareTriple_liftMem_fnc [DecidableEq Tid] [DecidableEq VarL]
    {ts : TransitionSystem Tid (Act VarG VarL Val) State}
    {t : Tid} {P Q : Set State}
    (h : P ⊆ wlp (ts.T t .fence) Q) :
    HoareTriple ts t (liftMem P) .fnc (liftMem Q) := by
  rw [hoareTriple_fnc_iff]
  rintro ⟨lst, σ⟩ hP
  rw [mem_wlp_iff]
  rintro ⟨lst', σ'⟩ hstep
  obtain ⟨hT, _⟩ := (liftedMemStep_fence_iff ..).mp hstep
  exact mem_wlp_iff.mp (h hP) σ' hT

/-- Helper: any β-stable memory assertion `R` is preserved by any load command `r := x`. -/
private theorem hoareTriple_liftMem_load_of_betaStable [DecidableEq Tid] [DecidableEq VarL]
    {ts : TransitionSystem Tid (Act VarG VarL Val) State}
    {vmax : Tid → Act VarG VarL Val → Set State}
    {interf : Tid → Act VarG VarL Val → State → State → Prop}
    (hSV : SatisfiesSharedVars ts vmax interf)
    {t : Tid} {r : VarL} {x : VarG} {P : Set ((Tid → VarL → Val) × State)} {R : Set State}
    (hβ : BetaStable ts vmax R) :
    HoareTriple ts t (liftMem R ∩ P) (.load r x) (liftMem R) := by
  rw [hoareTriple_load_iff]
  rintro v ⟨lst, σ⟩ ⟨hR, _⟩
  rw [mem_wlp_iff]
  rintro ⟨lst', σ'⟩ hstep
  obtain ⟨hT, _⟩ := (liftedMemStep_rd_iff ..).mp hstep
  exact mem_wlp_iff.mp
    (wlp_T_rd_of_betaStable hSV.c3 hSV.sv1 hSV.sv2 hSV.rw2 hSV.rw3 t (Act.isRd_rd x r v) hβ hR)
    σ' hT

/-- **Worked interference triple (`main.tex:743-783`)**:
under `SatisfiesSharedVars`, `{⟨y = v₁⟩[x = v₁]_{t₂} ∩ [x = v₁]_{t₁} ∩ [x = v₁]_{t₂}
∩ [y ≉ v₁]_{t₂}} (y :=_{t₁} v₁) {⟨y = v₁⟩[x = v₁]_{t₂}}`. -/
theorem mpFence_worked_interference
    {ts : TransitionSystem Tid (Act VarG VarL Val) State}
    {vmax : Tid → Act VarG VarL Val → Set State}
    {interf : Tid → Act VarG VarL Val → State → State → Prop}
    (hSV : SatisfiesSharedVars ts vmax interf)
    {t₁ t₂ : Tid} {x y : VarG} {r₁ : VarL} {v₁ : Val} (hxy : x ≠ y) :
    condObs ts vmax t₂ y r₁ v₁ x v₁ ∩
      syncedVal ts vmax t₁ x v₁ ∩ syncedVal ts vmax t₂ x v₁ ∩ impossibleVal ts t₂ y v₁ ⊆
      wlp (ts.T t₁ (.wr y v₁)) (condObs ts vmax t₂ y r₁ v₁ x v₁) := by
  have hsub :
      condObs ts vmax t₂ y r₁ v₁ x v₁ ∩ syncedVal ts vmax t₁ x v₁ ∩
        syncedVal ts vmax t₂ x v₁ ∩ impossibleVal ts t₂ y v₁ ⊆
      syncedVal ts vmax t₂ x v₁ := fun _ h ↦ h.1.2
  have hpres : syncedVal ts vmax t₂ x v₁ ⊆
      wlp (ts.T t₁ (.wr y v₁)) (syncedVal ts vmax t₂ x v₁) :=
    syncedVal_preserved_disjoint_write hSV hxy
  have hread : syncedVal ts vmax t₂ x v₁ ⊆ condObs ts vmax t₂ y r₁ v₁ x v₁ := by
    intro σ hσ
    rw [mem_condObs_iff]
    exact mem_wlp_iff.mp (wlp_T_rd_of_betaStable hSV.c3 hSV.sv1 hSV.sv2 hSV.rw2 hSV.rw3 t₂
      (Act.isRd_rd y r₁ v₁) (betaStable_syncedVal t₂ x v₁) hσ)
  exact hsub.trans (hpres.trans (wlp_anti_mono le_rfl hread))

/-- Figure 10 global initial assertion (`main.tex:692`, with the figure's repeated `[x = 0]_2`
corrected to `[y = 0]_2`): `[x = v₀]_{t₁} ∩ [y = v₀]_{t₁} ∩ [x = v₀]_{t₂} ∩ [y = v₀]_{t₂}`. -/
def mpFenceInitAssert
    (ts : TransitionSystem Tid (Act VarG VarL Val) State)
    (vmax : Tid → Act VarG VarL Val → Set State)
    (t₁ t₂ : Tid) (x y : VarG) (v₀ : Val) : Set ((Tid → VarL → Val) × State) :=
  liftMem (syncedVal ts vmax t₁ x v₀ ∩ syncedVal ts vmax t₁ y v₀ ∩
    syncedVal ts vmax t₂ x v₀ ∩ syncedVal ts vmax t₂ y v₀)

/-- Figure 10 proof outline for Thread 1 (`1: x := v₁; 2: fnc; 3: y := v₁`, `main.tex:695-706`). -/
def mpFenceThread1
    (ts : TransitionSystem Tid (Act VarG VarL Val) State)
    (vmax : Tid → Act VarG VarL Val → Set State)
    (t₁ t₂ : Tid) (x y : VarG) (v₀ v₁ : Val) :
    ThreadOutline Tid VarG VarL Val State where
  steps :=
    [ (liftMem (syncedVal ts vmax t₁ x v₀ ∩ syncedVal ts vmax t₂ x v₀ ∩
        impossibleVal ts t₂ y v₁), .store x (.val v₁)),
      (liftMem (syncedVal ts vmax t₁ x v₁ ∩ impossibleVal ts t₂ y v₁), .fnc),
      (liftMem (syncedVal ts vmax t₁ x v₁ ∩ syncedVal ts vmax t₂ x v₁ ∩
        impossibleVal ts t₂ y v₁), .store y (.val v₁)) ]
  post := Set.univ

/-- Figure 10 proof outline for Thread 2 (`4: r₁ := y; 5: r₂ := x`, `main.tex:710-718`). -/
def mpFenceThread2
    (ts : TransitionSystem Tid (Act VarG VarL Val) State)
    (vmax : Tid → Act VarG VarL Val → Set State)
    (t₂ : Tid) (x y : VarG) (r₁ r₂ : VarL) (v₁ : Val) :
    ThreadOutline Tid VarG VarL Val State where
  steps :=
    [ (liftMem (condObs ts vmax t₂ y r₁ v₁ x v₁), .load r₁ y),
      ({st | st.1 t₂ r₁ ≠ v₁} ∪ liftMem (syncedVal ts vmax t₂ x v₁), .load r₂ x) ]
  post := {st | st.1 t₂ r₁ ≠ v₁ ∨ st.1 t₂ r₂ = v₁}

/-- Trivial empty outline (`skip` with post-assertion `true`) for inactive threads. -/
def idleThreadOutline : ThreadOutline Tid VarG VarL Val State where
  steps := []
  post := Set.univ

/-- Full Figure 10 concurrent proof outline (`fig:exampleproof`, `main.tex:688-728`) for MP with
fence. -/
def mpFenceOutline [DecidableEq Tid]
    (ts : TransitionSystem Tid (Act VarG VarL Val) State)
    (vmax : Tid → Act VarG VarL Val → Set State)
    (t₁ t₂ : Tid) (x y : VarG) (r₁ r₂ : VarL) (v₀ v₁ : Val) :
    ConcurrentOutline Tid VarG VarL Val State :=
  fun t ↦
    if t = t₁ then mpFenceThread1 ts vmax t₁ t₂ x y v₀ v₁
    else if t = t₂ then mpFenceThread2 ts vmax t₂ x y r₁ r₂ v₁
    else idleThreadOutline

/-- Underlying MP-with-fence program (`fig:mp-fence`, `main.tex:299-316`):
Thread `t₁`: `x := v₁; fnc; y := v₁` || Thread `t₂`: `r₁ := y; r₂ := x`. -/
def mpFenceProg [DecidableEq Tid] (t₁ t₂ : Tid) (x y : VarG) (r₁ r₂ : VarL) (v₁ : Val) :
    Tid → Com VarG VarL Val :=
  fun t ↦
    if t = t₁ then
      .seq (.basic (.store x (.val v₁)))
        (.seq (.basic .fnc) (.basic (.store y (.val v₁))))
    else if t = t₂ then
      .seq (.basic (.load r₁ y)) (.basic (.load r₂ x))
    else .basic .skip

theorem mpFenceOutline_toProg [DecidableEq Tid]
    (ts : TransitionSystem Tid (Act VarG VarL Val) State)
    (vmax : Tid → Act VarG VarL Val → Set State)
    (t₁ t₂ : Tid) (x y : VarG) (r₁ r₂ : VarL) (v₀ v₁ : Val) :
    (mpFenceOutline ts vmax t₁ t₂ x y r₁ r₂ v₀ v₁).toProg =
      mpFenceProg t₁ t₂ x y r₁ r₂ v₁ := by
  funext t
  dsimp only [ConcurrentOutline.toProg, mpFenceOutline, mpFenceProg]
  by_cases h1 : t = t₁
  · subst h1; simp [ThreadOutline.toCom, mpFenceThread1, ThreadOutline.stepsToCom]
  · by_cases h2 : t = t₂
    · subst h2; simp [h1, ThreadOutline.toCom, mpFenceThread2, ThreadOutline.stepsToCom]
    · simp [h1, h2, ThreadOutline.toCom, idleThreadOutline, ThreadOutline.stepsToCom]

/-- The Figure 10 global initial assertion implies every thread's entry precondition. -/
theorem mpFenceInitAssert_subset_pre [DecidableEq Tid]
    {ts : TransitionSystem Tid (Act VarG VarL Val) State}
    {vmax : Tid → Act VarG VarL Val → Set State}
    {t₁ t₂ : Tid} {x y : VarG} {r₁ r₂ : VarL} {v₀ v₁ : Val} (hv : v₀ ≠ v₁) (t : Tid) :
    mpFenceInitAssert ts vmax t₁ t₂ x y v₀ ⊆
      (mpFenceOutline ts vmax t₁ t₂ x y r₁ r₂ v₀ v₁ t).pre := by
  rintro ⟨lst, σ⟩ ⟨⟨⟨hx1, _⟩, hx2⟩, hy2⟩
  dsimp only [mpFenceOutline, ThreadOutline.pre]
  by_cases h1 : t = t₁
  · subst h1
    simp only [↓reduceIte, ThreadOutline.preAt, mpFenceThread1]
    have himp : σ ∈ impossibleVal ts t₂ y v₁ :=
      (mem_definiteVal_iff ts t₂ y v₀ σ).mp ((mem_syncedVal_iff ts vmax t₂ y v₀ σ).mp hy2).1
        v₁ hv.symm
    exact ⟨⟨hx1, hx2⟩, himp⟩
  · by_cases h2 : t = t₂
    · subst h2
      simp only [h1, ↓reduceIte, ThreadOutline.preAt, mpFenceThread2]
      have hcond : σ ∈ condObs ts vmax t y r₁ v₁ x v₁ := by
        rw [mem_condObs_iff]
        intro σ' hT
        have himp : σ ∈ impossibleVal ts t y v₁ :=
          (mem_definiteVal_iff ts t y v₀ σ).mp ((mem_syncedVal_iff ts vmax t y v₀ σ).mp hy2).1
            v₁ hv.symm
        exact absurd hT ((mem_impossibleVal_iff ts t y v₁ σ).mp himp r₁ σ')
      exact hcond
    · simp [h1, h2, ThreadOutline.preAt, idleThreadOutline]

/-- **Lemma `th:proofoutline`** (`main.tex:739-741`):
the proof outline in Figure 10 for MP with fence is valid under any transition system satisfying
the `Fences` axiom hierarchy (`Core`, `SharedVars`, and `FNC`). -/
theorem mpFence_proofOutline_valid [DecidableEq Tid] [DecidableEq VarL]
    {ts : TransitionSystem Tid (Act VarG VarL Val) State}
    {vmax : Tid → Act VarG VarL Val → Set State}
    {interf : Tid → Act VarG VarL Val → State → State → Prop}
    (hF : SatisfiesFences ts vmax interf)
    {t₁ t₂ : Tid} {x y : VarG} {r₁ r₂ : VarL} {v₀ v₁ : Val}
    (ht : t₁ ≠ t₂) (hxy : x ≠ y) (hr : r₁ ≠ r₂) (hv : v₀ ≠ v₁) :
    (mpFenceOutline ts vmax t₁ t₂ x y r₁ r₂ v₀ v₁).Valid ts := by
  have hSV : SatisfiesSharedVars ts vmax interf := hF.toSatisfiesSharedVars
  rw [ConcurrentOutline.valid_iff]
  constructor
  · -- Local correctness of every thread
    intro t
    dsimp only [mpFenceOutline]
    by_cases h1 : t = t₁
    · subst h1
      simp only [↓reduceIte, ThreadOutline.locallyCorrect_iff]
      intro i P c hstep
      match i with
      | 0 =>
        simp only [mpFenceThread1, List.getElem?_cons_zero, Option.some.injEq,
          Prod.mk.injEq] at hstep
        rcases hstep with ⟨rfl, rfl⟩
        dsimp only [mpFenceThread1, ThreadOutline.preAt]
        apply hoareTriple_liftMem_store
        rintro σ ⟨⟨hx1, _⟩, hy2⟩
        rw [mem_wlp_iff]
        intro σ' hT
        have hmax1 : σ ∈ maxView vmax t x := ((mem_syncedVal_iff ..).mp hx1).2
        exact ⟨mem_wlp_iff.mp (maxView_write_establishes_syncedVal hSV t x v₁ hmax1) σ' hT,
          mem_wlp_iff.mp (impossibleVal_preserved_disjoint_write hSV hxy.symm hy2) σ' hT⟩
      | 1 =>
        simp only [mpFenceThread1, List.getElem?_cons_succ, List.getElem?_cons_zero,
          Option.some.injEq, Prod.mk.injEq] at hstep
        rcases hstep with ⟨rfl, rfl⟩
        dsimp only [mpFenceThread1, ThreadOutline.preAt]
        apply hoareTriple_liftMem_fnc
        rintro σ ⟨hx1, hy2⟩
        rw [mem_wlp_iff]
        intro σ' hT
        have hx1' : σ' ∈ syncedVal ts vmax t x v₁ :=
          mem_wlp_iff.mp (wlp_T_fence_of_betaStable hF.c3 hF.sv1 hF.sv2 t
            (betaStable_syncedVal t x v₁) hx1) σ' hT
        have hx2' : σ' ∈ syncedVal ts vmax t₂ x v₁ :=
          mem_wlp_iff.mp (syncedVal_fence_transfer hF t t₂ x v₁ hx1) σ' hT
        have hy2' : σ' ∈ impossibleVal ts t₂ y v₁ :=
          mem_wlp_iff.mp (wlp_T_fence_of_betaStable hF.c3 hF.sv1 hF.sv2 t
            (betaStable_impossibleVal t₂ y v₁) hy2) σ' hT
        exact ⟨⟨hx1', hx2'⟩, hy2'⟩
      | 2 =>
        simp only [mpFenceThread1, List.getElem?_cons_succ, List.getElem?_cons_zero,
          Option.some.injEq, Prod.mk.injEq] at hstep
        rcases hstep with ⟨rfl, rfl⟩
        dsimp only [mpFenceThread1, ThreadOutline.preAt]
        rw [hoareTriple_store_val_iff]
        intro _ _; rw [mem_wlp_iff]; intro _ _; trivial
      | _ + 3 => simp [mpFenceThread1] at hstep
    · by_cases h2 : t = t₂
      · subst h2
        simp only [h1, ↓reduceIte, ThreadOutline.locallyCorrect_iff]
        intro i P c hstep
        match i with
        | 0 =>
          simp only [mpFenceThread2, List.getElem?_cons_zero, Option.some.injEq,
            Prod.mk.injEq] at hstep
          rcases hstep with ⟨rfl, rfl⟩
          dsimp only [mpFenceThread2, ThreadOutline.preAt]
          rw [hoareTriple_load_iff]
          rintro v ⟨lst, σ⟩ hcond
          rw [mem_wlp_iff]
          rintro ⟨lst', σ'⟩ hstep'
          obtain ⟨hT, hlst'⟩ := (liftedMemStep_rd_iff ..).mp hstep'
          by_cases hvv : v = v₁
          · subst hvv
            right
            exact (mem_condObs_iff ..).mp hcond σ' hT
          · left
            simp [hlst', hvv]
        | 1 =>
          simp only [mpFenceThread2, List.getElem?_cons_succ, List.getElem?_cons_zero,
            Option.some.injEq, Prod.mk.injEq] at hstep
          rcases hstep with ⟨rfl, rfl⟩
          dsimp only [mpFenceThread2, ThreadOutline.preAt]
          rw [hoareTriple_load_iff]
          rintro v ⟨lst, σ⟩ hP
          rw [mem_wlp_iff]
          rintro ⟨lst', σ'⟩ hstep'
          obtain ⟨hT, hlst'⟩ := (liftedMemStep_rd_iff ..).mp hstep'
          rcases hP with hr1 | hx2
          · left
            rw [Set.mem_ofPred_eq] at hr1
            simp only [hlst', Function.update_self, Function.update_of_ne hr]
            exact hr1
          · right
            have hv_eq : v = v₁ := by
              by_contra hne
              have himp := (mem_definiteVal_iff ts t x v₁ σ).mp
                ((mem_syncedVal_iff ..).mp hx2).1 v hne
              exact (mem_impossibleVal_iff ts t x v σ).mp himp r₂ σ' hT
            simp [hlst', hv_eq]
        | _ + 2 => simp [mpFenceThread2] at hstep
      · simp only [h1, h2, ↓reduceIte, ThreadOutline.locallyCorrect_iff]
        intro _ _ _ hstep
        simp [idleThreadOutline] at hstep
  · -- Global correctness (interference-freedom for all `t ≠ t'`)
    rw [ConcurrentOutline.globallyCorrect_iff]
    intro t t' htt' R hR i P c hstep
    dsimp only [mpFenceOutline] at hR hstep ⊢
    by_cases ht'1 : t' = t₁
    · subst ht'1
      simp only [↓reduceIte] at hstep
      by_cases ht1 : t = t'
      · exact absurd ht1 htt'
      · by_cases ht2 : t = t₂
        · subst ht2
          simp only [ht1, ↓reduceIte] at hR
          rcases hR with ⟨j, hj, rfl⟩
          -- Interference of Thread 1's commands on Thread 2's assertions `j ∈ {0, 1, 2}`.
          match j, i with
          | 0, 0 =>
            simp only [mpFenceThread1, List.getElem?_cons_zero, Option.some.injEq,
              Prod.mk.injEq] at hstep
            rcases hstep with ⟨rfl, rfl⟩
            dsimp only [mpFenceThread2, ThreadOutline.preAt]
            rw [hoareTriple_store_val_iff]
            rintro ⟨lst, σ⟩ ⟨_, ⟨_, hy2⟩⟩
            rw [mem_wlp_iff]
            rintro ⟨lst', σ'⟩ hstep'
            obtain ⟨hT, _⟩ := (liftedMemStep_wr_iff ..).mp hstep'
            have hy2' : σ' ∈ impossibleVal ts t y v₁ :=
              mem_wlp_iff.mp (impossibleVal_preserved_disjoint_write hSV hxy.symm hy2) σ' hT
            exact (mem_condObs_iff ..).mpr fun σ'' hTr ↦
              absurd hTr ((mem_impossibleVal_iff ts t y v₁ σ').mp hy2' r₁ σ'')
          | 0, 1 =>
            simp only [mpFenceThread1, List.getElem?_cons_succ, List.getElem?_cons_zero,
              Option.some.injEq, Prod.mk.injEq] at hstep
            rcases hstep with ⟨rfl, rfl⟩
            dsimp only [mpFenceThread2, ThreadOutline.preAt]
            rw [hoareTriple_fnc_iff]
            rintro ⟨lst, σ⟩ ⟨hR0, _⟩
            rw [mem_wlp_iff]
            rintro ⟨lst', σ'⟩ hstep'
            obtain ⟨hT, _⟩ := (liftedMemStep_fence_iff ..).mp hstep'
            exact mem_wlp_iff.mp (wlp_T_fence_of_betaStable hF.c3 hF.sv1 hF.sv2 t'
              (betaStable_condObs t y r₁ v₁ x v₁) hR0) σ' hT
          | 0, 2 =>
            -- Worked triple `main.tex:743-783`
            simp only [mpFenceThread1, List.getElem?_cons_succ, List.getElem?_cons_zero,
              Option.some.injEq, Prod.mk.injEq] at hstep
            rcases hstep with ⟨rfl, rfl⟩
            dsimp only [mpFenceThread2, ThreadOutline.preAt]
            rw [hoareTriple_store_val_iff]
            rintro ⟨lst, σ⟩ ⟨hR0, ⟨⟨hx1, hx2⟩, hy2⟩⟩
            rw [mem_wlp_iff]
            rintro ⟨lst', σ'⟩ hstep'
            obtain ⟨hT, _⟩ := (liftedMemStep_wr_iff ..).mp hstep'
            exact mem_wlp_iff.mp
              (mpFence_worked_interference hSV hxy ⟨⟨⟨hR0, hx1⟩, hx2⟩, hy2⟩) σ' hT
          | 1, 0 =>
            simp only [mpFenceThread1, List.getElem?_cons_zero, Option.some.injEq,
              Prod.mk.injEq] at hstep
            rcases hstep with ⟨rfl, rfl⟩
            dsimp only [mpFenceThread2, ThreadOutline.preAt]
            rw [hoareTriple_store_val_iff]
            rintro ⟨lst, σ⟩ ⟨hR1, ⟨⟨_, hx2_0⟩, _⟩⟩
            rw [mem_wlp_iff]
            rintro ⟨lst', σ'⟩ hstep'
            obtain ⟨_, hlst'⟩ := (liftedMemStep_wr_iff ..).mp hstep'
            rcases hR1 with hr1 | hx2_1
            · left; simpa [hlst'] using hr1
            · exfalso
              exact hv (eq_of_mem_definiteVal_inter hSV
                ((mem_syncedVal_iff ..).mp hx2_0).1 ((mem_syncedVal_iff ..).mp hx2_1).1)
          | 1, 1 =>
            simp only [mpFenceThread1, List.getElem?_cons_succ, List.getElem?_cons_zero,
              Option.some.injEq, Prod.mk.injEq] at hstep
            rcases hstep with ⟨rfl, rfl⟩
            dsimp only [mpFenceThread2, ThreadOutline.preAt]
            rw [hoareTriple_fnc_iff]
            rintro ⟨lst, σ⟩ ⟨hR1, _⟩
            rw [mem_wlp_iff]
            rintro ⟨lst', σ'⟩ hstep'
            obtain ⟨hT, hlst'⟩ := (liftedMemStep_fence_iff ..).mp hstep'
            rcases hR1 with hr1 | hx2_1
            · left; simpa [hlst'] using hr1
            · right
              exact mem_wlp_iff.mp (wlp_T_fence_of_betaStable hF.c3 hF.sv1 hF.sv2 t'
                (betaStable_syncedVal t x v₁) hx2_1) σ' hT
          | 1, 2 =>
            simp only [mpFenceThread1, List.getElem?_cons_succ, List.getElem?_cons_zero,
              Option.some.injEq, Prod.mk.injEq] at hstep
            rcases hstep with ⟨rfl, rfl⟩
            dsimp only [mpFenceThread2, ThreadOutline.preAt]
            rw [hoareTriple_store_val_iff]
            rintro ⟨lst, σ⟩ ⟨hR1, _⟩
            rw [mem_wlp_iff]
            rintro ⟨lst', σ'⟩ hstep'
            obtain ⟨hT, hlst'⟩ := (liftedMemStep_wr_iff ..).mp hstep'
            rcases hR1 with hr1 | hx2_1
            · left; simpa [hlst'] using hr1
            · right
              exact mem_wlp_iff.mp (syncedVal_preserved_disjoint_write hSV hxy hx2_1) σ' hT
          | 2, 0 =>
            simp only [mpFenceThread1, List.getElem?_cons_zero, Option.some.injEq,
              Prod.mk.injEq] at hstep
            rcases hstep with ⟨rfl, rfl⟩
            dsimp only [mpFenceThread2, ThreadOutline.preAt]
            rw [hoareTriple_store_val_iff]
            rintro ⟨lst, σ⟩ ⟨hR2, _⟩; rw [mem_wlp_iff]; rintro ⟨lst', σ'⟩ hstep'
            obtain ⟨_, hlst'⟩ := (liftedMemStep_wr_iff ..).mp hstep'
            simpa [hlst'] using hR2
          | 2, 1 =>
            simp only [mpFenceThread1, List.getElem?_cons_succ, List.getElem?_cons_zero,
              Option.some.injEq, Prod.mk.injEq] at hstep
            rcases hstep with ⟨rfl, rfl⟩
            dsimp only [mpFenceThread2, ThreadOutline.preAt]
            rw [hoareTriple_fnc_iff]
            rintro ⟨lst, σ⟩ ⟨hR2, _⟩; rw [mem_wlp_iff]; rintro ⟨lst', σ'⟩ hstep'
            obtain ⟨_, hlst'⟩ := (liftedMemStep_fence_iff ..).mp hstep'
            simpa [hlst'] using hR2
          | 2, 2 =>
            simp only [mpFenceThread1, List.getElem?_cons_succ, List.getElem?_cons_zero,
              Option.some.injEq, Prod.mk.injEq] at hstep
            rcases hstep with ⟨rfl, rfl⟩
            dsimp only [mpFenceThread2, ThreadOutline.preAt]
            rw [hoareTriple_store_val_iff]
            rintro ⟨lst, σ⟩ ⟨hR2, _⟩; rw [mem_wlp_iff]; rintro ⟨lst', σ'⟩ hstep'
            obtain ⟨_, hlst'⟩ := (liftedMemStep_wr_iff ..).mp hstep'
            simpa [hlst'] using hR2
          | _ + 3, _ => exact absurd hj (by simp [mpFenceThread2])
          | _, _ + 3 => simp [mpFenceThread1] at hstep
        · -- `t` is an idle thread (`assertions = {Set.univ}`)
          simp only [ht1, ht2, ↓reduceIte] at hR
          rcases hR with ⟨j, hj, rfl⟩
          have hj0 : j = 0 := Nat.eq_zero_of_le_zero hj
          subst hj0
          rw [hoareTriple_iff]; intro _ _ _ _; trivial
    · by_cases ht'2 : t' = t₂
      · subst ht'2
        simp only [ht'1, ↓reduceIte] at hstep
        by_cases ht1 : t = t₁
        · subst ht1
          simp only [↓reduceIte] at hR
          rcases hR with ⟨j, hj, rfl⟩
          -- Interference of Thread 2's read commands on Thread 1's β-stable assertions.
          have hβ : ∃ R₀ : Set State,
              (mpFenceThread1 ts vmax t t' x y v₀ v₁).preAt j = liftMem R₀ ∧
              BetaStable ts vmax R₀ := by
            match j with
            | 0 =>
              refine ⟨_, rfl, betaStable_inter
                (betaStable_inter (betaStable_syncedVal t x v₀) (betaStable_syncedVal t' x v₀))
                (betaStable_impossibleVal t' y v₁)⟩
            | 1 =>
              refine ⟨_, rfl, betaStable_inter (betaStable_syncedVal t x v₁)
                (betaStable_impossibleVal t' y v₁)⟩
            | 2 =>
              refine ⟨_, rfl, betaStable_inter
                (betaStable_inter (betaStable_syncedVal t x v₁) (betaStable_syncedVal t' x v₁))
                (betaStable_impossibleVal t' y v₁)⟩
            | 3 => exact ⟨Set.univ, rfl, betaStable_univ⟩
            | _ + 4 => exact absurd hj (by simp [mpFenceThread1])
          obtain ⟨R₀, hEqR, hβ₀⟩ := hβ
          rw [hEqR]
          match i with
          | 0 =>
            simp only [mpFenceThread2, List.getElem?_cons_zero, Option.some.injEq,
              Prod.mk.injEq] at hstep
            rcases hstep with ⟨rfl, rfl⟩
            exact hoareTriple_liftMem_load_of_betaStable hSV hβ₀
          | 1 =>
            simp only [mpFenceThread2, List.getElem?_cons_succ, List.getElem?_cons_zero,
              Option.some.injEq, Prod.mk.injEq] at hstep
            rcases hstep with ⟨rfl, rfl⟩
            exact hoareTriple_liftMem_load_of_betaStable hSV hβ₀
          | _ + 2 => simp [mpFenceThread2] at hstep
        · by_cases ht2 : t = t'
          · exact absurd ht2 htt'
          · simp only [ht1, ht2, ↓reduceIte] at hR
            rcases hR with ⟨j, hj, rfl⟩
            have hj0 : j = 0 := Nat.eq_zero_of_le_zero hj
            subst hj0
            rw [hoareTriple_iff]; intro _ _ _ _; trivial
      · simp only [ht'1, ht'2, ↓reduceIte] at hstep
        simp [idleThreadOutline] at hstep

end MPWithFence

/-! ### End-to-End Correctness on PPSO and PSO, Plus MP Without Fence Weak Outcome -/

section EndToEndPSO

variable {Tid : Type u} {VarG : Type v} {VarL : Type w} {Val : Type z}

/-- Every initial state of well-formed Prophetic PSO (`tsPPWf`) satisfies `[x = 0]_t` for all
threads `t` and global variables `x`. -/
theorem ppInit_mem_syncedVal [DecidableEq Tid] [DecidableEq VarG] [Zero Val]
    {σ₀ : PPWfState Tid VarG Val}
    (hinit : σ₀ ∈ (tsPPWf Tid VarG VarL Val).init) (t : Tid) (x : VarG) :
    σ₀ ∈ syncedVal (tsPPWf Tid VarG VarL Val) vmaxPPWf t x 0 := by
  have hpp := (tsPPWf_init_iff (Tid := Tid) (VarG := VarG) (VarL := VarL) (Val := Val)).mp hinit
  obtain ⟨hs0, hwb0⟩ := mem_ppInit_iff.mp hpp
  rw [mem_syncedVal_iff]
  refine ⟨?_, ?_⟩
  · rw [mem_definiteVal_iff]
    intro v hv
    rw [mem_impossibleVal_iff]
    intro r σ' hT
    have hT' := (tsPPWf_T_iff (Tid := Tid) (VarG := VarG) (VarL := VarL) (Val := Val)).mp hT
    obtain ⟨σ₁, hfl, hact⟩ := (tsPP_T_iff (Tid := Tid) (VarG := VarG) (VarL := VarL)
      (Val := Val)).mp hT'
    have hσ₁ : σ₁ = σ₀.val := by
      clear hact
      rw [flPP_iff] at hfl
      induction hfl with
      | refl => rfl
      | tail _ hs ih =>
        subst ih
        obtain ⟨t', hflush⟩ := hs
        cases hflush with
        | @flush x' _ _ _ hwb _ => rw [hwb0 t' x'] at hwb; cases hwb
    subst hσ₁
    generalize hs' : σ'.val = s' at hact
    cases hact with
    | read hread =>
      rw [ppVal_of_nil (hwb0 t x), hs0 x] at hread
      exact hv hread
  · rw [mem_maxView_iff]
    intro a ha
    rw [mem_vmaxPPWf_iff]
    cases a with
    | fence => rw [vmaxPP_fence]; trivial
    | rd y _ _ =>
      rw [vmaxPP_rd, mem_maxTS_iff]
      exact Or.inr fun t' ↦ hwb0 t' y
    | wr y _ =>
      rw [vmaxPP_wr, mem_maxTS_iff]
      exact Or.inr fun t' ↦ hwb0 t' y

/-- The Figure 10 proof outline is valid on well-formed Prophetic PSO (`tsPPWf`). -/
theorem mpFence_valid_on_ppso [DecidableEq Tid] [DecidableEq VarG] [DecidableEq VarL] [Zero Val]
    [Nonempty VarL] {t₁ t₂ : Tid} {x y : VarG} {r₁ r₂ : VarL} {v₁ : Val}
    (ht : t₁ ≠ t₂) (hxy : x ≠ y) (hr : r₁ ≠ r₂) (hv : (0 : Val) ≠ v₁) :
    (mpFenceOutline (tsPPWf Tid VarG VarL Val) vmaxPPWf t₁ t₂ x y r₁ r₂ 0 v₁).Valid
      (tsPPWf Tid VarG VarL Val) :=
  mpFence_proofOutline_valid ppso_satisfies_fences ht hxy hr hv

/-- **End-to-end correctness of MP with fence on Prophetic PSO (`tsPPWf`)**:
starting from any initial `tsPPWf` state, every terminated execution of `mpFenceProg` satisfies
`r₁ = v₁ → r₂ = v₁`. -/
theorem mpFence_correct_on_ppso [DecidableEq Tid] [DecidableEq VarG] [DecidableEq VarL] [Zero Val]
    {t₁ t₂ : Tid} {x y : VarG} {r₁ r₂ : VarL} {v₁ : Val}
    (ht : t₁ ≠ t₂) (hxy : x ≠ y) (hr : r₁ ≠ r₂) (hv : (0 : Val) ≠ v₁)
    {lst₀ lst' : Tid → VarL → Val} {σ₀ σ' : PPWfState Tid VarG Val}
    {prog' : Tid → Com VarG VarL Val}
    (hinit : σ₀ ∈ (tsPPWf Tid VarG VarL Val).init)
    (hexec : CombinedSteps (tsPPWf Tid VarG VarL Val)
      (mpFenceProg t₁ t₂ x y r₁ r₂ v₁) lst₀ σ₀ prog' lst' σ')
    (hterm : ∀ t, prog' t = .basic .skip) :
    lst' t₂ r₁ = v₁ → lst' t₂ r₂ = v₁ := by
  have : Nonempty VarL := ⟨r₁⟩
  have hval := mpFence_valid_on_ppso (Tid := Tid) (VarG := VarG) (VarL := VarL) (Val := Val)
    ht hxy hr hv
  have hinitA : (lst₀, σ₀) ∈ mpFenceInitAssert (tsPPWf Tid VarG VarL Val) vmaxPPWf t₁ t₂ x y 0 :=
    ⟨⟨⟨ppInit_mem_syncedVal hinit t₁ x, ppInit_mem_syncedVal hinit t₁ y⟩,
      ppInit_mem_syncedVal hinit t₂ x⟩, ppInit_mem_syncedVal hinit t₂ y⟩
  have hpre : ∀ t, (lst₀, σ₀) ∈
      (mpFenceOutline (tsPPWf Tid VarG VarL Val) vmaxPPWf t₁ t₂ x y r₁ r₂ 0 v₁ t).pre :=
    fun t ↦ mpFenceInitAssert_subset_pre hv t hinitA
  rw [← mpFenceOutline_toProg (tsPPWf Tid VarG VarL Val) vmaxPPWf t₁ t₂ x y r₁ r₂ 0 v₁] at hexec
  have hpost := validProofOutline_sound hval hpre hexec hterm t₂
  simp only [mpFenceOutline, ht.symm, ↓reduceIte, mpFenceThread2, Set.mem_ofPred_eq] at hpost
  intro hr1
  rcases hpost with hne | hr2
  · exact absurd hr1 hne
  · exact hr2

/-- **End-to-end correctness of MP with fence on architectural PSO (`tsPSO`)** (`fig:mp-fence`,
`main.tex:302-316, 332`): transferring via trace/multi-step equivalence (`pso_mtr_to_ppWf_mtr`),
every terminated execution of `mpFenceProg` from any initial `tsPSO` state satisfies
`r₁ = v₁ → r₂ = v₁`. -/
theorem mpFence_correct_on_pso [DecidableEq Tid] [DecidableEq VarG] [DecidableEq VarL] [Zero Val]
    {t₁ t₂ : Tid} {x y : VarG} {r₁ r₂ : VarL} {v₁ : Val}
    (ht : t₁ ≠ t₂) (hxy : x ≠ y) (hr : r₁ ≠ r₂) (hv : (0 : Val) ≠ v₁)
    {lst₀ lst' : Tid → VarL → Val} {σ₀ σ' : PSOState Tid VarG Val}
    {prog' : Tid → Com VarG VarL Val}
    (hinit : σ₀ ∈ (tsPSO Tid VarG VarL Val).init)
    (hexec : CombinedSteps (tsPSO Tid VarG VarL Val)
      (mpFenceProg t₁ t₂ x y r₁ r₂ v₁) lst₀ σ₀ prog' lst' σ')
    (hterm : ∀ t, prog' t = .basic .skip) :
    lst' t₂ r₁ = v₁ → lst' t₂ r₂ = v₁ := by
  obtain ⟨μs, hpt, hmtr⟩ := combinedSteps_iff_progTrace_and_mtr.mp hexec
  obtain ⟨τ₀, hτ₀, τ', hmtr'⟩ := pso_mtr_to_ppWf_mtr hinit hmtr
  have hexec_pp : CombinedSteps (tsPPWf Tid VarG VarL Val)
      (mpFenceProg t₁ t₂ x y r₁ r₂ v₁) lst₀ τ₀ prog' lst' τ' :=
    combinedSteps_iff_progTrace_and_mtr.mpr ⟨μs, hpt, hmtr'⟩
  exact mpFence_correct_on_ppso ht hxy hr hv hτ₀ hexec_pp hterm

/-- Underlying MP-without-fence program (`fig:mp`, `main.tex:276-296`):
Thread `t₁`: `x := v₁; y := v₁` || Thread `t₂`: `r₁ := y; r₂ := x`. -/
def mpNoFenceProg [DecidableEq Tid] (t₁ t₂ : Tid) (x y : VarG) (r₁ r₂ : VarL) (v₁ : Val) :
    Tid → Com VarG VarL Val :=
  fun t ↦
    if t = t₁ then .seq (.basic (.store x (.val v₁))) (.basic (.store y (.val v₁)))
    else if t = t₂ then .seq (.basic (.load r₁ y)) (.basic (.load r₂ x))
    else .basic .skip

/-- **Weak outcome of MP without fence on PSO** (`fig:mp`, `main.tex:328-331`):
starting from the initial PSO state, `mpNoFenceProg` admits a terminated execution ending with
`r₁ = v₁ ∧ r₂ = 0`. -/
theorem mpNoFence_weak_outcome_on_pso [DecidableEq Tid] [DecidableEq VarG] [DecidableEq VarL]
    [Zero Val] {t₁ t₂ : Tid} {x y : VarG} {r₁ r₂ : VarL} {v₁ : Val}
    (ht : t₁ ≠ t₂) (hxy : x ≠ y) (hr : r₁ ≠ r₂) (lst₀ : Tid → VarL → Val) :
    ∃ σ₀ ∈ (tsPSO Tid VarG VarL Val).init, ∃ prog' lst' σ',
      CombinedSteps (tsPSO Tid VarG VarL Val)
        (mpNoFenceProg t₁ t₂ x y r₁ r₂ v₁) lst₀ σ₀ prog' lst' σ' ∧
      (∀ t, prog' t = .basic .skip) ∧
      lst' t₂ r₁ = v₁ ∧ lst' t₂ r₂ = 0 := by
  let σ₀ : PSOState Tid VarG Val := ⟨fun _ ↦ 0, fun _ _ ↦ []⟩
  have hinit : σ₀ ∈ (tsPSO Tid VarG VarL Val).init := by
    rw [tsPSO_init_eq, mem_psoInit_iff]; exact ⟨fun _ ↦ rfl, fun _ _ ↦ rfl⟩
  let σ₁ : PSOState Tid VarG Val := ⟨σ₀.s, updateBuf σ₀.wb t₁ x [v₁]⟩
  let σ₂ : PSOState Tid VarG Val := ⟨σ₁.s, updateBuf σ₁.wb t₁ y [v₁]⟩
  let σ₃ : PSOState Tid VarG Val := ⟨Function.update σ₂.s y v₁, updateBuf σ₂.wb t₁ y []⟩
  have hT1 : (tsPSO Tid VarG VarL Val).T t₁ (.wr x v₁) σ₀ σ₁ :=
    (tsPSO_T_iff (Tid := Tid) (VarG := VarG) (VarL := VarL) (Val := Val)).mpr
      ⟨σ₀, flPSO_refl σ₀, PSOActStep.write⟩
  have hT2 : (tsPSO Tid VarG VarL Val).T t₁ (.wr y v₁) σ₁ σ₂ := by
    refine (tsPSO_T_iff (Tid := Tid) (VarG := VarG) (VarL := VarL) (Val := Val)).mpr
      ⟨σ₁, flPSO_refl σ₁, ?_⟩
    have hwb_ty : σ₁.wb t₁ y = [] := by simp [σ₁, σ₀, updateBuf_of_ne _ _ (Or.inr hxy.symm)]
    have hupd : (⟨σ₁.s, updateBuf σ₁.wb t₁ y (σ₁.wb t₁ y ++ [v₁])⟩ :
        PSOState Tid VarG Val) = σ₂ := by
      simp [σ₂, hwb_ty]
    exact hupd ▸ PSOActStep.write
  have hfl_y : PSOFlushStep σ₂ t₁ σ₃ :=
    PSOFlushStep.flush (x := y) (v := v₁) (w := []) (by simp [σ₂])
  have hT3 : (tsPSO Tid VarG VarL Val).T t₂ (.rd y r₁ v₁) σ₂ σ₃ := by
    refine (tsPSO_T_iff (Tid := Tid) (VarG := VarG) (VarL := VarL) (Val := Val)).mpr
      ⟨σ₃, flPSO_single hfl_y, PSOActStep.read ?_⟩
    have hwb_t2y : σ₃.wb t₂ y = [] := by
      simp [σ₃, σ₂, σ₁, σ₀, updateBuf_of_ne _ _ (Or.inl ht.symm)]
    rw [psoVal_of_nil hwb_t2y]
    simp [σ₃]
  have hT4 : (tsPSO Tid VarG VarL Val).T t₂ (.rd x r₂ 0) σ₃ σ₃ := by
    refine (tsPSO_T_iff (Tid := Tid) (VarG := VarG) (VarL := VarL) (Val := Val)).mpr
      ⟨σ₃, flPSO_refl σ₃, PSOActStep.read ?_⟩
    have hwb_t2x : σ₃.wb t₂ x = [] := by
      simp [σ₃, σ₂, σ₁, σ₀, updateBuf_of_ne _ _ (Or.inl ht.symm)]
    rw [psoVal_of_nil hwb_t2x]
    simp [σ₃, σ₂, σ₁, σ₀, Function.update_of_ne hxy]
  let p0 := mpNoFenceProg t₁ t₂ x y r₁ r₂ v₁
  let p1 := Function.update p0 t₁ (.seq (.basic .skip) (.basic (.store y (.val v₁))))
  let p2 := Function.update p1 t₁ (.basic (.store y (.val v₁)))
  let p3 := Function.update p2 t₁ (.basic .skip)
  let p4 := Function.update p3 t₂ (.seq (.basic .skip) (.basic (.load r₂ x)))
  let p5 := Function.update p4 t₂ (.basic (.load r₂ x))
  let p6 := Function.update p5 t₂ (.basic .skip)
  let l1 := Function.update lst₀ t₂ (Function.update (lst₀ t₂) r₁ v₁)
  let l2 := Function.update l1 t₂ (Function.update (l1 t₂) r₂ 0)
  have hp0_t1 : p0 t₁ = .seq (.basic (.store x (.val v₁))) (.basic (.store y (.val v₁))) := by
    simp [p0, mpNoFenceProg]
  have hs1 : CombinedStep (tsPSO Tid VarG VarL Val) p0 lst₀ σ₀ t₁ (.mem (.wr x v₁)) p1 lst₀ σ₁ := by
    have hloc : LocalStep (p0 t₁) (lst₀ t₁) (.mem (.wr x v₁))
        (.seq (.basic .skip) (.basic (.store y (.val v₁)))) (lst₀ t₁) := by
      rw [hp0_t1]
      exact .seqLeft (by simpa [Rhs.eval_val] using LocalStep.write x (.val v₁) (lst₀ t₁))
    have hpar : ParStep p0 lst₀ t₁ (.mem (.wr x v₁)) p1 lst₀ := by
      simpa [p1, Function.update_eq_self] using ParStep.par hloc
    exact .memory hpar hT1
  have hs2 : CombinedStep (tsPSO Tid VarG VarL Val) p1 lst₀ σ₁ t₁ .tau p2 lst₀ σ₁ := by
    have hloc : LocalStep (p1 t₁) (lst₀ t₁) .tau (.basic (.store y (.val v₁))) (lst₀ t₁) := by
      simp only [p1, Function.update_self]; exact .skipSeq _ _
    have hpar : ParStep p1 lst₀ t₁ .tau p2 lst₀ := by
      simpa [p2, Function.update_eq_self] using ParStep.par hloc
    exact .silent hpar
  have hs3 : CombinedStep (tsPSO Tid VarG VarL Val) p2 lst₀ σ₁ t₁ (.mem (.wr y v₁)) p3 lst₀ σ₂ := by
    have hloc : LocalStep (p2 t₁) (lst₀ t₁) (.mem (.wr y v₁)) (.basic .skip) (lst₀ t₁) := by
      simp only [p2, Function.update_self]
      simpa [Rhs.eval_val] using LocalStep.write y (.val v₁) (lst₀ t₁)
    have hpar : ParStep p2 lst₀ t₁ (.mem (.wr y v₁)) p3 lst₀ := by
      simpa [p3, Function.update_eq_self] using ParStep.par hloc
    exact .memory hpar hT2
  have hp3_t2 : p3 t₂ = .seq (.basic (.load r₁ y)) (.basic (.load r₂ x)) := by
    simp [p3, p2, p1, p0, mpNoFenceProg, ht.symm]
  have hs4 : CombinedStep (tsPSO Tid VarG VarL Val) p3 lst₀ σ₂ t₂ (.mem (.rd y r₁ v₁))
      p4 l1 σ₃ := by
    have hloc : LocalStep (p3 t₂) (lst₀ t₂) (.mem (.rd y r₁ v₁))
        (.seq (.basic .skip) (.basic (.load r₂ x))) (Function.update (lst₀ t₂) r₁ v₁) := by
      rw [hp3_t2]; exact .seqLeft (.read r₁ y v₁ (lst₀ t₂))
    exact .memory (ParStep.par hloc) hT3
  have hs5 : CombinedStep (tsPSO Tid VarG VarL Val) p4 l1 σ₃ t₂ .tau p5 l1 σ₃ := by
    have hloc : LocalStep (p4 t₂) (l1 t₂) .tau (.basic (.load r₂ x)) (l1 t₂) := by
      simp only [p4, Function.update_self]; exact .skipSeq _ _
    have hpar : ParStep p4 l1 t₂ .tau p5 l1 := by
      simpa [p5, Function.update_eq_self] using ParStep.par hloc
    exact .silent hpar
  have hs6 : CombinedStep (tsPSO Tid VarG VarL Val) p5 l1 σ₃ t₂ (.mem (.rd x r₂ 0)) p6 l2 σ₃ := by
    have hloc : LocalStep (p5 t₂) (l1 t₂) (.mem (.rd x r₂ 0))
        (.basic .skip) (Function.update (l1 t₂) r₂ 0) := by
      simp only [p5, Function.update_self]; exact .read r₂ x 0 (l1 t₂)
    exact .memory (ParStep.par hloc) hT4
  refine ⟨σ₀, hinit, p6, l2, σ₃,
    .step hs1 (.step hs2 (.step hs3 (.step hs4 (.step hs5 (.step hs6 (.refl _ _ _)))))),
    ?_, ?_, ?_⟩
  · intro t
    by_cases h2 : t = t₂
    · subst h2; simp [p6]
    · by_cases h1 : t = t₁
      · subst h1; simp [p6, p5, p4, p3, ht]
      · simp [p6, p5, p4, p3, p2, p1, p0, mpNoFenceProg, h1, h2]
  · simp [l2, l1, Function.update_of_ne hr]
  · simp [l2]

end EndToEndPSO

/-! ### Concrete Non-Degenerate Joint Non-Vacuity Witnesses -/

section NonVacuity

/-- Unconditional non-degenerate joint non-vacuity witness for the `SatisfiesFences` hierarchy
and Theorem `th:psoaxioms` on `Tid = Fin 2`, `VarG = Fin 2`, `VarL = Fin 2`, `Val = ℤ`. -/
theorem nonvacuity_fences_ppso :
    ∃ (σ₀ : PPWfState (Fin 2) (Fin 2) ℤ),
      σ₀ ∈ (tsPPWf (Fin 2) (Fin 2) (Fin 2) ℤ).init ∧
      TraceEquiv (tsPSO (Fin 2) (Fin 2) (Fin 2) ℤ) (tsPPWf (Fin 2) (Fin 2) (Fin 2) ℤ) ∧
      SatisfiesFences (tsPPWf (Fin 2) (Fin 2) (Fin 2) ℤ) vmaxPPWf interfPPWf ∧
      ¬ SatisfiesMP (tsPPWf (Fin 2) (Fin 2) (Fin 2) ℤ) vmaxPPWf
          (fun a b ↦ a = .wr 1 1 ∧ b = .rd 1 0 1) := by
  let σ₀_raw : PPState (Fin 2) (Fin 2) ℤ := ⟨fun _ ↦ 0, fun _ _ ↦ []⟩
  have hinit_raw : σ₀_raw ∈ PPInit := mem_ppInit_iff.mpr ⟨fun _ ↦ rfl, fun _ _ ↦ rfl⟩
  let σ₀ : PPWfState (Fin 2) (Fin 2) ℤ := ⟨σ₀_raw, ppWellFormed_of_ppInit hinit_raw⟩
  refine ⟨σ₀, (tsPPWf_init_iff (Tid := Fin 2) (VarG := Fin 2) (VarL := Fin 2)
    (Val := ℤ)).mpr hinit_raw, traceEquiv_pso_ppWf, ppso_satisfies_fences, ?_⟩
  exact ppso_not_satisfies_msgPassing (t := (0 : Fin 2)) (t' := (1 : Fin 2))
    (x := (0 : Fin 2)) (y := (1 : Fin 2)) (r := (0 : Fin 2)) (v := (1 : ℤ)) (v₀ := (0 : ℤ))
    (by decide) (by decide) (by decide) ⟨rfl, rfl⟩

/-- Unconditional non-degenerate joint non-vacuity witness for Lemma `th:proofoutline`
(`mpFence_proofOutline_valid`) and end-to-end MP-with-fence execution on `tsPPWf` with
`Tid = Fin 2`, `VarG = Fin 2`, `VarL = Fin 2`, `Val = ℤ` reaching `r₁ = 1 ∧ r₂ = 1`. -/
theorem nonvacuity_mpFence_ppso :
    (mpFenceOutline (tsPPWf (Fin 2) (Fin 2) (Fin 2) ℤ) vmaxPPWf 0 1 0 1 0 1 0 1).Valid
      (tsPPWf (Fin 2) (Fin 2) (Fin 2) ℤ) ∧
    ∃ σ₀ ∈ (tsPSO (Fin 2) (Fin 2) (Fin 2) ℤ).init, ∃ prog' lst' σ',
      CombinedSteps (tsPSO (Fin 2) (Fin 2) (Fin 2) ℤ)
        (mpFenceProg (0 : Fin 2) 1 0 1 0 1 (1 : ℤ)) (fun _ _ ↦ 0) σ₀ prog' lst' σ' ∧
      (∀ t, prog' t = .basic .skip) ∧ lst' 1 0 = 1 ∧ lst' 1 1 = 1 := by
  refine ⟨mpFence_valid_on_ppso (by decide) (by decide) (by decide) (by decide), ?_⟩
  let σ₀ : PSOState (Fin 2) (Fin 2) ℤ := ⟨fun _ ↦ 0, fun _ _ ↦ []⟩
  have hinit : σ₀ ∈ (tsPSO (Fin 2) (Fin 2) (Fin 2) ℤ).init := by
    rw [tsPSO_init_eq, mem_psoInit_iff]; exact ⟨fun _ ↦ rfl, fun _ _ ↦ rfl⟩
  let σ₁ : PSOState (Fin 2) (Fin 2) ℤ := ⟨σ₀.s, updateBuf σ₀.wb 0 0 [1]⟩
  let σ₂ : PSOState (Fin 2) (Fin 2) ℤ := ⟨Function.update σ₁.s 0 1, updateBuf σ₁.wb 0 0 []⟩
  let σ₃ : PSOState (Fin 2) (Fin 2) ℤ := ⟨σ₂.s, updateBuf σ₂.wb 0 1 [1]⟩
  let σ₄ : PSOState (Fin 2) (Fin 2) ℤ := ⟨Function.update σ₃.s 1 1, updateBuf σ₃.wb 0 1 []⟩
  have hT1 : (tsPSO (Fin 2) (Fin 2) (Fin 2) ℤ).T 0 (.wr 0 1) σ₀ σ₁ :=
    (tsPSO_T_iff (Tid := Fin 2) (VarG := Fin 2) (VarL := Fin 2) (Val := ℤ)).mpr
      ⟨σ₀, flPSO_refl σ₀, PSOActStep.write⟩
  have hfl1 : PSOFlushStep σ₁ 0 σ₂ :=
    PSOFlushStep.flush (x := (0 : Fin 2)) (v := (1 : ℤ)) (w := []) (by simp [σ₁])
  have hT2 : (tsPSO (Fin 2) (Fin 2) (Fin 2) ℤ).T 0 .fence σ₁ σ₂ := by
    refine (tsPSO_T_iff (Tid := Fin 2) (VarG := Fin 2) (VarL := Fin 2) (Val := ℤ)).mpr
      ⟨σ₂, flPSO_single hfl1, PSOActStep.fence fun z ↦ ?_⟩
    by_cases hz : z = 0
    · subst hz; simp [σ₂]
    · simp [σ₂, σ₁, σ₀, updateBuf_of_ne _ _ (Or.inr hz)]
  have hT3 : (tsPSO (Fin 2) (Fin 2) (Fin 2) ℤ).T 0 (.wr 1 1) σ₂ σ₃ := by
    refine (tsPSO_T_iff (Tid := Fin 2) (VarG := Fin 2) (VarL := Fin 2) (Val := ℤ)).mpr
      ⟨σ₂, flPSO_refl σ₂, ?_⟩
    have hwb01 : σ₂.wb 0 1 = [] := by
      simp [σ₂, σ₁, σ₀, updateBuf_of_ne _ _ (Or.inr (by decide : (1 : Fin 2) ≠ 0))]
    have hupd : (⟨σ₂.s, updateBuf σ₂.wb 0 1 (σ₂.wb 0 1 ++ [1])⟩ :
        PSOState (Fin 2) (Fin 2) ℤ) = σ₃ := by simp [σ₃, hwb01]
    exact hupd ▸ PSOActStep.write
  have hfl2 : PSOFlushStep σ₃ 0 σ₄ :=
    PSOFlushStep.flush (x := (1 : Fin 2)) (v := (1 : ℤ)) (w := []) (by simp [σ₃])
  have hT4 : (tsPSO (Fin 2) (Fin 2) (Fin 2) ℤ).T 1 (.rd 1 0 1) σ₃ σ₄ := by
    refine (tsPSO_T_iff (Tid := Fin 2) (VarG := Fin 2) (VarL := Fin 2) (Val := ℤ)).mpr
      ⟨σ₄, flPSO_single hfl2, PSOActStep.read ?_⟩
    have hwb : σ₄.wb 1 1 = [] := by
      simp [σ₄, σ₃, σ₂, σ₁, σ₀, updateBuf_of_ne _ _ (Or.inl (by decide : (1 : Fin 2) ≠ 0))]
    rw [psoVal_of_nil hwb]; simp [σ₄]
  have hT5 : (tsPSO (Fin 2) (Fin 2) (Fin 2) ℤ).T 1 (.rd 0 1 1) σ₄ σ₄ := by
    refine (tsPSO_T_iff (Tid := Fin 2) (VarG := Fin 2) (VarL := Fin 2) (Val := ℤ)).mpr
      ⟨σ₄, flPSO_refl σ₄, PSOActStep.read ?_⟩
    have hwb : σ₄.wb 1 0 = [] := by
      simp [σ₄, σ₃, σ₂, σ₁, σ₀, updateBuf_of_ne _ _ (Or.inl (by decide : (1 : Fin 2) ≠ 0))]
    rw [psoVal_of_nil hwb]
    simp [σ₄, σ₃, σ₂]
  let lst0 : Fin 2 → Fin 2 → ℤ := fun _ _ ↦ 0
  let p0 : Fin 2 → Com (Fin 2) (Fin 2) ℤ := mpFenceProg 0 1 0 1 0 1 1
  let p1 := Function.update p0 0 (.seq (.basic .skip)
    (.seq (.basic .fnc) (.basic (.store 1 (.val 1)))))
  let p2 := Function.update p1 0 (.seq (.basic .fnc) (.basic (.store 1 (.val 1))))
  let p3 := Function.update p2 0 (.seq (.basic .skip) (.basic (.store 1 (.val 1))))
  let p4 := Function.update p3 0 (.basic (.store 1 (.val 1)))
  let p5 := Function.update p4 0 (.basic .skip)
  let p6 := Function.update p5 1 (.seq (.basic .skip) (.basic (.load 1 0)))
  let p7 := Function.update p6 1 (.basic (.load 1 0))
  let p8 := Function.update p7 1 (.basic .skip)
  let l1 := Function.update lst0 1 (Function.update (lst0 1) 0 1)
  let l2 := Function.update l1 1 (Function.update (l1 1) 1 1)
  have hs1 : CombinedStep (tsPSO (Fin 2) (Fin 2) (Fin 2) ℤ) p0 lst0 σ₀ 0 (.mem (.wr 0 1))
      p1 lst0 σ₁ := by
    have hp0_0 : p0 0 = .seq (.basic (.store 0 (.val 1)))
        (.seq (.basic .fnc) (.basic (.store 1 (.val 1)))) := by simp [p0, mpFenceProg]
    have hloc : LocalStep (p0 0) (lst0 0) (.mem (.wr 0 1))
        (.seq (.basic .skip) (.seq (.basic .fnc) (.basic (.store 1 (.val 1))))) (lst0 0) := by
      rw [hp0_0]
      exact .seqLeft (by simpa [Rhs.eval_val] using LocalStep.write (0 : Fin 2) (.val (1 : ℤ)) _)
    exact .memory (by simpa [p1, Function.update_eq_self] using ParStep.par hloc) hT1
  have hs2 : CombinedStep (tsPSO (Fin 2) (Fin 2) (Fin 2) ℤ) p1 lst0 σ₁ 0 .tau p2 lst0 σ₁ := by
    have hloc : LocalStep (p1 0) (lst0 0) .tau
        (.seq (.basic .fnc) (.basic (.store 1 (.val 1)))) (lst0 0) := by
      simp only [p1, Function.update_self]; exact .skipSeq _ _
    exact .silent (by simpa [p2, Function.update_eq_self] using ParStep.par hloc)
  have hs3 : CombinedStep (tsPSO (Fin 2) (Fin 2) (Fin 2) ℤ) p2 lst0 σ₁ 0 (.mem .fence)
      p3 lst0 σ₂ := by
    have hloc : LocalStep (p2 0) (lst0 0) (.mem .fence)
        (.seq (.basic .skip) (.basic (.store 1 (.val 1)))) (lst0 0) := by
      simp only [p2, Function.update_self]; exact .seqLeft (.fence _)
    exact .memory (by simpa [p3, Function.update_eq_self] using ParStep.par hloc) hT2
  have hs4 : CombinedStep (tsPSO (Fin 2) (Fin 2) (Fin 2) ℤ) p3 lst0 σ₂ 0 .tau p4 lst0 σ₂ := by
    have hloc : LocalStep (p3 0) (lst0 0) .tau (.basic (.store 1 (.val 1))) (lst0 0) := by
      simp only [p3, Function.update_self]; exact .skipSeq _ _
    exact .silent (by simpa [p4, Function.update_eq_self] using ParStep.par hloc)
  have hs5 : CombinedStep (tsPSO (Fin 2) (Fin 2) (Fin 2) ℤ) p4 lst0 σ₂ 0 (.mem (.wr 1 1))
      p5 lst0 σ₃ := by
    have hloc : LocalStep (p4 0) (lst0 0) (.mem (.wr 1 1)) (.basic .skip) (lst0 0) := by
      simp only [p4, Function.update_self]
      simpa [Rhs.eval_val] using LocalStep.write (1 : Fin 2) (.val (1 : ℤ)) _
    exact .memory (by simpa [p5, Function.update_eq_self] using ParStep.par hloc) hT3
  have hp5_1 : p5 1 = .seq (.basic (.load 0 1)) (.basic (.load 1 0)) := by
    simp [p5, p4, p3, p2, p1, p0, mpFenceProg]
  have hs6 : CombinedStep (tsPSO (Fin 2) (Fin 2) (Fin 2) ℤ) p5 lst0 σ₃ 1 (.mem (.rd 1 0 1))
      p6 l1 σ₄ := by
    have hloc : LocalStep (p5 1) (lst0 1) (.mem (.rd 1 0 1))
        (.seq (.basic .skip) (.basic (.load 1 0))) (Function.update (lst0 1) 0 1) := by
      rw [hp5_1]; exact .seqLeft (.read 0 1 1 _)
    exact .memory (ParStep.par hloc) hT4
  have hs7 : CombinedStep (tsPSO (Fin 2) (Fin 2) (Fin 2) ℤ) p6 l1 σ₄ 1 .tau p7 l1 σ₄ := by
    have hloc : LocalStep (p6 1) (l1 1) .tau (.basic (.load 1 0)) (l1 1) := by
      simp only [p6, Function.update_self]; exact .skipSeq _ _
    exact .silent (by simpa [p7, Function.update_eq_self] using ParStep.par hloc)
  have hs8 : CombinedStep (tsPSO (Fin 2) (Fin 2) (Fin 2) ℤ) p7 l1 σ₄ 1 (.mem (.rd 0 1 1))
      p8 l2 σ₄ := by
    have hloc : LocalStep (p7 1) (l1 1) (.mem (.rd 0 1 1)) (.basic .skip)
        (Function.update (l1 1) 1 1) := by
      simp only [p7, Function.update_self]; exact .read 1 0 1 _
    exact .memory (ParStep.par hloc) hT5
  refine ⟨σ₀, hinit, p8, l2, σ₄,
    .step hs1 (.step hs2 (.step hs3 (.step hs4 (.step hs5 (.step hs6
      (.step hs7 (.step hs8 (.refl _ _ _)))))))), ?_, ?_, ?_⟩
  · intro t
    have hcases : t = 0 ∨ t = 1 := by omega
    rcases hcases with rfl | rfl
    · simp [p8, p7, p6, p5]
    · simp [p8]
  · simp [l2, l1]
  · simp [l2]

end NonVacuity

end Papers.arxiv_2301_07967
