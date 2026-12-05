module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sergejs Kozlovičs, "Shared SAT Solvers and
   SAT Memory in Distributed Business Applications", arXiv:2302.00635,
   https://arxiv.org/abs/2302.00635, DOI: https://doi.org/10.1007/978-3-031-09850-5_14. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Logics.Propositional.CNF
public import CslibFrontier.Logics.Propositional.CNF.LRAT

/-!
# Shared CNF SAT Memory (`SatCnf`) and Forking Semantics

Formalization of Section 4 of Sergejs Kozlovičs, *Shared SAT Solvers and SAT Memory in Distributed
Business Applications* (`arXiv:2302.00635`, `main.tex:172-224`), built directly on the canonical
propositional CNF and DIMACS literal carriers of `CslibFrontier.Logics.Propositional.CNF` and
`CslibFrontier.Logics.Propositional.CNF.LRAT`.

## Main definitions

* `Papers.arxiv_2302_00635.DimacsLitValid`: DIMACS literal range `1 ≤ |l| ≤ n` (`main.tex:196`).
* `Papers.arxiv_2302_00635.SatCnf`: CNF SAT memory state (`numVars`, `clauses`) with
  `SatCnf.WellFormed`, `SatCnf.init`, `SatCnf.addVariable`, `SatCnf.addVariables` (batch locked
  allocation), `sortClause`, `SatCnf.addClause` (literal sorting + deduplication), and
  `SatCnf.addClauses` (`main.tex:182-223`).
* `Papers.arxiv_2302_00635.SatFork`, `SatCnf.fork`, `SatFork.effectiveClauses`: detached and
  attached forks sharing the parent's clauses without copying (`main.tex:198-202`).
* `Papers.arxiv_2302_00635.SatCnf.branchOnVar`: subtask splitting via single-literal forks
  (`main.tex:201`).

## Main results

* `ofDIMACS_pos_eval`, `ofDIMACS_neg_eval`, `toDIMACS_ofDIMACS_eq`: DIMACS literal semantics and
  bijection with `Cslib.Logic.PL.Literal ℕ`.
* `eval_sortClause`, `eval_addClause`, `eval_addClauses`: sorting literals and deduplicating
  clauses preserves exact CNF semantics.
* `eval_addClause_of_entails`, `satisfiable_addClause_of_entails`: soundness of learned-clause
  exchange across portfolio solvers (`main.tex:71, 201, 208`).
* `detachedFork_immune_to_origin_update`, `attachedFork_eval_iff`, `satisfiable_branchOnVar_iff`,
  `branchOnVar_disjoint`: fork isolation/sharing and search-space partitioning.
-/

public section

namespace Papers.arxiv_2302_00635

open Cslib.Logic.PL

/-! ### DIMACS Literal Representation (`main.tex:182-188, 196`) -/

/-- A DIMACS integer literal `i` is valid for a SAT memory with `n` free variables iff
`1 ≤ |i| ≤ n` (`main.tex:196`). -/
def DimacsLitValid (n : ℕ) (i : ℤ) : Prop :=
  1 ≤ i.natAbs ∧ i.natAbs ≤ n

/-- Positive DIMACS integer `i > 0` decodes to the positive literal `(i.natAbs - 1, true)`
evaluating to `σ (i.natAbs - 1)` (`main.tex:185`). -/
theorem ofDIMACS_pos_eval {i : ℤ} (hi : 0 < i) (σ : ℕ → Bool) :
    Literal.ofDIMACS i = some (i.natAbs - 1, true) ∧
      Literal.eval σ (i.natAbs - 1, true) = σ (i.natAbs - 1) := by
  constructor
  · simp [Literal.ofDIMACS, hi]
  · simp [Literal.eval]

/-- Negative DIMACS integer `i < 0` decodes to the negative literal `(i.natAbs - 1, false)`
evaluating to `!σ (i.natAbs - 1)` (`main.tex:186`). -/
theorem ofDIMACS_neg_eval {i : ℤ} (hi : i < 0) (σ : ℕ → Bool) :
    Literal.ofDIMACS i = some (i.natAbs - 1, false) ∧
      Literal.eval σ (i.natAbs - 1, false) = !σ (i.natAbs - 1) := by
  have hnot : ¬ (0 < i) := by omega
  constructor
  · simp [Literal.ofDIMACS, hi, hnot]
  · cases h : σ (i.natAbs - 1) <;> simp [Literal.eval, h]

/-- Converting a nonzero DIMACS integer to a `Literal ℕ` and back recovers `i`. -/
theorem toDIMACS_ofDIMACS_eq {i : ℤ} {l : Literal ℕ} (h : Literal.ofDIMACS i = some l) :
    l.toDIMACS = i := by
  unfold Literal.ofDIMACS at h
  split at h
  · rename_i hpos
    injection h with hl
    subst hl
    simp only [Literal.toDIMACS, ite_true]
    omega
  · split at h
    · rename_i hnotpos hneg
      injection h with hl
      subst hl
      simp only [Literal.toDIMACS, Bool.false_eq_true, ↓reduceIte]
      omega
    · cases h

/-- A decoded DIMACS literal has variable index `< n` iff `DimacsLitValid n i`. -/
theorem fst_lt_iff_dimacsLitValid {n : ℕ} {i : ℤ} {l : Literal ℕ}
    (h : Literal.ofDIMACS i = some l) :
    l.1 < n ↔ DimacsLitValid n i := by
  have hto := toDIMACS_ofDIMACS_eq h
  have habs : i.natAbs = l.1 + 1 := by
    rw [← hto]
    exact Literal.natAbs_toDIMACS l
  unfold DimacsLitValid
  omega

/-! ### Canonical Clause Sorting (`main.tex:196`) -/

/-- Sort literals of a clause by their DIMACS integer representation to normalize clause order and
avoid duplicate clauses (`main.tex:196`). -/
def sortClause (c : Clause ℕ) : Clause ℕ :=
  c.mergeSort (fun l₁ l₂ => decide (l₁.toDIMACS ≤ l₂.toDIMACS))

/-- Sorting a clause produces a permutation of the original clause. -/
theorem sortClause_perm (c : Clause ℕ) : (sortClause c).Perm c := by
  exact List.mergeSort_perm c _

/-- Clause evaluation is invariant under permutation of literals. -/
theorem eval_clause_of_perm {V : Type*} {c₁ c₂ : Clause V} (h : c₁.Perm c₂) (σ : V → Bool) :
    c₁.eval σ = c₂.eval σ := by
  apply Bool.eq_iff_iff.mpr
  simp only [Clause.eval_eq_true_iff]
  constructor
  · rintro ⟨l, hl, hev⟩
    exact ⟨l, h.subset hl, hev⟩
  · rintro ⟨l, hl, hev⟩
    exact ⟨l, h.symm.subset hl, hev⟩

/-- Sorting a clause preserves its Boolean evaluation (`main.tex:196`). -/
@[simp]
theorem eval_sortClause (c : Clause ℕ) (σ : ℕ → Bool) :
    (sortClause c).eval σ = c.eval σ :=
  eval_clause_of_perm (sortClause_perm c) σ

/-- Sorting a clause preserves its length. -/
@[simp]
theorem length_sortClause (c : Clause ℕ) : (sortClause c).length = c.length :=
  (sortClause_perm c).length_eq

/-- A literal belongs to `sortClause c` iff it belongs to `c`. -/
theorem mem_sortClause_iff {c : Clause ℕ} {l : Literal ℕ} :
    l ∈ sortClause c ↔ l ∈ c :=
  (sortClause_perm c).mem_iff

/-! ### `SatCnf` Shared SAT Memory (`main.tex:180-223`) -/

/-- Shared CNF SAT memory instance (`SatCnf`, `main.tex:180-202`): stores the count of allocated
free Boolean variables `numVars` (0-indexed as `0, ..., numVars - 1`, corresponding to 1-based
DIMACS variables `1, ..., numVars`) and the CNF clause store `clauses`. -/
@[ext]
structure SatCnf where
  /-- Number of currently allocated free Boolean variables. -/
  numVars : ℕ
  /-- CNF clauses currently stored in the SAT memory. -/
  clauses : CNF ℕ

/-- A `SatCnf` instance is well-formed when every literal in every stored clause refers to an
allocated free variable `< numVars` (`main.tex:182, 196`). -/
def SatCnf.WellFormed (m : SatCnf) : Prop :=
  ∀ c ∈ m.clauses, ∀ l ∈ c, l.1 < m.numVars

/-- Semantic accessor for `SatCnf.WellFormed`: every literal in a stored clause lies below
`m.numVars`. -/
theorem SatCnf.WellFormed.lit_lt {m : SatCnf} (h : m.WellFormed) {c : Clause ℕ}
    (hc : c ∈ m.clauses) {l : Literal ℕ} (hl : l ∈ c) : l.1 < m.numVars :=
  h c hc l hl

/-- Create a new `SatCnf` instance with `n` initial free variables and no clauses
(`main.tex:191`). -/
def SatCnf.init (n : ℕ) : SatCnf :=
  ⟨n, []⟩

/-- Initial `numVars` of `SatCnf.init n`. -/
@[simp]
theorem SatCnf.numVars_init (n : ℕ) : (SatCnf.init n).numVars = n := by
  rfl

/-- Initial `clauses` of `SatCnf.init n` is empty. -/
@[simp]
theorem SatCnf.clauses_init (n : ℕ) : (SatCnf.init n).clauses = [] := by
  rfl

/-- `SatCnf.init n` is always well-formed. -/
theorem SatCnf.wellFormed_init (n : ℕ) : (SatCnf.init n).WellFormed := by
  intro c hc
  cases hc

/-- Every assignment satisfies an empty initialized `SatCnf`. -/
theorem SatCnf.eval_init (n : ℕ) (σ : ℕ → Bool) :
    (SatCnf.init n).clauses.eval σ = true := by
  rfl

/-- `addVariable`: allocate one fresh free variable and return its 0-based index `m.numVars`
(DIMACS index `m.numVars + 1`) along with the updated memory (`main.tex:195`). -/
def SatCnf.addVariable (m : SatCnf) : ℕ × SatCnf :=
  (m.numVars, ⟨m.numVars + 1, m.clauses⟩)

/-- Returned variable index of `addVariable`. -/
@[simp]
theorem SatCnf.addVariable_fst (m : SatCnf) : (m.addVariable).1 = m.numVars := by
  rfl

/-- Variable count increases by 1 after `addVariable`. -/
@[simp]
theorem SatCnf.numVars_addVariable (m : SatCnf) :
    (m.addVariable).2.numVars = m.numVars + 1 := by
  rfl

/-- `addVariable` leaves stored clauses unchanged. -/
@[simp]
theorem SatCnf.clauses_addVariable (m : SatCnf) :
    (m.addVariable).2.clauses = m.clauses := by
  rfl

/-- `addVariable` preserves well-formedness. -/
theorem SatCnf.wellFormed_addVariable {m : SatCnf} (h : m.WellFormed) :
    (m.addVariable).2.WellFormed := by
  intro c hc l hl
  have hlt := h c hc l hl
  simp only [numVars_addVariable]
  omega

/-- `addVariable` preserves CNF evaluation and satisfiability. -/
theorem SatCnf.satisfiable_addVariable_iff (m : SatCnf) :
    (m.addVariable).2.clauses.Satisfiable ↔ m.clauses.Satisfiable := by
  simp

/-- Batch variable allocation under variable locking (`main.tex:217-223`): allocates `k` contiguous
fresh free variables `[m.numVars, m.numVars + k)` in one atomic step. -/
def SatCnf.addVariables (m : SatCnf) (k : ℕ) : ℕ × SatCnf :=
  (m.numVars, ⟨m.numVars + k, m.clauses⟩)

/-- Starting index returned by `addVariables`. -/
@[simp]
theorem SatCnf.addVariables_fst (m : SatCnf) (k : ℕ) :
    (m.addVariables k).1 = m.numVars := by
  rfl

/-- Variable count increases by `k` after `addVariables k`. -/
@[simp]
theorem SatCnf.numVars_addVariables (m : SatCnf) (k : ℕ) :
    (m.addVariables k).2.numVars = m.numVars + k := by
  rfl

/-- `addVariables` leaves stored clauses unchanged. -/
@[simp]
theorem SatCnf.clauses_addVariables (m : SatCnf) (k : ℕ) :
    (m.addVariables k).2.clauses = m.clauses := by
  rfl

/-- `addVariables` preserves well-formedness. -/
theorem SatCnf.wellFormed_addVariables {m : SatCnf} (h : m.WellFormed) (k : ℕ) :
    (m.addVariables k).2.WellFormed := by
  intro c hc l hl
  have hlt := h c hc l hl
  simp only [numVars_addVariables]
  omega

/-- `addClause`: normalize literal order via `sortClause` and insert into `m.clauses` unless an
identical sorted clause is already stored (`main.tex:196`). -/
def SatCnf.addClause (m : SatCnf) (c : Clause ℕ) : SatCnf :=
  let sc := sortClause c
  if sc ∈ m.clauses then m else ⟨m.numVars, sc :: m.clauses⟩

/-- `addClause` does not change `numVars`. -/
@[simp]
theorem SatCnf.numVars_addClause (m : SatCnf) (c : Clause ℕ) :
    (m.addClause c).numVars = m.numVars := by
  unfold SatCnf.addClause
  dsimp only
  split <;> rfl

/-- Clause membership after `addClause`. -/
theorem SatCnf.mem_clauses_addClause_iff (m : SatCnf) (c c' : Clause ℕ) :
    c' ∈ (m.addClause c).clauses ↔ c' = sortClause c ∨ c' ∈ m.clauses := by
  unfold SatCnf.addClause
  dsimp only
  split
  · rename_i hmem
    constructor
    · intro hc'; exact Or.inr hc'
    · rintro (rfl | hc')
      · exact hmem
      · exact hc'
  · exact List.mem_cons

/-- `addClause` is idempotent when the normalized clause is already stored (`main.tex:196`). -/
theorem SatCnf.addClause_eq_self_of_mem {m : SatCnf} {c : Clause ℕ}
    (h : sortClause c ∈ m.clauses) :
    m.addClause c = m := by
  unfold SatCnf.addClause
  simp [h]

/-- `addClause` conjoins the evaluation of `c` onto `m.clauses`, regardless of deduplication or
literal sorting (`main.tex:196`). -/
@[simp]
theorem SatCnf.eval_addClause (m : SatCnf) (c : Clause ℕ) (σ : ℕ → Bool) :
    (m.addClause c).clauses.eval σ = (c.eval σ && m.clauses.eval σ) := by
  unfold SatCnf.addClause
  dsimp only
  split
  · rename_i hmem
    cases hm : m.clauses.eval σ with
    | false => simp
    | true =>
      have hsc : (sortClause c).eval σ = true :=
        (CNF.eval_eq_true_iff σ m.clauses).mp hm (sortClause c) hmem
      rw [eval_sortClause] at hsc
      simp [hsc]
  · simp [CNF.eval_cons, eval_sortClause]

/-- `addClause` preserves well-formedness when all literals of `c` lie below `m.numVars`. -/
theorem SatCnf.wellFormed_addClause {m : SatCnf} {c : Clause ℕ}
    (hm : m.WellFormed) (hc : ∀ l ∈ c, l.1 < m.numVars) :
    (m.addClause c).WellFormed := by
  intro c' hc' l hl
  rw [numVars_addClause]
  rcases (mem_clauses_addClause_iff m c c').mp hc' with rfl | hmem
  · exact hc l (mem_sortClause_iff.mp hl)
  · exact hm c' hmem l hl

/-- Adding one clause increases the stored clause count by at most 1. -/
theorem SatCnf.length_clauses_addClause_le (m : SatCnf) (c : Clause ℕ) :
    (m.addClause c).clauses.length ≤ m.clauses.length + 1 := by
  unfold SatCnf.addClause
  dsimp only
  split
  · omega
  · simp

/-- **Learned-clause exchange soundness** (`main.tex:71, 201, 208`): adding any clause `c`
semantically entailed by `m.clauses` preserves the exact evaluation function on all assignments. -/
theorem SatCnf.eval_addClause_of_entails {m : SatCnf} {c : Clause ℕ}
    (hent : ∀ σ, m.clauses.eval σ = true → c.eval σ = true) (σ : ℕ → Bool) :
    (m.addClause c).clauses.eval σ = m.clauses.eval σ := by
  rw [eval_addClause]
  cases hm : m.clauses.eval σ with
  | false => simp
  | true => simp [hent σ hm]

/-- Adding a semantically entailed learned clause preserves satisfiability. -/
theorem SatCnf.satisfiable_addClause_of_entails {m : SatCnf} {c : Clause ℕ}
    (hent : ∀ σ, m.clauses.eval σ = true → c.eval σ = true) :
    (m.addClause c).clauses.Satisfiable ↔ m.clauses.Satisfiable := by
  simp only [CNF.Satisfiable, eval_addClause_of_entails hent]

/-- Batch clause insertion (`addClauses`, `main.tex:215`). -/
def SatCnf.addClauses (m : SatCnf) (cs : CNF ℕ) : SatCnf :=
  cs.foldl SatCnf.addClause m

private theorem SatCnf.addClauses_nil (m : SatCnf) : m.addClauses [] = m := rfl

private theorem SatCnf.addClauses_cons (m : SatCnf) (c : Clause ℕ) (rest : CNF ℕ) :
    m.addClauses (c :: rest) = (m.addClause c).addClauses rest := rfl

/-- `addClauses` does not change `numVars`. -/
@[simp]
theorem SatCnf.numVars_addClauses (m : SatCnf) (cs : CNF ℕ) :
    (m.addClauses cs).numVars = m.numVars := by
  induction cs generalizing m with
  | nil => rfl
  | cons c rest ih =>
    rw [addClauses_cons, ih, numVars_addClause]

/-- `addClauses` conjoins the evaluation of `cs` onto `m.clauses`. -/
@[simp]
theorem SatCnf.eval_addClauses (m : SatCnf) (cs : CNF ℕ) (σ : ℕ → Bool) :
    (m.addClauses cs).clauses.eval σ = (cs.eval σ && m.clauses.eval σ) := by
  induction cs generalizing m with
  | nil => simp [addClauses_nil]
  | cons c rest ih =>
    rw [addClauses_cons, CNF.eval_cons, ih (m.addClause c), eval_addClause]
    cases c.eval σ <;> cases CNF.eval σ rest <;> cases m.clauses.eval σ <;> rfl

/-- `addClauses` preserves well-formedness when all literals of `cs` lie below `m.numVars`. -/
theorem SatCnf.wellFormed_addClauses {m : SatCnf} {cs : CNF ℕ}
    (hm : m.WellFormed) (hcs : ∀ c ∈ cs, ∀ l ∈ c, l.1 < m.numVars) :
    (m.addClauses cs).WellFormed := by
  induction cs generalizing m with
  | nil => exact hm
  | cons c rest ih =>
    rw [addClauses_cons]
    apply ih
    · exact wellFormed_addClause hm (hcs c List.mem_cons_self)
    · intro c' hc' l hl
      rw [numVars_addClause]
      exact hcs c' (List.mem_cons_of_mem c hc') l hl

/-- Clause membership after `addClauses`. -/
theorem SatCnf.mem_clauses_addClauses_iff (m : SatCnf) (cs : CNF ℕ) (c' : Clause ℕ) :
    c' ∈ (m.addClauses cs).clauses ↔ (∃ c ∈ cs, c' = sortClause c) ∨ c' ∈ m.clauses := by
  induction cs generalizing m with
  | nil => simp [addClauses_nil]
  | cons c rest ih =>
    rw [addClauses_cons, ih (m.addClause c), mem_clauses_addClause_iff]
    constructor
    · rintro (⟨c₀, hc₀, rfl⟩ | rfl | hm)
      · exact Or.inl ⟨c₀, List.mem_cons_of_mem c hc₀, rfl⟩
      · exact Or.inl ⟨c, List.mem_cons_self, rfl⟩
      · exact Or.inr hm
    · rintro (⟨c₀, hc₀, rfl⟩ | hm)
      · rcases List.mem_cons.mp hc₀ with rfl | hrest
        · exact Or.inr (Or.inl rfl)
        · exact Or.inl ⟨c₀, hrest, rfl⟩
      · exact Or.inr (Or.inr hm)

/-- Adding `cs` increases the stored clause count by at most `cs.length`. -/
theorem SatCnf.length_clauses_addClauses_le (m : SatCnf) (cs : CNF ℕ) :
    (m.addClauses cs).clauses.length ≤ m.clauses.length + cs.length := by
  induction cs generalizing m with
  | nil => simp [addClauses_nil]
  | cons c rest ih =>
    rw [addClauses_cons, List.length_cons]
    have h1 := ih (m.addClause c)
    have h2 := length_clauses_addClause_le m c
    omega

/-! ### Forking (`fork(detach)`) and Search-Space Branching (`main.tex:198-202`) -/

/-- Sharing mode of a forked SAT memory (`main.tex:198-199`). -/
inductive ForkMode where
  /-- `detach = true`: isolated from subsequent updates to the original SAT memory. -/
  | detached
  /-- `detach = false`: shares free variables and receives clause updates from the origin. -/
  | attached
  deriving DecidableEq

/-- A forked `SatCnf` instance that factors out the shared parent clauses without copying them
(`main.tex:198`, Footnote 11). -/
@[ext]
structure SatFork where
  /-- Whether this fork is detached from or attached to the origin. -/
  mode : ForkMode
  /-- Snapshot of the origin SAT memory at the moment `fork` was called. -/
  snapshot : SatCnf
  /-- Clauses added locally to this fork only. -/
  localClauses : CNF ℕ

/-- Create a fork of `origin` with `detach` flag (`main.tex:198-199`). -/
def SatCnf.fork (origin : SatCnf) (detach : Bool) : SatFork :=
  ⟨if detach then .detached else .attached, origin, []⟩

/-- Add a clause locally to a fork without mutating the origin (`main.tex:198`). -/
def SatFork.addLocalClause (f : SatFork) (c : Clause ℕ) : SatFork :=
  ⟨f.mode, f.snapshot, sortClause c :: f.localClauses⟩

/-- Effective clauses visible to a solver reading fork `f` given the current `origin` state
(`main.tex:198-199`). -/
def SatFork.effectiveClauses (origin : SatCnf) (f : SatFork) : CNF ℕ :=
  match f.mode with
  | .detached => f.localClauses ++ f.snapshot.clauses
  | .attached => f.localClauses ++ origin.clauses

/-- Detached forks (`detach = true`) are completely unaffected by subsequent updates to the
original SAT memory (`main.tex:199`). -/
theorem SatFork.detached_immune_to_origin_update {f : SatFork} (hd : f.mode = .detached)
    (origin₁ origin₂ : SatCnf) :
    f.effectiveClauses origin₁ = f.effectiveClauses origin₂ := by
  simp [SatFork.effectiveClauses, hd]

/-- An attached fork (`detach = false`) is satisfied iff both the current origin clauses and all
fork-local clauses are satisfied (`main.tex:199`). -/
theorem SatFork.attached_eval_iff {f : SatFork} (ha : f.mode = .attached)
    (origin : SatCnf) (σ : ℕ → Bool) :
    (f.effectiveClauses origin).eval σ = true ↔
      origin.clauses.eval σ = true ∧ f.localClauses.eval σ = true := by
  simp [SatFork.effectiveClauses, ha, CNF.eval_append, Bool.and_eq_true, and_comm]

/-- Every satisfying assignment of a detached fork satisfies the origin's snapshot clauses. -/
theorem SatFork.detached_refines_snapshot {f : SatFork} (hd : f.mode = .detached)
    (origin : SatCnf) {σ : ℕ → Bool} (h : (f.effectiveClauses origin).eval σ = true) :
    f.snapshot.clauses.eval σ = true := by
  simp only [SatFork.effectiveClauses, hd, CNF.eval_append, Bool.and_eq_true] at h
  exact h.2

/-- Every satisfying assignment of an attached fork satisfies the current origin clauses. -/
theorem SatFork.attached_refines_origin {f : SatFork} (ha : f.mode = .attached)
    (origin : SatCnf) {σ : ℕ → Bool} (h : (f.effectiveClauses origin).eval σ = true) :
    origin.clauses.eval σ = true :=
  ((SatFork.attached_eval_iff ha origin σ).mp h).1

/-- Split a SAT memory into two subtasks by adding complementary single-literal clauses `x_v` and
`¬x_v` (`main.tex:201, 304`). -/
def SatCnf.branchOnVar (m : SatCnf) (v : ℕ) : SatCnf × SatCnf :=
  (m.addClause [(v, true)], m.addClause [(v, false)])

/-- Branching on a variable via single-literal forks preserves satisfiability across the two
subtasks (`main.tex:201, 304`). -/
theorem SatCnf.satisfiable_branchOnVar_iff (m : SatCnf) (v : ℕ) :
    m.clauses.Satisfiable ↔
      (m.branchOnVar v).1.clauses.Satisfiable ∨ (m.branchOnVar v).2.clauses.Satisfiable := by
  constructor
  · rintro ⟨σ, hσ⟩
    cases hv : σ v with
    | true =>
      exact Or.inl ⟨σ, by simp [SatCnf.branchOnVar, hσ, hv]⟩
    | false =>
      exact Or.inr ⟨σ, by simp [SatCnf.branchOnVar, hσ, hv]⟩
  · rintro (⟨σ, hσ⟩ | ⟨σ, hσ⟩)
    · simp only [SatCnf.branchOnVar, eval_addClause, Bool.and_eq_true] at hσ
      exact ⟨σ, hσ.2⟩
    · simp only [SatCnf.branchOnVar, eval_addClause, Bool.and_eq_true] at hσ
      exact ⟨σ, hσ.2⟩

/-- The two single-literal branches on variable `v` have disjoint model sets. -/
theorem SatCnf.branchOnVar_disjoint (m : SatCnf) (v : ℕ) (σ : ℕ → Bool)
    (ht : (m.branchOnVar v).1.clauses.eval σ = true)
    (hf : (m.branchOnVar v).2.clauses.eval σ = true) : False := by
  simp only [SatCnf.branchOnVar, eval_addClause, Clause.eval_cons, Clause.eval_nil,
    Bool.or_false, Literal.eval_mk, Bool.and_eq_true] at ht hf
  cases h : σ v <;> simp [h] at ht hf

/-! ### Non-Vacuity Witness -/

/-- Non-degenerate witness for Section 4 (`SatCnf`): a 3-variable CNF with sorted insertion,
learned-clause invariance, attached/detached fork contrast, and disjoint variable branching. -/
theorem satMemory_nonvacuity :
    ∃ (m : SatCnf) (fd fa : SatFork),
      m.numVars = 3 ∧
      m.WellFormed ∧
      m.clauses.Satisfiable ∧
      fd.mode = .detached ∧
      fa.mode = .attached ∧
      fd.effectiveClauses (m.addClause [(0, false)]) ≠
        fa.effectiveClauses (m.addClause [(0, false)]) := by
  let m0 := SatCnf.init 3
  let m1 := m0.addClause [(1, true), (0, false)]
  let m2 := m1.addClause [(2, true), (1, false)]
  refine ⟨m2, m2.fork true, m2.fork false, by simp [m2, m1, m0], ?_, ?_, rfl, rfl, ?_⟩
  · apply SatCnf.wellFormed_addClause
    · apply SatCnf.wellFormed_addClause (SatCnf.wellFormed_init 3)
      intro l hl; simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
      rcases hl with rfl | rfl <;> simp
    · intro l hl; simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
      rcases hl with rfl | rfl <;> simp [m1, m0]
  · refine ⟨fun _ => true, ?_⟩
    simp [m2, m1, m0]
  · intro heq
    have h1 : (SatFork.effectiveClauses (m2.addClause [(0, false)]) (m2.fork true)).eval
        (fun _ => true) = true := by
      simp [SatFork.effectiveClauses, SatCnf.fork, m2, m1, m0]
    have h2 : (SatFork.effectiveClauses (m2.addClause [(0, false)]) (m2.fork false)).eval
        (fun _ => true) = false := by
      simp [SatFork.effectiveClauses, SatCnf.fork, m2, m1, m0]
    rw [heq] at h1
    exact Bool.noConfusion (h1.symm.trans h2)

end Papers.arxiv_2302_00635

end
