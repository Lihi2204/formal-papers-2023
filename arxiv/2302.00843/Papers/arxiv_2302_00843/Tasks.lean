module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Michael Timothy Bennett, "Computational Dualism and Objective Superintelligence",
arXiv:2302.00843 (v1), https://arxiv.org/abs/2302.00843 (DOI: 10.1007/978-3-031-65572-2_3).
Original paper copyright (c) 2023 Michael Timothy Bennett, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original author is
implied. See README.md. -/

public import Mathlib.Order.Lattice.Nat
public import Papers.arxiv_2302_00843.Environment

/-!
# Tasks, Generational Hierarchy, and Inference (`arXiv:2302.00843`)

Formalization of `v`-tasks, the generational child hierarchy, task levels, policies, and
inference from Section 2 of Michael Timothy Bennett, *Computational Dualism and Objective
Superintelligence* (`arXiv:2302.00843v1`, <https://arxiv.org/abs/2302.00843>).

Given an abstraction-layer vocabulary `v : Set (Set Φ)` and formal language `language v`, a
`v`-task `α : Task Φ` pairs input statements `α.inputs ⊂ language v` with correct output
statements `α.correctOutputs ⊂ setExt v α.inputs` (`IsTask v α`). Relaxing strict inclusions
to `⊆` gives weak tasks (`IsWeakTask v α`), which form a nonempty finite set whenever `v` is
finite. Task `α` is a child of task `ω` (`IsChild α ω`) when `α.inputs ⊂ ω.inputs` and
`α.correctOutputs ⊆ ω.correctOutputs`; this strict partial order induces a bounded ascending-chain
hierarchy measured by `taskLevel v α`. A policy `π ∈ language v` (`IsPolicy v π`) is correct for
`α` (`IsCorrectPolicy v α π`, `π ∈ correctPolicies v α`) iff
`setExt v α.inputs ∩ stmtExt v π = α.correctOutputs`.

## Main declarations

* `Papers.arxiv_2302_00843.Task`, `Papers.arxiv_2302_00843.outputs`,
  `Papers.arxiv_2302_00843.IsTask`, `Papers.arxiv_2302_00843.taskSet`,
  `Papers.arxiv_2302_00843.IsWeakTask`, `Papers.arxiv_2302_00843.weakTaskSet`:
  `v`-tasks, output extensions, weak tasks, monotonicity under vocabulary inclusion, finiteness
  (`Papers.arxiv_2302_00843.taskSet_finite`, `Papers.arxiv_2302_00843.weakTaskSet_finite`),
  and nonemptiness (`Papers.arxiv_2302_00843.weakTaskSet_nonempty`,
  `Papers.arxiv_2302_00843.taskSet_nonempty_of_two_le_ncard_language`).
* `Papers.arxiv_2302_00843.IsChild`, `Papers.arxiv_2302_00843.instIsStrictOrderTaskIsChild`,
  `Papers.arxiv_2302_00843.taskLevel`, `Papers.arxiv_2302_00843.taskLevel_bddAbove`,
  `Papers.arxiv_2302_00843.taskLevel_spec`,
  `Papers.arxiv_2302_00843.taskLevel_parent_lt_child`,
  `Papers.arxiv_2302_00843.descTaskLevel`,
  `Papers.arxiv_2302_00843.descTaskLevel_child_lt_parent`:
  the generational child order, ascending-chain task level, and descending-chain level.
* `Papers.arxiv_2302_00843.IsPolicy`, `Papers.arxiv_2302_00843.IsCorrectPolicy`,
  `Papers.arxiv_2302_00843.correctPolicies`,
  `Papers.arxiv_2302_00843.correctPolicies_finite`,
  `Papers.arxiv_2302_00843.correctPolicies_subset_of_vocab_subset`,
  `Papers.arxiv_2302_00843.mem_correctOutputs_of_mem_correctPolicies`,
  `Papers.arxiv_2302_00843.exists_mem_correctOutputs_not_mem_correctPolicies`:
  policies, correct policies, inference soundness, and strictness witness on `Fin 2`.
* `Papers.arxiv_2302_00843.exampleTaskHierarchy_witness`: non-degenerate concrete witness on
  `Φ = Fin 3`.

## Source correspondence

* Section 2, Definition 3 (`\label{task}`, `main.tex` lines 199–211):
  `Papers.arxiv_2302_00843.Task`, `Papers.arxiv_2302_00843.outputs`,
  `Papers.arxiv_2302_00843.IsTask`, `Papers.arxiv_2302_00843.taskSet`,
  `Papers.arxiv_2302_00843.IsChild`, `Papers.arxiv_2302_00843.instIsStrictOrderTaskIsChild`,
  `Papers.arxiv_2302_00843.taskLevel`, `Papers.arxiv_2302_00843.taskLevel_spec`,
  `Papers.arxiv_2302_00843.taskLevel_parent_lt_child`,
  `Papers.arxiv_2302_00843.descTaskLevel`,
  `Papers.arxiv_2302_00843.descTaskLevel_child_lt_parent`.
* Section 2, Definition 4 (`\label{inference}`, `main.tex` lines 217–230):
  `Papers.arxiv_2302_00843.IsPolicy`, `Papers.arxiv_2302_00843.IsCorrectPolicy`,
  `Papers.arxiv_2302_00843.correctPolicies`,
  `Papers.arxiv_2302_00843.mem_correctOutputs_of_mem_correctPolicies`,
  `Papers.arxiv_2302_00843.exists_mem_correctOutputs_not_mem_correctPolicies`.
-/

@[expose] public section

namespace Papers.arxiv_2302_00843

universe u

section Tasks

variable {Φ : Type u}

/-- A `v`-task `α` on state space `Φ` pairs a set of input statements `α.inputs` with a set of
correct output statements `α.correctOutputs`. -/
@[ext]
structure Task (Φ : Type u) where
  /-- The set `I_α` of input statements of the task. -/
  inputs : Set (Set (Set Φ))
  /-- The set `O_α` of correct output statements of the task. -/
  correctOutputs : Set (Set (Set Φ))

/-- The set `E_{I_α}` of *outputs* of task `α` in vocabulary `v`, defined as `setExt v α.inputs`. -/
def outputs (v : Set (Set Φ)) (α : Task Φ) : Set (Set (Set Φ)) :=
  setExt v α.inputs

/-- Definitional unfolding of `outputs`. -/
theorem outputs_def (v : Set (Set Φ)) (α : Task Φ) :
    outputs v α = setExt v α.inputs := rfl

/-- Membership characterization for `outputs v α`. -/
@[simp, grind =]
theorem mem_outputs_iff {v : Set (Set Φ)} {α : Task Φ} {y : Set (Set Φ)} :
    y ∈ outputs v α ↔ y ∈ setExt v α.inputs := Iff.rfl

/-- Every output of task `α` in vocabulary `v` belongs to `language v`. -/
theorem outputs_subset_language (v : Set (Set Φ)) (α : Task Φ) :
    outputs v α ⊆ language v :=
  setExt_subset_language v α.inputs

/-- Under a finite vocabulary `v`, the set of outputs `outputs v α` is finite. -/
theorem outputs_finite {v : Set (Set Φ)} (hv : v.Finite) (α : Task Φ) :
    (outputs v α).Finite :=
  setExt_finite hv α.inputs

/-- Outputs are monotone in the vocabulary `v`. -/
theorem outputs_mono_vocab {v₁ v₂ : Set (Set Φ)} (h : v₁ ⊆ v₂) (α : Task Φ) :
    outputs v₁ α ⊆ outputs v₂ α :=
  setExt_mono_vocab h α.inputs

/-- A pair `α : Task Φ` is a valid `v`-task (`IsTask v α`) iff `α.inputs ⊂ language v` and
`α.correctOutputs ⊂ setExt v α.inputs`. -/
def IsTask (v : Set (Set Φ)) (α : Task Φ) : Prop :=
  α.inputs ⊂ language v ∧ α.correctOutputs ⊂ setExt v α.inputs

/-- Definitional unfolding of `IsTask`. -/
theorem isTask_def (v : Set (Set Φ)) (α : Task Φ) :
    IsTask v α = (α.inputs ⊂ language v ∧ α.correctOutputs ⊂ setExt v α.inputs) := rfl

/-- Characterization of `IsTask v α`. -/
@[simp, grind =]
theorem isTask_iff {v : Set (Set Φ)} {α : Task Φ} :
    IsTask v α ↔ α.inputs ⊂ language v ∧ α.correctOutputs ⊂ setExt v α.inputs := Iff.rfl

/-- The set `Γ_v` of all valid `v`-tasks on `Φ`. -/
def taskSet (v : Set (Set Φ)) : Set (Task Φ) :=
  {α | IsTask v α}

/-- Definitional unfolding of `taskSet`. -/
theorem taskSet_def (v : Set (Set Φ)) :
    taskSet v = {α | IsTask v α} := rfl

/-- Membership characterization for `taskSet v`. -/
@[simp, grind =]
theorem mem_taskSet_iff {v : Set (Set Φ)} {α : Task Φ} :
    α ∈ taskSet v ↔ IsTask v α := Iff.rfl

/-- A pair `α : Task Φ` is a *weak `v`-task* (`IsWeakTask v α`) iff `α.inputs ⊆ language v` and
`α.correctOutputs ⊆ setExt v α.inputs`. -/
def IsWeakTask (v : Set (Set Φ)) (α : Task Φ) : Prop :=
  α.inputs ⊆ language v ∧ α.correctOutputs ⊆ setExt v α.inputs

/-- Definitional unfolding of `IsWeakTask`. -/
theorem isWeakTask_def (v : Set (Set Φ)) (α : Task Φ) :
    IsWeakTask v α = (α.inputs ⊆ language v ∧ α.correctOutputs ⊆ setExt v α.inputs) := rfl

/-- Characterization of `IsWeakTask v α`. -/
@[simp, grind =]
theorem isWeakTask_iff {v : Set (Set Φ)} {α : Task Φ} :
    IsWeakTask v α ↔ α.inputs ⊆ language v ∧ α.correctOutputs ⊆ setExt v α.inputs := Iff.rfl

/-- The set of all weak `v`-tasks on `Φ`. -/
def weakTaskSet (v : Set (Set Φ)) : Set (Task Φ) :=
  {α | IsWeakTask v α}

/-- Definitional unfolding of `weakTaskSet`. -/
theorem weakTaskSet_def (v : Set (Set Φ)) :
    weakTaskSet v = {α | IsWeakTask v α} := rfl

/-- Membership characterization for `weakTaskSet v`. -/
@[simp, grind =]
theorem mem_weakTaskSet_iff {v : Set (Set Φ)} {α : Task Φ} :
    α ∈ weakTaskSet v ↔ IsWeakTask v α := Iff.rfl

/-- Every `v`-task is a weak `v`-task. -/
theorem IsTask.isWeakTask {v : Set (Set Φ)} {α : Task Φ} (h : IsTask v α) :
    IsWeakTask v α :=
  ⟨h.1.subset, h.2.subset⟩

/-- The set of `v`-tasks is a subset of the set of weak `v`-tasks. -/
theorem taskSet_subset_weakTaskSet (v : Set (Set Φ)) :
    taskSet v ⊆ weakTaskSet v :=
  fun _ h ↦ h.isWeakTask

/-- Being a `v`-task is monotone under vocabulary inclusion `v₁ ⊆ v₂`. -/
theorem isTask_mono {v₁ v₂ : Set (Set Φ)} (h : v₁ ⊆ v₂) {α : Task Φ} (hα : IsTask v₁ α) :
    IsTask v₂ α :=
  ⟨lt_of_lt_of_le hα.1 (language_mono h), lt_of_lt_of_le hα.2 (setExt_mono_vocab h α.inputs)⟩

/-- Enlarging the vocabulary enlarges the set of `v`-tasks. -/
theorem taskSet_mono {v₁ v₂ : Set (Set Φ)} (h : v₁ ⊆ v₂) :
    taskSet v₁ ⊆ taskSet v₂ :=
  fun _ hα ↦ isTask_mono h hα

/-- Every `v`-task is a task under no abstraction (`Set.univ`). -/
theorem taskSet_subset_univ (v : Set (Set Φ)) :
    taskSet v ⊆ taskSet (Set.univ : Set (Set Φ)) :=
  taskSet_mono (Set.subset_univ v)

/-- Being a weak `v`-task is monotone under vocabulary inclusion `v₁ ⊆ v₂`. -/
theorem isWeakTask_mono {v₁ v₂ : Set (Set Φ)} (h : v₁ ⊆ v₂) {α : Task Φ}
    (hα : IsWeakTask v₁ α) : IsWeakTask v₂ α :=
  ⟨hα.1.trans (language_mono h), hα.2.trans (setExt_mono_vocab h α.inputs)⟩

/-- Enlarging the vocabulary enlarges the set of weak `v`-tasks. -/
theorem weakTaskSet_mono {v₁ v₂ : Set (Set Φ)} (h : v₁ ⊆ v₂) :
    weakTaskSet v₁ ⊆ weakTaskSet v₂ :=
  fun _ hα ↦ isWeakTask_mono h hα

/-- Every weak `v`-task is a weak task under no abstraction (`Set.univ`). -/
theorem weakTaskSet_subset_univ (v : Set (Set Φ)) :
    weakTaskSet v ⊆ weakTaskSet (Set.univ : Set (Set Φ)) :=
  weakTaskSet_mono (Set.subset_univ v)

/-- If the vocabulary `v` is finite, then `weakTaskSet v` is finite. -/
theorem weakTaskSet_finite {v : Set (Set Φ)} (hv : v.Finite) :
    (weakTaskSet v).Finite := by
  have hpow : (language v).powerset.Finite := (language_finite hv).powerset
  have himg : ((fun p : Set (Set (Set Φ)) × Set (Set (Set Φ)) ↦ (⟨p.1, p.2⟩ : Task Φ)) ''
      ((language v).powerset ×ˢ (language v).powerset)).Finite :=
    (hpow.prod hpow).image _
  refine himg.subset fun α hα ↦ ?_
  have hw := mem_weakTaskSet_iff.mp hα
  refine ⟨(α.inputs, α.correctOutputs), ⟨?_, ?_⟩, rfl⟩
  · exact Set.mem_powerset hw.1
  · exact Set.mem_powerset (hw.2.trans (setExt_subset_language v α.inputs))

/-- If the vocabulary `v` is finite, then `taskSet v` is finite. -/
theorem taskSet_finite {v : Set (Set Φ)} (hv : v.Finite) :
    (taskSet v).Finite :=
  (weakTaskSet_finite hv).subset (taskSet_subset_weakTaskSet v)

/-- The set of weak `v`-tasks is nonempty for every vocabulary `v`. -/
theorem weakTaskSet_nonempty (v : Set (Set Φ)) :
    (weakTaskSet v).Nonempty :=
  ⟨⟨∅, ∅⟩, ⟨Set.empty_subset _, Set.empty_subset _⟩⟩

/-- Whenever `language v` contains at least two distinct statements (`2 ≤ (language v).ncard`),
there exists at least one valid `v`-task. -/
theorem taskSet_nonempty_of_two_le_ncard_language {v : Set (Set Φ)}
    (hcard : 2 ≤ (language v).ncard) :
    (taskSet v).Nonempty := by
  obtain ⟨⟨x, hx, y, hy, hne⟩, _⟩ :=
    Set.one_lt_ncard_iff_nontrivial_and_finite.mp (by omega : 1 < (language v).ncard)
  refine ⟨⟨{x}, ∅⟩, ?_, ?_⟩
  · rw [Set.ssubset_iff_of_subset (Set.singleton_subset_iff.mpr hx)]
    exact ⟨y, hy, fun hyx ↦ hne (Set.mem_singleton_iff.mp hyx).symm⟩
  · rw [Set.ssubset_iff_of_subset (Set.empty_subset _)]
    exact ⟨x, stmtExt_subset_setExt (Set.mem_singleton x) (self_mem_stmtExt hx),
      Set.notMem_empty x⟩

end Tasks

section Hierarchy

variable {Φ : Type u}

/-- Task `α` is a *child* of task `ω` iff `α.inputs ⊂ ω.inputs` and
`α.correctOutputs ⊆ ω.correctOutputs`. -/
def IsChild (α ω : Task Φ) : Prop :=
  α.inputs ⊂ ω.inputs ∧ α.correctOutputs ⊆ ω.correctOutputs

/-- Definitional unfolding of `IsChild`. -/
theorem isChild_def (α ω : Task Φ) :
    IsChild α ω = (α.inputs ⊂ ω.inputs ∧ α.correctOutputs ⊆ ω.correctOutputs) := rfl

/-- Characterization of `IsChild α ω`. -/
@[simp, grind =]
theorem isChild_iff {α ω : Task Φ} :
    IsChild α ω ↔ α.inputs ⊂ ω.inputs ∧ α.correctOutputs ⊆ ω.correctOutputs := Iff.rfl

/-- No task is a child of itself. -/
theorem isChild_irrefl (α : Task Φ) : ¬ IsChild α α :=
  fun h ↦ ssubset_irrefl α.inputs h.1

/-- The child relation on tasks is transitive. -/
theorem isChild_trans {α β γ : Task Φ} (hαβ : IsChild α β) (hβγ : IsChild β γ) :
    IsChild α γ :=
  ⟨hαβ.1.trans hβγ.1, hαβ.2.trans hβγ.2⟩

/-- The child relation on tasks is asymmetric. -/
theorem isChild_asymm {α ω : Task Φ} (h : IsChild α ω) : ¬ IsChild ω α :=
  fun h' ↦ isChild_irrefl α (isChild_trans h h')

/-- The child relation `IsChild` is a strict partial order on `Task Φ`. -/
instance instIsStrictOrderTaskIsChild : IsStrictOrder (Task Φ) IsChild where
  irrefl := isChild_irrefl
  trans _ _ _ := isChild_trans

/-- The generational level `taskLevel v α` of task `α` in vocabulary `v`, defined as the
supremum of lengths `k` of ascending child chains `α = α₀ ⊑ α₁ ⊑ ... ⊑ α_k` of `v`-tasks. -/
noncomputable def taskLevel (v : Set (Set Φ)) (α : Task Φ) : ℕ :=
  sSup {k : ℕ | ∃ f : Fin (k + 1) → Task Φ,
    f 0 = α ∧ (∀ i, IsTask v (f i)) ∧ (∀ i : Fin k, IsChild (f i.castSucc) (f i.succ))}

/-- Definitional unfolding of `taskLevel`. -/
theorem taskLevel_def (v : Set (Set Φ)) (α : Task Φ) :
    taskLevel v α = sSup {k : ℕ | ∃ f : Fin (k + 1) → Task Φ,
      f 0 = α ∧ (∀ i, IsTask v (f i)) ∧ (∀ i : Fin k, IsChild (f i.castSucc) (f i.succ))} :=
  rfl

private lemma isChild_of_chain_lt {k : ℕ} {f : Fin (k + 1) → Task Φ}
    (hf : ∀ m : Fin k, IsChild (f m.castSucc) (f m.succ)) :
    ∀ {i j : Fin (k + 1)}, i < j → IsChild (f i) (f j) := by
  have hstep : ∀ d : ℕ, ∀ i j : Fin (k + 1),
      j.val = i.val + (d + 1) → IsChild (f i) (f j) := by
    intro d
    induction d with
    | zero =>
      intro i j hij
      have hik : i.val < k := by omega
      let m : Fin k := ⟨i.val, hik⟩
      have hcast : m.castSucc = i := Fin.ext rfl
      have hsucc : m.succ = j := Fin.ext (by simp [m, hij])
      simpa only [hcast, hsucc] using hf m
    | succ d ih =>
      intro i j hij
      have hmidk : i.val + (d + 1) < k + 1 := by omega
      let mid : Fin (k + 1) := ⟨i.val + (d + 1), hmidk⟩
      have h1 : IsChild (f i) (f mid) := ih i mid rfl
      have hmk : mid.val < k := by simp only [mid]; omega
      let m : Fin k := ⟨mid.val, hmk⟩
      have hcast : m.castSucc = mid := Fin.ext rfl
      have hsucc : m.succ = j := Fin.ext (by simp only [Fin.val_succ, m, mid]; omega)
      have h2 : IsChild (f mid) (f j) := by simpa only [hcast, hsucc] using hf m
      exact isChild_trans h1 h2
  intro i j hij
  exact hstep (j.val - i.val - 1) i j (by omega)

/-- Under a finite vocabulary `v`, the set of lengths of ascending child chains starting at `α`
is bounded above. -/
theorem taskLevel_bddAbove {v : Set (Set Φ)} (hv : v.Finite) (α : Task Φ) :
    BddAbove {k : ℕ | ∃ f : Fin (k + 1) → Task Φ,
      f 0 = α ∧ (∀ i, IsTask v (f i)) ∧ (∀ i : Fin k, IsChild (f i.castSucc) (f i.succ))} := by
  refine ⟨(taskSet v).ncard, ?_⟩
  rintro k ⟨f, _, hf_task, hf_chain⟩
  have hf_inj : Function.Injective f := by
    intro i j hij
    by_contra hne
    rcases lt_trichotomy i j with hlt | heq | hgt
    · have hchild := isChild_of_chain_lt hf_chain hlt
      rw [hij] at hchild
      exact isChild_irrefl (f j) hchild
    · exact hne heq
    · have hchild := isChild_of_chain_lt hf_chain hgt
      rw [hij] at hchild
      exact isChild_irrefl (f j) hchild
  have hsub : Set.range f ⊆ taskSet v := Set.range_subset_iff.mpr hf_task
  have hle : (Set.range f).ncard ≤ (taskSet v).ncard :=
    Set.ncard_le_ncard hsub (taskSet_finite hv)
  rw [Set.ncard_range_of_injective hf_inj, Nat.card_fin] at hle
  omega

/-- Under a finite vocabulary `v`, every valid `v`-task `α` attains its level `taskLevel v α`
via an ascending child chain of length `taskLevel v α` starting at `α`. -/
theorem taskLevel_spec {v : Set (Set Φ)} (hv : v.Finite) {α : Task Φ} (hα : IsTask v α) :
    ∃ f : Fin (taskLevel v α + 1) → Task Φ,
      f 0 = α ∧
      (∀ i, IsTask v (f i)) ∧
      (∀ i : Fin (taskLevel v α), IsChild (f i.castSucc) (f i.succ)) := by
  have hmem0 : (0 : ℕ) ∈ {k : ℕ | ∃ f : Fin (k + 1) → Task Φ,
      f 0 = α ∧ (∀ i, IsTask v (f i)) ∧ (∀ i : Fin k, IsChild (f i.castSucc) (f i.succ))} :=
    ⟨fun _ ↦ α, rfl, fun _ ↦ hα, fun i ↦ Fin.elim0 i⟩
  exact Nat.sSup_mem ⟨0, hmem0⟩ (taskLevel_bddAbove hv α)

/-- Under a finite vocabulary `v`, if `α` is a child of `ω` (`IsChild α ω`), then the parent `ω`
has strictly smaller ascending-chain level than the child `α` (`taskLevel v ω < taskLevel v α`). -/
theorem taskLevel_parent_lt_child {v : Set (Set Φ)} (hv : v.Finite) {α ω : Task Φ}
    (hα : IsTask v α) (hω : IsTask v ω) (hchild : IsChild α ω) :
    taskLevel v ω < taskLevel v α := by
  obtain ⟨f, hf0, hf_task, hf_chain⟩ := taskLevel_spec hv hω
  let g : Fin (taskLevel v ω + 2) → Task Φ := Fin.cases α f
  have hg0 : g 0 = α := rfl
  have hg_task : ∀ i : Fin (taskLevel v ω + 2), IsTask v (g i) :=
    Fin.cases hα hf_task
  have hg_chain : ∀ i : Fin (taskLevel v ω + 1), IsChild (g i.castSucc) (g i.succ) := by
    intro i
    refine Fin.cases ?_ ?_ i
    · simp only [g, Fin.castSucc_zero, Fin.cases_zero, Fin.cases_succ, hf0]
      exact hchild
    · intro j
      simp only [g, Fin.castSucc_succ, Fin.cases_succ]
      exact hf_chain j
  have hmem : taskLevel v ω + 1 ∈ {k : ℕ | ∃ h : Fin (k + 1) → Task Φ,
      h 0 = α ∧ (∀ i, IsTask v (h i)) ∧ (∀ i : Fin k, IsChild (h i.castSucc) (h i.succ))} :=
    ⟨g, hg0, hg_task, hg_chain⟩
  have hle : taskLevel v ω + 1 ≤ taskLevel v α :=
    le_csSup (taskLevel_bddAbove hv α) hmem
  omega

/-- The descending-chain level `descTaskLevel v α` of task `α` in vocabulary `v`, defined as the
supremum of lengths `k` of descending child chains `α = α₀ ⊒ α₁ ⊒ ... ⊒ α_k` of `v`-tasks
(`IsChild (f i.succ) (f i.castSucc)`). Under this direction, children sit at strictly lower
numeric level than their parents (`descTaskLevel_child_lt_parent`). -/
noncomputable def descTaskLevel (v : Set (Set Φ)) (α : Task Φ) : ℕ :=
  sSup {k : ℕ | ∃ f : Fin (k + 1) → Task Φ,
    f 0 = α ∧ (∀ i, IsTask v (f i)) ∧ (∀ i : Fin k, IsChild (f i.succ) (f i.castSucc))}

/-- Definitional unfolding of `descTaskLevel`. -/
theorem descTaskLevel_def (v : Set (Set Φ)) (α : Task Φ) :
    descTaskLevel v α = sSup {k : ℕ | ∃ f : Fin (k + 1) → Task Φ,
      f 0 = α ∧ (∀ i, IsTask v (f i)) ∧ (∀ i : Fin k, IsChild (f i.succ) (f i.castSucc))} :=
  rfl

private lemma isChild_of_desc_chain_lt {k : ℕ} {f : Fin (k + 1) → Task Φ}
    (hf : ∀ m : Fin k, IsChild (f m.succ) (f m.castSucc)) :
    ∀ {i j : Fin (k + 1)}, i < j → IsChild (f j) (f i) := by
  have hstep : ∀ d : ℕ, ∀ i j : Fin (k + 1),
      j.val = i.val + (d + 1) → IsChild (f j) (f i) := by
    intro d
    induction d with
    | zero =>
      intro i j hij
      have hik : i.val < k := by omega
      let m : Fin k := ⟨i.val, hik⟩
      have hcast : m.castSucc = i := Fin.ext rfl
      have hsucc : m.succ = j := Fin.ext (by simp [m, hij])
      simpa only [hcast, hsucc] using hf m
    | succ d ih =>
      intro i j hij
      have hmidk : i.val + (d + 1) < k + 1 := by omega
      let mid : Fin (k + 1) := ⟨i.val + (d + 1), hmidk⟩
      have h1 : IsChild (f mid) (f i) := ih i mid rfl
      have hmk : mid.val < k := by simp only [mid]; omega
      let m : Fin k := ⟨mid.val, hmk⟩
      have hcast : m.castSucc = mid := Fin.ext rfl
      have hsucc : m.succ = j := Fin.ext (by simp only [Fin.val_succ, m, mid]; omega)
      have h2 : IsChild (f j) (f mid) := by simpa only [hcast, hsucc] using hf m
      exact isChild_trans h2 h1
  intro i j hij
  exact hstep (j.val - i.val - 1) i j (by omega)

/-- Under a finite vocabulary `v`, the set of lengths of descending child chains starting at `α`
is bounded above. -/
theorem descTaskLevel_bddAbove {v : Set (Set Φ)} (hv : v.Finite) (α : Task Φ) :
    BddAbove {k : ℕ | ∃ f : Fin (k + 1) → Task Φ,
      f 0 = α ∧ (∀ i, IsTask v (f i)) ∧ (∀ i : Fin k, IsChild (f i.succ) (f i.castSucc))} := by
  refine ⟨(taskSet v).ncard, ?_⟩
  rintro k ⟨f, _, hf_task, hf_chain⟩
  have hf_inj : Function.Injective f := by
    intro i j hij
    by_contra hne
    rcases lt_trichotomy i j with hlt | heq | hgt
    · have hchild := isChild_of_desc_chain_lt hf_chain hlt
      rw [hij] at hchild
      exact isChild_irrefl (f j) hchild
    · exact hne heq
    · have hchild := isChild_of_desc_chain_lt hf_chain hgt
      rw [hij] at hchild
      exact isChild_irrefl (f j) hchild
  have hsub : Set.range f ⊆ taskSet v := Set.range_subset_iff.mpr hf_task
  have hle : (Set.range f).ncard ≤ (taskSet v).ncard :=
    Set.ncard_le_ncard hsub (taskSet_finite hv)
  rw [Set.ncard_range_of_injective hf_inj, Nat.card_fin] at hle
  omega

/-- Under a finite vocabulary `v`, every valid `v`-task `α` attains its descending level
`descTaskLevel v α`. -/
theorem descTaskLevel_spec {v : Set (Set Φ)} (hv : v.Finite) {α : Task Φ} (hα : IsTask v α) :
    ∃ f : Fin (descTaskLevel v α + 1) → Task Φ,
      f 0 = α ∧
      (∀ i, IsTask v (f i)) ∧
      (∀ i : Fin (descTaskLevel v α), IsChild (f i.succ) (f i.castSucc)) := by
  have hmem0 : (0 : ℕ) ∈ {k : ℕ | ∃ f : Fin (k + 1) → Task Φ,
      f 0 = α ∧ (∀ i, IsTask v (f i)) ∧ (∀ i : Fin k, IsChild (f i.succ) (f i.castSucc))} :=
    ⟨fun _ ↦ α, rfl, fun _ ↦ hα, fun i ↦ Fin.elim0 i⟩
  exact Nat.sSup_mem ⟨0, hmem0⟩ (descTaskLevel_bddAbove hv α)

/-- Under a finite vocabulary `v`, if `α` is a child of `ω` (`IsChild α ω`), then `α` has
strictly smaller descending-chain level than `ω` (`descTaskLevel v α < descTaskLevel v ω`). -/
theorem descTaskLevel_child_lt_parent {v : Set (Set Φ)} (hv : v.Finite) {α ω : Task Φ}
    (hα : IsTask v α) (hω : IsTask v ω) (hchild : IsChild α ω) :
    descTaskLevel v α < descTaskLevel v ω := by
  obtain ⟨f, hf0, hf_task, hf_chain⟩ := descTaskLevel_spec hv hα
  let g : Fin (descTaskLevel v α + 2) → Task Φ := Fin.cases ω f
  have hg0 : g 0 = ω := rfl
  have hg_task : ∀ i : Fin (descTaskLevel v α + 2), IsTask v (g i) :=
    Fin.cases hω hf_task
  have hg_chain : ∀ i : Fin (descTaskLevel v α + 1), IsChild (g i.succ) (g i.castSucc) := by
    intro i
    refine Fin.cases ?_ ?_ i
    · simp only [g, Fin.castSucc_zero, Fin.cases_zero, Fin.cases_succ, hf0]
      exact hchild
    · intro j
      simp only [g, Fin.castSucc_succ, Fin.cases_succ]
      exact hf_chain j
  have hmem : descTaskLevel v α + 1 ∈ {k : ℕ | ∃ h : Fin (k + 1) → Task Φ,
      h 0 = ω ∧ (∀ i, IsTask v (h i)) ∧ (∀ i : Fin k, IsChild (h i.succ) (h i.castSucc))} :=
    ⟨g, hg0, hg_task, hg_chain⟩
  have hle : descTaskLevel v α + 1 ≤ descTaskLevel v ω :=
    le_csSup (descTaskLevel_bddAbove hv ω) hmem
  omega

end Hierarchy

section Inference

variable {Φ : Type u}

/-- A statement `π : Set (Set Φ)` is a *policy* in vocabulary `v` iff `π ∈ language v`. -/
def IsPolicy (v : Set (Set Φ)) (π : Set (Set Φ)) : Prop :=
  π ∈ language v

/-- Definitional unfolding of `IsPolicy`. -/
theorem isPolicy_def (v : Set (Set Φ)) (π : Set (Set Φ)) :
    IsPolicy v π = (π ∈ language v) := rfl

/-- Characterization of `IsPolicy v π`. -/
@[simp, grind =]
theorem isPolicy_iff {v : Set (Set Φ)} {π : Set (Set Φ)} :
    IsPolicy v π ↔ π ∈ language v := Iff.rfl

/-- A statement `π` is a *correct policy* for task `α` in vocabulary `v` iff `π ∈ language v` and
`setExt v α.inputs ∩ stmtExt v π = α.correctOutputs`. -/
def IsCorrectPolicy (v : Set (Set Φ)) (α : Task Φ) (π : Set (Set Φ)) : Prop :=
  π ∈ language v ∧ setExt v α.inputs ∩ stmtExt v π = α.correctOutputs

/-- Definitional unfolding of `IsCorrectPolicy`. -/
theorem isCorrectPolicy_def (v : Set (Set Φ)) (α : Task Φ) (π : Set (Set Φ)) :
    IsCorrectPolicy v α π =
      (π ∈ language v ∧ setExt v α.inputs ∩ stmtExt v π = α.correctOutputs) := rfl

/-- Characterization of `IsCorrectPolicy v α π`. -/
@[simp, grind =]
theorem isCorrectPolicy_iff {v : Set (Set Φ)} {α : Task Φ} {π : Set (Set Φ)} :
    IsCorrectPolicy v α π ↔
      π ∈ language v ∧ setExt v α.inputs ∩ stmtExt v π = α.correctOutputs := Iff.rfl

/-- The set `Π_α` of all correct policies for task `α` in vocabulary `v`. -/
def correctPolicies (v : Set (Set Φ)) (α : Task Φ) : Set (Set (Set Φ)) :=
  {π ∈ language v | setExt v α.inputs ∩ stmtExt v π = α.correctOutputs}

/-- Definitional unfolding of `correctPolicies`. -/
theorem correctPolicies_def (v : Set (Set Φ)) (α : Task Φ) :
    correctPolicies v α =
      {π ∈ language v | setExt v α.inputs ∩ stmtExt v π = α.correctOutputs} := rfl

/-- Membership characterization for `correctPolicies v α`. -/
@[simp, grind =]
theorem mem_correctPolicies_iff {v : Set (Set Φ)} {α : Task Φ} {π : Set (Set Φ)} :
    π ∈ correctPolicies v α ↔
      π ∈ language v ∧ setExt v α.inputs ∩ stmtExt v π = α.correctOutputs := Iff.rfl

/-- Membership in `correctPolicies v α` coincides with `IsCorrectPolicy v α π`. -/
theorem mem_correctPolicies_iff_isCorrectPolicy {v : Set (Set Φ)} {α : Task Φ}
    {π : Set (Set Φ)} :
    π ∈ correctPolicies v α ↔ IsCorrectPolicy v α π := Iff.rfl

/-- Every correct policy for `α` in vocabulary `v` belongs to `language v`. -/
theorem correctPolicies_subset_language (v : Set (Set Φ)) (α : Task Φ) :
    correctPolicies v α ⊆ language v :=
  fun _ hπ ↦ (mem_correctPolicies_iff.mp hπ).1

/-- Under a finite vocabulary `v`, the set of correct policies `correctPolicies v α` is finite. -/
theorem correctPolicies_finite {v : Set (Set Φ)} (hv : v.Finite) (α : Task Φ) :
    (correctPolicies v α).Finite :=
  (language_finite hv).subset (correctPolicies_subset_language v α)

/-- For any correct policy `π ∈ correctPolicies v α`, every correct output of `α` lies in
`stmtExt v π`. -/
theorem correctOutputs_subset_stmtExt_of_mem_correctPolicies {v : Set (Set Φ)}
    {α : Task Φ} {π : Set (Set Φ)} (hπ : π ∈ correctPolicies v α) :
    α.correctOutputs ⊆ stmtExt v π := by
  rw [← (mem_correctPolicies_iff.mp hπ).2]
  exact Set.inter_subset_right

/-- For any correct policy `π ∈ correctPolicies v α`, every correct output of `α` lies in
`setExt v α.inputs`. -/
theorem correctOutputs_subset_setExt_of_mem_correctPolicies {v : Set (Set Φ)}
    {α : Task Φ} {π : Set (Set Φ)} (hπ : π ∈ correctPolicies v α) :
    α.correctOutputs ⊆ setExt v α.inputs := by
  rw [← (mem_correctPolicies_iff.mp hπ).2]
  exact Set.inter_subset_left

/-- Enlarging the vocabulary from `v₁` to `v₂` preserves all existing correct policies of a
`v₁`-task `α` provided `α` admits at least one correct policy in `v₂`. -/
theorem correctPolicies_subset_of_vocab_subset {v₁ v₂ : Set (Set Φ)} (hv : v₁ ⊆ v₂)
    {α : Task Φ} (hα : IsTask v₁ α) (hne : (correctPolicies v₂ α).Nonempty) :
    correctPolicies v₁ α ⊆ correctPolicies v₂ α := by
  obtain ⟨π₂, hπ₂⟩ := hne
  obtain ⟨_, hπ₂_eq⟩ := mem_correctPolicies_iff.mp hπ₂
  intro π hπ
  obtain ⟨hπ_lang, hπ_eq⟩ := mem_correctPolicies_iff.mp hπ
  refine mem_correctPolicies_iff.mpr ⟨language_mono hv hπ_lang, ?_⟩
  apply Set.Subset.antisymm
  · intro y hy
    rcases hy with ⟨hy_in, hy_π⟩
    rcases mem_setExt_iff.mp hy_in with ⟨i, hi_in, hy_i⟩
    obtain ⟨hy_lang₂, hi_sub_y⟩ := mem_stmtExt_iff.mp hy_i
    obtain ⟨_, hπ_sub_y⟩ := mem_stmtExt_iff.mp hy_π
    obtain ⟨_, φ, hφ⟩ := mem_language_iff.mp hy_lang₂
    have hyv₁_lang : y ∩ v₁ ∈ language v₁ := by
      refine mem_language_iff.mpr ⟨Set.inter_subset_right, ⟨φ, ?_⟩⟩
      exact Set.mem_sInter.mpr fun f hf ↦ Set.mem_sInter.mp hφ f hf.1
    have hi_lang₁ : i ∈ language v₁ := (isTask_iff.mp hα).1.subset hi_in
    have hi_sub_v₁ : i ⊆ v₁ := (mem_language_iff.mp hi_lang₁).1
    have hπ_sub_v₁ : π ⊆ v₁ := (mem_language_iff.mp hπ_lang).1
    have hyv₁_in : y ∩ v₁ ∈ setExt v₁ α.inputs :=
      mem_setExt_iff.mpr ⟨i, hi_in,
        mem_stmtExt_iff.mpr ⟨hyv₁_lang, Set.subset_inter hi_sub_y hi_sub_v₁⟩⟩
    have hyv₁_π : y ∩ v₁ ∈ stmtExt v₁ π :=
      mem_stmtExt_iff.mpr ⟨hyv₁_lang, Set.subset_inter hπ_sub_y hπ_sub_v₁⟩
    have hyv₁_corr : y ∩ v₁ ∈ α.correctOutputs :=
      hπ_eq ▸ ⟨hyv₁_in, hyv₁_π⟩
    have hyv₁_π₂ : y ∩ v₁ ∈ stmtExt v₂ π₂ :=
      (hπ₂_eq ▸ hyv₁_corr).2
    have hπ₂_sub_y : π₂ ⊆ y :=
      (mem_stmtExt_iff.mp hyv₁_π₂).2.trans Set.inter_subset_left
    have hy_π₂ : y ∈ stmtExt v₂ π₂ :=
      mem_stmtExt_iff.mpr ⟨hy_lang₂, hπ₂_sub_y⟩
    exact hπ₂_eq ▸ ⟨hy_in, hy_π₂⟩
  · rw [← hπ_eq]
    exact Set.inter_subset_inter (setExt_mono_vocab hv α.inputs) (stmtExt_mono_vocab hv π)

/-- Soundness of inference: for any correct policy `π ∈ correctPolicies v ω` and any input
`i ∈ ω.inputs`, every selected output `e ∈ stmtExt v i ∩ stmtExt v π` is a correct output
`e ∈ ω.correctOutputs`. -/
theorem mem_correctOutputs_of_mem_correctPolicies {v : Set (Set Φ)} {ω : Task Φ}
    {π i e : Set (Set Φ)} (hπ : π ∈ correctPolicies v ω) (hi : i ∈ ω.inputs)
    (he : e ∈ stmtExt v i ∩ stmtExt v π) :
    e ∈ ω.correctOutputs := by
  have he_in : e ∈ setExt v ω.inputs := stmtExt_subset_setExt hi he.1
  exact (mem_correctPolicies_iff.mp hπ).2 ▸ ⟨he_in, he.2⟩

/-- Concrete witness on `Φ = Fin 2` and `v = Set.univ` showing that inference with an incorrect
policy `π ∈ language v` (`π ∉ correctPolicies v ω`) can still yield a correct output
`e ∈ ω.correctOutputs` for an input `i ∈ ω.inputs`. -/
theorem exists_mem_correctOutputs_not_mem_correctPolicies :
    ∃ (ω : Task (Fin 2)) (π i e : Set (Set (Fin 2))),
      IsTask (Set.univ : Set (Set (Fin 2))) ω ∧
      π ∈ language (Set.univ : Set (Set (Fin 2))) ∧
      π ∉ correctPolicies (Set.univ : Set (Set (Fin 2))) ω ∧
      i ∈ ω.inputs ∧
      e ∈ stmtExt (Set.univ : Set (Set (Fin 2))) i ∩
        stmtExt (Set.univ : Set (Set (Fin 2))) π ∧
      e ∈ ω.correctOutputs := by
  let v : Set (Set (Fin 2)) := Set.univ
  let f₀ : Set (Fin 2) := {0}
  let f₁ : Set (Fin 2) := {1}
  let i : Set (Set (Fin 2)) := ∅
  let e : Set (Set (Fin 2)) := {f₀, Set.univ}
  let e' : Set (Set (Fin 2)) := {f₁, Set.univ}
  let ω : Task (Fin 2) := ⟨{i}, {e}⟩
  let π : Set (Set (Fin 2)) := {Set.univ}
  have hi_lang : i ∈ language v := empty_mem_language v
  have hf₀_lang : ({f₀} : Set (Set (Fin 2))) ∈ language v := by
    refine mem_language_iff.mpr ⟨Set.subset_univ _, ⟨0, ?_⟩⟩
    simp [f₀]
  have he_lang : e ∈ language v := by
    refine mem_language_iff.mpr ⟨Set.subset_univ _, ⟨0, ?_⟩⟩
    simp [e, f₀]
  have he'_lang : e' ∈ language v := by
    refine mem_language_iff.mpr ⟨Set.subset_univ _, ⟨1, ?_⟩⟩
    simp [e', f₁]
  have hπ_lang : π ∈ language v := by
    refine mem_language_iff.mpr ⟨Set.subset_univ _, ⟨0, ?_⟩⟩
    simp [π]
  have hf₀_ne_univ : f₀ ≠ (Set.univ : Set (Fin 2)) := by
    intro h
    have h1 : (1 : Fin 2) ∈ (Set.univ : Set (Fin 2)) := Set.mem_univ 1
    rw [← h] at h1
    simp [f₀] at h1
  have he_ne_e' : e ≠ e' := by
    intro h
    have hmem : f₀ ∈ e' := h ▸ by simp [e]
    simp only [e', Set.mem_insert_iff, Set.mem_singleton_iff] at hmem
    rcases hmem with hf₀_f₁ | hf₀_u
    · have h0 : (0 : Fin 2) ∈ f₀ := by simp [f₀]
      rw [hf₀_f₁] at h0
      simp [f₁] at h0
    · exact hf₀_ne_univ hf₀_u
  have he_ext_i : e ∈ stmtExt v i :=
    mem_stmtExt_iff.mpr ⟨he_lang, Set.empty_subset e⟩
  have he_ext_π : e ∈ stmtExt v π :=
    mem_stmtExt_iff.mpr ⟨he_lang, Set.singleton_subset_iff.mpr (by simp [e])⟩
  have he'_ext_i : e' ∈ stmtExt v i :=
    mem_stmtExt_iff.mpr ⟨he'_lang, Set.empty_subset e'⟩
  have he'_ext_π : e' ∈ stmtExt v π :=
    mem_stmtExt_iff.mpr ⟨he'_lang, Set.singleton_subset_iff.mpr (by simp [e'])⟩
  have hω : IsTask v ω := by
    refine isTask_iff.mpr ⟨?_, ?_⟩
    · rw [Set.ssubset_iff_of_subset (Set.singleton_subset_iff.mpr hi_lang)]
      exact ⟨{f₀}, hf₀_lang, fun hmem ↦ Set.singleton_ne_empty f₀ (Set.mem_singleton_iff.mp hmem)⟩
    · have he_setExt : e ∈ setExt v ω.inputs :=
        stmtExt_subset_setExt (Set.mem_singleton i) he_ext_i
      rw [Set.ssubset_iff_of_subset (Set.singleton_subset_iff.mpr he_setExt)]
      refine ⟨e', stmtExt_subset_setExt (Set.mem_singleton i) he'_ext_i, ?_⟩
      intro hmem
      exact he_ne_e' (Set.mem_singleton_iff.mp hmem).symm
  have hπ_not : π ∉ correctPolicies v ω := by
    intro hmem
    have heq := (mem_correctPolicies_iff.mp hmem).2
    have he'_setExt : e' ∈ setExt v ω.inputs :=
      stmtExt_subset_setExt (Set.mem_singleton i) he'_ext_i
    have he'_corr : e' ∈ ω.correctOutputs :=
      heq ▸ ⟨he'_setExt, he'_ext_π⟩
    exact he_ne_e' (Set.mem_singleton_iff.mp he'_corr).symm
  exact ⟨ω, π, i, e, hω, hπ_lang, hπ_not, Set.mem_singleton i, ⟨he_ext_i, he_ext_π⟩,
    Set.mem_singleton e⟩

end Inference

section Witness

/-- Non-degenerate concrete witness on `Φ = Fin 3` exhibiting a proper finite abstraction layer
(`¬ HasNoAbstraction v`, `v.Finite`), two valid `v`-tasks `α` and `ω` with `IsChild α ω` and
`taskLevel v ω < taskLevel v α`, a correct policy `π ∈ correctPolicies v ω`, and sound inference
of a correct output `e ∈ ω.correctOutputs` from an input `i ∈ ω.inputs`. -/
theorem exampleTaskHierarchy_witness :
    ∃ (v : Set (Set (Fin 3))) (α ω : Task (Fin 3)) (π i e : Set (Set (Fin 3))),
      ¬ HasNoAbstraction v ∧
      v.Finite ∧
      IsTask v α ∧
      IsTask v ω ∧
      IsChild α ω ∧
      taskLevel v ω < taskLevel v α ∧
      π ∈ correctPolicies v ω ∧
      i ∈ ω.inputs ∧
      e ∈ stmtExt v i ∩ stmtExt v π ∧
      e ∈ ω.correctOutputs := by
  let f₀ : Set (Fin 3) := {0, 1}
  let f₁ : Set (Fin 3) := {1, 2}
  let f₂ : Set (Fin 3) := {0, 2}
  let v : Set (Set (Fin 3)) := {f₀, f₁, f₂}
  let i₀ : Set (Set (Fin 3)) := {f₀}
  let i₁ : Set (Set (Fin 3)) := {f₂}
  let e₀ : Set (Set (Fin 3)) := {f₀, f₁}
  let e₁ : Set (Set (Fin 3)) := {f₁, f₂}
  let α : Task (Fin 3) := ⟨{i₀}, {e₀}⟩
  let ω : Task (Fin 3) := ⟨{i₀, i₁}, {e₀, e₁}⟩
  let π : Set (Set (Fin 3)) := {f₁}
  have hf₀_mem : f₀ ∈ v := Set.mem_insert f₀ _
  have hf₁_mem : f₁ ∈ v := Set.mem_insert_of_mem f₀ (Set.mem_insert f₁ _)
  have hf₂_mem : f₂ ∈ v :=
    Set.mem_insert_of_mem f₀ (Set.mem_insert_of_mem f₁ (Set.mem_singleton f₂))
  have hv_ne : ¬ HasNoAbstraction v := by
    rw [hasNoAbstraction_iff]
    intro h
    have hmem : ({0} : Set (Fin 3)) ∈ v := h ▸ Set.mem_univ _
    simp only [v, Set.mem_insert_iff, Set.mem_singleton_iff] at hmem
    rcases hmem with h0 | h1 | h2
    · have h1_mem : (1 : Fin 3) ∈ ({0} : Set (Fin 3)) := h0 ▸ by simp [f₀]
      simp at h1_mem
    · have h1_mem : (1 : Fin 3) ∈ ({0} : Set (Fin 3)) := h1 ▸ by simp [f₁]
      simp at h1_mem
    · have h2_mem : (2 : Fin 3) ∈ ({0} : Set (Fin 3)) := h2 ▸ by simp [f₂]
      simp at h2_mem
  have hv_fin : v.Finite := ((Set.finite_singleton f₂).insert f₁).insert f₀
  have hi₀_lang : i₀ ∈ language v :=
    mem_language_iff.mpr ⟨Set.singleton_subset_iff.mpr hf₀_mem, ⟨0, by simp [i₀, f₀]⟩⟩
  have hi₁_lang : i₁ ∈ language v :=
    mem_language_iff.mpr ⟨Set.singleton_subset_iff.mpr hf₂_mem, ⟨0, by simp [i₁, f₂]⟩⟩
  have he₀_lang : e₀ ∈ language v := by
    refine mem_language_iff.mpr ⟨?_, ⟨1, by simp [e₀, f₀, f₁]⟩⟩
    intro f hf
    rcases hf with rfl | rfl
    · exact hf₀_mem
    · exact hf₁_mem
  have he₁_lang : e₁ ∈ language v := by
    refine mem_language_iff.mpr ⟨?_, ⟨2, by simp [e₁, f₁, f₂]⟩⟩
    intro f hf
    rcases hf with rfl | rfl
    · exact hf₁_mem
    · exact hf₂_mem
  have hπ_lang : π ∈ language v :=
    mem_language_iff.mpr ⟨Set.singleton_subset_iff.mpr hf₁_mem, ⟨1, by simp [π, f₁]⟩⟩
  have hi₀_ne_i₁ : i₀ ≠ i₁ := by
    intro h
    have hmem : f₀ ∈ i₁ := h ▸ Set.mem_singleton f₀
    rw [Set.mem_singleton_iff] at hmem
    have h1 : (1 : Fin 3) ∈ f₀ := by simp [f₀]
    rw [hmem] at h1
    simp [f₂] at h1
  have hi₀_ne_e₀ : i₀ ≠ e₀ := by
    intro h
    have hmem : f₁ ∈ i₀ := h.symm ▸ by simp [e₀]
    rw [Set.mem_singleton_iff] at hmem
    have h2 : (2 : Fin 3) ∈ f₁ := by simp [f₁]
    rw [hmem] at h2
    simp [f₀] at h2
  have hi₀_ne_e₁ : i₀ ≠ e₁ := by
    intro h
    have hmem : f₁ ∈ i₀ := h.symm ▸ by simp [e₁]
    rw [Set.mem_singleton_iff] at hmem
    have h2 : (2 : Fin 3) ∈ f₁ := by simp [f₁]
    rw [hmem] at h2
    simp [f₀] at h2
  have he₀_ext_i₀ : e₀ ∈ stmtExt v i₀ :=
    mem_stmtExt_iff.mpr ⟨he₀_lang, Set.singleton_subset_iff.mpr (by simp [e₀])⟩
  have he₀_ext_π : e₀ ∈ stmtExt v π :=
    mem_stmtExt_iff.mpr ⟨he₀_lang, Set.singleton_subset_iff.mpr (by simp [e₀])⟩
  have he₁_ext_i₁ : e₁ ∈ stmtExt v i₁ :=
    mem_stmtExt_iff.mpr ⟨he₁_lang, Set.singleton_subset_iff.mpr (by simp [e₁])⟩
  have he₁_ext_π : e₁ ∈ stmtExt v π :=
    mem_stmtExt_iff.mpr ⟨he₁_lang, Set.singleton_subset_iff.mpr (by simp [e₁])⟩
  have hα : IsTask v α := by
    refine isTask_iff.mpr ⟨?_, ?_⟩
    · rw [Set.ssubset_iff_of_subset (Set.singleton_subset_iff.mpr hi₀_lang)]
      exact ⟨i₁, hi₁_lang, fun hmem ↦ hi₀_ne_i₁ (Set.mem_singleton_iff.mp hmem).symm⟩
    · have he₀_set : e₀ ∈ setExt v α.inputs :=
        stmtExt_subset_setExt (Set.mem_singleton i₀) he₀_ext_i₀
      rw [Set.ssubset_iff_of_subset (Set.singleton_subset_iff.mpr he₀_set)]
      refine ⟨i₀, stmtExt_subset_setExt (Set.mem_singleton i₀) (self_mem_stmtExt hi₀_lang), ?_⟩
      intro hmem
      exact hi₀_ne_e₀ (Set.mem_singleton_iff.mp hmem)
  have hω : IsTask v ω := by
    refine isTask_iff.mpr ⟨?_, ?_⟩
    · have hsub : ω.inputs ⊆ language v := by
        intro x hx
        rcases hx with rfl | rfl
        · exact hi₀_lang
        · exact hi₁_lang
      rw [Set.ssubset_iff_of_subset hsub]
      refine ⟨∅, empty_mem_language v, ?_⟩
      intro hmem
      simp only [ω, Set.mem_insert_iff, Set.mem_singleton_iff] at hmem
      rcases hmem with h0 | h1
      · exact Set.singleton_ne_empty f₀ h0.symm
      · exact Set.singleton_ne_empty f₂ h1.symm
    · have hsub : ω.correctOutputs ⊆ setExt v ω.inputs := by
        intro x hx
        rcases hx with rfl | rfl
        · exact stmtExt_subset_setExt (Set.mem_insert i₀ {i₁}) he₀_ext_i₀
        · exact stmtExt_subset_setExt (Set.mem_insert_of_mem i₀ (Set.mem_singleton i₁)) he₁_ext_i₁
      rw [Set.ssubset_iff_of_subset hsub]
      refine ⟨i₀, stmtExt_subset_setExt (Set.mem_insert i₀ {i₁}) (self_mem_stmtExt hi₀_lang), ?_⟩
      intro hmem
      simp only [ω, Set.mem_insert_iff, Set.mem_singleton_iff] at hmem
      rcases hmem with h0 | h1
      · exact hi₀_ne_e₀ h0
      · exact hi₀_ne_e₁ h1
  have hchild : IsChild α ω := by
    refine isChild_iff.mpr ⟨?_, ?_⟩
    · rw [Set.ssubset_iff_of_subset (Set.singleton_subset_iff.mpr (Set.mem_insert i₀ {i₁}))]
      exact ⟨i₁, Set.mem_insert_of_mem i₀ (Set.mem_singleton i₁),
        fun hmem ↦ hi₀_ne_i₁ (Set.mem_singleton_iff.mp hmem).symm⟩
    · exact Set.singleton_subset_iff.mpr (Set.mem_insert e₀ {e₁})
  have hlevel : taskLevel v ω < taskLevel v α :=
    taskLevel_parent_lt_child hv_fin hα hω hchild
  have hπ_corr : π ∈ correctPolicies v ω := by
    refine mem_correctPolicies_iff.mpr ⟨hπ_lang, Set.Subset.antisymm ?_ ?_⟩
    · intro y hy
      rcases hy with ⟨hy_in, hy_π⟩
      obtain ⟨hy_lang, hπ_sub⟩ := mem_stmtExt_iff.mp hy_π
      have hf₁_y : f₁ ∈ y := hπ_sub (Set.mem_singleton f₁)
      obtain ⟨hsub_v, φ, hφ⟩ := mem_language_iff.mp hy_lang
      have hφ_f₁ : φ ∈ f₁ := Set.mem_sInter.mp hφ f₁ hf₁_y
      rcases mem_setExt_iff.mp hy_in with ⟨x, hx_in, hy_x⟩
      obtain ⟨_, hx_sub⟩ := mem_stmtExt_iff.mp hy_x
      simp only [ω, Set.mem_insert_iff, Set.mem_singleton_iff] at hx_in
      rcases hx_in with rfl | rfl
      · have hf₀_y : f₀ ∈ y := hx_sub (Set.mem_singleton f₀)
        have hφ_f₀ : φ ∈ f₀ := Set.mem_sInter.mp hφ f₀ hf₀_y
        have hf₂_not_y : f₂ ∉ y := by
          intro hf₂_y
          have hφ_f₂ : φ ∈ f₂ := Set.mem_sInter.mp hφ f₂ hf₂_y
          simp only [f₀, f₁, f₂, Set.mem_insert_iff, Set.mem_singleton_iff] at hφ_f₀ hφ_f₁ hφ_f₂
          omega
        have hy_eq : y = e₀ := by
          ext f
          constructor
          · intro hf_y
            have hf_v := hsub_v hf_y
            simp only [v, Set.mem_insert_iff, Set.mem_singleton_iff] at hf_v
            rcases hf_v with rfl | rfl | rfl
            · exact Or.inl rfl
            · exact Or.inr rfl
            · exact False.elim (hf₂_not_y hf_y)
          · intro hf_e₀
            rcases hf_e₀ with rfl | rfl
            · exact hf₀_y
            · exact hf₁_y
        rw [hy_eq]
        exact Set.mem_insert e₀ {e₁}
      · have hf₂_y : f₂ ∈ y := hx_sub (Set.mem_singleton f₂)
        have hφ_f₂ : φ ∈ f₂ := Set.mem_sInter.mp hφ f₂ hf₂_y
        have hf₀_not_y : f₀ ∉ y := by
          intro hf₀_y
          have hφ_f₀ : φ ∈ f₀ := Set.mem_sInter.mp hφ f₀ hf₀_y
          simp only [f₀, f₁, f₂, Set.mem_insert_iff, Set.mem_singleton_iff] at hφ_f₀ hφ_f₁ hφ_f₂
          omega
        have hy_eq : y = e₁ := by
          ext f
          constructor
          · intro hf_y
            have hf_v := hsub_v hf_y
            simp only [v, Set.mem_insert_iff, Set.mem_singleton_iff] at hf_v
            rcases hf_v with rfl | rfl | rfl
            · exact False.elim (hf₀_not_y hf_y)
            · exact Or.inl rfl
            · exact Or.inr rfl
          · intro hf_e₁
            rcases hf_e₁ with rfl | rfl
            · exact hf₁_y
            · exact hf₂_y
        rw [hy_eq]
        exact Set.mem_insert_of_mem e₀ (Set.mem_singleton e₁)
    · intro y hy
      rcases hy with rfl | rfl
      · exact ⟨stmtExt_subset_setExt (Set.mem_insert i₀ {i₁}) he₀_ext_i₀, he₀_ext_π⟩
      · exact ⟨stmtExt_subset_setExt (Set.mem_insert_of_mem i₀ (Set.mem_singleton i₁)) he₁_ext_i₁,
          he₁_ext_π⟩
  have hi₀_mem : i₀ ∈ ω.inputs := Set.mem_insert i₀ {i₁}
  have he₀_mem_inter : e₀ ∈ stmtExt v i₀ ∩ stmtExt v π := ⟨he₀_ext_i₀, he₀_ext_π⟩
  have he₀_corr : e₀ ∈ ω.correctOutputs :=
    mem_correctOutputs_of_mem_correctPolicies hπ_corr hi₀_mem he₀_mem_inter
  exact ⟨v, α, ω, π, i₀, e₀, hv_ne, hv_fin, hα, hω, hchild, hlevel, hπ_corr, hi₀_mem,
    he₀_mem_inter, he₀_corr⟩

end Witness

end Papers.arxiv_2302_00843

end
