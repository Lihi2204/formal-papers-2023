module

public import Papers.arxiv_2310_05777.ProofSystem

/-!
# Theories, Formula Extensions, and Lindenbaum's Lemma for $\mathbb{LUT}$

This module formalizes the theory infrastructure and Lindenbaum's Lemma from Section 4
("Axiomatization and Soundness") of Jie Fan, *Unknown Truths and
Unknowable Truths* (`arXiv:2310.05777v1`).

## Main declarations

- `Papers.arxiv_2310_05777.Theorems`: the set $\mathbf{Thm}$ of all theorems of $\mathbb{LUT}$.
- `Papers.arxiv_2310_05777.IsMPClosed`, `Papers.arxiv_2310_05777.IsRUClosed`,
  `Papers.arxiv_2310_05777.IsTheory`, `Papers.arxiv_2310_05777.IsConsistent`,
  `Papers.arxiv_2310_05777.IsConsistentTheory`, `Papers.arxiv_2310_05777.IsMaximal`,
  `Papers.arxiv_2310_05777.IsMaximalConsistentTheory`: theories, consistency, maximality, and
  maximal consistent theories for $\mathbb{LUT}$.
- `Papers.arxiv_2310_05777.isTheory_theorems`,
  `Papers.arxiv_2310_05777.theorems_subset_of_isTheory`,
  `Papers.arxiv_2310_05777.isConsistentTheory_theorems`: $\mathbf{Thm}$ is the smallest theory
  and is consistent.
- `Papers.arxiv_2310_05777.extendTheory`, `Papers.arxiv_2310_05777.isTheory_extendTheory`,
  `Papers.arxiv_2310_05777.union_singleton_subset_extendTheory`,
  `Papers.arxiv_2310_05777.isConsistent_extendTheory_iff`: the formula extension $s + \varphi$
  and its closure and consistency properties.
- `Papers.arxiv_2310_05777.exists_isMaximalConsistentTheory_superset`: Lindenbaum's Lemma for
  countable variable and agent types, proved by a two-phase inductive chain preserving closure
  under the infinitary rule `RU`.

## Source correspondence

- `Unknown_Truths_and_Unknowable_Truths.tex`
  (Section 4, *Axiomatization and Soundness*, lines 688–729):
  - Definition 21 (lines 689–698): `Theorems`, `IsMPClosed`, `IsRUClosed`, `IsTheory`,
    `IsConsistent`, `IsConsistentTheory`, `IsMaximal`, `IsMaximalConsistentTheory`,
    `isTheory_theorems`, `theorems_subset_of_isTheory`.
  - Proposition 22 (lines 700–723): `extendTheory`,
    `isTheory_extendTheory`, `union_singleton_subset_extendTheory`,
    `isConsistent_extendTheory_iff`.
  - Lemma 23 (Lindenbaum's Lemma, lines 725–728):
    `exists_isMaximalConsistentTheory_superset`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2310_05777

universe u v

variable {P : Type u} {I : Type v}

/-! ### Theories, Consistency, and Maximality -/

/-- The set $\mathbf{Thm}$ of all theorems of $\mathbb{LUT}$. -/
@[expose, nolint defsWithUnderscore]
def Theorems (P : Type u) (I : Type v) : Set (Formula P I) :=
  {φ | φ.Proves}

/-- Definitional expansion of `Theorems`. -/
lemma theorems_def (P : Type u) (I : Type v) : Theorems P I = {φ | φ.Proves} := rfl

@[simp, grind =]
lemma mem_theorems_iff (φ : Formula P I) : φ ∈ Theorems P I ↔ φ.Proves := Iff.rfl

/-- A set of formulas $s$ is closed under Modus Ponens (`MP`) if $\varphi \in s$ and
$\varphi \to \psi \in s$ imply $\psi \in s$. -/
@[expose, nolint defsWithUnderscore]
def IsMPClosed (s : Set (Formula P I)) : Prop :=
  ∀ ⦃φ ψ : Formula P I⦄, φ ∈ s → φ.imp ψ ∈ s → ψ ∈ s

/-- Definitional expansion of `IsMPClosed`. -/
lemma isMPClosed_def (s : Set (Formula P I)) :
    IsMPClosed s = ∀ ⦃φ ψ : Formula P I⦄, φ ∈ s → φ.imp ψ ∈ s → ψ ∈ s := rfl

/-- A set of formulas $s$ is closed under the inference rule `RU` if whenever
$\eta(\varphi \land [\psi]\neg\textit{K}_i\varphi) \in s$ for all $\psi \in \mathbf{EL}$, we have
$\eta(U_i\varphi) \in s$. -/
@[expose, nolint defsWithUnderscore]
def IsRUClosed (s : Set (Formula P I)) : Prop :=
  ∀ (η : AdmissibleForm P I) (i : I) (φ : Formula P I),
    (∀ ψ : Formula P I, ψ.IsEL → η.apply (φ.and (.announce ψ (Formula.know i φ).neg)) ∈ s) →
      η.apply (.unknowable i φ) ∈ s

/-- Definitional expansion of `IsRUClosed`. -/
lemma isRUClosed_def (s : Set (Formula P I)) :
    IsRUClosed s =
      (∀ (η : AdmissibleForm P I) (i : I) (φ : Formula P I),
        (∀ ψ : Formula P I, ψ.IsEL → η.apply (φ.and (.announce ψ (Formula.know i φ).neg)) ∈ s) →
          η.apply (.unknowable i φ) ∈ s) := rfl

/-- A set of formulas $s$ is a *theory* if $\mathbf{Thm} \subseteq s$ and $s$ is closed under
`MP` and `RU`. -/
@[expose, nolint defsWithUnderscore]
def IsTheory (s : Set (Formula P I)) : Prop :=
  Theorems P I ⊆ s ∧ IsMPClosed s ∧ IsRUClosed s

/-- Definitional expansion of `IsTheory`. -/
lemma isTheory_def (s : Set (Formula P I)) :
    IsTheory s = (Theorems P I ⊆ s ∧ IsMPClosed s ∧ IsRUClosed s) := rfl

/-- A set of formulas $s$ is *consistent* if $\bot \notin s$. -/
@[expose, nolint defsWithUnderscore]
def IsConsistent [Inhabited P] (s : Set (Formula P I)) : Prop :=
  Formula.bot ∉ s

/-- Definitional expansion of `IsConsistent`. -/
lemma isConsistent_def [Inhabited P] (s : Set (Formula P I)) :
    IsConsistent s = (Formula.bot ∉ s) := rfl

/-- A set of formulas $s$ is a *consistent theory* if it is a theory and $\bot \notin s$. -/
@[expose, nolint defsWithUnderscore]
def IsConsistentTheory [Inhabited P] (s : Set (Formula P I)) : Prop :=
  IsTheory s ∧ IsConsistent s

/-- Definitional expansion of `IsConsistentTheory`. -/
lemma isConsistentTheory_def [Inhabited P] (s : Set (Formula P I)) :
    IsConsistentTheory s = (IsTheory s ∧ IsConsistent s) := rfl

/-- A set of formulas $s$ is *maximal* if for all $\varphi$, either $\varphi \in s$ or
$\neg\varphi \in s$. -/
@[expose, nolint defsWithUnderscore]
def IsMaximal (s : Set (Formula P I)) : Prop :=
  ∀ φ : Formula P I, φ ∈ s ∨ φ.neg ∈ s

/-- Definitional expansion of `IsMaximal`. -/
lemma isMaximal_def (s : Set (Formula P I)) :
    IsMaximal s = ∀ φ : Formula P I, φ ∈ s ∨ φ.neg ∈ s := rfl

/-- A set of formulas $s$ is a *maximal consistent theory* if it is a theory, consistent, and
maximal. -/
@[expose, nolint defsWithUnderscore]
def IsMaximalConsistentTheory [Inhabited P] (s : Set (Formula P I)) : Prop :=
  IsTheory s ∧ IsConsistent s ∧ IsMaximal s

/-- Definitional expansion of `IsMaximalConsistentTheory`. -/
lemma isMaximalConsistentTheory_def [Inhabited P] (s : Set (Formula P I)) :
    IsMaximalConsistentTheory s = (IsTheory s ∧ IsConsistent s ∧ IsMaximal s) := rfl

namespace IsTheory

lemma proves_mem {s : Set (Formula P I)} (hs : IsTheory s) {φ : Formula P I} (hφ : φ.Proves) :
    φ ∈ s :=
  hs.1 hφ

lemma tautology_mem {s : Set (Formula P I)} (hs : IsTheory s) {φ : Formula P I}
    (hφ : φ.IsTautology) : φ ∈ s :=
  hs.proves_mem (Formula.Proves.pl hφ)

lemma mp {s : Set (Formula P I)} (hs : IsTheory s) {φ ψ : Formula P I}
    (h₁ : φ ∈ s) (h₂ : φ.imp ψ ∈ s) : ψ ∈ s :=
  hs.2.1 h₁ h₂

lemma ru {s : Set (Formula P I)} (hs : IsTheory s) (η : AdmissibleForm P I) (i : I)
    (φ : Formula P I)
    (h : ∀ ψ : Formula P I, ψ.IsEL →
      η.apply (φ.and (.announce ψ (Formula.know i φ).neg)) ∈ s) :
    η.apply (.unknowable i φ) ∈ s :=
  hs.2.2 η i φ h

/-- Any theory is closed under binary conjunction introduction and elimination. -/
lemma and_mem_iff {s : Set (Formula P I)} (hs : IsTheory s) (φ ψ : Formula P I) :
    φ.and ψ ∈ s ↔ φ ∈ s ∧ ψ ∈ s := by
  constructor
  · intro h
    have h1 : ((φ.and ψ).imp φ).IsTautology := fun v ↦ by simp; tauto
    have h2 : ((φ.and ψ).imp ψ).IsTautology := fun v ↦ by simp
    exact ⟨hs.mp h (hs.tautology_mem h1), hs.mp h (hs.tautology_mem h2)⟩
  · rintro ⟨hφ, hψ⟩
    have h1 : (φ.imp (ψ.imp (φ.and ψ))).IsTautology := fun v ↦ by simp; tauto
    exact hs.mp hψ (hs.mp hφ (hs.tautology_mem h1))

/-- Any theory transports membership across provable biconditionals
$\varphi \leftrightarrow \psi \in s$. -/
lemma mem_iff_of_iff_mem {s : Set (Formula P I)} (hs : IsTheory s) {φ ψ : Formula P I}
    (h : φ.iff ψ ∈ s) : φ ∈ s ↔ ψ ∈ s := by
  have h1 : ((φ.iff ψ).imp (φ.imp ψ)).IsTautology := fun v ↦ by simp; tauto
  have h2 : ((φ.iff ψ).imp (ψ.imp φ)).IsTautology := fun v ↦ by simp; tauto
  exact ⟨fun hφ ↦ hs.mp hφ (hs.mp h (hs.tautology_mem h1)),
    fun hψ ↦ hs.mp hψ (hs.mp h (hs.tautology_mem h2))⟩

/-- Double negation equivalence in any theory: $\neg\neg\varphi \in s \iff \varphi \in s$. -/
lemma neg_neg_mem_iff {s : Set (Formula P I)} (hs : IsTheory s) (φ : Formula P I) :
    φ.neg.neg ∈ s ↔ φ ∈ s := by
  have h : (φ.neg.neg.iff φ).IsTautology := fun v ↦ by simp
  exact hs.mem_iff_of_iff_mem (hs.tautology_mem h)

end IsTheory

namespace IsConsistentTheory

lemma isTheory [Inhabited P] {s : Set (Formula P I)} (hs : IsConsistentTheory s) :
    IsTheory s :=
  hs.1

lemma isConsistent [Inhabited P] {s : Set (Formula P I)} (hs : IsConsistentTheory s) :
    IsConsistent s :=
  hs.2

end IsConsistentTheory

namespace IsMaximalConsistentTheory

lemma isTheory [Inhabited P] {s : Set (Formula P I)} (hs : IsMaximalConsistentTheory s) :
    IsTheory s :=
  hs.1

lemma isConsistent [Inhabited P] {s : Set (Formula P I)} (hs : IsMaximalConsistentTheory s) :
    IsConsistent s :=
  hs.2.1

lemma isMaximal [Inhabited P] {s : Set (Formula P I)} (hs : IsMaximalConsistentTheory s) :
    IsMaximal s :=
  hs.2.2

lemma isConsistentTheory [Inhabited P] {s : Set (Formula P I)} (hs : IsMaximalConsistentTheory s) :
    IsConsistentTheory s :=
  ⟨hs.1, hs.2.1⟩

/-- In a consistent theory, $\varphi$ and $\neg\varphi$ cannot both belong to $s$. -/
lemma not_mem_and_neg_mem [Inhabited P] {s : Set (Formula P I)} (hs : IsTheory s)
    (hcons : IsConsistent s) (φ : Formula P I) (hφ : φ ∈ s) (hneg : φ.neg ∈ s) : False := by
  have htaut : (φ.neg.imp (φ.imp Formula.bot)).IsTautology := fun v ↦ by simp
  exact hcons (hs.mp hφ (hs.mp hneg (hs.tautology_mem htaut)))

/-- In a maximal consistent theory, $\neg\varphi \in s \iff \varphi \notin s$. -/
@[simp, grind =]
lemma neg_mem_iff [Inhabited P] {s : Set (Formula P I)} (hs : IsMaximalConsistentTheory s)
    (φ : Formula P I) : φ.neg ∈ s ↔ φ ∉ s := by
  constructor
  · intro hneg hφ
    exact not_mem_and_neg_mem hs.isTheory hs.isConsistent φ hφ hneg
  · intro hφ
    rcases hs.isMaximal φ with h | h
    · exact False.elim (hφ h)
    · exact h

/-- In a maximal consistent theory,
$\varphi \land \psi \in s \iff (\varphi \in s \land \psi \in s)$. -/
@[simp, grind =]
lemma and_mem_iff [Inhabited P] {s : Set (Formula P I)} (hs : IsMaximalConsistentTheory s)
    (φ ψ : Formula P I) : φ.and ψ ∈ s ↔ φ ∈ s ∧ ψ ∈ s :=
  hs.isTheory.and_mem_iff φ ψ

/-- In a maximal consistent theory,
$\varphi \to \psi \in s \iff (\varphi \in s \to \psi \in s)$. -/
@[simp, grind =]
lemma imp_mem_iff [Inhabited P] {s : Set (Formula P I)} (hs : IsMaximalConsistentTheory s)
    (φ ψ : Formula P I) : φ.imp ψ ∈ s ↔ (φ ∈ s → ψ ∈ s) := by
  simp [Formula.imp_def, hs.neg_mem_iff, hs.and_mem_iff]

end IsMaximalConsistentTheory

/-- $\mathbf{Thm}$ is a theory. -/
theorem isTheory_theorems : IsTheory (Theorems P I) :=
  ⟨Set.Subset.rfl, fun _ _ h₁ h₂ ↦ Formula.Proves.mp h₁ h₂,
    fun η i φ h ↦ Formula.Proves.ru η i φ h⟩

/-- $\mathbf{Thm}$ is the smallest theory: $\mathbf{Thm} \subseteq s$ for every theory $s$. -/
theorem theorems_subset_of_isTheory {s : Set (Formula P I)} (hs : IsTheory s) :
    Theorems P I ⊆ s :=
  hs.1

/-- $\mathbf{Thm}$ is a consistent theory. -/
theorem isConsistentTheory_theorems [Inhabited P] : IsConsistentTheory (Theorems P I) :=
  ⟨isTheory_theorems, Formula.not_proves_bot⟩

/-! ### Properties of Theory Extension $s + \varphi$ -/

/-- Formula extension of a set of formulas: $s + \varphi = \{\psi \mid \varphi \to \psi \in s\}$. -/
@[expose, nolint defsWithUnderscore]
def extendTheory (s : Set (Formula P I)) (φ : Formula P I) : Set (Formula P I) :=
  {ψ | φ.imp ψ ∈ s}

/-- Definitional expansion of `extendTheory`. -/
lemma extendTheory_def (s : Set (Formula P I)) (φ : Formula P I) :
    extendTheory s φ = {ψ | φ.imp ψ ∈ s} := rfl

@[simp, grind =]
lemma mem_extendTheory_iff (s : Set (Formula P I)) (φ ψ : Formula P I) :
    ψ ∈ extendTheory s φ ↔ φ.imp ψ ∈ s := Iff.rfl

/-- If $s$ is a theory and $\varphi$ is a formula, then $s + \varphi$ is a theory. -/
theorem isTheory_extendTheory {s : Set (Formula P I)} (hs : IsTheory s) (φ : Formula P I) :
    IsTheory (extendTheory s φ) := by
  refine ⟨?_, ?_, ?_⟩
  · intro ψ hψ
    simp only [mem_extendTheory_iff]
    have htaut : (ψ.imp (φ.imp ψ)).IsTautology := fun v ↦ by simp; tauto
    exact hs.mp (hs.proves_mem hψ) (hs.tautology_mem htaut)
  · intro ψ χ hψ hψχ
    simp only [mem_extendTheory_iff] at hψ hψχ ⊢
    have htaut : ((φ.imp (ψ.imp χ)).imp ((φ.imp ψ).imp (φ.imp χ))).IsTautology :=
      fun v ↦ by simp; tauto
    exact hs.mp hψ (hs.mp hψχ (hs.tautology_mem htaut))
  · intro η i χ h
    simp only [mem_extendTheory_iff] at h ⊢
    exact hs.ru (AdmissibleForm.imp φ η) i χ h

/-- If $s$ is a theory, then $s \subseteq s + \varphi$. -/
theorem subset_extendTheory {s : Set (Formula P I)} (hs : IsTheory s) (φ : Formula P I) :
    s ⊆ extendTheory s φ := by
  intro ψ hψ
  simp only [mem_extendTheory_iff]
  have htaut : (ψ.imp (φ.imp ψ)).IsTautology := fun v ↦ by simp; tauto
  exact hs.mp hψ (hs.tautology_mem htaut)

/-- If $s$ is a theory, then $\varphi \in s + \varphi$. -/
theorem self_mem_extendTheory {s : Set (Formula P I)} (hs : IsTheory s) (φ : Formula P I) :
    φ ∈ extendTheory s φ := by
  simp only [mem_extendTheory_iff]
  have htaut : (φ.imp φ).IsTautology := fun v ↦ by simp
  exact hs.tautology_mem htaut

/-- If $s$ is a theory, then $s \cup \{\varphi\} \subseteq s + \varphi$. -/
theorem union_singleton_subset_extendTheory {s : Set (Formula P I)} (hs : IsTheory s)
    (φ : Formula P I) : s ∪ {φ} ⊆ extendTheory s φ := by
  rintro ψ (hψ | rfl)
  · exact subset_extendTheory hs φ hψ
  · exact self_mem_extendTheory hs ψ

/-- For any theory $s$ and formula $\varphi$, $s + \varphi$ is consistent if and only if
$\neg\varphi \notin s$. -/
theorem isConsistent_extendTheory_iff [Inhabited P] {s : Set (Formula P I)} (hs : IsTheory s)
    (φ : Formula P I) : IsConsistent (extendTheory s φ) ↔ φ.neg ∉ s := by
  constructor
  · intro hcons hneg
    have hext : IsTheory (extendTheory s φ) := isTheory_extendTheory hs φ
    have hneg' : φ.neg ∈ extendTheory s φ := subset_extendTheory hs φ hneg
    have hφ' : φ ∈ extendTheory s φ := self_mem_extendTheory hs φ
    have htaut : (φ.neg.imp (φ.imp Formula.bot)).IsTautology := fun v ↦ by simp
    exact hcons (hext.mp hφ' (hext.mp hneg' (hext.tautology_mem htaut)))
  · intro hneg hbot
    simp only [mem_extendTheory_iff] at hbot
    have htaut : ((φ.imp Formula.bot).imp φ.neg).IsTautology := fun v ↦ by simp
    exact hneg (hs.mp hbot (hs.tautology_mem htaut))

/-- For any theory $s$ and formula $\varphi$, $s + \varphi$ is a consistent theory if and only if
$\neg\varphi \notin s$. -/
theorem isConsistentTheory_extendTheory_iff [Inhabited P] {s : Set (Formula P I)}
    (hs : IsTheory s) (φ : Formula P I) :
    IsConsistentTheory (extendTheory s φ) ↔ φ.neg ∉ s :=
  ⟨fun h ↦ (isConsistent_extendTheory_iff hs φ).mp h.2,
    fun h ↦ ⟨isTheory_extendTheory hs φ, (isConsistent_extendTheory_iff hs φ).mpr h⟩⟩

/-! ### Lindenbaum's Lemma -/

private noncomputable def decodeInj {α : Type*} (f : α → ℕ) (n : ℕ) : Option α := by
  classical
  exact if h : ∃ a : α, f a = n then some (Classical.choose h) else none

private lemma decodeInj_apply {α : Type*} {f : α → ℕ} (hf : Function.Injective f) (a : α) :
    decodeInj f (f a) = some a := by
  classical
  unfold decodeInj
  split_ifs with h
  · exact congrArg some (hf (Classical.choose_spec h))
  · exact False.elim (h ⟨a, rfl⟩)

private noncomputable def lindenbaumFormulaStep
    (T : Set (Formula P I)) (φ : Formula P I) : Set (Formula P I) := by
  classical
  exact if φ.neg ∈ T then T else extendTheory T φ

private lemma subset_lindenbaumFormulaStep {T : Set (Formula P I)}
    (hT : IsTheory T) (φ : Formula P I) :
    T ⊆ lindenbaumFormulaStep T φ := by
  classical
  unfold lindenbaumFormulaStep
  split_ifs with h
  · exact Set.Subset.rfl
  · exact subset_extendTheory hT φ

private lemma isConsistentTheory_lindenbaumFormulaStep [Inhabited P] {T : Set (Formula P I)}
    (hT : IsConsistentTheory T) (φ : Formula P I) :
    IsConsistentTheory (lindenbaumFormulaStep T φ) := by
  classical
  unfold lindenbaumFormulaStep
  split_ifs with h
  · exact hT
  · exact (isConsistentTheory_extendTheory_iff hT.isTheory φ).mpr h

private lemma mem_or_neg_mem_lindenbaumFormulaStep {T : Set (Formula P I)}
    (hT : IsTheory T) (φ : Formula P I) :
    φ ∈ lindenbaumFormulaStep T φ ∨ φ.neg ∈ lindenbaumFormulaStep T φ := by
  classical
  unfold lindenbaumFormulaStep
  split_ifs with h
  · exact Or.inr h
  · exact Or.inl (self_mem_extendTheory hT φ)

private noncomputable def lindenbaumRUStep
    (T : Set (Formula P I)) (q : AdmissibleForm P I × I × Formula P I) : Set (Formula P I) := by
  classical
  exact if h : ∃ ψ : Formula P I, ψ.IsEL ∧
      q.1.apply (q.2.2.and (.announce ψ (Formula.know q.2.1 q.2.2).neg)) ∉ T then
    let ψ := Classical.choose h
    extendTheory T (q.1.apply (q.2.2.and (.announce ψ (Formula.know q.2.1 q.2.2).neg))).neg
  else
    T

private lemma subset_lindenbaumRUStep {T : Set (Formula P I)}
    (hT : IsTheory T) (q : AdmissibleForm P I × I × Formula P I) :
    T ⊆ lindenbaumRUStep T q := by
  classical
  unfold lindenbaumRUStep
  split_ifs with h
  · exact subset_extendTheory hT _
  · exact Set.Subset.rfl

private lemma isConsistentTheory_lindenbaumRUStep [Inhabited P] {T : Set (Formula P I)}
    (hT : IsConsistentTheory T) (q : AdmissibleForm P I × I × Formula P I) :
    IsConsistentTheory (lindenbaumRUStep T q) := by
  classical
  unfold lindenbaumRUStep
  split_ifs with h
  · have hspec := Classical.choose_spec h
    refine (isConsistentTheory_extendTheory_iff hT.isTheory _).mpr ?_
    intro hnn
    exact hspec.2 ((hT.isTheory.neg_neg_mem_iff _).mp hnn)
  · exact hT

private lemma mem_or_exists_neg_mem_lindenbaumRUStep {T : Set (Formula P I)}
    (hT : IsTheory T) (η : AdmissibleForm P I) (i : I) (χ : Formula P I) :
    η.apply (.unknowable i χ) ∈ lindenbaumRUStep T (η, i, χ) ∨
      ∃ ψ : Formula P I, ψ.IsEL ∧
        (η.apply (χ.and (.announce ψ (Formula.know i χ).neg))).neg ∈
          lindenbaumRUStep T (η, i, χ) := by
  classical
  unfold lindenbaumRUStep
  split_ifs with h
  · have hspec := Classical.choose_spec h
    exact Or.inr ⟨Classical.choose h, hspec.1, self_mem_extendTheory hT _⟩
  · refine Or.inl (hT.ru η i χ fun ψ hψ ↦ ?_)
    by_contra hnot
    exact h ⟨ψ, hψ, hnot⟩

private noncomputable def lindenbaumStage
    (fF : Formula P I → ℕ) (fR : AdmissibleForm P I × I × Formula P I → ℕ)
    (n : ℕ) (T : Set (Formula P I)) : Set (Formula P I) :=
  let T₁ := match decodeInj fF n with
    | some φ => lindenbaumFormulaStep T φ
    | none => T
  match decodeInj fR n with
  | some q => lindenbaumRUStep T₁ q
  | none => T₁

private noncomputable def lindenbaumChain
    (fF : Formula P I → ℕ) (fR : AdmissibleForm P I × I × Formula P I → ℕ)
    (s : Set (Formula P I)) : ℕ → Set (Formula P I)
  | 0 => s
  | n + 1 => lindenbaumStage fF fR n (lindenbaumChain fF fR s n)

private lemma isConsistentTheory_lindenbaumChain [Inhabited P]
    (fF : Formula P I → ℕ) (fR : AdmissibleForm P I × I × Formula P I → ℕ)
    {s : Set (Formula P I)} (hs : IsConsistentTheory s) :
    ∀ n : ℕ, IsConsistentTheory (lindenbaumChain fF fR s n)
  | 0 => hs
  | n + 1 => by
    have ih := isConsistentTheory_lindenbaumChain fF fR hs n
    simp only [lindenbaumChain, lindenbaumStage]
    have h₁ : IsConsistentTheory
        (match decodeInj fF n with
        | some φ => lindenbaumFormulaStep (lindenbaumChain fF fR s n) φ
        | none => lindenbaumChain fF fR s n) := by
      cases decodeInj fF n with
      | none => exact ih
      | some φ => exact isConsistentTheory_lindenbaumFormulaStep ih φ
    cases decodeInj fR n with
    | none => exact h₁
    | some q => exact isConsistentTheory_lindenbaumRUStep h₁ q

private lemma subset_lindenbaumChain_succ [Inhabited P]
    (fF : Formula P I → ℕ) (fR : AdmissibleForm P I × I × Formula P I → ℕ)
    {s : Set (Formula P I)} (hs : IsConsistentTheory s) (n : ℕ) :
    lindenbaumChain fF fR s n ⊆ lindenbaumChain fF fR s (n + 1) := by
  have ih := isConsistentTheory_lindenbaumChain fF fR hs n
  simp only [lindenbaumChain, lindenbaumStage]
  have hsub₁ : lindenbaumChain fF fR s n ⊆
      (match decodeInj fF n with
      | some φ => lindenbaumFormulaStep (lindenbaumChain fF fR s n) φ
      | none => lindenbaumChain fF fR s n) := by
    cases decodeInj fF n with
    | none => exact Set.Subset.rfl
    | some φ => exact subset_lindenbaumFormulaStep ih.isTheory φ
  have h₁ : IsConsistentTheory
      (match decodeInj fF n with
      | some φ => lindenbaumFormulaStep (lindenbaumChain fF fR s n) φ
      | none => lindenbaumChain fF fR s n) := by
    cases decodeInj fF n with
    | none => exact ih
    | some φ => exact isConsistentTheory_lindenbaumFormulaStep ih φ
  cases decodeInj fR n with
  | none => exact hsub₁
  | some q => exact Set.Subset.trans hsub₁ (subset_lindenbaumRUStep h₁.isTheory q)

private lemma monotone_lindenbaumChain [Inhabited P]
    (fF : Formula P I → ℕ) (fR : AdmissibleForm P I × I × Formula P I → ℕ)
    {s : Set (Formula P I)} (hs : IsConsistentTheory s) :
    Monotone (lindenbaumChain fF fR s) :=
  monotone_nat_of_le_succ (subset_lindenbaumChain_succ fF fR hs)

/-- Lindenbaum's Lemma for $\mathbb{LUT}$: over countable variable and agent types, every
consistent theory can be extended to a maximal consistent theory. -/
theorem exists_isMaximalConsistentTheory_superset [Inhabited P] [Countable P] [Countable I]
    {s : Set (Formula P I)} (hs : IsConsistentTheory s) :
    ∃ t : Set (Formula P I), s ⊆ t ∧ IsMaximalConsistentTheory t := by
  obtain ⟨fF, hfF⟩ := exists_injective_nat (Formula P I)
  obtain ⟨fR, hfR⟩ := exists_injective_nat (AdmissibleForm P I × I × Formula P I)
  let chain := lindenbaumChain fF fR s
  let t : Set (Formula P I) := ⋃ n : ℕ, chain n
  have hmono : Monotone chain := monotone_lindenbaumChain fF fR hs
  have hcons : ∀ n : ℕ, IsConsistentTheory (chain n) :=
    isConsistentTheory_lindenbaumChain fF fR hs
  have hsub : ∀ n : ℕ, chain n ⊆ t := fun n ↦ Set.subset_iUnion chain n
  have hst : s ⊆ t := hsub 0
  have hThm : Theorems P I ⊆ t := Set.Subset.trans (theorems_subset_of_isTheory hs.isTheory) hst
  have hMP : IsMPClosed t := by
    intro φ ψ hφ hψ
    rcases Set.mem_iUnion.mp hφ with ⟨n₁, hn₁⟩
    rcases Set.mem_iUnion.mp hψ with ⟨n₂, hn₂⟩
    let m := max n₁ n₂
    have hφm : φ ∈ chain m := hmono (le_max_left n₁ n₂) hn₁
    have hψm : φ.imp ψ ∈ chain m := hmono (le_max_right n₁ n₂) hn₂
    exact hsub m ((hcons m).isTheory.mp hφm hψm)
  have hConsistent : IsConsistent t := by
    intro hbot
    rcases Set.mem_iUnion.mp hbot with ⟨n, hn⟩
    exact (hcons n).isConsistent hn
  have hRU : IsRUClosed t := by
    intro η i χ hAll
    let n := fR (η, i, χ)
    have hstage := hcons n
    let T₁ := match decodeInj fF n with
      | some φ => lindenbaumFormulaStep (chain n) φ
      | none => chain n
    have hT₁ : IsConsistentTheory T₁ := by
      dsimp only [T₁]
      cases decodeInj fF n with
      | none => exact hstage
      | some φ => exact isConsistentTheory_lindenbaumFormulaStep hstage φ
    have hdecR : decodeInj fR n = some (η, i, χ) := decodeInj_apply hfR (η, i, χ)
    have hstep : chain (n + 1) = lindenbaumRUStep T₁ (η, i, χ) := by
      change (match decodeInj fR n with
        | some q => lindenbaumRUStep T₁ q
        | none => T₁) = lindenbaumRUStep T₁ (η, i, χ)
      rw [hdecR]
    rcases mem_or_exists_neg_mem_lindenbaumRUStep hT₁.isTheory η i χ with
      hpos | ⟨ψ, hψEL, hneg⟩
    · exact hsub (n + 1) (hstep ▸ hpos)
    · have hneg_t : (η.apply (χ.and (.announce ψ (Formula.know i χ).neg))).neg ∈ t :=
        hsub (n + 1) (hstep ▸ hneg)
      have hpos_t : η.apply (χ.and (.announce ψ (Formula.know i χ).neg)) ∈ t := hAll ψ hψEL
      rcases Set.mem_iUnion.mp hneg_t with ⟨n₁, hn₁⟩
      rcases Set.mem_iUnion.mp hpos_t with ⟨n₂, hn₂⟩
      let m := max n₁ n₂
      exact False.elim (IsMaximalConsistentTheory.not_mem_and_neg_mem (hcons m).isTheory
        (hcons m).isConsistent _ (hmono (le_max_right n₁ n₂) hn₂)
        (hmono (le_max_left n₁ n₂) hn₁))
  have hMax : IsMaximal t := by
    intro φ
    let n := fF φ
    have hstage := hcons n
    have hT₁ : φ ∈ lindenbaumFormulaStep (chain n) φ ∨
        φ.neg ∈ lindenbaumFormulaStep (chain n) φ :=
      mem_or_neg_mem_lindenbaumFormulaStep hstage.isTheory φ
    have hdecF : decodeInj fF n = some φ := decodeInj_apply hfF φ
    have hsub₁ : lindenbaumFormulaStep (chain n) φ ⊆ chain (n + 1) := by
      let T₁ := match decodeInj fF n with
        | some ψ => lindenbaumFormulaStep (chain n) ψ
        | none => chain n
      have hT₁_eq : T₁ = lindenbaumFormulaStep (chain n) φ := by
        dsimp only [T₁]
        rw [hdecF]
      have h₁ : IsConsistentTheory T₁ := by
        rw [hT₁_eq]
        exact isConsistentTheory_lindenbaumFormulaStep hstage φ
      change lindenbaumFormulaStep (chain n) φ ⊆
        match decodeInj fR n with
        | some q => lindenbaumRUStep T₁ q
        | none => T₁
      rw [← hT₁_eq]
      cases decodeInj fR n with
      | none => exact Set.Subset.rfl
      | some q => exact subset_lindenbaumRUStep h₁.isTheory q
    rcases hT₁ with h | h
    · exact Or.inl (hsub (n + 1) (hsub₁ h))
    · exact Or.inr (hsub (n + 1) (hsub₁ h))
  exact ⟨t, hst, ⟨⟨hThm, hMP, hRU⟩, hConsistent, hMax⟩⟩

end Papers.arxiv_2310_05777
