module

public import Papers.arxiv_2310_05777.Countermodels
public import Papers.arxiv_2310_05777.Theories

/-!
# Canonical Model, Complexity Measure, Truth Lemma, and Completeness of $\mathbb{LUT}$

This module formalizes Section 5 ("Completeness") of Jie Fan,
*Unknown Truths and Unknowable Truths* (`arXiv:2310.05777v1`).

## Main declarations

- `Papers.arxiv_2310_05777.canonicalStates`, `Papers.arxiv_2310_05777.knowProjection`,
  `Papers.arxiv_2310_05777.canonicalFrame`, `Papers.arxiv_2310_05777.canonicalModel`,
  `Papers.arxiv_2310_05777.nonempty_canonicalStates`,
  `Papers.arxiv_2310_05777.exists_pair_ne_canonicalStates`: the canonical model
  $\mathcal{M}^c = \langle S^c, \{R^c_i \mid i \in \mathbf{I}\}, V^c \rangle$ over maximal
  consistent theories $S^c$, together with reflexivity, nonemptiness, and nontriviality of $S^c$.
- `Papers.arxiv_2310_05777.isConsistentTheory_knowProjection`: $\lambda_i(s)$ is a consistent
  theory whenever $s \in S^c$.
- `Papers.arxiv_2310_05777.know_mem_iff_forall_canonicalRel`: for $s \in S^c$,
  $\textit{K}_i\psi \in s \iff \forall t \in S^c, s R^c_i t \to \psi \in t$.
- `Papers.arxiv_2310_05777.Formula.size`, `Papers.arxiv_2310_05777.Formula.uDepth`,
  `Papers.arxiv_2310_05777.Formula.ComplexityLt`,
  `Papers.arxiv_2310_05777.Formula.wellFounded_complexityLt`: formula size $S(\varphi)$,
  $U$-depth $d_U(\varphi)$, and the well-founded lexicographic complexity order
  $c(\varphi) < c(\psi)$.
- `Papers.arxiv_2310_05777.Formula.complexityLt_neg` through
  `Papers.arxiv_2310_05777.Formula.complexityLt_unknowable_right`: all 10 items
  (14 inequalities) of the complexity comparison proposition.
- `Papers.arxiv_2310_05777.canonicalModel_satisfies_iff_mem`: the Truth Lemma, showing that for
  all $s \in S^c$ and $\varphi \in \mathbf{LUT}$,
  $\mathcal{M}^c, s \vDash \varphi \iff \varphi \in s$.
- `Papers.arxiv_2310_05777.Formula.Valid.proves`,
  `Papers.arxiv_2310_05777.Formula.valid_iff_proves`,
  `Papers.arxiv_2310_05777.Formula.Valid.validOnFrame_univ`: soundness and completeness of
  $\mathbb{LUT}$ with respect to all reflexive frames ($\vDash \varphi \iff \vdash \varphi$),
  including transfer across arbitrary frame universes.
- `Papers.arxiv_2310_05777.Formula.syntactic_fitch_paradox`: syntactic proof of Fitch's paradox
  of knowability.

## Source correspondence

- `Unknown_Truths_and_Unknowable_Truths.tex`
  (Section 5, *Completeness*, lines 731–955):
  - Definition 24 (lines 735–748): `canonicalStates`, `knowProjection`, `canonicalFrame`,
    `canonicalModel`, `mem_canonicalFrame_rel_iff_forall`, `isReflexive_canonicalFrame`,
    `nonempty_canonicalStates`.
  - Proposition 25 (lines 750–762):
    `isConsistentTheory_knowProjection`.
  - Proposition 26 (lines 764–776):
    `know_mem_iff_forall_canonicalRel`.
  - Definition 27 (lines 779–810): `Formula.size`, `Formula.uDepth`,
    `Formula.ComplexityLt`, `Formula.size_pos`, `Formula.size_imp`, `Formula.uDepth_imp`,
    `Formula.IsEL.uDepth_eq_zero`.
  - Proposition 28 (lines 814–845): `Formula.complexityLt_neg` through
    `Formula.complexityLt_unknowable_right`.
  - Lemma 29 (Truth Lemma, lines 848–939): `canonicalModel_satisfies_iff_mem`.
  - Theorem 30 (lines 942–944): `Formula.Valid.proves`,
    `Formula.valid_iff_proves`.
  - Proposition 31 (lines 948–954): `Formula.syntactic_fitch_paradox`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2310_05777

universe u v w

variable {P : Type u} {I : Type v}

/-! ### The Canonical Model $\mathcal{M}^c$ -/

/-- The canonical state domain $S^c = \{s \mid s \text{ is a maximal consistent theory for }
\mathbb{LUT}\}$. -/
@[expose, nolint defsWithUnderscore]
def canonicalStates (P : Type u) (I : Type v) [Inhabited P] : Set (Set (Formula P I)) :=
  {s | IsMaximalConsistentTheory s}

/-- Definitional expansion of `canonicalStates`. -/
lemma canonicalStates_def (P : Type u) (I : Type v) [Inhabited P] :
    canonicalStates P I = {s | IsMaximalConsistentTheory s} := rfl

@[simp, grind =]
lemma mem_canonicalStates_iff [Inhabited P] (s : Set (Formula P I)) :
    s ∈ canonicalStates P I ↔ IsMaximalConsistentTheory s := Iff.rfl

/-- Knowledge projection $\lambda_i(s) = \{\varphi \mid \textit{K}_i\varphi \in s\}$. -/
@[expose, nolint defsWithUnderscore]
def knowProjection (i : I) (s : Set (Formula P I)) : Set (Formula P I) :=
  {φ | Formula.know i φ ∈ s}

/-- Definitional expansion of `knowProjection`. -/
lemma knowProjection_def (i : I) (s : Set (Formula P I)) :
    knowProjection i s = {φ | Formula.know i φ ∈ s} := rfl

@[simp, grind =]
lemma mem_knowProjection_iff (i : I) (s : Set (Formula P I)) (φ : Formula P I) :
    φ ∈ knowProjection i s ↔ Formula.know i φ ∈ s := Iff.rfl

/-- The canonical frame $\langle S^c, \{R^c_i \mid i \in \mathbf{I}\} \rangle$ where
$s R^c_i t \iff \lambda_i(s) \subseteq t$. -/
@[expose, nolint defsWithUnderscore]
def canonicalFrame (P : Type u) (I : Type v) [Inhabited P] :
    Frame (Set (Formula P I)) I where
  states := canonicalStates P I
  rel := fun i ↦ {(s, t) | knowProjection i s ⊆ t}

@[simp, grind =]
lemma canonicalFrame_states [Inhabited P] :
    (canonicalFrame P I).states = canonicalStates P I := rfl

@[simp, grind =]
lemma mem_canonicalFrame_rel_iff [Inhabited P] (i : I) (s t : Set (Formula P I)) :
    (s, t) ∈ (canonicalFrame P I).rel i ↔ knowProjection i s ⊆ t := Iff.rfl

/-- Equivalent characterization of $R^c_i$: $s R^c_i t$ iff for all $\varphi$, if
$\textit{K}_i\varphi \in s$, then $\varphi \in t$. -/
theorem mem_canonicalFrame_rel_iff_forall [Inhabited P] (i : I) (s t : Set (Formula P I)) :
    (s, t) ∈ (canonicalFrame P I).rel i ↔ ∀ φ : Formula P I, Formula.know i φ ∈ s → φ ∈ t :=
  Iff.rfl

/-- The canonical model $\mathcal{M}^c = \langle S^c, \{R^c_i \mid i \in \mathbf{I}\}, V^c \rangle$
with $V^c(p) = \{s \in S^c \mid p \in s\}$. -/
@[expose, nolint defsWithUnderscore]
def canonicalModel (P : Type u) (I : Type v) [Inhabited P] :
    Model (Set (Formula P I)) P I where
  toFrame := canonicalFrame P I
  val := fun p ↦ {s ∈ canonicalStates P I | Formula.var p ∈ s}

@[simp, grind =]
lemma canonicalModel_states [Inhabited P] :
    (canonicalModel P I).states = canonicalStates P I := rfl

@[simp, grind =]
lemma mem_canonicalModel_rel_iff [Inhabited P] (i : I) (s t : Set (Formula P I)) :
    (s, t) ∈ (canonicalModel P I).rel i ↔ knowProjection i s ⊆ t := Iff.rfl

@[simp, grind =]
lemma mem_canonicalModel_val_iff [Inhabited P] (p : P) (s : Set (Formula P I)) :
    s ∈ (canonicalModel P I).val p ↔ s ∈ canonicalStates P I ∧ Formula.var p ∈ s := Iff.rfl

/-- The canonical frame is reflexive on $S^c$ by axiom `T` ($\textit{K}_i\varphi \to \varphi$). -/
theorem isReflexive_canonicalFrame [Inhabited P] : (canonicalFrame P I).IsReflexive := by
  intro i s hs φ hφ
  exact hs.isTheory.mp hφ (hs.isTheory.proves_mem (Formula.Proves.t i φ))

/-- The canonical model $\mathcal{M}^c$ is reflexive on $S^c$. -/
theorem isReflexive_canonicalModel [Inhabited P] : (canonicalModel P I).IsReflexive :=
  isReflexive_canonicalFrame

/-- The canonical state domain $S^c$ is nonempty when `P` is inhabited and `P`, `I` are
countable. -/
theorem nonempty_canonicalStates [Inhabited P] [Countable P] [Countable I] :
    (canonicalStates P I).Nonempty := by
  obtain ⟨s, _, hs⟩ := exists_isMaximalConsistentTheory_superset
    (isConsistentTheory_theorems (P := P) (I := I))
  exact ⟨s, hs⟩

/-- Non-vacuity and nontriviality of the canonical model: there exist two distinct maximal
consistent theories in $S^c$ (one containing `var default` and one containing `(var default).neg`).
-/
theorem exists_pair_ne_canonicalStates [Inhabited P] [Countable P] [Countable I] :
    ∃ s₁ ∈ canonicalStates P I, ∃ s₂ ∈ canonicalStates P I, s₁ ≠ s₂ := by
  have hnot_pos : (Formula.var (default : P) : Formula P I).neg ∉ Theorems P I := by
    intro h
    let M : Model Unit P I :=
      { states := Set.univ, rel := fun _ ↦ SetRel.id, val := fun _ ↦ Set.univ }
    have hM : M.IsReflexive := fun _ _ _ ↦ rfl
    exact (Model.satisfies_neg.mp (h.satisfies hM (Set.mem_univ ()))) (Set.mem_univ ())
  have hnot_neg : (Formula.var (default : P) : Formula P I).neg.neg ∉ Theorems P I := by
    intro h
    let M : Model Unit P I := { states := Set.univ, rel := fun _ ↦ SetRel.id, val := fun _ ↦ ∅ }
    have hM : M.IsReflexive := fun _ _ _ ↦ rfl
    have hsat := h.satisfies hM (Set.mem_univ ())
    rw [Model.satisfies_neg, Model.satisfies_neg, Classical.not_not] at hsat
    exact hsat
  have hcons₁ : IsConsistentTheory (extendTheory (Theorems P I) (Formula.var default)) :=
    (isConsistentTheory_extendTheory_iff isTheory_theorems _).mpr hnot_pos
  have hcons₂ : IsConsistentTheory (extendTheory (Theorems P I) (Formula.var default).neg) :=
    (isConsistentTheory_extendTheory_iff isTheory_theorems _).mpr hnot_neg
  obtain ⟨s₁, hsub₁, hs₁⟩ := exists_isMaximalConsistentTheory_superset hcons₁
  obtain ⟨s₂, hsub₂, hs₂⟩ := exists_isMaximalConsistentTheory_superset hcons₂
  refine ⟨s₁, hs₁, s₂, hs₂, fun heq ↦ ?_⟩
  have h1 : Formula.var (default : P) ∈ s₁ :=
    hsub₁ (self_mem_extendTheory isTheory_theorems _)
  have h2 : (Formula.var (default : P)).neg ∈ s₁ :=
    heq ▸ hsub₂ (self_mem_extendTheory isTheory_theorems _)
  exact IsMaximalConsistentTheory.not_mem_and_neg_mem hs₁.isTheory hs₁.isConsistent _ h1 h2

/-! ### Properties of $\lambda_i(s)$ and $R^c_i$ -/

/-- If $s$ is a theory, then $\lambda_i(s) = \{\varphi \mid \textit{K}_i\varphi \in s\}$ is a
theory. -/
theorem isTheory_knowProjection {s : Set (Formula P I)} (hs : IsTheory s) (i : I) :
    IsTheory (knowProjection i s) := by
  refine ⟨?_, ?_, ?_⟩
  · intro φ hφ
    exact hs.proves_mem (Formula.Proves.gen i hφ)
  · intro φ ψ hφ hφψ
    simp only [mem_knowProjection_iff] at hφ hφψ ⊢
    exact hs.mp hφ (hs.mp hφψ (hs.proves_mem (Formula.Proves.k i φ ψ)))
  · intro η j φ h
    simp only [mem_knowProjection_iff] at h ⊢
    exact hs.ru (AdmissibleForm.know i η) j φ h

/-- If $s$ is a consistent theory, then $\lambda_i(s)$ is consistent. -/
theorem isConsistent_knowProjection [Inhabited P] {s : Set (Formula P I)}
    (hs : IsConsistentTheory s) (i : I) : IsConsistent (knowProjection i s) := by
  intro hbot
  simp only [mem_knowProjection_iff] at hbot
  exact hs.isConsistent
    (hs.isTheory.mp hbot (hs.isTheory.proves_mem (Formula.Proves.t i Formula.bot)))

/-- For every maximal consistent theory $s \in S^c$, $\lambda_i(s)$ is a consistent theory. -/
theorem isConsistentTheory_knowProjection [Inhabited P] {s : Set (Formula P I)}
    (hs : s ∈ canonicalStates P I) (i : I) :
    IsConsistentTheory (knowProjection i s) :=
  ⟨isTheory_knowProjection hs.isTheory i, isConsistent_knowProjection hs.isConsistentTheory i⟩

/-- Canonical accessibility characterization: for $s \in S^c$, $\textit{K}_i\psi \in s$ if and
only if for all $t \in S^c$ with $s R^c_i t$, we have $\psi \in t$. -/
theorem know_mem_iff_forall_canonicalRel [Inhabited P] [Countable P] [Countable I]
    {s : Set (Formula P I)} (hs : s ∈ canonicalStates P I) (i : I) (ψ : Formula P I) :
    Formula.know i ψ ∈ s ↔
      ∀ t ∈ canonicalStates P I, (s, t) ∈ (canonicalModel P I).rel i → ψ ∈ t := by
  constructor
  · intro hψ t _ hst
    exact hst hψ
  · intro hAll
    by_contra hnot
    have hLam : IsConsistentTheory (knowProjection i s) :=
      isConsistentTheory_knowProjection hs i
    have hψ_not_lam : ψ ∉ knowProjection i s := hnot
    have hnn_not_lam : ψ.neg.neg ∉ knowProjection i s := by
      intro hnn
      exact hψ_not_lam ((hLam.isTheory.neg_neg_mem_iff ψ).mp hnn)
    have hext_cons : IsConsistentTheory (extendTheory (knowProjection i s) ψ.neg) :=
      (isConsistentTheory_extendTheory_iff hLam.isTheory ψ.neg).mpr hnn_not_lam
    obtain ⟨t, hsub, ht⟩ := exists_isMaximalConsistentTheory_superset hext_cons
    have hlam_sub : knowProjection i s ⊆ t :=
      Set.Subset.trans (subset_extendTheory hLam.isTheory ψ.neg) hsub
    have hneg_mem : ψ.neg ∈ t :=
      hsub (self_mem_extendTheory hLam.isTheory ψ.neg)
    have hψ_mem : ψ ∈ t := hAll t ht hlam_sub
    exact IsMaximalConsistentTheory.not_mem_and_neg_mem ht.isTheory ht.isConsistent ψ
      hψ_mem hneg_mem

/-! ### Formula Size, $U$-Depth, and Complexity Order -/

namespace Formula

/-- The size $S(\varphi)$ of a formula $\varphi \in \mathbf{LUT}$. -/
@[expose, nolint defsWithUnderscore]
def size : Formula P I → ℕ
  | var _ => 1
  | neg φ => φ.size + 1
  | and φ ψ => φ.size + ψ.size + 1
  | know _ φ => φ.size + 1
  | announce φ ψ => (5 + φ.size) * ψ.size
  | unknowable _ φ => φ.size + 1

@[simp, grind =] lemma size_var (p : P) : (var p : Formula P I).size = 1 := rfl
@[simp, grind =] lemma size_neg (φ : Formula P I) : φ.neg.size = φ.size + 1 := rfl
@[simp, grind =] lemma size_and (φ ψ : Formula P I) :
    (φ.and ψ).size = φ.size + ψ.size + 1 := rfl
@[simp, grind =] lemma size_know (i : I) (φ : Formula P I) : (know i φ).size = φ.size + 1 := rfl
@[simp, grind =] lemma size_announce (φ ψ : Formula P I) :
    (announce φ ψ).size = (5 + φ.size) * ψ.size := rfl
@[simp, grind =] lemma size_unknowable (i : I) (φ : Formula P I) :
    (unknowable i φ).size = φ.size + 1 := rfl

/-- The size $S(\varphi)$ of every formula $\varphi$ is a positive natural number. -/
theorem size_pos (φ : Formula P I) : 0 < φ.size := by
  induction φ with
  | var _ => simp
  | neg _ _ => simp
  | and _ _ _ _ => simp
  | know _ _ _ => simp
  | announce φ ψ _ ihψ =>
    simp only [size_announce]
    exact Nat.mul_pos (by omega) ihψ
  | unknowable _ _ _ => simp

/-- Computed size of material implication: $S(\varphi \to \psi) = S(\varphi) + S(\psi) + 3$. -/
@[simp, grind =]
theorem size_imp (φ ψ : Formula P I) : (φ.imp ψ).size = φ.size + ψ.size + 3 := by
  simp only [imp_def, size_neg, size_and]
  omega

/-- The $U$-depth $d_U(\varphi)$ of a formula $\varphi \in \mathbf{LUT}$. -/
@[expose, nolint defsWithUnderscore]
def uDepth : Formula P I → ℕ
  | var _ => 0
  | neg φ => φ.uDepth
  | and φ ψ => max φ.uDepth ψ.uDepth
  | know _ φ => φ.uDepth
  | announce φ ψ => φ.uDepth + ψ.uDepth
  | unknowable _ φ => φ.uDepth + 1

@[simp, grind =] lemma uDepth_var (p : P) : (var p : Formula P I).uDepth = 0 := rfl
@[simp, grind =] lemma uDepth_neg (φ : Formula P I) : φ.neg.uDepth = φ.uDepth := rfl
@[simp, grind =] lemma uDepth_and (φ ψ : Formula P I) :
    (φ.and ψ).uDepth = max φ.uDepth ψ.uDepth := rfl
@[simp, grind =] lemma uDepth_know (i : I) (φ : Formula P I) :
    (know i φ).uDepth = φ.uDepth := rfl
@[simp, grind =] lemma uDepth_announce (φ ψ : Formula P I) :
    (announce φ ψ).uDepth = φ.uDepth + ψ.uDepth := rfl
@[simp, grind =] lemma uDepth_unknowable (i : I) (φ : Formula P I) :
    (unknowable i φ).uDepth = φ.uDepth + 1 := rfl

/-- Computed $U$-depth of material implication:
$d_U(\varphi \to \psi) = \max\{d_U(\varphi), d_U(\psi)\}$. -/
@[simp, grind =]
theorem uDepth_imp (φ ψ : Formula P I) :
    (φ.imp ψ).uDepth = max φ.uDepth ψ.uDepth := by
  simp [imp_def]

/-- Every epistemic logic formula $\varphi \in \mathbf{EL}$ has $U$-depth $0$:
$d_U(\varphi) = 0$. -/
theorem IsEL.uDepth_eq_zero {φ : Formula P I} (hφ : φ.IsEL) : φ.uDepth = 0 := by
  induction φ with
  | var _ => rfl
  | neg φ ih => exact ih hφ
  | and φ ψ ihφ ihψ =>
    simp only [uDepth_and, ihφ hφ.1, ihψ hφ.2, max_self]
  | know _ φ ih => exact ih hφ
  | announce _ _ => exact False.elim hφ
  | unknowable _ _ => exact False.elim hφ

/-- A formula $\varphi$ is *less complex than* $\psi$, denoted $c(\varphi) < c(\psi)$, if either
$d_U(\varphi) < d_U(\psi)$, or $d_U(\varphi) = d_U(\psi)$ and $S(\varphi) < S(\psi)$. -/
@[expose, nolint defsWithUnderscore]
def ComplexityLt (φ ψ : Formula P I) : Prop :=
  φ.uDepth < ψ.uDepth ∨ (φ.uDepth = ψ.uDepth ∧ φ.size < ψ.size)

/-- Definitional expansion of `Formula.ComplexityLt`. -/
lemma complexityLt_def (φ ψ : Formula P I) :
    ComplexityLt φ ψ = (φ.uDepth < ψ.uDepth ∨ (φ.uDepth = ψ.uDepth ∧ φ.size < ψ.size)) := rfl

@[simp, grind =]
lemma complexityLt_iff (φ ψ : Formula P I) :
    ComplexityLt φ ψ ↔ φ.uDepth < ψ.uDepth ∨ (φ.uDepth = ψ.uDepth ∧ φ.size < ψ.size) := Iff.rfl

lemma complexityLt_iff_prodLex (φ ψ : Formula P I) :
    ComplexityLt φ ψ ↔
      Prod.Lex (· < ·) (· < ·) (φ.uDepth, φ.size) (ψ.uDepth, ψ.size) := by
  rw [Prod.lex_iff]
  rfl

/-- The complexity relation $c(\varphi) < c(\psi)$ is well-founded on $\mathbf{LUT}$. -/
theorem wellFounded_complexityLt :
    WellFounded (ComplexityLt : Formula P I → Formula P I → Prop) := by
  refine Subrelation.wf (r := InvImage (Prod.Lex (· < ·) (· < ·))
    (fun φ : Formula P I ↦ (φ.uDepth, φ.size))) ?_ ?_
  · intro φ ψ h
    exact (complexityLt_iff_prodLex φ ψ).mp h
  · exact InvImage.wf _ (WellFounded.prod_lex wellFounded_lt wellFounded_lt)

/-- Complexity inequality for negation: $c(\psi) < c(\neg\psi)$. -/
theorem complexityLt_neg (ψ : Formula P I) : ComplexityLt ψ ψ.neg :=
  Or.inr ⟨rfl, by simp⟩

/-- Complexity inequality for the left conjunct: $c(\psi) < c(\psi \land \chi)$. -/
theorem complexityLt_and_left (ψ χ : Formula P I) : ComplexityLt ψ (ψ.and χ) := by
  by_cases h : ψ.uDepth < χ.uDepth
  · exact Or.inl (by simp [Nat.max_eq_right (le_of_lt h), h])
  · exact Or.inr ⟨by simp [Nat.max_eq_left (not_lt.mp h)], by simp; omega⟩

/-- Complexity inequality for the right conjunct: $c(\chi) < c(\psi \land \chi)$. -/
theorem complexityLt_and_right (ψ χ : Formula P I) : ComplexityLt χ (ψ.and χ) := by
  by_cases h : χ.uDepth < ψ.uDepth
  · exact Or.inl (by simp [Nat.max_eq_left (le_of_lt h), h])
  · exact Or.inr ⟨by simp [Nat.max_eq_right (not_lt.mp h)], by simp; omega⟩

/-- Complexity inequality for knowledge: $c(\psi) < c(\textit{K}_i\psi)$. -/
theorem complexityLt_know (i : I) (ψ : Formula P I) : ComplexityLt ψ (know i ψ) :=
  Or.inr ⟨rfl, by simp⟩

/-- Complexity inequality for announcing over an atom: $c(\psi \to p) < c([\psi]p)$. -/
theorem complexityLt_announce_var (ψ : Formula P I) (p : P) :
    ComplexityLt (ψ.imp (var p)) (announce ψ (var p)) :=
  Or.inr ⟨by simp, by simp; omega⟩

/-- Complexity inequality for announcing over negation:
$c(\psi \to \neg[\psi]\chi) < c([\psi]\neg\chi)$. -/
theorem complexityLt_announce_neg (ψ χ : Formula P I) :
    ComplexityLt (ψ.imp (announce ψ χ).neg) (announce ψ χ.neg) := by
  refine Or.inr ⟨by simp, ?_⟩
  simp only [size_imp, size_neg, size_announce, Nat.mul_add, Nat.mul_one]
  omega

/-- Complexity inequality for announcing over the left conjunct:
$c([\psi]\chi_1) < c([\psi](\chi_1 \land \chi_2))$. -/
theorem complexityLt_announce_and_left (ψ χ₁ χ₂ : Formula P I) :
    ComplexityLt (announce ψ χ₁) (announce ψ (χ₁.and χ₂)) := by
  by_cases h : χ₁.uDepth < χ₂.uDepth
  · refine Or.inl ?_
    simp only [uDepth_announce, uDepth_and, Nat.max_eq_right (le_of_lt h)]
    omega
  · refine Or.inr ⟨?_, ?_⟩
    · simp only [uDepth_announce, uDepth_and, Nat.max_eq_left (not_lt.mp h)]
    · simp only [size_announce, size_and]
      exact Nat.mul_lt_mul_of_pos_left (by omega) (by omega)

/-- Complexity inequality for announcing over the right conjunct:
$c([\psi]\chi_2) < c([\psi](\chi_1 \land \chi_2))$. -/
theorem complexityLt_announce_and_right (ψ χ₁ χ₂ : Formula P I) :
    ComplexityLt (announce ψ χ₂) (announce ψ (χ₁.and χ₂)) := by
  by_cases h : χ₂.uDepth < χ₁.uDepth
  · refine Or.inl ?_
    simp only [uDepth_announce, uDepth_and, Nat.max_eq_left (le_of_lt h)]
    omega
  · refine Or.inr ⟨?_, ?_⟩
    · simp only [uDepth_announce, uDepth_and, Nat.max_eq_right (not_lt.mp h)]
    · simp only [size_announce, size_and]
      exact Nat.mul_lt_mul_of_pos_left (by omega) (by omega)

/-- Complexity inequality for announcing over knowledge:
$c(\psi \to \textit{K}_i[\psi]\chi) < c([\psi]\textit{K}_i\chi)$. -/
theorem complexityLt_announce_know (ψ : Formula P I) (i : I) (χ : Formula P I) :
    ComplexityLt (ψ.imp (know i (announce ψ χ))) (announce ψ (know i χ)) := by
  refine Or.inr ⟨by simp, ?_⟩
  simp only [size_imp, size_know, size_announce, Nat.mul_add, Nat.mul_one]
  omega

/-- Complexity inequality for iterated announcements:
$c([\psi \land [\psi]\chi]\delta) < c([\psi][\chi]\delta)$. -/
theorem complexityLt_announce_announce (ψ χ δ : Formula P I) :
    ComplexityLt (announce (ψ.and (announce ψ χ)) δ) (announce ψ (announce χ δ)) := by
  refine Or.inr ⟨?_, ?_⟩
  · simp only [uDepth_announce, uDepth_and]
    omega
  · simp only [size_announce, size_and, ← Nat.mul_assoc]
    refine Nat.mul_lt_mul_of_pos_right ?_ (size_pos δ)
    rw [Nat.mul_add]
    omega

/-- Complexity inequality for announcing over $U_i$ (first component):
$c([\psi]\chi) < c([\psi]U_i\chi)$. -/
theorem complexityLt_announce_unknowable_left (ψ : Formula P I) (i : I) (χ : Formula P I) :
    ComplexityLt (announce ψ χ) (announce ψ (unknowable i χ)) := by
  refine Or.inl ?_
  simp only [uDepth_announce, uDepth_unknowable]
  omega

/-- Complexity inequality for announcing over $U_i$ (second component):
$c([\psi][\delta]\neg\textit{K}_i\chi) < c([\psi]U_i\chi)$ for $\delta \in \mathbf{EL}$. -/
theorem complexityLt_announce_unknowable_right (ψ : Formula P I) (i : I) (χ : Formula P I)
    {δ : Formula P I} (hδ : δ.IsEL) :
    ComplexityLt (announce ψ (announce δ (know i χ).neg)) (announce ψ (unknowable i χ)) := by
  refine Or.inl ?_
  simp only [uDepth_announce, uDepth_neg, uDepth_know, uDepth_unknowable, hδ.uDepth_eq_zero]
  omega

/-- Complexity inequality for $U_i$ (first component): $c(\psi) < c(U_i\psi)$. -/
theorem complexityLt_unknowable_left (i : I) (ψ : Formula P I) :
    ComplexityLt ψ (unknowable i ψ) :=
  Or.inl (by simp)

/-- Complexity inequality for $U_i$ (second component):
$c([\chi]\neg\textit{K}_i\psi) < c(U_i\psi)$ for $\chi \in \mathbf{EL}$. -/
theorem complexityLt_unknowable_right (i : I) (ψ : Formula P I) {χ : Formula P I}
    (hχ : χ.IsEL) :
    ComplexityLt (announce χ (know i ψ).neg) (unknowable i ψ) := by
  refine Or.inl ?_
  simp [hχ.uDepth_eq_zero]

end Formula

/-! ### Truth Lemma, Completeness, and Syntactic Fitch's Paradox -/

private lemma announce_and_mem_of_announce_unknowable_mem {s : Set (Formula P I)}
    (hs : IsTheory s) (ψ : Formula P I) (i : I) (χ : Formula P I) {δ : Formula P I}
    (hδ : δ.IsEL) (h : Formula.announce ψ (.unknowable i χ) ∈ s) :
    Formula.announce ψ (χ.and (.announce δ (Formula.know i χ).neg)) ∈ s := by
  have hau : Formula.Proves
      ((Formula.unknowable i χ).imp (χ.and (.announce δ (Formula.know i χ).neg))) :=
    Formula.Proves.au i χ hδ
  have hgena : Formula.Proves
      (.announce ψ ((Formula.unknowable i χ).imp (χ.and (.announce δ (Formula.know i χ).neg)))) :=
    Formula.Proves.gena ψ hau
  have hka : Formula.Proves
      ((Formula.announce ψ
          ((Formula.unknowable i χ).imp (χ.and (.announce δ (Formula.know i χ).neg)))).imp
        ((Formula.announce ψ (.unknowable i χ)).imp
          (Formula.announce ψ (χ.and (.announce δ (Formula.know i χ).neg))))) :=
    Formula.Proves.ka ψ (.unknowable i χ) (χ.and (.announce δ (Formula.know i χ).neg))
  exact hs.mp h (hs.proves_mem (Formula.Proves.mp hgena hka))

/-- Truth Lemma for the canonical model $\mathcal{M}^c$: for all $s \in S^c$ and all
$\varphi \in \mathbf{LUT}$, $\mathcal{M}^c, s \vDash \varphi \iff \varphi \in s$. -/
theorem canonicalModel_satisfies_iff_mem [Inhabited P] [Countable P] [Countable I]
    (φ : Formula P I) :
    ∀ {s : Set (Formula P I)}, s ∈ canonicalStates P I →
      ((canonicalModel P I).Satisfies s φ ↔ φ ∈ s) := by
  refine Formula.wellFounded_complexityLt.induction
    (C := fun φ ↦ ∀ {s : Set (Formula P I)}, s ∈ canonicalStates P I →
      ((canonicalModel P I).Satisfies s φ ↔ φ ∈ s))
    φ (fun φ ih s hs ↦ ?_)
  match φ with
  | .var p =>
    simp [hs]
  | .neg ψ =>
    have ihψ := ih ψ (Formula.complexityLt_neg ψ) hs
    simp [ihψ, hs.neg_mem_iff]
  | .and ψ χ =>
    have ihψ := ih ψ (Formula.complexityLt_and_left ψ χ) hs
    have ihχ := ih χ (Formula.complexityLt_and_right ψ χ) hs
    simp [ihψ, ihχ, hs.and_mem_iff]
  | .know i ψ =>
    have ihψ : ∀ {t : Set (Formula P I)}, t ∈ canonicalStates P I →
        ((canonicalModel P I).Satisfies t ψ ↔ ψ ∈ t) :=
      fun ht ↦ ih ψ (Formula.complexityLt_know i ψ) ht
    rw [Model.satisfies_know, know_mem_iff_forall_canonicalRel hs i ψ]
    exact forall₂_congr fun t ht ↦ imp_congr_right fun _ ↦ ihψ ht
  | .announce ψ (.var p) =>
    have hsem : (canonicalModel P I).Satisfies s (.announce ψ (.var p)) ↔
        (canonicalModel P I).Satisfies s (ψ.imp (.var p)) :=
      Model.satisfies_iff.mp (Formula.satisfies_axiom_ap (canonicalModel P I) s ψ p)
    have ih' := ih (ψ.imp (.var p)) (Formula.complexityLt_announce_var ψ p) hs
    have hsyn : Formula.announce ψ (.var p) ∈ s ↔ ψ.imp (.var p) ∈ s :=
      hs.isTheory.mem_iff_of_iff_mem (hs.isTheory.proves_mem (Formula.Proves.ap ψ p))
    exact hsem.trans (ih'.trans hsyn.symm)
  | .announce ψ (.neg χ) =>
    have hsem : (canonicalModel P I).Satisfies s (.announce ψ (.neg χ)) ↔
        (canonicalModel P I).Satisfies s (ψ.imp (Formula.announce ψ χ).neg) :=
      Model.satisfies_iff.mp (Formula.satisfies_axiom_an (canonicalModel P I) s ψ χ)
    have ih' := ih (ψ.imp (Formula.announce ψ χ).neg) (Formula.complexityLt_announce_neg ψ χ) hs
    have hsyn : Formula.announce ψ (.neg χ) ∈ s ↔ ψ.imp (Formula.announce ψ χ).neg ∈ s :=
      hs.isTheory.mem_iff_of_iff_mem (hs.isTheory.proves_mem (Formula.Proves.an ψ χ))
    exact hsem.trans (ih'.trans hsyn.symm)
  | .announce ψ (.and χ₁ χ₂) =>
    have hsem : (canonicalModel P I).Satisfies s (.announce ψ (.and χ₁ χ₂)) ↔
        (canonicalModel P I).Satisfies s ((Formula.announce ψ χ₁).and (.announce ψ χ₂)) :=
      Model.satisfies_iff.mp (Formula.satisfies_axiom_ac (canonicalModel P I) s ψ χ₁ χ₂)
    have ih₁ := ih (Formula.announce ψ χ₁) (Formula.complexityLt_announce_and_left ψ χ₁ χ₂) hs
    have ih₂ := ih (Formula.announce ψ χ₂) (Formula.complexityLt_announce_and_right ψ χ₁ χ₂) hs
    have hsyn : Formula.announce ψ (.and χ₁ χ₂) ∈ s ↔
        (Formula.announce ψ χ₁).and (.announce ψ χ₂) ∈ s :=
      hs.isTheory.mem_iff_of_iff_mem (hs.isTheory.proves_mem (Formula.Proves.ac ψ χ₁ χ₂))
    rw [hsem, Model.satisfies_and, ih₁, ih₂, hsyn, hs.and_mem_iff]
  | .announce ψ (.know i χ) =>
    have hsem : (canonicalModel P I).Satisfies s (.announce ψ (.know i χ)) ↔
        (canonicalModel P I).Satisfies s (ψ.imp (.know i (.announce ψ χ))) :=
      Model.satisfies_iff.mp (Formula.satisfies_axiom_ak (canonicalModel P I) s ψ i χ)
    have ih' := ih (ψ.imp (.know i (.announce ψ χ))) (Formula.complexityLt_announce_know ψ i χ) hs
    have hsyn : Formula.announce ψ (.know i χ) ∈ s ↔ ψ.imp (.know i (.announce ψ χ)) ∈ s :=
      hs.isTheory.mem_iff_of_iff_mem (hs.isTheory.proves_mem (Formula.Proves.ak ψ i χ))
    exact hsem.trans (ih'.trans hsyn.symm)
  | .announce ψ (.announce χ δ) =>
    have hsem : (canonicalModel P I).Satisfies s (.announce ψ (.announce χ δ)) ↔
        (canonicalModel P I).Satisfies s (.announce (ψ.and (.announce ψ χ)) δ) :=
      Model.satisfies_iff.mp (Formula.satisfies_axiom_aa (canonicalModel P I) s ψ χ δ)
    have ih' := ih (.announce (ψ.and (.announce ψ χ)) δ)
      (Formula.complexityLt_announce_announce ψ χ δ) hs
    have hsyn : Formula.announce ψ (.announce χ δ) ∈ s ↔
        Formula.announce (ψ.and (.announce ψ χ)) δ ∈ s :=
      hs.isTheory.mem_iff_of_iff_mem (hs.isTheory.proves_mem (Formula.Proves.aa ψ χ δ))
    exact hsem.trans (ih'.trans hsyn.symm)
  | .announce ψ (.unknowable i χ) =>
    have hsem : (canonicalModel P I).Satisfies s (.announce ψ (.unknowable i χ)) ↔
        (canonicalModel P I).Satisfies s (.announce ψ χ) ∧
          ∀ δ : Formula P I, δ.IsEL →
            (canonicalModel P I).Satisfies s
              (.announce ψ (.announce δ (Formula.know i χ).neg)) := by
      simp only [Model.satisfies_announce, Model.satisfies_unknowable]
      exact ⟨fun h ↦ ⟨fun hψ ↦ (h hψ).1, fun δ hδ hψ ↦ (h hψ).2 δ hδ⟩,
        fun ⟨h1, h2⟩ hψ ↦ ⟨h1 hψ, fun δ hδ ↦ h2 δ hδ hψ⟩⟩
    have ih₁ := ih (.announce ψ χ) (Formula.complexityLt_announce_unknowable_left ψ i χ) hs
    have ih₂ : ∀ {δ : Formula P I}, δ.IsEL →
        ((canonicalModel P I).Satisfies s (.announce ψ (.announce δ (Formula.know i χ).neg)) ↔
          Formula.announce ψ (.announce δ (Formula.know i χ).neg) ∈ s) :=
      fun hδ ↦ ih _ (Formula.complexityLt_announce_unknowable_right ψ i χ hδ) hs
    rw [hsem, ih₁]
    constructor
    · rintro ⟨hχs, hAll⟩
      refine hs.isTheory.ru (AdmissibleForm.announce ψ .hole) i χ (fun δ hδ ↦ ?_)
      simp only [AdmissibleForm.apply_announce, AdmissibleForm.apply_hole]
      have hδs : Formula.announce ψ (.announce δ (Formula.know i χ).neg) ∈ s :=
        (ih₂ hδ).mp (hAll δ hδ)
      have hac : Formula.announce ψ (χ.and (.announce δ (Formula.know i χ).neg)) ∈ s ↔
          (Formula.announce ψ χ).and (.announce ψ (.announce δ (Formula.know i χ).neg)) ∈ s :=
        hs.isTheory.mem_iff_of_iff_mem (hs.isTheory.proves_mem (Formula.Proves.ac ψ χ _))
      exact hac.mpr ((hs.and_mem_iff _ _).mpr ⟨hχs, hδs⟩)
    · intro hU
      have h0 : Formula.announce ψ
          (χ.and (.announce (Formula.var χ.firstVar) (Formula.know i χ).neg)) ∈ s :=
        announce_and_mem_of_announce_unknowable_mem hs.isTheory ψ i χ
          (Formula.isEL_var χ.firstVar) hU
      have hac0 : Formula.announce ψ
          (χ.and (.announce (Formula.var χ.firstVar) (Formula.know i χ).neg)) ∈ s ↔
          (Formula.announce ψ χ).and
            (.announce ψ (.announce (Formula.var χ.firstVar) (Formula.know i χ).neg)) ∈ s :=
        hs.isTheory.mem_iff_of_iff_mem (hs.isTheory.proves_mem (Formula.Proves.ac ψ χ _))
      have hχs : Formula.announce ψ χ ∈ s := ((hs.and_mem_iff _ _).mp (hac0.mp h0)).1
      refine ⟨hχs, fun δ hδ ↦ (ih₂ hδ).mpr ?_⟩
      have hδ : Formula.announce ψ (χ.and (.announce δ (Formula.know i χ).neg)) ∈ s :=
        announce_and_mem_of_announce_unknowable_mem hs.isTheory ψ i χ hδ hU
      have hacδ : Formula.announce ψ (χ.and (.announce δ (Formula.know i χ).neg)) ∈ s ↔
          (Formula.announce ψ χ).and
            (.announce ψ (.announce δ (Formula.know i χ).neg)) ∈ s :=
        hs.isTheory.mem_iff_of_iff_mem (hs.isTheory.proves_mem (Formula.Proves.ac ψ χ _))
      exact ((hs.and_mem_iff _ _).mp (hacδ.mp hδ)).2
  | .unknowable i ψ =>
    have ih₁ := ih ψ (Formula.complexityLt_unknowable_left i ψ) hs
    have ih₂ : ∀ {χ : Formula P I}, χ.IsEL →
        ((canonicalModel P I).Satisfies s (.announce χ (Formula.know i ψ).neg) ↔
          Formula.announce χ (Formula.know i ψ).neg ∈ s) :=
      fun hχ ↦ ih _ (Formula.complexityLt_unknowable_right i ψ hχ) hs
    rw [Model.satisfies_unknowable, ih₁]
    constructor
    · rintro ⟨hψs, hAll⟩
      refine hs.isTheory.ru AdmissibleForm.hole i ψ (fun χ hχ ↦ ?_)
      simp only [AdmissibleForm.apply_hole, hs.and_mem_iff]
      exact ⟨hψs, (ih₂ hχ).mp (hAll χ hχ)⟩
    · intro hU
      have h0 : ψ.and (.announce (Formula.var ψ.firstVar) (Formula.know i ψ).neg) ∈ s :=
        hs.isTheory.mp hU
          (hs.isTheory.proves_mem (Formula.Proves.au i ψ (Formula.isEL_var ψ.firstVar)))
      refine ⟨((hs.and_mem_iff _ _).mp h0).1, fun χ hχ ↦ (ih₂ hχ).mpr ?_⟩
      have hχs : ψ.and (.announce χ (Formula.know i ψ).neg) ∈ s :=
        hs.isTheory.mp hU (hs.isTheory.proves_mem (Formula.Proves.au i ψ hχ))
      exact ((hs.and_mem_iff _ _).mp hχs).2

namespace Formula

/-- Completeness of $\mathbb{LUT}$: over inhabited countable variable types and countable agent
types, every valid formula $\varphi \in \mathbf{LUT}$ is provable in $\mathbb{LUT}$
(if $\vDash \varphi$, then $\vdash \varphi$). -/
theorem Valid.proves [Inhabited P] [Countable P] [Countable I] {φ : Formula P I}
    (h : φ.Valid) : φ.Proves := by
  by_contra hnot
  have hThm : IsConsistentTheory (Theorems P I) := isConsistentTheory_theorems
  have hnn : φ.neg.neg ∉ Theorems P I := by
    intro hnn_mem
    exact hnot ((hThm.isTheory.neg_neg_mem_iff φ).mp hnn_mem)
  have hext : IsConsistentTheory (extendTheory (Theorems P I) φ.neg) :=
    (isConsistentTheory_extendTheory_iff hThm.isTheory φ.neg).mpr hnn
  obtain ⟨s, hsub, hs⟩ := exists_isMaximalConsistentTheory_superset hext
  have hneg_s : φ.neg ∈ s := hsub (self_mem_extendTheory hThm.isTheory φ.neg)
  have hφ_not_s : φ ∉ s := (hs.neg_mem_iff φ).mp hneg_s
  have hsat : (canonicalModel P I).Satisfies s φ :=
    h.satisfies (canonicalModel P I) isReflexive_canonicalModel hs
  exact hφ_not_s ((canonicalModel_satisfies_iff_mem φ hs).mp hsat)

/-- Soundness and completeness of $\mathbb{LUT}$ with respect to the class of all reflexive frames:
$\vDash \varphi \iff \vdash \varphi$. -/
theorem valid_iff_proves [Inhabited P] [Countable P] [Countable I] (φ : Formula P I) :
    φ.Valid ↔ φ.Proves :=
  ⟨Valid.proves, Proves.valid⟩

/-- Universe-independence of validity: over inhabited countable `P` and countable `I`, validity
over frames in `Type (max u v)` implies validity over every reflexive frame in any universe `w`. -/
theorem Valid.validOnFrame_univ [Inhabited P] [Countable P] [Countable I] {S : Type w}
    {φ : Formula P I} (h : φ.Valid) (F : Frame S I) (hF : F.IsReflexive) :
    F.ValidOnFrame φ :=
  h.proves.validOnFrame F hF

/-- Non-vacuity of unknowable truths in $\mathbb{LUT}$: there exists a formula $\varphi$ such that
$\nvdash \neg U_i\varphi$ (specifically $\varphi = \bullet_i p$). -/
theorem exists_not_proves_neg_unknowable [Inhabited P] (i : I) :
    ∃ φ : Formula P I, ¬ (unknowable i φ).neg.Proves := by
  obtain ⟨φ, hφ⟩ := exists_not_valid_neg_unknowable (P := P) i
  exact ⟨φ, fun h ↦ hφ h.valid⟩

/-- Syntactic Fitch's paradox of knowability: if $\vdash \neg U_i\varphi$ for all $\varphi$, then
$\vdash \neg \bullet_i\varphi$ for all $\varphi$. -/
theorem syntactic_fitch_paradox [Inhabited P] [Countable P] [Countable I] (i : I)
    (h : ∀ φ : Formula P I, (unknowable i φ).neg.Proves) :
    ∀ φ : Formula P I, (φ.unknown i).neg.Proves := by
  intro φ
  have h1 : (unknowable i (φ.unknown i)).neg.Proves := h (φ.unknown i)
  have h2 : ((φ.unknown i).imp (unknowable i (φ.unknown i))).Proves :=
    (valid_unknown_imp_unknowable_unknown i φ).proves
  have htaut : (((φ.unknown i).imp (unknowable i (φ.unknown i))).imp
      ((unknowable i (φ.unknown i)).neg.imp (φ.unknown i).neg)).IsTautology :=
    fun v ↦ by simp; tauto
  exact Proves.mp h1 (Proves.mp h2 (Proves.pl htaut))

end Formula

end Papers.arxiv_2310_05777
