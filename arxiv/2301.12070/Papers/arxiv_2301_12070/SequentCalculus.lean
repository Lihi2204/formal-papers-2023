module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Takahiro Yamada, "Wright's Strict
   Finitistic Logic in the Classical Metatheory: The Propositional Case", arXiv:2301.12070 (v1),
   https://arxiv.org/abs/2301.12070, DOI: https://doi.org/10.1007/s10992-022-09698-w. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2301_12070.KripkeContraction

import PaperLib.Logic.Intuitionistic.Intermediate

/-!
# Strict Finitistic Sequent Calculus $\mathbf{SF}$

Formalization of Section 2.4 of Yamada (2023): the propositional sequent calculus $\mathbf{SF}$
(`SFDeriv`), soundness with respect to $\mathcal{W}$ (`SFDeriv.sound`) and classical Boolean
valuations (`SFDeriv.eval_bool`, `SFDeriv.classicIntProvable_of_empty`), syntactic derivations and
admissible double-negation rules (`SFDeriv.negNegL`, `SFDeriv.negNegR`), $\mathrm{ST}$-stability
(`SFDeriv.of_isST_negNeg`, `SFDeriv.em_of_isST`), admissible $\mathbf{LK}$ implication rules for
$\mathrm{ST}$ formulas (`SFDeriv.impL_st`, `SFDeriv.impR_st`), and Henkin-style completeness via
prime theories and canonical 2-node models (`SFDeriv.exists_primeTheory_extension`,
`SFDeriv.truth_lemma`, `SFDeriv.complete`, `SFDeriv.complete_twoNode`).

## Main declarations

- `Papers.arxiv_2301_12070.SFDeriv`: sequent calculus $\mathbf{SF}$ over `List SFForm`, with
  structural closure lemmas (`SFDeriv.wkL_append`, `SFDeriv.wkR_append`, `SFDeriv.of_subset`,
  `SFDeriv.andR_append`, `SFDeriv.impL_cons`, `SFDeriv.impR_append`, `SFDeriv.cut_head`).
- `Papers.arxiv_2301_12070.SFDeriv.sound`, `Papers.arxiv_2301_12070.SFDeriv.eval_bool`,
  `Papers.arxiv_2301_12070.SFDeriv.classicIntProvable_of_empty`,
  `Papers.arxiv_2301_12070.SFDeriv.classicIntProvable_of_list`: soundness of $\mathbf{SF}$ in
  $\mathcal{W}$ and classical propositional logic.
- `Papers.arxiv_2301_12070.SFDeriv.refl`,
  `Papers.arxiv_2301_12070.SFDeriv.doubleNegIntro`,
  `Papers.arxiv_2301_12070.SFDeriv.tripleNeg`,
  `Papers.arxiv_2301_12070.SFDeriv.imp_to_neg_or_negNeg`,
  `Papers.arxiv_2301_12070.SFDeriv.neg_or_negNeg_to_imp`,
  `Papers.arxiv_2301_12070.SFDeriv.weakEM`, `Papers.arxiv_2301_12070.SFDeriv.dne`,
  `Papers.arxiv_2301_12070.SFDeriv.peirce`, `Papers.arxiv_2301_12070.SFDeriv.negNegL`,
  `Papers.arxiv_2301_12070.SFDeriv.negNegR`, `Papers.arxiv_2301_12070.SFDeriv.negNeg_and_to`,
  `Papers.arxiv_2301_12070.SFDeriv.and_negNeg_to`,
  `Papers.arxiv_2301_12070.SFDeriv.negNeg_or_to`,
  `Papers.arxiv_2301_12070.SFDeriv.or_negNeg_to`,
  `Papers.arxiv_2301_12070.SFDeriv.negNeg_imp_to`,
  `Papers.arxiv_2301_12070.SFDeriv.imp_to_negNeg_imp`,
  `Papers.arxiv_2301_12070.SFDeriv.of_isST_negNeg`,
  `Papers.arxiv_2301_12070.SFDeriv.negNeg_to_iff_em`,
  `Papers.arxiv_2301_12070.SFDeriv.em_of_isST`,
  `Papers.arxiv_2301_12070.SFDeriv.mp_of_isST`, `Papers.arxiv_2301_12070.SFDeriv.impL_st`,
  `Papers.arxiv_2301_12070.SFDeriv.impR_st`: syntactic derivations, $\mathrm{ST}$ stability, and
  admissible rules.
- `Papers.arxiv_2301_12070.SFDeriv.IsPrimeTheory`,
  `Papers.arxiv_2301_12070.SFDeriv.IsPairConsistent`,
  `Papers.arxiv_2301_12070.SFDeriv.exists_primeTheory_extension`,
  `Papers.arxiv_2301_12070.SFDeriv.neg_or_negNeg_mem_of_primeTheory`,
  `Papers.arxiv_2301_12070.SFDeriv.canonicalModel`,
  `Papers.arxiv_2301_12070.SFDeriv.truth_lemma`: Henkin prime-theory extension and canonical
  2-node model.
- `Papers.arxiv_2301_12070.SFDeriv.complete`,
  `Papers.arxiv_2301_12070.SFDeriv.complete_twoNode`,
  `Papers.arxiv_2301_12070.sfDeriv_iff_sfConseq`,
  `Papers.arxiv_2301_12070.sfDeriv_iff_sfTwoConseq`,
  `Papers.arxiv_2301_12070.sfDeriv_empty_singleton_iff_sfValid`,
  `Papers.arxiv_2301_12070.sfDeriv_empty_singleton_iff_sfTwoValid`: completeness and semantic
  equivalences for $\mathbf{SF}$.

## Source correspondence

- `SF_Prop_26Dec2022.tex`:
  - Rules of $\mathbf{SF}$: `SFDeriv`.
  - `\label{proposition: Soundness}`: `SFDeriv.sound`.
  - Derived sequents and admissible rules $\neg\neg\mathrm{L}$, $\neg\neg\mathrm{R}$:
    `SFDeriv.refl`, `SFDeriv.doubleNegIntro`, `SFDeriv.tripleNeg`,
    `SFDeriv.imp_to_neg_or_negNeg`, `SFDeriv.neg_or_negNeg_to_imp`, `SFDeriv.weakEM`,
    `SFDeriv.dne`, `SFDeriv.peirce`, `SFDeriv.negNegL`, `SFDeriv.negNegR`,
    `SFDeriv.negNeg_and_to`, `SFDeriv.and_negNeg_to`, `SFDeriv.negNeg_or_to`,
    `SFDeriv.or_negNeg_to`, `SFDeriv.negNeg_imp_to`, `SFDeriv.imp_to_negNeg_imp`.
  - Stability of $\mathrm{ST}$ and admissible $\mathbf{LK}$ rules ($\to\mathrm{L}^*$,
    $\to\mathrm{R}^*$): `SFDeriv.of_isST_negNeg`, `SFDeriv.negNeg_to_iff_em`, `SFDeriv.em_of_isST`,
    `SFDeriv.mp_of_isST`, `SFDeriv.impL_st`, `SFDeriv.impR_st`.
  - Prime theories, consistency, Extension lemma, canonical model, Truth lemma, and
    Completeness: `SFDeriv.IsPrimeTheory`, `SFDeriv.IsPairConsistent`,
    `SFDeriv.exists_primeTheory_extension`, `SFDeriv.neg_or_negNeg_mem_of_primeTheory`,
    `SFDeriv.canonicalModel`, `SFDeriv.truth_lemma`, `SFDeriv.complete`,
    `SFDeriv.complete_twoNode`, `sfDeriv_iff_sfConseq`, `sfDeriv_iff_sfTwoConseq`,
    `sfDeriv_empty_singleton_iff_sfValid`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2301_12070

/-! ### The Sequent Calculus $\mathbf{SF}$ -/

/-- Sequent derivability `SFDeriv Γ Δ` ($\Gamma \vdash_{\mathbf{SF}} \Delta$) in the strict
finitistic propositional sequent calculus $\mathbf{SF}$. -/
inductive SFDeriv : List SFForm → List SFForm → Prop where
  /-- Left falsum axiom: $\bot \vdash$. -/
  | botL : SFDeriv [.bot] []
  /-- Atomic variable identity axiom: $p \vdash p$. -/
  | axVar (p : ℕ) : SFDeriv [.var p] [.var p]
  /-- Left weakening: from $\Gamma \vdash \Delta$, infer $A, \Gamma \vdash \Delta$. -/
  | wkL (A : SFForm) {Γ Δ : List SFForm} : SFDeriv Γ Δ → SFDeriv (A :: Γ) Δ
  /-- Right weakening: from $\Gamma \vdash \Delta$, infer $\Gamma \vdash A, \Delta$. -/
  | wkR (A : SFForm) {Γ Δ : List SFForm} : SFDeriv Γ Δ → SFDeriv Γ (A :: Δ)
  /-- Left contraction: from $A, A, \Gamma \vdash \Delta$, infer $A, \Gamma \vdash \Delta$. -/
  | ctrL {A : SFForm} {Γ Δ : List SFForm} : SFDeriv (A :: A :: Γ) Δ → SFDeriv (A :: Γ) Δ
  /-- Right contraction: from $\Gamma \vdash A, A, \Delta$, infer $\Gamma \vdash A, \Delta$. -/
  | ctrR {A : SFForm} {Γ Δ : List SFForm} : SFDeriv Γ (A :: A :: Δ) → SFDeriv Γ (A :: Δ)
  /-- Left exchange (permutation). -/
  | permL {Γ₁ Γ₂ Δ : List SFForm} : List.Perm Γ₁ Γ₂ → SFDeriv Γ₁ Δ → SFDeriv Γ₂ Δ
  /-- Right exchange (permutation). -/
  | permR {Γ Δ₁ Δ₂ : List SFForm} : List.Perm Δ₁ Δ₂ → SFDeriv Γ Δ₁ → SFDeriv Γ Δ₂
  /-- Cut rule: from $\Gamma \vdash A, \Delta$ and $A, \Theta \vdash \Lambda$, infer
  $\Gamma, \Theta \vdash \Delta, \Lambda$. -/
  | cut {A : SFForm} {Γ Δ Θ Λ : List SFForm} :
      SFDeriv Γ (A :: Δ) → SFDeriv (A :: Θ) Λ → SFDeriv (Γ ++ Θ) (Δ ++ Λ)
  /-- First left conjunction rule ($\land \mathrm{L}_1$): from $A, \Gamma \vdash \Delta$,
  infer $B \land A, \Gamma \vdash \Delta$. -/
  | andL₁ {A : SFForm} (B : SFForm) {Γ Δ : List SFForm} :
      SFDeriv (A :: Γ) Δ → SFDeriv (B.and A :: Γ) Δ
  /-- Second left conjunction rule ($\land \mathrm{L}_2$): from $A, \Gamma \vdash \Delta$,
  infer $A \land B, \Gamma \vdash \Delta$. -/
  | andL₂ {A : SFForm} (B : SFForm) {Γ Δ : List SFForm} :
      SFDeriv (A :: Γ) Δ → SFDeriv (A.and B :: Γ) Δ
  /-- Right conjunction rule ($\land \mathrm{R}$): from $\Gamma \vdash A, \Delta$ and
  $\Gamma \vdash B, \Delta$, infer $\Gamma \vdash A \land B, \Delta$. -/
  | andR {A B : SFForm} {Γ Δ : List SFForm} :
      SFDeriv Γ (A :: Δ) → SFDeriv Γ (B :: Δ) → SFDeriv Γ (A.and B :: Δ)
  /-- Left disjunction rule ($\lor \mathrm{L}$): from $A, \Gamma \vdash \Delta$ and
  $B, \Gamma \vdash \Delta$, infer $A \lor B, \Gamma \vdash \Delta$. -/
  | orL {A B : SFForm} {Γ Δ : List SFForm} :
      SFDeriv (A :: Γ) Δ → SFDeriv (B :: Γ) Δ → SFDeriv (A.or B :: Γ) Δ
  /-- First right disjunction rule ($\lor \mathrm{R}_1$): from $\Gamma \vdash A, \Delta$,
  infer $\Gamma \vdash A \lor B, \Delta$. -/
  | orR₁ {A : SFForm} (B : SFForm) {Γ Δ : List SFForm} :
      SFDeriv Γ (A :: Δ) → SFDeriv Γ (A.or B :: Δ)
  /-- Second right disjunction rule ($\lor \mathrm{R}_2$): from $\Gamma \vdash A, \Delta$,
  infer $\Gamma \vdash B \lor A, \Delta$. -/
  | orR₂ {A : SFForm} (B : SFForm) {Γ Δ : List SFForm} :
      SFDeriv Γ (A :: Δ) → SFDeriv Γ (B.or A :: Δ)
  /-- Left implication rule ($\to \mathrm{L}$): from $\Gamma \vdash A, \Delta$ and
  $B, \Theta \vdash \Lambda$, infer $\Gamma, A \to B, \Theta \vdash \Delta, \neg\neg\Lambda$. -/
  | impL {A B : SFForm} {Γ Δ Θ Λ : List SFForm} :
      SFDeriv Γ (A :: Δ) → SFDeriv (B :: Θ) Λ →
      SFDeriv (Γ ++ A.imp B :: Θ) (Δ ++ Λ.map fun C ↦ C.neg.neg)
  /-- Right implication rule ($\to \mathrm{R}$): from $A, \Gamma \vdash \neg\neg B, \Delta$,
  infer $\Gamma \vdash A \to B, \neg\neg\Delta$. -/
  | impR {A B : SFForm} {Γ Δ : List SFForm} :
      SFDeriv (A :: Γ) (B.neg.neg :: Δ) →
      SFDeriv Γ (A.imp B :: Δ.map fun C ↦ C.neg.neg)

namespace SFDeriv

/-! #### Structural Convenience Rules -/

/-- Left weakening by an appended prefix list `Θ ++ Γ`. -/
theorem wkL_append (Θ : List SFForm) {Γ Δ : List SFForm} (h : SFDeriv Γ Δ) :
    SFDeriv (Θ ++ Γ) Δ := by
  induction Θ with
  | nil => exact h
  | cons A Θ ih => exact wkL A ih

/-- Left weakening by an appended suffix list `Γ ++ Θ`. -/
theorem wkL_append_right {Γ Δ : List SFForm} (Θ : List SFForm) (h : SFDeriv Γ Δ) :
    SFDeriv (Γ ++ Θ) Δ :=
  permL List.perm_append_comm (wkL_append Θ h)

/-- Right weakening by an appended prefix list `Λ ++ Δ`. -/
theorem wkR_append (Λ : List SFForm) {Γ Δ : List SFForm} (h : SFDeriv Γ Δ) :
    SFDeriv Γ (Λ ++ Δ) := by
  induction Λ with
  | nil => exact h
  | cons A Λ ih => exact wkR A ih

/-- Right weakening by an appended suffix list `Δ ++ Λ`. -/
theorem wkR_append_right {Γ Δ : List SFForm} (Λ : List SFForm) (h : SFDeriv Γ Δ) :
    SFDeriv Γ (Δ ++ Λ) :=
  permR List.perm_append_comm (wkR_append Λ h)

/-- Left contraction of an element already occurring in `Γ`. -/
theorem mem_ctrL {A : SFForm} {Γ Δ : List SFForm} (hmem : A ∈ Γ)
    (h : SFDeriv (A :: Γ) Δ) : SFDeriv Γ Δ := by
  obtain ⟨l₁, l₂, rfl⟩ := List.append_of_mem hmem
  have h1 : List.Perm (A :: (l₁ ++ A :: l₂)) (A :: A :: (l₁ ++ l₂)) :=
    List.Perm.cons A List.perm_middle
  have h2 : List.Perm (A :: (l₁ ++ l₂)) (l₁ ++ A :: l₂) := List.perm_middle.symm
  exact permL h2 (ctrL (permL h1 h))

/-- Right contraction of an element already occurring in `Δ`. -/
theorem mem_ctrR {A : SFForm} {Γ Δ : List SFForm} (hmem : A ∈ Δ)
    (h : SFDeriv Γ (A :: Δ)) : SFDeriv Γ Δ := by
  obtain ⟨l₁, l₂, rfl⟩ := List.append_of_mem hmem
  have h1 : List.Perm (A :: (l₁ ++ A :: l₂)) (A :: A :: (l₁ ++ l₂)) :=
    List.Perm.cons A List.perm_middle
  have h2 : List.Perm (A :: (l₁ ++ l₂)) (l₁ ++ A :: l₂) := List.perm_middle.symm
  exact permR h2 (ctrR (permR h1 h))

private theorem of_subset_left_aux {Γ₁ Γ₀ Γ₂ Δ : List SFForm}
    (hΓ : ∀ A ∈ Γ₁, A ∈ Γ₂) (h : SFDeriv (Γ₁ ++ Γ₀) Δ) : SFDeriv (Γ₂ ++ Γ₀) Δ := by
  induction Γ₁ generalizing Γ₀ with
  | nil => exact wkL_append Γ₂ h
  | cons A Γ₁ ih =>
    have h₁ : SFDeriv (Γ₁ ++ A :: Γ₀) Δ := permL List.perm_middle.symm h
    have h₂ : SFDeriv (Γ₂ ++ A :: Γ₀) Δ :=
      ih (fun B hB ↦ hΓ B (List.mem_cons_of_mem A hB)) h₁
    have h₃ : SFDeriv (A :: (Γ₂ ++ Γ₀)) Δ := permL List.perm_middle h₂
    exact mem_ctrL (List.mem_append_left Γ₀ (hΓ A List.mem_cons_self)) h₃

private theorem of_subset_right_aux {Γ Δ₁ Δ₀ Δ₂ : List SFForm}
    (hΔ : ∀ B ∈ Δ₁, B ∈ Δ₂) (h : SFDeriv Γ (Δ₁ ++ Δ₀)) : SFDeriv Γ (Δ₂ ++ Δ₀) := by
  induction Δ₁ generalizing Δ₀ with
  | nil => exact wkR_append Δ₂ h
  | cons B Δ₁ ih =>
    have h₁ : SFDeriv Γ (Δ₁ ++ B :: Δ₀) := permR List.perm_middle.symm h
    have h₂ : SFDeriv Γ (Δ₂ ++ B :: Δ₀) :=
      ih (fun C hC ↦ hΔ C (List.mem_cons_of_mem B hC)) h₁
    have h₃ : SFDeriv Γ (B :: (Δ₂ ++ Δ₀)) := permR List.perm_middle h₂
    exact mem_ctrR (List.mem_append_left Δ₀ (hΔ B List.mem_cons_self)) h₃

/-- Full structural closure of `SFDeriv` under list-inclusion on both sides. -/
theorem of_subset {Γ₁ Γ₂ Δ₁ Δ₂ : List SFForm}
    (hΓ : ∀ A ∈ Γ₁, A ∈ Γ₂) (hΔ : ∀ B ∈ Δ₁, B ∈ Δ₂)
    (h : SFDeriv Γ₁ Δ₁) : SFDeriv Γ₂ Δ₂ := by
  have hL : SFDeriv Γ₂ Δ₁ := by
    simpa using of_subset_left_aux (Γ₀ := []) hΓ (by simpa using h)
  simpa using of_subset_right_aux (Δ₀ := []) hΔ (by simpa using hL)

/-- Right conjunction rule with the active formula appended at the end (`Δ ++ [A]`). -/
theorem andR_append {A B : SFForm} {Γ Δ : List SFForm}
    (hA : SFDeriv Γ (Δ ++ [A])) (hB : SFDeriv Γ (Δ ++ [B])) :
    SFDeriv Γ (Δ ++ [A.and B]) :=
  permR (List.perm_append_singleton (A.and B) Δ).symm
    (andR (permR (List.perm_append_singleton A Δ) hA) (permR (List.perm_append_singleton B Δ) hB))

/-- First right disjunction rule with the active formula appended at the end (`Δ ++ [A]`). -/
theorem orR₁_append {A : SFForm} (B : SFForm) {Γ Δ : List SFForm}
    (h : SFDeriv Γ (Δ ++ [A])) : SFDeriv Γ (Δ ++ [A.or B]) :=
  permR (List.perm_append_singleton (A.or B) Δ).symm
    (orR₁ B (permR (List.perm_append_singleton A Δ) h))

/-- Second right disjunction rule with the active formula appended at the end (`Δ ++ [A]`). -/
theorem orR₂_append {A : SFForm} (B : SFForm) {Γ Δ : List SFForm}
    (h : SFDeriv Γ (Δ ++ [A])) : SFDeriv Γ (Δ ++ [B.or A]) :=
  permR (List.perm_append_singleton (B.or A) Δ).symm
    (orR₂ B (permR (List.perm_append_singleton A Δ) h))

/-- Left implication rule with `A.imp B` placed at the head of the antecedent. -/
theorem impL_cons {A B : SFForm} {Γ Δ Θ Λ : List SFForm}
    (h₁ : SFDeriv Γ (A :: Δ)) (h₂ : SFDeriv (B :: Θ) Λ) :
    SFDeriv (A.imp B :: (Γ ++ Θ)) (Δ ++ Λ.map fun C ↦ C.neg.neg) :=
  permL List.perm_middle (impL h₁ h₂)

/-- Left implication rule with `A` appended at the end of `Δ`. -/
theorem impL_append {A B : SFForm} {Γ Δ Θ Λ : List SFForm}
    (h₁ : SFDeriv Γ (Δ ++ [A])) (h₂ : SFDeriv (B :: Θ) Λ) :
    SFDeriv (Γ ++ A.imp B :: Θ) (Δ ++ Λ.map fun C ↦ C.neg.neg) :=
  impL (permR (List.perm_append_singleton A Δ) h₁) h₂

/-- Right implication rule with `A` appended at the end of `Γ` and `B.neg.neg` at the end of
`Δ`. -/
theorem impR_append {A B : SFForm} {Γ Δ : List SFForm}
    (h : SFDeriv (Γ ++ [A]) (Δ ++ [B.neg.neg])) :
    SFDeriv Γ ((Δ.map fun C ↦ C.neg.neg) ++ [A.imp B]) :=
  permR (List.perm_append_singleton (A.imp B) _).symm
    (impR (permL (List.perm_append_singleton A Γ)
      (permR (List.perm_append_singleton B.neg.neg Δ) h)))

/-- Cut rule on a shared context `Γ` with singleton consequent `[A]` in the left premise. -/
theorem cut_head {A : SFForm} {Γ Δ : List SFForm}
    (h₁ : SFDeriv Γ [A]) (h₂ : SFDeriv (A :: Γ) Δ) : SFDeriv Γ Δ :=
  of_subset (fun _ h ↦ (List.mem_append.mp h).elim id id) (fun _ h ↦ h) (cut h₁ h₂)

/-- Cut rule with a singleton consequent `[A]` in the left premise and disjoint contexts. -/
theorem cut_singleton {A : SFForm} {Γ Θ Λ : List SFForm}
    (h₁ : SFDeriv Γ [A]) (h₂ : SFDeriv (A :: Θ) Λ) : SFDeriv (Γ ++ Θ) Λ :=
  cut h₁ h₂

/-! #### Soundness and Classical Soundness -/

/-- List-level soundness of `SFDeriv` in every strict finitistic Kripke model `W : SFModel`. -/
theorem sound_list {Γ Δ : List SFForm} (h : SFDeriv Γ Δ) (W : SFModel) (k : W.carrier)
    (hΓ : ∀ A ∈ Γ, W.Forces k A) : ∃ B ∈ Δ, W.Forces k B := by
  induction h generalizing k with
  | botL => exact absurd (hΓ .bot List.mem_cons_self) (by simp)
  | axVar p => exact ⟨.var p, List.mem_cons_self, hΓ (.var p) List.mem_cons_self⟩
  | wkL A _ ih => exact ih k fun C hC ↦ hΓ C (List.mem_cons_of_mem A hC)
  | wkR A _ ih =>
    obtain ⟨B, hB, hFB⟩ := ih k hΓ
    exact ⟨B, List.mem_cons_of_mem A hB, hFB⟩
  | ctrL _ ih =>
    refine ih k fun C hC ↦ ?_
    rcases List.mem_cons.mp hC with rfl | hC'
    · exact hΓ C List.mem_cons_self
    · exact hΓ C hC'
  | ctrR _ ih =>
    obtain ⟨B, hB, hFB⟩ := ih k hΓ
    rcases List.mem_cons.mp hB with rfl | hB'
    · exact ⟨B, List.mem_cons_self, hFB⟩
    · exact ⟨B, hB', hFB⟩
  | permL hperm _ ih => exact ih k fun C hC ↦ hΓ C (hperm.mem_iff.mp hC)
  | permR hperm _ ih =>
    obtain ⟨B, hB, hFB⟩ := ih k hΓ
    exact ⟨B, hperm.mem_iff.mp hB, hFB⟩
  | @cut A Γ Δ Θ Λ _ _ ih₁ ih₂ =>
    have hΓ' : ∀ C ∈ Γ, W.Forces k C := fun C hC ↦ hΓ C (List.mem_append_left Θ hC)
    have hΘ' : ∀ C ∈ Θ, W.Forces k C := fun C hC ↦ hΓ C (List.mem_append_right Γ hC)
    obtain ⟨B, hB, hFB⟩ := ih₁ k hΓ'
    rcases List.mem_cons.mp hB with rfl | hBΔ
    · obtain ⟨D, hD, hFD⟩ := ih₂ k fun C hC ↦ (List.mem_cons.mp hC).elim (· ▸ hFB) (hΘ' C)
      exact ⟨D, List.mem_append_right Δ hD, hFD⟩
    · exact ⟨B, List.mem_append_left Λ hBΔ, hFB⟩
  | @andL₁ A B Γ Δ _ ih =>
    have hAB := hΓ (B.and A) List.mem_cons_self
    exact ih k fun C hC ↦
      (List.mem_cons.mp hC).elim (· ▸ hAB.2) fun hC' ↦ hΓ C (List.mem_cons_of_mem _ hC')
  | @andL₂ A B Γ Δ _ ih =>
    have hAB := hΓ (A.and B) List.mem_cons_self
    exact ih k fun C hC ↦
      (List.mem_cons.mp hC).elim (· ▸ hAB.1) fun hC' ↦ hΓ C (List.mem_cons_of_mem _ hC')
  | @andR A B Γ Δ _ _ ihA ihB =>
    obtain ⟨C, hC, hFC⟩ := ihA k hΓ
    rcases List.mem_cons.mp hC with hCA | hCΔ
    · obtain ⟨D, hD, hFD⟩ := ihB k hΓ
      rcases List.mem_cons.mp hD with hDB | hDΔ
      · exact ⟨A.and B, List.mem_cons_self, hCA ▸ hFC, hDB ▸ hFD⟩
      · exact ⟨D, List.mem_cons_of_mem _ hDΔ, hFD⟩
    · exact ⟨C, List.mem_cons_of_mem _ hCΔ, hFC⟩
  | @orL A B Γ Δ _ _ ihA ihB =>
    rcases hΓ (A.or B) List.mem_cons_self with hA | hB
    · exact ihA k fun C hC ↦
        (List.mem_cons.mp hC).elim (· ▸ hA) fun hC' ↦ hΓ C (List.mem_cons_of_mem _ hC')
    · exact ihB k fun C hC ↦
        (List.mem_cons.mp hC).elim (· ▸ hB) fun hC' ↦ hΓ C (List.mem_cons_of_mem _ hC')
  | @orR₁ A B Γ Δ _ ih =>
    obtain ⟨C, hC, hFC⟩ := ih k hΓ
    rcases List.mem_cons.mp hC with hCA | hCΔ
    · exact ⟨A.or B, List.mem_cons_self, Or.inl (hCA ▸ hFC)⟩
    · exact ⟨C, List.mem_cons_of_mem _ hCΔ, hFC⟩
  | @orR₂ A B Γ Δ _ ih =>
    obtain ⟨C, hC, hFC⟩ := ih k hΓ
    rcases List.mem_cons.mp hC with hCA | hCΔ
    · exact ⟨B.or A, List.mem_cons_self, Or.inr (hCA ▸ hFC)⟩
    · exact ⟨C, List.mem_cons_of_mem _ hCΔ, hFC⟩
  | @impL A B Γ Δ Θ Λ _ _ ih₁ ih₂ =>
    have hΓ' : ∀ C ∈ Γ, W.Forces k C := fun C hC ↦ hΓ C (List.mem_append_left _ hC)
    have hAB : W.Forces k (A.imp B) :=
      hΓ (A.imp B) (List.mem_append_right Γ List.mem_cons_self)
    have hΘ' : ∀ C ∈ Θ, W.Forces k C :=
      fun C hC ↦ hΓ C (List.mem_append_right Γ (List.mem_cons_of_mem _ hC))
    obtain ⟨C, hC, hFC⟩ := ih₁ k hΓ'
    rcases List.mem_cons.mp hC with rfl | hCΔ
    · obtain ⟨k', hk', hBk'⟩ := hAB k le_rfl hFC
      obtain ⟨D, hD, hFD⟩ := ih₂ k' fun E hE ↦
        (List.mem_cons.mp hE).elim (· ▸ hBk') fun hEΘ ↦ (hΘ' E hEΘ).mono hk'
      refine ⟨D.neg.neg, List.mem_append_right Δ (List.mem_map_of_mem hD), ?_⟩
      exact W.forces_neg_neg_iff_assertible.mpr ⟨k', hFD⟩
    · exact ⟨C, List.mem_append_left _ hCΔ, hFC⟩
  | @impR A B Γ Δ _ ih =>
    by_cases hAss : W.Assertible A
    · obtain ⟨k', hk', hAk'⟩ := W.prevalent_of_assertible hAss k
      obtain ⟨C, hC, hFC⟩ := ih k' fun E hE ↦
        (List.mem_cons.mp hE).elim (· ▸ hAk') fun hEΓ ↦ (hΓ E hEΓ).mono hk'
      rcases List.mem_cons.mp hC with rfl | hCΔ
      · refine ⟨A.imp B, List.mem_cons_self, ?_⟩
        rw [W.forces_imp_iff_neg_or_neg_neg, W.forces_or, W.forces_neg_neg_iff_assertible]
        exact Or.inr (W.forces_neg_neg_iff_assertible.mp hFC)
      · refine ⟨C.neg.neg, List.mem_cons_of_mem _ (List.mem_map_of_mem hCΔ), ?_⟩
        exact W.forces_neg_neg_iff_assertible.mpr ⟨k', hFC⟩
    · refine ⟨A.imp B, List.mem_cons_self, ?_⟩
      rw [W.forces_imp_iff_neg_or_neg_neg, W.forces_or, W.forces_neg_iff_not_assertible]
      exact Or.inl hAss

/-- Soundness of $\mathbf{SF}$: derivability in `SFDeriv` implies semantic consequence across
$\mathcal{W}$. -/
theorem sound {Γ Δ : List SFForm} (h : SFDeriv Γ Δ) :
    SFConseq Γ.toFinset Δ.toFinset := by
  intro W k hΓ
  obtain ⟨B, hB, hFB⟩ := h.sound_list W k fun A hA ↦ hΓ A (List.mem_toFinset.mpr hA)
  exact ⟨B, List.mem_toFinset.mpr hB, hFB⟩

private lemma bool_inf_eq_true {a b : Bool} : (a ⊓ b = true) ↔ a = true ∧ b = true := by
  cases a <;> cases b <;> decide

private lemma bool_sup_eq_true {a b : Bool} : (a ⊔ b = true) ↔ a = true ∨ b = true := by
  cases a <;> cases b <;> decide

private lemma bool_himp_eq_true {a b : Bool} : (a ⇨ b = true) ↔ (a = true → b = true) := by
  cases a <;> cases b <;> decide

private lemma bool_compl_compl_eq_true {a : Bool} : aᶜᶜ = true ↔ a = true := by
  cases a <;> decide

/-- Soundness of `SFDeriv` with respect to classical Boolean valuations `ℕ → Bool`. -/
theorem eval_bool {Γ Δ : List SFForm} (h : SFDeriv Γ Δ) (v : ℕ → Bool)
    (hΓ : ∀ A ∈ Γ, A.eval v = true) : ∃ B ∈ Δ, B.eval v = true := by
  induction h with
  | botL => have := hΓ .bot List.mem_cons_self; simp at this
  | axVar p => exact ⟨.var p, List.mem_cons_self, hΓ (.var p) List.mem_cons_self⟩
  | wkL A _ ih => exact ih fun C hC ↦ hΓ C (List.mem_cons_of_mem A hC)
  | wkR A _ ih =>
    obtain ⟨B, hB, hFB⟩ := ih hΓ
    exact ⟨B, List.mem_cons_of_mem A hB, hFB⟩
  | @ctrL A Γ _ _ ih =>
    exact ih fun C hC ↦ (List.mem_cons.mp hC).elim (· ▸ hΓ A List.mem_cons_self) (hΓ C)
  | ctrR _ ih =>
    obtain ⟨B, hB, hFB⟩ := ih hΓ
    exact (List.mem_cons.mp hB).elim (fun h ↦ ⟨B, h ▸ List.mem_cons_self, hFB⟩)
      fun h ↦ ⟨B, h, hFB⟩
  | permL hperm _ ih => exact ih fun C hC ↦ hΓ C (hperm.mem_iff.mp hC)
  | permR hperm _ ih =>
    obtain ⟨B, hB, hFB⟩ := ih hΓ
    exact ⟨B, hperm.mem_iff.mp hB, hFB⟩
  | @cut A Γ Δ Θ Λ _ _ ih₁ ih₂ =>
    obtain ⟨B, hB, hFB⟩ := ih₁ fun C hC ↦ hΓ C (List.mem_append_left Θ hC)
    rcases List.mem_cons.mp hB with rfl | hBΔ
    · obtain ⟨D, hD, hFD⟩ := ih₂ fun C hC ↦
        (List.mem_cons.mp hC).elim (· ▸ hFB) fun hCΘ ↦ hΓ C (List.mem_append_right Γ hCΘ)
      exact ⟨D, List.mem_append_right Δ hD, hFD⟩
    · exact ⟨B, List.mem_append_left Λ hBΔ, hFB⟩
  | @andL₁ A B Γ Δ _ ih =>
    have hAB := hΓ (B.and A) List.mem_cons_self
    rw [IntFormula.eval_and, bool_inf_eq_true] at hAB
    exact ih fun C hC ↦ (List.mem_cons.mp hC).elim (· ▸ hAB.2)
      fun hC' ↦ hΓ C (List.mem_cons_of_mem _ hC')
  | @andL₂ A B Γ Δ _ ih =>
    have hAB := hΓ (A.and B) List.mem_cons_self
    rw [IntFormula.eval_and, bool_inf_eq_true] at hAB
    exact ih fun C hC ↦ (List.mem_cons.mp hC).elim (· ▸ hAB.1)
      fun hC' ↦ hΓ C (List.mem_cons_of_mem _ hC')
  | @andR A B Γ Δ _ _ ihA ihB =>
    obtain ⟨C, hC, hFC⟩ := ihA hΓ
    rcases List.mem_cons.mp hC with hCA | hCΔ
    · obtain ⟨D, hD, hFD⟩ := ihB hΓ
      rcases List.mem_cons.mp hD with hDB | hDΔ
      · refine ⟨A.and B, List.mem_cons_self, ?_⟩
        rw [IntFormula.eval_and, bool_inf_eq_true]
        exact ⟨hCA ▸ hFC, hDB ▸ hFD⟩
      · exact ⟨D, List.mem_cons_of_mem _ hDΔ, hFD⟩
    · exact ⟨C, List.mem_cons_of_mem _ hCΔ, hFC⟩
  | @orL A B Γ Δ _ _ ihA ihB =>
    have hAB := hΓ (A.or B) List.mem_cons_self
    rw [IntFormula.eval_or, bool_sup_eq_true] at hAB
    rcases hAB with hA | hB
    · exact ihA fun C hC ↦ (List.mem_cons.mp hC).elim (· ▸ hA)
        fun hC' ↦ hΓ C (List.mem_cons_of_mem _ hC')
    · exact ihB fun C hC ↦ (List.mem_cons.mp hC).elim (· ▸ hB)
        fun hC' ↦ hΓ C (List.mem_cons_of_mem _ hC')
  | @orR₁ A B Γ Δ _ ih =>
    obtain ⟨C, hC, hFC⟩ := ih hΓ
    rcases List.mem_cons.mp hC with hCA | hCΔ
    · refine ⟨A.or B, List.mem_cons_self, ?_⟩
      rw [IntFormula.eval_or, bool_sup_eq_true]
      exact Or.inl (hCA ▸ hFC)
    · exact ⟨C, List.mem_cons_of_mem _ hCΔ, hFC⟩
  | @orR₂ A B Γ Δ _ ih =>
    obtain ⟨C, hC, hFC⟩ := ih hΓ
    rcases List.mem_cons.mp hC with hCA | hCΔ
    · refine ⟨B.or A, List.mem_cons_self, ?_⟩
      rw [IntFormula.eval_or, bool_sup_eq_true]
      exact Or.inr (hCA ▸ hFC)
    · exact ⟨C, List.mem_cons_of_mem _ hCΔ, hFC⟩
  | @impL A B Γ Δ Θ Λ _ _ ih₁ ih₂ =>
    have hAB := hΓ (A.imp B) (List.mem_append_right Γ List.mem_cons_self)
    rw [IntFormula.eval_imp, bool_himp_eq_true] at hAB
    obtain ⟨C, hC, hFC⟩ := ih₁ fun C hC ↦ hΓ C (List.mem_append_left _ hC)
    rcases List.mem_cons.mp hC with rfl | hCΔ
    · have hBv : B.eval v = true := hAB hFC
      obtain ⟨D, hD, hFD⟩ := ih₂ fun E hE ↦
        (List.mem_cons.mp hE).elim (· ▸ hBv)
          fun hEΘ ↦ hΓ E (List.mem_append_right Γ (List.mem_cons_of_mem _ hEΘ))
      refine ⟨D.neg.neg, List.mem_append_right Δ (List.mem_map_of_mem hD), ?_⟩
      rw [IntFormula.eval_neg, IntFormula.eval_neg, bool_compl_compl_eq_true]
      exact hFD
    · exact ⟨C, List.mem_append_left _ hCΔ, hFC⟩
  | @impR A B Γ Δ _ ih =>
    cases hAv : A.eval v
    · refine ⟨A.imp B, List.mem_cons_self, ?_⟩
      rw [IntFormula.eval_imp, bool_himp_eq_true]
      intro h; exact absurd (hAv ▸ h) (by decide)
    · obtain ⟨C, hC, hFC⟩ := ih fun E hE ↦ (List.mem_cons.mp hE).elim (· ▸ hAv) (hΓ E)
      rcases List.mem_cons.mp hC with rfl | hCΔ
      · rw [IntFormula.eval_neg, IntFormula.eval_neg, bool_compl_compl_eq_true] at hFC
        refine ⟨A.imp B, List.mem_cons_self, ?_⟩
        rw [IntFormula.eval_imp, bool_himp_eq_true]
        exact fun _ ↦ hFC
      · refine ⟨C.neg.neg, List.mem_cons_of_mem _ (List.mem_map_of_mem hCΔ), ?_⟩
        rw [IntFormula.eval_neg, IntFormula.eval_neg, bool_compl_compl_eq_true]
        exact hFC

/-- Every theorem `SFDeriv [] [A]` of $\mathbf{SF}$ is classically provable (`ClassicIntProvable ∅
A`). -/
theorem classicIntProvable_of_empty {A : SFForm} (h : SFDeriv [] [A]) :
    ClassicIntProvable ∅ A :=
  (heytingValid_bool_iff_classicIntProvable A).mp fun v ↦ by
    simpa using h.eval_bool v (fun _ h ↦ by simp at h)

private def bigImp (Γ : List SFForm) (A : SFForm) : SFForm :=
  Γ.foldr IntFormula.imp A

private lemma eval_bigImp_bool (v : ℕ → Bool) (Γ : List SFForm) (A : SFForm) :
    (bigImp Γ A).eval v = true ↔ (∀ B ∈ Γ, B.eval v = true) → A.eval v = true := by
  induction Γ with
  | nil => simp [bigImp]
  | cons B Γ ih =>
    simp only [bigImp, List.foldr_cons, IntFormula.eval_imp, List.mem_cons, forall_eq_or_imp]
    change (B.eval v ⇨ (bigImp Γ A).eval v = true) ↔ _
    rw [bool_himp_eq_true, ih]
    exact ⟨fun h ⟨hB, hΓ⟩ ↦ h hB hΓ, fun h hB hΓ ↦ h ⟨hB, hΓ⟩⟩

private lemma classicIntProvable_of_bigImp {Δ : Set SFForm} {Γ : List SFForm} {A : SFForm}
    (h : ClassicIntProvable Δ (bigImp Γ A)) :
    ClassicIntProvable (Δ ∪ (↑Γ.toFinset : Set SFForm)) A := by
  induction Γ generalizing Δ with
  | nil => simpa [bigImp] using h
  | cons B Γ ih =>
    have h' : ClassicIntProvable (insert B Δ) (bigImp Γ A) :=
      ClassicIntProvable.insert_iff.mpr h
    have h'' := ih h'
    have heq : insert B Δ ∪ (↑Γ.toFinset : Set SFForm) =
        Δ ∪ (↑(B :: Γ).toFinset : Set SFForm) := by
      ext C
      simp [or_assoc]
    rwa [heq] at h''

/-- Every single-consequent derivation `SFDeriv Γ [A]` yields a classical Hilbert derivation
`ClassicIntProvable (↑Γ.toFinset) A`. -/
theorem classicIntProvable_of_list {Γ : List SFForm} {A : SFForm} (h : SFDeriv Γ [A]) :
    ClassicIntProvable (↑Γ.toFinset : Set SFForm) A := by
  have hval : HeytingValid Bool (bigImp Γ A) := fun v ↦ by
    change (bigImp Γ A).eval v = true
    rw [eval_bigImp_bool]
    intro hΓ
    simpa using h.eval_bool v hΓ
  have hcpc := (heytingValid_bool_iff_classicIntProvable (bigImp Γ A)).mp hval
  simpa using classicIntProvable_of_bigImp hcpc

/-! #### Syntactic Derivations, Admissible Double-Negation Rules, and $\mathrm{ST}$ Stability -/

/-- Reflexivity $A \vdash_{\mathbf{SF}} A$ for all `A : SFForm`. -/
theorem refl (A : SFForm) : SFDeriv [A] [A] := by
  induction A with
  | var p => exact axVar p
  | bot => exact wkR .bot botL
  | and A B ihA ihB => exact andR (andL₂ B ihA) (andL₁ A ihB)
  | or A B ihA ihB => exact orL (orR₁ B ihA) (orR₂ A ihB)
  | imp A B ihA ihB => exact impR (impL ihA ihB)

/-- Double-negation introduction $A \vdash_{\mathbf{SF}} \neg\neg A$. -/
theorem doubleNegIntro (A : SFForm) : SFDeriv [A] [A.neg.neg] :=
  impR (permL (List.Perm.swap A.neg A []) (wkR IntFormula.bot.neg.neg (impL (refl A) botL)))

/-- Triple-negation reduction $\neg\neg\neg A \vdash_{\mathbf{SF}} \neg A$. -/
theorem tripleNeg (A : SFForm) : SFDeriv [A.neg.neg.neg] [A.neg] :=
  impR (wkR IntFormula.bot.neg.neg (impL (doubleNegIntro A) botL))

/-- Forward syntactic equivalence $(A \to B) \vdash_{\mathbf{SF}} \neg A \lor \neg\neg B$. -/
theorem imp_to_neg_or_negNeg (A B : SFForm) : SFDeriv [A.imp B] [A.neg.or B.neg.neg] := by
  have h1 : SFDeriv [A, A.imp B] [IntFormula.bot.neg.neg, B.neg.neg] :=
    wkR IntFormula.bot.neg.neg (impL (refl A) (refl B))
  have h2 : SFDeriv [A.imp B] [A.neg, B.neg.neg.neg.neg] :=
    impR (B := .bot) (Δ := [B.neg.neg]) h1
  have h3 : SFDeriv [A.imp B] [A.neg, B.neg.neg] :=
    cut (permR (List.Perm.swap _ _ []) h2) (tripleNeg B.neg)
  have h4 : SFDeriv [A.imp B] [B.neg.neg, A.neg.or B.neg.neg] :=
    permR (List.Perm.swap _ _ []) (orR₁ B.neg.neg h3)
  exact ctrR (orR₂ A.neg h4)

/-- Backward syntactic equivalence $\neg A \lor \neg\neg B \vdash_{\mathbf{SF}} (A \to B)$. -/
theorem neg_or_negNeg_to_imp (A B : SFForm) : SFDeriv [A.neg.or B.neg.neg] [A.imp B] :=
  orL (impR (wkR B.neg.neg (impL (refl A) botL))) (impR (wkL A (refl B.neg.neg)))

/-- Weak law of excluded middle $\vdash_{\mathbf{SF}} \neg A \lor \neg\neg A$. -/
theorem weakEM (A : SFForm) : SFDeriv [] [A.neg.or A.neg.neg] :=
  cut (impR (doubleNegIntro A)) (imp_to_neg_or_negNeg A A)

/-- Double-negation elimination as an implication theorem: $\vdash_{\mathbf{SF}} \neg\neg A \to A$.
-/
theorem dne (A : SFForm) : SFDeriv [] [A.neg.neg.imp A] :=
  impR (refl A.neg.neg)

/-- Peirce's law: $\vdash_{\mathbf{SF}} ((A \to B) \to A) \to A$. -/
theorem peirce (A B : SFForm) : SFDeriv [] [((A.imp B).imp A).imp A] := by
  have h1 : SFDeriv [A.neg] [A.imp B] := impR (wkR B.neg.neg (impL (refl A) botL))
  have h2 : SFDeriv [A.neg, (A.imp B).imp A] [A.neg.neg] := impL h1 (refl A)
  have h3 : SFDeriv [A.neg.neg, (A.imp B).imp A] [A.neg.neg] :=
    permL (List.Perm.swap _ _ []) (wkL ((A.imp B).imp A) (refl A.neg.neg))
  exact impR (cut (weakEM A) (orL h2 h3))

/-- Admissible left double-negation rule ($\neg\neg\mathrm{L}$): from $A, \Gamma \vdash \Delta$,
infer $\neg\neg A, \Gamma \vdash \neg\neg\Delta$. -/
theorem negNegL {A : SFForm} {Γ Δ : List SFForm} (h : SFDeriv (A :: Γ) Δ) :
    SFDeriv (A.neg.neg :: Γ) (Δ.map fun C ↦ C.neg.neg) := by
  have h1 : SFDeriv Γ (A.neg :: Δ.map fun C ↦ C.neg.neg) := impR (wkR IntFormula.bot.neg.neg h)
  have h2 : SFDeriv (Γ ++ [A.neg.neg]) (Δ.map (fun C ↦ C.neg.neg) ++ []) := impL h1 botL
  exact permL (List.perm_append_singleton A.neg.neg Γ) (by simpa using h2)

/-- Admissible right double-negation rule ($\neg\neg\mathrm{R}$): from $\Gamma \vdash A, \Delta$,
infer $\Gamma \vdash \neg\neg A, \Delta$. -/
theorem negNegR {A : SFForm} {Γ Δ : List SFForm} (h : SFDeriv Γ (A :: Δ)) :
    SFDeriv Γ (A.neg.neg :: Δ) := by
  simpa using permR (List.perm_append_singleton A.neg.neg Δ) (cut h (doubleNegIntro A))

/-- Distribution of double negation over conjunction (forward):
$\neg\neg(A \land B) \vdash_{\mathbf{SF}} \neg\neg A \land \neg\neg B$. -/
theorem negNeg_and_to (A B : SFForm) : SFDeriv [(A.and B).neg.neg] [A.neg.neg.and B.neg.neg] :=
  andR (negNegL (andL₂ B (refl A))) (negNegL (andL₁ A (refl B)))

/-- Distribution of double negation over conjunction (backward):
$\neg\neg A \land \neg\neg B \vdash_{\mathbf{SF}} \neg\neg(A \land B)$. -/
theorem and_negNeg_to (A B : SFForm) : SFDeriv [A.neg.neg.and B.neg.neg] [(A.and B).neg.neg] := by
  have h1 : SFDeriv [A, B] [(A.and B).neg.neg] :=
    negNegR (andR (wkL_append_right [B] (refl A)) (wkL A (refl B)))
  have h2 : SFDeriv [A.neg.neg, B] [(A.and B).neg.neg.neg.neg] := negNegL h1
  have h3 : SFDeriv [B, A.neg.neg] [(A.and B).neg.neg] :=
    permL (List.Perm.swap _ _ []) (cut h2 (tripleNeg (A.and B).neg))
  have h4 : SFDeriv [B.neg.neg, A.neg.neg] [(A.and B).neg.neg.neg.neg] := negNegL h3
  have h5 : SFDeriv [B.neg.neg, A.neg.neg] [(A.and B).neg.neg] :=
    cut h4 (tripleNeg (A.and B).neg)
  have h6 : SFDeriv [A.neg.neg, A.neg.neg.and B.neg.neg] [(A.and B).neg.neg] :=
    permL (List.Perm.swap _ _ []) (andL₁ A.neg.neg h5)
  exact ctrL (andL₂ B.neg.neg h6)

/-- Distribution of double negation over disjunction (forward):
$\neg\neg(A \lor B) \vdash_{\mathbf{SF}} \neg\neg A \lor \neg\neg B$. -/
theorem negNeg_or_to (A B : SFForm) : SFDeriv [(A.or B).neg.neg] [A.neg.neg.or B.neg.neg] := by
  have hA : SFDeriv [A, A.neg, B.neg] [] :=
    wkL_append_right [B.neg] (impL (refl A) botL)
  have hB : SFDeriv [B, A.neg, B.neg] [] :=
    permL (List.Perm.swap B A.neg [B.neg]) (wkL A.neg (impL (refl B) botL))
  have hNN : SFDeriv [(A.or B).neg.neg, A.neg, B.neg] [A.neg.neg.or B.neg.neg] :=
    wkR (A.neg.neg.or B.neg.neg) (negNegL (orL hA hB))
  have hB' : SFDeriv [B.neg.neg, (A.or B).neg.neg, A.neg] [A.neg.neg.or B.neg.neg] :=
    wkL_append_right [(A.or B).neg.neg, A.neg] (orR₂ A.neg.neg (refl B.neg.neg))
  have hNN' : SFDeriv [B.neg, (A.or B).neg.neg, A.neg] [A.neg.neg.or B.neg.neg] :=
    of_subset (fun x hx ↦ by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx ⊢; tauto)
      (fun _ h ↦ h) hNN
  have h1 : SFDeriv [(A.or B).neg.neg, A.neg] [A.neg.neg.or B.neg.neg] :=
    cut (weakEM B) (orL hNN' hB')
  have hA' : SFDeriv [A.neg.neg, (A.or B).neg.neg] [A.neg.neg.or B.neg.neg] :=
    wkL_append_right [(A.or B).neg.neg] (orR₁ B.neg.neg (refl A.neg.neg))
  exact cut (weakEM A) (orL (permL (List.Perm.swap _ _ []) h1) hA')

/-- Distribution of double negation over disjunction (backward):
$\neg\neg A \lor \neg\neg B \vdash_{\mathbf{SF}} \neg\neg(A \lor B)$. -/
theorem or_negNeg_to (A B : SFForm) : SFDeriv [A.neg.neg.or B.neg.neg] [(A.or B).neg.neg] :=
  orL (negNegL (orR₁ B (refl A))) (negNegL (orR₂ A (refl B)))

/-- Stability of implication under double negation (forward):
$\neg\neg(A \to B) \vdash_{\mathbf{SF}} A \to B$. -/
theorem negNeg_imp_to (A B : SFForm) : SFDeriv [(A.imp B).neg.neg] [A.imp B] := by
  have h1 : SFDeriv [A.imp B, A] [B.neg.neg] :=
    permL (List.Perm.swap _ _ []) (impL (refl A) (refl B))
  have h2 : SFDeriv [(A.imp B).neg.neg, A] [B.neg.neg] :=
    cut (negNegL h1) (tripleNeg B.neg)
  exact impR (permL (List.Perm.swap _ _ []) h2)

/-- Stability of implication under double negation (backward):
$A \to B \vdash_{\mathbf{SF}} \neg\neg(A \to B)$. -/
theorem imp_to_negNeg_imp (A B : SFForm) : SFDeriv [A.imp B] [(A.imp B).neg.neg] :=
  doubleNegIntro (A.imp B)

/-- Every formula $S \in \mathrm{ST}$ is syntactically stable in $\mathbf{SF}$
($\neg\neg S \vdash_{\mathbf{SF}} S$). -/
theorem of_isST_negNeg {S : SFForm} (h : IsST S) : SFDeriv [S.neg.neg] [S] := by
  induction h with
  | bot => exact wkR .bot (negNegL botL)
  | imp A B => exact negNeg_imp_to A B
  | @and A B _ _ ihA ihB =>
    exact cut (negNeg_and_to A B) (andR (andL₂ B.neg.neg ihA) (andL₁ A.neg.neg ihB))
  | @or A B _ _ ihA ihB =>
    exact cut (negNeg_or_to A B) (orL (orR₁ B ihA) (orR₂ A ihB))

/-- Syntactic equivalence between stability $\neg\neg A \vdash_{\mathbf{SF}} A$ and excluded middle
$\vdash_{\mathbf{SF}} A \lor \neg A$. -/
theorem negNeg_to_iff_em (A : SFForm) : SFDeriv [A.neg.neg] [A] ↔ SFDeriv [] [A.or A.neg] := by
  refine ⟨fun h ↦ cut (weakEM A) (orL (orR₂ A (refl A.neg)) (orR₁ A.neg h)), fun h ↦ ?_⟩
  have hNA : SFDeriv [A.neg, A.neg.neg] [A] := wkR A (impL (refl A.neg) botL)
  exact cut h (orL (permL (List.Perm.swap _ _ []) (wkL A.neg.neg (refl A))) hNA)

/-- Every formula $S \in \mathrm{ST}$ satisfies excluded middle in $\mathbf{SF}$
($\vdash_{\mathbf{SF}} S \lor \neg S$). -/
theorem em_of_isST {S : SFForm} (h : IsST S) : SFDeriv [] [S.or S.neg] :=
  (negNeg_to_iff_em S).mp (of_isST_negNeg h)

/-- Modus ponens holds in $\mathbf{SF}$ when the consequent is in $\mathrm{ST}$:
$A, A \to S \vdash_{\mathbf{SF}} S$. -/
theorem mp_of_isST {S : SFForm} (h : IsST S) (A : SFForm) : SFDeriv [A, A.imp S] [S] :=
  cut (impL (refl A) (refl S)) (of_isST_negNeg h)

/-- Admissible classical left implication rule ($\to\mathrm{L}^*$) for $S \in \mathrm{ST}$. -/
theorem impL_st {A S : SFForm} {Γ Δ Θ Λ : List SFForm} (hS : IsST S)
    (h₁ : SFDeriv Γ (A :: Δ)) (h₂ : SFDeriv (S :: Θ) Λ) :
    SFDeriv (Γ ++ A.imp S :: Θ) (Δ ++ Λ) := by
  have h3 : SFDeriv (Γ ++ [A.imp S]) (S.neg.neg :: Δ) :=
    permR (List.perm_append_singleton S.neg.neg Δ) (impL h₁ (refl S))
  have h4 : SFDeriv (Γ ++ [A.imp S]) (S :: Δ) := by
    simpa using permR (List.perm_append_singleton S Δ) (cut h3 (of_isST_negNeg hS))
  simpa [List.append_assoc] using cut h4 h₂

/-- Admissible classical right implication rule ($\to\mathrm{R}^*$) for $S \in \mathrm{ST}$. -/
theorem impR_st {S B : SFForm} {Γ Δ : List SFForm} (hS : IsST S)
    (h : SFDeriv (S :: Γ) (B :: Δ)) : SFDeriv Γ (S.imp B :: Δ) := by
  have hem : SFDeriv [] [S, S.neg] :=
    cut (em_of_isST hS) (orL (permR (List.Perm.swap _ _ []) (wkR S.neg (refl S)))
      (wkR S (refl S.neg)))
  have h1 : SFDeriv Γ (S.neg :: B :: Δ) := cut hem h
  have hNS : SFDeriv [S.neg] [S.imp B] := impR (wkR B.neg.neg (impL (refl S) botL))
  have hB : SFDeriv [B] [S.imp B] := impR (wkL S (doubleNegIntro B))
  have h2 : SFDeriv Γ (B :: S.imp B :: Δ) := by
    simpa using permR (List.Perm.trans (List.perm_append_singleton (S.imp B) (B :: Δ))
      (List.Perm.swap B (S.imp B) Δ)) (cut h1 hNS)
  have h3 : SFDeriv Γ (S.imp B :: S.imp B :: Δ) := by
    simpa using permR (List.perm_append_singleton (S.imp B) (S.imp B :: Δ)) (cut h2 hB)
  exact ctrR h3

/-! ### Henkin Completeness -/

/-- Prime theory predicate: `Γ` is a prime theory with respect to `Ψ` if `Γ ⊆ Ψ`, `Γ` has the
disjunction property for formulas in `Ψ`, and `Γ` is deductively closed inside `Ψ` under
`SFDeriv`. -/
def IsPrimeTheory (Γ Ψ : Set SFForm) : Prop :=
  Γ ⊆ Ψ ∧
    (∀ A B, A ∈ Ψ → B ∈ Ψ → A.or B ∈ Γ → A ∈ Γ ∨ B ∈ Γ) ∧
    (∀ A ∈ Ψ, (∃ L : List SFForm, (∀ B ∈ L, B ∈ Γ) ∧ SFDeriv L [A]) → A ∈ Γ)

/-- Definitional unfolding of `IsPrimeTheory`. -/
lemma isPrimeTheory_def (Γ Ψ : Set SFForm) :
    IsPrimeTheory Γ Ψ =
      (Γ ⊆ Ψ ∧
        (∀ A B, A ∈ Ψ → B ∈ Ψ → A.or B ∈ Γ → A ∈ Γ ∨ B ∈ Γ) ∧
        (∀ A ∈ Ψ, (∃ L : List SFForm, (∀ B ∈ L, B ∈ Γ) ∧ SFDeriv L [A]) → A ∈ Γ)) := rfl

/-- Characterization of `IsPrimeTheory Γ Ψ`. -/
@[grind =] theorem isPrimeTheory_iff {Γ Ψ : Set SFForm} :
    IsPrimeTheory Γ Ψ ↔
      Γ ⊆ Ψ ∧
        (∀ A B, A ∈ Ψ → B ∈ Ψ → A.or B ∈ Γ → A ∈ Γ ∨ B ∈ Γ) ∧
        (∀ A ∈ Ψ, (∃ L : List SFForm, (∀ B ∈ L, B ∈ Γ) ∧ SFDeriv L [A]) → A ∈ Γ) := Iff.rfl

/-- Pair consistency $\langle \Gamma, \Delta \rangle$: no finite lists from `Γ` and `Δ` form
a derivable sequent in $\mathbf{SF}$. -/
def IsPairConsistent (Γ Δ : Set SFForm) : Prop :=
  ∀ L₁ L₂ : List SFForm, (∀ A ∈ L₁, A ∈ Γ) → (∀ B ∈ L₂, B ∈ Δ) → ¬ SFDeriv L₁ L₂

/-- Definitional unfolding of `IsPairConsistent`. -/
lemma isPairConsistent_def (Γ Δ : Set SFForm) :
    IsPairConsistent Γ Δ =
      ∀ L₁ L₂ : List SFForm, (∀ A ∈ L₁, A ∈ Γ) → (∀ B ∈ L₂, B ∈ Δ) → ¬ SFDeriv L₁ L₂ := rfl

/-- Characterization of `IsPairConsistent Γ Δ`. -/
@[grind =] theorem isPairConsistent_iff {Γ Δ : Set SFForm} :
    IsPairConsistent Γ Δ ↔
      ∀ L₁ L₂ : List SFForm, (∀ A ∈ L₁, A ∈ Γ) → (∀ B ∈ L₂, B ∈ Δ) → ¬ SFDeriv L₁ L₂ := Iff.rfl

/-- Falsum `⊥` never belongs to the left component of a consistent pair. -/
theorem IsPairConsistent.notMem_bot {Γ Δ : Set SFForm} (h : IsPairConsistent Γ Δ) :
    IntFormula.bot ∉ Γ := fun hbot ↦
  h [.bot] [] (fun A hA ↦ (List.mem_singleton.mp hA) ▸ hbot) (fun _ hB ↦ by simp at hB)
    SFDeriv.botL

private def encodeSFForm : SFForm → ℕ
  | .bot => 0
  | .var p => 5 * p + 1
  | .and A B => 5 * Nat.pair (encodeSFForm A) (encodeSFForm B) + 2
  | .or A B => 5 * Nat.pair (encodeSFForm A) (encodeSFForm B) + 3
  | .imp A B => 5 * Nat.pair (encodeSFForm A) (encodeSFForm B) + 4

private lemma encodeSFForm_injective : Function.Injective encodeSFForm := by
  intro A B h
  induction A generalizing B with
  | bot =>
    cases B <;> simp [encodeSFForm] at h ⊢
  | var p =>
    cases B with
    | var q => simp only [encodeSFForm] at h; congr 1; omega
    | _ => simp only [encodeSFForm] at h; omega
  | and A₁ A₂ ih₁ ih₂ =>
    cases B with
    | and B₁ B₂ =>
      simp only [encodeSFForm] at h
      have hp : Nat.pair (encodeSFForm A₁) (encodeSFForm A₂) =
          Nat.pair (encodeSFForm B₁) (encodeSFForm B₂) := by omega
      obtain ⟨h1, h2⟩ := Nat.pair_eq_pair.mp hp
      rw [ih₁ h1, ih₂ h2]
    | _ => simp only [encodeSFForm] at h; omega
  | or A₁ A₂ ih₁ ih₂ =>
    cases B with
    | or B₁ B₂ =>
      simp only [encodeSFForm] at h
      have hp : Nat.pair (encodeSFForm A₁) (encodeSFForm A₂) =
          Nat.pair (encodeSFForm B₁) (encodeSFForm B₂) := by omega
      obtain ⟨h1, h2⟩ := Nat.pair_eq_pair.mp hp
      rw [ih₁ h1, ih₂ h2]
    | _ => simp only [encodeSFForm] at h; omega
  | imp A₁ A₂ ih₁ ih₂ =>
    cases B with
    | imp B₁ B₂ =>
      simp only [encodeSFForm] at h
      have hp : Nat.pair (encodeSFForm A₁) (encodeSFForm A₂) =
          Nat.pair (encodeSFForm B₁) (encodeSFForm B₂) := by omega
      obtain ⟨h1, h2⟩ := Nat.pair_eq_pair.mp hp
      rw [ih₁ h1, ih₂ h2]
    | _ => simp only [encodeSFForm] at h; omega

private lemma exists_surjective_inf_rep_pair :
    ∃ enum : ℕ → SFForm × SFForm, ∀ A B n, ∃ m ≥ n, enum m = (A, B) := by
  have hcnt : Countable SFForm := encodeSFForm_injective.countable
  obtain ⟨g, hg⟩ := exists_surjective_nat (SFForm × SFForm)
  refine ⟨fun k ↦ g (Nat.unpair k).1, fun A B n ↦ ?_⟩
  obtain ⟨a, ha⟩ := hg (A, B)
  exact ⟨Nat.pair a n, Nat.right_le_pair a n, by simp [Nat.unpair_pair, ha]⟩

private noncomputable def henkinStep (Ψ : Set SFForm) (Δ : List SFForm)
    (pair : SFForm × SFForm) (Γn : List SFForm) : List SFForm := by
  classical
  exact if pair.1 ∈ Ψ ∧ pair.2 ∈ Ψ ∧ SFDeriv Γn [pair.1.or pair.2] then
    if ¬ SFDeriv (pair.1 :: Γn) Δ then pair.1 :: Γn else pair.2 :: Γn
  else Γn

private noncomputable def henkinSeq (enum : ℕ → SFForm × SFForm) (Ψ : Set SFForm)
    (Γ Δ : List SFForm) : ℕ → List SFForm
  | 0 => Γ
  | n + 1 => henkinStep Ψ Δ (enum n) (henkinSeq enum Ψ Γ Δ n)

private lemma henkinSeq_subset_step (enum : ℕ → SFForm × SFForm) (Ψ : Set SFForm)
    (Γ Δ : List SFForm) (n : ℕ) :
    ∀ C ∈ henkinSeq enum Ψ Γ Δ n, C ∈ henkinSeq enum Ψ Γ Δ (n + 1) := by
  classical
  intro C hC
  dsimp only [henkinSeq, henkinStep]
  split_ifs <;> simp [hC]

private lemma henkinSeq_mono (enum : ℕ → SFForm × SFForm) (Ψ : Set SFForm)
    (Γ Δ : List SFForm) {m n : ℕ} (hmn : m ≤ n) :
    ∀ C ∈ henkinSeq enum Ψ Γ Δ m, C ∈ henkinSeq enum Ψ Γ Δ n := by
  induction hmn with
  | refl => exact fun _ h ↦ h
  | step _ ih => exact fun C hC ↦ henkinSeq_subset_step enum Ψ Γ Δ _ C (ih C hC)

private lemma henkinSeq_mem_psi (enum : ℕ → SFForm × SFForm) (Ψ : Set SFForm)
    (Γ Δ : List SFForm) (hΓΨ : ∀ C ∈ Γ, C ∈ Ψ) (n : ℕ) :
    ∀ C ∈ henkinSeq enum Ψ Γ Δ n, C ∈ Ψ := by
  classical
  induction n with
  | zero => exact hΓΨ
  | succ n ih =>
    intro C hC
    dsimp only [henkinSeq, henkinStep] at hC
    by_cases hcond : (enum n).1 ∈ Ψ ∧ (enum n).2 ∈ Ψ ∧
        SFDeriv (henkinSeq enum Ψ Γ Δ n) [(enum n).1.or (enum n).2]
    · rw [ite_eq_left hcond] at hC
      by_cases hA : ¬ SFDeriv ((enum n).1 :: henkinSeq enum Ψ Γ Δ n) Δ
      · rw [ite_eq_left hA] at hC
        exact (List.mem_cons.mp hC).elim (· ▸ hcond.1) (ih C)
      · rw [ite_eq_right hA] at hC
        exact (List.mem_cons.mp hC).elim (· ▸ hcond.2.1) (ih C)
    · rw [ite_eq_right hcond] at hC
      exact ih C hC

private lemma henkinSeq_not_deriv (enum : ℕ → SFForm × SFForm) (Ψ : Set SFForm)
    (Γ Δ : List SFForm) (hnot : ¬ SFDeriv Γ Δ) (n : ℕ) :
    ¬ SFDeriv (henkinSeq enum Ψ Γ Δ n) Δ := by
  classical
  induction n with
  | zero => exact hnot
  | succ n ih =>
    dsimp only [henkinSeq, henkinStep]
    by_cases hcond : (enum n).1 ∈ Ψ ∧ (enum n).2 ∈ Ψ ∧
        SFDeriv (henkinSeq enum Ψ Γ Δ n) [(enum n).1.or (enum n).2]
    · rw [ite_eq_left hcond]
      by_cases hA : ¬ SFDeriv ((enum n).1 :: henkinSeq enum Ψ Γ Δ n) Δ
      · rw [ite_eq_left hA]; exact hA
      · rw [ite_eq_right hA]
        intro hB
        have hA' : SFDeriv ((enum n).1 :: henkinSeq enum Ψ Γ Δ n) Δ :=
          Classical.not_not.mp hA
        exact ih (SFDeriv.cut_head hcond.2.2 (SFDeriv.orL hA' hB))
    · rw [ite_eq_right hcond]; exact ih

private lemma exists_stage_of_list_subset {enum : ℕ → SFForm × SFForm} {Ψ : Set SFForm}
    {Γ Δ L : List SFForm} (hL : ∀ C ∈ L, ∃ n, C ∈ henkinSeq enum Ψ Γ Δ n) :
    ∃ N, ∀ C ∈ L, C ∈ henkinSeq enum Ψ Γ Δ N := by
  induction L with
  | nil => exact ⟨0, fun _ h ↦ by simp at h⟩
  | cons C L ih =>
    obtain ⟨n₁, hn₁⟩ := hL C List.mem_cons_self
    obtain ⟨n₂, hn₂⟩ := ih fun D hD ↦ hL D (List.mem_cons_of_mem C hD)
    refine ⟨max n₁ n₂, fun D hD ↦ ?_⟩
    rcases List.mem_cons.mp hD with rfl | hDL
    · exact henkinSeq_mono enum Ψ Γ Δ (le_max_left n₁ n₂) D hn₁
    · exact henkinSeq_mono enum Ψ Γ Δ (le_max_right n₁ n₂) D (hn₂ D hDL)

/-- Extension lemma: any pair `Γ, Δ` with `¬ SFDeriv Γ Δ` extends to a prime theory `Γstar`
in the variable fragment of `Γ ∪ Δ` such that `IsPairConsistent Γstar Δ.toFinset`. -/
theorem exists_primeTheory_extension {Γ Δ : List SFForm} (hnot : ¬ SFDeriv Γ Δ) :
    ∃ Γstar : Set SFForm,
      (∀ A ∈ Γ, A ∈ Γstar) ∧
      IsPrimeTheory Γstar
        {A : SFForm | varFinset A ⊆ (Γ.toFinset ∪ Δ.toFinset).biUnion varFinset} ∧
      IsPairConsistent Γstar Δ.toFinset := by
  classical
  let V : Finset ℕ := (Γ.toFinset ∪ Δ.toFinset).biUnion varFinset
  let Ψ : Set SFForm := {A : SFForm | varFinset A ⊆ V}
  obtain ⟨enum, henum⟩ := exists_surjective_inf_rep_pair
  let Γstar : Set SFForm := {C : SFForm | ∃ n, C ∈ henkinSeq enum Ψ Γ Δ n}
  have hΓΨ : ∀ C ∈ Γ, C ∈ Ψ := fun C hC ↦ by
    change varFinset C ⊆ V
    exact Finset.subset_biUnion_of_mem varFinset
      (Finset.mem_union_left _ (List.mem_toFinset.mpr hC))
  refine ⟨Γstar, fun A hA ↦ ⟨0, hA⟩, ⟨?_, ?_, ?_⟩, ?_⟩
  · intro C ⟨n, hn⟩
    exact henkinSeq_mem_psi enum Ψ Γ Δ hΓΨ n C hn
  · intro A B hA hB ⟨n, hn⟩
    obtain ⟨m, hnm, hm⟩ := henum A B n
    have hABm : A.or B ∈ henkinSeq enum Ψ Γ Δ m := henkinSeq_mono enum Ψ Γ Δ hnm _ hn
    have hderiv : SFDeriv (henkinSeq enum Ψ Γ Δ m) [A.or B] :=
      SFDeriv.of_subset (fun C hC ↦ (List.mem_singleton.mp hC) ▸ hABm) (fun _ h ↦ h)
        (SFDeriv.refl (A.or B))
    have hcond : (enum m).1 ∈ Ψ ∧ (enum m).2 ∈ Ψ ∧
        SFDeriv (henkinSeq enum Ψ Γ Δ m) [(enum m).1.or (enum m).2] := by
      rw [hm]; exact ⟨hA, hB, hderiv⟩
    have hstep : henkinSeq enum Ψ Γ Δ (m + 1) =
        if ¬ SFDeriv (A :: henkinSeq enum Ψ Γ Δ m) Δ then
          A :: henkinSeq enum Ψ Γ Δ m
        else B :: henkinSeq enum Ψ Γ Δ m := by
      dsimp only [henkinSeq, henkinStep]
      rw [ite_eq_left hcond, hm]
    by_cases hA_nd : ¬ SFDeriv (A :: henkinSeq enum Ψ Γ Δ m) Δ
    · rw [ite_eq_left hA_nd] at hstep
      exact Or.inl ⟨m + 1, hstep ▸ List.mem_cons_self⟩
    · rw [ite_eq_right hA_nd] at hstep
      exact Or.inr ⟨m + 1, hstep ▸ List.mem_cons_self⟩
  · intro A hA ⟨L, hL, hderiv⟩
    obtain ⟨n, hn⟩ := exists_stage_of_list_subset hL
    have hderiv' : SFDeriv (henkinSeq enum Ψ Γ Δ n) [A.or A] :=
      SFDeriv.of_subset hn (fun _ h ↦ h) (SFDeriv.orR₁ A hderiv)
    obtain ⟨m, hnm, hm⟩ := henum A A n
    have hderivm : SFDeriv (henkinSeq enum Ψ Γ Δ m) [A.or A] :=
      SFDeriv.of_subset (henkinSeq_mono enum Ψ Γ Δ hnm) (fun _ h ↦ h) hderiv'
    have hcond : (enum m).1 ∈ Ψ ∧ (enum m).2 ∈ Ψ ∧
        SFDeriv (henkinSeq enum Ψ Γ Δ m) [(enum m).1.or (enum m).2] := by
      rw [hm]; exact ⟨hA, hA, hderivm⟩
    have hstep : henkinSeq enum Ψ Γ Δ (m + 1) =
        if ¬ SFDeriv (A :: henkinSeq enum Ψ Γ Δ m) Δ then
          A :: henkinSeq enum Ψ Γ Δ m
        else A :: henkinSeq enum Ψ Γ Δ m := by
      dsimp only [henkinSeq, henkinStep]
      rw [ite_eq_left hcond, hm]
    split_ifs at hstep <;> exact ⟨m + 1, hstep ▸ List.mem_cons_self⟩
  · intro L₁ L₂ hL₁ hL₂ hderiv
    obtain ⟨N, hN⟩ := exists_stage_of_list_subset hL₁
    exact henkinSeq_not_deriv enum Ψ Γ Δ hnot N
      (SFDeriv.of_subset hN (fun B hB ↦ List.mem_toFinset.mp (hL₂ B hB)) hderiv)

/-- For every formula `A` in the variable fragment `V`, any prime theory contains `¬A` or `¬¬A`. -/
theorem neg_or_negNeg_mem_of_primeTheory {V : Finset ℕ} {Γstar : Set SFForm}
    (hprime : IsPrimeTheory Γstar {A : SFForm | varFinset A ⊆ V})
    {A : SFForm} (hA : varFinset A ⊆ V) : A.neg ∈ Γstar ∨ A.neg.neg ∈ Γstar := by
  have hAN : A.neg ∈ {C : SFForm | varFinset C ⊆ V} := by simpa using hA
  have hANN : A.neg.neg ∈ {C : SFForm | varFinset C ⊆ V} := by simpa using hA
  have hor : A.neg.or A.neg.neg ∈ Γstar :=
    hprime.2.2 (A.neg.or A.neg.neg) (by simpa using hA)
      ⟨[], fun _ h ↦ by simp at h, SFDeriv.weakEM A⟩
  exact hprime.2.1 A.neg A.neg.neg hAN hANN hor

/-- Canonical 2-node strict finitistic Kripke model on `Bool` (`false < true`) induced by a prime
theory `Γstar` over `V : Finset ℕ`. -/
def canonicalModel (V : Finset ℕ) (Γstar : Set SFForm)
    (hprime : IsPrimeTheory Γstar {A : SFForm | varFinset A ⊆ V}) : SFModel :=
  let v : ℕ → UpperSet Bool := fun p ↦
    ⟨{b : Bool | if b then (IntFormula.var p).neg.neg ∈ Γstar else IntFormula.var p ∈ Γstar},
      fun a b hab ha ↦ by
        cases a <;> cases b
        · exact ha
        · have hpV : (IntFormula.var p).neg.neg ∈ {A : SFForm | varFinset A ⊆ V} := by
            simpa using hprime.1 ha
          exact hprime.2.2 _ hpV
            ⟨[.var p], fun _ hC ↦ (List.mem_singleton.mp hC) ▸ ha, SFDeriv.doubleNegIntro (.var p)⟩
        · exact absurd hab (by decide)
        · exact ha⟩
  SFModel.ofBoolValuation v
    (fun b ↦ V.finite_toSet.subset fun p hp ↦ by
      cases b
      · exact hprime.1 hp (by simp)
      · exact hprime.1 hp (by simp))

@[simp, grind =] lemma canonicalModel_carrier (V : Finset ℕ) (Γstar : Set SFForm)
    (hprime : IsPrimeTheory Γstar {A : SFForm | varFinset A ⊆ V}) :
    (canonicalModel V Γstar hprime).carrier = Bool := rfl

@[simp, grind =] lemma canonicalModel_root (V : Finset ℕ) (Γstar : Set SFForm)
    (hprime : IsPrimeTheory Γstar {A : SFForm | varFinset A ⊆ V}) :
    (canonicalModel V Γstar hprime).root = false := rfl

@[simp, grind =] lemma mem_canonicalModel_val_false (V : Finset ℕ) (Γstar : Set SFForm)
    (hprime : IsPrimeTheory Γstar {A : SFForm | varFinset A ⊆ V}) (p : ℕ) :
    false ∈ (canonicalModel V Γstar hprime).val p ↔ IntFormula.var p ∈ Γstar := Iff.rfl

@[simp, grind =] lemma mem_canonicalModel_val_true (V : Finset ℕ) (Γstar : Set SFForm)
    (hprime : IsPrimeTheory Γstar {A : SFForm | varFinset A ⊆ V}) (p : ℕ) :
    true ∈ (canonicalModel V Γstar hprime).val p ↔ (IntFormula.var p).neg.neg ∈ Γstar := Iff.rfl

/-- Assertibility in `canonicalModel V Γstar hprime` coincides with forcing at `true`. -/
theorem canonicalModel_assertible_iff (V : Finset ℕ) (Γstar : Set SFForm)
    (hprime : IsPrimeTheory Γstar {A : SFForm | varFinset A ⊆ V}) (A : SFForm) :
    (canonicalModel V Γstar hprime).Assertible A ↔
      (canonicalModel V Γstar hprime).Forces true A := by
  dsimp only [canonicalModel]
  exact SFModel.ofBoolValuation_assertible_iff _ _ _ A

/-- The canonical model `canonicalModel V Γstar hprime` is a 2-node strict finitistic model. -/
theorem canonicalModel_isTwoNode (V : Finset ℕ) (Γstar : Set SFForm)
    (hprime : IsPrimeTheory Γstar {A : SFForm | varFinset A ⊆ V}) :
    (canonicalModel V Γstar hprime).IsTwoNode := by
  dsimp only [canonicalModel]
  exact SFModel.isTwoNode_ofBoolValuation _ _ _

private lemma mem_gammaStar_of_deriv_singleton {V : Finset ℕ} {Γstar : Set SFForm}
    (hprime : IsPrimeTheory Γstar {A : SFForm | varFinset A ⊆ V})
    {A B : SFForm} (hB : varFinset B ⊆ V) (hA : A ∈ Γstar) (hd : SFDeriv [A] [B]) :
    B ∈ Γstar :=
  hprime.2.2 B hB ⟨[A], fun _ hC ↦ (List.mem_singleton.mp hC) ▸ hA, hd⟩

private lemma notMem_neg_and_negNeg {V : Finset ℕ} {Γstar : Set SFForm}
    (hprime : IsPrimeTheory Γstar {A : SFForm | varFinset A ⊆ V})
    (hbot : IntFormula.bot ∉ Γstar) (B : SFForm) :
    ¬ (B.neg ∈ Γstar ∧ B.neg.neg ∈ Γstar) := by
  rintro ⟨hN, hNN⟩
  have hderiv : SFDeriv [B.neg, B.neg.neg] [.bot] :=
    SFDeriv.wkR .bot (SFDeriv.impL (SFDeriv.refl B.neg) SFDeriv.botL)
  exact hbot (hprime.2.2 .bot (by simp) ⟨[B.neg, B.neg.neg],
    fun _ hC ↦ (List.mem_cons.mp hC).elim (· ▸ hN) fun h ↦ (List.mem_singleton.mp h) ▸ hNN,
    hderiv⟩)

/-- Truth lemma: for every formula `A` in the variable fragment `V`, (i) `¬¬A ∈ Γstar` iff
`canonicalModel` forces `A` at `true`, and (ii) `A ∈ Γstar` iff `canonicalModel` forces `A` at
`false`. -/
theorem truth_lemma {V : Finset ℕ} {Γstar : Set SFForm}
    (hprime : IsPrimeTheory Γstar {A : SFForm | varFinset A ⊆ V})
    (hbot : IntFormula.bot ∉ Γstar) {A : SFForm} (hA : varFinset A ⊆ V) :
    (A.neg.neg ∈ Γstar ↔ (canonicalModel V Γstar hprime).Forces true A) ∧
      (A ∈ Γstar ↔ (canonicalModel V Γstar hprime).Forces false A) := by
  let W := canonicalModel V Γstar hprime
  induction A with
  | var p => exact ⟨Iff.rfl, Iff.rfl⟩
  | bot =>
    refine ⟨⟨fun h ↦ hbot (mem_gammaStar_of_deriv_singleton hprime (by simp) h
      (SFDeriv.of_isST_negNeg IsST.bot)), False.elim⟩, ⟨hbot, False.elim⟩⟩
  | and B C ihB ihC =>
    have hB : varFinset B ⊆ V := (Finset.subset_union_left).trans hA
    have hC : varFinset C ⊆ V := (Finset.subset_union_right).trans hA
    rcases ihB hB with ⟨ihB₁, ihB₂⟩
    rcases ihC hC with ⟨ihC₁, ihC₂⟩
    refine ⟨?_, ?_⟩
    · have htr : W.Forces true (B.and C) ↔ W.Forces true B ∧ W.Forces true C :=
        SFModel.forces_and W true B C
      rw [htr, ← ihB₁, ← ihC₁]
      refine ⟨fun h ↦ ⟨?_, ?_⟩, fun ⟨h1, h2⟩ ↦ ?_⟩
      · exact mem_gammaStar_of_deriv_singleton hprime (by simpa using hB) h
          (SFDeriv.cut (SFDeriv.negNeg_and_to B C)
            (SFDeriv.andL₂ C.neg.neg (SFDeriv.refl B.neg.neg)))
      · exact mem_gammaStar_of_deriv_singleton hprime (by simpa using hC) h
          (SFDeriv.cut (SFDeriv.negNeg_and_to B C)
            (SFDeriv.andL₁ B.neg.neg (SFDeriv.refl C.neg.neg)))
      · exact hprime.2.2 (B.and C).neg.neg (by simpa using hA)
          ⟨[B.neg.neg, C.neg.neg], fun _ hD ↦
            (List.mem_cons.mp hD).elim (· ▸ h1) fun h ↦ (List.mem_singleton.mp h) ▸ h2,
          SFDeriv.cut (SFDeriv.andR (SFDeriv.wkL_append_right [C.neg.neg] (SFDeriv.refl B.neg.neg))
            (SFDeriv.wkL B.neg.neg (SFDeriv.refl C.neg.neg))) (SFDeriv.and_negNeg_to B C)⟩
    · have hfl : W.Forces false (B.and C) ↔ W.Forces false B ∧ W.Forces false C :=
        SFModel.forces_and W false B C
      rw [hfl, ← ihB₂, ← ihC₂]
      refine ⟨fun h ↦ ⟨?_, ?_⟩, fun ⟨h1, h2⟩ ↦ ?_⟩
      · exact mem_gammaStar_of_deriv_singleton hprime hB h (SFDeriv.andL₂ C (SFDeriv.refl B))
      · exact mem_gammaStar_of_deriv_singleton hprime hC h (SFDeriv.andL₁ B (SFDeriv.refl C))
      · exact hprime.2.2 (B.and C) hA ⟨[B, C], fun _ hD ↦
            (List.mem_cons.mp hD).elim (· ▸ h1) fun h ↦ (List.mem_singleton.mp h) ▸ h2,
          SFDeriv.andR (SFDeriv.wkL_append_right [C] (SFDeriv.refl B))
            (SFDeriv.wkL B (SFDeriv.refl C))⟩
  | or B C ihB ihC =>
    have hB : varFinset B ⊆ V := (Finset.subset_union_left).trans hA
    have hC : varFinset C ⊆ V := (Finset.subset_union_right).trans hA
    rcases ihB hB with ⟨ihB₁, ihB₂⟩
    rcases ihC hC with ⟨ihC₁, ihC₂⟩
    refine ⟨?_, ?_⟩
    · have htr : W.Forces true (B.or C) ↔ W.Forces true B ∨ W.Forces true C :=
        SFModel.forces_or W true B C
      rw [htr, ← ihB₁, ← ihC₁]
      refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
      · have hor := mem_gammaStar_of_deriv_singleton hprime (by simpa using hA) h
          (SFDeriv.negNeg_or_to B C)
        exact hprime.2.1 B.neg.neg C.neg.neg (by simpa using hB) (by simpa using hC) hor
      · rcases h with h1 | h2
        · exact mem_gammaStar_of_deriv_singleton hprime (by simpa using hA) h1
            (SFDeriv.cut (SFDeriv.orR₁ C.neg.neg (SFDeriv.refl B.neg.neg))
              (SFDeriv.or_negNeg_to B C))
        · exact mem_gammaStar_of_deriv_singleton hprime (by simpa using hA) h2
            (SFDeriv.cut (SFDeriv.orR₂ B.neg.neg (SFDeriv.refl C.neg.neg))
              (SFDeriv.or_negNeg_to B C))
    · have hfl : W.Forces false (B.or C) ↔ W.Forces false B ∨ W.Forces false C :=
        SFModel.forces_or W false B C
      rw [hfl, ← ihB₂, ← ihC₂]
      refine ⟨hprime.2.1 B C hB hC, fun h ↦ ?_⟩
      rcases h with h1 | h2
      · exact mem_gammaStar_of_deriv_singleton hprime hA h1 (SFDeriv.orR₁ C (SFDeriv.refl B))
      · exact mem_gammaStar_of_deriv_singleton hprime hA h2 (SFDeriv.orR₂ B (SFDeriv.refl C))
  | imp B C ihB ihC =>
    have hB : varFinset B ⊆ V := (Finset.subset_union_left).trans hA
    have hC : varFinset C ⊆ V := (Finset.subset_union_right).trans hA
    have ihB₁ := (ihB hB).1
    have ihC₁ := (ihC hC).1
    have himp_iff : B.imp C ∈ Γstar ↔ B.neg.neg ∉ Γstar ∨ C.neg.neg ∈ Γstar := by
      refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
      · have hor := mem_gammaStar_of_deriv_singleton hprime (by simpa using hA) h
          (SFDeriv.imp_to_neg_or_negNeg B C)
        rcases hprime.2.1 B.neg C.neg.neg (by simpa using hB) (by simpa using hC) hor with
          hBN | hCNN
        · exact Or.inl fun hBNN ↦ notMem_neg_and_negNeg hprime hbot B ⟨hBN, hBNN⟩
        · exact Or.inr hCNN
      · rcases h with hBNN | hCNN
        · have hBN : B.neg ∈ Γstar :=
            (neg_or_negNeg_mem_of_primeTheory hprime hB).elim id fun h ↦ (hBNN h).elim
          exact mem_gammaStar_of_deriv_singleton hprime hA hBN
            (SFDeriv.cut (SFDeriv.orR₁ C.neg.neg (SFDeriv.refl B.neg))
              (SFDeriv.neg_or_negNeg_to_imp B C))
        · exact mem_gammaStar_of_deriv_singleton hprime hA hCNN
            (SFDeriv.cut (SFDeriv.orR₂ B.neg (SFDeriv.refl C.neg.neg))
              (SFDeriv.neg_or_negNeg_to_imp B C))
    have hforce : ∀ b : Bool, W.Forces b (B.imp C) ↔ B.neg.neg ∉ Γstar ∨ C.neg.neg ∈ Γstar := by
      intro b
      have h1 := @SFModel.forces_imp_iff_neg_or_neg_neg W b B C
      have h2 := SFModel.forces_or W b B.neg C.neg.neg
      have h3 := @SFModel.forces_neg_iff_not_assertible W b B
      have h4 := @SFModel.forces_neg_neg_iff_assertible W b C
      rw [h1, h2, h3, h4, canonicalModel_assertible_iff V Γstar hprime B,
        canonicalModel_assertible_iff V Γstar hprime C, ← ihB₁, ← ihC₁]
    have hnn_iff : (B.imp C).neg.neg ∈ Γstar ↔ B.imp C ∈ Γstar :=
      ⟨fun h ↦ mem_gammaStar_of_deriv_singleton hprime hA h (SFDeriv.negNeg_imp_to B C),
       fun h ↦ mem_gammaStar_of_deriv_singleton hprime (by simpa using hA) h
         (SFDeriv.imp_to_negNeg_imp B C)⟩
    exact ⟨hnn_iff.trans (himp_iff.trans (hforce true).symm),
      himp_iff.trans (hforce false).symm⟩

/-- Completeness with respect to $\mathcal{W}_2$: semantic consequence across 2-node models
implies derivability in $\mathbf{SF}$. -/
theorem complete_twoNode {Γ Δ : List SFForm} (h : SFTwoConseq Γ.toFinset Δ.toFinset) :
    SFDeriv Γ Δ := by
  by_contra hnot
  obtain ⟨Γstar, hΓ, hprime, hcons⟩ := exists_primeTheory_extension hnot
  let V : Finset ℕ := (Γ.toFinset ∪ Δ.toFinset).biUnion varFinset
  let W := canonicalModel V Γstar hprime
  have hforcesΓ : ∀ A ∈ Γ.toFinset, W.Forces false A := fun A hA ↦ by
    have hAV : varFinset A ⊆ V := Finset.subset_biUnion_of_mem varFinset
      (Finset.mem_union_left _ hA)
    exact ((truth_lemma hprime hcons.notMem_bot hAV).2).mp (hΓ A (List.mem_toFinset.mp hA))
  obtain ⟨B, hB, hFB⟩ := h W (canonicalModel_isTwoNode V Γstar hprime) false hforcesΓ
  have hBV : varFinset B ⊆ V := Finset.subset_biUnion_of_mem varFinset
    (Finset.mem_union_right _ hB)
  have hBmem : B ∈ Γstar := ((truth_lemma hprime hcons.notMem_bot hBV).2).mpr hFB
  exact hcons [B] [B] (fun C hC ↦ (List.mem_singleton.mp hC) ▸ hBmem)
    (fun C hC ↦ (List.mem_singleton.mp hC) ▸ hB) (refl B)

/-- Completeness of $\mathbf{SF}$: semantic consequence across $\mathcal{W}$ implies
derivability in $\mathbf{SF}$. -/
theorem complete {Γ Δ : List SFForm} (h : SFConseq Γ.toFinset Δ.toFinset) : SFDeriv Γ Δ :=
  complete_twoNode fun W _ ↦ h W

end SFDeriv

/-- Soundness and completeness equivalence between $\mathbf{SF}$ and semantic consequence across
$\mathcal{W}$. -/
theorem sfDeriv_iff_sfConseq {Γ Δ : List SFForm} :
    SFDeriv Γ Δ ↔ SFConseq Γ.toFinset Δ.toFinset :=
  ⟨SFDeriv.sound, SFDeriv.complete⟩

/-- Soundness and completeness equivalence between $\mathbf{SF}$ and semantic consequence across
$\mathcal{W}_2$. -/
theorem sfDeriv_iff_sfTwoConseq {Γ Δ : List SFForm} :
    SFDeriv Γ Δ ↔ SFTwoConseq Γ.toFinset Δ.toFinset :=
  ⟨fun h W _ ↦ h.sound W, SFDeriv.complete_twoNode⟩

/-- Soundness and completeness equivalence for theoremhood: $\vdash_{\mathbf{SF}} A$ iff
$\models_{\mathcal{W}}^V A$. -/
theorem sfDeriv_empty_singleton_iff_sfValid {A : SFForm} : SFDeriv [] [A] ↔ SFValid A :=
  sfDeriv_iff_sfConseq.trans sfValid_iff_empty_sfConseq_singleton.symm

/-- Soundness and completeness equivalence for theoremhood over $\mathcal{W}_2$:
$\vdash_{\mathbf{SF}} A$ iff $\models_{\mathcal{W}_2}^V A$. -/
theorem sfDeriv_empty_singleton_iff_sfTwoValid {A : SFForm} : SFDeriv [] [A] ↔ SFTwoValid A :=
  sfDeriv_empty_singleton_iff_sfValid.trans valid_iff_forall_twoNode_valid

end Papers.arxiv_2301_12070
