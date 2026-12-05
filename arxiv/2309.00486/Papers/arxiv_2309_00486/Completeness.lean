module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Ian Shillito, Iris van der Giessen,
Rajeev Goré, Rosalie Iemhoff, "A new calculus for intuitionistic Strong Löb logic:
strong termination and cut-elimination, formalised", arXiv:2309.00486 (v1),
https://arxiv.org/abs/2309.00486v1. Original paper copyright (c) 2023 the author(s),
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2309_00486.CutElimination
public import Papers.arxiv_2309_00486.HilbertSoundness

/-!
# Deductive Equivalence Between $\mathsf{iSLH}$ and $\mathsf{G4iSLt}$

This module completes the proof of the equivalence between the generalised Hilbert calculus
$\mathsf{iSLH}$ and the strongly terminating sequent calculus $\mathsf{G4iSLt}$ from Section 2.4 of
Shillito, van der Giessen, Goré, and Iemhoff, *A new calculus for intuitionistic Strong Löb logic:
strong termination and cut-elimination, formalised* (`arXiv:2309.00486v1`), proved under standard
Lean axioms:

1. **Strong completeness of $\mathsf{G4iSLt}$ with respect to $\mathsf{iSLH}$**:
   Every Hilbert derivation $\Gamma \vdash_{\mathsf{iSLH}} \varphi$ admits a finite list of
   assumptions $\Gamma' \subseteq \Gamma$ such that $\Gamma' \Rightarrow \varphi$ is provable in
   $\mathsf{G4iSLt}$ (`ISLFormula.ISLHProves.exists_g4iSLtPrv`), using the syntactic admissibility
   of additive cut (`ISLFormula.G4iSLtProof.cutCons`) to interpret modus ponens.
2. **Exact deductive equivalence between $\mathsf{iSLH}$ and $\mathsf{G4iSLt}$**:
   Combining strong completeness with direct syntactic soundness (`ISLFormula.G4iSLtPrv.islhProves`)
   yields $\emptyset \vdash_{\mathsf{iSLH}} \varphi \iff
   \vdash_{\mathsf{G4iSLt}} \Rightarrow \varphi$
   (`ISLFormula.islhProves_empty_iff_g4iSLtPrv_nil`), as well as list-context equivalence
   (`ISLFormula.islhProves_setOf_mem_iff_g4iSLtPrv`) and set-context finite-compactness equivalence
   (`ISLFormula.islhProves_iff_exists_g4iSLtPrv`).
3. **Intended-domain non-vacuity and modal benchmark results in $\mathsf{G4iSLt}$**:
   Explicit $\mathsf{G4iSLt}$ provability of the Strong Löb axiom, the completeness/coreflection
   principle $\varphi \to \Box\varphi$, and the Gödel–Löb axiom, alongside unprovability of $\bot$
   and of the converse reflexion schema $\Box p \to p$.

## Main declarations

* `ISLFormula.G4iSLtProof.subcontext`, `ISLFormula.G4iSLtPrv.subcontext`: structural transfer of
  $\mathsf{G4iSLt}$ proofs along context inclusion $\Gamma' \subseteq \Gamma$.
* `ISLFormula.ISLHProves.exists_g4iSLtPrv`: strong completeness of $\mathsf{G4iSLt}$ with respect
  to $\mathsf{iSLH}$.
* `ISLFormula.ISLHProves.g4iSLtPrv_of_list`: list-context completeness from $\mathsf{iSLH}$ to
  $\mathsf{G4iSLt}$.
* `ISLFormula.islhProves_empty_iff_g4iSLtPrv_nil`: theoremhood equivalence
  $\emptyset \vdash_{\mathsf{iSLH}} \varphi \iff \vdash_{\mathsf{G4iSLt}} \Rightarrow \varphi$.
* `ISLFormula.islhProves_setOf_mem_iff_g4iSLtPrv`, `ISLFormula.islhProves_iff_exists_g4iSLtPrv`:
  deductive equivalence for finite list contexts and general assumption sets.
* `ISLFormula.islhProves_empty_iff_g4iSLtCutPrv_nil`: equivalence with $\mathsf{G4iSLt} +
  (\mathrm{cut})$.
* `ISLFormula.g4iSLtPrv_strong_lob`, `ISLFormula.g4iSLtPrv_completeness_axiom`,
  `ISLFormula.g4iSLtPrv_lob`, `ISLFormula.not_g4iSLtPrv_bot`,
  `ISLFormula.not_g4iSLtPrv_box_var_imp_var`: non-vacuity and modal benchmark checks on
  $\mathsf{G4iSLt}$.

## Source correspondence

* Section 2.4, Theorem 1 and proof item (1) (lines 547–565) $\leftrightarrow$
  `ISLFormula.ISLHProves.exists_g4iSLtPrv`, `ISLFormula.islhProves_empty_iff_g4iSLtPrv_nil`,
  `ISLFormula.islhProves_setOf_mem_iff_g4iSLtPrv`, `ISLFormula.islhProves_iff_exists_g4iSLtPrv`.

## Formalization Notes

None.
-/

public section

universe u

namespace Papers.arxiv_2309_00486

namespace ISLFormula

variable {α : Type u}

/-! ### Structural Context Inclusion in $\mathsf{G4iSLt}$ -/

private noncomputable def subcontextAppendAux :
    ∀ (Δ Γ : List (ISLFormula α)) {χ : ISLFormula α},
      (∀ θ ∈ Δ, θ ∈ Γ) → G4iSLtProof (Δ ++ Γ) χ → G4iSLtProof Γ χ
  | [], _, _, _, d => d
  | ψ :: Δ, Γ, _, hsub, d =>
    have hψ : ψ ∈ Δ ++ Γ := List.mem_append_right Δ (hsub ψ List.mem_cons_self)
    have hrest : ∀ θ ∈ Δ, θ ∈ Γ := fun θ hθ ↦ hsub θ (List.mem_cons_of_mem ψ hθ)
    subcontextAppendAux Δ Γ hrest (d.ctrMem hψ)

/-- Transfers a $\mathsf{G4iSLt}$ proof tree from antecedent $\Gamma'$ to any antecedent $\Gamma$
every element of $\Gamma'$ belongs to, using weakening and contraction. -/
noncomputable def G4iSLtProof.subcontext {Γ' Γ : List (ISLFormula α)} {χ : ISLFormula α}
    (hsub : ∀ ψ ∈ Γ', ψ ∈ Γ) (d : G4iSLtProof Γ' χ) : G4iSLtProof Γ χ :=
  subcontextAppendAux Γ' Γ hsub (d.wknAppendRight Γ)

/-- Transfers $\mathsf{G4iSLt}$ provability along context inclusion $\Gamma' \subseteq \Gamma$. -/
theorem G4iSLtPrv.subcontext {Γ' Γ : List (ISLFormula α)} {χ : ISLFormula α}
    (hsub : ∀ ψ ∈ Γ', ψ ∈ Γ) (hprv : G4iSLtPrv Γ' χ) : G4iSLtPrv Γ χ :=
  let ⟨d⟩ := hprv; ⟨d.subcontext hsub⟩

/-! ### Strong Completeness and Equivalence Between $\mathsf{iSLH}$ and $\mathsf{G4iSLt}$ -/

/-- Strong completeness of $\mathsf{G4iSLt}$ with respect to the generalised Hilbert calculus
$\mathsf{iSLH}$: if $\Gamma \vdash_{\mathsf{iSLH}} \varphi$, then there exists a finite list of
formulas $\Gamma' \subseteq \Gamma$ such that $\Gamma' \Rightarrow \varphi$ is provable in
$\mathsf{G4iSLt}$. -/
theorem ISLHProves.exists_g4iSLtPrv {Γ : Set (ISLFormula α)} {φ : ISLFormula α}
    (h : ISLHProves Γ φ) :
    ∃ Γ' : List (ISLFormula α), (∀ ψ ∈ Γ', ψ ∈ Γ) ∧ G4iSLtPrv Γ' φ := by
  induction h with
  | ax hax =>
    exact ⟨[], by simp, hax.g4iSLtPrv⟩
  | el hel =>
    exact ⟨[_], by simp [hel], G4iSLtPrv.idCons _ []⟩
  | nec _ ih =>
    rcases ih with ⟨Γ', hsub, ⟨d⟩⟩
    cases Γ' with
    | nil =>
      exact ⟨[], by simp, ⟨.sltR (d.wknCons (.box _))⟩⟩
    | cons ψ _ =>
      exact False.elim (hsub ψ List.mem_cons_self)
  | mp _ _ ih₁ ih₂ =>
    rcases ih₁ with ⟨Γ₁', hsub₁, ⟨d₁⟩⟩
    rcases ih₂ with ⟨Γ₂', hsub₂, ⟨d₂⟩⟩
    refine ⟨Γ₁' ++ Γ₂', ?_, ?_⟩
    · intro θ hθ
      rcases List.mem_append.mp hθ with hθ₁ | hθ₂
      · exact hsub₁ θ hθ₁
      · exact hsub₂ θ hθ₂
    · have d₁' : G4iSLtProof (Γ₁' ++ Γ₂') _ := d₁.wknAppendRight Γ₂'
      have d₂' : G4iSLtProof (_ :: (Γ₁' ++ Γ₂')) _ := (d₂.wknAppendLeft Γ₁').impRInv
      exact ⟨d₁'.cutCons d₂'⟩

/-- Completeness of $\mathsf{G4iSLt}$ for finite list contexts: if
$\{\psi \mid \psi \in \Gamma\} \vdash_{\mathsf{iSLH}} \varphi$, then $\Gamma \Rightarrow \varphi$
is provable in $\mathsf{G4iSLt}$. -/
theorem ISLHProves.g4iSLtPrv_of_list {Γ : List (ISLFormula α)} {φ : ISLFormula α}
    (h : ISLHProves {ψ | ψ ∈ Γ} φ) : G4iSLtPrv Γ φ := by
  rcases h.exists_g4iSLtPrv with ⟨Γ', hsub, hprv⟩
  exact hprv.subcontext hsub

/-- Equivalence of theoremhood in $\mathsf{iSLH}$ and empty-antecedent provability in
$\mathsf{G4iSLt}$: for every formula $\varphi$,
$$\emptyset \vdash_{\mathsf{iSLH}} \varphi \iff \vdash_{\mathsf{G4iSLt}} \Rightarrow \varphi.$$ -/
theorem islhProves_empty_iff_g4iSLtPrv_nil (φ : ISLFormula α) :
    ISLHProves (∅ : Set (ISLFormula α)) φ ↔ G4iSLtPrv [] φ := by
  constructor
  · intro h
    rcases h.exists_g4iSLtPrv with ⟨Γ', hsub, hprv⟩
    cases Γ' with
    | nil => exact hprv
    | cons ψ _ => exact False.elim (hsub ψ List.mem_cons_self)
  · intro hprv
    have h := hprv.islhProves
    have hempty :
        ({ψ : ISLFormula α | ψ ∈ ([] : List (ISLFormula α))} : Set (ISLFormula α)) = ∅ := by
      ext ψ; simp
    rwa [hempty] at h

/-- Deductive equivalence between $\mathsf{iSLH}$ and $\mathsf{G4iSLt}$ over any finite list
context $\Gamma$:
$$\{\psi \mid \psi \in \Gamma\} \vdash_{\mathsf{iSLH}} \varphi \iff
  \vdash_{\mathsf{G4iSLt}} \Gamma \Rightarrow \varphi.$$ -/
theorem islhProves_setOf_mem_iff_g4iSLtPrv (Γ : List (ISLFormula α)) (φ : ISLFormula α) :
    ISLHProves {ψ | ψ ∈ Γ} φ ↔ G4iSLtPrv Γ φ :=
  ⟨ISLHProves.g4iSLtPrv_of_list, G4iSLtPrv.islhProves⟩

/-- Finite-compactness deductive equivalence between $\mathsf{iSLH}$ and $\mathsf{G4iSLt}$ over an
arbitrary assumption set $\Gamma$:
$$\Gamma \vdash_{\mathsf{iSLH}} \varphi \iff
  \exists \Gamma', (\forall \psi \in \Gamma', \psi \in \Gamma) \land
  \vdash_{\mathsf{G4iSLt}} \Gamma' \Rightarrow \varphi.$$ -/
theorem islhProves_iff_exists_g4iSLtPrv (Γ : Set (ISLFormula α)) (φ : ISLFormula α) :
    ISLHProves Γ φ ↔
      ∃ Γ' : List (ISLFormula α), (∀ ψ ∈ Γ', ψ ∈ Γ) ∧ G4iSLtPrv Γ' φ := by
  constructor
  · exact ISLHProves.exists_g4iSLtPrv
  · rintro ⟨Γ', hsub, hprv⟩
    exact hprv.islhProves.mono (fun ψ hψ ↦ hsub ψ hψ)

/-- Equivalence of theoremhood in $\mathsf{iSLH}$ with empty-antecedent provability in
$\mathsf{G4iSLt} + (\mathrm{cut})$. -/
theorem islhProves_empty_iff_g4iSLtCutPrv_nil (φ : ISLFormula α) :
    ISLHProves (∅ : Set (ISLFormula α)) φ ↔ G4iSLtCutPrv [] φ :=
  (islhProves_empty_iff_g4iSLtPrv_nil φ).trans g4iSLtCutPrv_iff_g4iSLtPrv.symm

/-! ### Intended-Domain Non-Vacuity and Modal Benchmarks in $\mathsf{G4iSLt}$ -/

/-- The Strong Löb axiom $(\Box\varphi \to \varphi) \to \varphi$ is provable from the empty
antecedent in $\mathsf{G4iSLt}$. -/
theorem g4iSLtPrv_strong_lob (φ : ISLFormula α) :
    G4iSLtPrv [] (.imp (.imp (.box φ) φ) φ) :=
  (IsAxiom.a11 φ).g4iSLtPrv

/-- The completeness (coreflection) principle $\varphi \to \Box\varphi$ is provable from the empty
antecedent in $\mathsf{G4iSLt}$. -/
theorem g4iSLtPrv_completeness_axiom (φ : ISLFormula α) :
    G4iSLtPrv [] (.imp φ (.box φ)) :=
  (islhProves_empty_iff_g4iSLtPrv_nil _).mp (ISLHProves.imp_box ∅ φ)

/-- The Gödel–Löb axiom $\Box(\Box\varphi \to \varphi) \to \Box\varphi$ is provable from the empty
antecedent in $\mathsf{G4iSLt}$. -/
theorem g4iSLtPrv_lob (φ : ISLFormula α) :
    G4iSLtPrv [] (.imp (.box (.imp (.box φ) φ)) (.box φ)) :=
  (islhProves_empty_iff_g4iSLtPrv_nil _).mp (ISLHProves.lob ∅ φ)

/-- Consistency of $\mathsf{G4iSLt}$: the empty-antecedent sequent $\Rightarrow \bot$ is not
provable in $\mathsf{G4iSLt}$. -/
theorem not_g4iSLtPrv_bot : ¬ G4iSLtPrv ([] : List (ISLFormula α)) .bot := by
  rw [← islhProves_empty_iff_g4iSLtPrv_nil]
  exact not_islhProves_bot

/-- Non-triviality of the modal operator $\Box$ in $\mathsf{G4iSLt}$: the converse reflexion
sequent $\Rightarrow \Box p \to p$ is not provable in $\mathsf{G4iSLt}$. -/
theorem not_g4iSLtPrv_box_var_imp_var (p : α) :
    ¬ G4iSLtPrv [] (.imp (.box (.var p)) (.var p)) := by
  rw [← islhProves_empty_iff_g4iSLtPrv_nil]
  exact not_islhProves_box_var_imp_var p

end ISLFormula

end Papers.arxiv_2309_00486

end
