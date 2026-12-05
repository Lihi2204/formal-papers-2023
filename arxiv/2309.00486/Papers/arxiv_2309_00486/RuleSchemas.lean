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

public import Papers.arxiv_2309_00486.Invertibility
public import Papers.arxiv_2309_00486.Termination

/-!
# General Sequent Derivations, Rule Schemas of $\mathsf{G4iSLt}$, Invertibility, and Admissibility

This module formalizes general sequent derivations and proofs over arbitrary rule schemas, the
rule-schema presentation of $\mathsf{G4iSLt}$ and its height-preserving equivalence with
`ISLFormula.G4iSLtProof`, upward shortlex decrease of $\Theta$ across instances of
`ISLFormula.g4iSLtRuleSchema`, and schema-level height-preserving invertibility and admissibility
theorems from Sections 2.4, 3, and 4.3 of Shillito, van der Giessen, Goré, and Iemhoff, *A new
calculus for intuitionistic Strong Löb logic: strong termination and cut-elimination, formalised*
(`arXiv:2309.00486v1`), proved under standard Lean axioms:

1. **General sequent derivations, proofs, and height (Section 2.4)**:
   Finite derivation trees `ISLFormula.SequentDerivation C S` over an arbitrary rule schema
   `C : ISLFormula.SequentRuleSchema α` (allowing open assumption leaves as well as initial and
   interior rule steps), the proof predicate `ISLFormula.SequentDerivation.IsProof` characterizing
   derivations whose leaves are zero-premise initial rule instances, and the derivation height
   function `ISLFormula.SequentDerivation.height`.
2. **Rule schemas of $\mathsf{G4iSLt}$, proof equivalence, and upward $\Theta$-decrease**:
   The fourteen individual rule schemas of $\mathsf{G4iSLt}$ and their union
   `ISLFormula.g4iSLtRuleSchema`, the height-preserving correspondence between
   `ISLFormula.G4iSLtProof` and closed proofs in
   `ISLFormula.SequentDerivation ISLFormula.g4iSLtRuleSchema`, and the rule-instance formulation of
   upward $<_{\mathrm{slex}}$-decrease of $\Theta$ across every rule instance of
   $\mathsf{G4iSLt}$.
3. **Height-preserving invertibility and admissibility of rule schemas (Section 3)**:
   Schema-level `ISLFormula.IsHeightPreservingInvertibleRule` proofs for $(\land\mathrm{R})$,
   $(\land\mathrm{L})$, $(\lor\mathrm{L})$, $({\to}\mathrm{R})$, $(p{\to}\mathrm{L})$,
   $(\land{\to}\mathrm{L})$, and $(\lor{\to}\mathrm{L})$, together with schema-level
   `ISLFormula.IsHeightPreservingAdmissibleRule` proofs for $(\mathrm{Exc})$, $(\mathrm{Wkn})$,
   $(\boxtimes)$, $(\Box{\to}\mathrm{LIR})$, and $({\to}{\to}\mathrm{LIR})$.

## Main declarations

* `ISLFormula.SequentDerivation`, `ISLFormula.SequentDerivation.IsProof`,
  `ISLFormula.SequentDerivation.height`: general sequent derivations, closed proofs, and derivation
  height over an arbitrary rule schema.
* `ISLFormula.botLRuleSchema` .. `ISLFormula.impImpLRuleSchema`, `ISLFormula.g4iSLtRuleSchema`:
  individual rule schemas of $\mathsf{G4iSLt}$ and their union.
* `ISLFormula.G4iSLtProof.toSequentDerivation`, `ISLFormula.SequentDerivation.toG4iSLtProof`,
  `ISLFormula.g4iSLtPrv_iff_exists_sequentDerivation_isProof`: height-preserving correspondence
  between `G4iSLtProof` and proofs in `SequentDerivation g4iSLtRuleSchema`.
* `ISLFormula.g4iSLtSearchStep_of_mem_g4iSLtRuleSchema`,
  `ISLFormula.thetaMeasure_shortlex_of_mem_g4iSLtRuleSchema`: upward $<_{\mathrm{slex}}$-decrease
  of $\Theta$ on rule instances in `g4iSLtRuleSchema`.
* `ISLFormula.isHeightPreservingInvertibleRule_andRRuleSchema` ..
  `ISLFormula.isHeightPreservingInvertibleRule_orImpLRuleSchema`: height-preserving invertibility
  of the invertible rule schemas of $\mathsf{G4iSLt}$.
* `ISLFormula.excRuleSchema`, `ISLFormula.wknRuleSchema`, `ISLFormula.unboxLRuleSchema`,
  `ISLFormula.boxImpLIRRuleSchema`, `ISLFormula.impImpLIRRuleSchema`, and their
  `IsHeightPreservingAdmissibleRule` theorems.

## Source correspondence

* Section 2.4, Definition 4 `\label{def-sd}` (lines 383–388) $\leftrightarrow$
  `ISLFormula.SequentDerivation`, `ISLFormula.SequentDerivation.IsProof`.
* Section 2.4, Definition 5 (lines 399–401) $\leftrightarrow$
  `ISLFormula.SequentDerivation.height`.
* Section 2.4, Definition 6 `\label{GenDefAdmInv}` and Figure 2 `\label{fig:iseq-pc}`
  (lines 403–508) $\leftrightarrow$ `ISLFormula.botLRuleSchema` ..
  `ISLFormula.impImpLRuleSchema`, `ISLFormula.g4iSLtRuleSchema`,
  `ISLFormula.G4iSLtProof.toSequentDerivation`, `ISLFormula.SequentDerivation.toG4iSLtProof`,
  `ISLFormula.g4iSLtPrv_iff_exists_sequentDerivation_isProof`.
* Section 3, Lemma 2 `\label{lem:inv_rules}` (lines 578–580) $\leftrightarrow$
  `ISLFormula.isHeightPreservingInvertibleRule_andRRuleSchema`,
  `ISLFormula.isHeightPreservingInvertibleRule_andLRuleSchema`,
  `ISLFormula.isHeightPreservingInvertibleRule_orLRuleSchema`,
  `ISLFormula.isHeightPreservingInvertibleRule_impRRuleSchema`,
  `ISLFormula.isHeightPreservingInvertibleRule_impVarLRuleSchema`,
  `ISLFormula.isHeightPreservingInvertibleRule_andImpLRuleSchema`,
  `ISLFormula.isHeightPreservingInvertibleRule_orImpLRuleSchema`.
* Section 3, Figure 3 `\label{fig:adm}`, top block (lines 586–622) $\leftrightarrow$
  `ISLFormula.excRuleSchema`, `ISLFormula.wknRuleSchema`, `ISLFormula.unboxLRuleSchema`,
  `ISLFormula.boxImpLIRRuleSchema`, `ISLFormula.impImpLIRRuleSchema`,
  `ISLFormula.isHeightPreservingAdmissibleRule_excRuleSchema`,
  `ISLFormula.isHeightPreservingAdmissibleRule_wknRuleSchema`,
  `ISLFormula.isHeightPreservingAdmissibleRule_unboxLRuleSchema`,
  `ISLFormula.isHeightPreservingAdmissibleRule_boxImpLIRRuleSchema`,
  `ISLFormula.isHeightPreservingAdmissibleRule_impImpLIRRuleSchema`.
* Section 4.3, Lemma 3 `\label{lem:meas-decr-rule}` (lines 785–791) $\leftrightarrow$
  `ISLFormula.g4iSLtSearchStep_of_mem_g4iSLtRuleSchema`,
  `ISLFormula.thetaMeasure_shortlex_of_mem_g4iSLtRuleSchema`.

## Formalization Notes

None.
-/

public section

universe u

namespace Papers.arxiv_2309_00486

namespace ISLFormula

variable {α : Type u}

/-! ### General Sequent Derivations, Closed Proofs, and Height -/

/-- Finite derivation trees of a sequent `S` in an arbitrary sequent calculus `C` (modeled as a set
of sequent rule instances), allowing unjustified open assumption leaves as well as initial and
interior rule steps from `C`. -/
inductive SequentDerivation (C : SequentRuleSchema α) : ISLSequent α → Type u where
  /-- An open leaf (unjustified assumption sequent) at `S`. -/
  | openLeaf (S : ISLSequent α) : SequentDerivation C S
  /-- An interior (or initial) rule step applying an instance `r ∈ C` to derivations of its
  premises. -/
  | step (r : SequentRuleInstance α) (hr : r ∈ C)
      (children : ∀ i : Fin r.premises.length, SequentDerivation C r.premises[i]) :
      SequentDerivation C r.conclusion

namespace SequentDerivation

/-- A sequent derivation is a *proof* if it contains no open leaves, so every leaf of the tree is a
zero-premise rule step (the conclusion of an instance of an initial rule in `C`). -/
def IsProof {C : SequentRuleSchema α} : {S : ISLSequent α} → SequentDerivation C S → Prop
  | _, .openLeaf _ => False
  | _, .step _ _ children => ∀ i, (children i).IsProof

theorem isProof_def {C : SequentRuleSchema α} {S : ISLSequent α} (δ : SequentDerivation C S) :
    δ.IsProof = match δ with
      | .openLeaf _ => False
      | .step _ _ children => ∀ i, (children i).IsProof := by
  cases δ <;> rfl

@[simp]
theorem not_isProof_openLeaf {C : SequentRuleSchema α} (S : ISLSequent α) :
    ¬ (openLeaf S : SequentDerivation C S).IsProof := by
  exact id

@[simp]
theorem isProof_step {C : SequentRuleSchema α} (r : SequentRuleInstance α) (hr : r ∈ C)
    (children : ∀ i : Fin r.premises.length, SequentDerivation C r.premises[i]) :
    (step r hr children).IsProof ↔ ∀ i, (children i).IsProof := by
  rfl

/-- The height $h(\delta)$ of a sequent derivation tree: the maximum number of nodes on a path from
root to leaf. -/
def height {C : SequentRuleSchema α} : {S : ISLSequent α} → SequentDerivation C S → ℕ
  | _, .openLeaf _ => 1
  | _, .step r _ children =>
      (List.ofFn fun i : Fin r.premises.length ↦ (children i).height).foldr max 0 + 1

theorem height_def {C : SequentRuleSchema α} {S : ISLSequent α} (δ : SequentDerivation C S) :
    δ.height = match δ with
      | .openLeaf _ => 1
      | .step r _ children =>
          (List.ofFn fun i : Fin r.premises.length ↦ (children i).height).foldr max 0 + 1 := by
  cases δ <;> rfl

@[simp]
theorem height_openLeaf {C : SequentRuleSchema α} (S : ISLSequent α) :
    (openLeaf S : SequentDerivation C S).height = 1 := by
  rfl

theorem height_step {C : SequentRuleSchema α} (r : SequentRuleInstance α) (hr : r ∈ C)
    (children : ∀ i : Fin r.premises.length, SequentDerivation C r.premises[i]) :
    (step r hr children).height =
      (List.ofFn fun i : Fin r.premises.length ↦ (children i).height).foldr max 0 + 1 := by
  rfl

@[simp]
theorem height_step_nil {C : SequentRuleSchema α} (S : ISLSequent α)
    (hr : ({ premises := [], conclusion := S } : SequentRuleInstance α) ∈ C)
    (children : ∀ i : Fin ([] : List (ISLSequent α)).length, SequentDerivation C [][i]) :
    (step { premises := [], conclusion := S } hr children).height = 1 := by
  rfl

@[simp]
theorem height_step_singleton {C : SequentRuleSchema α} (S₁ S : ISLSequent α)
    (hr : ({ premises := [S₁], conclusion := S } : SequentRuleInstance α) ∈ C)
    (children : ∀ i : Fin [S₁].length, SequentDerivation C [S₁][i]) :
    (step { premises := [S₁], conclusion := S } hr children).height =
      (children ⟨0, Nat.zero_lt_one⟩).height + 1 := by
  simp [height_step]

@[simp]
theorem height_step_pair {C : SequentRuleSchema α} (S₁ S₂ S : ISLSequent α)
    (hr : ({ premises := [S₁, S₂], conclusion := S } : SequentRuleInstance α) ∈ C)
    (children : ∀ i : Fin [S₁, S₂].length, SequentDerivation C [S₁, S₂][i]) :
    (step { premises := [S₁, S₂], conclusion := S } hr children).height =
      max (children ⟨0, Nat.zero_lt_succ 1⟩).height
        (children ⟨1, Nat.succ_lt_succ Nat.zero_lt_one⟩).height + 1 := by
  simp [height_step]

/-- Every sequent derivation tree has height at least $1$. -/
theorem one_le_height {C : SequentRuleSchema α} {S : ISLSequent α}
    (δ : SequentDerivation C S) : 1 ≤ δ.height := by
  cases δ with
  | openLeaf _ => simp
  | step _ _ _ => rw [height_step]; omega

private def step0 {C : SequentRuleSchema α} {S : ISLSequent α}
    (hr : ({ premises := [], conclusion := S } : SequentRuleInstance α) ∈ C) :
    SequentDerivation C S :=
  step { premises := [], conclusion := S } hr (fun i ↦ Fin.elim0 i)

private theorem isProof_step0 {C : SequentRuleSchema α} {S : ISLSequent α}
    (hr : ({ premises := [], conclusion := S } : SequentRuleInstance α) ∈ C) :
    (step0 hr).IsProof := by
  rw [step0, isProof_step]; exact fun i ↦ Fin.elim0 i

private theorem height_step0 {C : SequentRuleSchema α} {S : ISLSequent α}
    (hr : ({ premises := [], conclusion := S } : SequentRuleInstance α) ∈ C) :
    (step0 hr).height = 1 := by rfl

private def step1 {C : SequentRuleSchema α} {S₁ S : ISLSequent α}
    (hr : ({ premises := [S₁], conclusion := S } : SequentRuleInstance α) ∈ C)
    (δ₁ : SequentDerivation C S₁) : SequentDerivation C S :=
  step { premises := [S₁], conclusion := S } hr (fun | ⟨0, _⟩ => δ₁)

private theorem isProof_step1 {C : SequentRuleSchema α} {S₁ S : ISLSequent α}
    (hr : ({ premises := [S₁], conclusion := S } : SequentRuleInstance α) ∈ C)
    (δ₁ : SequentDerivation C S₁) : (step1 hr δ₁).IsProof ↔ δ₁.IsProof := by
  rw [step1, isProof_step]
  exact ⟨fun h ↦ h ⟨0, Nat.zero_lt_one⟩, fun h ⟨0, _⟩ ↦ h⟩

private theorem height_step1 {C : SequentRuleSchema α} {S₁ S : ISLSequent α}
    (hr : ({ premises := [S₁], conclusion := S } : SequentRuleInstance α) ∈ C)
    (δ₁ : SequentDerivation C S₁) : (step1 hr δ₁).height = δ₁.height + 1 := by
  rw [step1, height_step_singleton]

private def step2 {C : SequentRuleSchema α} {S₁ S₂ S : ISLSequent α}
    (hr : ({ premises := [S₁, S₂], conclusion := S } : SequentRuleInstance α) ∈ C)
    (δ₁ : SequentDerivation C S₁) (δ₂ : SequentDerivation C S₂) : SequentDerivation C S :=
  step { premises := [S₁, S₂], conclusion := S } hr (fun | ⟨0, _⟩ => δ₁ | ⟨1, _⟩ => δ₂)

private theorem isProof_step2 {C : SequentRuleSchema α} {S₁ S₂ S : ISLSequent α}
    (hr : ({ premises := [S₁, S₂], conclusion := S } : SequentRuleInstance α) ∈ C)
    (δ₁ : SequentDerivation C S₁) (δ₂ : SequentDerivation C S₂) :
    (step2 hr δ₁ δ₂).IsProof ↔ δ₁.IsProof ∧ δ₂.IsProof := by
  rw [step2, isProof_step]
  exact ⟨fun h ↦ ⟨h ⟨0, Nat.zero_lt_succ 1⟩, h ⟨1, Nat.succ_lt_succ Nat.zero_lt_one⟩⟩,
    fun | ⟨h₁, _⟩, ⟨0, _⟩ => h₁ | ⟨_, h₂⟩, ⟨1, _⟩ => h₂⟩

private theorem height_step2 {C : SequentRuleSchema α} {S₁ S₂ S : ISLSequent α}
    (hr : ({ premises := [S₁, S₂], conclusion := S } : SequentRuleInstance α) ∈ C)
    (δ₁ : SequentDerivation C S₁) (δ₂ : SequentDerivation C S₂) :
    (step2 hr δ₁ δ₂).height = max δ₁.height δ₂.height + 1 := by
  rw [step2, height_step_pair]

end SequentDerivation

/-! ### Rule Schemas of $\mathsf{G4iSLt}$ and Correspondence with `G4iSLtProof` -/

/-- Rule schema $(\bot\mathrm{L})$ of $\mathsf{G4iSLt}$. -/
def botLRuleSchema : SequentRuleSchema α :=
  { r | ∃ (Γ₀ Γ₁ : List (ISLFormula α)) (χ : ISLFormula α),
      r = { premises := [], conclusion := (Γ₀ ++ .bot :: Γ₁, χ) } }

theorem botLRuleSchema_def : (@botLRuleSchema α) =
    { r | ∃ (Γ₀ Γ₁ : List (ISLFormula α)) (χ : ISLFormula α),
        r = { premises := [], conclusion := (Γ₀ ++ .bot :: Γ₁, χ) } } := by rfl

/-- Rule schema $(\mathrm{IdP})$ of $\mathsf{G4iSLt}$. -/
def idPRuleSchema : SequentRuleSchema α :=
  { r | ∃ (Γ₀ Γ₁ : List (ISLFormula α)) (p : α),
      r = { premises := [], conclusion := (Γ₀ ++ .var p :: Γ₁, .var p) } }

theorem idPRuleSchema_def : (@idPRuleSchema α) =
    { r | ∃ (Γ₀ Γ₁ : List (ISLFormula α)) (p : α),
        r = { premises := [], conclusion := (Γ₀ ++ .var p :: Γ₁, .var p) } } := by rfl

/-- Rule schema $(\land\mathrm{L})$ of $\mathsf{G4iSLt}$. -/
def andLRuleSchema : SequentRuleSchema α :=
  { r | ∃ (Γ₀ Γ₁ : List (ISLFormula α)) (φ ψ χ : ISLFormula α),
      r = { premises := [(Γ₀ ++ φ :: ψ :: Γ₁, χ)], conclusion := (Γ₀ ++ .and φ ψ :: Γ₁, χ) } }

theorem andLRuleSchema_def : (@andLRuleSchema α) =
    { r | ∃ (Γ₀ Γ₁ : List (ISLFormula α)) (φ ψ χ : ISLFormula α),
        r = { premises := [(Γ₀ ++ φ :: ψ :: Γ₁, χ)],
              conclusion := (Γ₀ ++ .and φ ψ :: Γ₁, χ) } } := by rfl

/-- Rule schema $(\land\mathrm{R})$ of $\mathsf{G4iSLt}$. -/
def andRRuleSchema : SequentRuleSchema α :=
  { r | ∃ (Γ : List (ISLFormula α)) (φ ψ : ISLFormula α),
      r = { premises := [(Γ, φ), (Γ, ψ)], conclusion := (Γ, .and φ ψ) } }

theorem andRRuleSchema_def : (@andRRuleSchema α) =
    { r | ∃ (Γ : List (ISLFormula α)) (φ ψ : ISLFormula α),
        r = { premises := [(Γ, φ), (Γ, ψ)], conclusion := (Γ, .and φ ψ) } } := by rfl

/-- Rule schema $(\lor\mathrm{L})$ of $\mathsf{G4iSLt}$. -/
def orLRuleSchema : SequentRuleSchema α :=
  { r | ∃ (Γ₀ Γ₁ : List (ISLFormula α)) (φ ψ χ : ISLFormula α),
      r = { premises := [(Γ₀ ++ φ :: Γ₁, χ), (Γ₀ ++ ψ :: Γ₁, χ)],
            conclusion := (Γ₀ ++ .or φ ψ :: Γ₁, χ) } }

theorem orLRuleSchema_def : (@orLRuleSchema α) =
    { r | ∃ (Γ₀ Γ₁ : List (ISLFormula α)) (φ ψ χ : ISLFormula α),
        r = { premises := [(Γ₀ ++ φ :: Γ₁, χ), (Γ₀ ++ ψ :: Γ₁, χ)],
              conclusion := (Γ₀ ++ .or φ ψ :: Γ₁, χ) } } := by rfl

/-- Rule schema $(\lor\mathrm{R}_1)$ of $\mathsf{G4iSLt}$. -/
def orR1RuleSchema : SequentRuleSchema α :=
  { r | ∃ (Γ : List (ISLFormula α)) (φ₁ φ₂ : ISLFormula α),
      r = { premises := [(Γ, φ₁)], conclusion := (Γ, .or φ₁ φ₂) } }

theorem orR1RuleSchema_def : (@orR1RuleSchema α) =
    { r | ∃ (Γ : List (ISLFormula α)) (φ₁ φ₂ : ISLFormula α),
        r = { premises := [(Γ, φ₁)], conclusion := (Γ, .or φ₁ φ₂) } } := by rfl

/-- Rule schema $(\lor\mathrm{R}_2)$ of $\mathsf{G4iSLt}$. -/
def orR2RuleSchema : SequentRuleSchema α :=
  { r | ∃ (Γ : List (ISLFormula α)) (φ₁ φ₂ : ISLFormula α),
      r = { premises := [(Γ, φ₂)], conclusion := (Γ, .or φ₁ φ₂) } }

theorem orR2RuleSchema_def : (@orR2RuleSchema α) =
    { r | ∃ (Γ : List (ISLFormula α)) (φ₁ φ₂ : ISLFormula α),
        r = { premises := [(Γ, φ₂)], conclusion := (Γ, .or φ₁ φ₂) } } := by rfl

/-- Rule schema $(p{\to}\mathrm{L})$ of $\mathsf{G4iSLt}$, requiring
$p \in \Gamma_0 \mathbin{+\!\!+} \Gamma_1$. -/
def impVarLRuleSchema : SequentRuleSchema α :=
  { r | ∃ (Γ₀ Γ₁ : List (ISLFormula α)) (p : α) (φ χ : ISLFormula α),
      .var p ∈ Γ₀ ++ Γ₁ ∧
        r = { premises := [(Γ₀ ++ φ :: Γ₁, χ)], conclusion := (Γ₀ ++ .imp (.var p) φ :: Γ₁, χ) } }

theorem impVarLRuleSchema_def : (@impVarLRuleSchema α) =
    { r | ∃ (Γ₀ Γ₁ : List (ISLFormula α)) (p : α) (φ χ : ISLFormula α),
        .var p ∈ Γ₀ ++ Γ₁ ∧
          r = { premises := [(Γ₀ ++ φ :: Γ₁, χ)],
                conclusion := (Γ₀ ++ .imp (.var p) φ :: Γ₁, χ) } } := by rfl

/-- Rule schema $({\to}\mathrm{R})$ of $\mathsf{G4iSLt}$. -/
def impRRuleSchema : SequentRuleSchema α :=
  { r | ∃ (Γ : List (ISLFormula α)) (φ ψ : ISLFormula α),
      r = { premises := [(φ :: Γ, ψ)], conclusion := (Γ, .imp φ ψ) } }

theorem impRRuleSchema_def : (@impRRuleSchema α) =
    { r | ∃ (Γ : List (ISLFormula α)) (φ ψ : ISLFormula α),
        r = { premises := [(φ :: Γ, ψ)], conclusion := (Γ, .imp φ ψ) } } := by rfl

/-- Rule schema $(\Box{\to}\mathrm{L})$ of $\mathsf{G4iSLt}$. -/
def boxImpLRuleSchema : SequentRuleSchema α :=
  { r | ∃ (Γ₀ Γ₁ : List (ISLFormula α)) (φ ψ χ : ISLFormula α),
      r = { premises := [(.box φ :: (unboxContext Γ₀ ++ ψ :: unboxContext Γ₁), φ),
                         (Γ₀ ++ ψ :: Γ₁, χ)],
            conclusion := (Γ₀ ++ .imp (.box φ) ψ :: Γ₁, χ) } }

theorem boxImpLRuleSchema_def : (@boxImpLRuleSchema α) =
    { r | ∃ (Γ₀ Γ₁ : List (ISLFormula α)) (φ ψ χ : ISLFormula α),
        r = { premises := [(.box φ :: (unboxContext Γ₀ ++ ψ :: unboxContext Γ₁), φ),
                           (Γ₀ ++ ψ :: Γ₁, χ)],
              conclusion := (Γ₀ ++ .imp (.box φ) ψ :: Γ₁, χ) } } := by rfl

/-- Rule schema $(\mathrm{SLtR})$ of $\mathsf{G4iSLt}$. -/
def sltRRuleSchema : SequentRuleSchema α :=
  { r | ∃ (Γ : List (ISLFormula α)) (φ : ISLFormula α),
      r = { premises := [(.box φ :: unboxContext Γ, φ)], conclusion := (Γ, .box φ) } }

theorem sltRRuleSchema_def : (@sltRRuleSchema α) =
    { r | ∃ (Γ : List (ISLFormula α)) (φ : ISLFormula α),
        r = { premises := [(.box φ :: unboxContext Γ, φ)], conclusion := (Γ, .box φ) } } := by rfl

/-- Rule schema $(\land{\to}\mathrm{L})$ of $\mathsf{G4iSLt}$. -/
def andImpLRuleSchema : SequentRuleSchema α :=
  { r | ∃ (Γ₀ Γ₁ : List (ISLFormula α)) (φ ψ χ δ : ISLFormula α),
      r = { premises := [(Γ₀ ++ .imp φ (.imp ψ χ) :: Γ₁, δ)],
            conclusion := (Γ₀ ++ .imp (.and φ ψ) χ :: Γ₁, δ) } }

theorem andImpLRuleSchema_def : (@andImpLRuleSchema α) =
    { r | ∃ (Γ₀ Γ₁ : List (ISLFormula α)) (φ ψ χ δ : ISLFormula α),
        r = { premises := [(Γ₀ ++ .imp φ (.imp ψ χ) :: Γ₁, δ)],
              conclusion := (Γ₀ ++ .imp (.and φ ψ) χ :: Γ₁, δ) } } := by rfl

/-- Rule schema $(\lor{\to}\mathrm{L})$ of $\mathsf{G4iSLt}$. -/
def orImpLRuleSchema : SequentRuleSchema α :=
  { r | ∃ (Γ₀ Γ₁ : List (ISLFormula α)) (φ ψ χ δ : ISLFormula α),
      r = { premises := [(Γ₀ ++ .imp φ χ :: .imp ψ χ :: Γ₁, δ)],
            conclusion := (Γ₀ ++ .imp (.or φ ψ) χ :: Γ₁, δ) } }

theorem orImpLRuleSchema_def : (@orImpLRuleSchema α) =
    { r | ∃ (Γ₀ Γ₁ : List (ISLFormula α)) (φ ψ χ δ : ISLFormula α),
        r = { premises := [(Γ₀ ++ .imp φ χ :: .imp ψ χ :: Γ₁, δ)],
              conclusion := (Γ₀ ++ .imp (.or φ ψ) χ :: Γ₁, δ) } } := by rfl

/-- Rule schema $({\to}{\to}\mathrm{L})$ of $\mathsf{G4iSLt}$. -/
def impImpLRuleSchema : SequentRuleSchema α :=
  { r | ∃ (Γ₀ Γ₁ : List (ISLFormula α)) (φ ψ χ δ : ISLFormula α),
      r = { premises := [(Γ₀ ++ .imp ψ χ :: Γ₁, .imp φ ψ), (Γ₀ ++ χ :: Γ₁, δ)],
            conclusion := (Γ₀ ++ .imp (.imp φ ψ) χ :: Γ₁, δ) } }

theorem impImpLRuleSchema_def : (@impImpLRuleSchema α) =
    { r | ∃ (Γ₀ Γ₁ : List (ISLFormula α)) (φ ψ χ δ : ISLFormula α),
        r = { premises := [(Γ₀ ++ .imp ψ χ :: Γ₁, .imp φ ψ), (Γ₀ ++ χ :: Γ₁, δ)],
              conclusion := (Γ₀ ++ .imp (.imp φ ψ) χ :: Γ₁, δ) } } := by rfl

/-- The full rule schema of the sequent calculus $\mathsf{G4iSLt}$, defined as the union of its
fourteen individual rule schemas. -/
def g4iSLtRuleSchema : SequentRuleSchema α :=
  botLRuleSchema ∪ idPRuleSchema ∪ andLRuleSchema ∪ andRRuleSchema ∪
    orLRuleSchema ∪ orR1RuleSchema ∪ orR2RuleSchema ∪ impVarLRuleSchema ∪
    impRRuleSchema ∪ boxImpLRuleSchema ∪ sltRRuleSchema ∪ andImpLRuleSchema ∪
    orImpLRuleSchema ∪ impImpLRuleSchema

theorem g4iSLtRuleSchema_def : (@g4iSLtRuleSchema α) =
    botLRuleSchema ∪ idPRuleSchema ∪ andLRuleSchema ∪ andRRuleSchema ∪
      orLRuleSchema ∪ orR1RuleSchema ∪ orR2RuleSchema ∪ impVarLRuleSchema ∪
      impRRuleSchema ∪ boxImpLRuleSchema ∪ sltRRuleSchema ∪ andImpLRuleSchema ∪
      orImpLRuleSchema ∪ impImpLRuleSchema := by rfl

private theorem mem_g4iSLtRuleSchema_iff {r : SequentRuleInstance α} :
    r ∈ g4iSLtRuleSchema ↔
      r ∈ botLRuleSchema ∨ r ∈ idPRuleSchema ∨ r ∈ andLRuleSchema ∨ r ∈ andRRuleSchema ∨
        r ∈ orLRuleSchema ∨ r ∈ orR1RuleSchema ∨ r ∈ orR2RuleSchema ∨ r ∈ impVarLRuleSchema ∨
        r ∈ impRRuleSchema ∨ r ∈ boxImpLRuleSchema ∨ r ∈ sltRRuleSchema ∨ r ∈ andImpLRuleSchema ∨
        r ∈ orImpLRuleSchema ∨ r ∈ impImpLRuleSchema := by
  simp only [g4iSLtRuleSchema_def, Set.mem_union]; tauto

/-- Translate a $\mathsf{G4iSLt}$ proof tree into a closed derivation tree over
`g4iSLtRuleSchema`. -/
def G4iSLtProof.toSequentDerivation {Γ : List (ISLFormula α)} {χ : ISLFormula α} :
    G4iSLtProof Γ χ → SequentDerivation g4iSLtRuleSchema (Γ, χ)
  | .botL Γ₀ Γ₁ χ =>
      SequentDerivation.step0 (by rw [mem_g4iSLtRuleSchema_iff]; exact .inl ⟨Γ₀, Γ₁, χ, rfl⟩)
  | .idP Γ₀ Γ₁ p =>
      SequentDerivation.step0 (by rw [mem_g4iSLtRuleSchema_iff]; exact .inr (.inl ⟨Γ₀, Γ₁, p, rfl⟩))
  | .andL (Γ₀ := Γ₀) (Γ₁ := Γ₁) (φ := φ) (ψ := ψ) (χ := χ) d =>
      SequentDerivation.step1
        (by rw [mem_g4iSLtRuleSchema_iff]; exact .inr (.inr (.inl ⟨Γ₀, Γ₁, φ, ψ, χ, rfl⟩)))
        d.toSequentDerivation
  | .andR (Γ := Γ) (φ := φ) (ψ := ψ) d₁ d₂ =>
      SequentDerivation.step2
        (by rw [mem_g4iSLtRuleSchema_iff]; exact .inr (.inr (.inr (.inl ⟨Γ, φ, ψ, rfl⟩))))
        d₁.toSequentDerivation d₂.toSequentDerivation
  | .orL (Γ₀ := Γ₀) (Γ₁ := Γ₁) (φ := φ) (ψ := ψ) (χ := χ) d₁ d₂ =>
      SequentDerivation.step2 (by
        rw [mem_g4iSLtRuleSchema_iff]
        exact .inr (.inr (.inr (.inr (.inl ⟨Γ₀, Γ₁, φ, ψ, χ, rfl⟩)))))
        d₁.toSequentDerivation d₂.toSequentDerivation
  | .orR1 (Γ := Γ) (φ₁ := φ₁) (φ₂ := φ₂) d =>
      SequentDerivation.step1 (by
        rw [mem_g4iSLtRuleSchema_iff]
        exact .inr (.inr (.inr (.inr (.inr (.inl ⟨Γ, φ₁, φ₂, rfl⟩))))))
        d.toSequentDerivation
  | .orR2 (Γ := Γ) (φ₁ := φ₁) (φ₂ := φ₂) d =>
      SequentDerivation.step1 (by
        rw [mem_g4iSLtRuleSchema_iff]
        exact .inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨Γ, φ₁, φ₂, rfl⟩)))))))
        d.toSequentDerivation
  | .impVarL (Γ₀ := Γ₀) (Γ₁ := Γ₁) (p := p) (φ := φ) (χ := χ) hp d =>
      SequentDerivation.step1 (by
        rw [mem_g4iSLtRuleSchema_iff]
        exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨Γ₀, Γ₁, p, φ, χ, hp, rfl⟩))))))))
        d.toSequentDerivation
  | .impR (Γ := Γ) (φ := φ) (ψ := ψ) d =>
      SequentDerivation.step1 (by
        rw [mem_g4iSLtRuleSchema_iff]
        exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨Γ, φ, ψ, rfl⟩)))))))))
        d.toSequentDerivation
  | .boxImpL (Γ₀ := Γ₀) (Γ₁ := Γ₁) (φ := φ) (ψ := ψ) (χ := χ) d₁ d₂ =>
      SequentDerivation.step2 (by
        rw [mem_g4iSLtRuleSchema_iff]
        exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr
          (.inl ⟨Γ₀, Γ₁, φ, ψ, χ, rfl⟩)))))))))) d₁.toSequentDerivation d₂.toSequentDerivation
  | .sltR (Γ := Γ) (φ := φ) d =>
      SequentDerivation.step1 (by
        rw [mem_g4iSLtRuleSchema_iff]
        exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr
          (.inl ⟨Γ, φ, rfl⟩))))))))))) d.toSequentDerivation
  | .andImpL (Γ₀ := Γ₀) (Γ₁ := Γ₁) (φ := φ) (ψ := ψ) (χ := χ) (δ := δ) d =>
      SequentDerivation.step1 (by
        rw [mem_g4iSLtRuleSchema_iff]
        exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr
          (.inl ⟨Γ₀, Γ₁, φ, ψ, χ, δ, rfl⟩)))))))))))) d.toSequentDerivation
  | .orImpL (Γ₀ := Γ₀) (Γ₁ := Γ₁) (φ := φ) (ψ := ψ) (χ := χ) (δ := δ) d =>
      SequentDerivation.step1 (by
        rw [mem_g4iSLtRuleSchema_iff]
        exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr
          (.inl ⟨Γ₀, Γ₁, φ, ψ, χ, δ, rfl⟩))))))))))))) d.toSequentDerivation
  | .impImpL (Γ₀ := Γ₀) (Γ₁ := Γ₁) (φ := φ) (ψ := ψ) (χ := χ) (δ := δ) d₁ d₂ =>
      SequentDerivation.step2 (by
        rw [mem_g4iSLtRuleSchema_iff]
        exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr
          (.inr ⟨Γ₀, Γ₁, φ, ψ, χ, δ, rfl⟩))))))))))))) d₁.toSequentDerivation d₂.toSequentDerivation

/-- Every derivation produced by `G4iSLtProof.toSequentDerivation` is a closed proof. -/
theorem G4iSLtProof.isProof_toSequentDerivation {Γ : List (ISLFormula α)} {χ : ISLFormula α}
    (d : G4iSLtProof Γ χ) : d.toSequentDerivation.IsProof := by
  induction d <;> simp [G4iSLtProof.toSequentDerivation, SequentDerivation.isProof_step0,
    SequentDerivation.isProof_step1, SequentDerivation.isProof_step2, *]

/-- `G4iSLtProof.toSequentDerivation` preserves derivation height on the nose. -/
@[simp]
theorem G4iSLtProof.height_toSequentDerivation {Γ : List (ISLFormula α)} {χ : ISLFormula α}
    (d : G4iSLtProof Γ χ) : d.toSequentDerivation.height = d.height := by
  induction d <;> simp [G4iSLtProof.toSequentDerivation, SequentDerivation.height_step0,
    SequentDerivation.height_step1, SequentDerivation.height_step2, *]

private theorem exists_child₁ {S₁ S : ISLSequent α}
    {children : ∀ i : Fin ({ premises := [S₁], conclusion := S } :
      SequentRuleInstance α).premises.length, SequentDerivation g4iSLtRuleSchema [S₁][i]}
    (ih : ∀ i, (children i).IsProof →
      ∃ d : G4iSLtProof [S₁][i].1 [S₁][i].2, d.height = (children i).height)
    (hchildren : ∀ i, (children i).IsProof) :
    ∃ d₁ : G4iSLtProof S₁.1 S₁.2,
      d₁.height = (List.ofFn fun i ↦ (children i).height).foldr max 0 := by
  rcases ih ⟨0, Nat.zero_lt_one⟩ (hchildren ⟨0, Nat.zero_lt_one⟩) with ⟨d₁, hd₁⟩
  exact ⟨d₁, by simpa using hd₁⟩

private theorem exists_child₂ {S₁ S₂ S : ISLSequent α}
    {children : ∀ i : Fin ({ premises := [S₁, S₂], conclusion := S } :
      SequentRuleInstance α).premises.length, SequentDerivation g4iSLtRuleSchema [S₁, S₂][i]}
    (ih : ∀ i, (children i).IsProof →
      ∃ d : G4iSLtProof [S₁, S₂][i].1 [S₁, S₂][i].2, d.height = (children i).height)
    (hchildren : ∀ i, (children i).IsProof) :
    ∃ (d₁ : G4iSLtProof S₁.1 S₁.2) (d₂ : G4iSLtProof S₂.1 S₂.2),
      max d₁.height d₂.height = (List.ofFn fun i ↦ (children i).height).foldr max 0 := by
  rcases ih ⟨0, Nat.zero_lt_succ 1⟩ (hchildren ⟨0, Nat.zero_lt_succ 1⟩) with ⟨d₁, hd₁⟩
  rcases ih ⟨1, Nat.succ_lt_succ Nat.zero_lt_one⟩
    (hchildren ⟨1, Nat.succ_lt_succ Nat.zero_lt_one⟩) with ⟨d₂, hd₂⟩
  exact ⟨d₁, d₂, by simpa using congrArg₂ max hd₁ hd₂⟩

private theorem exists_g4iSLtProof_height_eq {S : ISLSequent α}
    (δ : SequentDerivation g4iSLtRuleSchema S) (hδ : δ.IsProof) :
    ∃ d : G4iSLtProof S.1 S.2, d.height = δ.height := by
  induction δ with
  | openLeaf S => exact False.elim hδ
  | step r hr children ih =>
    have hchildren : ∀ i, (children i).IsProof :=
      (SequentDerivation.isProof_step r hr children).mp hδ
    rw [SequentDerivation.height_step]
    clear hδ
    rcases mem_g4iSLtRuleSchema_iff.mp hr with
      ⟨Γ₀, Γ₁, χ, rfl⟩ | ⟨Γ₀, Γ₁, p, rfl⟩ | ⟨Γ₀, Γ₁, φ, ψ, χ, rfl⟩ | ⟨Γ, φ, ψ, rfl⟩ |
      ⟨Γ₀, Γ₁, φ, ψ, χ, rfl⟩ | ⟨Γ, φ₁, φ₂, rfl⟩ | ⟨Γ, φ₁, φ₂, rfl⟩ |
      ⟨Γ₀, Γ₁, p, φ, χ, hp, rfl⟩ | ⟨Γ, φ, ψ, rfl⟩ | ⟨Γ₀, Γ₁, φ, ψ, χ, rfl⟩ |
      ⟨Γ, φ, rfl⟩ | ⟨Γ₀, Γ₁, φ, ψ, χ, δ₀, rfl⟩ | ⟨Γ₀, Γ₁, φ, ψ, χ, δ₀, rfl⟩ |
      ⟨Γ₀, Γ₁, φ, ψ, χ, δ₀, rfl⟩
    · exact ⟨.botL Γ₀ Γ₁ χ, rfl⟩
    · exact ⟨.idP Γ₀ Γ₁ p, rfl⟩
    · rcases exists_child₁ ih hchildren with ⟨d₁, hd₁⟩; exact ⟨.andL d₁, by simp [hd₁]⟩
    · rcases exists_child₂ ih hchildren with ⟨d₁, d₂, hd⟩; exact ⟨.andR d₁ d₂, by simp [hd]⟩
    · rcases exists_child₂ ih hchildren with ⟨d₁, d₂, hd⟩; exact ⟨.orL d₁ d₂, by simp [hd]⟩
    · rcases exists_child₁ ih hchildren with ⟨d₁, hd₁⟩; exact ⟨.orR1 d₁, by simp [hd₁]⟩
    · rcases exists_child₁ ih hchildren with ⟨d₁, hd₁⟩; exact ⟨.orR2 d₁, by simp [hd₁]⟩
    · rcases exists_child₁ ih hchildren with ⟨d₁, hd₁⟩; exact ⟨.impVarL hp d₁, by simp [hd₁]⟩
    · rcases exists_child₁ ih hchildren with ⟨d₁, hd₁⟩; exact ⟨.impR d₁, by simp [hd₁]⟩
    · rcases exists_child₂ ih hchildren with ⟨d₁, d₂, hd⟩; exact ⟨.boxImpL d₁ d₂, by simp [hd]⟩
    · rcases exists_child₁ ih hchildren with ⟨d₁, hd₁⟩; exact ⟨.sltR d₁, by simp [hd₁]⟩
    · rcases exists_child₁ ih hchildren with ⟨d₁, hd₁⟩; exact ⟨.andImpL d₁, by simp [hd₁]⟩
    · rcases exists_child₁ ih hchildren with ⟨d₁, hd₁⟩; exact ⟨.orImpL d₁, by simp [hd₁]⟩
    · rcases exists_child₂ ih hchildren with ⟨d₁, d₂, hd⟩; exact ⟨.impImpL d₁ d₂, by simp [hd]⟩

/-- Reify a closed proof in `SequentDerivation g4iSLtRuleSchema S` as a `G4iSLtProof` of equal
height. -/
noncomputable def SequentDerivation.toG4iSLtProof {S : ISLSequent α}
    (δ : SequentDerivation g4iSLtRuleSchema S) (hδ : δ.IsProof) : G4iSLtProof S.1 S.2 :=
  (exists_g4iSLtProof_height_eq δ hδ).choose

/-- `SequentDerivation.toG4iSLtProof` preserves derivation height on the nose. -/
@[simp]
theorem SequentDerivation.height_toG4iSLtProof {S : ISLSequent α}
    (δ : SequentDerivation g4iSLtRuleSchema S) (hδ : δ.IsProof) :
    (δ.toG4iSLtProof hδ).height = δ.height :=
  (exists_g4iSLtProof_height_eq δ hδ).choose_spec

/-- Provability `G4iSLtPrv Γ χ` is equivalent to the existence of a closed proof in
`SequentDerivation g4iSLtRuleSchema (Γ, χ)`. -/
theorem g4iSLtPrv_iff_exists_sequentDerivation_isProof
    {Γ : List (ISLFormula α)} {χ : ISLFormula α} :
    G4iSLtPrv Γ χ ↔ ∃ δ : SequentDerivation g4iSLtRuleSchema (Γ, χ), δ.IsProof := by
  rw [g4iSLtPrv_iff]
  exact ⟨fun ⟨d⟩ ↦ ⟨d.toSequentDerivation, d.isProof_toSequentDerivation⟩,
    fun ⟨δ, hδ⟩ ↦ ⟨δ.toG4iSLtProof hδ⟩⟩

/-! ### Upward $\Theta$-Decrease Across Rule Instances of $\mathsf{G4iSLt}$ -/

/-- Every premise of any rule instance in `g4iSLtRuleSchema` steps to the conclusion of that rule
instance under `G4iSLtSearchStep`. -/
theorem g4iSLtSearchStep_of_mem_g4iSLtRuleSchema {r : SequentRuleInstance α}
    (hr : r ∈ g4iSLtRuleSchema) {S : ISLSequent α} (hS : S ∈ r.premises) :
    G4iSLtSearchStep S r.conclusion := by
  rcases mem_g4iSLtRuleSchema_iff.mp hr with
    ⟨Γ₀, Γ₁, χ, rfl⟩ | ⟨Γ₀, Γ₁, p, rfl⟩ | ⟨Γ₀, Γ₁, φ, ψ, χ, rfl⟩ | ⟨Γ, φ, ψ, rfl⟩ |
    ⟨Γ₀, Γ₁, φ, ψ, χ, rfl⟩ | ⟨Γ, φ₁, φ₂, rfl⟩ | ⟨Γ, φ₁, φ₂, rfl⟩ |
    ⟨Γ₀, Γ₁, p, φ, χ, _, rfl⟩ | ⟨Γ, φ, ψ, rfl⟩ | ⟨Γ₀, Γ₁, φ, ψ, χ, rfl⟩ |
    ⟨Γ, φ, rfl⟩ | ⟨Γ₀, Γ₁, φ, ψ, χ, δ, rfl⟩ | ⟨Γ₀, Γ₁, φ, ψ, χ, δ, rfl⟩ |
    ⟨Γ₀, Γ₁, φ, ψ, χ, δ, rfl⟩
  · simp at hS
  · simp at hS
  · simp only [List.mem_singleton] at hS; subst hS; exact .andL Γ₀ Γ₁ φ ψ χ
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hS
    rcases hS with rfl | rfl
    · exact .andR_left Γ φ ψ
    · exact .andR_right Γ φ ψ
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hS
    rcases hS with rfl | rfl
    · exact .orL_left Γ₀ Γ₁ φ ψ χ
    · exact .orL_right Γ₀ Γ₁ φ ψ χ
  · simp only [List.mem_singleton] at hS; subst hS; exact .orR1 Γ φ₁ φ₂
  · simp only [List.mem_singleton] at hS; subst hS; exact .orR2 Γ φ₁ φ₂
  · simp only [List.mem_singleton] at hS; subst hS; exact .impVarL Γ₀ Γ₁ p φ χ
  · simp only [List.mem_singleton] at hS; subst hS; exact .impR Γ φ ψ
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hS
    rcases hS with rfl | rfl
    · exact .boxImpL_left Γ₀ Γ₁ φ ψ χ
    · exact .boxImpL_right Γ₀ Γ₁ φ ψ χ
  · simp only [List.mem_singleton] at hS; subst hS; exact .sltR Γ φ
  · simp only [List.mem_singleton] at hS; subst hS; exact .andImpL Γ₀ Γ₁ φ ψ χ δ
  · simp only [List.mem_singleton] at hS; subst hS; exact .orImpL Γ₀ Γ₁ φ ψ χ δ
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hS
    rcases hS with rfl | rfl
    · exact .impImpL_left Γ₀ Γ₁ φ ψ χ δ
    · exact .impImpL_right Γ₀ Γ₁ φ ψ χ δ

/-- For every rule instance $r \in \mathsf{G4iSLt}$ and every premise $S$ of $r$, the termination
measure $\Theta$ satisfies $\Theta(S) <_{\mathrm{slex}} \Theta(\mathrm{conclusion}(r))$. -/
theorem thetaMeasure_shortlex_of_mem_g4iSLtRuleSchema {r : SequentRuleInstance α}
    (hr : r ∈ g4iSLtRuleSchema) {S : ISLSequent α} (hS : S ∈ r.premises) :
    Shortlex (thetaMeasure S.1 S.2) (thetaMeasure r.conclusion.1 r.conclusion.2) :=
  (g4iSLtSearchStep_of_mem_g4iSLtRuleSchema hr hS).thetaMeasure_shortlex

/-! ### Height-Preserving Invertibility of Rule Schemas in $\mathsf{G4iSLt}$ -/

/-- The rule schema $(\land\mathrm{R})$ is height-preserving invertible in $\mathsf{G4iSLt}$. -/
theorem isHeightPreservingInvertibleRule_andRRuleSchema :
    IsHeightPreservingInvertibleRule (@andRRuleSchema α) := by
  rw [isHeightPreservingInvertibleRule_def]
  rintro r ⟨Γ, φ, ψ, rfl⟩ d S hS
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hS
  rcases hS with rfl | rfl
  · exact ⟨d.andRInvLeftWithHeight.1, d.andRInvLeftWithHeight.2⟩
  · exact ⟨d.andRInvRightWithHeight.1, d.andRInvRightWithHeight.2⟩

/-- The rule schema $(\land\mathrm{L})$ is height-preserving invertible in $\mathsf{G4iSLt}$. -/
theorem isHeightPreservingInvertibleRule_andLRuleSchema :
    IsHeightPreservingInvertibleRule (@andLRuleSchema α) := by
  rw [isHeightPreservingInvertibleRule_def]
  rintro r ⟨Γ₀, Γ₁, φ, ψ, χ, rfl⟩ d S hS
  simp only [List.mem_singleton] at hS; subst hS
  exact ⟨d.andLInvWithHeight.1, d.andLInvWithHeight.2⟩

/-- The rule schema $(\lor\mathrm{L})$ is height-preserving invertible in $\mathsf{G4iSLt}$. -/
theorem isHeightPreservingInvertibleRule_orLRuleSchema :
    IsHeightPreservingInvertibleRule (@orLRuleSchema α) := by
  rw [isHeightPreservingInvertibleRule_def]
  rintro r ⟨Γ₀, Γ₁, φ, ψ, χ, rfl⟩ d S hS
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hS
  rcases hS with rfl | rfl
  · exact ⟨d.orLInvLeftWithHeight.1, d.orLInvLeftWithHeight.2⟩
  · exact ⟨d.orLInvRightWithHeight.1, d.orLInvRightWithHeight.2⟩

/-- The rule schema $({\to}\mathrm{R})$ is height-preserving invertible in $\mathsf{G4iSLt}$. -/
theorem isHeightPreservingInvertibleRule_impRRuleSchema :
    IsHeightPreservingInvertibleRule (@impRRuleSchema α) := by
  rw [isHeightPreservingInvertibleRule_def]
  rintro r ⟨Γ, φ, ψ, rfl⟩ d S hS
  simp only [List.mem_singleton] at hS; subst hS
  exact ⟨d.impRInvWithHeight.1, d.impRInvWithHeight.2⟩

/-- The rule schema $(p{\to}\mathrm{L})$ is height-preserving invertible in $\mathsf{G4iSLt}$. -/
theorem isHeightPreservingInvertibleRule_impVarLRuleSchema :
    IsHeightPreservingInvertibleRule (@impVarLRuleSchema α) := by
  rw [isHeightPreservingInvertibleRule_def]
  rintro r ⟨Γ₀, Γ₁, p, φ, χ, _, rfl⟩ d S hS
  simp only [List.mem_singleton] at hS; subst hS
  exact ⟨d.impVarLInvWithHeight.1, d.impVarLInvWithHeight.2⟩

/-- The rule schema $(\land{\to}\mathrm{L})$ is height-preserving invertible in
$\mathsf{G4iSLt}$. -/
theorem isHeightPreservingInvertibleRule_andImpLRuleSchema :
    IsHeightPreservingInvertibleRule (@andImpLRuleSchema α) := by
  rw [isHeightPreservingInvertibleRule_def]
  rintro r ⟨Γ₀, Γ₁, φ, ψ, χ, δ, rfl⟩ d S hS
  simp only [List.mem_singleton] at hS; subst hS
  exact ⟨d.andImpLInvWithHeight.1, d.andImpLInvWithHeight.2⟩

/-- The rule schema $(\lor{\to}\mathrm{L})$ is height-preserving invertible in $\mathsf{G4iSLt}$. -/
theorem isHeightPreservingInvertibleRule_orImpLRuleSchema :
    IsHeightPreservingInvertibleRule (@orImpLRuleSchema α) := by
  rw [isHeightPreservingInvertibleRule_def]
  rintro r ⟨Γ₀, Γ₁, φ, ψ, χ, δ, rfl⟩ d S hS
  simp only [List.mem_singleton] at hS; subst hS
  exact ⟨d.orImpLInvWithHeight.1, d.orImpLInvWithHeight.2⟩

/-! ### Height-Preserving Admissible Rule Schemas in $\mathsf{G4iSLt}$ -/

/-- Rule schema $(\mathrm{Exc})$ for 5-block antecedent exchange: from
$\Gamma_0, \Gamma_3, \Gamma_2, \Gamma_1, \Gamma_4 \Rightarrow \chi$ infer
$\Gamma_0, \Gamma_1, \Gamma_2, \Gamma_3, \Gamma_4 \Rightarrow \chi$. -/
def excRuleSchema : SequentRuleSchema α :=
  { r | ∃ (Γ₀ Γ₁ Γ₂ Γ₃ Γ₄ : List (ISLFormula α)) (χ : ISLFormula α),
      r = { premises := [(Γ₀ ++ Γ₃ ++ Γ₂ ++ Γ₁ ++ Γ₄, χ)],
            conclusion := (Γ₀ ++ Γ₁ ++ Γ₂ ++ Γ₃ ++ Γ₄, χ) } }

theorem excRuleSchema_def : (@excRuleSchema α) =
    { r | ∃ (Γ₀ Γ₁ Γ₂ Γ₃ Γ₄ : List (ISLFormula α)) (χ : ISLFormula α),
        r = { premises := [(Γ₀ ++ Γ₃ ++ Γ₂ ++ Γ₁ ++ Γ₄, χ)],
              conclusion := (Γ₀ ++ Γ₁ ++ Γ₂ ++ Γ₃ ++ Γ₄, χ) } } := by rfl

/-- Rule schema $(\mathrm{Wkn})$ for antecedent weakening: from
$\Gamma_0, \Gamma_1 \Rightarrow \chi$ infer $\Gamma_0, \varphi, \Gamma_1 \Rightarrow \chi$. -/
def wknRuleSchema : SequentRuleSchema α :=
  { r | ∃ (Γ₀ Γ₁ : List (ISLFormula α)) (φ χ : ISLFormula α),
      r = { premises := [(Γ₀ ++ Γ₁, χ)], conclusion := (Γ₀ ++ φ :: Γ₁, χ) } }

theorem wknRuleSchema_def : (@wknRuleSchema α) =
    { r | ∃ (Γ₀ Γ₁ : List (ISLFormula α)) (φ χ : ISLFormula α),
        r = { premises := [(Γ₀ ++ Γ₁, χ)], conclusion := (Γ₀ ++ φ :: Γ₁, χ) } } := by rfl

/-- Rule schema $(\boxtimes)$ for left-unboxing: from $\Phi, \Box\Gamma \Rightarrow \chi$ infer
$\Phi, \Gamma \Rightarrow \chi$. -/
def unboxLRuleSchema : SequentRuleSchema α :=
  { r | ∃ (Φ Γ : List (ISLFormula α)) (χ : ISLFormula α),
      r = { premises := [(Φ ++ boxContext Γ, χ)], conclusion := (Φ ++ Γ, χ) } }

theorem unboxLRuleSchema_def : (@unboxLRuleSchema α) =
    { r | ∃ (Φ Γ : List (ISLFormula α)) (χ : ISLFormula α),
        r = { premises := [(Φ ++ boxContext Γ, χ)], conclusion := (Φ ++ Γ, χ) } } := by rfl

/-- Rule schema $(\Box{\to}\mathrm{LIR})$ for right-premise invertibility of
$(\Box{\to}\mathrm{L})$: from $\Gamma_0, \Box\varphi \to \psi, \Gamma_1 \Rightarrow \chi$ infer
$\Gamma_0, \psi, \Gamma_1 \Rightarrow \chi$. -/
def boxImpLIRRuleSchema : SequentRuleSchema α :=
  { r | ∃ (Γ₀ Γ₁ : List (ISLFormula α)) (φ ψ χ : ISLFormula α),
      r = { premises := [(Γ₀ ++ .imp (.box φ) ψ :: Γ₁, χ)], conclusion := (Γ₀ ++ ψ :: Γ₁, χ) } }

theorem boxImpLIRRuleSchema_def : (@boxImpLIRRuleSchema α) =
    { r | ∃ (Γ₀ Γ₁ : List (ISLFormula α)) (φ ψ χ : ISLFormula α),
        r = { premises := [(Γ₀ ++ .imp (.box φ) ψ :: Γ₁, χ)],
              conclusion := (Γ₀ ++ ψ :: Γ₁, χ) } } := by rfl

/-- Rule schema $({\to}{\to}\mathrm{LIR})$ for right-premise invertibility of
$({\to}{\to}\mathrm{L})$: from
$\Gamma_0, (\varphi \to \psi) \to \chi, \Gamma_1 \Rightarrow \delta$ infer
$\Gamma_0, \chi, \Gamma_1 \Rightarrow \delta$. -/
def impImpLIRRuleSchema : SequentRuleSchema α :=
  { r | ∃ (Γ₀ Γ₁ : List (ISLFormula α)) (φ ψ χ δ : ISLFormula α),
      r = { premises := [(Γ₀ ++ .imp (.imp φ ψ) χ :: Γ₁, δ)], conclusion := (Γ₀ ++ χ :: Γ₁, δ) } }

theorem impImpLIRRuleSchema_def : (@impImpLIRRuleSchema α) =
    { r | ∃ (Γ₀ Γ₁ : List (ISLFormula α)) (φ ψ χ δ : ISLFormula α),
        r = { premises := [(Γ₀ ++ .imp (.imp φ ψ) χ :: Γ₁, δ)],
              conclusion := (Γ₀ ++ χ :: Γ₁, δ) } } := by rfl

/-- The 5-block exchange rule schema $(\mathrm{Exc})$ is height-preserving admissible in
$\mathsf{G4iSLt}$. -/
theorem isHeightPreservingAdmissibleRule_excRuleSchema :
    IsHeightPreservingAdmissibleRule (@excRuleSchema α) := by
  rw [isHeightPreservingAdmissibleRule_def]
  rintro r ⟨Γ₀, Γ₁, Γ₂, Γ₃, Γ₄, χ, rfl⟩ f
  have hS : (Γ₀ ++ Γ₃ ++ Γ₂ ++ Γ₁ ++ Γ₄, χ) ∈ [(Γ₀ ++ Γ₃ ++ Γ₂ ++ Γ₁ ++ Γ₄, χ)] :=
    List.mem_cons_self
  let ⟨d', hd'⟩ := (f _ hS).excWithHeight
  exact ⟨d', _, hS, hd'⟩

/-- The weakening rule schema $(\mathrm{Wkn})$ is height-preserving admissible in
$\mathsf{G4iSLt}$. -/
theorem isHeightPreservingAdmissibleRule_wknRuleSchema :
    IsHeightPreservingAdmissibleRule (@wknRuleSchema α) := by
  rw [isHeightPreservingAdmissibleRule_def]
  rintro r ⟨Γ₀, Γ₁, φ, χ, rfl⟩ f
  have hS : (Γ₀ ++ Γ₁, χ) ∈ [(Γ₀ ++ Γ₁, χ)] := List.mem_cons_self
  let ⟨d', hd'⟩ := (f _ hS).wknWithHeight φ
  exact ⟨d', _, hS, hd'⟩

/-- The left-unboxing rule schema $(\boxtimes)$ is height-preserving admissible in
$\mathsf{G4iSLt}$. -/
theorem isHeightPreservingAdmissibleRule_unboxLRuleSchema :
    IsHeightPreservingAdmissibleRule (@unboxLRuleSchema α) := by
  rw [isHeightPreservingAdmissibleRule_def]
  rintro r ⟨Φ, Γ, χ, rfl⟩ f
  have hS : (Φ ++ boxContext Γ, χ) ∈ [(Φ ++ boxContext Γ, χ)] := List.mem_cons_self
  let ⟨d', hd'⟩ := (f _ hS).unboxLBoxContextWithHeight
  exact ⟨d', _, hS, hd'⟩

/-- The right-premise invertibility rule schema $(\Box{\to}\mathrm{LIR})$ is height-preserving
admissible in $\mathsf{G4iSLt}$. -/
theorem isHeightPreservingAdmissibleRule_boxImpLIRRuleSchema :
    IsHeightPreservingAdmissibleRule (@boxImpLIRRuleSchema α) := by
  rw [isHeightPreservingAdmissibleRule_def]
  rintro r ⟨Γ₀, Γ₁, φ, ψ, χ, rfl⟩ f
  have hS : (Γ₀ ++ .imp (.box φ) ψ :: Γ₁, χ) ∈ [(Γ₀ ++ .imp (.box φ) ψ :: Γ₁, χ)] :=
    List.mem_cons_self
  let ⟨d', hd'⟩ := (f _ hS).boxImpLInvRightWithHeight
  exact ⟨d', _, hS, hd'⟩

/-- The right-premise invertibility rule schema $({\to}{\to}\mathrm{LIR})$ is height-preserving
admissible in $\mathsf{G4iSLt}$. -/
theorem isHeightPreservingAdmissibleRule_impImpLIRRuleSchema :
    IsHeightPreservingAdmissibleRule (@impImpLIRRuleSchema α) := by
  rw [isHeightPreservingAdmissibleRule_def]
  rintro r ⟨Γ₀, Γ₁, φ, ψ, χ, δ, rfl⟩ f
  have hS : (Γ₀ ++ .imp (.imp φ ψ) χ :: Γ₁, δ) ∈ [(Γ₀ ++ .imp (.imp φ ψ) χ :: Γ₁, δ)] :=
    List.mem_cons_self
  let ⟨d', hd'⟩ := (f _ hS).impImpLInvRightWithHeight
  exact ⟨d', _, hS, hd'⟩

end ISLFormula

end Papers.arxiv_2309_00486

end
