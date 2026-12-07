module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander V. Gheorghiu, David J. Pym,
   "Defining Logical Systems via Algebraic Constraints on Proofs", arXiv:2301.02125v3,
   https://arxiv.org/abs/2301.02125v3. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2301_02125.BasicRelationalCalculi

import Mathlib.Tactic.FinCases

/-!
# Relational Calculus Boundary Counterexamples and Formalization Notes Witnesses

Formalizes the Section 5 boundary counterexamples for polarized tractability, term-restricted
synthetic $\forall_{\mathrm{L}}$-instantiation, the Figure 7 $\bot_{\mathrm{R}}$ rule, and
world-invariance in propositional encoding adequacy from Alexander V. Gheorghiu and David J. Pym,
*Defining Logical Systems via Algebraic Constraints on Proofs* (`arXiv:2301.02125v3`).

## Main declarations

- Polarity boundary witnesses: `modalKOrFwd_not_isNegative`, `modalKSemiFwd_not_isNegative`,
  `modalKBoxBwd_not_isNegative`, `GeomTestRel`, `geomTestLang`, `sampleGeomClause`,
  `sampleGeomClause_isTractableClause_not_isNegative`.
- Term-restricted synthetic $\forall_{\mathrm{L}}$ incompleteness: `termSubterms`,
  `formulaSubterms`, `sequentSubterms`, `OccursInSequent`, `occursInSequent_iff`,
  `occursInSequent_var_iff`, `TermRestrictedDecomp`, `TermRestrictedG3cTheoryProves`,
  `TermRestrRel`, `TermRestrLang`, `qAtom`, `termRestrAllR`, `termRestrAllImp`, `termRestrOmega`,
  `termRestricted_g3cTheory_incomplete`.
- Figure 7 $\bot_{\mathrm{R}}$ unsoundness: `modalBot`, `modalBot_def`, `RKLitBotRProves`,
  `rkLitBotR_unsound`.
- Non-world-invariant basic encoding counterexample: `nonWorldInvAxRule`, `nonWorldInvStepRule`,
  `nonWorldInvBasicCalc`, `nonWorldInvBasicCalc_not_adequate`,
  `not_adequate_of_not_worldInvariant`.

## Source correspondence

- `main.tex` (Section 5.1, Definition 5.6
   and Example 5.7 ):
  `modalKOrFwd_not_isNegative`, `modalKSemiFwd_not_isNegative`, `modalKBoxBwd_not_isNegative`,
  `sampleGeomClause_isTractableClause_not_isNegative`.
- `main.tex` (Section 5.2, Definition 5.8
   and Proposition 5.9 ):
  `TermRestrictedDecomp`, `TermRestrictedG3cTheoryProves`, `termRestricted_g3cTheory_incomplete`.
- `main.tex` (Section 5.2, Figure 7 ):
  `RKLitBotRProves`, `rkLitBotR_unsound`.
- `main.tex` (Section 5.3, Theorem 5.18
  ): `nonWorldInvBasicCalc_not_adequate`,
  `not_adequate_of_not_worldInvariant`.

## Formalization notes

- **Polarity of tractable theory clauses (`arXiv:2301.02125v3`, Section 5.1, Definition 5.6
   and Example 5.7 )**:
  Definition 5.6 requires every sentence in a tractable theory $\Omega$ to be *negative* under
  $N ::= A \mid N \wedge N \mid P \Rightarrow N \mid \forall X\, N$, and Example 5.7 states that
  $\Omega_{\mathcal{K}}$ (Example 5.3 / Figure 6) is tractable under this definition. Because $N$
  excludes $\vee$ and $P$ excludes $\forall$, `modalKOrFwd`, `modalKSemiFwd`, `modalKBoxBwd`, and
  universally closed disjunctive geometric implications are not negative
  (`modalKOrFwd_not_isNegative`, `modalKSemiFwd_not_isNegative`, `modalKBoxBwd_not_isNegative`,
  `sampleGeomClause_isTractableClause_not_isNegative`); `IsTractableClause` in
  `RelationalCalculusTheory.lean` generalizes this to preserve tractability of
  $\Omega_{\mathcal{K}}$.
- **Side condition on synthetic $\forall_{\mathrm{L}}$ (`arXiv:2301.02125v3`, Section 5.2,
  paragraph before Definition 5.8  and Proposition 5.9
  )**: Restricting the term $T$ in synthetic $\forall_{\mathrm{L}}$
  to terms occurring in $\Pi \triangleright \Sigma$ leaves $\emptyset \triangleright \{Q\}$
  unprovable from $\Omega = \{\forall x\, R(x),\, \forall x (R(x) \Rightarrow Q)\}$ even though
  $\Omega \vdash_{\mathrm{G3c}} Q$ (`termRestricted_g3cTheory_incomplete`); `HereditaryDecomp.allL`
  omits this restriction so Proposition 5.9 holds unconditionally.
- **Premise of $\bot_{\mathrm{R}}$ in Figure 7 (`arXiv:2301.02125v3`, Section 5.2, Figure 7
  )**: Rule $\bot_{\mathrm{R}}$ prints premise
  $\bot, \Pi \triangleright \Sigma, \bot$ for conclusion $\Pi \triangleright \Sigma, (x : \bot)$,
  which together with $\bot_{\mathrm{L}}$ derives the Kripke-invalid sequent
  $\emptyset \triangleright (x : \bot)$ (`rkLitBotR_unsound`).
- **World-invariance in propositional encoding adequacy (`arXiv:2301.02125v3`, Section 5.3,
  Definitions 5.16–5.17 and Theorem 5.18 )**: Without
  closure of basic rules under world-variable renaming (`BasicRelationalCalculus.IsWorldInvariant`),
  a $\nu(\mathrm{R})$-proof need not lift to an $\mathrm{R}$-reduction
  (`nonWorldInvBasicCalc_not_adequate`, `not_adequate_of_not_worldInvariant`).
-/

@[expose] public section

namespace Papers.arxiv_2301_02125

universe u v w

open FirstOrder Language Structure

/-! ### Boundary Counterexamples for Polarity, Synthetic Instantiation, Falsum, and Adequacy -/

section RelationalCalculusBoundaryCounterexamples

/-- The forward disjunction clause of `modalKTheory` is not a negative meta-formula. -/
theorem modalKOrFwd_not_isNegative {A : Type u} {V : Type w} :
    ¬ IsNegative (modalKOrFwd A V) := fun h ↦ h.2

/-- The forward semicolon clause of `modalKTheory` is not a negative meta-formula. -/
theorem modalKSemiFwd_not_isNegative {A : Type u} {V : Type w} :
    ¬ IsNegative (modalKSemiFwd A V) := fun h ↦ h.2

/-- The backward necessity clause of `modalKTheory` is not a negative meta-formula. -/
theorem modalKBoxBwd_not_isNegative {A : Type u} {V : Type w} :
    ¬ IsNegative (modalKBoxBwd A V) := fun h ↦ h.1

/-- Unary relation symbols `P`, `Q`, `R` for a concrete geometric implication witness. -/
inductive GeomTestRel : ℕ → Type where
  /-- Antecedent unary predicate `P`. -/ | P : GeomTestRel 1
  /-- First succedent unary predicate `Q`. -/ | Q : GeomTestRel 1
  /-- Second succedent unary predicate `R`. -/ | R : GeomTestRel 1

/-- Function-free first-order language with unary predicates `P`, `Q`, `R`. -/
@[reducible] def geomTestLang : FirstOrder.Language.{0, 0} where
  Functions _ := Empty
  Relations := GeomTestRel

/-- Universally closed geometric implication sentence `∀ x, P(x) ⇒ (Q(x) ∨ R(x))`. -/
def sampleGeomClause : MetaFormula geomTestLang ℕ :=
  .all (.imp (.atom GeomTestRel.P ![.var (.inr 0)])
    (.or (.atom GeomTestRel.Q ![.var (.inr 0)]) (.atom GeomTestRel.R ![.var (.inr 0)])))

/-- `sampleGeomClause` is a closed tractable clause (`IsTractableClause ∧ IsSentence`) yet is not
a negative meta-formula (`¬ IsNegative`). -/
theorem sampleGeomClause_isTractableClause_not_isNegative :
    IsTractableClause sampleGeomClause ∧ sampleGeomClause.IsSentence ∧
      ¬ IsNegative sampleGeomClause := by
  refine ⟨Or.inr ⟨trivial, Nat.zero_le _, ⟨trivial, trivial⟩, Nat.zero_le _⟩, ?_, fun h ↦ h.2⟩
  rw [BoundedMetaFormula.isSentence_iff]; ext x; simp [sampleGeomClause]

/-- Set of all subterms (including the term itself) of a first-order term. -/
def termSubterms {L : FirstOrder.Language.{u, v}} {α : Type*} : L.Term α → Set (L.Term α)
  | .var x => {.var x}
  | .func f ts => {.func f ts} ∪ ⋃ i, termSubterms (ts i)

/-- Set of `L.Term V` subterms occurring (free of bound variables) in a bounded meta-formula. -/
def formulaSubterms {L : FirstOrder.Language.{u, v}} {V : Type w} :
    ∀ {k : ℕ}, BoundedMetaFormula L V k → Set (L.Term V)
  | _, .atom _ ts => {t | ∃ i, t.relabel Sum.inl ∈ termSubterms (ts i)}
  | _, .bot => ∅
  | _, .and φ ψ | _, .or φ ψ | _, .imp φ ψ => formulaSubterms φ ∪ formulaSubterms ψ
  | _, .all φ | _, .ex φ => formulaSubterms φ

/-- Set of `L.Term V` subterms occurring in either the antecedent `Γ` or succedent `Δ`. -/
def sequentSubterms {L : FirstOrder.Language.{u, v}} {V : Type w}
    (Γ Δ : Multiset (MetaFormula L V)) : Set (L.Term V) :=
  {t | (∃ φ ∈ Γ, t ∈ formulaSubterms φ) ∨ (∃ ψ ∈ Δ, t ∈ formulaSubterms ψ)}

/-- Predicate stating that term `t` occurs as a subterm in either `Γ` or `Δ`. -/
def OccursInSequent {L : FirstOrder.Language.{u, v}} {V : Type w}
    (t : L.Term V) (Γ Δ : Multiset (MetaFormula L V)) : Prop := t ∈ sequentSubterms Γ Δ

/-- Definitional characterization of `OccursInSequent`. -/
@[simp, grind =] theorem occursInSequent_iff {L : FirstOrder.Language.{u, v}} {V : Type w}
    (t : L.Term V) (Γ Δ : Multiset (MetaFormula L V)) :
    OccursInSequent t Γ Δ ↔ t ∈ sequentSubterms Γ Δ := Iff.rfl

private theorem var_inl_mem_termSubterms_iff {L : FirstOrder.Language.{u, v}} {V : Type w}
    {k : ℕ} {u : L.Term (V ⊕ Fin k)} {x : V} :
    .var (Sum.inl x) ∈ termSubterms u ↔ x ∈ termFreeVars u := by
  induction u with
  | var z => cases z <;> simp [termSubterms]
  | func _ _ ih => simp [termSubterms, ih]

private theorem var_mem_formulaSubterms_iff {L : FirstOrder.Language.{u, v}} {V : Type w}
    {k : ℕ} {φ : BoundedMetaFormula L V k} {x : V} :
    (.var x : L.Term V) ∈ formulaSubterms φ ↔ x ∈ φ.freeVars := by
  induction φ with
  | atom _ _ =>
      simp only [formulaSubterms, Set.mem_ofPred_eq, Term.relabel, var_inl_mem_termSubterms_iff,
        BoundedMetaFormula.freeVars_atom, Set.mem_iUnion]
  | bot => simp [formulaSubterms]
  | and _ _ ih₁ ih₂ | or _ _ ih₁ ih₂ | imp _ _ ih₁ ih₂ => simp [formulaSubterms, ih₁, ih₂]
  | all _ ih | ex _ ih => simpa [formulaSubterms] using ih

/-- Variable term `.var x` occurs in `(Γ, Δ)` if and only if `x ∈ sequentFreeVars Γ Δ`. -/
theorem occursInSequent_var_iff {L : FirstOrder.Language.{u, v}} {V : Type w}
    (x : V) (Γ Δ : Multiset (MetaFormula L V)) :
    OccursInSequent (.var x) Γ Δ ↔ x ∈ sequentFreeVars Γ Δ := by
  simp [OccursInSequent, sequentSubterms, var_mem_formulaSubterms_iff]

/-- Hereditary $\mathrm{G3c}$-reduction variant restricting `allL` instantiations to terms that
occur in the target sequent `(Γ, Δ)`. -/
inductive TermRestrictedDecomp {L : FirstOrder.Language.{u, v}} {V : Type w}
    (Γ Δ : Multiset (MetaFormula L V)) :
    Multiset (MetaFormula L V) → Multiset (MetaFormula L V) →
      List (Multiset (MetaFormula L V) × Multiset (MetaFormula L V)) → Prop where
  /-- Leaf: all active formulas in `A` and `B` are meta-atoms, emitting `(A + Γ, B + Δ)`. -/
  | done {A B} (hA : AllMetaAtoms A) (hB : AllMetaAtoms B) :
      TermRestrictedDecomp Γ Δ A B [(A + Γ, B + Δ)]
  /-- Conjunction-left decomposition step. -/
  | andL {φ ψ A B ps} :
      TermRestrictedDecomp Γ Δ (φ ::ₘ ψ ::ₘ A) B ps →
      TermRestrictedDecomp Γ Δ (.and φ ψ ::ₘ A) B ps
  /-- Conjunction-right decomposition step. -/
  | andR {φ ψ A B ps₁ ps₂} :
      TermRestrictedDecomp Γ Δ A (φ ::ₘ B) ps₁ → TermRestrictedDecomp Γ Δ A (ψ ::ₘ B) ps₂ →
      TermRestrictedDecomp Γ Δ A (.and φ ψ ::ₘ B) (ps₁ ++ ps₂)
  /-- Disjunction-left decomposition step. -/
  | orL {φ ψ A B ps₁ ps₂} :
      TermRestrictedDecomp Γ Δ (φ ::ₘ A) B ps₁ → TermRestrictedDecomp Γ Δ (ψ ::ₘ A) B ps₂ →
      TermRestrictedDecomp Γ Δ (.or φ ψ ::ₘ A) B (ps₁ ++ ps₂)
  /-- Disjunction-right decomposition step. -/
  | orR {φ ψ A B ps} :
      TermRestrictedDecomp Γ Δ A (φ ::ₘ ψ ::ₘ B) ps → TermRestrictedDecomp Γ Δ A (.or φ ψ ::ₘ B) ps
  /-- Implication-left decomposition step. -/
  | impL {φ ψ A B ps₁ ps₂} :
      TermRestrictedDecomp Γ Δ A (φ ::ₘ B) ps₁ → TermRestrictedDecomp Γ Δ (ψ ::ₘ A) B ps₂ →
      TermRestrictedDecomp Γ Δ (.imp φ ψ ::ₘ A) B (ps₁ ++ ps₂)
  /-- Implication-right decomposition step. -/
  | impR {φ ψ A B ps} :
      TermRestrictedDecomp Γ Δ (φ ::ₘ A) (ψ ::ₘ B) ps →
      TermRestrictedDecomp Γ Δ A (.imp φ ψ ::ₘ B) ps
  /-- Universal-left instantiation restricted to terms `t` occurring in `(Γ, Δ)`. -/
  | allL {φ : BoundedMetaFormula L V 1} (t : L.Term V) {A B ps} :
      OccursInSequent t Γ Δ → TermRestrictedDecomp Γ Δ (φ.openZero t ::ₘ A) B ps →
      TermRestrictedDecomp Γ Δ (.all φ ::ₘ A) B ps
  /-- Universal-right decomposition step with fresh eigenvariable `y`. -/
  | allR {φ : BoundedMetaFormula L V 1} (y : V) {A B ps} :
      y ∉ sequentFreeVars (A + Γ) (.all φ ::ₘ (B + Δ)) →
      TermRestrictedDecomp Γ Δ A (φ.openZero (.var y) ::ₘ B) ps →
      TermRestrictedDecomp Γ Δ A (.all φ ::ₘ B) ps
  /-- Existential-left decomposition step with fresh eigenvariable `y`. -/
  | exL {φ : BoundedMetaFormula L V 1} (y : V) {A B ps} :
      y ∉ sequentFreeVars (.ex φ ::ₘ (A + Γ)) (B + Δ) →
      TermRestrictedDecomp Γ Δ (φ.openZero (.var y) ::ₘ A) B ps →
      TermRestrictedDecomp Γ Δ (.ex φ ::ₘ A) B ps
  /-- Existential-right instantiation step with witness term `t`. -/
  | exR {φ : BoundedMetaFormula L V 1} (t : L.Term V) {A B ps} :
      TermRestrictedDecomp Γ Δ A (φ.openZero t ::ₘ B) ps →
      TermRestrictedDecomp Γ Δ A (.ex φ ::ₘ B) ps

/-- Variant of `G3cTheoryProves` whose synthetic rules use `TermRestrictedDecomp`. -/
inductive TermRestrictedG3cTheoryProves {L : FirstOrder.Language.{u, v}} {V : Type w}
    (Ω : Multiset (MetaFormula L V)) :
    Multiset (MetaFormula L V) → Multiset (MetaFormula L V) → Prop where
  /-- Axiom rule `Ω, φ, Γ ▷ φ, Δ`. -/
  | ax (φ : MetaFormula L V) (Γ Δ : Multiset (MetaFormula L V)) :
      TermRestrictedG3cTheoryProves Ω (φ ::ₘ Γ) (φ ::ₘ Δ)
  /-- Falsum-left rule `Ω, ⊥, Γ ▷ Δ`. -/
  | botL (Γ Δ : Multiset (MetaFormula L V)) : TermRestrictedG3cTheoryProves Ω (.bot ::ₘ Γ) Δ
  /-- Left contraction on `Γ`. -/
  | contrL {φ Γ Δ} :
      TermRestrictedG3cTheoryProves Ω (φ ::ₘ φ ::ₘ Γ) Δ →
      TermRestrictedG3cTheoryProves Ω (φ ::ₘ Γ) Δ
  /-- Right contraction on `Δ`. -/
  | contrR {ψ Γ Δ} :
      TermRestrictedG3cTheoryProves Ω Γ (ψ ::ₘ ψ ::ₘ Δ) →
      TermRestrictedG3cTheoryProves Ω Γ (ψ ::ₘ Δ)
  /-- Synthetic rule generated by `φ ∈ Ω` via `TermRestrictedDecomp`. -/
  | synthetic {φ : MetaFormula L V} (hφ : φ ∈ Ω) {Γ Δ ps}
      (hsyn : TermRestrictedDecomp Γ Δ {φ} 0 ps)
      (hprem : ∀ p ∈ ps, TermRestrictedG3cTheoryProves Ω p.1 p.2) :
      TermRestrictedG3cTheoryProves Ω Γ Δ

/-- Relation symbols `R` (unary) and `Q` (nullary) for `TermRestrLang`. -/
inductive TermRestrRel : ℕ → Type where
  /-- Unary relation symbol `R`. -/ | R : TermRestrRel 1
  /-- Nullary relation symbol `Q`. -/ | Q : TermRestrRel 0

/-- Function-free language with one unary predicate `R` and one nullary predicate `Q`. -/
@[reducible] def TermRestrLang : FirstOrder.Language.{0, 0} where
  Functions _ := Empty
  Relations := TermRestrRel

/-- Nullary meta-atom `Q` in `MetaFormula TermRestrLang ℕ`. -/
def qAtom : MetaFormula TermRestrLang ℕ := .atom TermRestrRel.Q Fin.elim0

/-- Closed negative tractable sentence `∀ x, R(x)` in `MetaFormula TermRestrLang ℕ`. -/
def termRestrAllR : MetaFormula TermRestrLang ℕ := .all (.atom TermRestrRel.R ![.var (.inr 0)])

/-- Closed negative tractable sentence `∀ x, R(x) ⇒ Q` in `MetaFormula TermRestrLang ℕ`. -/
def termRestrAllImp : MetaFormula TermRestrLang ℕ :=
  .all (.imp (.atom TermRestrRel.R ![.var (.inr 0)]) (.atom TermRestrRel.Q Fin.elim0))

/-- Two-sentence negative tractable theory `{∀ x, R(x), ∀ x, R(x) ⇒ Q}`. -/
def termRestrOmega : Multiset (MetaFormula TermRestrLang ℕ) := {termRestrAllR, termRestrAllImp}

private theorem openZero_termRestrR_zero :
    (BoundedMetaFormula.atom (L := TermRestrLang) (V := ℕ)
        TermRestrRel.R ![.var (.inr 0)]).openZero (.var 0) =
      .atom TermRestrRel.R ![.var (.inl 0)] := by
  change BoundedMetaFormula.atom (L := TermRestrLang) TermRestrRel.R _ =
    BoundedMetaFormula.atom (L := TermRestrLang) TermRestrRel.R _
  congr 1; ext i; fin_cases i; rfl

private theorem openZero_termRestrImp_zero :
    (BoundedMetaFormula.imp (L := TermRestrLang) (V := ℕ)
        (.atom TermRestrRel.R ![.var (.inr 0)])
        (.atom TermRestrRel.Q Fin.elim0)).openZero (.var 0) =
      .imp (.atom TermRestrRel.R ![.var (.inl 0)]) qAtom := by
  change BoundedMetaFormula.imp
      ((BoundedMetaFormula.atom (L := TermRestrLang)
        TermRestrRel.R ![.var (.inr 0)]).openZero (.var 0))
      (BoundedMetaFormula.atom (L := TermRestrLang) TermRestrRel.Q _) = _
  rw [openZero_termRestrR_zero]; congr 2; ext i; exact Fin.elim0 i

private theorem not_termRestrictedDecomp_all {L : FirstOrder.Language.{u, v}} {V : Type w}
    {Γ Δ : Multiset (MetaFormula L V)} {body : BoundedMetaFormula L V 1}
    {ps : List (Multiset (MetaFormula L V) × Multiset (MetaFormula L V))}
    (hno : ∀ t : L.Term V, ¬ OccursInSequent t Γ Δ)
    (hd : TermRestrictedDecomp Γ Δ {.all body} 0 ps) : False := by
  generalize hA : ({BoundedMetaFormula.all body} : Multiset (MetaFormula L V)) = A at hd
  generalize hB : (0 : Multiset (MetaFormula L V)) = B at hd
  cases hd with
  | done hAt _ => rw [← hA] at hAt; exact hAt (.all body) (Multiset.mem_singleton_self _)
  | andL _ | orL _ _ | impL _ _ | exL _ _ _ =>
      have hm := Multiset.mem_singleton.mp (hA ▸ Multiset.mem_cons_self _ _); cases hm
  | andR _ _ | orR _ | impR _ | allR _ _ _ | exR _ _ => exact absurd hB.symm Multiset.cons_ne_zero
  | allL t hocc _ => exact hno t hocc

/-- Restricting synthetic `∀_L` instantiations to terms occurring in the target sequent makes
$\mathrm{G3c}(\Omega)$ incomplete even for closed negative tractable theories with `π ≤ 2`. -/
theorem termRestricted_g3cTheory_incomplete :
    (∀ φ ∈ termRestrOmega, IsNegative φ ∧ polarityAlternation φ ≤ 2 ∧ φ.IsSentence) ∧
    IsTractableTheory termRestrOmega ∧
    AllMetaAtoms (∅ : Multiset (MetaFormula TermRestrLang ℕ)) ∧
    AllMetaAtoms ({qAtom} : Multiset (MetaFormula TermRestrLang ℕ)) ∧
    G3cProves (termRestrOmega + ∅) {qAtom} ∧
    G3cTheoryProves termRestrOmega ∅ {qAtom} ∧
    ¬ TermRestrictedG3cTheoryProves termRestrOmega ∅ {qAtom} := by
  let r0 : MetaFormula TermRestrLang ℕ := .atom TermRestrRel.R ![.var (.inl 0)]
  have hneg : ∀ φ ∈ termRestrOmega, IsNegative φ ∧ polarityAlternation φ ≤ 2 ∧ φ.IsSentence := by
    intro φ hφ
    rcases (by simpa [termRestrOmega] using hφ : φ = termRestrAllR ∨ φ = termRestrAllImp) with
      rfl | rfl
    · refine ⟨trivial, by simp [termRestrAllR], ?_⟩
      rw [BoundedMetaFormula.isSentence_iff]; ext x; simp [termRestrAllR]
    · refine ⟨⟨trivial, trivial⟩, by simp [termRestrAllImp], ?_⟩
      rw [BoundedMetaFormula.isSentence_iff]; ext x; simp [termRestrAllImp]
  refine ⟨hneg, IsTractableTheory.of_negative_sentences hneg, fun _ hφ ↦ by simp at hφ,
    fun φ hφ ↦ by rw [Multiset.mem_singleton] at hφ; subst hφ; trivial, ?_, ?_, ?_⟩
  · have hω : termRestrOmega + ∅ = termRestrAllR ::ₘ termRestrAllImp ::ₘ 0 := by
      simp [termRestrOmega]
    rw [hω]; refine G3cProves.allL _ (.var 0) _ _ ?_; rw [openZero_termRestrR_zero]
    have hp₁ : (BoundedMetaFormula.atom TermRestrRel.R ![.var (.inr 0)]).all ::ₘ r0 ::ₘ
        termRestrAllImp ::ₘ 0 = termRestrAllImp ::ₘ r0 ::ₘ termRestrAllR ::ₘ 0 := by
      change termRestrAllR ::ₘ r0 ::ₘ termRestrAllImp ::ₘ 0 = _
      rw [Multiset.cons_swap, Multiset.cons_swap termRestrAllR, Multiset.cons_swap r0]
    rw [hp₁]; refine G3cProves.allL _ (.var 0) _ _ ?_
    rw [openZero_termRestrImp_zero, Multiset.cons_swap]
    exact G3cProves.impL
      (G3cProves.ax_of_mem (φ := r0) (by simp) (Multiset.mem_cons_self _ _))
      (G3cProves.ax_of_mem (φ := qAtom) (Multiset.mem_cons_self _ _)
        (Multiset.mem_singleton_self _))
  · have hd1 : IsSyntheticRuleFor termRestrAllR 0 {qAtom} [({r0}, {qAtom})] := by
      have hdone : HereditaryDecomp 0 {qAtom} (r0 ::ₘ 0) 0 [((r0 ::ₘ 0) + 0, 0 + {qAtom})] :=
        .done (fun φ hφ ↦ by simp only [Multiset.mem_cons, Multiset.notMem_zero, or_false] at hφ
                             subst hφ; trivial) (fun _ hφ ↦ by simp at hφ)
      rw [add_zero, zero_add] at hdone
      exact HereditaryDecomp.allL (.var 0) (openZero_termRestrR_zero.symm ▸ hdone)
    have hmem1 : termRestrAllR ∈ termRestrOmega := by simp [termRestrOmega]
    refine G3cTheoryProves.synthetic hmem1 hd1 fun p hp ↦ ?_
    rw [List.mem_singleton] at hp; subst hp
    have hd2 : IsSyntheticRuleFor termRestrAllImp {r0} {qAtom}
        [({r0}, r0 ::ₘ {qAtom}), (qAtom ::ₘ {r0}, {qAtom})] := by
      have hL : HereditaryDecomp {r0} {qAtom} 0 {r0} [(0 + {r0}, {r0} + {qAtom})] :=
        .done (fun _ hφ ↦ by simp at hφ)
          (fun φ hφ ↦ by rw [Multiset.mem_singleton] at hφ; subst hφ; trivial)
      have hR : HereditaryDecomp {r0} {qAtom} {qAtom} 0 [({qAtom} + {r0}, 0 + {qAtom})] :=
        .done (fun φ hφ ↦ by rw [Multiset.mem_singleton] at hφ; subst hφ; trivial)
          (fun _ hφ ↦ by simp at hφ)
      have himp : HereditaryDecomp {r0} {qAtom} (.imp r0 qAtom ::ₘ 0) 0
          [({r0}, r0 ::ₘ {qAtom}), (qAtom ::ₘ {r0}, {qAtom})] := by
        simpa only [zero_add, Multiset.singleton_add, List.singleton_append] using
          HereditaryDecomp.impL hL hR
      exact HereditaryDecomp.allL (.var 0) (openZero_termRestrImp_zero.symm ▸ himp)
    have hmem2 : termRestrAllImp ∈ termRestrOmega := by simp [termRestrOmega]
    refine G3cTheoryProves.synthetic hmem2 hd2 fun p hp ↦ ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · exact G3cTheoryProves.ax r0 0 {qAtom}
    · exact G3cTheoryProves.ax qAtom {r0} 0
  · intro hp
    have hmain : ∀ {Γ Δ : Multiset (MetaFormula TermRestrLang ℕ)},
        TermRestrictedG3cTheoryProves termRestrOmega Γ Δ →
        Γ = 0 → (∀ ψ ∈ Δ, ψ = qAtom) → False := by
      intro Γ Δ h; induction h with
      | ax _ _ _ | botL _ _ | contrL _ _ => intro hΓ; simp at hΓ
      | contrR _ ih =>
          exact fun hΓ hΔ ↦ ih hΓ fun χ hχ ↦ (Multiset.mem_cons.mp hχ).elim
            (fun heq ↦ heq ▸ hΔ _ (Multiset.mem_cons_self _ _)) (hΔ χ)
      | @synthetic φ hφ Γ' Δ' ps hsyn _ _ =>
          intro hΓ hΔ
          have hno : ∀ t : TermRestrLang.Term ℕ, ¬ OccursInSequent t Γ' Δ' := fun t ↦ by
            cases t with
            | func f _ => exact Empty.elim f
            | var n =>
                rw [occursInSequent_var_iff, hΓ]
                rintro (⟨_, hχ, _⟩ | ⟨ψ, hψ, hn⟩)
                · simp at hχ
                · rw [hΔ ψ hψ] at hn; simp [qAtom] at hn
          rcases (by simpa [termRestrOmega] using hφ :
              φ = termRestrAllR ∨ φ = termRestrAllImp) with rfl | rfl <;>
            exact not_termRestrictedDecomp_all hno hsyn
    exact hmain hp rfl fun _ hψ ↦ Multiset.mem_singleton.mp hψ

/-- Object-level falsum `p ∧ ¬ p` in `basicModalAlphabet A`. -/
def modalBot {A : Type u} (p : A) : PropExpr (basicModalAlphabet A) :=
  modalAnd (.atom p) (modalNeg (.atom p))

/-- Definitional expansion of `modalBot`. -/
theorem modalBot_def {A : Type u} (p : A) :
    modalBot p = modalAnd (.atom p) (modalNeg (.atom p)) := rfl

/-- Extension of `RKProves` adjoining the literal falsum-right rule whose premise places `⊥` in
both the antecedent and succedent. -/
inductive RKLitBotRProves {A : Type u} {V : Type w} :
    Multiset (MetaFormula (modalFusionLang A) V) →
      Multiset (MetaFormula (modalFusionLang A) V) → Prop where
  /-- Inclusion of every `RKProves` derivation. -/
  | of_rk {Γ Δ} : RKProves Γ Δ → RKLitBotRProves Γ Δ
  /-- Literal falsum-right rule placing `⊥` in both antecedent and succedent of the premise. -/
  | botR_lit (x : V) (p : A) (Γ Δ) :
      RKLitBotRProves (.bot ::ₘ Γ) (.bot ::ₘ Δ) →
      RKLitBotRProves Γ (modalSatForm x (modalBot p) ::ₘ Δ)

/-- Adjoining `botR_lit` makes `∅ ▷ (x : modalBot p)` derivable, whereas `∅ ▷ modalBot p` is
Kripke-invalid and `(x : modalBot p)` is not a meta-consequence of `modalKTheoryFull A V`. -/
theorem rkLitBotR_unsound {A : Type u} {V : Type w} (x : V) (p : A) :
    RKLitBotRProves (∅ : Multiset (MetaFormula (modalFusionLang A) V))
      {modalSatForm x (modalBot p)} ∧
    ¬ (modalKSemantics.{u, 0} A).Valid modalEmpty (.form (modalBot p)) ∧
    ¬ MetaConsequence (modalKTheoryFull A V) {modalSatForm x (modalBot p)} := by
  refine ⟨RKLitBotRProves.botR_lit x p ∅ ∅ (RKLitBotRProves.of_rk (RKProves.botL ∅ {.bot})),
    ?_, ?_⟩
  · intro hval
    have hsat := hval (twoWorldModel (fun _ _ ↦ False) (fun _ ↦ True))
      (twoWorldModel_mem_modalKSemantics _ _) .x trivial
    exact hsat.2 hsat.1
  · intro hmc
    have hmc' : MetaConsequence
        (modalKTheoryFull A V + {satAtom (.var x) modalEmpty.toFusionTerm})
        {satAtom (.var x) (PropContext.form (modalBot p)).toFusionTerm} := by
      rw [metaConsequence_def] at hmc ⊢
      exact fun M _ _ v hv ↦ hmc M v fun φ hφ ↦ hv φ (Multiset.mem_add.mpr (Or.inl hφ))
    have hval := ((modalKTheoryFull_defines_modalKSemantics A V).2 x
      modalEmpty (.form (modalBot p))).mp hmc'
    let M₀ : PreModel.{u, 0, 0, max u w} [2] (basicModalAlphabet A) :=
      { frame := { World := ULift.{max u w} Unit, rel := fun _ ↦ ∅ }, assign := fun _ ↦ ∅ }
    have hsat := hval M₀ (Set.mem_univ _) (ULift.up ()) trivial
    exact hsat.2 hsat.1

/-- Nullary basic rule holding exclusively at world `true` on `(.atom true, .atom true)`. -/
def nonWorldInvAxRule : BasicRule (basicModalAlphabet Bool) Bool :=
  fun s ps ↦ s = ⟨true, [.form (.atom true)], [.form (.atom true)]⟩ ∧ ps = []

/-- Unary basic rule holding exclusively at world `false` from `(.atom true, .atom true)` to
`(.atom false, .atom true)`. -/
def nonWorldInvStepRule : BasicRule (basicModalAlphabet Bool) Bool :=
  fun s ps ↦ s = ⟨false, [.form (.atom false)], [.form (.atom true)]⟩ ∧
    ps = [⟨false, [.form (.atom true)], [.form (.atom true)]⟩]

/-- A basic relational calculus over `basicModalAlphabet Bool` and world-variable type `Bool`
whose two rules pin incompatible world variables (`true` vs. `false`) on `(.atom true, .atom true)`.
-/
def nonWorldInvBasicCalc : BasicRelationalCalculus (basicModalAlphabet Bool) Bool where
  rules := {nonWorldInvAxRule, nonWorldInvStepRule}
  hasAxiom := ⟨nonWorldInvAxRule, Or.inl rfl,
    ⟨true, [.form (.atom true)], [.form (.atom true)]⟩, rfl, rfl⟩

private theorem nonWorldInvBasicCalc_root_eq
    {t : ReductionTree (BasicValiditySequent (basicModalAlphabet Bool) Bool) Empty}
    (ht : IsConstraintReduction nonWorldInvBasicCalc.toConstraintCalculus t) :
    t.root = ⟨true, [.form (.atom true)], [.form (.atom true)]⟩ := by
  induction ht with
  | @node s ps r hr happ _ ih =>
      rcases hr with ⟨r₀, hr₀, rfl⟩
      rcases (Set.mem_insert_iff.mp hr₀) with rfl | hr₀
      · exact happ.1
      · rw [Set.mem_singleton_iff] at hr₀; subst hr₀; rcases happ with ⟨_, hps⟩
        cases ps with
        | nil => simp at hps
        | cons p _ =>
            cases p with
            | inr e => exact Empty.elim e
            | inl t₁ =>
                have ht₁ := ih t₁ (List.mem_cons_self ..)
                simp only [List.map_cons, Sum.map_inl, List.filterMap_cons, Sum.elim_inl,
                  List.cons.injEq] at hps
                rw [ht₁] at hps
                exact False.elim (Bool.false_ne_true
                  (congrArg BasicValiditySequent.world hps.1).symm)

/-- `nonWorldInvBasicCalc` violates `IsWorldInvariant`, proves `(.atom false, .atom true)` in its
propositional encoding, yet has no constraint reduction for `(.atom false, .atom true)` and is
therefore not adequate for its propositional encoding. -/
theorem nonWorldInvBasicCalc_not_adequate :
    ¬ nonWorldInvBasicCalc.IsWorldInvariant (modalBasicEncoding Bool) ∧
    SeqProves (nonWorldInvBasicCalc.encode (modalBasicEncoding Bool))
      (.form (.atom false), .form (.atom true)) ∧
    ¬ ConstraintProves nonWorldInvBasicCalc.toConstraintCalculus emptyHolds
        (basicErgo (modalBasicEncoding Bool)) (.form (.atom false), .form (.atom true)) ∧
    ¬ nonWorldInvBasicCalc.toConstraintCalculus.IsAdequateFor emptyHolds
        (basicErgo (modalBasicEncoding Bool))
        (nonWorldInvBasicCalc.encode (modalBasicEncoding Bool)) := by
  have hprov : SeqProves (nonWorldInvBasicCalc.encode (modalBasicEncoding Bool))
      (.form (.atom false), .form (.atom true)) := by
    let dLeaf : SeqTree (PropSequent (basicModalAlphabet Bool)) :=
      .node (.form (.atom true), .form (.atom true)) []
    have hLeaf : IsSeqProof (nonWorldInvBasicCalc.encode (modalBasicEncoding Bool)) dLeaf :=
      .step (BasicRule.encode (modalBasicEncoding Bool) nonWorldInvAxRule)
        ⟨nonWorldInvAxRule, Or.inl rfl, rfl⟩
        ⟨⟨true, [.form (.atom true)], [.form (.atom true)]⟩, [], ⟨rfl, rfl⟩, rfl, rfl⟩
        (fun _ hc ↦ absurd hc List.not_mem_nil)
    refine ⟨.node (.form (.atom false), .form (.atom true)) [dLeaf], rfl,
      .step (BasicRule.encode (modalBasicEncoding Bool) nonWorldInvStepRule)
        ⟨nonWorldInvStepRule, Or.inr rfl, rfl⟩
        ⟨⟨false, [.form (.atom false)], [.form (.atom true)]⟩,
          [⟨false, [.form (.atom true)], [.form (.atom true)]⟩], ⟨rfl, rfl⟩, rfl, rfl⟩ ?_⟩
    intro c hc; rw [List.mem_singleton] at hc; exact hc ▸ hLeaf
  have hnotc : ¬ ConstraintProves nonWorldInvBasicCalc.toConstraintCalculus emptyHolds
      (basicErgo (modalBasicEncoding Bool)) (.form (.atom false), .form (.atom true)) := by
    rintro ⟨t, ht, _, _, hroot⟩
    rw [nonWorldInvBasicCalc_root_eq ht] at hroot
    cases (congrArg Prod.fst hroot :
      (PropContext.form (.atom true) : PropContext (basicModalAlphabet Bool)) = .form (.atom false))
  refine ⟨?_, hprov, hnotc, ?_⟩
  · intro hinv
    have hf : nonWorldInvAxRule ⟨false, [.form (.atom true)], [.form (.atom true)]⟩ [] :=
      hinv nonWorldInvAxRule (Or.inl rfl)
        (s := ⟨true, [.form (.atom true)], [.form (.atom true)]⟩) (ps := []) ⟨rfl, rfl⟩ rfl rfl
    exact Bool.false_ne_true (congrArg BasicValiditySequent.world hf.1)
  · intro hadeq
    rcases hprov with ⟨d, hd_root, hd_proof⟩
    rcases hadeq d hd_proof with ⟨t, ht, i, hi, herase⟩
    refine hnotc ⟨t, ht, i, hi, ?_⟩
    rw [← ReductionTree.root_eraseConstraints (basicErgo (modalBasicEncoding Bool) i) t,
      herase, hd_root]

/-- Existential witness showing that without `IsWorldInvariant`, a `BasicRelationalCalculus` need
not be adequate for its propositional encoding. -/
theorem not_adequate_of_not_worldInvariant :
    ∃ R : BasicRelationalCalculus (basicModalAlphabet Bool) Bool,
      ¬ R.IsWorldInvariant (modalBasicEncoding Bool) ∧
      ¬ R.toConstraintCalculus.IsAdequateFor emptyHolds
        (basicErgo (modalBasicEncoding Bool)) (R.encode (modalBasicEncoding Bool)) :=
  ⟨nonWorldInvBasicCalc, nonWorldInvBasicCalc_not_adequate.1,
    nonWorldInvBasicCalc_not_adequate.2.2.2⟩

end RelationalCalculusBoundaryCounterexamples

end Papers.arxiv_2301_02125
