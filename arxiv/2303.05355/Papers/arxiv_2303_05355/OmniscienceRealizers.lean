module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jeffry L. Hirst, Carl Mummert, "Banach's
   theorem in higher order reverse mathematics", arXiv:2303.05355 (v2),
   https://arxiv.org/abs/2303.05355, DOI: https://doi.org/10.3233/COM-230453. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Logic.ReverseMathematics.ContinuityModel
public import Papers.arxiv_2303_05355.Introduction

import Mathlib.Tactic.Ring
import Mathlib.Tactic.Tauto

/-!
# Realizers for Omniscience Principles in Higher-Order Reverse Mathematics

This module formalizes formal Weihrauch problems, strong Weihrauch reducibility, omniscience
realizer principles, and uniform Weak König's Lemma equivalences over Kohlenbach's base system
$\mathsf{RCA}_0^\omega$, following Section 4 of Jeffry L. Hirst and Carl Mummert, *Banach's
theorem in higher order reverse mathematics* (`main.tex`,
`arXiv:2303.05355v2`), proved under standard Lean axioms:

1. **Formal Weihrauch problems and reducibilities**: `FormalProblem`, `FormalProblem.IsRealizer`,
   `FormalProblem.Models`, `FormalWeihrauchLe`, `FormalWeihrauchEquiv`,
   `FormalStrongWeihrauchLe`, and `FormalStrongWeihrauchEquiv` over `TypeStructure`.
2. **Omniscience problems and Skolemized principles**: `lpoFormalProblem`, `llpoFormalProblem`,
   `llpoMinFormalProblem`, `IsLLPORealizer`, `ModelsLLPO`, `IsLLPOminRealizer`, and
   `ModelsLLPOmin`.
3. **Strong Weihrauch equivalence of $\mathsf{LLPO}$ and $\mathsf{LLPOmin}$**:
   `llpo_strongWeihrauchEquiv_llpoMin` and `modelsLLPO_iff_modelsLLPOmin`.
4. **Equivalence of $(\exists^2)$ and $(\mathsf{LLPO})$**: Grilliot's discontinuity construction
   `modelsExists2_of_modelsLLPO` and the full equivalence `modelsExists2_iff_modelsLLPO`.
5. **Formal Weihrauch implication and $\mathsf{LLPO} \le_{\mathrm{sW}} \mathsf{LPO}$**:
   `formalWeihrauchLe_imp_models`, `llpoMin_strongWeihrauchLe_lpo`, and
   `llpo_strongWeihrauchLe_lpo`.
6. **Equivalence of $(\exists^2)$ and uniform $(\mathsf{WKL})$**:
   `modelsWKL_of_modelsExists2`, `modelsExists2_of_modelsWKL`, and `modelsExists2_iff_modelsWKL`.

## Main declarations

- `FormalProblem`, `FormalProblem.IsRealizer`, `FormalProblem.Models`, `FormalWeihrauchLe`,
  `FormalWeihrauchEquiv`, `FormalStrongWeihrauchLe`, `FormalStrongWeihrauchEquiv`: formal
  multi-valued problems and Weihrauch reducibilities inside a `TypeStructure`.
- `lpoFormalProblem`, `llpoFormalProblem`, `llpoMinFormalProblem`, `IsLLPORealizer`,
  `ModelsLLPO`, `IsLLPOminRealizer`, `ModelsLLPOmin`: formal omniscience problems and principles.
- `llpo_strongWeihrauchEquiv_llpoMin`, `modelsLLPO_iff_modelsLLPOmin`: strong Weihrauch and
  existential equivalence of $\mathsf{LLPO}$ and $\mathsf{LLPOmin}$ over $\mathsf{RCA}_0^\omega$.
- `modelsExists2_of_modelsLLPO`, `modelsExists2_iff_modelsLLPO`: equivalence of $(\exists^2)$ and
  $(\mathsf{LLPO})$ over $\mathsf{RCA}_0^\omega$.
- `formalWeihrauchLe_imp_models`, `llpoMin_strongWeihrauchLe_lpo`, `llpo_strongWeihrauchLe_lpo`:
  implication from formal Weihrauch reducibility to realizer existence and strong Weihrauch
  reduction from $\mathsf{LLPO}$ to $\mathsf{LPO}$.
- `modelsWKL_of_modelsExists2`, `modelsExists2_of_modelsWKL`, `modelsExists2_iff_modelsWKL`:
  equivalence of $(\exists^2)$ and uniform $(\mathsf{WKL})$ over $\mathsf{RCA}_0^\omega$.

## Source correspondence

- `main.tex` (`arXiv:2303.05355v2`, Section 4):
  - Omniscience definitions (lines 480–513): `FormalProblem`, `FormalWeihrauchLe`,
    `FormalStrongWeihrauchLe`, `lpoFormalProblem`, `llpoFormalProblem`, `llpoMinFormalProblem`,
    `ModelsLLPO`, `ModelsLLPOmin`.
  - `Proposition \ref{p:llpoequiv}` (lines 516–557): `llpo_strongWeihrauchEquiv_llpoMin`,
    `modelsLLPO_iff_modelsLLPOmin`.
  - `Proposition \ref{llpoimpliesE2}` (lines 570–608): `modelsExists2_of_modelsLLPO`.
  - `Theorem \ref{E2LLPO}` (lines 610–627): `modelsExists2_iff_modelsLLPO`.
  - `Proposition \ref{FWRimp}` (lines 634–647): `formalWeihrauchLe_imp_models`.
  - `Proposition \ref{FWRllpo}` (lines 652–672): `llpoMin_strongWeihrauchLe_lpo`,
    `llpo_strongWeihrauchLe_lpo`.
  - `Proposition \ref{E2WKL}` (lines 679–702): `modelsWKL_of_modelsExists2`,
    `modelsExists2_of_modelsWKL`, `modelsExists2_iff_modelsWKL`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2303_05355

open scoped SimpleType
open TypeStructure

section FormalWeihrauch

/-- Formal multi-valued Weihrauch problem $P : \subseteq M_\sigma \rightrightarrows M_\tau$ inside
an applicative finite-type structure `M`, represented as a domain predicate and relation. -/
@[expose] def FormalProblem (M : TypeStructure) (σ τ : SimpleType) : Type :=
  (M.carrier σ → Prop) × (M.carrier σ → M.carrier τ → Prop)

namespace FormalProblem

/-- Domain predicate selecting valid problem instances in `M.carrier σ`. -/
abbrev dom {M : TypeStructure} {σ τ : SimpleType}
    (P : FormalProblem M σ τ) : M.carrier σ → Prop := P.1

/-- Input-output relation specifying valid outputs in `M.carrier τ` for each instance. -/
abbrev rel {M : TypeStructure} {σ τ : SimpleType}
    (P : FormalProblem M σ τ) : M.carrier σ → M.carrier τ → Prop := P.2

/-- Extensionality for `FormalProblem`. -/
@[ext] theorem ext {M : TypeStructure} {σ τ : SimpleType} {P Q : FormalProblem M σ τ}
    (hdom : ∀ x, P.dom x ↔ Q.dom x) (hrel : ∀ x y, P.rel x y ↔ Q.rel x y) : P = Q :=
  Prod.ext (funext fun x ↦ propext (hdom x)) (funext fun x ↦ funext fun y ↦ propext (hrel x y))

/-- Default total-trivial problem inhabiting `FormalProblem M σ τ`. -/
instance instInhabited (M : TypeStructure) (σ τ : SimpleType) : Inhabited (FormalProblem M σ τ) :=
  ⟨(fun _ ↦ True, fun _ _ ↦ True)⟩

/-- `R : M.carrier (σ ⇒ τ)` realizes `P` if `P.rel x (M.app R x)` holds whenever `P.dom x`. -/
@[expose] def IsRealizer {M : TypeStructure} {σ τ : SimpleType}
    (P : FormalProblem M σ τ) (R : M.carrier (σ ⇒ τ)) : Prop :=
  ∀ x : M.carrier σ, P.dom x → P.rel x (M.app R x)

/-- Definitional unfolding of `FormalProblem.IsRealizer`. -/
theorem isRealizer_def {M : TypeStructure} {σ τ : SimpleType}
    (P : FormalProblem M σ τ) (R : M.carrier (σ ⇒ τ)) :
    P.IsRealizer R = ∀ x : M.carrier σ, P.dom x → P.rel x (M.app R x) := rfl

/-- Equivalence characterization of `FormalProblem.IsRealizer`. -/
@[simp, grind =] theorem isRealizer_iff {M : TypeStructure} {σ τ : SimpleType}
    {P : FormalProblem M σ τ} {R : M.carrier (σ ⇒ τ)} :
    P.IsRealizer R ↔ ∀ x : M.carrier σ, P.dom x → P.rel x (M.app R x) := Iff.rfl

/-- Skolemized functional existence principle $(P)$ asserting that `M` contains a realizer. -/
@[expose] def Models {M : TypeStructure} {σ τ : SimpleType} (P : FormalProblem M σ τ) : Prop :=
  ∃ R : M.carrier (σ ⇒ τ), P.IsRealizer R

/-- Definitional unfolding of `FormalProblem.Models`. -/
theorem models_def {M : TypeStructure} {σ τ : SimpleType} (P : FormalProblem M σ τ) :
    P.Models = ∃ R : M.carrier (σ ⇒ τ), P.IsRealizer R := rfl

/-- Equivalence characterization of `FormalProblem.Models`. -/
@[simp, grind =] theorem models_iff {M : TypeStructure} {σ τ : SimpleType}
    {P : FormalProblem M σ τ} : P.Models ↔ ∃ R : M.carrier (σ ⇒ τ), P.IsRealizer R := Iff.rfl

end FormalProblem

/-- Formal Weihrauch reducibility $P \le_{\mathrm{W}} Q$ inside `M`: preprocessing $\varphi$ and
postprocessing $\psi$ in `M` turn any realizer $R$ of $Q$ into $x \mapsto \psi(R(\varphi(x)), x)$
realizing $P$. -/
@[expose] def FormalWeihrauchLe {M : TypeStructure} {σ₁ τ₁ σ₂ τ₂ : SimpleType}
    (P : FormalProblem M σ₁ τ₁) (Q : FormalProblem M σ₂ τ₂) : Prop :=
  ∃ (φ : M.carrier (σ₁ ⇒ σ₂)) (ψ : M.carrier (τ₂ ⇒ σ₁ ⇒ τ₁)),
    ∀ R : M.carrier (σ₂ ⇒ τ₂), Q.IsRealizer R →
      ∀ x : M.carrier σ₁, P.dom x → P.rel x (M.app (M.app ψ (M.app R (M.app φ x))) x)

/-- Definitional unfolding of `FormalWeihrauchLe`. -/
theorem formalWeihrauchLe_def {M : TypeStructure} {σ₁ τ₁ σ₂ τ₂ : SimpleType}
    (P : FormalProblem M σ₁ τ₁) (Q : FormalProblem M σ₂ τ₂) :
    FormalWeihrauchLe P Q = ∃ (φ : M.carrier (σ₁ ⇒ σ₂)) (ψ : M.carrier (τ₂ ⇒ σ₁ ⇒ τ₁)),
      ∀ R : M.carrier (σ₂ ⇒ τ₂), Q.IsRealizer R →
        ∀ x : M.carrier σ₁, P.dom x → P.rel x (M.app (M.app ψ (M.app R (M.app φ x))) x) := rfl

/-- Equivalence characterization of `FormalWeihrauchLe`. -/
@[simp, grind =] theorem formalWeihrauchLe_iff {M : TypeStructure} {σ₁ τ₁ σ₂ τ₂ : SimpleType}
    {P : FormalProblem M σ₁ τ₁} {Q : FormalProblem M σ₂ τ₂} :
    FormalWeihrauchLe P Q ↔ ∃ (φ : M.carrier (σ₁ ⇒ σ₂)) (ψ : M.carrier (τ₂ ⇒ σ₁ ⇒ τ₁)),
      ∀ R : M.carrier (σ₂ ⇒ τ₂), Q.IsRealizer R →
        ∀ x : M.carrier σ₁, P.dom x → P.rel x (M.app (M.app ψ (M.app R (M.app φ x))) x) := Iff.rfl

/-- Formal Weihrauch equivalence $P \equiv_{\mathrm{W}} Q$ inside `M`. -/
@[expose] def FormalWeihrauchEquiv {M : TypeStructure} {σ₁ τ₁ σ₂ τ₂ : SimpleType}
    (P : FormalProblem M σ₁ τ₁) (Q : FormalProblem M σ₂ τ₂) : Prop :=
  FormalWeihrauchLe P Q ∧ FormalWeihrauchLe Q P

/-- Definitional unfolding of `FormalWeihrauchEquiv`. -/
theorem formalWeihrauchEquiv_def {M : TypeStructure} {σ₁ τ₁ σ₂ τ₂ : SimpleType}
    (P : FormalProblem M σ₁ τ₁) (Q : FormalProblem M σ₂ τ₂) :
    FormalWeihrauchEquiv P Q = (FormalWeihrauchLe P Q ∧ FormalWeihrauchLe Q P) := rfl

/-- Equivalence characterization of `FormalWeihrauchEquiv`. -/
@[simp, grind =] theorem formalWeihrauchEquiv_iff {M : TypeStructure} {σ₁ τ₁ σ₂ τ₂ : SimpleType}
    {P : FormalProblem M σ₁ τ₁} {Q : FormalProblem M σ₂ τ₂} :
    FormalWeihrauchEquiv P Q ↔ FormalWeihrauchLe P Q ∧ FormalWeihrauchLe Q P := Iff.rfl

/-- Formal strong Weihrauch reducibility $P \le_{\mathrm{sW}} Q$ inside `M`: $\psi \circ R \circ
\varphi$ realizes $P$ whenever $R$ realizes $Q$. -/
@[expose] def FormalStrongWeihrauchLe {M : TypeStructure} {σ₁ τ₁ σ₂ τ₂ : SimpleType}
    (P : FormalProblem M σ₁ τ₁) (Q : FormalProblem M σ₂ τ₂) : Prop :=
  ∃ (φ : M.carrier (σ₁ ⇒ σ₂)) (ψ : M.carrier (τ₂ ⇒ τ₁)),
    ∀ R : M.carrier (σ₂ ⇒ τ₂), Q.IsRealizer R →
      ∀ x : M.carrier σ₁, P.dom x → P.rel x (M.app ψ (M.app R (M.app φ x)))

/-- Definitional unfolding of `FormalStrongWeihrauchLe`. -/
theorem formalStrongWeihrauchLe_def {M : TypeStructure} {σ₁ τ₁ σ₂ τ₂ : SimpleType}
    (P : FormalProblem M σ₁ τ₁) (Q : FormalProblem M σ₂ τ₂) :
    FormalStrongWeihrauchLe P Q = ∃ (φ : M.carrier (σ₁ ⇒ σ₂)) (ψ : M.carrier (τ₂ ⇒ τ₁)),
      ∀ R : M.carrier (σ₂ ⇒ τ₂), Q.IsRealizer R →
        ∀ x : M.carrier σ₁, P.dom x → P.rel x (M.app ψ (M.app R (M.app φ x))) := rfl

/-- Equivalence characterization of `FormalStrongWeihrauchLe`. -/
@[simp, grind =] theorem formalStrongWeihrauchLe_iff {M : TypeStructure}
    {σ₁ τ₁ σ₂ τ₂ : SimpleType} {P : FormalProblem M σ₁ τ₁} {Q : FormalProblem M σ₂ τ₂} :
    FormalStrongWeihrauchLe P Q ↔ ∃ (φ : M.carrier (σ₁ ⇒ σ₂)) (ψ : M.carrier (τ₂ ⇒ τ₁)),
      ∀ R : M.carrier (σ₂ ⇒ τ₂), Q.IsRealizer R →
        ∀ x : M.carrier σ₁, P.dom x → P.rel x (M.app ψ (M.app R (M.app φ x))) := Iff.rfl

/-- Formal strong Weihrauch equivalence $P \equiv_{\mathrm{sW}} Q$ inside `M`. -/
@[expose] def FormalStrongWeihrauchEquiv {M : TypeStructure} {σ₁ τ₁ σ₂ τ₂ : SimpleType}
    (P : FormalProblem M σ₁ τ₁) (Q : FormalProblem M σ₂ τ₂) : Prop :=
  FormalStrongWeihrauchLe P Q ∧ FormalStrongWeihrauchLe Q P

/-- Definitional unfolding of `FormalStrongWeihrauchEquiv`. -/
theorem formalStrongWeihrauchEquiv_def {M : TypeStructure} {σ₁ τ₁ σ₂ τ₂ : SimpleType}
    (P : FormalProblem M σ₁ τ₁) (Q : FormalProblem M σ₂ τ₂) :
    FormalStrongWeihrauchEquiv P Q =
      (FormalStrongWeihrauchLe P Q ∧ FormalStrongWeihrauchLe Q P) := rfl

/-- Equivalence characterization of `FormalStrongWeihrauchEquiv`. -/
@[simp, grind =] theorem formalStrongWeihrauchEquiv_iff {M : TypeStructure}
    {σ₁ τ₁ σ₂ τ₂ : SimpleType} {P : FormalProblem M σ₁ τ₁} {Q : FormalProblem M σ₂ τ₂} :
    FormalStrongWeihrauchEquiv P Q ↔
      FormalStrongWeihrauchLe P Q ∧ FormalStrongWeihrauchLe Q P := Iff.rfl

/-- Strong Weihrauch reducibility implies Weihrauch reducibility in any combinatory-complete
`TypeStructure`. -/
theorem FormalStrongWeihrauchLe.formalWeihrauchLe {M : TypeStructure}
    {σ₁ τ₁ σ₂ τ₂ : SimpleType} {P : FormalProblem M σ₁ τ₁} {Q : FormalProblem M σ₂ τ₂}
    (hC : M.HasCombinators) (h : FormalStrongWeihrauchLe P Q) : FormalWeihrauchLe P Q := by
  obtain ⟨φ, ψ, hred⟩ := h
  refine ⟨φ, M.app (M.app (M.combB hC τ₂ τ₁ (σ₁ ⇒ τ₁)) (M.combK hC τ₁ σ₁)) ψ,
    fun R hR x hx ↦ ?_⟩
  rw [M.app_combB, M.app_combK]; exact hred R hR x hx

/-- Transitivity of formal strong Weihrauch reducibility in any combinatory-complete
`TypeStructure`. -/
theorem FormalStrongWeihrauchLe.trans {M : TypeStructure} {σ₁ τ₁ σ₂ τ₂ σ₃ τ₃ : SimpleType}
    {P : FormalProblem M σ₁ τ₁} {Q : FormalProblem M σ₂ τ₂} {S : FormalProblem M σ₃ τ₃}
    (hC : M.HasCombinators) (hPQ : FormalStrongWeihrauchLe P Q)
    (hQS : FormalStrongWeihrauchLe Q S) : FormalStrongWeihrauchLe P S := by
  obtain ⟨φ₁, ψ₁, h₁⟩ := hPQ; obtain ⟨φ₂, ψ₂, h₂⟩ := hQS
  refine ⟨M.app (M.app (M.combB hC σ₁ σ₂ σ₃) φ₂) φ₁,
    M.app (M.app (M.combB hC τ₃ τ₂ τ₁) ψ₁) ψ₂, fun R hR x hx ↦ ?_⟩
  let R_Q : M.carrier (σ₂ ⇒ τ₂) :=
    (CombTerm.lam hC (.app (.val ψ₂) (.app (.val R) (.app (.val φ₂) .here)))).compile
  have hRQ_real : Q.IsRealizer R_Q := fun y hy ↦ by rw [CombTerm.compile_lam]; exact h₂ R hR y hy
  have hPx := h₁ R_Q hRQ_real x hx
  simp only [R_Q, CombTerm.compile_lam, CombTerm.eval_app, CombTerm.eval_val,
    CombTerm.eval_here] at hPx
  rwa [M.app_combB, M.app_combB]

/-- Formal Weihrauch reducibility transfers realizer existence: if $P \le_{\mathrm{W}} Q$ and
$Q$ has a realizer in `M`, then $P$ has a realizer in `M`. -/
theorem formalWeihrauchLe_imp_models {M : TypeStructure} {σ₁ τ₁ σ₂ τ₂ : SimpleType}
    {P : FormalProblem M σ₁ τ₁} {Q : FormalProblem M σ₂ τ₂}
    (hC : M.HasCombinators) (hW : FormalWeihrauchLe P Q) (hQ : Q.Models) : P.Models := by
  obtain ⟨φ, ψ, hred⟩ := hW; obtain ⟨R, hR⟩ := hQ
  refine ⟨(CombTerm.lam hC
      (.app (.app (.val ψ) (.app (.val R) (.app (.val φ) .here))) .here)).compile,
    fun x hx ↦ ?_⟩
  rw [CombTerm.compile_lam]; exact hred R hR x hx

/-- Formal strong Weihrauch reducibility transfers realizer existence in any combinatory-complete
`TypeStructure`. -/
theorem formalStrongWeihrauchLe_imp_models {M : TypeStructure} {σ₁ τ₁ σ₂ τ₂ : SimpleType}
    {P : FormalProblem M σ₁ τ₁} {Q : FormalProblem M σ₂ τ₂}
    (hC : M.HasCombinators) (hW : FormalStrongWeihrauchLe P Q) (hQ : Q.Models) : P.Models :=
  formalWeihrauchLe_imp_models hC (hW.formalWeihrauchLe hC) hQ

end FormalWeihrauch

section OmniscienceProblems

/-- Formal Weihrauch problem $\mathsf{LPO}$ on `M`: output $y \in \{0, 1\}$ with
$y = 0 \leftrightarrow \exists n,\;f(n) = 0$. -/
@[expose] def lpoFormalProblem (M : TypeStructure) : FormalProblem M (.base ⇒ .base) .base :=
  (fun _ ↦ True,
    fun f y ↦ M.toNat y ≤ 1 ∧ (M.toNat y = 0 ↔ ∃ n : M.natCarrier, M.evalNat1 f n = 0))

/-- `R` realizes `lpoFormalProblem M` if and only if `M.IsKleeneExists2On R`. -/
theorem isRealizer_lpoFormalProblem_iff {M : TypeStructure}
    {R : M.carrier ((.base ⇒ .base) ⇒ .base)} :
    (lpoFormalProblem M).IsRealizer R ↔ M.IsKleeneExists2On R := by
  rw [FormalProblem.isRealizer_iff]
  simp only [FormalProblem.dom, FormalProblem.rel, lpoFormalProblem, true_imp_iff,
    M.isKleeneExists2On_iff, M.evalApp2_def, forall_and]

/-- `(lpoFormalProblem M).Models` is equivalent to `M.ModelsExists2`. -/
theorem models_lpoFormalProblem_iff {M : TypeStructure} :
    (lpoFormalProblem M).Models ↔ M.ModelsExists2 := by
  simp only [FormalProblem.models_iff, isRealizer_lpoFormalProblem_iff, M.modelsExists2_iff]

/-- Predicate asserting that `R` realizes $(\mathsf{LLPO})$ inside `M`. -/
@[expose] def IsLLPORealizer (M : TypeStructure)
    (R : M.carrier ((.base ⇒ .base) ⇒ .base)) : Prop :=
  (∀ f : M.carrier (.base ⇒ .base), M.evalApp2 R f ≤ 1) ∧
    ∀ f : M.carrier (.base ⇒ .base),
      ((∀ n : M.natCarrier, M.evalNat1 f (2 * n) = 0) ∨
        (∀ n : M.natCarrier, M.evalNat1 f (2 * n + 1) = 0)) →
      ∀ n : M.natCarrier, M.evalNat1 f (2 * n + M.evalApp2 R f) = 0

/-- Definitional unfolding of `IsLLPORealizer`. -/
theorem isLLPORealizer_def (M : TypeStructure) (R : M.carrier ((.base ⇒ .base) ⇒ .base)) :
    IsLLPORealizer M R = ((∀ f : M.carrier (.base ⇒ .base), M.evalApp2 R f ≤ 1) ∧
      ∀ f : M.carrier (.base ⇒ .base),
        ((∀ n : M.natCarrier, M.evalNat1 f (2 * n) = 0) ∨
          (∀ n : M.natCarrier, M.evalNat1 f (2 * n + 1) = 0)) →
        ∀ n : M.natCarrier, M.evalNat1 f (2 * n + M.evalApp2 R f) = 0) := rfl

/-- Equivalence characterization of `IsLLPORealizer`. -/
@[simp, grind =] theorem isLLPORealizer_iff {M : TypeStructure}
    {R : M.carrier ((.base ⇒ .base) ⇒ .base)} :
    IsLLPORealizer M R ↔ (∀ f : M.carrier (.base ⇒ .base), M.evalApp2 R f ≤ 1) ∧
      ∀ f : M.carrier (.base ⇒ .base),
        ((∀ n : M.natCarrier, M.evalNat1 f (2 * n) = 0) ∨
          (∀ n : M.natCarrier, M.evalNat1 f (2 * n + 1) = 0)) →
        ∀ n : M.natCarrier, M.evalNat1 f (2 * n + M.evalApp2 R f) = 0 := Iff.rfl

/-- Skolemized omniscience principle $(\mathsf{LLPO})$ on `M`. -/
@[expose] def ModelsLLPO (M : TypeStructure) : Prop :=
  ∃ R : M.carrier ((.base ⇒ .base) ⇒ .base), IsLLPORealizer M R

/-- Definitional unfolding of `ModelsLLPO`. -/
theorem modelsLLPO_def (M : TypeStructure) :
    ModelsLLPO M = ∃ R : M.carrier ((.base ⇒ .base) ⇒ .base), IsLLPORealizer M R := rfl

/-- Equivalence characterization of `ModelsLLPO`. -/
@[simp, grind =] theorem modelsLLPO_iff {M : TypeStructure} :
    ModelsLLPO M ↔ ∃ R : M.carrier ((.base ⇒ .base) ⇒ .base), IsLLPORealizer M R := Iff.rfl

/-- Formal Weihrauch problem $\mathsf{LLPO}$ on `M`. -/
@[expose] def llpoFormalProblem (M : TypeStructure) : FormalProblem M (.base ⇒ .base) .base :=
  (fun _ ↦ True,
    fun f y ↦ M.toNat y ≤ 1 ∧
      (((∀ n : M.natCarrier, M.evalNat1 f (2 * n) = 0) ∨
          (∀ n : M.natCarrier, M.evalNat1 f (2 * n + 1) = 0)) →
        ∀ n : M.natCarrier, M.evalNat1 f (2 * n + M.toNat y) = 0))

/-- `R` realizes `llpoFormalProblem M` if and only if `IsLLPORealizer M R`. -/
theorem isRealizer_llpoFormalProblem_iff {M : TypeStructure}
    {R : M.carrier ((.base ⇒ .base) ⇒ .base)} :
    (llpoFormalProblem M).IsRealizer R ↔ IsLLPORealizer M R := by
  rw [FormalProblem.isRealizer_iff]
  simp only [FormalProblem.dom, FormalProblem.rel, llpoFormalProblem, true_imp_iff,
    isLLPORealizer_iff, M.evalApp2_def, forall_and]

/-- `(llpoFormalProblem M).Models` is equivalent to `ModelsLLPO M`. -/
theorem models_llpoFormalProblem_iff {M : TypeStructure} :
    (llpoFormalProblem M).Models ↔ ModelsLLPO M := by
  simp only [FormalProblem.models_iff, isRealizer_llpoFormalProblem_iff, modelsLLPO_iff]

/-- Predicate asserting that `R` realizes $(\mathsf{LLPOmin})$ inside `M`: whenever $t \le n$ is
the least zero of $f$, `R(f)` has the same parity modulo $2$ as $t$. -/
@[expose] def IsLLPOminRealizer (M : TypeStructure)
    (R : M.carrier ((.base ⇒ .base) ⇒ .base)) : Prop :=
  ∀ f : M.carrier (.base ⇒ .base), ∀ n t : M.natCarrier,
    t ≤ n → M.evalNat1 f t = 0 → (∀ s < t, M.evalNat1 f s ≠ 0) →
      ExpArith.modM (M.evalApp2 R f) 2 = ExpArith.modM t 2

/-- Definitional unfolding of `IsLLPOminRealizer`. -/
theorem isLLPOminRealizer_def (M : TypeStructure) (R : M.carrier ((.base ⇒ .base) ⇒ .base)) :
    IsLLPOminRealizer M R = ∀ f : M.carrier (.base ⇒ .base), ∀ n t : M.natCarrier,
      t ≤ n → M.evalNat1 f t = 0 → (∀ s < t, M.evalNat1 f s ≠ 0) →
        ExpArith.modM (M.evalApp2 R f) 2 = ExpArith.modM t 2 := rfl

/-- Equivalence characterization of `IsLLPOminRealizer`. -/
@[simp, grind =] theorem isLLPOminRealizer_iff {M : TypeStructure}
    {R : M.carrier ((.base ⇒ .base) ⇒ .base)} :
    IsLLPOminRealizer M R ↔ ∀ f : M.carrier (.base ⇒ .base), ∀ n t : M.natCarrier,
      t ≤ n → M.evalNat1 f t = 0 → (∀ s < t, M.evalNat1 f s ≠ 0) →
        ExpArith.modM (M.evalApp2 R f) 2 = ExpArith.modM t 2 := Iff.rfl

/-- Skolemized omniscience principle $(\mathsf{LLPOmin})$ on `M`. -/
@[expose] def ModelsLLPOmin (M : TypeStructure) : Prop :=
  ∃ R : M.carrier ((.base ⇒ .base) ⇒ .base), IsLLPOminRealizer M R

/-- Definitional unfolding of `ModelsLLPOmin`. -/
theorem modelsLLPOmin_def (M : TypeStructure) :
    ModelsLLPOmin M = ∃ R : M.carrier ((.base ⇒ .base) ⇒ .base), IsLLPOminRealizer M R := rfl

/-- Equivalence characterization of `ModelsLLPOmin`. -/
@[simp, grind =] theorem modelsLLPOmin_iff {M : TypeStructure} :
    ModelsLLPOmin M ↔ ∃ R : M.carrier ((.base ⇒ .base) ⇒ .base), IsLLPOminRealizer M R := Iff.rfl

/-- Formal Weihrauch problem $\mathsf{LLPOmin}$ on `M`. -/
@[expose] def llpoMinFormalProblem (M : TypeStructure) :
    FormalProblem M (.base ⇒ .base) .base :=
  (fun _ ↦ True,
    fun f y ↦ ∀ n t : M.natCarrier, t ≤ n → M.evalNat1 f t = 0 →
      (∀ s < t, M.evalNat1 f s ≠ 0) → ExpArith.modM (M.toNat y) 2 = ExpArith.modM t 2)

/-- `R` realizes `llpoMinFormalProblem M` if and only if `IsLLPOminRealizer M R`. -/
theorem isRealizer_llpoMinFormalProblem_iff {M : TypeStructure}
    {R : M.carrier ((.base ⇒ .base) ⇒ .base)} :
    (llpoMinFormalProblem M).IsRealizer R ↔ IsLLPOminRealizer M R := by
  rw [FormalProblem.isRealizer_iff]
  simp only [FormalProblem.dom, FormalProblem.rel, llpoMinFormalProblem, true_imp_iff,
    isLLPOminRealizer_iff, M.evalApp2_def]

/-- `(llpoMinFormalProblem M).Models` is equivalent to `ModelsLLPOmin M`. -/
theorem models_llpoMinFormalProblem_iff {M : TypeStructure} :
    (llpoMinFormalProblem M).Models ↔ ModelsLLPOmin M := by
  simp only [FormalProblem.models_iff, isRealizer_llpoMinFormalProblem_iff, modelsLLPOmin_iff]

/-- Over $\mathsf{RCA}_0^\omega$, `IsLLPOminRealizer` coincides with parity agreement against the
primitive-recursive bounded search operator `opBddMin` whenever $f(n) = 0$. -/
theorem isLLPOminRealizer_iff_opBddMin {M : TypeStructure}
    (hC : M.HasCombinators) (hA : M.HasArithOps) (hQF : M.ModelsQFIA)
    {R : M.carrier ((.base ⇒ .base) ⇒ .base)} :
    IsLLPOminRealizer M R ↔
      ∀ f : M.carrier (.base ⇒ .base), ∀ n : M.natCarrier, M.evalNat1 f n = 0 →
        ExpArith.modM (M.evalApp2 R f) 2 =
          ExpArith.modM (M.toNat (M.app (M.app (M.opBddMin hC hA) f) (M.ofNat n))) 2 := by
  refine ⟨fun hR f n hfn ↦ ?_, fun h f n t _ hft hmin ↦ ?_⟩
  · obtain ⟨hle, hlt, hiff, _⟩ := M.opBddMin_spec hC hA hQF f n
    exact hR f n _ hle (hiff.mpr ⟨n, le_rfl, hfn⟩) hlt
  · obtain ⟨hle, _, hiff, _⟩ := M.opBddMin_spec hC hA hQF f t
    have hfm := hiff.mpr ⟨t, le_rfl, hft⟩
    have heq : M.toNat (M.app (M.app (M.opBddMin hC hA) f) (M.ofNat t)) = t :=
      le_antisymm hle (not_lt.mp fun hlt ↦ hmin _ hlt hfm)
    rw [h f t hft, heq]

end OmniscienceProblems

section LLPOEquivalence

private theorem ne_zero_iff_eq_one {M₀ : Type*} [ExpArith M₀] {a : M₀} (ha : a ≤ 1) :
    a ≠ 0 ↔ a = 1 :=
  ⟨eq_one_of_le_one_of_ne_zero ha, fun h ↦ h ▸ one_ne_zero⟩

private theorem modM_two_of_le_one {M₀ : Type*} [ExpArith M₀] {r : M₀} (hr : r ≤ 1) :
    ExpArith.modM r 2 = r := by
  have hlt : r < 2 := lt_of_le_of_lt hr (by
    rw [← one_add_one_eq_two]; exact ExpArith.lt_add_one 1)
  exact (ExpArith.divM_eq_and_modM_eq (a := r) (b := 2) (q := 0) (r := r) (by simp) hlt).2

private theorem modM_two_idem {M₀ : Type*} [ExpArith M₀] {𝒮 : Set (Set M₀)}
    (hI0 : ModelsISigma 0 M₀ 𝒮) (x : M₀) :
    ExpArith.modM (ExpArith.modM x 2) 2 = ExpArith.modM x 2 :=
  (ExpArith.divM_eq_and_modM_eq (q := 0) (r := ExpArith.modM x 2) (by simp)
    (ExpArith.modM_lt hI0 ExpArith.two_pos)).2

private theorem two_mul_ne_odd {M₀ : Type*} [ExpArith M₀] (a b : M₀) : 2 * a ≠ 2 * b + 1 :=
  fun h ↦ by
    have h12 : (1 : M₀) < 2 := by rw [← one_add_one_eq_two]; exact ExpArith.lt_add_one 1
    have h0 := (ExpArith.divM_eq_and_modM_eq (a := 2 * a) (b := 2) (q := a) (r := 0)
      (by simp) ExpArith.two_pos).2
    have h1 := (ExpArith.divM_eq_and_modM_eq (a := 2 * a) (b := 2) (q := b) (r := 1) h h12).2
    exact zero_ne_one (h0.symm.trans h1)

/-- Over $\mathsf{RCA}_0^\omega$, $\mathsf{LLPO}$ is formally strongly Weihrauch reducible to
$\mathsf{LLPOmin}$. -/
theorem llpo_strongWeihrauchLe_llpoMin {M : TypeStructure} (hRCA : M.IsRCA0Omega) :
    FormalStrongWeihrauchLe (llpoFormalProblem M) (llpoMinFormalProblem M) := by
  obtain ⟨hC, hA, hQF, _, _⟩ := M.isRCA0Omega_iff.mp hRCA
  have hI0 : ModelsISigma 0 M.natCarrier M.omegaModel := hRCA.modelsRCA0.1.1
  let φ : M.carrier ((.base ⇒ .base) ⇒ (.base ⇒ .base)) :=
    M.app (M.combB hC .base .base .base) (M.opNot01 hC hA)
  let ψ : M.carrier (.base ⇒ .base) :=
    (CombTerm.lam hC (.app (.app (.val (M.opSub hC hA)) (.val (M.ofNat 1)))
      (.app (.val (M.opMod2 hC hA)) .here))).compile
  have hφ_ev (g : M.carrier (.base ⇒ .base)) (k : M.natCarrier) :
      M.evalNat1 (M.app φ g) k = M.evalNat1 (M.opNot01 hC hA) (M.evalNat1 g k) := by
    simp only [φ, M.evalNat1_def, M.app_combB, M.ofNat_toNat]
  have hψ_ev (y : M.carrier .base) :
      M.toNat (M.app ψ y) = ExpArith.subM 1 (ExpArith.modM (M.toNat y) 2) := by
    simp only [ψ, CombTerm.compile_lam, CombTerm.eval_app, CombTerm.eval_val, CombTerm.eval_here]
    rw [← M.ofNat_toNat y, ← M.ofNat_toNat (M.app (M.opMod2 hC hA) _),
      M.toNat_app_opSub_eq_subM hC hA hQF, ← M.evalNat1_def, M.evalNat1_opMod2 hC hA hQF,
      M.toNat_ofNat]
  refine ⟨φ, ψ, fun R hR g _ ↦ ?_⟩
  have hR' : IsLLPOminRealizer M R := isRealizer_llpoMinFormalProblem_iff.mp hR
  refine ⟨by rw [hψ_ev]; exact ExpArith.subM_le 1 _, fun hpar n ↦ ?_⟩
  by_cases hall0 : ∀ k : M.natCarrier, M.evalNat1 g k = 0
  · exact hall0 _
  · push Not at hall0; obtain ⟨k, hgk⟩ := hall0
    have hφk : M.evalNat1 (M.app φ g) k = 0 := by
      rw [hφ_ev]; exact (M.evalNat1_opNot01_eq_zero_iff hC hA _).mpr hgk
    obtain ⟨hle, hmin, hiff, _⟩ := M.opBddMin_spec hC hA hQF (M.app φ g) k
    set k₀ := M.toNat (M.app (M.app (M.opBddMin hC hA) (M.app φ g)) (M.ofNat k))
    have hφk₀ : M.evalNat1 (M.app φ g) k₀ = 0 := hiff.mpr ⟨k, le_rfl, hφk⟩
    have hgk₀ : M.evalNat1 g k₀ ≠ 0 :=
      (M.evalNat1_opNot01_eq_zero_iff hC hA _).mp (hφ_ev g k₀ ▸ hφk₀)
    have hmod_eq : ExpArith.modM (M.toNat (M.app R (M.app φ g))) 2 = ExpArith.modM k₀ 2 := by
      rw [← M.evalApp2_def]; exact hR' (M.app φ g) k k₀ hle hφk₀ hmin
    obtain ⟨q, r, hqr, hr2⟩ := ExpArith.exists_div_mod_of_isigma0 hI0 (a := k₀) ExpArith.two_pos
    have hmod_k₀ : ExpArith.modM k₀ 2 = r := (ExpArith.divM_eq_and_modM_eq hqr hr2).2
    rcases ExpArith.eq_zero_or_one_of_lt_two hr2 with rfl | rfl
    · have hk₀_ev : k₀ = 2 * q := by simpa using hqr
      rw [hψ_ev, hmod_eq, hmod_k₀, ExpArith.subM_zero]
      exact (hpar.resolve_left fun hev ↦ hgk₀ (hk₀_ev ▸ hev q)) n
    · rw [hψ_ev, hmod_eq, hmod_k₀, ExpArith.subM_self, add_zero]
      exact (hpar.resolve_right fun hod ↦ hgk₀ (hqr ▸ hod q)) n

/-- Over $\mathsf{RCA}_0^\omega$, $\mathsf{LLPOmin}$ is formally strongly Weihrauch reducible to
$\mathsf{LLPO}$. -/
theorem llpoMin_strongWeihrauchLe_llpo {M : TypeStructure} (hRCA : M.IsRCA0Omega) :
    FormalStrongWeihrauchLe (llpoMinFormalProblem M) (llpoFormalProblem M) := by
  obtain ⟨hC, hA, hQF, _, _⟩ := M.isRCA0Omega_iff.mp hRCA
  have hI0 : ModelsISigma 0 M.natCarrier M.omegaModel := hRCA.modelsRCA0.1.1
  let J : M.carrier ((.base ⇒ .base) ⇒ (.base ⇒ .base)) :=
    (CombTerm.lam hC <| CombTerm.lam hC <|
      .app (.app (.app (.val (M.opIte01 hC hA))
        (.app (.val (M.opNot01 hC hA)) (.app (.app (.val (M.opLeInd hA)) .here)
          (.app (.app (.val (M.opBddMin hC hA)) CombTerm.v1) .here))))
        (.val (M.ofNat 1))) (.app CombTerm.v1 .here)).compile
  let φ : M.carrier ((.base ⇒ .base) ⇒ (.base ⇒ .base)) :=
    (CombTerm.lam hC <| CombTerm.lam hC <|
      .app (.val (M.opNot01 hC hA)) (.app (.app (.val J) CombTerm.v1) .here)).compile
  let ψ : M.carrier (.base ⇒ .base) :=
    (CombTerm.lam hC (.app (.app (.val (M.opSub hC hA)) (.val (M.ofNat 1)))
      (.app (.val (M.opMod2 hC hA)) .here))).compile
  have hJ_ev (f : M.carrier (.base ⇒ .base)) (i : M.natCarrier) :
      M.evalNat1 (M.app J f) i = 0 ↔
        (∀ m < i, M.evalNat1 f m ≠ 0) ∧ M.evalNat1 f i = 0 := by
    obtain ⟨hle, hmin, _, hneq⟩ := M.opBddMin_spec hC hA hQF f i
    set b := M.toNat (M.app (M.app (M.opBddMin hC hA) f) (M.ofNat i))
    have hlt_iff : b < i ↔ ∃ m < i, M.evalNat1 f m = 0 :=
      ⟨fun hlt ↦ ⟨b, hlt, by_contra fun hfb ↦ (ne_of_lt hlt) (hneq hfb)⟩,
       fun ⟨m, hmi, hfm⟩ ↦ lt_of_le_of_ne hle fun hbi ↦ hmin m (hbi ▸ hmi) hfm⟩
    conv_lhs =>
      rw [M.evalNat1_def]
      simp only [J, CombTerm.compile_lam2, CombTerm.eval_app, CombTerm.eval_val,
        CombTerm.eval_here, CombTerm.eval_v1]
    rw [show M.app (M.app (M.opBddMin hC hA) f) (M.ofNat i) = M.ofNat b from
        (M.ofNat_toNat _).symm,
      ← M.ofNat_toNat (M.app f (M.ofNat i)),
      ← M.ofNat_toNat (M.app (M.app (M.opLeInd hA) (M.ofNat i)) (M.ofNat b))]
    set c := M.toNat (M.app (M.opNot01 hC hA)
      (M.ofNat (M.toNat (M.app (M.app (M.opLeInd hA) (M.ofNat i)) (M.ofNat b)))))
    rw [show M.app (M.opNot01 hC hA)
        (M.ofNat (M.toNat (M.app (M.app (M.opLeInd hA) (M.ofNat i)) (M.ofNat b)))) =
        M.ofNat c from (M.ofNat_toNat _).symm]
    have hc_zero : c = 0 ↔ ¬ ∃ m < i, M.evalNat1 f m = 0 := by
      rw [show c = M.evalNat1 (M.opNot01 hC hA) _ from rfl,
        M.evalNat1_opNot01_eq_zero_iff hC hA, ne_eq, M.eval_opLeInd_eq_zero_iff hA]
      exact not_congr hlt_iff
    by_cases hex : ∃ m < i, M.evalNat1 f m = 0
    · rw [M.toNat_app_opIte01_of_ne_zero hC hA (mt hc_zero.mp (not_not.mpr hex))]
      obtain ⟨m, hmi, hfm⟩ := hex
      exact ⟨fun h10 ↦ absurd h10 one_ne_zero, fun ⟨hall, _⟩ ↦ absurd hfm (hall m hmi)⟩
    · rw [hc_zero.mpr hex, M.toNat_app_opIte01_zero hC hA, ← M.evalNat1_def]
      push Not at hex
      exact ⟨fun hfi ↦ ⟨hex, hfi⟩, fun ⟨_, hfi⟩ ↦ hfi⟩
  have hφ_ev (f : M.carrier (.base ⇒ .base)) (i : M.natCarrier) :
      M.evalNat1 (M.app φ f) i = 0 ↔
        ¬ ((∀ m < i, M.evalNat1 f m ≠ 0) ∧ M.evalNat1 f i = 0) := by
    conv_lhs =>
      rw [M.evalNat1_def]
      simp only [φ, CombTerm.compile_lam2, CombTerm.eval_app, CombTerm.eval_val,
        CombTerm.eval_here, CombTerm.eval_v1]
    rw [← M.ofNat_toNat (M.app (M.app J f) (M.ofNat i)), ← M.evalNat1_def,
      ← M.evalNat1_def, M.evalNat1_opNot01_eq_zero_iff hC hA, ne_eq, hJ_ev]
  have hψ_ev (y : M.carrier .base) :
      M.toNat (M.app ψ y) = ExpArith.subM 1 (ExpArith.modM (M.toNat y) 2) := by
    simp only [ψ, CombTerm.compile_lam, CombTerm.eval_app, CombTerm.eval_val, CombTerm.eval_here]
    rw [← M.ofNat_toNat y, ← M.ofNat_toNat (M.app (M.opMod2 hC hA) _),
      M.toNat_app_opSub_eq_subM hC hA hQF, ← M.evalNat1_def, M.evalNat1_opMod2 hC hA hQF,
      M.toNat_ofNat]
  refine ⟨φ, ψ, fun S hS f _ n t _ hft hmin ↦ ?_⟩
  have hS' : IsLLPORealizer M S := isRealizer_llpoFormalProblem_iff.mp hS
  have hφ_at_t : M.evalNat1 (M.app φ f) t ≠ 0 := mt (hφ_ev f t).mp (not_not.mpr ⟨hmin, hft⟩)
  have hφ_ne_t : ∀ i : M.natCarrier, i ≠ t → M.evalNat1 (M.app φ f) i = 0 := fun i hit ↦
    (hφ_ev f i).mpr fun ⟨hmin_i, hfi⟩ ↦ by
      rcases lt_trichotomy i t with hlt | heq | hgt
      · exact hmin i hlt hfi
      · exact hit heq
      · exact hmin_i t hgt hft
  set sVal := M.evalApp2 S (M.app φ f)
  have hsVal_le : sVal ≤ 1 := hS'.1 (M.app φ f)
  obtain ⟨q, r, hqr, hr2⟩ := ExpArith.exists_div_mod_of_isigma0 hI0 (a := t) ExpArith.two_pos
  have hmod_t : ExpArith.modM t 2 = r := (ExpArith.divM_eq_and_modM_eq hqr hr2).2
  rcases ExpArith.eq_zero_or_one_of_lt_two hr2 with rfl | rfl
  · have ht_ev : t = 2 * q := by simpa using hqr
    have hod0 : ∀ m : M.natCarrier, M.evalNat1 (M.app φ f) (2 * m + 1) = 0 := fun m ↦
      hφ_ne_t _ (ht_ev ▸ (two_mul_ne_odd q m).symm)
    have hs_prop : M.evalNat1 (M.app φ f) (2 * q + sVal) = 0 := hS'.2 (M.app φ f) (Or.inr hod0) q
    have hs1 : sVal = 1 :=
      eq_one_of_le_one_of_ne_zero hsVal_le fun h0 ↦ hφ_at_t (by simpa [ht_ev, h0] using hs_prop)
    rw [hψ_ev, ← M.evalApp2_def, show M.evalApp2 S (M.app φ f) = 1 from hs1,
      modM_two_of_le_one le_rfl, ExpArith.subM_self, modM_two_of_le_one zero_le, hmod_t]
  · have hev0 : ∀ m : M.natCarrier, M.evalNat1 (M.app φ f) (2 * m) = 0 := fun m ↦
      hφ_ne_t _ (hqr ▸ two_mul_ne_odd m q)
    have hs_prop : M.evalNat1 (M.app φ f) (2 * q + sVal) = 0 := hS'.2 (M.app φ f) (Or.inl hev0) q
    have hs0 : sVal = 0 :=
      eq_zero_of_le_one_of_ne_one hsVal_le fun h1 ↦ hφ_at_t (by simpa [hqr, h1] using hs_prop)
    rw [hψ_ev, ← M.evalApp2_def, show M.evalApp2 S (M.app φ f) = 0 from hs0,
      modM_two_of_le_one zero_le, ExpArith.subM_zero, modM_two_of_le_one le_rfl, hmod_t]

/-- Over $\mathsf{RCA}_0^\omega$, the formal Weihrauch problems $\mathsf{LLPO}$ and
$\mathsf{LLPOmin}$ are strongly Weihrauch equivalent. -/
theorem llpo_strongWeihrauchEquiv_llpoMin {M : TypeStructure} (hRCA : M.IsRCA0Omega) :
    FormalStrongWeihrauchEquiv (llpoFormalProblem M) (llpoMinFormalProblem M) :=
  ⟨llpo_strongWeihrauchLe_llpoMin hRCA, llpoMin_strongWeihrauchLe_llpo hRCA⟩

/-- Over $\mathsf{RCA}_0^\omega$, the Skolemized principles $(\mathsf{LLPO})$ and
$(\mathsf{LLPOmin})$ are equivalent. -/
theorem modelsLLPO_iff_modelsLLPOmin {M : TypeStructure} (hRCA : M.IsRCA0Omega) :
    ModelsLLPO M ↔ ModelsLLPOmin M := by
  rw [← models_llpoFormalProblem_iff, ← models_llpoMinFormalProblem_iff]
  exact ⟨formalStrongWeihrauchLe_imp_models hRCA.1 (llpoMin_strongWeihrauchLe_llpo hRCA),
    formalStrongWeihrauchLe_imp_models hRCA.1 (llpo_strongWeihrauchLe_llpoMin hRCA)⟩

end LLPOEquivalence

section LLPOImpliesExists2

/-- Over $\mathsf{RCA}_0^\omega$, $(\mathsf{LLPO})$ implies Kleene's $(\exists^2)$ via Grilliot's
sequential discontinuity construction on a $\{0, 1\}$-valued $\mathsf{LLPOmin}$ realizer. -/
theorem modelsExists2_of_modelsLLPO {M : TypeStructure} (hRCA : M.IsRCA0Omega)
    (hLLPO : ModelsLLPO M) : M.ModelsExists2 := by
  classical
  obtain ⟨hC, hA, hQF, _, _⟩ := M.isRCA0Omega_iff.mp hRCA
  have hI0 : ModelsISigma 0 M.natCarrier M.omegaModel := hRCA.modelsRCA0.1.1
  obtain ⟨R₀, hR₀⟩ := (modelsLLPO_iff_modelsLLPOmin hRCA).mp hLLPO
  let R : M.carrier ((.base ⇒ .base) ⇒ .base) :=
    (CombTerm.lam hC (.app (.val (M.opMod2 hC hA)) (.app (.val R₀) .here))).compile
  have hR_ev (h : M.carrier (.base ⇒ .base)) :
      M.evalApp2 R h = ExpArith.modM (M.evalApp2 R₀ h) 2 := by
    simp only [R, M.evalApp2_def, CombTerm.compile_lam, CombTerm.eval_app, CombTerm.eval_val,
      CombTerm.eval_here]
    rw [← M.ofNat_toNat (M.app R₀ h), ← M.evalNat1_def, M.evalNat1_opMod2 hC hA hQF, M.toNat_ofNat]
  have hR_le (h : M.carrier (.base ⇒ .base)) : M.evalApp2 R h ≤ 1 := by
    rw [hR_ev]
    exact ExpArith.lt_add_one_iff.mp
      (by simpa only [one_add_one_eq_two] using
        ExpArith.modM_lt hI0 (a := M.evalApp2 R₀ h) ExpArith.two_pos)
  have hR_min : IsLLPOminRealizer M R := fun h n t htn hht hlt ↦ by
    rw [hR_ev, modM_two_idem hI0, hR₀ h n t htn hht hlt]
  let fOne : M.carrier (.base ⇒ .base) := (CombTerm.lam hC (.val (M.ofNat 1))).compile
  have hfOne_ev (m : M.natCarrier) : M.evalNat1 fOne m = 1 := by simp [fOne, M.evalNat1_def]
  set rf := M.evalApp2 R fOne
  have hrf_le : rf ≤ 1 := hR_le fOne
  let gOp : M.carrier (.base ⇒ .base ⇒ .base) :=
    (CombTerm.lam hC <| CombTerm.lam hC <|
      .app (.app (.val (M.opLeInd hA)) (.app (.app (.val (M.opAdd hA)) .here) (.val (M.ofNat 1))))
        (.app (.app (.val (M.opAdd hA)) (.val (M.ofNat (1 + rf))))
          (.app (.app (.val (M.opMul hA)) (.val (M.ofNat 2))) CombTerm.v1))).compile
  have hg_ev (n m : M.natCarrier) :
      M.evalNat1 (M.app gOp (M.ofNat n)) m ≤ 1 ∧
        (M.evalNat1 (M.app gOp (M.ofNat n)) m = 1 ↔ m < 1 + rf + 2 * n) := by
    simp only [gOp, M.evalNat1_def, CombTerm.compile_lam2, CombTerm.eval_app, CombTerm.eval_val,
      CombTerm.eval_here, CombTerm.eval_v1, M.app_opAdd, M.app_opMul]
    exact ⟨M.eval_opLeInd_le hA _ _,
      (M.eval_opLeInd_eq_one_iff hA _ _).trans ExpArith.add_one_le_iff⟩
  have hg_zero_iff (n m : M.natCarrier) :
      M.evalNat1 (M.app gOp (M.ofNat n)) m = 0 ↔ 1 + rf + 2 * n ≤ m := by
    have ⟨hle, h1⟩ := hg_ev n m
    exact ⟨fun h0 ↦ not_lt.mp fun hlt ↦ zero_ne_one (h0.symm.trans (h1.mpr hlt)),
      fun hge ↦ eq_zero_of_le_one_of_ne_one hle (mt h1.mp (not_lt.mpr hge))⟩
  have hR_gn_ne (n : M.natCarrier) : M.evalApp2 R (M.app gOp (M.ofNat n)) ≠ rf := by
    set m₀ := 1 + rf + 2 * n
    have hpar := hR_min (M.app gOp (M.ofNat n)) m₀ m₀ le_rfl ((hg_zero_iff n m₀).mpr le_rfl)
      (fun s hs h0 ↦ not_le_of_gt hs ((hg_zero_iff n s).mp h0))
    rw [modM_two_of_le_one (hR_le _)] at hpar
    rcases ExpArith.eq_zero_or_one_of_lt_two
      (lt_of_le_of_lt hrf_le (by rw [← one_add_one_eq_two]; exact ExpArith.lt_add_one 1)) with
      hrf0 | hrf1
    · have hm₀_eq : m₀ = 2 * n + 1 := by simp [m₀, hrf0, add_comm]
      have h12 : (1 : M.natCarrier) < 2 := by
        rw [← one_add_one_eq_two]; exact ExpArith.lt_add_one 1
      rw [hm₀_eq, (ExpArith.divM_eq_and_modM_eq (q := n) (r := 1) rfl h12).2] at hpar
      rw [hpar, hrf0]; exact one_ne_zero
    · have hm₀_eq : m₀ = 2 * (n + 1) + 0 := by
        dsimp only [m₀]; rw [hrf1, one_add_one_eq_two]; ring
      rw [hm₀_eq, (ExpArith.divM_eq_and_modM_eq (q := n + 1) (r := 0) rfl ExpArith.two_pos).2]
        at hpar
      rw [hpar, hrf1]; exact zero_ne_one
  let J : M.carrier ((.base ⇒ .base) ⇒ (.base ⇒ .base)) :=
    (CombTerm.lam hC <| CombTerm.lam hC <|
      .app (.app (.app (.val (M.opIte01 hC hA))
        (.app (.app (.val (M.opBddEx hC hA)) CombTerm.v1) .here))
        (.app (.app (.val gOp) (.app (.app (.val (M.opBddMin hC hA)) CombTerm.v1) .here)) .here))
        (.val (M.ofNat 1))).compile
  have hJ_ev (h : M.carrier (.base ⇒ .base)) (j : M.natCarrier) :
      M.evalNat1 (M.app J h) j =
        if ∃ t ≤ j, M.evalNat1 h t = 0 then
          M.evalNat1 (M.app gOp (M.ofNat
            (M.toNat (M.app (M.app (M.opBddMin hC hA) h) (M.ofNat j))))) j
        else 1 := by
    conv_lhs =>
      rw [M.evalNat1_def]
      simp only [J, CombTerm.compile_lam2, CombTerm.eval_app, CombTerm.eval_val,
        CombTerm.eval_here, CombTerm.eval_v1]
    set exFlag := M.toNat (M.app (M.app (M.opBddEx hC hA) h) (M.ofNat j))
    set minIdx := M.toNat (M.app (M.app (M.opBddMin hC hA) h) (M.ofNat j))
    rw [show M.app (M.app (M.opBddEx hC hA) h) (M.ofNat j) = M.ofNat exFlag from
        (M.ofNat_toNat _).symm,
      show M.app (M.app (M.opBddMin hC hA) h) (M.ofNat j) = M.ofNat minIdx from
        (M.ofNat_toNat _).symm,
      ← M.ofNat_toNat (M.app (M.app gOp (M.ofNat minIdx)) (M.ofNat j))]
    by_cases hex : ∃ t ≤ j, M.evalNat1 h t = 0
    · have hex1 : exFlag = 1 := (M.toNat_app_opBddEx_eq_one_iff hC hA hQF h j).mpr hex
      rw [hex1, M.toNat_app_opIte01_of_ne_zero hC hA one_ne_zero, ← M.evalNat1_def,
        ite_eq_left_iff.mpr fun hc ↦ (hc hex).elim]
    · have hex0 : exFlag = 0 :=
        (M.toNat_app_opBddEx_eq_zero_iff hC hA hQF h j).mpr (by push Not at hex; exact hex)
      rw [hex0, M.toNat_app_opIte01_zero hC hA, ite_eq_right_iff.mpr fun hc ↦ (hex hc).elim]
  let E : M.carrier ((.base ⇒ .base) ⇒ .base) :=
    (CombTerm.lam hC <|
      .app (.app (.val (M.opSub hC hA)) (.val (M.ofNat 1)))
        (.app (.app (.val (M.opAdd hA))
          (.app (.app (.val (M.opSub hC hA)) (.app (.val R) (.app (.val J) .here)))
            (.val (M.ofNat rf))))
          (.app (.app (.val (M.opSub hC hA)) (.val (M.ofNat rf)))
            (.app (.val R) (.app (.val J) .here))))).compile
  have hE_ev (h : M.carrier (.base ⇒ .base)) :
      M.evalApp2 E h =
        ExpArith.subM 1 (ExpArith.subM (M.evalApp2 R (M.app J h)) rf +
          ExpArith.subM rf (M.evalApp2 R (M.app J h))) := by
    simp only [E, M.evalApp2_def, CombTerm.compile_lam, CombTerm.eval_app, CombTerm.eval_val,
      CombTerm.eval_here]
    rw [← M.ofNat_toNat (M.app R (M.app J h)),
      ← M.ofNat_toNat (M.app (M.app (M.opSub hC hA) _) (M.ofNat rf)),
      ← M.ofNat_toNat (M.app (M.app (M.opSub hC hA) (M.ofNat rf)) _),
      M.toNat_app_opSub_eq_subM hC hA hQF, M.toNat_app_opSub_eq_subM hC hA hQF, M.app_opAdd,
      M.toNat_app_opSub_eq_subM hC hA hQF, M.toNat_ofNat]
  refine ⟨E, fun h ↦ by rw [hE_ev]; exact ExpArith.subM_le 1 _, fun h ↦ ?_⟩
  rw [hE_ev]
  by_cases hex : ∃ x : M.natCarrier, M.evalNat1 h x = 0
  · obtain ⟨x₀, hx₀⟩ := hex
    obtain ⟨_, hmin_i, hiff_i, _⟩ := M.opBddMin_spec hC hA hQF h x₀
    set i := M.toNat (M.app (M.app (M.opBddMin hC hA) h) (M.ofNat x₀))
    have hhi : M.evalNat1 h i = 0 := hiff_i.mpr ⟨x₀, le_rfl, hx₀⟩
    have hJh_eq : M.app J h = M.app gOp (M.ofNat i) := M.ext_evalNat1 fun j ↦ by
      rw [hJ_ev]
      rcases lt_or_ge j i with hji | hij
      · have hno : ¬ ∃ t ≤ j, M.evalNat1 h t = 0 := fun ⟨t, htj, hht⟩ ↦
          hmin_i t (lt_of_le_of_lt htj hji) hht
        rw [ite_eq_right_iff.mpr fun hc ↦ (hno hc).elim]
        exact ((hg_ev i j).2.mpr (lt_of_lt_of_le hji (calc
          i ≤ i + i := le_self_add
          _ = 2 * i := (two_mul i).symm
          _ ≤ 1 + rf + 2 * i := le_add_self))).symm
      · have hex_j : ∃ t ≤ j, M.evalNat1 h t = 0 := ⟨i, hij, hhi⟩
        rw [ite_eq_left_iff.mpr fun hc ↦ (hc hex_j).elim]
        obtain ⟨_, hlt_j, hiff_j, _⟩ := M.opBddMin_spec hC hA hQF h j
        set m_j := M.toNat (M.app (M.app (M.opBddMin hC hA) h) (M.ofNat j))
        have hm_eq : m_j = i := by
          rcases lt_trichotomy m_j i with hlt | heq | hgt
          · exact (hmin_i m_j hlt (hiff_j.mpr hex_j)).elim
          · exact heq
          · exact (hlt_j i hgt hhi).elim
        rw [hm_eq]
    rw [hJh_eq]
    have hne : M.evalApp2 R (M.app gOp (M.ofNat i)) ≠ rf := hR_gn_ne i
    have hzero : ExpArith.subM 1
        (ExpArith.subM (M.evalApp2 R (M.app gOp (M.ofNat i))) rf +
          ExpArith.subM rf (M.evalApp2 R (M.app gOp (M.ofNat i)))) = 0 := by
      rcases ExpArith.eq_zero_or_one_of_lt_two
        (lt_of_le_of_lt (hR_le _) (by rw [← one_add_one_eq_two]; exact ExpArith.lt_add_one 1)) with
        ha0 | ha1 <;>
      rcases ExpArith.eq_zero_or_one_of_lt_two
        (lt_of_le_of_lt hrf_le (by rw [← one_add_one_eq_two]; exact ExpArith.lt_add_one 1)) with
        hb0 | hb1
      · exact absurd (ha0.trans hb0.symm) hne
      · rw [ha0, hb1, ExpArith.subM_eq_zero_of_le zero_le, ExpArith.subM_zero, zero_add,
          ExpArith.subM_self]
      · rw [ha1, hb0, ExpArith.subM_zero, ExpArith.subM_eq_zero_of_le zero_le, add_zero,
          ExpArith.subM_self]
      · exact absurd (ha1.trans hb1.symm) hne
    exact ⟨fun _ ↦ ⟨x₀, hx₀⟩, fun _ ↦ hzero⟩
  · have hJh_eq : M.app J h = fOne := M.ext_evalNat1 fun j ↦ by
      rw [hJ_ev, hfOne_ev]
      exact ite_eq_right_iff.mpr fun ⟨t, _, hht⟩ ↦ (hex ⟨t, hht⟩).elim
    rw [hJh_eq, show M.evalApp2 R fOne = rf from rfl, ExpArith.subM_self, add_zero,
      ExpArith.subM_zero]
    exact ⟨fun h10 ↦ absurd h10 one_ne_zero, fun h0 ↦ (hex h0).elim⟩

/-- Over $\mathsf{RCA}_0^\omega$, Kleene's $(\exists^2)$ is equivalent to $(\mathsf{LLPO})$. -/
theorem modelsExists2_iff_modelsLLPO {M : TypeStructure} (hRCA : M.IsRCA0Omega) :
    M.ModelsExists2 ↔ ModelsLLPO M := by
  refine ⟨fun hE2 ↦ ?_, modelsExists2_of_modelsLLPO hRCA⟩
  obtain ⟨hC, hA, hQF, _, _⟩ := M.isRCA0Omega_iff.mp hRCA
  have hI0 : ModelsISigma 0 M.natCarrier M.omegaModel := hRCA.modelsRCA0.1.1
  obtain ⟨μ, hμ⟩ := (modelsExists2_iff_modelsMu hRCA).mp hE2
  let Rmin : M.carrier ((.base ⇒ .base) ⇒ .base) :=
    (CombTerm.lam hC (.app (.val (M.opMod2 hC hA)) (.app (.val μ) .here))).compile
  refine (modelsLLPO_iff_modelsLLPOmin hRCA).mpr ⟨Rmin, fun f n t _ hft hmin ↦ ?_⟩
  obtain ⟨hfμ, hμ_min⟩ := hμ f ⟨t, hft⟩
  have hμ_eq : M.evalApp2 μ f = t := by
    rcases lt_trichotomy (M.evalApp2 μ f) t with hlt | heq | hgt
    · exact (hmin _ hlt hfμ).elim
    · exact heq
    · exact (hμ_min t hgt hft).elim
  simp only [Rmin, M.evalApp2_def, CombTerm.compile_lam, CombTerm.eval_app, CombTerm.eval_val,
    CombTerm.eval_here]
  rw [← M.ofNat_toNat (M.app μ f), ← M.evalNat1_def, M.evalNat1_opMod2 hC hA hQF,
    ← M.evalApp2_def, hμ_eq, modM_two_idem hI0]

/-- Over $\mathsf{RCA}_0^\omega$, $\mathsf{LLPOmin}$ is formally strongly Weihrauch reducible to
$\mathsf{LPO}$. -/
theorem llpoMin_strongWeihrauchLe_lpo {M : TypeStructure} (hRCA : M.IsRCA0Omega) :
    FormalStrongWeihrauchLe (llpoMinFormalProblem M) (lpoFormalProblem M) := by
  obtain ⟨hC, hA, hQF, _, _⟩ := M.isRCA0Omega_iff.mp hRCA
  have hI0 : ModelsISigma 0 M.natCarrier M.omegaModel := hRCA.modelsRCA0.1.1
  let φ : M.carrier ((.base ⇒ .base) ⇒ (.base ⇒ .base)) :=
    (CombTerm.lam hC <| CombTerm.lam hC <|
      .app (.val (M.opNot01 hC hA))
        (.app (.app (.val (M.opAnd01 hC hA))
          (.app (.app (.val (M.opBddEx hC hA)) CombTerm.v1) .here))
          (.app (.val (M.opNot01 hC hA))
            (.app (.val (M.opMod2 hC hA))
              (.app (.app (.val (M.opBddMin hC hA)) CombTerm.v1) .here))))).compile
  have hφ_zero_iff (h : M.carrier (.base ⇒ .base)) (m : M.natCarrier) :
      M.evalNat1 (M.app φ h) m = 0 ↔
        (∃ t ≤ m, M.evalNat1 h t = 0) ∧
          ExpArith.modM (M.toNat (M.app (M.app (M.opBddMin hC hA) h) (M.ofNat m))) 2 = 0 := by
    conv_lhs =>
      rw [M.evalNat1_def]
      simp only [φ, CombTerm.compile_lam2, CombTerm.eval_app, CombTerm.eval_val,
        CombTerm.eval_here, CombTerm.eval_v1]
    set exF := M.toNat (M.app (M.app (M.opBddEx hC hA) h) (M.ofNat m))
    set minI := M.toNat (M.app (M.app (M.opBddMin hC hA) h) (M.ofNat m))
    rw [show M.app (M.app (M.opBddEx hC hA) h) (M.ofNat m) = M.ofNat exF from
        (M.ofNat_toNat _).symm,
      show M.app (M.app (M.opBddMin hC hA) h) (M.ofNat m) = M.ofNat minI from
        (M.ofNat_toNat _).symm,
      ← M.ofNat_toNat (M.app (M.opMod2 hC hA) (M.ofNat minI)),
      ← M.evalNat1_def, M.evalNat1_opMod2 hC hA hQF]
    set evF := M.toNat (M.app (M.opNot01 hC hA) (M.ofNat (ExpArith.modM minI 2)))
    rw [show M.app (M.opNot01 hC hA) (M.ofNat (ExpArith.modM minI 2)) = M.ofNat evF from
        (M.ofNat_toNat _).symm,
      ← M.ofNat_toNat (M.app (M.app (M.opAnd01 hC hA) (M.ofNat exF)) (M.ofNat evF)),
      ← M.evalNat1_def, M.evalNat1_opNot01_eq_zero_iff hC hA,
      ne_zero_iff_eq_one (M.toNat_app_opAnd01_le hC hA exF evF), M.toNat_app_opAnd01_eq_one_iff]
    refine and_congr ?_ ?_
    · rw [ne_eq, show exF = _ from rfl, M.toNat_app_opBddEx_eq_zero_iff hC hA hQF]; push Not; rfl
    · rw [ne_eq, show evF = M.evalNat1 (M.opNot01 hC hA) _ from rfl,
        M.evalNat1_opNot01_eq_zero_iff hC hA, not_not]
  refine ⟨φ, M.combI hC .base, fun R hR h _ n t _ hht hmin ↦ ?_⟩
  rw [M.app_combI]
  have hR' : M.IsKleeneExists2On R := isRealizer_lpoFormalProblem_iff.mp hR
  have hmin_eq : ∀ m : M.natCarrier, t ≤ m →
      M.toNat (M.app (M.app (M.opBddMin hC hA) h) (M.ofNat m)) = t := fun m htm ↦ by
    obtain ⟨_, hlt_m, hiff_m, _⟩ := M.opBddMin_spec hC hA hQF h m
    set b := M.toNat (M.app (M.app (M.opBddMin hC hA) h) (M.ofNat m))
    rcases lt_trichotomy b t with hlt | heq | hgt
    · exact (hmin b hlt (hiff_m.mpr ⟨t, htm, hht⟩)).elim
    · exact heq
    · exact (hlt_m t hgt hht).elim
  obtain ⟨q, r, hqr, hr2⟩ := ExpArith.exists_div_mod_of_isigma0 hI0 (a := t) ExpArith.two_pos
  have hmod_t : ExpArith.modM t 2 = r := (ExpArith.divM_eq_and_modM_eq hqr hr2).2
  rcases ExpArith.eq_zero_or_one_of_lt_two hr2 with rfl | rfl
  · have hφt : M.evalNat1 (M.app φ h) t = 0 :=
      (hφ_zero_iff h t).mpr ⟨⟨t, le_rfl, hht⟩, by rw [hmin_eq t le_rfl, hmod_t]⟩
    have hR0 : M.toNat (M.app R (M.app φ h)) = 0 := by
      rw [← M.evalApp2_def]; exact (hR'.2 (M.app φ h)).mpr ⟨t, hφt⟩
    rw [hR0, modM_two_of_le_one zero_le, hmod_t]
  · have hno : ¬ ∃ m : M.natCarrier, M.evalNat1 (M.app φ h) m = 0 := by
      rintro ⟨m, hφm⟩
      obtain ⟨⟨u, hum, hhu⟩, hmod0⟩ := (hφ_zero_iff h m).mp hφm
      rw [hmin_eq m (le_trans (not_lt.mp fun hut ↦ hmin u hut hhu) hum), hmod_t] at hmod0
      exact one_ne_zero hmod0
    have hR1 : M.toNat (M.app R (M.app φ h)) = 1 :=
      eq_one_of_le_one_of_ne_zero (hR'.1 (M.app φ h))
        (by rw [← M.evalApp2_def]; exact mt (hR'.2 (M.app φ h)).mp hno)
    rw [hR1, modM_two_of_le_one le_rfl, hmod_t]

/-- Over $\mathsf{RCA}_0^\omega$, $\mathsf{LLPO}$ is formally strongly Weihrauch reducible to
$\mathsf{LPO}$. -/
theorem llpo_strongWeihrauchLe_lpo {M : TypeStructure} (hRCA : M.IsRCA0Omega) :
    FormalStrongWeihrauchLe (llpoFormalProblem M) (lpoFormalProblem M) :=
  (llpo_strongWeihrauchLe_llpoMin hRCA).trans hRCA.1 (llpoMin_strongWeihrauchLe_lpo hRCA)

end LLPOImpliesExists2

section Exists2EquivWKL

private theorem lt_exp2_iff_le_subM_one {M₀ : Type*} [ExpArith M₀] (m d : M₀) :
    d < ExpArith.exp2 m ↔ d ≤ ExpArith.subM (ExpArith.exp2 m) 1 := by
  have h1 : (1 : M₀) ≤ ExpArith.exp2 m := one_le_of_ne_zero (ExpArith.exp2_pos m).ne'
  conv_lhs => rw [← ExpArith.subM_add_cancel h1]
  exact ExpArith.lt_add_one_iff

private theorem seqAt_subM_exp2_one {M₀ : Type*} [ExpArith M₀] {L i : M₀} (hi : i < L) :
    ExpArith.seqAt 1 (ExpArith.subM (ExpArith.exp2 L) 1) i = 1 := by
  obtain ⟨d, hd⟩ := exists_add_of_le (ExpArith.add_one_le_iff.mpr hi)
  obtain ⟨q, hq⟩ := exists_add_of_le (one_le_of_ne_zero (ExpArith.exp2_pos d).ne')
  have h1i : (1 : M₀) ≤ ExpArith.exp2 i := one_le_of_ne_zero (ExpArith.exp2_pos i).ne'
  have h1L : (1 : M₀) ≤ ExpArith.exp2 L := one_le_of_ne_zero (ExpArith.exp2_pos L).ne'
  have hexpL : ExpArith.exp2 L = ExpArith.exp2 i * (2 * q + 2) := by
    rw [hd, ExpArith.exp2_add, ExpArith.exp2_succ, hq]
    have h2 : ExpArith.exp2 i + ExpArith.exp2 i = 2 * ExpArith.exp2 i := (two_mul _).symm
    rw [h2]; ring
  have hdiv_eq : ExpArith.subM (ExpArith.exp2 L) 1 =
      ExpArith.exp2 i * (2 * q + 1) + ExpArith.subM (ExpArith.exp2 i) 1 := by
    have hadd : ExpArith.subM (ExpArith.exp2 L) 1 + 1 =
        (ExpArith.exp2 i * (2 * q + 1) + ExpArith.subM (ExpArith.exp2 i) 1) + 1 := by
      rw [ExpArith.subM_add_cancel h1L, add_assoc, ExpArith.subM_add_cancel h1i, hexpL]; ring
    exact ExpArith.add_right_cancel' hadd
  have hrem_lt : ExpArith.subM (ExpArith.exp2 i) 1 < ExpArith.exp2 i := by
    conv_rhs => rw [← ExpArith.subM_add_cancel h1i]
    exact ExpArith.lt_add_one _
  have h12 : (1 : M₀) < 2 := by rw [← one_add_one_eq_two]; exact ExpArith.lt_add_one 1
  rw [ExpArith.seqAt_def, one_mul, ExpArith.exp2_one,
    (ExpArith.divM_eq_and_modM_eq hdiv_eq hrem_lt).1,
    (ExpArith.divM_eq_and_modM_eq (q := q) (r := 1) rfl h12).2]

private theorem seqAt_subM_exp2_two {M₀ : Type*} [ExpArith M₀] (n : M₀) :
    let L := n + 1
    let c := ExpArith.subM (ExpArith.exp2 L) 2
    c < ExpArith.exp2 L ∧ ExpArith.seqAt 1 c 0 = 0 ∧
      ∀ i : M₀, 1 ≤ i → i < L → ExpArith.seqAt 1 c i = 1 := by
  intro L c
  have h1n : (1 : M₀) ≤ ExpArith.exp2 n := one_le_of_ne_zero (ExpArith.exp2_pos n).ne'
  have h2L : (2 : M₀) ≤ ExpArith.exp2 L := calc
    (2 : M₀) = 2 * 1 := (mul_one 2).symm
    _ ≤ 2 * ExpArith.exp2 n := mul_le_mul_of_nonneg_left h1n zero_le
    _ = ExpArith.exp2 L := by rw [show L = n + 1 from rfl, ExpArith.exp2_succ, two_mul]
  have hc_lt : c < ExpArith.exp2 L := by
    conv_rhs => rw [← ExpArith.subM_add_cancel h2L]
    exact lt_add_of_pos_right _ (ExpArith.two_pos (M := M₀))
  refine ⟨hc_lt, ?_, fun i hi1 hiL ↦ ?_⟩
  · obtain ⟨r, hr⟩ := exists_add_of_le h1n
    have hc_eq : c = 2 * r + 0 := by
      have hadd : c + 2 = (2 * r + 0) + 2 := by
        rw [show c = _ from rfl, ExpArith.subM_add_cancel h2L,
          show L = n + 1 from rfl, ExpArith.exp2_succ, hr, two_mul]; ring
      exact ExpArith.add_right_cancel' hadd
    rw [ExpArith.seqAt_def, mul_zero, ExpArith.exp2_zero, ExpArith.exp2_one,
      (ExpArith.divM_eq_and_modM_eq (q := c) (r := 0) (by simp) zero_lt_one).1,
      (ExpArith.divM_eq_and_modM_eq hc_eq ExpArith.two_pos).2]
  · obtain ⟨j, hj⟩ := exists_add_of_le hi1
    have h2i : (2 : M₀) ≤ ExpArith.exp2 i := by
      rw [hj, add_comm 1 j, ExpArith.exp2_succ, ← two_mul]
      calc (2 : M₀) = 2 * 1 := (mul_one 2).symm
        _ ≤ 2 * ExpArith.exp2 j := mul_le_mul_of_nonneg_left
          (one_le_of_ne_zero (ExpArith.exp2_pos j).ne') zero_le
    obtain ⟨d, hd⟩ := exists_add_of_le (ExpArith.add_one_le_iff.mpr hiL)
    obtain ⟨q, hq⟩ := exists_add_of_le (one_le_of_ne_zero (ExpArith.exp2_pos d).ne')
    have hexpL : ExpArith.exp2 L = ExpArith.exp2 i * (2 * q + 2) := by
      rw [hd, ExpArith.exp2_add, ExpArith.exp2_succ, hq]
      have h2 : ExpArith.exp2 i + ExpArith.exp2 i = 2 * ExpArith.exp2 i := (two_mul _).symm
      rw [h2]; ring
    have hdiv_eq : c = ExpArith.exp2 i * (2 * q + 1) + ExpArith.subM (ExpArith.exp2 i) 2 := by
      have hadd : c + 2 =
          (ExpArith.exp2 i * (2 * q + 1) + ExpArith.subM (ExpArith.exp2 i) 2) + 2 := by
        rw [show c = _ from rfl, ExpArith.subM_add_cancel h2L, add_assoc,
          ExpArith.subM_add_cancel h2i, hexpL]; ring
      exact ExpArith.add_right_cancel' hadd
    have hrem_lt : ExpArith.subM (ExpArith.exp2 i) 2 < ExpArith.exp2 i := by
      conv_rhs => rw [← ExpArith.subM_add_cancel h2i]
      exact lt_add_of_pos_right _ (ExpArith.two_pos (M := M₀))
    have h12 : (1 : M₀) < 2 := by rw [← one_add_one_eq_two]; exact ExpArith.lt_add_one 1
    rw [ExpArith.seqAt_def, one_mul, ExpArith.exp2_one,
      (ExpArith.divM_eq_and_modM_eq hdiv_eq hrem_lt).1,
      (ExpArith.divM_eq_and_modM_eq (q := q) (r := 1) rfl h12).2]

/-- Over $\mathsf{RCA}_0^\omega$, Kleene's $(\exists^2)$ implies uniform Weak König's Lemma
$(\mathsf{WKL})$ by primitive recursion along extendable binary prefixes. -/
theorem modelsWKL_of_modelsExists2 {M : TypeStructure} (hRCA : M.IsRCA0Omega)
    (hE2 : M.ModelsExists2) : M.ModelsWKL := by
  obtain ⟨hC, hA, hQF, _, _⟩ := M.isRCA0Omega_iff.mp hRCA
  have hI0 : ModelsISigma 0 M.natCarrier M.omegaModel := hRCA.modelsRCA0.1.1
  obtain ⟨E, hE_le, hE_zero⟩ := hE2
  let goodD : M.carrier ((.base ⇒ .base) ⇒ .base ⇒ .base ⇒ .base ⇒ .base ⇒ .base) :=
    (CombTerm.lam hC <| CombTerm.lam hC <| CombTerm.lam hC <| CombTerm.lam hC <| CombTerm.lam hC <|
      .app (.val (M.opNot01 hC hA))
        (.app (.app (.val (M.opAnd01 hC hA))
          (.app (.app (.val (M.opEqInd hA))
            (.app (.app (.app (.val (M.opSeqPrefix hC hA)) (.val (M.ofNat 1))) .here)
              CombTerm.v3)) CombTerm.v2))
          (.app (.app (.val (M.opEqInd hA))
            (.app CombTerm.v4 (.app (.app (.val (M.opMPair hC hA))
              (.app (.app (.val (M.opAdd hA)) CombTerm.v3) CombTerm.v1)) .here)))
            (.val (M.ofNat 1))))).compile
  have hgoodD_zero (T : M.carrier (.base ⇒ .base)) (n c k d : M.natCarrier) :
      M.evalNat1 (M.app (M.app (M.app (M.app goodD T) (M.ofNat n)) (M.ofNat c)) (M.ofNat k)) d =
        0 ↔
      ExpArith.seqPrefix 1 d n = c ∧ M.evalNat1 T (ExpArith.mPair (n + k) d) = 1 := by
    conv_lhs =>
      rw [M.evalNat1_def]
      simp only [goodD, CombTerm.compile_lam3, CombTerm.eval_lam, CombTerm.eval_app,
        CombTerm.eval_val, CombTerm.eval_here, CombTerm.eval_v1, CombTerm.eval_v2,
        CombTerm.eval_v3, CombTerm.eval_v4, M.app_opAdd]
    rw [← M.ofNat_toNat (M.app (M.app (M.app (M.opSeqPrefix hC hA) _) _) _),
      M.toNat_app_opSeqPrefix hC hA hQF hI0,
      ← M.ofNat_toNat (M.app (M.app (M.opMPair hC hA) _) _),
      M.toNat_app_opMPair hC hA hQF,
      ← M.ofNat_toNat (M.app T _), ← M.evalNat1_def]
    set a := M.toNat (M.app (M.app (M.opEqInd hA) (M.ofNat (ExpArith.seqPrefix 1 d n)))
      (M.ofNat c))
    set b := M.toNat (M.app (M.app (M.opEqInd hA)
      (M.ofNat (M.evalNat1 T (ExpArith.mPair (n + k) d)))) (M.ofNat 1))
    rw [show M.app (M.app (M.opEqInd hA) (M.ofNat (ExpArith.seqPrefix 1 d n))) (M.ofNat c) =
        M.ofNat a from (M.ofNat_toNat _).symm,
      show M.app (M.app (M.opEqInd hA) (M.ofNat (M.evalNat1 T (ExpArith.mPair (n + k) d))))
        (M.ofNat 1) = M.ofNat b from (M.ofNat_toNat _).symm,
      ← M.ofNat_toNat (M.app (M.app (M.opAnd01 hC hA) (M.ofNat a)) (M.ofNat b)),
      ← M.evalNat1_def, M.evalNat1_opNot01_eq_zero_iff hC hA,
      ne_zero_iff_eq_one (M.toNat_app_opAnd01_le hC hA a b), M.toNat_app_opAnd01_eq_one_iff]
    rw [ne_eq, show a = _ from rfl, M.eval_opEqInd_eq_zero_iff hA, not_not,
      ne_eq, show b = _ from rfl, M.eval_opEqInd_eq_zero_iff hA, not_not]
  let extInd : M.carrier ((.base ⇒ .base) ⇒ .base ⇒ .base ⇒ .base) :=
    (CombTerm.lam hC <| CombTerm.lam hC <| CombTerm.lam hC <|
      .app (.val E) (CombTerm.lam hC <|
        .app (.app (.val (M.opBddEx hC hA))
          (.app (.app (.app (.app (.val goodD) CombTerm.v3) CombTerm.v2) CombTerm.v1) .here))
          (.app (.app (.val (M.opSub hC hA))
            (.app (.val (M.opExp2 hA)) (.app (.app (.val (M.opAdd hA)) CombTerm.v2) .here)))
            (.val (M.ofNat 1))))).compile
  let InfExt (T : M.carrier (.base ⇒ .base)) (n c : M.natCarrier) : Prop :=
    ∀ k : M.natCarrier, ∃ d < ExpArith.exp2 (n + k),
      ExpArith.seqPrefix 1 d n = c ∧ M.evalNat1 T (ExpArith.mPair (n + k) d) = 1
  have hextInd_spec (T : M.carrier (.base ⇒ .base)) (n c : M.natCarrier) :
      M.toNat (M.app (M.app (M.app extInd T) (M.ofNat n)) (M.ofNat c)) ≤ 1 ∧
        (M.toNat (M.app (M.app (M.app extInd T) (M.ofNat n)) (M.ofNat c)) = 1 ↔ InfExt T n c) := by
    let hSeq : M.carrier (.base ⇒ .base) :=
      (CombTerm.lam hC <|
        .app (.app (.val (M.opBddEx hC hA))
          (.app (.app (.app (.app (.val goodD) (.val T)) (.val (M.ofNat n))) (.val (M.ofNat c)))
            .here))
          (.app (.app (.val (M.opSub hC hA))
            (.app (.val (M.opExp2 hA)) (.app (.app (.val (M.opAdd hA)) (.val (M.ofNat n))) .here)))
            (.val (M.ofNat 1)))).compile
    have happ_eq : M.app (M.app (M.app extInd T) (M.ofNat n)) (M.ofNat c) = M.app E hSeq := by
      simp only [extInd, CombTerm.compile_lam3, CombTerm.eval_app, CombTerm.eval_val]
      congr 1; refine M.ext_app fun k ↦ ?_
      simp only [hSeq, CombTerm.compile_lam, CombTerm.eval_lam, CombTerm.eval_app,
        CombTerm.eval_val, CombTerm.eval_here, CombTerm.eval_v1, CombTerm.eval_v2, CombTerm.eval_v3]
    rw [happ_eq, ← M.evalApp2_def]
    refine ⟨hE_le hSeq, ?_⟩
    rw [← ne_zero_iff_eq_one (hE_le hSeq), ne_eq, hE_zero hSeq]; push Not
    refine forall_congr' fun k ↦ ?_
    simp only [hSeq, M.evalNat1_def, CombTerm.compile_lam, CombTerm.eval_app, CombTerm.eval_val,
      CombTerm.eval_here, M.app_opAdd, M.app_opExp2]
    rw [← M.ofNat_toNat (M.app (M.app (M.opSub hC hA) _) _),
      M.toNat_app_opSub_eq_subM hC hA hQF]
    have hex_le := M.toNat_app_opBddEx_le hC hA
      (M.app (M.app (M.app (M.app goodD T) (M.ofNat n)) (M.ofNat c)) (M.ofNat k))
      (ExpArith.subM (ExpArith.exp2 (n + k)) 1)
    rw [ne_zero_iff_eq_one hex_le, M.toNat_app_opBddEx_eq_one_iff hC hA hQF]
    exact exists_congr fun d ↦ and_congr (lt_exp2_iff_le_subM_one (n + k) d).symm
      (hgoodD_zero T n c k d)
  let seqOp : M.carrier ((.base ⇒ .base) ⇒ .base ⇒ .base) :=
    (CombTerm.lam hC <|
      .app (.app (.val (M.opNatRec0 hA)) (.val (M.ofNat 0)))
        (CombTerm.lam hC <| CombTerm.lam hC <|
          .app (.app (.app (.val (M.opIte01 hC hA))
            (.app (.app (.app (.val extInd) CombTerm.v2)
              (.app (.app (.val (M.opAdd hA)) CombTerm.v1) (.val (M.ofNat 1)))) .here)) .here)
            (.app (.app (.val (M.opAdd hA)) .here)
              (.app (.val (M.opExp2 hA)) CombTerm.v1)))).compile
  let wklOp : M.carrier ((.base ⇒ .base) ⇒ (.base ⇒ .base)) :=
    (CombTerm.lam hC <| CombTerm.lam hC <|
      .app (.val (M.opNot01 hC hA))
        (.app (.app (.app (.val extInd) CombTerm.v1)
          (.app (.app (.val (M.opAdd hA)) .here) (.val (M.ofNat 1))))
          (.app (.app (.val seqOp) CombTerm.v1) .here))).compile
  have hseq_zero (T : M.carrier (.base ⇒ .base)) : M.evalNat1 (M.app seqOp T) 0 = 0 := by
    simp only [seqOp, M.evalNat1_def, CombTerm.compile_lam, CombTerm.eval_app, CombTerm.eval_val,
      M.eval_opNatRec0_zero, M.toNat_ofNat]
  have hwkl_spec (T : M.carrier (.base ⇒ .base)) (n : M.natCarrier) :
      M.evalNat1 (M.app wklOp T) n ≤ 1 ∧
        (M.evalNat1 (M.app wklOp T) n = 0 ↔
          InfExt T (n + 1) (M.evalNat1 (M.app seqOp T) n)) := by
    set c := M.evalNat1 (M.app seqOp T) n
    have hw_eq : M.evalNat1 (M.app wklOp T) n =
        M.evalNat1 (M.opNot01 hC hA)
          (M.toNat (M.app (M.app (M.app extInd T) (M.ofNat (n + 1))) (M.ofNat c))) := by
      conv_lhs =>
        rw [M.evalNat1_def]
        simp only [wklOp, CombTerm.compile_lam2, CombTerm.eval_app, CombTerm.eval_val,
          CombTerm.eval_here, CombTerm.eval_v1, M.app_opAdd]
      rw [show M.app (M.app seqOp T) (M.ofNat n) = M.ofNat c from (M.ofNat_toNat _).symm,
        ← M.ofNat_toNat (M.app (M.app (M.app extInd T) (M.ofNat (n + 1))) (M.ofNat c)),
        ← M.evalNat1_def, M.toNat_ofNat]
    rw [hw_eq]
    refine ⟨M.evalNat1_opNot01_le hC hA _,
      (M.evalNat1_opNot01_eq_zero_iff hC hA _).trans ?_⟩
    rw [ne_zero_iff_eq_one (hextInd_spec T (n + 1) c).1]
    exact (hextInd_spec T (n + 1) c).2
  have hseq_succ (T : M.carrier (.base ⇒ .base)) (n : M.natCarrier) :
      M.evalNat1 (M.app seqOp T) (n + 1) =
        M.evalNat1 (M.app seqOp T) n + ExpArith.exp2 n * M.evalNat1 (M.app wklOp T) n := by
    let stepT : M.carrier (.base ⇒ .base ⇒ .base) :=
      (CombTerm.lam hC <| CombTerm.lam hC <|
        .app (.app (.app (.val (M.opIte01 hC hA))
          (.app (.app (.app (.val extInd) (.val T))
            (.app (.app (.val (M.opAdd hA)) CombTerm.v1) (.val (M.ofNat 1)))) .here)) .here)
          (.app (.app (.val (M.opAdd hA)) .here)
            (.app (.val (M.opExp2 hA)) CombTerm.v1))).compile
    have hrec_eq : M.app seqOp T = M.app (M.app (M.opNatRec0 hA) (M.ofNat 0)) stepT := by
      simp only [seqOp, CombTerm.compile_lam, CombTerm.eval_app, CombTerm.eval_val]
      congr 1; refine M.ext_app fun u ↦ M.ext_app fun v ↦ ?_
      simp only [stepT, CombTerm.compile_lam2, CombTerm.eval_lam, CombTerm.eval_app,
        CombTerm.eval_val, CombTerm.eval_here, CombTerm.eval_v1, CombTerm.eval_v2]
    have hprev : M.app (M.app (M.app (M.opNatRec0 hA) (M.ofNat 0)) stepT) (M.ofNat n) =
        M.ofNat (M.evalNat1 (M.app seqOp T) n) := by
      rw [← hrec_eq]; exact (M.ofNat_toNat _).symm
    conv_lhs =>
      rw [M.evalNat1_def, hrec_eq, M.eval_opNatRec0_succ, hprev]
      simp only [stepT, CombTerm.compile_lam2, CombTerm.eval_app, CombTerm.eval_val,
        CombTerm.eval_here, CombTerm.eval_v1, M.app_opAdd, M.app_opExp2]
    set c := M.evalNat1 (M.app seqOp T) n
    set flag := M.toNat (M.app (M.app (M.app extInd T) (M.ofNat (n + 1))) (M.ofNat c))
    rw [show M.app (M.app (M.app extInd T) (M.ofNat (n + 1))) (M.ofNat c) = M.ofNat flag from
      (M.ofNat_toNat _).symm]
    by_cases hinf : InfExt T (n + 1) c
    · have hf1 : flag = 1 := (hextInd_spec T (n + 1) c).2.mpr hinf
      rw [hf1, M.toNat_app_opIte01_of_ne_zero hC hA one_ne_zero, (hwkl_spec T n).2.mpr hinf,
        mul_zero, add_zero]
    · have hf0 : flag = 0 := eq_zero_of_le_one_of_ne_one
        (hextInd_spec T (n + 1) c).1 (mt (hextInd_spec T (n + 1) c).2.mp hinf)
      have hw1 : M.evalNat1 (M.app wklOp T) n = 1 :=
        eq_one_of_le_one_of_ne_zero (hwkl_spec T n).1 (mt (hwkl_spec T n).2.mp hinf)
      rw [hf0, M.toNat_app_opIte01_zero hC hA, hw1, mul_one]
  refine ⟨wklOp, fun T hT ↦ ⟨fun n ↦ (hwkl_spec T n).1, ?_⟩⟩
  have hinf_all : ∀ n : M.natCarrier, InfExt T n (M.evalNat1 (M.app seqOp T) n) := by
    let chkInf : M.carrier (.base ⇒ .base) :=
      (CombTerm.lam hC <| .app (.app (.app (.val extInd) (.val T)) .here)
        (.app (.val (M.app seqOp T)) .here)).compile
    have hchkInf (n : M.natCarrier) :
        M.evalNat1 chkInf n ≤ 1 ∧
          (M.evalNat1 chkInf n = 1 ↔ InfExt T n (M.evalNat1 (M.app seqOp T) n)) := by
      have hev : M.evalNat1 chkInf n =
          M.toNat (M.app (M.app (M.app extInd T) (M.ofNat n))
            (M.ofNat (M.evalNat1 (M.app seqOp T) n))) := by
        conv_lhs =>
          rw [M.evalNat1_def]
          simp only [chkInf, CombTerm.compile_lam, CombTerm.eval_app, CombTerm.eval_val,
            CombTerm.eval_here]
        rw [← M.ofNat_toNat (M.app (M.app seqOp T) (M.ofNat n)),
          ← M.evalNat1_def (f := M.app seqOp T)]
      rw [hev]; exact hextInd_spec T n (M.evalNat1 (M.app seqOp T) n)
    refine hQF.ind_bool hC hA chkInf (fun n ↦ (hchkInf n).1)
      (fun n ↦ InfExt T n (M.evalNat1 (M.app seqOp T) n)) (fun n ↦ (hchkInf n).2) ?_ ?_
    · rw [hseq_zero]; intro k; rw [zero_add]
      obtain ⟨d, hd, hTd⟩ := hT.2 k
      exact ⟨d, hd, ExpArith.seqPrefix_zero 1 d, hTd⟩
    · intro n ih
      set c := M.evalNat1 (M.app seqOp T) n
      by_cases h0 : InfExt T (n + 1) c
      · rw [hseq_succ, (hwkl_spec T n).2.mpr h0, mul_zero, add_zero]; exact h0
      · have hw1 : M.evalNat1 (M.app wklOp T) n = 1 :=
          eq_one_of_le_one_of_ne_zero (hwkl_spec T n).1 (mt (hwkl_spec T n).2.mp h0)
        rw [hseq_succ, hw1, mul_one]
        have hnot := h0; dsimp only [InfExt] at hnot; push Not at hnot
        obtain ⟨k₀, hk₀⟩ := hnot
        intro k
        let K := max k k₀
        obtain ⟨d, hd_lt, hpref_n, hTd⟩ := ih (1 + K)
        have hsum_eq : n + (1 + K) = n + 1 + K := by ring
        rw [hsum_eq] at hd_lt hTd
        obtain ⟨hbits_d, hpref_closed⟩ := hT.1 (n + 1 + K) d hd_lt hTd
        have hbit_n : ExpArith.seqAt 1 d n < 2 :=
          hbits_d n (lt_of_lt_of_le (ExpArith.lt_add_one n) le_self_add)
        have happ_pref : ExpArith.seqPrefix 1 d (n + 1) =
            c + ExpArith.exp2 n * ExpArith.seqAt 1 d n := by
          simpa only [one_mul, hpref_n] using ExpArith.seqPrefix_append hI0 1 d n
        rcases ExpArith.eq_zero_or_one_of_lt_two hbit_n with hb0 | hb1
        · exfalso
          rw [hb0, mul_zero, add_zero] at happ_pref
          have hk₀_le : n + 1 + k₀ ≤ n + 1 + K := add_le_add_right (le_max_right k k₀) (n + 1)
          exact hk₀ (ExpArith.seqPrefix 1 d (n + 1 + k₀))
            (by simpa only [one_mul] using ExpArith.seqPrefix_lt hI0 1 d (n + 1 + k₀))
            (by rw [ExpArith.seqPrefix_seqPrefix hI0 (le_self_add : n + 1 ≤ n + 1 + k₀),
              happ_pref])
            (hpref_closed (n + 1 + k₀) hk₀_le)
        · rw [hb1, mul_one] at happ_pref
          have hk_le : n + 1 + k ≤ n + 1 + K := add_le_add_right (le_max_left k k₀) (n + 1)
          refine ⟨ExpArith.seqPrefix 1 d (n + 1 + k),
            by simpa only [one_mul] using ExpArith.seqPrefix_lt hI0 1 d (n + 1 + k), ?_,
            hpref_closed (n + 1 + k) hk_le⟩
          rw [ExpArith.seqPrefix_seqPrefix hI0 (le_self_add : n + 1 ≤ n + 1 + k), happ_pref]
  have hseq_lt_and_mem (n : M.natCarrier) :
      M.evalNat1 (M.app seqOp T) n < ExpArith.exp2 n ∧
        M.evalNat1 T (ExpArith.mPair n (M.evalNat1 (M.app seqOp T) n)) = 1 := by
    obtain ⟨d, hd, hpref, hTd⟩ := hinf_all n 0
    rw [add_zero] at hd hTd
    have hdeq : d = M.evalNat1 (M.app seqOp T) n :=
      (ExpArith.seqPrefix_eq_self (K := 1) (c := d) (t := n) (by simpa using hd)).symm.trans hpref
    exact ⟨hdeq ▸ hd, hdeq ▸ hTd⟩
  have hbits_match (i n : M.natCarrier) :
      i < n → ExpArith.seqAt 1 (M.evalNat1 (M.app seqOp T) n) i = M.evalNat1 (M.app wklOp T) i := by
    let chkBit : M.carrier (.base ⇒ .base) :=
      (CombTerm.lam hC <|
        .app (.app (.val (M.opImp01 hC hA))
          (.app (.app (.val (M.opLeInd hA)) (.val (M.ofNat (i + 1)))) .here))
          (.app (.app (.val (M.opEqInd hA))
            (.app (.app (.app (.val (M.opSeqAt hC hA)) (.val (M.ofNat 1)))
              (.app (.val (M.app seqOp T)) .here)) (.val (M.ofNat i))))
            (.val (M.ofNat (M.evalNat1 (M.app wklOp T) i))))).compile
    have hchkBit (m : M.natCarrier) :
        M.evalNat1 chkBit m ≤ 1 ∧
          (M.evalNat1 chkBit m = 1 ↔
            (i < m → ExpArith.seqAt 1 (M.evalNat1 (M.app seqOp T) m) i =
              M.evalNat1 (M.app wklOp T) i)) := by
      set cm := M.evalNat1 (M.app seqOp T) m
      have hev : M.evalNat1 chkBit m =
          M.toNat (M.app (M.app (M.opImp01 hC hA)
            (M.ofNat (M.toNat (M.app (M.app (M.opLeInd hA) (M.ofNat (i + 1))) (M.ofNat m)))))
            (M.ofNat (M.toNat (M.app (M.app (M.opEqInd hA)
              (M.ofNat (ExpArith.seqAt 1 cm i)))
              (M.ofNat (M.evalNat1 (M.app wklOp T) i)))))) := by
        conv_lhs =>
          rw [M.evalNat1_def]
          simp only [chkBit, CombTerm.compile_lam, CombTerm.eval_app, CombTerm.eval_val,
            CombTerm.eval_here]
        rw [show M.app (M.app seqOp T) (M.ofNat m) = M.ofNat cm from (M.ofNat_toNat _).symm,
          ← M.ofNat_toNat (M.app (M.app (M.app (M.opSeqAt hC hA) _) _) _),
          M.toNat_app_opSeqAt hC hA hQF hI0,
          ← M.ofNat_toNat (M.app (M.app (M.opLeInd hA) _) _),
          ← M.ofNat_toNat (M.app (M.app (M.opEqInd hA) _) _)]
        simp only [M.toNat_ofNat]
      rw [hev]
      refine ⟨M.toNat_app_opImp01_le hC hA _ _,
        (M.toNat_app_opImp01_eq_one_iff hC hA _ _).trans ?_⟩
      rw [ne_eq, M.eval_opLeInd_eq_zero_iff hA, not_lt, ExpArith.add_one_le_iff,
        ne_eq, M.eval_opEqInd_eq_zero_iff hA, not_not]
    exact hQF.ind_bool hC hA chkBit (fun m ↦ (hchkBit m).1)
      (fun m ↦ i < m → ExpArith.seqAt 1 (M.evalNat1 (M.app seqOp T) m) i =
        M.evalNat1 (M.app wklOp T) i)
      (fun m ↦ (hchkBit m).2)
      (fun hi0 ↦ absurd hi0 (not_lt_of_ge zero_le))
      (fun m ih him ↦ by
        rw [hseq_succ]
        have hbit_lt : M.evalNat1 (M.app wklOp T) m < ExpArith.exp2 1 := by
          rw [ExpArith.exp2_one]
          exact lt_of_le_of_lt (hwkl_spec T m).1
            (by rw [← one_add_one_eq_two]; exact ExpArith.lt_add_one 1)
        have happ := ExpArith.seqAt_append hI0 (k := 1) (n := m)
          (code := M.evalNat1 (M.app seqOp T) m) (val := M.evalNat1 (M.app wklOp T) m)
          (by simpa only [one_mul] using (hseq_lt_and_mem m).1) hbit_lt
        simp only [one_mul] at happ
        rcases lt_or_eq_of_le (ExpArith.lt_add_one_iff.mp him) with hlt | rfl
        · exact (happ.2.2 i hlt).trans (ih hlt)
        · exact happ.2.1) n
  exact fun n ↦ ⟨M.evalNat1 (M.app seqOp T) n, (hseq_lt_and_mem n).1,
    fun i hi ↦ hbits_match i n hi, (hseq_lt_and_mem n).2⟩

/-- Over $\mathsf{RCA}_0^\omega$, uniform Weak König's Lemma $(\mathsf{WKL})$ implies Kleene's
$(\exists^2)$ via a two-branch coded binary tree realizing $(\mathsf{LLPOmin})$. -/
theorem modelsExists2_of_modelsWKL {M : TypeStructure} (hRCA : M.IsRCA0Omega)
    (hWKL : M.ModelsWKL) : M.ModelsExists2 := by
  obtain ⟨hC, hA, hQF, _, _⟩ := M.isRCA0Omega_iff.mp hRCA
  have hI0 : ModelsISigma 0 M.natCarrier M.omegaModel := hRCA.modelsRCA0.1.1
  obtain ⟨WKL, hWKL_spec⟩ := hWKL
  let onesTail : M.carrier (.base ⇒ .base ⇒ .base) :=
    (CombTerm.lam hC <| CombTerm.lam hC <|
      .app (.val (M.opNot01 hC hA))
        (.app (.app (.val (M.opImp01 hC hA))
          (.app (.app (.val (M.opLeInd hA)) (.val (M.ofNat 1))) .here))
          (.app (.app (.val (M.opEqInd hA))
            (.app (.app (.app (.val (M.opSeqAt hC hA)) (.val (M.ofNat 1))) CombTerm.v1) .here))
            (.val (M.ofNat 1))))).compile
  have honesTail_zero_iff (c i : M.natCarrier) :
      M.evalNat1 (M.app onesTail (M.ofNat c)) i = 0 ↔ 1 ≤ i → ExpArith.seqAt 1 c i = 1 := by
    conv_lhs =>
      rw [M.evalNat1_def]
      simp only [onesTail, CombTerm.compile_lam2, CombTerm.eval_app, CombTerm.eval_val,
        CombTerm.eval_here, CombTerm.eval_v1]
    rw [← M.ofNat_toNat (M.app (M.app (M.app (M.opSeqAt hC hA) _) _) _),
      M.toNat_app_opSeqAt hC hA hQF hI0,
      ← M.ofNat_toNat (M.app (M.app (M.opLeInd hA) _) _),
      ← M.ofNat_toNat (M.app (M.app (M.opEqInd hA) _) _),
      ← M.ofNat_toNat (M.app (M.app (M.opImp01 hC hA) _) _),
      ← M.evalNat1_def, M.evalNat1_opNot01_eq_zero_iff hC hA,
      ne_zero_iff_eq_one (M.toNat_app_opImp01_le hC hA _ _), M.toNat_app_opImp01_eq_one_iff hC hA,
      ne_eq, M.eval_opLeInd_eq_zero_iff hA, not_lt, ne_eq, M.eval_opEqInd_eq_zero_iff hA, not_not]
  let branchOk : M.carrier ((.base ⇒ .base) ⇒ .base ⇒ .base ⇒ .base) :=
    (CombTerm.lam hC <| CombTerm.lam hC <| CombTerm.lam hC <|
      .app (.app (.val (M.opOr01 hC hA))
        (.app (.val (M.opNot01 hC hA)) (.app (.app (.val (M.opBddEx hC hA)) CombTerm.v2)
          CombTerm.v1)))
        (.app (.app (.val (M.opEqInd hA))
          (.app (.val (M.opMod2 hC hA))
            (.app (.app (.val (M.opBddMin hC hA)) CombTerm.v2) CombTerm.v1))) .here)).compile
  have hbranchOk (f : M.carrier (.base ⇒ .base)) (n b : M.natCarrier) :
      M.toNat (M.app (M.app (M.app branchOk f) (M.ofNat n)) (M.ofNat b)) ≤ 1 ∧
        (M.toNat (M.app (M.app (M.app branchOk f) (M.ofNat n)) (M.ofNat b)) = 1 ↔
          (∀ t ≤ n, M.evalNat1 f t ≠ 0) ∨
            ExpArith.modM (M.toNat (M.app (M.app (M.opBddMin hC hA) f) (M.ofNat n))) 2 = b) := by
    simp only [branchOk, CombTerm.compile_lam3, CombTerm.eval_app, CombTerm.eval_val,
      CombTerm.eval_here, CombTerm.eval_v1, CombTerm.eval_v2]
    rw [← M.ofNat_toNat (M.app (M.app (M.opBddEx hC hA) f) (M.ofNat n)),
      ← M.ofNat_toNat (M.app (M.opNot01 hC hA) _),
      ← M.ofNat_toNat (M.app (M.app (M.opBddMin hC hA) f) (M.ofNat n)),
      ← M.ofNat_toNat (M.app (M.opMod2 hC hA) _),
      ← M.evalNat1_def (f := M.opMod2 hC hA), M.evalNat1_opMod2 hC hA hQF,
      ← M.ofNat_toNat (M.app (M.app (M.opEqInd hA) _) _)]
    simp only [M.toNat_ofNat]
    refine ⟨M.toNat_app_opOr01_le hC hA _ _,
      (M.toNat_app_opOr01_eq_one_iff hC hA _ _).trans (or_congr ?_ ?_)⟩
    · rw [ne_eq, ← M.evalNat1_def, M.evalNat1_opNot01_eq_zero_iff hC hA, not_not,
        M.toNat_app_opBddEx_eq_zero_iff hC hA hQF]
    · rw [ne_eq, M.eval_opEqInd_eq_zero_iff hA, not_not]
  let treePhi : M.carrier ((.base ⇒ .base) ⇒ (.base ⇒ .base)) :=
    (CombTerm.lam hC <| CombTerm.lam hC <|
      let L := CombTerm.app (.val (M.opMUnpair1 hC hA)) .here
      let c := CombTerm.app (.val (M.opMUnpair2 hC hA)) .here
      let n := CombTerm.app (.app (.val (M.opSub hC hA)) L) (.val (M.ofNat 1))
      let b0 := CombTerm.app
        (.app (.app (.val (M.opSeqAt hC hA)) (.val (M.ofNat 1))) c) (.val (M.ofNat 0))
      .app (.app (.val (M.opAnd01 hC hA))
        (.app (.val (M.opNot01 hC hA))
          (.app (.app (.val (M.opLeInd hA)) (.app (.val (M.opExp2 hA)) L)) c)))
        (.app (.app (.val (M.opImp01 hC hA))
          (.app (.app (.val (M.opLeInd hA)) (.val (M.ofNat 1))) L))
          (.app (.app (.val (M.opAnd01 hC hA))
            (.app (.app (.val (M.opBddAll hC hA)) (.app (.val onesTail) c)) n))
            (.app (.app (.app (.val branchOk) CombTerm.v1) n) b0)))).compile
  have htreePhi_spec (f : M.carrier (.base ⇒ .base)) (p : M.natCarrier) :
      let L := ExpArith.mUnpair1 p
      let c := ExpArith.mUnpair2 p
      M.evalNat1 (M.app treePhi f) p ≤ 1 ∧
        (M.evalNat1 (M.app treePhi f) p = 1 ↔
          c < ExpArith.exp2 L ∧
            (1 ≤ L →
              (∀ i ≤ ExpArith.subM L 1, 1 ≤ i → ExpArith.seqAt 1 c i = 1) ∧
                ((∀ t ≤ ExpArith.subM L 1, M.evalNat1 f t ≠ 0) ∨
                  ExpArith.modM (M.toNat (M.app (M.app (M.opBddMin hC hA) f)
                    (M.ofNat (ExpArith.subM L 1)))) 2 = ExpArith.seqAt 1 c 0))) := by
    intro L c
    have hev : M.evalNat1 (M.app treePhi f) p =
        M.toNat (M.app (M.app (M.opAnd01 hC hA)
          (M.ofNat (M.toNat (M.app (M.opNot01 hC hA)
            (M.ofNat (M.toNat (M.app (M.app (M.opLeInd hA) (M.ofNat (ExpArith.exp2 L)))
              (M.ofNat c))))))))
          (M.ofNat (M.toNat (M.app (M.app (M.opImp01 hC hA)
            (M.ofNat (M.toNat (M.app (M.app (M.opLeInd hA) (M.ofNat 1)) (M.ofNat L)))))
            (M.ofNat (M.toNat (M.app (M.app (M.opAnd01 hC hA)
              (M.ofNat (M.toNat (M.app (M.app (M.opBddAll hC hA) (M.app onesTail (M.ofNat c)))
                (M.ofNat (ExpArith.subM L 1))))))
              (M.ofNat (M.toNat (M.app (M.app (M.app branchOk f) (M.ofNat (ExpArith.subM L 1)))
                (M.ofNat (ExpArith.seqAt 1 c 0)))))))))))) := by
      conv_lhs =>
        rw [M.evalNat1_def]
        simp only [treePhi, CombTerm.compile_lam2, CombTerm.eval_app, CombTerm.eval_val,
          CombTerm.eval_here, CombTerm.eval_v1]
      rw [← M.ofNat_toNat (M.app (M.opMUnpair1 hC hA) (M.ofNat p)),
        ← M.evalNat1_def (f := M.opMUnpair1 hC hA), M.evalNat1_opMUnpair1 hC hA hQF hI0,
        ← M.ofNat_toNat (M.app (M.opMUnpair2 hC hA) (M.ofNat p)),
        ← M.evalNat1_def (f := M.opMUnpair2 hC hA), M.evalNat1_opMUnpair2 hC hA hQF hI0,
        show ExpArith.mUnpair1 p = L from rfl, show ExpArith.mUnpair2 p = c from rfl,
        M.app_opExp2,
        ← M.ofNat_toNat (M.app (M.app (M.opSub hC hA) (M.ofNat L)) (M.ofNat 1)),
        M.toNat_app_opSub_eq_subM hC hA hQF,
        ← M.ofNat_toNat (M.app (M.app (M.app (M.opSeqAt hC hA) _) _) _),
        M.toNat_app_opSeqAt hC hA hQF hI0,
        ← M.ofNat_toNat (M.app (M.app (M.opLeInd hA) (M.ofNat (ExpArith.exp2 L))) (M.ofNat c)),
        ← M.ofNat_toNat (M.app (M.opNot01 hC hA) _),
        ← M.ofNat_toNat (M.app (M.app (M.opLeInd hA) (M.ofNat 1)) (M.ofNat L)),
        ← M.ofNat_toNat (M.app (M.app (M.opBddAll hC hA) _) _),
        ← M.ofNat_toNat (M.app (M.app (M.app branchOk f) _) _),
        ← M.ofNat_toNat (M.app (M.app (M.opAnd01 hC hA)
          (M.ofNat (M.toNat (M.app (M.app (M.opBddAll hC hA) _) _)))) _),
        ← M.ofNat_toNat (M.app (M.app (M.opImp01 hC hA) _) _)]
      simp only [M.toNat_ofNat]
    rw [hev]
    refine ⟨M.toNat_app_opAnd01_le hC hA _ _,
      (M.toNat_app_opAnd01_eq_one_iff hC hA _ _).trans (and_congr ?_ ?_)⟩
    · rw [ne_eq, ← M.evalNat1_def, M.evalNat1_opNot01_eq_zero_iff hC hA, not_not,
        M.eval_opLeInd_eq_zero_iff hA]
    · rw [ne_zero_iff_eq_one (M.toNat_app_opImp01_le hC hA _ _), M.toNat_app_opImp01_eq_one_iff,
        ne_eq, M.eval_opLeInd_eq_zero_iff hA, not_lt]
      refine imp_congr_right fun _ ↦ ?_
      rw [ne_zero_iff_eq_one (M.toNat_app_opAnd01_le hC hA _ _), M.toNat_app_opAnd01_eq_one_iff]
      refine and_congr ?_ ?_
      · rw [ne_zero_iff_eq_one (M.toNat_app_opBddAll_le hC hA _ _),
          M.toNat_app_opBddAll_eq_one_iff hC hA hQF]
        exact forall_congr' fun i ↦ imp_congr_right fun _ ↦ honesTail_zero_iff c i
      · rw [ne_zero_iff_eq_one (hbranchOk f (ExpArith.subM L 1) (ExpArith.seqAt 1 c 0)).1]
        exact (hbranchOk f (ExpArith.subM L 1) (ExpArith.seqAt 1 c 0)).2
  have htree_inf (f : M.carrier (.base ⇒ .base)) : M.IsInfCodedBinTree (M.app treePhi f) := by
    refine ⟨fun L c hc hTc ↦ ?_, fun L ↦ ?_⟩
    · refine ⟨fun i _ ↦ by simpa only [ExpArith.exp2_one] using ExpArith.seqAt_lt hI0 1 c i,
        fun k hkL ↦ ?_⟩
      obtain ⟨_, hL_body⟩ := (htreePhi_spec f (ExpArith.mPair L c)).2.mp hTc
      rw [ExpArith.mUnpair1_mPair hI0, ExpArith.mUnpair2_mPair hI0] at hL_body
      refine (htreePhi_spec f (ExpArith.mPair k (ExpArith.seqPrefix 1 c k))).2.mpr ?_
      rw [ExpArith.mUnpair1_mPair hI0, ExpArith.mUnpair2_mPair hI0]
      refine ⟨by simpa only [one_mul] using ExpArith.seqPrefix_lt hI0 1 c k, fun hk1 ↦ ?_⟩
      have hL1 : 1 ≤ L := le_trans hk1 hkL
      obtain ⟨htail, hdisj⟩ := hL_body hL1
      have hsub_le : ExpArith.subM k 1 ≤ ExpArith.subM L 1 := by
        by_contra hgt; push Not at hgt
        have h1 : ExpArith.subM L 1 + 1 < ExpArith.subM k 1 + 1 :=
          add_lt_add_of_lt_of_le hgt le_rfl
        rw [ExpArith.subM_add_cancel hk1, ExpArith.subM_add_cancel hL1] at h1
        exact not_lt_of_ge hkL h1
      have hik_lt (i : M.natCarrier) (hi : i ≤ ExpArith.subM k 1) : i < k := by
        conv_rhs => rw [← ExpArith.subM_add_cancel hk1]
        exact ExpArith.lt_add_one_iff.mpr hi
      refine ⟨fun i hi hi1 ↦ by
          rw [ExpArith.seqAt_seqPrefix hI0 (hik_lt i hi)]
          exact htail i (le_trans hi hsub_le) hi1,
        ?_⟩
      rw [ExpArith.seqAt_seqPrefix hI0 (lt_of_lt_of_le zero_lt_one hk1)]
      rcases hdisj with hno | hmod
      · exact Or.inl fun t ht ↦ hno t (le_trans ht hsub_le)
      · by_cases hex_k : ∃ t ≤ ExpArith.subM k 1, M.evalNat1 f t = 0
        · refine Or.inr ?_
          obtain ⟨t₁, ht₁, hft₁⟩ := hex_k
          obtain ⟨_, hmin_k, hiff_k, _⟩ := M.opBddMin_spec hC hA hQF f (ExpArith.subM k 1)
          obtain ⟨_, hmin_L, hiff_L, _⟩ := M.opBddMin_spec hC hA hQF f (ExpArith.subM L 1)
          set mk := M.toNat (M.app (M.app (M.opBddMin hC hA) f) (M.ofNat (ExpArith.subM k 1)))
          set mL := M.toNat (M.app (M.app (M.opBddMin hC hA) f) (M.ofNat (ExpArith.subM L 1)))
          have heq_m : mk = mL := by
            rcases lt_trichotomy mk mL with hlt | heq | hgt
            · exact (hmin_L mk hlt (hiff_k.mpr ⟨t₁, ht₁, hft₁⟩)).elim
            · exact heq
            · exact (hmin_k mL hgt (hiff_L.mpr ⟨t₁, le_trans ht₁ hsub_le, hft₁⟩)).elim
          rwa [heq_m]
        · push Not at hex_k; exact Or.inl hex_k
    · rcases eq_or_lt_of_le (zero_le : (0 : M.natCarrier) ≤ L) with rfl | hL_pos
      · refine ⟨0, ExpArith.exp2_pos 0, (htreePhi_spec f (ExpArith.mPair 0 0)).2.mpr ?_⟩
        rw [ExpArith.mUnpair1_mPair hI0, ExpArith.mUnpair2_mPair hI0]
        exact ⟨ExpArith.exp2_pos 0, fun h10 ↦ absurd h10 (not_le_of_gt zero_lt_one)⟩
      · have h1L : 1 ≤ L := one_le_of_ne_zero hL_pos.ne'
        set n := ExpArith.subM L 1
        have hL_eq : L = n + 1 := (ExpArith.subM_add_cancel h1L).symm
        set m := M.toNat (M.app (M.app (M.opBddMin hC hA) f) (M.ofNat n))
        obtain ⟨q, r, hqr, hr2⟩ := ExpArith.exists_div_mod_of_isigma0 hI0 (a := m) ExpArith.two_pos
        have hmod_m : ExpArith.modM m 2 = r := (ExpArith.divM_eq_and_modM_eq hqr hr2).2
        rcases ExpArith.eq_zero_or_one_of_lt_two hr2 with rfl | rfl
        · obtain ⟨hc_lt, hc0, hc_tail⟩ := seqAt_subM_exp2_two n
          rw [← hL_eq] at hc_lt hc0 hc_tail
          refine ⟨ExpArith.subM (ExpArith.exp2 L) 2, hc_lt, (htreePhi_spec f _).2.mpr ?_⟩
          rw [ExpArith.mUnpair1_mPair hI0, ExpArith.mUnpair2_mPair hI0]
          refine ⟨hc_lt, fun _ ↦ ⟨fun i hi hi1 ↦ hc_tail i hi1 ?_, Or.inr (by rw [hc0, hmod_m])⟩⟩
          rw [hL_eq, ExpArith.lt_add_one_iff]; exact hi
        · have hc_lt : ExpArith.subM (ExpArith.exp2 L) 1 < ExpArith.exp2 L :=
            (lt_exp2_iff_le_subM_one L _).mpr le_rfl
          refine ⟨ExpArith.subM (ExpArith.exp2 L) 1, hc_lt, (htreePhi_spec f _).2.mpr ?_⟩
          rw [ExpArith.mUnpair1_mPair hI0, ExpArith.mUnpair2_mPair hI0]
          refine ⟨hc_lt, fun _ ↦ ⟨fun i hi _ ↦ seqAt_subM_exp2_one ?_,
            Or.inr (by rw [seqAt_subM_exp2_one hL_pos, hmod_m])⟩⟩
          rw [hL_eq, ExpArith.lt_add_one_iff]; exact hi
  let Rmin : M.carrier ((.base ⇒ .base) ⇒ .base) :=
    (CombTerm.lam hC <| .app (.app (.val WKL) (.app (.val treePhi) .here))
      (.val (M.ofNat 0))).compile
  refine (modelsExists2_iff_modelsLLPO hRCA).mpr
    ((modelsLLPO_iff_modelsLLPOmin hRCA).mpr ⟨Rmin, fun f n t _ hft hmin ↦ ?_⟩)
  obtain ⟨hbin, hbr⟩ := hWKL_spec (M.app treePhi f) (htree_inf f)
  obtain ⟨c, _, hseq_eq, hTc⟩ := hbr (t + 1)
  have hp0 : ExpArith.seqAt 1 c 0 = M.evalApp2 Rmin f := by
    rw [hseq_eq 0 (lt_of_lt_of_le zero_lt_one (by rw [add_comm]; exact le_self_add))]
    simp [Rmin, M.evalApp2_def, M.evalNat1_def]
  obtain ⟨_, hbody⟩ := (htreePhi_spec f (ExpArith.mPair (t + 1) c)).2.mp hTc
  rw [ExpArith.mUnpair1_mPair hI0, ExpArith.mUnpair2_mPair hI0] at hbody
  obtain ⟨_, hdisj⟩ := hbody (by rw [add_comm]; exact le_self_add)
  rw [ExpArith.add_subM_cancel_right] at hdisj
  rcases hdisj with hno | hmod
  · exact (hno t le_rfl hft).elim
  · obtain ⟨hle_t, _, hiff_t, _⟩ := M.opBddMin_spec hC hA hQF f t
    set mt_val := M.toNat (M.app (M.app (M.opBddMin hC hA) f) (M.ofNat t))
    have hmt_eq : mt_val = t :=
      le_antisymm hle_t (not_lt.mp fun hlt ↦ hmin mt_val hlt (hiff_t.mpr ⟨t, le_rfl, hft⟩))
    rw [hmt_eq, hp0] at hmod
    have hr_le : M.evalApp2 Rmin f ≤ 1 := by
      simpa [Rmin, M.evalApp2_def, M.evalNat1_def] using hbin 0
    rw [modM_two_of_le_one hr_le, hmod]

/-- Over $\mathsf{RCA}_0^\omega$, Kleene's $(\exists^2)$ is equivalent to uniform Weak König's
Lemma $(\mathsf{WKL})$. -/
theorem modelsExists2_iff_modelsWKL {M : TypeStructure} (hRCA : M.IsRCA0Omega) :
    M.ModelsExists2 ↔ M.ModelsWKL :=
  ⟨modelsWKL_of_modelsExists2 hRCA, modelsExists2_of_modelsWKL hRCA⟩

end Exists2EquivWKL

section Witnesses

/-- Positive witness: `TypeStructure.full` satisfies `ModelsLLPO`. -/
theorem modelsLLPO_full : ModelsLLPO TypeStructure.full :=
  (modelsExists2_iff_modelsLLPO TypeStructure.isRCA0Omega_full).mp
    TypeStructure.modelsExists2_full

/-- Positive witness: `TypeStructure.full` satisfies `ModelsLLPOmin`. -/
theorem modelsLLPOmin_full : ModelsLLPOmin TypeStructure.full :=
  (modelsLLPO_iff_modelsLLPOmin TypeStructure.isRCA0Omega_full).mp modelsLLPO_full

/-- Negative witness: `TypeStructure.continuous` refutes `ModelsLLPO`. -/
theorem not_modelsLLPO_continuous : ¬ ModelsLLPO TypeStructure.continuous :=
  fun h ↦ TypeStructure.continuous_not_modelsExists2
    (modelsExists2_of_modelsLLPO TypeStructure.continuous_isRCA0Omega h)

/-- Negative witness: `TypeStructure.continuous` refutes `ModelsLLPOmin`. -/
theorem not_modelsLLPOmin_continuous : ¬ ModelsLLPOmin TypeStructure.continuous :=
  fun h ↦ not_modelsLLPO_continuous
    ((modelsLLPO_iff_modelsLLPOmin TypeStructure.continuous_isRCA0Omega).mpr h)

/-- Negative witness: `TypeStructure.continuous` refutes uniform `ModelsWKL`. -/
theorem not_modelsWKL_continuous : ¬ TypeStructure.continuous.ModelsWKL :=
  fun h ↦ TypeStructure.continuous_not_modelsExists2
    (modelsExists2_of_modelsWKL TypeStructure.continuous_isRCA0Omega h)

end Witnesses

end Papers.arxiv_2303_05355
