module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marta Bilkova, Sabine Frittella, Daniil
   Kozhemiachenko, Ondrej Majer, "Two-layered logics for paraconsistent probabilities",
   arXiv:2303.04565, https://arxiv.org/abs/2303.04565, DOI:
   https://doi.org/10.1007/978-3-031-39784-4_7. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Data.Fintype.Basic
public import Papers.arxiv_2303_04565.ParaconsistentProbabilities
public import Papers.arxiv_2303_04565.Classicalization
public import Papers.arxiv_2303_04565.LukasiewiczTriangle
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Two-Layered Logics for Paraconsistent Probabilities

This module formalizes the syntax, semantics, conflation duality, positive negation normal forms,
and mutual faithful embeddings of the two-layered paraconsistent probability logics
$\mathsf{Pr}^{\mathrm{\L}^2}_\triangle$ and $\mathbf{4}\mathsf{Pr}^{\mathrm{\L}_\triangle}$ in
standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2303.04565».PrLuk2Form`, `Papers.«arxiv-2303.04565».PrLuk2Model`,
  `Papers.«arxiv-2303.04565».PrLuk2Valid`, `Papers.«arxiv-2303.04565».PrLuk2Satisfiable`,
  `Papers.«arxiv-2303.04565».PrLuk2BiSatisfiable`: syntax, bundled and direct semantics,
  validity, and satisfiability for $\mathsf{Pr}^{\mathrm{\L}^2}_\triangle$.
- `Papers.«arxiv-2303.04565».FourModality`, `Papers.«arxiv-2303.04565».FourLukProbForm`,
  `Papers.«arxiv-2303.04565».FourLukProbModel`, `Papers.«arxiv-2303.04565».FourLukProbValid`,
  `Papers.«arxiv-2303.04565».FourLukProbEntails`,
  `Papers.«arxiv-2303.04565».FourLukProbSatisfiable`: syntax, bundled and direct semantics,
  validity, entailment, and satisfiability for $\mathbf{4}\mathsf{Pr}^{\mathrm{\L}_\triangle}$.
- `Papers.«arxiv-2303.04565».exampleTwoModel`, `Papers.«arxiv-2303.04565».exampleFourModel`,
  `Papers.«arxiv-2303.04565».exampleFourModel_refutes_literal_freePsi_bcMon`: two-state benchmark
  model verifying all evaluations of the running example and refuting the literal free-variable
  form of $\mathbf{BCmon}$.
- `Papers.«arxiv-2303.04565».prLuk2Valid_iff_forall_e1_eq_one`,
  `Papers.«arxiv-2303.04565».prLuk2Valid_iff_not_satisfiable_sim_tri`,
  `Papers.«arxiv-2303.04565».prLuk2BiSatisfiable_iff_satisfiable`: conflation duality reducing
  $\mathsf{Pr}^{\mathrm{\L}^2}_\triangle$ validity to support-of-truth validity.
- `Papers.«arxiv-2303.04565».PrLuk2Form.posNNF`, `Papers.«arxiv-2303.04565».PrLuk2Form.negNNF`,
  `Papers.«arxiv-2303.04565».PrLuk2Form.toFour`,
  `Papers.«arxiv-2303.04565».FourLukProbForm.toPrLuk2`,
  `Papers.«arxiv-2303.04565».prLuk2Valid_iff_fourLukProbValid`,
  `Papers.«arxiv-2303.04565».prLuk2Satisfiable_iff_fourLukProbSatisfiable`,
  `Papers.«arxiv-2303.04565».fourLukProbValid_iff_prLuk2Valid`,
  `Papers.«arxiv-2303.04565».fourLukProbSatisfiable_iff_prLuk2Satisfiable`: positive negation
  normal forms and mutual faithful validity/satisfiability embeddings.

## Source correspondence

Formalizes `main.tex` lines 272–380:

- `\label{def:PrLuk2}` (lines 273–279): `PrLuk2Form`, `BDPMProbModel.eval₁`,
  `BDPMProbModel.eval₂`, `BDPMProbModel.eval`, `PrLuk2Model`, `PrLuk2Valid`,
  `PrLuk2Satisfiable`, `PrLuk2BiSatisfiable`.
- `\label{def:4ProbLuk}` (lines 282–288): `FourModality`, `FourLukProbForm`,
  `BDFourProbModel.eval`, `FourLukProbModel`, `FourLukProbValid`, `FourLukProbEntails`,
  `FourLukProbSatisfiable`.
- `\label{ex:semantics}` (lines 295–301): `exampleBDModel`, `exampleClassicalModel`,
  `exampleTwoModel`, `exampleFourModel`, and all ten evaluation equations.
- `\label{lemma:conflation}` (lines 304–329): `prLuk2Valid_iff_forall_e1_eq_one`.
- `\label{def:positiveNNFs}` (lines 334–341): `PrLuk2Form.posNNF`, `PrLuk2Form.negNNF`.
- `\label{def:embeddings}` (lines 342–359): `PrLuk2Form.toFour`, `FourLukProbForm.toPrLuk2`.
- `\label{theorem:embeddings1}` (lines 360–370): `prLuk2Valid_iff_fourLukProbValid`,
  `prLuk2Satisfiable_iff_fourLukProbSatisfiable`.
- `\label{theorem:embeddings2}` (lines 371–380): `fourLukProbValid_iff_prLuk2Valid`,
  `fourLukProbSatisfiable_iff_prLuk2Satisfiable`.

## Formalization notes

- In `\label{def:4model}` (line 210), condition `BCmon` has a literal variable mismatch `\psi`
  for `\chi` on the right-hand side; `exampleFourModel_refutes_literal_freePsi_bcMon` refutes the
  literal free-`\psi` reading on the two-world benchmark model from `\label{ex:semantics}`.
-/

@[expose] public section

namespace Papers.arxiv_2303_04565

universe u w

/-! ### Section 1: Two-Layered Logic `Pr^{Ł²}_△` -/

/-- Formulas of the two-layered paraconsistent probability logic
$\mathsf{Pr}^{\mathrm{\L}^2}_\triangle$. -/
inductive PrLuk2Form (V : Type*) : Type _ where
  /-- Probability modal atom $\mathsf{Pr}\varphi$ for $\varphi \in \mathcal{L}_{\mathsf{BD}}$. -/
  | prob : BDForm V → PrLuk2Form V
  /-- Involutive Łukasiewicz negation ${\sim}\alpha$. -/
  | sim : PrLuk2Form V → PrLuk2Form V
  /-- Paraconsistent Belnap–Dunn negation $\neg\alpha$. -/
  | neg : PrLuk2Form V → PrLuk2Form V
  /-- Baaz $\triangle$ operator $\triangle\alpha$. -/
  | tri : PrLuk2Form V → PrLuk2Form V
  /-- Łukasiewicz implication $\alpha \to \alpha'$. -/
  | imp : PrLuk2Form V → PrLuk2Form V → PrLuk2Form V
  deriving DecidableEq, Repr

namespace PrLuk2Form

variable {V : Type*}

/-- Derived lattice join $\alpha \vee \alpha' := (\alpha \to \alpha') \to \alpha'$. -/
def sup (α α' : PrLuk2Form V) : PrLuk2Form V := .imp (.imp α α') α'
/-- Derived lattice meet $\alpha \wedge \alpha' := {\sim}({\sim}\alpha \vee {\sim}\alpha')$. -/
def inf (α α' : PrLuk2Form V) : PrLuk2Form V := .sim (.sup (.sim α) (.sim α'))
/-- Derived truncated disjunction $\alpha \oplus \alpha' := {\sim}\alpha \to \alpha'$. -/
def add (α α' : PrLuk2Form V) : PrLuk2Form V := .imp (.sim α) α'
/-- Derived strong conjunction $\alpha \odot \alpha' := {\sim}(\alpha \to {\sim}\alpha')$. -/
def mul (α α' : PrLuk2Form V) : PrLuk2Form V := .sim (.imp α (.sim α'))
/-- Derived truncated subtraction $\alpha \ominus \alpha' := \alpha \odot {\sim}\alpha'$. -/
def sub (α α' : PrLuk2Form V) : PrLuk2Form V := .mul α (.sim α')
/-- Derived biconditional $\alpha \leftrightarrow \alpha' := (\alpha \to \alpha') \odot
(\alpha' \to \alpha)$. -/
def iff (α α' : PrLuk2Form V) : PrLuk2Form V := .mul (.imp α α') (.imp α' α)

/-- Outer-layer syntactic AST size treating each modal atom $\mathsf{Pr}\varphi$ as size $1$. -/
def outerSize : PrLuk2Form V → ℕ
  | .prob _ => 1
  | .sim α | .neg α | .tri α => α.outerSize + 1
  | .imp α α' => α.outerSize + α'.outerSize + 1

/-- Every `PrLuk2Form` has outer size at least `1`. -/
theorem one_le_outerSize : ∀ α : PrLuk2Form V, 1 ≤ α.outerSize
  | .prob _ => le_rfl
  | .sim _ | .neg _ | .tri _ | .imp _ _ => Nat.le_add_left 1 _

/-- Total syntactic size counting inner Belnap–Dunn formula symbols inside modal atoms. -/
def size : PrLuk2Form V → ℕ
  | .prob φ => φ.size + 1
  | .sim α | .neg α | .tri α => α.size + 1
  | .imp α α' => α.size + α'.size + 1

/-- Every `PrLuk2Form` has total size at least `1`. -/
theorem one_le_size : ∀ α : PrLuk2Form V, 1 ≤ α.size
  | .prob _ | .sim _ | .neg _ | .tri _ | .imp _ _ => Nat.le_add_left 1 _

/-- Set of propositional variables occurring in a `PrLuk2Form`. -/
def varSet : PrLuk2Form V → Set V
  | .prob φ => φ.varSet
  | .sim α | .neg α | .tri α => α.varSet
  | .imp α α' => α.varSet ∪ α'.varSet

/-- Finite set of propositional variables occurring in a `PrLuk2Form`. -/
def vars [DecidableEq V] : PrLuk2Form V → Finset V
  | .prob φ => φ.vars
  | .sim α | .neg α | .tri α => α.vars
  | .imp α α' => α.vars ∪ α'.vars

/-- Finite set of inner Belnap–Dunn formulas appearing in modal atoms $\mathsf{Pr}\varphi$. -/
def modalAtoms [DecidableEq V] : PrLuk2Form V → Finset (BDForm V)
  | .prob φ => {φ}
  | .sim α | .neg α | .tri α => α.modalAtoms
  | .imp α α' => α.modalAtoms ∪ α'.modalAtoms

/-- Predicate expressing that no outer-layer paraconsistent negation `¬` occurs in `α`. -/
def IsNegFree : PrLuk2Form V → Prop
  | .prob _ => True
  | .neg _ => False
  | .sim α | .tri α => α.IsNegFree
  | .imp α α' => α.IsNegFree ∧ α'.IsNegFree

/-- Translation of a `PrLuk2Form V` into an outer `Ł²_△` formula over modal atoms `BDForm V`. -/
def toLuk2Tri : PrLuk2Form V → Luk2TriForm (BDForm V)
  | .prob φ => .var φ
  | .sim α => .sim α.toLuk2Tri
  | .neg α => .neg α.toLuk2Tri
  | .tri α => .tri α.toLuk2Tri
  | .imp α α' => .imp α.toLuk2Tri α'.toLuk2Tri

/-- Translation of a `¬`-free `PrLuk2Form V` into a compact `Ł_△` formula over `BDForm V`. -/
def toLukTri : PrLuk2Form V → LukTriForm (BDForm V)
  | .prob φ => .var φ
  | .sim α => .sim α.toLukTri
  | .neg α => α.toLukTri
  | .tri α => .tri α.toLukTri
  | .imp α α' => .imp α.toLukTri α'.toLukTri

section SimpAPI
variable (φ : BDForm V) (α α' : PrLuk2Form V)
@[simp, grind =] lemma outerSize_prob : (prob φ).outerSize = 1 := rfl
@[simp, grind =] lemma outerSize_sim : (sim α).outerSize = α.outerSize + 1 := rfl
@[simp, grind =] lemma outerSize_neg : (neg α).outerSize = α.outerSize + 1 := rfl
@[simp, grind =] lemma outerSize_tri : (tri α).outerSize = α.outerSize + 1 := rfl
@[simp, grind =] lemma outerSize_imp : (imp α α').outerSize = α.outerSize + α'.outerSize + 1 := rfl
@[simp, grind =] lemma size_prob : (prob φ).size = φ.size + 1 := rfl
@[simp, grind =] lemma size_sim : (sim α).size = α.size + 1 := rfl
@[simp, grind =] lemma size_neg : (neg α).size = α.size + 1 := rfl
@[simp, grind =] lemma size_tri : (tri α).size = α.size + 1 := rfl
@[simp, grind =] lemma size_imp : (imp α α').size = α.size + α'.size + 1 := rfl
@[simp, grind =] lemma varSet_prob : (prob φ).varSet = φ.varSet := rfl
@[simp, grind =] lemma varSet_sim : (sim α).varSet = α.varSet := rfl
@[simp, grind =] lemma varSet_neg : (neg α).varSet = α.varSet := rfl
@[simp, grind =] lemma varSet_tri : (tri α).varSet = α.varSet := rfl
@[simp, grind =] lemma varSet_imp : (imp α α').varSet = α.varSet ∪ α'.varSet := rfl
@[simp, grind =] lemma vars_prob [DecidableEq V] : (prob φ).vars = φ.vars := rfl
@[simp, grind =] lemma vars_sim [DecidableEq V] : (sim α).vars = α.vars := rfl
@[simp, grind =] lemma vars_neg [DecidableEq V] : (neg α).vars = α.vars := rfl
@[simp, grind =] lemma vars_tri [DecidableEq V] : (tri α).vars = α.vars := rfl
@[simp, grind =] lemma vars_imp [DecidableEq V] : (imp α α').vars = α.vars ∪ α'.vars := rfl
@[simp, grind =] lemma modalAtoms_prob [DecidableEq V] : (prob φ).modalAtoms = {φ} := rfl
@[simp, grind =] lemma modalAtoms_sim [DecidableEq V] : (sim α).modalAtoms = α.modalAtoms := rfl
@[simp, grind =] lemma modalAtoms_neg [DecidableEq V] : (neg α).modalAtoms = α.modalAtoms := rfl
@[simp, grind =] lemma modalAtoms_tri [DecidableEq V] : (tri α).modalAtoms = α.modalAtoms := rfl
@[simp, grind =] lemma modalAtoms_imp [DecidableEq V] :
    (imp α α').modalAtoms = α.modalAtoms ∪ α'.modalAtoms := rfl
@[simp, grind =] lemma isNegFree_prob : (prob φ).IsNegFree ↔ True := Iff.rfl
@[simp, grind =] lemma isNegFree_neg : (neg α).IsNegFree ↔ False := Iff.rfl
@[simp, grind =] lemma isNegFree_sim : (sim α).IsNegFree ↔ α.IsNegFree := Iff.rfl
@[simp, grind =] lemma isNegFree_tri : (tri α).IsNegFree ↔ α.IsNegFree := Iff.rfl
@[simp, grind =] lemma isNegFree_imp :
    (imp α α').IsNegFree ↔ α.IsNegFree ∧ α'.IsNegFree := Iff.rfl
@[simp, grind =] lemma toLuk2Tri_prob : (prob φ).toLuk2Tri = .var φ := rfl
@[simp, grind =] lemma toLuk2Tri_sim : (sim α).toLuk2Tri = .sim α.toLuk2Tri := rfl
@[simp, grind =] lemma toLuk2Tri_neg : (neg α).toLuk2Tri = .neg α.toLuk2Tri := rfl
@[simp, grind =] lemma toLuk2Tri_tri : (tri α).toLuk2Tri = .tri α.toLuk2Tri := rfl
@[simp, grind =] lemma toLuk2Tri_imp : (imp α α').toLuk2Tri = .imp α.toLuk2Tri α'.toLuk2Tri := rfl
@[simp, grind =] lemma toLukTri_prob : (prob φ).toLukTri = .var φ := rfl
@[simp, grind =] lemma toLukTri_sim : (sim α).toLukTri = .sim α.toLukTri := rfl
@[simp, grind =] lemma toLukTri_tri : (tri α).toLukTri = .tri α.toLukTri := rfl
@[simp, grind =] lemma toLukTri_imp : (imp α α').toLukTri = .imp α.toLukTri α'.toLukTri := rfl
end SimpAPI

/-- Coercing `PrLuk2Form.vars` to `Set V` recovers `PrLuk2Form.varSet`. -/
@[simp, grind =] theorem coe_vars [DecidableEq V] (α : PrLuk2Form V) :
    (α.vars : Set V) = α.varSet := by induction α <;> simp [*]

/-- For `¬`-free formulas, `toLuk2Tri` agrees with the conservative inclusion `toLukTri.toLuk2`. -/
theorem toLuk2Tri_eq_toLukTri_toLuk2 {α : PrLuk2Form V} (h : α.IsNegFree) :
    α.toLuk2Tri = α.toLukTri.toLuk2 := by
  induction α with
  | prob _ => rfl
  | neg _ => simp at h
  | sim _ ih | tri _ ih => simp [ih h]
  | imp _ _ ih1 ih2 => simp [ih1 h.1, ih2 h.2]

end PrLuk2Form

namespace BDPMProbModel

variable {V : Type*} {W : Type*} [Nonempty W]

mutual
/-- Support-of-truth valuation $e_1(\alpha)$ induced directly by a `BDPMProbModel`. -/
noncomputable def eval₁ (M : BDPMProbModel V W) : PrLuk2Form V → ℝ
  | .prob φ => M.mu (M.extPos φ)
  | .neg α => M.eval₂ α
  | .sim α => lukSim (M.eval₁ α)
  | .tri α => lukTri (M.eval₁ α)
  | .imp α α' => lukImp (M.eval₁ α) (M.eval₁ α')

/-- Support-of-falsity valuation $e_2(\alpha)$ induced directly by a `BDPMProbModel`. -/
noncomputable def eval₂ (M : BDPMProbModel V W) : PrLuk2Form V → ℝ
  | .prob φ => M.mu (M.extNeg φ)
  | .neg α => M.eval₁ α
  | .sim α => lukSim (M.eval₂ α)
  | .tri α => lukDualTri (M.eval₂ α)
  | .imp α α' => lukSub (M.eval₂ α') (M.eval₂ α)
end

/-- Combined pair valuation $e(\alpha) = (e_1(\alpha), e_2(\alpha))$ on a `BDPMProbModel`. -/
noncomputable def eval (M : BDPMProbModel V W) (α : PrLuk2Form V) : ℝ × ℝ :=
  (M.eval₁ α, M.eval₂ α)

section EvalSimp
variable (M : BDPMProbModel V W) (φ : BDForm V) (α α' : PrLuk2Form V)
theorem eval_def : M.eval α = (M.eval₁ α, M.eval₂ α) := rfl
@[simp, grind =] lemma eval₁_prob : M.eval₁ (.prob φ) = M.mu (M.extPos φ) := rfl
@[simp, grind =] lemma eval₂_prob : M.eval₂ (.prob φ) = M.mu (M.extNeg φ) := rfl
@[simp, grind =] lemma eval₁_neg : M.eval₁ (.neg α) = M.eval₂ α := rfl
@[simp, grind =] lemma eval₂_neg : M.eval₂ (.neg α) = M.eval₁ α := rfl
@[simp, grind =] lemma eval₁_sim : M.eval₁ (.sim α) = lukSim (M.eval₁ α) := rfl
@[simp, grind =] lemma eval₂_sim : M.eval₂ (.sim α) = lukSim (M.eval₂ α) := rfl
@[simp, grind =] lemma eval₁_tri : M.eval₁ (.tri α) = lukTri (M.eval₁ α) := rfl
@[simp, grind =] lemma eval₂_tri : M.eval₂ (.tri α) = lukDualTri (M.eval₂ α) := rfl
@[simp, grind =] lemma eval₁_imp : M.eval₁ (.imp α α') = lukImp (M.eval₁ α) (M.eval₁ α') := rfl
@[simp, grind =] lemma eval₂_imp : M.eval₂ (.imp α α') = lukSub (M.eval₂ α') (M.eval₂ α) := rfl
end EvalSimp

private theorem eval_eq_toLuk2Tri_aux (M : BDPMProbModel V W) :
    ∀ α : PrLuk2Form V,
      M.eval₁ α = α.toLuk2Tri.eval₁ (fun φ ↦ M.mu (M.extPos φ)) (fun φ ↦ M.mu (M.extNeg φ)) ∧
      M.eval₂ α = α.toLuk2Tri.eval₂ (fun φ ↦ M.mu (M.extPos φ)) (fun φ ↦ M.mu (M.extNeg φ))
  | .prob _ => ⟨rfl, rfl⟩
  | .neg α => (eval_eq_toLuk2Tri_aux M α).symm
  | .sim α | .tri α => by obtain ⟨h1, h2⟩ := eval_eq_toLuk2Tri_aux M α; simp [h1, h2]
  | .imp α α' => by
    obtain ⟨h1, h2⟩ := eval_eq_toLuk2Tri_aux M α
    obtain ⟨h1', h2'⟩ := eval_eq_toLuk2Tri_aux M α'
    simp [h1, h2, h1', h2']

/-- Direct support-of-truth evaluation coincides with `Luk2TriForm.eval₁` on modal atoms. -/
theorem eval₁_eq_toLuk2Tri (M : BDPMProbModel V W) (α : PrLuk2Form V) :
    M.eval₁ α = α.toLuk2Tri.eval₁ (fun φ ↦ M.mu (M.extPos φ)) (fun φ ↦ M.mu (M.extNeg φ)) :=
  (eval_eq_toLuk2Tri_aux M α).1

/-- Direct support-of-falsity evaluation coincides with `Luk2TriForm.eval₂` on modal atoms. -/
theorem eval₂_eq_toLuk2Tri (M : BDPMProbModel V W) (α : PrLuk2Form V) :
    M.eval₂ α = α.toLuk2Tri.eval₂ (fun φ ↦ M.mu (M.extPos φ)) (fun φ ↦ M.mu (M.extNeg φ)) :=
  (eval_eq_toLuk2Tri_aux M α).2

/-- Direct pair evaluation coincides with `Luk2TriForm.eval` on modal atoms. -/
theorem eval_eq_toLuk2Tri (M : BDPMProbModel V W) (α : PrLuk2Form V) :
    M.eval α = α.toLuk2Tri.eval (fun φ ↦ M.mu (M.extPos φ)) (fun φ ↦ M.mu (M.extNeg φ)) := by
  rw [eval_def, Luk2TriForm.eval_def, eval₁_eq_toLuk2Tri, eval₂_eq_toLuk2Tri]

/-- On `¬`-free formulas, `BDPMProbModel.eval₁` matches `LukTriForm.eval`. -/
theorem eval₁_eq_toLukTri (M : BDPMProbModel V W) {α : PrLuk2Form V} (h : α.IsNegFree) :
    M.eval₁ α = α.toLukTri.eval (fun φ ↦ M.mu (M.extPos φ)) := by
  rw [eval₁_eq_toLuk2Tri, PrLuk2Form.toLuk2Tri_eq_toLukTri_toLuk2 h, LukTriForm.eval₁_toLuk2]

/-- Direct evaluations `eval₁` and `eval₂` take values in `[0, 1]`. -/
theorem eval_mem_Icc (M : BDPMProbModel V W) (α : PrLuk2Form V) :
    M.eval₁ α ∈ Set.Icc (0 : ℝ) 1 ∧ M.eval₂ α ∈ Set.Icc (0 : ℝ) 1 := by
  rw [eval₁_eq_toLuk2Tri, eval₂_eq_toLuk2Tri]
  exact Luk2TriForm.eval_mem_Icc (fun φ ↦ M.mu_mem _) (fun φ ↦ M.mu_mem _) α.toLuk2Tri

end BDPMProbModel

/-- A $\mathsf{Pr}^{\mathrm{\L}^2}_\triangle$ model $\mathbb{M} = \langle\mathfrak{M}, \mu,
e_1, e_2\rangle$ bundling a $\mathsf{BD}$ $\pm$-probability model with outer
$\mathrm{\L}^2_\triangle$ valuations. -/
structure PrLuk2Model (V : Type*) (W : Type*) [Nonempty W] extends BDPMProbModel V W where
  /-- Outer support-of-truth valuation $e_1$. -/
  e1 : PrLuk2Form V → ℝ
  /-- Outer support-of-falsity valuation $e_2$. -/
  e2 : PrLuk2Form V → ℝ
  /-- Support of truth on modal atoms: $e_1(\mathsf{Pr}\varphi) = \mu(|\varphi|^+)$. -/
  e1_prob : ∀ φ, e1 (.prob φ) = toBDPMProbModel.mu (toBDPMProbModel.extPos φ)
  /-- Support of falsity on modal atoms: $e_2(\mathsf{Pr}\varphi) = \mu(|\varphi|^-)$. -/
  e2_prob : ∀ φ, e2 (.prob φ) = toBDPMProbModel.mu (toBDPMProbModel.extNeg φ)
  /-- Truth support of paraconsistent negation: $e_1(\neg\alpha) = e_2(\alpha)$. -/
  e1_neg : ∀ α, e1 (.neg α) = e2 α
  /-- Falsity support of paraconsistent negation: $e_2(\neg\alpha) = e_1(\alpha)$. -/
  e2_neg : ∀ α, e2 (.neg α) = e1 α
  /-- Truth support of involutive negation:
  $e_1({\sim}\alpha) = {\sim}_{\mathrm{\L}} e_1(\alpha)$. -/
  e1_sim : ∀ α, e1 (.sim α) = lukSim (e1 α)
  /-- Falsity support of involutive negation:
  $e_2({\sim}\alpha) = {\sim}_{\mathrm{\L}} e_2(\alpha)$. -/
  e2_sim : ∀ α, e2 (.sim α) = lukSim (e2 α)
  /-- Truth support of Baaz $\triangle$:
  $e_1(\triangle\alpha) = \triangle_{\mathrm{\L}} e_1(\alpha)$. -/
  e1_tri : ∀ α, e1 (.tri α) = lukTri (e1 α)
  /-- Falsity support of Baaz $\triangle$:
  $e_2(\triangle\alpha) = {\sim}_{\mathrm{\L}}\triangle_{\mathrm{\L}}{\sim}_{\mathrm{\L}}
  e_2(\alpha)$. -/
  e2_tri : ∀ α, e2 (.tri α) = lukDualTri (e2 α)
  /-- Truth support of implication:
  $e_1(\alpha \to \alpha') = e_1(\alpha) \to_{\mathrm{\L}} e_1(\alpha')$. -/
  e1_imp : ∀ α α', e1 (.imp α α') = lukImp (e1 α) (e1 α')
  /-- Falsity support of implication:
  $e_2(\alpha \to \alpha') = e_2(\alpha') \ominus_{\mathrm{\L}} e_2(\alpha)$. -/
  e2_imp : ∀ α α', e2 (.imp α α') = lukSub (e2 α') (e2 α)

namespace PrLuk2Model

variable {V : Type*} {W : Type*} [Nonempty W]

/-- Combined valuation pair $e(\alpha) = (e_1(\alpha), e_2(\alpha))$ in a `PrLuk2Model`. -/
def eval (M : PrLuk2Model V W) (α : PrLuk2Form V) : ℝ × ℝ := (M.e1 α, M.e2 α)
theorem eval_def (M : PrLuk2Model V W) (α : PrLuk2Form V) : M.eval α = (M.e1 α, M.e2 α) := rfl

private theorem e_eq_eval_aux (M : PrLuk2Model V W) :
    ∀ α : PrLuk2Form V,
      M.e1 α = M.toBDPMProbModel.eval₁ α ∧ M.e2 α = M.toBDPMProbModel.eval₂ α
  | .prob φ => ⟨M.e1_prob φ, M.e2_prob φ⟩
  | .neg α => ⟨(M.e1_neg α).trans (e_eq_eval_aux M α).2,
      (M.e2_neg α).trans (e_eq_eval_aux M α).1⟩
  | .sim α => by obtain ⟨h1, h2⟩ := e_eq_eval_aux M α; exact
      ⟨by rw [M.e1_sim, h1, BDPMProbModel.eval₁_sim],
        by rw [M.e2_sim, h2, BDPMProbModel.eval₂_sim]⟩
  | .tri α => by obtain ⟨h1, h2⟩ := e_eq_eval_aux M α; exact
      ⟨by rw [M.e1_tri, h1, BDPMProbModel.eval₁_tri],
        by rw [M.e2_tri, h2, BDPMProbModel.eval₂_tri]⟩
  | .imp α α' => by
    obtain ⟨h1, h2⟩ := e_eq_eval_aux M α; obtain ⟨h1', h2'⟩ := e_eq_eval_aux M α'
    exact ⟨by rw [M.e1_imp, h1, h1', BDPMProbModel.eval₁_imp],
      by rw [M.e2_imp, h2, h2', BDPMProbModel.eval₂_imp]⟩

/-- Uniqueness of `e1`: in any `PrLuk2Model`, `M.e1` equals `M.toBDPMProbModel.eval₁`. -/
theorem e1_eq_eval₁ (M : PrLuk2Model V W) (α : PrLuk2Form V) :
    M.e1 α = M.toBDPMProbModel.eval₁ α := (e_eq_eval_aux M α).1
/-- Uniqueness of `e2`: in any `PrLuk2Model`, `M.e2` equals `M.toBDPMProbModel.eval₂`. -/
theorem e2_eq_eval₂ (M : PrLuk2Model V W) (α : PrLuk2Form V) :
    M.e2 α = M.toBDPMProbModel.eval₂ α := (e_eq_eval_aux M α).2
/-- Uniqueness of `eval`: in any `PrLuk2Model`, `M.eval` equals `M.toBDPMProbModel.eval`. -/
theorem eval_eq_eval (M : PrLuk2Model V W) (α : PrLuk2Form V) :
    M.eval α = M.toBDPMProbModel.eval α := by
  rw [eval_def, BDPMProbModel.eval_def, M.e1_eq_eval₁, M.e2_eq_eval₂]

theorem e1_mem_Icc (M : PrLuk2Model V W) (α : PrLuk2Form V) : M.e1 α ∈ Set.Icc (0 : ℝ) 1 := by
  rw [M.e1_eq_eval₁]; exact (M.toBDPMProbModel.eval_mem_Icc α).1
theorem e2_mem_Icc (M : PrLuk2Model V W) (α : PrLuk2Form V) : M.e2 α ∈ Set.Icc (0 : ℝ) 1 := by
  rw [M.e2_eq_eval₂]; exact (M.toBDPMProbModel.eval_mem_Icc α).2

section DerivedEval
variable (M : PrLuk2Model V W) (α α' : PrLuk2Form V)
@[simp, grind =] theorem e1_sup : M.e1 (α.sup α') = lukSup (M.e1 α) (M.e1 α') := by
  rw [PrLuk2Form.sup, M.e1_imp, M.e1_imp]
  exact lukImp_lukImp_eq_lukSup (M.e1_mem_Icc α) (M.e1_mem_Icc α')
@[simp, grind =] theorem e1_inf : M.e1 (α.inf α') = lukInf (M.e1 α) (M.e1 α') := by
  rw [PrLuk2Form.inf, M.e1_sim, M.e1_sup, M.e1_sim, M.e1_sim]
  exact lukSim_lukSup_lukSim_eq_lukInf _ _
@[simp, grind =] theorem e1_add : M.e1 (α.add α') = lukAdd (M.e1 α) (M.e1 α') := by
  rw [PrLuk2Form.add, M.e1_imp, M.e1_sim]; exact lukImp_lukSim_eq_lukAdd _ _
@[simp, grind =] theorem e1_mul : M.e1 (α.mul α') = lukMul (M.e1 α) (M.e1 α') := by
  rw [PrLuk2Form.mul, M.e1_sim, M.e1_imp, M.e1_sim]; exact lukSim_lukImp_lukSim_eq_lukMul _ _
@[simp, grind =] theorem e1_sub : M.e1 (α.sub α') = lukSub (M.e1 α) (M.e1 α') := by
  rw [PrLuk2Form.sub, M.e1_mul, M.e1_sim]; exact lukMul_lukSim_eq_lukSub _ _
@[simp, grind =] theorem e1_iff : M.e1 (α.iff α') = lukIff (M.e1 α) (M.e1 α') := by
  rw [PrLuk2Form.iff, M.e1_mul, M.e1_imp, M.e1_imp, lukIff_def]
end DerivedEval

end PrLuk2Model

/-- Canonical constructor equipping any `BDPMProbModel` with a `PrLuk2Model` structure. -/
noncomputable def BDPMProbModel.toPrLuk2Model {V : Type*} {W : Type*} [Nonempty W]
    (M : BDPMProbModel V W) : PrLuk2Model V W where
  toBDPMProbModel := M
  e1 := M.eval₁
  e2 := M.eval₂
  e1_prob := M.eval₁_prob
  e2_prob := M.eval₂_prob
  e1_neg := M.eval₁_neg
  e2_neg := M.eval₂_neg
  e1_sim := M.eval₁_sim
  e2_sim := M.eval₂_sim
  e1_tri := M.eval₁_tri
  e2_tri := M.eval₂_tri
  e1_imp := M.eval₁_imp
  e2_imp := M.eval₂_imp

section ToPrLuk2Simp
variable {V : Type*} {W : Type*} [Nonempty W] (M : BDPMProbModel V W)
@[simp, grind =] lemma BDPMProbModel.toPrLuk2Model_toBDPMProbModel :
    M.toPrLuk2Model.toBDPMProbModel = M := rfl
@[simp, grind =] lemma BDPMProbModel.toPrLuk2Model_e1 : M.toPrLuk2Model.e1 = M.eval₁ := rfl
@[simp, grind =] lemma BDPMProbModel.toPrLuk2Model_e2 : M.toPrLuk2Model.e2 = M.eval₂ := rfl
@[simp, grind =] lemma BDPMProbModel.toPrLuk2Model_eval : M.toPrLuk2Model.eval = M.eval := rfl
end ToPrLuk2Simp

private theorem prLuk2Model_exists_classical {V : Type u} {W : Type w} [Nonempty W]
    (M : PrLuk2Model V W) :
    ∃ C : ClassicalBDProbModel V (V → Bool × Bool),
      ∀ α : PrLuk2Form V, C.toBDPMProbModel.toPrLuk2Model.eval α = M.eval α := by
  obtain ⟨C, hC⟩ := exists_classicalBDProbModel_of_pmProb M.toBDPMProbModel
  refine ⟨C, fun α ↦ ?_⟩
  rw [BDPMProbModel.toPrLuk2Model_eval, BDPMProbModel.eval_eq_toLuk2Tri,
    M.eval_eq_eval, BDPMProbModel.eval_eq_toLuk2Tri]
  have h1 : (fun φ ↦ C.toBDPMProbModel.mu (C.toBDPMProbModel.extPos φ)) =
      (fun φ ↦ M.mu (M.extPos φ)) :=
    funext fun φ ↦ by rw [ClassicalBDProbModel.toBDPMProbModel_mu]; exact (hC φ).1
  have h2 : (fun φ ↦ C.toBDPMProbModel.mu (C.toBDPMProbModel.extNeg φ)) =
      (fun φ ↦ M.mu (M.extNeg φ)) :=
    funext fun φ ↦ by rw [ClassicalBDProbModel.toBDPMProbModel_mu]; exact (hC φ).2
  rw [h1, h2]

/-- Transferring any `PrLuk2Model` across state universes to the canonical `V → Bool × Bool`
model preserving all formula evaluations. -/
theorem PrLuk2Model.exists_canonical_model_eq {V : Type u} {W : Type w} [Nonempty W]
    (M : PrLuk2Model V W) :
    ∃ M' : PrLuk2Model V (V → Bool × Bool), ∀ α : PrLuk2Form V, M'.eval α = M.eval α :=
  let ⟨C, hC⟩ := prLuk2Model_exists_classical M
  ⟨C.toBDPMProbModel.toPrLuk2Model, hC⟩

/-- Validity in $\mathsf{Pr}^{\mathrm{\L}^2}_\triangle$: $e(\alpha) = (1, 0)$ in every model. -/
def PrLuk2Valid {V : Type u} (α : PrLuk2Form V) : Prop :=
  ∀ (W : Type u) [Nonempty W] (M : PrLuk2Model V W), M.eval α = (1, 0)
theorem prLuk2Valid_def {V : Type u} (α : PrLuk2Form V) :
    PrLuk2Valid α ↔ ∀ (W : Type u) [Nonempty W] (M : PrLuk2Model V W), M.eval α = (1, 0) :=
  Iff.rfl

/-- Universe-polymorphic validity in `PrLuk2Model V W` for any state universe `Type w`. -/
theorem PrLuk2Valid.eval_eq {V : Type u} {W : Type w} [Nonempty W] {α : PrLuk2Form V}
    (h : PrLuk2Valid α) (M : PrLuk2Model V W) : M.eval α = (1, 0) := by
  obtain ⟨M', hM'⟩ := M.exists_canonical_model_eq; rw [← hM' α]; exact h (V → Bool × Bool) M'

/-- Satisfiability in $\mathsf{Pr}^{\mathrm{\L}^2}_\triangle$: $e_1(\alpha) = 1$ in some model.
-/
def PrLuk2Satisfiable {V : Type u} (α : PrLuk2Form V) : Prop :=
  ∃ (W : Type u) (_ : Nonempty W) (M : PrLuk2Model V W), M.e1 α = 1
theorem prLuk2Satisfiable_def {V : Type u} (α : PrLuk2Form V) :
    PrLuk2Satisfiable α ↔ ∃ (W : Type u) (_ : Nonempty W) (M : PrLuk2Model V W), M.e1 α = 1 :=
  Iff.rfl

/-- Bi-satisfiability in $\mathsf{Pr}^{\mathrm{\L}^2}_\triangle$: $e(\alpha) = (1, 0)$ in some
model. -/
def PrLuk2BiSatisfiable {V : Type u} (α : PrLuk2Form V) : Prop :=
  ∃ (W : Type u) (_ : Nonempty W) (M : PrLuk2Model V W), M.eval α = (1, 0)
theorem prLuk2BiSatisfiable_def {V : Type u} (α : PrLuk2Form V) :
    PrLuk2BiSatisfiable α ↔
      ∃ (W : Type u) (_ : Nonempty W) (M : PrLuk2Model V W), M.eval α = (1, 0) := Iff.rfl



/-! ### Section 2: Two-Layered Logic `4Pr^{Ł_△}` -/

/-- The four modal operators of $\mathbf{4}\mathsf{Pr}^{\mathrm{\L}_\triangle}$: pure belief
(`Bl`), pure disbelief (`Db`), conflict (`Cf`), and uncertainty (`Uc`). -/
inductive FourModality : Type where
  | bl : FourModality
  | db : FourModality
  | cf : FourModality
  | uc : FourModality
  deriving DecidableEq, Repr

instance : Fintype FourModality where
  elems := {.bl, .db, .cf, .uc}
  complete x := by cases x <;> simp

/-- Formulas of the two-layered four-valued probability logic
$\mathbf{4}\mathsf{Pr}^{\mathrm{\L}_\triangle}$. -/
inductive FourLukProbForm (V : Type*) : Type _ where
  /-- Pure belief modal atom $\mathsf{Bl}\varphi$. -/
  | bl : BDForm V → FourLukProbForm V
  /-- Pure disbelief modal atom $\mathsf{Db}\varphi$. -/
  | db : BDForm V → FourLukProbForm V
  /-- Conflict modal atom $\mathsf{Cf}\varphi$. -/
  | cf : BDForm V → FourLukProbForm V
  /-- Uncertainty modal atom $\mathsf{Uc}\varphi$. -/
  | uc : BDForm V → FourLukProbForm V
  /-- Involutive Łukasiewicz negation ${\sim}\beta$. -/
  | sim : FourLukProbForm V → FourLukProbForm V
  /-- Baaz $\triangle$ operator $\triangle\beta$. -/
  | tri : FourLukProbForm V → FourLukProbForm V
  /-- Łukasiewicz implication $\beta \to \beta'$. -/
  | imp : FourLukProbForm V → FourLukProbForm V → FourLukProbForm V
  deriving DecidableEq, Repr

/-- Apply a `FourModality` tag `X` to an inner formula $\varphi \in \mathcal{L}_{\mathsf{BD}}$. -/
def FourModality.modal {V : Type*} : FourModality → BDForm V → FourLukProbForm V
  | .bl => .bl
  | .db => .db
  | .cf => .cf
  | .uc => .uc

section FourModalSimp
variable {V : Type*} (φ : BDForm V)
@[simp, grind =] lemma FourModality.modal_bl : FourModality.bl.modal φ = .bl φ := rfl
@[simp, grind =] lemma FourModality.modal_db : FourModality.db.modal φ = .db φ := rfl
@[simp, grind =] lemma FourModality.modal_cf : FourModality.cf.modal φ = .cf φ := rfl
@[simp, grind =] lemma FourModality.modal_uc : FourModality.uc.modal φ = .uc φ := rfl
end FourModalSimp

namespace FourLukProbForm

variable {V : Type*}

/-- Derived lattice join $\beta \vee \beta' := (\beta \to \beta') \to \beta'$. -/
def sup (β β' : FourLukProbForm V) : FourLukProbForm V := .imp (.imp β β') β'
/-- Derived lattice meet $\beta \wedge \beta' := {\sim}({\sim}\beta \vee {\sim}\beta')$. -/
def inf (β β' : FourLukProbForm V) : FourLukProbForm V := .sim (.sup (.sim β) (.sim β'))
/-- Derived truncated disjunction $\beta \oplus \beta' := {\sim}\beta \to \beta'$. -/
def add (β β' : FourLukProbForm V) : FourLukProbForm V := .imp (.sim β) β'
/-- Derived strong conjunction $\beta \odot \beta' := {\sim}(\beta \to {\sim}\beta')$. -/
def mul (β β' : FourLukProbForm V) : FourLukProbForm V := .sim (.imp β (.sim β'))
/-- Derived truncated subtraction $\beta \ominus \beta' := \beta \odot {\sim}\beta'$. -/
def sub (β β' : FourLukProbForm V) : FourLukProbForm V := .mul β (.sim β')
/-- Derived biconditional $\beta \leftrightarrow \beta' := (\beta \to \beta') \odot
(\beta' \to \beta)$. -/
def iff (β β' : FourLukProbForm V) : FourLukProbForm V := .mul (.imp β β') (.imp β' β)

/-- Outer-layer syntactic AST size treating each modal atom as size $1$. -/
def outerSize : FourLukProbForm V → ℕ
  | .bl _ | .db _ | .cf _ | .uc _ => 1
  | .sim β | .tri β => β.outerSize + 1
  | .imp β β' => β.outerSize + β'.outerSize + 1

/-- Every `FourLukProbForm` has outer size at least `1`. -/
theorem one_le_outerSize : ∀ β : FourLukProbForm V, 1 ≤ β.outerSize
  | .bl _ | .db _ | .cf _ | .uc _ => le_rfl
  | .sim _ | .tri _ | .imp _ _ => Nat.le_add_left 1 _

/-- Total syntactic size counting inner Belnap–Dunn formula symbols inside modal atoms. -/
def size : FourLukProbForm V → ℕ
  | .bl φ | .db φ | .cf φ | .uc φ => φ.size + 1
  | .sim β | .tri β => β.size + 1
  | .imp β β' => β.size + β'.size + 1

/-- Every `FourLukProbForm` has total size at least `1`. -/
theorem one_le_size : ∀ β : FourLukProbForm V, 1 ≤ β.size
  | .bl _ | .db _ | .cf _ | .uc _ | .sim _ | .tri _ | .imp _ _ => Nat.le_add_left 1 _

/-- Set of propositional variables occurring in a `FourLukProbForm`. -/
def varSet : FourLukProbForm V → Set V
  | .bl φ | .db φ | .cf φ | .uc φ => φ.varSet
  | .sim β | .tri β => β.varSet
  | .imp β β' => β.varSet ∪ β'.varSet

/-- Finite set of propositional variables occurring in a `FourLukProbForm`. -/
def vars [DecidableEq V] : FourLukProbForm V → Finset V
  | .bl φ | .db φ | .cf φ | .uc φ => φ.vars
  | .sim β | .tri β => β.vars
  | .imp β β' => β.vars ∪ β'.vars

@[simp, grind =] theorem coe_vars [DecidableEq V] (β : FourLukProbForm V) :
    (β.vars : Set V) = β.varSet := by induction β <;> simp [vars, varSet, *]

/-- Finite set of outer syntactic subformulas of a `FourLukProbForm`. -/
def subformulas [DecidableEq V] : FourLukProbForm V → Finset (FourLukProbForm V)
  | .bl φ => {.bl φ}
  | .db φ => {.db φ}
  | .cf φ => {.cf φ}
  | .uc φ => {.uc φ}
  | .sim β => insert (.sim β) β.subformulas
  | .tri β => insert (.tri β) β.subformulas
  | .imp β β' => insert (.imp β β') (β.subformulas ∪ β'.subformulas)

@[simp] theorem self_mem_subformulas [DecidableEq V] (β : FourLukProbForm V) :
    β ∈ β.subformulas := by cases β <;> simp [subformulas]

/-- Translation of a `FourLukProbForm V` into `LukTriForm (FourModality × BDForm V)`. -/
def toLukTri : FourLukProbForm V → LukTriForm (FourModality × BDForm V)
  | .bl φ => .var (.bl, φ)
  | .db φ => .var (.db, φ)
  | .cf φ => .var (.cf, φ)
  | .uc φ => .var (.uc, φ)
  | .sim β => .sim β.toLukTri
  | .tri β => .tri β.toLukTri
  | .imp β β' => .imp β.toLukTri β'.toLukTri

end FourLukProbForm

/-- Instantiate a compact `Ł_△` formula over `W` into `FourLukProbForm V` via `f`. -/
def LukTriForm.instFour {W V : Type*} (f : W → FourLukProbForm V) :
    LukTriForm W → FourLukProbForm V
  | .var w => f w
  | .sim φ => .sim (φ.instFour f)
  | .tri φ => .tri (φ.instFour f)
  | .imp φ ψ => .imp (φ.instFour f) (ψ.instFour f)

namespace BDFourProbModel

variable {V : Type*} {W : Type*} [Nonempty W]

/-- Evaluation of a `FourLukProbForm V` directly on a `BDFourProbModel`. -/
noncomputable def eval (M : BDFourProbModel V W) : FourLukProbForm V → ℝ
  | .bl φ => M.mu4 (M.extPureBel φ)
  | .db φ => M.mu4 (M.extPureDisbel φ)
  | .cf φ => M.mu4 (M.extConfl φ)
  | .uc φ => M.mu4 (M.extUncert φ)
  | .sim β => lukSim (M.eval β)
  | .tri β => lukTri (M.eval β)
  | .imp β β' => lukImp (M.eval β) (M.eval β')

section EvalSimp
variable (M : BDFourProbModel V W) (φ : BDForm V) (β β' : FourLukProbForm V)
@[simp, grind =] lemma eval_bl : M.eval (.bl φ) = M.mu4 (M.extPureBel φ) := rfl
@[simp, grind =] lemma eval_db : M.eval (.db φ) = M.mu4 (M.extPureDisbel φ) := rfl
@[simp, grind =] lemma eval_cf : M.eval (.cf φ) = M.mu4 (M.extConfl φ) := rfl
@[simp, grind =] lemma eval_uc : M.eval (.uc φ) = M.mu4 (M.extUncert φ) := rfl
@[simp, grind =] lemma eval_sim : M.eval (.sim β) = lukSim (M.eval β) := rfl
@[simp, grind =] lemma eval_tri : M.eval (.tri β) = lukTri (M.eval β) := rfl
@[simp, grind =] lemma eval_imp : M.eval (.imp β β') = lukImp (M.eval β) (M.eval β') := rfl
end EvalSimp

/-- Evaluation of `FourModality.modal`. -/
@[simp, grind =] theorem eval_modal (M : BDFourProbModel V W) (X : FourModality)
    (φ : BDForm V) :
    M.eval (X.modal φ) = match X with
      | .bl => M.mu4 (M.extPureBel φ)
      | .db => M.mu4 (M.extPureDisbel φ)
      | .cf => M.mu4 (M.extConfl φ)
      | .uc => M.mu4 (M.extUncert φ) := by cases X <;> rfl

/-- Direct evaluation coincides with `LukTriForm.eval` along `toLukTri`. -/
theorem eval_eq_toLukTri (M : BDFourProbModel V W) (β : FourLukProbForm V) :
    M.eval β = β.toLukTri.eval (fun p ↦ M.eval (p.1.modal p.2)) := by
  induction β with
  | bl _ | db _ | cf _ | uc _ => rfl
  | sim _ ih | tri _ ih => simp [FourLukProbForm.toLukTri, ih]
  | imp _ _ ih1 ih2 => simp [FourLukProbForm.toLukTri, ih1, ih2]

/-- Direct evaluation of an instantiated `Ł_△` formula `φ.instFour f`. -/
theorem eval_instFour {U : Type*} (M : BDFourProbModel V W) (f : U → FourLukProbForm V)
    (φ : LukTriForm U) : M.eval (φ.instFour f) = φ.eval (fun u ↦ M.eval (f u)) := by
  induction φ with
  | var _ => rfl
  | sim _ ih | tri _ ih => simp [LukTriForm.instFour, ih]
  | imp _ _ ih1 ih2 => simp [LukTriForm.instFour, ih1, ih2]

/-- Direct evaluation takes values in `[0, 1]`. -/
theorem eval_mem_Icc (M : BDFourProbModel V W) (β : FourLukProbForm V) :
    M.eval β ∈ Set.Icc (0 : ℝ) 1 := by
  rw [eval_eq_toLukTri]
  refine LukTriForm.eval_mem_Icc (fun p ↦ ?_) β.toLukTri
  cases p.1 <;> exact M.mu4_mem _

end BDFourProbModel

/-- A $\mathbf{4}\mathsf{Pr}^{\mathrm{\L}_\triangle}$ model
$\mathbb{M} = \langle\mathfrak{M}, \mu_{\mathbf{4}}, e\rangle$ bundling a four-valued
probability model with an outer $\mathrm{\L}_\triangle$ valuation. -/
structure FourLukProbModel (V : Type*) (W : Type*) [Nonempty W] extends BDFourProbModel V W where
  /-- Outer valuation $e$. -/
  e : FourLukProbForm V → ℝ
  /-- Pure belief atom: $e(\mathsf{Bl}\varphi) = \mu_{\mathbf{4}}(|\varphi|^{\mathsf{b}})$. -/
  e_bl : ∀ φ, e (.bl φ) = toBDFourProbModel.mu4 (toBDFourProbModel.extPureBel φ)
  /-- Pure disbelief atom:
  $e(\mathsf{Db}\varphi) = \mu_{\mathbf{4}}(|\varphi|^{\mathsf{d}})$. -/
  e_db : ∀ φ, e (.db φ) = toBDFourProbModel.mu4 (toBDFourProbModel.extPureDisbel φ)
  /-- Conflict atom: $e(\mathsf{Cf}\varphi) = \mu_{\mathbf{4}}(|\varphi|^{\mathsf{c}})$. -/
  e_cf : ∀ φ, e (.cf φ) = toBDFourProbModel.mu4 (toBDFourProbModel.extConfl φ)
  /-- Uncertainty atom: $e(\mathsf{Uc}\varphi) = \mu_{\mathbf{4}}(|\varphi|^{\mathsf{u}})$. -/
  e_uc : ∀ φ, e (.uc φ) = toBDFourProbModel.mu4 (toBDFourProbModel.extUncert φ)
  /-- Involutive negation: $e({\sim}\beta) = {\sim}_{\mathrm{\L}} e(\beta)$. -/
  e_sim : ∀ β, e (.sim β) = lukSim (e β)
  /-- Baaz $\triangle$: $e(\triangle\beta) = \triangle_{\mathrm{\L}} e(\beta)$. -/
  e_tri : ∀ β, e (.tri β) = lukTri (e β)
  /-- Łukasiewicz implication: $e(\beta \to \beta') = e(\beta) \to_{\mathrm{\L}} e(\beta')$. -/
  e_imp : ∀ β β', e (.imp β β') = lukImp (e β) (e β')

namespace FourLukProbModel

variable {V : Type*} {W : Type*} [Nonempty W]

/-- Uniqueness of `e`: in any `FourLukProbModel`, `M.e` equals `M.toBDFourProbModel.eval`. -/
theorem e_eq_eval (M : FourLukProbModel V W) (β : FourLukProbForm V) :
    M.e β = M.toBDFourProbModel.eval β := by
  induction β with
  | bl φ => exact M.e_bl φ
  | db φ => exact M.e_db φ
  | cf φ => exact M.e_cf φ
  | uc φ => exact M.e_uc φ
  | sim _ ih => rw [M.e_sim, ih, BDFourProbModel.eval_sim]
  | tri _ ih => rw [M.e_tri, ih, BDFourProbModel.eval_tri]
  | imp _ _ ih1 ih2 => rw [M.e_imp, ih1, ih2, BDFourProbModel.eval_imp]

theorem e_mem_Icc (M : FourLukProbModel V W) (β : FourLukProbForm V) :
    M.e β ∈ Set.Icc (0 : ℝ) 1 := by rw [M.e_eq_eval]; exact M.toBDFourProbModel.eval_mem_Icc β

section DerivedEval
variable (M : FourLukProbModel V W) (β β' : FourLukProbForm V)
@[simp, grind =] theorem e_sup : M.e (β.sup β') = lukSup (M.e β) (M.e β') := by
  rw [FourLukProbForm.sup, M.e_imp, M.e_imp]
  exact lukImp_lukImp_eq_lukSup (M.e_mem_Icc β) (M.e_mem_Icc β')
@[simp, grind =] theorem e_inf : M.e (β.inf β') = lukInf (M.e β) (M.e β') := by
  rw [FourLukProbForm.inf, M.e_sim, M.e_sup, M.e_sim, M.e_sim]
  exact lukSim_lukSup_lukSim_eq_lukInf _ _
@[simp, grind =] theorem e_add : M.e (β.add β') = lukAdd (M.e β) (M.e β') := by
  rw [FourLukProbForm.add, M.e_imp, M.e_sim]; exact lukImp_lukSim_eq_lukAdd _ _
@[simp, grind =] theorem e_mul : M.e (β.mul β') = lukMul (M.e β) (M.e β') := by
  rw [FourLukProbForm.mul, M.e_sim, M.e_imp, M.e_sim]; exact lukSim_lukImp_lukSim_eq_lukMul _ _
@[simp, grind =] theorem e_sub : M.e (β.sub β') = lukSub (M.e β) (M.e β') := by
  rw [FourLukProbForm.sub, M.e_mul, M.e_sim]; exact lukMul_lukSim_eq_lukSub _ _
@[simp, grind =] theorem e_iff : M.e (β.iff β') = lukIff (M.e β) (M.e β') := by
  rw [FourLukProbForm.iff, M.e_mul, M.e_imp, M.e_imp, lukIff_def]
end DerivedEval

end FourLukProbModel

/-- Canonical constructor equipping any `BDFourProbModel` with a `FourLukProbModel`. -/
noncomputable def BDFourProbModel.toFourLukProbModel {V : Type*} {W : Type*} [Nonempty W]
    (M : BDFourProbModel V W) : FourLukProbModel V W where
  toBDFourProbModel := M
  e := M.eval
  e_bl := M.eval_bl
  e_db := M.eval_db
  e_cf := M.eval_cf
  e_uc := M.eval_uc
  e_sim := M.eval_sim
  e_tri := M.eval_tri
  e_imp := M.eval_imp

section ToFourSimp
variable {V : Type*} {W : Type*} [Nonempty W] (M : BDFourProbModel V W)
@[simp, grind =] lemma BDFourProbModel.toFourLukProbModel_toBDFourProbModel :
    M.toFourLukProbModel.toBDFourProbModel = M := rfl
@[simp, grind =] lemma BDFourProbModel.toFourLukProbModel_e :
    M.toFourLukProbModel.e = M.eval := rfl
end ToFourSimp

private theorem fourLukProbModel_exists_classical {V : Type u} {W : Type w} [Nonempty W]
    (M : FourLukProbModel V W) :
    ∃ C : ClassicalBDProbModel V (V → Bool × Bool),
      ∀ β : FourLukProbForm V, C.toBDFourProbModel.toFourLukProbModel.e β = M.e β := by
  obtain ⟨C, hC⟩ := exists_classicalBDProbModel_of_fourProb M.toBDFourProbModel
  refine ⟨C, fun β ↦ ?_⟩
  rw [BDFourProbModel.toFourLukProbModel_e, BDFourProbModel.eval_eq_toLukTri,
    M.e_eq_eval, BDFourProbModel.eval_eq_toLukTri]
  have hfun : (fun p : FourModality × BDForm V ↦ C.toBDFourProbModel.eval (p.1.modal p.2)) =
      (fun p : FourModality × BDForm V ↦ M.toBDFourProbModel.eval (p.1.modal p.2)) := by
    funext ⟨X, φ⟩
    cases X
    · exact (hC φ).1
    · exact (hC φ).2.1
    · exact (hC φ).2.2.1
    · exact (hC φ).2.2.2
  rw [hfun]

/-- Transferring any `FourLukProbModel` across state universes to `V → Bool × Bool`. -/
theorem FourLukProbModel.exists_canonical_model_eq {V : Type u} {W : Type w} [Nonempty W]
    (M : FourLukProbModel V W) :
    ∃ M' : FourLukProbModel V (V → Bool × Bool), ∀ β : FourLukProbForm V, M'.e β = M.e β :=
  let ⟨C, hC⟩ := fourLukProbModel_exists_classical M
  ⟨C.toBDFourProbModel.toFourLukProbModel, hC⟩

/-- Validity in $\mathbf{4}\mathsf{Pr}^{\mathrm{\L}_\triangle}$: $e(\beta) = 1$ in every model.
-/
def FourLukProbValid {V : Type u} (β : FourLukProbForm V) : Prop :=
  ∀ (W : Type u) [Nonempty W] (M : FourLukProbModel V W), M.e β = 1
theorem fourLukProbValid_def {V : Type u} (β : FourLukProbForm V) :
    FourLukProbValid β ↔ ∀ (W : Type u) [Nonempty W] (M : FourLukProbModel V W), M.e β = 1 :=
  Iff.rfl

/-- Universe-polymorphic validity in `FourLukProbModel V W` for any state universe `Type w`. -/
theorem FourLukProbValid.e_eq {V : Type u} {W : Type w} [Nonempty W] {β : FourLukProbForm V}
    (h : FourLukProbValid β) (M : FourLukProbModel V W) : M.e β = 1 := by
  obtain ⟨M', hM'⟩ := M.exists_canonical_model_eq; rw [← hM' β]; exact h (V → Bool × Bool) M'

/-- Semantic entailment $\Gamma \models_{\mathbf{4}\mathsf{Pr}^{\mathrm{\L}_\triangle}} \beta$:
no model validates every $\gamma \in \Gamma$ while falsifying $\beta$. -/
def FourLukProbEntails {V : Type u} (Γ : Set (FourLukProbForm V))
    (β : FourLukProbForm V) : Prop :=
  ¬ ∃ (W : Type u) (_ : Nonempty W) (M : FourLukProbModel V W),
    (∀ γ ∈ Γ, M.e γ = 1) ∧ M.e β ≠ 1

theorem fourLukProbEntails_iff {V : Type u} (Γ : Set (FourLukProbForm V))
    (β : FourLukProbForm V) :
    FourLukProbEntails Γ β ↔
      ∀ (W : Type u) [Nonempty W] (M : FourLukProbModel V W),
        (∀ γ ∈ Γ, M.e γ = 1) → M.e β = 1 := by
  simp only [FourLukProbEntails, not_exists, not_and, not_not]

theorem fourLukProbEntails_empty_iff {V : Type u} (β : FourLukProbForm V) :
    FourLukProbEntails ∅ β ↔ FourLukProbValid β := by
  rw [fourLukProbEntails_iff, fourLukProbValid_def]; simp

/-- Satisfiability in $\mathbf{4}\mathsf{Pr}^{\mathrm{\L}_\triangle}$: $e(\beta) = 1$ in some
model. -/
def FourLukProbSatisfiable {V : Type u} (β : FourLukProbForm V) : Prop :=
  ∃ (W : Type u) (_ : Nonempty W) (M : FourLukProbModel V W), M.e β = 1
theorem fourLukProbSatisfiable_def {V : Type u} (β : FourLukProbForm V) :
    FourLukProbSatisfiable β ↔
      ∃ (W : Type u) (_ : Nonempty W) (M : FourLukProbModel V W), M.e β = 1 := Iff.rfl

/-- Validity of $\beta$ in $\mathbf{4}\mathsf{Pr}^{\mathrm{\L}_\triangle}$ is equivalent to
unsatisfiability of ${\sim}\triangle\beta$. -/
theorem fourLukProbValid_iff_not_satisfiable_sim_tri {V : Type u} (β : FourLukProbForm V) :
    FourLukProbValid β ↔ ¬ FourLukProbSatisfiable (.sim (.tri β)) := by
  simp only [FourLukProbValid, FourLukProbSatisfiable, not_exists]
  refine ⟨fun h W _ M hs ↦ ?_, fun h W inst M ↦ by_contra fun hne ↦ h W inst M ?_⟩
  · rw [M.e_sim, M.e_tri, h W M, lukTri_one, lukSim_def] at hs; norm_num at hs
  · rw [M.e_sim, M.e_tri, lukTri_of_ne_one hne, lukSim_def]; norm_num

/-! ### Section 3: Benchmark Example and `BCmon` Counterexample -/

/-- Two-world Belnap–Dunn model on `Bool` (`false` for $w_0$, `true` for $w_1$) over `ℕ`
(`0` for $p$, `1` for $q$) with $w_0 : p^\pm, \xcancel{q}$ and $w_1 : p^-, q^-$. -/
def exampleBDModel : BDModel ℕ Bool where
  valPos n := if n = 0 then {false} else ∅
  valNeg n := if n = 0 then {false, true} else if n = 1 then {true} else ∅

/-- Probability weights $w_0 \mapsto 2/3$, $w_1 \mapsto 1/3$ on `Bool`. -/
noncomputable def exampleWeights : Bool → ℝ := fun b ↦ if b then 1 / 3 else 2 / 3

theorem exampleWeights_nonneg (b : Bool) : 0 ≤ exampleWeights b := by
  cases b <;> norm_num [exampleWeights]

theorem exampleWeights_sum : ∑ b : Bool, exampleWeights b = 1 := by
  have hu : (Finset.univ : Finset Bool) = {true, false} := by ext b; cases b <;> simp
  rw [hu, Finset.sum_pair (by decide)]; norm_num [exampleWeights]

/-- Classical probability model underlying the two-world benchmark example. -/
noncomputable def exampleClassicalModel : ClassicalBDProbModel ℕ Bool :=
  ClassicalBDProbModel.ofFinWeight exampleBDModel exampleWeights
    exampleWeights_nonneg exampleWeights_sum

/-- Two-layered $\mathsf{Pr}^{\mathrm{\L}^2}_\triangle$ model for the two-world benchmark. -/
noncomputable def exampleTwoModel : PrLuk2Model ℕ Bool :=
  exampleClassicalModel.toBDPMProbModel.toPrLuk2Model

/-- Two-layered $\mathbf{4}\mathsf{Pr}^{\mathrm{\L}_\triangle}$ model for the two-world
benchmark. -/
noncomputable def exampleFourModel : FourLukProbModel ℕ Bool :=
  exampleClassicalModel.toBDFourProbModel.toFourLukProbModel

private lemma exampleClassicalModel_prob (X : Set Bool) :
    exampleClassicalModel.prob X =
      (have := Classical.propDecidable;
        (if true ∈ X then (1 : ℝ) / 3 else 0) + (if false ∈ X then 2 / 3 else 0)) := by
  classical
  have hu : (Finset.univ : Finset Bool) = {true, false} := by ext b; cases b <;> simp
  rw [exampleClassicalModel, ClassicalBDProbModel.ofFinWeight_prob_def, hu,
    Finset.sum_pair (by decide)]
  simp [exampleWeights]

private lemma toBDPM_valPos {V W : Type*} [Nonempty W] (C : ClassicalBDProbModel V W) (p : V) :
    C.toBDPMProbModel.valPos p = C.valPos p := rfl
private lemma toBDPM_valNeg {V W : Type*} [Nonempty W] (C : ClassicalBDProbModel V W) (p : V) :
    C.toBDPMProbModel.valNeg p = C.valNeg p := rfl
private lemma toBDFour_valPos {V W : Type*} [Nonempty W] (C : ClassicalBDProbModel V W) (p : V) :
    C.toBDFourProbModel.valPos p = C.valPos p := rfl
private lemma toBDFour_valNeg {V W : Type*} [Nonempty W] (C : ClassicalBDProbModel V W) (p : V) :
    C.toBDFourProbModel.valNeg p = C.valNeg p := rfl

/-- All ten evaluation equations of the two-world benchmark example for $p \vee q$ and $p$. -/
theorem example_semantics_evals :
    let p := BDForm.var 0
    let q := BDForm.var 1
    exampleTwoModel.eval (.prob (p.disj q)) = (2 / 3, 1 / 3) ∧
    exampleTwoModel.eval (.prob p) = (2 / 3, 1) ∧
    exampleFourModel.e (.bl (p.disj q)) = 2 / 3 ∧
    exampleFourModel.e (.db (p.disj q)) = 1 / 3 ∧
    exampleFourModel.e (.cf (p.disj q)) = 0 ∧
    exampleFourModel.e (.uc (p.disj q)) = 0 ∧
    exampleFourModel.e (.bl p) = 0 ∧
    exampleFourModel.e (.db p) = 1 / 3 ∧
    exampleFourModel.e (.cf p) = 2 / 3 ∧
    exampleFourModel.e (.uc p) = 0 := by
  classical
  dsimp only
  simp only [PrLuk2Model.eval_def, exampleTwoModel, exampleFourModel,
    BDPMProbModel.toPrLuk2Model_e1, BDPMProbModel.toPrLuk2Model_e2,
    BDPMProbModel.eval₁_prob, BDPMProbModel.eval₂_prob,
    BDFourProbModel.toFourLukProbModel_e, BDFourProbModel.eval_bl,
    BDFourProbModel.eval_db, BDFourProbModel.eval_cf, BDFourProbModel.eval_uc,
    ClassicalBDProbModel.toBDPMProbModel_mu, ClassicalBDProbModel.toBDFourProbModel_mu4,
    exampleClassicalModel_prob]
  simp only [BDModel.extPureBel_def, BDModel.extPureDisbel_def,
    BDModel.extConfl_def, BDModel.extUncert_def, BDModel.extPos_disj, BDModel.extNeg_disj,
    BDModel.extPos_var, BDModel.extNeg_var, Set.mem_sdiff, Set.mem_inter_iff,
    Set.mem_union, Set.mem_univ, true_and, toBDPM_valPos, toBDPM_valNeg,
    toBDFour_valPos, toBDFour_valNeg, exampleClassicalModel,
    ClassicalBDProbModel.ofFinWeight_valPos, ClassicalBDProbModel.ofFinWeight_valNeg,
    exampleBDModel]
  norm_num

/-- Counterexample refuting the literal free-`ψ` reading of `BCmon` on `exampleFourModel`. -/
theorem exampleFourModel_refutes_literal_freePsi_bcMon :
    ¬ ∀ (φ χ ψ : BDForm ℕ), exampleFourModel.ValidSequent φ χ →
      exampleFourModel.mu4 (exampleFourModel.extPureBel φ) +
          exampleFourModel.mu4 (exampleFourModel.extConfl φ) ≤
        exampleFourModel.mu4 (exampleFourModel.extPureBel ψ) +
          exampleFourModel.mu4 (exampleFourModel.extConfl ψ) := by
  intro h
  let φ : BDForm ℕ := (BDForm.var 0).disj (.var 1)
  have hbad := h φ φ φ.neg ⟨Set.Subset.rfl, Set.Subset.rfl⟩
  have hex := example_semantics_evals
  have h1 : exampleFourModel.mu4 (exampleFourModel.extPureBel φ) = 2 / 3 := by
    simpa [exampleFourModel] using hex.2.2.1
  have h2 : exampleFourModel.mu4 (exampleFourModel.extPureBel φ.neg) = 1 / 3 := by
    simpa [exampleFourModel, BDModel.extPureBel_neg] using hex.2.2.2.1
  have h3 : exampleFourModel.mu4 (exampleFourModel.extConfl φ) = 0 := by
    simpa [exampleFourModel] using hex.2.2.2.2.1
  have h4 : exampleFourModel.mu4 (exampleFourModel.extConfl φ.neg) = 0 := by
    simpa [exampleFourModel, BDModel.extConfl_neg] using hex.2.2.2.2.1
  rw [h1, h2, h3, h4] at hbad; norm_num at hbad

/-! ### Section 4: Conflation Duality (`Lemma 1`) -/

/-- By conflation duality, validity in $\mathsf{Pr}^{\mathrm{\L}^2}_\triangle$ reduces to
$e_1(\alpha) = 1$ in every model. -/
theorem prLuk2Valid_iff_forall_e1_eq_one {V : Type u} (α : PrLuk2Form V) :
    PrLuk2Valid α ↔ ∀ (W : Type u) [Nonempty W] (M : PrLuk2Model V W), M.e1 α = 1 := by
  refine ⟨fun h W _ M ↦ congrArg Prod.fst (h W M), fun h W _ M ↦ ?_⟩
  have he1 : M.e1 α = 1 := h W M
  obtain ⟨C, hC⟩ := exists_classicalBDProbModel_of_pmProb M.toBDPMProbModel
  let Cstar : ClassicalBDProbModel V (V → Bool × Bool) :=
    { toBDModel := C.toBDModel.conflate, prob := C.prob, prob_mem := C.prob_mem,
      prob_empty := C.prob_empty, prob_univ := C.prob_univ,
      prob_union_disjoint := C.prob_union_disjoint }
  let Mstar : PrLuk2Model V (V → Bool × Bool) := Cstar.toBDPMProbModel.toPrLuk2Model
  have hm1 : Mstar.e1 α = 1 := h (V → Bool × Bool) Mstar
  have hconfl1 : (fun φ : BDForm V ↦
        Cstar.toBDPMProbModel.mu (Cstar.toBDPMProbModel.extPos φ)) =
      (fun φ ↦ 1 - M.mu (M.extNeg φ)) := funext fun φ ↦ by
    change Cstar.prob (Cstar.extPos φ) = 1 - M.mu (M.extNeg φ)
    have hpos : Cstar.extPos φ = (C.extNeg φ)ᶜ := C.conflate_extPos φ
    rw [hpos]; change C.prob (C.extNeg φ)ᶜ = 1 - M.mu (M.extNeg φ); rw [C.prob_compl, (hC φ).2]
  have hconfl2 : (fun φ : BDForm V ↦
        Cstar.toBDPMProbModel.mu (Cstar.toBDPMProbModel.extNeg φ)) =
      (fun φ ↦ 1 - M.mu (M.extPos φ)) := funext fun φ ↦ by
    change Cstar.prob (Cstar.extNeg φ) = 1 - M.mu (M.extPos φ)
    have hneg : Cstar.extNeg φ = (C.extPos φ)ᶜ := C.conflate_extNeg φ
    rw [hneg]; change C.prob (C.extPos φ)ᶜ = 1 - M.mu (M.extPos φ); rw [C.prob_compl, (hC φ).1]
  have hm_eq : Mstar.e1 α =
      α.toLuk2Tri.eval₁ (fun φ ↦ 1 - M.mu (M.extNeg φ)) (fun φ ↦ 1 - M.mu (M.extPos φ)) := by
    rw [BDPMProbModel.toPrLuk2Model_e1, BDPMProbModel.eval₁_eq_toLuk2Tri, hconfl1, hconfl2]
  have hconf := congrArg Prod.fst <| Luk2TriForm.eval_conflation
    (fun φ ↦ M.mu_mem (M.extPos φ)) (fun φ ↦ M.mu_mem (M.extNeg φ)) α.toLuk2Tri
  rw [Luk2TriForm.eval_def] at hconf; dsimp only at hconf
  have he2 : M.e2 α =
      α.toLuk2Tri.eval₂ (fun φ ↦ M.mu (M.extPos φ)) (fun φ ↦ M.mu (M.extNeg φ)) := by
    rw [M.e2_eq_eval₂, BDPMProbModel.eval₂_eq_toLuk2Tri]
  rw [PrLuk2Model.eval_def, he1]; exact Prod.ext rfl (by linarith)

/-- Validity of $\alpha$ in $\mathsf{Pr}^{\mathrm{\L}^2}_\triangle$ is equivalent to
unsatisfiability of ${\sim}\triangle\alpha$. -/
theorem prLuk2Valid_iff_not_satisfiable_sim_tri {V : Type u} (α : PrLuk2Form V) :
    PrLuk2Valid α ↔ ¬ PrLuk2Satisfiable (.sim (.tri α)) := by
  rw [prLuk2Valid_iff_forall_e1_eq_one]; simp only [PrLuk2Satisfiable, not_exists]
  refine ⟨fun h W _ M hs ↦ ?_, fun h W inst M ↦ by_contra fun hne ↦ h W inst M ?_⟩
  · rw [M.e1_sim, M.e1_tri, h W M, lukTri_one, lukSim_def] at hs; norm_num at hs
  · rw [M.e1_sim, M.e1_tri, lukTri_of_ne_one hne, lukSim_def]; norm_num

/-- Bi-satisfiability of $\alpha$ reduces to satisfiability of $\alpha \wedge {\sim}\neg\alpha$.
-/
theorem prLuk2BiSatisfiable_iff_satisfiable {V : Type u} (α : PrLuk2Form V) :
    PrLuk2BiSatisfiable α ↔ PrLuk2Satisfiable (α.inf (.sim (.neg α))) := by
  simp only [PrLuk2BiSatisfiable, PrLuk2Satisfiable]
  constructor
  · rintro ⟨W, hW, M, heval⟩
    refine ⟨W, hW, M, ?_⟩
    have h1 : M.e1 α = 1 := congrArg Prod.fst heval
    have h2 : M.e2 α = 0 := congrArg Prod.snd heval
    rw [M.e1_inf, M.e1_sim, M.e1_neg, lukInf_def, lukSim_def, h1, h2]
    norm_num
  · rintro ⟨W, hW, M, hsat⟩
    refine ⟨W, hW, M, ?_⟩
    rw [M.e1_inf, M.e1_sim, M.e1_neg, lukInf_def, lukSim_def] at hsat
    have h1 := M.e1_mem_Icc α; have h2 := M.e2_mem_Icc α
    rcases min_eq_iff.mp hsat with ⟨h1eq, _⟩ | ⟨h2eq, _⟩
    · rw [PrLuk2Model.eval_def, h1eq, show M.e2 α = 0 by linarith [h2.1, h2.2]]
    · rw [PrLuk2Model.eval_def, show M.e1 α = 1 by linarith [h1.1, h1.2],
        show M.e2 α = 0 by linarith [h2.1, h2.2]]

/-! ### Section 5: Positive Negation Normal Forms and Mutual Faithful Embeddings -/

namespace PrLuk2Form

variable {V : Type*}

mutual
/-- Positive negation normal form $\alpha^\neg$ pushing all outer-layer $\neg$'s into modal atoms.
-/
def posNNF : PrLuk2Form V → PrLuk2Form V
  | .prob φ => .prob φ
  | .sim α => .sim α.posNNF
  | .neg α => α.negNNF
  | .tri α => .tri α.posNNF
  | .imp α α' => .imp α.posNNF α'.posNNF

/-- Negated normal form transforming $\neg\alpha$ so all outer-layer $\neg$'s disappear. -/
def negNNF : PrLuk2Form V → PrLuk2Form V
  | .prob φ => .prob φ.neg
  | .sim α => .sim α.negNNF
  | .neg α => α.posNNF
  | .tri α => .sim (.tri (.sim α.negNNF))
  | .imp α α' => .sim (.imp α'.negNNF α.negNNF)
end

section NNFSimp
variable (φ : BDForm V) (α α' : PrLuk2Form V)
@[simp, grind =] lemma posNNF_prob : (prob φ).posNNF = .prob φ := rfl
@[simp, grind =] lemma posNNF_sim : (sim α).posNNF = .sim α.posNNF := rfl
@[simp, grind =] lemma posNNF_neg : (neg α).posNNF = α.negNNF := rfl
@[simp, grind =] lemma posNNF_tri : (tri α).posNNF = .tri α.posNNF := rfl
@[simp, grind =] lemma posNNF_imp : (imp α α').posNNF = .imp α.posNNF α'.posNNF := rfl
@[simp, grind =] lemma negNNF_prob : (prob φ).negNNF = .prob φ.neg := rfl
@[simp, grind =] lemma negNNF_sim : (sim α).negNNF = .sim α.negNNF := rfl
@[simp, grind =] lemma negNNF_neg : (neg α).negNNF = α.posNNF := rfl
@[simp, grind =] lemma negNNF_tri : (tri α).negNNF = .sim (.tri (.sim α.negNNF)) := rfl
@[simp, grind =] lemma negNNF_imp :
    (imp α α').negNNF = .sim (.imp α'.negNNF α.negNNF) := rfl
end NNFSimp

private theorem isNegFree_nnf_aux :
    ∀ α : PrLuk2Form V, α.posNNF.IsNegFree ∧ α.negNNF.IsNegFree
  | .prob _ => ⟨trivial, trivial⟩
  | .sim α => isNegFree_nnf_aux α
  | .neg α => (isNegFree_nnf_aux α).symm
  | .tri α => isNegFree_nnf_aux α
  | .imp α α' =>
    ⟨⟨(isNegFree_nnf_aux α).1, (isNegFree_nnf_aux α').1⟩,
      ⟨(isNegFree_nnf_aux α').2, (isNegFree_nnf_aux α).2⟩⟩

theorem isNegFree_posNNF (α : PrLuk2Form V) : α.posNNF.IsNegFree := (isNegFree_nnf_aux α).1
theorem isNegFree_negNNF (α : PrLuk2Form V) : α.negNNF.IsNegFree := (isNegFree_nnf_aux α).2

private theorem outerSize_nnf_aux :
    ∀ α : PrLuk2Form V,
      α.posNNF.outerSize ≤ 3 * α.outerSize ∧ α.negNNF.outerSize ≤ 3 * α.outerSize
  | .prob _ => ⟨by simp, by simp⟩
  | .sim α => by
      obtain ⟨h1, h2⟩ := outerSize_nnf_aux α
      simp only [posNNF_sim, negNNF_sim, outerSize_sim]
      exact ⟨by omega, by omega⟩
  | .neg α => by
      obtain ⟨h1, h2⟩ := outerSize_nnf_aux α
      simp only [posNNF_neg, negNNF_neg, outerSize_neg]
      exact ⟨by omega, by omega⟩
  | .tri α => by
      obtain ⟨h1, h2⟩ := outerSize_nnf_aux α
      simp only [posNNF_tri, negNNF_tri, outerSize_tri, outerSize_sim]
      exact ⟨by omega, by omega⟩
  | .imp α α' => by
      obtain ⟨h1, h2⟩ := outerSize_nnf_aux α; obtain ⟨h1', h2'⟩ := outerSize_nnf_aux α'
      simp only [posNNF_imp, negNNF_imp, outerSize_imp, outerSize_sim]
      exact ⟨by omega, by omega⟩

theorem outerSize_posNNF_le (α : PrLuk2Form V) : α.posNNF.outerSize ≤ 3 * α.outerSize :=
  (outerSize_nnf_aux α).1
theorem outerSize_negNNF_le (α : PrLuk2Form V) : α.negNNF.outerSize ≤ 3 * α.outerSize :=
  (outerSize_nnf_aux α).2

private theorem size_nnf_aux :
    ∀ α : PrLuk2Form V, α.posNNF.size ≤ 3 * α.size ∧ α.negNNF.size ≤ 3 * α.size
  | .prob φ => by
      have h := φ.one_le_size
      simp only [posNNF_prob, negNNF_prob, size_prob, BDForm.size_neg]
      exact ⟨by omega, by omega⟩
  | .sim α => by
      obtain ⟨h1, h2⟩ := size_nnf_aux α
      simp only [posNNF_sim, negNNF_sim, size_sim]
      exact ⟨by omega, by omega⟩
  | .neg α => by
      obtain ⟨h1, h2⟩ := size_nnf_aux α
      simp only [posNNF_neg, negNNF_neg, size_neg]
      exact ⟨by omega, by omega⟩
  | .tri α => by
      obtain ⟨h1, h2⟩ := size_nnf_aux α
      simp only [posNNF_tri, negNNF_tri, size_tri, size_sim]
      exact ⟨by omega, by omega⟩
  | .imp α α' => by
      obtain ⟨h1, h2⟩ := size_nnf_aux α; obtain ⟨h1', h2'⟩ := size_nnf_aux α'
      simp only [posNNF_imp, negNNF_imp, size_imp, size_sim]
      exact ⟨by omega, by omega⟩

theorem size_posNNF_le (α : PrLuk2Form V) : α.posNNF.size ≤ 3 * α.size := (size_nnf_aux α).1
theorem size_negNNF_le (α : PrLuk2Form V) : α.negNNF.size ≤ 3 * α.size := (size_nnf_aux α).2

/-- Auxiliary recursion for `toFour` on negation-free formulas. -/
def toFourAux : PrLuk2Form V → FourLukProbForm V
  | .prob φ => (FourLukProbForm.bl φ).add (.cf φ)
  | .sim α => .sim α.toFourAux
  | .tri α => .tri α.toFourAux
  | .imp α α' => .imp α.toFourAux α'.toFourAux
  | .neg α => α.toFourAux

/-- Embedding of $\mathsf{Pr}^{\mathrm{\L}^2}_\triangle$ into
$\mathbf{4}\mathsf{Pr}^{\mathrm{\L}_\triangle}$, normalizing $\neg$-subformulas via `negNNF`. -/
def toFour : PrLuk2Form V → FourLukProbForm V
  | .prob φ => (FourLukProbForm.bl φ).add (.cf φ)
  | .sim α => .sim α.toFour
  | .tri α => .tri α.toFour
  | .imp α α' => .imp α.toFour α'.toFour
  | .neg α => α.negNNF.toFourAux

private lemma toFourAux_eq_toFour_of_isNegFree :
    ∀ {α : PrLuk2Form V}, α.IsNegFree → α.toFourAux = α.toFour
  | .prob _, _ => rfl
  | .sim _, h => congrArg FourLukProbForm.sim (toFourAux_eq_toFour_of_isNegFree h)
  | .tri _, h => congrArg FourLukProbForm.tri (toFourAux_eq_toFour_of_isNegFree h)
  | .imp _ _, ⟨h1, h2⟩ => congrArg₂ FourLukProbForm.imp
      (toFourAux_eq_toFour_of_isNegFree h1) (toFourAux_eq_toFour_of_isNegFree h2)
  | .neg _, h => False.elim h

@[simp, grind =] lemma toFour_prob (φ : BDForm V) :
    (prob φ).toFour = (FourLukProbForm.bl φ).add (.cf φ) := rfl
@[simp, grind =] lemma toFour_sim (α : PrLuk2Form V) : (sim α).toFour = .sim α.toFour := rfl
@[simp, grind =] lemma toFour_tri (α : PrLuk2Form V) : (tri α).toFour = .tri α.toFour := rfl
@[simp, grind =] lemma toFour_imp (α α' : PrLuk2Form V) :
    (imp α α').toFour = .imp α.toFour α'.toFour := rfl
@[simp, grind =] lemma toFour_neg (α : PrLuk2Form V) : (neg α).toFour = α.negNNF.toFour := by
  rw [toFour]; exact toFourAux_eq_toFour_of_isNegFree (isNegFree_negNNF α)

/-- `toFour` on `α.posNNF` equals `α.toFour`. -/
@[simp, grind =] theorem toFour_posNNF (α : PrLuk2Form V) : α.posNNF.toFour = α.toFour := by
  induction α with
  | prob _ | neg _ => simp
  | sim _ ih | tri _ ih => simp [ih]
  | imp _ _ ih1 ih2 => simp [ih1, ih2]

end PrLuk2Form

private lemma lukSim_lukSub_eq_lukImp (a b : ℝ) : lukSim (lukSub a b) = lukImp a b := by
  simp only [lukSim_def, lukSub_def, lukImp_def]
  rcases le_total a b with h | h
  · rw [max_eq_left (by linarith), min_eq_left (by linarith)]; norm_num
  · rw [max_eq_right (by linarith), min_eq_right (by linarith)]; ring

private theorem bdpm_eval_nnf_aux {V W : Type*} [Nonempty W] (M : BDPMProbModel V W) :
    ∀ α : PrLuk2Form V,
      M.eval₁ α.posNNF = M.eval₁ α ∧ M.eval₂ α.posNNF = M.eval₂ α ∧
      M.eval₁ α.negNNF = M.eval₂ α ∧ M.eval₂ α.negNNF = M.eval₁ α
  | .prob φ => ⟨rfl, rfl,
      by rw [PrLuk2Form.negNNF_prob, BDPMProbModel.eval₁_prob, BDPMProbModel.eval₂_prob, M.neg],
      by rw [PrLuk2Form.negNNF_prob, BDPMProbModel.eval₂_prob, BDPMProbModel.eval₁_prob,
        BDModel.extNeg_neg]⟩
  | .sim α => by
      obtain ⟨h1, h2, h3, h4⟩ := bdpm_eval_nnf_aux M α
      exact ⟨by simp [h1], by simp [h2], by simp [h3], by simp [h4]⟩
  | .neg α => by
      obtain ⟨h1, h2, h3, h4⟩ := bdpm_eval_nnf_aux M α
      exact ⟨h3, h4, h1, h2⟩
  | .tri α => by
      obtain ⟨h1, h2, h3, h4⟩ := bdpm_eval_nnf_aux M α
      refine ⟨by simp [h1], by simp [h2], by simp [h3, ← lukDualTri_def], ?_⟩
      simp [h4, lukDualTri_def, lukSim_def]
  | .imp α α' => by
      obtain ⟨h1, h2, h3, h4⟩ := bdpm_eval_nnf_aux M α
      obtain ⟨h1', h2', h3', h4'⟩ := bdpm_eval_nnf_aux M α'
      refine ⟨by simp [h1, h1'], by simp [h2, h2'], ?_, ?_⟩
      · simp only [PrLuk2Form.negNNF_imp, BDPMProbModel.eval₁_sim, BDPMProbModel.eval₁_imp,
          h3, h3', BDPMProbModel.eval₂_imp]
        exact lukSim_lukImp_eq_lukSub _ _
      · simp only [PrLuk2Form.negNNF_imp, BDPMProbModel.eval₂_sim, BDPMProbModel.eval₂_imp,
          h4, h4', BDPMProbModel.eval₁_imp]
        exact lukSim_lukSub_eq_lukImp _ _

/-- Positive NNF preserves pair evaluations in every `PrLuk2Model`. -/
@[simp, grind =] theorem PrLuk2Model.eval_posNNF {V W : Type*} [Nonempty W]
    (M : PrLuk2Model V W) (α : PrLuk2Form V) : M.eval α.posNNF = M.eval α := by
  have h := bdpm_eval_nnf_aux M.toBDPMProbModel α
  rw [M.eval_eq_eval, M.eval_eq_eval, BDPMProbModel.eval_def, BDPMProbModel.eval_def, h.1, h.2.1]

/-- Positive NNF preserves support-of-truth evaluations in every `PrLuk2Model`. -/
@[simp, grind =] theorem PrLuk2Model.e1_posNNF {V W : Type*} [Nonempty W]
    (M : PrLuk2Model V W) (α : PrLuk2Form V) : M.e1 α.posNNF = M.e1 α :=
  congrArg Prod.fst (M.eval_posNNF α)

/-- Negative NNF evaluates to `M.eval (.neg α)` in every `PrLuk2Model`. -/
@[simp, grind =] theorem PrLuk2Model.eval_negNNF {V W : Type*} [Nonempty W]
    (M : PrLuk2Model V W) (α : PrLuk2Form V) : M.eval α.negNNF = M.eval (.neg α) := by
  have h := bdpm_eval_nnf_aux M.toBDPMProbModel α
  rw [M.eval_eq_eval, M.eval_eq_eval, BDPMProbModel.eval_def, BDPMProbModel.eval_def,
    BDPMProbModel.eval₁_neg, BDPMProbModel.eval₂_neg, h.2.2.1, h.2.2.2]

/-- Faithful embedding $\beta^{\pm}$ of $\mathbf{4}\mathsf{Pr}^{\mathrm{\L}_\triangle}$ into
$\mathsf{Pr}^{\mathrm{\L}^2}_\triangle$. -/
def FourLukProbForm.toPrLuk2 {V : Type*} : FourLukProbForm V → PrLuk2Form V
  | .bl φ => .sub (.prob φ) (.prob (φ.conj φ.neg))
  | .db φ => .sub (.prob φ.neg) (.prob (φ.conj φ.neg))
  | .cf φ => .prob (φ.conj φ.neg)
  | .uc φ => .sim (.prob (φ.disj φ.neg))
  | .sim β => .sim β.toPrLuk2
  | .tri β => .tri β.toPrLuk2
  | .imp β β' => .imp β.toPrLuk2 β'.toPrLuk2

/-- Every embedded formula `β.toPrLuk2` is free of outer-layer paraconsistent negations. -/
theorem FourLukProbForm.isNegFree_toPrLuk2 {V : Type*} :
    ∀ β : FourLukProbForm V, β.toPrLuk2.IsNegFree
  | .bl _ | .db _ | .cf _ | .uc _ => by simp [toPrLuk2, PrLuk2Form.sub, PrLuk2Form.mul]
  | .sim β | .tri β => β.isNegFree_toPrLuk2
  | .imp β β' => ⟨β.isNegFree_toPrLuk2, β'.isNegFree_toPrLuk2⟩

private theorem classical_e_toFour_eq_e1 {V W : Type*} [Nonempty W]
    (C : ClassicalBDProbModel V W) :
    ∀ {α : PrLuk2Form V}, α.IsNegFree →
      C.toBDFourProbModel.toFourLukProbModel.e α.toFour = C.toBDPMProbModel.toPrLuk2Model.e1 α
  | .prob φ, _ => by
      rw [PrLuk2Form.toFour_prob, FourLukProbModel.e_add, BDFourProbModel.toFourLukProbModel_e,
        BDFourProbModel.eval_bl, BDFourProbModel.eval_cf, BDPMProbModel.toPrLuk2Model_e1,
        BDPMProbModel.eval₁_prob, ClassicalBDProbModel.toBDFourProbModel_mu4,
        ClassicalBDProbModel.toBDPMProbModel_mu, lukAdd_def]
      change min 1 (C.prob (C.extPureBel φ) + C.prob (C.extConfl φ)) = C.prob (C.extPos φ)
      rw [← C.prob_extPos_eq φ]; exact min_eq_right (C.prob_le_one _)
  | .neg _, h => False.elim h
  | .sim _, h => by
      rw [PrLuk2Form.toFour_sim, BDFourProbModel.toFourLukProbModel_e, BDFourProbModel.eval_sim,
        BDPMProbModel.toPrLuk2Model_e1, BDPMProbModel.eval₁_sim]
      exact congrArg lukSim (classical_e_toFour_eq_e1 C h)
  | .tri _, h => by
      rw [PrLuk2Form.toFour_tri, BDFourProbModel.toFourLukProbModel_e, BDFourProbModel.eval_tri,
        BDPMProbModel.toPrLuk2Model_e1, BDPMProbModel.eval₁_tri]
      exact congrArg lukTri (classical_e_toFour_eq_e1 C h)
  | .imp _ _, ⟨h1, h2⟩ => by
      rw [PrLuk2Form.toFour_imp, BDFourProbModel.toFourLukProbModel_e, BDFourProbModel.eval_imp,
        BDPMProbModel.toPrLuk2Model_e1, BDPMProbModel.eval₁_imp]
      exact congrArg₂ lukImp (classical_e_toFour_eq_e1 C h1) (classical_e_toFour_eq_e1 C h2)

private theorem classical_e1_toPrLuk2_eq_e {V W : Type*} [Nonempty W]
    (C : ClassicalBDProbModel V W) :
    ∀ β : FourLukProbForm V,
      C.toBDPMProbModel.toPrLuk2Model.e1 β.toPrLuk2 = C.toBDFourProbModel.toFourLukProbModel.e β
  | .bl φ => by
      rw [FourLukProbForm.toPrLuk2, PrLuk2Model.e1_sub, BDPMProbModel.toPrLuk2Model_e1,
        BDPMProbModel.eval₁_prob, ClassicalBDProbModel.toBDPMProbModel_mu,
        BDFourProbModel.toFourLukProbModel_e, BDFourProbModel.eval_bl,
        ClassicalBDProbModel.toBDFourProbModel_mu4, lukSub_def]
      change max 0 (C.prob (C.extPos φ) - C.prob (C.extPos (φ.conj φ.neg))) =
        C.prob (C.extPureBel φ)
      rw [C.extPos_conj_neg, C.prob_extPos_eq φ, add_sub_cancel_right]
      exact max_eq_right (C.prob_nonneg _)
  | .db φ => by
      rw [FourLukProbForm.toPrLuk2, PrLuk2Model.e1_sub, BDPMProbModel.toPrLuk2Model_e1,
        BDPMProbModel.eval₁_prob, ClassicalBDProbModel.toBDPMProbModel_mu,
        BDFourProbModel.toFourLukProbModel_e, BDFourProbModel.eval_db,
        ClassicalBDProbModel.toBDFourProbModel_mu4, lukSub_def]
      change max 0 (C.prob (C.extPos φ.neg) - C.prob (C.extPos (φ.conj φ.neg))) =
        C.prob (C.extPureDisbel φ)
      rw [C.extPos_neg, C.extPos_conj_neg, C.prob_extNeg_eq φ, add_sub_cancel_right]
      exact max_eq_right (C.prob_nonneg _)
  | .cf φ => by
      rw [FourLukProbForm.toPrLuk2, BDPMProbModel.toPrLuk2Model_e1, BDPMProbModel.eval₁_prob,
        ClassicalBDProbModel.toBDPMProbModel_mu, BDFourProbModel.toFourLukProbModel_e,
        BDFourProbModel.eval_cf, ClassicalBDProbModel.toBDFourProbModel_mu4]
      change C.prob (C.extPos (φ.conj φ.neg)) = C.prob (C.extConfl φ)
      rw [C.extPos_conj_neg]
  | .uc φ => by
      rw [FourLukProbForm.toPrLuk2, BDPMProbModel.toPrLuk2Model_e1, BDPMProbModel.eval₁_sim,
        BDPMProbModel.eval₁_prob, ClassicalBDProbModel.toBDPMProbModel_mu,
        BDFourProbModel.toFourLukProbModel_e, BDFourProbModel.eval_uc,
        ClassicalBDProbModel.toBDFourProbModel_mu4, lukSim_def]
      change 1 - C.prob (C.extPos (φ.disj φ.neg)) = C.prob (C.extUncert φ)
      rw [C.prob_extPos_disj_neg_eq]; ring
  | .sim β => by
      rw [FourLukProbForm.toPrLuk2, BDPMProbModel.toPrLuk2Model_e1, BDPMProbModel.eval₁_sim,
        BDFourProbModel.toFourLukProbModel_e, BDFourProbModel.eval_sim]
      exact congrArg lukSim (classical_e1_toPrLuk2_eq_e C β)
  | .tri β => by
      rw [FourLukProbForm.toPrLuk2, BDPMProbModel.toPrLuk2Model_e1, BDPMProbModel.eval₁_tri,
        BDFourProbModel.toFourLukProbModel_e, BDFourProbModel.eval_tri]
      exact congrArg lukTri (classical_e1_toPrLuk2_eq_e C β)
  | .imp β β' => by
      rw [FourLukProbForm.toPrLuk2, BDPMProbModel.toPrLuk2Model_e1, BDPMProbModel.eval₁_imp,
        BDFourProbModel.toFourLukProbModel_e, BDFourProbModel.eval_imp]
      exact congrArg₂ lukImp (classical_e1_toPrLuk2_eq_e C β) (classical_e1_toPrLuk2_eq_e C β')

/-- Faithful embedding theorem for validity: $\alpha$ is
$\mathsf{Pr}^{\mathrm{\L}^2}_\triangle$-valid iff $(\alpha^\neg)^{\mathbf{4}}$ is
$\mathbf{4}\mathsf{Pr}^{\mathrm{\L}_\triangle}$-valid. -/
theorem prLuk2Valid_iff_fourLukProbValid {V : Type u} (α : PrLuk2Form V) :
    PrLuk2Valid α ↔ FourLukProbValid α.posNNF.toFour := by
  rw [prLuk2Valid_iff_forall_e1_eq_one, fourLukProbValid_def]
  constructor
  · intro h W _ M
    obtain ⟨C, hC⟩ := fourLukProbModel_exists_classical M
    rw [← hC α.posNNF.toFour, classical_e_toFour_eq_e1 C (PrLuk2Form.isNegFree_posNNF α),
      C.toBDPMProbModel.toPrLuk2Model.e1_posNNF]
    exact h (V → Bool × Bool) C.toBDPMProbModel.toPrLuk2Model
  · intro h W _ M
    obtain ⟨C, hC⟩ := prLuk2Model_exists_classical M
    have he1 : C.toBDPMProbModel.toPrLuk2Model.e1 α = M.e1 α := congrArg Prod.fst (hC α)
    rw [← he1, ← C.toBDPMProbModel.toPrLuk2Model.e1_posNNF,
      ← classical_e_toFour_eq_e1 C (PrLuk2Form.isNegFree_posNNF α)]
    exact h (V → Bool × Bool) C.toBDFourProbModel.toFourLukProbModel

/-- Faithful embedding theorem for satisfiability: $\alpha$ is satisfiable iff
$(\alpha^\neg)^{\mathbf{4}}$ is. -/
theorem prLuk2Satisfiable_iff_fourLukProbSatisfiable {V : Type u} (α : PrLuk2Form V) :
    PrLuk2Satisfiable α ↔ FourLukProbSatisfiable α.posNNF.toFour := by
  constructor
  · rintro ⟨W, _, M, hsat⟩
    obtain ⟨C, hC⟩ := prLuk2Model_exists_classical M
    refine ⟨V → Bool × Bool, inferInstance, C.toBDFourProbModel.toFourLukProbModel, ?_⟩
    rw [classical_e_toFour_eq_e1 C (PrLuk2Form.isNegFree_posNNF α),
      C.toBDPMProbModel.toPrLuk2Model.e1_posNNF]
    exact (congrArg Prod.fst (hC α)).trans hsat
  · rintro ⟨W, _, M, hsat⟩
    obtain ⟨C, hC⟩ := fourLukProbModel_exists_classical M
    refine ⟨V → Bool × Bool, inferInstance, C.toBDPMProbModel.toPrLuk2Model, ?_⟩
    rw [← C.toBDPMProbModel.toPrLuk2Model.e1_posNNF,
      ← classical_e_toFour_eq_e1 C (PrLuk2Form.isNegFree_posNNF α)]
    exact (hC α.posNNF.toFour).trans hsat

/-- Faithful embedding theorem for validity: $\beta$ is
$\mathbf{4}\mathsf{Pr}^{\mathrm{\L}_\triangle}$-valid iff $\beta^\pm$ is
$\mathsf{Pr}^{\mathrm{\L}^2}_\triangle$-valid. -/
theorem fourLukProbValid_iff_prLuk2Valid {V : Type u} (β : FourLukProbForm V) :
    FourLukProbValid β ↔ PrLuk2Valid β.toPrLuk2 := by
  rw [fourLukProbValid_def, prLuk2Valid_iff_forall_e1_eq_one]
  constructor
  · intro h W _ M
    obtain ⟨C, hC⟩ := prLuk2Model_exists_classical M
    have he1 : C.toBDPMProbModel.toPrLuk2Model.e1 β.toPrLuk2 = M.e1 β.toPrLuk2 :=
      congrArg Prod.fst (hC β.toPrLuk2)
    rw [← he1, classical_e1_toPrLuk2_eq_e C β]
    exact h (V → Bool × Bool) C.toBDFourProbModel.toFourLukProbModel
  · intro h W _ M
    obtain ⟨C, hC⟩ := fourLukProbModel_exists_classical M
    rw [← hC β, ← classical_e1_toPrLuk2_eq_e C β]
    exact h (V → Bool × Bool) C.toBDPMProbModel.toPrLuk2Model

/-- Faithful embedding theorem for satisfiability: $\beta$ is satisfiable iff $\beta^\pm$ is. -/
theorem fourLukProbSatisfiable_iff_prLuk2Satisfiable {V : Type u} (β : FourLukProbForm V) :
    FourLukProbSatisfiable β ↔ PrLuk2Satisfiable β.toPrLuk2 := by
  constructor
  · rintro ⟨W, _, M, hsat⟩
    obtain ⟨C, hC⟩ := fourLukProbModel_exists_classical M
    refine ⟨V → Bool × Bool, inferInstance, C.toBDPMProbModel.toPrLuk2Model, ?_⟩
    rw [classical_e1_toPrLuk2_eq_e C β]; exact (hC β).trans hsat
  · rintro ⟨W, _, M, hsat⟩
    obtain ⟨C, hC⟩ := prLuk2Model_exists_classical M
    refine ⟨V → Bool × Bool, inferInstance, C.toBDFourProbModel.toFourLukProbModel, ?_⟩
    rw [← classical_e1_toPrLuk2_eq_e C β]; exact (congrArg Prod.fst (hC β.toPrLuk2)).trans hsat

end Papers.arxiv_2303_04565
