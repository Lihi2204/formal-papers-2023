module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yakov Medvedovsky, Eran Treister, Tirza
   Routtenberg, "Efficient Graph Laplacian Estimation by Proximal Newton", arXiv:2302.06434
   (v3), https://arxiv.org/abs/2302.06434. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.LogDet
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.LinearAlgebra.Matrix.Vec

import Mathlib.Analysis.Matrix.Order
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TauCeti.Analysis.Matrix.Frobenius

/-!
# Core Definitions for Proximal Newton Graph Laplacian Estimation (`arXiv:2302.06434v3`)

Canonical cones, pseudo-determinant, MCP penalty, objective functions, Laplacian parameterization
`\mathcal{P}` and its adjoint `\mathcal{P}^*`, Newton subproblem objectives, NLCG operators, and
stationarity predicates for Medvedovsky–Treister–Routtenberg (`arXiv:2302.06434v3`).

## Main declarations

- `connectedLaplacianSet`, `feasibleLaplacianSet`, `Jmat`: Laplacian feasible sets (`\eqref{Lc}`,
  `\eqref{Lc - 9}`) and rank-one centering matrix `\Jmat` (`\eqref{pseudoL}`).
- `mcpScalar`, `mcpDeriv`, `mcpSubdiff`, `mcpMatrixPenalty`, `mcpVecPenalty`: Minimax Concave
  Penalty (`\eqref{MCP}`, `\eqref{r mcp}`, `\eqref{rho_def}`, `\eqref{gMCP}`).
- `smoothObj`, `regularizedObj`, `regularizedObjEReal`, `pseudoDetObj`, `mcpObj`, `mcpObjEReal`,
  `newtonSubproblemObj`, `proxSubproblemObj`: penalized Gaussian MLE and proximal Newton
  subproblem objectives (`\eqref{minimization_problem_3}`, `\eqref{minimization problem 4}`,
  `\eqref{minimization problem final}`, `\eqref{eq:smooth_f}`, `\eqref{Newton Problem}`,
  `\eqref{eq:minimization problem G}`).
- `lowerTriIndex`, `lowerTriEquiv`, `laplacianParam`, `laplacianParamAdjoint`, `upperTriVec`,
  `paramNewtonObj`, `freeSet`, `precondDiag`, `nlcgProj`: Laplacian parameterization (Definition 1)
  and inner NLCG ingredients (`\eqref{Newton Problem 2}`, `\eqref{free set}`, `\eqref{proj}`,
  `\eqref{eq:adjoint P}`, `\eqref{Hkk 3}`).
- `StationaryPoint`, `paperSubZeroF`: canonical variational KKT stationarity over `\mathcal{F}`
  and literal `\eqref{eq:sub_zero_F}`.

## Source correspondence

Corresponds to Sections 2–3 and Appendices A–D of
`paper_AISTATS2024_CameraReady_476.tex` (`arXiv:2302.06434v3`).

## Formalization notes

See `## Formalization Notes` in `Papers/arxiv_2302_06434/README.md` for `\eqref{eq:sub_zero_F}`
(`paper_AISTATS2024_CameraReady_476.tex:975-982`) and related stationarity/convergence notes.
-/

@[expose] public section

noncomputable section

namespace Optimization

/-- Coordinatewise decomposable penalty `∑ k, p (w k)` over a finite index set. -/
def cdfPenalty {κ : Type*} [Fintype κ] (p : ℝ → ℝ) (w : κ → ℝ) : ℝ :=
  ∑ k : κ, p (w k)

lemma cdfPenalty_def {κ : Type*} [Fintype κ] (p : ℝ → ℝ) (w : κ → ℝ) :
    cdfPenalty p w = ∑ k : κ, p (w k) := rfl

end Optimization

namespace Matrix

/-- Pseudo-determinant of a real matrix `A`: the product of its nonzero eigenvalues when `A` is
Hermitian (symmetric), and `0` otherwise. -/
def pseudoDet {n : Type*} [Fintype n] [DecidableEq n] (A : Matrix n n ℝ) : ℝ := by
  letI := Classical.propDecidable A.IsHermitian
  exact if h : A.IsHermitian then
    ∏ i ∈ Finset.univ.filter (fun i ↦ h.eigenvalues i ≠ 0), h.eigenvalues i
  else 0

lemma IsHermitian.pseudoDet_eq_prod_eigenvalues {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℝ} (h : A.IsHermitian) :
    Matrix.pseudoDet A =
      ∏ i ∈ Finset.univ.filter (fun i ↦ h.eigenvalues i ≠ 0), h.eigenvalues i := by
  simp only [Matrix.pseudoDet, h, ↓reduceDIte]

lemma PosSemidef.pseudoDet_pos {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℝ} (h : A.PosSemidef) : 0 < Matrix.pseudoDet A := by
  rw [h.isHermitian.pseudoDet_eq_prod_eigenvalues]
  refine Finset.prod_pos fun i hi ↦ ?_
  have hne : h.isHermitian.eigenvalues i ≠ 0 := (Finset.mem_filter.mp hi).2
  exact lt_of_le_of_ne (h.eigenvalues_nonneg i) hne.symm

end Matrix

namespace Papers.arxiv_2302_06434

open scoped Matrix BigOperators Kronecker Matrix.Norms.Frobenius

/-! ### 1. Laplacian Cones, Centering Matrix, and Pseudo-Determinant -/

section LaplacianCones

/-- The rank-one centering matrix `(1 / p) \mathbf{1}\mathbf{1}^T` on `Fin p`. -/
def Jmat (p : ℕ) : Matrix (Fin p) (Fin p) ℝ :=
  ((p : ℝ)⁻¹) • Matrix.of fun _ _ ↦ (1 : ℝ)

lemma Jmat_def (p : ℕ) :
    Jmat p = ((p : ℝ)⁻¹) • Matrix.of fun _ _ ↦ (1 : ℝ) := rfl

@[simp]
lemma Jmat_apply (p : ℕ) (i j : Fin p) : Jmat p i j = (p : ℝ)⁻¹ := by
  simp [Jmat]

lemma isSymm_Jmat (p : ℕ) : (Jmat p).IsSymm := by
  ext i j; simp

lemma isHermitian_Jmat (p : ℕ) : (Jmat p).IsHermitian :=
  Matrix.isHermitian_iff_isSymm.mpr (isSymm_Jmat p)

lemma Jmat_mulVec_one (p : ℕ) (hp : 0 < p) : Jmat p *ᵥ (1 : Fin p → ℝ) = 1 := by
  ext i
  simp [Matrix.mulVec, dotProduct, Finset.sum_const, hp.ne']

lemma Jmat_mulVec_of_dotProduct_zero (p : ℕ) {v : Fin p → ℝ} (hv : (1 : Fin p → ℝ) ⬝ᵥ v = 0) :
    Jmat p *ᵥ v = 0 := by
  ext i
  have hvsum : ∑ j : Fin p, v j = 0 := by simpa [dotProduct] using hv
  simp [Matrix.mulVec, dotProduct, ← Finset.mul_sum, hvsum]

lemma Jmat_mul_self (p : ℕ) (hp : 0 < p) : Jmat p * Jmat p = Jmat p := by
  ext i j
  simp [Matrix.mul_apply, hp.ne']

lemma posSemidef_Jmat (p : ℕ) : (Jmat p).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (isHermitian_Jmat p) fun x ↦ ?_
  have hsum : star x ⬝ᵥ (Jmat p *ᵥ x) = (p : ℝ)⁻¹ * (∑ i : Fin p, x i) ^ 2 := by
    simp only [dotProduct, Matrix.mulVec, Jmat_apply, star_trivial, ← Finset.mul_sum,
      ← Finset.sum_mul]
    ring
  rw [hsum]
  positivity

/-- The set `\mathcal{L}` (`\eqref{Lc}`) of symmetric PSD graph Laplacians of connected graphs on
`p` vertices (off-diagonals nonpositive, zero row sums, rank `p - 1`). -/
def connectedLaplacianSet (p : ℕ) : Set (Matrix (Fin p) (Fin p) ℝ) :=
  {L | L.PosSemidef ∧ (∀ i j, i ≠ j → L i j ≤ 0) ∧ L *ᵥ 1 = 0 ∧ L.rank = p - 1}

lemma connectedLaplacianSet_def (p : ℕ) :
    connectedLaplacianSet p =
      {L | L.PosSemidef ∧ (∀ i j, i ≠ j → L i j ≤ 0) ∧ L *ᵥ 1 = 0 ∧ L.rank = p - 1} := rfl

@[simp]
lemma mem_connectedLaplacianSet_iff {p : ℕ} {L : Matrix (Fin p) (Fin p) ℝ} :
    L ∈ connectedLaplacianSet p ↔
      L.PosSemidef ∧ (∀ i j, i ≠ j → L i j ≤ 0) ∧ L *ᵥ 1 = 0 ∧ L.rank = p - 1 := Iff.rfl

/-- The relaxed feasible cone `\mathcal{F}` (`\eqref{Lc - 9}`): symmetric matrices with nonpositive
off-diagonal entries and zero row sums. -/
def feasibleLaplacianSet (p : ℕ) : Set (Matrix (Fin p) (Fin p) ℝ) :=
  {L | L.IsSymm ∧ (∀ i j, i ≠ j → L i j ≤ 0) ∧ L *ᵥ 1 = 0}

lemma feasibleLaplacianSet_def (p : ℕ) :
    feasibleLaplacianSet p = {L | L.IsSymm ∧ (∀ i j, i ≠ j → L i j ≤ 0) ∧ L *ᵥ 1 = 0} := rfl

@[simp]
lemma mem_feasibleLaplacianSet_iff {p : ℕ} {L : Matrix (Fin p) (Fin p) ℝ} :
    L ∈ feasibleLaplacianSet p ↔ L.IsSymm ∧ (∀ i j, i ≠ j → L i j ≤ 0) ∧ L *ᵥ 1 = 0 := Iff.rfl

lemma connectedLaplacianSet_subset_feasibleLaplacianSet (p : ℕ) :
    connectedLaplacianSet p ⊆ feasibleLaplacianSet p := fun _ hL ↦
  ⟨Matrix.isHermitian_iff_isSymm.mp hL.1.isHermitian, hL.2.1, hL.2.2.1⟩

lemma convex_feasibleLaplacianSet (p : ℕ) : Convex ℝ (feasibleLaplacianSet p) := by
  rintro A ⟨hAs, hAoff, hAone⟩ B ⟨hBs, hBoff, hBone⟩ a b ha hb _
  refine ⟨?_, fun i j hij ↦ ?_, ?_⟩
  · ext i j
    simp [Matrix.IsSymm.apply hAs, Matrix.IsSymm.apply hBs]
  · simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    exact add_nonpos (mul_nonpos_of_nonneg_of_nonpos ha (hAoff i j hij))
      (mul_nonpos_of_nonneg_of_nonpos hb (hBoff i j hij))
  · rw [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec, hAone, hBone,
      smul_zero, smul_zero, add_zero]

end LaplacianCones

/-! ### 2. MCP Penalty and Optimization Objectives -/

section PenaltiesAndObjectives

/-- Scalar minimax concave penalty `MCP(x; \gamma, \lambda)` (`\eqref{MCP}`). -/
def mcpScalar (γ lam x : ℝ) : ℝ :=
  if |x| ≤ γ * lam then lam * |x| - x ^ 2 / (2 * γ) else (1 / 2 : ℝ) * γ * lam ^ 2

lemma mcpScalar_def (γ lam x : ℝ) :
    mcpScalar γ lam x =
      if |x| ≤ γ * lam then lam * |x| - x ^ 2 / (2 * γ) else (1 / 2 : ℝ) * γ * lam ^ 2 := rfl

@[simp]
lemma mcpScalar_neg (γ lam x : ℝ) : mcpScalar γ lam (-x) = mcpScalar γ lam x := by
  simp [mcpScalar]

@[simp]
lemma mcpScalar_abs (γ lam x : ℝ) : mcpScalar γ lam |x| = mcpScalar γ lam x := by
  simp [mcpScalar]

@[simp]
lemma mcpScalar_zero (γ lam : ℝ) (hγ : 0 ≤ γ) (hlam : 0 ≤ lam) : mcpScalar γ lam 0 = 0 := by
  simp [mcpScalar, mul_nonneg hγ hlam]

lemma mcpScalar_of_le {γ lam x : ℝ} (hx : |x| ≤ γ * lam) :
    mcpScalar γ lam x = lam * |x| - x ^ 2 / (2 * γ) := by
  simp [mcpScalar, hx]

lemma mcpScalar_of_gt {γ lam x : ℝ} (hx : γ * lam < |x|) :
    mcpScalar γ lam x = (1 / 2 : ℝ) * γ * lam ^ 2 := by
  simp [mcpScalar, not_le.mpr hx]

lemma mcpScalar_nonneg {γ lam x : ℝ} (hγ : 0 < γ) (hlam : 0 ≤ lam) : 0 ≤ mcpScalar γ lam x := by
  by_cases hx : |x| ≤ γ * lam
  · rw [mcpScalar_of_le hx]
    have hsq : x ^ 2 = |x| ^ 2 := (sq_abs x).symm
    rw [hsq, show lam * |x| - |x| ^ 2 / (2 * γ) =
        |x| * (2 * γ * lam - |x|) / (2 * γ) by field_simp]
    exact div_nonneg (mul_nonneg (abs_nonneg _) (by nlinarith)) (by positivity)
  · rw [mcpScalar_of_gt (not_le.mp hx)]
    positivity

/-- Right-hand/interior derivative of `t ↦ mcpScalar γ lam t` on `[0, ∞)`. -/
def mcpDeriv (γ lam t : ℝ) : ℝ :=
  if t ≤ γ * lam then lam - t / γ else 0

lemma mcpDeriv_def (γ lam t : ℝ) :
    mcpDeriv γ lam t = if t ≤ γ * lam then lam - t / γ else 0 := rfl

lemma mcpDeriv_of_le {γ lam t : ℝ} (ht : t ≤ γ * lam) : mcpDeriv γ lam t = lam - t / γ := by
  simp [mcpDeriv, ht]

lemma mcpDeriv_of_gt {γ lam t : ℝ} (ht : γ * lam < t) : mcpDeriv γ lam t = 0 := by
  simp [mcpDeriv, not_le.mpr ht]

/-- Subdifferential `\partial MCP(x; \gamma, \lambda)` (`\eqref{gMCP}`). -/
def mcpSubdiff (γ lam x : ℝ) : Set ℝ :=
  if x = 0 then Set.Icc (-lam) lam
  else if |x| ≤ γ * lam then {lam * (if 0 < x then 1 else -1) - x / γ}
  else {0}

lemma mcpSubdiff_def (γ lam x : ℝ) :
    mcpSubdiff γ lam x =
      if x = 0 then Set.Icc (-lam) lam
      else if |x| ≤ γ * lam then {lam * (if 0 < x then 1 else -1) - x / γ}
      else {0} := rfl

/-- Off-diagonal matrix MCP penalty `\rho_{MCP}(L; \lambda)` (`\eqref{r mcp}`). -/
def mcpMatrixPenalty {n : Type*} [Fintype n] [DecidableEq n] (γ lam : ℝ)
    (L : Matrix n n ℝ) : ℝ :=
  ∑ i : n, ∑ j : n, if i ≠ j then mcpScalar γ lam (L i j) else 0

lemma mcpMatrixPenalty_def {n : Type*} [Fintype n] [DecidableEq n] (γ lam : ℝ)
    (L : Matrix n n ℝ) :
    mcpMatrixPenalty γ lam L = ∑ i : n, ∑ j : n, if i ≠ j then mcpScalar γ lam (L i j) else 0 := rfl

/-- Vector MCP penalty `\tilde{\rho}_{MCP}(w; \lambda)` (`\eqref{rho_def}`), reusing
`Optimization.cdfPenalty`. -/
def mcpVecPenalty {κ : Type*} [Fintype κ] (γ lam : ℝ) (w : κ → ℝ) : ℝ :=
  Optimization.cdfPenalty (mcpScalar γ lam) w

lemma mcpVecPenalty_def {κ : Type*} [Fintype κ] (γ lam : ℝ) (w : κ → ℝ) :
    mcpVecPenalty γ lam w = Optimization.cdfPenalty (mcpScalar γ lam) w := rfl

lemma mcpVecPenalty_eq_sum {κ : Type*} [Fintype κ] (γ lam : ℝ) (w : κ → ℝ) :
    mcpVecPenalty γ lam w = ∑ k : κ, mcpScalar γ lam (w k) := by
  simp [mcpVecPenalty_def, Optimization.cdfPenalty_def]

/-- Smooth Gaussian MLE objective `f(L) = \mathrm{Tr}(L S) - \log |L + J|` (`\eqref{eq:smooth_f}`).
-/
def smoothObj (p : ℕ) (S L : Matrix (Fin p) (Fin p) ℝ) : ℝ :=
  (L * S).trace - Real.log (L + Jmat p).det

lemma smoothObj_def (p : ℕ) (S L : Matrix (Fin p) (Fin p) ℝ) :
    smoothObj p S L = (L * S).trace - Real.log (L + Jmat p).det := rfl

/-- General regularized MLE objective over `\mathcal{F}` (`\eqref{minimization problem 4}`). -/
def regularizedObj (p : ℕ) (S : Matrix (Fin p) (Fin p) ℝ)
    (rho : Matrix (Fin p) (Fin p) ℝ → ℝ) (L : Matrix (Fin p) (Fin p) ℝ) : ℝ :=
  (L * S).trace - Real.log (L + Jmat p).det + rho L

lemma regularizedObj_def (p : ℕ) (S : Matrix (Fin p) (Fin p) ℝ)
    (rho : Matrix (Fin p) (Fin p) ℝ → ℝ) (L : Matrix (Fin p) (Fin p) ℝ) :
    regularizedObj p S rho L = (L * S).trace - Real.log (L + Jmat p).det + rho L := rfl

/-- Extended-real barrier version of `\eqref{minimization problem 4}`, assigning `⊤` when
`L + Jmat p` is not positive definite (`paper_AISTATS2024_CameraReady_476.tex:774`). -/
def regularizedObjEReal (p : ℕ) (S : Matrix (Fin p) (Fin p) ℝ)
    (rho : Matrix (Fin p) (Fin p) ℝ → ℝ) (L : Matrix (Fin p) (Fin p) ℝ) : EReal :=
  ((L * S).trace : EReal) + Matrix.negLogDetEReal (L + Jmat p) + (rho L : EReal)

lemma regularizedObjEReal_def (p : ℕ) (S : Matrix (Fin p) (Fin p) ℝ)
    (rho : Matrix (Fin p) (Fin p) ℝ → ℝ) (L : Matrix (Fin p) (Fin p) ℝ) :
    regularizedObjEReal p S rho L =
      ((L * S).trace : EReal) + Matrix.negLogDetEReal (L + Jmat p) + (rho L : EReal) := rfl

@[simp]
lemma regularizedObjEReal_of_posDef {p : ℕ} (S : Matrix (Fin p) (Fin p) ℝ)
    (rho : Matrix (Fin p) (Fin p) ℝ → ℝ) {L : Matrix (Fin p) (Fin p) ℝ}
    (hpd : (L + Jmat p).PosDef) :
    regularizedObjEReal p S rho L = (regularizedObj p S rho L : EReal) := by
  rw [regularizedObjEReal_def, Matrix.negLogDetEReal_of_posDef hpd, regularizedObj_def]
  simp [sub_eq_add_neg, add_assoc]

@[simp]
lemma regularizedObjEReal_of_not_posDef {p : ℕ} (S : Matrix (Fin p) (Fin p) ℝ)
    (rho : Matrix (Fin p) (Fin p) ℝ → ℝ) {L : Matrix (Fin p) (Fin p) ℝ}
    (hnpd : ¬ (L + Jmat p).PosDef) :
    regularizedObjEReal p S rho L = ⊤ := by
  rw [regularizedObjEReal_def, Matrix.negLogDetEReal_of_not_posDef hnpd,
    EReal.coe_add_top, EReal.top_add_coe]

/-- Pseudo-determinant objective over `\mathcal{L}` (`\eqref{minimization_problem_3}`), using
canonical `Matrix.pseudoDet` (`PaperLib.LinearAlgebra.PseudoDet.Basic`). -/
def pseudoDetObj (p : ℕ) (S : Matrix (Fin p) (Fin p) ℝ)
    (rho : Matrix (Fin p) (Fin p) ℝ → ℝ) (L : Matrix (Fin p) (Fin p) ℝ) : ℝ :=
  (L * S).trace - Real.log (Matrix.pseudoDet L) + rho L

lemma pseudoDetObj_def (p : ℕ) (S : Matrix (Fin p) (Fin p) ℝ)
    (rho : Matrix (Fin p) (Fin p) ℝ → ℝ) (L : Matrix (Fin p) (Fin p) ℝ) :
    pseudoDetObj p S rho L = (L * S).trace - Real.log (Matrix.pseudoDet L) + rho L := rfl

/-- Target MCP-penalized MLE objective `F(L)` (`\eqref{minimization problem final}`). -/
def mcpObj (p : ℕ) (S : Matrix (Fin p) (Fin p) ℝ) (γ lam : ℝ)
    (L : Matrix (Fin p) (Fin p) ℝ) : ℝ :=
  smoothObj p S L + mcpMatrixPenalty γ lam L

lemma mcpObj_def (p : ℕ) (S : Matrix (Fin p) (Fin p) ℝ) (γ lam : ℝ)
    (L : Matrix (Fin p) (Fin p) ℝ) :
    mcpObj p S γ lam L = smoothObj p S L + mcpMatrixPenalty γ lam L := rfl

lemma mcpObj_eq_regularizedObj (p : ℕ) (S : Matrix (Fin p) (Fin p) ℝ) (γ lam : ℝ) :
    mcpObj p S γ lam = regularizedObj p S (mcpMatrixPenalty γ lam) := rfl

/-- Extended-real barrier form of `mcpObj` (`⊤` when `L + Jmat p` is not positive definite). -/
def mcpObjEReal (p : ℕ) (S : Matrix (Fin p) (Fin p) ℝ) (γ lam : ℝ)
    (L : Matrix (Fin p) (Fin p) ℝ) : EReal :=
  regularizedObjEReal p S (mcpMatrixPenalty γ lam) L

lemma mcpObjEReal_def (p : ℕ) (S : Matrix (Fin p) (Fin p) ℝ) (γ lam : ℝ)
    (L : Matrix (Fin p) (Fin p) ℝ) :
    mcpObjEReal p S γ lam L = regularizedObjEReal p S (mcpMatrixPenalty γ lam) L := rfl

/-- Proximal Newton subproblem objective (`\eqref{Newton Problem}`). -/
def newtonSubproblemObj (p : ℕ) (S L Q eps Δ : Matrix (Fin p) (Fin p) ℝ) (γ lam : ℝ) : ℝ :=
  smoothObj p S L + (Δ * (S - Q)).trace + (1 / 2 : ℝ) * (Δ * Q * Δ * Q).trace +
    (1 / 2 : ℝ) * ‖Matrix.hadamard eps Δ‖ ^ 2 + mcpMatrixPenalty γ lam (L + Δ)

lemma newtonSubproblemObj_def (p : ℕ) (S L Q eps Δ : Matrix (Fin p) (Fin p) ℝ) (γ lam : ℝ) :
    newtonSubproblemObj p S L Q eps Δ γ lam =
      smoothObj p S L + (Δ * (S - Q)).trace + (1 / 2 : ℝ) * (Δ * Q * Δ * Q).trace +
        (1 / 2 : ℝ) * ‖Matrix.hadamard eps Δ‖ ^ 2 + mcpMatrixPenalty γ lam (L + Δ) := rfl

/-- General proximal quadratic subproblem objective `G(\Delta)`
(`\eqref{eq:minimization problem G}`). -/
def proxSubproblemObj (p : ℕ) (S L : Matrix (Fin p) (Fin p) ℝ)
    (M : Matrix (Fin p × Fin p) (Fin p × Fin p) ℝ) (γ lam : ℝ)
    (Δ : Matrix (Fin p) (Fin p) ℝ) : ℝ :=
  smoothObj p S L + (Δ * (S - (L + Jmat p)⁻¹)).trace +
    (1 / 2 : ℝ) * (Δ.vec ⬝ᵥ M *ᵥ Δ.vec) + mcpMatrixPenalty γ lam (L + Δ)

lemma proxSubproblemObj_def (p : ℕ) (S L : Matrix (Fin p) (Fin p) ℝ)
    (M : Matrix (Fin p × Fin p) (Fin p × Fin p) ℝ) (γ lam : ℝ)
    (Δ : Matrix (Fin p) (Fin p) ℝ) :
    proxSubproblemObj p S L M γ lam Δ =
      smoothObj p S L + (Δ * (S - (L + Jmat p)⁻¹)).trace +
        (1 / 2 : ℝ) * (Δ.vec ⬝ᵥ M *ᵥ Δ.vec) + mcpMatrixPenalty γ lam (L + Δ) := rfl

end PenaltiesAndObjectives

/-! ### 3. Laplacian Parameterization (Definition 1) and NLCG Primitives -/

section Parameterization

/-- Zero-based column-major index `k = (i - j - 1) + j * (2p - j - 1) / 2` corresponding to
Definition 1 (`\label{DEF2}`, `paper_AISTATS2024_CameraReady_476.tex:407`). -/
def lowerTriIndex (p : ℕ) (i j : Fin p) : ℕ :=
  (i.1 - j.1 - 1) + j.1 * (2 * p - j.1 - 1) / 2

lemma lowerTriIndex_def (p : ℕ) (i j : Fin p) :
    lowerTriIndex p i j = (i.1 - j.1 - 1) + j.1 * (2 * p - j.1 - 1) / 2 := rfl

private lemma triPrefix_succ (p j : ℕ) (hj : j < p) :
    (j + 1) * (2 * p - (j + 1) - 1) / 2 = j * (2 * p - j - 1) / 2 + (p - 1 - j) := by
  have heven : ∀ k ≤ p, 2 ∣ k * (2 * p - k - 1) := by
    intro k hk
    rcases Nat.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
    · exact ⟨m * (2 * p - (m + m) - 1), by ring⟩
    · have hsub : 2 * p - (2 * m + 1) - 1 = 2 * (p - m - 1) := by omega
      rw [hsub]
      exact ⟨(2 * m + 1) * (p - m - 1), by ring⟩
  have hd1 := heven (j + 1) hj
  have hd2 := heven j hj.le
  have hmul : (j + 1) * (2 * p - (j + 1) - 1) = j * (2 * p - j - 1) + 2 * (p - 1 - j) := by
    have h1 : 2 * p - (j + 1) - 1 = 2 * p - j - 2 := by omega
    rw [h1]
    rcases Nat.exists_eq_add_of_le (show j + 2 ≤ 2 * p by omega) with ⟨d, hd⟩
    have hb : 2 * p - j - 1 = d + 1 := by omega
    have hc : 2 * p - j - 2 = d := by omega
    have h2 : 2 * (p - 1 - j) + j = d := by omega
    rw [hb, hc, ← h2]
    ring
  omega

private lemma triPrefix_mono {p a b : ℕ} (hab : a ≤ b) (hb : b ≤ p) :
    a * (2 * p - a - 1) / 2 ≤ b * (2 * p - b - 1) / 2 := by
  induction hab with
  | refl => exact le_rfl
  | @step c hbc ih =>
    exact (ih (by omega)).trans (by
      rw [triPrefix_succ p c (by omega)]
      exact Nat.le_add_right _ _)

lemma lowerTriIndex_lt {p : ℕ} {i j : Fin p} (hij : j < i) :
    lowerTriIndex p i j < p * (p - 1) / 2 := by
  have hj : j.1 < p := j.2
  have hlt1 : lowerTriIndex p i j < (j.1 + 1) * (2 * p - (j.1 + 1) - 1) / 2 := by
    rw [lowerTriIndex_def, triPrefix_succ p j.1 hj]
    have hij' : j.1 < i.1 := hij
    omega
  have hle2 : (j.1 + 1) * (2 * p - (j.1 + 1) - 1) / 2 ≤ p * (2 * p - p - 1) / 2 :=
    triPrefix_mono (Nat.succ_le_of_lt hj) le_rfl
  have hp : p * (2 * p - p - 1) / 2 = p * (p - 1) / 2 := by
    congr 2; omega
  exact hlt1.trans_le (hle2.trans_eq hp)

lemma lowerTriIndex_injective (p : ℕ) :
    Function.Injective (fun x : {x : Fin p × Fin p // x.2 < x.1} ↦
      (⟨lowerTriIndex p x.1.1 x.1.2, lowerTriIndex_lt x.2⟩ : Fin (p * (p - 1) / 2))) := by
  rintro ⟨p₁, hij₁⟩ ⟨p₂, hij₂⟩ h
  rcases p₁ with ⟨i₁, j₁⟩
  rcases p₂ with ⟨i₂, j₂⟩
  have hv : lowerTriIndex p i₁ j₁ = lowerTriIndex p i₂ j₂ := congrArg Fin.val h
  have hj_eq : j₁.1 = j₂.1 := by
    by_contra hjne
    rcases lt_or_gt_of_ne hjne with hjlt | hjgt
    · have h1 : lowerTriIndex p i₁ j₁ < (j₁.1 + 1) * (2 * p - (j₁.1 + 1) - 1) / 2 := by
        rw [lowerTriIndex_def, triPrefix_succ p j₁.1 j₁.2]
        have : j₁.1 < i₁.1 := hij₁
        omega
      have h2 : (j₁.1 + 1) * (2 * p - (j₁.1 + 1) - 1) / 2 ≤ lowerTriIndex p i₂ j₂ := by
        have hmono := triPrefix_mono (show j₁.1 + 1 ≤ j₂.1 from hjlt) j₂.2.le
        rw [lowerTriIndex_def]
        omega
      omega
    · have h1 : lowerTriIndex p i₂ j₂ < (j₂.1 + 1) * (2 * p - (j₂.1 + 1) - 1) / 2 := by
        rw [lowerTriIndex_def, triPrefix_succ p j₂.1 j₂.2]
        have : j₂.1 < i₂.1 := hij₂
        omega
      have h2 : (j₂.1 + 1) * (2 * p - (j₂.1 + 1) - 1) / 2 ≤ lowerTriIndex p i₁ j₁ := by
        have hmono := triPrefix_mono (show j₂.1 + 1 ≤ j₁.1 from hjgt) j₁.2.le
        rw [lowerTriIndex_def]
        omega
      omega
  have hi_eq : i₁.1 = i₂.1 := by
    rw [lowerTriIndex_def, lowerTriIndex_def, hj_eq] at hv
    have hlt₁ : j₁.1 < i₁.1 := hij₁
    have hlt₂ : j₂.1 < i₂.1 := hij₂
    omega
  exact Subtype.ext (Prod.ext (Fin.ext hi_eq) (Fin.ext hj_eq))

lemma card_lowerTri (p : ℕ) :
    Fintype.card {x : Fin p × Fin p // x.2 < x.1} = p * (p - 1) / 2 := by
  classical
  have hdisj :
      Disjoint (Finset.univ.filter fun x : Fin p × Fin p ↦ x.2 < x.1)
        (Finset.univ.filter fun x : Fin p × Fin p ↦ x.1 < x.2) := by
    rw [Finset.disjoint_filter]
    intro x _ h1 h2
    exact (lt_asymm h1 h2).elim
  have h12 :
      ((Finset.univ.filter fun x : Fin p × Fin p ↦ x.2 < x.1) ∪
          (Finset.univ.filter fun x : Fin p × Fin p ↦ x.1 < x.2)).card +
        (Finset.univ.filter fun x : Fin p × Fin p ↦ x.1 = x.2).card = p * p := by
    have hunion :
        ((Finset.univ.filter fun x : Fin p × Fin p ↦ x.2 < x.1) ∪
            (Finset.univ.filter fun x : Fin p × Fin p ↦ x.1 < x.2)) ∪
          (Finset.univ.filter fun x : Fin p × Fin p ↦ x.1 = x.2) = Finset.univ := by
      ext ⟨a, b⟩
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun _ ↦ trivial, fun _ ↦ by
        rcases lt_trichotomy b a with h | h | h
        · exact Or.inl (Or.inl h)
        · exact Or.inr h.symm
        · exact Or.inl (Or.inr h)⟩
    have hdisj3 :
        Disjoint
          ((Finset.univ.filter fun x : Fin p × Fin p ↦ x.2 < x.1) ∪
            (Finset.univ.filter fun x : Fin p × Fin p ↦ x.1 < x.2))
          (Finset.univ.filter fun x : Fin p × Fin p ↦ x.1 = x.2) := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at hx1 hx2
      rcases hx1 with h | h <;> rw [hx2] at h <;> exact lt_irrefl _ h
    rw [← Finset.card_union_of_disjoint hdisj3, hunion, Finset.card_univ, Fintype.card_prod,
      Fintype.card_fin]
  have hswap :
      (Finset.univ.filter fun x : Fin p × Fin p ↦ x.1 < x.2).card =
        (Finset.univ.filter fun x : Fin p × Fin p ↦ x.2 < x.1).card := by
    refine Finset.card_bij (fun x _ ↦ (x.2, x.1)) ?_ ?_ ?_
    · intro x hx; simpa using hx
    · intro x _ y _ h; exact Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h)
    · intro x hx; exact ⟨(x.2, x.1), by simpa using hx, rfl⟩
  have hdiag : (Finset.univ.filter fun x : Fin p × Fin p ↦ x.1 = x.2).card = p := by
    refine (Finset.card_bij (fun i _ ↦ (i, i)) ?_ ?_ ?_).symm.trans (Fintype.card_fin p)
    · intro i _; simp
    · intro i _ j _ h; exact congrArg Prod.fst h
    · intro ⟨a, b⟩ h; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h
      exact ⟨a, Finset.mem_univ a, by ext <;> simp [h]⟩
  rw [Finset.card_union_of_disjoint hdisj, hswap, hdiag, ← two_mul] at h12
  rcases p with _ | q
  · simp
  · have hq : 2 * (Finset.univ.filter fun x : Fin (q + 1) × Fin (q + 1) ↦ x.2 < x.1).card =
        (q + 1) * q := by
      have : (q + 1) * (q + 1) = (q + 1) * q + (q + 1) := by ring
      omega
    rw [Fintype.card_subtype, Nat.succ_sub_one, ← hq, Nat.mul_div_right _ zero_lt_two]

/-- Explicit column-major bijection `{(i, j) : Fin p × Fin p // j < i} \simeq Fin (p * (p - 1) / 2)`
of Definition 1 (`\label{DEF2}`, `paper_AISTATS2024_CameraReady_476.tex:395-408`). -/
def lowerTriEquiv (p : ℕ) : {x : Fin p × Fin p // x.2 < x.1} ≃ Fin (p * (p - 1) / 2) :=
  Equiv.ofBijective
    (fun x ↦ ⟨lowerTriIndex p x.1.1 x.1.2, lowerTriIndex_lt x.2⟩)
    ((Fintype.bijective_iff_injective_and_card _).mpr
      ⟨lowerTriIndex_injective p, by rw [card_lowerTri, Fintype.card_fin]⟩)

lemma lowerTriEquiv_apply (p : ℕ) (x : {x : Fin p × Fin p // x.2 < x.1}) :
    (lowerTriEquiv p x).1 = lowerTriIndex p x.1.1 x.1.2 := rfl

/-- Linear parameterization `\mathcal{P}: \mathbb{R}^{p(p-1)/2} \to \mathbb{R}^{p \times p}`
mapping a weight vector `w` to the corresponding Laplacian matrix
(Definition 1, `\eqref{Lx matrix}`). -/
def laplacianParam (p : ℕ) : (Fin (p * (p - 1) / 2) → ℝ) →ₗ[ℝ] Matrix (Fin p) (Fin p) ℝ where
  toFun w := Matrix.of fun i j ↦
    if hij : j < i then -w (lowerTriEquiv p ⟨(i, j), hij⟩)
    else if hji : i < j then -w (lowerTriEquiv p ⟨(j, i), hji⟩)
    else ∑ l : Fin p, if hlt : l < i then w (lowerTriEquiv p ⟨(i, l), hlt⟩)
      else if hgt : i < l then w (lowerTriEquiv p ⟨(l, i), hgt⟩) else 0
  map_add' u v := by
    ext i j
    simp only [Matrix.add_apply, Matrix.of_apply, Pi.add_apply]
    split_ifs
    · ring
    · ring
    · rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      split_ifs <;> ring
  map_smul' c u := by
    ext i j
    simp only [Matrix.smul_apply, Matrix.of_apply, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    split_ifs
    · ring
    · ring
    · rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      split_ifs <;> ring

lemma laplacianParam_apply_of_gt {p : ℕ} (w : Fin (p * (p - 1) / 2) → ℝ) {i j : Fin p}
    (hij : j < i) :
    laplacianParam p w i j = -w (lowerTriEquiv p ⟨(i, j), hij⟩) := by
  simp [laplacianParam, hij]

lemma laplacianParam_apply_of_lt {p : ℕ} (w : Fin (p * (p - 1) / 2) → ℝ) {i j : Fin p}
    (hij : i < j) :
    laplacianParam p w i j = -w (lowerTriEquiv p ⟨(j, i), hij⟩) := by
  have hnot : ¬ j < i := not_lt.mpr hij.le
  simp [laplacianParam, hnot, hij]

lemma laplacianParam_diag {p : ℕ} (w : Fin (p * (p - 1) / 2) → ℝ) (i : Fin p) :
    laplacianParam p w i i =
      ∑ l : Fin p, if hlt : l < i then w (lowerTriEquiv p ⟨(i, l), hlt⟩)
        else if hgt : i < l then w (lowerTriEquiv p ⟨(l, i), hgt⟩) else 0 := by
  simp [laplacianParam]

/-- Adjoint linear operator `\mathcal{P}^*: \mathbb{R}^{p \times p} \to \mathbb{R}^{p(p-1)/2}`
given by `[\mathcal{P}^*(Y)]_k = Y_{ii} + Y_{jj} - Y_{ij} - Y_{ji}` (`\eqref{eq:adjoint P}`). -/
def laplacianParamAdjoint (p : ℕ) : Matrix (Fin p) (Fin p) ℝ →ₗ[ℝ] (Fin (p * (p - 1) / 2) → ℝ)
    where
  toFun Y k :=
    let ij := (lowerTriEquiv p).symm k
    Y ij.1.1 ij.1.1 + Y ij.1.2 ij.1.2 - Y ij.1.1 ij.1.2 - Y ij.1.2 ij.1.1
  map_add' A B := by ext k; dsimp only [Matrix.add_apply, Pi.add_apply]; ring
  map_smul' c A := by ext k; dsimp only [Matrix.smul_apply, Pi.smul_apply, smul_eq_mul,
    RingHom.id_apply]; ring

lemma laplacianParamAdjoint_apply (p : ℕ) (Y : Matrix (Fin p) (Fin p) ℝ)
    (k : Fin (p * (p - 1) / 2)) :
    let ij := (lowerTriEquiv p).symm k
    laplacianParamAdjoint p Y k =
      Y ij.1.1 ij.1.1 + Y ij.1.2 ij.1.2 - Y ij.1.1 ij.1.2 - Y ij.1.2 ij.1.1 := rfl

/-- Vectorization `\tilde{\varepsilon}` of the strict lower/upper triangle of a symmetric matrix
(`paper_AISTATS2024_CameraReady_476.tex:425`, `\eqref{Newton Problem 2}`). -/
def upperTriVec {p : ℕ} (M : Matrix (Fin p) (Fin p) ℝ) : Fin (p * (p - 1) / 2) → ℝ :=
  fun k ↦
    let ij := (lowerTriEquiv p).symm k
    M ij.1.1 ij.1.2

lemma upperTriVec_apply {p : ℕ} (M : Matrix (Fin p) (Fin p) ℝ) (k : Fin (p * (p - 1) / 2)) :
    upperTriVec M k = M ((lowerTriEquiv p).symm k).1.1 ((lowerTriEquiv p).symm k).1.2 := rfl

/-- Vector-parameterized Newton subproblem objective `f_N(\delta)` (`\eqref{Newton Problem 2}`). -/
def paramNewtonObj (p : ℕ) (S Q : Matrix (Fin p) (Fin p) ℝ)
    (epsTilde w : Fin (p * (p - 1) / 2) → ℝ) (γ lam : ℝ)
    (delta : Fin (p * (p - 1) / 2) → ℝ) : ℝ :=
  ((laplacianParam p delta) * (S - Q)).trace +
    (∑ k : Fin (p * (p - 1) / 2), (epsTilde k * delta k) ^ 2) +
    (1 / 2 : ℝ) * ((laplacianParam p delta) * Q * (laplacianParam p delta) * Q).trace +
    2 * mcpVecPenalty γ lam (w + delta)

lemma paramNewtonObj_def (p : ℕ) (S Q : Matrix (Fin p) (Fin p) ℝ)
    (epsTilde w : Fin (p * (p - 1) / 2) → ℝ) (γ lam : ℝ)
    (delta : Fin (p * (p - 1) / 2) → ℝ) :
    paramNewtonObj p S Q epsTilde w γ lam delta =
      ((laplacianParam p delta) * (S - Q)).trace +
        (∑ k : Fin (p * (p - 1) / 2), (epsTilde k * delta k) ^ 2) +
        (1 / 2 : ℝ) * ((laplacianParam p delta) * Q * (laplacianParam p delta) * Q).trace +
        2 * mcpVecPenalty γ lam (w + delta) := rfl

/-- The free set `\mathbf{Free}(L)` (`\eqref{free set}`): indices `k` corresponding to `(i, j)`
with `L_{i,j} \ne 0` or `[S - Q]_{i,j} > \lambda`. -/
def freeSet (p : ℕ) (S L Q : Matrix (Fin p) (Fin p) ℝ) (lam : ℝ) :
    Set (Fin (p * (p - 1) / 2)) :=
  {k | let ij := (lowerTriEquiv p).symm k
    L ij.1.1 ij.1.2 ≠ 0 ∨ lam < (S - Q) ij.1.1 ij.1.2}

lemma freeSet_def (p : ℕ) (S L Q : Matrix (Fin p) (Fin p) ℝ) (lam : ℝ) :
    freeSet p S L Q lam =
      {k | let ij := (lowerTriEquiv p).symm k
        L ij.1.1 ij.1.2 ≠ 0 ∨ lam < (S - Q) ij.1.1 ij.1.2} := rfl

@[simp]
lemma mem_freeSet_iff (p : ℕ) (S L Q : Matrix (Fin p) (Fin p) ℝ) (lam : ℝ)
    (k : Fin (p * (p - 1) / 2)) :
    k ∈ freeSet p S L Q lam ↔
      let ij := (lowerTriEquiv p).symm k
      L ij.1.1 ij.1.2 ≠ 0 ∨ lam < (S - Q) ij.1.1 ij.1.2 := Iff.rfl

/-- Diagonal Hessian entry `D_{k,k} = (Q_{ii} + Q_{jj} - 2 Q_{ij})^2 + \tilde{\varepsilon}_k^2`
(`paper_AISTATS2024_CameraReady_476.tex:484-486, 912-919`, `\eqref{Hkk 3}`). -/
def precondDiag (p : ℕ) (Q : Matrix (Fin p) (Fin p) ℝ)
    (epsTilde : Fin (p * (p - 1) / 2) → ℝ) : Fin (p * (p - 1) / 2) → ℝ :=
  fun k ↦
    let ij := (lowerTriEquiv p).symm k
    (Q ij.1.1 ij.1.1 + Q ij.1.2 ij.1.2 - 2 * Q ij.1.1 ij.1.2) ^ 2 + (epsTilde k) ^ 2

lemma precondDiag_def (p : ℕ) (Q : Matrix (Fin p) (Fin p) ℝ)
    (epsTilde : Fin (p * (p - 1) / 2) → ℝ) (k : Fin (p * (p - 1) / 2)) :
    let ij := (lowerTriEquiv p).symm k
    precondDiag p Q epsTilde k =
      (Q ij.1.1 ij.1.1 + Q ij.1.2 ij.1.2 - 2 * Q ij.1.1 ij.1.2) ^ 2 + (epsTilde k) ^ 2 := rfl

/-- Euclidean projection onto `\{\delta : \delta + w \ge 0\}` (`\eqref{proj}`):
`\Pi_{v+w \ge 0}(v) = \max(v, -w)`. -/
def nlcgProj {κ : Type*} (w v : κ → ℝ) : κ → ℝ :=
  fun k ↦ max (v k) (-w k)

lemma nlcgProj_def {κ : Type*} (w v : κ → ℝ) :
    nlcgProj w v = fun k ↦ max (v k) (-w k) := rfl

@[simp]
lemma nlcgProj_apply {κ : Type*} (w v : κ → ℝ) (k : κ) :
    nlcgProj w v k = max (v k) (-w k) := rfl

end Parameterization

/-! ### 4. Stationarity and KKT Optimality Conditions -/

section Stationarity

/-- Variational (Clarke/subdifferential) KKT stationarity condition for
`\eqref{minimization problem final}` over `\mathcal{F}`, equivalent in parameterized weights
`w \ge 0` to: `\forall k` corresponding to `i > j`, `[P^*(S - Q)]_k + 2 \tilde{g}_k \ge 0` and
`w_k > 0 \implies [P^*(S - Q)]_k + 2 \tilde{g}_k = 0`, where `\tilde{g}_k \in \partial MCP(w_k)`
(cf. `\eqref{eq:sub_zero_F}` corrected by accounting for the diagonal coupling `\mathcal{P}^*`).
-/
def StationaryPoint (p : ℕ) (S : Matrix (Fin p) (Fin p) ℝ) (γ lam : ℝ)
    (L : Matrix (Fin p) (Fin p) ℝ) : Prop :=
  L ∈ feasibleLaplacianSet p ∧ (L + Jmat p).PosDef ∧
    ∃ g : Fin (p * (p - 1) / 2) → ℝ,
      (∀ k, g k ∈ mcpSubdiff γ lam (-L ((lowerTriEquiv p).symm k).1.1
        ((lowerTriEquiv p).symm k).1.2)) ∧
      (∀ k,
        let ij := (lowerTriEquiv p).symm k
        0 ≤ laplacianParamAdjoint p (S - (L + Jmat p)⁻¹) k + 2 * g k ∧
          (L ij.1.1 ij.1.2 < 0 →
            laplacianParamAdjoint p (S - (L + Jmat p)⁻¹) k + 2 * g k = 0))

lemma stationaryPoint_def (p : ℕ) (S : Matrix (Fin p) (Fin p) ℝ) (γ lam : ℝ)
    (L : Matrix (Fin p) (Fin p) ℝ) :
    StationaryPoint p S γ lam L ↔
      L ∈ feasibleLaplacianSet p ∧ (L + Jmat p).PosDef ∧
        ∃ g : Fin (p * (p - 1) / 2) → ℝ,
          (∀ k, g k ∈ mcpSubdiff γ lam (-L ((lowerTriEquiv p).symm k).1.1
            ((lowerTriEquiv p).symm k).1.2)) ∧
          (∀ k,
            let ij := (lowerTriEquiv p).symm k
            0 ≤ laplacianParamAdjoint p (S - (L + Jmat p)⁻¹) k + 2 * g k ∧
              (L ij.1.1 ij.1.2 < 0 →
                laplacianParamAdjoint p (S - (L + Jmat p)⁻¹) k + 2 * g k = 0)) := Iff.rfl

/-- Literal coordinatewise condition `\eqref{eq:sub_zero_F}` written in
`paper_AISTATS2024_CameraReady_476.tex:975-982` (without diagonal coupling `\mathcal{P}^*` and with
reversed sign `L^*_{ij} \ge 0` in line 2). -/
def paperSubZeroF (p : ℕ) (S : Matrix (Fin p) (Fin p) ℝ) (γ lam : ℝ)
    (L : Matrix (Fin p) (Fin p) ℝ) : Prop :=
  (∀ i j : Fin p, j < i →
    ∃ g ∈ mcpSubdiff γ lam (L i j), ∃ mu : ℝ, 0 ≤ mu ∧
      (S - (L + Jmat p)⁻¹) i j + g + mu = 0) ∧
    (∀ i j : Fin p, i ≠ j → L j i = L i j ∧ 0 ≤ L i j) ∧
    (∀ i : Fin p, L i i = ∑ j ∈ Finset.univ.erase i, -L i j)

lemma paperSubZeroF_def (p : ℕ) (S : Matrix (Fin p) (Fin p) ℝ) (γ lam : ℝ)
    (L : Matrix (Fin p) (Fin p) ℝ) :
    paperSubZeroF p S γ lam L ↔
      (∀ i j : Fin p, j < i →
        ∃ g ∈ mcpSubdiff γ lam (L i j), ∃ mu : ℝ, 0 ≤ mu ∧
          (S - (L + Jmat p)⁻¹) i j + g + mu = 0) ∧
        (∀ i j : Fin p, i ≠ j → L j i = L i j ∧ 0 ≤ L i j) ∧
        (∀ i : Fin p, L i i = ∑ j ∈ Finset.univ.erase i, -L i j) := Iff.rfl

end Stationarity

end Papers.arxiv_2302_06434

