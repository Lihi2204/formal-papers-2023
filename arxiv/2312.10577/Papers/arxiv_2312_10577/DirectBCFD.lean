module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Meijie Kong, Hongfei Fu, "A fast fractional
   block-centered finite difference method for two-sided space-fractional diffusion equations on
   general nonuniform grids", arXiv:2312.10577, https://arxiv.org/abs/2312.10577. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Matrix.Basic
public import Papers.arxiv_2312_10577.ContinuousModel
public import Papers.arxiv_2312_10577.GridAndInterpolation
public import Papers.arxiv_2312_10577.MeshFamilies

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import PaperLib.Analysis.SpecialFunctions.RieszFlux

/-!
# Direct Fractional Crank–Nicolson Block-Centered Finite Difference Method

Formalizes the spatial fractional integral quadrature weights, exact piecewise-linear fractional
integral evaluation, fully discrete direct Crank–Nicolson block-centered finite difference
(CN-BCFD) scheme, and dense matrix system representation from Section 2
(`\eqref{equ:left-inte-appr}`–`\eqref{coeff:e2}`) of Meijie Kong and Hongfei Fu, "A fast
fractional block-centered finite difference method for two-sided space-fractional diffusion
equations on general nonuniform grids" (`arXiv:2312.10577`).

## Main declarations

* `Papers.arxiv_2312_10577.omegaL`, `Papers.arxiv_2312_10577.qL`,
  `Papers.arxiv_2312_10577.directLeftFracApprox`,
  `Papers.arxiv_2312_10577.riemannLiouvilleIntegral_piecewiseLinearInterp_eq`: left-sided
  Riemann–Liouville quadrature weights $\omega_{i,j}^L, q_{i,j}^L$ and exact evaluation of
  ${}_a\mathcal{J}_{x_i}^{2-\alpha} \mathcal{L}_h[v](x_i)$.
* `Papers.arxiv_2312_10577.omegaR`, `Papers.arxiv_2312_10577.qR`,
  `Papers.arxiv_2312_10577.directRightFracApprox`,
  `Papers.arxiv_2312_10577.riemannLiouvilleIntegralRight_piecewiseLinearInterp_eq`: right-sided
  Riemann–Liouville quadrature weights $\omega_{i,j}^R, q_{i,j}^R$ and exact evaluation of
  ${}_{x_i}\mathcal{J}_b^{2-\alpha} \mathcal{L}_h[v](x_i)$.
* `Papers.arxiv_2312_10577.directFluxHalf`, `Papers.arxiv_2312_10577.IsDirectCNBCFDSolution`:
  discrete fractional flux $p_{i+1/2}^n$ and fully discrete direct CN-BCFD scheme
  `\eqref{equ:sche-cn-bcfd}`.
* `Papers.arxiv_2312_10577.directStiffnessVecPosL`,
  `Papers.arxiv_2312_10577.directStiffnessVecNegL`,
  `Papers.arxiv_2312_10577.directStiffnessVecPosR`,
  `Papers.arxiv_2312_10577.directStiffnessVecNegR`,
  `Papers.arxiv_2312_10577.directDiffMatPosL`, `Papers.arxiv_2312_10577.directDiffMatNegL`,
  `Papers.arxiv_2312_10577.directDiffMatPosR`, `Papers.arxiv_2312_10577.directDiffMatNegR`,
  `Papers.arxiv_2312_10577.directStiffnessMatrix`, `Papers.arxiv_2312_10577.directRHS`,
  `Papers.arxiv_2312_10577.isDirectCNBCFDSolution_iff_matrixSystem`: dense matrix form
  `\eqref{equ:matrix form}`–`\eqref{coeff:e2}` and equivalence with `IsDirectCNBCFDSolution`.

## Source correspondence

* `Fast_BCFD.Revision.tex`:
  - Section 2, `\eqref{equ:left-inte-appr}`–`\eqref{equ:coefficient-wl}`: `omegaL`, `qL`,
    `directLeftFracApprox`, `riemannLiouvilleIntegral_piecewiseLinearInterp_eq`.
  - Section 2, `\eqref{equ:right-inte-appr}`–`\eqref{equ:coefficient-wr}`: `omegaR`, `qR`,
    `directRightFracApprox`, `riemannLiouvilleIntegralRight_piecewiseLinearInterp_eq`.
  - Section 2, `\eqref{equ:sche-cn-bcfd}`: `directFluxHalf`, `IsDirectCNBCFDSolution`.
  - Section 2, `\eqref{equ:matrix form}`–`\eqref{coeff:e2}`: `directStiffnessMatrix`, `directRHS`,
    `isDirectCNBCFDSolution_iff_matrixSystem`.

## Formalization Notes

* Equation `\eqref{equ:right-inte-apprM}` (L309) prints $q_{M-1,M}^R u_{M-1}^n + q_{M,M}^R u_M^n$
  in place of $q_{M,M-1}^R u_{M-1}^n + q_{M,M}^R u_M^n$.
-/

@[expose] public section

noncomputable section

open scoped Matrix

namespace Papers.arxiv_2312_10577

/-! ### 1. Left- and Right-Sided Riemann–Liouville Quadrature Weights -/

/-- Auxiliary left-sided subinterval quadrature weight $\omega_{i,j+1}^L$ in
`\eqref{equ:coefficient-wl}` (indexed by 0-based `i : Fin M` and `j : ℕ`, with $\omega = 0$ for
$j > i$). -/
def omegaL {M : ℕ} (G : NonuniformGrid M) (α : ℝ) (i : Fin M) (j : ℕ) : ℝ :=
  if hj0 : j = 0 then
    ((G.staggeredNode i - G.staggeredNode ⟨0, by have := G.hM; omega⟩) ^ (3 - α) -
      (G.staggeredNode i - G.a) ^ (3 - α)) /
      (Real.Gamma (4 - α) * G.staggeredStepLeft)
  else if hji : j ≤ i.1 then
    ((G.staggeredNode i - G.staggeredNode ⟨j, by omega⟩) ^ (3 - α) -
      (G.staggeredNode i - G.staggeredNode ⟨j - 1, by omega⟩) ^ (3 - α)) /
      (Real.Gamma (4 - α) * G.staggeredStepInterior ⟨j - 1, by omega⟩)
  else 0

@[simp, grind =] lemma omegaL_zero {M : ℕ} (G : NonuniformGrid M) (α : ℝ) (i : Fin M) :
    omegaL G α i 0 =
      ((G.staggeredNode i - G.staggeredNode ⟨0, by have := G.hM; omega⟩) ^ (3 - α) -
        (G.staggeredNode i - G.a) ^ (3 - α)) /
        (Real.Gamma (4 - α) * G.staggeredStepLeft) := rfl

lemma omegaL_succ_of_le {M : ℕ} (G : NonuniformGrid M) (α : ℝ) (i : Fin M) {k : ℕ}
    (hk : k + 1 ≤ i.1) :
    omegaL G α i (k + 1) =
      ((G.staggeredNode i - G.staggeredNode ⟨k + 1, by omega⟩) ^ (3 - α) -
        (G.staggeredNode i - G.staggeredNode ⟨k, by omega⟩) ^ (3 - α)) /
        (Real.Gamma (4 - α) * G.staggeredStepInterior ⟨k, by omega⟩) := by
  simp [omegaL, hk]

@[simp, grind =] lemma omegaL_of_gt {M : ℕ} (G : NonuniformGrid M) (α : ℝ) (i : Fin M) {j : ℕ}
    (hj : i.1 < j) : omegaL G α i j = 0 := by
  have hj0 : j ≠ 0 := by omega
  have hnot : ¬ j ≤ i.1 := by omega
  simp [omegaL, hj0, hnot]

/-- Left-sided Riemann–Liouville fractional integral quadrature weight $q_{i+1,j+1}^L$ in
`\eqref{equ:coefficient-ql}` for $i, j \in \mathrm{Fin}\ M$. -/
def qL {M : ℕ} (G : NonuniformGrid M) (α : ℝ) (i j : Fin M) : ℝ :=
  have hM := G.hM
  let h0 := G.cellSize ⟨0, by omega⟩
  let h1 := G.cellSize ⟨1, by omega⟩
  if j.1 = 0 then
    (2 * h0 + h1) / (h0 + h1) * ((G.staggeredNode i - G.a) ^ (2 - α) / Real.Gamma (3 - α)) +
      (h0 / (h0 + h1)) * omegaL G α i 0 + omegaL G α i 1
  else if j.1 = 1 then
    -(h0 / (h0 + h1)) * ((G.staggeredNode i - G.a) ^ (2 - α) / Real.Gamma (3 - α)) -
      (h0 / (h0 + h1)) * omegaL G α i 0 - omegaL G α i 1 + omegaL G α i 2
  else
    omegaL G α i (j.1 + 1) - omegaL G α i j.1

lemma qL_zero {M : ℕ} (G : NonuniformGrid M) (α : ℝ) (i : Fin M) :
    qL G α i ⟨0, by have := G.hM; omega⟩ =
      let h0 := G.cellSize ⟨0, by have := G.hM; omega⟩
      let h1 := G.cellSize ⟨1, by have := G.hM; omega⟩
      (2 * h0 + h1) / (h0 + h1) * ((G.staggeredNode i - G.a) ^ (2 - α) / Real.Gamma (3 - α)) +
        (h0 / (h0 + h1)) * omegaL G α i 0 + omegaL G α i 1 := rfl

lemma qL_one {M : ℕ} (G : NonuniformGrid M) (α : ℝ) (i : Fin M) :
    qL G α i ⟨1, by have := G.hM; omega⟩ =
      let h0 := G.cellSize ⟨0, by have := G.hM; omega⟩;
      let h1 := G.cellSize ⟨1, by have := G.hM; omega⟩;
      -(h0 / (h0 + h1)) * ((G.staggeredNode i - G.a) ^ (2 - α) / Real.Gamma (3 - α)) -
        (h0 / (h0 + h1)) * omegaL G α i 0 - omegaL G α i 1 + omegaL G α i 2 := rfl

lemma qL_of_two_le {M : ℕ} (G : NonuniformGrid M) (α : ℝ) (i j : Fin M) (hj : 2 ≤ j.1) :
    qL G α i j = omegaL G α i (j.1 + 1) - omegaL G α i j.1 := by
  have h0 : j.1 ≠ 0 := by omega
  have h1 : j.1 ≠ 1 := by omega
  simp [qL, h0, h1]

@[simp] lemma qL_eq_zero_of_lt {M : ℕ} (G : NonuniformGrid M) (α : ℝ) (i j : Fin M)
    (hij : max i.1 1 < j.1) : qL G α i j = 0 := by
  rw [qL_of_two_le G α i j (by omega), omegaL_of_gt G α i (by omega),
    omegaL_of_gt G α i (by omega), sub_self]

/-- Direct BCFD left-sided fractional integral approximation
$g_{i+1}^{L,n} = \sum_{j=0}^M q_{i+1,j+1}^L v_{j+1}$ in `\eqref{equ:left-inte-appr}`–
`\eqref{equ:left-inte-appr1}`. -/
def directLeftFracApprox {M : ℕ} (G : NonuniformGrid M) (α : ℝ) (v : Fin M → ℝ)
    (i : Fin M) : ℝ :=
  ∑ j : Fin M, qL G α i j * v j

lemma directLeftFracApprox_def {M : ℕ} (G : NonuniformGrid M) (α : ℝ) (v : Fin M → ℝ)
    (i : Fin M) :
    directLeftFracApprox G α v i = ∑ j : Fin M, qL G α i j * v j := rfl

/-- At $i = 0$ (node $x_1$), `directLeftFracApprox` reduces to the two-point formula
$q_{1,1}^L v_1 + q_{1,2}^L v_2$ of `\eqref{equ:left-inte-appr1}`. -/
theorem directLeftFracApprox_zero {M : ℕ} (G : NonuniformGrid M) (α : ℝ) (v : Fin M → ℝ) :
    directLeftFracApprox G α v ⟨0, by have := G.hM; omega⟩ =
      qL G α ⟨0, by have := G.hM; omega⟩ ⟨0, by have := G.hM; omega⟩ *
          v ⟨0, by have := G.hM; omega⟩ +
        qL G α ⟨0, by have := G.hM; omega⟩ ⟨1, by have := G.hM; omega⟩ *
          v ⟨1, by have := G.hM; omega⟩ := by
  have hM := G.hM
  rw [directLeftFracApprox_def]
  have hsum : ∑ j : Fin M, qL G α ⟨0, by omega⟩ j * v j =
      ∑ j : Fin M, if j.1 < 2 then qL G α ⟨0, by omega⟩ j * v j else 0 := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    split_ifs with hj
    · rfl
    · rw [qL_eq_zero_of_lt G α ⟨0, by omega⟩ j (by simp; omega), zero_mul]
  rw [hsum, ← Finset.sum_filter]
  have hcard : (Finset.univ.filter (fun j : Fin M ↦ j.1 < 2)) =
      {⟨0, by omega⟩, ⟨1, by omega⟩} := by
    ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton, Fin.ext_iff]; omega
  rw [hcard, Finset.sum_pair (by simp [Fin.ext_iff])]

/-- At any $i \in \mathrm{Fin}\ M$ with $1 \le i$ (paper $2 \le i \le M$), `directLeftFracApprox`
truncates at $j \le i$ (`\eqref{equ:left-inte-appr}`). -/
theorem directLeftFracApprox_of_pos {M : ℕ} (G : NonuniformGrid M) (α : ℝ) (v : Fin M → ℝ)
    {i : Fin M} (hi : 0 < i.1) :
    directLeftFracApprox G α v i =
      ∑ j : Fin M, if j.1 ≤ i.1 then qL G α i j * v j else 0 := by
  rw [directLeftFracApprox_def]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  split_ifs with hj
  · rfl
  · rw [qL_eq_zero_of_lt G α i j (by omega), zero_mul]

/-- Auxiliary right-sided subinterval quadrature weight $\omega_{i,j+1}^R$ in
`\eqref{equ:coefficient-wr}` (indexed by 0-based `i : Fin M` and `j : ℕ`, where `j + 1 = M`
corresponds to the right boundary interval $[x_M, b]$). -/
def omegaR {M : ℕ} (G : NonuniformGrid M) (α : ℝ) (i : Fin M) (j : ℕ) : ℝ :=
  if h1 : i.1 ≤ j ∧ j + 1 < M then
    ((G.staggeredNode ⟨j + 1, h1.2⟩ - G.staggeredNode i) ^ (3 - α) -
      (G.staggeredNode ⟨j, by omega⟩ - G.staggeredNode i) ^ (3 - α)) /
      (Real.Gamma (4 - α) * G.staggeredStepInterior ⟨j, by omega⟩)
  else if _h2 : j + 1 = M then
    ((G.b - G.staggeredNode i) ^ (3 - α) -
      (G.staggeredNode ⟨M - 1, by have := G.hM; omega⟩ - G.staggeredNode i) ^ (3 - α)) /
      (Real.Gamma (4 - α) * G.staggeredStepRight)
  else 0

lemma omegaR_def {M : ℕ} (G : NonuniformGrid M) (α : ℝ) (i : Fin M) (j : ℕ) :
    omegaR G α i j =
      if h1 : i.1 ≤ j ∧ j + 1 < M then
        ((G.staggeredNode ⟨j + 1, h1.2⟩ - G.staggeredNode i) ^ (3 - α) -
          (G.staggeredNode ⟨j, by omega⟩ - G.staggeredNode i) ^ (3 - α)) /
          (Real.Gamma (4 - α) * G.staggeredStepInterior ⟨j, by omega⟩)
      else if _h2 : j + 1 = M then
        ((G.b - G.staggeredNode i) ^ (3 - α) -
          (G.staggeredNode ⟨M - 1, by have := G.hM; omega⟩ - G.staggeredNode i) ^ (3 - α)) /
          (Real.Gamma (4 - α) * G.staggeredStepRight)
      else 0 := rfl

lemma omegaR_of_lt_last {M : ℕ} (G : NonuniformGrid M) (α : ℝ) (i : Fin M) {j : ℕ}
    (hij : i.1 ≤ j) (hj : j + 1 < M) :
    omegaR G α i j =
      ((G.staggeredNode ⟨j + 1, hj⟩ - G.staggeredNode i) ^ (3 - α) -
        (G.staggeredNode ⟨j, by omega⟩ - G.staggeredNode i) ^ (3 - α)) /
        (Real.Gamma (4 - α) * G.staggeredStepInterior ⟨j, by omega⟩) := by
  simp [omegaR, hij, hj]

lemma omegaR_last {M : ℕ} (G : NonuniformGrid M) (α : ℝ) (i : Fin M) :
    omegaR G α i (M - 1) =
      ((G.b - G.staggeredNode i) ^ (3 - α) -
        (G.staggeredNode ⟨M - 1, by have := G.hM; omega⟩ - G.staggeredNode i) ^ (3 - α)) /
        (Real.Gamma (4 - α) * G.staggeredStepRight) := by
  have hM := G.hM
  have h2 : M - 1 + 1 = M := by omega
  simp [omegaR, h2]

@[simp, grind =] lemma omegaR_of_lt {M : ℕ} (G : NonuniformGrid M) (α : ℝ) (i : Fin M) {j : ℕ}
    (hji : j < i.1) : omegaR G α i j = 0 := by
  have h1 : ¬ (i.1 ≤ j ∧ j + 1 < M) := by omega
  have h2 : j + 1 ≠ M := by omega
  simp [omegaR, h1, h2]

/-- Right-sided Riemann–Liouville fractional integral quadrature weight $q_{i+1,j+1}^R$ in
`\eqref{equ:coefficient-qr}` for $i, j \in \mathrm{Fin}\ M$. -/
def qR {M : ℕ} (G : NonuniformGrid M) (α : ℝ) (i j : Fin M) : ℝ :=
  have hM := G.hM
  let hP := G.cellSize ⟨M - 2, by omega⟩
  let hL := G.cellSize ⟨M - 1, by omega⟩
  let wPrev := if j.1 = 0 then 0 else omegaR G α i (j.1 - 1)
  if j.1 + 1 = M then
    (2 * hL + hP) / (hL + hP) * ((G.b - G.staggeredNode i) ^ (2 - α) / Real.Gamma (3 - α)) -
      omegaR G α i (M - 2) - (hL / (hP + hL)) * omegaR G α i (M - 1)
  else if j.1 + 2 = M then
    -(hL / (hP + hL)) * ((G.b - G.staggeredNode i) ^ (2 - α) / Real.Gamma (3 - α)) -
      wPrev + omegaR G α i j.1 + (hL / (hP + hL)) * omegaR G α i (M - 1)
  else
    omegaR G α i j.1 - wPrev

lemma qR_last {M : ℕ} (G : NonuniformGrid M) (α : ℝ) (i : Fin M) :
    qR G α i ⟨M - 1, by have := G.hM; omega⟩ =
      let hP := G.cellSize ⟨M - 2, by have := G.hM; omega⟩;
      let hL := G.cellSize ⟨M - 1, by have := G.hM; omega⟩;
      (2 * hL + hP) / (hL + hP) * ((G.b - G.staggeredNode i) ^ (2 - α) / Real.Gamma (3 - α)) -
        omegaR G α i (M - 2) - (hL / (hP + hL)) * omegaR G α i (M - 1) := by
  have hM := G.hM
  have h1 : (M - 1) + 1 = M := by omega
  simp [qR, h1]

lemma qR_penult {M : ℕ} (G : NonuniformGrid M) (α : ℝ) (i : Fin M) :
    qR G α i ⟨M - 2, by have := G.hM; omega⟩ =
      let hP := G.cellSize ⟨M - 2, by have := G.hM; omega⟩;
      let hL := G.cellSize ⟨M - 1, by have := G.hM; omega⟩;
      -(hL / (hP + hL)) * ((G.b - G.staggeredNode i) ^ (2 - α) / Real.Gamma (3 - α)) -
        (if M - 2 = 0 then 0 else omegaR G α i (M - 3)) + omegaR G α i (M - 2) +
        (hL / (hP + hL)) * omegaR G α i (M - 1) := by
  have hM := G.hM
  have h1 : ¬ ((M - 2) + 1 = M) := by omega
  have h2 : (M - 2) + 2 = M := by omega
  rw [qR]
  simp only [h1, h2, ↓reduceIte]
  rw [show M - 2 - 1 = M - 3 by omega]

lemma qR_of_lt_penult {M : ℕ} (G : NonuniformGrid M) (α : ℝ) (i j : Fin M)
    (hj : j.1 + 2 < M) :
    qR G α i j =
      omegaR G α i j.1 - (if j.1 = 0 then 0 else omegaR G α i (j.1 - 1)) := by
  have h1 : ¬ (j.1 + 1 = M) := by omega
  have h2 : ¬ (j.1 + 2 = M) := by omega
  simp [qR, h1, h2]

@[simp] lemma qR_eq_zero_of_lt {M : ℕ} (G : NonuniformGrid M) (α : ℝ) (i j : Fin M)
    (hji : j.1 < min i.1 (M - 2)) : qR G α i j = 0 := by
  rw [qR_of_lt_penult G α i j (by omega), omegaR_of_lt G α i (by omega)]
  split_ifs with hj0
  · simp
  · rw [omegaR_of_lt G α i (by omega), sub_zero]

/-- Direct BCFD right-sided fractional integral approximation
$g_{i+1}^{R,n} = \sum_{j=0}^M q_{i+1,j+1}^R v_{j+1}$ in `\eqref{equ:right-inte-appr}`–
`\eqref{equ:right-inte-apprM}`. -/
def directRightFracApprox {M : ℕ} (G : NonuniformGrid M) (α : ℝ) (v : Fin M → ℝ)
    (i : Fin M) : ℝ :=
  ∑ j : Fin M, qR G α i j * v j

lemma directRightFracApprox_def {M : ℕ} (G : NonuniformGrid M) (α : ℝ) (v : Fin M → ℝ)
    (i : Fin M) :
    directRightFracApprox G α v i = ∑ j : Fin M, qR G α i j * v j := rfl

/-- At $i = M - 1$ (node $x_M$), `directRightFracApprox` reduces to the two-point formula
$q_{M, M-1}^R v_{M-1} + q_{M, M}^R v_M$ (correcting `\eqref{equ:right-inte-apprM}`). -/
theorem directRightFracApprox_last {M : ℕ} (G : NonuniformGrid M) (α : ℝ) (v : Fin M → ℝ) :
    directRightFracApprox G α v ⟨M - 1, by have := G.hM; omega⟩ =
      qR G α ⟨M - 1, by have := G.hM; omega⟩ ⟨M - 2, by have := G.hM; omega⟩ *
          v ⟨M - 2, by have := G.hM; omega⟩ +
        qR G α ⟨M - 1, by have := G.hM; omega⟩ ⟨M - 1, by have := G.hM; omega⟩ *
          v ⟨M - 1, by have := G.hM; omega⟩ := by
  have hM := G.hM
  rw [directRightFracApprox_def]
  have hsum : ∑ j : Fin M, qR G α ⟨M - 1, by omega⟩ j * v j =
      ∑ j : Fin M, if M - 2 ≤ j.1 then qR G α ⟨M - 1, by omega⟩ j * v j else 0 := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    split_ifs with hj
    · rfl
    · rw [qR_eq_zero_of_lt G α ⟨M - 1, by omega⟩ j (by simp; omega), zero_mul]
  rw [hsum, ← Finset.sum_filter]
  have hcard : (Finset.univ.filter (fun j : Fin M ↦ M - 2 ≤ j.1)) =
      {⟨M - 2, by omega⟩, ⟨M - 1, by omega⟩} := by
    ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton, Fin.ext_iff]; omega
  rw [hcard, Finset.sum_pair (by simp [Fin.ext_iff]; omega)]

/-- At any $i \in \mathrm{Fin}\ M$ with $i < M - 1$ (paper $1 \le i \le M - 1$),
`directRightFracApprox` truncates at $i \le j$ (`\eqref{equ:right-inte-appr}`). -/
theorem directRightFracApprox_of_lt_last {M : ℕ} (G : NonuniformGrid M) (α : ℝ) (v : Fin M → ℝ)
    {i : Fin M} (hi : i.1 + 1 < M) :
    directRightFracApprox G α v i =
      ∑ j : Fin M, if i.1 ≤ j.1 then qR G α i j * v j else 0 := by
  rw [directRightFracApprox_def]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  split_ifs with hj
  · rfl
  · rw [qR_eq_zero_of_lt G α i j (by omega), zero_mul]

/-! ### 2. Exact Riemann–Liouville Integral Evaluation on $\mathcal{L}_h[v]$ -/

private theorem sum_fin_sub {n : ℕ} (f : Fin (n + 1) → ℝ) :
    ∑ i : Fin n, (f i.succ - f i.castSucc) = f ⟨n, Nat.lt_succ_self n⟩ - f 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Fin.sum_univ_castSucc, show ∑ i : Fin n, (f i.castSucc.succ - f i.castSucc.castSucc) =
        ∑ i : Fin n, (f i.succ.castSucc - f i.castSucc.castSucc) from rfl,
      ih (fun i ↦ f i.castSucc)]
    change f (⟨n, Nat.lt_succ_self n⟩ : Fin (n + 1)).castSucc - f 0 +
        (f ⟨n + 1, Nat.lt_succ_self (n + 1)⟩ -
          f (⟨n, Nat.lt_succ_self n⟩ : Fin (n + 1)).castSucc) = _
    ring

private lemma sum_range_diff_mul_left (K : ℕ) (u f : ℕ → ℝ) :
    ∑ m ∈ Finset.range K, (u m - u (m + 1)) * f m =
      u 0 * f 0 - u K * f K + ∑ m ∈ Finset.range K, (f (m + 1) - f m) * u (m + 1) := by
  induction K with
  | zero => simp
  | succ K ih =>
    rw [Finset.sum_range_succ, ih, Finset.sum_range_succ]
    ring

private lemma sum_range_diff_mul_right (K : ℕ) (w g : ℕ → ℝ) :
    ∑ m ∈ Finset.range K, (w m - w (m + 1)) * g (m + 1) =
      (∑ m ∈ Finset.range K, (g (m + 1) - g m) * w m) - w K * g K + w 0 * g 0 := by
  induction K with
  | zero => simp
  | succ K ih =>
    rw [Finset.sum_range_succ, ih, Finset.sum_range_succ]
    ring

private lemma sum_diff_mul_eq_left {K : ℕ} (u : Fin (K + 1) → ℝ) (f : ℕ → ℝ) (hfK : f K = 0) :
    ∑ m : Fin K, (u m.castSucc - u m.succ) * f m.1 =
      u 0 * f 0 + ∑ m : Fin K, (f (m.1 + 1) - f m.1) * u m.succ := by
  let u' : ℕ → ℝ := fun m ↦ if hm : m ≤ K then u ⟨m, Nat.lt_succ_of_le hm⟩ else 0
  have hL : (∑ m : Fin K, (u m.castSucc - u m.succ) * f m.1) =
      ∑ m ∈ Finset.range K, (u' m - u' (m + 1)) * f m := by
    refine Finset.sum_bij (fun m _ ↦ m.1) (fun m _ ↦ Finset.mem_range.mpr m.isLt)
      (fun _ _ _ _ h ↦ Fin.ext h) (fun m hm ↦ ⟨⟨m, Finset.mem_range.mp hm⟩, Finset.mem_univ _, rfl⟩)
      fun m _ ↦ ?_
    have h0 : (m.castSucc : Fin (K + 1)) = ⟨m.1, by omega⟩ := rfl
    have h1 : (m.succ : Fin (K + 1)) = ⟨m.1 + 1, by omega⟩ := rfl
    rw [h0, h1]
    simp [u', m.isLt.le, m.isLt]
  have hR : (∑ m : Fin K, (f (m.1 + 1) - f m.1) * u m.succ) =
      ∑ m ∈ Finset.range K, (f (m + 1) - f m) * u' (m + 1) := by
    refine Finset.sum_bij (fun m _ ↦ m.1) (fun m _ ↦ Finset.mem_range.mpr m.isLt)
      (fun _ _ _ _ h ↦ Fin.ext h) (fun m hm ↦ ⟨⟨m, Finset.mem_range.mp hm⟩, Finset.mem_univ _, rfl⟩)
      fun m _ ↦ ?_
    have h1 : (m.succ : Fin (K + 1)) = ⟨m.1 + 1, by omega⟩ := rfl
    rw [h1]
    simp [u', m.isLt]
  rw [hL, hR, sum_range_diff_mul_left]
  simp [u', hfK]

private lemma sum_diff_mul_eq_right {K : ℕ} (w : Fin (K + 1) → ℝ) (g : ℕ → ℝ) (hg0 : g 0 = 0) :
    ∑ m : Fin K, (w m.castSucc - w m.succ) * g (m.1 + 1) =
      (∑ m : Fin K, (g (m.1 + 1) - g m.1) * w m.castSucc) -
        w ⟨K, Nat.lt_succ_self K⟩ * g K := by
  let w' : ℕ → ℝ := fun m ↦ if hm : m ≤ K then w ⟨m, Nat.lt_succ_of_le hm⟩ else 0
  have hL : (∑ m : Fin K, (w m.castSucc - w m.succ) * g (m.1 + 1)) =
      ∑ m ∈ Finset.range K, (w' m - w' (m + 1)) * g (m + 1) := by
    refine Finset.sum_bij (fun m _ ↦ m.1) (fun m _ ↦ Finset.mem_range.mpr m.isLt)
      (fun _ _ _ _ h ↦ Fin.ext h) (fun m hm ↦ ⟨⟨m, Finset.mem_range.mp hm⟩, Finset.mem_univ _, rfl⟩)
      fun m _ ↦ ?_
    have h0 : (m.castSucc : Fin (K + 1)) = ⟨m.1, by omega⟩ := rfl
    have h1 : (m.succ : Fin (K + 1)) = ⟨m.1 + 1, by omega⟩ := rfl
    rw [h0, h1]
    simp [w', m.isLt.le, m.isLt]
  have hR : (∑ m : Fin K, (g (m.1 + 1) - g m.1) * w m.castSucc) =
      ∑ m ∈ Finset.range K, (g (m + 1) - g m) * w' m := by
    refine Finset.sum_bij (fun m _ ↦ m.1) (fun m _ ↦ Finset.mem_range.mpr m.isLt)
      (fun _ _ _ _ h ↦ Fin.ext h) (fun m hm ↦ ⟨⟨m, Finset.mem_range.mp hm⟩, Finset.mem_univ _, rfl⟩)
      fun m _ ↦ ?_
    have h0 : (m.castSucc : Fin (K + 1)) = ⟨m.1, by omega⟩ := rfl
    rw [h0]
    simp [w', m.isLt.le]
  rw [hL, hR, sum_range_diff_mul_right]
  simp [w', hg0]

/-- Exact closed-form evaluation of the left-sided Riemann–Liouville fractional integral
${}_a\mathcal{J}_{x_i}^{2-\alpha} \mathcal{L}_h[v](x_i)$ on the piecewise linear interpolant
`\eqref{equ:left-inte-appr}`–`\eqref{equ:left-inte-appr1}` for any $\alpha < 2$ and any
$i \in \mathrm{Fin}\ M$. -/
theorem riemannLiouvilleIntegral_piecewiseLinearInterp_eq {M : ℕ} (G : NonuniformGrid M)
    {α : ℝ} (hα2 : α < 2) (v : Fin M → ℝ) (i : Fin M) :
    MeasureTheory.riemannLiouvilleIntegral (2 - α) G.a
        (G.piecewiseLinearInterp v) (G.staggeredNode i) =
      directLeftFracApprox G α v i := by
  have hM := G.hM
  have hβ : (0 : ℝ) < 2 - α := sub_pos.mpr hα2
  have hGamma3 : Real.Gamma (3 - α) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
  have hGamma_rec : Real.Gamma (4 - α) = (3 - α) * Real.Gamma (3 - α) := by
    rw [show (4 - α : ℝ) = (3 - α) + 1 by ring, Real.Gamma_add_one (by linarith)]
  obtain ⟨K, rfl⟩ : ∃ K, M = K + 2 := ⟨M - 2, by omega⟩
  let p : Fin (i.1 + 2) → ℝ := fun m ↦ G.staggeredPartition ⟨m.1, by omega⟩
  have hp_mono : Monotone p := fun m n hmn ↦
    G.strictMono_staggeredPartition.monotone (Fin.mk_le_mk.mpr hmn)
  have hp0 : p 0 = G.a := G.staggeredPartition_zero
  have hplast : p (Fin.last (i.1 + 1)) = G.staggeredNode i := by
    change G.staggeredPartition ⟨i.1 + 1, by omega⟩ = G.staggeredNode i
    exact G.staggeredPartition_succ i
  have hint : MeasureTheory.RiemannLiouvilleIntegrable (2 - α) G.a
      (G.piecewiseLinearInterp v) (G.staggeredNode i) :=
    MeasureTheory.ContinuousOn.riemannLiouvilleIntegrable hβ
      (G.continuous_piecewiseLinearInterp v).continuousOn
  rw [MeasureTheory.riemannLiouvilleIntegral_eq_finset_sum_intervalIntegral
    hp_mono hp0 hplast hint]
  simp only [smul_eq_mul]
  rw [Fin.sum_univ_succ]
  set i0 : Fin (K + 2) := ⟨0, by omega⟩
  set i1 : Fin (K + 2) := ⟨1, by omega⟩
  set x0 := G.staggeredNode i0
  set xi := G.staggeredNode i
  have hx0_le : x0 ≤ xi := G.strictMono_staggeredNode.monotone (Fin.mk_le_mk.mpr (Nat.zero_le i.1))
  have h0_eq : ∫ t in p (0 : Fin (i.1 + 1)).castSucc..p (0 : Fin (i.1 + 1)).succ,
      ((xi - t) ^ (2 - α - 1) / Real.Gamma (2 - α)) * G.piecewiseLinearInterp v t =
      G.extrapLeft v * ((xi - G.a) ^ (2 - α) / Real.Gamma (3 - α) + omegaL G α i 0) -
        v i0 * ((xi - x0) ^ (2 - α) / Real.Gamma (3 - α) + omegaL G α i 0) := by
    have hp_c : p (0 : Fin (i.1 + 1)).castSucc = G.a := G.staggeredPartition_zero
    have hp_s : p (0 : Fin (i.1 + 1)).succ = x0 := G.staggeredPartition_succ i0
    rw [hp_c, hp_s]
    have hcongr : (∫ t in G.a..x0,
          ((xi - t) ^ (2 - α - 1) / Real.Gamma (2 - α)) * G.piecewiseLinearInterp v t) =
        ∫ t in G.a..x0, ((xi - t) ^ (2 - α - 1) / Real.Gamma (2 - α)) *
          ((x0 - t) / (x0 - G.a) * G.extrapLeft v +
            (t - G.a) / (x0 - G.a) * v i0) := by
      refine intervalIntegral.integral_congr fun t ht ↦ ?_
      rw [Set.uIcc_of_le G.a_lt_staggeredNode_zero.le] at ht
      rw [G.piecewiseLinearInterp_eq_left v ht.2, G.staggeredStepLeft_def]
      have hx0_def : G.staggeredNode ⟨0, by omega⟩ = x0 := rfl
      have hi0_def : (⟨0, by omega⟩ : Fin (K + 2)) = i0 := rfl
      rw [hx0_def, hi0_def]
      ring
    rw [hcongr, MeasureTheory.integral_leftKernel_mul_affine hβ G.a_lt_staggeredNode_zero hx0_le,
      omegaL_zero, G.staggeredStepLeft_def]
    have hsL_ne : x0 - G.a ≠ 0 := G.staggeredStepLeft_pos.ne'
    rw [show (2 - α : ℝ) + 1 = 3 - α by ring, show (2 - α : ℝ) + 2 = 4 - α by ring, hGamma_rec]
    field [hGamma3, hsL_ne, (by linarith : (3 - α : ℝ) ≠ 0)]
  have htail_eq : (∑ k : Fin i.1,
        ∫ t in p k.succ.castSucc..p k.succ.succ,
          ((xi - t) ^ (2 - α - 1) / Real.Gamma (2 - α)) * G.piecewiseLinearInterp v t) =
      v i0 * ((xi - x0) ^ (2 - α) / Real.Gamma (3 - α)) +
        ∑ k : Fin i.1,
          (v ⟨k.1, by omega⟩ - v ⟨k.1 + 1, by omega⟩) * omegaL G α i (k.1 + 1) := by
    have hterm : ∀ k : Fin i.1,
        (∫ t in p k.succ.castSucc..p k.succ.succ,
          ((xi - t) ^ (2 - α - 1) / Real.Gamma (2 - α)) * G.piecewiseLinearInterp v t) =
        (v ⟨k.1, by omega⟩ * (xi - G.staggeredNode ⟨k.1, by omega⟩) ^ (2 - α) -
          v ⟨k.1 + 1, by omega⟩ * (xi - G.staggeredNode ⟨k.1 + 1, by omega⟩) ^ (2 - α)) /
          Real.Gamma (3 - α) +
        (v ⟨k.1, by omega⟩ - v ⟨k.1 + 1, by omega⟩) * omegaL G α i (k.1 + 1) := by
      intro k
      set xk := G.staggeredNode ⟨k.1, by omega⟩
      set xk1 := G.staggeredNode ⟨k.1 + 1, by omega⟩
      have hxk_lt : xk < xk1 := G.strictMono_staggeredNode (Fin.mk_lt_mk.mpr (Nat.lt_succ_self k.1))
      have hxk1_le : xk1 ≤ xi := G.strictMono_staggeredNode.monotone (Fin.mk_le_mk.mpr k.isLt)
      have hp1 : p k.succ.castSucc = xk := G.staggeredPartition_succ ⟨k.1, by omega⟩
      have hp2 : p k.succ.succ = xk1 := G.staggeredPartition_succ ⟨k.1 + 1, by omega⟩
      rw [hp1, hp2]
      have hcongr : (∫ t in xk..xk1,
            ((xi - t) ^ (2 - α - 1) / Real.Gamma (2 - α)) * G.piecewiseLinearInterp v t) =
          ∫ t in xk..xk1, ((xi - t) ^ (2 - α - 1) / Real.Gamma (2 - α)) *
            ((xk1 - t) / (xk1 - xk) * v ⟨k.1, by omega⟩ +
              (t - xk) / (xk1 - xk) * v ⟨k.1 + 1, by omega⟩) := by
        refine intervalIntegral.integral_congr fun t ht ↦ ?_
        rw [Set.uIcc_of_le hxk_lt.le] at ht
        rw [G.piecewiseLinearInterp_eq_interior v ⟨k.1, by omega⟩ ht.1 ht.2,
          G.staggeredStepInterior_apply]
        have hsub1 : (⟨(⟨k.1, by omega⟩ : Fin (K + 2 - 1)).1 + 1, by omega⟩ : Fin (K + 2)) =
            ⟨k.1 + 1, by omega⟩ := Fin.ext (by simp)
        have hsub0 : (⟨(⟨k.1, by omega⟩ : Fin (K + 2 - 1)).1, by omega⟩ : Fin (K + 2)) =
            ⟨k.1, by omega⟩ := rfl
        rw [hsub1, hsub0]
        change ((xi - t) ^ (2 - α - 1) / Real.Gamma (2 - α)) *
            (((xk1 - t) * v ⟨k.1, by omega⟩ + (t - xk) * v ⟨k.1 + 1, by omega⟩) /
              (xk1 - xk)) = _
        ring
      rw [hcongr, MeasureTheory.integral_leftKernel_mul_affine hβ hxk_lt hxk1_le,
        omegaL_succ_of_le G α i k.isLt, G.staggeredStepInterior_apply]
      have hstep_ne : xk1 - xk ≠ 0 := (sub_pos.mpr hxk_lt).ne'
      rw [show (2 - α : ℝ) + 1 = 3 - α by ring, show (2 - α : ℝ) + 2 = 4 - α by ring, hGamma_rec]
      field [hGamma3, hstep_ne, (by linarith : (3 - α : ℝ) ≠ 0)]
    simp_rw [hterm, Finset.sum_add_distrib]
    have htele : (∑ k : Fin i.1,
          (v ⟨k.1, by omega⟩ * (xi - G.staggeredNode ⟨k.1, by omega⟩) ^ (2 - α) -
            v ⟨k.1 + 1, by omega⟩ * (xi - G.staggeredNode ⟨k.1 + 1, by omega⟩) ^ (2 - α)) /
            Real.Gamma (3 - α)) =
        (v i0 * (xi - x0) ^ (2 - α) - v i * (xi - xi) ^ (2 - α)) / Real.Gamma (3 - α) := by
      simp_rw [← Finset.sum_div]
      congr 1
      have hsub := sum_fin_sub (fun m : Fin (i.1 + 1) ↦
        v ⟨m.1, by omega⟩ * (xi - G.staggeredNode ⟨m.1, by omega⟩) ^ (2 - α))
      have hflip : (∑ k : Fin i.1,
            (v ⟨k.1, by omega⟩ * (xi - G.staggeredNode ⟨k.1, by omega⟩) ^ (2 - α) -
              v ⟨k.1 + 1, by omega⟩ * (xi - G.staggeredNode ⟨k.1 + 1, by omega⟩) ^ (2 - α))) =
          -(∑ k : Fin i.1,
            (v ⟨k.1 + 1, by omega⟩ * (xi - G.staggeredNode ⟨k.1 + 1, by omega⟩) ^ (2 - α) -
              v ⟨k.1, by omega⟩ * (xi - G.staggeredNode ⟨k.1, by omega⟩) ^ (2 - α))) := by
        rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun k _ ↦ by ring
      have hsub_match : (∑ k : Fin i.1,
            (v ⟨k.1 + 1, by omega⟩ * (xi - G.staggeredNode ⟨k.1 + 1, by omega⟩) ^ (2 - α) -
              v ⟨k.1, by omega⟩ * (xi - G.staggeredNode ⟨k.1, by omega⟩) ^ (2 - α))) =
          v i * (xi - xi) ^ (2 - α) - v i0 * (xi - x0) ^ (2 - α) :=
        (Finset.sum_congr rfl fun k _ ↦ rfl).trans hsub
      rw [hflip, hsub_match]; ring
    rw [htele, sub_self, Real.zero_rpow hβ.ne', mul_zero, sub_zero, mul_div_assoc]
  have hextend : (∑ k : Fin i.1,
        (v ⟨k.1, by omega⟩ - v ⟨k.1 + 1, by omega⟩) * omegaL G α i (k.1 + 1)) =
      ∑ k : Fin (K + 1),
        (v ⟨k.1, by omega⟩ - v ⟨k.1 + 1, by omega⟩) * omegaL G α i (k.1 + 1) := by
    have h1 : (∑ k : Fin i.1,
          (v ⟨k.1, by omega⟩ - v ⟨k.1 + 1, by omega⟩) * omegaL G α i (k.1 + 1)) =
        ∑ k : Fin (K + 1), if k.1 < i.1 then
          (v ⟨k.1, by omega⟩ - v ⟨k.1 + 1, by omega⟩) * omegaL G α i (k.1 + 1) else 0 := by
      rw [← Finset.sum_filter]
      refine Finset.sum_bij (fun k _ ↦ ⟨k.1, by omega⟩) (fun k hk ↦ ?_)
        (fun a b _ _ hab ↦ Fin.ext (by simpa using hab)) (fun b hb ↦ ?_) (fun k _ ↦ rfl)
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, k.isLt⟩
      · have hbi : b.1 < i.1 := (Finset.mem_filter.mp hb).2
        exact ⟨⟨b.1, hbi⟩, Finset.mem_univ _, rfl⟩
    rw [h1]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    split_ifs with hk
    · rfl
    · rw [omegaL_of_gt G α i (by omega), mul_zero]
  rw [h0_eq, htail_eq, hextend]
  have hsum_K : (∑ k : Fin (K + 1),
        (v ⟨k.1, by omega⟩ - v ⟨k.1 + 1, by omega⟩) * omegaL G α i (k.1 + 1)) =
      (v i0 - v i1) * omegaL G α i 1 +
        v i1 * omegaL G α i 2 +
        ∑ m : Fin K,
          (omegaL G α i (m.1 + 3) - omegaL G α i (m.1 + 2)) * v ⟨m.1 + 2, by omega⟩ := by
    rw [Fin.sum_univ_succ, add_assoc]
    congr 1
    exact sum_diff_mul_eq_left (fun m : Fin (K + 1) ↦ v ⟨m.1 + 1, by omega⟩)
      (fun m ↦ omegaL G α i (m + 2)) (omegaL_of_gt G α i (by omega))
  rw [hsum_K, directLeftFracApprox_def, Fin.sum_univ_succ]
  have hL_match : (∑ k : Fin (K + 1), qL G α i k.succ * v k.succ) =
      qL G α i (0 : Fin (K + 1)).succ * v (0 : Fin (K + 1)).succ +
        ∑ x : Fin K, qL G α i x.succ.succ * v x.succ.succ := by
    rw [Fin.sum_univ_succ]
  rw [hL_match]
  have htail_rhs : (∑ x : Fin K, qL G α i x.succ.succ * v x.succ.succ) =
      ∑ m : Fin K,
        (omegaL G α i (m.1 + 3) - omegaL G α i (m.1 + 2)) * v ⟨m.1 + 2, by omega⟩ := by
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [qL_of_two_le G α i m.succ.succ (by simp)]; rfl
  rw [htail_rhs]
  have hq0 : qL G α i 0 =
      (2 * G.cellSize i0 + G.cellSize i1) / (G.cellSize i0 + G.cellSize i1) *
        ((xi - G.a) ^ (2 - α) / Real.Gamma (3 - α)) +
        (G.cellSize i0 / (G.cellSize i0 + G.cellSize i1)) * omegaL G α i 0 +
        omegaL G α i 1 := rfl
  have hq1 : qL G α i (0 : Fin (K + 1)).succ =
      -(G.cellSize i0 / (G.cellSize i0 + G.cellSize i1)) *
        ((xi - G.a) ^ (2 - α) / Real.Gamma (3 - α)) -
        (G.cellSize i0 / (G.cellSize i0 + G.cellSize i1)) * omegaL G α i 0 -
        omegaL G α i 1 + omegaL G α i 2 := rfl
  have hext : G.extrapLeft v =
      ((2 * G.cellSize i0 + G.cellSize i1) * v i0 - G.cellSize i0 * v i1) /
        (G.cellSize i0 + G.cellSize i1) := rfl
  have hden : G.cellSize i0 + G.cellSize i1 ≠ 0 :=
    (add_pos (G.cellSize_pos i0) (G.cellSize_pos i1)).ne'
  have hv0 : v 0 = v i0 := rfl
  have hv1 : v (0 : Fin (K + 1)).succ = v i1 := rfl
  rw [hq0, hq1, hext, hv0, hv1]
  field [hden]

/-- Exact closed-form evaluation of the right-sided Riemann–Liouville fractional integral
${}_{x_i}\mathcal{J}_b^{2-\alpha} \mathcal{L}_h[v](x_i)$ on the piecewise linear interpolant
`\eqref{equ:right-inte-appr}`–`\eqref{equ:right-inte-apprM}` for any $\alpha < 2$ and any
$i \in \mathrm{Fin}\ M$. -/
theorem riemannLiouvilleIntegralRight_piecewiseLinearInterp_eq {M : ℕ} (G : NonuniformGrid M)
    {α : ℝ} (hα2 : α < 2) (v : Fin M → ℝ) (i : Fin M) :
    MeasureTheory.riemannLiouvilleIntegralRight (2 - α) G.b
        (G.piecewiseLinearInterp v) (G.staggeredNode i) =
      directRightFracApprox G α v i := by
  have hM := G.hM
  have hβ : (0 : ℝ) < 2 - α := sub_pos.mpr hα2
  have hGamma3 : Real.Gamma (3 - α) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
  have hGamma_rec : Real.Gamma (4 - α) = (3 - α) * Real.Gamma (3 - α) := by
    rw [show (4 - α : ℝ) = (3 - α) + 1 by ring, Real.Gamma_add_one (by linarith)]
  obtain ⟨K, rfl⟩ : ∃ K, M = K + 2 := ⟨M - 2, by omega⟩
  obtain ⟨d, hd⟩ : ∃ d : ℕ, K + 1 - i.1 = d := ⟨K + 1 - i.1, rfl⟩
  let p : Fin (d + 2) → ℝ := fun m ↦ G.staggeredPartition ⟨i.1 + 1 + m.1, by omega⟩
  have hp_mono : Monotone p := fun m n hmn ↦
    G.strictMono_staggeredPartition.monotone (Fin.mk_le_mk.mpr (by omega))
  have hp0 : p 0 = G.staggeredNode i := by
    change G.staggeredPartition ⟨i.1 + 1, by omega⟩ = G.staggeredNode i
    exact G.staggeredPartition_succ i
  have hplast : p (Fin.last (d + 1)) = G.b := by
    change G.staggeredPartition ⟨i.1 + 1 + (d + 1), by omega⟩ = G.b
    rw [show (⟨i.1 + 1 + (d + 1), by omega⟩ : Fin (K + 2 + 2)) =
      ⟨K + 2 + 1, Nat.lt_succ_self (K + 2 + 1)⟩ from Fin.ext (by simp; omega)]
    exact G.staggeredPartition_last
  have hint : MeasureTheory.RiemannLiouvilleIntegrableRight (2 - α) G.b
      (G.piecewiseLinearInterp v) (G.staggeredNode i) :=
    MeasureTheory.riemannLiouvilleIntegrableRight_of_continuousOn hβ
      (G.continuous_piecewiseLinearInterp v).continuousOn
  rw [MeasureTheory.riemannLiouvilleIntegralRight_eq_finset_sum_intervalIntegral
    hp_mono hp0 hplast hint]
  simp only [smul_eq_mul]
  rw [Fin.sum_univ_castSucc]
  set iL : Fin (K + 2) := ⟨K + 1, by omega⟩
  set iP : Fin (K + 2) := ⟨K, by omega⟩
  set xL := G.staggeredNode iL
  set xi := G.staggeredNode i
  have hxi_le : xi ≤ xL := G.strictMono_staggeredNode.monotone (Fin.mk_le_mk.mpr (by omega))
  have hlast_eq : ∫ t in p (Fin.last d).castSucc..p (Fin.last d).succ,
      ((t - xi) ^ (2 - α - 1) / Real.Gamma (2 - α)) * G.piecewiseLinearInterp v t =
      G.extrapRight v * ((G.b - xi) ^ (2 - α) / Real.Gamma (3 - α) - omegaR G α i (K + 1)) -
        v iL * ((xL - xi) ^ (2 - α) / Real.Gamma (3 - α)) + v iL * omegaR G α i (K + 1) := by
    have hp_c : p (Fin.last d).castSucc = xL := by
      change G.staggeredPartition ⟨i.1 + 1 + d, by omega⟩ = G.staggeredNode iL
      rw [show (⟨i.1 + 1 + d, by omega⟩ : Fin (K + 2 + 2)) =
        ⟨iL.1 + 1, by omega⟩ from Fin.ext (by simp [iL]; omega)]
      exact G.staggeredPartition_succ iL
    have hp_s : p (Fin.last d).succ = G.b := by
      change G.staggeredPartition ⟨i.1 + 1 + (d + 1), by omega⟩ = G.b
      rw [show (⟨i.1 + 1 + (d + 1), by omega⟩ : Fin (K + 2 + 2)) =
        ⟨K + 2 + 1, Nat.lt_succ_self (K + 2 + 1)⟩ from Fin.ext (by simp; omega)]
      exact G.staggeredPartition_last
    rw [hp_c, hp_s]
    have hcongr : (∫ t in xL..G.b,
          ((t - xi) ^ (2 - α - 1) / Real.Gamma (2 - α)) * G.piecewiseLinearInterp v t) =
        ∫ t in xL..G.b, ((t - xi) ^ (2 - α - 1) / Real.Gamma (2 - α)) *
          ((G.b - t) / (G.b - xL) * v iL + (t - xL) / (G.b - xL) * G.extrapRight v) := by
      refine intervalIntegral.integral_congr fun t ht ↦ ?_
      have hxL_def : G.staggeredNode ⟨K + 2 - 1, by omega⟩ = xL := rfl
      have hiL_def : (⟨K + 2 - 1, by omega⟩ : Fin (K + 2)) = iL := rfl
      rw [← hxL_def, Set.uIcc_of_le G.staggeredNode_last_lt_b.le] at ht
      rw [G.piecewiseLinearInterp_eq_right v ht.1, G.staggeredStepRight_def, hxL_def, hiL_def]
      ring
    have hxL_def : G.staggeredNode ⟨K + 2 - 1, by omega⟩ = xL := rfl
    have hxi_def : G.staggeredNode i = xi := rfl
    have hxL_lt_b : xL < G.b := G.staggeredNode_last_lt_b
    rw [hcongr, MeasureTheory.integral_rightKernel_mul_affine hβ hxi_le hxL_lt_b,
      show omegaR G α i (K + 1) = omegaR G α i (K + 2 - 1) from rfl,
      omegaR_last G α i, G.staggeredStepRight_def, hxL_def, hxi_def]
    have hstep_ne : G.b - xL ≠ 0 := (sub_pos.mpr hxL_lt_b).ne'
    rw [show (2 - α : ℝ) + 1 = 3 - α by ring, show (2 - α : ℝ) + 2 = 4 - α by ring, hGamma_rec]
    field [hGamma3, hstep_ne, (by linarith : (3 - α : ℝ) ≠ 0)]
  have hhead_eq : (∑ m : Fin d,
        ∫ t in p m.castSucc.castSucc..p m.castSucc.succ,
          ((t - xi) ^ (2 - α - 1) / Real.Gamma (2 - α)) * G.piecewiseLinearInterp v t) =
      v iL * ((xL - xi) ^ (2 - α) / Real.Gamma (3 - α)) +
        ∑ m : Fin d,
          (v ⟨i.1 + m.1, by omega⟩ - v ⟨i.1 + m.1 + 1, by omega⟩) *
            omegaR G α i (i.1 + m.1) := by
    have hterm : ∀ m : Fin d,
        (∫ t in p m.castSucc.castSucc..p m.castSucc.succ,
          ((t - xi) ^ (2 - α - 1) / Real.Gamma (2 - α)) * G.piecewiseLinearInterp v t) =
        (v ⟨i.1 + m.1 + 1, by omega⟩ * (G.staggeredNode ⟨i.1 + m.1 + 1, by omega⟩ - xi) ^ (2 - α) -
          v ⟨i.1 + m.1, by omega⟩ * (G.staggeredNode ⟨i.1 + m.1, by omega⟩ - xi) ^ (2 - α)) /
          Real.Gamma (3 - α) +
        (v ⟨i.1 + m.1, by omega⟩ - v ⟨i.1 + m.1 + 1, by omega⟩) *
          omegaR G α i (i.1 + m.1) := by
      intro m
      set xk := G.staggeredNode ⟨i.1 + m.1, by omega⟩
      set xk1 := G.staggeredNode ⟨i.1 + m.1 + 1, by omega⟩
      have hxk_lt : xk < xk1 :=
        G.strictMono_staggeredNode (Fin.mk_lt_mk.mpr (Nat.lt_succ_self (i.1 + m.1)))
      have hxi_xk : xi ≤ xk := G.strictMono_staggeredNode.monotone (Fin.mk_le_mk.mpr (by omega))
      have hp1 : p m.castSucc.castSucc = xk := by
        change G.staggeredPartition ⟨i.1 + 1 + m.1, by omega⟩ = xk
        rw [show (⟨i.1 + 1 + m.1, by omega⟩ : Fin (K + 2 + 2)) =
          ⟨(⟨i.1 + m.1, by omega⟩ : Fin (K + 2)).1 + 1, by omega⟩ from Fin.ext (by simp; omega)]
        exact G.staggeredPartition_succ _
      have hp2 : p m.castSucc.succ = xk1 := by
        change G.staggeredPartition ⟨i.1 + 1 + (m.1 + 1), by omega⟩ = xk1
        rw [show (⟨i.1 + 1 + (m.1 + 1), by omega⟩ : Fin (K + 2 + 2)) =
          ⟨(⟨i.1 + m.1 + 1, by omega⟩ : Fin (K + 2)).1 + 1, by omega⟩ from Fin.ext (by simp; omega)]
        exact G.staggeredPartition_succ _
      rw [hp1, hp2]
      have hcongr : (∫ t in xk..xk1,
            ((t - xi) ^ (2 - α - 1) / Real.Gamma (2 - α)) * G.piecewiseLinearInterp v t) =
          ∫ t in xk..xk1, ((t - xi) ^ (2 - α - 1) / Real.Gamma (2 - α)) *
            ((xk1 - t) / (xk1 - xk) * v ⟨i.1 + m.1, by omega⟩ +
              (t - xk) / (xk1 - xk) * v ⟨i.1 + m.1 + 1, by omega⟩) := by
        refine intervalIntegral.integral_congr fun t ht ↦ ?_
        rw [Set.uIcc_of_le hxk_lt.le] at ht
        rw [G.piecewiseLinearInterp_eq_interior v ⟨i.1 + m.1, by omega⟩ ht.1 ht.2,
          G.staggeredStepInterior_apply]
        have hsub1 : (⟨(⟨i.1 + m.1, by omega⟩ : Fin (K + 2 - 1)).1 + 1, by omega⟩ : Fin (K + 2)) =
            ⟨i.1 + m.1 + 1, by omega⟩ := Fin.ext (by simp)
        have hsub0 : (⟨(⟨i.1 + m.1, by omega⟩ : Fin (K + 2 - 1)).1, by omega⟩ : Fin (K + 2)) =
            ⟨i.1 + m.1, by omega⟩ := rfl
        rw [hsub1, hsub0]
        change ((t - xi) ^ (2 - α - 1) / Real.Gamma (2 - α)) *
            (((xk1 - t) * v ⟨i.1 + m.1, by omega⟩ + (t - xk) * v ⟨i.1 + m.1 + 1, by omega⟩) /
              (xk1 - xk)) = _
        ring
      rw [hcongr, MeasureTheory.integral_rightKernel_mul_affine hβ hxi_xk hxk_lt,
        omegaR_of_lt_last G α i (by omega) (by omega), G.staggeredStepInterior_apply]
      have hsub1 : (⟨(⟨i.1 + m.1, by omega⟩ : Fin (K + 2 - 1)).1 + 1, by omega⟩ : Fin (K + 2)) =
          ⟨i.1 + m.1 + 1, by omega⟩ := Fin.ext (by simp)
      have hsub0 : (⟨(⟨i.1 + m.1, by omega⟩ : Fin (K + 2 - 1)).1, by omega⟩ : Fin (K + 2)) =
          ⟨i.1 + m.1, by omega⟩ := rfl
      rw [hsub1, hsub0]
      have hstep_ne : xk1 - xk ≠ 0 := (sub_pos.mpr hxk_lt).ne'
      rw [show (2 - α : ℝ) + 1 = 3 - α by ring, show (2 - α : ℝ) + 2 = 4 - α by ring, hGamma_rec]
      field [hGamma3, hstep_ne, (by linarith : (3 - α : ℝ) ≠ 0)]
    rw [Finset.sum_congr rfl fun m _ ↦ hterm m, Finset.sum_add_distrib]
    have htele : (∑ m : Fin d,
          (v ⟨i.1 + m.1 + 1, by omega⟩ *
              (G.staggeredNode ⟨i.1 + m.1 + 1, by omega⟩ - xi) ^ (2 - α) -
            v ⟨i.1 + m.1, by omega⟩ *
              (G.staggeredNode ⟨i.1 + m.1, by omega⟩ - xi) ^ (2 - α)) /
            Real.Gamma (3 - α)) =
        (v iL * (xL - xi) ^ (2 - α) - v i * (xi - xi) ^ (2 - α)) / Real.Gamma (3 - α) := by
      simp_rw [← Finset.sum_div]
      congr 1
      have hsub := sum_fin_sub (fun m : Fin (d + 1) ↦
        v ⟨i.1 + m.1, by omega⟩ * (G.staggeredNode ⟨i.1 + m.1, by omega⟩ - xi) ^ (2 - α))
      have h0_eq : v ⟨i.1 + (0 : Fin (d + 1)).1, by omega⟩ *
          (G.staggeredNode ⟨i.1 + (0 : Fin (d + 1)).1, by omega⟩ - xi) ^ (2 - α) =
          v i * (xi - xi) ^ (2 - α) := by
        have hidx0 : (⟨i.1 + (0 : Fin (d + 1)).1, by omega⟩ : Fin (K + 2)) = i :=
          Fin.ext (by simp)
        rw [hidx0]
      have hl_eq : v ⟨i.1 + (⟨d, Nat.lt_succ_self d⟩ : Fin (d + 1)).1, by omega⟩ *
          (G.staggeredNode ⟨i.1 + (⟨d, Nat.lt_succ_self d⟩ : Fin (d + 1)).1, by omega⟩ - xi) ^
            (2 - α) =
          v iL * (xL - xi) ^ (2 - α) := by
        have hidx : (⟨i.1 + (⟨d, Nat.lt_succ_self d⟩ : Fin (d + 1)).1, by omega⟩ : Fin (K + 2)) =
            iL := Fin.ext (by simp [iL]; omega)
        rw [hidx]
      refine (Finset.sum_congr rfl fun m _ ↦ rfl).trans (hsub.trans ?_)
      rw [hl_eq, h0_eq]
    rw [htele, sub_self, Real.zero_rpow hβ.ne', mul_zero, sub_zero, mul_div_assoc]
  have hextend : (∑ m : Fin d,
        (v ⟨i.1 + m.1, by omega⟩ - v ⟨i.1 + m.1 + 1, by omega⟩) *
          omegaR G α i (i.1 + m.1)) =
      ∑ k : Fin (K + 1),
        (v ⟨k.1, by omega⟩ - v ⟨k.1 + 1, by omega⟩) * omegaR G α i k.1 := by
    have h1 : (∑ m : Fin d,
          (v ⟨i.1 + m.1, by omega⟩ - v ⟨i.1 + m.1 + 1, by omega⟩) *
            omegaR G α i (i.1 + m.1)) =
        ∑ k : Fin (K + 1), if i.1 ≤ k.1 then
          (v ⟨k.1, by omega⟩ - v ⟨k.1 + 1, by omega⟩) * omegaR G α i k.1 else 0 := by
      rw [← Finset.sum_filter]
      refine Finset.sum_bij (fun m _ ↦ ⟨i.1 + m.1, by omega⟩) (fun m _ ↦ ?_)
        (fun a b _ _ hab ↦ Fin.ext (by simp at hab; omega)) (fun k hk ↦ ?_) (fun m _ ↦ rfl)
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.le_add_right _ _⟩
      · have hik : i.1 ≤ k.1 := (Finset.mem_filter.mp hk).2
        refine ⟨⟨k.1 - i.1, by omega⟩, Finset.mem_univ _, Fin.ext (by simp; omega)⟩
    rw [h1]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    split_ifs with hk
    · rfl
    · rw [omegaR_of_lt G α i (by omega), mul_zero]
  rw [hhead_eq, hlast_eq, hextend]
  let g : ℕ → ℝ := fun m ↦ if m = 0 then 0 else omegaR G α i (m - 1)
  have hg_succ : ∀ m, g (m + 1) = omegaR G α i m := fun m ↦ by simp [g]
  have hsum_K : (∑ k : Fin (K + 1),
        (v ⟨k.1, by omega⟩ - v ⟨k.1 + 1, by omega⟩) * omegaR G α i k.1) =
      (∑ m : Fin K, (g (m.1 + 1) - g m.1) * v ⟨m.1, by omega⟩) -
        v iP * (if K = 0 then 0 else omegaR G α i (K - 1)) +
        (v iP - v iL) * omegaR G α i K := by
    have hind := sum_diff_mul_eq_right (fun m : Fin (K + 1) ↦ v ⟨m.1, by omega⟩) g rfl
    have hsplit := Fin.sum_univ_castSucc (fun k : Fin (K + 1) ↦
      (v ⟨k.1, by omega⟩ - v ⟨k.1 + 1, by omega⟩) * omegaR G α i k.1)
    have hcongr1 : (∑ m : Fin K, (v ⟨m.castSucc.1, by omega⟩ - v ⟨m.castSucc.1 + 1, by omega⟩) *
          omegaR G α i m.castSucc.1) =
        ∑ m : Fin K, (v ⟨m.castSucc.1, by omega⟩ - v ⟨m.succ.1, by omega⟩) * g (m.1 + 1) := by
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [hg_succ]; rfl
    have hterm_last : (v ⟨(Fin.last K).1, by omega⟩ - v ⟨(Fin.last K).1 + 1, by omega⟩) *
          omegaR G α i (Fin.last K).1 =
        (v iP - v iL) * omegaR G α i K := rfl
    rw [hsplit, hcongr1, hind, hterm_last]
    change (∑ m : Fin K, (g (m.1 + 1) - g m.1) * v ⟨m.1, by omega⟩) - v iP * g K +
        (v iP - v iL) * omegaR G α i K = _
    rfl
  rw [hsum_K, directRightFracApprox_def, Fin.sum_univ_castSucc]
  have hR_match : (∑ k : Fin (K + 1), qR G α i k.castSucc * v k.castSucc) =
      (∑ m : Fin K, qR G α i m.castSucc.castSucc * v m.castSucc.castSucc) +
        qR G α i (Fin.last K).castSucc * v (Fin.last K).castSucc := by
    rw [Fin.sum_univ_castSucc]
  rw [hR_match]
  have hhead_rhs : (∑ m : Fin K,
        qR G α i m.castSucc.castSucc * v m.castSucc.castSucc) =
      ∑ m : Fin K, (g (m.1 + 1) - g m.1) * v ⟨m.1, by omega⟩ :=
    Finset.sum_congr rfl fun m _ ↦ by
      rw [qR_of_lt_penult G α i m.castSucc.castSucc (by simp)]; rfl
  rw [hhead_rhs]
  have hP_eq : (Fin.last K).castSucc = iP := Fin.ext rfl
  have hL_eq : Fin.last (K + 1) = iL := Fin.ext rfl
  have hP_idx : (⟨K + 2 - 2, by omega⟩ : Fin (K + 2)) = iP := Fin.ext (by simp [iP])
  have hL_idx : (⟨K + 2 - 1, by omega⟩ : Fin (K + 2)) = iL := Fin.ext (by simp [iL])
  rw [hP_eq, hL_eq, ← hP_idx, qR_penult G α i, ← hL_idx, qR_last G α i, hP_idx, hL_idx]
  simp only [show K + 2 - 2 = K by omega, show K + 2 - 3 = K - 1 by omega,
    show K + 2 - 1 = K + 1 by omega]
  have hext : G.extrapRight v =
      ((2 * G.cellSize iL + G.cellSize iP) * v iL - G.cellSize iL * v iP) /
        (G.cellSize iP + G.cellSize iL) := rfl
  have hden : G.cellSize iP + G.cellSize iL ≠ 0 :=
    (add_pos (G.cellSize_pos iP) (G.cellSize_pos iL)).ne'
  have hden2 : G.cellSize iL + G.cellSize iP ≠ 0 := by
    rw [add_comm]
    exact hden
  have hxi : G.staggeredNode i = xi := rfl
  rw [hext, hxi]
  field [hden, hden2]

/-! ### 3. Fully Discrete Direct Fractional CN-BCFD Scheme -/

/-- Discrete fractional flux $p_{k+1/2}^n$ on the primary cell interfaces
$k \in \mathrm{Fin}\ (M + 1)$ in `\eqref{equ:sche-cn-bcfd}`:
$p_{1/2}^n = \phi(t_n)$, $p_{M+1/2}^n = \varphi(t_n)$, and for $1 \le i \le M - 1$,
$p_{i+1/2}^n = \gamma K^L(x_{i+1/2}, t_n) d_x g_{i+1/2}^{L,n} +
(1 - \gamma) K^R(x_{i+1/2}, t_n) d_x g_{i+1/2}^{R,n}$. -/
def directFluxHalf (P : ContinuousSFDE1D) {M : ℕ} (G : NonuniformGrid M)
    (t : ℝ) (uVec : Fin M → ℝ) (k : Fin (M + 1)) : ℝ :=
  let gL := directLeftFracApprox G P.α uVec
  let gR := directRightFracApprox G P.α uVec
  if hk0 : k.1 = 0 then P.phi t
  else if hkM : k.1 = M then P.varphi t
  else
    let idx : Fin (M - 1) := ⟨k.1 - 1, by omega⟩
    P.γ * P.K_L (G.xHalf ⟨idx.1 + 1, by omega⟩) t * G.primalDiff gL idx +
      (1 - P.γ) * P.K_R (G.xHalf ⟨idx.1 + 1, by omega⟩) t * G.primalDiff gR idx

@[simp, grind =] lemma directFluxHalf_zero (P : ContinuousSFDE1D) {M : ℕ} (G : NonuniformGrid M)
    (t : ℝ) (uVec : Fin M → ℝ) :
    directFluxHalf P G t uVec 0 = P.phi t := rfl

@[simp, grind =] lemma directFluxHalf_last (P : ContinuousSFDE1D) {M : ℕ}
    (G : NonuniformGrid M) (t : ℝ) (uVec : Fin M → ℝ) :
    directFluxHalf P G t uVec ⟨M, Nat.lt_succ_self M⟩ = P.varphi t := by
  have hM := G.hM
  simp [directFluxHalf, show M ≠ 0 by omega]

lemma directFluxHalf_interior (P : ContinuousSFDE1D) {M : ℕ} (G : NonuniformGrid M)
    (t : ℝ) (uVec : Fin M → ℝ) (i : Fin (M - 1)) :
    directFluxHalf P G t uVec ⟨i.1 + 1, by omega⟩ =
      P.γ * P.K_L (G.xHalf ⟨i.1 + 1, by omega⟩) t *
          G.primalDiff (directLeftFracApprox G P.α uVec) i +
        (1 - P.γ) * P.K_R (G.xHalf ⟨i.1 + 1, by omega⟩) t *
          G.primalDiff (directRightFracApprox G P.α uVec) i := by
  have hM : i.1 + 1 ≠ M := by omega
  simp [directFluxHalf, hM]

/-- Fully discrete direct fractional Crank–Nicolson BCFD solution predicate
`\eqref{equ:sche-cn-bcfd}` for `u : ℕ → Fin M → ℝ` over `N` uniform time steps on $[0, T]$. -/
def IsDirectCNBCFDSolution (P : ContinuousSFDE1D) {M : ℕ} (G : NonuniformGrid M)
    (N : ℕ) (u : ℕ → Fin M → ℝ) : Prop :=
  0 < N ∧
  (∀ n, 1 ≤ n → n ≤ N →
    let τ := P.T / (N : ℝ)
    let t := temporalNode P.T N
    let pCurr := directFluxHalf P G (t n) (u n)
    let pPrev := directFluxHalf P G (t (n - 1)) (u (n - 1))
    ∀ i : Fin M,
      temporalBackwardDiff τ (fun k ↦ u k i) n - (1 / 2 : ℝ) * G.fluxDiff pCurr i =
        (1 / 2 : ℝ) * G.fluxDiff pPrev i + P.f (G.staggeredNode i) (temporalMidpoint t n)) ∧
  (∀ i : Fin M, u 0 i = P.u0 (G.staggeredNode i))

lemma isDirectCNBCFDSolution_iff (P : ContinuousSFDE1D) {M : ℕ} (G : NonuniformGrid M)
    (N : ℕ) (u : ℕ → Fin M → ℝ) :
    IsDirectCNBCFDSolution P G N u ↔
      0 < N ∧
      (∀ n, 1 ≤ n → n ≤ N →
        let τ := P.T / (N : ℝ)
        let t := temporalNode P.T N
        let pCurr := directFluxHalf P G (t n) (u n)
        let pPrev := directFluxHalf P G (t (n - 1)) (u (n - 1))
        ∀ i : Fin M,
          temporalBackwardDiff τ (fun k ↦ u k i) n - (1 / 2 : ℝ) * G.fluxDiff pCurr i =
            (1 / 2 : ℝ) * G.fluxDiff pPrev i +
              P.f (G.staggeredNode i) (temporalMidpoint t n)) ∧
      (∀ i : Fin M, u 0 i = P.u0 (G.staggeredNode i)) := Iff.rfl

/-! ### 4. Dense Stiffness Matrix Formulation (`\eqref{equ:matrix form}`–`\eqref{coeff:e2}`) -/

/-- Stiffness scaling vector $\bm{D}_+^{L,n}$ in `\eqref{coeff:e1}`:
$(\bm{D}_+^{L,n})_i = \mathcal{K}_{i+3/2}^{L,n} / h_{i+1}$ for $i < M - 1$ and $0$ at $i = M - 1$,
where $\mathcal{K}_{k+1/2}^{L,n} = K^L(x_{k+1/2}, t) / h_{k+1/2}$. -/
def directStiffnessVecPosL (P : ContinuousSFDE1D) {M : ℕ} (G : NonuniformGrid M)
    (t : ℝ) (i : Fin M) : ℝ :=
  if hi : i.1 + 1 < M then
    (P.K_L (G.xHalf ⟨i.1 + 1, by omega⟩) t / G.staggeredStepInterior ⟨i.1, by omega⟩) /
      G.cellSize i
  else 0

lemma directStiffnessVecPosL_def (P : ContinuousSFDE1D) {M : ℕ} (G : NonuniformGrid M)
    (t : ℝ) (i : Fin M) :
    directStiffnessVecPosL P G t i =
      if hi : i.1 + 1 < M then
        (P.K_L (G.xHalf ⟨i.1 + 1, by omega⟩) t / G.staggeredStepInterior ⟨i.1, by omega⟩) /
          G.cellSize i
      else 0 := rfl

/-- Stiffness scaling vector $\bm{D}_-^{L,n}$ in `\eqref{coeff:e1}`:
$(\bm{D}_-^{L,n})_i = 0$ at $i = 0$ and $\mathcal{K}_{i+1/2}^{L,n} / h_{i+1}$ for $0 < i$. -/
def directStiffnessVecNegL (P : ContinuousSFDE1D) {M : ℕ} (G : NonuniformGrid M)
    (t : ℝ) (i : Fin M) : ℝ :=
  if hi : 0 < i.1 then
    (P.K_L (G.xHalf ⟨i.1, by omega⟩) t / G.staggeredStepInterior ⟨i.1 - 1, by omega⟩) /
      G.cellSize i
  else 0

lemma directStiffnessVecNegL_def (P : ContinuousSFDE1D) {M : ℕ} (G : NonuniformGrid M)
    (t : ℝ) (i : Fin M) :
    directStiffnessVecNegL P G t i =
      if hi : 0 < i.1 then
        (P.K_L (G.xHalf ⟨i.1, by omega⟩) t / G.staggeredStepInterior ⟨i.1 - 1, by omega⟩) /
          G.cellSize i
      else 0 := rfl

/-- Stiffness scaling vector $\bm{D}_+^{R,n}$ in `\eqref{coeff:e2}`:
$(\bm{D}_+^{R,n})_i = \mathcal{K}_{i+3/2}^{R,n} / h_{i+1}$ for $i < M - 1$ and $0$ at
$i = M - 1$. -/
def directStiffnessVecPosR (P : ContinuousSFDE1D) {M : ℕ} (G : NonuniformGrid M)
    (t : ℝ) (i : Fin M) : ℝ :=
  if hi : i.1 + 1 < M then
    (P.K_R (G.xHalf ⟨i.1 + 1, by omega⟩) t / G.staggeredStepInterior ⟨i.1, by omega⟩) /
      G.cellSize i
  else 0

lemma directStiffnessVecPosR_def (P : ContinuousSFDE1D) {M : ℕ} (G : NonuniformGrid M)
    (t : ℝ) (i : Fin M) :
    directStiffnessVecPosR P G t i =
      if hi : i.1 + 1 < M then
        (P.K_R (G.xHalf ⟨i.1 + 1, by omega⟩) t / G.staggeredStepInterior ⟨i.1, by omega⟩) /
          G.cellSize i
      else 0 := rfl

/-- Stiffness scaling vector $\bm{D}_-^{R,n}$ in `\eqref{coeff:e2}`:
$(\bm{D}_-^{R,n})_i = 0$ at $i = 0$ and $\mathcal{K}_{i+1/2}^{R,n} / h_{i+1}$ for $0 < i$. -/
def directStiffnessVecNegR (P : ContinuousSFDE1D) {M : ℕ} (G : NonuniformGrid M)
    (t : ℝ) (i : Fin M) : ℝ :=
  if hi : 0 < i.1 then
    (P.K_R (G.xHalf ⟨i.1, by omega⟩) t / G.staggeredStepInterior ⟨i.1 - 1, by omega⟩) /
      G.cellSize i
  else 0

lemma directStiffnessVecNegR_def (P : ContinuousSFDE1D) {M : ℕ} (G : NonuniformGrid M)
    (t : ℝ) (i : Fin M) :
    directStiffnessVecNegR P G t i =
      if hi : 0 < i.1 then
        (P.K_R (G.xHalf ⟨i.1, by omega⟩) t / G.staggeredStepInterior ⟨i.1 - 1, by omega⟩) /
          G.cellSize i
      else 0 := rfl

/-- Forward difference quadrature matrix $\bm{A}_+^L$ in `\eqref{coeff:e2}`: row `i < M - 1`
equals $q_{i+2,\cdot}^L - q_{i+1,\cdot}^L$ and row `M - 1` vanishes. -/
def directDiffMatPosL {M : ℕ} (G : NonuniformGrid M) (α : ℝ) : Matrix (Fin M) (Fin M) ℝ :=
  Matrix.of fun i j ↦ if hi : i.1 + 1 < M then qL G α ⟨i.1 + 1, hi⟩ j - qL G α i j else 0

lemma directDiffMatPosL_apply {M : ℕ} (G : NonuniformGrid M) (α : ℝ) (i j : Fin M) :
    directDiffMatPosL G α i j =
      if hi : i.1 + 1 < M then qL G α ⟨i.1 + 1, hi⟩ j - qL G α i j else 0 := rfl

/-- Backward difference quadrature matrix $\bm{A}_-^L$ in `\eqref{coeff:e2}`: row `0` vanishes
and row `i > 0` equals $q_{i+1,\cdot}^L - q_{i,\cdot}^L$. -/
def directDiffMatNegL {M : ℕ} (G : NonuniformGrid M) (α : ℝ) : Matrix (Fin M) (Fin M) ℝ :=
  Matrix.of fun i j ↦ if hi : 0 < i.1 then qL G α i j - qL G α ⟨i.1 - 1, by omega⟩ j else 0

lemma directDiffMatNegL_apply {M : ℕ} (G : NonuniformGrid M) (α : ℝ) (i j : Fin M) :
    directDiffMatNegL G α i j =
      if hi : 0 < i.1 then qL G α i j - qL G α ⟨i.1 - 1, by omega⟩ j else 0 := rfl

/-- Forward difference quadrature matrix $\bm{A}_+^R$ in `\eqref{coeff:e2}`: row `i < M - 1`
equals $q_{i+2,\cdot}^R - q_{i+1,\cdot}^R$ and row `M - 1` vanishes. -/
def directDiffMatPosR {M : ℕ} (G : NonuniformGrid M) (α : ℝ) : Matrix (Fin M) (Fin M) ℝ :=
  Matrix.of fun i j ↦ if hi : i.1 + 1 < M then qR G α ⟨i.1 + 1, hi⟩ j - qR G α i j else 0

lemma directDiffMatPosR_apply {M : ℕ} (G : NonuniformGrid M) (α : ℝ) (i j : Fin M) :
    directDiffMatPosR G α i j =
      if hi : i.1 + 1 < M then qR G α ⟨i.1 + 1, hi⟩ j - qR G α i j else 0 := rfl

/-- Backward difference quadrature matrix $\bm{A}_-^R$ in `\eqref{coeff:e2}`: row `0` vanishes
and row `i > 0` equals $q_{i+1,\cdot}^R - q_{i,\cdot}^R$. -/
def directDiffMatNegR {M : ℕ} (G : NonuniformGrid M) (α : ℝ) : Matrix (Fin M) (Fin M) ℝ :=
  Matrix.of fun i j ↦ if hi : 0 < i.1 then qR G α i j - qR G α ⟨i.1 - 1, by omega⟩ j else 0

lemma directDiffMatNegR_apply {M : ℕ} (G : NonuniformGrid M) (α : ℝ) (i j : Fin M) :
    directDiffMatNegR G α i j =
      if hi : 0 < i.1 then qR G α i j - qR G α ⟨i.1 - 1, by omega⟩ j else 0 := rfl

/-- Dense spatial stiffness matrix $\bm{A}^n$ of order $M$ in `\eqref{coeff-a}`:
$\bm{A}^n = \gamma (\mathrm{diag}(\bm{D}_+^{L,n}) \bm{A}_+^L -
\mathrm{diag}(\bm{D}_-^{L,n}) \bm{A}_-^L) +
(1 - \gamma) (\mathrm{diag}(\bm{D}_+^{R,n}) \bm{A}_+^R -
\mathrm{diag}(\bm{D}_-^{R,n}) \bm{A}_-^R)$. -/
def directStiffnessMatrix (P : ContinuousSFDE1D) {M : ℕ} (G : NonuniformGrid M)
    (t : ℝ) : Matrix (Fin M) (Fin M) ℝ :=
  P.γ • (Matrix.diagonal (directStiffnessVecPosL P G t) * directDiffMatPosL G P.α -
      Matrix.diagonal (directStiffnessVecNegL P G t) * directDiffMatNegL G P.α) +
    (1 - P.γ) • (Matrix.diagonal (directStiffnessVecPosR P G t) * directDiffMatPosR G P.α -
      Matrix.diagonal (directStiffnessVecNegR P G t) * directDiffMatNegR G P.α)

lemma directStiffnessMatrix_def (P : ContinuousSFDE1D) {M : ℕ} (G : NonuniformGrid M)
    (t : ℝ) :
    directStiffnessMatrix P G t =
      P.γ • (Matrix.diagonal (directStiffnessVecPosL P G t) * directDiffMatPosL G P.α -
          Matrix.diagonal (directStiffnessVecNegL P G t) * directDiffMatNegL G P.α) +
        (1 - P.γ) • (Matrix.diagonal (directStiffnessVecPosR P G t) * directDiffMatPosR G P.α -
          Matrix.diagonal (directStiffnessVecNegR P G t) * directDiffMatNegR G P.α) := rfl

/-- Discrete right-hand side vector $\bm{F}^{n-1/2}$ incorporating source evaluations and the
fractional Neumann boundary flux contributions at $x_{1/2} = a$ and $x_{M+1/2} = b$. -/
def directRHS (P : ContinuousSFDE1D) {M : ℕ} (G : NonuniformGrid M)
    (tPrev tCurr : ℝ) (i : Fin M) : ℝ :=
  P.f (G.staggeredNode i) ((tCurr + tPrev) / 2) -
    (if i.1 = 0 then (P.phi tCurr + P.phi tPrev) / (2 * G.cellSize i) else 0) +
    (if i.1 + 1 = M then (P.varphi tCurr + P.varphi tPrev) / (2 * G.cellSize i) else 0)

lemma directRHS_def (P : ContinuousSFDE1D) {M : ℕ} (G : NonuniformGrid M)
    (tPrev tCurr : ℝ) (i : Fin M) :
    directRHS P G tPrev tCurr i =
      P.f (G.staggeredNode i) ((tCurr + tPrev) / 2) -
        (if i.1 = 0 then (P.phi tCurr + P.phi tPrev) / (2 * G.cellSize i) else 0) +
        (if i.1 + 1 = M then (P.varphi tCurr + P.varphi tPrev) / (2 * G.cellSize i) else 0) :=
  rfl

private lemma mulVec_diffMatPosL {M : ℕ} (G : NonuniformGrid M) (α : ℝ) (v : Fin M → ℝ)
    (i : Fin M) :
    (directDiffMatPosL G α *ᵥ v) i =
      if hi : i.1 + 1 < M then
        directLeftFracApprox G α v ⟨i.1 + 1, hi⟩ - directLeftFracApprox G α v i
      else 0 := by
  rw [Matrix.mulVec, dotProduct]
  simp only [directDiffMatPosL, Matrix.of_apply]
  split_ifs with hi
  · simp [sub_mul, Finset.sum_sub_distrib, directLeftFracApprox_def]
  · simp

private lemma mulVec_diffMatNegL {M : ℕ} (G : NonuniformGrid M) (α : ℝ) (v : Fin M → ℝ)
    (i : Fin M) :
    (directDiffMatNegL G α *ᵥ v) i =
      if hi : 0 < i.1 then
        directLeftFracApprox G α v i - directLeftFracApprox G α v ⟨i.1 - 1, by omega⟩
      else 0 := by
  rw [Matrix.mulVec, dotProduct]
  simp only [directDiffMatNegL, Matrix.of_apply]
  split_ifs with hi
  · simp [sub_mul, Finset.sum_sub_distrib, directLeftFracApprox_def]
  · simp

private lemma mulVec_diffMatPosR {M : ℕ} (G : NonuniformGrid M) (α : ℝ) (v : Fin M → ℝ)
    (i : Fin M) :
    (directDiffMatPosR G α *ᵥ v) i =
      if hi : i.1 + 1 < M then
        directRightFracApprox G α v ⟨i.1 + 1, hi⟩ - directRightFracApprox G α v i
      else 0 := by
  rw [Matrix.mulVec, dotProduct]
  simp only [directDiffMatPosR, Matrix.of_apply]
  split_ifs with hi
  · simp [sub_mul, Finset.sum_sub_distrib, directRightFracApprox_def]
  · simp

private lemma mulVec_diffMatNegR {M : ℕ} (G : NonuniformGrid M) (α : ℝ) (v : Fin M → ℝ)
    (i : Fin M) :
    (directDiffMatNegR G α *ᵥ v) i =
      if hi : 0 < i.1 then
        directRightFracApprox G α v i - directRightFracApprox G α v ⟨i.1 - 1, by omega⟩
      else 0 := by
  rw [Matrix.mulVec, dotProduct]
  simp only [directDiffMatNegR, Matrix.of_apply]
  split_ifs with hi
  · simp [sub_mul, Finset.sum_sub_distrib, directRightFracApprox_def]
  · simp

private lemma directFluxHalf_succ_eq (P : ContinuousSFDE1D) {M : ℕ} (G : NonuniformGrid M)
    (t : ℝ) (v : Fin M → ℝ) (i : Fin M) :
    directFluxHalf P G t v i.succ =
      if hi : i.1 + 1 < M then
        P.γ * P.K_L (G.xHalf ⟨i.1 + 1, by omega⟩) t *
            ((directLeftFracApprox G P.α v ⟨i.1 + 1, hi⟩ - directLeftFracApprox G P.α v i) /
              G.staggeredStepInterior ⟨i.1, by omega⟩) +
          (1 - P.γ) * P.K_R (G.xHalf ⟨i.1 + 1, by omega⟩) t *
            ((directRightFracApprox G P.α v ⟨i.1 + 1, hi⟩ - directRightFracApprox G P.α v i) /
              G.staggeredStepInterior ⟨i.1, by omega⟩)
      else P.varphi t := by
  have hM := G.hM
  by_cases hi : i.1 + 1 < M
  · simp only [hi, ↓reduceDIte]
    have hsucc : (i.succ : Fin (M + 1)) =
        ⟨(⟨i.1, by omega⟩ : Fin (M - 1)).1 + 1, by omega⟩ := rfl
    rw [hsucc, directFluxHalf_interior]
    simp only [G.primalDiff_apply]
  · simp only [hi, ↓reduceDIte]
    have hsucc : (i.succ : Fin (M + 1)) = ⟨M, Nat.lt_succ_self M⟩ := Fin.ext (by simp; omega)
    rw [hsucc, directFluxHalf_last]

private lemma directFluxHalf_castSucc_eq (P : ContinuousSFDE1D) {M : ℕ} (G : NonuniformGrid M)
    (t : ℝ) (v : Fin M → ℝ) (i : Fin M) :
    directFluxHalf P G t v i.castSucc =
      if hi : 0 < i.1 then
        P.γ * P.K_L (G.xHalf ⟨i.1, by omega⟩) t *
            ((directLeftFracApprox G P.α v i -
                directLeftFracApprox G P.α v ⟨i.1 - 1, by omega⟩) /
              G.staggeredStepInterior ⟨i.1 - 1, by omega⟩) +
          (1 - P.γ) * P.K_R (G.xHalf ⟨i.1, by omega⟩) t *
            ((directRightFracApprox G P.α v i -
                directRightFracApprox G P.α v ⟨i.1 - 1, by omega⟩) /
              G.staggeredStepInterior ⟨i.1 - 1, by omega⟩)
      else P.phi t := by
  have hM := G.hM
  by_cases hi : 0 < i.1
  · simp only [hi, ↓reduceDIte]
    have hcast : (i.castSucc : Fin (M + 1)) =
        ⟨(⟨i.1 - 1, by omega⟩ : Fin (M - 1)).1 + 1, by omega⟩ := Fin.ext (by simp; omega)
    rw [hcast, directFluxHalf_interior]
    simp only [G.primalDiff_apply]
    have h1 : (⟨(⟨i.1 - 1, by omega⟩ : Fin (M - 1)).1 + 1, by omega⟩ : Fin M) = i :=
      Fin.ext (by simp; omega)
    have h0 : (⟨(⟨i.1 - 1, by omega⟩ : Fin (M - 1)).1, by omega⟩ : Fin M) =
        ⟨i.1 - 1, by omega⟩ := rfl
    have hx : G.xHalf ⟨(⟨i.1 - 1, by omega⟩ : Fin (M - 1)).1 + 1, by omega⟩ =
        G.xHalf ⟨i.1, by omega⟩ := congrArg G.xHalf (Fin.ext (by simp; omega))
    simp_rw [h1, h0, hx]
  · simp only [hi, ↓reduceDIte]
    have hcast : (i.castSucc : Fin (M + 1)) = 0 := Fin.ext (by simp; omega)
    rw [hcast, directFluxHalf_zero]

/-- Exact relation between the discrete flux divergence $D_x p_i^n$ in `\eqref{equ:sche-cn-bcfd}`
and the dense stiffness matrix action $(\bm{A}^n \bm{v})_i$ in `\eqref{coeff-a}` for every cell
$i \in \mathrm{Fin}\ M$:
$D_x p_i^n = (\bm{A}^n \bm{v})_i - \delta_{i,0} \frac{\phi(t)}{h_1} +
\delta_{i,M-1} \frac{\varphi(t)}{h_M}$. -/
theorem fluxDiff_directFluxHalf_eq_mulVec (P : ContinuousSFDE1D) {M : ℕ} (G : NonuniformGrid M)
    (t : ℝ) (v : Fin M → ℝ) (i : Fin M) :
    G.fluxDiff (directFluxHalf P G t v) i =
      (directStiffnessMatrix P G t *ᵥ v) i -
        (if i.1 = 0 then P.phi t / G.cellSize i else 0) +
        (if i.1 + 1 = M then P.varphi t / G.cellSize i else 0) := by
  have hM := G.hM
  rw [G.fluxDiff_apply, directFluxHalf_succ_eq, directFluxHalf_castSucc_eq]
  simp only [directStiffnessMatrix, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.sub_mulVec,
    ← Matrix.mulVec_mulVec, Matrix.mulVec_diagonal, Pi.add_apply, Pi.smul_apply, Pi.sub_apply,
    smul_eq_mul, mulVec_diffMatPosL, mulVec_diffMatNegL, mulVec_diffMatPosR, mulVec_diffMatNegR,
    directStiffnessVecPosL, directStiffnessVecNegL, directStiffnessVecPosR,
    directStiffnessVecNegR]
  split_ifs <;> first | omega | ring

/-- Equivalence between the componentwise direct CN-BCFD scheme `\eqref{equ:sche-cn-bcfd}` and the
dense matrix system `\eqref{equ:matrix form}`:
$(\bm{I}_M - \frac{\tau}{2} \bm{A}^n) \bm{u}^n =
(\bm{I}_M + \frac{\tau}{2} \bm{A}^{n-1}) \bm{u}^{n-1} + \tau \bm{F}^{n-1/2}$. -/
theorem isDirectCNBCFDSolution_iff_matrixSystem (P : ContinuousSFDE1D) {M : ℕ}
    (G : NonuniformGrid M) (N : ℕ) (u : ℕ → Fin M → ℝ) :
    IsDirectCNBCFDSolution P G N u ↔
      0 < N ∧
      (∀ n, 1 ≤ n → n ≤ N →
        let τ := P.T / (N : ℝ)
        let t := temporalNode P.T N
        ((1 - (τ / 2) • directStiffnessMatrix P G (t n)) *ᵥ u n =
          (1 + (τ / 2) • directStiffnessMatrix P G (t (n - 1))) *ᵥ u (n - 1) +
            τ • directRHS P G (t (n - 1)) (t n))) ∧
      (∀ i : Fin M, u 0 i = P.u0 (G.staggeredNode i)) := by
  rw [isDirectCNBCFDSolution_iff]
  refine and_congr_right fun hN ↦ and_congr_left fun _ ↦ ?_
  refine forall₃_congr fun n _ _ ↦ ?_
  set τ : ℝ := P.T / (N : ℝ)
  have hτ_ne : τ ≠ 0 := (div_pos P.hT (Nat.cast_pos.mpr hN)).ne'
  set t := temporalNode P.T N
  rw [funext_iff]
  refine forall_congr' fun i ↦ ?_
  rw [fluxDiff_directFluxHalf_eq_mulVec, fluxDiff_directFluxHalf_eq_mulVec,
    temporalBackwardDiff_def, temporalMidpoint_def]
  simp only [Matrix.sub_mulVec, Matrix.add_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec,
    Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, directRHS]
  by_cases hi0 : i.1 = 0
  · have hM : 2 ≤ M := G.hM
    have hiM : i.1 + 1 ≠ M := by omega
    simp only [hi0, ↓reduceIte]
    simp only [hi0 ▸ hiM, ↓reduceIte]
    rw [sub_eq_iff_eq_add, div_eq_iff hτ_ne]
    constructor <;> intro h <;> linear_combination h
  · by_cases hiM : i.1 + 1 = M
    · simp only [hi0, ↓reduceIte, hiM]
      rw [sub_eq_iff_eq_add, div_eq_iff hτ_ne]
      constructor <;> intro h <;> linear_combination h
    · simp only [hi0, ↓reduceIte, hiM]
      rw [sub_eq_iff_eq_add, div_eq_iff hτ_ne]
      constructor <;> intro h <;> linear_combination h

end Papers.arxiv_2312_10577

