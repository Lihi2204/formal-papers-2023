module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tomas Lundquist, Andrew Winters, and Jan
   Nordström, "Encapsulated generalized summation-by-parts formulations for curvilinear and
   non-conforming meshes", arXiv:2305.18195 (v1), https://arxiv.org/abs/2305.18195v1. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.Quadrature.GaussLegendreLobatto
public import Mathlib.Data.Matrix.Basic

import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Accuracy of $L^2$ Projection Interface Operators for Non-Conforming Meshes

Formalization of Section 5 (Accuracy) of Lundquist, Winters, and Nordström (`arXiv:2305.18195v1`):
the pairwise inner-product-preserving (IPP) $L^2$ projection interface operators on partially
overlapping element faces, quadrature exactness on arbitrary intervals `[a, b]` for affine-mapped
Gauss–Legendre (GL) and Gauss–Lobatto–Legendre (GLL) rules, exact polynomial and monomial
projection over partitioned non-conforming interfaces, the suboptimal GLL accuracy bound
`p = N_m - 1` versus full-degree GL accuracy `p = N_m` (and unified GL-to-GL exactness up to
`j ≤ N_m + 1`), and an explicit 2-to-1 non-conforming sharpness witness at degree `N = 1`.

## Main declarations

- `Papers.arxiv_2305_18195.l2ProjInterfaceOp`: $L^2$ projection IPP interface operator
  `P_m⁻¹ ∫_c^d L_m(y) L_n(y)ᵀ dy`, with `l2ProjInterfaceOp_def`, `l2ProjInterfaceOp_apply`,
  `diagonal_mul_l2ProjInterfaceOp`, and the IPP symmetry identity `l2ProjInterfaceOp_ipp`.
- `Papers.arxiv_2305_18195.IsQuadratureExactOn`: degree-`q` quadrature exactness
  predicate on `[a, b]`, with `isQuadratureExactOn_def` and `isQuadratureExactOn_iff`.
- `Papers.arxiv_2305_18195.glNodesOn`, `glWeightsOn`, `gllNodesOn`, `gllWeightsOn`:
  affine-mapped Gauss–Legendre and Gauss–Lobatto–Legendre nodes and weights on `[a, b]`, with
  weight positivity (`glWeightsOn_pos`, `gllWeightsOn_pos`), node injectivity
  (`injective_glNodesOn`, `injective_gllNodesOn`), and exactness (`isQuadratureExactOn_gl`,
  `isQuadratureExactOn_gll`).
- `Papers.arxiv_2305_18195.monomialVec`, `sum_integral_partition_chain`: nodal monomial
  vectors and interval-integral additivity along a partition chain.
- `Papers.arxiv_2305_18195.sum_l2ProjInterfaceOp_mulVec_poly`,
  `sum_l2ProjInterfaceOp_mulVec_monomial`, `sum_l2ProjInterfaceOp_mulVec_monomial_min`: exact
  non-conforming interface projection of polynomials and monomials.
- `Papers.arxiv_2305_18195.sum_l2ProjInterfaceOp_gll_monomial`,
  `sum_l2ProjInterfaceOp_gl_monomial`, `sum_l2ProjInterfaceOp_gl_monomial_succ`,
  `sum_l2ProjInterfaceOp_gl_to_gl_monomial`: GLL (`j ≤ N_m - 1`) and GL (`j ≤ N_m`,
  GL-to-GL super-exactness at `j = N_m + 1`, and unified `j ≤ N_m + 1`) accuracy theorems.
- `Papers.arxiv_2305_18195.gll_l2ProjInterfaceOp_suboptimal_deg_one`,
  `gl_l2ProjInterfaceOp_exact_deg_one_and_two`: explicit 2-to-1 non-conforming sharpness witness on
  `[0, 1] = [0, 1/2] ∪ [1/2, 1]` at `N_m = N_n = 1`.

## Source correspondence

- `encaps_gsbp.tex` (`\label{sec:accuracy}`, Section 5):
  - `\label{eq:proj_dG}`: `l2ProjInterfaceOp`, `diagonal_mul_l2ProjInterfaceOp`,
    `l2ProjInterfaceOp_ipp`.
  - `\label{eq:dG_acc}`: `monomialVec`, `sum_integral_partition_chain`,
    `sum_l2ProjInterfaceOp_mulVec_poly`, `sum_l2ProjInterfaceOp_mulVec_monomial`,
    `sum_l2ProjInterfaceOp_mulVec_monomial_min`, `sum_l2ProjInterfaceOp_gll_monomial`,
    `sum_l2ProjInterfaceOp_gl_monomial`, `sum_l2ProjInterfaceOp_gl_monomial_succ`,
    `sum_l2ProjInterfaceOp_gl_to_gl_monomial`, `gll_l2ProjInterfaceOp_suboptimal_deg_one`,
    `gl_l2ProjInterfaceOp_exact_deg_one_and_two`.

## Formalization Notes

- In `encaps_gsbp.tex` (Section 5, lines 721–722), the text states `p = min(N_m, N_n, q_m - N_m)`
  and then writes `p = q_m - N_m = N_m + 1` for Gauss–Legendre quadrature. When adjacent faces use
  arbitrary injective nodes of degree `N_n = N_m`, the intermediate interpolation step
  `L_nᵀ y_n^j = y^j` requires `j ≤ N_n` (giving `p = N_m`); however, when Gauss–Legendre nodes are
  used on both sides with `N_m ≤ N_n`, orthogonality of the shifted Legendre polynomial of degree
  `N_n + 1` against `L_m` recovers exact projection at `j = N_m + 1` as well
  (`sum_l2ProjInterfaceOp_gl_monomial_succ` and `sum_l2ProjInterfaceOp_gl_to_gl_monomial`).
-/

public section

namespace Papers.arxiv_2305_18195

open scoped Matrix Polynomial

private theorem poly_eval_continuous (p : ℝ[X]) : Continuous fun y : ℝ ↦ p.eval y :=
  continuous_iff_continuousAt.mpr fun y ↦ (p.hasDerivAt y).continuousAt

/-! ### 1. $L^2$ Projection IPP Interface Operators -/

section L2ProjectionOperator

/-- The $L^2$ projection interface operator from face nodes `yn` onto face nodes `ym` with
quadrature weights `pm` over the shared overlap interval `[c, d]`:
`I_{nm} = P_m⁻¹ ∫_c^d L_m(y) L_n(y)ᵀ dy`. -/
@[expose] noncomputable def l2ProjInterfaceOp {Nm Nn : ℕ} (c d : ℝ) (ym : Fin (Nm + 1) → ℝ)
    (pm : Fin (Nm + 1) → ℝ) (yn : Fin (Nn + 1) → ℝ) :
    Matrix (Fin (Nm + 1)) (Fin (Nn + 1)) ℝ :=
  Matrix.diagonal (fun i ↦ (pm i)⁻¹) *
    Matrix.of (fun i j ↦
      ∫ y in c..d, (Lagrange.basis Finset.univ ym i).eval y *
        (Lagrange.basis Finset.univ yn j).eval y)

theorem l2ProjInterfaceOp_def {Nm Nn : ℕ} (c d : ℝ) (ym : Fin (Nm + 1) → ℝ)
    (pm : Fin (Nm + 1) → ℝ) (yn : Fin (Nn + 1) → ℝ) :
    l2ProjInterfaceOp c d ym pm yn =
      Matrix.diagonal (fun i ↦ (pm i)⁻¹) *
        Matrix.of (fun i j ↦
          ∫ y in c..d, (Lagrange.basis Finset.univ ym i).eval y *
            (Lagrange.basis Finset.univ yn j).eval y) := rfl

@[simp, grind =]
theorem l2ProjInterfaceOp_apply {Nm Nn : ℕ} (c d : ℝ) (ym : Fin (Nm + 1) → ℝ)
    (pm : Fin (Nm + 1) → ℝ) (yn : Fin (Nn + 1) → ℝ) (i : Fin (Nm + 1)) (j : Fin (Nn + 1)) :
    l2ProjInterfaceOp c d ym pm yn i j =
      (pm i)⁻¹ * ∫ y in c..d, (Lagrange.basis Finset.univ ym i).eval y *
        (Lagrange.basis Finset.univ yn j).eval y := by
  rw [l2ProjInterfaceOp_def, Matrix.diagonal_mul, Matrix.of_apply]

/-- Left multiplication of `l2ProjInterfaceOp` by the quadrature weight matrix `diag(pm)`
recovers the cross-face Lagrange Gram matrix whenever all weights `pm i` are nonzero. -/
theorem diagonal_mul_l2ProjInterfaceOp {Nm Nn : ℕ} (c d : ℝ) (ym : Fin (Nm + 1) → ℝ)
    {pm : Fin (Nm + 1) → ℝ} (hpm : ∀ i, pm i ≠ 0) (yn : Fin (Nn + 1) → ℝ) :
    Matrix.diagonal pm * l2ProjInterfaceOp c d ym pm yn =
      Matrix.of (fun i j ↦
        ∫ y in c..d, (Lagrange.basis Finset.univ ym i).eval y *
          (Lagrange.basis Finset.univ yn j).eval y) := by
  ext i j
  rw [Matrix.diagonal_mul, l2ProjInterfaceOp_apply, Matrix.of_apply, ← mul_assoc,
    mul_inv_cancel₀ (hpm i), one_mul]

/-- **Pairwise inner-product-preserving (IPP) property of $L^2$ projection operators**:
whenever the interface quadrature weights `pm` and `pn` are nonzero,
`P_m I_{nm} = (P_n I_{mn})ᵀ`. -/
theorem l2ProjInterfaceOp_ipp {Nm Nn : ℕ} (c d : ℝ) (ym : Fin (Nm + 1) → ℝ)
    {pm : Fin (Nm + 1) → ℝ} (hpm : ∀ i, pm i ≠ 0)
    (yn : Fin (Nn + 1) → ℝ) {pn : Fin (Nn + 1) → ℝ} (hpn : ∀ j, pn j ≠ 0) :
    Matrix.diagonal pm * l2ProjInterfaceOp c d ym pm yn =
      (Matrix.diagonal pn * l2ProjInterfaceOp c d yn pn ym)ᵀ := by
  rw [diagonal_mul_l2ProjInterfaceOp c d ym hpm yn, diagonal_mul_l2ProjInterfaceOp c d yn hpn ym]
  ext i j
  simp only [Matrix.transpose_apply, Matrix.of_apply]
  exact intervalIntegral.integral_congr fun y _ ↦ mul_comm _ _

end L2ProjectionOperator

/-! ### 2. Quadrature Exactness on `[a, b]` and Affine-Mapped GL / GLL Rules -/

section QuadratureOnInterval

/-- A `(N + 1)`-point quadrature rule `(y, p)` on `[a, b]` is exact of degree `q` if it integrates
every real polynomial of degree at most `q` exactly over `[a, b]`. -/
@[expose] def IsQuadratureExactOn {N : ℕ} (a b : ℝ) (y p : Fin (N + 1) → ℝ) (q : ℕ) : Prop :=
  ∀ f : ℝ[X], f.natDegree ≤ q → ∑ i : Fin (N + 1), p i * f.eval (y i) = ∫ t in a..b, f.eval t

theorem isQuadratureExactOn_def {N : ℕ} (a b : ℝ) (y p : Fin (N + 1) → ℝ) (q : ℕ) :
    IsQuadratureExactOn a b y p q =
      (∀ f : ℝ[X], f.natDegree ≤ q →
        ∑ i : Fin (N + 1), p i * f.eval (y i) = ∫ t in a..b, f.eval t) := rfl

@[simp, grind =]
theorem isQuadratureExactOn_iff {N : ℕ} (a b : ℝ) (y p : Fin (N + 1) → ℝ) (q : ℕ) :
    IsQuadratureExactOn a b y p q ↔
      ∀ f : ℝ[X], f.natDegree ≤ q →
        ∑ i : Fin (N + 1), p i * f.eval (y i) = ∫ t in a..b, f.eval t := Iff.rfl

/-- Affine-mapped `(N + 1)`-point Gauss–Legendre nodes on `[a, b]`. -/
@[expose] noncomputable def glNodesOn (a b : ℝ) (N : ℕ) : Fin (N + 1) → ℝ :=
  fun i ↦ a + (b - a) * Quadrature.gaussLegendreUnitNodes N i

theorem glNodesOn_def (a b : ℝ) (N : ℕ) :
    glNodesOn a b N = fun i ↦ a + (b - a) * Quadrature.gaussLegendreUnitNodes N i := rfl

@[simp, grind =]
theorem glNodesOn_apply (a b : ℝ) (N : ℕ) (i : Fin (N + 1)) :
    glNodesOn a b N i = a + (b - a) * Quadrature.gaussLegendreUnitNodes N i := rfl

/-- Affine-mapped `(N + 1)`-point Gauss–Legendre weights on `[a, b]`. -/
@[expose] noncomputable def glWeightsOn (a b : ℝ) (N : ℕ) : Fin (N + 1) → ℝ :=
  fun i ↦ (b - a) * (Quadrature.gaussLegendreUnitRule N).weights i

theorem glWeightsOn_def (a b : ℝ) (N : ℕ) :
    glWeightsOn a b N = fun i ↦ (b - a) * (Quadrature.gaussLegendreUnitRule N).weights i := rfl

@[simp, grind =]
theorem glWeightsOn_apply (a b : ℝ) (N : ℕ) (i : Fin (N + 1)) :
    glWeightsOn a b N i = (b - a) * (Quadrature.gaussLegendreUnitRule N).weights i := rfl

/-- Affine-mapped `(N + 1)`-point Gauss–Lobatto–Legendre nodes on `[a, b]`. -/
@[expose] noncomputable def gllNodesOn (a b : ℝ) (N : ℕ) : Fin (N + 1) → ℝ :=
  fun i ↦ a + (b - a) * Quadrature.gaussLobattoUnitNodes N i

theorem gllNodesOn_def (a b : ℝ) (N : ℕ) :
    gllNodesOn a b N = fun i ↦ a + (b - a) * Quadrature.gaussLobattoUnitNodes N i := rfl

@[simp, grind =]
theorem gllNodesOn_apply (a b : ℝ) (N : ℕ) (i : Fin (N + 1)) :
    gllNodesOn a b N i = a + (b - a) * Quadrature.gaussLobattoUnitNodes N i := rfl

/-- Affine-mapped `(N + 1)`-point Gauss–Lobatto–Legendre weights on `[a, b]`. -/
@[expose] noncomputable def gllWeightsOn (a b : ℝ) (N : ℕ) : Fin (N + 1) → ℝ :=
  fun i ↦ (b - a) * (Quadrature.gaussLobattoUnitRule N).weights i

theorem gllWeightsOn_def (a b : ℝ) (N : ℕ) :
    gllWeightsOn a b N = fun i ↦ (b - a) * (Quadrature.gaussLobattoUnitRule N).weights i := rfl

@[simp, grind =]
theorem gllWeightsOn_apply (a b : ℝ) (N : ℕ) (i : Fin (N + 1)) :
    gllWeightsOn a b N i = (b - a) * (Quadrature.gaussLobattoUnitRule N).weights i := rfl

/-- Every Gauss–Legendre weight on `[a, b]` (`a < b`) is strictly positive. -/
theorem glWeightsOn_pos {a b : ℝ} (hab : a < b) (N : ℕ) (i : Fin (N + 1)) :
    0 < glWeightsOn a b N i :=
  mul_pos (sub_pos.mpr hab) (Quadrature.isPositive_gaussLegendreUnitRule N i)

/-- Every Gauss–Lobatto–Legendre weight on `[a, b]` (`a < b`, `1 ≤ N`) is strictly positive. -/
theorem gllWeightsOn_pos {a b : ℝ} (hab : a < b) {N : ℕ} (hN : 1 ≤ N) (i : Fin (N + 1)) :
    0 < gllWeightsOn a b N i :=
  mul_pos (sub_pos.mpr hab) (Quadrature.isPositive_gaussLobattoUnitRule hN i)

/-- For `a < b`, the affine-mapped Gauss–Legendre nodes on `[a, b]` are pairwise distinct. -/
theorem injective_glNodesOn {a b : ℝ} (hab : a < b) (N : ℕ) :
    Function.Injective (glNodesOn a b N) := by
  intro i j hij
  have hba : b - a ≠ 0 := sub_ne_zero.mpr hab.ne'
  simp only [glNodesOn_apply] at hij
  exact Quadrature.injective_gaussLegendreUnitNodes N
    (mul_left_cancel₀ hba (add_left_cancel hij))

/-- For `a < b`, the affine-mapped Gauss–Lobatto–Legendre nodes on `[a, b]` are pairwise
distinct. -/
theorem injective_gllNodesOn {a b : ℝ} (hab : a < b) (N : ℕ) :
    Function.Injective (gllNodesOn a b N) := by
  intro i j hij
  have hba : b - a ≠ 0 := sub_ne_zero.mpr hab.ne'
  simp only [gllNodesOn_apply] at hij
  exact Quadrature.injective_gaussLobattoUnitNodes N
    (mul_left_cancel₀ hba (add_left_cancel hij))

private theorem isQuadratureExactOn_affine {N d : ℕ} {Q : Quadrature.UnitRule (N + 1)}
    (hQ : Q.IsExactOfDegree d) {a b : ℝ} (hab : a < b) :
    IsQuadratureExactOn a b (fun i ↦ a + (b - a) * Q.nodes i)
      (fun i ↦ (b - a) * Q.weights i) d := by
  intro f hf
  have hba : b - a ≠ 0 := sub_ne_zero.mpr hab.ne'
  let q : ℝ[X] := f.comp (Polynomial.C a + Polynomial.C (b - a) * Polynomial.X)
  have haff_deg : (Polynomial.C a + Polynomial.C (b - a) * Polynomial.X).natDegree ≤ 1 := by
    refine (Polynomial.natDegree_add_le _ _).trans ?_
    simp only [Polynomial.natDegree_C, zero_le, max_eq_right]
    exact (Polynomial.natDegree_C_mul_le (b - a) Polynomial.X).trans Polynomial.natDegree_X_le
  have hq_deg : q.natDegree ≤ d :=
    (Polynomial.natDegree_comp_le.trans (Nat.mul_le_mul_left _ haff_deg)).trans
      (by simpa using hf)
  have hq_eval : ∀ τ : ℝ, q.eval τ = f.eval (a + (b - a) * τ) := fun τ ↦ by
    simp [q, Polynomial.eval_comp]
  have hunit : ∑ i : Fin (N + 1), Q.weights i * f.eval (a + (b - a) * Q.nodes i) =
      ∫ τ in (0 : ℝ)..1, f.eval (a + (b - a) * τ) := by
    simpa only [Quadrature.UnitRule.eval_apply, smul_eq_mul, hq_eval] using hQ q hq_deg
  have hsub := intervalIntegral.integral_comp_mul_add (a := (0 : ℝ)) (b := 1)
    (f := fun t : ℝ ↦ f.eval t) hba a
  simp only [mul_zero, zero_add, mul_one, sub_add_cancel, smul_eq_mul] at hsub
  have hsum : ∑ i : Fin (N + 1), (b - a) * Q.weights i * f.eval (a + (b - a) * Q.nodes i) =
      (b - a) * ∑ i : Fin (N + 1), Q.weights i * f.eval (a + (b - a) * Q.nodes i) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ mul_assoc _ _ _
  rw [hsum, hunit,
    show (∫ τ in (0 : ℝ)..1, f.eval (a + (b - a) * τ)) =
        ∫ τ in (0 : ℝ)..1, f.eval ((b - a) * τ + a) by simp_rw [add_comm a],
    hsub, ← mul_assoc, mul_inv_cancel₀ hba, one_mul]

/-- **Gauss–Legendre polynomial quadrature exactness on `[a, b]`**: for `a < b`, the
`(N + 1)`-point Gauss–Legendre rule is exact of degree `2 * N + 1`. -/
theorem isQuadratureExactOn_gl {a b : ℝ} (hab : a < b) (N : ℕ) :
    IsQuadratureExactOn a b (glNodesOn a b N) (glWeightsOn a b N) (2 * N + 1) :=
  isQuadratureExactOn_affine (Quadrature.isExactOfDegree_gaussLegendreUnitRule N) hab

/-- **Gauss–Lobatto–Legendre polynomial quadrature exactness on `[a, b]`**: for `a < b` and
`1 ≤ N`, the `(N + 1)`-point Gauss–Lobatto–Legendre rule is exact of degree `2 * N - 1`. -/
theorem isQuadratureExactOn_gll {a b : ℝ} (hab : a < b) {N : ℕ} (hN : 1 ≤ N) :
    IsQuadratureExactOn a b (gllNodesOn a b N) (gllWeightsOn a b N) (2 * N - 1) :=
  isQuadratureExactOn_affine (Quadrature.isExactOfDegree_gaussLobattoUnitRule hN) hab

end QuadratureOnInterval

/-! ### 3. Non-Conforming $L^2$ Projection Polynomial and Monomial Accuracy -/

section ProjectionAccuracy

/-- Nodal monomial vector `(y_0^j, ..., y_N^j)` evaluated at nodes `y : Fin (N + 1) → ℝ`. -/
@[expose] def monomialVec {N : ℕ} (y : Fin (N + 1) → ℝ) (j : ℕ) : Fin (N + 1) → ℝ :=
  fun i ↦ (y i) ^ j

theorem monomialVec_def {N : ℕ} (y : Fin (N + 1) → ℝ) (j : ℕ) :
    monomialVec y j = fun i ↦ (y i) ^ j := rfl

@[simp, grind =]
theorem monomialVec_apply {N : ℕ} (y : Fin (N + 1) → ℝ) (j : ℕ) (i : Fin (N + 1)) :
    monomialVec y j i = (y i) ^ j := rfl

/-- Partition additivity of the interval integral along breakpoints `pts : Fin (K + 1) → ℝ`
from `pts 0 = a` to `pts (Fin.last K) = b`. -/
theorem sum_integral_partition_chain {K : ℕ} {a b : ℝ} (pts : Fin (K + 1) → ℝ)
    (h0 : pts 0 = a) (hlast : pts (Fin.last K) = b) {f : ℝ → ℝ} (hf : Continuous f) :
    ∑ k : Fin K, ∫ y in (pts k.castSucc)..(pts k.succ), f y = ∫ y in a..b, f y := by
  induction K generalizing b with
  | zero =>
    have hab : a = b := h0.symm.trans hlast
    subst hab
    simp
  | succ K ih =>
    rw [Fin.sum_univ_castSucc]
    have hprev := ih (fun k : Fin (K + 1) ↦ pts k.castSucc) h0 rfl
    have hsucc_eq : ∀ k : Fin K, pts k.succ.castSucc = pts k.castSucc.succ := fun k ↦ by
      congr 1
    simp_rw [hsucc_eq] at hprev
    rw [hprev]
    have hlast_eq : pts (Fin.last K).succ = b := hlast
    rw [hlast_eq]
    exact intervalIntegral.integral_add_adjacent_intervals
      (hf.intervalIntegrable _ _) (hf.intervalIntegrable _ _)

private theorem l2ProjInterfaceOp_mulVec_apply_eq_integral {Nm Nn : ℕ} (c d : ℝ)
    (ym : Fin (Nm + 1) → ℝ) (pm : Fin (Nm + 1) → ℝ) (yn : Fin (Nn + 1) → ℝ)
    (v : Fin (Nn + 1) → ℝ) (i : Fin (Nm + 1)) :
    (l2ProjInterfaceOp c d ym pm yn *ᵥ v) i =
      (pm i)⁻¹ * ∫ y in c..d, (Lagrange.basis Finset.univ ym i).eval y *
        Lagrange.nodalReconstruct yn v y := by
  rw [Matrix.mulVec, dotProduct]
  simp_rw [l2ProjInterfaceOp_apply, mul_assoc, ← Finset.mul_sum]
  congr 1
  have hmul : ∀ j : Fin (Nn + 1),
      (∫ y in c..d,
          (Lagrange.basis Finset.univ ym i).eval y * (Lagrange.basis Finset.univ yn j).eval y) *
        v j =
        ∫ y in c..d,
          (Lagrange.basis Finset.univ ym i).eval y *
            ((Lagrange.basis Finset.univ yn j).eval y * v j) := fun j ↦ by
    rw [← intervalIntegral.integral_mul_const]
    exact intervalIntegral.integral_congr fun y _ ↦ mul_assoc _ _ _
  simp_rw [hmul]
  have hint : ∀ j ∈ (Finset.univ : Finset (Fin (Nn + 1))),
      IntervalIntegrable
        (fun y : ℝ ↦ (Lagrange.basis Finset.univ ym i).eval y *
          ((Lagrange.basis Finset.univ yn j).eval y * v j))
        MeasureTheory.volume c d := fun j _ ↦
    ((poly_eval_continuous _).mul
      ((poly_eval_continuous _).mul continuous_const)).intervalIntegrable _ _
  rw [← intervalIntegral.integral_finsetSum hint]
  refine intervalIntegral.integral_congr fun y _ ↦ ?_
  rw [← Finset.mul_sum]
  simp [Lagrange.nodalReconstruct_apply, smul_eq_mul]

/-- **General polynomial accuracy of summed $L^2$ projection interface operators**:
if `[a, b]` is partitioned by sub-intervals `[c k, d k]` (`k : Fin K`), `ym` and each `yn k` are
injective, the quadrature rule `(ym, pm)` has nonzero weights and is exact of degree `qm` on
`[a, b]`, and `f : ℝ[X]` satisfies `deg(f) ≤ Nn k` for all `k` and `Nm + deg(f) ≤ qm`, then
`∑ k, I_{k,m} f(y_k) = f(y_m)`. -/
theorem sum_l2ProjInterfaceOp_mulVec_poly {K Nm : ℕ} {Nn : Fin K → ℕ} {a b : ℝ}
    {c d : Fin K → ℝ}
    (hpart : ∀ g : ℝ → ℝ, Continuous g →
      ∑ k : Fin K, ∫ y in (c k)..(d k), g y = ∫ y in a..b, g y)
    {ym : Fin (Nm + 1) → ℝ} (hym : Function.Injective ym)
    {pm : Fin (Nm + 1) → ℝ} (hpm : ∀ i, pm i ≠ 0)
    {qm : ℕ} (hexact : IsQuadratureExactOn a b ym pm qm)
    {yn : ∀ k : Fin K, Fin (Nn k + 1) → ℝ} (hyn : ∀ k, Function.Injective (yn k))
    {f : ℝ[X]} (hfn : ∀ k : Fin K, f.natDegree ≤ Nn k) (hfm : Nm + f.natDegree ≤ qm) :
    ∑ k : Fin K, l2ProjInterfaceOp (c k) (d k) ym pm (yn k) *ᵥ (fun j ↦ f.eval (yn k j)) =
      fun i ↦ f.eval (ym i) := by
  ext i
  rw [Finset.sum_apply]
  have hterm : ∀ k : Fin K,
      (l2ProjInterfaceOp (c k) (d k) ym pm (yn k) *ᵥ (fun j ↦ f.eval (yn k j))) i =
        (pm i)⁻¹ * ∫ y in (c k)..(d k), (Lagrange.basis Finset.univ ym i).eval y * f.eval y := by
    intro k
    rw [l2ProjInterfaceOp_mulVec_apply_eq_integral]
    congr 1
    exact intervalIntegral.integral_congr fun y _ ↦ by
      rw [Lagrange.nodalReconstruct_eval_poly (hyn k) (hfn k) y]
  simp_rw [hterm, ← Finset.mul_sum]
  rw [hpart (fun y ↦ (Lagrange.basis Finset.univ ym i).eval y * f.eval y)
    ((poly_eval_continuous _).mul (poly_eval_continuous f))]
  set ℓi : ℝ[X] := Lagrange.basis Finset.univ ym i
  have hℓi_deg : ℓi.natDegree ≤ Nm := by
    have hd := Lagrange.natDegree_basis hym.injOn (Finset.mem_univ i)
    simp only [Finset.card_univ, Fintype.card_fin, add_tsub_cancel_right] at hd
    exact hd.le
  have hprod_deg : (ℓi * f).natDegree ≤ qm :=
    Polynomial.natDegree_mul_le.trans (by omega)
  have hquad := hexact (ℓi * f) hprod_deg
  simp only [Polynomial.eval_mul] at hquad
  rw [← hquad, Finset.sum_eq_single i]
  · rw [Lagrange.eval_basis_self hym.injOn (Finset.mem_univ i), one_mul, ← mul_assoc,
      inv_mul_cancel₀ (hpm i), one_mul]
  · intro r _ hri
    rw [Lagrange.eval_basis_of_ne hri.symm (Finset.mem_univ r), zero_mul, mul_zero]
  · intro hmem
    exact absurd (Finset.mem_univ i) hmem

/-- **Monomial accuracy of summed $L^2$ projection interface operators** (`Nm + j ≤ qm` form):
under the hypotheses of `sum_l2ProjInterfaceOp_mulVec_poly`, the nodal monomial `y^j` is projected
exactly whenever `j ≤ Nn k` for all `k` and `Nm + j ≤ qm`. -/
theorem sum_l2ProjInterfaceOp_mulVec_monomial {K Nm : ℕ} {Nn : Fin K → ℕ} {a b : ℝ}
    {c d : Fin K → ℝ}
    (hpart : ∀ g : ℝ → ℝ, Continuous g →
      ∑ k : Fin K, ∫ y in (c k)..(d k), g y = ∫ y in a..b, g y)
    {ym : Fin (Nm + 1) → ℝ} (hym : Function.Injective ym)
    {pm : Fin (Nm + 1) → ℝ} (hpm : ∀ i, pm i ≠ 0)
    {qm : ℕ} (hexact : IsQuadratureExactOn a b ym pm qm)
    {yn : ∀ k : Fin K, Fin (Nn k + 1) → ℝ} (hyn : ∀ k, Function.Injective (yn k))
    {j : ℕ} (hjn : ∀ k : Fin K, j ≤ Nn k) (hjm : Nm + j ≤ qm) :
    ∑ k : Fin K, l2ProjInterfaceOp (c k) (d k) ym pm (yn k) *ᵥ monomialVec (yn k) j =
      monomialVec ym j := by
  have hdeg : (Polynomial.X ^ j : ℝ[X]).natDegree = j := Polynomial.natDegree_X_pow j
  simpa [monomialVec_def, Polynomial.eval_pow, Polynomial.eval_X] using
    sum_l2ProjInterfaceOp_mulVec_poly hpart hym hpm hexact hyn (f := Polynomial.X ^ j)
      (fun k ↦ hdeg.le.trans (hjn k)) (by omega)

/-- **Monomial accuracy bound `p = min(N_m, N_n, q_m - N_m)`**: paper-form specialization of
`sum_l2ProjInterfaceOp_mulVec_monomial` when `Nm ≤ qm` and `j ≤ min Nm (qm - Nm)`. -/
theorem sum_l2ProjInterfaceOp_mulVec_monomial_min {K Nm : ℕ} {Nn : Fin K → ℕ} {a b : ℝ}
    {c d : Fin K → ℝ}
    (hpart : ∀ g : ℝ → ℝ, Continuous g →
      ∑ k : Fin K, ∫ y in (c k)..(d k), g y = ∫ y in a..b, g y)
    {ym : Fin (Nm + 1) → ℝ} (hym : Function.Injective ym)
    {pm : Fin (Nm + 1) → ℝ} (hpm : ∀ i, pm i ≠ 0)
    {qm : ℕ} (hexact : IsQuadratureExactOn a b ym pm qm) (hqm : Nm ≤ qm)
    {yn : ∀ k : Fin K, Fin (Nn k + 1) → ℝ} (hyn : ∀ k, Function.Injective (yn k))
    {j : ℕ} (hjn : ∀ k : Fin K, j ≤ Nn k) (hj : j ≤ min Nm (qm - Nm)) :
    ∑ k : Fin K, l2ProjInterfaceOp (c k) (d k) ym pm (yn k) *ᵥ monomialVec (yn k) j =
      monomialVec ym j :=
  sum_l2ProjInterfaceOp_mulVec_monomial hpart hym hpm hexact hyn hjn (by omega)

/-! ### 4. Gauss–Lobatto vs. Gauss–Legendre Non-Conforming Projection Accuracy -/

/-- **Gauss–Lobatto–Legendre $L^2$ projection accuracy**: for `a < b` and `1 ≤ Nm`, the GLL rule
on `[a, b]` has quadrature degree `2 * Nm - 1`, giving exact projection for monomials of degree
`j ≤ Nm - 1` (provided `j ≤ Nn k` on every adjacent sub-face). -/
theorem sum_l2ProjInterfaceOp_gll_monomial {K Nm : ℕ} {Nn : Fin K → ℕ} {a b : ℝ}
    (hab : a < b) (hNm : 1 ≤ Nm) {c d : Fin K → ℝ}
    (hpart : ∀ g : ℝ → ℝ, Continuous g →
      ∑ k : Fin K, ∫ y in (c k)..(d k), g y = ∫ y in a..b, g y)
    {yn : ∀ k : Fin K, Fin (Nn k + 1) → ℝ} (hyn : ∀ k, Function.Injective (yn k))
    {j : ℕ} (hjn : ∀ k : Fin K, j ≤ Nn k) (hj : j ≤ Nm - 1) :
    ∑ k : Fin K,
        l2ProjInterfaceOp (c k) (d k) (gllNodesOn a b Nm) (gllWeightsOn a b Nm) (yn k) *ᵥ
          monomialVec (yn k) j =
      monomialVec (gllNodesOn a b Nm) j :=
  sum_l2ProjInterfaceOp_mulVec_monomial hpart (injective_gllNodesOn hab Nm)
    (fun i ↦ (gllWeightsOn_pos hab hNm i).ne') (isQuadratureExactOn_gll hab hNm) hyn hjn
    (by omega)

/-- **Gauss–Legendre $L^2$ projection accuracy**: for `a < b`, the GL rule on `[a, b]` has
quadrature degree `2 * Nm + 1`, giving exact projection with no order reduction for every monomial
of degree `j ≤ Nm` (provided `j ≤ Nn k` on every adjacent sub-face). -/
theorem sum_l2ProjInterfaceOp_gl_monomial {K Nm : ℕ} {Nn : Fin K → ℕ} {a b : ℝ}
    (hab : a < b) {c d : Fin K → ℝ}
    (hpart : ∀ g : ℝ → ℝ, Continuous g →
      ∑ k : Fin K, ∫ y in (c k)..(d k), g y = ∫ y in a..b, g y)
    {yn : ∀ k : Fin K, Fin (Nn k + 1) → ℝ} (hyn : ∀ k, Function.Injective (yn k))
    {j : ℕ} (hjn : ∀ k : Fin K, j ≤ Nn k) (hj : j ≤ Nm) :
    ∑ k : Fin K,
        l2ProjInterfaceOp (c k) (d k) (glNodesOn a b Nm) (glWeightsOn a b Nm) (yn k) *ᵥ
          monomialVec (yn k) j =
      monomialVec (glNodesOn a b Nm) j :=
  sum_l2ProjInterfaceOp_mulVec_monomial hpart (injective_glNodesOn hab Nm)
    (fun i ↦ (glWeightsOn_pos hab Nm i).ne') (isQuadratureExactOn_gl hab Nm) hyn hjn
    (by omega)

private theorem integral_mul_eq_zero_of_glNodesOn_roots {N : ℕ} {c d : ℝ} (hcd : c < d)
    {r q : ℝ[X]} (hr_deg : r.natDegree ≤ N + 1)
    (hr_zero : ∀ j : Fin (N + 1), r.eval (glNodesOn c d N j) = 0)
    (hq_deg : q.natDegree ≤ N) :
    ∫ y in c..d, q.eval y * r.eval y = 0 := by
  have hba : d - c ≠ 0 := sub_ne_zero.mpr hcd.ne'
  let aff : ℝ[X] := Polynomial.C c + Polynomial.C (d - c) * Polynomial.X
  have haff_deg : aff.natDegree ≤ 1 := by
    refine (Polynomial.natDegree_add_le _ _).trans ?_
    simp only [Polynomial.natDegree_C, zero_le, max_eq_right]
    exact (Polynomial.natDegree_C_mul_le _ _).trans Polynomial.natDegree_X_le
  let rU : ℝ[X] := r.comp aff
  let qU : ℝ[X] := q.comp aff
  have hrU_deg : rU.natDegree ≤ N + 1 :=
    (Polynomial.natDegree_comp_le.trans (Nat.mul_le_mul_left _ haff_deg)).trans
      (by simpa using hr_deg)
  have hqU_deg : qU.natDegree ≤ N :=
    (Polynomial.natDegree_comp_le.trans (Nat.mul_le_mul_left _ haff_deg)).trans
      (by simpa using hq_deg)
  have hrU_eval : ∀ t : ℝ, rU.eval t = r.eval (c + (d - c) * t) := fun t ↦ by
    simp [rU, aff, Polynomial.eval_comp]
  have hqU_eval : ∀ t : ℝ, qU.eval t = q.eval (c + (d - c) * t) := fun t ↦ by
    simp [qU, aff, Polynomial.eval_comp]
  have hrU_zero : ∀ j : Fin (N + 1), rU.eval (Quadrature.gaussLegendreUnitNodes N j) = 0 := by
    intro j
    rw [hrU_eval]
    exact hr_zero j
  let P : ℝ[X] := Quadrature.shiftedLegendreReal (N + 1)
  have hP0 : P ≠ 0 := Quadrature.shiftedLegendreReal_ne_zero (N + 1)
  have hPdeg : P.natDegree = N + 1 := Quadrature.natDegree_shiftedLegendreReal (N + 1)
  have hrem_zero : rU % P = 0 := by
    by_contra hrem_ne
    have hrem_deg : (rU % P).natDegree ≤ N := by
      have hlt : (rU % P).degree < P.degree := Polynomial.degree_mod_lt rU hP0
      rw [Polynomial.degree_eq_natDegree hrem_ne, Polynomial.degree_eq_natDegree hP0, hPdeg] at hlt
      exact Nat.lt_succ_iff.mp (WithBot.coe_lt_coe.mp hlt)
    have hrem_root : ∀ j : Fin (N + 1),
        (rU % P).eval (Quadrature.gaussLegendreUnitNodes N j) = 0 := fun j ↦ by
      have hdiv := EuclideanDomain.mod_add_div rU P
      have hev := congrArg (Polynomial.eval (Quadrature.gaussLegendreUnitNodes N j)) hdiv
      rw [Polynomial.eval_add, Polynomial.eval_mul,
        Quadrature.eval_shiftedLegendreReal_gaussLegendreUnitNodes N j, zero_mul, add_zero,
        hrU_zero j] at hev
      exact hev
    have hsub : Finset.univ.image (Quadrature.gaussLegendreUnitNodes N) ⊆
        (rU % P).roots.toFinset := by
      intro x hx
      obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hx
      exact Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hrem_ne).mpr (hrem_root j))
    have hcard_ge : N + 1 ≤ (rU % P).roots.toFinset.card := by
      calc N + 1 = (Finset.univ.image (Quadrature.gaussLegendreUnitNodes N)).card := by
            rw [Finset.card_image_of_injective _ (Quadrature.injective_gaussLegendreUnitNodes N),
              Finset.card_univ, Fintype.card_fin]
        _ ≤ (rU % P).roots.toFinset.card := Finset.card_le_card hsub
    have hcard_le : (rU % P).roots.toFinset.card ≤ N :=
      (Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' _).trans hrem_deg)
    omega
  have hdiv : rU = P * (rU / P) := by
    have h := EuclideanDomain.mod_add_div rU P
    rw [hrem_zero, zero_add] at h
    exact h.symm
  have hquot_deg : (rU / P).natDegree = 0 := by
    rcases eq_or_ne (rU / P) 0 with hq0 | hq0
    · simp [hq0]
    · have hmul_deg := Polynomial.natDegree_mul hP0 hq0
      rw [← hdiv, hPdeg] at hmul_deg
      omega
  obtain ⟨α, hα⟩ : ∃ α : ℝ, rU / P = Polynomial.C α :=
    ⟨(rU / P).coeff 0, Polynomial.eq_C_of_natDegree_eq_zero hquot_deg⟩
  have hrU_eq : ∀ t : ℝ, rU.eval t = α * P.eval t := fun t ↦ by
    rw [hdiv, hα, Polynomial.eval_mul, Polynomial.eval_C, mul_comm]
  have hint_unit : ∫ t in (0 : ℝ)..1, qU.eval t * rU.eval t = 0 := by
    have hfun : ∀ t : ℝ, qU.eval t * rU.eval t = α * (P.eval t * qU.eval t) := fun t ↦ by
      rw [hrU_eq t]; ring
    simp_rw [hfun, intervalIntegral.integral_const_mul]
    rw [Quadrature.integral_shiftedLegendreReal_mul_eq_zero (by omega), mul_zero]
  have hsub := intervalIntegral.integral_comp_mul_add (a := (0 : ℝ)) (b := 1)
    (f := fun y : ℝ ↦ q.eval y * r.eval y) hba c
  simp only [mul_zero, zero_add, mul_one, sub_add_cancel, smul_eq_mul] at hsub
  have hsub_eq : (d - c)⁻¹ * ∫ y in c..d, q.eval y * r.eval y =
      ∫ t in (0 : ℝ)..1, qU.eval t * rU.eval t := by
    rw [← hsub]
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    rw [hqU_eval, hrU_eval, add_comm c]
  rw [hint_unit] at hsub_eq
  exact (mul_eq_zero.mp hsub_eq).resolve_left (inv_ne_zero hba)

/-- **Gauss–Legendre super-exactness at degree `j = Nm + 1`**: when Gauss–Legendre nodes are used
on both sides (`ym = glNodesOn a b Nm` and `yn k = glNodesOn (c k) (d k) (Nn k)` with `c k < d k`
and `Nm ≤ Nn k`), the $L^2$ projection is exact even for the degree-`(Nm + 1)` monomial `y^{Nm+1}`
because the sub-face interpolation residual is a scalar multiple of the shifted Legendre polynomial
of degree `Nn k + 1`, hence orthogonal to every Lagrange basis function `ℓ_{m,i}` of degree `Nm`. -/
theorem sum_l2ProjInterfaceOp_gl_monomial_succ {K Nm : ℕ} {Nn : Fin K → ℕ} {a b : ℝ}
    (hab : a < b) {c d : Fin K → ℝ} (hcd : ∀ k, c k < d k)
    (hpart : ∀ g : ℝ → ℝ, Continuous g →
      ∑ k : Fin K, ∫ y in (c k)..(d k), g y = ∫ y in a..b, g y)
    (hNn : ∀ k : Fin K, Nm ≤ Nn k) :
    ∑ k : Fin K,
        l2ProjInterfaceOp (c k) (d k) (glNodesOn a b Nm) (glWeightsOn a b Nm)
          (glNodesOn (c k) (d k) (Nn k)) *ᵥ
          monomialVec (glNodesOn (c k) (d k) (Nn k)) (Nm + 1) =
      monomialVec (glNodesOn a b Nm) (Nm + 1) := by
  have hym : Function.Injective (glNodesOn a b Nm) := injective_glNodesOn hab Nm
  have hpm : ∀ i, glWeightsOn a b Nm i ≠ 0 := fun i ↦ (glWeightsOn_pos hab Nm i).ne'
  have hexact := isQuadratureExactOn_gl hab Nm
  ext i
  rw [Finset.sum_apply]
  set ℓi : ℝ[X] := Lagrange.basis Finset.univ (glNodesOn a b Nm) i
  have hℓi_deg : ℓi.natDegree ≤ Nm := by
    have hd := Lagrange.natDegree_basis hym.injOn (Finset.mem_univ i)
    simp only [Finset.card_univ, Fintype.card_fin, add_tsub_cancel_right] at hd
    exact hd.le
  set f : ℝ[X] := Polynomial.X ^ (Nm + 1)
  have hf_deg : f.natDegree = Nm + 1 := Polynomial.natDegree_X_pow (Nm + 1)
  have hterm : ∀ k : Fin K,
      (l2ProjInterfaceOp (c k) (d k) (glNodesOn a b Nm) (glWeightsOn a b Nm)
          (glNodesOn (c k) (d k) (Nn k)) *ᵥ
          monomialVec (glNodesOn (c k) (d k) (Nn k)) (Nm + 1)) i =
        (glWeightsOn a b Nm i)⁻¹ * ∫ y in (c k)..(d k), ℓi.eval y * f.eval y := by
    intro k
    have hynk : Function.Injective (glNodesOn (c k) (d k) (Nn k)) :=
      injective_glNodesOn (hcd k) (Nn k)
    let interp : ℝ[X] := Lagrange.interpolate Finset.univ (glNodesOn (c k) (d k) (Nn k))
      (fun j ↦ f.eval (glNodesOn (c k) (d k) (Nn k) j))
    have hinterp_eval : ∀ y : ℝ, interp.eval y =
        Lagrange.nodalReconstruct (glNodesOn (c k) (d k) (Nn k))
          (monomialVec (glNodesOn (c k) (d k) (Nn k)) (Nm + 1)) y := fun y ↦ by
      simp [interp, Lagrange.interpolate_apply, Polynomial.eval_finsetSum,
        Lagrange.nodalReconstruct_apply, monomialVec_apply, smul_eq_mul, f, mul_comm]
    rw [l2ProjInterfaceOp_mulVec_apply_eq_integral]
    congr 1
    have hmat_eq :
        ∫ y in (c k)..(d k), ℓi.eval y *
            Lagrange.nodalReconstruct (glNodesOn (c k) (d k) (Nn k))
              (monomialVec (glNodesOn (c k) (d k) (Nn k)) (Nm + 1)) y =
          ∫ y in (c k)..(d k), ℓi.eval y * interp.eval y :=
      intervalIntegral.integral_congr fun y _ ↦ by rw [hinterp_eval y]
    rw [hmat_eq]
    have hinterp_deg : interp.natDegree ≤ Nn k := by
      have hlt : interp.degree < (Finset.univ : Finset (Fin (Nn k + 1))).card :=
        Lagrange.degree_interpolate_lt _ hynk.injOn
      rw [Finset.card_univ, Fintype.card_fin] at hlt
      rcases eq_or_ne interp 0 with h0 | h0
      · simp [h0]
      · rw [Polynomial.degree_eq_natDegree h0] at hlt
        exact Nat.lt_succ_iff.mp (WithBot.coe_lt_coe.mp hlt)
    have hNk : Nm ≤ Nn k := hNn k
    have hres_deg : (f - interp).natDegree ≤ Nn k + 1 :=
      (Polynomial.natDegree_sub_le f interp).trans (max_le (by omega) (by omega))
    have hres_zero : ∀ j : Fin (Nn k + 1),
        (f - interp).eval (glNodesOn (c k) (d k) (Nn k) j) = 0 := fun j ↦ by
      rw [Polynomial.eval_sub,
        Lagrange.eval_interpolate_at_node _ hynk.injOn (Finset.mem_univ j), sub_self]
    have hortho : ∫ y in (c k)..(d k), ℓi.eval y * (f - interp).eval y = 0 :=
      integral_mul_eq_zero_of_glNodesOn_roots (hcd k) hres_deg hres_zero (hℓi_deg.trans hNk)
    have hsplit : ∫ y in (c k)..(d k), ℓi.eval y * (f - interp).eval y =
        (∫ y in (c k)..(d k), ℓi.eval y * f.eval y) -
          ∫ y in (c k)..(d k), ℓi.eval y * interp.eval y := by
      have hfun : ∀ y : ℝ, ℓi.eval y * (f - interp).eval y =
          ℓi.eval y * f.eval y - ℓi.eval y * interp.eval y := fun y ↦ by
        rw [Polynomial.eval_sub, mul_sub]
      simp_rw [hfun]
      exact intervalIntegral.integral_sub
        (((poly_eval_continuous ℓi).mul (poly_eval_continuous f)).intervalIntegrable _ _)
        (((poly_eval_continuous ℓi).mul (poly_eval_continuous interp)).intervalIntegrable _ _)
    linarith
  simp_rw [hterm, ← Finset.mul_sum]
  rw [hpart (fun y ↦ ℓi.eval y * f.eval y) ((poly_eval_continuous ℓi).mul (poly_eval_continuous f))]
  have hprod_deg : (ℓi * f).natDegree ≤ 2 * Nm + 1 :=
    Polynomial.natDegree_mul_le.trans (by omega)
  have hquad := hexact (ℓi * f) hprod_deg
  simp only [Polynomial.eval_mul] at hquad
  rw [← hquad, Finset.sum_eq_single i]
  · rw [Lagrange.eval_basis_self hym.injOn (Finset.mem_univ i), one_mul, ← mul_assoc,
      inv_mul_cancel₀ (hpm i), one_mul]
    simp [f, monomialVec_apply]
  · intro r _ hri
    rw [Lagrange.eval_basis_of_ne hri.symm (Finset.mem_univ r), zero_mul, mul_zero]
  · intro hmem
    exact absurd (Finset.mem_univ i) hmem

/-- **Unified Gauss–Legendre-to-Gauss–Legendre $L^2$ projection accuracy (`j ≤ Nm + 1`)**:
combines `sum_l2ProjInterfaceOp_gl_monomial` (`j ≤ Nm`) and
`sum_l2ProjInterfaceOp_gl_monomial_succ` (`j = Nm + 1`) into the full `p = q_m - N_m = N_m + 1`
monomial accuracy bound when Gauss–Legendre nodes are used on both opposing faces with
`Nm ≤ Nn k` (`encaps_gsbp.tex`, Section 5, line 722). -/
theorem sum_l2ProjInterfaceOp_gl_to_gl_monomial {K Nm : ℕ} {Nn : Fin K → ℕ} {a b : ℝ}
    (hab : a < b) {c d : Fin K → ℝ} (hcd : ∀ k, c k < d k)
    (hpart : ∀ g : ℝ → ℝ, Continuous g →
      ∑ k : Fin K, ∫ y in (c k)..(d k), g y = ∫ y in a..b, g y)
    (hNn : ∀ k : Fin K, Nm ≤ Nn k) {j : ℕ} (hj : j ≤ Nm + 1) :
    ∑ k : Fin K,
        l2ProjInterfaceOp (c k) (d k) (glNodesOn a b Nm) (glWeightsOn a b Nm)
          (glNodesOn (c k) (d k) (Nn k)) *ᵥ
          monomialVec (glNodesOn (c k) (d k) (Nn k)) j =
      monomialVec (glNodesOn a b Nm) j := by
  rcases Nat.le_succ_iff.mp hj with hj_le | rfl
  · exact sum_l2ProjInterfaceOp_gl_monomial hab hpart
      (fun k ↦ injective_glNodesOn (hcd k) (Nn k)) (fun k ↦ hj_le.trans (hNn k)) hj_le
  · exact sum_l2ProjInterfaceOp_gl_monomial_succ hab hcd hpart hNn

end ProjectionAccuracy

/-! ### 5. Explicit 2-to-1 Non-Conforming Sharpness Witness at Degree `N = 1` -/

section SharpnessWitness

private theorem gllWeightsOn_one_zero (a b : ℝ) : gllWeightsOn a b 1 0 = (b - a) / 2 := by
  have hw : (Quadrature.gaussLobattoUnitRule 1).weights 0 = 1 / 2 := by
    have hEq := Quadrature.gaussLobattoUnitRule_one_eq_closedNewtonCotesRule_one
    have hpos : (Quadrature.closedNewtonCotesRule 1).weights 0 = 1 / 2 := by
      have he0 : (Finset.univ : Finset (Fin 2)).erase 0 = {1} := by decide
      have hnode1 : Quadrature.equidistantUnitNodes 1 1 = 1 :=
        Quadrature.equidistantUnitNodes_last (M := 1) le_rfl
      rw [Quadrature.closedNewtonCotesRule_def, Quadrature.interpolatoryUnitRule_weights,
        Lagrange.basis, he0, Finset.prod_singleton, Lagrange.basisDivisor]
      have hfun : ∀ t : ℝ,
          (Polynomial.C (Quadrature.equidistantUnitNodes 1 0 -
              Quadrature.equidistantUnitNodes 1 1)⁻¹ *
            (Polynomial.X - Polynomial.C (Quadrature.equidistantUnitNodes 1 1))).eval t =
            1 - t := fun t ↦ by
        simp only [Quadrature.equidistantUnitNodes_zero, hnode1, Polynomial.eval_mul,
          Polynomial.eval_C, Polynomial.eval_sub, Polynomial.eval_X]
        ring
      simp_rw [hfun]
      have hsub := intervalIntegral.integral_sub (a := (0 : ℝ)) (b := 1) (μ := MeasureTheory.volume)
        (f := fun _ : ℝ ↦ (1 : ℝ)) (g := fun t : ℝ ↦ t)
        intervalIntegrable_const (continuous_id.intervalIntegrable _ _)
      rw [hsub, intervalIntegral.integral_const, integral_id]
      norm_num
    rw [hEq, hpos]
  rw [gllWeightsOn_apply, hw]
  ring

private theorem gllNodesOn_one_zero (a b : ℝ) : gllNodesOn a b 1 0 = a := by
  rw [gllNodesOn_apply, Quadrature.gaussLobattoUnitNodes_zero, mul_zero, add_zero]

private theorem gllNodesOn_one_one (a b : ℝ) : gllNodesOn a b 1 1 = b := by
  have h1 : (1 : Fin 2) = Fin.last 1 := rfl
  rw [gllNodesOn_apply, h1, Quadrature.gaussLobattoUnitNodes_last le_rfl, mul_one, add_sub_cancel]

/-- **Sharpness witness for suboptimal GLL accuracy on a 2-to-1 non-conforming interface**:
on `[0, 1]` split into `[0, 1/2]` and `[1/2, 1]` (`pts = ![0, 1/2, 1]`) with `Nm = 1` and `Nn = 1`,
the GLL $L^2$ projection of the linear monomial `y^1` evaluates to `1/3 ≠ 0` at node `0`
(whereas the exact nodal value is `gllNodesOn 0 1 1 0 ^ 1 = 0`). -/
theorem gll_l2ProjInterfaceOp_suboptimal_deg_one :
    let pts : Fin 3 → ℝ := ![0, 1 / 2, 1]
    (∑ k : Fin 2,
        l2ProjInterfaceOp (pts k.castSucc) (pts k.succ) (gllNodesOn 0 1 1) (gllWeightsOn 0 1 1)
          (gllNodesOn (pts k.castSucc) (pts k.succ) 1) *ᵥ
          monomialVec (gllNodesOn (pts k.castSucc) (pts k.succ) 1) 1) 0 = 1 / 3 ∧
      (∑ k : Fin 2,
        l2ProjInterfaceOp (pts k.castSucc) (pts k.succ) (gllNodesOn 0 1 1) (gllWeightsOn 0 1 1)
          (gllNodesOn (pts k.castSucc) (pts k.succ) 1) *ᵥ
          monomialVec (gllNodesOn (pts k.castSucc) (pts k.succ) 1) 1) 0 ≠
        monomialVec (gllNodesOn 0 1 1) 1 0 := by
  intro pts
  have hpart : ∀ g : ℝ → ℝ, Continuous g →
      ∑ k : Fin 2, ∫ y in (pts k.castSucc)..(pts k.succ), g y = ∫ y in (0 : ℝ)..1, g y :=
    fun g hg ↦ sum_integral_partition_chain pts rfl rfl hg
  have hcd : ∀ k : Fin 2, pts k.castSucc < pts k.succ := fun k ↦ by
    fin_cases k <;> norm_num [pts]
  have hyn : ∀ k : Fin 2, Function.Injective (gllNodesOn (pts k.castSucc) (pts k.succ) 1) :=
    fun k ↦ injective_gllNodesOn (hcd k) 1
  have hval :
      (∑ k : Fin 2,
          l2ProjInterfaceOp (pts k.castSucc) (pts k.succ) (gllNodesOn 0 1 1) (gllWeightsOn 0 1 1)
            (gllNodesOn (pts k.castSucc) (pts k.succ) 1) *ᵥ
            monomialVec (gllNodesOn (pts k.castSucc) (pts k.succ) 1) 1) 0 = 1 / 3 := by
    rw [Finset.sum_apply]
    have hterm : ∀ k : Fin 2,
        (l2ProjInterfaceOp (pts k.castSucc) (pts k.succ) (gllNodesOn 0 1 1) (gllWeightsOn 0 1 1)
            (gllNodesOn (pts k.castSucc) (pts k.succ) 1) *ᵥ
            monomialVec (gllNodesOn (pts k.castSucc) (pts k.succ) 1) 1) 0 =
          (gllWeightsOn 0 1 1 0)⁻¹ *
            ∫ y in (pts k.castSucc)..(pts k.succ),
              (Lagrange.basis Finset.univ (gllNodesOn 0 1 1) 0).eval y * y := by
      intro k
      rw [l2ProjInterfaceOp_mulVec_apply_eq_integral]
      congr 1
      refine intervalIntegral.integral_congr fun y _ ↦ ?_
      congr 1
      have hvec : monomialVec (gllNodesOn (pts k.castSucc) (pts k.succ) 1) 1 =
          fun j ↦ (Polynomial.X : ℝ[X]).eval (gllNodesOn (pts k.castSucc) (pts k.succ) 1 j) := by
        ext j
        simp [monomialVec_apply]
      rw [hvec, Lagrange.nodalReconstruct_eval_poly (hyn k) Polynomial.natDegree_X_le y,
        Polynomial.eval_X]
    simp_rw [hterm, ← Finset.mul_sum]
    have hcont : Continuous fun y : ℝ ↦
        (Lagrange.basis Finset.univ (gllNodesOn 0 1 1) 0).eval y * y :=
      (poly_eval_continuous _).mul continuous_id
    rw [hpart (fun y ↦ (Lagrange.basis Finset.univ (gllNodesOn 0 1 1) 0).eval y * y) hcont]
    have he0 : (Finset.univ : Finset (Fin 2)).erase 0 = {1} := by decide
    have hbasis0 : ∀ y : ℝ, (Lagrange.basis Finset.univ (gllNodesOn 0 1 1) 0).eval y = 1 - y :=
      fun y ↦ by
        rw [Lagrange.basis, he0, Finset.prod_singleton, Lagrange.basisDivisor]
        simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_sub, Polynomial.eval_X,
          gllNodesOn_one_zero, gllNodesOn_one_one]
        ring
    simp_rw [hbasis0]
    have hfun : ∀ y : ℝ, (1 - y) * y = y - y ^ 2 := fun y ↦ by ring
    simp_rw [hfun]
    have hsub := intervalIntegral.integral_sub (a := (0 : ℝ)) (b := 1) (μ := MeasureTheory.volume)
      (f := fun y : ℝ ↦ y) (g := fun y : ℝ ↦ y ^ 2)
      (continuous_id.intervalIntegrable _ _) ((continuous_pow 2).intervalIntegrable _ _)
    rw [hsub, integral_id, integral_pow, gllWeightsOn_one_zero]
    norm_num
  refine ⟨hval, ?_⟩
  rw [hval, monomialVec_apply, gllNodesOn_one_zero]
  norm_num

/-- **Contrast witness for Gauss–Legendre on the same 2-to-1 non-conforming interface**:
on `[0, 1]` split into `[0, 1/2]` and `[1/2, 1]` with `Nm = 1` and `Nn = 1`, the GL $L^2$
projection reproduces both `y^1` (`j = 1`) and `y^2` (`j = 2`) exactly. -/
theorem gl_l2ProjInterfaceOp_exact_deg_one_and_two :
    let pts : Fin 3 → ℝ := ![0, 1 / 2, 1]
    (∑ k : Fin 2,
        l2ProjInterfaceOp (pts k.castSucc) (pts k.succ) (glNodesOn 0 1 1) (glWeightsOn 0 1 1)
          (glNodesOn (pts k.castSucc) (pts k.succ) 1) *ᵥ
          monomialVec (glNodesOn (pts k.castSucc) (pts k.succ) 1) 1 =
        monomialVec (glNodesOn 0 1 1) 1) ∧
      (∑ k : Fin 2,
        l2ProjInterfaceOp (pts k.castSucc) (pts k.succ) (glNodesOn 0 1 1) (glWeightsOn 0 1 1)
          (glNodesOn (pts k.castSucc) (pts k.succ) 1) *ᵥ
          monomialVec (glNodesOn (pts k.castSucc) (pts k.succ) 1) 2 =
        monomialVec (glNodesOn 0 1 1) 2) := by
  intro pts
  have hpart : ∀ g : ℝ → ℝ, Continuous g →
      ∑ k : Fin 2, ∫ y in (pts k.castSucc)..(pts k.succ), g y = ∫ y in (0 : ℝ)..1, g y :=
    fun g hg ↦ sum_integral_partition_chain pts rfl rfl hg
  have hcd : ∀ k : Fin 2, pts k.castSucc < pts k.succ := fun k ↦ by
    fin_cases k <;> norm_num [pts]
  exact ⟨sum_l2ProjInterfaceOp_gl_monomial zero_lt_one hpart
      (fun k ↦ injective_glNodesOn (hcd k) 1) (fun _ ↦ le_rfl) le_rfl,
    sum_l2ProjInterfaceOp_gl_monomial_succ zero_lt_one hcd hpart (fun _ ↦ le_rfl)⟩

end SharpnessWitness

end Papers.arxiv_2305_18195
