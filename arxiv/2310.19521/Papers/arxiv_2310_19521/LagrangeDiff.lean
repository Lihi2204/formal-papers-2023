module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Riccardo Milani, Florent Renac, Jean Ruel,
   "Maximum principle preserving time implicit DGSEM for linear scalar hyperbolic conservation
   laws", arXiv:2310.19521, https://arxiv.org/abs/2310.19521. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.HMatrix
public import PaperLib.LinearAlgebra.Matrix.HMatrixSplitting
public import PaperLib.LinearAlgebra.Matrix.MMatrixInverse
public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Papers.arxiv_2310_19521.Defs
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Lagrange Differentiation Matrices, M-Matrix Characterizations, and Nilpotency

This module formalizes Section 2 (`sec:DGSEM_discr`), Section 3.2 (the M-matrix framework),
the Kronecker product properties (`eq:prop_Kronecker_prod`, `eq:prop_Kronecker_vap`), and the
multidimensional discrete difference matrix nilpotency results of Appendix A
(`app:2D_difference_matrix`) and Appendix C.1 (`app:3D_DGSEM_scheme`).

## Main declarations
- `lagrangePoly_eval_node`, `genDiffMatrix_eq_pow`, `gllDiffMatrix_pow_succ_eq_zero`,
  `inv_one_sub_smul_gllDiffMatrix`, `calDMatrix_eq_inv`
- `mem_ker_gllDiffMatrix_iff`, `rank_gllDiffMatrix`
- `genDiffMatrix_top_apply`, `genDiffMatrix_last_last_pos`
- `sum_weight_mul_genDiffMatrix`, `sum_weight_mul_gllDiffMatrix`, `gll_sbp_entry`, `gll_sbp_diag`
- `isNonsingularMMatrix_iff_inverse_positive`, `isNonsingularMMatrix_iff_semi_positive`,
  `isNonsingularMMatrix_of_strictlyRowDiagDominant`
- `kronecker_inv`, `kronecker_similarity`, `diffMatrix2D_pow_eq_zero`, `inv_one_sub_diffMatrix2D`,
  `diffMatrix3D_pow_eq_zero`

## Source correspondence
- Section 2 (`sec:DGSEM_discr`): `eq:cardinalty_Lag_polynom`, `eq:nilpotent_D_matrix`,
  `eq:inversion_ID_matrix`, `eq:entries_matDp`, `eq:telescoping_der`, `eq:INT`, `eq:SBP`
- Section 3.2: Definition (inverse-positive M-matrix), Theorem `th:M-matrix2`,
  Theorem `th:M-matrixCorr`
- Section 4.1: `eq:prop_Kronecker_prod`, `eq:prop_Kronecker_vap`
- Appendix A (`app:2D_difference_matrix`) and Appendix C.1 (`app:3D_DGSEM_scheme`)
  in `arXiv:2310.19521`.

## Formalization Notes
None.
-/

namespace Papers.arxiv_2310_19521

open scoped Matrix Kronecker Polynomial
open NumericalAnalysis.SummationByParts NumericalAnalysis.DiscontinuousGalerkin

public section

/-! ### Lagrange basis properties and generalized differentiation matrix -/

/-- Each Lagrange basis polynomial `ℓ_k` on `p + 1` GLL nodes has degree at most `p`. -/
theorem lagrangePoly_natDegree_le {p : ℕ} (k : Fin (p + 1)) :
    (lagrangePoly p k).natDegree ≤ p := by
  rw [lagrangePoly_def]
  have hd := Lagrange.degree_basis (injective_gllRefNodes p).injOn (Finset.mem_univ k)
  rw [Finset.card_univ, Fintype.card_fin, Nat.add_sub_cancel] at hd
  exact Polynomial.natDegree_le_iff_degree_le.mpr hd.le

/-- Cardinality property of the GLL Lagrange basis: `ℓ_k(ξ_l) = δ_{k, l}`
(`eq:cardinalty_Lag_polynom`). -/
theorem lagrangePoly_eval_node (p : ℕ) (k l : Fin (p + 1)) :
    (lagrangePoly p k).eval (gllRefNodes p l) = if k = l then 1 else 0 := by
  rw [lagrangePoly_def]
  by_cases hkl : k = l
  · subst hkl
    simp [Lagrange.eval_basis_self (injective_gllRefNodes p).injOn (Finset.mem_univ k)]
  · simp [hkl, Lagrange.eval_basis_of_ne hkl (Finset.mem_univ l)]

/-- Zero-th generalized differentiation matrix equals the identity. -/
theorem genDiffMatrix_zero (p : ℕ) : genDiffMatrix p 0 = 1 := by
  ext k l
  rw [genDiffMatrix_apply, Function.iterate_zero, id_eq, lagrangePoly_eval_node, Matrix.one_apply]
  by_cases h : k = l <;> simp [h, eq_comm]

/-- First generalized differentiation matrix equals `gllDiffMatrix p`. -/
theorem genDiffMatrix_one (p : ℕ) : genDiffMatrix p 1 = gllDiffMatrix p := by
  ext k l
  simp [genDiffMatrix_apply, lagrangePoly_def, gllDiffMatrix_apply]

/-- Iterated polynomial differentiation exactness: `D^α (q(ξ)) = q^{(α)}(ξ)` for `deg q ≤ p`. -/
theorem gllDiffMatrix_pow_mulVec_eval_poly {p : ℕ} (α : ℕ) {q : ℝ[X]} (hq : q.natDegree ≤ p) :
    ((gllDiffMatrix p) ^ α).mulVec (fun k ↦ q.eval (gllRefNodes p k)) =
      fun k ↦ (Polynomial.derivative^[α] q).eval (gllRefNodes p k) := by
  induction α with
  | zero => simp
  | succ α ih =>
    rw [pow_succ', ← Matrix.mulVec_mulVec, ih, Function.iterate_succ_apply']
    have hdeg : (Polynomial.derivative^[α] q).natDegree ≤ p := by
      have hle : ∀ n : ℕ, (Polynomial.derivative^[n] q).natDegree ≤ q.natDegree := by
        intro n
        induction n with
        | zero => simp
        | succ n ihn =>
          rw [Function.iterate_succ_apply']
          exact (Polynomial.natDegree_derivative_le _).trans ((Nat.sub_le _ 1).trans ihn)
      exact (hle α).trans hq
    exact gllDiffMatrix_mulVec_eval_poly hdeg

/-- The `α`-th generalized differentiation matrix equals the `α`-th power `D^α` (Section 2.2). -/
theorem genDiffMatrix_eq_pow (p α : ℕ) : genDiffMatrix p α = (gllDiffMatrix p) ^ α := by
  ext k l
  have hmul := congrFun (gllDiffMatrix_pow_mulVec_eval_poly α (lagrangePoly_natDegree_le l)) k
  have hcol : (fun j ↦ (lagrangePoly p l).eval (gllRefNodes p j)) = Pi.single l (1 : ℝ) := by
    ext j
    rw [lagrangePoly_eval_node, Pi.single_apply]
    by_cases h : l = j <;> simp [h, eq_comm]
  rw [hcol] at hmul
  simpa [Matrix.mulVec_single, genDiffMatrix_apply] using hmul.symm

/-- Nilpotency of the nodal differentiation matrix: `D^{p+1} = 0` (`eq:nilpotent_D_matrix`). -/
theorem gllDiffMatrix_pow_succ_eq_zero (p : ℕ) : (gllDiffMatrix p) ^ (p + 1) = 0 := by
  rw [← genDiffMatrix_eq_pow]
  ext k l
  rw [genDiffMatrix_apply, Matrix.zero_apply]
  have hzero : Polynomial.derivative^[p + 1] (lagrangePoly p l) = 0 :=
    Polynomial.iterate_derivative_eq_zero (Nat.lt_succ_of_le (lagrangePoly_natDegree_le l))
  simp [hzero]

/-- Nilpotency of the transposed differentiation matrix: `(Dᵀ)^{p+1} = 0`. -/
theorem gllDiffMatrix_transpose_pow_succ_eq_zero (p : ℕ) :
    (gllDiffMatrix p)ᵀ ^ (p + 1) = 0 := by
  rw [← Matrix.transpose_pow, gllDiffMatrix_pow_succ_eq_zero, Matrix.transpose_zero]

private theorem sum_range_pow_sub_succ {R : Type*} [Ring R] (N : R) (m : ℕ) :
    ∑ k ∈ Finset.range m, N ^ k - ∑ k ∈ Finset.range m, N ^ (k + 1) = 1 - N ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ]
    have h1 : (∑ x ∈ Finset.range m, N ^ x + N ^ m) -
        (∑ x ∈ Finset.range m, N ^ (x + 1) + N ^ (m + 1)) =
        (∑ x ∈ Finset.range m, N ^ x - ∑ x ∈ Finset.range m, N ^ (x + 1)) +
          N ^ m - N ^ (m + 1) := by abel
    rw [h1, ih]
    abel

private theorem one_sub_mul_geom_of_pow_eq_zero {R : Type*} [Ring R] {N : R} {m : ℕ}
    (hN : N ^ m = 0) :
    (1 - N) * (∑ k ∈ Finset.range m, N ^ k) = 1 := by
  have hmul : (1 - N) * (∑ k ∈ Finset.range m, N ^ k) =
      ∑ k ∈ Finset.range m, N ^ k - ∑ k ∈ Finset.range m, N ^ (k + 1) := by
    rw [sub_mul, one_mul, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [pow_succ']
  rw [hmul, sum_range_pow_sub_succ, hN, sub_zero]

private theorem geom_mul_one_sub_of_pow_eq_zero {R : Type*} [Ring R] {N : R} {m : ℕ}
    (hN : N ^ m = 0) :
    (∑ k ∈ Finset.range m, N ^ k) * (1 - N) = 1 := by
  have hmul : (∑ k ∈ Finset.range m, N ^ k) * (1 - N) =
      ∑ k ∈ Finset.range m, N ^ k - ∑ k ∈ Finset.range m, N ^ (k + 1) := by
    rw [mul_sub, mul_one, Finset.sum_mul]
    congr 1
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [pow_succ]
  rw [hmul, sum_range_pow_sub_succ, hN, sub_zero]

/-- Right inverse identity for `I - y D` via truncated Neumann series (`eq:inversion_ID_matrix`).
-/
theorem one_sub_smul_gllDiffMatrix_mul_neumann (p : ℕ) (y : ℝ) :
    (1 - y • gllDiffMatrix p) *
      (∑ k ∈ Finset.range (p + 1), y ^ k • (gllDiffMatrix p) ^ k) = 1 := by
  have hpow : (y • gllDiffMatrix p) ^ (p + 1) = 0 := by
    rw [smul_pow, gllDiffMatrix_pow_succ_eq_zero, smul_zero]
  simpa only [smul_pow] using one_sub_mul_geom_of_pow_eq_zero hpow

/-- Left inverse identity for `I - y D` via truncated Neumann series. -/
theorem neumann_mul_one_sub_smul_gllDiffMatrix (p : ℕ) (y : ℝ) :
    (∑ k ∈ Finset.range (p + 1), y ^ k • (gllDiffMatrix p) ^ k) *
      (1 - y • gllDiffMatrix p) = 1 := by
  have hpow : (y • gllDiffMatrix p) ^ (p + 1) = 0 := by
    rw [smul_pow, gllDiffMatrix_pow_succ_eq_zero, smul_zero]
  simpa only [smul_pow] using geom_mul_one_sub_of_pow_eq_zero hpow

/-- For all `y ∈ ℝ`, `I - y D` is invertible (`eq:inversion_ID_matrix`). -/
theorem isUnit_one_sub_smul_gllDiffMatrix (p : ℕ) (y : ℝ) :
    IsUnit (1 - y • gllDiffMatrix p) :=
  ⟨⟨1 - y • gllDiffMatrix p, ∑ k ∈ Finset.range (p + 1), y ^ k • (gllDiffMatrix p) ^ k,
    one_sub_smul_gllDiffMatrix_mul_neumann p y,
    neumann_mul_one_sub_smul_gllDiffMatrix p y⟩, rfl⟩

/-- Explicit inverse `(I - y D)⁻¹ = ∑_{k=0}^p y^k D^k` (`eq:inversion_ID_matrix`). -/
theorem inv_one_sub_smul_gllDiffMatrix (p : ℕ) (y : ℝ) :
    (1 - y • gllDiffMatrix p)⁻¹ = ∑ k ∈ Finset.range (p + 1), y ^ k • (gllDiffMatrix p) ^ k :=
  Matrix.inv_eq_right_inv (one_sub_smul_gllDiffMatrix_mul_neumann p y)

/-- Right inverse identity `(I - 2 λ Dᵀ) calD = I` (`eq:def_calD`). -/
theorem one_sub_two_smul_transpose_mul_calD (p : ℕ) (lam : ℝ) :
    (1 - (2 * lam) • (gllDiffMatrix p)ᵀ) * calDMatrix p lam = 1 := by
  rw [calDMatrix_def]
  have hpow : ((2 * lam) • (gllDiffMatrix p)ᵀ) ^ (p + 1) = 0 := by
    rw [smul_pow, gllDiffMatrix_transpose_pow_succ_eq_zero, smul_zero]
  simpa only [smul_pow] using one_sub_mul_geom_of_pow_eq_zero hpow

/-- Left inverse identity `calD (I - 2 λ Dᵀ) = I` (`eq:def_calD`). -/
theorem calD_mul_one_sub_two_smul_transpose (p : ℕ) (lam : ℝ) :
    calDMatrix p lam * (1 - (2 * lam) • (gllDiffMatrix p)ᵀ) = 1 := by
  rw [calDMatrix_def]
  have hpow : ((2 * lam) • (gllDiffMatrix p)ᵀ) ^ (p + 1) = 0 := by
    rw [smul_pow, gllDiffMatrix_transpose_pow_succ_eq_zero, smul_zero]
  simpa only [smul_pow] using geom_mul_one_sub_of_pow_eq_zero hpow

/-- `calD = (I - 2 λ Dᵀ)⁻¹` (`eq:def_calD`). -/
theorem calDMatrix_eq_inv (p : ℕ) (lam : ℝ) :
    calDMatrix p lam = (1 - (2 * lam) • (gllDiffMatrix p)ᵀ)⁻¹ :=
  (Matrix.inv_eq_right_inv (one_sub_two_smul_transpose_mul_calD p lam)).symm

/-- Entrywise expansion of `calD`: `calD_{k, l} = ∑_{m=0}^p (2 λ)^m D^{(m)}_{l, k}`. -/
theorem calDMatrix_apply (p : ℕ) (lam : ℝ) (k l : Fin (p + 1)) :
    calDMatrix p lam k l =
      ∑ m ∈ Finset.range (p + 1), (2 * lam) ^ m * genDiffMatrix p m l k := by
  rw [calDMatrix_def, Matrix.sum_apply]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [Matrix.smul_apply, smul_eq_mul, ← Matrix.transpose_pow, Matrix.transpose_apply,
    ← genDiffMatrix_eq_pow]

/-! ### Kernel and rank of `gllDiffMatrix` -/

/-- The kernel of `D` consists precisely of constant vectors (`ker D = P^0(I)`, Section 2.2). -/
theorem mem_ker_gllDiffMatrix_iff {p : ℕ} (v : Fin (p + 1) → ℝ) :
    (gllDiffMatrix p) *ᵥ v = 0 ↔ ∃ c : ℝ, v = fun _ ↦ c := by
  constructor
  · intro hv
    set q : ℝ[X] := Lagrange.interpolate Finset.univ (gllRefNodes p) v
    have hq_deg : q.natDegree ≤ p := by
      have hd := Lagrange.degree_interpolate_lt (s := Finset.univ) v
        (injective_gllRefNodes p).injOn
      rw [Finset.card_univ, Fintype.card_fin] at hd
      by_cases hq0 : q = 0
      · simp [hq0]
      · exact Nat.le_of_lt_succ ((Polynomial.natDegree_lt_iff_degree_lt hq0).mpr hd)
    have hq_eval : ∀ k : Fin (p + 1), q.eval (gllRefNodes p k) = v k := fun k ↦
      Lagrange.eval_interpolate_at_node v (injective_gllRefNodes p).injOn (Finset.mem_univ k)
    have hderiv_zero : ∀ k : Fin (p + 1), q.derivative.eval (gllRefNodes p k) = 0 := by
      intro k
      have hmul := congrFun (gllDiffMatrix_mulVec_eval_poly hq_deg) k
      have heq : (fun j ↦ q.eval (gllRefNodes p j)) = v := funext hq_eval
      rw [heq, hv] at hmul
      exact hmul.symm
    have hqd_deg : q.derivative.degree < (Finset.univ : Finset (Fin (p + 1))).card := by
      rw [Finset.card_univ, Fintype.card_fin]
      exact lt_of_le_of_lt Polynomial.degree_le_natDegree
        (WithBot.coe_lt_coe.mpr (Nat.lt_succ_of_le
          ((Polynomial.natDegree_derivative_le q).trans ((Nat.sub_le _ 1).trans hq_deg))))
    have hqd : q.derivative = 0 := by
      have hinterp := Lagrange.eq_interpolate (injective_gllRefNodes p).injOn hqd_deg
      rw [hinterp]
      simp [Lagrange.interpolate_apply, hderiv_zero]
    have hconst : q = Polynomial.C (q.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero <| by
      by_contra hne
      have hpos : 0 < q.natDegree := Nat.pos_of_ne_zero hne
      have hlead : q.derivative.coeff (q.natDegree - 1) ≠ 0 := by
        rw [Polynomial.coeff_derivative, Nat.sub_add_cancel hpos, ← Nat.cast_add_one,
          Nat.sub_add_cancel hpos]
        exact mul_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr (fun h0 ↦ by simp [h0] at hne))
          (Nat.cast_ne_zero.mpr hne)
      simp [hqd] at hlead
    refine ⟨q.coeff 0, ?_⟩
    ext k
    rw [← hq_eval k]
    conv_lhs => rw [hconst]
    rw [Polynomial.eval_C]
  · rintro ⟨c, rfl⟩
    ext k
    have hsum := sum_gllDiffMatrix_row p k
    change ∑ j : Fin (p + 1), gllDiffMatrix p k j * c = 0
    rw [← Finset.sum_mul, hsum, zero_mul]

/-- By rank-nullity, `rank D = p` (Section 2.2). -/
theorem rank_gllDiffMatrix (p : ℕ) : (gllDiffMatrix p).rank = p := by
  have hrn := LinearMap.finrank_range_add_finrank_ker (Matrix.mulVecLin (gllDiffMatrix p))
  rw [Module.finrank_fin_fun] at hrn
  have hker : LinearMap.ker (Matrix.mulVecLin (gllDiffMatrix p)) =
      Submodule.span ℝ ({(fun _ : Fin (p + 1) ↦ (1 : ℝ))} : Set (Fin (p + 1) → ℝ)) := by
    ext v
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, mem_ker_gllDiffMatrix_iff,
      Submodule.mem_span_singleton]
    constructor
    · rintro ⟨c, rfl⟩
      exact ⟨c, by ext _; simp⟩
    · rintro ⟨c, rfl⟩
      exact ⟨c, by ext _; simp⟩
  have hne : (fun _ : Fin (p + 1) ↦ (1 : ℝ)) ≠ 0 := by
    intro h
    have h0 := congrFun h 0
    simp at h0
  have hfin : Module.finrank ℝ (LinearMap.ker (Matrix.mulVecLin (gllDiffMatrix p))) = 1 := by
    rw [hker, finrank_span_singleton hne]
  rw [hfin] at hrn
  rw [Matrix.rank]
  omega

/-! ### Exact `p`-th derivative matrix and positivity of `D^{(l)}_{p, p}` -/

/-- Exact formula for the `p`-th derivative matrix:
`D^{(p)}_{k, l} = p! ∏_{m ≠ l} (ξ_l - ξ_m)⁻¹` (`eq:entries_matDp`). -/
theorem genDiffMatrix_top_apply (p : ℕ) (k l : Fin (p + 1)) :
    genDiffMatrix p p k l =
      (p.factorial : ℝ) * ∏ m ∈ Finset.univ.erase l, (gllRefNodes p l - gllRefNodes p m)⁻¹ := by
  rw [genDiffMatrix_apply, lagrangePoly_def]
  have hprod : Lagrange.basis Finset.univ (gllRefNodes p) l =
      Polynomial.C (∏ m ∈ Finset.univ.erase l, (gllRefNodes p l - gllRefNodes p m)⁻¹) *
        ∏ m ∈ Finset.univ.erase l, (Polynomial.X - Polynomial.C (gllRefNodes p m)) := by
    rw [Lagrange.basis]
    have h1 : ∀ m ∈ Finset.univ.erase l,
        Lagrange.basisDivisor (gllRefNodes p l) (gllRefNodes p m) =
          Polynomial.C ((gllRefNodes p l - gllRefNodes p m)⁻¹) *
            (Polynomial.X - Polynomial.C (gllRefNodes p m)) := by
      intro m _
      rw [Lagrange.basisDivisor]
    rw [Finset.prod_congr rfl h1, Finset.prod_mul_distrib, map_prod]
  have hmonic :
      (∏ m ∈ Finset.univ.erase l, (Polynomial.X - Polynomial.C (gllRefNodes p m))).Monic :=
    Polynomial.monic_prod_of_monic _ _ fun m _ ↦ Polynomial.monic_X_sub_C _
  have hdeg :
      (∏ m ∈ Finset.univ.erase l, (Polynomial.X - Polynomial.C (gllRefNodes p m))).natDegree = p :=
    by
      rw [Polynomial.natDegree_prod_of_monic _ _ (fun m _ ↦ Polynomial.monic_X_sub_C _)]
      simp [Finset.card_erase_of_mem]
  have hiter_C : ∀ (n : ℕ) (c : ℝ) (q : ℝ[X]),
      Polynomial.derivative^[n] (Polynomial.C c * q) =
        Polynomial.C c * Polynomial.derivative^[n] q := by
    intro n c q
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Function.iterate_succ_apply', ih, Polynomial.derivative_C_mul,
        Function.iterate_succ_apply']
  have hiter_monic : ∀ (n : ℕ) (q : ℝ[X]), q.Monic → q.natDegree = n →
      Polynomial.derivative^[n] q = Polynomial.C (n.factorial : ℝ) := by
    intro n q hqm hqd
    have hle : (Polynomial.derivative^[n] q).natDegree ≤ 0 := by
      have hsub : ∀ m (r : ℝ[X]), (Polynomial.derivative^[m] r).natDegree ≤ r.natDegree - m := by
        intro m r
        induction m generalizing r with
        | zero => simp
        | succ m ihm =>
          rw [Function.iterate_succ_apply]
          exact (ihm r.derivative).trans (by
            have h1 := Polynomial.natDegree_derivative_le r
            omega)
      simpa [hqd] using hsub n q
    rw [Polynomial.eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero hle),
      Polynomial.coeff_iterate_derivative, zero_add, ← hqd, hqm.coeff_natDegree, nsmul_eq_mul,
      mul_one, hqd, Nat.descFactorial_self]
  rw [hprod, hiter_C, hiter_monic p _ hmonic hdeg, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_C, mul_comm]

/-- Each column of `D^{(p)}` is constant (`eq:entries_matDp`). -/
theorem genDiffMatrix_top_const_col (p : ℕ) (k k' l : Fin (p + 1)) :
    genDiffMatrix p p k l = genDiffMatrix p p k' l := by
  rw [genDiffMatrix_top_apply, genDiffMatrix_top_apply]

/-- For `p ≥ 1`, every entry in the last column of `D^{(p)}` is strictly positive. -/
theorem genDiffMatrix_top_last_pos {p : ℕ} (hp : 1 ≤ p) (k : Fin (p + 1)) :
    0 < genDiffMatrix p p k (Fin.last p) := by
  rw [genDiffMatrix_top_apply]
  refine mul_pos (Nat.cast_pos.mpr (Nat.factorial_pos p)) ?_
  refine Finset.prod_pos fun m hm ↦ inv_pos.mpr ?_
  have hne : m ≠ Fin.last p := (Finset.mem_erase.mp hm).1
  have hlt : m < Fin.last p := lt_of_le_of_ne (Fin.le_last m) hne
  exact sub_pos.mpr (strictMono_gllRefNodes hp hlt)

/-- Auxiliary Leibniz induction: for a finite product of affine polynomials positive with positive
slope at `x = 1`, every derivative of order `l ≤ s.card` at `1` is strictly positive. -/
private theorem iterate_derivative_prod_linear_pos {ι : Type*} (s : Finset ι)
    (a b : ι → ℝ) (ha : ∀ m ∈ s, 0 < a m) (hv : ∀ m ∈ s, 0 < a m * 1 + b m) :
    ∀ l ≤ s.card,
      0 < (Polynomial.derivative^[l]
        (∏ m ∈ s, (Polynomial.C (a m) * Polynomial.X + Polynomial.C (b m)))).eval 1 := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    intro l hl
    have hl0 : l = 0 := Nat.eq_zero_of_le_zero hl
    subst hl0
    simp
  | insert m s hms ih =>
    intro l hl
    rw [Finset.prod_insert hms]
    set q : ℝ[X] := Polynomial.C (a m) * Polynomial.X + Polynomial.C (b m)
    set P : ℝ[X] := ∏ j ∈ s, (Polynomial.C (a j) * Polynomial.X + Polynomial.C (b j))
    have hq1 : q.derivative = Polynomial.C (a m) := by simp [q]
    have hleib : ∀ n : ℕ, Polynomial.derivative^[n] (q * P) =
        q * Polynomial.derivative^[n] P +
          Polynomial.C (n : ℝ) * Polynomial.C (a m) * Polynomial.derivative^[n - 1] P := by
      intro n
      induction n with
      | zero => simp
      | succ n ihn =>
        rw [Function.iterate_succ_apply', ihn, Polynomial.derivative_add, Polynomial.derivative_mul,
          hq1, Polynomial.derivative_mul, Polynomial.derivative_mul, Polynomial.derivative_C,
          Polynomial.derivative_C]
        simp only [zero_mul, mul_zero, add_zero, zero_add]
        cases n with
        | zero =>
          simp only [Nat.cast_zero, map_zero, zero_mul, add_zero, Nat.add_sub_cancel,
            Function.iterate_zero, id_eq]
          rw [Function.iterate_one, Nat.cast_one, map_one, one_mul]
          ring
        | succ n =>
          have hsub : n + 1 - 1 = n := rfl
          rw [hsub, Nat.add_sub_cancel,
            ← Function.iterate_succ_apply' Polynomial.derivative (n + 1) P,
            ← Function.iterate_succ_apply' Polynomial.derivative n P]
          push_cast
          simp only [Nat.succ_eq_add_one, map_add, map_one]
          ring
    rw [hleib l, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_mul, Polynomial.eval_mul,
      Polynomial.eval_C, Polynomial.eval_C]
    have ham : 0 < a m := ha m (Finset.mem_insert_self m s)
    have hqm : 0 < q.eval 1 := by
      simpa [q] using hv m (Finset.mem_insert_self m s)
    have ha' : ∀ j ∈ s, 0 < a j := fun j hj ↦ ha j (Finset.mem_insert_of_mem hj)
    have hv' : ∀ j ∈ s, 0 < a j * 1 + b j := fun j hj ↦ hv j (Finset.mem_insert_of_mem hj)
    rw [Finset.card_insert_of_notMem hms] at hl
    cases l with
    | zero =>
      simp only [Nat.cast_zero, zero_mul, add_zero]
      exact mul_pos hqm (ih ha' hv' 0 (Nat.zero_le _))
    | succ l =>
      have hterm2 : 0 < ((l + 1 : ℕ) : ℝ) * a m * (Polynomial.derivative^[l] P).eval 1 :=
        mul_pos (mul_pos (Nat.cast_pos.mpr (Nat.succ_pos l)) ham)
          (ih ha' hv' l (Nat.le_of_succ_le_succ hl))
      have hterm1 : 0 ≤ q.eval 1 * (Polynomial.derivative^[l + 1] P).eval 1 := by
        by_cases hle : l + 1 ≤ s.card
        · exact le_of_lt (mul_pos hqm (ih ha' hv' (l + 1) hle))
        · have hdegP : P.natDegree ≤ s.card := by
            refine (Polynomial.natDegree_prod_le s _).trans ?_
            calc
              ∑ j ∈ s, (Polynomial.C (a j) * Polynomial.X + Polynomial.C (b j)).natDegree
                  ≤ ∑ _j ∈ s, 1 := by
                    refine Finset.sum_le_sum fun j _ ↦ ?_
                    refine (Polynomial.natDegree_add_le _ _).trans ?_
                    simp only [Polynomial.natDegree_C, Nat.zero_le, max_eq_left]
                    exact (Polynomial.natDegree_C_mul_le _ _).trans Polynomial.natDegree_X_le
              _ = s.card := by simp
          have hzero : Polynomial.derivative^[l + 1] P = 0 :=
            Polynomial.iterate_derivative_eq_zero (lt_of_le_of_lt hdegP (by omega))
          simp [hzero]
      rw [Nat.add_sub_cancel]
      linarith

/-- All derivatives of the last Lagrange polynomial at `ξ_p = 1` of order `0 ≤ l ≤ p` are strictly
positive: `D^{(l)}_{p, p} = ℓ_p^{(l)}(1) > 0` (used in Lemma `eq:1D_diag_blocks`). -/
theorem genDiffMatrix_last_last_pos {p : ℕ} (hp : 1 ≤ p) {l : ℕ} (hl : l ≤ p) :
    0 < genDiffMatrix p l (Fin.last p) (Fin.last p) := by
  rw [genDiffMatrix_apply, lagrangePoly_def, gllRefNodes_last hp]
  have hform : Lagrange.basis Finset.univ (gllRefNodes p) (Fin.last p) =
      ∏ m ∈ Finset.univ.erase (Fin.last p),
        (Polynomial.C ((1 - gllRefNodes p m)⁻¹) * Polynomial.X +
          Polynomial.C (-gllRefNodes p m * (1 - gllRefNodes p m)⁻¹)) := by
    rw [Lagrange.basis]
    refine Finset.prod_congr rfl fun m _ ↦ ?_
    rw [Lagrange.basisDivisor, gllRefNodes_last hp]
    simp only [map_neg, map_mul, sub_eq_add_neg, mul_add]
    ring
  rw [hform]
  refine iterate_derivative_prod_linear_pos (Finset.univ.erase (Fin.last p))
    (fun m ↦ (1 - gllRefNodes p m)⁻¹) (fun m ↦ -gllRefNodes p m * (1 - gllRefNodes p m)⁻¹)
    ?_ ?_ l ?_
  · intro m hm
    have hlt : m < Fin.last p := lt_of_le_of_ne (Fin.le_last m) (Finset.mem_erase.mp hm).1
    have hlt1 : gllRefNodes p m < 1 := by
      rw [← gllRefNodes_last hp]
      exact strictMono_gllRefNodes hp hlt
    exact inv_pos.mpr (sub_pos.mpr hlt1)
  · intro m hm
    have hlt : m < Fin.last p := lt_of_le_of_ne (Fin.le_last m) (Finset.mem_erase.mp hm).1
    have hlt1 : gllRefNodes p m < 1 := by
      rw [← gllRefNodes_last hp]
      exact strictMono_gllRefNodes hp hlt
    have hne : 1 - gllRefNodes p m ≠ 0 := ne_of_gt (sub_pos.mpr hlt1)
    have h1 : (1 - gllRefNodes p m)⁻¹ * 1 + -gllRefNodes p m * (1 - gllRefNodes p m)⁻¹ = 1 := by
      field_simp [hne]
      ring
    rw [h1]
    exact zero_lt_one
  · simp [Finset.card_erase_of_mem, hl]

/-! ### Generalized telescoping, discrete integration, and SBP relations -/

/-- Generalized discrete integration / telescoping identity:
`∑_{l=0}^p ω_l D^{(α)}_{l, k} = D^{(α-1)}_{p, k} - D^{(α-1)}_{0, k}` for `p ≥ 1`, `α ≥ 1`
(`eq:telescoping_der`). -/
theorem sum_weight_mul_genDiffMatrix {p : ℕ} (hp : 1 ≤ p) {α : ℕ} (hα : 1 ≤ α)
    (k : Fin (p + 1)) :
    ∑ l : Fin (p + 1), gllRefWeights p l * genDiffMatrix p α l k =
      genDiffMatrix p (α - 1) (Fin.last p) k - genDiffMatrix p (α - 1) 0 k := by
  obtain ⟨β, rfl⟩ := Nat.exists_eq_add_of_le' hα
  simp only [Nat.add_sub_cancel]
  set q : ℝ[X] := Polynomial.derivative^[β] (lagrangePoly p k)
  have hq_deg : q.natDegree ≤ p := by
    have hle : ∀ n : ℕ, (Polynomial.derivative^[n] (lagrangePoly p k)).natDegree ≤
        (lagrangePoly p k).natDegree := by
      intro n
      induction n with
      | zero => simp
      | succ n ihn =>
        rw [Function.iterate_succ_apply']
        exact (Polynomial.natDegree_derivative_le _).trans ((Nat.sub_le _ 1).trans ihn)
    exact (hle β).trans (lagrangePoly_natDegree_le k)
  have hqd_deg : q.derivative.natDegree ≤ 2 * p - 1 := by
    have h1 : q.derivative.natDegree ≤ p - 1 :=
      (Polynomial.natDegree_derivative_le q).trans (Nat.sub_le_sub_right hq_deg 1)
    omega
  have hexact := gllRefWeights_exact hp hqd_deg
  have hftc : ∫ x in (-1 : ℝ)..1, q.derivative.eval x = q.eval 1 - q.eval (-1) :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ ↦ q.hasDerivAt x)
      ((continuous_iff_continuousAt.mpr fun x ↦
        (q.derivative.hasDerivAt x).continuousAt).intervalIntegrable _ _)
  have hlhs : ∑ l : Fin (p + 1), gllRefWeights p l * genDiffMatrix p (β + 1) l k =
      ∑ l : Fin (p + 1), gllRefWeights p l * q.derivative.eval (gllRefNodes p l) := by
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [genDiffMatrix_apply, Function.iterate_succ_apply']
  rw [hlhs, hexact, hftc, genDiffMatrix_apply, genDiffMatrix_apply, gllRefNodes_last hp,
    gllRefNodes_zero]

/-- Discrete integration identity (`α = 1`): `∑_{l=0}^p ω_l D_{l, k} = δ_{k, p} - δ_{k, 0}`
(`eq:INT`). -/
theorem sum_weight_mul_gllDiffMatrix {p : ℕ} (hp : 1 ≤ p) (k : Fin (p + 1)) :
    ∑ l : Fin (p + 1), gllRefWeights p l * gllDiffMatrix p l k =
      (if k = Fin.last p then 1 else 0) - (if k = 0 then 1 else 0) := by
  have h := sum_weight_mul_genDiffMatrix hp (le_refl 1) k
  simp only [genDiffMatrix_one, Nat.sub_self, genDiffMatrix_zero, Matrix.one_apply] at h
  rw [h]
  by_cases hkp : k = Fin.last p <;> by_cases hk0 : k = 0 <;> simp [hkp, hk0, eq_comm]

/-- Entrywise GLL summation-by-parts identity:
`ω_k D_{k, l} + ω_l D_{l, k} = δ_{k, p} δ_{l, p} - δ_{k, 0} δ_{l, 0}` (`eq:SBP`). -/
theorem gll_sbp_entry {p : ℕ} (hp : 1 ≤ p) (k l : Fin (p + 1)) :
    gllRefWeights p k * gllDiffMatrix p k l + gllRefWeights p l * gllDiffMatrix p l k =
      (if k = Fin.last p ∧ l = Fin.last p then 1 else 0) -
        (if k = 0 ∧ l = 0 then 1 else 0) := by
  have h := congrFun (congrFun (gll_sbp_identity hp) k) l
  simp only [Matrix.add_apply, Matrix.transpose_apply, stiffnessMatrix_apply] at h
  rw [h, sbpBoundaryOp_apply_of_two_le (by omega : 2 ≤ p + 1), Nat.add_sub_cancel]
  have hpne : p ≠ 0 := by omega
  by_cases hkl : k = l
  · subst hkl
    by_cases hk0 : k.val = 0
    · have hk0' : k = 0 := Fin.ext hk0
      simp [hk0', hpne]
    · by_cases hkp : k.val = p
      · have hkp' : k = Fin.last p := Fin.ext hkp
        simp [hkp', hpne]
      · have hkp' : k ≠ Fin.last p := fun heq ↦ hkp (by rw [heq]; rfl)
        have hk0' : k ≠ 0 := fun heq ↦ hk0 (by rw [heq]; rfl)
        simp [hk0, hkp, hk0', hkp']
  · have h1 : ¬ (k = Fin.last p ∧ l = Fin.last p) := fun ⟨a, b⟩ ↦ hkl (a.trans b.symm)
    have h2 : ¬ (k = 0 ∧ l = 0) := fun ⟨a, b⟩ ↦ hkl (a.trans b.symm)
    simp [hkl, h1, h2]

/-- Diagonal specialization of SBP used in Lemma `th:Mmat_condition_on_GV`:
`-(ω_k D_{k, k} - δ_{k, p}) = (δ_{k, p} + δ_{k, 0}) / 2`. -/
theorem gll_sbp_diag {p : ℕ} (hp : 1 ≤ p) (k : Fin (p + 1)) :
    -(gllRefWeights p k * gllDiffMatrix p k k - if k = Fin.last p then 1 else 0) =
      ((if k = Fin.last p then (1 : ℝ) else 0) + (if k = 0 then 1 else 0)) / 2 := by
  have h := gll_sbp_entry hp k k
  simp only [and_self] at h
  linarith

/-! ### M-matrix characterizations (Section 3.2) -/

/-- Inverse-positive characterization of nonsingular M-matrices (Section 3.2 Definition). -/
theorem isNonsingularMMatrix_iff_inverse_positive {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hZ : A.IsZMatrix) :
    A.IsNonsingularMMatrix ↔ IsUnit A ∧ A⁻¹.IsEntrywiseNonneg := by
  rw [Matrix.isNonsingularMMatrix_iff_isZMatrix_and_isUnit_and_inv_nonneg]
  exact ⟨fun ⟨_, h1, h2⟩ ↦ ⟨h1, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨hZ, h1, h2⟩⟩

/-- Semi-positive characterization of nonsingular M-matrices (Theorem `th:M-matrix2`). -/
theorem isNonsingularMMatrix_iff_semi_positive {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hZ : A.IsZMatrix) :
    A.IsNonsingularMMatrix ↔ ∃ x : ι → ℝ, (∀ i, 0 < x i) ∧ ∀ i, 0 < (A *ᵥ x) i := by
  constructor
  · exact Matrix.IsNonsingularMMatrix.exists_pos_mulVec_pos
  · rintro ⟨x, hx, hAx⟩
    have hdiag_pos : ∀ i, 0 < A i i := by
      intro i
      have hrow : (A *ᵥ x) i = A i i * x i + ∑ j ∈ Finset.univ.erase i, A i j * x j := by
        rw [Matrix.mulVec, dotProduct, ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
      have hsum_nonpos : ∑ j ∈ Finset.univ.erase i, A i j * x j ≤ 0 := by
        refine Finset.sum_nonpos fun j hj ↦ ?_
        exact mul_nonpos_of_nonpos_of_nonneg (hZ.offDiag_nonpos (Finset.mem_erase.mp hj).1.symm)
          (le_of_lt (hx j))
      have hmul_pos : 0 < A i i * x i := by linarith [hAx i]
      exact (mul_pos_iff_of_pos_right (hx i)).mp hmul_pos
    have hH : A.IsHMatrix := by
      rw [Matrix.isHMatrix_iff_exists_pos_generalizedRowDiagDom]
      refine ⟨x, hx, fun i ↦ ?_⟩
      have hrow : (A *ᵥ x) i = A i i * x i + ∑ j ∈ Finset.univ.erase i, A i j * x j := by
        rw [Matrix.mulVec, dotProduct, ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
      have habs_diag : ‖A i i‖ = A i i := by
        rw [Real.norm_eq_abs, abs_of_pos (hdiag_pos i)]
      have hsum_eq : ∑ j ∈ Finset.univ.erase i, ‖A i j‖ * x j =
          -∑ j ∈ Finset.univ.erase i, A i j * x j := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        have hle : A i j ≤ 0 := hZ.offDiag_nonpos (Finset.mem_erase.mp hj).1.symm
        rw [Real.norm_eq_abs, abs_of_nonpos hle, neg_mul]
      rw [habs_diag, hsum_eq]
      linarith [hAx i]
    have hcomp : A.comparisonMatrix = A :=
      Matrix.comparisonMatrix_eq_self_of_isZMatrix hZ (fun i ↦ le_of_lt (hdiag_pos i))
    rw [← hcomp]
    exact hH.isNonsingularMMatrix

/-- Strictly row diagonally dominant Z-matrices with positive diagonal are M-matrices
(Theorem `th:M-matrixCorr`). -/
theorem isNonsingularMMatrix_of_strictlyRowDiagDominant {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hZ : A.IsZMatrix)
    (hdom : ∀ i, ∑ j ∈ Finset.univ.erase i, |A i j| < A i i) :
    A.IsNonsingularMMatrix := by
  rw [isNonsingularMMatrix_iff_semi_positive hZ]
  refine ⟨fun _ ↦ 1, fun _ ↦ zero_lt_one, fun i ↦ ?_⟩
  have hrow : (A *ᵥ fun _ ↦ (1 : ℝ)) i = A i i + ∑ j ∈ Finset.univ.erase i, A i j := by
    rw [Matrix.mulVec, dotProduct, ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
    simp
  have hsum : ∑ j ∈ Finset.univ.erase i, A i j = -∑ j ∈ Finset.univ.erase i, |A i j| := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hle : A i j ≤ 0 := hZ.offDiag_nonpos (Finset.mem_erase.mp hj).1.symm
    rw [abs_of_nonpos hle, neg_neg]
  rw [hrow, hsum]
  linarith [hdom i]

/-! ### Kronecker product properties and multidimensional difference-matrix nilpotency -/

/-- Inverse of a Kronecker product of invertible matrices: `(A ⊗ B)⁻¹ = A⁻¹ ⊗ B⁻¹`
(`eq:prop_Kronecker_prod`). -/
theorem kronecker_inv {m n R : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    [CommRing R] {A : Matrix m m R} {B : Matrix n n R} (hA : IsUnit A) (hB : IsUnit B) :
    (A ⊗ₖ B)⁻¹ = A⁻¹ ⊗ₖ B⁻¹ := by
  refine Matrix.inv_eq_right_inv ?_
  rw [← Matrix.mul_kronecker_mul,
    Matrix.mul_nonsing_inv A ((Matrix.isUnit_iff_isUnit_det A).mp hA),
    Matrix.mul_nonsing_inv B ((Matrix.isUnit_iff_isUnit_det B).mp hB), Matrix.one_kronecker_one]

/-- Similarity / diagonalization of Kronecker products (`eq:prop_Kronecker_vap`):
if `A = R_A Ψ_A R_A⁻¹` and `B = R_B Ψ_B R_B⁻¹`, then
`A ⊗ B = (R_A ⊗ R_B) (Ψ_A ⊗ Ψ_B) (R_A ⊗ R_B)⁻¹`. -/
theorem kronecker_similarity {m n R : Type*} [Fintype m] [Fintype n] [DecidableEq m]
    [DecidableEq n] [CommRing R] {A R_A Ψ_A : Matrix m m R} {B R_B Ψ_B : Matrix n n R}
    (hRA : IsUnit R_A) (hRB : IsUnit R_B)
    (hA : A = R_A * Ψ_A * R_A⁻¹) (hB : B = R_B * Ψ_B * R_B⁻¹) :
    A ⊗ₖ B = (R_A ⊗ₖ R_B) * (Ψ_A ⊗ₖ Ψ_B) * (R_A ⊗ₖ R_B)⁻¹ := by
  rw [kronecker_inv hRA hRB, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, ← hA, ← hB]

private theorem kronecker_pow {m n R : Type*} [Fintype m] [Fintype n] [DecidableEq m]
    [DecidableEq n] [CommRing R] (A : Matrix m m R) (B : Matrix n n R) (r : ℕ) :
    (A ⊗ₖ B) ^ r = (A ^ r) ⊗ₖ (B ^ r) := by
  induction r with
  | zero => simp
  | succ r ih => rw [pow_succ, pow_succ, pow_succ, ih, Matrix.mul_kronecker_mul]

/-- Nilpotency of the 2D discrete difference matrix: `D_{2d}^{2p+1} = 0`
(`app:2D_difference_matrix`). -/
theorem diffMatrix2D_pow_eq_zero (p : ℕ) (lamX lamY : ℝ) :
    (diffMatrix2D p lamX lamY) ^ (2 * p + 1) = 0 := by
  set I : Matrix (Fin (p + 1)) (Fin (p + 1)) ℝ := 1
  set A : Matrix (Fin (p + 1) × Fin (p + 1)) (Fin (p + 1) × Fin (p + 1)) ℝ :=
    lamX • (I ⊗ₖ gllDiffMatrix p)
  set B : Matrix (Fin (p + 1) × Fin (p + 1)) (Fin (p + 1) × Fin (p + 1)) ℝ :=
    lamY • (gllDiffMatrix p ⊗ₖ I)
  have hcomm : Commute A B := by
    change A * B = B * A
    rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul,
      ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul]
    simp only [I, one_mul, mul_one, smul_smul, mul_comm]
  have hD_nil : ∀ r : ℕ, p + 1 ≤ r → (gllDiffMatrix p) ^ r = 0 := by
    intro r hr
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hr
    rw [pow_add, gllDiffMatrix_pow_succ_eq_zero, zero_mul]
  rw [diffMatrix2D_def, hcomm.add_pow]
  refine Finset.sum_eq_zero fun k hk ↦ ?_
  have hk_le : k ≤ 2 * p + 1 := Nat.le_of_lt_succ (Finset.mem_range.mp hk)
  rw [smul_pow, smul_pow, kronecker_pow, kronecker_pow]
  by_cases h1 : p + 1 ≤ k
  · rw [hD_nil k h1]
    simp
  · have h2 : p + 1 ≤ 2 * p + 1 - k := by omega
    rw [hD_nil (2 * p + 1 - k) h2]
    simp

/-- Invertibility and truncated Neumann expansion of `I - D_{2d}` (`app:2D_difference_matrix`). -/
theorem inv_one_sub_diffMatrix2D (p : ℕ) (lamX lamY : ℝ) :
    IsUnit (1 - diffMatrix2D p lamX lamY) ∧
      (1 - diffMatrix2D p lamX lamY)⁻¹ =
        ∑ k ∈ Finset.range (2 * p + 1), (diffMatrix2D p lamX lamY) ^ k := by
  have hR := one_sub_mul_geom_of_pow_eq_zero (diffMatrix2D_pow_eq_zero p lamX lamY)
  have hL := geom_mul_one_sub_of_pow_eq_zero (diffMatrix2D_pow_eq_zero p lamX lamY)
  exact ⟨⟨⟨1 - diffMatrix2D p lamX lamY,
      ∑ k ∈ Finset.range (2 * p + 1), (diffMatrix2D p lamX lamY) ^ k, hR, hL⟩, rfl⟩,
    Matrix.inv_eq_right_inv hR⟩

/-- Nilpotency of the 3D discrete difference matrix: `D_{3d}^{3p+1} = 0` (`app:3D_DGSEM_scheme`). -/
theorem diffMatrix3D_pow_eq_zero (p : ℕ) (lamX lamY lamZ : ℝ) :
    (diffMatrix3D p lamX lamY lamZ) ^ (3 * p + 1) = 0 := by
  set I : Matrix (Fin (p + 1)) (Fin (p + 1)) ℝ := 1
  set A : Matrix ((Fin (p + 1) × Fin (p + 1)) × Fin (p + 1))
      ((Fin (p + 1) × Fin (p + 1)) × Fin (p + 1)) ℝ :=
    lamX • ((I ⊗ₖ I) ⊗ₖ gllDiffMatrix p)
  set B : Matrix ((Fin (p + 1) × Fin (p + 1)) × Fin (p + 1))
      ((Fin (p + 1) × Fin (p + 1)) × Fin (p + 1)) ℝ :=
    lamY • ((I ⊗ₖ gllDiffMatrix p) ⊗ₖ I)
  set C : Matrix ((Fin (p + 1) × Fin (p + 1)) × Fin (p + 1))
      ((Fin (p + 1) × Fin (p + 1)) × Fin (p + 1)) ℝ :=
    lamZ • ((gllDiffMatrix p ⊗ₖ I) ⊗ₖ I)
  have hAB : Commute A B := by
    change A * B = B * A
    rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul,
      ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
      ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul]
    simp only [I, one_mul, mul_one, smul_smul, mul_comm]
  have hAC : Commute A C := by
    change A * C = C * A
    rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul,
      ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
      ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul]
    simp only [I, one_mul, mul_one, smul_smul, mul_comm]
  have hBC : Commute B C := by
    change B * C = C * B
    rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul,
      ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
      ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul]
    simp only [I, one_mul, mul_one, smul_smul, mul_comm]
  have hABC : Commute (A + B) C := hAC.add_left hBC
  have hD_nil : ∀ r : ℕ, p + 1 ≤ r → (gllDiffMatrix p) ^ r = 0 := by
    intro r hr
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hr
    rw [pow_add, gllDiffMatrix_pow_succ_eq_zero, zero_mul]
  rw [diffMatrix3D_def, hABC.add_pow]
  refine Finset.sum_eq_zero fun k hk ↦ ?_
  have hk_le : k ≤ 3 * p + 1 := Nat.le_of_lt_succ (Finset.mem_range.mp hk)
  by_cases hC_big : p + 1 ≤ 3 * p + 1 - k
  · rw [smul_pow, kronecker_pow, kronecker_pow, hD_nil _ hC_big]
    simp
  · have hAB_zero : (A + B) ^ k = 0 := by
      rw [hAB.add_pow]
      refine Finset.sum_eq_zero fun j hj ↦ ?_
      have hj_le : j ≤ k := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
      rw [smul_pow, smul_pow, kronecker_pow, kronecker_pow, kronecker_pow, kronecker_pow]
      by_cases hA_big : p + 1 ≤ j
      · rw [hD_nil _ hA_big]
        simp
      · have hB_big : p + 1 ≤ k - j := by omega
        rw [hD_nil _ hB_big]
        simp
    rw [hAB_zero]
    simp

end

end Papers.arxiv_2310_19521
