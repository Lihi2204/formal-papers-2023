module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rockford Sison,
   "Computing the Coefficients for Non-Periodic Highly Oscillatory Orthonormal Functions",
   arXiv:2301.07538 (v1), https://arxiv.org/abs/2301.07538. Original paper copyright (c) 2023
   Rockford Sison, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode,
   Section 5). Modifications: mathematical statements and proofs translated and formalized in
   Lean 4; no endorsement by the original author is implied.
   See README.md. -/

public import Papers.arxiv_2301_07538.Orthogonality
public import Papers.arxiv_2301_07538.DerivativeMatrix

import Mathlib.Analysis.Calculus.Deriv.Polynomial

/-!
# Orthogonal-Basis Change of Variables and Spectral Differentiation

Formalizes, in `namespace Papers.«arxiv-2301.07538»`, the scalar upper-triangular change-of-basis
matrix `oscBasisChangeMatrix` (`B`) between `legendreTrigBasis` and `oscPairedBasis`, the
conjugated orthogonal-basis derivative matrix `oscOrthDerivMatrix = B⁻¹ D B`, the normalized
orthonormal family `oscOrthonormalFun` / `oscOrthonormalBasis` and diagonal norm matrix
`oscNormDiag` (`Σ`) yielding `oscOrthonormalDerivMatrix = Σ (B⁻¹ D B) Σ⁻¹`, block
upper-triangularity and determinant preservation, and a concrete joint witness at `ω = 6π`, `N = 3`.

## Main declarations (in `namespace Papers.«arxiv-2301.07538»`)

* `leadingCoeff_legendre_pos`, `oscBasisChangeMatrix`, `oscBasisChangeMatrix_isUpperTriangular`,
  `oscBasisChangeMatrix_apply_eq_zero_of_lt`, `oscBasisChangeMatrix_diag`,
  `oscBasisChangeMatrix_diag_pos`, `det_oscBasisChangeMatrix_pos`, `isUnit_oscBasisChangeMatrix`.
* `oscOrthDerivMatrix`, `oscBasisChangeMatrix_mul_oscOrthDerivMatrix`,
  `oscDerivMatrix_mulVec_eq_iff_oscOrthDerivMatrix`, `toMatrix_oscPairedBasis_oscDerivEndo`,
  `oscOrthDerivMatrix_mulVec_repr_oscPairedBasis`, `hasDerivAt_sum_oscPairedFun`,
  `deriv_sum_oscPairedFun`, `hasDerivAt_sum_oscPairedFun_two_pi_mul_int`.
* `oscOrthonormalFun`, `continuous_oscOrthonormalFun`, `oscInner_oscPairedFun_self_pos`,
  `oscOrthonormalFun_eq_inv_sqrt_mul_oscPairedFun`, `oscOrthonormalFun_mem_oscTrigSpan`,
  `oscInner_oscOrthonormalFun`, `oscOrthonormalBasis`, `coe_oscOrthonormalBasis`,
  `orthonormal_oscOrthonormalBasis`, `oscNormDiag`, `det_oscNormDiag_pos`, `isUnit_oscNormDiag`,
  `oscOrthonormalDerivMatrix`, `toMatrix_oscOrthonormalBasis_oscDerivEndo`,
  `hasDerivAt_sum_oscOrthonormalFun`.
* `oscOrthDerivMatrix_blockTriangular`, `oscOrthDerivMatrix_apply_eq_zero_of_div_lt`,
  `det_oscOrthDerivMatrix`, `isUnit_oscOrthDerivMatrix`,
  `oscOrthDerivMatrix_six_pi_three_joint_witness`,
  `oscOrthDerivMatrix_subblock_two_zero_witness`.

## Source correspondence

Corresponds to Section 4 of Rockford Sison, "Computing the Coefficients for Non-Periodic Highly
Oscillatory Orthonormal Functions", arXiv:2301.07538v1
(`osc_int.tex`, lines 262-318):
* Change-of-basis conjugation $\mathbf{B}^{-1}\mathbf{D}\mathbf{B}$:
  `oscBasisChangeMatrix`, `oscOrthDerivMatrix`, `toMatrix_oscPairedBasis_oscDerivEndo`,
  `hasDerivAt_sum_oscPairedFun`, `oscOrthDerivMatrix_subblock_two_zero_witness`.
* Orthonormal basis spectral differentiation $\Sigma (\mathbf{B}^{-1}\mathbf{D}\mathbf{B})
  \Sigma^{-1}$ and joint specialization at $\omega = 6\pi, N = 3$:
  `oscOrthonormalBasis`, `orthonormal_oscOrthonormalBasis`, `oscOrthonormalDerivMatrix`,
  `hasDerivAt_sum_oscOrthonormalFun`, `oscOrthDerivMatrix_six_pi_three_joint_witness`.

## Formalization notes

None (the Section 4 matrix-convention counterexamples are formalized in
`Papers.«arxiv-2301.07538».DerivativeMatrix`).
-/

public section

noncomputable section

namespace Papers.arxiv_2301_07538

open Matrix Set Polynomial
open scoped Real BigOperators Polynomial

section BasisChangeAndOrthogonalDeriv

/-- Every classical real Legendre polynomial `legendre k` has strictly positive leading
coefficient. -/
theorem leadingCoeff_legendre_pos (k : ℕ) : 0 < (legendre k).leadingCoeff := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    match k with
    | 0 | 1 => simp
    | m + 2 =>
      have hsub := congr_arg (fun p : ℝ[X] ↦ p.coeff (m + 1)) (derivative_legendre_succ_two_sub m)
      simp only [coeff_sub, coeff_derivative, coeff_C_mul] at hsub
      have hlow : (legendre m).coeff (m + 1 + 1) = 0 :=
        coeff_eq_zero_of_natDegree_lt (by rw [natDegree_legendre]; omega)
      have hlead2 : (legendre (m + 2)).coeff (m + 1 + 1) = (legendre (m + 2)).leadingCoeff := by
        rw [leadingCoeff, natDegree_legendre]
      have hlead1 : (legendre (m + 1)).coeff (m + 1) = (legendre (m + 1)).leadingCoeff := by
        rw [leadingCoeff, natDegree_legendre]
      rw [hlow, zero_mul, sub_zero, hlead2, hlead1] at hsub
      have hcoeff_pos : (0 : ℝ) < (2 * (m : ℝ) + 3) * (legendre (m + 1)).leadingCoeff :=
        mul_pos (by positivity) (ih (m + 1) (by omega))
      have hden_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) + 1 := by positivity
      nlinarith

/-- The `(2(N + 1)) × (2(N + 1))` change-of-basis matrix $\mathbf{B}$ expressing `oscPairedBasis`
in `legendreTrigBasis`, so `B *ᵥ c = fVec` maps orthogonal-basis coordinates `c` to
Legendre-trigonometric coordinates `fVec`. -/
def oscBasisChangeMatrix {ω : ℝ} (hω : ω ≠ 0) (N : ℕ) :
    Matrix (Fin (2 * (N + 1))) (Fin (2 * (N + 1))) ℝ :=
  (legendreTrigBasis hω N).toMatrix (oscPairedBasis hω N)

lemma oscBasisChangeMatrix_def {ω : ℝ} (hω : ω ≠ 0) (N : ℕ) :
    oscBasisChangeMatrix hω N = (legendreTrigBasis hω N).toMatrix (oscPairedBasis hω N) := by rfl

theorem oscBasisChangeMatrix_apply {ω : ℝ} (hω : ω ≠ 0) (N : ℕ)
    (i j : Fin (2 * (N + 1))) :
    oscBasisChangeMatrix hω N i j =
      (legendreTrigBasis hω N).repr (oscPairedBasis hω N j) i := by rfl

/-- Coordinate transformation property of `oscBasisChangeMatrix`: multiplying the
`oscPairedBasis`-coordinate vector of `f` by `oscBasisChangeMatrix hω N` yields its
`legendreTrigBasis`-coordinate vector. -/
theorem oscBasisChangeMatrix_mulVec_repr {ω : ℝ} (hω : ω ≠ 0) (N : ℕ)
    (f : oscTrigSpan ω N) :
    oscBasisChangeMatrix hω N *ᵥ (oscPairedBasis hω N).repr f =
      (legendreTrigBasis hω N).repr f :=
  Module.Basis.toMatrix_mulVec_repr (oscPairedBasis hω N) (legendreTrigBasis hω N) f

/-- Explicit inverse of `oscBasisChangeMatrix hω N` as the reverse change-of-basis matrix. -/
theorem oscBasisChangeMatrix_inv {ω : ℝ} (hω : ω ≠ 0) (N : ℕ) :
    (oscBasisChangeMatrix hω N)⁻¹ =
      (oscPairedBasis hω N).toMatrix (legendreTrigBasis hω N) :=
  Matrix.inv_eq_right_inv
    (Module.Basis.toMatrix_mul_toMatrix_flip (legendreTrigBasis hω N) (oscPairedBasis hω N))

private lemma exists_legendre_expansion_monic {N k : ℕ} (hk : k ≤ N) {P : ℝ[X]}
    (hmon : P.Monic) (hdeg : P.natDegree = k) :
    ∃ a : Fin (N + 1) → ℝ,
      P = ∑ r : Fin (N + 1), C (a r) * legendre r.val ∧
        a ⟨k, by omega⟩ = ((legendre k).leadingCoeff)⁻¹ ∧
        ∀ r : Fin (N + 1), k < r.val → a r = 0 := by
  let α : ℝ := ((legendre k).leadingCoeff)⁻¹
  let R : ℝ[X] := P - C α * legendre k
  have hR_deg : R.degree < (k : WithBot ℕ) := by
    by_cases hR0 : R = 0
    · simp [hR0]
    · rw [degree_eq_natDegree hR0, Nat.cast_lt]
      refine lt_of_le_of_ne ((natDegree_sub_le _ _).trans (max_le hdeg.le
        ((natDegree_C_mul_le _ _).trans (natDegree_legendre k).le))) fun heq ↦ ?_
      apply leadingCoeff_ne_zero.mpr hR0
      rw [leadingCoeff, heq]
      simp only [R, coeff_sub, coeff_C_mul]
      have hPk : P.coeff k = 1 := by rw [← hdeg, coeff_natDegree]; exact hmon.leadingCoeff
      have hLk : (legendre k).coeff k = (legendre k).leadingCoeff := by
        rw [leadingCoeff, natDegree_legendre]
      rw [hPk, hLk]
      exact sub_eq_zero.mpr (inv_mul_cancel₀ (leadingCoeff_legendre_pos k).ne').symm
  obtain ⟨c, hc⟩ := exists_eq_sum_legendre hR_deg
  let aNat : ℕ → ℝ := fun r ↦ if r < k then c r else if r = k then α else 0
  let a : Fin (N + 1) → ℝ := fun r ↦ aNat r.val
  refine ⟨a, ?_, by simp [a, aNat, α], fun r hr ↦ by simp [a, aNat, not_lt_of_gt hr, hr.ne']⟩
  have hsum : ∑ r : Fin (N + 1), C (a r) * legendre r.val =
      (∑ r ∈ Finset.range k, C (c r) * legendre r) + C α * legendre k := by
    rw [Fin.sum_univ_eq_sum_range (fun n ↦ C (aNat n) * legendre n) (N + 1)]
    have hsplit : Finset.range (N + 1) = Finset.range k ∪ insert k (Finset.Ioc k N) := by
      ext r
      simp only [Finset.mem_range, Finset.mem_union, Finset.mem_insert, Finset.mem_Ioc]; omega
    rw [hsplit, Finset.sum_union (by
      rw [Finset.disjoint_left]; intro r hr; simp only [Finset.mem_range] at hr
      simp only [Finset.mem_insert, Finset.mem_Ioc]; omega), Finset.sum_insert (by simp)]
    have h1 : ∑ r ∈ Finset.range k, C (aNat r) * legendre r =
        ∑ r ∈ Finset.range k, C (c r) * legendre r :=
      Finset.sum_congr rfl fun r hr ↦ by simp [aNat, Finset.mem_range.mp hr]
    have h2 : ∑ r ∈ Finset.Ioc k N, C (aNat r) * legendre r = 0 :=
      Finset.sum_eq_zero fun r hr ↦ by
        have hr' := (Finset.mem_Ioc.mp hr).1; simp [aNat, not_lt_of_gt hr', hr'.ne']
    rw [h1, h2, add_zero]; simp [aNat]
  rw [hsum, ← hc]; dsimp [R]; abel

private lemma exists_legendre_expansion_lt {N k : ℕ} (hk : k ≤ N) {Q : ℝ[X]}
    (hdeg : Q.degree < (k : WithBot ℕ)) :
    ∃ b : Fin (N + 1) → ℝ,
      Q = ∑ r : Fin (N + 1), C (b r) * legendre r.val ∧
        ∀ r : Fin (N + 1), k ≤ r.val → b r = 0 := by
  obtain ⟨d, hd⟩ := exists_eq_sum_legendre hdeg
  let bNat : ℕ → ℝ := fun r ↦ if r < k then d r else 0
  let b : Fin (N + 1) → ℝ := fun r ↦ bNat r.val
  refine ⟨b, ?_, fun r hr ↦ by simp [b, bNat, not_lt_of_ge hr]⟩
  rw [Fin.sum_univ_eq_sum_range (fun n ↦ C (bNat n) * legendre n) (N + 1), hd,
    ← Finset.sum_subset (Finset.range_mono (by omega : k ≤ N + 1))]
  · exact Finset.sum_congr rfl fun r hr ↦ by simp [bNat, Finset.mem_range.mp hr]
  · intro r _ hrk
    have hge : k ≤ r := not_lt.mp (by simpa using hrk)
    simp [bNat, not_lt_of_ge hge]

private lemma repr_legendreTrigBasis_of_poly_sum {ω : ℝ} (hω : ω ≠ 0) (N : ℕ)
    (f : oscTrigSpan ω N) (a b : Fin (N + 1) → ℝ)
    (hf : (f : ℝ → ℝ) = oscPolyTrig ω (∑ r : Fin (N + 1), C (a r) * legendre r.val)
      (∑ r : Fin (N + 1), C (b r) * legendre r.val)) :
    (∀ r : Fin (N + 1),
        (legendreTrigBasis hω N).repr f ⟨2 * r.val, by omega⟩ = a r) ∧
      (∀ r : Fin (N + 1),
        (legendreTrigBasis hω N).repr f ⟨2 * r.val + 1, by omega⟩ = b r) := by
  have heval : ∀ x ∈ Icc (-1 : ℝ) 1, (f : ℝ → ℝ) x =
      ∑ r : Fin (N + 1),
        (a r * (legendre r.val).eval x * Real.cos (ω * x) +
          b r * (legendre r.val).eval x * Real.sin (ω * x)) := fun x _ ↦ by
    rw [hf, oscPolyTrig_apply, eval_finsetSum, eval_finsetSum]
    simp only [eval_mul, eval_C, Finset.sum_mul, ← Finset.sum_add_distrib]
  obtain ⟨ha, hb⟩ := legendre_trig_coeff_unique_aux hω N f heval
  exact ⟨fun r ↦ (ha r).symm, fun r ↦ (hb r).symm⟩

private lemma oscBasisChangeMatrix_col_structure {ω : ℝ} (hω : ω ≠ 0) (N : ℕ)
    (j : Fin (2 * (N + 1))) :
    oscBasisChangeMatrix hω N j j = ((legendre (j.val / 2)).leadingCoeff)⁻¹ ∧
      ∀ i : Fin (2 * (N + 1)), j < i → oscBasisChangeMatrix hω N i j = 0 := by
  rcases Nat.even_or_odd' j.val with ⟨k, hk | hk⟩
  · have hkN : k ≤ N := by omega
    obtain ⟨a, ha_eq, ha_diag, ha_zero⟩ := exists_legendre_expansion_monic hkN
      (oscPolyPA_monic ω k) (natDegree_oscPolyPA ω k)
    obtain ⟨b, hb_eq, hb_zero⟩ := exists_legendre_expansion_lt hkN (degree_oscPolyPB_lt ω k)
    have hf : (oscPairedBasis hω N j : ℝ → ℝ) =
        oscPolyTrig ω (∑ r : Fin (N + 1), C (a r) * legendre r.val)
          (∑ r : Fin (N + 1), C (b r) * legendre r.val) := by
      rw [coe_oscPairedBasis, hk, show oscPairedFun ω (2 * k) = oscBasisP ω k by ext x; simp,
        oscBasisP_eq_oscPolyTrig, ← ha_eq, ← hb_eq]
    obtain ⟨hcos, hsin⟩ := repr_legendreTrigBasis_of_poly_sum hω N (oscPairedBasis hω N j) a b hf
    refine ⟨?_, fun i hij ↦ ?_⟩
    · rw [oscBasisChangeMatrix_apply]
      conv_lhs => arg 2; rw [show j = ⟨2 * k, by omega⟩ from Fin.ext hk]
      rw [hk, Nat.mul_div_right _ (by norm_num : 0 < 2)]
      exact (hcos ⟨k, by omega⟩).trans ha_diag
    · rw [oscBasisChangeMatrix_apply]
      have hij_val : 2 * k < i.val := by rw [← hk]; exact Fin.lt_def.mp hij
      have hi_lt := i.isLt
      rcases Nat.even_or_odd' i.val with ⟨r, hr | hr⟩
      · rw [show i = ⟨2 * r, by omega⟩ from Fin.ext hr, hcos ⟨r, by omega⟩]
        exact ha_zero ⟨r, by omega⟩ (by dsimp; omega)
      · rw [show i = ⟨2 * r + 1, by omega⟩ from Fin.ext hr, hsin ⟨r, by omega⟩]
        exact hb_zero ⟨r, by omega⟩ (by dsimp; omega)
  · have hkN : k ≤ N := by omega
    obtain ⟨a, ha_eq, ha_zero⟩ := exists_legendre_expansion_lt hkN (degree_oscPolyQD_lt ω k)
    obtain ⟨b, hb_eq, hb_diag, hb_zero⟩ := exists_legendre_expansion_monic hkN
      (oscPolyQC_monic ω k) (natDegree_oscPolyQC ω k)
    have hf : (oscPairedBasis hω N j : ℝ → ℝ) =
        oscPolyTrig ω (∑ r : Fin (N + 1), C (a r) * legendre r.val)
          (∑ r : Fin (N + 1), C (b r) * legendre r.val) := by
      rw [coe_oscPairedBasis, hk, show oscPairedFun ω (2 * k + 1) = oscBasisQ ω k by ext x; simp,
        oscBasisQ_eq_oscPolyTrig, ← ha_eq, ← hb_eq]
    obtain ⟨hcos, hsin⟩ := repr_legendreTrigBasis_of_poly_sum hω N (oscPairedBasis hω N j) a b hf
    refine ⟨?_, fun i hij ↦ ?_⟩
    · rw [oscBasisChangeMatrix_apply]
      conv_lhs => arg 2; rw [show j = ⟨2 * k + 1, by omega⟩ from Fin.ext hk]
      rw [hk, show (2 * k + 1) / 2 = k by omega]
      exact (hsin ⟨k, by omega⟩).trans hb_diag
    · rw [oscBasisChangeMatrix_apply]
      have hij_val : 2 * k + 1 < i.val := by rw [← hk]; exact Fin.lt_def.mp hij
      have hi_lt := i.isLt
      rcases Nat.even_or_odd' i.val with ⟨r, hr | hr⟩
      · rw [show i = ⟨2 * r, by omega⟩ from Fin.ext hr, hcos ⟨r, by omega⟩]
        exact ha_zero ⟨r, by omega⟩ (by dsimp; omega)
      · rw [show i = ⟨2 * r + 1, by omega⟩ from Fin.ext hr, hsin ⟨r, by omega⟩]
        exact hb_zero ⟨r, by omega⟩ (by dsimp; omega)

/-- `oscBasisChangeMatrix hω N` is scalar upper-triangular (`j < i → B i j = 0`). -/
theorem oscBasisChangeMatrix_isUpperTriangular {ω : ℝ} (hω : ω ≠ 0) (N : ℕ) :
    (oscBasisChangeMatrix hω N).IsUpperTriangular :=
  fun i j hij ↦ (oscBasisChangeMatrix_col_structure hω N j).2 i hij

/-- Subdiagonal entries of `oscBasisChangeMatrix hω N` vanish (`j < i → B i j = 0`). -/
theorem oscBasisChangeMatrix_apply_eq_zero_of_lt {ω : ℝ} (hω : ω ≠ 0) (N : ℕ)
    {i j : Fin (2 * (N + 1))} (hij : j < i) :
    oscBasisChangeMatrix hω N i j = 0 :=
  oscBasisChangeMatrix_isUpperTriangular hω N hij

/-- Diagonal entries of `oscBasisChangeMatrix hω N`:
`B i i = ((legendre (i.val / 2)).leadingCoeff)⁻¹`. -/
theorem oscBasisChangeMatrix_diag {ω : ℝ} (hω : ω ≠ 0) (N : ℕ) (i : Fin (2 * (N + 1))) :
    oscBasisChangeMatrix hω N i i = ((legendre (i.val / 2)).leadingCoeff)⁻¹ :=
  (oscBasisChangeMatrix_col_structure hω N i).1

/-- Every diagonal entry of `oscBasisChangeMatrix hω N` is strictly positive. -/
theorem oscBasisChangeMatrix_diag_pos {ω : ℝ} (hω : ω ≠ 0) (N : ℕ) (i : Fin (2 * (N + 1))) :
    0 < oscBasisChangeMatrix hω N i i := by
  rw [oscBasisChangeMatrix_diag]; exact inv_pos.mpr (leadingCoeff_legendre_pos _)

/-- Strict positivity of the determinant of `oscBasisChangeMatrix hω N`. -/
theorem det_oscBasisChangeMatrix_pos {ω : ℝ} (hω : ω ≠ 0) (N : ℕ) :
    0 < (oscBasisChangeMatrix hω N).det := by
  rw [Matrix.det_of_isUpperTriangular (oscBasisChangeMatrix_isUpperTriangular hω N)]
  exact Finset.prod_pos fun i _ ↦ oscBasisChangeMatrix_diag_pos hω N i

/-- `oscBasisChangeMatrix hω N` is invertible (`IsUnit`) for every nonzero frequency `ω ≠ 0`. -/
theorem isUnit_oscBasisChangeMatrix {ω : ℝ} (hω : ω ≠ 0) (N : ℕ) :
    IsUnit (oscBasisChangeMatrix hω N) := by
  rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
  exact (det_oscBasisChangeMatrix_pos hω N).ne'

/-- The derivative matrix $\mathbf{B}^{-1}\mathbf{D}\mathbf{B}$ in the paired recurrence basis
`oscPairedBasis hω N`. -/
def oscOrthDerivMatrix {ω : ℝ} (hω : ω ≠ 0) (N : ℕ) :
    Matrix (Fin (2 * (N + 1))) (Fin (2 * (N + 1))) ℝ :=
  (oscBasisChangeMatrix hω N)⁻¹ * oscDerivMatrix ω N * oscBasisChangeMatrix hω N

lemma oscOrthDerivMatrix_def {ω : ℝ} (hω : ω ≠ 0) (N : ℕ) :
    oscOrthDerivMatrix hω N =
      (oscBasisChangeMatrix hω N)⁻¹ * oscDerivMatrix ω N * oscBasisChangeMatrix hω N := by rfl

/-- Intertwining identity $\mathbf{B} (\mathbf{B}^{-1}\mathbf{D}\mathbf{B}) = \mathbf{D}\mathbf{B}$.
-/
theorem oscBasisChangeMatrix_mul_oscOrthDerivMatrix {ω : ℝ} (hω : ω ≠ 0) (N : ℕ) :
    oscBasisChangeMatrix hω N * oscOrthDerivMatrix hω N =
      oscDerivMatrix ω N * oscBasisChangeMatrix hω N := by
  have hdet : IsUnit (oscBasisChangeMatrix hω N).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_oscBasisChangeMatrix hω N)
  rw [oscOrthDerivMatrix_def, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
    Matrix.mul_nonsing_inv _ hdet, Matrix.one_mul]

/-- Coordinate equivalence between Legendre-trigonometric differentiation $\mathbf{D}\vec{f} =
\vec{g}$ and orthogonal-basis differentiation
$(\mathbf{B}^{-1}\mathbf{D}\mathbf{B})(\mathbf{B}^{-1}\vec{f}) = \mathbf{B}^{-1}\vec{g}$. -/
theorem oscDerivMatrix_mulVec_eq_iff_oscOrthDerivMatrix {ω : ℝ} (hω : ω ≠ 0) (N : ℕ)
    (fVec gVec : Fin (2 * (N + 1)) → ℝ) :
    oscDerivMatrix ω N *ᵥ fVec = gVec ↔
      oscOrthDerivMatrix hω N *ᵥ ((oscBasisChangeMatrix hω N)⁻¹ *ᵥ fVec) =
        (oscBasisChangeMatrix hω N)⁻¹ *ᵥ gVec := by
  have hdet : IsUnit (oscBasisChangeMatrix hω N).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_oscBasisChangeMatrix hω N)
  constructor
  · intro hfg
    rw [oscOrthDerivMatrix_def, Matrix.mulVec_mulVec, Matrix.mul_assoc,
      Matrix.mul_nonsing_inv _ hdet, Matrix.mul_one, ← Matrix.mulVec_mulVec, hfg]
  · intro hfg
    have hmul := congr_arg (oscBasisChangeMatrix hω N *ᵥ ·) hfg
    rw [Matrix.mulVec_mulVec, oscBasisChangeMatrix_mul_oscOrthDerivMatrix,
      Matrix.mulVec_mulVec, Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hdet, Matrix.mul_one,
      Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet, Matrix.one_mulVec] at hmul
    exact hmul

/-- The matrix of `oscDerivEndo ω N` in `oscPairedBasis hω N` equals
`oscOrthDerivMatrix hω N = B⁻¹ * D * B`. -/
theorem toMatrix_oscPairedBasis_oscDerivEndo {ω : ℝ} (hω : ω ≠ 0) (N : ℕ) :
    LinearMap.toMatrix (oscPairedBasis hω N) (oscPairedBasis hω N) (oscDerivEndo ω N) =
      oscOrthDerivMatrix hω N := by
  rw [oscOrthDerivMatrix_def, oscBasisChangeMatrix_inv, oscBasisChangeMatrix_def,
    ← toMatrix_legendreTrigBasis_oscDerivEndo hω N,
    basis_toMatrix_mul_linearMap_toMatrix_mul_basis_toMatrix]

/-- Coordinate action of `oscDerivEndo ω N` in `oscPairedBasis hω N`: multiplying the
`oscPairedBasis`-coordinate vector of `f` by `oscOrthDerivMatrix hω N` yields the coordinate vector
of `oscDerivEndo ω N f`. -/
theorem oscOrthDerivMatrix_mulVec_repr_oscPairedBasis {ω : ℝ} (hω : ω ≠ 0) (N : ℕ)
    (f : oscTrigSpan ω N) :
    oscOrthDerivMatrix hω N *ᵥ (oscPairedBasis hω N).repr f =
      (oscPairedBasis hω N).repr (oscDerivEndo ω N f) := by
  rw [← toMatrix_oscPairedBasis_oscDerivEndo hω N]
  exact LinearMap.toMatrix_mulVec_repr (oscPairedBasis hω N) (oscPairedBasis hω N)
    (oscDerivEndo ω N) f

/-- Pointwise differentiation theorem in the paired recurrence basis `{p_0, q_0, ..., p_N, q_N}`
(`HasDerivAt` form) for any nonzero frequency `ω ≠ 0` and coordinate vector `c`. -/
theorem hasDerivAt_sum_oscPairedFun {ω : ℝ} (hω : ω ≠ 0) (N : ℕ)
    (c : Fin (2 * (N + 1)) → ℝ) (x : ℝ) :
    HasDerivAt (fun t ↦ ∑ i : Fin (2 * (N + 1)), c i * oscPairedFun ω i.val t)
      (∑ i : Fin (2 * (N + 1)), (oscOrthDerivMatrix hω N *ᵥ c) i * oscPairedFun ω i.val x) x := by
  have hb := hasDerivAt_sum_basis_oscTrigSpan (oscPairedBasis hω N) c x
  simpa only [coe_oscPairedBasis, toMatrix_oscPairedBasis_oscDerivEndo] using hb

/-- Pointwise differentiation theorem in the paired recurrence basis (`deriv` form). -/
theorem deriv_sum_oscPairedFun {ω : ℝ} (hω : ω ≠ 0) (N : ℕ)
    (c : Fin (2 * (N + 1)) → ℝ) (x : ℝ) :
    deriv (fun t ↦ ∑ i : Fin (2 * (N + 1)), c i * oscPairedFun ω i.val t) x =
      ∑ i : Fin (2 * (N + 1)), (oscOrthDerivMatrix hω N *ᵥ c) i * oscPairedFun ω i.val x :=
  (hasDerivAt_sum_oscPairedFun hω N c x).deriv

/-- Specialization of paired-basis spectral differentiation to resonant frequencies
$\omega = 2\pi m$ (`m : ℤ`, `m ≠ 0`), where `oscPairedBasis` is simultaneously `oscInner`-orthogonal
on `[-1, 1]`. -/
theorem hasDerivAt_sum_oscPairedFun_two_pi_mul_int {m : ℤ} (hm : m ≠ 0) (N : ℕ)
    (c : Fin (2 * (N + 1)) → ℝ) (x : ℝ) :
    let ω : ℝ := 2 * π * (m : ℝ)
    have hω : ω ≠ 0 := mul_ne_zero (by positivity) (Int.cast_ne_zero.mpr hm)
    (∀ ⦃i j : Fin (2 * (N + 1))⦄, i ≠ j →
        oscInner (oscPairedBasis hω N i : ℝ → ℝ) (oscPairedBasis hω N j : ℝ → ℝ) = 0) ∧
      HasDerivAt (fun t ↦ ∑ i : Fin (2 * (N + 1)), c i * oscPairedFun ω i.val t)
        (∑ i : Fin (2 * (N + 1)), (oscOrthDerivMatrix hω N *ᵥ c) i * oscPairedFun ω i.val x) x :=
  ⟨fun _ _ hij ↦ oscInner_oscPairedBasis_eq_zero_of_two_pi_mul_int hm N hij,
    hasDerivAt_sum_oscPairedFun _ N c x⟩

/-- Interleaved normalized orthonormal sequence: `oscOrthonormalP ω (i/2)` at `2k` and
`oscOrthonormalQ ω (i/2)` at `2k + 1`. -/
def oscOrthonormalFun (ω : ℝ) (i : ℕ) (x : ℝ) : ℝ :=
  if i % 2 = 0 then oscOrthonormalP ω (i / 2) x else oscOrthonormalQ ω (i / 2) x

lemma oscOrthonormalFun_def (ω : ℝ) (i : ℕ) :
    oscOrthonormalFun ω i = fun x ↦
      if i % 2 = 0 then oscOrthonormalP ω (i / 2) x else oscOrthonormalQ ω (i / 2) x := by rfl

@[simp, grind =]
theorem oscOrthonormalFun_two_mul (ω : ℝ) (k : ℕ) (x : ℝ) :
    oscOrthonormalFun ω (2 * k) x = oscOrthonormalP ω k x := by simp [oscOrthonormalFun]

@[simp, grind =]
theorem oscOrthonormalFun_two_mul_add_one (ω : ℝ) (k : ℕ) (x : ℝ) :
    oscOrthonormalFun ω (2 * k + 1) x = oscOrthonormalQ ω k x := by
  simp [oscOrthonormalFun, Nat.mul_add_mod_self_left, show (2 * k + 1) / 2 = k by omega]

/-- Strict positivity of `oscInner (oscPairedFun ω i) (oscPairedFun ω i)` for `ω ≠ 0`. -/
theorem oscInner_oscPairedFun_self_pos {ω : ℝ} (hω : ω ≠ 0) (i : ℕ) :
    0 < oscInner (oscPairedFun ω i) (oscPairedFun ω i) := by
  rcases Nat.even_or_odd' i with ⟨k, rfl | rfl⟩
  · rw [show oscPairedFun ω (2 * k) = oscBasisP ω k by ext x; simp]
    exact oscInner_oscBasisP_self_pos hω k
  · rw [show oscPairedFun ω (2 * k + 1) = oscBasisQ ω k by ext x; simp]
    exact oscInner_oscBasisQ_self_pos hω k

/-- Pointwise relation between `oscOrthonormalFun` and `oscPairedFun`. -/
theorem oscOrthonormalFun_eq_inv_sqrt_mul_oscPairedFun (ω : ℝ) (i : ℕ) (x : ℝ) :
    oscOrthonormalFun ω i x =
      (Real.sqrt (oscInner (oscPairedFun ω i) (oscPairedFun ω i)))⁻¹ * oscPairedFun ω i x := by
  rcases Nat.even_or_odd' i with ⟨k, rfl | rfl⟩
  · rw [oscOrthonormalFun_two_mul, oscOrthonormalP_apply,
      show oscPairedFun ω (2 * k) = oscBasisP ω k by ext t; simp, div_eq_inv_mul]
  · rw [oscOrthonormalFun_two_mul_add_one, oscOrthonormalQ_apply,
      show oscPairedFun ω (2 * k + 1) = oscBasisQ ω k by ext t; simp, div_eq_inv_mul]

/-- Membership of `oscOrthonormalFun ω i` (`i < 2 * (N + 1)`) in `oscTrigSpan ω N`. -/
theorem oscOrthonormalFun_mem_oscTrigSpan (ω : ℝ) {N i : ℕ} (hi : i < 2 * (N + 1)) :
    oscOrthonormalFun ω i ∈ oscTrigSpan ω N := by
  rw [show oscOrthonormalFun ω i =
      (Real.sqrt (oscInner (oscPairedFun ω i) (oscPairedFun ω i)))⁻¹ • oscPairedFun ω i from
    funext (oscOrthonormalFun_eq_inv_sqrt_mul_oscPairedFun ω i)]
  exact Submodule.smul_mem _ _ (oscPairedFun_mem_oscTrigSpan ω hi)

/-- Orthonormality of `oscOrthonormalFun ω` on `[-1, 1]` whenever `ω ≠ 0` and `Real.sin ω = 0`. -/
theorem oscInner_oscOrthonormalFun {ω : ℝ} (hω : ω ≠ 0) (hsin : Real.sin ω = 0) (i j : ℕ) :
    oscInner (oscOrthonormalFun ω i) (oscOrthonormalFun ω j) = if i = j then 1 else 0 := by
  rcases Nat.even_or_odd' i with ⟨r, rfl | rfl⟩ <;>
    rcases Nat.even_or_odd' j with ⟨s, rfl | rfl⟩
  · rw [show oscOrthonormalFun ω (2 * r) = oscOrthonormalP ω r by ext x; simp,
      show oscOrthonormalFun ω (2 * s) = oscOrthonormalP ω s by ext x; simp,
      oscInner_oscOrthonormalP hω hsin]
    split_ifs with h1 h2 <;> [rfl; omega; omega; rfl]
  · rw [show oscOrthonormalFun ω (2 * r) = oscOrthonormalP ω r by ext x; simp,
      show oscOrthonormalFun ω (2 * s + 1) = oscOrthonormalQ ω s by ext x; simp,
      oscInner_oscOrthonormalP_oscOrthonormalQ hω hsin]
    simp [show ¬ (2 * r = 2 * s + 1) by omega]
  · rw [show oscOrthonormalFun ω (2 * r + 1) = oscOrthonormalQ ω r by ext x; simp,
      show oscOrthonormalFun ω (2 * s) = oscOrthonormalP ω s by ext x; simp,
      oscInner_comm, oscInner_oscOrthonormalP_oscOrthonormalQ hω hsin]
    simp [show ¬ (2 * r + 1 = 2 * s) by omega]
  · rw [show oscOrthonormalFun ω (2 * r + 1) = oscOrthonormalQ ω r by ext x; simp,
      show oscOrthonormalFun ω (2 * s + 1) = oscOrthonormalQ ω s by ext x; simp,
      oscInner_oscOrthonormalQ hω hsin]
    split_ifs with h1 h2 <;> [rfl; omega; omega; rfl]

/-- Explicit `Module.Basis` of `oscTrigSpan ω N` formed by the normalized functions
`{oscOrthonormalP ω k, oscOrthonormalQ ω k}_{k=0}^N` (`ω ≠ 0`), obtained by scaling
`oscPairedBasis hω N` by inverse $L^2([-1, 1])$ norms. -/
def oscOrthonormalBasis {ω : ℝ} (hω : ω ≠ 0) (N : ℕ) :
    Module.Basis (Fin (2 * (N + 1))) ℝ (oscTrigSpan ω N) :=
  (oscPairedBasis hω N).unitsSMul fun i ↦
    Units.mk0 (Real.sqrt (oscInner (oscPairedFun ω i.val) (oscPairedFun ω i.val)))⁻¹
      (inv_ne_zero (Real.sqrt_pos.mpr (oscInner_oscPairedFun_self_pos hω i.val)).ne')

@[simp]
theorem coe_oscOrthonormalBasis {ω : ℝ} (hω : ω ≠ 0) (N : ℕ) (i : Fin (2 * (N + 1))) :
    (oscOrthonormalBasis hω N i : ℝ → ℝ) = oscOrthonormalFun ω i.val := by
  ext x
  simp [oscOrthonormalBasis, Module.Basis.unitsSMul_apply, Units.smul_def, SetLike.val_smul,
    oscOrthonormalFun_eq_inv_sqrt_mul_oscPairedFun]

/-- Diagonal norm matrix $\Sigma = \mathrm{diag}(\|p_0\|, \|q_0\|, \dots, \|p_N\|, \|q_N\|)$
relating `oscPairedBasis` and `oscOrthonormalBasis`. -/
def oscNormDiag (ω : ℝ) (N : ℕ) :
    Matrix (Fin (2 * (N + 1))) (Fin (2 * (N + 1))) ℝ :=
  Matrix.diagonal fun i ↦ Real.sqrt (oscInner (oscPairedFun ω i.val) (oscPairedFun ω i.val))

lemma oscNormDiag_def (ω : ℝ) (N : ℕ) :
    oscNormDiag ω N =
      Matrix.diagonal fun i ↦ Real.sqrt (oscInner (oscPairedFun ω i.val) (oscPairedFun ω i.val)) :=
  by rfl

/-- Strict positivity of `(oscNormDiag ω N).det` for `ω ≠ 0`. -/
theorem det_oscNormDiag_pos {ω : ℝ} (hω : ω ≠ 0) (N : ℕ) :
    0 < (oscNormDiag ω N).det := by
  rw [oscNormDiag_def, Matrix.det_diagonal]
  exact Finset.prod_pos fun i _ ↦ Real.sqrt_pos.mpr (oscInner_oscPairedFun_self_pos hω i.val)

/-- `oscNormDiag ω N` is invertible (`IsUnit`) for `ω ≠ 0`. -/
theorem isUnit_oscNormDiag {ω : ℝ} (hω : ω ≠ 0) (N : ℕ) :
    IsUnit (oscNormDiag ω N) := by
  rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]; exact (det_oscNormDiag_pos hω N).ne'

/-- Derivative matrix $\Sigma (\mathbf{B}^{-1}\mathbf{D}\mathbf{B}) \Sigma^{-1}$ in the normalized
orthonormal basis `oscOrthonormalBasis hω N`. -/
def oscOrthonormalDerivMatrix {ω : ℝ} (hω : ω ≠ 0) (N : ℕ) :
    Matrix (Fin (2 * (N + 1))) (Fin (2 * (N + 1))) ℝ :=
  oscNormDiag ω N * oscOrthDerivMatrix hω N * (oscNormDiag ω N)⁻¹

lemma oscOrthonormalDerivMatrix_def {ω : ℝ} (hω : ω ≠ 0) (N : ℕ) :
    oscOrthonormalDerivMatrix hω N =
      oscNormDiag ω N * oscOrthDerivMatrix hω N * (oscNormDiag ω N)⁻¹ := by rfl

private lemma toMatrix_oscPairedBasis_oscOrthonormalBasis {ω : ℝ} (hω : ω ≠ 0) (N : ℕ) :
    (oscPairedBasis hω N).toMatrix (oscOrthonormalBasis hω N) = (oscNormDiag ω N)⁻¹ ∧
      (oscOrthonormalBasis hω N).toMatrix (oscPairedBasis hω N) = oscNormDiag ω N := by
  have hinv : (oscPairedBasis hω N).toMatrix (oscOrthonormalBasis hω N) =
      Matrix.diagonal fun i : Fin (2 * (N + 1)) ↦
        (Real.sqrt (oscInner (oscPairedFun ω i.val) (oscPairedFun ω i.val)))⁻¹ := by
    ext i j
    rw [Module.Basis.toMatrix_apply, oscOrthonormalBasis, Module.Basis.unitsSMul_apply,
      Units.smul_def, map_smul, Module.Basis.repr_self, Finsupp.smul_single, smul_eq_mul,
      mul_one, Finsupp.single_apply, Matrix.diagonal_apply]
    rcases eq_or_ne j i with rfl | hji
    · simp
    · simp [hji, hji.symm]
  have hmul : oscNormDiag ω N *
      (Matrix.diagonal fun i : Fin (2 * (N + 1)) ↦
        (Real.sqrt (oscInner (oscPairedFun ω i.val) (oscPairedFun ω i.val)))⁻¹) = 1 := by
    rw [oscNormDiag_def, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    congr 1; ext i
    exact mul_inv_cancel₀ (Real.sqrt_pos.mpr (oscInner_oscPairedFun_self_pos hω i.val)).ne'
  have h1 : (oscPairedBasis hω N).toMatrix (oscOrthonormalBasis hω N) = (oscNormDiag ω N)⁻¹ := by
    rw [hinv, Matrix.inv_eq_right_inv hmul]
  refine ⟨h1, ?_⟩
  have hflip := Module.Basis.toMatrix_mul_toMatrix_flip
    (oscOrthonormalBasis hω N) (oscPairedBasis hω N)
  rw [hinv] at hflip
  exact (Matrix.inv_eq_left_inv hflip).symm.trans (Matrix.inv_eq_left_inv hmul)

/-- The matrix of `oscDerivEndo ω N` in `oscOrthonormalBasis hω N` equals
`oscOrthonormalDerivMatrix hω N`. -/
theorem toMatrix_oscOrthonormalBasis_oscDerivEndo {ω : ℝ} (hω : ω ≠ 0) (N : ℕ) :
    LinearMap.toMatrix (oscOrthonormalBasis hω N) (oscOrthonormalBasis hω N) (oscDerivEndo ω N) =
      oscOrthonormalDerivMatrix hω N := by
  obtain ⟨hinv, hfwd⟩ := toMatrix_oscPairedBasis_oscOrthonormalBasis hω N
  rw [oscOrthonormalDerivMatrix_def, ← hinv, ← hfwd, ← toMatrix_oscPairedBasis_oscDerivEndo hω N,
    basis_toMatrix_mul_linearMap_toMatrix_mul_basis_toMatrix]

/-- Pointwise differentiation theorem in the normalized orthonormal family
`{oscOrthonormalP, oscOrthonormalQ}` (`HasDerivAt` form). -/
theorem hasDerivAt_sum_oscOrthonormalFun {ω : ℝ} (hω : ω ≠ 0) (N : ℕ)
    (c : Fin (2 * (N + 1)) → ℝ) (x : ℝ) :
    HasDerivAt (fun t ↦ ∑ i : Fin (2 * (N + 1)), c i * oscOrthonormalFun ω i.val t)
      (∑ i : Fin (2 * (N + 1)),
        (oscOrthonormalDerivMatrix hω N *ᵥ c) i * oscOrthonormalFun ω i.val x) x := by
  have hb := hasDerivAt_sum_basis_oscTrigSpan (oscOrthonormalBasis hω N) c x
  simpa only [coe_oscOrthonormalBasis, toMatrix_oscOrthonormalBasis_oscDerivEndo] using hb

/-- `oscOrthDerivMatrix hω N` is `2 × 2`-block upper-triangular with respect to
`i ↦ i.val / 2`. -/
theorem oscOrthDerivMatrix_blockTriangular {ω : ℝ} (hω : ω ≠ 0) (N : ℕ) :
    (oscOrthDerivMatrix hω N).BlockTriangular (fun i : Fin (2 * (N + 1)) ↦ i.val / 2) := by
  let b : Fin (2 * (N + 1)) → ℕ := fun i ↦ i.val / 2
  have hB : (oscBasisChangeMatrix hω N).BlockTriangular b := fun i j hij ↦ by
    dsimp [b] at hij
    exact oscBasisChangeMatrix_isUpperTriangular hω N (show j < i from Fin.lt_def.mpr (by omega))
  have hInv : Invertible (oscBasisChangeMatrix hω N) :=
    Module.Basis.invertibleToMatrix (legendreTrigBasis hω N) (oscPairedBasis hω N)
  have hB_inv : (oscBasisChangeMatrix hω N)⁻¹.BlockTriangular b :=
    Matrix.blockTriangular_inv_of_blockTriangular hB
  rw [oscOrthDerivMatrix_def]
  exact (hB_inv.mul (oscDerivMatrix_blockTriangular ω N)).mul hB

/-- Explicit sub-block vanishing for `oscOrthDerivMatrix hω N` whenever
`j.val / 2 < i.val / 2`. -/
theorem oscOrthDerivMatrix_apply_eq_zero_of_div_lt {ω : ℝ} (hω : ω ≠ 0) (N : ℕ)
    {i j : Fin (2 * (N + 1))} (hij : j.val / 2 < i.val / 2) :
    oscOrthDerivMatrix hω N i j = 0 :=
  oscOrthDerivMatrix_blockTriangular hω N hij

/-- Exact determinant of `oscOrthDerivMatrix hω N`:
$\det(\mathbf{B}^{-1}\mathbf{D}\mathbf{B}) = \omega^{2(N + 1)}$. -/
theorem det_oscOrthDerivMatrix {ω : ℝ} (hω : ω ≠ 0) (N : ℕ) :
    (oscOrthDerivMatrix hω N).det = ω ^ (2 * (N + 1)) := by
  have hdet_unit : IsUnit (oscBasisChangeMatrix hω N).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_oscBasisChangeMatrix hω N)
  rw [oscOrthDerivMatrix_def, Matrix.det_mul, Matrix.det_mul, det_oscDerivMatrix,
    mul_right_comm, Matrix.det_nonsing_inv_mul_det _ hdet_unit, one_mul]

/-- `oscOrthDerivMatrix hω N` is invertible (`IsUnit`) for every nonzero frequency `ω ≠ 0`. -/
theorem isUnit_oscOrthDerivMatrix {ω : ℝ} (hω : ω ≠ 0) (N : ℕ) :
    IsUnit (oscOrthDerivMatrix hω N) := by
  rw [Matrix.isUnit_iff_isUnit_det, det_oscOrthDerivMatrix, isUnit_iff_ne_zero]
  exact pow_ne_zero _ hω

/-- Concrete intended-domain joint witness at `m = 3` (`ω = 6π > N`) and `N = 3` (`8`-dimensional
space `oscTrigSpan (6 * π) 3`): simultaneously verifies the stability regime `3 < 6π`, pairwise
`oscInner`-orthogonality and strict norm positivity of all `8` paired basis functions on `[-1, 1]`,
`0 < det B`, `det(B⁻¹ D B) = (6π)^8`, and exact spectral differentiation via `oscOrthDerivMatrix`
of the concrete degree-`3` oscillatory function
`oscPolyTrig (6 * π) (1 + 2 * X - X ^ 3) (X ^ 2 - 3 * X)`. -/
theorem oscOrthDerivMatrix_six_pi_three_joint_witness :
    let hω : (6 * π : ℝ) ≠ 0 := mul_ne_zero (by norm_num) Real.pi_ne_zero
    let P₀ : ℝ[X] := 1 + 2 * X - X ^ 3
    let Q₀ : ℝ[X] := X ^ 2 - 3 * X
    (3 : ℝ) < 6 * π ∧
      (∀ i j : Fin 8,
        (i ≠ j → oscInner (oscPairedBasis hω 3 i : ℝ → ℝ) (oscPairedBasis hω 3 j : ℝ → ℝ) = 0) ∧
          0 < oscInner (oscPairedBasis hω 3 i : ℝ → ℝ) (oscPairedBasis hω 3 i : ℝ → ℝ)) ∧
      0 < (oscBasisChangeMatrix hω 3).det ∧
      (oscOrthDerivMatrix hω 3).det = (6 * π) ^ 8 ∧
      ∃ hF : oscPolyTrig (6 * π) P₀ Q₀ ∈ oscTrigSpan (6 * π) 3,
        0 < oscInner (oscPolyTrig (6 * π) P₀ Q₀) (oscPolyTrig (6 * π) P₀ Q₀) ∧
          ∀ x : ℝ,
            HasDerivAt (oscPolyTrig (6 * π) P₀ Q₀)
              (∑ i : Fin (2 * (3 + 1)),
                (oscOrthDerivMatrix hω 3 *ᵥ
                  (oscPairedBasis hω 3).repr ⟨oscPolyTrig (6 * π) P₀ Q₀, hF⟩) i *
                  oscPairedFun (6 * π) i.val x) x ∧
            (∑ i : Fin (2 * (3 + 1)),
                (oscOrthDerivMatrix hω 3 *ᵥ
                  (oscPairedBasis hω 3).repr ⟨oscPolyTrig (6 * π) P₀ Q₀, hF⟩) i *
                  oscPairedFun (6 * π) i.val x) =
              (2 - 3 * x ^ 2 + 6 * π * (x ^ 2 - 3 * x)) * Real.cos (6 * π * x) +
                (2 * x - 3 - 6 * π * (1 + 2 * x - x ^ 3)) * Real.sin (6 * π * x) := by
  let hω : (6 * π : ℝ) ≠ 0 := mul_ne_zero (by norm_num) Real.pi_ne_zero
  let P₀ : ℝ[X] := 1 + 2 * X - X ^ 3
  let Q₀ : ℝ[X] := X ^ 2 - 3 * X
  have hregime : (3 : ℝ) < 6 * π := by linarith [Real.two_le_pi]
  have horth : ∀ i j : Fin 8,
      (i ≠ j → oscInner (oscPairedBasis hω 3 i : ℝ → ℝ) (oscPairedBasis hω 3 j : ℝ → ℝ) = 0) ∧
        0 < oscInner (oscPairedBasis hω 3 i : ℝ → ℝ) (oscPairedBasis hω 3 i : ℝ → ℝ) := by
    intro i j
    refine ⟨fun hij ↦ ?_, ?_⟩
    · have hm : (3 : ℤ) ≠ 0 := by decide
      have hω_eq : (6 * π : ℝ) = 2 * π * ((3 : ℤ) : ℝ) := by push_cast; ring
      have h0 := oscInner_oscPairedBasis_eq_zero_of_two_pi_mul_int hm 3 hij
      simp only [coe_oscPairedBasis] at h0 ⊢
      rwa [hω_eq]
    · rw [coe_oscPairedBasis]; exact oscInner_oscPairedFun_self_pos hω i.val
  have hP₀_eq : P₀ = 1 + C 2 * X - X ^ 3 := by dsimp [P₀]; rw [← C_ofNat]
  have hQ₀_eq : Q₀ = X ^ 2 - C 3 * X := by dsimp [Q₀]; rw [← C_ofNat]
  have hP₀_deg : P₀.degree < ((3 + 1 : ℕ) : WithBot ℕ) := by
    rw [hP₀_eq]
    refine (degree_sub_le _ _).trans_lt (max_lt ?_ ?_)
    · refine (degree_add_le _ _).trans_lt (max_lt (by simp) ?_)
      rw [degree_C_mul_X (by norm_num)]; norm_num
    · rw [degree_X_pow]; norm_num
  have hQ₀_deg : Q₀.degree < ((3 + 1 : ℕ) : WithBot ℕ) := by
    rw [hQ₀_eq]
    refine (degree_sub_le _ _).trans_lt (max_lt ?_ ?_)
    · rw [degree_X_pow]; norm_num
    · rw [degree_C_mul_X (by norm_num)]; norm_num
  have hF : oscPolyTrig (6 * π) P₀ Q₀ ∈ oscTrigSpan (6 * π) 3 :=
    (mem_oscTrigSpan_iff (6 * π) 3 _).mpr ⟨P₀, Q₀, hP₀_deg, hQ₀_deg, rfl⟩
  have hP₀_ne : P₀ ≠ 0 := fun h0 ↦ by have he := congr_arg (eval 0) h0; simp [P₀] at he
  have hF_pos : 0 < oscInner (oscPolyTrig (6 * π) P₀ Q₀) (oscPolyTrig (6 * π) P₀ Q₀) :=
    oscInner_oscPolyTrig_self_pos hω (Or.inl hP₀_ne)
  refine ⟨hregime, horth, det_oscBasisChangeMatrix_pos hω 3, det_oscOrthDerivMatrix hω 3,
    hF, hF_pos, fun x ↦ ?_⟩
  let c := (oscPairedBasis hω 3).repr ⟨oscPolyTrig (6 * π) P₀ Q₀, hF⟩
  have hf_sum : oscPolyTrig (6 * π) P₀ Q₀ =
      fun t ↦ ∑ i : Fin (2 * (3 + 1)), c i * oscPairedFun (6 * π) i.val t := by
    ext t
    have hs := congr_arg (fun g : oscTrigSpan (6 * π) 3 ↦ (g : ℝ → ℝ) t)
      ((oscPairedBasis hω 3).sum_repr ⟨oscPolyTrig (6 * π) P₀ Q₀, hF⟩).symm
    simp only [Submodule.coe_sum, SetLike.val_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      coe_oscPairedBasis] at hs
    exact hs
  have hspec_deriv : HasDerivAt (oscPolyTrig (6 * π) P₀ Q₀)
      (∑ i : Fin (2 * (3 + 1)),
        (oscOrthDerivMatrix hω 3 *ᵥ c) i * oscPairedFun (6 * π) i.val x) x := by
    rw [hf_sum]; exact hasDerivAt_sum_oscPairedFun hω 3 c x
  have hclosed : HasDerivAt (oscPolyTrig (6 * π) P₀ Q₀)
      ((2 - 3 * x ^ 2 + 6 * π * (x ^ 2 - 3 * x)) * Real.cos (6 * π * x) +
        (2 * x - 3 - 6 * π * (1 + 2 * x - x ^ 3)) * Real.sin (6 * π * x)) x := by
    refine (hasDerivAt_oscPolyTrig (6 * π) P₀ Q₀ x).congr_deriv ?_
    rw [hP₀_eq, hQ₀_eq]
    simp only [oscPolyTrig_apply, derivative_sub, derivative_add, derivative_one,
      derivative_C_mul, derivative_X, derivative_X_pow, eval_add, eval_sub,
      eval_mul, eval_pow, eval_C, eval_one, eval_X, eval_zero]
    ring
  exact ⟨hspec_deriv, hspec_deriv.unique hclosed⟩

/-- Continuity of the interleaved normalized orthonormal functions `oscOrthonormalFun ω i`. -/
theorem continuous_oscOrthonormalFun (ω : ℝ) (i : ℕ) : Continuous (oscOrthonormalFun ω i) := by
  rcases Nat.even_or_odd' i with ⟨k, rfl | rfl⟩
  · rw [show oscOrthonormalFun ω (2 * k) = oscOrthonormalP ω k from
      funext (oscOrthonormalFun_two_mul ω k)]
    exact continuous_oscOrthonormalP ω k
  · rw [show oscOrthonormalFun ω (2 * k + 1) = oscOrthonormalQ ω k from
      funext (oscOrthonormalFun_two_mul_add_one ω k)]
    exact continuous_oscOrthonormalQ ω k

/-- Mathlib `Orthonormal ℝ` statement for `oscOrthonormalBasis hω N` embedded into `oscL2` via
`oscTrigSpanToOscL2 ω N`, whenever `ω ≠ 0` and `Real.sin ω = 0`. -/
theorem orthonormal_oscOrthonormalBasis {ω : ℝ} (hω : ω ≠ 0) (hsin : Real.sin ω = 0) (N : ℕ) :
    Orthonormal ℝ
      (fun i : Fin (2 * (N + 1)) ↦ oscTrigSpanToOscL2 ω N (oscOrthonormalBasis hω N i)) := by
  rw [orthonormal_iff_ite]
  intro i j
  rw [inner_oscTrigSpanToOscL2, coe_oscOrthonormalBasis, coe_oscOrthonormalBasis,
    oscInner_oscOrthonormalFun hω hsin]
  simp only [Fin.ext_iff]

/-- Concrete witness of `2 × 2`-block upper-triangular subblock vanishing in `oscOrthDerivMatrix`
at `ω = 2π`, `N = 2`. -/
theorem oscOrthDerivMatrix_subblock_two_zero_witness :
    let hω : (2 * π : ℝ) ≠ 0 := mul_ne_zero (by norm_num) Real.pi_ne_zero
    oscOrthDerivMatrix hω 2 ⟨2, by omega⟩ ⟨0, by omega⟩ = 0 ∧
      oscOrthDerivMatrix hω 2 ⟨3, by omega⟩ ⟨0, by omega⟩ = 0 := by
  let hω : (2 * π : ℝ) ≠ 0 := mul_ne_zero (by norm_num) Real.pi_ne_zero
  exact ⟨oscOrthDerivMatrix_apply_eq_zero_of_div_lt hω 2 (by decide),
    oscOrthDerivMatrix_apply_eq_zero_of_div_lt hω 2 (by decide)⟩

end BasisChangeAndOrthogonalDeriv

end Papers.arxiv_2301_07538
