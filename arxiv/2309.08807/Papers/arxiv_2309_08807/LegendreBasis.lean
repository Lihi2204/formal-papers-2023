module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andre Luiz P. de Lima, Andrew K. Harter,
   Michael J. Martin, Anatoly Zlotnik, "Optimal Ensemble Control of Matter-Wave Splitting in
   Bose-Einstein Condensates", arXiv:2309.08807, https://arxiv.org/abs/2309.08807. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Andre Luiz P. de Lima, Andrew K. Harter,
Michael J. Martin, and Anatoly Zlotnik, "Optimal Ensemble Control of Matter-Wave Splitting in
Bose-Einstein Condensates", arXiv:2309.08807 (v1), https://arxiv.org/abs/2309.08807.
Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors or
copyright holders is implied. See Papers/arxiv_2309_08807/README.md.
-/

public import PaperLib.Analysis.OrthogonalPolynomials.JacobiHilbertBasis

/-!
# Legendre Polynomial Moment Basis and Truncated Jacobi Coupling Operator

Formalizes the separable Hilbert-space moment representation, orthonormal Legendre polynomial basis
on `[-1, 1]`, vector-valued Legendre moment transform with Parseval `L²([-1, 1]) ≃ ℓ²(ℕ)` isometry
and three-term parameter-multiplication identity, and the truncated symmetric tridiagonal Jacobi
coupling matrix `\mathcal{C}(N)` together with its sharp `ℓ²` operator norm bound `≤ 1` from
Section IV.A and Section IV.B of de Lima, Harter, Martin, and Zlotnik (`arXiv:2309.08807v1`).

## Main declarations

* **General Hilbert-space moments**: `Papers.arxiv_2309_08807.hilbertMoment`,
  `Papers.arxiv_2309_08807.hilbertMoment_def`, `Papers.arxiv_2309_08807.hilbertMoment_apply`,
  `Papers.arxiv_2309_08807.hilbertMoment_zero`, `Papers.arxiv_2309_08807.hilbertMoment_add`,
  `Papers.arxiv_2309_08807.hilbertMoment_sub`, `Papers.arxiv_2309_08807.hilbertMoment_neg`,
  `Papers.arxiv_2309_08807.hilbertMoment_smul`,
  `Papers.arxiv_2309_08807.hilbertMoment_basis_self`,
  `Papers.arxiv_2309_08807.hilbertMoment_eq_repr`,
  `Papers.arxiv_2309_08807.hasSum_hilbertMoment_smul`,
  `Papers.arxiv_2309_08807.hasSum_sq_hilbertMoment`,
  `Papers.arxiv_2309_08807.summable_sq_hilbertMoment`,
  `Papers.arxiv_2309_08807.tsum_sq_hilbertMoment`,
  `Papers.arxiv_2309_08807.sum_sq_hilbertMoment_le`,
  `Papers.arxiv_2309_08807.eq_of_forall_hilbertMoment_eq`,
  `Papers.arxiv_2309_08807.forall_hilbertMoment_eq_zero_iff`.
* **Normalized Legendre polynomials & Bonnet three-term recurrence**:
  `Papers.arxiv_2309_08807.normLegendrePoly`, `Papers.arxiv_2309_08807.normLegendrePoly_def`,
  `Papers.arxiv_2309_08807.normLegendre`, `Papers.arxiv_2309_08807.normLegendre_def`,
  `Papers.arxiv_2309_08807.legendreRecC`, `Papers.arxiv_2309_08807.legendreRecC_def`,
  `Papers.arxiv_2309_08807.continuous_normLegendre`,
  `Papers.arxiv_2309_08807.continuousOn_normLegendre`,
  `Papers.arxiv_2309_08807.natDegree_normLegendrePoly`,
  `Papers.arxiv_2309_08807.degree_normLegendrePoly`,
  `Papers.arxiv_2309_08807.normLegendrePoly_ne_zero`,
  `Papers.arxiv_2309_08807.orthonormalJacobiRecA_zero_zero_succ`,
  `Papers.arxiv_2309_08807.orthonormalJacobiRecB_zero_zero`,
  `Papers.arxiv_2309_08807.legendreRecC_zero`, `Papers.arxiv_2309_08807.legendreRecC_pos`,
  `Papers.arxiv_2309_08807.legendreRecC_nonneg`,
  `Papers.arxiv_2309_08807.legendreRecC_le_inv_sqrt_three`,
  `Papers.arxiv_2309_08807.legendreRecC_lt_one`,
  `Papers.arxiv_2309_08807.normLegendrePoly_zero`,
  `Papers.arxiv_2309_08807.normLegendre_zero`,
  `Papers.arxiv_2309_08807.X_mul_normLegendrePoly_zero`,
  `Papers.arxiv_2309_08807.X_mul_normLegendrePoly_succ`,
  `Papers.arxiv_2309_08807.X_mul_normLegendrePoly`,
  `Papers.arxiv_2309_08807.normLegendrePoly_one`, `Papers.arxiv_2309_08807.normLegendre_one`,
  `Papers.arxiv_2309_08807.mul_normLegendre_zero`,
  `Papers.arxiv_2309_08807.mul_normLegendre_succ`, `Papers.arxiv_2309_08807.mul_normLegendre`,
  `Papers.arxiv_2309_08807.integral_normLegendre_mul`,
  `Papers.arxiv_2309_08807.integral_normLegendre_zero_val`,
  `Papers.arxiv_2309_08807.integral_normLegendre_eq_zero_of_pos`.
* **Legendre `L²([-1, 1])` Hilbert basis & vector-valued Legendre moments**:
  `Papers.arxiv_2309_08807.legendreHilbertBasis`,
  `Papers.arxiv_2309_08807.legendreHilbertBasis_def`,
  `Papers.arxiv_2309_08807.coeFn_legendreHilbertBasis`,
  `Papers.arxiv_2309_08807.integral_jacobiMeasure_zero_zero_eq_intervalIntegral`,
  `Papers.arxiv_2309_08807.memLp_two_jacobiMeasure_zero_zero_of_continuousOn`,
  `Papers.arxiv_2309_08807.hilbertMoment_legendreHilbertBasis_toLp`,
  `Papers.arxiv_2309_08807.hilbertMoment_legendreHilbertBasis_of_continuousOn`,
  `Papers.arxiv_2309_08807.vecLegendreMoment`, `Papers.arxiv_2309_08807.vecLegendreMoment_def`,
  `Papers.arxiv_2309_08807.vecLegendreMoment_apply`,
  `Papers.arxiv_2309_08807.vecLegendreMoment_zero`,
  `Papers.arxiv_2309_08807.vecLegendreMoment_const_zero`,
  `Papers.arxiv_2309_08807.vecLegendreMoment_const_of_pos`,
  `Papers.arxiv_2309_08807.vecLegendreMoment_smul`,
  `Papers.arxiv_2309_08807.vecLegendreMoment_neg`,
  `Papers.arxiv_2309_08807.vecLegendreMoment_add`,
  `Papers.arxiv_2309_08807.vecLegendreMoment_sub`,
  `Papers.arxiv_2309_08807.vecLegendreMoment_mulVec`,
  `Papers.arxiv_2309_08807.vecLegendreMoment_comp_continuousLinearMap`,
  `Papers.arxiv_2309_08807.hasSum_norm_sq_vecLegendreMoment`,
  `Papers.arxiv_2309_08807.summable_norm_sq_vecLegendreMoment`,
  `Papers.arxiv_2309_08807.tsum_norm_sq_vecLegendreMoment`,
  `Papers.arxiv_2309_08807.sum_norm_sq_vecLegendreMoment_le`,
  `Papers.arxiv_2309_08807.norm_sq_vecLegendreMoment_le`,
  `Papers.arxiv_2309_08807.norm_vecLegendreMoment_le`,
  `Papers.arxiv_2309_08807.eq_zero_on_Icc_of_forall_vecLegendreMoment_eq_zero`,
  `Papers.arxiv_2309_08807.eq_on_Icc_of_forall_vecLegendreMoment_eq`,
  `Papers.arxiv_2309_08807.vecLegendreMoment_mul_param_zero`,
  `Papers.arxiv_2309_08807.vecLegendreMoment_mul_param_succ`,
  `Papers.arxiv_2309_08807.vecLegendreMoment_mul_param`.
* **Truncated Jacobi moment coupling matrix `\mathcal{C}(N)`**:
  `Papers.arxiv_2309_08807.legendreCouplingMatrix`,
  `Papers.arxiv_2309_08807.legendreCouplingMatrix_def`,
  `Papers.arxiv_2309_08807.legendreCouplingMatrix_apply`,
  `Papers.arxiv_2309_08807.legendreCouplingMatrix_diag`,
  `Papers.arxiv_2309_08807.legendreCouplingMatrix_superdiag`,
  `Papers.arxiv_2309_08807.legendreCouplingMatrix_subdiag`,
  `Papers.arxiv_2309_08807.legendreCouplingMatrix_eq_zero_of_ne`,
  `Papers.arxiv_2309_08807.legendreCouplingMatrix_symm`,
  `Papers.arxiv_2309_08807.transpose_legendreCouplingMatrix`,
  `Papers.arxiv_2309_08807.isSymm_legendreCouplingMatrix`,
  `Papers.arxiv_2309_08807.legendreCouplingMatrix_mulVec_apply`,
  `Papers.arxiv_2309_08807.legendreCouplingMatrix_mulVec_interior`,
  `Papers.arxiv_2309_08807.legendreCouplingMatrix_mulVec_last`,
  `Papers.arxiv_2309_08807.vecLegendreMoment_mul_param_eq_sum_legendreCouplingMatrix`,
  `Papers.arxiv_2309_08807.vecLegendreMoment_mul_param_eq_sum_legendreCouplingMatrix_of_lt`,
  `Papers.arxiv_2309_08807.norm_sq_legendreCouplingMatrix_mulVec_le`,
  `Papers.arxiv_2309_08807.norm_legendreCouplingMatrix_mulVec_le`,
  `Papers.arxiv_2309_08807.abs_dotProduct_legendreCouplingMatrix_mulVec_le`.

## Source correspondence

* `main.tex` (`arXiv:2309.08807v1`, Section IV.A–IV.B):
  - `\eqref{eq:Moment_inner_product}`: `Papers.arxiv_2309_08807.hilbertMoment` through
    `Papers.arxiv_2309_08807.forall_hilbertMoment_eq_zero_iff`.
  - `\eqref{eq:Leg_recursive}`: `Papers.arxiv_2309_08807.normLegendrePoly`,
    `Papers.arxiv_2309_08807.normLegendre`, `Papers.arxiv_2309_08807.legendreRecC`,
    `Papers.arxiv_2309_08807.normLegendre_zero`, `Papers.arxiv_2309_08807.normLegendre_one`,
    `Papers.arxiv_2309_08807.X_mul_normLegendrePoly`,
    `Papers.arxiv_2309_08807.mul_normLegendre_zero`,
    `Papers.arxiv_2309_08807.mul_normLegendre_succ`,
    `Papers.arxiv_2309_08807.integral_normLegendre_mul`.
  - `\eqref{eq:Leg_Moment}`: `Papers.arxiv_2309_08807.legendreHilbertBasis`,
    `Papers.arxiv_2309_08807.hilbertMoment_legendreHilbertBasis_of_continuousOn`,
    `Papers.arxiv_2309_08807.vecLegendreMoment`,
    `Papers.arxiv_2309_08807.tsum_norm_sq_vecLegendreMoment`,
    `Papers.arxiv_2309_08807.eq_zero_on_Icc_of_forall_vecLegendreMoment_eq_zero`,
    `Papers.arxiv_2309_08807.vecLegendreMoment_mul_param_zero`,
    `Papers.arxiv_2309_08807.vecLegendreMoment_mul_param_succ`.
  - `\eqref{eq:BEC_moment_C}`: `Papers.arxiv_2309_08807.legendreCouplingMatrix` through
    `Papers.arxiv_2309_08807.abs_dotProduct_legendreCouplingMatrix_mulVec_le`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Finset MeasureTheory Set
open scoped Matrix Polynomial

namespace Papers.arxiv_2309_08807

/-! ### 1. General Hilbert-Space Moment Representation -/

section HilbertMoment

variable {ι H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- The `k`-th moment `m_k = ⟨x, b k⟩` of a vector `x` in a real inner product space `H` with
respect to a Hilbert basis `b : HilbertBasis ι ℝ H`. -/
def hilbertMoment (b : HilbertBasis ι ℝ H) (x : H) (k : ι) : ℝ :=
  inner ℝ x (b k)

/-- Definitional expansion of the moment sequence `hilbertMoment b x`. -/
theorem hilbertMoment_def (b : HilbertBasis ι ℝ H) (x : H) :
    hilbertMoment b x = fun k ↦ inner ℝ x (b k) :=
  (rfl)

/-- Pointwise evaluation of `hilbertMoment` as `inner ℝ x (b k)`. -/
@[simp, grind =]
theorem hilbertMoment_apply (b : HilbertBasis ι ℝ H) (x : H) (k : ι) :
    hilbertMoment b x k = inner ℝ x (b k) :=
  (rfl)

/-- Moments of the zero vector vanish identically. -/
@[simp]
theorem hilbertMoment_zero (b : HilbertBasis ι ℝ H) :
    hilbertMoment b 0 = 0 := by
  ext k
  simp

/-- Additivity of `hilbertMoment` in the state argument. -/
theorem hilbertMoment_add (b : HilbertBasis ι ℝ H) (x y : H) (k : ι) :
    hilbertMoment b (x + y) k = hilbertMoment b x k + hilbertMoment b y k :=
  inner_add_left x y (b k)

/-- Subtraction linearity of `hilbertMoment` in the state argument. -/
theorem hilbertMoment_sub (b : HilbertBasis ι ℝ H) (x y : H) (k : ι) :
    hilbertMoment b (x - y) k = hilbertMoment b x k - hilbertMoment b y k :=
  inner_sub_left x y (b k)

/-- Negation linearity of `hilbertMoment` in the state argument. -/
theorem hilbertMoment_neg (b : HilbertBasis ι ℝ H) (x : H) (k : ι) :
    hilbertMoment b (-x) k = -hilbertMoment b x k :=
  inner_neg_left x (b k)

/-- Real scalar-multiplication linearity of `hilbertMoment` in the state argument. -/
theorem hilbertMoment_smul (b : HilbertBasis ι ℝ H) (c : ℝ) (x : H) (k : ι) :
    hilbertMoment b (c • x) k = c * hilbertMoment b x k :=
  real_inner_smul_left x (b k) c

/-- Orthonormality of basis moments: the `k`-th moment of the `j`-th basis element is Kronecker
delta `if j = k then 1 else 0`. -/
theorem hilbertMoment_basis_self [DecidableEq ι] (b : HilbertBasis ι ℝ H) (j k : ι) :
    hilbertMoment b (b j) k = if j = k then 1 else 0 := by
  rw [hilbertMoment_apply]
  exact orthonormal_iff_ite.mp b.orthonormal j k

/-- Identification of `hilbertMoment b x k` with the `ℓ²` coordinate `b.repr x k`. -/
theorem hilbertMoment_eq_repr (b : HilbertBasis ι ℝ H) (x : H) (k : ι) :
    hilbertMoment b x k = b.repr x k := by
  rw [hilbertMoment_apply, b.repr_apply_apply, real_inner_comm]

/-- Unconditional Hilbert-basis expansion `x = ∑' k, hilbertMoment b x k • b k` in `H`. -/
theorem hasSum_hilbertMoment_smul (b : HilbertBasis ι ℝ H) (x : H) :
    HasSum (fun k ↦ hilbertMoment b x k • b k) x := by
  simp_rw [hilbertMoment_eq_repr]
  exact b.hasSum_repr x

/-- **Parseval sum identity** (`HasSum` form) for `hilbertMoment`: the squared moments sum
unconditionally to `‖x‖ ^ 2`. -/
theorem hasSum_sq_hilbertMoment (b : HilbertBasis ι ℝ H) (x : H) :
    HasSum (fun k ↦ (hilbertMoment b x k) ^ 2) (‖x‖ ^ 2) := by
  have h := b.hasSum_inner_mul_inner x x
  rw [real_inner_self_eq_norm_sq] at h
  refine h.congr_fun fun k ↦ ?_
  rw [hilbertMoment_apply, real_inner_comm (b k) x, sq]

/-- Square-summability of the moment sequence `k ↦ hilbertMoment b x k`. -/
theorem summable_sq_hilbertMoment (b : HilbertBasis ι ℝ H) (x : H) :
    Summable (fun k ↦ (hilbertMoment b x k) ^ 2) :=
  (hasSum_sq_hilbertMoment b x).summable

/-- **Parseval isometry** for `hilbertMoment`: `∑' k, (hilbertMoment b x k) ^ 2 = ‖x‖ ^ 2`. -/
theorem tsum_sq_hilbertMoment (b : HilbertBasis ι ℝ H) (x : H) :
    (∑' k, (hilbertMoment b x k) ^ 2) = ‖x‖ ^ 2 :=
  (hasSum_sq_hilbertMoment b x).tsum_eq

/-- **Bessel inequality** for finite subsets of Hilbert-space moments. -/
theorem sum_sq_hilbertMoment_le (b : HilbertBasis ι ℝ H) (x : H) (s : Finset ι) :
    (∑ k ∈ s, (hilbertMoment b x k) ^ 2) ≤ ‖x‖ ^ 2 := by
  rw [← tsum_sq_hilbertMoment b x]
  exact (summable_sq_hilbertMoment b x).sum_le_tsum s fun _ _ ↦ sq_nonneg _

/-- **Moment determinacy**: two vectors in `H` with identical `b`-moments at every index coincide.
-/
theorem eq_of_forall_hilbertMoment_eq (b : HilbertBasis ι ℝ H) {x y : H}
    (h : ∀ k : ι, hilbertMoment b x k = hilbertMoment b y k) :
    x = y := by
  apply b.repr.injective
  ext k
  simpa only [← hilbertMoment_eq_repr] using h k

/-- **Moment completeness**: all `b`-moments of `x` vanish if and only if `x = 0`. -/
theorem forall_hilbertMoment_eq_zero_iff (b : HilbertBasis ι ℝ H) (x : H) :
    (∀ k : ι, hilbertMoment b x k = 0) ↔ x = 0 := by
  constructor
  · intro h
    refine eq_of_forall_hilbertMoment_eq b fun k ↦ ?_
    rw [h k, hilbertMoment_zero, Pi.zero_apply]
  · rintro rfl k
    simp

end HilbertMoment

/-! ### 2. Normalized Legendre Polynomials and Bonnet Three-Term Recurrence -/

section NormalizedLegendre

private lemma jacobiWeight_zero_zero (ε : ℝ) : Polynomial.jacobiWeight 0 0 ε = 1 := by
  rw [Polynomial.jacobiWeight_def]
  simp

/-- The `k`-th orthonormal Legendre polynomial `P_k ∈ ℝ[X]` on `[-1, 1]` with unit unweighted
`L²([-1, 1])` norm, realized as `Polynomial.orthonormalJacobiPoly 0 0 k`. -/
def normLegendrePoly (k : ℕ) : ℝ[X] :=
  Polynomial.orthonormalJacobiPoly 0 0 k

/-- Definitional expansion of `normLegendrePoly`. -/
theorem normLegendrePoly_def (k : ℕ) :
    normLegendrePoly k = Polynomial.orthonormalJacobiPoly 0 0 k :=
  (rfl)

/-- Pointwise evaluation `P_k(ε)` of the `k`-th orthonormal Legendre polynomial on `ℝ`. -/
def normLegendre (k : ℕ) (ε : ℝ) : ℝ :=
  (normLegendrePoly k).eval ε

/-- Definitional expansion of `normLegendre`. -/
theorem normLegendre_def (k : ℕ) (ε : ℝ) :
    normLegendre k ε = (normLegendrePoly k).eval ε :=
  (rfl)

/-- Symmetric Bonnet recurrence coefficient
`c_k = (k + 1) / √((2k + 1)(2k + 3))` for the orthonormal Legendre polynomials on `[-1, 1]`. -/
def legendreRecC (k : ℕ) : ℝ :=
  ((k : ℝ) + 1) / Real.sqrt ((2 * (k : ℝ) + 1) * (2 * (k : ℝ) + 3))

/-- Definitional expansion of `legendreRecC`. -/
theorem legendreRecC_def (k : ℕ) :
    legendreRecC k = ((k : ℝ) + 1) / Real.sqrt ((2 * (k : ℝ) + 1) * (2 * (k : ℝ) + 3)) :=
  (rfl)

/-- Continuity of `normLegendre k : ℝ → ℝ` for every order `k : ℕ`. -/
@[continuity, fun_prop]
theorem continuous_normLegendre (k : ℕ) : Continuous (normLegendre k) :=
  (normLegendrePoly k).continuous

/-- Continuity of `normLegendre k` on any subset `s ⊆ ℝ`. -/
theorem continuousOn_normLegendre (k : ℕ) {s : Set ℝ} :
    ContinuousOn (normLegendre k) s :=
  (continuous_normLegendre k).continuousOn

/-- Exact natural degree `(normLegendrePoly k).natDegree = k`. -/
@[simp, grind =]
theorem natDegree_normLegendrePoly (k : ℕ) :
    (normLegendrePoly k).natDegree = k := by
  rw [normLegendrePoly_def]
  exact Polynomial.natDegree_orthonormalJacobiPoly (by norm_num) (by norm_num) k

/-- Nonvanishing of `normLegendrePoly k` for every `k : ℕ`. -/
theorem normLegendrePoly_ne_zero (k : ℕ) : normLegendrePoly k ≠ 0 := by
  rw [normLegendrePoly_def]
  exact Polynomial.orthonormalJacobiPoly_ne_zero (by norm_num) (by norm_num) k

/-- Exact degree `(normLegendrePoly k).degree = k` in `WithBot ℕ`. -/
theorem degree_normLegendrePoly (k : ℕ) :
    (normLegendrePoly k).degree = (k : WithBot ℕ) := by
  rw [normLegendrePoly_def]
  exact Polynomial.degree_orthonormalJacobiPoly (by norm_num) (by norm_num) k

/-- Identification of the off-diagonal `(0, 0)`-Jacobi recurrence coefficient
`Polynomial.orthonormalJacobiRecA 0 0 (k + 1)` with `legendreRecC k`. -/
theorem orthonormalJacobiRecA_zero_zero_succ (k : ℕ) :
    Polynomial.orthonormalJacobiRecA 0 0 (k + 1) = legendreRecC k := by
  rw [Polynomial.orthonormalJacobiRecA_eq (by norm_num) (by norm_num) (by omega)
      (Or.inr (by norm_num)), legendreRecC_def]
  set m : ℝ := (k : ℝ) + 1
  have hm_pos : 0 < m := by
    dsimp [m]
    linarith [Nat.cast_nonneg (α := ℝ) k]
  have hcast : ((k + 1 : ℕ) : ℝ) = m := by push_cast; rfl
  rw [hcast]
  have hnum : m * (m + 0) * (m + 0) * (m + 0 + 0) = (m ^ 2) ^ 2 := by ring
  have hden : (2 * m + 0 + 0 - 1) * (2 * m + 0 + 0 + 1) =
      (2 * (k : ℝ) + 1) * (2 * (k : ℝ) + 3) := by
    dsimp [m]
    ring
  have hden_pos : 0 < (2 * (k : ℝ) + 1) * (2 * (k : ℝ) + 3) :=
    mul_pos (by linarith [Nat.cast_nonneg (α := ℝ) k])
      (by linarith [Nat.cast_nonneg (α := ℝ) k])
  rw [hnum, hden, Real.sqrt_div (sq_nonneg (m ^ 2)), Real.sqrt_sq (sq_nonneg m),
    show 2 * m + 0 + 0 = 2 * m by ring]
  have hs_ne : Real.sqrt ((2 * (k : ℝ) + 1) * (2 * (k : ℝ) + 3)) ≠ 0 :=
    (Real.sqrt_pos.mpr hden_pos).ne'
  field_simp [hm_pos.ne', hs_ne]

/-- Identical vanishing of the diagonal `(0, 0)`-Jacobi recurrence coefficient
`Polynomial.orthonormalJacobiRecB 0 0 k = 0` by parity symmetry of the Legendre weight. -/
theorem orthonormalJacobiRecB_zero_zero (k : ℕ) :
    Polynomial.orthonormalJacobiRecB 0 0 k = 0 := by
  cases k with
  | zero =>
    rw [Polynomial.orthonormalJacobiRecB_zero (by norm_num) (by norm_num)]
    norm_num
  | succ m =>
    rw [Polynomial.orthonormalJacobiRecB_eq (by norm_num) (by norm_num) (by omega)]
    norm_num

/-- Initial recurrence coefficient `legendreRecC 0 = 1 / √3`. -/
@[simp]
theorem legendreRecC_zero : legendreRecC 0 = 1 / Real.sqrt 3 := by
  rw [legendreRecC_def]
  norm_num

/-- Strict positivity `0 < legendreRecC k` for every `k : ℕ`. -/
theorem legendreRecC_pos (k : ℕ) : 0 < legendreRecC k := by
  rw [legendreRecC_def]
  refine div_pos (by linarith [Nat.cast_nonneg (α := ℝ) k]) (Real.sqrt_pos.mpr ?_)
  exact mul_pos (by linarith [Nat.cast_nonneg (α := ℝ) k])
    (by linarith [Nat.cast_nonneg (α := ℝ) k])

/-- Nonnegativity `0 ≤ legendreRecC k` for every `k : ℕ`. -/
theorem legendreRecC_nonneg (k : ℕ) : 0 ≤ legendreRecC k :=
  (legendreRecC_pos k).le

/-- Sharp uniform upper bound `legendreRecC k ≤ 1 / √3` for all `k : ℕ` (attained at `k = 0`). -/
theorem legendreRecC_le_inv_sqrt_three (k : ℕ) :
    legendreRecC k ≤ 1 / Real.sqrt 3 := by
  rw [legendreRecC_def]
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hden_pos : 0 < Real.sqrt ((2 * (k : ℝ) + 1) * (2 * (k : ℝ) + 3)) :=
    Real.sqrt_pos.mpr (mul_pos (by linarith) (by linarith))
  have hs3_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  rw [div_le_div_iff₀ hden_pos hs3_pos, one_mul]
  have hlhs : ((k : ℝ) + 1) * Real.sqrt 3 = Real.sqrt (((k : ℝ) + 1) ^ 2 * 3) := by
    rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by linarith)]
  rw [hlhs]
  exact Real.sqrt_le_sqrt (by nlinarith)

/-- Strict upper bound `legendreRecC k < 1` for all `k : ℕ`. -/
theorem legendreRecC_lt_one (k : ℕ) : legendreRecC k < 1 := by
  refine (legendreRecC_le_inv_sqrt_three k).trans_lt ?_
  have hs3 : 1 < Real.sqrt 3 := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  exact (div_lt_one (by linarith)).mpr hs3

/-- Zeroth orthonormal Legendre polynomial `normLegendrePoly 0 = C (1 / √2)`. -/
@[simp]
theorem normLegendrePoly_zero :
    normLegendrePoly 0 = Polynomial.C (1 / Real.sqrt 2) := by
  rw [normLegendrePoly_def, Polynomial.orthonormalJacobiPoly_legendre_zero, one_div]

/-- Constant evaluation `P_0(ε) = 1 / √2` of the zeroth orthonormal Legendre polynomial. -/
@[simp]
theorem normLegendre_zero (ε : ℝ) :
    normLegendre 0 ε = 1 / Real.sqrt 2 := by
  rw [normLegendre_def, normLegendrePoly_zero, Polynomial.eval_C]

/-- Polynomial Bonnet recurrence at order `0`:
`X * P_0 = C (c_0) * P_1`. -/
theorem X_mul_normLegendrePoly_zero :
    Polynomial.X * normLegendrePoly 0 = Polynomial.C (legendreRecC 0) * normLegendrePoly 1 := by
  rw [normLegendrePoly_def, normLegendrePoly_def,
    Polynomial.X_mul_orthonormalJacobiPoly (by norm_num) (by norm_num) 0,
    orthonormalJacobiRecA_zero_zero_succ 0, orthonormalJacobiRecB_zero_zero 0]
  simp

/-- Polynomial Bonnet three-term recurrence at order `k + 1`:
`X * P_{k + 1} = C (c_k) * P_k + C (c_{k + 1}) * P_{k + 2}`. -/
theorem X_mul_normLegendrePoly_succ (k : ℕ) :
    Polynomial.X * normLegendrePoly (k + 1) =
      Polynomial.C (legendreRecC k) * normLegendrePoly k +
        Polynomial.C (legendreRecC (k + 1)) * normLegendrePoly (k + 2) := by
  rw [normLegendrePoly_def, normLegendrePoly_def, normLegendrePoly_def,
    Polynomial.X_mul_orthonormalJacobiPoly (by norm_num) (by norm_num) (k + 1),
    orthonormalJacobiRecA_zero_zero_succ (k + 1),
    orthonormalJacobiRecB_zero_zero (k + 1),
    ite_eq_right (Nat.succ_ne_zero k), Nat.add_sub_cancel,
    orthonormalJacobiRecA_zero_zero_succ k, map_zero, zero_mul, add_zero]
  ring

/-- Unified polynomial Bonnet three-term recurrence for all `k : ℕ`:
`X * P_k = (if k = 0 then 0 else C (c_{k - 1}) * P_{k - 1}) + C (c_k) * P_{k + 1}`. -/
theorem X_mul_normLegendrePoly (k : ℕ) :
    Polynomial.X * normLegendrePoly k =
      (if k = 0 then 0 else Polynomial.C (legendreRecC (k - 1)) * normLegendrePoly (k - 1)) +
        Polynomial.C (legendreRecC k) * normLegendrePoly (k + 1) := by
  cases k with
  | zero =>
    rw [ite_eq_left rfl, zero_add]
    exact X_mul_normLegendrePoly_zero
  | succ m =>
    rw [ite_eq_right (Nat.succ_ne_zero m), Nat.add_sub_cancel]
    exact X_mul_normLegendrePoly_succ m

/-- First orthonormal Legendre polynomial `normLegendrePoly 1 = C (√(3 / 2)) * X`. -/
@[simp]
theorem normLegendrePoly_one :
    normLegendrePoly 1 = Polynomial.C (Real.sqrt (3 / 2)) * Polynomial.X := by
  have hrec := X_mul_normLegendrePoly_zero
  rw [normLegendrePoly_zero, legendreRecC_zero] at hrec
  have hs3_ne : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  have hmul := congrArg (Polynomial.C (Real.sqrt 3) * ·) hrec
  have hcancel : Polynomial.C (Real.sqrt 3) *
      (Polynomial.C (1 / Real.sqrt 3) * normLegendrePoly 1) = normLegendrePoly 1 := by
    rw [← mul_assoc, ← Polynomial.C_mul, mul_one_div_cancel hs3_ne, map_one, one_mul]
  rw [hcancel] at hmul
  rw [← hmul, mul_comm Polynomial.X, ← mul_assoc, ← Polynomial.C_mul]
  congr 2
  rw [Real.sqrt_div (by norm_num : (0 : ℝ) ≤ 3) 2, mul_one_div]

/-- Linear evaluation `P_1(ε) = √(3 / 2) * ε` of the first orthonormal Legendre polynomial. -/
@[simp]
theorem normLegendre_one (ε : ℝ) :
    normLegendre 1 ε = Real.sqrt (3 / 2) * ε := by
  rw [normLegendre_def, normLegendrePoly_one, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_X]

/-- Pointwise Bonnet recurrence at order `0`: `ε * P_0(ε) = c_0 * P_1(ε)`. -/
theorem mul_normLegendre_zero (ε : ℝ) :
    ε * normLegendre 0 ε = legendreRecC 0 * normLegendre 1 ε := by
  simpa only [normLegendre_def, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_C] using
    congrArg (Polynomial.eval ε) X_mul_normLegendrePoly_zero

/-- Pointwise Bonnet three-term recurrence at order `k + 1`:
`ε * P_{k + 1}(ε) = c_k * P_k(ε) + c_{k + 1} * P_{k + 2}(ε)`. -/
theorem mul_normLegendre_succ (k : ℕ) (ε : ℝ) :
    ε * normLegendre (k + 1) ε =
      legendreRecC k * normLegendre k ε + legendreRecC (k + 1) * normLegendre (k + 2) ε := by
  simpa only [normLegendre_def, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X,
    Polynomial.eval_C] using congrArg (Polynomial.eval ε) (X_mul_normLegendrePoly_succ k)

/-- Unified pointwise Bonnet three-term recurrence for all `k : ℕ` and `ε : ℝ`. -/
theorem mul_normLegendre (k : ℕ) (ε : ℝ) :
    ε * normLegendre k ε =
      (if k = 0 then 0 else legendreRecC (k - 1) * normLegendre (k - 1) ε) +
        legendreRecC k * normLegendre (k + 1) ε := by
  cases k with
  | zero =>
    rw [ite_eq_left rfl, zero_add]
    exact mul_normLegendre_zero ε
  | succ m =>
    rw [ite_eq_right (Nat.succ_ne_zero m), Nat.add_sub_cancel]
    exact mul_normLegendre_succ m ε

/-- **Interval-integral orthonormality** of `normLegendre` on `[-1, 1]`:
`∫ ε in -1..1, P_j(ε) * P_k(ε) = if j = k then 1 else 0`. -/
theorem integral_normLegendre_mul (j k : ℕ) :
    (∫ ε in (-1 : ℝ)..1, normLegendre j ε * normLegendre k ε) = if j = k then 1 else 0 := by
  rw [← Polynomial.integral_orthonormalJacobiPoly_mul_intervalIntegral (α := 0) (β := 0)
    (by norm_num) (by norm_num) j k]
  refine intervalIntegral.integral_congr fun ε _ ↦ ?_
  rw [jacobiWeight_zero_zero, one_mul, normLegendre_def, normLegendre_def, normLegendrePoly_def,
    normLegendrePoly_def]

/-- Exact mean integral `∫ ε in -1..1, P_0(ε) = √2`. -/
theorem integral_normLegendre_zero_val :
    (∫ ε in (-1 : ℝ)..1, normLegendre 0 ε) = Real.sqrt 2 := by
  simp_rw [normLegendre_zero]
  rw [intervalIntegral.integral_const, smul_eq_mul, show (1 : ℝ) - -1 = 2 by norm_num]
  have hs2_ne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  field_simp [hs2_ne]
  exact (Real.sq_sqrt (by norm_num)).symm

/-- Zero mean `∫ ε in -1..1, P_k(ε) = 0` on `[-1, 1]` for every positive order `0 < k`. -/
@[simp]
theorem integral_normLegendre_eq_zero_of_pos {k : ℕ} (hk : 0 < k) :
    (∫ ε in (-1 : ℝ)..1, normLegendre k ε) = 0 := by
  have hs2_ne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  have hfun : (fun ε : ℝ ↦ normLegendre k ε) =
      fun ε : ℝ ↦ Real.sqrt 2 * (normLegendre 0 ε * normLegendre k ε) := by
    ext ε
    rw [normLegendre_zero, ← mul_assoc, mul_one_div_cancel hs2_ne, one_mul]
  rw [hfun, intervalIntegral.integral_const_mul, integral_normLegendre_mul 0 k,
    ite_eq_right hk.ne, mul_zero]

end NormalizedLegendre

/-! ### 3. Legendre `L²([-1, 1])` Hilbert Basis and Vector-Valued Legendre Moments -/

section LegendreMoments

private lemma euclideanSpace_sum_apply {ι α : Type*} (s : Finset α)
    (v : α → EuclideanSpace ℝ ι) (i : ι) :
    (∑ a ∈ s, v a) i = ∑ a ∈ s, v a i :=
  map_sum (PiLp.projₗ (𝕜 := ℝ) 2 (fun _ : ι ↦ ℝ) i) v s

private lemma hasSum_finset_sum {α : Type*} (s : Finset α) (g : α → ℕ → ℝ) (c : α → ℝ)
    (h : ∀ a ∈ s, HasSum (g a) (c a)) :
    HasSum (fun k ↦ ∑ a ∈ s, g a k) (∑ a ∈ s, c a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [hasSum_zero]
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self a s)).add
      (ih fun b hb ↦ h b (Finset.mem_insert_of_mem hb))

/-- The complete orthonormal Hilbert basis of Legendre polynomials on
`L²(Polynomial.jacobiMeasure 0 0)`. -/
def legendreHilbertBasis : HilbertBasis ℕ ℝ (Lp ℝ 2 (Polynomial.jacobiMeasure 0 0)) :=
  Polynomial.jacobiHilbertBasis ℝ (by norm_num) (by norm_num)

/-- Definitional expansion of `legendreHilbertBasis`. -/
theorem legendreHilbertBasis_def :
    legendreHilbertBasis =
      Polynomial.jacobiHilbertBasis ℝ (α := 0) (β := 0) (by norm_num) (by norm_num) :=
  (rfl)

/-- Almost-everywhere evaluation of the `k`-th Legendre Hilbert-basis element as `normLegendre k`.
-/
theorem coeFn_legendreHilbertBasis (k : ℕ) :
    ⇑(legendreHilbertBasis k) =ᵐ[Polynomial.jacobiMeasure 0 0] normLegendre k := by
  rw [legendreHilbertBasis_def]
  filter_upwards [Polynomial.coeFn_jacobiHilbertBasis ℝ (α := 0) (β := 0)
    (by norm_num) (by norm_num) k] with ε hε
  simpa only [Algebra.algebraMap_self, RingHom.id_apply, normLegendre_def, normLegendrePoly_def]
    using hε

/-- Integration with respect to `Polynomial.jacobiMeasure 0 0` coincides with the unweighted
interval integral `∫ x in -1..1, g x` for every `g : ℝ → ℝ`. -/
theorem integral_jacobiMeasure_zero_zero_eq_intervalIntegral (g : ℝ → ℝ) :
    ∫ x, g x ∂(Polynomial.jacobiMeasure 0 0) = ∫ x in (-1 : ℝ)..1, g x := by
  rw [Polynomial.integral_jacobiMeasure_eq_intervalIntegral]
  refine intervalIntegral.integral_congr fun x _ ↦ ?_
  rw [jacobiWeight_zero_zero, one_mul]

/-- Every real-valued function continuous on `[-1, 1]` belongs to
`L²(Polynomial.jacobiMeasure 0 0)`. -/
theorem memLp_two_jacobiMeasure_zero_zero_of_continuousOn {g : ℝ → ℝ}
    (hg : ContinuousOn g (Icc (-1 : ℝ) 1)) :
    MemLp g 2 (Polynomial.jacobiMeasure 0 0) := by
  have : IsFiniteMeasure (Polynomial.jacobiMeasure 0 0) :=
    Polynomial.isFiniteMeasure_jacobiMeasure (by norm_num) (by norm_num)
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hg
  have haesm : AEStronglyMeasurable g (Polynomial.jacobiMeasure 0 0) := by
    refine AEStronglyMeasurable.congr (f := indicator (Icc (-1 : ℝ) 1) g) ?_ ?_
    · exact (aestronglyMeasurable_indicator_iff measurableSet_Icc).mpr
        (hg.aestronglyMeasurable measurableSet_Icc)
    · filter_upwards [Polynomial.ae_mem_Icc_jacobiMeasure 0 0] with x hx
      simp [hx]
  refine MemLp.of_bound haesm C ?_
  filter_upwards [Polynomial.ae_mem_Icc_jacobiMeasure 0 0] with x hx
  exact hC x hx

/-- For any `g ∈ L²(Polynomial.jacobiMeasure 0 0)`, its `k`-th `legendreHilbertBasis` moment equals
the unweighted interval integral `∫ ε in -1..1, g ε * normLegendre k ε`. -/
theorem hilbertMoment_legendreHilbertBasis_toLp {g : ℝ → ℝ}
    (hLp : MemLp g 2 (Polynomial.jacobiMeasure 0 0)) (k : ℕ) :
    hilbertMoment legendreHilbertBasis (hLp.toLp g) k =
      ∫ ε in (-1 : ℝ)..1, g ε * normLegendre k ε := by
  rw [hilbertMoment_apply, MeasureTheory.L2.inner_def,
    ← integral_jacobiMeasure_zero_zero_eq_intervalIntegral]
  refine integral_congr_ae ?_
  filter_upwards [hLp.coeFn_toLp, coeFn_legendreHilbertBasis k] with ε hgε hkε
  rw [hgε, hkε, RCLike.inner_apply, RCLike.conj_to_real, mul_comm]

/-- For `g : ℝ → ℝ` continuous on `[-1, 1]`, its `k`-th `legendreHilbertBasis` moment equals
`∫ ε in -1..1, g ε * normLegendre k ε`. -/
theorem hilbertMoment_legendreHilbertBasis_of_continuousOn {g : ℝ → ℝ}
    (hg : ContinuousOn g (Icc (-1 : ℝ) 1)) (k : ℕ) :
    hilbertMoment legendreHilbertBasis
      ((memLp_two_jacobiMeasure_zero_zero_of_continuousOn hg).toLp g) k =
      ∫ ε in (-1 : ℝ)..1, g ε * normLegendre k ε :=
  hilbertMoment_legendreHilbertBasis_toLp
    (memLp_two_jacobiMeasure_zero_zero_of_continuousOn hg) k

private lemma hasSum_sq_integral_normLegendre_of_continuousOn {g : ℝ → ℝ}
    (hg : ContinuousOn g (Icc (-1 : ℝ) 1)) :
    HasSum (fun k : ℕ ↦ (∫ ε in (-1 : ℝ)..1, g ε * normLegendre k ε) ^ 2)
      (∫ ε in (-1 : ℝ)..1, g ε ^ 2) := by
  let hLp := memLp_two_jacobiMeasure_zero_zero_of_continuousOn hg
  have hsum := hasSum_sq_hilbertMoment legendreHilbertBasis (hLp.toLp g)
  have hnorm : ‖hLp.toLp g‖ ^ 2 = ∫ ε in (-1 : ℝ)..1, g ε ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, MeasureTheory.L2.inner_def,
      ← integral_jacobiMeasure_zero_zero_eq_intervalIntegral]
    refine integral_congr_ae ?_
    filter_upwards [hLp.coeFn_toLp] with ε hε
    rw [hε, RCLike.inner_apply, RCLike.conj_to_real, sq]
  rw [hnorm] at hsum
  exact hsum.congr_fun fun k ↦ by rw [hilbertMoment_legendreHilbertBasis_toLp hLp k]

private lemma sum_range_sq_integral_normLegendre_le {g : ℝ → ℝ}
    (hg : ContinuousOn g (Icc (-1 : ℝ) 1)) (N : ℕ) :
    (∑ k ∈ range N, (∫ ε in (-1 : ℝ)..1, g ε * normLegendre k ε) ^ 2) ≤
      ∫ ε in (-1 : ℝ)..1, g ε ^ 2 := by
  have hsum := hasSum_sq_integral_normLegendre_of_continuousOn hg
  rw [← hsum.tsum_eq]
  exact hsum.summable.sum_le_tsum (range N) fun _ _ ↦ sq_nonneg _

private lemma eq_zero_on_Icc_of_forall_integral_normLegendre_eq_zero {g : ℝ → ℝ}
    (hg : ContinuousOn g (Icc (-1 : ℝ) 1))
    (hzero : ∀ k : ℕ, (∫ ε in (-1 : ℝ)..1, g ε * normLegendre k ε) = 0) :
    ∀ ε ∈ Icc (-1 : ℝ) 1, g ε = 0 := by
  have hint_zero : ∫ ε in (-1 : ℝ)..1, g ε ^ 2 = 0 := by
    have hsum := hasSum_sq_integral_normLegendre_of_continuousOn hg
    rw [← hsum.tsum_eq]
    simp [hzero]
  let q : ℝ → ℝ := fun ε ↦ g ε ^ 2
  have hq_cont : ContinuousOn q (Icc (-1 : ℝ) 1) := hg.pow 2
  intro ε₀ hε₀
  by_contra hne
  have hq_pos : 0 < q ε₀ := sq_pos_of_ne_zero hne
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousWithinAt_iff.mp (hq_cont ε₀ hε₀) (q ε₀ / 2)
    (half_pos hq_pos)
  let a : ℝ := max (-1 : ℝ) (ε₀ - δ / 2)
  let b : ℝ := min (1 : ℝ) (ε₀ + δ / 2)
  have hab : a < b := by
    simp only [a, b, lt_min_iff, max_lt_iff]
    exact ⟨⟨by norm_num, by linarith [hε₀.2]⟩, ⟨by linarith [hε₀.1], by linarith⟩⟩
  have ha_lo : -1 ≤ a := le_max_left _ _
  have hb_hi : b ≤ 1 := min_le_left _ _
  have hsub_a : Icc (-1 : ℝ) a ⊆ Icc (-1 : ℝ) 1 := Icc_subset_Icc_right (hab.le.trans hb_hi)
  have hsub_ab : Icc a b ⊆ Icc (-1 : ℝ) 1 := Icc_subset_Icc ha_lo hb_hi
  have hsub_b : Icc b 1 ⊆ Icc (-1 : ℝ) 1 := Icc_subset_Icc_left (ha_lo.trans hab.le)
  have hint_m1a : IntervalIntegrable q volume (-1) a :=
    (hq_cont.mono hsub_a).intervalIntegrable_of_Icc ha_lo
  have hint_ab : IntervalIntegrable q volume a b :=
    (hq_cont.mono hsub_ab).intervalIntegrable_of_Icc hab.le
  have hint_b1 : IntervalIntegrable q volume b 1 :=
    (hq_cont.mono hsub_b).intervalIntegrable_of_Icc hb_hi
  have hint_m1b : IntervalIntegrable q volume (-1) b := hint_m1a.trans hint_ab
  have hsplit : ∫ ε in (-1 : ℝ)..1, q ε =
      (∫ ε in (-1 : ℝ)..a, q ε) + (∫ ε in a..b, q ε) + ∫ ε in b..1, q ε :=
    calc ∫ ε in (-1 : ℝ)..1, q ε
        = (∫ ε in (-1 : ℝ)..b, q ε) + ∫ ε in b..1, q ε :=
          (intervalIntegral.integral_add_adjacent_intervals hint_m1b hint_b1).symm
      _ = ((∫ ε in (-1 : ℝ)..a, q ε) + ∫ ε in a..b, q ε) + ∫ ε in b..1, q ε := by
          rw [← intervalIntegral.integral_add_adjacent_intervals hint_m1a hint_ab]
  have hnonneg1 : 0 ≤ ∫ ε in (-1 : ℝ)..a, q ε :=
    intervalIntegral.integral_nonneg ha_lo fun ε _ ↦ sq_nonneg _
  have hnonneg3 : 0 ≤ ∫ ε in b..1, q ε :=
    intervalIntegral.integral_nonneg hb_hi fun ε _ ↦ sq_nonneg _
  have hmid : (b - a) * (q ε₀ / 2) ≤ ∫ ε in a..b, q ε := by
    have hconst : (b - a) * (q ε₀ / 2) = ∫ _ in a..b, q ε₀ / 2 := by
      rw [intervalIntegral.integral_const, smul_eq_mul]
    rw [hconst]
    refine intervalIntegral.integral_mono_on hab.le intervalIntegrable_const hint_ab fun ε hε ↦ ?_
    have hdist : dist ε ε₀ < δ := by
      rw [Real.dist_eq, abs_lt]
      have ha_le : ε₀ - δ / 2 ≤ ε := (le_max_right _ _).trans hε.1
      have hb_le : ε ≤ ε₀ + δ / 2 := hε.2.trans (min_le_right _ _)
      constructor <;> linarith
    have hclose := hδ (hsub_ab hε) hdist
    rw [Real.dist_eq, abs_lt] at hclose
    linarith [hclose.1]
  have hpos_mid : 0 < (b - a) * (q ε₀ / 2) := mul_pos (sub_pos.mpr hab) (half_pos hq_pos)
  linarith [hint_zero, hsplit]

/-- The `k`-th vector-valued Legendre moment
`m_k = ∫_{-1}^1 f(ε) P_k(ε) dε ∈ EuclideanSpace ℝ ι` of an ensemble state profile
`f : ℝ → EuclideanSpace ℝ ι`. -/
def vecLegendreMoment {ι : Type*} (f : ℝ → EuclideanSpace ℝ ι) (k : ℕ) :
    EuclideanSpace ℝ ι :=
  WithLp.toLp 2 fun i ↦ ∫ ε in (-1 : ℝ)..1, f ε i * normLegendre k ε

/-- Definitional expansion of `vecLegendreMoment`. -/
theorem vecLegendreMoment_def {ι : Type*} (f : ℝ → EuclideanSpace ℝ ι) (k : ℕ) :
    vecLegendreMoment f k =
      WithLp.toLp 2 fun i ↦ ∫ ε in (-1 : ℝ)..1, f ε i * normLegendre k ε :=
  (rfl)

/-- Coordinate evaluation of `vecLegendreMoment`. -/
@[simp, grind =]
theorem vecLegendreMoment_apply {ι : Type*} (f : ℝ → EuclideanSpace ℝ ι) (k : ℕ) (i : ι) :
    vecLegendreMoment f k i = ∫ ε in (-1 : ℝ)..1, f ε i * normLegendre k ε :=
  (rfl)

/-- Vector Legendre moments of the identically zero profile vanish. -/
@[simp]
theorem vecLegendreMoment_zero {ι : Type*} (k : ℕ) :
    vecLegendreMoment (0 : ℝ → EuclideanSpace ℝ ι) k = 0 := by
  ext i
  simp

/-- Zeroth Legendre moment of a constant vector profile `ε ↦ v`:
`vecLegendreMoment (fun _ ↦ v) 0 = √2 • v`. -/
@[simp]
theorem vecLegendreMoment_const_zero {ι : Type*} (v : EuclideanSpace ℝ ι) :
    vecLegendreMoment (fun _ ↦ v) 0 = Real.sqrt 2 • v := by
  ext i
  rw [vecLegendreMoment_apply, PiLp.smul_apply, smul_eq_mul,
    intervalIntegral.integral_const_mul, integral_normLegendre_zero_val, mul_comm]

/-- Higher Legendre moments (`0 < k`) of any constant vector profile `ε ↦ v` vanish identically. -/
theorem vecLegendreMoment_const_of_pos {ι : Type*} (v : EuclideanSpace ℝ ι) {k : ℕ}
    (hk : 0 < k) :
    vecLegendreMoment (fun _ ↦ v) k = 0 := by
  ext i
  rw [vecLegendreMoment_apply, intervalIntegral.integral_const_mul,
    integral_normLegendre_eq_zero_of_pos hk, mul_zero, PiLp.zero_apply]

/-- Scalar-multiplication linearity of `vecLegendreMoment`. -/
theorem vecLegendreMoment_smul {ι : Type*} (c : ℝ) (f : ℝ → EuclideanSpace ℝ ι) (k : ℕ) :
    vecLegendreMoment (fun ε ↦ c • f ε) k = c • vecLegendreMoment f k := by
  ext i
  simp only [vecLegendreMoment_apply, PiLp.smul_apply, smul_eq_mul, mul_assoc,
    intervalIntegral.integral_const_mul]

/-- Negation linearity of `vecLegendreMoment`. -/
theorem vecLegendreMoment_neg {ι : Type*} (f : ℝ → EuclideanSpace ℝ ι) (k : ℕ) :
    vecLegendreMoment (fun ε ↦ -f ε) k = -vecLegendreMoment f k := by
  ext i
  simp only [vecLegendreMoment_apply, PiLp.neg_apply, neg_mul, intervalIntegral.integral_neg]

private lemma intervalIntegrable_coord_mul_normLegendre {ι : Type*}
    {f : ℝ → EuclideanSpace ℝ ι} (hf : ContinuousOn f (Icc (-1 : ℝ) 1)) (i : ι) (k : ℕ) :
    IntervalIntegrable (fun ε ↦ f ε i * normLegendre k ε) volume (-1) 1 := by
  have hci : ContinuousOn (fun ε ↦ f ε i) (Icc (-1 : ℝ) 1) :=
    (PiLp.continuous_apply 2 (fun _ : ι ↦ ℝ) i).comp_continuousOn hf
  exact (hci.mul (continuousOn_normLegendre k)).intervalIntegrable_of_Icc (by norm_num)

/-- Additivity of `vecLegendreMoment` for profiles continuous on `[-1, 1]`. -/
theorem vecLegendreMoment_add {ι : Type*} {f g : ℝ → EuclideanSpace ℝ ι}
    (hf : ContinuousOn f (Icc (-1 : ℝ) 1)) (hg : ContinuousOn g (Icc (-1 : ℝ) 1)) (k : ℕ) :
    vecLegendreMoment (fun ε ↦ f ε + g ε) k =
      vecLegendreMoment f k + vecLegendreMoment g k := by
  ext i
  simp only [vecLegendreMoment_apply, PiLp.add_apply, add_mul]
  exact intervalIntegral.integral_add (intervalIntegrable_coord_mul_normLegendre hf i k)
    (intervalIntegrable_coord_mul_normLegendre hg i k)

/-- Subtraction linearity of `vecLegendreMoment` for profiles continuous on `[-1, 1]`. -/
theorem vecLegendreMoment_sub {ι : Type*} {f g : ℝ → EuclideanSpace ℝ ι}
    (hf : ContinuousOn f (Icc (-1 : ℝ) 1)) (hg : ContinuousOn g (Icc (-1 : ℝ) 1)) (k : ℕ) :
    vecLegendreMoment (fun ε ↦ f ε - g ε) k =
      vecLegendreMoment f k - vecLegendreMoment g k := by
  ext i
  simp only [vecLegendreMoment_apply, PiLp.sub_apply, sub_mul]
  exact intervalIntegral.integral_sub (intervalIntegrable_coord_mul_normLegendre hf i k)
    (intervalIntegrable_coord_mul_normLegendre hg i k)

/-- Commutation of `vecLegendreMoment` with parameter-independent matrix multiplication `M *ᵥ ·`
for any profile continuous on `[-1, 1]`. -/
theorem vecLegendreMoment_mulVec {ι κ : Type*} [Fintype ι] (M : Matrix κ ι ℝ)
    {f : ℝ → EuclideanSpace ℝ ι} (hf : ContinuousOn f (Icc (-1 : ℝ) 1)) (k : ℕ) :
    vecLegendreMoment (fun ε ↦ WithLp.toLp 2 (M *ᵥ (f ε).ofLp)) k =
      WithLp.toLp 2 (M *ᵥ (vecLegendreMoment f k).ofLp) := by
  ext j
  simp only [vecLegendreMoment_apply, Matrix.mulVec, dotProduct, Finset.sum_mul]
  rw [intervalIntegral.integral_finsetSum]
  · refine sum_congr rfl fun i _ ↦ ?_
    simp only [mul_assoc, intervalIntegral.integral_const_mul]
  · intro i _
    simpa only [mul_assoc] using
      (intervalIntegrable_coord_mul_normLegendre hf i k).const_mul (M j i)

/-- Commutation of `vecLegendreMoment` with any parameter-independent continuous linear map
`L : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ κ` on finite-dimensional domain `ι` for profiles
continuous on `[-1, 1]`. -/
theorem vecLegendreMoment_comp_continuousLinearMap {ι κ : Type*} [Finite ι]
    (L : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ κ)
    {f : ℝ → EuclideanSpace ℝ ι} (hf : ContinuousOn f (Icc (-1 : ℝ) 1)) (k : ℕ) :
    vecLegendreMoment (fun ε ↦ L (f ε)) k = L (vecLegendreMoment f k) := by
  classical
  let _ : Fintype ι := Fintype.ofFinite ι
  have hexp : ∀ x : EuclideanSpace ℝ ι,
      x = ∑ i : ι, x i • PiLp.single 2 i (1 : ℝ) := fun x ↦ by
    ext i
    rw [euclideanSpace_sum_apply, sum_eq_single i]
    · rw [PiLp.smul_apply, PiLp.single_eq_same, smul_eq_mul, mul_one]
    · intro i' _ hi'
      rw [PiLp.smul_apply, PiLp.single_apply, ite_eq_right hi'.symm, smul_zero]
    · intro hmem
      exact absurd (Finset.mem_univ i) hmem
  ext j
  have hlhs : (fun ε : ℝ ↦ L (f ε) j * normLegendre k ε) =
      fun ε : ℝ ↦ ∑ i : ι, L (PiLp.single 2 i (1 : ℝ)) j * (f ε i * normLegendre k ε) := by
    ext ε
    conv_lhs => rw [hexp (f ε), map_sum, euclideanSpace_sum_apply, Finset.sum_mul]
    refine sum_congr rfl fun i _ ↦ ?_
    rw [map_smul, PiLp.smul_apply, smul_eq_mul]
    ring
  rw [vecLegendreMoment_apply, hlhs, intervalIntegral.integral_finsetSum]
  · conv_rhs => rw [hexp (vecLegendreMoment f k), map_sum, euclideanSpace_sum_apply]
    refine sum_congr rfl fun i _ ↦ ?_
    rw [intervalIntegral.integral_const_mul, map_smul, PiLp.smul_apply, smul_eq_mul,
      vecLegendreMoment_apply, mul_comm]
  · intro i _
    exact (intervalIntegrable_coord_mul_normLegendre hf i k).const_mul
      (L (PiLp.single 2 i (1 : ℝ)) j)

/-- **Vector-valued Parseval identity** (`HasSum` form): for `f : ℝ → EuclideanSpace ℝ ι`
continuous on `[-1, 1]`, `∑_{k=0}^∞ ‖vecLegendreMoment f k‖^2 = ∫_{-1}^1 ‖f(ε)‖^2 dε`. -/
theorem hasSum_norm_sq_vecLegendreMoment {ι : Type*} [Fintype ι]
    {f : ℝ → EuclideanSpace ℝ ι} (hf : ContinuousOn f (Icc (-1 : ℝ) 1)) :
    HasSum (fun k : ℕ ↦ ‖vecLegendreMoment f k‖ ^ 2) (∫ ε in (-1 : ℝ)..1, ‖f ε‖ ^ 2) := by
  have hsum := hasSum_finset_sum (univ : Finset ι)
    (fun i k ↦ (vecLegendreMoment f k i) ^ 2)
    (fun i ↦ ∫ ε in (-1 : ℝ)..1, (f ε i) ^ 2) fun i _ ↦ by
      have hci : ContinuousOn (fun ε ↦ f ε i) (Icc (-1 : ℝ) 1) :=
        (PiLp.continuous_apply 2 (fun _ : ι ↦ ℝ) i).comp_continuousOn hf
      simpa only [vecLegendreMoment_apply] using
        hasSum_sq_integral_normLegendre_of_continuousOn hci
  have hrhs : (∑ i : ι, ∫ ε in (-1 : ℝ)..1, (f ε i) ^ 2) =
      ∫ ε in (-1 : ℝ)..1, ‖f ε‖ ^ 2 := by
    rw [← intervalIntegral.integral_finsetSum]
    · refine intervalIntegral.integral_congr fun ε _ ↦ ?_
      exact (EuclideanSpace.real_norm_sq_eq (f ε)).symm
    · intro i _
      have hci : ContinuousOn (fun ε ↦ f ε i) (Icc (-1 : ℝ) 1) :=
        (PiLp.continuous_apply 2 (fun _ : ι ↦ ℝ) i).comp_continuousOn hf
      exact (hci.pow 2).intervalIntegrable_of_Icc (by norm_num)
  rw [hrhs] at hsum
  exact hsum.congr_fun fun k ↦ EuclideanSpace.real_norm_sq_eq (vecLegendreMoment f k)

/-- Summability of squared Euclidean norms `k ↦ ‖vecLegendreMoment f k‖ ^ 2` for any profile
`f : ℝ → EuclideanSpace ℝ ι` continuous on `[-1, 1]`. -/
theorem summable_norm_sq_vecLegendreMoment {ι : Type*} [Fintype ι]
    {f : ℝ → EuclideanSpace ℝ ι} (hf : ContinuousOn f (Icc (-1 : ℝ) 1)) :
    Summable (fun k : ℕ ↦ ‖vecLegendreMoment f k‖ ^ 2) :=
  (hasSum_norm_sq_vecLegendreMoment hf).summable

/-- **Vector-valued Parseval `L²([-1, 1]) ≃ ℓ²(ℕ)` isometry**:
`(∑' k : ℕ, ‖vecLegendreMoment f k‖ ^ 2) = ∫ ε in (-1 : ℝ)..1, ‖f ε‖ ^ 2` for any profile
`f : ℝ → EuclideanSpace ℝ ι` continuous on `[-1, 1]`. -/
theorem tsum_norm_sq_vecLegendreMoment {ι : Type*} [Fintype ι]
    {f : ℝ → EuclideanSpace ℝ ι} (hf : ContinuousOn f (Icc (-1 : ℝ) 1)) :
    (∑' k : ℕ, ‖vecLegendreMoment f k‖ ^ 2) = ∫ ε in (-1 : ℝ)..1, ‖f ε‖ ^ 2 :=
  (hasSum_norm_sq_vecLegendreMoment hf).tsum_eq

/-- **Vector-valued Bessel inequality** for truncated Legendre moment sums of order `N`. -/
theorem sum_norm_sq_vecLegendreMoment_le {ι : Type*} [Fintype ι]
    {f : ℝ → EuclideanSpace ℝ ι} (hf : ContinuousOn f (Icc (-1 : ℝ) 1)) (N : ℕ) :
    (∑ k ∈ range N, ‖vecLegendreMoment f k‖ ^ 2) ≤ ∫ ε in (-1 : ℝ)..1, ‖f ε‖ ^ 2 := by
  rw [← tsum_norm_sq_vecLegendreMoment hf]
  exact (summable_norm_sq_vecLegendreMoment hf).sum_le_tsum (range N) fun _ _ ↦ sq_nonneg _

/-- Single-mode squared-norm Bessel bound `‖vecLegendreMoment f k‖ ^ 2 ≤ ∫_{-1}^1 ‖f ε‖ ^ 2 dε`.
-/
theorem norm_sq_vecLegendreMoment_le {ι : Type*} [Fintype ι]
    {f : ℝ → EuclideanSpace ℝ ι} (hf : ContinuousOn f (Icc (-1 : ℝ) 1)) (k : ℕ) :
    ‖vecLegendreMoment f k‖ ^ 2 ≤ ∫ ε in (-1 : ℝ)..1, ‖f ε‖ ^ 2 := by
  have h := sum_norm_sq_vecLegendreMoment_le hf (k + 1)
  rw [sum_range_succ] at h
  exact le_trans (le_add_of_nonneg_left (sum_nonneg fun _ _ ↦ sq_nonneg _)) h

/-- Single-mode norm bound `‖vecLegendreMoment f k‖ ≤ √(∫_{-1}^1 ‖f ε‖ ^ 2 dε)`. -/
theorem norm_vecLegendreMoment_le {ι : Type*} [Fintype ι]
    {f : ℝ → EuclideanSpace ℝ ι} (hf : ContinuousOn f (Icc (-1 : ℝ) 1)) (k : ℕ) :
    ‖vecLegendreMoment f k‖ ≤ Real.sqrt (∫ ε in (-1 : ℝ)..1, ‖f ε‖ ^ 2) := by
  rw [← Real.sqrt_sq (norm_nonneg (vecLegendreMoment f k))]
  exact Real.sqrt_le_sqrt (norm_sq_vecLegendreMoment_le hf k)

/-- **Completeness of vector Legendre moments on `[-1, 1]`**: if `f : ℝ → EuclideanSpace ℝ ι`
is continuous on `[-1, 1]` and all its Legendre moments `vecLegendreMoment f k` vanish, then
`f ε = 0` for every `ε ∈ [-1, 1]`. -/
theorem eq_zero_on_Icc_of_forall_vecLegendreMoment_eq_zero {ι : Type*}
    {f : ℝ → EuclideanSpace ℝ ι} (hf : ContinuousOn f (Icc (-1 : ℝ) 1))
    (hzero : ∀ k : ℕ, vecLegendreMoment f k = 0) :
    ∀ ε ∈ Icc (-1 : ℝ) 1, f ε = 0 := by
  intro ε hε
  ext i
  have hci : ContinuousOn (fun s ↦ f s i) (Icc (-1 : ℝ) 1) :=
    (PiLp.continuous_apply 2 (fun _ : ι ↦ ℝ) i).comp_continuousOn hf
  exact eq_zero_on_Icc_of_forall_integral_normLegendre_eq_zero hci
    (fun k ↦ by rw [← vecLegendreMoment_apply, hzero k, PiLp.zero_apply])
    ε hε

/-- **Uniqueness of continuous profiles from Legendre moments**: two continuous profiles on
`[-1, 1]` with identical Legendre moments at all orders agree pointwise on `[-1, 1]`. -/
theorem eq_on_Icc_of_forall_vecLegendreMoment_eq {ι : Type*}
    {f g : ℝ → EuclideanSpace ℝ ι} (hf : ContinuousOn f (Icc (-1 : ℝ) 1))
    (hg : ContinuousOn g (Icc (-1 : ℝ) 1))
    (heq : ∀ k : ℕ, vecLegendreMoment f k = vecLegendreMoment g k) :
    ∀ ε ∈ Icc (-1 : ℝ) 1, f ε = g ε := by
  intro ε hε
  ext i
  have hfi : ContinuousOn (fun s ↦ f s i) (Icc (-1 : ℝ) 1) :=
    (PiLp.continuous_apply 2 (fun _ : ι ↦ ℝ) i).comp_continuousOn hf
  have hgi : ContinuousOn (fun s ↦ g s i) (Icc (-1 : ℝ) 1) :=
    (PiLp.continuous_apply 2 (fun _ : ι ↦ ℝ) i).comp_continuousOn hg
  have hzero := eq_zero_on_Icc_of_forall_integral_normLegendre_eq_zero (hfi.sub hgi) fun k ↦ by
    have hdiff := congrArg (fun v : EuclideanSpace ℝ ι ↦ v i) (vecLegendreMoment_sub hf hg k)
    rw [heq k, sub_self, PiLp.zero_apply, vecLegendreMoment_apply] at hdiff
    exact hdiff
  exact sub_eq_zero.mp (hzero ε hε)

/-- **Parameter-multiplication moment identity at order `0`**:
`vecLegendreMoment (fun ε ↦ ε • f ε) 0 = legendreRecC 0 • vecLegendreMoment f 1`. -/
theorem vecLegendreMoment_mul_param_zero {ι : Type*} (f : ℝ → EuclideanSpace ℝ ι) :
    vecLegendreMoment (fun ε ↦ ε • f ε) 0 = legendreRecC 0 • vecLegendreMoment f 1 := by
  ext i
  rw [vecLegendreMoment_apply, PiLp.smul_apply, vecLegendreMoment_apply, smul_eq_mul,
    ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun ε _ ↦ ?_
  rw [PiLp.smul_apply, smul_eq_mul]
  calc ε * f ε i * normLegendre 0 ε
      = f ε i * (ε * normLegendre 0 ε) := by ring
    _ = f ε i * (legendreRecC 0 * normLegendre 1 ε) := by rw [mul_normLegendre_zero]
    _ = legendreRecC 0 * (f ε i * normLegendre 1 ε) := by ring

/-- **Parameter-multiplication moment identity at order `k + 1`**: for any profile
`f : ℝ → EuclideanSpace ℝ ι` continuous on `[-1, 1]`,
`vecLegendreMoment (fun ε ↦ ε • f ε) (k + 1) = c_k • m_k + c_{k + 1} • m_{k + 2}`. -/
theorem vecLegendreMoment_mul_param_succ {ι : Type*}
    {f : ℝ → EuclideanSpace ℝ ι} (hf : ContinuousOn f (Icc (-1 : ℝ) 1)) (k : ℕ) :
    vecLegendreMoment (fun ε ↦ ε • f ε) (k + 1) =
      legendreRecC k • vecLegendreMoment f k +
        legendreRecC (k + 1) • vecLegendreMoment f (k + 2) := by
  ext i
  rw [vecLegendreMoment_apply, PiLp.add_apply, PiLp.smul_apply, PiLp.smul_apply,
    vecLegendreMoment_apply, vecLegendreMoment_apply, smul_eq_mul, smul_eq_mul,
    ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_add
      ((intervalIntegrable_coord_mul_normLegendre hf i k).const_mul _)
      ((intervalIntegrable_coord_mul_normLegendre hf i (k + 2)).const_mul _)]
  refine intervalIntegral.integral_congr fun ε _ ↦ ?_
  rw [PiLp.smul_apply, smul_eq_mul]
  calc ε * f ε i * normLegendre (k + 1) ε
      = f ε i * (ε * normLegendre (k + 1) ε) := by ring
    _ = f ε i * (legendreRecC k * normLegendre k ε +
          legendreRecC (k + 1) * normLegendre (k + 2) ε) := by rw [mul_normLegendre_succ]
    _ = legendreRecC k * (f ε i * normLegendre k ε) +
          legendreRecC (k + 1) * (f ε i * normLegendre (k + 2) ε) := by ring

/-- Unified parameter-multiplication moment recurrence for all `k : ℕ`. -/
theorem vecLegendreMoment_mul_param {ι : Type*}
    {f : ℝ → EuclideanSpace ℝ ι} (hf : ContinuousOn f (Icc (-1 : ℝ) 1)) (k : ℕ) :
    vecLegendreMoment (fun ε ↦ ε • f ε) k =
      (if k = 0 then 0 else legendreRecC (k - 1) • vecLegendreMoment f (k - 1)) +
        legendreRecC k • vecLegendreMoment f (k + 1) := by
  cases k with
  | zero =>
    rw [ite_eq_left rfl, zero_add]
    exact vecLegendreMoment_mul_param_zero f
  | succ m =>
    rw [ite_eq_right (Nat.succ_ne_zero m), Nat.add_sub_cancel]
    exact vecLegendreMoment_mul_param_succ hf m

end LegendreMoments

/-! ### 4. Truncated Jacobi Moment Coupling Matrix `\mathcal{C}(N)` -/

section CouplingMatrix

private lemma continuous_sum_univ {α : Type*} [Fintype α] (g : α → ℝ → ℝ)
    (hg : ∀ a, Continuous (g a)) :
    Continuous (fun x ↦ ∑ a : α, g a x) := by
  classical
  have hind : ∀ s : Finset α, Continuous (fun x ↦ ∑ a ∈ s, g a x) := fun s ↦ by
    induction s using Finset.induction_on with
    | empty => simpa using continuous_const
    | insert a s ha ih =>
      simp_rw [Finset.sum_insert ha]
      exact (hg a).add ih
  exact hind Finset.univ

/-- The `N × N` symmetric tridiagonal Jacobi moment coupling matrix `\mathcal{C}(N)` with zero
diagonal and off-diagonal entries `legendreRecC 0, ..., legendreRecC (N - 2)`. -/
def legendreCouplingMatrix (N : ℕ) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun i j ↦
    if i.1 + 1 = j.1 then legendreRecC i.1
    else if j.1 + 1 = i.1 then legendreRecC j.1
    else 0

/-- Definitional expansion of `legendreCouplingMatrix`. -/
theorem legendreCouplingMatrix_def (N : ℕ) :
    legendreCouplingMatrix N =
      Matrix.of fun i j ↦
        if i.1 + 1 = j.1 then legendreRecC i.1
        else if j.1 + 1 = i.1 then legendreRecC j.1
        else 0 :=
  (rfl)

/-- Entrywise formula for `legendreCouplingMatrix N`. -/
@[grind =]
theorem legendreCouplingMatrix_apply (N : ℕ) (i j : Fin N) :
    legendreCouplingMatrix N i j =
      if i.1 + 1 = j.1 then legendreRecC i.1
      else if j.1 + 1 = i.1 then legendreRecC j.1
      else 0 :=
  (rfl)

/-- Diagonal entries of `legendreCouplingMatrix N` vanish. -/
@[simp]
theorem legendreCouplingMatrix_diag (N : ℕ) (i : Fin N) :
    legendreCouplingMatrix N i i = 0 := by
  rw [legendreCouplingMatrix_apply, ite_eq_right (by omega), ite_eq_right (by omega)]

/-- Superdiagonal entries of `legendreCouplingMatrix N` (`i + 1 = j`) equal `legendreRecC i`. -/
theorem legendreCouplingMatrix_superdiag {N : ℕ} (i j : Fin N) (h : i.1 + 1 = j.1) :
    legendreCouplingMatrix N i j = legendreRecC i.1 := by
  rw [legendreCouplingMatrix_apply, ite_eq_left h]

/-- Subdiagonal entries of `legendreCouplingMatrix N` (`j + 1 = i`) equal `legendreRecC j`. -/
theorem legendreCouplingMatrix_subdiag {N : ℕ} (i j : Fin N) (h : j.1 + 1 = i.1) :
    legendreCouplingMatrix N i j = legendreRecC j.1 := by
  rw [legendreCouplingMatrix_apply, ite_eq_right (by omega), ite_eq_left h]

/-- Entries of `legendreCouplingMatrix N` outside the first super- and subdiagonal vanish. -/
theorem legendreCouplingMatrix_eq_zero_of_ne {N : ℕ} (i j : Fin N)
    (h1 : i.1 + 1 ≠ j.1) (h2 : j.1 + 1 ≠ i.1) :
    legendreCouplingMatrix N i j = 0 := by
  rw [legendreCouplingMatrix_apply, ite_eq_right h1, ite_eq_right h2]

/-- Entrywise symmetry `legendreCouplingMatrix N i j = legendreCouplingMatrix N j i`. -/
theorem legendreCouplingMatrix_symm (N : ℕ) (i j : Fin N) :
    legendreCouplingMatrix N i j = legendreCouplingMatrix N j i := by
  rw [legendreCouplingMatrix_apply, legendreCouplingMatrix_apply]
  by_cases h1 : i.1 + 1 = j.1
  · rw [ite_eq_left h1, ite_eq_right (by omega), ite_eq_left h1]
  · by_cases h2 : j.1 + 1 = i.1
    · rw [ite_eq_right h1, ite_eq_left h2, ite_eq_left h2]
    · rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right h2, ite_eq_right h1]

/-- Transpose invariance `(legendreCouplingMatrix N)ᵀ = legendreCouplingMatrix N`. -/
@[simp]
theorem transpose_legendreCouplingMatrix (N : ℕ) :
    (legendreCouplingMatrix N)ᵀ = legendreCouplingMatrix N := by
  ext i j
  exact legendreCouplingMatrix_symm N j i

/-- Symmetry `(legendreCouplingMatrix N).IsSymm` for every truncation order `N : ℕ`. -/
theorem isSymm_legendreCouplingMatrix (N : ℕ) :
    (legendreCouplingMatrix N).IsSymm :=
  transpose_legendreCouplingMatrix N

/-- Exact coordinate formula for `(legendreCouplingMatrix N *ᵥ v) j` on any vector
`v : Fin N → ℝ`. -/
theorem legendreCouplingMatrix_mulVec_apply {N : ℕ} (v : Fin N → ℝ) (j : Fin N) :
    (legendreCouplingMatrix N *ᵥ v) j =
      (if hj0 : j.1 = 0 then 0 else legendreRecC (j.1 - 1) * v ⟨j.1 - 1, by omega⟩) +
        (if hjN : j.1 + 1 < N then legendreRecC j.1 * v ⟨j.1 + 1, hjN⟩ else 0) := by
  rw [Matrix.mulVec, dotProduct]
  have hsplit : ∀ k : Fin N,
      legendreCouplingMatrix N j k * v k =
        (if k.1 + 1 = j.1 then legendreRecC k.1 * v k else 0) +
          (if j.1 + 1 = k.1 then legendreRecC j.1 * v k else 0) := fun k ↦ by
    rw [legendreCouplingMatrix_apply]
    by_cases h1 : j.1 + 1 = k.1
    · rw [ite_eq_left h1, ite_eq_right (by omega), zero_add, ite_eq_left h1]
    · by_cases h2 : k.1 + 1 = j.1
      · rw [ite_eq_right h1, ite_eq_left h2, ite_eq_left h2, ite_eq_right h1, add_zero]
      · rw [ite_eq_right h1, ite_eq_right h2, zero_mul, ite_eq_right h2, ite_eq_right h1,
          add_zero]
  simp_rw [hsplit]
  rw [Finset.sum_add_distrib]
  congr 1
  · split_ifs with hj0
    · refine sum_eq_zero fun k _ ↦ ite_eq_right (by omega)
    · rw [sum_eq_single ⟨j.1 - 1, by omega⟩]
      · simp [show j.1 - 1 + 1 = j.1 by omega]
      · intro k _ hk
        exact ite_eq_right fun hkj ↦ hk (Fin.ext (by dsimp; omega))
      · intro hmem
        exact absurd (Finset.mem_univ _) hmem
  · split_ifs with hjN
    · rw [sum_eq_single ⟨j.1 + 1, hjN⟩]
      · simp
      · intro k _ hk
        exact ite_eq_right fun hjk ↦ hk (Fin.ext (by dsimp; omega))
      · intro hmem
        exact absurd (Finset.mem_univ _) hmem
    · refine sum_eq_zero fun k _ ↦ ite_eq_right (by omega)

/-- Action of `legendreCouplingMatrix N` on a truncated sequence `i ↦ m i` at an interior index
`j.1 + 1 < N`, reproducing the full three-term recurrence combination
`c_{j - 1} m_{j - 1} + c_j m_{j + 1}`. -/
theorem legendreCouplingMatrix_mulVec_interior {N : ℕ} (m : ℕ → ℝ) (j : Fin N)
    (hj : j.1 + 1 < N) :
    (legendreCouplingMatrix N *ᵥ fun i : Fin N ↦ m i.1) j =
      (if j.1 = 0 then 0 else legendreRecC (j.1 - 1) * m (j.1 - 1)) +
        legendreRecC j.1 * m (j.1 + 1) := by
  rw [legendreCouplingMatrix_mulVec_apply]
  simp only [hj, ↓reduceDIte]
  split_ifs with hj0 <;> rfl

/-- Action of `legendreCouplingMatrix N` on a truncated sequence `i ↦ m i` at the boundary index
`j.1 + 1 = N`, dropping the truncated `m_N` mode. -/
theorem legendreCouplingMatrix_mulVec_last {N : ℕ} (m : ℕ → ℝ) (j : Fin N)
    (hj : j.1 + 1 = N) :
    (legendreCouplingMatrix N *ᵥ fun i : Fin N ↦ m i.1) j =
      if j.1 = 0 then 0 else legendreRecC (j.1 - 1) * m (j.1 - 1) := by
  have hj_not : ¬ j.1 + 1 < N := by omega
  rw [legendreCouplingMatrix_mulVec_apply]
  simp only [hj_not, ↓reduceDIte, add_zero]
  split_ifs with hj0 <;> rfl

/-- Exact decomposition of the `j`-th parameter-multiplied vector Legendre moment (`j : Fin N`)
into the truncated coupling action `∑ k : Fin N, legendreCouplingMatrix N j k • m_k` plus the
boundary closure remainder `(if j.1 + 1 = N then c_j • m_N else 0)`. -/
theorem vecLegendreMoment_mul_param_eq_sum_legendreCouplingMatrix {ι : Type*}
    {N : ℕ} {f : ℝ → EuclideanSpace ℝ ι} (hf : ContinuousOn f (Icc (-1 : ℝ) 1)) (j : Fin N) :
    vecLegendreMoment (fun ε ↦ ε • f ε) j.1 =
      (∑ k : Fin N, legendreCouplingMatrix N j k • vecLegendreMoment f k.1) +
        if j.1 + 1 = N then legendreRecC j.1 • vecLegendreMoment f N else 0 := by
  ext i
  have hcoord : (∑ k : Fin N, legendreCouplingMatrix N j k • vecLegendreMoment f k.1) i =
      (legendreCouplingMatrix N *ᵥ fun k : Fin N ↦ vecLegendreMoment f k.1 i) j := by
    rw [euclideanSpace_sum_apply, Matrix.mulVec, dotProduct]
    refine sum_congr rfl fun k _ ↦ ?_
    rw [PiLp.smul_apply, smul_eq_mul]
  rw [PiLp.add_apply, hcoord, vecLegendreMoment_mul_param hf j.1, PiLp.add_apply]
  by_cases hjN : j.1 + 1 < N
  · have hj_ne : j.1 + 1 ≠ N := by omega
    simp only [hj_ne, ↓reduceIte, PiLp.zero_apply, add_zero]
    rw [legendreCouplingMatrix_mulVec_interior (fun n ↦ vecLegendreMoment f n i) j hjN]
    split_ifs with hj0 <;> simp [PiLp.smul_apply]
  · have hj_eq : j.1 + 1 = N := by omega
    simp only [hj_eq, ↓reduceIte]
    rw [legendreCouplingMatrix_mulVec_last (fun n ↦ vecLegendreMoment f n i) j hj_eq,
      show vecLegendreMoment f N = vecLegendreMoment f (j.1 + 1) by rw [hj_eq]]
    split_ifs with hj0 <;> simp [PiLp.smul_apply]

/-- At every interior mode `j.1 + 1 < N`, the parameter-multiplied vector Legendre moment equals
`∑ k : Fin N, legendreCouplingMatrix N j k • vecLegendreMoment f k.1` with zero truncation error.
-/
theorem vecLegendreMoment_mul_param_eq_sum_legendreCouplingMatrix_of_lt {ι : Type*}
    {N : ℕ} {f : ℝ → EuclideanSpace ℝ ι} (hf : ContinuousOn f (Icc (-1 : ℝ) 1))
    (j : Fin N) (hj : j.1 + 1 < N) :
    vecLegendreMoment (fun ε ↦ ε • f ε) j.1 =
      ∑ k : Fin N, legendreCouplingMatrix N j k • vecLegendreMoment f k.1 := by
  have hj_ne : j.1 + 1 ≠ N := by omega
  rw [vecLegendreMoment_mul_param_eq_sum_legendreCouplingMatrix hf j, ite_eq_right hj_ne, add_zero]

/-- **Squared `ℓ²` operator norm bound** for `legendreCouplingMatrix N`: for every `N : ℕ` and
`v : EuclideanSpace ℝ (Fin N)`,
`‖WithLp.toLp 2 (legendreCouplingMatrix N *ᵥ v.ofLp)‖ ^ 2 ≤ ‖v‖ ^ 2`, proved by realizing
`legendreCouplingMatrix N` as the compression of multiplication by `ε ∈ [-1, 1]` onto
`span {P_0, ..., P_{N - 1}} ⊂ L²([-1, 1])`. -/
theorem norm_sq_legendreCouplingMatrix_mulVec_le (N : ℕ) (v : EuclideanSpace ℝ (Fin N)) :
    ‖(WithLp.toLp 2 (legendreCouplingMatrix N *ᵥ v.ofLp) : EuclideanSpace ℝ (Fin N))‖ ^ 2 ≤
      ‖v‖ ^ 2 := by
  let p : ℝ → ℝ := fun ε ↦ ∑ i : Fin N, v i * normLegendre i.1 ε
  have hp_cont : Continuous p :=
    continuous_sum_univ (fun i ε ↦ v i * normLegendre i.1 ε) fun i ↦
      continuous_const.mul (continuous_normLegendre i.1)
  have h_mom : ∀ m : ℕ,
      (∫ ε in (-1 : ℝ)..1, p ε * normLegendre m ε) = if hm : m < N then v ⟨m, hm⟩ else 0 := by
    intro m
    have hexp : (fun ε : ℝ ↦ p ε * normLegendre m ε) =
        fun ε : ℝ ↦ ∑ i : Fin N, v i * (normLegendre i.1 ε * normLegendre m ε) := by
      ext ε
      simp only [p, Finset.sum_mul, mul_assoc]
    rw [hexp, intervalIntegral.integral_finsetSum]
    · simp_rw [intervalIntegral.integral_const_mul, integral_normLegendre_mul]
      split_ifs with hm
      · rw [sum_eq_single ⟨m, hm⟩]
        · simp
        · intro i _ hi
          rw [ite_eq_right (fun h ↦ hi (Fin.ext h)), mul_zero]
        · intro hmem
          exact absurd (Finset.mem_univ _) hmem
      · refine sum_eq_zero fun i _ ↦ ?_
        rw [ite_eq_right (by omega), mul_zero]
    · intro i _
      exact ((continuous_normLegendre i.1).mul (continuous_normLegendre m)).continuousOn
        |>.intervalIntegrable_of_Icc (by norm_num) |>.const_mul (v i)
  have hp_norm : ∫ ε in (-1 : ℝ)..1, p ε ^ 2 = ‖v‖ ^ 2 := by
    have hexp : (fun ε : ℝ ↦ p ε ^ 2) =
        fun ε : ℝ ↦ ∑ i : Fin N, v i * (p ε * normLegendre i.1 ε) :=
      funext fun ε ↦ by
        rw [sq, mul_comm (p ε), Finset.sum_mul]
        refine sum_congr rfl fun i _ ↦ by ring
    rw [hexp, intervalIntegral.integral_finsetSum]
    · simp_rw [intervalIntegral.integral_const_mul, h_mom]
      rw [EuclideanSpace.real_norm_sq_eq]
      refine sum_congr rfl fun i _ ↦ ?_
      rw [dite_eq_left i.2, sq]
    · intro i _
      exact (hp_cont.mul (continuous_normLegendre i.1)).continuousOn
        |>.intervalIntegrable_of_Icc (by norm_num) |>.const_mul (v i)
  have h_mul_mom : ∀ j : Fin N,
      (∫ ε in (-1 : ℝ)..1, (ε * p ε) * normLegendre j.1 ε) =
        (legendreCouplingMatrix N *ᵥ v.ofLp) j := by
    intro j
    rw [legendreCouplingMatrix_mulVec_apply]
    by_cases hj0 : j.1 = 0
    · simp only [hj0, ↓reduceDIte, zero_add]
      have hcongr : (fun ε : ℝ ↦ (ε * p ε) * normLegendre 0 ε) =
          fun ε : ℝ ↦ legendreRecC 0 * (p ε * normLegendre 1 ε) := by
        ext ε
        calc (ε * p ε) * normLegendre 0 ε
            = p ε * (ε * normLegendre 0 ε) := by ring
          _ = p ε * (legendreRecC 0 * normLegendre 1 ε) := by rw [mul_normLegendre_zero]
          _ = legendreRecC 0 * (p ε * normLegendre 1 ε) := by ring
      rw [hcongr, intervalIntegral.integral_const_mul, h_mom 1]
      split_ifs with h1
      · rfl
      · exact mul_zero _
    · simp only [hj0, ↓reduceDIte]
      obtain ⟨k, hk⟩ : ∃ k : ℕ, j.1 = k + 1 := ⟨j.1 - 1, by omega⟩
      have hcongr : (fun ε : ℝ ↦ (ε * p ε) * normLegendre j.1 ε) =
          fun ε : ℝ ↦ legendreRecC k * (p ε * normLegendre k ε) +
            legendreRecC (k + 1) * (p ε * normLegendre (k + 2) ε) := by
        ext ε
        rw [hk]
        calc (ε * p ε) * normLegendre (k + 1) ε
            = p ε * (ε * normLegendre (k + 1) ε) := by ring
          _ = p ε * (legendreRecC k * normLegendre k ε +
                legendreRecC (k + 1) * normLegendre (k + 2) ε) := by rw [mul_normLegendre_succ]
          _ = _ := by ring
      have hint1 : IntervalIntegrable (fun ε ↦ legendreRecC k * (p ε * normLegendre k ε))
          volume (-1) 1 :=
        (hp_cont.mul (continuous_normLegendre k)).continuousOn
          |>.intervalIntegrable_of_Icc (by norm_num) |>.const_mul _
      have hint2 : IntervalIntegrable
          (fun ε ↦ legendreRecC (k + 1) * (p ε * normLegendre (k + 2) ε)) volume (-1) 1 :=
        (hp_cont.mul (continuous_normLegendre (k + 2))).continuousOn
          |>.intervalIntegrable_of_Icc (by norm_num) |>.const_mul _
      have hk_lt : k < N := by omega
      have hk_sub : j.1 - 1 = k := by omega
      have hk_add : j.1 + 1 = k + 2 := by omega
      rw [hcongr, intervalIntegral.integral_add hint1 hint2,
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
        h_mom k, h_mom (k + 2), dite_eq_left hk_lt]
      congr 1
      · simp_rw [hk_sub]
      · simp_rw [hk_add]
        split_ifs with hjN
        · congr 2
          exact hk.symm
        · exact mul_zero _
  have hbessel : ∑ j : Fin N, ((legendreCouplingMatrix N *ᵥ v.ofLp) j) ^ 2 ≤
      ∫ ε in (-1 : ℝ)..1, (ε * p ε) ^ 2 := by
    simp_rw [← h_mul_mom]
    rw [Fin.sum_univ_eq_sum_range (fun m ↦ (∫ ε in (-1 : ℝ)..1, (ε * p ε) * normLegendre m ε) ^ 2)]
    exact sum_range_sq_integral_normLegendre_le (continuous_id.mul hp_cont).continuousOn N
  have hdom : ∫ ε in (-1 : ℝ)..1, (ε * p ε) ^ 2 ≤ ∫ ε in (-1 : ℝ)..1, p ε ^ 2 := by
    refine intervalIntegral.integral_mono_on (by norm_num)
      (((continuous_id.mul hp_cont).pow 2).continuousOn.intervalIntegrable_of_Icc (by norm_num))
      ((hp_cont.pow 2).continuousOn.intervalIntegrable_of_Icc (by norm_num))
      fun ε hε ↦ ?_
    have hε_sq : ε ^ 2 ≤ 1 := by nlinarith [hε.1, hε.2]
    calc (ε * p ε) ^ 2 = ε ^ 2 * p ε ^ 2 := mul_pow ε (p ε) 2
      _ ≤ 1 * p ε ^ 2 := mul_le_mul_of_nonneg_right hε_sq (sq_nonneg (p ε))
      _ = p ε ^ 2 := one_mul _
  rw [EuclideanSpace.real_norm_sq_eq]
  simpa only [PiLp.toLp_apply, hp_norm] using hbessel.trans hdom

/-- **Sharp `ℓ²` spectral / operator bound** for the truncated Jacobi moment coupling matrix
`\mathcal{C}(N)`: for every `N : ℕ` and `v : EuclideanSpace ℝ (Fin N)`,
`‖WithLp.toLp 2 (legendreCouplingMatrix N *ᵥ v.ofLp)‖ ≤ ‖v‖`. -/
theorem norm_legendreCouplingMatrix_mulVec_le (N : ℕ) (v : EuclideanSpace ℝ (Fin N)) :
    ‖(WithLp.toLp 2 (legendreCouplingMatrix N *ᵥ v.ofLp) : EuclideanSpace ℝ (Fin N))‖ ≤ ‖v‖ :=
  (sq_le_sq₀ (norm_nonneg _) (norm_nonneg v)).mp
    (norm_sq_legendreCouplingMatrix_mulVec_le N v)

/-- **Numerical-range / quadratic-form bound** for `legendreCouplingMatrix N`:
`|v ⬝ᵥ (\mathcal{C}(N) *ᵥ v)| ≤ ‖v‖ ^ 2` for every `N : ℕ` and `v : EuclideanSpace ℝ (Fin N)`. -/
theorem abs_dotProduct_legendreCouplingMatrix_mulVec_le (N : ℕ)
    (v : EuclideanSpace ℝ (Fin N)) :
    |v.ofLp ⬝ᵥ (legendreCouplingMatrix N *ᵥ v.ofLp)| ≤ ‖v‖ ^ 2 := by
  let w : EuclideanSpace ℝ (Fin N) := WithLp.toLp 2 (legendreCouplingMatrix N *ᵥ v.ofLp)
  have hinner : v.ofLp ⬝ᵥ (legendreCouplingMatrix N *ᵥ v.ofLp) = inner ℝ w v := by
    rw [PiLp.inner_apply]
    simp [w, dotProduct, mul_comm]
  rw [hinner]
  calc |inner ℝ w v|
      ≤ ‖w‖ * ‖v‖ := abs_real_inner_le_norm w v
    _ ≤ ‖v‖ * ‖v‖ := mul_le_mul_of_nonneg_right (norm_legendreCouplingMatrix_mulVec_le N v)
        (norm_nonneg v)
    _ = ‖v‖ ^ 2 := (sq ‖v‖).symm

end CouplingMatrix

end Papers.arxiv_2309_08807
