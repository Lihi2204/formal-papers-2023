module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arian Eamaz, Farhang Yeganegi, Mojtaba
   Soltanalian, "Matrix Completion from One-Bit Dither Samples", arXiv:2310.03224 (v1),
   https://arxiv.org/abs/2310.03224. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.MatrixShrinkage
public import Papers.arxiv_2310_03224.Defs

/-!
# One-Bit Matrix Completion Operators, Gram Identities, and Feasible Sets

Measurement operator, signed threshold vector, transpose adjoint, Moore–Penrose pseudoinverse,
Gram and spectral-norm identities, noiseless and noisy nuclear-norm feasibility sets, strict
convexity of the regularized nuclear-norm objective, and relative reconstruction error for Arian
Eamaz, Farhang Yeganegi, and Mojtaba Soltanalian, *"Matrix Completion from One-Bit Dither
Samples"* (`arXiv:2310.03224v1`), under standard Lean axioms.

## Main declarations

- **Measurement operator, adjoint, pseudoinverse, and Gram identities**:
  `Papers.arxiv_2310_03224.oneBitMCOp`, `Papers.arxiv_2310_03224.oneBitThresholdVec`,
  `Papers.arxiv_2310_03224.oneBitMCAdjoint`, `Papers.arxiv_2310_03224.oneBitMCPseudoinv`,
  `Papers.arxiv_2310_03224.frobeniusBilin_oneBitMCAdjoint_left`,
  `Papers.arxiv_2310_03224.oneBitMCAdjoint_oneBitMCOp`,
  `Papers.arxiv_2310_03224.sum_sq_oneBitMCOp_eq`,
  `Papers.arxiv_2310_03224.sum_sq_oneBitMCOp_le`,
  `Papers.arxiv_2310_03224.sum_sq_oneBitMCOp_univ`,
  `Papers.arxiv_2310_03224.oneBitMCPseudoinv_oneBitMCOp`,
  `Papers.arxiv_2310_03224.oneBitMCOp_oneBitMCPseudoinv_oneBitMCOp`,
  `Papers.arxiv_2310_03224.sq_frobeniusNorm_oneBitMCAdjoint_le`,
  `Papers.arxiv_2310_03224.sq_frobeniusNorm_oneBitMCPseudoinv_le`.
- **Feasible sets, nuclear-norm objectives, and relative reconstruction error**:
  `Papers.arxiv_2310_03224.oneBitFeasibleSet`,
  `Papers.arxiv_2310_03224.convex_oneBitFeasibleSet`,
  `Papers.arxiv_2310_03224.oneBitRegularizedObj`,
  `Papers.arxiv_2310_03224.strictConvexOn_oneBitRegularizedObj`,
  `Papers.arxiv_2310_03224.eq_of_isMinOn_oneBitRegularizedObj`,
  `Papers.arxiv_2310_03224.noisyRelaxedSet`,
  `Papers.arxiv_2310_03224.noisyFeasibleSet`,
  `Papers.arxiv_2310_03224.noisyRelaxedSet_subset_noisyFeasibleSet`,
  `Papers.arxiv_2310_03224.mem_noisyFeasibleSet_iff_coord_split`,
  `Papers.arxiv_2310_03224.exists_mem_noisyFeasibleSet_not_mem_noisyRelaxedSet`,
  `Papers.arxiv_2310_03224.relativeError`.

## Source correspondence

- `OB-MC-ver02.tex`:
  - Section II.B:
    `oneBitMCOp`, `oneBitThresholdVec`, `oneBitMCAdjoint`, `oneBitFeasibleSet`,
    `oneBitRegularizedObj`, `strictConvexOn_oneBitRegularizedObj`,
    `eq_of_isMinOn_oneBitRegularizedObj`.
  - Section II.C: `noisyRelaxedSet`, `noisyFeasibleSet`,
    `noisyRelaxedSet_subset_noisyFeasibleSet`, `mem_noisyFeasibleSet_iff_coord_split`,
    `exists_mem_noisyFeasibleSet_not_mem_noisyRelaxedSet`.
  - Section V: `relativeError`.
  - Appendices C and F:
    `oneBitMCAdjoint_oneBitMCOp`, `sum_sq_oneBitMCOp_eq`, `sum_sq_oneBitMCOp_le`,
    `oneBitMCPseudoinv`, `oneBitMCPseudoinv_oneBitMCOp`,
    `sq_frobeniusNorm_oneBitMCAdjoint_le`, `sq_frobeniusNorm_oneBitMCPseudoinv_le`.

## Formalization Notes

- Section II.C (`OB-MC-ver02.tex:418-436`, `\eqref{St_140}` vs. `\eqref{St_15}`): the paper
  derives the global union `noisyRelaxedSet` (`{A(X) ≥ t} ∪ {t - σ_z ≤ A(X) ≤ t}`) from
  `noisyFeasibleSet` (`{(t - A(X))⁺ ≤ σ_z}`) by assuming globally either `A(X) ≥ t` or
  `A(X) ≤ t`. Whenever `m |Ω| ≥ 2` and `0 < σ_z`, `noisyRelaxedSet` is strictly contained in
  `noisyFeasibleSet`, failing on mixed-sign iterates (`A(X)_p > t_p` on one coordinate and
  `t_q - (σ_z)_q ≤ A(X)_q < t_q` on another); see `mem_noisyFeasibleSet_iff_coord_split` and
  `exists_mem_noisyFeasibleSet_not_mem_noisyRelaxedSet`.
-/

public section

namespace Papers.arxiv_2310_03224

open scoped Matrix

/-! ### 1. One-Bit Matrix Completion Operator, Adjoint, Pseudoinverse, and Gram Identities -/

section MeasurementOperator

variable {I J : Type*} {m : ℕ}

/-- Stacked one-bit matrix completion measurement operator `A(X) = B vec(X)` indexed by
`(ℓ, ω) ∈ Fin m × Ω`, evaluating to `R^{(ℓ)}_{ω.1, ω.2} X_{ω.1, ω.2}`. -/
def oneBitMCOp (Ω : Finset (I × J)) (R : Fin m → Matrix I J ℝ) (X : Matrix I J ℝ) :
    Fin m × Ω → ℝ :=
  fun p ↦ R p.1 p.2.1.1 p.2.1.2 * X p.2.1.1 p.2.1.2

/-- Definitional expansion of `oneBitMCOp`. -/
theorem oneBitMCOp_def (Ω : Finset (I × J)) (R : Fin m → Matrix I J ℝ) (X : Matrix I J ℝ) :
    oneBitMCOp Ω R X = fun p ↦ R p.1 p.2.1.1 p.2.1.2 * X p.2.1.1 p.2.1.2 := by rfl

@[simp, grind =]
theorem oneBitMCOp_apply (Ω : Finset (I × J)) (R : Fin m → Matrix I J ℝ) (X : Matrix I J ℝ)
    (p : Fin m × Ω) :
    oneBitMCOp Ω R X p = R p.1 p.2.1.1 p.2.1.2 * X p.2.1.1 p.2.1.2 := by rfl

@[simp]
theorem oneBitMCOp_zero (Ω : Finset (I × J)) (R : Fin m → Matrix I J ℝ) :
    oneBitMCOp Ω R 0 = 0 := by
  ext p; simp

theorem oneBitMCOp_add (Ω : Finset (I × J)) (R : Fin m → Matrix I J ℝ) (X Y : Matrix I J ℝ) :
    oneBitMCOp Ω R (X + Y) = oneBitMCOp Ω R X + oneBitMCOp Ω R Y := by
  ext p; simp [mul_add]

theorem oneBitMCOp_sub (Ω : Finset (I × J)) (R : Fin m → Matrix I J ℝ) (X Y : Matrix I J ℝ) :
    oneBitMCOp Ω R (X - Y) = oneBitMCOp Ω R X - oneBitMCOp Ω R Y := by
  ext p; simp [mul_sub]

theorem oneBitMCOp_smul (Ω : Finset (I × J)) (R : Fin m → Matrix I J ℝ)
    (c : ℝ) (X : Matrix I J ℝ) :
    oneBitMCOp Ω R (c • X) = c • oneBitMCOp Ω R X := by
  ext p; simp [mul_left_comm]

@[simp]
theorem oneBitMCOp_maskProj (Ω : Finset (I × J)) (R : Fin m → Matrix I J ℝ) (X : Matrix I J ℝ) :
    oneBitMCOp Ω R (maskProj (Ω : Set (I × J)) X) = oneBitMCOp Ω R X := by
  classical
  ext ⟨ℓ, ⟨⟨i, j⟩, hω⟩⟩
  simp [hω]

/-- Stacked one-bit signed threshold vector `t = vec(R) ⊙ vec(Γ)` indexed by `(ℓ, ω) ∈ Fin m × Ω`,
evaluating to `R^{(ℓ)}_{ω.1, ω.2} T^{(ℓ)}_{ω.1, ω.2}`. -/
def oneBitThresholdVec (Ω : Finset (I × J)) (R T : Fin m → Matrix I J ℝ) :
    Fin m × Ω → ℝ :=
  fun p ↦ R p.1 p.2.1.1 p.2.1.2 * T p.1 p.2.1.1 p.2.1.2

/-- Definitional expansion of `oneBitThresholdVec`. -/
theorem oneBitThresholdVec_def (Ω : Finset (I × J)) (R T : Fin m → Matrix I J ℝ) :
    oneBitThresholdVec Ω R T = fun p ↦ R p.1 p.2.1.1 p.2.1.2 * T p.1 p.2.1.1 p.2.1.2 := by rfl

@[simp, grind =]
theorem oneBitThresholdVec_apply (Ω : Finset (I × J)) (R T : Fin m → Matrix I J ℝ)
    (p : Fin m × Ω) :
    oneBitThresholdVec Ω R T p = R p.1 p.2.1.1 p.2.1.2 * T p.1 p.2.1.1 p.2.1.2 := by rfl

/-- Pointwise expansion of the measurement residual `A(X) - t`. -/
theorem oneBitMCOp_sub_oneBitThresholdVec_apply (Ω : Finset (I × J))
    (R T : Fin m → Matrix I J ℝ) (X : Matrix I J ℝ) (p : Fin m × Ω) :
    oneBitMCOp Ω R X p - oneBitThresholdVec Ω R T p =
      R p.1 p.2.1.1 p.2.1.2 * (X p.2.1.1 p.2.1.2 - T p.1 p.2.1.1 p.2.1.2) := by
  simp [mul_sub]

/-- Transpose adjoint operator `A*(y) = vec⁻¹(Bᵀ y)` mapping a dual vector `y : Fin m × Ω → ℝ`
to `Matrix I J ℝ`. -/
noncomputable def oneBitMCAdjoint (Ω : Finset (I × J))
    (R : Fin m → Matrix I J ℝ) (y : Fin m × Ω → ℝ) : Matrix I J ℝ := by
  classical
  exact Matrix.of fun i j ↦
    if h : (i, j) ∈ Ω then ∑ ℓ : Fin m, R ℓ i j * y (ℓ, ⟨(i, j), h⟩) else 0

/-- Definitional expansion of `oneBitMCAdjoint`. -/
theorem oneBitMCAdjoint_def (Ω : Finset (I × J))
    (R : Fin m → Matrix I J ℝ) (y : Fin m × Ω → ℝ) :
    oneBitMCAdjoint Ω R y =
      (by classical
        exact Matrix.of fun i j ↦
          if h : (i, j) ∈ Ω then ∑ ℓ : Fin m, R ℓ i j * y (ℓ, ⟨(i, j), h⟩) else 0) := by rfl

@[simp, grind =]
theorem oneBitMCAdjoint_apply (Ω : Finset (I × J))
    (R : Fin m → Matrix I J ℝ) (y : Fin m × Ω → ℝ) (i : I) (j : J) :
    oneBitMCAdjoint Ω R y i j =
      (by classical
        exact if h : (i, j) ∈ Ω then ∑ ℓ : Fin m, R ℓ i j * y (ℓ, ⟨(i, j), h⟩) else 0) := by rfl

@[simp]
theorem oneBitMCAdjoint_zero (Ω : Finset (I × J)) (R : Fin m → Matrix I J ℝ) :
    oneBitMCAdjoint Ω R 0 = 0 := by
  classical
  ext i j; simp

theorem oneBitMCAdjoint_add (Ω : Finset (I × J))
    (R : Fin m → Matrix I J ℝ) (u v : Fin m × Ω → ℝ) :
    oneBitMCAdjoint Ω R (u + v) = oneBitMCAdjoint Ω R u + oneBitMCAdjoint Ω R v := by
  classical
  ext i j
  by_cases h : (i, j) ∈ Ω
  · simp [h, mul_add, Finset.sum_add_distrib]
  · simp [h]

theorem oneBitMCAdjoint_sub (Ω : Finset (I × J))
    (R : Fin m → Matrix I J ℝ) (u v : Fin m × Ω → ℝ) :
    oneBitMCAdjoint Ω R (u - v) = oneBitMCAdjoint Ω R u - oneBitMCAdjoint Ω R v := by
  classical
  ext i j
  by_cases h : (i, j) ∈ Ω
  · simp [h, mul_sub, Finset.sum_sub_distrib]
  · simp [h]

theorem oneBitMCAdjoint_smul (Ω : Finset (I × J))
    (R : Fin m → Matrix I J ℝ) (c : ℝ) (y : Fin m × Ω → ℝ) :
    oneBitMCAdjoint Ω R (c • y) = c • oneBitMCAdjoint Ω R y := by
  classical
  ext i j
  by_cases h : (i, j) ∈ Ω
  · simp only [oneBitMCAdjoint_apply, h, ↓reduceDIte, Pi.smul_apply, smul_eq_mul,
      Matrix.smul_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun ℓ _ ↦ by ring
  · simp [h]

/-- Moore–Penrose pseudoinverse operator `A†(y) = vec⁻¹(B† y) = m⁻¹ • A*(y)` corresponding to
`B† = (m Pᵀ P)⁻ Bᵀ = m⁻¹ Bᵀ`. -/
noncomputable def oneBitMCPseudoinv (Ω : Finset (I × J))
    (R : Fin m → Matrix I J ℝ) (y : Fin m × Ω → ℝ) : Matrix I J ℝ :=
  (m : ℝ)⁻¹ • oneBitMCAdjoint Ω R y

/-- Definitional expansion of `oneBitMCPseudoinv`. -/
theorem oneBitMCPseudoinv_def (Ω : Finset (I × J))
    (R : Fin m → Matrix I J ℝ) (y : Fin m × Ω → ℝ) :
    oneBitMCPseudoinv Ω R y = (m : ℝ)⁻¹ • oneBitMCAdjoint Ω R y := by rfl

@[simp, grind =]
theorem oneBitMCPseudoinv_apply (Ω : Finset (I × J))
    (R : Fin m → Matrix I J ℝ) (y : Fin m × Ω → ℝ) (i : I) (j : J) :
    oneBitMCPseudoinv Ω R y i j = (m : ℝ)⁻¹ * oneBitMCAdjoint Ω R y i j := by rfl

theorem oneBitMCPseudoinv_sub (Ω : Finset (I × J))
    (R : Fin m → Matrix I J ℝ) (u v : Fin m × Ω → ℝ) :
    oneBitMCPseudoinv Ω R (u - v) = oneBitMCPseudoinv Ω R u - oneBitMCPseudoinv Ω R v := by
  rw [oneBitMCPseudoinv_def, oneBitMCPseudoinv_def, oneBitMCPseudoinv_def,
    oneBitMCAdjoint_sub, smul_sub]

/-- Exact Frobenius–Euclidean adjoint identity `⟨A*(y), X⟩_F = ⟨y, A(X)⟩_2`. -/
theorem frobeniusBilin_oneBitMCAdjoint_left [Fintype I] [Fintype J] (Ω : Finset (I × J))
    (R : Fin m → Matrix I J ℝ) (y : Fin m × Ω → ℝ) (X : Matrix I J ℝ) :
    Matrix.frobeniusBilin I J (oneBitMCAdjoint Ω R y) X =
      ∑ p : Fin m × Ω, y p * oneBitMCOp Ω R X p := by
  classical
  rw [Matrix.frobeniusBilin_apply]
  refine (Fintype.sum_prod_type fun p : I × J ↦
    oneBitMCAdjoint Ω R y p.1 p.2 * X p.1 p.2).symm.trans ?_
  rw [← Finset.sum_subset (Finset.subset_univ Ω)]
  · rw [← Finset.sum_coe_sort (s := Ω), Fintype.sum_prod_type_right]
    refine Finset.sum_congr rfl fun ω _ ↦ ?_
    have hω : (ω.1.1, ω.1.2) ∈ Ω := ω.2
    simp only [oneBitMCAdjoint_apply, hω, ↓reduceDIte, Finset.sum_mul, oneBitMCOp_apply]
    refine Finset.sum_congr rfl fun ℓ _ ↦ by ring
  · intro p _ hp
    have hnot : (p.1, p.2) ∉ Ω := hp
    simp [oneBitMCAdjoint_apply, hnot]

/-- Exact Gram identity `Bᵀ B = m Pᵀ P`: when all observed signs satisfy `(R^{(ℓ)}_{i,j})² = 1`
on `Ω`, `A*(A(X)) = m • P_Ω(X)`. -/
theorem oneBitMCAdjoint_oneBitMCOp (Ω : Finset (I × J))
    (R : Fin m → Matrix I J ℝ) (hR : ∀ ℓ : Fin m, ∀ ω ∈ Ω, (R ℓ ω.1 ω.2) ^ 2 = 1)
    (X : Matrix I J ℝ) :
    oneBitMCAdjoint Ω R (oneBitMCOp Ω R X) = (m : ℝ) • maskProj (Ω : Set (I × J)) X := by
  classical
  ext i j
  by_cases h : (i, j) ∈ Ω
  · simp only [oneBitMCAdjoint_apply, h, ↓reduceDIte, oneBitMCOp_apply, Matrix.smul_apply,
      maskProj_apply, Finset.mem_coe, ↓reduceIte, smul_eq_mul]
    have hterm : ∀ ℓ : Fin m, R ℓ i j * (R ℓ i j * X i j) = X i j := fun ℓ ↦ by
      calc R ℓ i j * (R ℓ i j * X i j) = (R ℓ i j) ^ 2 * X i j := by ring
        _ = 1 * X i j := by rw [hR ℓ (i, j) h]
        _ = X i j := one_mul _
    simp [hterm]
  · simp [h]

open scoped Matrix.Norms.Frobenius in
/-- Exact squared norm identity `‖A(X)‖₂² = m ‖P_Ω(X)‖_F²` when `(R^{(ℓ)}_{i,j})² = 1` on `Ω`. -/
theorem sum_sq_oneBitMCOp_eq [Fintype I] [Fintype J]
    (Ω : Finset (I × J)) (R : Fin m → Matrix I J ℝ)
    (hR : ∀ ℓ : Fin m, ∀ ω ∈ Ω, (R ℓ ω.1 ω.2) ^ 2 = 1) (X : Matrix I J ℝ) :
    ∑ p : Fin m × Ω, (oneBitMCOp Ω R X p) ^ 2 =
      (m : ℝ) * ‖maskProj (Ω : Set (I × J)) X‖ ^ 2 := by
  have hadj := frobeniusBilin_oneBitMCAdjoint_left Ω R (oneBitMCOp Ω R X) X
  simp only [← sq] at hadj
  rw [← hadj, oneBitMCAdjoint_oneBitMCOp Ω R hR X, map_smul, LinearMap.smul_apply,
    smul_eq_mul, frobeniusBilin_maskProj_left, Matrix.frobeniusBilin_self_eq_norm_sq]

open scoped Matrix.Norms.Frobenius in
/-- Maximum singular value bound `‖A(X)‖₂² ≤ m ‖X‖_F²` when `(R^{(ℓ)}_{i,j})² = 1` on `Ω`. -/
theorem sum_sq_oneBitMCOp_le [Fintype I] [Fintype J]
    (Ω : Finset (I × J)) (R : Fin m → Matrix I J ℝ)
    (hR : ∀ ℓ : Fin m, ∀ ω ∈ Ω, (R ℓ ω.1 ω.2) ^ 2 = 1) (X : Matrix I J ℝ) :
    ∑ p : Fin m × Ω, (oneBitMCOp Ω R X p) ^ 2 ≤ (m : ℝ) * ‖X‖ ^ 2 := by
  rw [sum_sq_oneBitMCOp_eq Ω R hR X]
  exact mul_le_mul_of_nonneg_left (sq_frobeniusNorm_maskProj_le (Ω : Set (I × J)) X)
    (Nat.cast_nonneg m)

open scoped Matrix.Norms.Frobenius in
/-- Under full observation `Ω = Finset.univ`, `‖A(X)‖₂² = m ‖X‖_F²`. -/
theorem sum_sq_oneBitMCOp_univ [Fintype I] [Fintype J]
    (R : Fin m → Matrix I J ℝ)
    (hR : ∀ ℓ : Fin m, ∀ ω ∈ (Finset.univ : Finset (I × J)), (R ℓ ω.1 ω.2) ^ 2 = 1)
    (X : Matrix I J ℝ) :
    ∑ p : Fin m × (Finset.univ : Finset (I × J)), (oneBitMCOp Finset.univ R X p) ^ 2 =
      (m : ℝ) * ‖X‖ ^ 2 := by
  rw [sum_sq_oneBitMCOp_eq Finset.univ R hR X, Finset.coe_univ, maskProj_univ]

/-- Left pseudoinverse projection identity `A†(A(X)) = P_Ω(X)` for `0 < m` and unit signs on
`Ω`. -/
theorem oneBitMCPseudoinv_oneBitMCOp (Ω : Finset (I × J))
    (R : Fin m → Matrix I J ℝ) (hm : 0 < m)
    (hR : ∀ ℓ : Fin m, ∀ ω ∈ Ω, (R ℓ ω.1 ω.2) ^ 2 = 1) (X : Matrix I J ℝ) :
    oneBitMCPseudoinv Ω R (oneBitMCOp Ω R X) = maskProj (Ω : Set (I × J)) X := by
  rw [oneBitMCPseudoinv_def, oneBitMCAdjoint_oneBitMCOp Ω R hR X, smul_smul,
    inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hm.ne'), one_smul]

/-- Moore–Penrose equation `A(A†(A(X))) = A(X)` for `0 < m` and unit signs on `Ω`. -/
theorem oneBitMCOp_oneBitMCPseudoinv_oneBitMCOp
    (Ω : Finset (I × J)) (R : Fin m → Matrix I J ℝ) (hm : 0 < m)
    (hR : ∀ ℓ : Fin m, ∀ ω ∈ Ω, (R ℓ ω.1 ω.2) ^ 2 = 1) (X : Matrix I J ℝ) :
    oneBitMCOp Ω R (oneBitMCPseudoinv Ω R (oneBitMCOp Ω R X)) = oneBitMCOp Ω R X := by
  rw [oneBitMCPseudoinv_oneBitMCOp Ω R hm hR X, oneBitMCOp_maskProj]

open scoped Matrix.Norms.Frobenius in
/-- Cauchy–Schwarz operator norm bound `‖A*(y)‖_F² ≤ m ‖y‖₂²` when `(R^{(ℓ)}_{i,j})² = 1` on
`Ω`. -/
theorem sq_frobeniusNorm_oneBitMCAdjoint_le [Fintype I] [Fintype J]
    (Ω : Finset (I × J))
    (R : Fin m → Matrix I J ℝ) (hR : ∀ ℓ : Fin m, ∀ ω ∈ Ω, (R ℓ ω.1 ω.2) ^ 2 = 1)
    (y : Fin m × Ω → ℝ) :
    ‖oneBitMCAdjoint Ω R y‖ ^ 2 ≤ (m : ℝ) * ∑ p : Fin m × Ω, (y p) ^ 2 := by
  by_cases h0 : ‖oneBitMCAdjoint Ω R y‖ = 0
  · rw [h0, sq, mul_zero]
    exact mul_nonneg (Nat.cast_nonneg m) (Finset.sum_nonneg fun p _ ↦ sq_nonneg (y p))
  · have hpos : 0 < ‖oneBitMCAdjoint Ω R y‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)
    have hcs :
        (∑ p : Fin m × Ω, y p * oneBitMCOp Ω R (oneBitMCAdjoint Ω R y) p) ^ 2 ≤
        (∑ p : Fin m × Ω, (y p) ^ 2) *
          (∑ p : Fin m × Ω, (oneBitMCOp Ω R (oneBitMCAdjoint Ω R y) p) ^ 2) :=
      Finset.sum_mul_sq_le_sq_mul_sq Finset.univ y (oneBitMCOp Ω R (oneBitMCAdjoint Ω R y))
    have hbound := sum_sq_oneBitMCOp_le Ω R hR (oneBitMCAdjoint Ω R y)
    have hrew :
        ∑ p : Fin m × Ω, y p * oneBitMCOp Ω R (oneBitMCAdjoint Ω R y) p =
          ‖oneBitMCAdjoint Ω R y‖ ^ 2 := by
      rw [← frobeniusBilin_oneBitMCAdjoint_left, Matrix.frobeniusBilin_self_eq_norm_sq]
    rw [hrew] at hcs
    have hmul :
        (‖oneBitMCAdjoint Ω R y‖ ^ 2) ^ 2 ≤
          ((m : ℝ) * ∑ p : Fin m × Ω, (y p) ^ 2) * ‖oneBitMCAdjoint Ω R y‖ ^ 2 := by
      calc (‖oneBitMCAdjoint Ω R y‖ ^ 2) ^ 2
          ≤ (∑ p : Fin m × Ω, (y p) ^ 2) *
              ((m : ℝ) * ‖oneBitMCAdjoint Ω R y‖ ^ 2) :=
            hcs.trans (mul_le_mul_of_nonneg_left hbound
              (Finset.sum_nonneg fun p _ ↦ sq_nonneg (y p)))
        _ = ((m : ℝ) * ∑ p : Fin m × Ω, (y p) ^ 2) * ‖oneBitMCAdjoint Ω R y‖ ^ 2 := by ring
    rw [sq (‖oneBitMCAdjoint Ω R y‖ ^ 2)] at hmul
    exact le_of_mul_le_mul_right hmul (sq_pos_of_pos hpos)

open scoped Matrix.Norms.Frobenius in
/-- Pseudoinverse spectral norm bound `‖A†(y)‖_F² ≤ m⁻¹ ‖y‖₂²` when `(R^{(ℓ)}_{i,j})² = 1` on
`Ω`. -/
theorem sq_frobeniusNorm_oneBitMCPseudoinv_le [Fintype I] [Fintype J]
    (Ω : Finset (I × J))
    (R : Fin m → Matrix I J ℝ) (hR : ∀ ℓ : Fin m, ∀ ω ∈ Ω, (R ℓ ω.1 ω.2) ^ 2 = 1)
    (y : Fin m × Ω → ℝ) :
    ‖oneBitMCPseudoinv Ω R y‖ ^ 2 ≤ (m : ℝ)⁻¹ * ∑ p : Fin m × Ω, (y p) ^ 2 := by
  rw [oneBitMCPseudoinv_def, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, inv_pow]
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp
  · calc ((m : ℝ) ^ 2)⁻¹ * ‖oneBitMCAdjoint Ω R y‖ ^ 2
        ≤ ((m : ℝ) ^ 2)⁻¹ * ((m : ℝ) * ∑ p : Fin m × Ω, (y p) ^ 2) :=
          mul_le_mul_of_nonneg_left (sq_frobeniusNorm_oneBitMCAdjoint_le Ω R hR y) (by positivity)
      _ = (m : ℝ)⁻¹ * ∑ p : Fin m × Ω, (y p) ^ 2 := by
          have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
          field_simp [hm0]

end MeasurementOperator

/-! ### 2. Feasible Sets, Nuclear-Norm Objectives, and Relative Error -/

section FeasibleAndObjectives

variable {I J : Type*} {m : ℕ}

/-- Nuclear-norm constrained one-bit feasible set
`F = {X | oneBitThresholdVec Ω R T ≤ oneBitMCOp Ω R X ∧ Matrix.nuclearNorm X ≤ ε}`. -/
def oneBitFeasibleSet [Fintype I] [Fintype J] [DecidableEq J] (Ω : Finset (I × J))
    (R T : Fin m → Matrix I J ℝ) (ε : ℝ) : Set (Matrix I J ℝ) :=
  {X | oneBitThresholdVec Ω R T ≤ oneBitMCOp Ω R X ∧ Matrix.nuclearNorm X ≤ ε}

/-- Definitional expansion of `oneBitFeasibleSet`. -/
theorem oneBitFeasibleSet_def [Fintype I] [Fintype J] [DecidableEq J] (Ω : Finset (I × J))
    (R T : Fin m → Matrix I J ℝ) (ε : ℝ) :
    oneBitFeasibleSet Ω R T ε =
      {X | oneBitThresholdVec Ω R T ≤ oneBitMCOp Ω R X ∧ Matrix.nuclearNorm X ≤ ε} := by rfl

@[simp, grind =]
theorem mem_oneBitFeasibleSet_iff [Fintype I] [Fintype J] [DecidableEq J] {Ω : Finset (I × J)}
    {R T : Fin m → Matrix I J ℝ} {ε : ℝ} {X : Matrix I J ℝ} :
    X ∈ oneBitFeasibleSet Ω R T ε ↔
      oneBitThresholdVec Ω R T ≤ oneBitMCOp Ω R X ∧ Matrix.nuclearNorm X ≤ ε := by rfl

/-- Convexity of the one-bit nuclear-norm feasible set `oneBitFeasibleSet Ω R T ε`. -/
theorem convex_oneBitFeasibleSet [Fintype I] [Fintype J] [DecidableEq J] (Ω : Finset (I × J))
    (R T : Fin m → Matrix I J ℝ) (ε : ℝ) :
    Convex ℝ (oneBitFeasibleSet Ω R T ε) := by
  intro X ⟨hX₁, hX₂⟩ Y ⟨hY₁, hY₂⟩ a b ha hb hab
  refine ⟨fun p ↦ ?_, ?_⟩
  · have hpX := hX₁ p
    have hpY := hY₁ p
    simp only [oneBitMCOp_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    calc oneBitThresholdVec Ω R T p
        = (a + b) * oneBitThresholdVec Ω R T p := by rw [hab, one_mul]
      _ = a * oneBitThresholdVec Ω R T p + b * oneBitThresholdVec Ω R T p := by ring
      _ ≤ a * (R p.1 p.2.1.1 p.2.1.2 * X p.2.1.1 p.2.1.2) +
          b * (R p.1 p.2.1.1 p.2.1.2 * Y p.2.1.1 p.2.1.2) :=
        add_le_add (mul_le_mul_of_nonneg_left hpX ha) (mul_le_mul_of_nonneg_left hpY hb)
      _ = R p.1 p.2.1.1 p.2.1.2 * (a * X p.2.1.1 p.2.1.2 + b * Y p.2.1.1 p.2.1.2) := by ring
  · calc Matrix.nuclearNorm (a • X + b • Y)
        ≤ a * Matrix.nuclearNorm X + b * Matrix.nuclearNorm Y :=
          Matrix.convexOn_nuclearNorm.2 (Set.mem_univ X) (Set.mem_univ Y) ha hb hab
      _ ≤ a * ε + b * ε :=
          add_le_add (mul_le_mul_of_nonneg_left hX₂ ha) (mul_le_mul_of_nonneg_left hY₂ hb)
      _ = (a + b) * ε := by ring
      _ = ε := by rw [hab, one_mul]

open scoped Matrix.Norms.Frobenius in
/-- Regularized nuclear-norm minimization objective `τ ‖X‖_* + (1/2) ‖X‖_F²`. -/
noncomputable def oneBitRegularizedObj [Fintype I] [Fintype J] [DecidableEq J]
    (τ : ℝ) (X : Matrix I J ℝ) : ℝ :=
  τ * Matrix.nuclearNorm X + (1 / 2 : ℝ) * ‖X‖ ^ 2

open scoped Matrix.Norms.Frobenius in
/-- Definitional expansion of `oneBitRegularizedObj`. -/
theorem oneBitRegularizedObj_def [Fintype I] [Fintype J] [DecidableEq J]
    (τ : ℝ) (X : Matrix I J ℝ) :
    oneBitRegularizedObj τ X = τ * Matrix.nuclearNorm X + (1 / 2 : ℝ) * ‖X‖ ^ 2 := by rfl

/-- `oneBitRegularizedObj τ` coincides with `Matrix.nuclearProxObj τ 0`. -/
theorem oneBitRegularizedObj_eq_nuclearProxObj_zero [Fintype I] [Fintype J] [DecidableEq J]
    (τ : ℝ) (X : Matrix I J ℝ) :
    oneBitRegularizedObj τ X = Matrix.nuclearProxObj τ 0 X := by
  rw [oneBitRegularizedObj_def, Matrix.nuclearProxObj_def, sub_zero]

/-- For `0 ≤ τ`, `oneBitRegularizedObj τ` is strictly convex on `Matrix I J ℝ`. -/
theorem strictConvexOn_oneBitRegularizedObj [Fintype I] [Fintype J] [DecidableEq J]
    {τ : ℝ} (hτ : 0 ≤ τ) :
    StrictConvexOn ℝ (Set.univ : Set (Matrix I J ℝ))
      (oneBitRegularizedObj (I := I) (J := J) τ) := by
  have heq : oneBitRegularizedObj (I := I) (J := J) τ = Matrix.nuclearProxObj τ 0 :=
    funext (oneBitRegularizedObj_eq_nuclearProxObj_zero τ)
  rw [heq]
  exact Matrix.strictConvexOn_nuclearProxObj hτ 0

/-- Uniqueness of minimizers of `oneBitRegularizedObj τ` (`0 ≤ τ`) on a convex feasible set. -/
theorem eq_of_isMinOn_oneBitRegularizedObj [Fintype I] [Fintype J] [DecidableEq J]
    {τ : ℝ} (hτ : 0 ≤ τ) {S : Set (Matrix I J ℝ)} (hS : Convex ℝ S)
    {X₁ X₂ : Matrix I J ℝ} (h₁ : X₁ ∈ S) (h₂ : X₂ ∈ S)
    (hmin₁ : IsMinOn (oneBitRegularizedObj τ) S X₁)
    (hmin₂ : IsMinOn (oneBitRegularizedObj τ) S X₂) :
    X₁ = X₂ := by
  by_contra hne
  have hmid_mem : (1 / 2 : ℝ) • X₁ + (1 / 2 : ℝ) • X₂ ∈ S :=
    hS h₁ h₂ (by norm_num) (by norm_num) (by norm_num)
  have hlt := (strictConvexOn_oneBitRegularizedObj (I := I) (J := J) hτ).2
    (Set.mem_univ X₁) (Set.mem_univ X₂) hne (by norm_num : (0 : ℝ) < 1 / 2)
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
  have hle₁ : oneBitRegularizedObj τ X₁ ≤
      oneBitRegularizedObj τ ((1 / 2 : ℝ) • X₁ + (1 / 2 : ℝ) • X₂) := hmin₁ hmid_mem
  have hle₂ : oneBitRegularizedObj τ X₂ ≤
      oneBitRegularizedObj τ ((1 / 2 : ℝ) • X₁ + (1 / 2 : ℝ) • X₂) := hmin₂ hmid_mem
  simp only [smul_eq_mul] at hlt
  linarith

/-- Noisy split feasibility union `Y = {X | B vec(X) ≥ t} ∪ {X | t - σ_z ≤ B vec(X) ≤ t}`. -/
def noisyRelaxedSet (Ω : Finset (I × J)) (R T : Fin m → Matrix I J ℝ)
    (σz : Fin m × Ω → ℝ) : Set (Matrix I J ℝ) :=
  {X | oneBitThresholdVec Ω R T ≤ oneBitMCOp Ω R X} ∪
    {X | oneBitThresholdVec Ω R T - σz ≤ oneBitMCOp Ω R X ∧
      oneBitMCOp Ω R X ≤ oneBitThresholdVec Ω R T}

/-- Definitional expansion of `noisyRelaxedSet`. -/
theorem noisyRelaxedSet_def (Ω : Finset (I × J)) (R T : Fin m → Matrix I J ℝ)
    (σz : Fin m × Ω → ℝ) :
    noisyRelaxedSet Ω R T σz =
      {X | oneBitThresholdVec Ω R T ≤ oneBitMCOp Ω R X} ∪
        {X | oneBitThresholdVec Ω R T - σz ≤ oneBitMCOp Ω R X ∧
          oneBitMCOp Ω R X ≤ oneBitThresholdVec Ω R T} := by rfl

/-- Noisy positive-part feasibility set `{X | (t - B vec(X))⁺ ≤ σ_z}`. -/
def noisyFeasibleSet (Ω : Finset (I × J)) (R T : Fin m → Matrix I J ℝ)
    (σz : Fin m × Ω → ℝ) : Set (Matrix I J ℝ) :=
  {X | vecPosPart (oneBitThresholdVec Ω R T - oneBitMCOp Ω R X) ≤ σz}

/-- Definitional expansion of `noisyFeasibleSet`. -/
theorem noisyFeasibleSet_def (Ω : Finset (I × J)) (R T : Fin m → Matrix I J ℝ)
    (σz : Fin m × Ω → ℝ) :
    noisyFeasibleSet Ω R T σz =
      {X | vecPosPart (oneBitThresholdVec Ω R T - oneBitMCOp Ω R X) ≤ σz} := by rfl

@[simp, grind =]
theorem mem_noisyFeasibleSet_iff {Ω : Finset (I × J)} {R T : Fin m → Matrix I J ℝ}
    {σz : Fin m × Ω → ℝ} {X : Matrix I J ℝ} :
    X ∈ noisyFeasibleSet Ω R T σz ↔
      vecPosPart (oneBitThresholdVec Ω R T - oneBitMCOp Ω R X) ≤ σz := by rfl

/-- For nonnegative noise threshold `0 ≤ σ_z`, the global union `noisyRelaxedSet` is contained in
`noisyFeasibleSet`. -/
theorem noisyRelaxedSet_subset_noisyFeasibleSet (Ω : Finset (I × J))
    (R T : Fin m → Matrix I J ℝ) {σz : Fin m × Ω → ℝ} (hσ : 0 ≤ σz) :
    noisyRelaxedSet Ω R T σz ⊆ noisyFeasibleSet Ω R T σz := by
  rintro X (hge | ⟨hlow, hhigh⟩) p
  · have hnp : oneBitThresholdVec Ω R T p - oneBitMCOp Ω R X p ≤ 0 :=
      sub_nonpos.mpr (hge p)
    rw [vecPosPart_apply, Pi.sub_apply, posPart_eq_zero_of_nonpos hnp]
    exact hσ p
  · have hnn : 0 ≤ oneBitThresholdVec Ω R T p - oneBitMCOp Ω R X p :=
      sub_nonneg.mpr (hhigh p)
    rw [vecPosPart_apply, Pi.sub_apply, posPart_eq_self_of_nonneg hnn]
    have hlow' := hlow p
    simp only [Pi.sub_apply] at hlow'
    linarith

/-- Coordinatewise equivalence between `(t_p - A(X)_p)⁺ ≤ (σ_z)_p` and the split condition
`t_p ≤ A(X)_p ∨ (t_p - (σ_z)_p ≤ A(X)_p ∧ A(X)_p ≤ t_p)` when `0 ≤ σ_z`. -/
theorem mem_noisyFeasibleSet_iff_coord_split (Ω : Finset (I × J))
    (R T : Fin m → Matrix I J ℝ) {σz : Fin m × Ω → ℝ} (hσ : 0 ≤ σz) (X : Matrix I J ℝ) :
    X ∈ noisyFeasibleSet Ω R T σz ↔
      ∀ p : Fin m × Ω,
        oneBitThresholdVec Ω R T p ≤ oneBitMCOp Ω R X p ∨
          (oneBitThresholdVec Ω R T p - σz p ≤ oneBitMCOp Ω R X p ∧
            oneBitMCOp Ω R X p ≤ oneBitThresholdVec Ω R T p) := by
  rw [mem_noisyFeasibleSet_iff, Pi.le_def]
  refine forall_congr' fun p ↦ ?_
  rw [vecPosPart_apply, Pi.sub_apply, posPart_le_iff]
  constructor
  · rintro ⟨hle, _⟩
    rcases le_total (oneBitThresholdVec Ω R T p) (oneBitMCOp Ω R X p) with hge | hlt
    · exact Or.inl hge
    · exact Or.inr ⟨by linarith, hlt⟩
  · rintro (hge | ⟨hlow, _⟩)
    · have hσp : 0 ≤ σz p := hσ p
      exact ⟨by linarith, hσp⟩
    · have hσp : 0 ≤ σz p := hσ p
      exact ⟨by linarith, hσp⟩

/-- Separation witness (`2 × 2`) showing `noisyRelaxedSet` (`\eqref{St_140}`) is strictly
contained in `noisyFeasibleSet` (`\eqref{St_15}`): mixed-sign iterates belong to
`noisyFeasibleSet` while failing both global dichotomy branches of `noisyRelaxedSet`. -/
theorem exists_mem_noisyFeasibleSet_not_mem_noisyRelaxedSet :
    ∃ (Ω : Finset (Fin 2 × Fin 2)) (R T : Fin 1 → Matrix (Fin 2) (Fin 2) ℝ)
      (σz : Fin 1 × Ω → ℝ) (X : Matrix (Fin 2) (Fin 2) ℝ),
      0 ≤ σz ∧ (∀ ℓ : Fin 1, ∀ ω ∈ Ω, (R ℓ ω.1 ω.2) ^ 2 = 1) ∧
        X ∈ noisyFeasibleSet Ω R T σz ∧ X ∉ noisyRelaxedSet Ω R T σz := by
  let Ω : Finset (Fin 2 × Fin 2) := Finset.univ
  let R : Fin 1 → Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦ Matrix.of (fun _ _ ↦ (1 : ℝ))
  let T : Fin 1 → Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦ 0
  let σz : Fin 1 × Ω → ℝ := fun _ ↦ (1 : ℝ)
  let X : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, -1 / 2]
  refine ⟨Ω, R, T, σz, X, fun _ ↦ by norm_num, fun _ _ _ ↦ by simp [R], ?_, ?_⟩
  · rw [mem_noisyFeasibleSet_iff_coord_split Ω R T (fun _ ↦ by norm_num)]
    rintro ⟨ℓ, ⟨⟨i, j⟩, hω⟩⟩
    fin_cases i <;> fin_cases j <;>
      simp [oneBitThresholdVec_apply, oneBitMCOp_apply, R, T, σz, X]
    norm_num
  · rintro (hge | ⟨_, hle⟩)
    · have h11 := hge ⟨0, ⟨(1, 1), Finset.mem_univ _⟩⟩
      simp [oneBitThresholdVec_apply, oneBitMCOp_apply, R, T, X] at h11
      norm_num at h11
    · have h00 := hle ⟨0, ⟨(0, 0), Finset.mem_univ _⟩⟩
      simp [oneBitThresholdVec_apply, oneBitMCOp_apply, R, T, X] at h00
      norm_num at h00

open scoped Matrix.Norms.Frobenius in
/-- Relative Frobenius reconstruction error `‖XBar - X‖_F / ‖X‖_F`. -/
noncomputable def relativeError [Fintype I] [Fintype J] (X XBar : Matrix I J ℝ) : ℝ :=
  ‖XBar - X‖ / ‖X‖

open scoped Matrix.Norms.Frobenius in
/-- Definitional expansion of `relativeError`. -/
theorem relativeError_def [Fintype I] [Fintype J] (X XBar : Matrix I J ℝ) :
    relativeError X XBar = ‖XBar - X‖ / ‖X‖ := by rfl

open scoped Matrix.Norms.Frobenius in
/-- `relativeError X XBar` is always nonnegative. -/
theorem relativeError_nonneg [Fintype I] [Fintype J] (X XBar : Matrix I J ℝ) :
    0 ≤ relativeError X XBar :=
  div_nonneg (norm_nonneg _) (norm_nonneg _)

open scoped Matrix.Norms.Frobenius in
/-- `relativeError X X = 0`. -/
@[simp]
theorem relativeError_self [Fintype I] [Fintype J] (X : Matrix I J ℝ) :
    relativeError X X = 0 := by
  simp [relativeError_def]

end FeasibleAndObjectives

end Papers.arxiv_2310_03224
