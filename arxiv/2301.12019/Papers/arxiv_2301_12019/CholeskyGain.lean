module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nicole Aretz, Peng Chen, Denise Degen,
   Karen Veroy, "A Greedy Sensor Selection Algorithm for Hyperparameterized Linear Bayesian
   Inverse Problems", arXiv:2301.12019, https://arxiv.org/abs/2301.12019. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2301_12019.SurrogateBounds

/-!
# Incremental Cholesky Factorization and Rank-One Observability Gain

This module formalizes Section 4.1 of
*A Greedy Sensor Selection Algorithm for Hyperparameterized Linear Bayesian Inverse Problems*
(`arXiv:2301.12019`):

1. **Block-bordered matrix algebra (`blockBorder`)**: bordering a `K × K` matrix by a row, column,
   and corner scalar via `Fin.snoc`, with exact transpose, multiplication, matrix-vector, and
   dot-product identities.
2. **Schur complement positivity and incremental Cholesky expansion (`Algorithm 1`, repaired)**:
   given `C * Cᵀ = Σ_L` with `C` invertible and positive-definite expanded covariance
   `Σ_{[L, ℓ]}`, proves Schur complement positivity `s - wᵀ w > 0`, defines `choleskyBase` and
   `choleskyExpand` (`c_{ℓ,ℓ} := √(v_{ℓ,ℓ} - c_{L,ℓ}ᵀ c_{L,ℓ})`), proves `C_{[L,ℓ]} C_{[L,ℓ]}ᵀ =
   Σ_{[L,ℓ]}`, lower triangularity, diagonal positivity, invertibility, and inductive existence
   `exists_choleskyFactor` for arbitrary positive-definite sensor subsets.
3. **Incremental inverse Cholesky (`choleskyExpandInv`)**: closed-form lower-triangular inverse
   `C_{[L,ℓ]}⁻¹` using `r_{L,ℓ} := -c_{ℓ,ℓ}⁻¹ C_L⁻ᵀ c_{L,ℓ} = -c_{ℓ,ℓ}⁻¹ Σ_L⁻¹ v_{L,ℓ}` and
   exact inverse covariance factorization `Σ_{[L,ℓ]}⁻¹ = C_{[L,ℓ]}⁻ᵀ C_{[L,ℓ]}⁻¹`.
4. **Rank-one observability gain (`Algorithm 2` and `\eqref{eq:Bayes:observabilityimprovement}`)**:
   proves the rank-one quadratic identity
   `‖[L, ℓ](x)‖_{Σ_{[L,ℓ]}⁻¹}² = ‖L x‖_{Σ_L⁻¹}² + (r_{L,ℓ}ᵀ L x + ℓ(x) / c_{ℓ,ℓ})² =
   ‖L x‖_{Σ_L⁻¹}² + observabilityGain`, nonnegativity of the gain, vanishing gain on already
   selected sensors, monotonicity of observation norms, continuity constants, observability
   coefficients (`β_G`, `β_{L|W}`, `β̃_G`, `β̃_{L|W}`), and Loewner monotonicity of posterior
   precision and posterior covariance matrices.

## Main declarations

* `Papers.arxiv_2301_12019.blockBorder`
* `Papers.arxiv_2301_12019.schurComplement_pos`,
  `Papers.arxiv_2301_12019.choleskyBase`, `Papers.arxiv_2301_12019.choleskyExpand`,
  `Papers.arxiv_2301_12019.choleskyExpand_mul_transpose`,
  `Papers.arxiv_2301_12019.exists_choleskyFactor`
* `Papers.arxiv_2301_12019.choleskyExpandInv`,
  `Papers.arxiv_2301_12019.choleskyExpand_inv_eq`,
  `Papers.arxiv_2301_12019.inv_noiseCov_snoc_eq`
* `Papers.arxiv_2301_12019.observabilityGain`,
  `Papers.arxiv_2301_12019.sq_dataNorm_snoc_eq_rankOne`,
  `Papers.arxiv_2301_12019.sq_dataNorm_snoc_eq_add_observabilityGain`,
  `Papers.arxiv_2301_12019.observabilityGain_self_eq_zero`,
  `Papers.arxiv_2301_12019.ne_of_observabilityGain_pos`
* `Papers.arxiv_2301_12019.dataNorm_le_dataNorm_snoc`,
  `Papers.arxiv_2301_12019.obsContinuity_le_snoc`,
  `Papers.arxiv_2301_12019.paramObsCoef_le_snoc`,
  `Papers.arxiv_2301_12019.stateObsCoef_le_snoc`,
  `Papers.arxiv_2301_12019.surrogateParamObsCoef_le_snoc`,
  `Papers.arxiv_2301_12019.surrogateStateObsCoef_le_snoc`,
  `Papers.arxiv_2301_12019.loewnerLE`,
  `Papers.arxiv_2301_12019.postCov_snoc_le`

## Source correspondence

* Section 4.1, Algorithm 1, equation
  `\eqref{eq:Bayes:observabilityimprovement}`, and Algorithm 2.

## Formalization Notes

* In `631_cholesky.tex` (Algorithm 1 `CholeskyExpansion`, line 59), the diagonal update is written
  `c ← s - wᵀ w` without the square root `√(s - wᵀ w)` (which appears correctly as `c_{ℓ,ℓ}` in
  equation line 41). `choleskyExpand` implements the repaired square-root update; see
  `README.md#formalization-notes`
  and `PerthBasinModel.lean` for the compiling counterexample.
-/

@[expose] public section

open scoped BigOperators Matrix

namespace Papers.arxiv_2301_12019

/-! ### 1. Block-Bordered Matrix Algebra -/

section BlockBorder

variable {K : ℕ}

/-- Border a `K × K` matrix `A` by bottom row `vᵀ`, right column `w`, and bottom-right scalar `s`
to form a `(K + 1) × (K + 1)` matrix. -/
def blockBorder (A : Matrix (Fin K) (Fin K) ℝ) (v w : Fin K → ℝ) (s : ℝ) :
    Matrix (Fin (K + 1)) (Fin (K + 1)) ℝ :=
  Matrix.of (Fin.snoc (fun i ↦ Fin.snoc (A i) (w i)) (Fin.snoc v s))

theorem blockBorder_def (A : Matrix (Fin K) (Fin K) ℝ) (v w : Fin K → ℝ) (s : ℝ) :
    blockBorder A v w s =
      Matrix.of (Fin.snoc (fun i ↦ Fin.snoc (A i) (w i)) (Fin.snoc v s)) := rfl

@[simp, grind =]
theorem blockBorder_castSucc_castSucc (A : Matrix (Fin K) (Fin K) ℝ) (v w : Fin K → ℝ) (s : ℝ)
    (i j : Fin K) :
    blockBorder A v w s i.castSucc j.castSucc = A i j := by
  simp [blockBorder]

@[simp, grind =]
theorem blockBorder_castSucc_last (A : Matrix (Fin K) (Fin K) ℝ) (v w : Fin K → ℝ) (s : ℝ)
    (i : Fin K) :
    blockBorder A v w s i.castSucc (Fin.last K) = w i := by
  simp [blockBorder]

@[simp, grind =]
theorem blockBorder_last_castSucc (A : Matrix (Fin K) (Fin K) ℝ) (v w : Fin K → ℝ) (s : ℝ)
    (j : Fin K) :
    blockBorder A v w s (Fin.last K) j.castSucc = v j := by
  simp [blockBorder]

@[simp, grind =]
theorem blockBorder_last_last (A : Matrix (Fin K) (Fin K) ℝ) (v w : Fin K → ℝ) (s : ℝ) :
    blockBorder A v w s (Fin.last K) (Fin.last K) = s := by
  simp [blockBorder]

theorem transpose_blockBorder (A : Matrix (Fin K) (Fin K) ℝ) (v w : Fin K → ℝ) (s : ℝ) :
    (blockBorder A v w s)ᵀ = blockBorder Aᵀ w v s := by
  ext i j
  induction i using Fin.lastCases <;> induction j using Fin.lastCases <;> simp

theorem blockBorder_mul (A₁ A₂ : Matrix (Fin K) (Fin K) ℝ) (v₁ w₁ v₂ w₂ : Fin K → ℝ)
    (s₁ s₂ : ℝ) :
    blockBorder A₁ v₁ w₁ s₁ * blockBorder A₂ v₂ w₂ s₂ =
      blockBorder (A₁ * A₂ + Matrix.of fun i j ↦ w₁ i * v₂ j)
        (A₂ᵀ *ᵥ v₁ + s₁ • v₂) (A₁ *ᵥ w₂ + s₂ • w₁) (v₁ ⬝ᵥ w₂ + s₁ * s₂) := by
  ext i j
  induction i using Fin.lastCases with
  | last =>
    induction j using Fin.lastCases with
    | last =>
      simp [Matrix.mul_apply, Fin.sum_univ_castSucc, dotProduct]
    | cast j =>
      simp [Matrix.mul_apply, Fin.sum_univ_castSucc, Matrix.mulVec, dotProduct, mul_comm]
  | cast i =>
    induction j using Fin.lastCases with
    | last =>
      simp [Matrix.mul_apply, Fin.sum_univ_castSucc, Matrix.mulVec, dotProduct, mul_comm]
    | cast j =>
      simp [Matrix.mul_apply, Fin.sum_univ_castSucc]

theorem blockBorder_mulVec (A : Matrix (Fin K) (Fin K) ℝ) (v w x : Fin K → ℝ) (s a : ℝ) :
    blockBorder A v w s *ᵥ Fin.snoc x a = Fin.snoc (A *ᵥ x + a • w) (v ⬝ᵥ x + s * a) := by
  ext i
  induction i using Fin.lastCases with
  | last =>
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_castSucc]
  | cast i =>
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_castSucc, mul_comm]

private lemma dotProduct_snoc (x y : Fin K → ℝ) (a b : ℝ) :
    Fin.snoc x a ⬝ᵥ Fin.snoc y b = x ⬝ᵥ y + a * b := by
  simp [dotProduct, Fin.sum_univ_castSucc]

theorem blockBorder_one :
    blockBorder (1 : Matrix (Fin K) (Fin K) ℝ) 0 0 1 = 1 := by
  ext i j
  induction i using Fin.lastCases with
  | last =>
    induction j using Fin.lastCases with
    | last => simp
    | cast j => simp [(Fin.castSucc_lt_last j).ne']
  | cast i =>
    induction j using Fin.lastCases with
    | last => simp [(Fin.castSucc_lt_last i).ne]
    | cast j => simp [Matrix.one_apply, Fin.castSucc_inj]

theorem blockBorder_isLowerTriangular {A : Matrix (Fin K) (Fin K) ℝ}
    (hA : A.IsLowerTriangular) (v : Fin K → ℝ) (s : ℝ) :
    (blockBorder A v 0 s).IsLowerTriangular := by
  intro i j hij
  induction i using Fin.lastCases with
  | last =>
    exact absurd (Fin.le_last j) hij.not_ge
  | cast i =>
    induction j using Fin.lastCases with
    | last => simp
    | cast j =>
      simp only [blockBorder_castSucc_castSucc]
      exact hA (Fin.castSucc_lt_castSucc_iff.mp hij)

theorem isUnit_of_isLowerTriangular_diag_pos {n : ℕ} {L : Matrix (Fin n) (Fin n) ℝ}
    (hL : L.IsLowerTriangular) (hdiag : ∀ i : Fin n, 0 < L i i) : IsUnit L := by
  rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, Matrix.det_of_isLowerTriangular L hL]
  exact Finset.prod_ne_zero_iff.mpr fun i _ ↦ (hdiag i).ne'

end BlockBorder

/-! ### 2. Sensor Expansion, Schur Complement Positivity, and Incremental Cholesky -/

section IncrementalCholesky

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
variable {K : ℕ}

theorem obsOp_snoc (ℓ : Fin K → StrongDual ℝ X) (ℓNew : StrongDual ℝ X) (x : X) :
    obsOp (Fin.snoc ℓ ℓNew) x = Fin.snoc (obsOp ℓ x) (ℓNew x) := by
  ext i
  induction i using Fin.lastCases <;> simp

theorem noiseCov_snoc {cov : StrongDual ℝ X → StrongDual ℝ X → ℝ}
    (hcov : ∀ a b, cov a b = cov b a) (ℓ : Fin K → StrongDual ℝ X) (ℓNew : StrongDual ℝ X) :
    noiseCov cov (Fin.snoc ℓ ℓNew) =
      blockBorder (noiseCov cov ℓ) (fun i ↦ cov (ℓ i) ℓNew) (fun i ↦ cov (ℓ i) ℓNew)
        (cov ℓNew ℓNew) := by
  ext i j
  induction i using Fin.lastCases with
  | last =>
    induction j using Fin.lastCases with
    | last => simp
    | cast j => simp [hcov ℓNew (ℓ j)]
  | cast i =>
    induction j using Fin.lastCases with
    | last => simp
    | cast j => simp

private lemma dotProduct_transpose_mulVec {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (x : Fin m → ℝ) (y : Fin n → ℝ) :
    (Aᵀ *ᵥ x) ⬝ᵥ y = x ⬝ᵥ (A *ᵥ y) := by
  simp only [dotProduct, Matrix.mulVec, Matrix.transpose_apply, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  ring

/-- **Schur complement positivity** (Section 4.1): if the expanded noise covariance matrix
`Σ_{[L, ℓ]}` is positive definite and `C * Cᵀ = Σ_L` with `C` invertible, then
`v_{ℓ,ℓ} - wᵀ w > 0` where `w = C⁻¹ v_{L,ℓ}`. -/
theorem schurComplement_pos {cov : StrongDual ℝ X → StrongDual ℝ X → ℝ}
    (hcov : ∀ a b, cov a b = cov b a) (ℓ : Fin K → StrongDual ℝ X) (ℓNew : StrongDual ℝ X)
    (hSigmaExt : (noiseCov cov (Fin.snoc ℓ ℓNew)).PosDef)
    {C : Matrix (Fin K) (Fin K) ℝ} (hC : C * Cᵀ = noiseCov cov ℓ) (hCunit : IsUnit C) :
    let v : Fin K → ℝ := fun i ↦ cov (ℓ i) ℓNew
    let w : Fin K → ℝ := C⁻¹ *ᵥ v
    0 < cov ℓNew ℓNew - w ⬝ᵥ w := by
  intro v w
  let r : Fin K → ℝ := -((C⁻¹)ᵀ *ᵥ w)
  let z : Fin (K + 1) → ℝ := Fin.snoc r 1
  have hz : z ≠ 0 := by
    intro h0
    have hlast : z (Fin.last K) = 0 := by simp [h0]
    simp [z] at hlast
  have hCdet : IsUnit C.det := (Matrix.isUnit_iff_isUnit_det C).mp hCunit
  have hCtdet : IsUnit (Cᵀ).det := by simpa using hCdet
  have hCw : C *ᵥ w = v := by
    dsimp [w]
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv C hCdet, Matrix.one_mulVec]
  have htop : noiseCov cov ℓ *ᵥ r + (1 : ℝ) • v = 0 := by
    have h2 : Cᵀ *ᵥ ((Cᵀ)⁻¹ *ᵥ w) = w := by
      rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv Cᵀ hCtdet, Matrix.one_mulVec]
    calc noiseCov cov ℓ *ᵥ r + (1 : ℝ) • v
        = (C * Cᵀ) *ᵥ (-((Cᵀ)⁻¹ *ᵥ w)) + v := by
            rw [hC, one_smul, ← Matrix.transpose_nonsing_inv C]
      _ = -(C *ᵥ (Cᵀ *ᵥ ((Cᵀ)⁻¹ *ᵥ w))) + v := by
            rw [Matrix.mulVec_neg, ← Matrix.mulVec_mulVec]
      _ = -(C *ᵥ w) + v := by rw [h2]
      _ = -v + v := by rw [hCw]
      _ = 0 := neg_add_cancel v
  have hbot : v ⬝ᵥ r + cov ℓNew ℓNew * 1 = cov ℓNew ℓNew - w ⬝ᵥ w := by
    have hvr : v ⬝ᵥ r = -(w ⬝ᵥ w) := by
      calc v ⬝ᵥ r = -(v ⬝ᵥ ((C⁻¹)ᵀ *ᵥ w)) := by simp [r]
        _ = -(((C⁻¹)ᵀ *ᵥ w) ⬝ᵥ v) := by rw [dotProduct_comm]
        _ = -(w ⬝ᵥ (C⁻¹ *ᵥ v)) := by rw [dotProduct_transpose_mulVec]
        _ = -(w ⬝ᵥ w) := rfl
    rw [hvr, mul_one]
    ring
  have hquad : z ⬝ᵥ (noiseCov cov (Fin.snoc ℓ ℓNew) *ᵥ z) = cov ℓNew ℓNew - w ⬝ᵥ w := by
    rw [noiseCov_snoc hcov ℓ ℓNew]
    dsimp [z]
    rw [blockBorder_mulVec, htop, hbot, dotProduct_snoc, dotProduct_zero, zero_add, one_mul]
  rw [← hquad]
  exact hSigmaExt.dotProduct_mulVec_pos hz

/-- Base-case `1 × 1` Cholesky factor (`Algorithm 1`, line 56): `C₁ = (√(cov(ℓ₀, ℓ₀)))`. -/
noncomputable def choleskyBase (ℓ₀ : StrongDual ℝ X)
    (cov : StrongDual ℝ X → StrongDual ℝ X → ℝ) : Matrix (Fin 1) (Fin 1) ℝ :=
  Matrix.of fun _ _ ↦ Real.sqrt (cov ℓ₀ ℓ₀)

theorem choleskyBase_def (ℓ₀ : StrongDual ℝ X) (cov : StrongDual ℝ X → StrongDual ℝ X → ℝ) :
    choleskyBase ℓ₀ cov = Matrix.of fun _ _ ↦ Real.sqrt (cov ℓ₀ ℓ₀) := rfl

@[simp, grind =]
theorem choleskyBase_apply (ℓ₀ : StrongDual ℝ X) (cov : StrongDual ℝ X → StrongDual ℝ X → ℝ)
    (i j : Fin 1) :
    choleskyBase ℓ₀ cov i j = Real.sqrt (cov ℓ₀ ℓ₀) := rfl

theorem choleskyBase_mul_transpose {cov : StrongDual ℝ X → StrongDual ℝ X → ℝ}
    {ℓ₀ : StrongDual ℝ X} (hpos : 0 < cov ℓ₀ ℓ₀) :
    choleskyBase ℓ₀ cov * (choleskyBase ℓ₀ cov)ᵀ = noiseCov cov (fun _ : Fin 1 ↦ ℓ₀) := by
  ext i j
  fin_cases i
  fin_cases j
  simp [Matrix.mul_apply, ← sq, Real.sq_sqrt hpos.le]

/-- Incremental Cholesky expansion (`Algorithm 1: CholeskyExpansion`, repaired with square root):
given lower-triangular `C ∈ ℝ^{K × K}`, covariance vector `v`, and diagonal variance `s`,
constructs `C_ext ∈ ℝ^{(K + 1) × (K + 1)}` with `w = C⁻¹ v` and `c = √(s - wᵀ w)`. -/
noncomputable def choleskyExpand (C : Matrix (Fin K) (Fin K) ℝ) (v : Fin K → ℝ) (s : ℝ) :
    Matrix (Fin (K + 1)) (Fin (K + 1)) ℝ :=
  let w : Fin K → ℝ := C⁻¹ *ᵥ v
  let β : ℝ := Real.sqrt (s - w ⬝ᵥ w)
  blockBorder C w 0 β

theorem choleskyExpand_def (C : Matrix (Fin K) (Fin K) ℝ) (v : Fin K → ℝ) (s : ℝ) :
    choleskyExpand C v s =
      blockBorder C (C⁻¹ *ᵥ v) 0 (Real.sqrt (s - (C⁻¹ *ᵥ v) ⬝ᵥ (C⁻¹ *ᵥ v))) := rfl

theorem choleskyExpand_isLowerTriangular {C : Matrix (Fin K) (Fin K) ℝ}
    (hC : C.IsLowerTriangular) (v : Fin K → ℝ) (s : ℝ) :
    (choleskyExpand C v s).IsLowerTriangular :=
  blockBorder_isLowerTriangular hC _ _

theorem choleskyExpand_diag_pos {C : Matrix (Fin K) (Fin K) ℝ}
    (hdiag : ∀ i : Fin K, 0 < C i i) {v : Fin K → ℝ} {s : ℝ}
    (hschur : 0 < s - (C⁻¹ *ᵥ v) ⬝ᵥ (C⁻¹ *ᵥ v)) (i : Fin (K + 1)) :
    0 < choleskyExpand C v s i i := by
  induction i using Fin.lastCases with
  | last =>
    simpa [choleskyExpand_def] using Real.sqrt_pos.mpr hschur
  | cast i =>
    simpa [choleskyExpand_def] using hdiag i

theorem choleskyExpand_mul_transpose {cov : StrongDual ℝ X → StrongDual ℝ X → ℝ}
    (hcov : ∀ a b, cov a b = cov b a) (ℓ : Fin K → StrongDual ℝ X) (ℓNew : StrongDual ℝ X)
    (hSigmaExt : (noiseCov cov (Fin.snoc ℓ ℓNew)).PosDef)
    {C : Matrix (Fin K) (Fin K) ℝ} (hC : C * Cᵀ = noiseCov cov ℓ) (hCunit : IsUnit C) :
    let v : Fin K → ℝ := fun i ↦ cov (ℓ i) ℓNew
    let CExt := choleskyExpand C v (cov ℓNew ℓNew)
    CExt * CExtᵀ = noiseCov cov (Fin.snoc ℓ ℓNew) := by
  intro v CExt
  have hschur : 0 < cov ℓNew ℓNew - (C⁻¹ *ᵥ v) ⬝ᵥ (C⁻¹ *ᵥ v) :=
    schurComplement_pos hcov ℓ ℓNew hSigmaExt hC hCunit
  have hCdet : IsUnit C.det := (Matrix.isUnit_iff_isUnit_det C).mp hCunit
  have hCw : C *ᵥ (C⁻¹ *ᵥ v) = v := by
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv C hCdet, Matrix.one_mulVec]
  have hβsq : Real.sqrt (cov ℓNew ℓNew - (C⁻¹ *ᵥ v) ⬝ᵥ (C⁻¹ *ᵥ v)) *
      Real.sqrt (cov ℓNew ℓNew - (C⁻¹ *ᵥ v) ⬝ᵥ (C⁻¹ *ᵥ v)) =
      cov ℓNew ℓNew - (C⁻¹ *ᵥ v) ⬝ᵥ (C⁻¹ *ᵥ v) := by
    rw [← sq]
    exact Real.sq_sqrt hschur.le
  rw [noiseCov_snoc hcov ℓ ℓNew]
  dsimp only [CExt, choleskyExpand]
  rw [transpose_blockBorder, blockBorder_mul]
  congr 1
  · ext i j
    simp [hC]
  · rw [Matrix.transpose_transpose, smul_zero, add_zero, hCw]
  · rw [smul_zero, add_zero, hCw]
  · rw [hβsq]
    ring

/-- Inductive existence of a lower-triangular positive-diagonal Cholesky factor `C` with
`C * Cᵀ = noiseCov cov ℓ` whenever `noiseCov cov ℓ` is positive definite. -/
theorem exists_choleskyFactor {cov : StrongDual ℝ X → StrongDual ℝ X → ℝ}
    (hcov : ∀ a b, cov a b = cov b a) :
    ∀ {K : ℕ} (ℓ : Fin K → StrongDual ℝ X), (noiseCov cov ℓ).PosDef →
      ∃ C : Matrix (Fin K) (Fin K) ℝ,
        C.IsLowerTriangular ∧ (∀ i : Fin K, 0 < C i i) ∧
          C * Cᵀ = noiseCov cov ℓ ∧ IsUnit C := by
  intro K
  induction K with
  | zero =>
    intro ℓ _
    refine ⟨1, ?_, fun i ↦ Fin.elim0 i, ?_, isUnit_one⟩
    · intro i _ _
      exact Fin.elim0 i
    · ext i
      exact Fin.elim0 i
  | succ K ih =>
    intro ℓ hSigmaExt
    let ℓPrev : Fin K → StrongDual ℝ X := fun i ↦ ℓ i.castSucc
    let ℓNew : StrongDual ℝ X := ℓ (Fin.last K)
    have hℓ_eq : ℓ = Fin.snoc ℓPrev ℓNew := by
      ext i
      induction i using Fin.lastCases <;> simp [ℓPrev, ℓNew]
    have hSigmaPrev : (noiseCov cov ℓPrev).PosDef := by
      have hsub : noiseCov cov ℓPrev =
          (noiseCov cov ℓ).submatrix Fin.castSucc Fin.castSucc := by
        ext i j
        simp [ℓPrev]
      rw [hsub]
      exact hSigmaExt.submatrix (Fin.castSucc_injective K)
    obtain ⟨C, hCtri, hCdiag, hCmul, hCunit⟩ := ih ℓPrev hSigmaPrev
    rw [hℓ_eq] at hSigmaExt ⊢
    let v : Fin K → ℝ := fun i ↦ cov (ℓPrev i) ℓNew
    have hschur := schurComplement_pos hcov ℓPrev ℓNew hSigmaExt hCmul hCunit
    let CExt := choleskyExpand C v (cov ℓNew ℓNew)
    have htriExt := choleskyExpand_isLowerTriangular hCtri v (cov ℓNew ℓNew)
    have hdiagExt := choleskyExpand_diag_pos hCdiag hschur
    refine ⟨CExt, htriExt, hdiagExt, ?_, isUnit_of_isLowerTriangular_diag_pos htriExt hdiagExt⟩
    exact choleskyExpand_mul_transpose hcov ℓPrev ℓNew hSigmaExt hCmul hCunit

end IncrementalCholesky

/-! ### 3. Incremental Inverse Cholesky and Rank-One Observability Gain -/

section InverseCholeskyAndGain

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
variable {K : ℕ}

/-- Incremental inverse Cholesky factor `C_{[L, ℓ]}⁻¹` (`Section 4.1`, equation `(95)`). -/
noncomputable def choleskyExpandInv (C : Matrix (Fin K) (Fin K) ℝ) (v : Fin K → ℝ) (s : ℝ) :
    Matrix (Fin (K + 1)) (Fin (K + 1)) ℝ :=
  let w : Fin K → ℝ := C⁻¹ *ᵥ v
  let β : ℝ := Real.sqrt (s - w ⬝ᵥ w)
  let r : Fin K → ℝ := -β⁻¹ • ((C⁻¹)ᵀ *ᵥ w)
  blockBorder C⁻¹ r 0 β⁻¹

theorem choleskyExpandInv_def (C : Matrix (Fin K) (Fin K) ℝ) (v : Fin K → ℝ) (s : ℝ) :
    choleskyExpandInv C v s =
      let w : Fin K → ℝ := C⁻¹ *ᵥ v
      let β : ℝ := Real.sqrt (s - w ⬝ᵥ w)
      blockBorder C⁻¹ (-β⁻¹ • ((C⁻¹)ᵀ *ᵥ w)) 0 β⁻¹ := rfl

theorem choleskyExpand_mul_choleskyExpandInv {C : Matrix (Fin K) (Fin K) ℝ}
    (hCunit : IsUnit C) {v : Fin K → ℝ} {s : ℝ}
    (hschur : 0 < s - (C⁻¹ *ᵥ v) ⬝ᵥ (C⁻¹ *ᵥ v)) :
    choleskyExpand C v s * choleskyExpandInv C v s = 1 := by
  have hβpos : 0 < Real.sqrt (s - (C⁻¹ *ᵥ v) ⬝ᵥ (C⁻¹ *ᵥ v)) := Real.sqrt_pos.mpr hschur
  have hCdet : IsUnit C.det := (Matrix.isUnit_iff_isUnit_det C).mp hCunit
  dsimp only [choleskyExpand, choleskyExpandInv]
  rw [blockBorder_mul, ← blockBorder_one]
  congr 1
  · ext i j
    simp [Matrix.mul_nonsing_inv C hCdet]
  · rw [smul_smul, mul_neg, mul_inv_cancel₀ hβpos.ne', neg_one_smul, add_neg_cancel]
  · ext i
    simp
  · rw [dotProduct_zero, zero_add]
    exact mul_inv_cancel₀ hβpos.ne'

theorem choleskyExpandInv_mul_choleskyExpand {C : Matrix (Fin K) (Fin K) ℝ}
    (hCunit : IsUnit C) {v : Fin K → ℝ} {s : ℝ}
    (hschur : 0 < s - (C⁻¹ *ᵥ v) ⬝ᵥ (C⁻¹ *ᵥ v)) :
    choleskyExpandInv C v s * choleskyExpand C v s = 1 := by
  have hβpos : 0 < Real.sqrt (s - (C⁻¹ *ᵥ v) ⬝ᵥ (C⁻¹ *ᵥ v)) := Real.sqrt_pos.mpr hschur
  have hCdet : IsUnit C.det := (Matrix.isUnit_iff_isUnit_det C).mp hCunit
  have hCtdet : IsUnit (Cᵀ).det := by simpa using hCdet
  dsimp only [choleskyExpandInv, choleskyExpand]
  rw [blockBorder_mul, ← blockBorder_one]
  congr 1
  · ext i j
    simp [Matrix.nonsing_inv_mul C hCdet]
  · rw [Matrix.mulVec_smul, Matrix.transpose_nonsing_inv C, Matrix.mulVec_mulVec,
      Matrix.mul_nonsing_inv Cᵀ hCtdet, Matrix.one_mulVec, neg_smul, neg_add_cancel]
  · ext i
    simp
  · rw [dotProduct_zero, zero_add]
    exact inv_mul_cancel₀ hβpos.ne'

theorem choleskyExpand_inv_eq {C : Matrix (Fin K) (Fin K) ℝ}
    (hCunit : IsUnit C) {v : Fin K → ℝ} {s : ℝ}
    (hschur : 0 < s - (C⁻¹ *ᵥ v) ⬝ᵥ (C⁻¹ *ᵥ v)) :
    (choleskyExpand C v s)⁻¹ = choleskyExpandInv C v s :=
  Matrix.inv_eq_right_inv (choleskyExpand_mul_choleskyExpandInv hCunit hschur)

theorem inv_noiseCov_snoc_eq {cov : StrongDual ℝ X → StrongDual ℝ X → ℝ}
    (hcov : ∀ a b, cov a b = cov b a) (ℓ : Fin K → StrongDual ℝ X) (ℓNew : StrongDual ℝ X)
    (hSigmaExt : (noiseCov cov (Fin.snoc ℓ ℓNew)).PosDef)
    {C : Matrix (Fin K) (Fin K) ℝ} (hC : C * Cᵀ = noiseCov cov ℓ) (hCunit : IsUnit C) :
    let v : Fin K → ℝ := fun i ↦ cov (ℓ i) ℓNew
    let CExtInv := choleskyExpandInv C v (cov ℓNew ℓNew)
    (noiseCov cov (Fin.snoc ℓ ℓNew))⁻¹ = CExtInvᵀ * CExtInv := by
  intro v CExtInv
  have hschur := schurComplement_pos hcov ℓ ℓNew hSigmaExt hC hCunit
  have hmul := choleskyExpand_mul_transpose hcov ℓ ℓNew hSigmaExt hC hCunit
  have hinv := choleskyExpand_inv_eq hCunit hschur
  rw [← hmul, Matrix.mul_inv_rev, ← Matrix.transpose_nonsing_inv, hinv]

/-- Identity `\mathbf{r}_{L,\ell} = -\frac{1}{c_{\ell,\ell}} \Sigma_L^{-1} \mathbf{v}_{L,\ell}`
(`Section 4.1`, equation `(110)`). -/
theorem choleskyInvVec_eq_inv_noiseCov_mulVec {C SigmaL : Matrix (Fin K) (Fin K) ℝ}
    (hC : C * Cᵀ = SigmaL) (v : Fin K → ℝ) (β : ℝ) :
    -β⁻¹ • ((C⁻¹)ᵀ *ᵥ (C⁻¹ *ᵥ v)) = -β⁻¹ • (SigmaL⁻¹ *ᵥ v) := by
  have hSinv : SigmaL⁻¹ = (C⁻¹)ᵀ * C⁻¹ := by
    rw [← hC, Matrix.mul_inv_rev, Matrix.transpose_nonsing_inv]
  rw [hSinv, Matrix.mulVec_mulVec]

/-- Rank-one observability gain (`Algorithm 2: ObservabilityGain` in `631_cholesky.tex`):
`‖[L, ℓ](x)‖_{Σ_{[L, ℓ]}⁻¹}² - ‖L x‖_{Σ_L⁻¹}² = (ℓ(x) - wᵀ z)² / (cov(ℓ, ℓ) - wᵀ w)`
where `z = C_L⁻¹ L x` and `w = C_L⁻¹ v_{L, ℓ}`. -/
noncomputable def observabilityGain (C : Matrix (Fin K) (Fin K) ℝ)
    (cov : StrongDual ℝ X → StrongDual ℝ X → ℝ) (ℓ : Fin K → StrongDual ℝ X)
    (ℓNew : StrongDual ℝ X) (x : X) : ℝ :=
  let d : Fin K → ℝ := obsOp ℓ x
  let z : Fin K → ℝ := C⁻¹ *ᵥ d
  let v : Fin K → ℝ := fun i ↦ cov (ℓ i) ℓNew
  let w : Fin K → ℝ := C⁻¹ *ᵥ v
  (ℓNew x - w ⬝ᵥ z) ^ 2 / (cov ℓNew ℓNew - w ⬝ᵥ w)

theorem observabilityGain_def (C : Matrix (Fin K) (Fin K) ℝ)
    (cov : StrongDual ℝ X → StrongDual ℝ X → ℝ) (ℓ : Fin K → StrongDual ℝ X)
    (ℓNew : StrongDual ℝ X) (x : X) :
    observabilityGain C cov ℓ ℓNew x =
      (ℓNew x - (C⁻¹ *ᵥ (fun i ↦ cov (ℓ i) ℓNew)) ⬝ᵥ (C⁻¹ *ᵥ obsOp ℓ x)) ^ 2 /
        (cov ℓNew ℓNew -
          (C⁻¹ *ᵥ (fun i ↦ cov (ℓ i) ℓNew)) ⬝ᵥ (C⁻¹ *ᵥ (fun i ↦ cov (ℓ i) ℓNew))) := rfl

/-- Base case `K = 0` of `Algorithm 2` (line 188): `observabilityGain = ℓ(x)² / cov(ℓ, ℓ)`. -/
theorem observabilityGain_zero_eq (C : Matrix (Fin 0) (Fin 0) ℝ)
    (cov : StrongDual ℝ X → StrongDual ℝ X → ℝ) (ℓ : Fin 0 → StrongDual ℝ X)
    (ℓNew : StrongDual ℝ X) (x : X) :
    observabilityGain C cov ℓ ℓNew x = (ℓNew x) ^ 2 / cov ℓNew ℓNew := by
  simp [observabilityGain_def]

/-- Exact rank-one norm increment (`\eqref{eq:Bayes:observabilityimprovement}`):
`‖[L, ℓ](x)‖_{Σ_{[L, ℓ]}⁻¹}² = ‖L x‖_{Σ_L⁻¹}² + (r_{L, ℓ}ᵀ L x + ℓ(x) / c_{ℓ, ℓ})²`. -/
theorem sq_dataNorm_snoc_eq_rankOne {cov : StrongDual ℝ X → StrongDual ℝ X → ℝ}
    (hcov : ∀ a b, cov a b = cov b a) (ℓ : Fin K → StrongDual ℝ X) (ℓNew : StrongDual ℝ X)
    (hSigmaExt : (noiseCov cov (Fin.snoc ℓ ℓNew)).PosDef)
    {C : Matrix (Fin K) (Fin K) ℝ} (hC : C * Cᵀ = noiseCov cov ℓ) (hCunit : IsUnit C) (x : X) :
    let v : Fin K → ℝ := fun i ↦ cov (ℓ i) ℓNew
    let w : Fin K → ℝ := C⁻¹ *ᵥ v
    let β : ℝ := Real.sqrt (cov ℓNew ℓNew - w ⬝ᵥ w)
    let r : Fin K → ℝ := -β⁻¹ • ((C⁻¹)ᵀ *ᵥ w)
    dataNorm (noiseCov cov (Fin.snoc ℓ ℓNew)) (obsOp (Fin.snoc ℓ ℓNew) x) ^ 2 =
      dataNorm (noiseCov cov ℓ) (obsOp ℓ x) ^ 2 + (r ⬝ᵥ obsOp ℓ x + ℓNew x / β) ^ 2 := by
  intro v w β r
  have hschur := schurComplement_pos hcov ℓ ℓNew hSigmaExt hC hCunit
  have hmulExt := choleskyExpand_mul_transpose hcov ℓ ℓNew hSigmaExt hC hCunit
  have hinvExt := choleskyExpand_inv_eq hCunit hschur
  have hSigmaL : (noiseCov cov ℓ).PosDef := by
    have hsub : noiseCov cov ℓ =
        (noiseCov cov (Fin.snoc ℓ ℓNew)).submatrix Fin.castSucc Fin.castSucc := by
      ext i j
      simp
    rw [hsub]
    exact hSigmaExt.submatrix (Fin.castSucc_injective K)
  rw [sq_dataNorm hSigmaExt, sq_dataNorm hSigmaL, dataInner_def, dataInner_def]
  rw [weightedInner_inv_eq_of_mul_transpose hmulExt, weightedInner_inv_eq_of_mul_transpose hC]
  rw [hinvExt, obsOp_snoc]
  dsimp only [choleskyExpandInv]
  rw [blockBorder_mulVec, dotProduct_snoc]
  have hfirst : C⁻¹ *ᵥ obsOp ℓ x + ℓNew x • (0 : Fin K → ℝ) = C⁻¹ *ᵥ obsOp ℓ x := by
    simp
  have hsecond : (-β⁻¹ • ((C⁻¹)ᵀ *ᵥ w)) ⬝ᵥ obsOp ℓ x + β⁻¹ * ℓNew x =
      r ⬝ᵥ obsOp ℓ x + ℓNew x / β := by
    simp [r, div_eq_inv_mul, mul_comm]
  rw [hfirst, hsecond, sq]

/-- Rank-one norm increment in terms of `observabilityGain` (`Algorithm 2`):
`‖[L, ℓ](x)‖_{Σ_{[L, ℓ]}⁻¹}² = ‖L x‖_{Σ_L⁻¹}² + observabilityGain C cov ℓ ℓNew x`. -/
theorem sq_dataNorm_snoc_eq_add_observabilityGain {cov : StrongDual ℝ X → StrongDual ℝ X → ℝ}
    (hcov : ∀ a b, cov a b = cov b a) (ℓ : Fin K → StrongDual ℝ X) (ℓNew : StrongDual ℝ X)
    (hSigmaExt : (noiseCov cov (Fin.snoc ℓ ℓNew)).PosDef)
    {C : Matrix (Fin K) (Fin K) ℝ} (hC : C * Cᵀ = noiseCov cov ℓ) (hCunit : IsUnit C) (x : X) :
    dataNorm (noiseCov cov (Fin.snoc ℓ ℓNew)) (obsOp (Fin.snoc ℓ ℓNew) x) ^ 2 =
      dataNorm (noiseCov cov ℓ) (obsOp ℓ x) ^ 2 + observabilityGain C cov ℓ ℓNew x := by
  rw [sq_dataNorm_snoc_eq_rankOne hcov ℓ ℓNew hSigmaExt hC hCunit x, observabilityGain_def]
  set v : Fin K → ℝ := fun i ↦ cov (ℓ i) ℓNew
  set w : Fin K → ℝ := C⁻¹ *ᵥ v
  set z : Fin K → ℝ := C⁻¹ *ᵥ obsOp ℓ x
  have hschur : 0 < cov ℓNew ℓNew - w ⬝ᵥ w :=
    schurComplement_pos hcov ℓ ℓNew hSigmaExt hC hCunit
  set β : ℝ := Real.sqrt (cov ℓNew ℓNew - w ⬝ᵥ w)
  have hβpos : 0 < β := Real.sqrt_pos.mpr hschur
  have hr : (-β⁻¹ • ((C⁻¹)ᵀ *ᵥ w)) ⬝ᵥ obsOp ℓ x + ℓNew x / β =
      (ℓNew x - w ⬝ᵥ z) / β := by
    have hwz : ((C⁻¹)ᵀ *ᵥ w) ⬝ᵥ obsOp ℓ x = w ⬝ᵥ z :=
      dotProduct_transpose_mulVec C⁻¹ w (obsOp ℓ x)
    rw [smul_dotProduct, smul_eq_mul, hwz]
    field_simp [hβpos.ne']
    ring
  rw [hr, div_pow, Real.sq_sqrt hschur.le]

theorem observabilityGain_nonneg {cov : StrongDual ℝ X → StrongDual ℝ X → ℝ}
    (hcov : ∀ a b, cov a b = cov b a) (ℓ : Fin K → StrongDual ℝ X) (ℓNew : StrongDual ℝ X)
    (hSigmaExt : (noiseCov cov (Fin.snoc ℓ ℓNew)).PosDef)
    {C : Matrix (Fin K) (Fin K) ℝ} (hC : C * Cᵀ = noiseCov cov ℓ) (hCunit : IsUnit C) (x : X) :
    0 ≤ observabilityGain C cov ℓ ℓNew x := by
  rw [observabilityGain_def]
  have hschur := schurComplement_pos hcov ℓ ℓNew hSigmaExt hC hCunit
  exact div_nonneg (sq_nonneg _) hschur.le

/-- Already-selected sensors yield zero observability gain
(`observabilityGain C cov ℓ (ℓ i) x = 0`). -/
theorem observabilityGain_self_eq_zero {cov : StrongDual ℝ X → StrongDual ℝ X → ℝ}
    (hcov : ∀ a b, cov a b = cov b a) (ℓ : Fin K → StrongDual ℝ X)
    {C : Matrix (Fin K) (Fin K) ℝ} (hC : C * Cᵀ = noiseCov cov ℓ) (hCunit : IsUnit C)
    (i : Fin K) (x : X) :
    observabilityGain C cov ℓ (ℓ i) x = 0 := by
  rw [observabilityGain_def]
  set v : Fin K → ℝ := fun j ↦ cov (ℓ j) (ℓ i)
  set w : Fin K → ℝ := C⁻¹ *ᵥ v
  set z : Fin K → ℝ := C⁻¹ *ᵥ obsOp ℓ x
  have hCdet : IsUnit C.det := (Matrix.isUnit_iff_isUnit_det C).mp hCunit
  have hv_eq : v = (C * Cᵀ) *ᵥ Pi.single i 1 := by
    rw [hC]
    ext j
    simp [v, Matrix.mulVec_single, hcov (ℓ j) (ℓ i)]
  have hw_eq : w = Cᵀ *ᵥ Pi.single i 1 := by
    dsimp [w]
    rw [hv_eq, ← Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
      Matrix.nonsing_inv_mul C hCdet, Matrix.one_mulVec]
  have hnum : ℓ i x - w ⬝ᵥ z = 0 := by
    have hwz : w ⬝ᵥ z = ℓ i x := by
      calc w ⬝ᵥ z
          = (Cᵀ *ᵥ Pi.single i (1 : ℝ)) ⬝ᵥ (C⁻¹ *ᵥ obsOp ℓ x) := by rw [hw_eq]
        _ = (Pi.single i (1 : ℝ)) ⬝ᵥ (C *ᵥ (C⁻¹ *ᵥ obsOp ℓ x)) :=
              dotProduct_transpose_mulVec C (Pi.single i (1 : ℝ)) (C⁻¹ *ᵥ obsOp ℓ x)
        _ = (Pi.single i (1 : ℝ)) ⬝ᵥ obsOp ℓ x := by
              rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv C hCdet, Matrix.one_mulVec]
        _ = ℓ i x := by simp
    rw [hwz, sub_self]
  simp [hnum]

/-- Any candidate sensor with strictly positive `observabilityGain` is distinct from all
previously selected sensors `ℓ 0, ..., ℓ (K - 1)`. -/
theorem ne_of_observabilityGain_pos {cov : StrongDual ℝ X → StrongDual ℝ X → ℝ}
    (hcov : ∀ a b, cov a b = cov b a) (ℓ : Fin K → StrongDual ℝ X) (ℓNew : StrongDual ℝ X)
    {C : Matrix (Fin K) (Fin K) ℝ} (hC : C * Cᵀ = noiseCov cov ℓ) (hCunit : IsUnit C) (x : X)
    (hgain : 0 < observabilityGain C cov ℓ ℓNew x) (i : Fin K) :
    ℓNew ≠ ℓ i := by
  rintro rfl
  rw [observabilityGain_self_eq_zero hcov ℓ hC hCunit i x] at hgain
  exact lt_irrefl 0 hgain

end InverseCholeskyAndGain

/-! ### 4. Monotonicity of Observability and Posterior Loewner Order Under Sensor Expansion -/

section ExpansionMonotonicity

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
variable {K M p : ℕ}

/-- Monotonicity of the data norm under sensor expansion
(`\eqref{eq:Bayes:observabilityimprovement}`):
`‖L x‖_{Σ_L⁻¹} ≤ ‖[L, ℓ](x)‖_{Σ_{[L, ℓ]}⁻¹}` for every state `x ∈ X`. -/
theorem dataNorm_le_dataNorm_snoc {cov : StrongDual ℝ X → StrongDual ℝ X → ℝ}
    (hcov : ∀ a b, cov a b = cov b a) (ℓ : Fin K → StrongDual ℝ X) (ℓNew : StrongDual ℝ X)
    (hSigmaExt : (noiseCov cov (Fin.snoc ℓ ℓNew)).PosDef) (x : X) :
    dataNorm (noiseCov cov ℓ) (obsOp ℓ x) ≤
      dataNorm (noiseCov cov (Fin.snoc ℓ ℓNew)) (obsOp (Fin.snoc ℓ ℓNew) x) := by
  have hSigmaL : (noiseCov cov ℓ).PosDef := by
    have hsub : noiseCov cov ℓ =
        (noiseCov cov (Fin.snoc ℓ ℓNew)).submatrix Fin.castSucc Fin.castSucc := by
      ext i j
      simp
    rw [hsub]
    exact hSigmaExt.submatrix (Fin.castSucc_injective K)
  obtain ⟨C, _, _, hCmul, hCunit⟩ := exists_choleskyFactor hcov ℓ hSigmaL
  have hsq : dataNorm (noiseCov cov ℓ) (obsOp ℓ x) ^ 2 ≤
      dataNorm (noiseCov cov (Fin.snoc ℓ ℓNew)) (obsOp (Fin.snoc ℓ ℓNew) x) ^ 2 := by
    rw [sq_dataNorm_snoc_eq_add_observabilityGain hcov ℓ ℓNew hSigmaExt hCmul hCunit x]
    exact le_add_of_nonneg_right
      (observabilityGain_nonneg hcov ℓ ℓNew hSigmaExt hCmul hCunit x)
  exact le_of_sq_le_sq hsq (dataNorm_nonneg _ _)

/-- Monotonicity of the observation continuity constant `γ_L ≤ γ_{[L, ℓ]}` under sensor expansion.
-/
theorem obsContinuity_le_snoc [Nontrivial X] {cov : StrongDual ℝ X → StrongDual ℝ X → ℝ}
    (hcov : ∀ a b, cov a b = cov b a) (ℓ : Fin K → StrongDual ℝ X) (ℓNew : StrongDual ℝ X)
    (hSigmaExt : (noiseCov cov (Fin.snoc ℓ ℓNew)).PosDef) :
    obsContinuity (noiseCov cov ℓ) (obsOp ℓ) ≤
      obsContinuity (noiseCov cov (Fin.snoc ℓ ℓNew)) (obsOp (Fin.snoc ℓ ℓNew)) := by
  obtain ⟨x₀, hx₀⟩ := exists_ne (0 : X)
  let u₀ : X := ‖x₀‖⁻¹ • x₀
  have hu₀ : ‖u₀‖ = 1 := by
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx₀)]
  have hne : {r : ℝ | ∃ x : X, ‖x‖ = 1 ∧
      r = dataNorm (noiseCov cov ℓ) (obsOp ℓ x)}.Nonempty :=
    ⟨dataNorm (noiseCov cov ℓ) (obsOp ℓ u₀), u₀, hu₀, rfl⟩
  rw [obsContinuity_def]
  refine csSup_le hne ?_
  rintro r ⟨x, hx, rfl⟩
  calc dataNorm (noiseCov cov ℓ) (obsOp ℓ x)
      ≤ dataNorm (noiseCov cov (Fin.snoc ℓ ℓNew)) (obsOp (Fin.snoc ℓ ℓNew) x) :=
          dataNorm_le_dataNorm_snoc hcov ℓ ℓNew hSigmaExt x
    _ ≤ obsContinuity (noiseCov cov (Fin.snoc ℓ ℓNew)) (obsOp (Fin.snoc ℓ ℓNew)) * ‖x‖ :=
          dataNorm_obs_le_obsContinuity_mul hSigmaExt (obsOp (Fin.snoc ℓ ℓNew)) x
    _ = obsContinuity (noiseCov cov (Fin.snoc ℓ ℓNew)) (obsOp (Fin.snoc ℓ ℓNew)) := by
          rw [hx, mul_one]

/-- Monotonicity of `β_G(θ)` under sensor expansion: `β_{G_L}(θ) ≤ β_{G_{[L, ℓ]}}(θ)`. -/
theorem paramObsCoef_le_snoc {cov : StrongDual ℝ X → StrongDual ℝ X → ℝ}
    (hcov : ∀ a b, cov a b = cov b a) (ℓ : Fin K → StrongDual ℝ X) (ℓNew : StrongDual ℝ X)
    (hSigmaExt : (noiseCov cov (Fin.snoc ℓ ℓNew)).PosDef)
    {SigmaPr : Matrix (Fin M) (Fin M) ℝ} (hSigmaPr : SigmaPr.PosDef)
    (stateMap : (Fin p → ℝ) → (Fin M → ℝ) →L[ℝ] X) (θ : Fin p → ℝ) :
    paramObsCoef (noiseCov cov ℓ) SigmaPr (paramToObsMap (obsOp ℓ) stateMap θ) ≤
      paramObsCoef (noiseCov cov (Fin.snoc ℓ ℓNew)) SigmaPr
        (paramToObsMap (obsOp (Fin.snoc ℓ ℓNew)) stateMap θ) := by
  rcases Nat.eq_zero_or_pos M with rfl | hM
  · have hzero : paramObsCoef (noiseCov cov ℓ) SigmaPr
        (paramToObsMap (obsOp ℓ) stateMap θ) = 0 := by
      rw [paramObsCoef_def]
      have hempty : {r : ℝ | ∃ u : Fin 0 → ℝ, u ≠ 0 ∧
          r = dataNorm (noiseCov cov ℓ)
            (paramToObsMap (obsOp ℓ) stateMap θ u) / priorNorm SigmaPr u} = ∅ :=
        Set.eq_empty_iff_forall_notMem.mpr fun _ ⟨u, hu, _⟩ ↦ hu (Subsingleton.elim u 0)
      rw [hempty, Real.sInf_empty]
    rw [hzero]
    exact paramObsCoef_nonneg _ _ _
  · obtain ⟨m, rfl⟩ : ∃ m, M = m + 1 := ⟨M - 1, (Nat.succ_pred_eq_of_pos hM).symm⟩
    refine le_paramObsCoef_of_forall (noiseCov cov (Fin.snoc ℓ ℓNew)) hSigmaPr
      (paramToObsMap (obsOp (Fin.snoc ℓ ℓNew)) stateMap θ) fun u _ ↦ ?_
    calc paramObsCoef (noiseCov cov ℓ) SigmaPr
          (paramToObsMap (obsOp ℓ) stateMap θ) * priorNorm SigmaPr u
        ≤ dataNorm (noiseCov cov ℓ) (obsOp ℓ (stateMap θ u)) :=
            paramObsCoef_mul_priorNorm_le hSigmaPr (paramToObsMap (obsOp ℓ) stateMap θ) u
      _ ≤ dataNorm (noiseCov cov (Fin.snoc ℓ ℓNew)) (obsOp (Fin.snoc ℓ ℓNew) (stateMap θ u)) :=
            dataNorm_le_dataNorm_snoc hcov ℓ ℓNew hSigmaExt (stateMap θ u)

/-- Monotonicity of `β_{L | W}(θ)` under sensor expansion: `β_{L | W}(θ) ≤ β_{[L, ℓ] | W}(θ)`. -/
theorem stateObsCoef_le_snoc {cov : StrongDual ℝ X → StrongDual ℝ X → ℝ}
    (hcov : ∀ a b, cov a b = cov b a) (ℓ : Fin K → StrongDual ℝ X) (ℓNew : StrongDual ℝ X)
    (hSigmaExt : (noiseCov cov (Fin.snoc ℓ ℓNew)).PosDef) (W : Submodule ℝ X) :
    stateObsCoef (noiseCov cov ℓ) (obsOp ℓ) W ≤
      stateObsCoef (noiseCov cov (Fin.snoc ℓ ℓNew)) (obsOp (Fin.snoc ℓ ℓNew)) W := by
  by_cases hW : Nontrivial W
  · obtain ⟨⟨x₀, hx₀W⟩, hx₀ne⟩ := exists_ne (0 : W)
    have hx₀ : x₀ ≠ 0 := fun h ↦ hx₀ne (Subtype.ext h)
    have hne : {r : ℝ | ∃ x ∈ W, x ≠ 0 ∧
        r = dataNorm (noiseCov cov (Fin.snoc ℓ ℓNew))
          (obsOp (Fin.snoc ℓ ℓNew) x) / ‖x‖}.Nonempty :=
      ⟨dataNorm (noiseCov cov (Fin.snoc ℓ ℓNew)) (obsOp (Fin.snoc ℓ ℓNew) x₀) / ‖x₀‖,
        x₀, hx₀W, hx₀, rfl⟩
    rw [stateObsCoef_def]
    refine le_csInf hne ?_
    rintro r ⟨x, hxW, hx, rfl⟩
    have hxpos : 0 < ‖x‖ := norm_pos_iff.mpr hx
    rw [le_div_iff₀ hxpos]
    calc stateObsCoef (noiseCov cov ℓ) (obsOp ℓ) W * ‖x‖
        ≤ dataNorm (noiseCov cov ℓ) (obsOp ℓ x) := stateObsCoef_mul_norm_le _ _ hxW
      _ ≤ dataNorm (noiseCov cov (Fin.snoc ℓ ℓNew)) (obsOp (Fin.snoc ℓ ℓNew) x) :=
            dataNorm_le_dataNorm_snoc hcov ℓ ℓNew hSigmaExt x
  · rw [not_nontrivial_iff_subsingleton] at hW
    have hzero : stateObsCoef (noiseCov cov ℓ) (obsOp ℓ) W = 0 := by
      rw [stateObsCoef_def]
      have hempty : {r : ℝ | ∃ x ∈ W, x ≠ 0 ∧
          r = dataNorm (noiseCov cov ℓ) (obsOp ℓ x) / ‖x‖} = ∅ := by
        refine Set.eq_empty_iff_forall_notMem.mpr fun _ ⟨x, hxW, hx, _⟩ ↦ ?_
        have hsub : (⟨x, hxW⟩ : W) = 0 := Subsingleton.elim _ 0
        exact hx (Subtype.ext_iff.mp hsub)
      rw [hempty, Real.sInf_empty]
    rw [hzero]
    exact stateObsCoef_nonneg _ _ _

/-- Monotonicity of `β̃_G(θ)` under sensor expansion. -/
theorem surrogateParamObsCoef_le_snoc {cov : StrongDual ℝ X → StrongDual ℝ X → ℝ}
    (hcov : ∀ a b, cov a b = cov b a) (ℓ : Fin K → StrongDual ℝ X) (ℓNew : StrongDual ℝ X)
    (hSigmaExt : (noiseCov cov (Fin.snoc ℓ ℓNew)).PosDef)
    {SigmaPr : Matrix (Fin M) (Fin M) ℝ} (hSigmaPr : SigmaPr.PosDef)
    (surrogateMap : (Fin p → ℝ) → (Fin M → ℝ) → X) (θ : Fin p → ℝ) :
    surrogateParamObsCoef (noiseCov cov ℓ) SigmaPr (obsOp ℓ) surrogateMap θ ≤
      surrogateParamObsCoef (noiseCov cov (Fin.snoc ℓ ℓNew)) SigmaPr
        (obsOp (Fin.snoc ℓ ℓNew)) surrogateMap θ := by
  rcases Nat.eq_zero_or_pos M with rfl | hM
  · have hzero : surrogateParamObsCoef (noiseCov cov ℓ) SigmaPr (obsOp ℓ) surrogateMap θ = 0 := by
      rw [surrogateParamObsCoef_def]
      have hempty : {r : ℝ | ∃ u : Fin 0 → ℝ, u ≠ 0 ∧
          r = dataNorm (noiseCov cov ℓ) (obsOp ℓ (surrogateMap θ u)) / priorNorm SigmaPr u} = ∅ :=
        Set.eq_empty_iff_forall_notMem.mpr fun _ ⟨u, hu, _⟩ ↦ hu (Subsingleton.elim u 0)
      rw [hempty, Real.sInf_empty]
    rw [hzero]
    exact surrogateParamObsCoef_nonneg _ _ _ _ _
  · obtain ⟨m, rfl⟩ : ∃ m, M = m + 1 := ⟨M - 1, (Nat.succ_pred_eq_of_pos hM).symm⟩
    let u₀ : Fin (m + 1) → ℝ := Pi.single 0 1
    have hu₀ : u₀ ≠ 0 := by simp [u₀]
    have hne : {r : ℝ | ∃ u : Fin (m + 1) → ℝ, u ≠ 0 ∧
        r = dataNorm (noiseCov cov (Fin.snoc ℓ ℓNew))
          (obsOp (Fin.snoc ℓ ℓNew) (surrogateMap θ u)) / priorNorm SigmaPr u}.Nonempty :=
      ⟨dataNorm (noiseCov cov (Fin.snoc ℓ ℓNew))
          (obsOp (Fin.snoc ℓ ℓNew) (surrogateMap θ u₀)) / priorNorm SigmaPr u₀,
        u₀, hu₀, rfl⟩
    have hbdd : BddBelow {r : ℝ | ∃ u : Fin (m + 1) → ℝ, u ≠ 0 ∧
        r = dataNorm (noiseCov cov ℓ) (obsOp ℓ (surrogateMap θ u)) / priorNorm SigmaPr u} :=
      ⟨0, fun _ ⟨_, _, hr⟩ ↦ hr ▸ div_nonneg (dataNorm_nonneg _ _) (priorNorm_nonneg _ _)⟩
    rw [surrogateParamObsCoef_def]
    refine le_csInf hne ?_
    rintro r ⟨u, hu, rfl⟩
    have hpr_pos : 0 < priorNorm SigmaPr u := priorNorm_pos hSigmaPr hu
    calc surrogateParamObsCoef (noiseCov cov ℓ) SigmaPr (obsOp ℓ) surrogateMap θ
        ≤ dataNorm (noiseCov cov ℓ) (obsOp ℓ (surrogateMap θ u)) / priorNorm SigmaPr u := by
            rw [surrogateParamObsCoef_def]
            exact csInf_le hbdd ⟨u, hu, rfl⟩
      _ ≤ dataNorm (noiseCov cov (Fin.snoc ℓ ℓNew))
            (obsOp (Fin.snoc ℓ ℓNew) (surrogateMap θ u)) / priorNorm SigmaPr u :=
            div_le_div_of_nonneg_right
              (dataNorm_le_dataNorm_snoc hcov ℓ ℓNew hSigmaExt (surrogateMap θ u)) hpr_pos.le

/-- Monotonicity of `β̃_{L | W}(θ)` under sensor expansion. -/
theorem surrogateStateObsCoef_le_snoc {cov : StrongDual ℝ X → StrongDual ℝ X → ℝ}
    (hcov : ∀ a b, cov a b = cov b a) (ℓ : Fin K → StrongDual ℝ X) (ℓNew : StrongDual ℝ X)
    (hSigmaExt : (noiseCov cov (Fin.snoc ℓ ℓNew)).PosDef)
    (surrogateMap : (Fin p → ℝ) → (Fin M → ℝ) → X) (θ : Fin p → ℝ) :
    surrogateStateObsCoef (noiseCov cov ℓ) (obsOp ℓ) surrogateMap θ ≤
      surrogateStateObsCoef (noiseCov cov (Fin.snoc ℓ ℓNew))
        (obsOp (Fin.snoc ℓ ℓNew)) surrogateMap θ := by
  rcases Nat.eq_zero_or_pos M with rfl | hM
  · have hzero : surrogateStateObsCoef (noiseCov cov ℓ) (obsOp ℓ) surrogateMap θ = 0 := by
      rw [surrogateStateObsCoef_def]
      have hempty : {r : ℝ | ∃ u : Fin 0 → ℝ, u ≠ 0 ∧
          r = dataNorm (noiseCov cov ℓ) (obsOp ℓ (surrogateMap θ u)) / ‖surrogateMap θ u‖} = ∅ :=
        Set.eq_empty_iff_forall_notMem.mpr fun _ ⟨u, hu, _⟩ ↦ hu (Subsingleton.elim u 0)
      rw [hempty, Real.sInf_empty]
    rw [hzero]
    exact surrogateStateObsCoef_nonneg _ _ _ _
  · obtain ⟨m, rfl⟩ : ∃ m, M = m + 1 := ⟨M - 1, (Nat.succ_pred_eq_of_pos hM).symm⟩
    let u₀ : Fin (m + 1) → ℝ := Pi.single 0 1
    have hu₀ : u₀ ≠ 0 := by simp [u₀]
    have hne : {r : ℝ | ∃ u : Fin (m + 1) → ℝ, u ≠ 0 ∧
        r = dataNorm (noiseCov cov (Fin.snoc ℓ ℓNew))
          (obsOp (Fin.snoc ℓ ℓNew) (surrogateMap θ u)) / ‖surrogateMap θ u‖}.Nonempty :=
      ⟨dataNorm (noiseCov cov (Fin.snoc ℓ ℓNew))
          (obsOp (Fin.snoc ℓ ℓNew) (surrogateMap θ u₀)) / ‖surrogateMap θ u₀‖,
        u₀, hu₀, rfl⟩
    have hbdd : BddBelow {r : ℝ | ∃ u : Fin (m + 1) → ℝ, u ≠ 0 ∧
        r = dataNorm (noiseCov cov ℓ) (obsOp ℓ (surrogateMap θ u)) / ‖surrogateMap θ u‖} :=
      ⟨0, fun _ ⟨_, _, hr⟩ ↦ hr ▸ div_nonneg (dataNorm_nonneg _ _) (norm_nonneg _)⟩
    rw [surrogateStateObsCoef_def]
    refine le_csInf hne ?_
    rintro r ⟨u, hu, rfl⟩
    calc surrogateStateObsCoef (noiseCov cov ℓ) (obsOp ℓ) surrogateMap θ
        ≤ dataNorm (noiseCov cov ℓ) (obsOp ℓ (surrogateMap θ u)) / ‖surrogateMap θ u‖ := by
            rw [surrogateStateObsCoef_def]
            exact csInf_le hbdd ⟨u, hu, rfl⟩
      _ ≤ dataNorm (noiseCov cov (Fin.snoc ℓ ℓNew))
            (obsOp (Fin.snoc ℓ ℓNew) (surrogateMap θ u)) / ‖surrogateMap θ u‖ :=
            div_le_div_of_nonneg_right
              (dataNorm_le_dataNorm_snoc hcov ℓ ℓNew hSigmaExt (surrogateMap θ u)) (norm_nonneg _)

/-- Löwner partial order `A ≤_L B` on symmetric matrices via quadratic forms:
`∀ u, uᵀ A u ≤ uᵀ B u`. -/
def loewnerLE {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  ∀ u : Fin n → ℝ, weightedInner A u u ≤ weightedInner B u u

theorem loewnerLE_def {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℝ) :
    loewnerLE A B = ∀ u : Fin n → ℝ, weightedInner A u u ≤ weightedInner B u u := rfl

@[simp, grind =]
theorem loewnerLE_iff {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℝ) :
    loewnerLE A B ↔ ∀ u : Fin n → ℝ, u ⬝ᵥ (A *ᵥ u) ≤ u ⬝ᵥ (B *ᵥ u) :=
  Iff.rfl

/-- Löwner antitonicity of matrix inverse on positive-definite matrices:
if `A` and `B` are positive definite with `A ≤_L B`, then `B⁻¹ ≤_L A⁻¹`. -/
theorem loewnerLE_inv_of_loewnerLE {n : ℕ} {A B : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.PosDef) (hB : B.PosDef) (hAB : loewnerLE A B) :
    loewnerLE B⁻¹ A⁻¹ := by
  intro y
  simp only [weightedInner_apply]
  set w : Fin n → ℝ := A⁻¹ *ᵥ y
  set z : Fin n → ℝ := B⁻¹ *ᵥ y
  have hAw : A *ᵥ w = y := by
    dsimp [w]
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv A (Ne.isUnit hA.det_pos.ne'),
      Matrix.one_mulVec]
  have hBz : B *ᵥ z = y := by
    dsimp [z]
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv B (Ne.isUnit hB.det_pos.ne'),
      Matrix.one_mulVec]
  have hAsymm : Aᵀ = A := by simpa using hA.1.eq
  have hnonneg : 0 ≤ (w - z) ⬝ᵥ (A *ᵥ (w - z)) :=
    hA.posSemidef.re_dotProduct_nonneg (w - z)
  have hexp : (w - z) ⬝ᵥ (A *ᵥ (w - z)) =
      w ⬝ᵥ (A *ᵥ w) - 2 * (z ⬝ᵥ (B *ᵥ z)) + z ⬝ᵥ (A *ᵥ z) := by
    have h1 : z ⬝ᵥ (A *ᵥ w) = z ⬝ᵥ (B *ᵥ z) := by rw [hAw, hBz]
    have h2 : w ⬝ᵥ (A *ᵥ z) = z ⬝ᵥ (B *ᵥ z) := by
      rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hAsymm, dotProduct_comm, h1]
    simp only [Matrix.mulVec_sub, sub_dotProduct, dotProduct_sub]
    linarith
  have hle : z ⬝ᵥ (A *ᵥ z) ≤ z ⬝ᵥ (B *ᵥ z) := hAB z
  have hyA : y ⬝ᵥ (A⁻¹ *ᵥ y) = w ⬝ᵥ (A *ᵥ w) := by
    change y ⬝ᵥ w = w ⬝ᵥ (A *ᵥ w)
    rw [← hAw, dotProduct_comm]
  have hyB : y ⬝ᵥ (B⁻¹ *ᵥ y) = z ⬝ᵥ (B *ᵥ z) := by
    change y ⬝ᵥ z = z ⬝ᵥ (B *ᵥ z)
    rw [← hBz, dotProduct_comm]
  linarith

/-- Posterior precision Löwner monotonicity under sensor expansion: `P_L ≤_L P_{[L, ℓ]}`. -/
theorem postPrecision_le_snoc {σSq : ℝ} (hσ : 0 < σSq)
    {cov : StrongDual ℝ X → StrongDual ℝ X → ℝ} (hcov : ∀ a b, cov a b = cov b a)
    (ℓ : Fin K → StrongDual ℝ X) (ℓNew : StrongDual ℝ X)
    (hSigmaExt : (noiseCov cov (Fin.snoc ℓ ℓNew)).PosDef)
    (SigmaPr : Matrix (Fin M) (Fin M) ℝ)
    (stateMap : (Fin p → ℝ) → (Fin M → ℝ) →L[ℝ] X) (θ : Fin p → ℝ) :
    loewnerLE
      (postPrecision σSq (noiseCov cov ℓ) SigmaPr (paramToObsMatrix (obsOp ℓ) stateMap θ))
      (postPrecision σSq (noiseCov cov (Fin.snoc ℓ ℓNew)) SigmaPr
        (paramToObsMatrix (obsOp (Fin.snoc ℓ ℓNew)) stateMap θ)) := by
  have hSigmaL : (noiseCov cov ℓ).PosDef := by
    have hsub : noiseCov cov ℓ =
        (noiseCov cov (Fin.snoc ℓ ℓNew)).submatrix Fin.castSucc Fin.castSucc := by
      ext i j
      simp
    rw [hsub]
    exact hSigmaExt.submatrix (Fin.castSucc_injective K)
  intro u
  set Gmat := paramToObsMatrix (obsOp ℓ) stateMap θ
  set GExtMat := paramToObsMatrix (obsOp (Fin.snoc ℓ ℓNew)) stateMap θ
  have hG : Gmat *ᵥ u = obsOp ℓ (stateMap θ u) := paramToObsMatrix_mulVec _ _ _ _
  have hGExt : GExtMat *ᵥ u = obsOp (Fin.snoc ℓ ℓNew) (stateMap θ u) :=
    paramToObsMatrix_mulVec _ _ _ _
  have hquadL : weightedInner (postPrecision σSq (noiseCov cov ℓ) SigmaPr Gmat) u u =
      (1 / σSq) * dataNorm (noiseCov cov ℓ) (obsOp ℓ (stateMap θ u)) ^ 2 +
        weightedInner SigmaPr⁻¹ u u := by
    rw [sq_dataNorm hSigmaL, dataInner_apply, ← hG]
    simp only [weightedInner_apply, postPrecision_def, Matrix.add_mulVec, Matrix.smul_mulVec,
      dotProduct_add, dotProduct_smul, smul_eq_mul]
    have h1 : u ⬝ᵥ ((Gmatᵀ * (noiseCov cov ℓ)⁻¹ * Gmat) *ᵥ u) =
        (Gmat *ᵥ u) ⬝ᵥ ((noiseCov cov ℓ)⁻¹ *ᵥ (Gmat *ᵥ u)) := by
      rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
        Matrix.vecMul_transpose, ← Matrix.mulVec_mulVec]
    rw [h1]
  have hquadExt : weightedInner
      (postPrecision σSq (noiseCov cov (Fin.snoc ℓ ℓNew)) SigmaPr GExtMat) u u =
      (1 / σSq) * dataNorm (noiseCov cov (Fin.snoc ℓ ℓNew))
        (obsOp (Fin.snoc ℓ ℓNew) (stateMap θ u)) ^ 2 + weightedInner SigmaPr⁻¹ u u := by
    rw [sq_dataNorm hSigmaExt, dataInner_apply, ← hGExt]
    simp only [weightedInner_apply, postPrecision_def, Matrix.add_mulVec, Matrix.smul_mulVec,
      dotProduct_add, dotProduct_smul, smul_eq_mul]
    have h1 : u ⬝ᵥ ((GExtMatᵀ * (noiseCov cov (Fin.snoc ℓ ℓNew))⁻¹ * GExtMat) *ᵥ u) =
        (GExtMat *ᵥ u) ⬝ᵥ ((noiseCov cov (Fin.snoc ℓ ℓNew))⁻¹ *ᵥ (GExtMat *ᵥ u)) := by
      rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
        Matrix.vecMul_transpose, ← Matrix.mulVec_mulVec]
    rw [h1]
  rw [hquadL, hquadExt]
  have hnorm := dataNorm_le_dataNorm_snoc hcov ℓ ℓNew hSigmaExt (stateMap θ u)
  have hsq : dataNorm (noiseCov cov ℓ) (obsOp ℓ (stateMap θ u)) ^ 2 ≤
      dataNorm (noiseCov cov (Fin.snoc ℓ ℓNew))
        (obsOp (Fin.snoc ℓ ℓNew) (stateMap θ u)) ^ 2 :=
    pow_le_pow_left₀ (dataNorm_nonneg _ _) hnorm 2
  exact add_le_add (mul_le_mul_of_nonneg_left hsq (one_div_pos.mpr hσ).le) le_rfl

/-- Posterior covariance Löwner monotonicity under sensor expansion:
`Σ_post^{[L, ℓ], θ} ≤_L Σ_post^{L, θ}` (adding sensors reduces posterior variance in every
direction). -/
theorem postCov_snoc_le {σSq : ℝ} (hσ : 0 < σSq)
    {cov : StrongDual ℝ X → StrongDual ℝ X → ℝ} (hcov : ∀ a b, cov a b = cov b a)
    (ℓ : Fin K → StrongDual ℝ X) (ℓNew : StrongDual ℝ X)
    (hSigmaExt : (noiseCov cov (Fin.snoc ℓ ℓNew)).PosDef)
    {SigmaPr : Matrix (Fin M) (Fin M) ℝ} (hSigmaPr : SigmaPr.PosDef)
    (stateMap : (Fin p → ℝ) → (Fin M → ℝ) →L[ℝ] X) (θ : Fin p → ℝ) :
    loewnerLE
      (postCov σSq (noiseCov cov (Fin.snoc ℓ ℓNew)) SigmaPr
        (paramToObsMatrix (obsOp (Fin.snoc ℓ ℓNew)) stateMap θ))
      (postCov σSq (noiseCov cov ℓ) SigmaPr (paramToObsMatrix (obsOp ℓ) stateMap θ)) := by
  have hSigmaL : (noiseCov cov ℓ).PosDef := by
    have hsub : noiseCov cov ℓ =
        (noiseCov cov (Fin.snoc ℓ ℓNew)).submatrix Fin.castSucc Fin.castSucc := by
      ext i j
      simp
    rw [hsub]
    exact hSigmaExt.submatrix (Fin.castSucc_injective K)
  rw [postCov_def, postCov_def]
  exact loewnerLE_inv_of_loewnerLE
    (posDef_postPrecision hσ hSigmaL hSigmaPr _)
    (posDef_postPrecision hσ hSigmaExt hSigmaPr _)
    (postPrecision_le_snoc hσ hcov ℓ ℓNew hSigmaExt SigmaPr stateMap θ)

end ExpansionMonotonicity

end Papers.arxiv_2301_12019
