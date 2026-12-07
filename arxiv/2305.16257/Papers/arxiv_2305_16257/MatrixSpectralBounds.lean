module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Baojian Zhou, Yifan Sun, Reza Babanezhad,
   "Fast Online Node Labeling for Very Large Graphs", arXiv:2305.16257 (v2),
   https://arxiv.org/abs/2305.16257. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_16257.Defs
public import Papers.arxiv_2305_16257.KernelPresentations
public import Papers.arxiv_2305_16257.FIFOPushNorm
public import Papers.arxiv_2305_16257.FIFOPushUnnorm
public import Papers.arxiv_2305_16257.SurrogateRegret
import Mathlib.Algebra.Order.Star.Real

/-!
# Matrix Norm Bounds, Symmetrization, and Repaired Lemma B.2 (`arXiv:2305.16257v2`)

Formalizes Frobenius/L2-operator norm inequalities, matrix symmetrization `symMat`, spectral
condition number `spectralCondNum`, and repaired Lemma B.2 (`lemma:bound-residual-matrix`,
`appendix.tex:602-632`) of Zhou, Sun, and Babanezhad (`arXiv:2305.16257v2`) under standard Lean
axioms, together with an explicit `2 × 2` counterexample refuting the unscaled literal residual
inequality `inequ:r-mat-error-bound`.

## Source correspondence

* `appendix.tex:602-632` (`lemma:bound-residual-matrix`) — repaired Lemma B.2 with condition
  number factor `√κ(M)`, plus explicit `2 × 2` counterexample to literal `inequ:r-mat-error-bound`.
-/

public section

namespace Papers.arxiv_2305_16257

open Matrix BigOperators
open scoped Matrix.Norms.L2Operator

/-! ### 1. Frobenius norm, L2 operator norm bounds, symmetrization, and condition number -/

/-- Squared Frobenius norm `‖A‖_F² = ∑_{i, j} A_{i j}²` of a real matrix `A`. -/
def frobNormSq {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n ℝ) : ℝ :=
  ∑ i : m, ∑ j : n, A i j ^ 2

/-- Unfolding identity for `frobNormSq`. -/
theorem frobNormSq_def {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n ℝ) :
    frobNormSq A = ∑ i : m, ∑ j : n, A i j ^ 2 := by rfl

/-- Nonnegativity of `frobNormSq`. -/
theorem frobNormSq_nonneg {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n ℝ) :
    0 ≤ frobNormSq A :=
  Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- Squared Euclidean norm on `EuclideanSpace ℝ V` equals `x ⬝ᵥ x`. -/
private lemma norm_toLp_two_sq {V : Type*} [Fintype V] (x : V → ℝ) :
    ‖WithLp.toLp 2 x‖ ^ 2 = dotProduct x x := by
  rw [EuclideanSpace.norm_sq_eq]; simp [dotProduct, sq]

/-- Cauchy-Schwarz inequality `|x ⬝ᵥ y| ≤ ‖x‖_2 ‖y‖_2` on `V → ℝ`. -/
theorem abs_dotProduct_le_norm_mul_norm {V : Type*} [Fintype V] (x y : V → ℝ) :
    |dotProduct x y| ≤ ‖WithLp.toLp 2 x‖ * ‖WithLp.toLp 2 y‖ := by
  have h := abs_real_inner_le_norm (WithLp.toLp 2 x) (WithLp.toLp 2 y)
  rwa [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm] at h

/-- Operator norm bound `‖A *ᵥ x‖_2 ≤ ‖A‖_2 ‖x‖_2` for `A : Matrix m n ℝ`. -/
private lemma norm_mulVec_le_l2_opNorm {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (A : Matrix m n ℝ) (x : n → ℝ) :
    ‖WithLp.toLp 2 (A *ᵥ x)‖ ≤ ‖A‖ * ‖WithLp.toLp 2 x‖ := by
  simpa using Matrix.l2_opNorm_mulVec A (WithLp.toLp 2 x)

/-- Frobenius-norm upper bound `‖A‖_2² ≤ ‖A‖_F²` for any real matrix `A`. -/
theorem l2_opNorm_sq_le_frobNormSq {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (A : Matrix m n ℝ) : ‖A‖ ^ 2 ≤ frobNormSq A := by
  set T := (Matrix.toEuclideanLin (𝕜 := ℝ) (m := m) (n := n)).trans
    LinearMap.toContinuousLinearMap A
  have hT_le : ‖T‖ ≤ Real.sqrt (frobNormSq A) := by
    refine ContinuousLinearMap.opNorm_le_bound T (Real.sqrt_nonneg _) fun x ↦ ?_
    have hsq : ‖T x‖ ^ 2 ≤ frobNormSq A * ‖x‖ ^ 2 := by
      have hTx : ‖T x‖ ^ 2 = ∑ i : m, (∑ j : n, A i j * x j) ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        have hcomp : (T x).ofLp i = (A *ᵥ x.ofLp) i := rfl
        rw [Real.norm_eq_abs, sq_abs, hcomp, Matrix.mulVec, dotProduct]
      calc ‖T x‖ ^ 2 = ∑ i : m, (∑ j : n, A i j * x j) ^ 2 := hTx
        _ ≤ ∑ i : m, (∑ j : n, A i j ^ 2) * (∑ j : n, x j ^ 2) :=
              Finset.sum_le_sum fun i _ ↦
                Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j ↦ A i j) (fun j ↦ x j)
        _ = (∑ i : m, ∑ j : n, A i j ^ 2) * ∑ j : n, x j ^ 2 := by rw [← Finset.sum_mul]
        _ = frobNormSq A * ‖x‖ ^ 2 := by
              congr 1; rw [EuclideanSpace.norm_sq_eq]
              refine Finset.sum_congr rfl fun j _ ↦ ?_
              rw [Real.norm_eq_abs, sq_abs]
    have hmul : ‖T x‖ ^ 2 ≤ (Real.sqrt (frobNormSq A) * ‖x‖) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (frobNormSq_nonneg A)]; exact hsq
    exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))).mp hmul
  rw [← Matrix.l2_opNorm_def] at hT_le
  exact (Real.le_sqrt (norm_nonneg _) (frobNormSq_nonneg A)).mp hT_le

/-- Frobenius-norm upper bound `‖A‖_2 ≤ √(‖A‖_F²)`. -/
theorem l2_opNorm_le_sqrt_frobNormSq {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (A : Matrix m n ℝ) : ‖A‖ ≤ Real.sqrt (frobNormSq A) :=
  Real.le_sqrt_of_sq_le (l2_opNorm_sq_le_frobNormSq A)

/-- Fourth-power Frobenius bound `‖A‖_2⁴ ≤ ‖Aᵀ A‖_F²`. -/
theorem l2_opNorm_pow_four_le_frobNormSq_transpose_mul {m n : Type*} [Fintype m]
    [Fintype n] [DecidableEq n] (A : Matrix m n ℝ) :
    ‖A‖ ^ 4 ≤ frobNormSq (Aᵀ * A) := by
  have h1 : ‖A‖ ^ 2 = ‖Aᵀ * A‖ := by
    rw [sq, ← Matrix.l2_opNorm_conjTranspose_mul_self, Matrix.conjTranspose_eq_transpose_of_trivial]
  calc ‖A‖ ^ 4 = (‖A‖ ^ 2) ^ 2 := by ring
    _ = ‖Aᵀ * A‖ ^ 2 := by rw [h1]
    _ ≤ frobNormSq (Aᵀ * A) := l2_opNorm_sq_le_frobNormSq (Aᵀ * A)

/-- Strict operator-norm contraction `‖A‖_2 < 1` deduced from `‖Aᵀ A‖_F² < 1`. -/
theorem l2_opNorm_lt_one_of_frobNormSq_transpose_mul_lt_one {m n : Type*} [Fintype m]
    [Fintype n] [DecidableEq n] {A : Matrix m n ℝ}
    (h : frobNormSq (Aᵀ * A) < 1) : ‖A‖ < 1 := by
  have h4 := (l2_opNorm_pow_four_le_frobNormSq_transpose_mul A).trans_lt h
  by_contra! hge
  have h1 : (1 : ℝ) ≤ ‖A‖ ^ 4 := one_le_pow₀ hge
  linarith

/-- Symmetric part `(M + Mᵀ) / 2` of a square real matrix `M`. -/
noncomputable def symMat {V : Type*} (M : Matrix V V ℝ) : Matrix V V ℝ :=
  (1 / 2 : ℝ) • (M + Mᵀ)

/-- Unfolding identity for `symMat`. -/
theorem symMat_def {V : Type*} (M : Matrix V V ℝ) : symMat M = (1 / 2 : ℝ) • (M + Mᵀ) := by rfl

@[simp]
theorem symMat_apply {V : Type*} (M : Matrix V V ℝ) (i j : V) :
    symMat M i j = (1 / 2 : ℝ) * (M i j + M j i) := by rfl

/-- `symMat M` is symmetric. -/
theorem isSymm_symMat {V : Type*} (M : Matrix V V ℝ) : (symMat M).IsSymm := by
  ext i j; simp [add_comm]

/-- `symMat M` is Hermitian. -/
theorem isHermitian_symMat {V : Type*} (M : Matrix V V ℝ) : (symMat M).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]; exact isSymm_symMat M

/-- For a symmetric matrix `M`, `symMat M = M`. -/
theorem symMat_of_isSymm {V : Type*} {M : Matrix V V ℝ} (hM : M.IsSymm) : symMat M = M := by
  ext i j; have hij : M j i = M i j := (congr_fun (congr_fun hM.eq j) i).symm
  simp [hij]; ring

/-- Quadratic form invariance `xᵀ symMat(M) x = xᵀ M x`. -/
theorem dotProduct_symMat_mulVec {V : Type*} [Fintype V] (M : Matrix V V ℝ) (x : V → ℝ) :
    dotProduct x (symMat M *ᵥ x) = dotProduct x (M *ᵥ x) := by
  have hT : dotProduct x (Mᵀ *ᵥ x) = dotProduct x (M *ᵥ x) := by
    rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, dotProduct_comm]
  rw [symMat_def, Matrix.smul_mulVec, Matrix.add_mulVec, dotProduct_smul, dotProduct_add,
    hT, smul_eq_mul]
  ring

/-- Spectral condition number `κ(M) = λ_max(M) / λ_min(M)` of a positive definite matrix `M`. -/
noncomputable def spectralCondNum {V : Type*} [Fintype V] [Nonempty V] [DecidableEq V]
    {M : Matrix V V ℝ} (hM : M.PosDef) : ℝ :=
  (Finset.univ.sup' Finset.univ_nonempty hM.isHermitian.eigenvalues) /
    (Finset.univ.inf' Finset.univ_nonempty hM.isHermitian.eigenvalues)

/-- Unfolding identity for `spectralCondNum`. -/
theorem spectralCondNum_def {V : Type*} [Fintype V] [Nonempty V] [DecidableEq V]
    {M : Matrix V V ℝ} (hM : M.PosDef) :
    spectralCondNum hM =
      (Finset.univ.sup' Finset.univ_nonempty hM.isHermitian.eigenvalues) /
        (Finset.univ.inf' Finset.univ_nonempty hM.isHermitian.eigenvalues) := by rfl

/-- All eigenvalues of `M` lie in `[μ_min, μ_max]` with `0 < μ_min`. -/
theorem eigenvalues_mem_Icc_spectralMinMax {V : Type*} [Fintype V] [Nonempty V] [DecidableEq V]
    {M : Matrix V V ℝ} (hM : M.PosDef) (i : V) :
    hM.isHermitian.eigenvalues i ∈ Set.Icc
      (Finset.univ.inf' Finset.univ_nonempty hM.isHermitian.eigenvalues)
      (Finset.univ.sup' Finset.univ_nonempty hM.isHermitian.eigenvalues) :=
  ⟨Finset.inf'_le _ (Finset.mem_univ i), Finset.le_sup' _ (Finset.mem_univ i)⟩

/-- Positivity of the minimal eigenvalue `inf' μ_i` of a positive definite matrix `M`. -/
theorem spectralMin_pos {V : Type*} [Fintype V] [Nonempty V] [DecidableEq V]
    {M : Matrix V V ℝ} (hM : M.PosDef) :
    0 < Finset.univ.inf' Finset.univ_nonempty hM.isHermitian.eigenvalues :=
  (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun i _ ↦ hM.eigenvalues_pos i

/-- Condition number lower bound `1 ≤ κ(M)`. -/
theorem one_le_spectralCondNum {V : Type*} [Fintype V] [Nonempty V] [DecidableEq V]
    {M : Matrix V V ℝ} (hM : M.PosDef) : 1 ≤ spectralCondNum hM := by
  obtain ⟨i₀⟩ := ‹Nonempty V›
  have hmem := eigenvalues_mem_Icc_spectralMinMax hM i₀
  exact (one_le_div (spectralMin_pos hM)).mpr (hmem.1.trans hmem.2)

/-- Eigenvalue-enclosure upper bound `κ(M) ≤ μMax / μMin`. -/
theorem spectralCondNum_le_of_eigenvalues_mem_Icc {V : Type*} [Fintype V] [Nonempty V]
    [DecidableEq V] {M : Matrix V V ℝ} (hM : M.PosDef) {μMin μMax : ℝ} (hμMin : 0 < μMin)
    (hIcc : ∀ i, hM.isHermitian.eigenvalues i ∈ Set.Icc μMin μMax) :
    spectralCondNum hM ≤ μMax / μMin := by
  have hsup : Finset.univ.sup' Finset.univ_nonempty hM.isHermitian.eigenvalues ≤ μMax :=
    Finset.sup'_le Finset.univ_nonempty _ fun i _ ↦ (hIcc i).2
  have hinf : μMin ≤ Finset.univ.inf' Finset.univ_nonempty hM.isHermitian.eigenvalues :=
    Finset.le_inf' Finset.univ_nonempty _ fun i _ ↦ (hIcc i).1
  have hμMax_nn : 0 ≤ μMax :=
    hμMin.le.trans ((hIcc (Classical.arbitrary V)).1.trans (hIcc (Classical.arbitrary V)).2)
  rw [spectralCondNum_def]
  exact div_le_div₀ hμMax_nn hsup hμMin hinf

/-! ### 2. Repaired Lemma B.2 (`appendix.tex:602-632`) and literal counterexample -/

/-- Spectral Rayleigh-quotient and squared-action bounds under an eigenvalue enclosure
`[μMin, μMax]`: `μMin ‖x‖_2² ≤ xᵀ M x` and `‖M x‖_2² ≤ μMax (xᵀ M x)`. -/
theorem rayleigh_sq_bounds_of_Icc {V : Type*} [Fintype V] [DecidableEq V]
    {M : Matrix V V ℝ} (hM : M.PosDef) {μMin μMax : ℝ} (hμMin : 0 < μMin)
    (hIcc : ∀ i, hM.isHermitian.eigenvalues i ∈ Set.Icc μMin μMax) (x : V → ℝ) :
    μMin * dotProduct x x ≤ dotProduct x (M *ᵥ x) ∧
      dotProduct (M *ᵥ x) (M *ᵥ x) ≤ μMax * dotProduct x (M *ᵥ x) := by
  let U : Matrix V V ℝ := (hM.isHermitian.eigenvectorUnitary : Matrix V V ℝ)
  let μ : V → ℝ := hM.isHermitian.eigenvalues
  have hUtU : Uᵀ * U = 1 := by
    simpa [U, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
      Unitary.coe_star_mul_self hM.isHermitian.eigenvectorUnitary
  have hUUt : U * Uᵀ = 1 := by
    simpa [U, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
      Unitary.coe_mul_star_self hM.isHermitian.eigenvectorUnitary
  have hspec : M = U * Matrix.diagonal μ * Uᵀ := by
    have h := hM.isHermitian.spectral_theorem
    simpa [U, μ, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_eq_transpose_of_trivial, Function.comp_def] using h
  let y : V → ℝ := Uᵀ *ᵥ x
  have hyy : dotProduct y y = dotProduct x x := by
    calc dotProduct (Uᵀ *ᵥ x) (Uᵀ *ᵥ x)
        = dotProduct (x ᵥ* U) (Uᵀ *ᵥ x) := by rw [← Matrix.mulVec_transpose]
      _ = dotProduct x (U *ᵥ (Uᵀ *ᵥ x)) := (Matrix.dotProduct_mulVec x U (Uᵀ *ᵥ x)).symm
      _ = dotProduct x ((U * Uᵀ) *ᵥ x) := by rw [mulVec_mulVec]
      _ = dotProduct x x := by rw [hUUt, one_mulVec]
  have hxMx : dotProduct x (M *ᵥ x) = ∑ i : V, μ i * y i ^ 2 := by
    have h1 : dotProduct x (M *ᵥ x) = dotProduct y (Matrix.diagonal μ *ᵥ y) := by
      rw [hspec, Matrix.mul_assoc, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec,
        ← Matrix.mulVec_transpose]
    rw [h1]; simp only [dotProduct, Matrix.mulVec_diagonal]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  have hMxMx : dotProduct (M *ᵥ x) (M *ᵥ x) = ∑ i : V, μ i ^ 2 * y i ^ 2 := by
    let w : V → ℝ := Matrix.diagonal μ *ᵥ y
    have hMw : M *ᵥ x = U *ᵥ w := by
      rw [hspec, Matrix.mul_assoc, ← mulVec_mulVec, ← mulVec_mulVec]
    have h1 : dotProduct (U *ᵥ w) (U *ᵥ w) = dotProduct w w := by
      calc dotProduct (U *ᵥ w) (U *ᵥ w)
          = dotProduct ((U *ᵥ w) ᵥ* U) w := dotProduct_mulVec (U *ᵥ w) U w
        _ = dotProduct (Uᵀ *ᵥ (U *ᵥ w)) w := by rw [← Matrix.mulVec_transpose]
        _ = dotProduct ((Uᵀ * U) *ᵥ w) w := by rw [mulVec_mulVec]
        _ = dotProduct w w := by rw [hUtU, one_mulVec]
    rw [hMw, h1]; simp only [w, dotProduct, Matrix.mulVec_diagonal]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  refine ⟨?_, ?_⟩
  · rw [← hyy, hxMx, dotProduct, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [← sq]
    exact mul_le_mul_of_nonneg_right (hIcc i).1 (sq_nonneg _)
  · rw [hMxMx, hxMx, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hμi : 0 ≤ μ i := (hμMin.trans_le (hIcc i).1).le
    have hle : μ i ^ 2 ≤ μMax * μ i := by nlinarith [(hIcc i).2]
    calc μ i ^ 2 * y i ^ 2 ≤ (μMax * μ i) * y i ^ 2 := mul_le_mul_of_nonneg_right hle (sq_nonneg _)
      _ = μMax * (μ i * y i ^ 2) := by ring

/-- Symmetric bilinear perturbation bound under an eigenvalue enclosure `[μMin, μMax]`:
`|(1/2) xᵀ (M Z + Zᵀ M) x| ≤ √(μMax / μMin) ‖Z‖_2 (xᵀ M x)`. -/
theorem abs_half_dotProduct_mul_add_transpose_mul_le_of_Icc {V : Type*} [Fintype V] [DecidableEq V]
    {M : Matrix V V ℝ} (hM : M.PosDef) {μMin μMax : ℝ} (hμMin : 0 < μMin)
    (hIcc : ∀ i, hM.isHermitian.eigenvalues i ∈ Set.Icc μMin μMax)
    (Z : Matrix V V ℝ) (x : V → ℝ) :
    |(1 / 2 : ℝ) * dotProduct x ((M * Z + Zᵀ * M) *ᵥ x)| ≤
      Real.sqrt (μMax / μMin) * ‖Z‖ * dotProduct x (M *ᵥ x) := by
  by_cases hne : Nonempty V
  · have hM_symm : Mᵀ = M := by
      simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hM.isHermitian.eq
    have hid : (1 / 2 : ℝ) * dotProduct x ((M * Z + Zᵀ * M) *ᵥ x) =
        dotProduct (M *ᵥ x) (Z *ᵥ x) := by
      have h1 : dotProduct x ((M * Z) *ᵥ x) = dotProduct (M *ᵥ x) (Z *ᵥ x) := by
        rw [← mulVec_mulVec, dotProduct_mulVec, ← Matrix.mulVec_transpose, hM_symm]
      have h2 : dotProduct x ((Zᵀ * M) *ᵥ x) = dotProduct (M *ᵥ x) (Z *ᵥ x) := by
        rw [← mulVec_mulVec, dotProduct_mulVec, ← Matrix.mulVec_transpose, transpose_transpose,
          dotProduct_comm]
      rw [Matrix.add_mulVec, dotProduct_add, h1, h2]; ring
    rw [hid]
    have hcs : |dotProduct (M *ᵥ x) (Z *ᵥ x)| ≤
        ‖WithLp.toLp 2 (M *ᵥ x)‖ * ‖Z‖ * ‖WithLp.toLp 2 x‖ := by
      calc |dotProduct (M *ᵥ x) (Z *ᵥ x)|
          ≤ ‖WithLp.toLp 2 (M *ᵥ x)‖ * ‖WithLp.toLp 2 (Z *ᵥ x)‖ :=
            abs_dotProduct_le_norm_mul_norm _ _
        _ ≤ ‖WithLp.toLp 2 (M *ᵥ x)‖ * (‖Z‖ * ‖WithLp.toLp 2 x‖) :=
            mul_le_mul_of_nonneg_left (norm_mulVec_le_l2_opNorm Z x) (norm_nonneg _)
        _ = ‖WithLp.toLp 2 (M *ᵥ x)‖ * ‖Z‖ * ‖WithLp.toLp 2 x‖ := by ring
    obtain ⟨hlow, hhigh⟩ := rayleigh_sq_bounds_of_Icc hM hμMin hIcc x
    have hq_nn : 0 ≤ dotProduct x (M *ᵥ x) := by
      simpa using hM.posSemidef.dotProduct_mulVec_nonneg x
    obtain ⟨i₀⟩ := hne
    have hμMax_nn : 0 ≤ μMax := ((hμMin.trans_le (hIcc i₀).1).le).trans (hIcc i₀).2
    have hxx_nn : 0 ≤ dotProduct x x := by simpa using dotProduct_self_star_nonneg x
    have hprod_sq : (‖WithLp.toLp 2 (M *ᵥ x)‖ * ‖WithLp.toLp 2 x‖) ^ 2 ≤
        (Real.sqrt (μMax / μMin) * dotProduct x (M *ᵥ x)) ^ 2 := by
      rw [mul_pow, norm_toLp_two_sq, norm_toLp_two_sq, mul_pow,
        Real.sq_sqrt (div_nonneg hμMax_nn hμMin.le)]
      have hx_le : dotProduct x x ≤ dotProduct x (M *ᵥ x) / μMin :=
        (le_div_iff₀ hμMin).mpr (by linarith)
      calc dotProduct (M *ᵥ x) (M *ᵥ x) * dotProduct x x
          ≤ (μMax * dotProduct x (M *ᵥ x)) * (dotProduct x (M *ᵥ x) / μMin) :=
            mul_le_mul hhigh hx_le hxx_nn (mul_nonneg hμMax_nn hq_nn)
        _ = μMax / μMin * (dotProduct x (M *ᵥ x)) ^ 2 := by ring
    have hprod : ‖WithLp.toLp 2 (M *ᵥ x)‖ * ‖WithLp.toLp 2 x‖ ≤
        Real.sqrt (μMax / μMin) * dotProduct x (M *ᵥ x) :=
      (sq_le_sq₀ (mul_nonneg (norm_nonneg _) (norm_nonneg _))
        (mul_nonneg (Real.sqrt_nonneg _) hq_nn)).mp hprod_sq
    calc |dotProduct (M *ᵥ x) (Z *ᵥ x)|
        ≤ ‖WithLp.toLp 2 (M *ᵥ x)‖ * ‖Z‖ * ‖WithLp.toLp 2 x‖ := hcs
      _ = ‖Z‖ * (‖WithLp.toLp 2 (M *ᵥ x)‖ * ‖WithLp.toLp 2 x‖) := by ring
      _ ≤ ‖Z‖ * (Real.sqrt (μMax / μMin) * dotProduct x (M *ᵥ x)) :=
            mul_le_mul_of_nonneg_left hprod (norm_nonneg _)
      _ = Real.sqrt (μMax / μMin) * ‖Z‖ * dotProduct x (M *ᵥ x) := by ring
  · have := not_nonempty_iff.mp hne
    simp [dotProduct]

/-- **Repaired Lemma B.2** (`lemma:bound-residual-matrix`, `appendix.tex:602-632`, eigenvalue
enclosure form): for `M ≻ 0` with spectrum in `[μMin, μMax]` and `Z = D^{-1/2} R D^{1/2}`,
`|(1/2) xᵀ (M Z + Zᵀ M) x| ≤ √(μMax / μMin) ‖Z‖_2 (xᵀ M x)`. -/
theorem repaired_lemma_B2_of_Icc {V : Type*} [Fintype V] [DecidableEq V]
    {M : Matrix V V ℝ} (hM : M.PosDef) {μMin μMax : ℝ} (hμMin : 0 < μMin)
    (hIcc : ∀ i, hM.isHermitian.eigenvalues i ∈ Set.Icc μMin μMax)
    (d : V → ℝ) (R : Matrix V V ℝ) (x : V → ℝ) :
    let Z := invSqrtDiag d * R * sqrtDiag d
    |(1 / 2 : ℝ) * dotProduct x ((M * Z + Zᵀ * M) *ᵥ x)| ≤
      Real.sqrt (μMax / μMin) * ‖Z‖ * dotProduct x (M *ᵥ x) :=
  abs_half_dotProduct_mul_add_transpose_mul_le_of_Icc hM hμMin hIcc _ x

/-- **Repaired Lemma B.2** (`lemma:bound-residual-matrix`, `appendix.tex:602-632`, Rayleigh
quotient form with `κ(M)`): for `M ≻ 0`, `Z = D^{-1/2} R D^{1/2}`, and `x ≠ 0`,
`(1/2) xᵀ (M Z + Zᵀ M) x / (xᵀ M x) ≤ √κ(M) ‖Z‖_2`. -/
theorem repaired_lemma_B2 {V : Type*} [Fintype V] [Nonempty V] [DecidableEq V]
    {M : Matrix V V ℝ} (hM : M.PosDef) (d : V → ℝ) (R : Matrix V V ℝ) {x : V → ℝ}
    (hx : x ≠ 0) :
    let Z := invSqrtDiag d * R * sqrtDiag d
    ((1 / 2 : ℝ) * dotProduct x ((M * Z + Zᵀ * M) *ᵥ x)) / dotProduct x (M *ᵥ x) ≤
      Real.sqrt (spectralCondNum hM) * ‖Z‖ := by
  intro Z
  have hq : 0 < dotProduct x (M *ᵥ x) := by simpa using hM.dotProduct_mulVec_pos hx
  rw [div_le_iff₀ hq]
  have hle := abs_half_dotProduct_mul_add_transpose_mul_le_of_Icc hM (spectralMin_pos hM)
    (eigenvalues_mem_Icc_spectralMinMax hM) Z x
  exact (le_abs_self _).trans hle

/-- Counterexample refuting literal **Lemma B.2** (`inequ:r-mat-error-bound`,
`appendix.tex:605`): for `M = diag(1, 16)`, `D = I_2`, `R = e_1 e_0ᵀ` (`R ≥ 0`, `‖R‖_2 = 1`),
and `x = ![4, 1]`, the normalized bilinear quotient equals `2 > 1 = ‖D^{-1/2} R D^{1/2}‖_2`. -/
theorem counterexample_literal_lemma_B2 :
    let M : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, 16]
    let d : Fin 2 → ℝ := ![1, 1]
    let R : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i = 1 ∧ j = 0 then (1 : ℝ) else 0
    let Z := invSqrtDiag d * R * sqrtDiag d
    let x : Fin 2 → ℝ := ![4, 1]
    M.PosDef ∧ (∀ i, 0 < d i) ∧ (∀ i j, 0 ≤ R i j) ∧ x ≠ 0 ∧
      Z = R ∧ ‖Z‖ = 1 ∧
      ((1 / 2 : ℝ) * dotProduct x ((M * Z + Zᵀ * M) *ᵥ x)) / dotProduct x (M *ᵥ x) = 2 ∧
      ‖Z‖ < ((1 / 2 : ℝ) * dotProduct x ((M * Z + Zᵀ * M) *ᵥ x)) / dotProduct x (M *ᵥ x) := by
  intro M d R Z x
  have hM : M.PosDef := Matrix.PosDef.diagonal fun i ↦ by fin_cases i <;> norm_num
  have hd : ∀ i, 0 < d i := fun i ↦ by fin_cases i <;> norm_num [d]
  have hR_nn : ∀ i j, 0 ≤ R i j := fun i j ↦ by
    dsimp only [R, Matrix.of_apply]; split_ifs <;> norm_num
  have hx_ne : x ≠ 0 := fun h ↦ by have := congr_fun h 1; simp [x] at this
  have hZ : Z = R := by
    have hs : sqrtDiag d = 1 := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [sqrtDiag_def, d]
    have hi : invSqrtDiag d = 1 := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [invSqrtDiag_def, d]
    simp [Z, hs, hi]
  have hnorm : ‖Z‖ = 1 := by
    rw [hZ]
    have hRtR : Rᵀ * R = Matrix.diagonal ![1, 0] := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [R, Matrix.mul_apply]
    have hsq : ‖R‖ * ‖R‖ = 1 := by
      rw [← Matrix.l2_opNorm_conjTranspose_mul_self,
        Matrix.conjTranspose_eq_transpose_of_trivial, hRtR, Matrix.l2_opNorm_diagonal]
      simp [Pi.norm_def, Fin.univ_succ]
    nlinarith [norm_nonneg R]
  have hden : dotProduct x (M *ᵥ x) = 32 := by
    simp [M, x, dotProduct, mulVec_diagonal, Fin.sum_univ_two]; norm_num
  have hnum : (1 / 2 : ℝ) * dotProduct x ((M * Z + Zᵀ * M) *ᵥ x) = 64 := by
    rw [hZ]
    simp [M, R, x, dotProduct, Matrix.mulVec, Matrix.mul_apply, Fin.sum_univ_two]
    norm_num
  have hquot : ((1 / 2 : ℝ) * dotProduct x ((M * Z + Zᵀ * M) *ᵥ x)) /
      dotProduct x (M *ᵥ x) = 2 := by
    rw [hnum, hden]; norm_num
  exact ⟨hM, hd, hR_nn, hx_ne, hZ, hnorm, hquot, by linarith⟩

end Papers.arxiv_2305_16257
