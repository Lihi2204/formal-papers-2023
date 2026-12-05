module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Julian Suk, Christoph Brune, Jelmer M.
   Wolterink, "SE(3) symmetry lets graph neural networks learn arterial velocity estimation from
   small datasets", arXiv:2302.08780 (v1), https://arxiv.org/abs/2302.08780, DOI:
   https://doi.org/10.1007/978-3-031-35302-4_46. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2302_08780.Defs
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Quantitative Evaluation Metrics, Rotational Invariance, and Graph Normalisation

Section 4.1 ($\mathrm{NMAE}_i$, $\varepsilon_i$, $\mathfrak{cos}_i$, stacked matrices,
$+1$, $0$, $-1$ cosine characterizations), Section 4.2 / Table 1 / Section 5 (isometric
invariance vs. coordinate-dependent degradation), and Appendix (*Normalisation*, via
`NeuralNetwork.perGraph*`, `NeuralNetwork.disjointBatch*`, and `NeuralNetwork.uniformBatch*`,
specialized to `perGraphMean_perGraphNormalize`, `perGraphVariance_perGraphNormalize`,
`perGraphNormalize_batch_independent`, `disjointBatchVariance_eq_within_add_between`,
`disjointBatchNormalize_single`, `uniformBatchNormalize_eq_perGraphNormalize_of_uniform_moments`,
and `exists_disjointBatchNormalize_ne_perGraphNormalize`) of `arXiv:2302.08780v1`.
-/

public section

namespace Papers.arxiv_2302_08780

open scoped RealInnerProductSpace BigOperators

/-! ### Stacked Velocity Matrices and Vertex Arithmetic Mean -/

/-- Converts an $n$-vertex 3D velocity field into its stacked $n \times 3$ matrix. -/
@[expose] def velocityFieldToMatrix {n : ℕ} (V : Fin n → Vec3) : Matrix (Fin n) (Fin 3) ℝ :=
  fun j c ↦ V j c
/-- Converts a stacked $n \times 3$ matrix into an $n$-vertex 3D Euclidean velocity field. -/
@[expose] def matrixToVelocityField {n : ℕ} (M : Matrix (Fin n) (Fin 3) ℝ) : Fin n → Vec3 :=
  fun j ↦ WithLp.toLp 2 (M j)
@[simp] theorem velocityFieldToMatrix_apply {n : ℕ} (V : Fin n → Vec3) (j : Fin n) (c : Fin 3) :
    velocityFieldToMatrix V j c = V j c := rfl
@[simp] theorem matrixToVelocityField_apply {n : ℕ} (M : Matrix (Fin n) (Fin 3) ℝ)
    (j : Fin n) (c : Fin 3) : matrixToVelocityField M j c = M j c := rfl
@[simp] theorem matrixToVelocityField_velocityFieldToMatrix {n : ℕ} (V : Fin n → Vec3) :
    matrixToVelocityField (velocityFieldToMatrix V) = V := by ext j c; rfl
@[simp] theorem velocityFieldToMatrix_matrixToVelocityField {n : ℕ}
    (M : Matrix (Fin n) (Fin 3) ℝ) :
    velocityFieldToMatrix (matrixToVelocityField M) = M := by ext j c; rfl
/-- Equivalence between $n$-vertex 3D velocity fields and stacked $n \times 3$ matrices. -/
@[expose] def velocityFieldEquivMatrix (n : ℕ) :
    (Fin n → Vec3) ≃ Matrix (Fin n) (Fin 3) ℝ where
  toFun := velocityFieldToMatrix
  invFun := matrixToVelocityField
  left_inv := matrixToVelocityField_velocityFieldToMatrix
  right_inv := velocityFieldToMatrix_matrixToVelocityField
@[simp] theorem velocityFieldToMatrix_sub {n : ℕ} (V Y : Fin n → Vec3) :
    velocityFieldToMatrix (V - Y) = velocityFieldToMatrix V - velocityFieldToMatrix Y := by
  ext j c; rfl
@[simp] theorem matrixToVelocityField_sub {n : ℕ} (M N : Matrix (Fin n) (Fin 3) ℝ) (j : Fin n) :
    matrixToVelocityField (M - N) j =
      matrixToVelocityField M j - matrixToVelocityField N j := by ext c; rfl
/-- Arithmetic mean $\mathrm{mean}_j f_j = \frac{1}{n} \sum_{j=1}^n f_j$ over mesh vertices. -/
noncomputable def vertexMean {n : ℕ} (f : Fin n → ℝ) : ℝ := (∑ j : Fin n, f j) / (n : ℝ)
theorem vertexMean_def {n : ℕ} (f : Fin n → ℝ) :
    vertexMean f = (∑ j : Fin n, f j) / (n : ℝ) := by rfl
@[simp] theorem vertexMean_const_zero {n : ℕ} :
    vertexMean (fun _ : Fin n ↦ (0 : ℝ)) = 0 := by rw [vertexMean_def]; simp
theorem vertexMean_const {n : ℕ} (hn : 0 < n) (c : ℝ) :
    vertexMean (fun _ : Fin n ↦ c) = c := by
  rw [vertexMean_def]; simp [Nat.cast_ne_zero.mpr hn.ne']
theorem vertexMean_nonneg {n : ℕ} {f : Fin n → ℝ} (hf : ∀ j : Fin n, 0 ≤ f j) :
    0 ≤ vertexMean f :=
  div_nonneg (Finset.sum_nonneg fun j _ ↦ hf j) (Nat.cast_nonneg n)
theorem vertexMean_mono {n : ℕ} {f g : Fin n → ℝ} (hfg : ∀ j : Fin n, f j ≤ g j) :
    vertexMean f ≤ vertexMean g :=
  div_le_div_of_nonneg_right (Finset.sum_le_sum fun j _ ↦ hfg j) (Nat.cast_nonneg n)
theorem vertexMean_add {n : ℕ} (f g : Fin n → ℝ) :
    vertexMean (fun j ↦ f j + g j) = vertexMean f + vertexMean g := by
  rw [vertexMean_def, Finset.sum_add_distrib, add_div]; rfl
theorem vertexMean_sub {n : ℕ} (f g : Fin n → ℝ) :
    vertexMean (fun j ↦ f j - g j) = vertexMean f - vertexMean g := by
  rw [vertexMean_def, Finset.sum_sub_distrib, sub_div]; rfl
theorem vertexMean_smul {n : ℕ} (c : ℝ) (f : Fin n → ℝ) :
    vertexMean (fun j ↦ c * f j) = c * vertexMean f := by
  rw [vertexMean_def, ← Finset.mul_sum, mul_div_assoc]; rfl

/-- On a nonempty mesh, the vertex mean of a nonnegative function vanishes iff it vanishes
everywhere. -/
theorem vertexMean_eq_zero_iff_of_nonneg {n : ℕ} (hn : 0 < n) {f : Fin n → ℝ}
    (hf : ∀ j : Fin n, 0 ≤ f j) : vertexMean f = 0 ↔ ∀ j : Fin n, f j = 0 := by
  rw [vertexMean_def, div_eq_zero_iff, or_iff_left (Nat.cast_ne_zero.mpr hn.ne'),
    Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ hf j]
  simp

/-- Cauchy–Schwarz inequality for `vertexMean`:
$(\mathrm{mean}_j f_j)^2 \le \mathrm{mean}_j f_j^2$. -/
theorem sq_vertexMean_le_vertexMean_sq {n : ℕ} (f : Fin n → ℝ) :
    vertexMean f ^ 2 ≤ vertexMean (fun j ↦ f j ^ 2) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [vertexMean_def]
  · have hcs := Finset.sum_mul_sq_le_sq_mul_sq (s := Finset.univ)
      (f := fun _ : Fin n ↦ (1 : ℝ)) (g := f)
    simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one] at hcs
    rw [vertexMean_def, vertexMean_def, div_pow]
    calc (∑ j : Fin n, f j) ^ 2 / (n : ℝ) ^ 2
        ≤ ((n : ℝ) * ∑ j : Fin n, f j ^ 2) / (n : ℝ) ^ 2 :=
          div_le_div_of_nonneg_right hcs (sq_nonneg _)
      _ = (∑ j : Fin n, f j ^ 2) / (n : ℝ) := by
          rw [sq, mul_div_mul_left _ _ (Nat.cast_ne_zero.mpr hn.ne')]

/-! ### Pointwise and Mean Cosine Similarity ($\mathfrak{cos}_i$) -/

/-- For a nonzero 3D vector $u$, `InnerProductSpace.cosineSimilarity u v = 1` iff $v$ is a
positive scalar multiple of $u$ (Section 4.1, line 183). -/
theorem cosineSimilarity_eq_one_iff_pos_prop {u v : Vec3} (hu : u ≠ 0) :
    InnerProductSpace.cosineSimilarity u v = 1 ↔ ∃ c : ℝ, 0 < c ∧ v = c • u := by
  rw [InnerProductSpace.cosineSimilarity_eq_one_iff]; exact and_iff_right hu

/-- For nonzero 3D vectors $u, v$, `InnerProductSpace.cosineSimilarity u v = 0` iff $u$ and $v$
are orthogonal (Section 4.1, line 183). -/
theorem cosineSimilarity_eq_zero_iff_orth {u v : Vec3} (hu : u ≠ 0) (hv : v ≠ 0) :
    InnerProductSpace.cosineSimilarity u v = 0 ↔ ⟪u, v⟫ = 0 := by
  rw [InnerProductSpace.cosineSimilarity_def, div_eq_zero_iff]
  exact or_iff_left (mul_ne_zero (norm_ne_zero_iff.mpr hu) (norm_ne_zero_iff.mpr hv))

/-- For a nonzero 3D vector $u$, `InnerProductSpace.cosineSimilarity u v = -1` iff $v$ is a
negative scalar multiple of $u$ (opposing directions; Section 4.1, line 183). -/
theorem cosineSimilarity_eq_neg_one_iff_opp {u v : Vec3} (hu : u ≠ 0) :
    InnerProductSpace.cosineSimilarity u v = -1 ↔ ∃ c : ℝ, c < 0 ∧ v = c • u := by
  rw [InnerProductSpace.cosineSimilarity_eq_neg_one_iff]; exact and_iff_right hu

/-- Mean cosine similarity
$\mathfrak{cos}_i = \mathrm{mean}_j \cos(\sphericalangle((V^i)_j, (Y^i)_j))$ (Section 4.1). -/
noncomputable def meanCosineSimilarity {n : ℕ} (V Y : Fin n → Vec3) : ℝ :=
  vertexMean (fun j ↦ InnerProductSpace.cosineSimilarity (V j) (Y j))

/-- Unfolded definition of `meanCosineSimilarity`. -/
theorem meanCosineSimilarity_def {n : ℕ} (V Y : Fin n → Vec3) :
    meanCosineSimilarity V Y =
      vertexMean (fun j ↦ InnerProductSpace.cosineSimilarity (V j) (Y j)) := by rfl

/-- On a nonempty mesh, mean cosine similarity satisfies $-1 \le \mathfrak{cos}_i \le 1$. -/
theorem meanCosineSimilarity_bounds {n : ℕ} (hn : 0 < n) (V Y : Fin n → Vec3) :
    -1 ≤ meanCosineSimilarity V Y ∧ meanCosineSimilarity V Y ≤ 1 := by
  have hlo : -1 ≤ meanCosineSimilarity V Y := by
    rw [← vertexMean_const hn (-1), meanCosineSimilarity_def]
    exact vertexMean_mono fun j ↦ InnerProductSpace.neg_one_le_cosineSimilarity (V j) (Y j)
  have hhi : meanCosineSimilarity V Y ≤ 1 := by
    rw [← vertexMean_const hn 1, meanCosineSimilarity_def]
    exact vertexMean_mono fun j ↦ InnerProductSpace.cosineSimilarity_le_one (V j) (Y j)
  exact ⟨hlo, hhi⟩

/-- An everywhere-nonzero velocity field on a nonempty mesh has `meanCosineSimilarity` $1$ with
itself. -/
theorem meanCosineSimilarity_self {n : ℕ} (hn : 0 < n) {V : Fin n → Vec3}
    (hV : ∀ j : Fin n, V j ≠ 0) : meanCosineSimilarity V V = 1 := by
  rw [meanCosineSimilarity_def]
  have h1 : (fun j : Fin n ↦ InnerProductSpace.cosineSimilarity (V j) (V j)) = fun _ ↦ 1 := by
    ext j; exact InnerProductSpace.cosineSimilarity_self_of_ne_zero (hV j)
  rw [h1, vertexMean_const hn]

/-- An everywhere-nonzero velocity field on a nonempty mesh has `meanCosineSimilarity` $-1$ with
its negation. -/
theorem meanCosineSimilarity_neg_right {n : ℕ} (hn : 0 < n) {V : Fin n → Vec3}
    (hV : ∀ j : Fin n, V j ≠ 0) : meanCosineSimilarity V (-V) = -1 := by
  rw [meanCosineSimilarity_def]
  have h1 :
      (fun j : Fin n ↦ InnerProductSpace.cosineSimilarity (V j) ((-V) j)) = fun _ ↦ -1 := by
    ext j; exact InnerProductSpace.cosineSimilarity_self_neg_of_ne_zero (hV j)
  rw [h1, vertexMean_const hn]

/-- On a nonempty mesh with everywhere-nonzero ground-truth velocity $V$, `meanCosineSimilarity V Y
= 1` iff $Y_j$ is positively proportional to $V_j$ at every vertex $j$. -/
theorem meanCosineSimilarity_eq_one_iff {n : ℕ} (hn : 0 < n) {V Y : Fin n → Vec3}
    (hV : ∀ j : Fin n, V j ≠ 0) :
    meanCosineSimilarity V Y = 1 ↔ ∀ j : Fin n, ∃ c : ℝ, 0 < c ∧ Y j = c • V j := by
  have hnonneg : ∀ j : Fin n, 0 ≤ 1 - InnerProductSpace.cosineSimilarity (V j) (Y j) :=
    fun j ↦ sub_nonneg.mpr (InnerProductSpace.cosineSimilarity_le_one (V j) (Y j))
  have hmean : vertexMean (fun j ↦ 1 - InnerProductSpace.cosineSimilarity (V j) (Y j)) =
      1 - meanCosineSimilarity V Y := by
    rw [vertexMean_sub, vertexMean_const hn 1, meanCosineSimilarity_def]
  constructor
  · intro h_eq j
    have h_zero : vertexMean (fun k ↦ 1 - InnerProductSpace.cosineSimilarity (V k) (Y k)) = 0 := by
      rw [hmean, h_eq, sub_self]
    exact (cosineSimilarity_eq_one_iff_pos_prop (hV j)).mp
      (by linarith [(vertexMean_eq_zero_iff_of_nonneg hn hnonneg).mp h_zero j])
  · intro h_all
    have h_zero : vertexMean (fun j ↦ 1 - InnerProductSpace.cosineSimilarity (V j) (Y j)) = 0 :=
      (vertexMean_eq_zero_iff_of_nonneg hn hnonneg).mpr fun j ↦ by
        rw [(cosineSimilarity_eq_one_iff_pos_prop (hV j)).mpr (h_all j), sub_self]
    linarith

/-- Matrix-input wrapper for `meanCosineSimilarity` on stacked $n \times 3$ matrices. -/
noncomputable def meanCosineSimilarityMatrix {n : ℕ} (V Y : Matrix (Fin n) (Fin 3) ℝ) : ℝ :=
  meanCosineSimilarity (matrixToVelocityField V) (matrixToVelocityField Y)

/-- Evaluating `meanCosineSimilarityMatrix` on converted fields recovers `meanCosineSimilarity`. -/
@[simp] theorem meanCosineSimilarityMatrix_velocityFieldToMatrix {n : ℕ} (V Y : Fin n → Vec3) :
    meanCosineSimilarityMatrix (velocityFieldToMatrix V) (velocityFieldToMatrix Y) =
      meanCosineSimilarity V Y := by simp [meanCosineSimilarityMatrix]

/-! ### Relative $L^2$ Approximation Error ($\varepsilon_i$) and $\mathrm{NMAE}_i$ -/

/-- Relative squared $L^2$ approximation error
$\varepsilon_i = \frac{\sum_j \|(V^i - Y^i)_j\|_2^2}{\sum_j \|(V^i)_j\|_2^2}$ (Section 4.1). -/
noncomputable def approxError {n : ℕ} (V Y : Fin n → Vec3) : ℝ :=
  (∑ j : Fin n, ‖V j - Y j‖ ^ 2) / (∑ j : Fin n, ‖V j‖ ^ 2)

/-- Unfolded definition of `approxError`. -/
theorem approxError_def {n : ℕ} (V Y : Fin n → Vec3) :
    approxError V Y = (∑ j : Fin n, ‖V j - Y j‖ ^ 2) / (∑ j : Fin n, ‖V j‖ ^ 2) := by rfl

/-- Relative $L^2$ approximation error is always nonnegative. -/
theorem approxError_nonneg {n : ℕ} (V Y : Fin n → Vec3) : 0 ≤ approxError V Y :=
  div_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- Approximation error of a velocity field with respect to itself is $0$. -/
@[simp] theorem approxError_self {n : ℕ} (V : Fin n → Vec3) : approxError V V = 0 := by
  rw [approxError_def]; simp

private theorem sum_norm_sq_pos_of_exists_ne_zero {n : ℕ} {V : Fin n → Vec3}
    (hV : ∃ j : Fin n, V j ≠ 0) : 0 < ∑ j : Fin n, ‖V j‖ ^ 2 := by
  rcases hV with ⟨j₀, hj₀⟩
  exact Finset.sum_pos' (fun _ _ ↦ sq_nonneg _)
    ⟨j₀, Finset.mem_univ j₀, sq_pos_of_pos (norm_pos_iff.mpr hj₀)⟩

/-- Predicting the zero field for a nonzero ground-truth field gives $\varepsilon_i = 1$. -/
theorem approxError_zero_right {n : ℕ} {V : Fin n → Vec3} (hV : ∃ j : Fin n, V j ≠ 0) :
    approxError V 0 = 1 := by
  rw [approxError_def]; simp only [Pi.zero_apply, sub_zero]
  exact div_self (sum_norm_sq_pos_of_exists_ne_zero hV).ne'

/-- For a nonzero ground-truth velocity field $V$, `approxError V Y = 0` iff $Y = V$. -/
theorem approxError_eq_zero_iff {n : ℕ} {V Y : Fin n → Vec3} (hV : ∃ j : Fin n, V j ≠ 0) :
    approxError V Y = 0 ↔ Y = V := by
  rw [approxError_def, div_eq_zero_iff, or_iff_left (sum_norm_sq_pos_of_exists_ne_zero hV).ne',
    Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _]
  constructor
  · intro h; ext j c
    rw [sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp (h j (Finset.mem_univ j))))]
  · rintro rfl j _; simp

/-- Relative $L^2$ approximation error is scale-invariant under simultaneous nonzero rescaling. -/
theorem approxError_smul {n : ℕ} {c : ℝ} (hc : c ≠ 0) (V Y : Fin n → Vec3) :
    approxError (fun j ↦ c • V j) (fun j ↦ c • Y j) = approxError V Y := by
  rw [approxError_def, approxError_def]
  have hnum : (∑ j : Fin n, ‖c • V j - c • Y j‖ ^ 2) =
      c ^ 2 * ∑ j : Fin n, ‖V j - Y j‖ ^ 2 := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← smul_sub, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  have hden : (∑ j : Fin n, ‖c • V j‖ ^ 2) = c ^ 2 * ∑ j : Fin n, ‖V j‖ ^ 2 := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  rw [hnum, hden, mul_div_mul_left _ _ (pow_ne_zero 2 hc)]

/-- Matrix-input wrapper for `approxError` on stacked $n \times 3$ matrices. -/
noncomputable def approxErrorMatrix {n : ℕ} (V Y : Matrix (Fin n) (Fin 3) ℝ) : ℝ :=
  approxError (matrixToVelocityField V) (matrixToVelocityField Y)

/-- Evaluating `approxErrorMatrix` on converted velocity fields recovers `approxError`. -/
@[simp] theorem approxErrorMatrix_velocityFieldToMatrix {n : ℕ} (V Y : Fin n → Vec3) :
    approxErrorMatrix (velocityFieldToMatrix V) (velocityFieldToMatrix Y) = approxError V Y := by
  simp [approxErrorMatrix]

/-- Maximum ground-truth velocity magnitude across a variable-vertex-count test split. -/
noncomputable def maxSplitVelocityNormVar {m : ℕ} {size : Fin m → ℕ}
    (V : ∀ k : Fin m, Fin (size k) → Vec3) : ℝ :=
  ⨆ k : Fin m, ⨆ j : Fin (size k), ‖V k j‖

/-- Unfolded definition of `maxSplitVelocityNormVar`. -/
theorem maxSplitVelocityNormVar_def {m : ℕ} {size : Fin m → ℕ}
    (V : ∀ k : Fin m, Fin (size k) → Vec3) :
    maxSplitVelocityNormVar V = ⨆ k : Fin m, ⨆ j : Fin (size k), ‖V k j‖ := by rfl

/-- Every vertex velocity norm in a variable-size test split is bounded by
`maxSplitVelocityNormVar V`. -/
theorem norm_le_maxSplitVelocityNormVar {m : ℕ} {size : Fin m → ℕ}
    (V : ∀ k : Fin m, Fin (size k) → Vec3) (k : Fin m) (j : Fin (size k)) :
    ‖V k j‖ ≤ maxSplitVelocityNormVar V := by
  rw [maxSplitVelocityNormVar_def]
  exact le_trans (le_ciSup (Set.finite_range (fun j' : Fin (size k) ↦ ‖V k j'‖)).bddAbove j)
    (le_ciSup (Set.finite_range (fun k' : Fin m ↦ ⨆ j' : Fin (size k'), ‖V k' j'‖)).bddAbove k)

/-- `maxSplitVelocityNormVar V` is always nonnegative. -/
theorem maxSplitVelocityNormVar_nonneg {m : ℕ} {size : Fin m → ℕ}
    (V : ∀ k : Fin m, Fin (size k) → Vec3) : 0 ≤ maxSplitVelocityNormVar V := by
  rw [maxSplitVelocityNormVar_def]
  exact Real.iSup_nonneg fun k ↦ Real.iSup_nonneg fun j ↦ norm_nonneg (V k j)

/-- `0 < maxSplitVelocityNormVar V` iff some mesh and vertex in the split has nonzero velocity. -/
theorem maxSplitVelocityNormVar_pos_iff {m : ℕ} {size : Fin m → ℕ}
    (V : ∀ k : Fin m, Fin (size k) → Vec3) :
    0 < maxSplitVelocityNormVar V ↔ ∃ (k : Fin m) (j : Fin (size k)), V k j ≠ 0 := by
  constructor
  · intro hpos; by_contra! hzero
    have h0 : maxSplitVelocityNormVar V = 0 := by rw [maxSplitVelocityNormVar_def]; simp [hzero]
    linarith
  · rintro ⟨k, j, hkj⟩
    exact lt_of_lt_of_le (norm_pos_iff.mpr hkj) (norm_le_maxSplitVelocityNormVar V k j)

/-- Normalised Mean Absolute Error $\mathrm{NMAE}_i$ on a variable-vertex-count test split. -/
noncomputable def nmaeVar {m : ℕ} {size : Fin m → ℕ}
    (V Y : ∀ k : Fin m, Fin (size k) → Vec3) (i : Fin m) : ℝ :=
  vertexMean (fun j ↦ ‖V i j - Y i j‖) / maxSplitVelocityNormVar V

/-- Unfolded definition of `nmaeVar`. -/
theorem nmaeVar_def {m : ℕ} {size : Fin m → ℕ}
    (V Y : ∀ k : Fin m, Fin (size k) → Vec3) (i : Fin m) :
    nmaeVar V Y i =
      vertexMean (fun j ↦ ‖V i j - Y i j‖) / maxSplitVelocityNormVar V := by rfl

/-- `nmaeVar V Y i` is always nonnegative. -/
theorem nmaeVar_nonneg {m : ℕ} {size : Fin m → ℕ}
    (V Y : ∀ k : Fin m, Fin (size k) → Vec3) (i : Fin m) : 0 ≤ nmaeVar V Y i :=
  div_nonneg (vertexMean_nonneg fun _ ↦ norm_nonneg _) (maxSplitVelocityNormVar_nonneg V)

/-- `nmaeVar` of a velocity split with itself is $0$. -/
@[simp] theorem nmaeVar_self {m : ℕ} {size : Fin m → ℕ}
    (V : ∀ k : Fin m, Fin (size k) → Vec3) (i : Fin m) : nmaeVar V V i = 0 := by
  rw [nmaeVar_def]; simp only [sub_self, norm_zero, vertexMean_const_zero, zero_div]

/-- On a nonempty mesh `i` inside a nonzero variable-size split `V`, `nmaeVar V Y i = 0` iff
`Y i = V i`. -/
theorem nmaeVar_eq_zero_iff {m : ℕ} {size : Fin m → ℕ}
    {V Y : ∀ k : Fin m, Fin (size k) → Vec3} (i : Fin m) (hi : 0 < size i)
    (hV : ∃ (k : Fin m) (j : Fin (size k)), V k j ≠ 0) :
    nmaeVar V Y i = 0 ↔ Y i = V i := by
  have hmax : 0 < maxSplitVelocityNormVar V := (maxSplitVelocityNormVar_pos_iff V).mpr hV
  rw [nmaeVar_def, div_eq_zero_iff, or_iff_left hmax.ne',
    vertexMean_eq_zero_iff_of_nonneg hi fun _ ↦ norm_nonneg _]
  constructor
  · intro h; ext j c; rw [sub_eq_zero.mp (norm_eq_zero.mp (h j))]
  · rintro h j; rw [h, sub_self, norm_zero]

/-- Cauchy–Schwarz inequality $\mathrm{NMAE}_i^2 \le \varepsilon_i$ on variable-size test splits. -/
theorem sq_nmaeVar_le_approxError {m : ℕ} {size : Fin m → ℕ}
    {V Y : ∀ k : Fin m, Fin (size k) → Vec3} (i : Fin m)
    (hVi : ∃ j : Fin (size i), V i j ≠ 0) :
    nmaeVar V Y i ^ 2 ≤ approxError (V i) (Y i) := by
  have hVi_sum_pos : 0 < ∑ j : Fin (size i), ‖V i j‖ ^ 2 :=
    sum_norm_sq_pos_of_exists_ne_zero hVi
  have h_sum_le : (∑ j : Fin (size i), ‖V i j‖ ^ 2) ≤
      (size i : ℝ) * maxSplitVelocityNormVar V ^ 2 := by
    calc (∑ j : Fin (size i), ‖V i j‖ ^ 2)
        ≤ ∑ _j : Fin (size i), maxSplitVelocityNormVar V ^ 2 :=
          Finset.sum_le_sum fun j _ ↦ sq_le_sq'
            (by linarith [norm_nonneg (V i j), maxSplitVelocityNormVar_nonneg V])
            (norm_le_maxSplitVelocityNormVar V i j)
      _ = (size i : ℝ) * maxSplitVelocityNormVar V ^ 2 := by simp [Finset.sum_const]
  have hcs : vertexMean (fun j ↦ ‖V i j - Y i j‖) ^ 2 ≤
      (∑ j : Fin (size i), ‖V i j - Y i j‖ ^ 2) / (size i : ℝ) :=
    sq_vertexMean_le_vertexMean_sq _
  rw [nmaeVar_def, approxError_def, div_pow]
  calc vertexMean (fun j ↦ ‖V i j - Y i j‖) ^ 2 / maxSplitVelocityNormVar V ^ 2
      ≤ ((∑ j : Fin (size i), ‖V i j - Y i j‖ ^ 2) / (size i : ℝ)) /
          maxSplitVelocityNormVar V ^ 2 := div_le_div_of_nonneg_right hcs (sq_nonneg _)
    _ = (∑ j : Fin (size i), ‖V i j - Y i j‖ ^ 2) /
          ((size i : ℝ) * maxSplitVelocityNormVar V ^ 2) := div_div _ _ _
    _ ≤ (∑ j : Fin (size i), ‖V i j - Y i j‖ ^ 2) / (∑ j : Fin (size i), ‖V i j‖ ^ 2) :=
        div_le_div_of_nonneg_left (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) hVi_sum_pos h_sum_le

/-- Maximum ground-truth velocity magnitude across a uniform $n$-vertex test split. -/
noncomputable def maxSplitVelocityNorm {m n : ℕ} (V : Fin m → Fin n → Vec3) : ℝ :=
  maxSplitVelocityNormVar (size := fun _ ↦ n) V

/-- Unfolded definition of `maxSplitVelocityNorm`. -/
theorem maxSplitVelocityNorm_def {m n : ℕ} (V : Fin m → Fin n → Vec3) :
    maxSplitVelocityNorm V = ⨆ (k : Fin m) (j : Fin n), ‖V k j‖ := by rfl

/-- Normalised Mean Absolute Error $\mathrm{NMAE}_i$ on a uniform $n$-vertex test split. -/
noncomputable def nmae {m n : ℕ} (V Y : Fin m → Fin n → Vec3) (i : Fin m) : ℝ :=
  nmaeVar (size := fun _ ↦ n) V Y i

/-- Unfolded definition of `nmae`. -/
theorem nmae_def {m n : ℕ} (V Y : Fin m → Fin n → Vec3) (i : Fin m) :
    nmae V Y i = vertexMean (fun j ↦ ‖V i j - Y i j‖) / maxSplitVelocityNorm V := by rfl

/-- `nmae V Y i` is always nonnegative. -/
theorem nmae_nonneg {m n : ℕ} (V Y : Fin m → Fin n → Vec3) (i : Fin m) : 0 ≤ nmae V Y i :=
  nmaeVar_nonneg (size := fun _ ↦ n) V Y i

/-- `nmae` of a velocity split with itself is $0$. -/
@[simp] theorem nmae_self {m n : ℕ} (V : Fin m → Fin n → Vec3) (i : Fin m) : nmae V V i = 0 :=
  nmaeVar_self (size := fun _ ↦ n) V i

/-- On a uniform test split with nonzero ground-truth `V`, `nmae V Y i = 0` iff `Y i = V i`. -/
theorem nmae_eq_zero_iff {m n : ℕ} {V Y : Fin m → Fin n → Vec3}
    (hV : ∃ (k : Fin m) (j : Fin n), V k j ≠ 0) (i : Fin m) : nmae V Y i = 0 ↔ Y i = V i := by
  rcases hV with ⟨k₀, j₀, hk₀⟩
  exact nmaeVar_eq_zero_iff (size := fun _ ↦ n) i j₀.pos ⟨k₀, j₀, hk₀⟩

/-- Cauchy–Schwarz inequality $\mathrm{NMAE}_i^2 \le \varepsilon_i$ on uniform test splits. -/
theorem sq_nmae_le_approxError {m n : ℕ} {V Y : Fin m → Fin n → Vec3} (i : Fin m)
    (hVi : ∃ j : Fin n, V i j ≠ 0) : nmae V Y i ^ 2 ≤ approxError (V i) (Y i) :=
  sq_nmaeVar_le_approxError (size := fun _ ↦ n) i hVi

/-- Matrix-input wrapper for `nmae` on stacked $n \times 3$ matrices. -/
noncomputable def nmaeMatrix {m n : ℕ} (V Y : Fin m → Matrix (Fin n) (Fin 3) ℝ) (i : Fin m) :
    ℝ :=
  nmae (fun k ↦ matrixToVelocityField (V k)) (fun k ↦ matrixToVelocityField (Y k)) i

/-- Evaluating `nmaeMatrix` on converted velocity fields recovers `nmae`. -/
@[simp] theorem nmaeMatrix_velocityFieldToMatrix {m n : ℕ} (V Y : Fin m → Fin n → Vec3)
    (i : Fin m) :
    nmaeMatrix (fun k ↦ velocityFieldToMatrix (V k)) (fun k ↦ velocityFieldToMatrix (Y k)) i =
      nmae V Y i := by simp [nmaeMatrix]

/-! ### Isometric Invariance vs. Coordinate-Dependent Accuracy Degradation -/

/-- Mean cosine similarity $\mathfrak{cos}_i$ is invariant under any 3D linear isometry. -/
@[simp] theorem meanCosineSimilarity_map_isometry {n : ℕ} (L : Vec3 →ₗᵢ[ℝ] Vec3)
    (V Y : Fin n → Vec3) :
    meanCosineSimilarity (fun j ↦ L (V j)) (fun j ↦ L (Y j)) = meanCosineSimilarity V Y := by
  simp only [meanCosineSimilarity_def, InnerProductSpace.cosineSimilarity_map_isometry]
/-- Relative $L^2$ approximation error $\varepsilon_i$ is invariant under any 3D linear isometry. -/
@[simp] theorem approxError_map_isometry {n : ℕ} (L : Vec3 →ₗᵢ[ℝ] Vec3) (V Y : Fin n → Vec3) :
    approxError (fun j ↦ L (V j)) (fun j ↦ L (Y j)) = approxError V Y := by
  simp only [approxError_def, ← map_sub, L.norm_map]
/-- `nmaeVar` is invariant under per-mesh 3D linear isometries and equivariant predictions. -/
@[simp] theorem nmaeVar_map_isometry {m : ℕ} {size : Fin m → ℕ} (L : Fin m → (Vec3 →ₗᵢ[ℝ] Vec3))
    (V Y : ∀ k : Fin m, Fin (size k) → Vec3) (i : Fin m) :
    nmaeVar (fun k j ↦ L k (V k j)) (fun k j ↦ L k (Y k j)) i = nmaeVar V Y i := by
  simp only [nmaeVar_def, maxSplitVelocityNormVar_def, ← map_sub, LinearIsometry.norm_map]
/-- $\mathrm{NMAE}_i$ is invariant under per-mesh 3D linear isometries and equivariant
predictions. -/
@[simp] theorem nmae_map_isometry {m n : ℕ} (L : Fin m → (Vec3 →ₗᵢ[ℝ] Vec3))
    (V Y : Fin m → Fin n → Vec3) (i : Fin m) :
    nmae (fun k j ↦ L k (V k j)) (fun k j ↦ L k (Y k j)) i = nmae V Y i :=
  nmaeVar_map_isometry L V Y i
/-- Any predictor equivariant under a 3D linear isometry $L$ preserves $\varepsilon_i$ and
$\mathfrak{cos}_i$ (Section 4.2 & Section 5). -/
theorem equivariant_predictor_preserves_metrics {n : ℕ} {Input : Type*}
    (actInput : (Vec3 →ₗᵢ[ℝ] Vec3) → Input → Input) (F : Input → Fin n → Vec3)
    (L : Vec3 →ₗᵢ[ℝ] Vec3) (X : Input) (V : Fin n → Vec3)
    (hEquiv : F (actInput L X) = fun j ↦ L (F X j)) :
    approxError (fun j ↦ L (V j)) (F (actInput L X)) = approxError V (F X) ∧
      meanCosineSimilarity (fun j ↦ L (V j)) (F (actInput L X)) =
        meanCosineSimilarity V (F X) := by
  rw [hEquiv]; exact ⟨approxError_map_isometry L V (F X),
    meanCosineSimilarity_map_isometry L V (F X)⟩

private noncomputable def rot90XYLinear : Vec3 →ₗ[ℝ] Vec3 where
  toFun v := WithLp.toLp 2 ![-(v 1), v 0, v 2]
  map_add' u v := by
    ext i; fin_cases i
    · simp [add_comm]
    · simp
    · simp
  map_smul' c v := by ext i; fin_cases i <;> simp

/-- $90^\circ$ rotation in the $xy$-plane $(x_0, x_1, x_2) \mapsto (-x_1, x_0, x_2)$. -/
noncomputable def rot90XY : Vec3 →ₗᵢ[ℝ] Vec3 where
  toLinearMap := rot90XYLinear
  norm_map' v := by
    rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]; congr 1
    rw [Fin.sum_univ_three, Fin.sum_univ_three]; simp [rot90XYLinear]; ring

@[simp] theorem rot90XY_apply_zero (v : Vec3) : rot90XY v 0 = -v 1 := by rfl
@[simp] theorem rot90XY_apply_one (v : Vec3) : rot90XY v 1 = v 0 := by rfl
@[simp] theorem rot90XY_apply_two (v : Vec3) : rot90XY v 2 = v 2 := by rfl
/-- Constant velocity field aligned with $e_0 = (1, 0, 0)$ across an $n$-vertex mesh. -/
noncomputable def canonicalAxisVelocity (n : ℕ) : Fin n → Vec3 :=
  fun _ ↦ EuclideanSpace.single 0 1
@[simp] theorem canonicalAxisVelocity_apply (n : ℕ) (j : Fin n) :
    canonicalAxisVelocity n j = EuclideanSpace.single 0 1 := by rfl
/-- Coordinate-dependent predictor always returning $e_0 = (1, 0, 0)$ in the canonical frame. -/
noncomputable def canonicalAxisPredictor (n : ℕ) : (Fin n → Vec3) → (Fin n → Vec3) :=
  fun _ ↦ canonicalAxisVelocity n
@[simp] theorem canonicalAxisPredictor_apply (n : ℕ) (X : Fin n → Vec3) :
    canonicalAxisPredictor n X = canonicalAxisVelocity n := by rfl
/-- Rotating the input mesh and velocity field by `rot90XY` increases `approxError` of the
non-equivariant `canonicalAxisPredictor` from $0$ to $2$ (Section 4.2 & Table 1). -/
theorem approxError_not_invariant_for_nonEquivariantPredictor {n : ℕ} (hn : 0 < n)
    (X : Fin n → Vec3) :
    approxError (canonicalAxisVelocity n) (canonicalAxisPredictor n X) = 0 ∧
      approxError (fun j ↦ rot90XY (canonicalAxisVelocity n j))
        (canonicalAxisPredictor n (fun j ↦ rot90XY (X j))) = 2 ∧
      approxError (fun j ↦ rot90XY (canonicalAxisVelocity n j))
        (canonicalAxisPredictor n (fun j ↦ rot90XY (X j))) ≠
        approxError (canonicalAxisVelocity n) (canonicalAxisPredictor n X) := by
  have h_or : approxError (canonicalAxisVelocity n) (canonicalAxisPredictor n X) = 0 := by
    simp [approxError_self]
  have hsq2 :
      ‖rot90XY (EuclideanSpace.single 0 (1 : ℝ)) - EuclideanSpace.single 0 (1 : ℝ)‖ ^ 2 = 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]; simp; norm_num
  have h_rot : approxError (fun j ↦ rot90XY (canonicalAxisVelocity n j))
      (canonicalAxisPredictor n (fun j ↦ rot90XY (X j))) = 2 := by
    rw [approxError_def]
    simp only [canonicalAxisPredictor_apply, canonicalAxisVelocity_apply, hsq2,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, rot90XY.norm_map]
    have hnorm1 : ‖(EuclideanSpace.single 0 (1 : ℝ) : Vec3)‖ = 1 := by
      rw [EuclideanSpace.norm_eq, Fin.sum_univ_three]; simp
    rw [hnorm1, one_pow, mul_one, mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr hn.ne')]
  refine ⟨h_or, h_rot, ?_⟩; rw [h_or, h_rot]; norm_num

/-- Rotating the input mesh and velocity field by `rot90XY` degrades `meanCosineSimilarity` of
the non-equivariant `canonicalAxisPredictor` from $1$ to $0$ (Section 4.2 & Table 1). -/
theorem meanCosineSimilarity_not_invariant_for_nonEquivariantPredictor {n : ℕ} (hn : 0 < n)
    (X : Fin n → Vec3) :
    meanCosineSimilarity (canonicalAxisVelocity n) (canonicalAxisPredictor n X) = 1 ∧
      meanCosineSimilarity (fun j ↦ rot90XY (canonicalAxisVelocity n j))
        (canonicalAxisPredictor n (fun j ↦ rot90XY (X j))) = 0 ∧
      meanCosineSimilarity (fun j ↦ rot90XY (canonicalAxisVelocity n j))
        (canonicalAxisPredictor n (fun j ↦ rot90XY (X j))) ≠
        meanCosineSimilarity (canonicalAxisVelocity n) (canonicalAxisPredictor n X) := by
  have he0 : (EuclideanSpace.single 0 (1 : ℝ) : Vec3) ≠ 0 := by
    intro h; have h0 := congrArg (fun v : Vec3 ↦ v 0) h; simp at h0
  have h_or : meanCosineSimilarity (canonicalAxisVelocity n) (canonicalAxisPredictor n X) = 1 := by
    rw [canonicalAxisPredictor_apply]; exact meanCosineSimilarity_self hn fun _ ↦ he0
  have hinner :
      ⟪rot90XY (EuclideanSpace.single 0 (1 : ℝ)), EuclideanSpace.single 0 (1 : ℝ)⟫ = 0 := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_three]; simp
  have h_rot : meanCosineSimilarity (fun j ↦ rot90XY (canonicalAxisVelocity n j))
      (canonicalAxisPredictor n (fun j ↦ rot90XY (X j))) = 0 := by
    rw [meanCosineSimilarity_def]
    simp only [canonicalAxisPredictor_apply, canonicalAxisVelocity_apply,
      InnerProductSpace.cosineSimilarity_eq_zero_of_inner_eq_zero hinner, vertexMean_const_zero]
  refine ⟨h_or, h_rot, ?_⟩; rw [h_or, h_rot]; norm_num

/-! ### Appendix: Per-Graph vs. Batch Normalisation (`NeuralNetwork.GraphNormalization`) -/

/-- Per-graph standardisation produces zero channel mean on every nonempty graph. -/
theorem perGraphMean_perGraphNormalize {n : ℕ} (hn : 0 < n) (x : Fin n → ℝ) :
    NeuralNetwork.perGraphMean (NeuralNetwork.perGraphNormalize x) = 0 :=
  NeuralNetwork.perGraphMean_perGraphNormalize hn x
/-- Per-graph standardisation produces unit channel variance whenever `0 < perGraphVariance x`. -/
theorem perGraphVariance_perGraphNormalize {n : ℕ} (hn : 0 < n) (x : Fin n → ℝ)
    (hvar : 0 < NeuralNetwork.perGraphVariance x) :
    NeuralNetwork.perGraphVariance (NeuralNetwork.perGraphNormalize x) = 1 :=
  NeuralNetwork.perGraphVariance_perGraphNormalize hn x hvar
/-- Per-graph normalisation of graph `g` is invariant to all other graphs in a batch. -/
theorem perGraphNormalize_batch_independent {B : ℕ} {size : Fin B → ℕ}
    (x y : ∀ g : Fin B, Fin (size g) → ℝ) (g : Fin B) (hxy : x g = y g) :
    NeuralNetwork.perGraphNormalize (x g) = NeuralNetwork.perGraphNormalize (y g) :=
  NeuralNetwork.perGraphNormalize_batch_independent x y g hxy
/-- **Weighted Law of Total Variance** decomposing disjoint-batch variance into within-graph and
between-graph terms (Appendix: Normalisation). -/
theorem disjointBatchVariance_eq_within_add_between {B : ℕ} {size : Fin B → ℕ}
    (x : ∀ g : Fin B, Fin (size g) → ℝ) :
    NeuralNetwork.disjointBatchVariance x =
      (∑ g : Fin B, (size g : ℝ) * NeuralNetwork.perGraphVariance (x g)) /
          (NeuralNetwork.batchTotalVertices size : ℝ) +
        (∑ g : Fin B, (size g : ℝ) *
          (NeuralNetwork.perGraphMean (x g) - NeuralNetwork.disjointBatchMean x) ^ 2) /
          (NeuralNetwork.batchTotalVertices size : ℝ) :=
  NeuralNetwork.disjointBatchVariance_eq_within_add_between x
/-- Single-graph (`B = 1`) BatchNorm without evaluation mode coincides identically with per-graph
normalisation (Appendix: Normalisation, line 237). -/
theorem disjointBatchNormalize_single {n : ℕ} (x : ∀ _g : Fin 1, Fin n → ℝ) (j : Fin n) :
    NeuralNetwork.disjointBatchNormalize (size := fun _ : Fin 1 ↦ n) x 0 j =
      NeuralNetwork.perGraphNormalize (x 0) j :=
  NeuralNetwork.disjointBatchNormalize_single x j
/-- Law of total variance specialized to uniform $n$-vertex graph batches. -/
theorem uniformBatchVariance_eq_within_add_between {B n : ℕ} (hn : 0 < n)
    (x : Fin B → Fin n → ℝ) :
    NeuralNetwork.uniformBatchVariance x =
      (∑ g : Fin B, NeuralNetwork.perGraphVariance (x g)) / (B : ℝ) +
        (∑ g : Fin B,
          (NeuralNetwork.perGraphMean (x g) - NeuralNetwork.uniformBatchMean x) ^ 2) / (B : ℝ) := by
  rw [NeuralNetwork.uniformBatchVariance_eq_disjointBatchVariance,
    NeuralNetwork.disjointBatchVariance_eq_within_add_between,
    NeuralNetwork.uniformBatchMean_eq_disjointBatchMean]
  have htot : (NeuralNetwork.batchTotalVertices (fun _ : Fin B ↦ n) : ℝ) = (n : ℝ) * (B : ℝ) := by
    rw [NeuralNetwork.batchTotalVertices_def]; simp [Finset.sum_const, mul_comm]
  rw [htot, ← Finset.mul_sum, ← Finset.mul_sum,
    mul_div_mul_left _ _ (Nat.cast_ne_zero.mpr hn.ne'),
    mul_div_mul_left _ _ (Nat.cast_ne_zero.mpr hn.ne')]
/-- Uniform-batch standardisation agrees with per-graph normalisation when all graphs share mean
`μ` and variance `σ_sq`. -/
theorem uniformBatchNormalize_eq_perGraphNormalize_of_uniform_moments {B n : ℕ}
    (hB : 0 < B) (hn : 0 < n) (x : Fin B → Fin n → ℝ) (μ σ_sq : ℝ)
    (hmean : ∀ g : Fin B, NeuralNetwork.perGraphMean (x g) = μ)
    (hvar : ∀ g : Fin B, NeuralNetwork.perGraphVariance (x g) = σ_sq)
    (g : Fin B) (j : Fin n) :
    NeuralNetwork.uniformBatchNormalize x g j = NeuralNetwork.perGraphNormalize (x g) j :=
  NeuralNetwork.uniformBatchNormalize_eq_perGraphNormalize_of_uniform_moments
    hB hn x μ σ_sq hmean hvar g j
/-- Non-degenerate 2-graph mean-shift witness showing per-graph and batch normalisation strictly
disagree for $B \ge 2$ with differing graph sizes/means, while coinciding at $B = 1$. -/
theorem exists_disjointBatchNormalize_ne_perGraphNormalize :
    ∃ (size : Fin 2 → ℕ) (x : ∀ g : Fin 2, Fin (size g) → ℝ) (h0 : 0 < size 0),
      0 < size 1 ∧ size 0 ≠ size 1 ∧ 0 < NeuralNetwork.perGraphVariance (x 0) ∧
      NeuralNetwork.perGraphNormalize (x 0) ⟨0, h0⟩ ≠
        NeuralNetwork.disjointBatchNormalize x 0 ⟨0, h0⟩ ∧
      NeuralNetwork.disjointBatchNormalize (size := fun _ : Fin 1 ↦ size 0) (fun _ ↦ x 0) 0
          ⟨0, h0⟩ =
        NeuralNetwork.perGraphNormalize (x 0) ⟨0, h0⟩ :=
  NeuralNetwork.exists_disjointBatchNormalize_ne_perGraphNormalize

end Papers.arxiv_2302_08780
