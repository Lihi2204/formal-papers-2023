module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohammadhossein Mohammadisiahroudi, Brandon
   Augustino, Pouya Sampourmahani, Tamás Terlaky, "Quantum computing inspired iterative
   refinement for semidefinite optimization", arXiv:2312.11253,
   https://arxiv.org/abs/2312.11253, DOI: https://doi.org/10.1007/s10107-024-02183-z. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2312_11253.SelfDualEmbedding
public import Papers.arxiv_2312_11253.InexactFeasibleQIPM
public import Papers.arxiv_2312_11253.FeasibleIR

/-!
# Section 5.3: Self-Dual IF-QIPM (Algorithm 4), Repaired Theorems 6–7, and Errata

Formalizes Algorithm 4, repaired Theorem 6, repaired Theorem 7, non-vacuity witnesses, and `Fin
2` / asymptotic errata counterexamples
from Section 5.3 (`sn-article.tex`, lines 1085–1136 and Table 2 line 1167) of Mohammadisiahroudi,
Augustino, Sampourmahani, and Terlaky (`arXiv:2312.11253`), *Quantum Computing Inspired Iterative
Refinement for Semidefinite Optimization*, under standard Lean axioms.

## Main declarations

- **Block-diagonal embedding**: `Nsd`, `SdBlkIdx`, `sdBlockMat`, `posDef_sdBlockMat_iff`,
  `matrixFrobNorm_sq_sdBlockMat`, `cfcSqrt_sdBlockMat`.
- **Self-dual Frobenius neighborhood & Algorithm 4**: `IsSelfDualFrobeniusNeighborhood`,
  `IsInexactSdOssStep`, `isInexactSdOssStep_affine_preserve`, `isInexactSdOssStep_orthogonality`,
  `sdTrace_update_of_isInexactSdOssStep`, `sdTrace_update_bounds_of_isInexactSdOssStep`,
  `IsSelfDualIfQipmStep`, `IsSelfDualIfQipmRun`, `sdIfQipmLiteralSigma`.
- Convergence, complexity, and asymptotic cost results for Theorems 6–7 reside in
  `Papers/arxiv_2312_11253/SelfDualIfQipmConvergence.lean`, and non-vacuity and errata witnesses
  reside in `Papers/arxiv_2312_11253/SelfDualIfQipmWitnesses.lean`.

## Formalization Notes

1. **Algorithm 4 line 1088**: writes $\sigma = 1 - \delta / \sqrt{n}$ instead of
   $1 - \delta / \sqrt{n + |m| + 2}$.
2. **Algorithm 4 line 1098**: writes $\mu^{(k)}$ instead of $\mu^{(k+1)}$.
3. **Theorem 6 part (3) (line 1116) & Table 2 (line 1167)**: claims
   $\mathcal{O}(\sqrt{n}\log(n/\epsilon))$ iterations instead of
   $\mathcal{O}(\sqrt{n + m + 2}\ln((n + m + 2)\mu_0/\epsilon))$, failing when $m = \Theta(n^2)$
   (`¬ IsBigOCost` against $\sqrt{n}$).
4. **Theorems 6 part (4) & 7 (lines 1119–1120, 1133–1134)**: omit $n$ from $\mathrm{polylog}$
   arguments in arithmetic complexity.
-/

public section

namespace Papers.arxiv_2312_11253

open Matrix
open scoped MatrixOrder

/-! ### 1. Self-Dual Block-Diagonal Embedding -/

section BlockReduction

/-- Ambient complementarity dimension `n + m + 2` of the self-dual embedding. -/
def Nsd (n mCard : ℕ) : ℕ := n + mCard + 2

lemma Nsd_def (n mCard : ℕ) : Nsd n mCard = n + mCard + 2 := by rfl

lemma two_le_Nsd (n mCard : ℕ) : 2 ≤ Nsd n mCard := by rw [Nsd_def]; omega

/-- Block index type `Fin n ⊕ m ⊕ Fin 2` embedding all self-dual primal/dual variables into a
single square matrix algebra. -/
abbrev SdBlkIdx (n : ℕ) (m : Type*) : Type _ := Fin n ⊕ m ⊕ Fin 2

lemma card_sdBlkIdx (n : ℕ) (m : Type*) [Fintype m] :
    Fintype.card (SdBlkIdx n m) = Nsd n (Fintype.card m) := by
  simp only [SdBlkIdx, Fintype.card_sum, Fintype.card_fin, Nsd_def]; ring

/-- Block-diagonal real matrix `diag(M, diagonal v, diagonal ![a, b])` on `SdBlkIdx n m`. -/
def sdBlockMat {n : ℕ} {m : Type*} [DecidableEq m]
    (M : Matrix (Fin n) (Fin n) ℝ) (v : m → ℝ) (a b : ℝ) :
    Matrix (SdBlkIdx n m) (SdBlkIdx n m) ℝ :=
  Matrix.fromBlocks M 0 0 (Matrix.fromBlocks (diagonal v) 0 0 (diagonal ![a, b]))

lemma sdBlockMat_def {n : ℕ} {m : Type*} [DecidableEq m]
    (M : Matrix (Fin n) (Fin n) ℝ) (v : m → ℝ) (a b : ℝ) :
    sdBlockMat M v a b = Matrix.fromBlocks M 0 0
      (Matrix.fromBlocks (diagonal v) 0 0 (diagonal ![a, b])) := by rfl

lemma sdBlockMat_one {n : ℕ} {m : Type*} [DecidableEq m] :
    (sdBlockMat (1 : Matrix (Fin n) (Fin n) ℝ) (fun _ : m ↦ 1) 1 1 :
      Matrix (SdBlkIdx n m) (SdBlkIdx n m) ℝ) = 1 := by
  have h1 : diagonal (![1, 1] : Fin 2 → ℝ) = 1 := by
    ext k l; fin_cases k <;> fin_cases l <;> simp
  rw [sdBlockMat_def, diagonal_one, h1, fromBlocks_one, fromBlocks_one]

lemma sdBlockMat_add {n : ℕ} {m : Type*} [DecidableEq m]
    (M₁ M₂ : Matrix (Fin n) (Fin n) ℝ) (v₁ v₂ : m → ℝ) (a₁ b₁ a₂ b₂ : ℝ) :
    sdBlockMat M₁ v₁ a₁ b₁ + sdBlockMat M₂ v₂ a₂ b₂ =
      sdBlockMat (M₁ + M₂) (v₁ + v₂) (a₁ + a₂) (b₁ + b₂) := by
  have hd : diagonal (![a₁, b₁] : Fin 2 → ℝ) + diagonal ![a₂, b₂] =
      diagonal ![a₁ + a₂, b₁ + b₂] := by rw [diagonal_add]; congr 1; ext k; fin_cases k <;> simp
  simp only [sdBlockMat_def, fromBlocks_add, add_zero, diagonal_add, hd]; rfl

lemma sdBlockMat_smul {n : ℕ} {m : Type*} [DecidableEq m]
    (c : ℝ) (M : Matrix (Fin n) (Fin n) ℝ) (v : m → ℝ) (a b : ℝ) :
    c • sdBlockMat M v a b = sdBlockMat (c • M) (c • v) (c * a) (c * b) := by
  have hd : c • diagonal (![a, b] : Fin 2 → ℝ) = diagonal ![c * a, c * b] := by
    rw [← diagonal_smul]; congr 1; ext k; fin_cases k <;> simp
  simp only [sdBlockMat_def, fromBlocks_smul, smul_zero, ← diagonal_smul, hd]

lemma sdBlockMat_sub {n : ℕ} {m : Type*} [DecidableEq m]
    (M₁ M₂ : Matrix (Fin n) (Fin n) ℝ) (v₁ v₂ : m → ℝ) (a₁ b₁ a₂ b₂ : ℝ) :
    sdBlockMat M₁ v₁ a₁ b₁ - sdBlockMat M₂ v₂ a₂ b₂ =
      sdBlockMat (M₁ - M₂) (v₁ - v₂) (a₁ - a₂) (b₁ - b₂) := by
  rw [sub_eq_add_neg, ← neg_one_smul ℝ (sdBlockMat M₂ v₂ a₂ b₂), sdBlockMat_smul, sdBlockMat_add]
  congr 1
  · simp [sub_eq_add_neg]
  · ext i; simp [sub_eq_add_neg]
  · ring
  · ring

lemma sdBlockMat_mul {n : ℕ} {m : Type*} [Fintype m] [DecidableEq m]
    (M₁ M₂ : Matrix (Fin n) (Fin n) ℝ) (v₁ v₂ : m → ℝ) (a₁ b₁ a₂ b₂ : ℝ) :
    sdBlockMat M₁ v₁ a₁ b₁ * sdBlockMat M₂ v₂ a₂ b₂ =
      sdBlockMat (M₁ * M₂) (fun i ↦ v₁ i * v₂ i) (a₁ * a₂) (b₁ * b₂) := by
  have hd : diagonal (![a₁, b₁] : Fin 2 → ℝ) * diagonal (![a₂, b₂] : Fin 2 → ℝ) =
      diagonal ![a₁ * a₂, b₁ * b₂] := by
    rw [diagonal_mul_diagonal]; congr 1; ext k; fin_cases k <;> simp
  simp only [sdBlockMat_def, fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul,
    add_zero, zero_add, diagonal_mul_diagonal, hd]

lemma sdBlockMat_transpose {n : ℕ} {m : Type*} [DecidableEq m]
    (M : Matrix (Fin n) (Fin n) ℝ) (v : m → ℝ) (a b : ℝ) :
    (sdBlockMat M v a b)ᵀ = sdBlockMat Mᵀ v a b := by
  simp only [sdBlockMat_def, fromBlocks_transpose, transpose_zero, diagonal_transpose]

/-- Trace of a product of two block-diagonal matrices `sdBlockMat`. -/
theorem trace_sdBlockMat_mul {n : ℕ} {m : Type*} [Fintype m] [DecidableEq m]
    (M₁ M₂ : Matrix (Fin n) (Fin n) ℝ) (v₁ v₂ : m → ℝ) (a₁ b₁ a₂ b₂ : ℝ) :
    (sdBlockMat M₁ v₁ a₁ b₁ * sdBlockMat M₂ v₂ a₂ b₂).trace =
      (M₁ * M₂).trace + v₁ ⬝ᵥ v₂ + a₁ * a₂ + b₁ * b₂ := by
  rw [sdBlockMat_mul, sdBlockMat_def, trace, Fintype.sum_sum_type, Fintype.sum_sum_type,
    dotProduct, trace]
  simp only [diag_apply, fromBlocks_apply₁₁, fromBlocks_apply₂₂, diagonal_apply_eq,
    Fin.sum_univ_two, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one]; ring

lemma isSymm_sdBlockMat_iff {n : ℕ} {m : Type*} [DecidableEq m]
    {M : Matrix (Fin n) (Fin n) ℝ} {v : m → ℝ} {a b : ℝ} :
    (sdBlockMat M v a b).IsSymm ↔ M.IsSymm := by
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [IsSymm, sdBlockMat_transpose, h.eq]⟩
  ext i j; simpa [sdBlockMat_def] using congrFun (congrFun h (Sum.inl i)) (Sum.inl j)

private lemma fromBlocks_diag_dotProduct {α β : Type*} [Fintype α] [Fintype β]
    (A : Matrix α α ℝ) (B : Matrix β β ℝ) (z : α ⊕ β → ℝ) :
    star z ⬝ᵥ (Matrix.fromBlocks A 0 0 B *ᵥ z) =
      star (z ∘ Sum.inl) ⬝ᵥ (A *ᵥ (z ∘ Sum.inl)) +
        star (z ∘ Sum.inr) ⬝ᵥ (B *ᵥ (z ∘ Sum.inr)) := by
  simp [star_trivial, dotProduct, mulVec, Fintype.sum_sum_type]

private lemma isHermitian_fromBlocks_diag {α β : Type*} {A : Matrix α α ℝ} {B : Matrix β β ℝ}
    (hA : A.IsHermitian) (hB : B.IsHermitian) : (Matrix.fromBlocks A 0 0 B).IsHermitian :=
  isHermitian_iff_isSymm.mpr <| by
    simp only [IsSymm, fromBlocks_transpose, transpose_zero,
      (isHermitian_iff_isSymm.mp hA).eq, (isHermitian_iff_isSymm.mp hB).eq]

private lemma posDef_fromBlocks_diag {α β : Type*} [Finite α] [Finite β]
    {A : Matrix α α ℝ} {B : Matrix β β ℝ} (hA : A.PosDef) (hB : B.PosDef) :
    (Matrix.fromBlocks A 0 0 B).PosDef := by
  have := Fintype.ofFinite α; have := Fintype.ofFinite β
  refine PosDef.of_dotProduct_mulVec_pos
    (isHermitian_fromBlocks_diag hA.isHermitian hB.isHermitian) fun z hz ↦ ?_
  rw [fromBlocks_diag_dotProduct]
  have h1 := hA.posSemidef.dotProduct_mulVec_nonneg (z ∘ Sum.inl)
  have h2 := hB.posSemidef.dotProduct_mulVec_nonneg (z ∘ Sum.inr)
  by_cases hl : z ∘ Sum.inl = 0
  · have hr : z ∘ Sum.inr ≠ 0 := fun hr ↦ hz (funext fun x ↦ by
      rcases x with i | j <;> [exact congrFun hl i; exact congrFun hr j])
    have hp := (posDef_iff_dotProduct_mulVec.mp hB).2 hr
    simp only [star_trivial] at h1 hp ⊢; linarith
  · have hp := (posDef_iff_dotProduct_mulVec.mp hA).2 hl
    simp only [star_trivial] at h2 hp ⊢; linarith

private lemma posSemidef_fromBlocks_diag {α β : Type*} [Finite α] [Finite β]
    {A : Matrix α α ℝ} {B : Matrix β β ℝ} (hA : A.PosSemidef) (hB : B.PosSemidef) :
    (Matrix.fromBlocks A 0 0 B).PosSemidef := by
  have := Fintype.ofFinite α; have := Fintype.ofFinite β
  refine PosSemidef.of_dotProduct_mulVec_nonneg
    (isHermitian_fromBlocks_diag hA.isHermitian hB.isHermitian) fun z ↦ ?_
  rw [fromBlocks_diag_dotProduct]
  exact add_nonneg (hA.dotProduct_mulVec_nonneg _) (hB.dotProduct_mulVec_nonneg _)

/-- Positive definiteness characterization of `sdBlockMat`. -/
theorem posDef_sdBlockMat_iff {n : ℕ} {m : Type*} [Finite m] [DecidableEq m]
    {M : Matrix (Fin n) (Fin n) ℝ} {v : m → ℝ} {a b : ℝ} :
    (sdBlockMat M v a b).PosDef ↔ M.PosDef ∧ (∀ i : m, 0 < v i) ∧ 0 < a ∧ 0 < b := by
  refine ⟨fun h ↦ ⟨?_, fun i ↦ ?_, ?_, ?_⟩, fun ⟨hM, hv, ha, hb⟩ ↦
      posDef_fromBlocks_diag hM (posDef_fromBlocks_diag (posDef_diagonal_iff.mpr hv)
        (posDef_diagonal_iff.mpr fun k ↦ by fin_cases k <;> assumption))⟩
  · have hsub : (sdBlockMat M v a b).submatrix Sum.inl Sum.inl = M := by
      ext i j; simp [sdBlockMat_def]
    simpa only [hsub] using h.submatrix Sum.inl_injective
  · simpa [sdBlockMat_def] using h.diag_pos (i := Sum.inr (Sum.inl i))
  · simpa [sdBlockMat_def] using h.diag_pos (i := Sum.inr (Sum.inr (0 : Fin 2)))
  · simpa [sdBlockMat_def] using h.diag_pos (i := Sum.inr (Sum.inr (1 : Fin 2)))

/-- Squared Frobenius norm of `sdBlockMat`. -/
theorem matrixFrobNorm_sq_sdBlockMat {n : ℕ} {m : Type*} [Fintype m] [DecidableEq m]
    (M : Matrix (Fin n) (Fin n) ℝ) (v : m → ℝ) (a b : ℝ) :
    matrixFrobNorm (sdBlockMat M v a b) ^ 2 =
      matrixFrobNorm M ^ 2 + (v ⬝ᵥ v) + a ^ 2 + b ^ 2 := by
  rw [matrixFrobNorm_sq_eq_re_trace_conjTranspose_mul,
    matrixFrobNorm_sq_eq_re_trace_conjTranspose_mul, conjTranspose_eq_transpose_of_trivial,
    conjTranspose_eq_transpose_of_trivial, RCLike.re_to_real, RCLike.re_to_real,
    sdBlockMat_transpose, trace_sdBlockMat_mul]; ring

/-- Matrix square root `CFC.sqrt` distributes across `sdBlockMat` blocks. -/
theorem cfcSqrt_sdBlockMat {n : ℕ} {m : Type*} [Fintype m] [DecidableEq m]
    {M : Matrix (Fin n) (Fin n) ℝ} {v : m → ℝ} {a b : ℝ}
    (hM : M.PosSemidef) (hv : ∀ i : m, 0 ≤ v i) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    CFC.sqrt (sdBlockMat M v a b) =
      sdBlockMat (CFC.sqrt M) (fun i ↦ Real.sqrt (v i)) (Real.sqrt a) (Real.sqrt b) := by
  have h1 : (sdBlockMat M v a b).PosSemidef := posSemidef_fromBlocks_diag hM
    (posSemidef_fromBlocks_diag (posSemidef_diagonal_iff.mpr hv)
      (posSemidef_diagonal_iff.mpr fun k ↦ by fin_cases k <;> assumption))
  have h2 : (sdBlockMat (CFC.sqrt M) (fun i ↦ Real.sqrt (v i))
      (Real.sqrt a) (Real.sqrt b)).PosSemidef :=
    posSemidef_fromBlocks_diag (Matrix.LE.le.posSemidef (CFC.sqrt_nonneg M))
      (posSemidef_fromBlocks_diag (posSemidef_diagonal_iff.mpr fun i ↦ Real.sqrt_nonneg (v i))
        (posSemidef_diagonal_iff.mpr fun k ↦ by fin_cases k <;> exact Real.sqrt_nonneg _))
  refine (CFC.sqrt_eq_iff _ _ h1.nonneg h2.nonneg).mpr ?_
  rw [sdBlockMat_mul, CFC.sqrt_mul_sqrt_self M hM.nonneg, Real.mul_self_sqrt ha,
    Real.mul_self_sqrt hb]
  congr 1; ext i; exact Real.mul_self_sqrt (hv i)

private lemma sdBlockMat_mul_inv_right {n : ℕ} {m : Type*} [Fintype m] [DecidableEq m]
    {M : Matrix (Fin n) (Fin n) ℝ} {v : m → ℝ} {a b : ℝ}
    (hM : IsUnit M) (hv : ∀ i : m, v i ≠ 0) (ha : a ≠ 0) (hb : b ≠ 0) :
    sdBlockMat M v a b * sdBlockMat M⁻¹ (fun i ↦ (v i)⁻¹) a⁻¹ b⁻¹ = 1 := by
  rw [sdBlockMat_mul, mul_nonsing_inv M ((isUnit_iff_isUnit_det M).mp hM), mul_inv_cancel₀ ha,
    mul_inv_cancel₀ hb, show (fun i ↦ v i * (v i)⁻¹) = (fun _ ↦ (1 : ℝ)) from
      funext fun i ↦ mul_inv_cancel₀ (hv i), sdBlockMat_one]

lemma isUnit_sdBlockMat {n : ℕ} {m : Type*} [Fintype m] [DecidableEq m]
    {M : Matrix (Fin n) (Fin n) ℝ} {v : m → ℝ} {a b : ℝ}
    (hM : IsUnit M) (hv : ∀ i : m, v i ≠ 0) (ha : a ≠ 0) (hb : b ≠ 0) :
    IsUnit (sdBlockMat M v a b) :=
  ⟨⟨sdBlockMat M v a b, sdBlockMat M⁻¹ (fun i ↦ (v i)⁻¹) a⁻¹ b⁻¹,
    sdBlockMat_mul_inv_right hM hv ha hb, by
    rw [sdBlockMat_mul, nonsing_inv_mul M ((isUnit_iff_isUnit_det M).mp hM), inv_mul_cancel₀ ha,
      inv_mul_cancel₀ hb, show (fun i ↦ (v i)⁻¹ * v i) = (fun _ ↦ (1 : ℝ)) from
        funext fun i ↦ inv_mul_cancel₀ (hv i), sdBlockMat_one]⟩, rfl⟩

lemma sdBlockMat_inv_of_isUnit {n : ℕ} {m : Type*} [Fintype m] [DecidableEq m]
    {M : Matrix (Fin n) (Fin n) ℝ} {v : m → ℝ} {a b : ℝ}
    (hM : IsUnit M) (hv : ∀ i : m, v i ≠ 0) (ha : a ≠ 0) (hb : b ≠ 0) :
    (sdBlockMat M v a b)⁻¹ = sdBlockMat M⁻¹ (fun i ↦ (v i)⁻¹) a⁻¹ b⁻¹ :=
  Matrix.inv_eq_right_inv (sdBlockMat_mul_inv_right hM hv ha hb)

private lemma sdoCentralityMatrix_sdBlockMat {n : ℕ} {m : Type*} [Fintype m] [DecidableEq m]
    {X S : Matrix (Fin n) (Fin n) ℝ} {y u : m → ℝ} {τ φ θ ρ μ : ℝ}
    (hX : X.PosSemidef) (hy : ∀ i : m, 0 ≤ y i) (hτ : 0 ≤ τ) (hθ : 0 ≤ θ) :
    sdoCentralityMatrix (sdBlockMat X y τ θ) (sdBlockMat S u φ ρ) μ =
      sdBlockMat (sdoCentralityMatrix X S μ) (fun i ↦ y i * u i - μ) (τ * φ - μ) (θ * ρ - μ) := by
  rw [sdoCentralityMatrix_def, cfcSqrt_sdBlockMat hX hy hτ hθ, sdBlockMat_mul, sdBlockMat_mul,
    ← sdBlockMat_one, sdBlockMat_smul, sdBlockMat_sub, sdoCentralityMatrix_def]
  congr 1
  · ext i; change Real.sqrt (y i) * u i * Real.sqrt (y i) - μ * 1 = y i * u i - μ
    rw [mul_right_comm, Real.mul_self_sqrt (hy i), mul_one]
  · rw [mul_right_comm, Real.mul_self_sqrt hτ, mul_one]
  · rw [mul_right_comm, Real.mul_self_sqrt hθ, mul_one]

private lemma matrixFrobNorm_sq_sdoCentralityMatrix_sdBlockMat {n : ℕ} {m : Type*} [Fintype m]
    [DecidableEq m] {X S : Matrix (Fin n) (Fin n) ℝ} {y u : m → ℝ} {τ φ θ ρ μ : ℝ}
    (hX : X.PosSemidef) (hy : ∀ i : m, 0 ≤ y i) (hτ : 0 ≤ τ) (hθ : 0 ≤ θ) :
    matrixFrobNorm (sdoCentralityMatrix (sdBlockMat X y τ θ) (sdBlockMat S u φ ρ) μ) ^ 2 =
      matrixFrobNorm (sdoCentralityMatrix X S μ) ^ 2 + (∑ i : m, (y i * u i - μ) ^ 2) +
        (τ * φ - μ) ^ 2 + (θ * ρ - μ) ^ 2 := by
  rw [sdoCentralityMatrix_sdBlockMat hX hy hτ hθ, matrixFrobNorm_sq_sdBlockMat]
  simp only [dotProduct, sq]

lemma zhangTransform_sdBlockMat {n : ℕ} {m : Type*} [Fintype m] [DecidableEq m]
    {P M : Matrix (Fin n) (Fin n) ℝ} {p v : m → ℝ} {a b c d : ℝ}
    (hP : IsUnit P) (hp : ∀ i : m, p i ≠ 0) (ha : a ≠ 0) (hb : b ≠ 0) :
    zhangTransform (sdBlockMat P p a b) (sdBlockMat M v c d) =
      sdBlockMat (zhangTransform P M) v c d := by
  rw [zhangTransform_def, sdBlockMat_inv_of_isUnit hP hp ha hb, sdBlockMat_transpose,
    sdBlockMat_transpose, sdBlockMat_transpose, sdBlockMat_mul, sdBlockMat_mul, sdBlockMat_mul,
    sdBlockMat_mul, sdBlockMat_add, sdBlockMat_smul, zhangTransform_def]
  congr 1
  · ext i; change (1 / 2 : ℝ) * (p i * v i * (p i)⁻¹ + (p i)⁻¹ * v i * p i) = v i
    field_simp [hp i]; ring
  · field_simp [ha]; ring
  · field_simp [hb]; ring

end BlockReduction

/-! ### 2. Self-Dual Frobenius Neighborhood, Inexact OSS Step, and Algorithm 4 -/

section SelfDualAlg4

/-- Frobenius neighborhood `\mathcal{N}_F(\gamma)` of the self-dual central path
(`sn-article.tex`, Section 5.3). -/
def IsSelfDualFrobeniusNeighborhood {n : ℕ} {m : Type*} [Fintype m]
    (A : m → Matrix (Fin n) (Fin n) ℝ) (b : m → ℝ) (C : Matrix (Fin n) (Fin n) ℝ) (γ : ℝ)
    (y : m → ℝ) (X : Matrix (Fin n) (Fin n) ℝ) (τ θ : ℝ)
    (u : m → ℝ) (S : Matrix (Fin n) (Fin n) ℝ) (φ ρ : ℝ) : Prop :=
  IsSelfDualInterior A b C y X τ θ u S φ ρ ∧
    ∃ μ > 0, (X * S).trace + y ⬝ᵥ u + τ * φ + θ * ρ = (Nsd n (Fintype.card m) : ℝ) * μ ∧
      Real.sqrt (matrixFrobNorm (sdoCentralityMatrix X S μ) ^ 2 +
        (∑ i : m, (y i * u i - μ) ^ 2) + (τ * φ - μ) ^ 2 + (θ * ρ - μ) ^ 2) ≤ γ * μ

lemma isSelfDualFrobeniusNeighborhood_def {n : ℕ} {m : Type*} [Fintype m]
    (A : m → Matrix (Fin n) (Fin n) ℝ) (b : m → ℝ) (C : Matrix (Fin n) (Fin n) ℝ) (γ : ℝ)
    (y : m → ℝ) (X : Matrix (Fin n) (Fin n) ℝ) (τ θ : ℝ)
    (u : m → ℝ) (S : Matrix (Fin n) (Fin n) ℝ) (φ ρ : ℝ) :
    IsSelfDualFrobeniusNeighborhood A b C γ y X τ θ u S φ ρ =
      (IsSelfDualInterior A b C y X τ θ u S φ ρ ∧
        ∃ μ > 0, (X * S).trace + y ⬝ᵥ u + τ * φ + θ * ρ = (Nsd n (Fintype.card m) : ℝ) * μ ∧
          Real.sqrt (matrixFrobNorm (sdoCentralityMatrix X S μ) ^ 2 +
            (∑ i : m, (y i * u i - μ) ^ 2) + (τ * φ - μ) ^ 2 + (θ * ρ - μ) ^ 2) ≤ γ * μ) := by
  rfl

@[simp, grind =] lemma isSelfDualFrobeniusNeighborhood_iff {n : ℕ} {m : Type*} [Fintype m]
    {A : m → Matrix (Fin n) (Fin n) ℝ} {b : m → ℝ} {C : Matrix (Fin n) (Fin n) ℝ} {γ : ℝ}
    {y : m → ℝ} {X : Matrix (Fin n) (Fin n) ℝ} {τ θ : ℝ}
    {u : m → ℝ} {S : Matrix (Fin n) (Fin n) ℝ} {φ ρ : ℝ} :
    IsSelfDualFrobeniusNeighborhood A b C γ y X τ θ u S φ ρ ↔
      IsSelfDualInterior A b C y X τ θ u S φ ρ ∧
        ∃ μ > 0, (X * S).trace + y ⬝ᵥ u + τ * φ + θ * ρ = (Nsd n (Fintype.card m) : ℝ) * μ ∧
          Real.sqrt (matrixFrobNorm (sdoCentralityMatrix X S μ) ^ 2 +
            (∑ i : m, (y i * u i - μ) ^ 2) + (τ * φ - μ) ^ 2 + (θ * ρ - μ) ^ 2) ≤
          γ * μ := by
  rfl

/-- Block-matrix characterization of `IsSelfDualFrobeniusNeighborhood`. -/
theorem isSelfDualFrobeniusNeighborhood_iff_sdBlockMat {n : ℕ} {m : Type*} [Fintype m]
    [DecidableEq m] {A : m → Matrix (Fin n) (Fin n) ℝ} {b : m → ℝ}
    {C : Matrix (Fin n) (Fin n) ℝ} {γ : ℝ} {y : m → ℝ} {X : Matrix (Fin n) (Fin n) ℝ}
    {τ θ : ℝ} {u : m → ℝ} {S : Matrix (Fin n) (Fin n) ℝ} {φ ρ : ℝ} :
    IsSelfDualFrobeniusNeighborhood A b C γ y X τ θ u S φ ρ ↔
      IsSelfDualInterior A b C y X τ θ u S φ ρ ∧
        ∃ μ > 0, (sdBlockMat X y τ θ * sdBlockMat S u φ ρ).trace =
          (Fintype.card (SdBlkIdx n m) : ℝ) * μ ∧
          matrixFrobNorm (sdoCentralityMatrix (sdBlockMat X y τ θ) (sdBlockMat S u φ ρ) μ) ≤
            γ * μ := by
  rw [isSelfDualFrobeniusNeighborhood_iff]
  refine ⟨fun ⟨hInt, μ, hμ, htr, hcent⟩ ↦ ?_, fun ⟨hInt, μ, hμ, htr, hcent⟩ ↦ ?_⟩ <;>
    rcases isSelfDualInterior_iff.mp hInt with ⟨hy, hX, hτ, hθ, -⟩
  · refine ⟨hInt, μ, hμ, by rwa [trace_sdBlockMat_mul, card_sdBlkIdx], ?_⟩
    rwa [← Real.sqrt_sq (matrixFrobNorm_nonneg _),
      matrixFrobNorm_sq_sdoCentralityMatrix_sdBlockMat hX.posSemidef (fun i ↦ (hy i).le)
        hτ.le hθ.le]
  · refine ⟨hInt, μ, hμ, by rwa [trace_sdBlockMat_mul, card_sdBlkIdx] at htr, ?_⟩
    rwa [← matrixFrobNorm_sq_sdoCentralityMatrix_sdBlockMat hX.posSemidef (fun i ↦ (hy i).le)
      hτ.le hθ.le, Real.sqrt_sq (matrixFrobNorm_nonneg _)]

/-- Canonical starting point `(e, I, 1, 1, e, I, 1, 1)` lies in
`IsSelfDualFrobeniusNeighborhood A b C γ` for every `0 ≤ γ`. -/
theorem selfDualInit_isSelfDualFrobeniusNeighborhood {n : ℕ} {m : Type*} [Fintype m]
    (A : m → Matrix (Fin n) (Fin n) ℝ) (b : m → ℝ) (C : Matrix (Fin n) (Fin n) ℝ)
    {γ : ℝ} (hγ : 0 ≤ γ) :
    IsSelfDualFrobeniusNeighborhood A b C γ (fun _ ↦ 1) 1 1 1 (fun _ ↦ 1) 1 1 1 := by
  refine isSelfDualFrobeniusNeighborhood_iff.mpr
    ⟨selfDualInit_isSelfDualInterior A b C, 1, zero_lt_one, ?_, ?_⟩
  · simp [Nsd_def, trace_one, Fintype.card_fin, dotProduct]; ring
  · rw [sdoCentralityMatrix_eq_zero_of_mul_eq_smul_one PosDef.one (by simp), matrixFrobNorm_zero]
    simpa using hγ

/-- Inexact self-dual OSS Newton step `(lam, Δy, ΔX, Δτ, Δθ, Δu, ΔS, Δφ, Δρ)` with residual
`(rVec, rMat, rτ, rθ)` satisfying `‖r‖_2 ≤ β * μ`. -/
def IsInexactSdOssStep {n : ℕ} {m : Type*} [Fintype m] [DecidableEq m]
    (A : m → Matrix (Fin n) (Fin n) ℝ) (b : m → ℝ) (C P : Matrix (Fin n) (Fin n) ℝ)
    (y : m → ℝ) (X : Matrix (Fin n) (Fin n) ℝ) (τ θ : ℝ)
    (u : m → ℝ) (S : Matrix (Fin n) (Fin n) ℝ) (φ ρ σ μ β : ℝ)
    (lam : SdIdx n m → ℝ) (Δy : m → ℝ) (ΔX : Matrix (Fin n) (Fin n) ℝ) (Δτ Δθ : ℝ)
    (Δu : m → ℝ) (ΔS : Matrix (Fin n) (Fin n) ℝ) (Δφ Δρ : ℝ)
    (rMat : Matrix (Fin n) (Fin n) ℝ) (rVec : m → ℝ) (rτ rθ : ℝ) : Prop :=
  rMat.IsSymm ∧ Real.sqrt (rVec ⬝ᵥ rVec + matrixFrobNorm rMat ^ 2 + rτ ^ 2 + rθ ^ 2) ≤ β * μ ∧
  sdOssMatrix A b C P y X τ θ u S φ ρ *ᵥ lam =
    sdBlockRhs P y X τ θ u S φ ρ σ μ + sdVec rVec rMat.svec rτ rθ ∧
  sdNullBasisV A b C *ᵥ lam = Sum.elim (sdVec Δu ΔS.svec Δφ Δρ) (sdVec Δy ΔX.svec Δτ Δθ) ∧
  ΔX.IsSymm ∧ ΔS.IsSymm

lemma isInexactSdOssStep_def {n : ℕ} {m : Type*} [Fintype m] [DecidableEq m]
    (A : m → Matrix (Fin n) (Fin n) ℝ) (b : m → ℝ) (C P : Matrix (Fin n) (Fin n) ℝ)
    (y : m → ℝ) (X : Matrix (Fin n) (Fin n) ℝ) (τ θ : ℝ)
    (u : m → ℝ) (S : Matrix (Fin n) (Fin n) ℝ) (φ ρ σ μ β : ℝ)
    (lam : SdIdx n m → ℝ) (Δy : m → ℝ) (ΔX : Matrix (Fin n) (Fin n) ℝ) (Δτ Δθ : ℝ)
    (Δu : m → ℝ) (ΔS : Matrix (Fin n) (Fin n) ℝ) (Δφ Δρ : ℝ)
    (rMat : Matrix (Fin n) (Fin n) ℝ) (rVec : m → ℝ) (rτ rθ : ℝ) :
    IsInexactSdOssStep A b C P y X τ θ u S φ ρ σ μ β lam
        Δy ΔX Δτ Δθ Δu ΔS Δφ Δρ rMat rVec rτ rθ =
      (rMat.IsSymm ∧
      Real.sqrt (rVec ⬝ᵥ rVec + matrixFrobNorm rMat ^ 2 + rτ ^ 2 + rθ ^ 2) ≤ β * μ ∧
      sdOssMatrix A b C P y X τ θ u S φ ρ *ᵥ lam =
        sdBlockRhs P y X τ θ u S φ ρ σ μ + sdVec rVec rMat.svec rτ rθ ∧
      sdNullBasisV A b C *ᵥ lam =
        Sum.elim (sdVec Δu ΔS.svec Δφ Δρ) (sdVec Δy ΔX.svec Δτ Δθ) ∧
      ΔX.IsSymm ∧ ΔS.IsSymm) := by rfl

@[simp, grind =] lemma isInexactSdOssStep_iff {n : ℕ} {m : Type*} [Fintype m] [DecidableEq m]
    {A : m → Matrix (Fin n) (Fin n) ℝ} {b : m → ℝ} {C P : Matrix (Fin n) (Fin n) ℝ}
    {y : m → ℝ} {X : Matrix (Fin n) (Fin n) ℝ} {τ θ : ℝ}
    {u : m → ℝ} {S : Matrix (Fin n) (Fin n) ℝ} {φ ρ σ μ β : ℝ}
    {lam : SdIdx n m → ℝ} {Δy : m → ℝ} {ΔX : Matrix (Fin n) (Fin n) ℝ} {Δτ Δθ : ℝ}
    {Δu : m → ℝ} {ΔS : Matrix (Fin n) (Fin n) ℝ} {Δφ Δρ : ℝ}
    {rMat : Matrix (Fin n) (Fin n) ℝ} {rVec : m → ℝ} {rτ rθ : ℝ} :
    IsInexactSdOssStep A b C P y X τ θ u S φ ρ σ μ β lam
        Δy ΔX Δτ Δθ Δu ΔS Δφ Δρ rMat rVec rτ rθ ↔
      rMat.IsSymm ∧ Real.sqrt (rVec ⬝ᵥ rVec + matrixFrobNorm rMat ^ 2 + rτ ^ 2 + rθ ^ 2) ≤ β * μ ∧
      sdOssMatrix A b C P y X τ θ u S φ ρ *ᵥ lam =
        sdBlockRhs P y X τ θ u S φ ρ σ μ + sdVec rVec rMat.svec rτ rθ ∧
      sdNullBasisV A b C *ᵥ lam = Sum.elim (sdVec Δu ΔS.svec Δφ Δρ) (sdVec Δy ΔX.svec Δτ Δθ) ∧
      ΔX.IsSymm ∧ ΔS.IsSymm := by rfl

private lemma isSymm_sd_dual_comb {n : ℕ} {m : Type*} [Fintype m]
    {A : m → Matrix (Fin n) (Fin n) ℝ} {C : Matrix (Fin n) (Fin n) ℝ}
    (hA : ∀ i, (A i).IsSymm) (hC : C.IsSymm) (Δy : m → ℝ) (Δτ Δθ : ℝ) :
    (-(∑ j : m, Δy j • A j) + Δτ • C - Δθ • sdCBar A C).IsSymm := by
  rw [IsSymm, transpose_sub, transpose_add, transpose_neg, transpose_sum, transpose_smul,
    transpose_smul, hC.eq, (isSymm_sdCBar hA hC).eq]
  congr 2; congr 1
  exact Finset.sum_congr rfl fun j _ ↦ by rw [transpose_smul, (hA j).eq]

private lemma isInexactSdOssStep_unpack_linear {n : ℕ} {m : Type*} [Fintype m] [DecidableEq m]
    {A : m → Matrix (Fin n) (Fin n) ℝ} {b : m → ℝ} {C P : Matrix (Fin n) (Fin n) ℝ}
    {y u : m → ℝ} {X S : Matrix (Fin n) (Fin n) ℝ} {τ θ φ ρ σ μ β : ℝ}
    {lam : SdIdx n m → ℝ} {Δy Δu : m → ℝ} {ΔX ΔS : Matrix (Fin n) (Fin n) ℝ}
    {Δτ Δθ Δφ Δρ : ℝ} {rMat : Matrix (Fin n) (Fin n) ℝ} {rVec : m → ℝ} {rτ rθ : ℝ}
    (hA : ∀ i, (A i).IsSymm) (hC : C.IsSymm)
    (hstep : IsInexactSdOssStep A b C P y X τ θ u S φ ρ σ μ β lam
      Δy ΔX Δτ Δθ Δu ΔS Δφ Δρ rMat rVec rτ rθ) :
    rMat.IsSymm ∧ ΔX.IsSymm ∧ ΔS.IsSymm ∧
      (∀ i : m, (A i * ΔX).trace - b i * Δτ + sdBBar A b i * Δθ - Δu i = 0) ∧
      -(∑ j : m, Δy j • A j) + Δτ • C - Δθ • sdCBar A C - ΔS = 0 ∧
      b ⬝ᵥ Δy - (C * ΔX).trace + sdOBar b C * Δθ - Δφ = 0 ∧
      -(sdBBar A b ⬝ᵥ Δy) + (sdCBar A C * ΔX).trace - sdOBar b C * Δτ - Δρ = 0 := by
  rcases isInexactSdOssStep_iff.mp hstep with ⟨hrMat, _, _, hV, hΔX, hΔS⟩
  have hlam : lam = -sdVec Δy ΔX.svec Δτ Δθ := by
    ext r; have hr := congrFun hV (Sum.inr r)
    rw [sdNullBasisV_def, fromRows_mulVec, Sum.elim_inr, Sum.elim_inr, neg_mulVec, one_mulVec,
      Pi.neg_apply] at hr
    simp only [Pi.neg_apply]; linarith
  have htop := congrArg (fun f ↦ f ∘ Sum.inl) hV
  rw [sdNullBasisV_def, fromRows_mulVec] at htop
  simp only [Function.comp_def, Sum.elim_inl, hlam, neg_mulVec, mulVec_neg, neg_neg,
    sdSkewMatrix_mulVec_sdVec hA hC hΔX] at htop
  refine ⟨hrMat, hΔX, hΔS, fun i ↦ ?_, ?_, ?_, ?_⟩
  · have hi := congrFun htop (Sum.inl i); simp only [sdVec_inl] at hi; linarith
  · refine sub_eq_zero.mpr (svec_injective_of_isSymm (isSymm_sd_dual_comb hA hC Δy Δτ Δθ) hΔS ?_)
    ext idx; simpa only [sdVec_inr_inl] using congrFun htop (Sum.inr (Sum.inl idx))
  · have h0 := congrFun htop (Sum.inr (Sum.inr 0)); simp only [sdVec_inr_inr_zero] at h0; linarith
  · have h1 := congrFun htop (Sum.inr (Sum.inr 1)); simp only [sdVec_inr_inr_one] at h1; linarith

/-- Unpack an inexact self-dual OSS step into the four linear self-dual equations and the four
perturbed complementarity equations. -/
theorem isInexactSdOssStep_unpack {n : ℕ} {m : Type*} [Fintype m] [DecidableEq m]
    {A : m → Matrix (Fin n) (Fin n) ℝ} {b : m → ℝ} {C P : Matrix (Fin n) (Fin n) ℝ}
    {y u : m → ℝ} {X S : Matrix (Fin n) (Fin n) ℝ} {τ θ φ ρ σ μ β : ℝ}
    {lam : SdIdx n m → ℝ} {Δy Δu : m → ℝ} {ΔX ΔS : Matrix (Fin n) (Fin n) ℝ}
    {Δτ Δθ Δφ Δρ : ℝ} {rMat : Matrix (Fin n) (Fin n) ℝ} {rVec : m → ℝ} {rτ rθ : ℝ}
    (hA : ∀ i, (A i).IsSymm) (hC : C.IsSymm) (hX : X.IsSymm) (hS : S.IsSymm)
    (hstep : IsInexactSdOssStep A b C P y X τ θ u S φ ρ σ μ β lam
      Δy ΔX Δτ Δθ Δu ΔS Δφ Δρ rMat rVec rτ rθ) :
    rMat.IsSymm ∧ ΔX.IsSymm ∧ ΔS.IsSymm ∧
      (∀ i : m, (A i * ΔX).trace - b i * Δτ + sdBBar A b i * Δθ - Δu i = 0) ∧
      -(∑ j : m, Δy j • A j) + Δτ • C - Δθ • sdCBar A C - ΔS = 0 ∧
      b ⬝ᵥ Δy - (C * ΔX).trace + sdOBar b C * Δθ - Δφ = 0 ∧
      -(sdBBar A b ⬝ᵥ Δy) + (sdCBar A C * ΔX).trace - sdOBar b C * Δτ - Δρ = 0 ∧
      zhangTransform P (X * ΔS + ΔX * S) =
        (σ * μ) • (1 : Matrix (Fin n) (Fin n) ℝ) - zhangTransform P (X * S) + rMat ∧
      (∀ i : m, y i * Δu i + u i * Δy i = σ * μ - y i * u i + rVec i) ∧
      τ * Δφ + φ * Δτ = σ * μ - τ * φ + rτ ∧
      θ * Δρ + ρ * Δθ = σ * μ - θ * ρ + rθ := by
  obtain ⟨hrMat, hΔX, hΔS, h1, h2, h3, h4⟩ := isInexactSdOssStep_unpack_linear hA hC hstep
  rcases isInexactSdOssStep_iff.mp hstep with ⟨_, _, hoss, hV, -⟩
  rw [sdOssMatrix_def, ← mulVec_mulVec, hV, sdBlockD_def, fromCols_mulVec_sumElim,
    sdBlockDiag_mulVec_sdVec, sdBlockDiag_mulVec_sdVec] at hoss
  refine ⟨hrMat, hΔX, hΔS, h1, h2, h3, h4, ?_, fun i ↦ ?_, ?_, ?_⟩
  · rw [← ossRhs_def]
    refine svec_injective_of_isSymm (isSymm_zhangTransform _ _)
      ((isSymm_ossRhs P X S σ μ).add hrMat) ?_
    rw [← ossMatrixE_mulVec_add_ossMatrixF_mulVec P hX hS hΔX hΔS, add_comm, svec_add]
    ext idx; simpa only [Pi.add_apply, sdVec_inr_inl, sdBlockRhs_inr_inl] using
      congrFun hoss (Sum.inr (Sum.inl idx))
  · simpa only [Pi.add_apply, sdVec_inl, mulVec_diagonal, sdBlockRhs_inl] using
      congrFun hoss (Sum.inl i)
  · simpa only [Pi.add_apply, sdVec_inr_inr_zero, sdBlockRhs_inr_inr_zero] using
      congrFun hoss (Sum.inr (Sum.inr 0))
  · simpa only [Pi.add_apply, sdVec_inr_inr_one, sdBlockRhs_inr_inr_one] using
      congrFun hoss (Sum.inr (Sum.inr 1))

/-- Every inexact self-dual OSS step preserves the four affine self-dual equations for any step
size `α : ℝ`. -/
theorem isInexactSdOssStep_affine_preserve {n : ℕ} {m : Type*} [Fintype m] [DecidableEq m]
    {A : m → Matrix (Fin n) (Fin n) ℝ} {b : m → ℝ} {C P : Matrix (Fin n) (Fin n) ℝ}
    {y u Δy Δu : m → ℝ} {X S ΔX ΔS : Matrix (Fin n) (Fin n) ℝ}
    {τ θ φ ρ σ μ β Δτ Δθ Δφ Δρ : ℝ} {lam : SdIdx n m → ℝ}
    {rMat : Matrix (Fin n) (Fin n) ℝ} {rVec : m → ℝ} {rτ rθ : ℝ}
    (hA : ∀ i, (A i).IsSymm) (hC : C.IsSymm)
    (hf : IsSelfDualFeasible A b C y X τ θ u S φ ρ)
    (hstep : IsInexactSdOssStep A b C P y X τ θ u S φ ρ σ μ β lam
      Δy ΔX Δτ Δθ Δu ΔS Δφ Δρ rMat rVec rτ rθ) (α : ℝ) :
    (∀ i : m, (A i * (X + α • ΔX)).trace - b i * (τ + α * Δτ) +
        sdBBar A b i * (θ + α * Δθ) - (u i + α * Δu i) = 0) ∧
      (-(∑ j : m, (y j + α * Δy j) • A j) + (τ + α * Δτ) • C -
        (θ + α * Δθ) • sdCBar A C - (S + α • ΔS) = 0) ∧
      (b ⬝ᵥ (y + α • Δy) - (C * (X + α • ΔX)).trace +
        sdOBar b C * (θ + α * Δθ) - (φ + α * Δφ) = 0) ∧
      (-(sdBBar A b ⬝ᵥ (y + α • Δy)) + (sdCBar A C * (X + α • ΔX)).trace -
        sdOBar b C * (τ + α * Δτ) - (ρ + α * Δρ) = -((n : ℝ) + Fintype.card m + 2)) := by
  rcases isSelfDualFeasible_iff.mp hf with ⟨_, _, _, _, _, _, _, _, f1, f2, f3, f4⟩
  obtain ⟨_, _, _, s1, s2, s3, s4⟩ := isInexactSdOssStep_unpack_linear hA hC hstep
  refine ⟨fun i ↦ ?_, ?_, ?_, ?_⟩
  · rw [Matrix.mul_add, Matrix.mul_smul, trace_add, trace_smul, smul_eq_mul]
    linear_combination f1 i + α * s1 i
  · simp only [add_smul, Finset.sum_add_distrib, mul_smul, ← Finset.smul_sum]
    calc -(∑ x : m, y x • A x + α • ∑ x : m, Δy x • A x) + (τ • C + α • Δτ • C) -
          (θ • sdCBar A C + α • Δθ • sdCBar A C) - (S + α • ΔS)
      _ = (-(∑ x : m, y x • A x) + τ • C - θ • sdCBar A C - S) +
            α • (-(∑ x : m, Δy x • A x) + Δτ • C - Δθ • sdCBar A C - ΔS) := by
          simp only [smul_add, smul_sub, smul_neg]; abel
      _ = 0 := by rw [f2, s2, smul_zero, add_zero]
  · rw [dotProduct_add, dotProduct_smul, smul_eq_mul, Matrix.mul_add, Matrix.mul_smul, trace_add,
      trace_smul, smul_eq_mul]; linear_combination f3 + α * s3
  · rw [dotProduct_add, dotProduct_smul, smul_eq_mul, Matrix.mul_add, Matrix.mul_smul, trace_add,
      trace_smul, smul_eq_mul]; linear_combination f4 + α * s4

/-- **Search-direction orthogonality** for inexact self-dual OSS steps:
`(ΔX * ΔS).trace + Δy ⬝ᵥ Δu + Δτ * Δφ + Δθ * Δρ = 0`. -/
theorem isInexactSdOssStep_orthogonality {n : ℕ} {m : Type*} [Fintype m] [DecidableEq m]
    {A : m → Matrix (Fin n) (Fin n) ℝ} {b : m → ℝ} {C P : Matrix (Fin n) (Fin n) ℝ}
    {y u Δy Δu : m → ℝ} {X S ΔX ΔS : Matrix (Fin n) (Fin n) ℝ}
    {τ θ φ ρ σ μ β Δτ Δθ Δφ Δρ : ℝ} {lam : SdIdx n m → ℝ}
    {rMat : Matrix (Fin n) (Fin n) ℝ} {rVec : m → ℝ} {rτ rθ : ℝ}
    (hA : ∀ i, (A i).IsSymm) (hC : C.IsSymm)
    (hstep : IsInexactSdOssStep A b C P y X τ θ u S φ ρ σ μ β lam
      Δy ΔX Δτ Δθ Δu ΔS Δφ Δρ rMat rVec rτ rθ) :
    (ΔX * ΔS).trace + Δy ⬝ᵥ Δu + Δτ * Δφ + Δθ * Δρ = 0 := by
  obtain ⟨_, _, _, s1, s2, s3, s4⟩ := isInexactSdOssStep_unpack_linear hA hC hstep
  simpa using sd_pairing_of_linear_eqs (c := 0) s1 s2 s3 (by simpa using s4)

/-- Exact self-dual complementarity update for an inexact self-dual OSS step. -/
theorem sdTrace_update_of_isInexactSdOssStep {n : ℕ} {m : Type*} [Fintype m] [DecidableEq m]
    {A : m → Matrix (Fin n) (Fin n) ℝ} {b : m → ℝ} {C P : Matrix (Fin n) (Fin n) ℝ}
    {y u Δy Δu : m → ℝ} {X S ΔX ΔS : Matrix (Fin n) (Fin n) ℝ}
    {τ θ φ ρ σ μ β Δτ Δθ Δφ Δρ : ℝ} {lam : SdIdx n m → ℝ}
    {rMat : Matrix (Fin n) (Fin n) ℝ} {rVec : m → ℝ} {rτ rθ : ℝ}
    (hP : IsUnit P) (hA : ∀ i, (A i).IsSymm) (hC : C.IsSymm) (hX : X.IsSymm) (hS : S.IsSymm)
    (hμ : (X * S).trace + y ⬝ᵥ u + τ * φ + θ * ρ = (Nsd n (Fintype.card m) : ℝ) * μ)
    (hstep : IsInexactSdOssStep A b C P y X τ θ u S φ ρ σ μ β lam
      Δy ΔX Δτ Δθ Δu ΔS Δφ Δρ rMat rVec rτ rθ) :
    ((X + ΔX) * (S + ΔS)).trace + (y + Δy) ⬝ᵥ (u + Δu) +
        (τ + Δτ) * (φ + Δφ) + (θ + Δθ) * (ρ + Δρ) =
      σ * ((X * S).trace + y ⬝ᵥ u + τ * φ + θ * ρ) +
        (rMat.trace + (∑ i : m, rVec i) + rτ + rθ) := by
  obtain ⟨_, _, _, _, _, _, _, hzt, hyu, hτφ, hθρ⟩ :=
    isInexactSdOssStep_unpack hA hC hX hS hstep
  have horth := isInexactSdOssStep_orthogonality hA hC hstep
  have htr_z := congrArg Matrix.trace hzt
  simp only [trace_zhangTransform hP, trace_add, trace_sub, trace_smul, trace_one, Fintype.card_fin,
    smul_eq_mul] at htr_z
  have hsum_yu : y ⬝ᵥ Δu + Δy ⬝ᵥ u =
      (Fintype.card m : ℝ) * (σ * μ) - y ⬝ᵥ u + ∑ i : m, rVec i := by
    simp only [dotProduct, ← Finset.sum_add_distrib]
    rw [Finset.sum_congr rfl fun i _ ↦ by rw [mul_comm (Δy i) (u i), hyu i],
      Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul]
  have hxs_exp : ((X + ΔX) * (S + ΔS)).trace =
      (X * S).trace + ((X * ΔS).trace + (ΔX * S).trace) + (ΔX * ΔS).trace := by
    simp only [Matrix.add_mul, Matrix.mul_add, trace_add]; ring
  have hyu_exp : (y + Δy) ⬝ᵥ (u + Δu) = y ⬝ᵥ u + (y ⬝ᵥ Δu + Δy ⬝ᵥ u) + Δy ⬝ᵥ Δu := by
    simp only [dotProduct_add, add_dotProduct]; ring
  have hNsd : σ * ((Nsd n (Fintype.card m) : ℝ) * μ) =
      σ * μ * (n : ℝ) + (Fintype.card m : ℝ) * (σ * μ) + σ * μ + σ * μ := by
    rw [Nsd_def]; push_cast; ring
  rw [hxs_exp, hyu_exp, hμ, hNsd]; linarith

/-- Sharp two-sided self-dual complementarity bounds for an inexact self-dual OSS step with
centering `σ = 1 - δ / Real.sqrt (Nsd n |m|)` and residual norm `≤ β * μ`. -/
theorem sdTrace_update_bounds_of_isInexactSdOssStep {n : ℕ} {m : Type*} [Fintype m]
    [DecidableEq m] {A : m → Matrix (Fin n) (Fin n) ℝ} {b : m → ℝ}
    {C P : Matrix (Fin n) (Fin n) ℝ} {y u Δy Δu : m → ℝ}
    {X S ΔX ΔS : Matrix (Fin n) (Fin n) ℝ} {τ θ φ ρ δ μ β Δτ Δθ Δφ Δρ : ℝ}
    {lam : SdIdx n m → ℝ} {rMat : Matrix (Fin n) (Fin n) ℝ} {rVec : m → ℝ} {rτ rθ : ℝ}
    (hP : IsUnit P) (hA : ∀ i, (A i).IsSymm) (hC : C.IsSymm) (hX : X.IsSymm) (hS : S.IsSymm)
    (hμ : (X * S).trace + y ⬝ᵥ u + τ * φ + θ * ρ = (Nsd n (Fintype.card m) : ℝ) * μ)
    (hstep : IsInexactSdOssStep A b C P y X τ θ u S φ ρ
      (1 - δ / Real.sqrt (Nsd n (Fintype.card m))) μ β lam
      Δy ΔX Δτ Δθ Δu ΔS Δφ Δρ rMat rVec rτ rθ) :
    (1 - (δ + β) / Real.sqrt (Nsd n (Fintype.card m))) *
        ((X * S).trace + y ⬝ᵥ u + τ * φ + θ * ρ) ≤
      ((X + ΔX) * (S + ΔS)).trace + (y + Δy) ⬝ᵥ (u + Δu) +
        (τ + Δτ) * (φ + Δφ) + (θ + Δθ) * (ρ + Δρ) ∧
      ((X + ΔX) * (S + ΔS)).trace + (y + Δy) ⬝ᵥ (u + Δu) +
        (τ + Δτ) * (φ + Δφ) + (θ + Δθ) * (ρ + Δρ) ≤
      (1 - (δ - β) / Real.sqrt (Nsd n (Fintype.card m))) *
        ((X * S).trace + y ⬝ᵥ u + τ * φ + θ * ρ) := by
  have hupd := sdTrace_update_of_isInexactSdOssStep hP hA hC hX hS hμ hstep
  let Rblk : Matrix (SdBlkIdx n m) (SdBlkIdx n m) ℝ := sdBlockMat rMat rVec rτ rθ
  have hR_tr : Rblk.trace = rMat.trace + (∑ i : m, rVec i) + rτ + rθ := by
    have h1 := trace_sdBlockMat_mul rMat (1 : Matrix (Fin n) (Fin n) ℝ) rVec (fun _ ↦ 1) rτ rθ 1 1
    rw [sdBlockMat_one, Matrix.mul_one, Matrix.mul_one, mul_one, mul_one] at h1
    dsimp [Rblk]; rw [h1]; simp only [dotProduct, mul_one]
  have hR_frob : matrixFrobNorm Rblk ≤ β * μ := by
    have hsq :
        matrixFrobNorm Rblk ^ 2 = rVec ⬝ᵥ rVec + matrixFrobNorm rMat ^ 2 + rτ ^ 2 + rθ ^ 2 := by
      dsimp [Rblk]; rw [matrixFrobNorm_sq_sdBlockMat]; ring
    rw [← Real.sqrt_sq (matrixFrobNorm_nonneg Rblk), hsq]
    exact (isInexactSdOssStep_iff.mp hstep).2.1
  have hN_pos : (0 : ℝ) < Nsd n (Fintype.card m) :=
    Nat.cast_pos.mpr (lt_of_lt_of_le (by norm_num) (two_le_Nsd n (Fintype.card m)))
  have hrt_pos : 0 < Real.sqrt (Nsd n (Fintype.card m)) := Real.sqrt_pos.mpr hN_pos
  have hcs : |rMat.trace + (∑ i : m, rVec i) + rτ + rθ| ≤
      (β / Real.sqrt (Nsd n (Fintype.card m))) * ((X * S).trace + y ⬝ᵥ u + τ * φ + θ * ρ) := by
    have h1 := (abs_trace_le_sqrt_card_mul_matrixFrobNorm Rblk).trans
      (mul_le_mul_of_nonneg_left hR_frob (Real.sqrt_nonneg _))
    rw [card_sdBlkIdx, hR_tr] at h1
    refine h1.trans_eq ?_
    calc Real.sqrt (Nsd n (Fintype.card m)) * (β * μ)
      _ = (β / Real.sqrt (Nsd n (Fintype.card m))) *
            (Real.sqrt (Nsd n (Fintype.card m)) * Real.sqrt (Nsd n (Fintype.card m)) * μ) := by
          field_simp [hrt_pos.ne']
      _ = (β / Real.sqrt (Nsd n (Fintype.card m))) * ((X * S).trace + y ⬝ᵥ u + τ * φ + θ * ρ) := by
          rw [Real.mul_self_sqrt hN_pos.le, hμ]
  rw [abs_le] at hcs
  set G := (X * S).trace + y ⬝ᵥ u + τ * φ + θ * ρ
  have hlo : (1 - (δ + β) / Real.sqrt (Nsd n (Fintype.card m))) * G =
      (1 - δ / Real.sqrt (Nsd n (Fintype.card m))) * G -
        (β / Real.sqrt (Nsd n (Fintype.card m))) * G := by ring
  have hhi : (1 - (δ - β) / Real.sqrt (Nsd n (Fintype.card m))) * G =
      (1 - δ / Real.sqrt (Nsd n (Fintype.card m))) * G +
        (β / Real.sqrt (Nsd n (Fintype.card m))) * G := by ring
  exact ⟨by linarith [hcs.1], by linarith [hcs.2]⟩

/-- Single-iteration transition predicate for Algorithm 4 (Self-Dual IF-QIPM) using repaired
centering `σ = 1 - δ / Real.sqrt (Nsd n |m|)` and repaired Step 5 update at index `k + 1`. -/
def IsSelfDualIfQipmStep {n : ℕ} {m : Type*} [Fintype m] [DecidableEq m]
    (A : m → Matrix (Fin n) (Fin n) ℝ) (b : m → ℝ) (C : Matrix (Fin n) (Fin n) ℝ)
    (γ δ β ε : ℝ) (yk yk1 : m → ℝ) (Xk Xk1 : Matrix (Fin n) (Fin n) ℝ) (τk τk1 θk θk1 : ℝ)
    (uk uk1 : m → ℝ) (Sk Sk1 : Matrix (Fin n) (Fin n) ℝ) (φk φk1 ρk ρk1 μk μk1 : ℝ) : Prop :=
  ((Nsd n (Fintype.card m) : ℝ) * μk ≤ ε →
    yk1 = yk ∧ Xk1 = Xk ∧ τk1 = τk ∧ θk1 = θk ∧ uk1 = uk ∧ Sk1 = Sk ∧ φk1 = φk ∧
      ρk1 = ρk ∧ μk1 = μk) ∧
  ((Nsd n (Fintype.card m) : ℝ) * μk > ε →
    ∃ (lam : SdIdx n m → ℝ) (Δy : m → ℝ) (ΔX : Matrix (Fin n) (Fin n) ℝ) (Δτ Δθ : ℝ)
      (Δu : m → ℝ) (ΔS : Matrix (Fin n) (Fin n) ℝ) (Δφ Δρ : ℝ)
      (rMat : Matrix (Fin n) (Fin n) ℝ) (rVec : m → ℝ) (rτ rθ : ℝ),
      IsInexactSdOssStep A b C (sdpNtScalingG Xk Sk) yk Xk τk θk uk Sk φk ρk
        (1 - δ / Real.sqrt (Nsd n (Fintype.card m))) μk β
        lam Δy ΔX Δτ Δθ Δu ΔS Δφ Δρ rMat rVec rτ rθ ∧
      yk1 = yk + Δy ∧ Xk1 = Xk + ΔX ∧ τk1 = τk + Δτ ∧ θk1 = θk + Δθ ∧
      uk1 = uk + Δu ∧ Sk1 = Sk + ΔS ∧ φk1 = φk + Δφ ∧ ρk1 = ρk + Δρ ∧
      (Xk1 * Sk1).trace + yk1 ⬝ᵥ uk1 + τk1 * φk1 + θk1 * ρk1 =
        (Nsd n (Fintype.card m) : ℝ) * μk1 ∧
      IsSelfDualFrobeniusNeighborhood A b C γ yk1 Xk1 τk1 θk1 uk1 Sk1 φk1 ρk1)

lemma isSelfDualIfQipmStep_def {n : ℕ} {m : Type*} [Fintype m] [DecidableEq m]
    (A : m → Matrix (Fin n) (Fin n) ℝ) (b : m → ℝ) (C : Matrix (Fin n) (Fin n) ℝ)
    (γ δ β ε : ℝ) (yk yk1 : m → ℝ) (Xk Xk1 : Matrix (Fin n) (Fin n) ℝ) (τk τk1 θk θk1 : ℝ)
    (uk uk1 : m → ℝ) (Sk Sk1 : Matrix (Fin n) (Fin n) ℝ) (φk φk1 ρk ρk1 μk μk1 : ℝ) :
    IsSelfDualIfQipmStep A b C γ δ β ε yk yk1 Xk Xk1 τk τk1 θk θk1
        uk uk1 Sk Sk1 φk φk1 ρk ρk1 μk μk1 =
      (((Nsd n (Fintype.card m) : ℝ) * μk ≤ ε →
        yk1 = yk ∧ Xk1 = Xk ∧ τk1 = τk ∧ θk1 = θk ∧ uk1 = uk ∧ Sk1 = Sk ∧ φk1 = φk ∧
          ρk1 = ρk ∧ μk1 = μk) ∧
      ((Nsd n (Fintype.card m) : ℝ) * μk > ε →
        ∃ (lam : SdIdx n m → ℝ) (Δy : m → ℝ) (ΔX : Matrix (Fin n) (Fin n) ℝ) (Δτ Δθ : ℝ)
          (Δu : m → ℝ) (ΔS : Matrix (Fin n) (Fin n) ℝ) (Δφ Δρ : ℝ)
          (rMat : Matrix (Fin n) (Fin n) ℝ) (rVec : m → ℝ) (rτ rθ : ℝ),
          IsInexactSdOssStep A b C (sdpNtScalingG Xk Sk) yk Xk τk θk uk Sk φk ρk
            (1 - δ / Real.sqrt (Nsd n (Fintype.card m))) μk β
            lam Δy ΔX Δτ Δθ Δu ΔS Δφ Δρ rMat rVec rτ rθ ∧
          yk1 = yk + Δy ∧ Xk1 = Xk + ΔX ∧ τk1 = τk + Δτ ∧ θk1 = θk + Δθ ∧
          uk1 = uk + Δu ∧ Sk1 = Sk + ΔS ∧ φk1 = φk + Δφ ∧ ρk1 = ρk + Δρ ∧
          (Xk1 * Sk1).trace + yk1 ⬝ᵥ uk1 + τk1 * φk1 + θk1 * ρk1 =
            (Nsd n (Fintype.card m) : ℝ) * μk1 ∧
          IsSelfDualFrobeniusNeighborhood A b C γ yk1 Xk1 τk1 θk1 uk1 Sk1 φk1 ρk1)) := by rfl

@[simp, grind =] lemma isSelfDualIfQipmStep_iff {n : ℕ} {m : Type*} [Fintype m] [DecidableEq m]
    {A : m → Matrix (Fin n) (Fin n) ℝ} {b : m → ℝ} {C : Matrix (Fin n) (Fin n) ℝ}
    {γ δ β ε : ℝ} {yk yk1 : m → ℝ} {Xk Xk1 : Matrix (Fin n) (Fin n) ℝ} {τk τk1 θk θk1 : ℝ}
    {uk uk1 : m → ℝ} {Sk Sk1 : Matrix (Fin n) (Fin n) ℝ} {φk φk1 ρk ρk1 μk μk1 : ℝ} :
    IsSelfDualIfQipmStep A b C γ δ β ε yk yk1 Xk Xk1 τk τk1 θk θk1
        uk uk1 Sk Sk1 φk φk1 ρk ρk1 μk μk1 ↔
      ((Nsd n (Fintype.card m) : ℝ) * μk ≤ ε →
        yk1 = yk ∧ Xk1 = Xk ∧ τk1 = τk ∧ θk1 = θk ∧ uk1 = uk ∧ Sk1 = Sk ∧ φk1 = φk ∧
          ρk1 = ρk ∧ μk1 = μk) ∧
      ((Nsd n (Fintype.card m) : ℝ) * μk > ε →
        ∃ (lam : SdIdx n m → ℝ) (Δy : m → ℝ) (ΔX : Matrix (Fin n) (Fin n) ℝ) (Δτ Δθ : ℝ)
          (Δu : m → ℝ) (ΔS : Matrix (Fin n) (Fin n) ℝ) (Δφ Δρ : ℝ)
          (rMat : Matrix (Fin n) (Fin n) ℝ) (rVec : m → ℝ) (rτ rθ : ℝ),
          IsInexactSdOssStep A b C (sdpNtScalingG Xk Sk) yk Xk τk θk uk Sk φk ρk
            (1 - δ / Real.sqrt (Nsd n (Fintype.card m))) μk β
            lam Δy ΔX Δτ Δθ Δu ΔS Δφ Δρ rMat rVec rτ rθ ∧
          yk1 = yk + Δy ∧ Xk1 = Xk + ΔX ∧ τk1 = τk + Δτ ∧ θk1 = θk + Δθ ∧
          uk1 = uk + Δu ∧ Sk1 = Sk + ΔS ∧ φk1 = φk + Δφ ∧ ρk1 = ρk + Δρ ∧
          (Xk1 * Sk1).trace + yk1 ⬝ᵥ uk1 + τk1 * φk1 + θk1 * ρk1 =
            (Nsd n (Fintype.card m) : ℝ) * μk1 ∧
          IsSelfDualFrobeniusNeighborhood A b C γ yk1 Xk1 τk1 θk1 uk1 Sk1 φk1 ρk1) := by rfl

/-- Trajectory predicate for repaired Algorithm 4 (Self-Dual IF-QIPM). -/
def IsSelfDualIfQipmRun {n : ℕ} {m : Type*} [Fintype m] [DecidableEq m]
    (A : m → Matrix (Fin n) (Fin n) ℝ) (b : m → ℝ) (C : Matrix (Fin n) (Fin n) ℝ) (γ δ β ε : ℝ)
    (y : ℕ → m → ℝ) (X : ℕ → Matrix (Fin n) (Fin n) ℝ) (τ θ : ℕ → ℝ)
    (u : ℕ → m → ℝ) (S : ℕ → Matrix (Fin n) (Fin n) ℝ) (φ ρ μ : ℕ → ℝ) : Prop :=
  0 < γ ∧ γ < 1 ∧ 0 < δ ∧ δ < 1 ∧ 0 ≤ β ∧ β < δ ∧ (∀ i, (A i).IsSymm) ∧ C.IsSymm ∧
  IsSelfDualFrobeniusNeighborhood A b C γ (y 0) (X 0) (τ 0) (θ 0) (u 0) (S 0) (φ 0) (ρ 0) ∧
  (X 0 * S 0).trace + y 0 ⬝ᵥ u 0 + τ 0 * φ 0 + θ 0 * ρ 0 = (Nsd n (Fintype.card m) : ℝ) * μ 0 ∧
  ∀ iter : ℕ, IsSelfDualIfQipmStep A b C γ δ β ε
    (y iter) (y (iter + 1)) (X iter) (X (iter + 1)) (τ iter) (τ (iter + 1))
    (θ iter) (θ (iter + 1)) (u iter) (u (iter + 1)) (S iter) (S (iter + 1))
    (φ iter) (φ (iter + 1)) (ρ iter) (ρ (iter + 1)) (μ iter) (μ (iter + 1))

lemma isSelfDualIfQipmRun_def {n : ℕ} {m : Type*} [Fintype m] [DecidableEq m]
    (A : m → Matrix (Fin n) (Fin n) ℝ) (b : m → ℝ) (C : Matrix (Fin n) (Fin n) ℝ) (γ δ β ε : ℝ)
    (y : ℕ → m → ℝ) (X : ℕ → Matrix (Fin n) (Fin n) ℝ) (τ θ : ℕ → ℝ)
    (u : ℕ → m → ℝ) (S : ℕ → Matrix (Fin n) (Fin n) ℝ) (φ ρ μ : ℕ → ℝ) :
    IsSelfDualIfQipmRun A b C γ δ β ε y X τ θ u S φ ρ μ =
      (0 < γ ∧ γ < 1 ∧ 0 < δ ∧ δ < 1 ∧ 0 ≤ β ∧ β < δ ∧ (∀ i, (A i).IsSymm) ∧ C.IsSymm ∧
      IsSelfDualFrobeniusNeighborhood A b C γ (y 0) (X 0) (τ 0) (θ 0) (u 0) (S 0) (φ 0) (ρ 0) ∧
      (X 0 * S 0).trace + y 0 ⬝ᵥ u 0 + τ 0 * φ 0 + θ 0 * ρ 0 =
        (Nsd n (Fintype.card m) : ℝ) * μ 0 ∧
      ∀ iter : ℕ, IsSelfDualIfQipmStep A b C γ δ β ε
        (y iter) (y (iter + 1)) (X iter) (X (iter + 1)) (τ iter) (τ (iter + 1))
        (θ iter) (θ (iter + 1)) (u iter) (u (iter + 1)) (S iter) (S (iter + 1))
        (φ iter) (φ (iter + 1)) (ρ iter) (ρ (iter + 1)) (μ iter) (μ (iter + 1))) := by rfl

@[simp, grind =] lemma isSelfDualIfQipmRun_iff {n : ℕ} {m : Type*} [Fintype m] [DecidableEq m]
    {A : m → Matrix (Fin n) (Fin n) ℝ} {b : m → ℝ} {C : Matrix (Fin n) (Fin n) ℝ}
    {γ δ β ε : ℝ} {y : ℕ → m → ℝ} {X : ℕ → Matrix (Fin n) (Fin n) ℝ} {τ θ : ℕ → ℝ}
    {u : ℕ → m → ℝ} {S : ℕ → Matrix (Fin n) (Fin n) ℝ} {φ ρ μ : ℕ → ℝ} :
    IsSelfDualIfQipmRun A b C γ δ β ε y X τ θ u S φ ρ μ ↔
      0 < γ ∧ γ < 1 ∧ 0 < δ ∧ δ < 1 ∧ 0 ≤ β ∧ β < δ ∧ (∀ i, (A i).IsSymm) ∧ C.IsSymm ∧
      IsSelfDualFrobeniusNeighborhood A b C γ (y 0) (X 0) (τ 0) (θ 0) (u 0) (S 0) (φ 0) (ρ 0) ∧
      (X 0 * S 0).trace + y 0 ⬝ᵥ u 0 + τ 0 * φ 0 + θ 0 * ρ 0 =
        (Nsd n (Fintype.card m) : ℝ) * μ 0 ∧
      ∀ iter : ℕ, IsSelfDualIfQipmStep A b C γ δ β ε
        (y iter) (y (iter + 1)) (X iter) (X (iter + 1)) (τ iter) (τ (iter + 1))
        (θ iter) (θ (iter + 1)) (u iter) (u (iter + 1)) (S iter) (S (iter + 1))
        (φ iter) (φ (iter + 1)) (ρ iter) (ρ (iter + 1)) (μ iter) (μ (iter + 1)) := by rfl

/-- Literal centering parameter $\sigma = 1 - \delta / \sqrt{n}$ from Algorithm 4
(`sn-article.tex`, line 1088). -/
noncomputable def sdIfQipmLiteralSigma (n : ℕ) (δ : ℝ) : ℝ := 1 - δ / Real.sqrt n

lemma sdIfQipmLiteralSigma_def (n : ℕ) (δ : ℝ) :
    sdIfQipmLiteralSigma n δ = 1 - δ / Real.sqrt n := by rfl

end SelfDualAlg4

end Papers.arxiv_2312_11253
