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

public import Papers.arxiv_2312_11253.SelfDualFormulation

/-!
# Self-Dual Orthogonal Subspaces System and Lemma 3 Framework

Formalizes the skew-symmetric self-dual constraint operator, nullspace basis factorization,
symmetrized self-dual Newton system, Lemma 3 Part 1 (equivalence), Lemma 3 Part 3 (orthogonality),
and the abstract homogeneous uniqueness criterion for Lemma 3 Part 2 (`sn-article.tex`, Section 5.3,
lines 998–1083) of Mohammadisiahroudi, Augustino, Sampourmahani, and Terlaky (`arXiv:2312.11253`),
*Quantum Computing Inspired Iterative Refinement for Semidefinite Optimization*, under standard Lean
axioms.

## Main declarations

- **Self-dual OSS block operators**: `SdIdx`, `sdVec`, `sdBlockDiag`, `sdSkewMatrix`,
  `isSkew_sdSkewMatrix`, `sdBlockP`, `sdNullBasisV`, `sdBlockP_mul_sdNullBasisV`, `sdBlockD`,
  `sdBlockRhs`, `sdOssMatrix`.
- **Self-dual Newton systems and OSS equivalence**: `IsSymmSdNewtonStep`,
  `IsHomogSdNewtonStep`, `IsSdOssSolution`, `isSymmSdNewtonStep_affine_preserve`,
  `isSymmSdNewtonStep_of_isSdOssSolution`, `isSdOssSolution_of_isSymmSdNewtonStep`,
  `isSdOssSolution_iff_isSymmSdNewtonStep`.
- **Orthogonality and abstract uniqueness**: `sdOss_orthogonality`,
  `sdOssMatrix_injective_of_homog`, `existsUnique_sdOssSolution_of_homog`,
  `sd_homog_trace_nonneg`, `sd_homog_unpack_symm`, `sd_homog_finish`.

## Source correspondence

`sn-article.tex`, Section 5.3 (lines 998–1083):
- `\label{eq: newton system of self-dual}`,
  `\label{eq: OSS of self-dual}` (lines 1000–1068): repaired signs on `\overline{C}`, `svec` RHS
  `\mathcal{R}`, and `\mathcal{A}_s` nullspace basis `\mathcal{V}`.
- `\label{lemma: oss for self-dual}` (lines 1074–1083): Lemma 3 Parts 1 and 3 and abstract Part 2
  uniqueness (concrete scaling uniqueness and errata witnesses reside in `SelfDualEmbedding`).
-/

public section

namespace Papers.arxiv_2312_11253

open Matrix

/-! ### 1. Self-Dual OSS Block Vectors and Matrices -/

section SelfDualOssBlocks

/-- Unified index type `m ⊕ UpperTriIdx n ⊕ Fin 2` for one half of the self-dual Newton
variables: dual slacks `(Δu, svec ΔS, Δφ, Δρ)` on the left and `(Δy, svec ΔX, Δτ, Δθ)` on the
right. -/
abbrev SdIdx (n : ℕ) (m : Type*) : Type _ := m ⊕ UpperTriIdx n ⊕ Fin 2

/-- Pack `(v_m, v_s, a, b)` into `SdIdx n m → ℝ`. -/
def sdVec {n : ℕ} {m : Type*} (v_m : m → ℝ) (v_s : UpperTriIdx n → ℝ) (a b : ℝ) :
    SdIdx n m → ℝ :=
  Sum.elim v_m (Sum.elim v_s fun k ↦ if k = 0 then a else b)

lemma sdVec_def {n : ℕ} {m : Type*} (v_m : m → ℝ) (v_s : UpperTriIdx n → ℝ) (a b : ℝ) :
    sdVec v_m v_s a b = Sum.elim v_m (Sum.elim v_s fun k ↦ if k = 0 then a else b) := by rfl

@[simp, grind =] lemma sdVec_inl {n : ℕ} {m : Type*} (v_m : m → ℝ) (v_s : UpperTriIdx n → ℝ)
    (a b : ℝ) (i : m) : sdVec v_m v_s a b (Sum.inl i) = v_m i := by rfl

@[simp, grind =] lemma sdVec_inr_inl {n : ℕ} {m : Type*} (v_m : m → ℝ) (v_s : UpperTriIdx n → ℝ)
    (a b : ℝ) (u : UpperTriIdx n) : sdVec v_m v_s a b (Sum.inr (Sum.inl u)) = v_s u := by rfl

@[simp, grind =] lemma sdVec_inr_inr_zero {n : ℕ} {m : Type*} (v_m : m → ℝ)
    (v_s : UpperTriIdx n → ℝ) (a b : ℝ) :
    sdVec v_m v_s a b (Sum.inr (Sum.inr 0)) = a := by rfl

@[simp, grind =] lemma sdVec_inr_inr_one {n : ℕ} {m : Type*} (v_m : m → ℝ)
    (v_s : UpperTriIdx n → ℝ) (a b : ℝ) :
    sdVec v_m v_s a b (Sum.inr (Sum.inr 1)) = b := by rfl

lemma dotProduct_sdVec {n : ℕ} {m : Type*} [Fintype m]
    (v₁ v₂ : m → ℝ) (s₁ s₂ : UpperTriIdx n → ℝ) (a₁ b₁ a₂ b₂ : ℝ) :
    sdVec v₁ s₁ a₁ b₁ ⬝ᵥ sdVec v₂ s₂ a₂ b₂ = v₁ ⬝ᵥ v₂ + s₁ ⬝ᵥ s₂ + a₁ * a₂ + b₁ * b₂ := by
  simp only [dotProduct, Fintype.sum_sum_type, Fin.sum_univ_two, sdVec_inl, sdVec_inr_inl,
    sdVec_inr_inr_zero, sdVec_inr_inr_one]
  ring

/-- Block-diagonal matrix on `SdIdx n m` with blocks `(B₁, B₂, c₁, c₂)`. -/
def sdBlockDiag {n : ℕ} {m : Type*} (B₁ : Matrix m m ℝ)
    (B₂ : Matrix (UpperTriIdx n) (UpperTriIdx n) ℝ) (c₁ c₂ : ℝ) :
    Matrix (SdIdx n m) (SdIdx n m) ℝ :=
  Matrix.of fun r c ↦ match r, c with
  | Sum.inl i, Sum.inl j => B₁ i j
  | Sum.inr (Sum.inl u), Sum.inr (Sum.inl v) => B₂ u v
  | Sum.inr (Sum.inr k), Sum.inr (Sum.inr l) =>
      if k = 0 ∧ l = 0 then c₁ else if k = 1 ∧ l = 1 then c₂ else 0
  | _, _ => 0

lemma sdBlockDiag_def {n : ℕ} {m : Type*} (B₁ : Matrix m m ℝ)
    (B₂ : Matrix (UpperTriIdx n) (UpperTriIdx n) ℝ) (c₁ c₂ : ℝ) :
    sdBlockDiag B₁ B₂ c₁ c₂ = Matrix.of fun r c ↦ match r, c with
      | Sum.inl i, Sum.inl j => B₁ i j
      | Sum.inr (Sum.inl u), Sum.inr (Sum.inl v) => B₂ u v
      | Sum.inr (Sum.inr k), Sum.inr (Sum.inr l) =>
          if k = 0 ∧ l = 0 then c₁ else if k = 1 ∧ l = 1 then c₂ else 0
      | _, _ => 0 := by rfl

lemma sdBlockDiag_mulVec_sdVec {n : ℕ} {m : Type*} [Fintype m]
    (B₁ : Matrix m m ℝ) (B₂ : Matrix (UpperTriIdx n) (UpperTriIdx n) ℝ) (c₁ c₂ : ℝ)
    (v₁ : m → ℝ) (v₂ : UpperTriIdx n → ℝ) (a₁ a₂ : ℝ) :
    sdBlockDiag B₁ B₂ c₁ c₂ *ᵥ sdVec v₁ v₂ a₁ a₂ =
      sdVec (B₁ *ᵥ v₁) (B₂ *ᵥ v₂) (c₁ * a₁) (c₂ * a₂) := by
  ext r; rcases r with i | u | k
  · simp [sdBlockDiag, mulVec, dotProduct]
  · simp [sdBlockDiag, mulVec, dotProduct]
  · fin_cases k <;> simp [sdBlockDiag, mulVec, dotProduct]

/-- Skew-symmetric self-dual constraint matrix `M_SD` (`sn-article.tex`, lines 977–980 &
1003–1006, with repaired signs on `\overline{C}` and `\bar{o}`). -/
noncomputable def sdSkewMatrix {n : ℕ} {m : Type*} [Fintype m]
    (A : m → Matrix (Fin n) (Fin n) ℝ) (b : m → ℝ) (C : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (SdIdx n m) (SdIdx n m) ℝ :=
  Matrix.of fun r c ↦ match r, c with
  | Sum.inl i, Sum.inr (Sum.inl u) => sdoConstraintMatrix A i u
  | Sum.inl i, Sum.inr (Sum.inr l) => if l = 0 then -b i else sdBBar A b i
  | Sum.inr (Sum.inl u), Sum.inl i => -sdoConstraintMatrix A i u
  | Sum.inr (Sum.inl u), Sum.inr (Sum.inr l) =>
      if l = 0 then C.svec u else -(sdCBar A C).svec u
  | Sum.inr (Sum.inr k), Sum.inl i => if k = 0 then b i else -sdBBar A b i
  | Sum.inr (Sum.inr k), Sum.inr (Sum.inl u) =>
      if k = 0 then -C.svec u else (sdCBar A C).svec u
  | Sum.inr (Sum.inr k), Sum.inr (Sum.inr l) =>
      if k = 0 ∧ l = 1 then sdOBar b C
      else if k = 1 ∧ l = 0 then -sdOBar b C
      else 0
  | _, _ => 0

lemma sdSkewMatrix_def {n : ℕ} {m : Type*} [Fintype m]
    (A : m → Matrix (Fin n) (Fin n) ℝ) (b : m → ℝ) (C : Matrix (Fin n) (Fin n) ℝ) :
    sdSkewMatrix A b C = Matrix.of fun r c ↦ match r, c with
      | Sum.inl i, Sum.inr (Sum.inl u) => sdoConstraintMatrix A i u
      | Sum.inl i, Sum.inr (Sum.inr l) => if l = 0 then -b i else sdBBar A b i
      | Sum.inr (Sum.inl u), Sum.inl i => -sdoConstraintMatrix A i u
      | Sum.inr (Sum.inl u), Sum.inr (Sum.inr l) =>
          if l = 0 then C.svec u else -(sdCBar A C).svec u
      | Sum.inr (Sum.inr k), Sum.inl i => if k = 0 then b i else -sdBBar A b i
      | Sum.inr (Sum.inr k), Sum.inr (Sum.inl u) =>
          if k = 0 then -C.svec u else (sdCBar A C).svec u
      | Sum.inr (Sum.inr k), Sum.inr (Sum.inr l) =>
          if k = 0 ∧ l = 1 then sdOBar b C
          else if k = 1 ∧ l = 0 then -sdOBar b C
          else 0
      | _, _ => 0 := by rfl

/-- `sdSkewMatrix A b C` is skew-symmetric: `M_SDᵀ = -M_SD`. -/
theorem isSkew_sdSkewMatrix {n : ℕ} {m : Type*} [Fintype m]
    (A : m → Matrix (Fin n) (Fin n) ℝ) (b : m → ℝ) (C : Matrix (Fin n) (Fin n) ℝ) :
    (sdSkewMatrix A b C)ᵀ = -sdSkewMatrix A b C := by
  ext r c
  rcases r with i | u | k <;> rcases c with j | v | l
  · simp [sdSkewMatrix]
  · simp [sdSkewMatrix]
  · fin_cases l <;> simp [sdSkewMatrix]
  · simp [sdSkewMatrix]
  · simp [sdSkewMatrix]
  · fin_cases l <;> simp [sdSkewMatrix]
  · fin_cases k <;> simp [sdSkewMatrix]
  · fin_cases k <;> simp [sdSkewMatrix]
  · fin_cases k <;> fin_cases l <;> simp [sdSkewMatrix]

lemma sdSkewMatrix_mulVec_sdVec {n : ℕ} {m : Type*} [Fintype m]
    {A : m → Matrix (Fin n) (Fin n) ℝ} {b : m → ℝ} {C ΔX : Matrix (Fin n) (Fin n) ℝ}
    (hA : ∀ i, (A i).IsSymm) (hC : C.IsSymm) (hΔX : ΔX.IsSymm) (Δy : m → ℝ) (Δτ Δθ : ℝ) :
    sdSkewMatrix A b C *ᵥ sdVec Δy ΔX.svec Δτ Δθ =
      sdVec (fun i ↦ (A i * ΔX).trace - b i * Δτ + sdBBar A b i * Δθ)
        (-(∑ j : m, Δy j • A j) + Δτ • C - Δθ • sdCBar A C).svec
        (b ⬝ᵥ Δy - (C * ΔX).trace + sdOBar b C * Δθ)
        (-(sdBBar A b ⬝ᵥ Δy) + (sdCBar A C * ΔX).trace - sdOBar b C * Δτ) := by
  have h10 : ((1 : Fin 2) = 0) ↔ False := by decide
  ext r; rcases r with i | u | k
  · simp only [sdSkewMatrix, mulVec, dotProduct, Fintype.sum_sum_type, Fin.sum_univ_two, of_apply,
      sdVec_inl, sdVec_inr_inl, sdVec_inr_inr_zero, sdVec_inr_inr_one, zero_mul,
      Finset.sum_const_zero, zero_add]
    have hAX : ∑ u : UpperTriIdx n, sdoConstraintMatrix A i u * ΔX.svec u = (A i * ΔX).trace := by
      rw [← dotProduct_svec_eq_trace_mul (hA i) hΔX, dotProduct]
      simp only [sdoConstraintMatrix_apply]
    rw [hAX]
    simp only [Fin.isValue, ite_true, h10, ite_false]
    ring
  · simp only [sdSkewMatrix, mulVec, dotProduct, Fintype.sum_sum_type, Fin.sum_univ_two, of_apply,
      sdVec_inl, sdVec_inr_inl, sdVec_inr_inr_zero, sdVec_inr_inr_one, zero_mul,
      Finset.sum_const_zero, svec_sub, svec_add, svec_neg, svec_smul, svec_sum, Pi.sub_apply,
      Pi.add_apply, Pi.neg_apply, Pi.smul_apply, Finset.sum_apply, smul_eq_mul, neg_mul,
      sdoConstraintMatrix_apply, Fin.isValue, ite_true, h10, ite_false, Finset.sum_neg_distrib]
    simp only [mul_comm _ (Δy _)]; ring
  · have h01 : ((0 : Fin 2) = 1) ↔ False := by decide
    rcases (by fin_cases k <;> simp : k = 0 ∨ k = 1) with rfl | rfl
    · simp only [sdSkewMatrix, mulVec, dotProduct, Fintype.sum_sum_type, Fin.sum_univ_two,
        of_apply, sdVec_inl, sdVec_inr_inl, sdVec_inr_inr_zero, sdVec_inr_inr_one, Fin.isValue,
        ite_true, h01, and_false, false_and, ite_false, zero_mul, zero_add, neg_mul,
        Finset.sum_neg_distrib, and_self]
      have hCX : ∑ u : UpperTriIdx n, C.svec u * ΔX.svec u = (C * ΔX).trace :=
        dotProduct_svec_eq_trace_mul hC hΔX
      rw [hCX]; ring
    · simp only [sdSkewMatrix, mulVec, dotProduct, Fintype.sum_sum_type, Fin.sum_univ_two,
        of_apply, sdVec_inl, sdVec_inr_inl, sdVec_inr_inr_zero, sdVec_inr_inr_one, Fin.isValue,
        h10, ite_false, ite_true, false_and, and_false, zero_mul, add_zero, neg_mul,
        Finset.sum_neg_distrib, and_self]
      have hCbX : ∑ u : UpperTriIdx n, (sdCBar A C).svec u * ΔX.svec u =
          (sdCBar A C * ΔX).trace :=
        dotProduct_svec_eq_trace_mul (isSymm_sdCBar hA hC) hΔX
      rw [hCbX]; ring

/-- Self-dual primal–dual constraint matrix `\mathcal{P} = [ I \; {-M_{\mathrm{SD}}} ]`
(`sn-article.tex`, lines 1020–1024 with repaired `\overline{C}` sign). -/
noncomputable def sdBlockP {n : ℕ} {m : Type*} [Fintype m] [DecidableEq m]
    (A : m → Matrix (Fin n) (Fin n) ℝ) (b : m → ℝ) (C : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (SdIdx n m) (SdIdx n m ⊕ SdIdx n m) ℝ :=
  Matrix.fromCols (1 : Matrix (SdIdx n m) (SdIdx n m) ℝ) (-sdSkewMatrix A b C)

lemma sdBlockP_def {n : ℕ} {m : Type*} [Fintype m] [DecidableEq m]
    (A : m → Matrix (Fin n) (Fin n) ℝ) (b : m → ℝ) (C : Matrix (Fin n) (Fin n) ℝ) :
    sdBlockP A b C =
      Matrix.fromCols (1 : Matrix (SdIdx n m) (SdIdx n m) ℝ) (-sdSkewMatrix A b C) := by rfl

/-- Nullspace basis matrix `\mathcal{V} = [ -M_{\mathrm{SD}} ; -I ]` (`sn-article.tex`,
lines 1049–1058 with `\mathcal{A}_s` and repaired `\overline{C}` sign). -/
noncomputable def sdNullBasisV {n : ℕ} {m : Type*} [Fintype m] [DecidableEq m]
    (A : m → Matrix (Fin n) (Fin n) ℝ) (b : m → ℝ) (C : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (SdIdx n m ⊕ SdIdx n m) (SdIdx n m) ℝ :=
  Matrix.fromRows (-sdSkewMatrix A b C) (-(1 : Matrix (SdIdx n m) (SdIdx n m) ℝ))

lemma sdNullBasisV_def {n : ℕ} {m : Type*} [Fintype m] [DecidableEq m]
    (A : m → Matrix (Fin n) (Fin n) ℝ) (b : m → ℝ) (C : Matrix (Fin n) (Fin n) ℝ) :
    sdNullBasisV A b C =
      Matrix.fromRows (-sdSkewMatrix A b C) (-(1 : Matrix (SdIdx n m) (SdIdx n m) ℝ)) := by rfl

/-- Exact nullspace identity `\mathcal{P} \mathcal{V} = 0`. -/
theorem sdBlockP_mul_sdNullBasisV {n : ℕ} {m : Type*} [Fintype m] [DecidableEq m]
    (A : m → Matrix (Fin n) (Fin n) ℝ) (b : m → ℝ) (C : Matrix (Fin n) (Fin n) ℝ) :
    sdBlockP A b C * sdNullBasisV A b C = 0 := by
  rw [sdBlockP_def, sdNullBasisV_def, fromCols_mul_fromRows]
  simp

/-- Self-dual scaling matrix `\mathcal{D}` (`sn-article.tex`, lines 1026–1031). -/
noncomputable def sdBlockD {n : ℕ} {m : Type*} [DecidableEq m]
    (P : Matrix (Fin n) (Fin n) ℝ) (y : m → ℝ) (X : Matrix (Fin n) (Fin n) ℝ) (τ θ : ℝ)
    (u : m → ℝ) (S : Matrix (Fin n) (Fin n) ℝ) (φ ρ : ℝ) :
    Matrix (SdIdx n m) (SdIdx n m ⊕ SdIdx n m) ℝ :=
  Matrix.fromCols (sdBlockDiag (diagonal y) (ossMatrixF P X) τ θ)
    (sdBlockDiag (diagonal u) (ossMatrixE P S) φ ρ)

lemma sdBlockD_def {n : ℕ} {m : Type*} [DecidableEq m]
    (P : Matrix (Fin n) (Fin n) ℝ) (y : m → ℝ) (X : Matrix (Fin n) (Fin n) ℝ) (τ θ : ℝ)
    (u : m → ℝ) (S : Matrix (Fin n) (Fin n) ℝ) (φ ρ : ℝ) :
    sdBlockD P y X τ θ u S φ ρ =
      Matrix.fromCols (sdBlockDiag (diagonal y) (ossMatrixF P X) τ θ)
        (sdBlockDiag (diagonal u) (ossMatrixE P S) φ ρ) := by rfl

/-- Repaired self-dual complementarity right-hand side `\mathcal{R}` (`sn-article.tex`,
lines 1032–1037 with `\mathbf{svec}(\sigma \mu I - H_P(X S))`). -/
noncomputable def sdBlockRhs {n : ℕ} {m : Type*}
    (P : Matrix (Fin n) (Fin n) ℝ) (y : m → ℝ) (X : Matrix (Fin n) (Fin n) ℝ) (τ θ : ℝ)
    (u : m → ℝ) (S : Matrix (Fin n) (Fin n) ℝ) (φ ρ σ μ : ℝ) : SdIdx n m → ℝ :=
  sdVec (fun i ↦ σ * μ - y i * u i) (ossRhs P X S σ μ).svec (σ * μ - τ * φ) (σ * μ - θ * ρ)

lemma sdBlockRhs_def {n : ℕ} {m : Type*}
    (P : Matrix (Fin n) (Fin n) ℝ) (y : m → ℝ) (X : Matrix (Fin n) (Fin n) ℝ) (τ θ : ℝ)
    (u : m → ℝ) (S : Matrix (Fin n) (Fin n) ℝ) (φ ρ σ μ : ℝ) :
    sdBlockRhs P y X τ θ u S φ ρ σ μ =
      sdVec (fun i ↦ σ * μ - y i * u i) (ossRhs P X S σ μ).svec
        (σ * μ - τ * φ) (σ * μ - θ * ρ) := by rfl

@[simp, grind =] lemma sdBlockRhs_inl {n : ℕ} {m : Type*}
    (P : Matrix (Fin n) (Fin n) ℝ) (y : m → ℝ) (X : Matrix (Fin n) (Fin n) ℝ) (τ θ : ℝ)
    (u : m → ℝ) (S : Matrix (Fin n) (Fin n) ℝ) (φ ρ σ μ : ℝ) (i : m) :
    sdBlockRhs P y X τ θ u S φ ρ σ μ (Sum.inl i) = σ * μ - y i * u i := by rfl

@[simp, grind =] lemma sdBlockRhs_inr_inl {n : ℕ} {m : Type*}
    (P : Matrix (Fin n) (Fin n) ℝ) (y : m → ℝ) (X : Matrix (Fin n) (Fin n) ℝ) (τ θ : ℝ)
    (u : m → ℝ) (S : Matrix (Fin n) (Fin n) ℝ) (φ ρ σ μ : ℝ) (idx : UpperTriIdx n) :
    sdBlockRhs P y X τ θ u S φ ρ σ μ (Sum.inr (Sum.inl idx)) =
      (ossRhs P X S σ μ).svec idx := by rfl

@[simp, grind =] lemma sdBlockRhs_inr_inr_zero {n : ℕ} {m : Type*}
    (P : Matrix (Fin n) (Fin n) ℝ) (y : m → ℝ) (X : Matrix (Fin n) (Fin n) ℝ) (τ θ : ℝ)
    (u : m → ℝ) (S : Matrix (Fin n) (Fin n) ℝ) (φ ρ σ μ : ℝ) :
    sdBlockRhs P y X τ θ u S φ ρ σ μ (Sum.inr (Sum.inr 0)) = σ * μ - τ * φ := by rfl

@[simp, grind =] lemma sdBlockRhs_inr_inr_one {n : ℕ} {m : Type*}
    (P : Matrix (Fin n) (Fin n) ℝ) (y : m → ℝ) (X : Matrix (Fin n) (Fin n) ℝ) (τ θ : ℝ)
    (u : m → ℝ) (S : Matrix (Fin n) (Fin n) ℝ) (φ ρ σ μ : ℝ) :
    sdBlockRhs P y X τ θ u S φ ρ σ μ (Sum.inr (Sum.inr 1)) = σ * μ - θ * ρ := by rfl

/-- Square self-dual OSS coefficient matrix `\mathcal{D} \mathcal{V}` (`sn-article.tex`,
line 1065). -/
noncomputable def sdOssMatrix {n : ℕ} {m : Type*} [Fintype m] [DecidableEq m]
    (A : m → Matrix (Fin n) (Fin n) ℝ) (b : m → ℝ) (C P : Matrix (Fin n) (Fin n) ℝ)
    (y : m → ℝ) (X : Matrix (Fin n) (Fin n) ℝ) (τ θ : ℝ)
    (u : m → ℝ) (S : Matrix (Fin n) (Fin n) ℝ) (φ ρ : ℝ) :
    Matrix (SdIdx n m) (SdIdx n m) ℝ :=
  sdBlockD P y X τ θ u S φ ρ * sdNullBasisV A b C

lemma sdOssMatrix_def {n : ℕ} {m : Type*} [Fintype m] [DecidableEq m]
    (A : m → Matrix (Fin n) (Fin n) ℝ) (b : m → ℝ) (C P : Matrix (Fin n) (Fin n) ℝ)
    (y : m → ℝ) (X : Matrix (Fin n) (Fin n) ℝ) (τ θ : ℝ)
    (u : m → ℝ) (S : Matrix (Fin n) (Fin n) ℝ) (φ ρ : ℝ) :
    sdOssMatrix A b C P y X τ θ u S φ ρ =
      sdBlockD P y X τ θ u S φ ρ * sdNullBasisV A b C := by rfl

end SelfDualOssBlocks

/-! ### 2. Self-Dual Newton System, Equivalence, and Abstract Uniqueness -/

section SelfDualLemma3Core

/-- Repaired symmetrized self-dual Newton system (`sn-article.tex`, lines 1000–1013 with fixed
signs on `\overline{C}`). -/
def IsSymmSdNewtonStep {n : ℕ} {m : Type*} [Fintype m]
    (A : m → Matrix (Fin n) (Fin n) ℝ) (b : m → ℝ) (C P : Matrix (Fin n) (Fin n) ℝ)
    (y : m → ℝ) (X : Matrix (Fin n) (Fin n) ℝ) (τ θ : ℝ)
    (u : m → ℝ) (S : Matrix (Fin n) (Fin n) ℝ) (φ ρ σ μ : ℝ)
    (Δy : m → ℝ) (ΔX : Matrix (Fin n) (Fin n) ℝ) (Δτ Δθ : ℝ)
    (Δu : m → ℝ) (ΔS : Matrix (Fin n) (Fin n) ℝ) (Δφ Δρ : ℝ) : Prop :=
  ΔX.IsSymm ∧
  (∀ i : m, (A i * ΔX).trace - b i * Δτ + sdBBar A b i * Δθ - Δu i = 0) ∧
  -(∑ j : m, Δy j • A j) + Δτ • C - Δθ • sdCBar A C - ΔS = 0 ∧
  b ⬝ᵥ Δy - (C * ΔX).trace + sdOBar b C * Δθ - Δφ = 0 ∧
  -(sdBBar A b ⬝ᵥ Δy) + (sdCBar A C * ΔX).trace - sdOBar b C * Δτ - Δρ = 0 ∧
  zhangTransform P (X * ΔS + ΔX * S) =
    (σ * μ) • (1 : Matrix (Fin n) (Fin n) ℝ) - zhangTransform P (X * S) ∧
  (∀ i : m, y i * Δu i + u i * Δy i = σ * μ - y i * u i) ∧
  τ * Δφ + φ * Δτ = σ * μ - τ * φ ∧
  θ * Δρ + ρ * Δθ = σ * μ - θ * ρ

lemma isSymmSdNewtonStep_def {n : ℕ} {m : Type*} [Fintype m]
    (A : m → Matrix (Fin n) (Fin n) ℝ) (b : m → ℝ) (C P : Matrix (Fin n) (Fin n) ℝ)
    (y : m → ℝ) (X : Matrix (Fin n) (Fin n) ℝ) (τ θ : ℝ)
    (u : m → ℝ) (S : Matrix (Fin n) (Fin n) ℝ) (φ ρ σ μ : ℝ)
    (Δy : m → ℝ) (ΔX : Matrix (Fin n) (Fin n) ℝ) (Δτ Δθ : ℝ)
    (Δu : m → ℝ) (ΔS : Matrix (Fin n) (Fin n) ℝ) (Δφ Δρ : ℝ) :
    IsSymmSdNewtonStep A b C P y X τ θ u S φ ρ σ μ Δy ΔX Δτ Δθ Δu ΔS Δφ Δρ =
      (ΔX.IsSymm ∧
      (∀ i : m, (A i * ΔX).trace - b i * Δτ + sdBBar A b i * Δθ - Δu i = 0) ∧
      -(∑ j : m, Δy j • A j) + Δτ • C - Δθ • sdCBar A C - ΔS = 0 ∧
      b ⬝ᵥ Δy - (C * ΔX).trace + sdOBar b C * Δθ - Δφ = 0 ∧
      -(sdBBar A b ⬝ᵥ Δy) + (sdCBar A C * ΔX).trace - sdOBar b C * Δτ - Δρ = 0 ∧
      zhangTransform P (X * ΔS + ΔX * S) =
        (σ * μ) • (1 : Matrix (Fin n) (Fin n) ℝ) - zhangTransform P (X * S) ∧
      (∀ i : m, y i * Δu i + u i * Δy i = σ * μ - y i * u i) ∧
      τ * Δφ + φ * Δτ = σ * μ - τ * φ ∧
      θ * Δρ + ρ * Δθ = σ * μ - θ * ρ) := by rfl

@[simp, grind =] lemma isSymmSdNewtonStep_iff {n : ℕ} {m : Type*} [Fintype m]
    {A : m → Matrix (Fin n) (Fin n) ℝ} {b : m → ℝ} {C P : Matrix (Fin n) (Fin n) ℝ}
    {y : m → ℝ} {X : Matrix (Fin n) (Fin n) ℝ} {τ θ : ℝ}
    {u : m → ℝ} {S : Matrix (Fin n) (Fin n) ℝ} {φ ρ σ μ : ℝ}
    {Δy : m → ℝ} {ΔX : Matrix (Fin n) (Fin n) ℝ} {Δτ Δθ : ℝ}
    {Δu : m → ℝ} {ΔS : Matrix (Fin n) (Fin n) ℝ} {Δφ Δρ : ℝ} :
    IsSymmSdNewtonStep A b C P y X τ θ u S φ ρ σ μ Δy ΔX Δτ Δθ Δu ΔS Δφ Δρ ↔
      ΔX.IsSymm ∧
      (∀ i : m, (A i * ΔX).trace - b i * Δτ + sdBBar A b i * Δθ - Δu i = 0) ∧
      -(∑ j : m, Δy j • A j) + Δτ • C - Δθ • sdCBar A C - ΔS = 0 ∧
      b ⬝ᵥ Δy - (C * ΔX).trace + sdOBar b C * Δθ - Δφ = 0 ∧
      -(sdBBar A b ⬝ᵥ Δy) + (sdCBar A C * ΔX).trace - sdOBar b C * Δτ - Δρ = 0 ∧
      zhangTransform P (X * ΔS + ΔX * S) =
        (σ * μ) • (1 : Matrix (Fin n) (Fin n) ℝ) - zhangTransform P (X * S) ∧
      (∀ i : m, y i * Δu i + u i * Δy i = σ * μ - y i * u i) ∧
      τ * Δφ + φ * Δτ = σ * μ - τ * φ ∧
      θ * Δρ + ρ * Δθ = σ * μ - θ * ρ := by rfl

/-- Homogeneous symmetrized self-dual Newton system (`\mathcal{D} \Delta\mathcal{X} = 0`). -/
def IsHomogSdNewtonStep {n : ℕ} {m : Type*} [Fintype m]
    (A : m → Matrix (Fin n) (Fin n) ℝ) (b : m → ℝ) (C P : Matrix (Fin n) (Fin n) ℝ)
    (y : m → ℝ) (X : Matrix (Fin n) (Fin n) ℝ) (τ θ : ℝ)
    (u : m → ℝ) (S : Matrix (Fin n) (Fin n) ℝ) (φ ρ : ℝ)
    (Δy : m → ℝ) (ΔX : Matrix (Fin n) (Fin n) ℝ) (Δτ Δθ : ℝ)
    (Δu : m → ℝ) (ΔS : Matrix (Fin n) (Fin n) ℝ) (Δφ Δρ : ℝ) : Prop :=
  ΔX.IsSymm ∧
  (∀ i : m, (A i * ΔX).trace - b i * Δτ + sdBBar A b i * Δθ - Δu i = 0) ∧
  -(∑ j : m, Δy j • A j) + Δτ • C - Δθ • sdCBar A C - ΔS = 0 ∧
  b ⬝ᵥ Δy - (C * ΔX).trace + sdOBar b C * Δθ - Δφ = 0 ∧
  -(sdBBar A b ⬝ᵥ Δy) + (sdCBar A C * ΔX).trace - sdOBar b C * Δτ - Δρ = 0 ∧
  zhangTransform P (X * ΔS + ΔX * S) = 0 ∧
  (∀ i : m, y i * Δu i + u i * Δy i = 0) ∧
  τ * Δφ + φ * Δτ = 0 ∧
  θ * Δρ + ρ * Δθ = 0

lemma isHomogSdNewtonStep_def {n : ℕ} {m : Type*} [Fintype m]
    (A : m → Matrix (Fin n) (Fin n) ℝ) (b : m → ℝ) (C P : Matrix (Fin n) (Fin n) ℝ)
    (y : m → ℝ) (X : Matrix (Fin n) (Fin n) ℝ) (τ θ : ℝ)
    (u : m → ℝ) (S : Matrix (Fin n) (Fin n) ℝ) (φ ρ : ℝ)
    (Δy : m → ℝ) (ΔX : Matrix (Fin n) (Fin n) ℝ) (Δτ Δθ : ℝ)
    (Δu : m → ℝ) (ΔS : Matrix (Fin n) (Fin n) ℝ) (Δφ Δρ : ℝ) :
    IsHomogSdNewtonStep A b C P y X τ θ u S φ ρ Δy ΔX Δτ Δθ Δu ΔS Δφ Δρ =
      (ΔX.IsSymm ∧
      (∀ i : m, (A i * ΔX).trace - b i * Δτ + sdBBar A b i * Δθ - Δu i = 0) ∧
      -(∑ j : m, Δy j • A j) + Δτ • C - Δθ • sdCBar A C - ΔS = 0 ∧
      b ⬝ᵥ Δy - (C * ΔX).trace + sdOBar b C * Δθ - Δφ = 0 ∧
      -(sdBBar A b ⬝ᵥ Δy) + (sdCBar A C * ΔX).trace - sdOBar b C * Δτ - Δρ = 0 ∧
      zhangTransform P (X * ΔS + ΔX * S) = 0 ∧
      (∀ i : m, y i * Δu i + u i * Δy i = 0) ∧
      τ * Δφ + φ * Δτ = 0 ∧
      θ * Δρ + ρ * Δθ = 0) := by rfl

@[simp, grind =] lemma isHomogSdNewtonStep_iff {n : ℕ} {m : Type*} [Fintype m]
    {A : m → Matrix (Fin n) (Fin n) ℝ} {b : m → ℝ} {C P : Matrix (Fin n) (Fin n) ℝ}
    {y : m → ℝ} {X : Matrix (Fin n) (Fin n) ℝ} {τ θ : ℝ}
    {u : m → ℝ} {S : Matrix (Fin n) (Fin n) ℝ} {φ ρ : ℝ}
    {Δy : m → ℝ} {ΔX : Matrix (Fin n) (Fin n) ℝ} {Δτ Δθ : ℝ}
    {Δu : m → ℝ} {ΔS : Matrix (Fin n) (Fin n) ℝ} {Δφ Δρ : ℝ} :
    IsHomogSdNewtonStep A b C P y X τ θ u S φ ρ Δy ΔX Δτ Δθ Δu ΔS Δφ Δρ ↔
      ΔX.IsSymm ∧
      (∀ i : m, (A i * ΔX).trace - b i * Δτ + sdBBar A b i * Δθ - Δu i = 0) ∧
      -(∑ j : m, Δy j • A j) + Δτ • C - Δθ • sdCBar A C - ΔS = 0 ∧
      b ⬝ᵥ Δy - (C * ΔX).trace + sdOBar b C * Δθ - Δφ = 0 ∧
      -(sdBBar A b ⬝ᵥ Δy) + (sdCBar A C * ΔX).trace - sdOBar b C * Δτ - Δρ = 0 ∧
      zhangTransform P (X * ΔS + ΔX * S) = 0 ∧
      (∀ i : m, y i * Δu i + u i * Δy i = 0) ∧
      τ * Δφ + φ * Δτ = 0 ∧
      θ * Δρ + ρ * Δθ = 0 := by rfl

/-- Exact solution `lam` of the self-dual OSS linear system
`\mathcal{D} \mathcal{V} \lambda = \mathcal{R}`. -/
def IsSdOssSolution {n : ℕ} {m : Type*} [Fintype m] [DecidableEq m]
    (A : m → Matrix (Fin n) (Fin n) ℝ) (b : m → ℝ) (C P : Matrix (Fin n) (Fin n) ℝ)
    (y : m → ℝ) (X : Matrix (Fin n) (Fin n) ℝ) (τ θ : ℝ)
    (u : m → ℝ) (S : Matrix (Fin n) (Fin n) ℝ) (φ ρ σ μ : ℝ)
    (lam : SdIdx n m → ℝ) : Prop :=
  sdOssMatrix A b C P y X τ θ u S φ ρ *ᵥ lam = sdBlockRhs P y X τ θ u S φ ρ σ μ

lemma isSdOssSolution_def {n : ℕ} {m : Type*} [Fintype m] [DecidableEq m]
    (A : m → Matrix (Fin n) (Fin n) ℝ) (b : m → ℝ) (C P : Matrix (Fin n) (Fin n) ℝ)
    (y : m → ℝ) (X : Matrix (Fin n) (Fin n) ℝ) (τ θ : ℝ)
    (u : m → ℝ) (S : Matrix (Fin n) (Fin n) ℝ) (φ ρ σ μ : ℝ)
    (lam : SdIdx n m → ℝ) :
    IsSdOssSolution A b C P y X τ θ u S φ ρ σ μ lam =
      (sdOssMatrix A b C P y X τ θ u S φ ρ *ᵥ lam =
        sdBlockRhs P y X τ θ u S φ ρ σ μ) := by rfl

@[simp, grind =] lemma isSdOssSolution_iff {n : ℕ} {m : Type*} [Fintype m] [DecidableEq m]
    {A : m → Matrix (Fin n) (Fin n) ℝ} {b : m → ℝ} {C P : Matrix (Fin n) (Fin n) ℝ}
    {y : m → ℝ} {X : Matrix (Fin n) (Fin n) ℝ} {τ θ : ℝ}
    {u : m → ℝ} {S : Matrix (Fin n) (Fin n) ℝ} {φ ρ σ μ : ℝ}
    {lam : SdIdx n m → ℝ} :
    IsSdOssSolution A b C P y X τ θ u S φ ρ σ μ lam ↔
      sdOssMatrix A b C P y X τ θ u S φ ρ *ᵥ lam =
        sdBlockRhs P y X τ θ u S φ ρ σ μ := by rfl

/-- Every repaired `IsSymmSdNewtonStep` preserves the 4 affine self-dual equations for any `α`. -/
theorem isSymmSdNewtonStep_affine_preserve {n : ℕ} {m : Type*} [Fintype m]
    {A : m → Matrix (Fin n) (Fin n) ℝ} {b : m → ℝ} {C P : Matrix (Fin n) (Fin n) ℝ}
    {y u Δy Δu : m → ℝ} {X S ΔX ΔS : Matrix (Fin n) (Fin n) ℝ}
    {τ θ φ ρ σ μ Δτ Δθ Δφ Δρ : ℝ}
    (hf : IsSelfDualFeasible A b C y X τ θ u S φ ρ)
    (hstep : IsSymmSdNewtonStep A b C P y X τ θ u S φ ρ σ μ Δy ΔX Δτ Δθ Δu ΔS Δφ Δρ)
    (α : ℝ) :
    (∀ i : m, (A i * (X + α • ΔX)).trace - b i * (τ + α * Δτ) +
        sdBBar A b i * (θ + α * Δθ) - (u i + α * Δu i) = 0) ∧
      (-(∑ j : m, (y j + α * Δy j) • A j) + (τ + α * Δτ) • C -
        (θ + α * Δθ) • sdCBar A C - (S + α • ΔS) = 0) ∧
      (b ⬝ᵥ (y + α • Δy) - (C * (X + α • ΔX)).trace +
        sdOBar b C * (θ + α * Δθ) - (φ + α * Δφ) = 0) ∧
      (-(sdBBar A b ⬝ᵥ (y + α • Δy)) + (sdCBar A C * (X + α • ΔX)).trace -
        sdOBar b C * (τ + α * Δτ) - (ρ + α * Δρ) = -((n : ℝ) + Fintype.card m + 2)) := by
  rcases isSelfDualFeasible_iff.mp hf with ⟨_, _, _, _, _, _, _, _, f1, f2, f3, f4⟩
  rcases isSymmSdNewtonStep_iff.mp hstep with ⟨_, s1, s2, s3, s4, _, _, _, _⟩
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
      trace_smul, smul_eq_mul]
    linear_combination f3 + α * s3
  · rw [dotProduct_add, dotProduct_smul, smul_eq_mul, Matrix.mul_add, Matrix.mul_smul, trace_add,
      trace_smul, smul_eq_mul]
    linear_combination f4 + α * s4

private lemma sdNullBasisV_mulVec_neg_sdVec {n : ℕ} {m : Type*} [Fintype m] [DecidableEq m]
    {A : m → Matrix (Fin n) (Fin n) ℝ} {b : m → ℝ} {C ΔX : Matrix (Fin n) (Fin n) ℝ}
    (hA : ∀ i, (A i).IsSymm) (hC : C.IsSymm) (hΔX : ΔX.IsSymm) (Δy : m → ℝ) (Δτ Δθ : ℝ) :
    sdNullBasisV A b C *ᵥ (-sdVec Δy ΔX.svec Δτ Δθ) =
      Sum.elim
        (sdVec (fun i ↦ (A i * ΔX).trace - b i * Δτ + sdBBar A b i * Δθ)
          (-(∑ j : m, Δy j • A j) + Δτ • C - Δθ • sdCBar A C).svec
          (b ⬝ᵥ Δy - (C * ΔX).trace + sdOBar b C * Δθ)
          (-(sdBBar A b ⬝ᵥ Δy) + (sdCBar A C * ΔX).trace - sdOBar b C * Δτ))
        (sdVec Δy ΔX.svec Δτ Δθ) := by
  rw [sdNullBasisV_def, fromRows_mulVec, neg_mulVec, mulVec_neg, neg_neg,
    neg_mulVec, one_mulVec, neg_neg, sdSkewMatrix_mulVec_sdVec hA hC hΔX]

private lemma isSymm_sd_dual_comb {n : ℕ} {m : Type*} [Fintype m]
    {A : m → Matrix (Fin n) (Fin n) ℝ} {C : Matrix (Fin n) (Fin n) ℝ}
    (hA : ∀ i, (A i).IsSymm) (hC : C.IsSymm) (Δy : m → ℝ) (Δτ Δθ : ℝ) :
    (-(∑ j : m, Δy j • A j) + Δτ • C - Δθ • sdCBar A C).IsSymm := by
  rw [IsSymm, transpose_sub, transpose_add, transpose_neg, transpose_sum, transpose_smul,
    transpose_smul, hC.eq, (isSymm_sdCBar hA hC).eq]
  congr 2; congr 1
  exact Finset.sum_congr rfl fun j _ ↦ by rw [transpose_smul, (hA j).eq]

/-- **Lemma 3 Part 1 (forward)**: every solution `lam` of `IsSdOssSolution` induces via
`sdNullBasisV A b C *ᵥ lam` a solution of `IsSymmSdNewtonStep`. -/
theorem isSymmSdNewtonStep_of_isSdOssSolution {n : ℕ} {m : Type*} [Fintype m] [DecidableEq m]
    {A : m → Matrix (Fin n) (Fin n) ℝ} {b : m → ℝ} {C P X S : Matrix (Fin n) (Fin n) ℝ}
    {y u : m → ℝ} {τ θ φ ρ σ μ : ℝ} {lam : SdIdx n m → ℝ}
    (hA : ∀ i, (A i).IsSymm) (hC : C.IsSymm) (hX : X.IsSymm) (hS : S.IsSymm)
    (hoss : IsSdOssSolution A b C P y X τ θ u S φ ρ σ μ lam) :
    let Δy : m → ℝ := fun i ↦ -lam (Sum.inl i)
    let ΔX : Matrix (Fin n) (Fin n) ℝ := -svecInv (fun idx ↦ lam (Sum.inr (Sum.inl idx)))
    let Δτ : ℝ := -lam (Sum.inr (Sum.inr 0))
    let Δθ : ℝ := -lam (Sum.inr (Sum.inr 1))
    let Δu : m → ℝ := fun i ↦ (A i * ΔX).trace - b i * Δτ + sdBBar A b i * Δθ
    let ΔS : Matrix (Fin n) (Fin n) ℝ := -(∑ j : m, Δy j • A j) + Δτ • C - Δθ • sdCBar A C
    let Δφ : ℝ := b ⬝ᵥ Δy - (C * ΔX).trace + sdOBar b C * Δθ
    let Δρ : ℝ := -(sdBBar A b ⬝ᵥ Δy) + (sdCBar A C * ΔX).trace - sdOBar b C * Δτ
    IsSymmSdNewtonStep A b C P y X τ θ u S φ ρ σ μ Δy ΔX Δτ Δθ Δu ΔS Δφ Δρ := by
  intro Δy ΔX Δτ Δθ Δu ΔS Δφ Δρ
  have hΔX_symm : ΔX.IsSymm := (isSymm_svecInv _).neg
  have hΔS_symm : ΔS.IsSymm := isSymm_sd_dual_comb hA hC Δy Δτ Δθ
  have hlam_eq : lam = -sdVec Δy ΔX.svec Δτ Δθ := by
    ext r; rcases r with i | idx | k
    · simp [Δy]
    · simp [ΔX, svec_neg]
    · fin_cases k <;> simp [Δτ, Δθ]
  have hV : sdNullBasisV A b C *ᵥ lam =
      Sum.elim (sdVec Δu ΔS.svec Δφ Δρ) (sdVec Δy ΔX.svec Δτ Δθ) := by
    rw [hlam_eq, sdNullBasisV_mulVec_neg_sdVec hA hC hΔX_symm]
  have hD : sdBlockD P y X τ θ u S φ ρ *ᵥ
      Sum.elim (sdVec Δu ΔS.svec Δφ Δρ) (sdVec Δy ΔX.svec Δτ Δθ) =
      sdBlockRhs P y X τ θ u S φ ρ σ μ := by
    rw [← hV, mulVec_mulVec, ← sdOssMatrix_def]
    exact isSdOssSolution_iff.mp hoss
  rw [sdBlockD_def, fromCols_mulVec_sumElim, sdBlockDiag_mulVec_sdVec,
    sdBlockDiag_mulVec_sdVec] at hD
  have hc1 : ∀ i : m, y i * Δu i + u i * Δy i = σ * μ - y i * u i := fun i ↦ by
    have hi := congrFun hD (Sum.inl i)
    simpa [Matrix.mulVec_diagonal] using hi
  have hc2 : ossMatrixF P X *ᵥ ΔS.svec + ossMatrixE P S *ᵥ ΔX.svec =
      (ossRhs P X S σ μ).svec := by
    ext idx
    have hi := congrFun hD (Sum.inr (Sum.inl idx))
    simpa using hi
  have hc3 : τ * Δφ + φ * Δτ = σ * μ - τ * φ := by
    have hi := congrFun hD (Sum.inr (Sum.inr 0))
    simpa using hi
  have hc4 : θ * Δρ + ρ * Δθ = σ * μ - θ * ρ := by
    have hi := congrFun hD (Sum.inr (Sum.inr 1))
    simpa using hi
  have hcomp : zhangTransform P (X * ΔS + ΔX * S) =
      (σ * μ) • (1 : Matrix (Fin n) (Fin n) ℝ) - zhangTransform P (X * S) := by
    rw [← ossRhs_def]
    apply svec_injective_of_isSymm (isSymm_zhangTransform _ _) (isSymm_ossRhs P X S σ μ)
    rw [← ossMatrixE_mulVec_add_ossMatrixF_mulVec P hX hS hΔX_symm hΔS_symm, add_comm, hc2]
  exact isSymmSdNewtonStep_iff.mpr ⟨hΔX_symm, fun i ↦ by simp [Δu], by simp [ΔS], by simp [Δφ],
    by simp [Δρ], hcomp, hc1, hc3, hc4⟩

/-- **Lemma 3 Part 1 (backward)**: every solution of `IsSymmSdNewtonStep` lifts to
`lam = -sdVec Δy ΔX.svec Δτ Δθ` solving `IsSdOssSolution`. -/
theorem isSdOssSolution_of_isSymmSdNewtonStep {n : ℕ} {m : Type*} [Fintype m] [DecidableEq m]
    {A : m → Matrix (Fin n) (Fin n) ℝ} {b : m → ℝ} {C P X S : Matrix (Fin n) (Fin n) ℝ}
    {y u : m → ℝ} {τ θ φ ρ σ μ : ℝ}
    {Δy : m → ℝ} {ΔX : Matrix (Fin n) (Fin n) ℝ} {Δτ Δθ : ℝ}
    {Δu : m → ℝ} {ΔS : Matrix (Fin n) (Fin n) ℝ} {Δφ Δρ : ℝ}
    (hA : ∀ i, (A i).IsSymm) (hC : C.IsSymm) (hX : X.IsSymm) (hS : S.IsSymm)
    (hstep : IsSymmSdNewtonStep A b C P y X τ θ u S φ ρ σ μ Δy ΔX Δτ Δθ Δu ΔS Δφ Δρ) :
    let lam : SdIdx n m → ℝ := -sdVec Δy ΔX.svec Δτ Δθ
    sdNullBasisV A b C *ᵥ lam =
      Sum.elim (sdVec Δu ΔS.svec Δφ Δρ) (sdVec Δy ΔX.svec Δτ Δθ) ∧
    IsSdOssSolution A b C P y X τ θ u S φ ρ σ μ lam := by
  rcases isSymmSdNewtonStep_iff.mp hstep with
    ⟨hΔX_symm, h1, h2, h3, h4, hcomp, hc1, hc2, hc3⟩
  have hΔS_eq : ΔS = -(∑ j : m, Δy j • A j) + Δτ • C - Δθ • sdCBar A C :=
    (sub_eq_zero.mp h2).symm
  have hΔS_symm : ΔS.IsSymm := hΔS_eq ▸ isSymm_sd_dual_comb hA hC Δy Δτ Δθ
  have hV : sdNullBasisV A b C *ᵥ (-sdVec Δy ΔX.svec Δτ Δθ) =
      Sum.elim (sdVec Δu ΔS.svec Δφ Δρ) (sdVec Δy ΔX.svec Δτ Δθ) := by
    rw [sdNullBasisV_mulVec_neg_sdVec hA hC hΔX_symm]
    congr 1; ext r; rcases r with i | idx | k
    · simp only [sdVec_inl]; linarith [h1 i]
    · simp only [sdVec_inr_inl, ← hΔS_eq]
    · fin_cases k
      · change b ⬝ᵥ Δy - (C * ΔX).trace + sdOBar b C * Δθ = Δφ; linarith [h3]
      · change -(sdBBar A b ⬝ᵥ Δy) + (sdCBar A C * ΔX).trace - sdOBar b C * Δτ = Δρ
        linarith [h4]
  refine ⟨hV, ?_⟩
  rw [isSdOssSolution_iff, sdOssMatrix_def, ← mulVec_mulVec, hV, sdBlockD_def,
    fromCols_mulVec_sumElim, sdBlockDiag_mulVec_sdVec, sdBlockDiag_mulVec_sdVec]
  ext r; rcases r with i | idx | k
  · simp only [Pi.add_apply, sdVec_inl, Matrix.mulVec_diagonal, sdBlockRhs_inl]; exact hc1 i
  · simp only [Pi.add_apply, sdVec_inr_inl, sdBlockRhs_inr_inl]
    have hsum := congrFun (ossMatrixE_mulVec_add_ossMatrixF_mulVec P hX hS hΔX_symm hΔS_symm) idx
    rw [hcomp, ← ossRhs_def] at hsum
    rw [add_comm, ← hsum]; rfl
  · rcases (by fin_cases k <;> simp : k = 0 ∨ k = 1) with rfl | rfl
    · simp only [Pi.add_apply, sdVec_inr_inr_zero, sdBlockRhs_inr_inr_zero]; exact hc2
    · simp only [Pi.add_apply, sdVec_inr_inr_one, sdBlockRhs_inr_inr_one]; exact hc3

/-- **Lemma 3 Part 1 (equivalence)**: `IsSdOssSolution` via `sdNullBasisV` together with symmetry
of `(ΔX, ΔS)` is equivalent to the repaired symmetrized self-dual Newton system
`IsSymmSdNewtonStep`. -/
theorem isSdOssSolution_iff_isSymmSdNewtonStep {n : ℕ} {m : Type*} [Fintype m] [DecidableEq m]
    {A : m → Matrix (Fin n) (Fin n) ℝ} {b : m → ℝ} {C P X S : Matrix (Fin n) (Fin n) ℝ}
    {y u : m → ℝ} {τ θ φ ρ σ μ : ℝ}
    {Δy : m → ℝ} {ΔX : Matrix (Fin n) (Fin n) ℝ} {Δτ Δθ : ℝ}
    {Δu : m → ℝ} {ΔS : Matrix (Fin n) (Fin n) ℝ} {Δφ Δρ : ℝ}
    (hA : ∀ i, (A i).IsSymm) (hC : C.IsSymm) (hX : X.IsSymm) (hS : S.IsSymm) :
    (∃ lam : SdIdx n m → ℝ,
      sdNullBasisV A b C *ᵥ lam =
        Sum.elim (sdVec Δu ΔS.svec Δφ Δρ) (sdVec Δy ΔX.svec Δτ Δθ) ∧
      ΔX.IsSymm ∧ ΔS.IsSymm ∧
      IsSdOssSolution A b C P y X τ θ u S φ ρ σ μ lam) ↔
    IsSymmSdNewtonStep A b C P y X τ θ u S φ ρ σ μ Δy ΔX Δτ Δθ Δu ΔS Δφ Δρ := by
  refine ⟨?_, fun h ↦ ?_⟩
  · rintro ⟨lam, hV, hΔX, hΔS, hoss⟩
    have hlam_eq : lam = -sdVec Δy ΔX.svec Δτ Δθ := by
      ext r
      have hr := congrFun hV (Sum.inr r)
      have hbot : (sdNullBasisV A b C *ᵥ lam) (Sum.inr r) = -lam r := by
        rw [sdNullBasisV_def, fromRows_mulVec, Sum.elim_inr, neg_mulVec, one_mulVec, Pi.neg_apply]
      rw [hbot, Sum.elim_inr] at hr
      simp only [Pi.neg_apply]; linarith
    have hstep := isSymmSdNewtonStep_of_isSdOssSolution hA hC hX hS hoss
    dsimp only at hstep
    have hΔy' : ∀ j : m, -lam (Sum.inl j) = Δy j := fun j ↦ by simp [hlam_eq]
    have hΔX' : -svecInv (fun idx ↦ lam (Sum.inr (Sum.inl idx))) = ΔX := by
      have hf : (fun idx ↦ lam (Sum.inr (Sum.inl idx))) = -ΔX.svec := funext fun idx ↦ by
        simp [hlam_eq]
      rw [hf, svecInv_neg, neg_neg, svecInv_svec hΔX]
    have hΔτ' : -lam (Sum.inr (Sum.inr 0)) = Δτ := by simp [hlam_eq]
    have hΔθ' : -lam (Sum.inr (Sum.inr 1)) = Δθ := by simp [hlam_eq]
    simp only [hΔy', hΔX', hΔτ', hΔθ'] at hstep
    have htop := congrArg (fun f ↦ f ∘ Sum.inl) hV
    rw [hlam_eq, sdNullBasisV_mulVec_neg_sdVec hA hC hΔX] at htop
    simp only [Function.comp_def, Sum.elim_inl] at htop
    have hΔu' : (fun i ↦ (A i * ΔX).trace - b i * Δτ + sdBBar A b i * Δθ) = Δu :=
      funext fun i ↦ by simpa only [sdVec_inl] using congrFun htop (Sum.inl i)
    have hΔS' : -(∑ j : m, Δy j • A j) + Δτ • C - Δθ • sdCBar A C = ΔS := by
      apply svec_injective_of_isSymm (isSymm_sd_dual_comb hA hC Δy Δτ Δθ) hΔS
      ext idx
      simpa only [sdVec_inr_inl] using congrFun htop (Sum.inr (Sum.inl idx))
    have hΔφ' : b ⬝ᵥ Δy - (C * ΔX).trace + sdOBar b C * Δθ = Δφ := by
      simpa only [sdVec_inr_inr_zero] using congrFun htop (Sum.inr (Sum.inr 0))
    have hΔρ' : -(sdBBar A b ⬝ᵥ Δy) + (sdCBar A C * ΔX).trace - sdOBar b C * Δτ = Δρ := by
      simpa only [sdVec_inr_inr_one] using congrFun htop (Sum.inr (Sum.inr 1))
    have hstep' : IsSymmSdNewtonStep A b C P y X τ θ u S φ ρ σ μ Δy ΔX Δτ Δθ
        (fun i ↦ (A i * ΔX).trace - b i * Δτ + sdBBar A b i * Δθ)
        (-(∑ j : m, Δy j • A j) + Δτ • C - Δθ • sdCBar A C)
        (b ⬝ᵥ Δy - (C * ΔX).trace + sdOBar b C * Δθ)
        (-(sdBBar A b ⬝ᵥ Δy) + (sdCBar A C * ΔX).trace - sdOBar b C * Δτ) := hstep
    rw [hΔu', hΔS', hΔφ', hΔρ'] at hstep'
    exact hstep'
  · obtain ⟨hV, hoss⟩ := isSdOssSolution_of_isSymmSdNewtonStep hA hC hX hS h
    rcases isSymmSdNewtonStep_iff.mp h with ⟨hΔX, _, h2, _, _, _, _, _, _⟩
    have hΔS : ΔS.IsSymm := (sub_eq_zero.mp h2).symm ▸ isSymm_sd_dual_comb hA hC Δy Δτ Δθ
    exact ⟨-sdVec Δy ΔX.svec Δτ Δθ, hV, hΔX, hΔS, hoss⟩

private lemma isHomogSdNewtonStep_of_sdOssMatrix_mulVec_eq_zero {n : ℕ} {m : Type*} [Fintype m]
    [DecidableEq m] {A : m → Matrix (Fin n) (Fin n) ℝ} {b : m → ℝ}
    {C P X S : Matrix (Fin n) (Fin n) ℝ} {y u : m → ℝ} {τ θ φ ρ : ℝ} {lam : SdIdx n m → ℝ}
    (hA : ∀ i, (A i).IsSymm) (hC : C.IsSymm) (hX : X.IsSymm) (hS : S.IsSymm)
    (hker : sdOssMatrix A b C P y X τ θ u S φ ρ *ᵥ lam = 0) :
    let Δy : m → ℝ := fun i ↦ -lam (Sum.inl i)
    let ΔX : Matrix (Fin n) (Fin n) ℝ := -svecInv (fun idx ↦ lam (Sum.inr (Sum.inl idx)))
    let Δτ : ℝ := -lam (Sum.inr (Sum.inr 0))
    let Δθ : ℝ := -lam (Sum.inr (Sum.inr 1))
    let Δu : m → ℝ := fun i ↦ (A i * ΔX).trace - b i * Δτ + sdBBar A b i * Δθ
    let ΔS : Matrix (Fin n) (Fin n) ℝ := -(∑ j : m, Δy j • A j) + Δτ • C - Δθ • sdCBar A C
    let Δφ : ℝ := b ⬝ᵥ Δy - (C * ΔX).trace + sdOBar b C * Δθ
    let Δρ : ℝ := -(sdBBar A b ⬝ᵥ Δy) + (sdCBar A C * ΔX).trace - sdOBar b C * Δτ
    IsHomogSdNewtonStep A b C P y X τ θ u S φ ρ Δy ΔX Δτ Δθ Δu ΔS Δφ Δρ := by
  intro Δy ΔX Δτ Δθ Δu ΔS Δφ Δρ
  have hΔX_symm : ΔX.IsSymm := (isSymm_svecInv _).neg
  have hΔS_symm : ΔS.IsSymm := isSymm_sd_dual_comb hA hC Δy Δτ Δθ
  have hlam_eq : lam = -sdVec Δy ΔX.svec Δτ Δθ := by
    ext r; rcases r with i | idx | k
    · simp [Δy]
    · simp [ΔX, svec_neg]
    · fin_cases k <;> simp [Δτ, Δθ]
  have hV : sdNullBasisV A b C *ᵥ lam =
      Sum.elim (sdVec Δu ΔS.svec Δφ Δρ) (sdVec Δy ΔX.svec Δτ Δθ) := by
    rw [hlam_eq, sdNullBasisV_mulVec_neg_sdVec hA hC hΔX_symm]
  have hD : sdBlockD P y X τ θ u S φ ρ *ᵥ
      Sum.elim (sdVec Δu ΔS.svec Δφ Δρ) (sdVec Δy ΔX.svec Δτ Δθ) = 0 := by
    rw [← hV, mulVec_mulVec, ← sdOssMatrix_def, hker]
  rw [sdBlockD_def, fromCols_mulVec_sumElim, sdBlockDiag_mulVec_sdVec,
    sdBlockDiag_mulVec_sdVec] at hD
  have hc1 : ∀ i : m, y i * Δu i + u i * Δy i = 0 := fun i ↦ by
    have hi := congrFun hD (Sum.inl i)
    simpa [Matrix.mulVec_diagonal] using hi
  have hc2 : ossMatrixF P X *ᵥ ΔS.svec + ossMatrixE P S *ᵥ ΔX.svec = 0 := by
    ext idx
    have hi := congrFun hD (Sum.inr (Sum.inl idx))
    simpa using hi
  have hc3 : τ * Δφ + φ * Δτ = 0 := by simpa using congrFun hD (Sum.inr (Sum.inr 0))
  have hc4 : θ * Δρ + ρ * Δθ = 0 := by simpa using congrFun hD (Sum.inr (Sum.inr 1))
  have hcomp : zhangTransform P (X * ΔS + ΔX * S) = 0 := by
    apply svec_injective_of_isSymm (isSymm_zhangTransform _ _) isSymm_zero
    rw [← ossMatrixE_mulVec_add_ossMatrixF_mulVec P hX hS hΔX_symm hΔS_symm, add_comm, hc2,
      svec_zero]
  exact isHomogSdNewtonStep_iff.mpr ⟨hΔX_symm, fun i ↦ by simp [Δu], by simp [ΔS], by simp [Δφ],
    by simp [Δρ], hcomp, hc1, hc3, hc4⟩

/-- Kernel characterization from a homogeneous self-dual Newton step to `sdOssMatrix`. -/
lemma sdOssMatrix_mulVec_eq_zero_of_isHomogSdNewtonStep {n : ℕ} {m : Type*} [Fintype m]
    [DecidableEq m] {A : m → Matrix (Fin n) (Fin n) ℝ} {b : m → ℝ}
    {C P X S : Matrix (Fin n) (Fin n) ℝ} {y u : m → ℝ} {τ θ φ ρ : ℝ}
    {Δy Δu : m → ℝ} {ΔX ΔS : Matrix (Fin n) (Fin n) ℝ} {Δτ Δθ Δφ Δρ : ℝ}
    (hA : ∀ i, (A i).IsSymm) (hC : C.IsSymm) (hX : X.IsSymm) (hS : S.IsSymm)
    (hstep : IsHomogSdNewtonStep A b C P y X τ θ u S φ ρ Δy ΔX Δτ Δθ Δu ΔS Δφ Δρ) :
    sdOssMatrix A b C P y X τ θ u S φ ρ *ᵥ (-sdVec Δy ΔX.svec Δτ Δθ) = 0 := by
  rcases isHomogSdNewtonStep_iff.mp hstep with
    ⟨hΔX_symm, h1, h2, h3, h4, hcomp, hc1, hc2, hc3⟩
  have hΔS_eq : ΔS = -(∑ j : m, Δy j • A j) + Δτ • C - Δθ • sdCBar A C :=
    (sub_eq_zero.mp h2).symm
  have hΔS_symm : ΔS.IsSymm := hΔS_eq ▸ isSymm_sd_dual_comb hA hC Δy Δτ Δθ
  have hV : sdNullBasisV A b C *ᵥ (-sdVec Δy ΔX.svec Δτ Δθ) =
      Sum.elim (sdVec Δu ΔS.svec Δφ Δρ) (sdVec Δy ΔX.svec Δτ Δθ) := by
    rw [sdNullBasisV_mulVec_neg_sdVec hA hC hΔX_symm]
    congr 1; ext r; rcases r with i | idx | k
    · simp only [sdVec_inl]; linarith [h1 i]
    · simp only [sdVec_inr_inl, ← hΔS_eq]
    · fin_cases k
      · change b ⬝ᵥ Δy - (C * ΔX).trace + sdOBar b C * Δθ = Δφ; linarith [h3]
      · change -(sdBBar A b ⬝ᵥ Δy) + (sdCBar A C * ΔX).trace - sdOBar b C * Δτ = Δρ
        linarith [h4]
  rw [sdOssMatrix_def, ← mulVec_mulVec, hV, sdBlockD_def, fromCols_mulVec_sumElim,
    sdBlockDiag_mulVec_sdVec, sdBlockDiag_mulVec_sdVec]
  ext r; rcases r with i | idx | k
  · simp only [Pi.add_apply, Pi.zero_apply, sdVec_inl, Matrix.mulVec_diagonal]; exact hc1 i
  · simp only [Pi.add_apply, Pi.zero_apply, sdVec_inr_inl]
    have hsum := congrFun (ossMatrixE_mulVec_add_ossMatrixF_mulVec P hX hS hΔX_symm hΔS_symm) idx
    rw [hcomp, svec_zero, Pi.add_apply, Pi.zero_apply] at hsum
    rw [add_comm]; exact hsum
  · rcases (by fin_cases k <;> simp : k = 0 ∨ k = 1) with rfl | rfl
    · simp only [Pi.add_apply, Pi.zero_apply, sdVec_inr_inr_zero]; exact hc2
    · simp only [Pi.add_apply, Pi.zero_apply, sdVec_inr_inr_one]; exact hc3

/-- **Lemma 3 Part 3 (orthogonality)**: for every solution of the affine self-dual Newton
equations (`IsSymmSdNewtonStep`), `tr(ΔX * ΔS) + Δy ⬝ᵥ Δu + Δτ * Δφ + Δθ * Δρ = 0`. -/
theorem sdOss_orthogonality {n : ℕ} {m : Type*} [Fintype m]
    {A : m → Matrix (Fin n) (Fin n) ℝ} {b : m → ℝ} {C P X S : Matrix (Fin n) (Fin n) ℝ}
    {y u : m → ℝ} {τ θ φ ρ σ μ : ℝ}
    {Δy Δu : m → ℝ} {ΔX ΔS : Matrix (Fin n) (Fin n) ℝ} {Δτ Δθ Δφ Δρ : ℝ}
    (h : IsSymmSdNewtonStep A b C P y X τ θ u S φ ρ σ μ Δy ΔX Δτ Δθ Δu ΔS Δφ Δρ) :
    (ΔX * ΔS).trace + Δy ⬝ᵥ Δu + Δτ * Δφ + Δθ * Δρ = 0 := by
  rcases isSymmSdNewtonStep_iff.mp h with ⟨_, h1, h2, h3, h4, _, _, _, _⟩
  simpa using sd_pairing_of_linear_eqs (c := 0) h1 h2 h3 (by simpa using h4)

private lemma sd_homog_orth {n : ℕ} {m : Type*} [Fintype m]
    {A : m → Matrix (Fin n) (Fin n) ℝ} {b : m → ℝ} {C P X S : Matrix (Fin n) (Fin n) ℝ}
    {y u : m → ℝ} {τ θ φ ρ : ℝ}
    {Δy Δu : m → ℝ} {ΔX ΔS : Matrix (Fin n) (Fin n) ℝ} {Δτ Δθ Δφ Δρ : ℝ}
    (h : IsHomogSdNewtonStep A b C P y X τ θ u S φ ρ Δy ΔX Δτ Δθ Δu ΔS Δφ Δρ) :
    (ΔX * ΔS).trace + Δy ⬝ᵥ Δu + Δτ * Δφ + Δθ * Δρ = 0 := by
  rcases isHomogSdNewtonStep_iff.mp h with ⟨_, h1, h2, h3, h4, _, _, _, _⟩
  simpa using sd_pairing_of_linear_eqs (c := 0) h1 h2 h3 (by simpa using h4)

/-- Nonnegativity of `tr(ΔX * ΔS)` and scalar collapse when `tr(ΔX * ΔS) = 0` on a homogeneous
self-dual Newton step at an interior point. -/
lemma sd_homog_trace_nonneg {n : ℕ} {m : Type*} [Fintype m]
    {A : m → Matrix (Fin n) (Fin n) ℝ} {b : m → ℝ} {C P X S : Matrix (Fin n) (Fin n) ℝ}
    {y u : m → ℝ} {τ θ φ ρ : ℝ}
    {Δy Δu : m → ℝ} {ΔX ΔS : Matrix (Fin n) (Fin n) ℝ} {Δτ Δθ Δφ Δρ : ℝ}
    (hy : ∀ i, 0 < y i) (hu : ∀ i, 0 < u i) (hτ : 0 < τ) (hφ : 0 < φ)
    (hθ : 0 < θ) (hρ : 0 < ρ)
    (h : IsHomogSdNewtonStep A b C P y X τ θ u S φ ρ Δy ΔX Δτ Δθ Δu ΔS Δφ Δρ) :
    0 ≤ (ΔX * ΔS).trace ∧
      ((ΔX * ΔS).trace = 0 →
        Δy = 0 ∧ Δu = 0 ∧ Δτ = 0 ∧ Δφ = 0 ∧ Δθ = 0 ∧ Δρ = 0) := by
  have horth := sd_homog_orth h
  rcases isHomogSdNewtonStep_iff.mp h with ⟨_, _, _, _, _, _, hcy, hcτ, hcθ⟩
  have hy_le : ∀ i : m, Δy i * Δu i ≤ 0 := fun i ↦ by
    have hmul : y i * (Δy i * Δu i) = -(u i * (Δy i) ^ 2) := by
      have := congrArg (fun t ↦ Δy i * t) (hcy i); linarith
    have hnn : 0 ≤ u i * (Δy i) ^ 2 := mul_nonneg (hu i).le (sq_nonneg _)
    nlinarith [hy i]
  have hτ_le : Δτ * Δφ ≤ 0 := by
    have hmul : τ * (Δτ * Δφ) = -(φ * Δτ ^ 2) := by
      have := congrArg (fun t ↦ Δτ * t) hcτ; linarith
    have hnn : 0 ≤ φ * Δτ ^ 2 := mul_nonneg hφ.le (sq_nonneg _)
    nlinarith
  have hθ_le : Δθ * Δρ ≤ 0 := by
    have hmul : θ * (Δθ * Δρ) = -(ρ * Δθ ^ 2) := by
      have := congrArg (fun t ↦ Δθ * t) hcθ; linarith
    have hnn : 0 ≤ ρ * Δθ ^ 2 := mul_nonneg hρ.le (sq_nonneg _)
    nlinarith
  have hdot_le : Δy ⬝ᵥ Δu ≤ 0 := Finset.sum_nonpos fun i _ ↦ hy_le i
  refine ⟨by linarith, fun htr0 ↦ ?_⟩
  rw [htr0, zero_add] at horth
  have hdot_0 : Δy ⬝ᵥ Δu = 0 := by linarith
  have hτ_0 : Δτ * Δφ = 0 := by linarith
  have hθ_0 : Δθ * Δρ = 0 := by linarith
  have hyi_0 : ∀ i : m, Δy i * Δu i = 0 := fun i ↦
    (Finset.sum_eq_zero_iff_of_nonpos (fun j _ ↦ hy_le j)).mp hdot_0 i (Finset.mem_univ i)
  have hΔy0 : Δy = 0 := funext fun i ↦ by
    have hmul : y i * (Δy i * Δu i) + u i * (Δy i) ^ 2 = 0 := by
      linear_combination Δy i * (hcy i)
    rw [hyi_0 i, mul_zero, zero_add] at hmul
    exact sq_eq_zero_iff.mp ((mul_eq_zero.mp hmul).resolve_left (hu i).ne')
  have hΔu0 : Δu = 0 := funext fun i ↦ by
    have hi := hcy i; rw [hΔy0, Pi.zero_apply, mul_zero, add_zero] at hi
    exact (mul_eq_zero.mp hi).resolve_left (hy i).ne'
  have hΔτ0 : Δτ = 0 := by
    have hmul : τ * (Δτ * Δφ) + φ * Δτ ^ 2 = 0 := by linear_combination Δτ * hcτ
    rw [hτ_0, mul_zero, zero_add] at hmul
    exact sq_eq_zero_iff.mp ((mul_eq_zero.mp hmul).resolve_left hφ.ne')
  have hΔφ0 : Δφ = 0 := by
    rw [hΔτ0, mul_zero, add_zero] at hcτ
    exact (mul_eq_zero.mp hcτ).resolve_left hτ.ne'
  have hΔθ0 : Δθ = 0 := by
    have hmul : θ * (Δθ * Δρ) + ρ * Δθ ^ 2 = 0 := by linear_combination Δθ * hcθ
    rw [hθ_0, mul_zero, zero_add] at hmul
    exact sq_eq_zero_iff.mp ((mul_eq_zero.mp hmul).resolve_left hρ.ne')
  have hΔρ0 : Δρ = 0 := by
    rw [hΔθ0, mul_zero, add_zero] at hcθ
    exact (mul_eq_zero.mp hcθ).resolve_left hθ.ne'
  exact ⟨hΔy0, hΔu0, hΔτ0, hΔφ0, hΔθ0, hΔρ0⟩

lemma sd_homog_unpack_symm {n : ℕ} {m : Type*} [Fintype m]
    {A : m → Matrix (Fin n) (Fin n) ℝ} {b : m → ℝ} {C P X S ΔX ΔS : Matrix (Fin n) (Fin n) ℝ}
    {y u Δy Δu : m → ℝ} {τ θ φ ρ Δτ Δθ Δφ Δρ : ℝ}
    (hA : ∀ i, (A i).IsSymm) (hC : C.IsSymm)
    (h : IsHomogSdNewtonStep A b C P y X τ θ u S φ ρ Δy ΔX Δτ Δθ Δu ΔS Δφ Δρ) :
    ΔX.IsSymm ∧ ΔS.IsSymm ∧ zhangTransform P (X * ΔS + ΔX * S) = 0 := by
  rcases isHomogSdNewtonStep_iff.mp h with ⟨hΔX, _, h2, _, _, hcomp, _, _, _⟩
  exact ⟨hΔX, (sub_eq_zero.mp h2).symm ▸ isSymm_sd_dual_comb hA hC Δy Δτ Δθ, hcomp⟩

private lemma eq_zero_of_sandwich_zero {n : ℕ} {P M : Matrix (Fin n) (Fin n) ℝ}
    (hP : IsUnit P) (h : P * M * Pᵀ = 0) : M = 0 := by
  have hPdet : IsUnit P.det := (isUnit_iff_isUnit_det P).mp hP
  have hPt : Pᵀ * P⁻¹ᵀ = 1 := by rw [← transpose_mul, nonsing_inv_mul P hPdet, transpose_one]
  calc M = (P⁻¹ * P) * M * (Pᵀ * P⁻¹ᵀ) := by
        rw [nonsing_inv_mul P hPdet, hPt, Matrix.one_mul, Matrix.mul_one]
    _ = P⁻¹ * (P * M * Pᵀ) * P⁻¹ᵀ := by simp only [Matrix.mul_assoc]
    _ = 0 := by rw [h, Matrix.mul_zero, Matrix.zero_mul]

lemma sd_homog_finish {n : ℕ} {m : Type*} [Fintype m]
    {A : m → Matrix (Fin n) (Fin n) ℝ} {b : m → ℝ} {C P X S ΔX ΔS : Matrix (Fin n) (Fin n) ℝ}
    {y u Δy Δu : m → ℝ} {τ θ φ ρ Δτ Δθ Δφ Δρ : ℝ}
    (hy : ∀ i, 0 < y i) (hu : ∀ i, 0 < u i) (hτ : 0 < τ) (hφ : 0 < φ)
    (hθ : 0 < θ) (hρ : 0 < ρ)
    (h : IsHomogSdNewtonStep A b C P y X τ θ u S φ ρ Δy ΔX Δτ Δθ Δu ΔS Δφ Δρ)
    (hP : IsUnit P) (hXt0 : P * ΔX * Pᵀ = 0) (hSt0 : P⁻¹ᵀ * ΔS * P⁻¹ = 0) :
    Δy = 0 ∧ ΔX = 0 ∧ Δτ = 0 ∧ Δθ = 0 ∧ Δu = 0 ∧ ΔS = 0 ∧ Δφ = 0 ∧ Δρ = 0 := by
  have hPinv : IsUnit P⁻¹ᵀ := by
    rw [isUnit_iff_isUnit_det, det_transpose]
    exact isUnit_nonsing_inv_det _ ((isUnit_iff_isUnit_det P).mp hP)
  have hΔX0 : ΔX = 0 := eq_zero_of_sandwich_zero hP hXt0
  have hΔS0 : ΔS = 0 := eq_zero_of_sandwich_zero hPinv (by simpa [transpose_transpose] using hSt0)
  have htr0 : (ΔX * ΔS).trace = 0 := by rw [hΔX0, Matrix.zero_mul, trace_zero]
  obtain ⟨hΔy0, hΔu0, hΔτ0, hΔφ0, hΔθ0, hΔρ0⟩ :=
    (sd_homog_trace_nonneg hy hu hτ hφ hθ hρ h).2 htr0
  exact ⟨hΔy0, hΔX0, hΔτ0, hΔθ0, hΔu0, hΔS0, hΔφ0, hΔρ0⟩

/-- Injectivity transfer from homogeneous self-dual Newton uniqueness to `sdOssMatrix`. -/
theorem sdOssMatrix_injective_of_homog {n : ℕ} {m : Type*} [Fintype m] [DecidableEq m]
    {A : m → Matrix (Fin n) (Fin n) ℝ} {b : m → ℝ} {C P : Matrix (Fin n) (Fin n) ℝ}
    {y u : m → ℝ} {X S : Matrix (Fin n) (Fin n) ℝ} {τ θ φ ρ : ℝ}
    (hA : ∀ i, (A i).IsSymm) (hC : C.IsSymm) (hX : X.IsSymm) (hS : S.IsSymm)
    (hhomog : ∀ Δy ΔX Δτ Δθ Δu ΔS Δφ Δρ,
      IsHomogSdNewtonStep A b C P y X τ θ u S φ ρ Δy ΔX Δτ Δθ Δu ΔS Δφ Δρ →
      Δy = 0 ∧ ΔX = 0 ∧ Δτ = 0 ∧ Δθ = 0 ∧ Δu = 0 ∧ ΔS = 0 ∧ Δφ = 0 ∧ Δρ = 0) :
    Function.Injective (sdOssMatrix A b C P y X τ θ u S φ ρ).mulVec := by
  intro lam₁ lam₂ hlam
  let lam := lam₁ - lam₂
  have hker : sdOssMatrix A b C P y X τ θ u S φ ρ *ᵥ lam = 0 := by
    rw [mulVec_sub, hlam, sub_self]
  have hhom := isHomogSdNewtonStep_of_sdOssMatrix_mulVec_eq_zero hA hC hX hS hker
  dsimp only at hhom
  obtain ⟨hΔy0, hΔX0, hΔτ0, hΔθ0, -⟩ := hhomog _ _ _ _ _ _ _ _ hhom
  have hlam0 : lam = 0 := by
    ext r; rcases r with i | idx | k
    · exact neg_eq_zero.mp (congrFun hΔy0 i)
    · have hs0 : (svecInv (fun idx' ↦ lam (Sum.inr (Sum.inl idx')))).svec = 0 := by
        rw [show svecInv (fun idx' ↦ lam (Sum.inr (Sum.inl idx'))) = 0 from
          neg_eq_zero.mp hΔX0, svec_zero]
      rw [svec_svecInv] at hs0
      exact congrFun hs0 idx
    · fin_cases k
      · exact neg_eq_zero.mp hΔτ0
      · exact neg_eq_zero.mp hΔθ0
  exact sub_eq_zero.mp hlam0

/-- **Lemma 3 Part 2 (abstract)**: unique solvability (`∃!`) of `IsSdOssSolution` whenever
homogeneous self-dual Newton steps vanish. -/
theorem existsUnique_sdOssSolution_of_homog {n : ℕ} {m : Type*} [Fintype m] [DecidableEq m]
    {A : m → Matrix (Fin n) (Fin n) ℝ} {b : m → ℝ} {C P : Matrix (Fin n) (Fin n) ℝ}
    {y u : m → ℝ} {X S : Matrix (Fin n) (Fin n) ℝ} {τ θ φ ρ σ μ : ℝ}
    (hA : ∀ i, (A i).IsSymm) (hC : C.IsSymm) (hX : X.IsSymm) (hS : S.IsSymm)
    (hhomog : ∀ Δy ΔX Δτ Δθ Δu ΔS Δφ Δρ,
      IsHomogSdNewtonStep A b C P y X τ θ u S φ ρ Δy ΔX Δτ Δθ Δu ΔS Δφ Δρ →
      Δy = 0 ∧ ΔX = 0 ∧ Δτ = 0 ∧ Δθ = 0 ∧ Δu = 0 ∧ ΔS = 0 ∧ Δφ = 0 ∧ Δρ = 0) :
    ∃! lam : SdIdx n m → ℝ, IsSdOssSolution A b C P y X τ θ u S φ ρ σ μ lam := by
  let L : (SdIdx n m → ℝ) →ₗ[ℝ] (SdIdx n m → ℝ) :=
    (sdOssMatrix A b C P y X τ θ u S φ ρ).mulVecLin
  have hinj : Function.Injective L :=
    sdOssMatrix_injective_of_homog hA hC hX hS hhomog
  have hsurj : Function.Surjective L := LinearMap.injective_iff_surjective.mp hinj
  obtain ⟨lam, hlam⟩ := hsurj (sdBlockRhs P y X τ θ u S φ ρ σ μ)
  exact ⟨lam, isSdOssSolution_iff.mpr hlam, fun lam' h' ↦ hinj (h'.trans hlam.symm)⟩

end SelfDualLemma3Core

end Papers.arxiv_2312_11253
