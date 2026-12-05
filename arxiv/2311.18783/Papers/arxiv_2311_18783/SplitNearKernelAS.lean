module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Niall Bootland, Victorita Dolean, Frédéric
   Nataf, Pierre-Henri Tournier, "A Robust and Adaptive GenEO-Type Domain Decomposition
   Preconditioner for $$\textbf{H}(\textbf{curl})$$ Problems in Three-Dimensional General
   Topologies", arXiv:2311.18783, https://arxiv.org/abs/2311.18783, DOI:
   https://doi.org/10.1007/s10915-025-03061-2. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2311_18783.Setup

/-!
# Fictitious Space Framework and Two-Level Additive Schwarz with Split Near-Kernel

Formalization of the Griebel–Oswald Fictitious Space Lemma, the product
fictitious space `H_D = ℝ^{n₀} × ∏_i ℝ^{n_i}` (`\eqref{eq:H_D}`), the block bilinear form `b`
(`\eqref{eq:b}`), the two-level additive Schwarz transfer operator `\mathcal{R}_{AS}`
(`\eqref{eq:RAS}`), surjectivity and continuity with `c_R = k₀`,
stable decomposition with `c_T = (1 + k₁ τ₀)⁻¹`, and the spectral
condition number bound `κ(M_{AS,SNK}⁻¹ A) ≤ (1 + k₁ τ₀) k₀` (Section 3.1).

## Main declarations

- **Fictitious Space Lemma & `\label{Lemma_k0}` transposed-filter counterexample**:
  `fsl_hilbert_spectral_sandwich`, `fsl_hilbert_eigenvalue_mem_Icc`,
  `fsl_matrix_quadratic_sandwich`, `fsl_matrix_eigenvalue_mem_Icc`,
  `fsl_matrix_spectralCond_le`, `exists_not_lemma_k0_with_transposed_filter`.
- **Fictitious product space `H_D`, block operator `B_D`, and transfer `\mathcal{R}_{AS}`**:
  `fictitiousVec`, `fictitiousVec_surjective`, `fictitiousBlockMatrix`,
  `fictitiousBlockMatrix_quadForm`, `posDef_fictitiousBlockMatrix`,
  `fictitiousBlockMatrix_inv`, `asTransferMatrix`, `asTransferMatrix_mulVec`,
  `asPrecondInv_eq_twoLevelASInv`.
- **Surjectivity, continuity, SNK stability,
  and AS-SNK condition number theorem**:
  `surjective_asTransfer`, `asTransfer_continuity_bound`, `snkLocalOp`,
  `isSymm_snkLocalOp`, `posSemidef_snkLocalOp`, `snkTau0`, `snkTau0_nonneg`,
  `dotProduct_snkLocalOp_le_snkTau0`, `snkStabilityConst`, `snkStabilityConst_pos`,
  `asSNK_stable_decomposition`, `asSNK_eigenvalue_mem_Icc`, `asSNK_condition_number_bound`.

## Source correspondence

- `paper_arxiv.tex` (`arXiv:2311.18783`):
  - Section 2 (`\label{Lemma_k0}`, line 220): `exists_not_lemma_k0_with_transposed_filter`.
  - Section 2 (`\label{FSL}`, lines 249–276): `fsl_hilbert_spectral_sandwich`,
    `fsl_hilbert_eigenvalue_mem_Icc`, `fsl_matrix_quadratic_sandwich`,
    `fsl_matrix_eigenvalue_mem_Icc`, `fsl_matrix_spectralCond_le`.
  - Section 2 (`\eqref{eq:H_D}`, `\eqref{eq:b}`, `\eqref{eq:RAS}`, lines 288–304):
    `fictitiousVec`, `fictitiousBlockMatrix`, `fictitiousBlockMatrix_quadForm`,
    `asTransferMatrix`, `asTransferMatrix_mulVec`, `asPrecondInv_eq_twoLevelASInv`.
  - Section 3.1 (`\label{lem:surj_cont}`, lines 343–368): `surjective_asTransfer`,
    `asTransfer_continuity_bound`.
  - Section 3.1 (`\label{lem:stable}`, `\eqref{eq:c_T}`, `\eqref{eq:tauOneLevelAS}`,
    lines 370–414): `snkLocalOp`, `snkTau0`, `snkStabilityConst`, `asSNK_stable_decomposition`.
  - Section 3.1 (Theorem, lines 416–421): `asSNK_eigenvalue_mem_Icc`,
    `asSNK_condition_number_bound`.

## Formalization Notes

- `exists_not_lemma_k0_with_transposed_filter` provides a compiling `2 × 2` counterexample showing
  that replacing `Q_jᵀ A Q_i ≠ 0` by the transposed condition `Q_j A Q_iᵀ ≠ 0` printed on line 220
  of `paper_arxiv.tex` violates the quadratic sum bound even when `n_i = n`.
-/

public section

open scoped InnerProductSpace Matrix MatrixOrder

namespace Papers.arxiv_2311_18783

/-! ### 1. Griebel–Oswald Fictitious Space Lemma and `\label{Lemma_k0}` Witness -/

section FictitiousSpaceLemma

/-- **Fictitious Space Lemma (`\label{FSL}`, Griebel–Oswald Hilbert-space spectral sandwich)**:
for real Hilbert spaces `H`, `HD` with symmetric bilinear forms `a`, `b`, Riesz operators `A`, `B`,
and continuous surjective transfer `R : HD →L[ℝ] H`, continuity (`c_R ≥ 0`) and stable decomposition
(`c_T ≥ 0`) yield `c_T * a u u ≤ a ((R ∘L B⁻¹ ∘L R* ∘L A) u) u ≤ c_R * a u u`. -/
theorem fsl_hilbert_spectral_sandwich {H HD : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [NormedAddCommGroup HD] [InnerProductSpace ℝ HD] [CompleteSpace HD]
    {a : H →L[ℝ] H →L[ℝ] ℝ} {b : HD →L[ℝ] HD →L[ℝ] ℝ}
    {A : H →L[ℝ] H} {B : HD ≃L[ℝ] HD} {R : HD →L[ℝ] H}
    (ha_symm : ∀ u v, a u v = a v u) (hb_symm : ∀ uD vD, b uD vD = b vD uD)
    (hb_psd : ∀ uD, 0 ≤ b uD uD) (hA : ∀ u v, ⟪A u, v⟫_ℝ = a u v)
    (hB : ∀ uD vD, ⟪B uD, vD⟫_ℝ = b uD vD)
    {c_T c_R : ℝ} (hcT : 0 ≤ c_T) (hcR : 0 ≤ c_R)
    (hcont : ∀ uD : HD, a (R uD) (R uD) ≤ c_R * b uD uD)
    (hstab : ∀ u : H, ∃ uD : HD, R uD = u ∧ c_T * b uD uD ≤ a u u) (u : H) :
    c_T * a u u ≤
        a (InnerProductSpace.fictitiousSpaceOp A B.symm.toContinuousLinearMap R u) u ∧
      a (InnerProductSpace.fictitiousSpaceOp A B.symm.toContinuousLinearMap R u) u ≤
        c_R * a u u :=
  InnerProductSpace.fictitiousSpaceOp_spectral_sandwich ha_symm hb_symm hb_psd hA hB hcT hcR hcont
    hstab u

/-- **Fictitious Space Lemma (`\label{FSL}`, Hilbert-space eigenvalue containment)**: every real
eigenvalue `μ` of `R ∘L B⁻¹ ∘L R* ∘L A` lies in `[c_T, c_R]` when `a` is coercive. -/
theorem fsl_hilbert_eigenvalue_mem_Icc {H HD : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [NormedAddCommGroup HD] [InnerProductSpace ℝ HD] [CompleteSpace HD]
    {a : H →L[ℝ] H →L[ℝ] ℝ} {b : HD →L[ℝ] HD →L[ℝ] ℝ}
    {A : H →L[ℝ] H} {B : HD ≃L[ℝ] HD} {R : HD →L[ℝ] H}
    (ha : IsCoercive a) (ha_symm : ∀ u v, a u v = a v u)
    (hb_symm : ∀ uD vD, b uD vD = b vD uD) (hb_psd : ∀ uD, 0 ≤ b uD uD)
    (hA : ∀ u v, ⟪A u, v⟫_ℝ = a u v) (hB : ∀ uD vD, ⟪B uD, vD⟫_ℝ = b uD vD)
    {c_T c_R : ℝ} (hcT : 0 ≤ c_T) (hcR : 0 ≤ c_R)
    (hcont : ∀ uD : HD, a (R uD) (R uD) ≤ c_R * b uD uD)
    (hstab : ∀ u : H, ∃ uD : HD, R uD = u ∧ c_T * b uD uD ≤ a u u)
    {μ : ℝ} {u : H} (hu : u ≠ 0)
    (heig : InnerProductSpace.fictitiousSpaceOp A B.symm.toContinuousLinearMap R u = μ • u) :
    μ ∈ Set.Icc c_T c_R :=
  InnerProductSpace.fictitiousSpaceOp_eigenvalue_mem_Icc ha ha_symm hb_symm hb_psd hA hB hcT hcR
    hcont hstab hu heig

/-- **Fictitious Space Lemma (`\label{FSL}`, SPD matrix quadratic sandwich)**:
`c_T * (uᵀ A u) ≤ uᵀ (A R B⁻¹ Rᵀ A u) ≤ c_R * (uᵀ A u)`. -/
theorem fsl_matrix_quadratic_sandwich {n m : Type*} [Fintype n] [Fintype m] [DecidableEq m]
    {R : Matrix n m ℝ} {B : Matrix m m ℝ} {A : Matrix n n ℝ} (hA : A.PosDef) (hB : B.PosDef)
    {c_T c_R : ℝ} (hcT : 0 ≤ c_T) (hcR : 0 ≤ c_R)
    (hcont : ∀ uD : m → ℝ, (R *ᵥ uD) ⬝ᵥ (A *ᵥ (R *ᵥ uD)) ≤ c_R * (uD ⬝ᵥ (B *ᵥ uD)))
    (hstab : ∀ u : n → ℝ, ∃ uD : m → ℝ, R *ᵥ uD = u ∧ c_T * (uD ⬝ᵥ (B *ᵥ uD)) ≤ u ⬝ᵥ (A *ᵥ u))
    (u : n → ℝ) :
    c_T * (u ⬝ᵥ (A *ᵥ u)) ≤
        u ⬝ᵥ ((A * (Matrix.fictitiousSpacePrecondInv R B * A)) *ᵥ u) ∧
      u ⬝ᵥ ((A * (Matrix.fictitiousSpacePrecondInv R B * A)) *ᵥ u) ≤ c_R * (u ⬝ᵥ (A *ᵥ u)) :=
  Matrix.fictitiousSpacePrecondInv_quadratic_sandwich hA hB hcT hcR hcont hstab u

/-- **Fictitious Space Lemma (`\label{FSL}`, SPD matrix eigenvalue containment)**: every real
eigenvalue `μ` of `R B⁻¹ Rᵀ A` lies in `[c_T, c_R]`. -/
theorem fsl_matrix_eigenvalue_mem_Icc {n m : Type*} [Fintype n] [Fintype m] [DecidableEq m]
    {R : Matrix n m ℝ} {B : Matrix m m ℝ} {A : Matrix n n ℝ} (hA : A.PosDef) (hB : B.PosDef)
    {c_T c_R : ℝ} (hcT : 0 ≤ c_T) (hcR : 0 ≤ c_R)
    (hcont : ∀ uD : m → ℝ, (R *ᵥ uD) ⬝ᵥ (A *ᵥ (R *ᵥ uD)) ≤ c_R * (uD ⬝ᵥ (B *ᵥ uD)))
    (hstab : ∀ u : n → ℝ, ∃ uD : m → ℝ, R *ᵥ uD = u ∧ c_T * (uD ⬝ᵥ (B *ᵥ uD)) ≤ u ⬝ᵥ (A *ᵥ u))
    {μ : ℝ} {u : n → ℝ} (hu : u ≠ 0)
    (heig : (Matrix.fictitiousSpacePrecondInv R B * A) *ᵥ u = μ • u) :
    μ ∈ Set.Icc c_T c_R :=
  Matrix.eigenvalue_mem_Icc_fictitiousSpacePrecondInv_mul hA hB hcT hcR hcont hstab hu heig

/-- **Fictitious Space Lemma (`\label{FSL}`, SPD matrix spectral condition number bound)**:
`sSup (spectrum ℝ (R B⁻¹ Rᵀ A)) / sInf (spectrum ℝ (R B⁻¹ Rᵀ A)) ≤ c_T⁻¹ * c_R` and
`κ₂(A^{1/2} R B⁻¹ Rᵀ A^{1/2}) ≤ c_T⁻¹ * c_R` for `0 < c_T` and `0 ≤ c_R`. -/
theorem fsl_matrix_spectralCond_le {n m : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
    [Fintype m] [DecidableEq m] {R : Matrix n m ℝ} {B : Matrix m m ℝ} {A : Matrix n n ℝ}
    (hA : A.PosDef) (hB : B.PosDef) {c_T c_R : ℝ} (hcT : 0 < c_T) (hcR : 0 ≤ c_R)
    (hcont : ∀ uD : m → ℝ, (R *ᵥ uD) ⬝ᵥ (A *ᵥ (R *ᵥ uD)) ≤ c_R * (uD ⬝ᵥ (B *ᵥ uD)))
    (hstab : ∀ u : n → ℝ, ∃ uD : m → ℝ, R *ᵥ uD = u ∧ c_T * (uD ⬝ᵥ (B *ᵥ uD)) ≤ u ⬝ᵥ (A *ᵥ u)) :
    sSup (spectrum ℝ (Matrix.fictitiousSpacePrecondInv R B * A)) /
          sInf (spectrum ℝ (Matrix.fictitiousSpacePrecondInv R B * A)) ≤
        c_T⁻¹ * c_R ∧
      (Matrix.posDef_fictitiousSpaceSymmMatrix hA hB hstab).spectralCond ≤ c_T⁻¹ * c_R :=
  ⟨Matrix.sSup_div_sInf_spectrum_fictitiousSpacePrecondInv_mul_le hA hB hcT hcR hcont hstab,
    Matrix.spectralCond_fictitiousSpaceSymmMatrix_le hA hB hcT hcR hcont hstab⟩

/-- **Counterexample to the transposed filter condition in `\label{Lemma_k0}` (line 220)**:
for `A = I₂`, `Q 0 = [[1, 0], [0, 0]]`, and `Q 1 = [[0, 1], [0, 0]]`, we have `Q j * A * (Q i)ᵀ = 0`
for all `i ≠ j` so `max_i #{j | Q j * A * (Q i)ᵀ ≠ 0} = 1`, yet for `U 0 = ![1, 0]` and
`U 1 = ![0, 1]`, `(∑ i, Q i *ᵥ U i)ᵀ A (∑ i, Q i *ᵥ U i) = 4 > 1 * (1 + 1) = 2`. -/
theorem exists_not_lemma_k0_with_transposed_filter :
    ∃ (A : Matrix (Fin 2) (Fin 2) ℝ) (Q : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ)
      (U : Fin 2 → Fin 2 → ℝ),
      A.PosDef ∧
      (∀ i j : Fin 2, i ≠ j → Q j * A * (Q i)ᵀ = 0) ∧
      (∑ i, Q i *ᵥ U i) ⬝ᵥ (A *ᵥ ∑ i, Q i *ᵥ U i) >
        (1 : ℝ) * ∑ i, U i ⬝ᵥ (((Q i)ᵀ * A * Q i) *ᵥ U i) := by
  let Q : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ := fun i ↦
    Matrix.of fun r c ↦ if r = 0 ∧ c = i then 1 else 0
  let U : Fin 2 → Fin 2 → ℝ := fun i ↦ Pi.single i 1
  refine ⟨(1 : Matrix (Fin 2) (Fin 2) ℝ), Q, U, Matrix.PosDef.one, ?_, ?_⟩
  · intro i j hij
    ext r c
    fin_cases i <;> fin_cases j <;> fin_cases r <;> fin_cases c <;>
      first | exact (hij rfl).elim | simp [Q, Matrix.mul_apply]
  · have hsum : (∑ i : Fin 2, Q i *ᵥ U i) = ![2, 0] := by
      ext r; fin_cases r <;> simp [Q, U]
    have hdiag0 : U 0 ⬝ᵥ (((Q 0)ᵀ * (1 : Matrix (Fin 2) (Fin 2) ℝ) * Q 0) *ᵥ U 0) = 1 := by
      simp [Q, U, Matrix.mulVec, dotProduct, Matrix.mul_apply]
    have hdiag1 : U 1 ⬝ᵥ (((Q 1)ᵀ * (1 : Matrix (Fin 2) (Fin 2) ℝ) * Q 1) *ᵥ U 1) = 1 := by
      simp [Q, U, Matrix.mulVec, dotProduct, Matrix.mul_apply]
    rw [hsum, Matrix.one_mulVec, Fin.sum_univ_two, hdiag0, hdiag1]
    simp [dotProduct, Fin.sum_univ_two]
    norm_num

end FictitiousSpaceLemma

/-! ### 2. Fictitious Product Space `H_D`, Block Matrix `B_D`, and Transfer `\mathcal{R}_{AS}` -/

section ProductSpaceAndTransfer

/-- Embed a pair `(U₀, (U_i)_{i ∈ ι})` into the product space `H_D = ℝ^{n₀} × ∏_i ℝ^{m_i}`
(`\eqref{eq:H_D}`), indexed by `n₀ ⊕ Σ i : ι, m i`. -/
def fictitiousVec {ι n₀ : Type*} {m : ι → Type*} (U₀ : n₀ → ℝ) (U : ∀ i, m i → ℝ) :
    (n₀ ⊕ Σ i : ι, m i) → ℝ :=
  Sum.elim U₀ fun p ↦ U p.1 p.2

@[simp, grind =]
theorem fictitiousVec_inl {ι n₀ : Type*} {m : ι → Type*} (U₀ : n₀ → ℝ) (U : ∀ i, m i → ℝ)
    (k : n₀) :
    fictitiousVec U₀ U (Sum.inl k) = U₀ k := by
  rfl

@[simp, grind =]
theorem fictitiousVec_inr {ι n₀ : Type*} {m : ι → Type*} (U₀ : n₀ → ℝ) (U : ∀ i, m i → ℝ)
    (p : Σ i : ι, m i) :
    fictitiousVec U₀ U (Sum.inr p) = U p.1 p.2 := by
  rfl

/-- Every vector `U_D : (n₀ ⊕ Σ i : ι, m i) → ℝ` decomposes uniquely as `fictitiousVec U₀ U`. -/
theorem fictitiousVec_surjective {ι n₀ : Type*} {m : ι → Type*}
    (U_D : (n₀ ⊕ Σ i : ι, m i) → ℝ) :
    ∃ (U₀ : n₀ → ℝ) (U : ∀ i, m i → ℝ), fictitiousVec U₀ U = U_D := by
  refine ⟨fun k ↦ U_D (Sum.inl k), fun i j ↦ U_D (Sum.inr ⟨i, j⟩), ?_⟩
  ext (k | ⟨i, j⟩) <;> rfl

/-- The block-diagonal preconditioner operator `B_D` on `H_D = ℝ^{n₀} × ∏_i ℝ^{m_i}`
representing the bilinear form `b(𝒰, 𝒱) = (E U₀, V₀) + ∑_i (A_i U_i, V_i)` (`\eqref{eq:b}`). -/
noncomputable def fictitiousBlockMatrix {ι n n₀ : Type*} {m : ι → Type*}
    [DecidableEq ι] [Fintype n]
    (A : Matrix n n ℝ) (R : ∀ i, Matrix (m i) n ℝ) (Z : Matrix n n₀ ℝ) :
    Matrix (n₀ ⊕ Σ i : ι, m i) (n₀ ⊕ Σ i : ι, m i) ℝ :=
  Matrix.fromBlocks (coarseGalerkinMatrix A Z) 0 0
    (Matrix.blockDiagonal' fun i ↦ localDirichletMatrix A R i)

theorem fictitiousBlockMatrix_def {ι n n₀ : Type*} {m : ι → Type*}
    [DecidableEq ι] [Fintype n]
    (A : Matrix n n ℝ) (R : ∀ i, Matrix (m i) n ℝ) (Z : Matrix n n₀ ℝ) :
    fictitiousBlockMatrix A R Z =
      Matrix.fromBlocks (coarseGalerkinMatrix A Z) 0 0
        (Matrix.blockDiagonal' fun i ↦ localDirichletMatrix A R i) := by
  rfl

/-- Evaluation of the bilinear form `b(𝒰, 𝒱) = (E U₀, V₀) + ∑_i (A_i U_i, V_i)` (`\eqref{eq:b}`)
on `H_D`. -/
theorem fictitiousBlockMatrix_bilin {ι n n₀ : Type*} {m : ι → Type*}
    [Fintype ι] [DecidableEq ι] [Fintype n] [Fintype n₀] [∀ i, Fintype (m i)]
    (A : Matrix n n ℝ) (R : ∀ i, Matrix (m i) n ℝ) (Z : Matrix n n₀ ℝ)
    (U₀ V₀ : n₀ → ℝ) (U V : ∀ i, m i → ℝ) :
    fictitiousVec U₀ U ⬝ᵥ (fictitiousBlockMatrix A R Z *ᵥ fictitiousVec V₀ V) =
      U₀ ⬝ᵥ (coarseGalerkinMatrix A Z *ᵥ V₀) +
        ∑ i, U i ⬝ᵥ (localDirichletMatrix A R i *ᵥ V i) := by
  rw [fictitiousBlockMatrix_def]
  simp only [dotProduct, Fintype.sum_sum_type, Fintype.sum_sigma, Matrix.mulVec,
    fictitiousVec_inl, fictitiousVec_inr, Matrix.fromBlocks_apply₁₁,
    Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂,
    Matrix.zero_apply, zero_mul, Finset.sum_const_zero, add_zero, zero_add,
    Matrix.blockDiagonal'_apply]
  refine congrArg₂ (· + ·) rfl ?_
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  congr 1
  rw [Finset.sum_eq_single i]
  · simp
  · intro i' _ hi'
    rw [Finset.sum_eq_zero]
    intro j' _
    simp [Ne.symm hi']
  · intro hmem
    exact False.elim (hmem (Finset.mem_univ i))

/-- Evaluation of the quadratic form `b(𝒰, 𝒰) = (E U₀, U₀) + ∑_i (A_i U_i, U_i)`. -/
theorem fictitiousBlockMatrix_quadForm {ι n n₀ : Type*} {m : ι → Type*}
    [Fintype ι] [DecidableEq ι] [Fintype n] [Fintype n₀] [∀ i, Fintype (m i)]
    (A : Matrix n n ℝ) (R : ∀ i, Matrix (m i) n ℝ) (Z : Matrix n n₀ ℝ)
    (U₀ : n₀ → ℝ) (U : ∀ i, m i → ℝ) :
    fictitiousVec U₀ U ⬝ᵥ (fictitiousBlockMatrix A R Z *ᵥ fictitiousVec U₀ U) =
      U₀ ⬝ᵥ (coarseGalerkinMatrix A Z *ᵥ U₀) +
        ∑ i, U i ⬝ᵥ (localDirichletMatrix A R i *ᵥ U i) :=
  fictitiousBlockMatrix_bilin A R Z U₀ U₀ U U

private lemma posDef_fromBlocks_diag {p q : Type*} {A : Matrix p p ℝ} (hA : A.PosDef)
    {B : Matrix q q ℝ} (hB : B.PosDef) : (Matrix.fromBlocks A 0 0 B).PosDef := by
  have h0 : (0 : Matrix p p ℝ).PosSemidef := Matrix.PosSemidef.zero
  have h := posDef_maxwellBlockPrecondMatrix h0 hA hB zero_lt_one
  simpa [maxwellBlockPrecondMatrix_def, discretePositiveMaxwellMatrix_def] using h

private lemma posDef_blockDiagonal' {ι : Type*} {m : ι → Type*} [DecidableEq ι]
    {B : ∀ i, Matrix (m i) (m i) ℝ} (hB : ∀ i, (B i).PosDef) :
    (Matrix.blockDiagonal' B).PosDef := by
  classical
  refine ⟨?_, fun x hx ↦ ?_⟩
  · ext ⟨i, a⟩ ⟨j, b⟩
    simp only [Matrix.conjTranspose_apply, Matrix.blockDiagonal'_apply]
    split_ifs with h1 h2 h2
    · subst h1
      exact congr_fun (congr_fun (hB j).1 a) b
    · exact absurd h1.symm h2
    · exact absurd h2.symm h1
    · simp
  · have hsplit :
        x.sum (fun p xp ↦ x.sum fun q xq ↦ star xp * Matrix.blockDiagonal' B p q * xq) =
          ∑ i ∈ x.support.image Sigma.fst,
            (x.comapDomain (Sigma.mk i) (sigma_mk_injective.injOn)).sum (fun a xa ↦
              (x.comapDomain (Sigma.mk i) (sigma_mk_injective.injOn)).sum fun b xb ↦
                star xa * B i a b * xb) := by
      let I : Finset ι := x.support.image Sigma.fst
      let S : ∀ i : ι, Finset (m i) :=
        fun i ↦ x.support.preimage (Sigma.mk i) (sigma_mk_injective.injOn)
      have hsupp : x.support ⊆ I.biUnion fun i ↦ (S i).map ⟨Sigma.mk i, sigma_mk_injective⟩ := by
        intro ⟨i, a⟩ hp
        refine Finset.mem_biUnion.mpr ⟨i, Finset.mem_image.mpr ⟨⟨i, a⟩, hp, rfl⟩, ?_⟩
        exact Finset.mem_map.mpr ⟨a, Finset.mem_preimage.mpr hp, rfl⟩
      have houter :
          x.sum (fun p xp ↦ x.sum fun q xq ↦ star xp * Matrix.blockDiagonal' B p q * xq) =
            ∑ p ∈ I.biUnion (fun i ↦ (S i).map ⟨Sigma.mk i, sigma_mk_injective⟩),
              ∑ q ∈ I.biUnion (fun i ↦ (S i).map ⟨Sigma.mk i, sigma_mk_injective⟩),
                star (x p) * Matrix.blockDiagonal' B p q * x q := by
        rw [Finsupp.sum_of_support_subset x hsupp _ (fun _ _ ↦ by simp)]
        refine Finset.sum_congr rfl fun p _ ↦ ?_
        rw [Finsupp.sum_of_support_subset x hsupp _ (fun _ _ ↦ by simp)]
      have hdisj : Set.PairwiseDisjoint (↑I : Set ι)
          (fun i ↦ (S i).map ⟨Sigma.mk i, sigma_mk_injective⟩) := by
        intro i _ j _ hij
        dsimp only [Function.onFun]
        rw [Finset.disjoint_left]
        rintro _ hp1 hp2
        rcases Finset.mem_map.mp hp1 with ⟨a, _, rfl⟩
        rcases Finset.mem_map.mp hp2 with ⟨b, _, h⟩
        exact hij (Sigma.mk.inj h).1.symm
      rw [houter, Finset.sum_biUnion hdisj]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.sum_map]
      simp only [Function.Embedding.coeFn_mk]
      have hinner : ∀ a ∈ S i,
          (∑ q ∈ I.biUnion (fun j ↦ (S j).map ⟨Sigma.mk j, sigma_mk_injective⟩),
            star (x ⟨i, a⟩) * Matrix.blockDiagonal' B ⟨i, a⟩ q * x q) =
          ∑ b ∈ S i, star (x ⟨i, a⟩) * B i a b * x ⟨i, b⟩ := by
        intro a _
        rw [Finset.sum_biUnion hdisj, Finset.sum_eq_single i]
        · rw [Finset.sum_map]
          refine Finset.sum_congr rfl fun b _ ↦ ?_
          simp [Matrix.blockDiagonal'_apply]
        · intro j _ hji
          rw [Finset.sum_map, Finset.sum_eq_zero]
          intro b _
          simp [Matrix.blockDiagonal'_apply, Ne.symm hji]
        · intro hi_not
          exact False.elim (hi_not (by
            have ha : ⟨i, a⟩ ∈ x.support := Finset.mem_preimage.mp ‹a ∈ S i›
            exact Finset.mem_image.mpr ⟨⟨i, a⟩, ha, rfl⟩))
      rw [Finset.sum_congr rfl hinner]
      have hcomap_supp : (x.comapDomain (Sigma.mk i) sigma_mk_injective.injOn).support = S i := by
        ext a; simp [S]
      rw [Finsupp.sum, hcomap_supp]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [Finsupp.sum, hcomap_supp]
      rfl
    rw [hsplit]
    have hex : ∃ i ∈ x.support.image Sigma.fst,
        x.comapDomain (Sigma.mk i) sigma_mk_injective.injOn ≠ 0 := by
      obtain ⟨⟨i, a⟩, hp⟩ := Finsupp.support_nonempty_iff.mpr hx
      refine ⟨i, Finset.mem_image.mpr ⟨⟨i, a⟩, hp, rfl⟩, fun h0 ↦ ?_⟩
      have ha0 : x ⟨i, a⟩ = 0 := DFunLike.congr_fun h0 a
      exact Finsupp.mem_support_iff.mp hp ha0
    obtain ⟨i₀, hi₀I, hi₀_ne⟩ := hex
    refine Finset.sum_pos' (fun i _ ↦ (hB i).posSemidef.2 _) ⟨i₀, hi₀I, (hB i₀).2 hi₀_ne⟩

/-- When `A` is SPD, `Z` has injective columns, and each `R i` is surjective, the block
preconditioner matrix `B_D` on `H_D` is symmetric positive definite. -/
theorem posDef_fictitiousBlockMatrix {ι n n₀ : Type*} {m : ι → Type*}
    [DecidableEq ι] [Fintype n] [Fintype n₀] [∀ i, Finite (m i)]
    {A : Matrix n n ℝ} (hA : A.PosDef) {R : ∀ i, Matrix (m i) n ℝ}
    (hR : ∀ i, Function.Surjective (R i).mulVecLin)
    {Z : Matrix n n₀ ℝ} (hZ_inj : Function.Injective Z.mulVecLin) :
    (fictitiousBlockMatrix A R Z).PosDef := by
  have := fun i ↦ Fintype.ofFinite (m i)
  exact posDef_fromBlocks_diag (posDef_coarseGalerkinMatrix hA hZ_inj)
    (posDef_blockDiagonal' fun i ↦ posDef_localDirichletMatrix hA (hR i))

/-- Explicit block-diagonal formula for `B_D⁻¹` when `B_D` is positive definite. -/
theorem fictitiousBlockMatrix_inv {ι n n₀ : Type*} {m : ι → Type*}
    [Fintype ι] [DecidableEq ι] [Fintype n] [Fintype n₀] [DecidableEq n₀]
    [∀ i, Fintype (m i)] [∀ i, DecidableEq (m i)]
    {A : Matrix n n ℝ} (hA : A.PosDef) {R : ∀ i, Matrix (m i) n ℝ}
    (hR : ∀ i, Function.Surjective (R i).mulVecLin)
    {Z : Matrix n n₀ ℝ} (hZ_inj : Function.Injective Z.mulVecLin) :
    (fictitiousBlockMatrix A R Z)⁻¹ =
      Matrix.fromBlocks (coarseGalerkinMatrix A Z)⁻¹ 0 0
        (Matrix.blockDiagonal' fun i ↦ (localDirichletMatrix A R i)⁻¹) := by
  have hBD := posDef_fictitiousBlockMatrix hA hR hZ_inj
  have hE_unit : IsUnit (coarseGalerkinMatrix A Z).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (posDef_coarseGalerkinMatrix hA hZ_inj).isUnit
  have hAi_unit : ∀ i, IsUnit (localDirichletMatrix A R i).det := fun i ↦
    (Matrix.isUnit_iff_isUnit_det _).mp (posDef_localDirichletMatrix hA (hR i)).isUnit
  refine Matrix.inv_eq_right_inv ?_
  rw [fictitiousBlockMatrix_def]
  ext (r1 | ⟨i1, a1⟩) (c1 | ⟨j1, b1⟩)
  · simp only [Matrix.mul_apply, Fintype.sum_sum_type, Matrix.fromBlocks_apply₁₁,
      Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.zero_apply,
      mul_zero, Finset.sum_const_zero, add_zero]
    have hmul := congr_fun (congr_fun (Matrix.mul_nonsing_inv _ hE_unit) r1) c1
    simpa [Matrix.mul_apply, Matrix.one_apply] using hmul
  · simp [Matrix.mul_apply, Fintype.sum_sum_type]
  · simp [Matrix.mul_apply, Fintype.sum_sum_type]
  · simp only [Matrix.mul_apply, Fintype.sum_sum_type, Matrix.fromBlocks_apply₂₁,
      Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₂, Matrix.zero_apply,
      mul_zero, Finset.sum_const_zero, zero_add, Matrix.one_apply,
      Sum.inr.injEq, Sigma.mk.injEq]
    rw [Fintype.sum_sigma]
    simp only [Matrix.blockDiagonal'_apply]
    by_cases hij : i1 = j1
    · subst hij
      rw [Finset.sum_eq_single i1]
      · simp only [↓reduceDIte]
        have hmul := congr_fun (congr_fun
          (Matrix.mul_nonsing_inv _ (hAi_unit i1)) a1) b1
        simpa [Matrix.mul_apply, Matrix.one_apply] using hmul
      · intro k _ hki
        rw [Finset.sum_eq_zero]
        intro d _
        simp [Ne.symm hki]
      · intro hmem
        exact False.elim (hmem (Finset.mem_univ i1))
    · rw [Finset.sum_eq_zero]
      · simp [hij]
      · intro k _
        rw [Finset.sum_eq_zero]
        intro d _
        by_cases hki : i1 = k
        · subst hki; simp [hij]
        · simp [hki]

/-- The two-level additive Schwarz transfer matrix `\mathcal{R}_{AS} : H_D → ℝⁿ`
(`\eqref{eq:RAS}`), mapping `(U₀, (U_i))` to `Z U₀ + (I - P₀) ∑_i R_iᵀ U_i`. -/
noncomputable def asTransferMatrix {ι n n₀ : Type*} {m : ι → Type*}
    [Fintype n] [DecidableEq n] [Fintype n₀] [DecidableEq n₀]
    (A : Matrix n n ℝ) (R : ∀ i, Matrix (m i) n ℝ) (Z : Matrix n n₀ ℝ) :
    Matrix n (n₀ ⊕ Σ i : ι, m i) ℝ :=
  Matrix.of fun r ↦
    Sum.elim (fun k ↦ Z r k)
      (fun p ↦ (((1 - coarseOrthProj A Z) * (R p.1)ᵀ : Matrix n (m p.1) ℝ)) r p.2)

theorem asTransferMatrix_def {ι n n₀ : Type*} {m : ι → Type*}
    [Fintype n] [DecidableEq n] [Fintype n₀] [DecidableEq n₀]
    (A : Matrix n n ℝ) (R : ∀ i, Matrix (m i) n ℝ) (Z : Matrix n n₀ ℝ) :
    asTransferMatrix A R Z =
      Matrix.of fun r ↦
        Sum.elim (fun k ↦ Z r k)
          (fun p ↦ (((1 - coarseOrthProj A Z) * (R p.1)ᵀ : Matrix n (m p.1) ℝ)) r p.2) := by
  rfl

private lemma sum_elim_of_mulVec {ι n n₀ : Type*} {m : ι → Type*}
    [Fintype ι] [Fintype n] [Fintype n₀] [∀ i, Fintype (m i)]
    (Z : Matrix n n₀ ℝ) (P : n → n → ℝ) (R : ∀ i, m i → n → ℝ)
    (U₀ : n₀ → ℝ) (U : ∀ i, m i → ℝ) :
    (Matrix.of fun r ↦ Sum.elim (fun k ↦ Z r k)
        (fun p ↦ (Matrix.of P * (Matrix.of (R p.1))ᵀ) r p.2)) *ᵥ
      fictitiousVec U₀ U = Z *ᵥ U₀ + Matrix.of P *ᵥ ∑ i, (Matrix.of (R i))ᵀ *ᵥ U i := by
  ext r
  simp only [Pi.add_apply, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Matrix.of_apply,
    Sum.elim_inl, Sum.elim_inr, fictitiousVec_inl, fictitiousVec_inr]
  refine congrArg₂ (· + ·) rfl ?_
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, Finset.sum_mul]
  refine (Finset.sum_comm (β := ℝ)).trans ?_
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [Fintype.sum_sigma]
  simp only [mul_assoc, ← Finset.mul_sum]
  refine congrArg (fun x : ℝ ↦ P r s * x) ?_
  simp only [Finset.sum_apply, Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.of_apply]

/-- Matrix-vector action `\mathcal{R}_{AS}(𝒰) = Z U₀ + (I - P₀) ∑_i R_iᵀ U_i`
(`\eqref{eq:RAS}`). -/
theorem asTransferMatrix_mulVec {ι n n₀ : Type*} {m : ι → Type*}
    [Fintype ι] [Fintype n] [DecidableEq n] [Fintype n₀] [DecidableEq n₀] [∀ i, Fintype (m i)]
    (A : Matrix n n ℝ) (R : ∀ i, Matrix (m i) n ℝ) (Z : Matrix n n₀ ℝ)
    (U₀ : n₀ → ℝ) (U : ∀ i, m i → ℝ) :
    asTransferMatrix A R Z *ᵥ fictitiousVec U₀ U =
      Z *ᵥ U₀ + (1 - coarseOrthProj A Z) *ᵥ ∑ i, (R i)ᵀ *ᵥ U i := by
  rw [asTransferMatrix_def]
  exact sum_elim_of_mulVec Z (fun r s ↦ (1 - coarseOrthProj A Z) r s)
    (fun i a j ↦ R i a j) U₀ U

private lemma transfer_blockInv_transpose_eq {ι n n₀ : Type*} {m : ι → Type*}
    [Fintype ι] [DecidableEq ι] [Fintype n] [Fintype n₀] [∀ i, Fintype (m i)]
    (Einv : Matrix n₀ n₀ ℝ) (Ainv : ∀ i, m i → m i → ℝ)
    (P : n → n → ℝ) (R : ∀ i, m i → n → ℝ) (Z : Matrix n n₀ ℝ) :
    (Matrix.of fun r ↦ Sum.elim (fun k ↦ Z r k)
        (fun p ↦ (Matrix.of P * (Matrix.of (R p.1))ᵀ) r p.2)) *
      Matrix.fromBlocks Einv 0 0 (Matrix.blockDiagonal' fun i ↦ Matrix.of (Ainv i)) *
      (Matrix.of fun r ↦ Sum.elim (fun k ↦ Z r k)
        (fun p ↦ (Matrix.of P * (Matrix.of (R p.1))ᵀ) r p.2))ᵀ =
      Z * Einv * Zᵀ +
        Matrix.of P * (∑ i, (Matrix.of (R i))ᵀ * Matrix.of (Ainv i) * Matrix.of (R i)) *
          (Matrix.of P)ᵀ := by
  ext r c
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Fintype.sum_sum_type,
    Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁,
    Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, mul_zero, Finset.sum_const_zero,
    add_zero, zero_add, Matrix.of_apply, Sum.elim_inl, Sum.elim_inr, Matrix.add_apply,
    Matrix.sum_apply, Matrix.sum_mul, Matrix.mul_sum]
  refine congrArg₂ (· + ·) rfl ?_
  rw [Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [Matrix.blockDiagonal'_apply]
  have hcollapse :
      (∑ x : m i,
        (∑ p : Σ k : ι, m k,
          (∑ j, P r j * R p.1 p.2 j) *
            (if h : p.1 = i then Matrix.of (Ainv p.1) p.2 (cast (congrArg m h.symm) x) else 0)) *
        (∑ j, P c j * R i x j)) =
      ∑ x : m i, ∑ y : m i,
        (∑ j, P r j * R i y j) * Ainv i y x * (∑ j, P c j * R i x j) := by
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [Fintype.sum_sigma, Finset.sum_eq_single i]
    · simp only [↓reduceDIte, Matrix.of_apply, cast_eq, Finset.sum_mul]
    · intro k _ hki
      rw [Finset.sum_eq_zero]
      intro y _
      simp [hki]
    · intro hmem
      exact False.elim (hmem (Finset.mem_univ i))
  refine hcollapse.trans ?_
  simp only [Finset.sum_mul, Finset.mul_sum]
  refine (Finset.sum_comm (β := ℝ)).trans
    ((Finset.sum_congr rfl fun y _ ↦ Finset.sum_comm (β := ℝ)).trans ?_)
  refine (Finset.sum_comm (β := ℝ)).trans (Finset.sum_congr rfl fun s _ ↦ ?_)
  refine (Finset.sum_comm (β := ℝ)).trans
    ((Finset.sum_congr rfl fun x _ ↦ Finset.sum_comm (β := ℝ)).trans ?_)
  refine (Finset.sum_comm (β := ℝ)).trans (Finset.sum_congr rfl fun t _ ↦ ?_)
  refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_
  ring

/-- **Exact two-level preconditioner identity (lines 496–499)**:
`\mathcal{R}_{AS} B_D⁻¹ \mathcal{R}_{AS}ᵀ = M_{AS,2}⁻¹ = Z E⁻¹ Zᵀ + (I - P₀) M_{AS}⁻¹ (I - P₀ᵀ)`. -/
theorem asPrecondInv_eq_twoLevelASInv {ι n n₀ : Type*} {m : ι → Type*}
    [Fintype ι] [DecidableEq ι] [Fintype n] [DecidableEq n] [Fintype n₀] [DecidableEq n₀]
    [∀ i, Fintype (m i)] [∀ i, DecidableEq (m i)]
    {A : Matrix n n ℝ} (hA : A.PosDef) {R : ∀ i, Matrix (m i) n ℝ}
    (hR : ∀ i, Function.Surjective (R i).mulVecLin)
    {Z : Matrix n n₀ ℝ} (hZ_inj : Function.Injective Z.mulVecLin) :
    Matrix.fictitiousSpacePrecondInv (asTransferMatrix A R Z) (fictitiousBlockMatrix A R Z) =
      twoLevelASInv A R Z := by
  rw [Matrix.fictitiousSpacePrecondInv_def, fictitiousBlockMatrix_inv hA hR hZ_inj,
    asTransferMatrix_def, twoLevelASInv_def, oneLevelASInv_def]
  have h1 : (1 - (coarseOrthProj A Z)ᵀ : Matrix n n ℝ) = (1 - coarseOrthProj A Z)ᵀ := by
    rw [Matrix.transpose_sub, Matrix.transpose_one]
  rw [h1]
  exact transfer_blockInv_transpose_eq (coarseGalerkinMatrix A Z)⁻¹
    (fun i a b ↦ (localDirichletMatrix A R i)⁻¹ a b)
    (fun r s ↦ (1 - coarseOrthProj A Z) r s) (fun i a j ↦ R i a j) Z

end ProductSpaceAndTransfer

/-! ### 3. Surjectivity, Continuity, SNK Stability,
and AS-SNK Condition Number Theorem -/

section SplitNearKernelConvergence

/-- **Lemma (`\label{lem:surj_cont}`, part 1)**: under an algebraic partition of unity, the
transfer operator `\mathcal{R}_{AS}` is surjective (`u = \mathcal{R}_{AS}(U₀, (D_i R_i u)_i)`). -/
theorem surjective_asTransfer {ι n n₀ : Type*} {m : ι → Type*}
    [Fintype ι] [Fintype n] [DecidableEq n] [Fintype n₀] [DecidableEq n₀] [∀ i, Fintype (m i)]
    {A : Matrix n n ℝ} (hA : A.PosDef) {R : ∀ i, Matrix (m i) n ℝ}
    {D : ∀ i, Matrix (m i) (m i) ℝ} (hpou : IsAlgebraicPartitionOfUnity R D)
    {V₀ : Submodule ℝ (n → ℝ)} {Z : Matrix n n₀ ℝ}
    (hZ_inj : Function.Injective Z.mulVecLin) (hZ_range : LinearMap.range Z.mulVecLin = V₀) :
    Function.Surjective (asTransferMatrix A R Z).mulVec := by
  intro u
  have hP0_mem : coarseOrthProj A Z *ᵥ u ∈ V₀ :=
    coarseOrthProj_mulVec_mem hA hZ_inj hZ_range u
  rw [← hZ_range] at hP0_mem
  obtain ⟨U₀, hU₀⟩ := hP0_mem
  change Z *ᵥ U₀ = coarseOrthProj A Z *ᵥ u at hU₀
  refine ⟨fictitiousVec U₀ fun i ↦ D i *ᵥ (R i *ᵥ u), ?_⟩
  rw [asTransferMatrix_mulVec, hU₀, sum_transpose_mul_diag_mul_mulVec hpou u,
    Matrix.sub_mulVec, Matrix.one_mulVec, add_sub_cancel]

/-- **Lemma (`\label{lem:surj_cont}`, part 2)**: continuity bound for `\mathcal{R}_{AS}` with
constant `c_R = k₀` (`ddInteractionMultiplicity A R`), i.e.,
`a(\mathcal{R}_{AS}(𝒰), \mathcal{R}_{AS}(𝒰)) ≤ k₀ b(𝒰, 𝒰)`. -/
theorem asTransfer_continuity_bound {ι n n₀ : Type*} {m : ι → Type*}
    [Fintype ι] [DecidableEq ι] [Fintype n] [DecidableEq n] [Nonempty n]
    [Fintype n₀] [DecidableEq n₀] [∀ i, Fintype (m i)]
    {A : Matrix n n ℝ} (hA : A.PosDef) {R : ∀ i, Matrix (m i) n ℝ}
    {D : ∀ i, Matrix (m i) (m i) ℝ} (hpou : IsAlgebraicPartitionOfUnity R D)
    {V₀ : Submodule ℝ (n → ℝ)} {Z : Matrix n n₀ ℝ}
    (hZ_inj : Function.Injective Z.mulVecLin) (hZ_range : LinearMap.range Z.mulVecLin = V₀)
    (U_D : (n₀ ⊕ Σ i : ι, m i) → ℝ) :
    (asTransferMatrix A R Z *ᵥ U_D) ⬝ᵥ (A *ᵥ (asTransferMatrix A R Z *ᵥ U_D)) ≤
      (ddInteractionMultiplicity A R : ℝ) *
        (U_D ⬝ᵥ (fictitiousBlockMatrix A R Z *ᵥ U_D)) := by
  obtain ⟨U₀, U, rfl⟩ := fictitiousVec_surjective U_D
  have hP0_ZU0 : coarseOrthProj A Z *ᵥ (Z *ᵥ U₀) = Z *ᵥ U₀ := by
    rw [coarseOrthProj_eq_bilinOrthProj hA hZ_inj hZ_range]
    exact Matrix.bilinOrthProj_mulVec_of_mem hA (hZ_range ▸ ⟨U₀, rfl⟩)
  rw [asTransferMatrix_mulVec, fictitiousBlockMatrix_quadForm, ← hP0_ZU0,
    coarseOrthProj_pythagorean hA hZ_inj hZ_range (Z *ᵥ U₀) (∑ i, (R i)ᵀ *ᵥ U i), hP0_ZU0]
  have hcoarse :
      (Z *ᵥ U₀) ⬝ᵥ (A *ᵥ (Z *ᵥ U₀)) = U₀ ⬝ᵥ (coarseGalerkinMatrix A Z *ᵥ U₀) := by
    rw [coarseGalerkinMatrix_def, dotProduct_comm, Matrix.dotProduct_mulVec,
      ← Matrix.mulVec_transpose, dotProduct_comm, Matrix.mulVec_mulVec]
    exact congrArg (U₀ ⬝ᵥ ·) (Matrix.mulVec_mulVec U₀ (Zᵀ * A) Z)
  have horth :
      ((1 - coarseOrthProj A Z) *ᵥ ∑ i, (R i)ᵀ *ᵥ U i) ⬝ᵥ
          (A *ᵥ ((1 - coarseOrthProj A Z) *ᵥ ∑ i, (R i)ᵀ *ᵥ U i)) ≤
        (∑ i, (R i)ᵀ *ᵥ U i) ⬝ᵥ (A *ᵥ ∑ i, (R i)ᵀ *ᵥ U i) :=
    one_sub_coarseOrthProj_energy_le hA hZ_inj hZ_range _
  have hk0_quad :
      (∑ i, (R i)ᵀ *ᵥ U i) ⬝ᵥ (A *ᵥ ∑ i, (R i)ᵀ *ᵥ U i) ≤
        (ddInteractionMultiplicity A R : ℝ) *
          ∑ i, U i ⬝ᵥ (localDirichletMatrix A R i *ᵥ U i) := by
    simpa [ddInteractionMultiplicity_def, localDirichletMatrix_def] using
      lemma_k0_quadratic_bound hA (fun i ↦ (R i)ᵀ) U
  have hk0_ge : (1 : ℝ) ≤ (ddInteractionMultiplicity A R : ℝ) := by
    exact_mod_cast one_le_ddInteractionMultiplicity hA hpou
  have hcoarse_nonneg : 0 ≤ U₀ ⬝ᵥ (coarseGalerkinMatrix A Z *ᵥ U₀) :=
    (posDef_coarseGalerkinMatrix hA hZ_inj).posSemidef.dotProduct_mulVec_nonneg U₀
  nlinarith

/-- The local SNK Rayleigh numerator matrix
`M_j^{SNK} := (I - ξ_{0j}ᵀ) D_j (R_j A R_jᵀ) D_j (I - ξ_{0j})` appearing in
`\eqref{eq:tauOneLevelAS}` and `\eqref{eq:eigAtildeBAS}`. -/
noncomputable def snkLocalOp {ι n : Type*} {m : ι → Type*}
    [Fintype n] [∀ i, Fintype (m i)] [∀ i, DecidableEq (m i)]
    {B : ∀ i, Matrix (m i) (m i) ℝ} (hB : ∀ i, (B i).PosDef)
    (R : ∀ i, Matrix (m i) n ℝ) (D : ∀ i, Matrix (m i) (m i) ℝ)
    (G : Submodule ℝ (n → ℝ)) (A : Matrix n n ℝ) (j : ι) : Matrix (m j) (m j) ℝ :=
  (1 - localOrthProj hB R G j)ᵀ * D j * localDirichletMatrix A R j * D j *
    (1 - localOrthProj hB R G j)

theorem snkLocalOp_def {ι n : Type*} {m : ι → Type*}
    [Fintype n] [∀ i, Fintype (m i)] [∀ i, DecidableEq (m i)]
    {B : ∀ i, Matrix (m i) (m i) ℝ} (hB : ∀ i, (B i).PosDef)
    (R : ∀ i, Matrix (m i) n ℝ) (D : ∀ i, Matrix (m i) (m i) ℝ)
    (G : Submodule ℝ (n → ℝ)) (A : Matrix n n ℝ) (j : ι) :
    snkLocalOp hB R D G A j =
      (1 - localOrthProj hB R G j)ᵀ * D j * localDirichletMatrix A R j * D j *
        (1 - localOrthProj hB R G j) := by
  rfl

/-- Symmetry of `snkLocalOp` when `A` is symmetric and each `D j` is diagonal. -/
theorem isSymm_snkLocalOp {ι n : Type*} {m : ι → Type*}
    [Fintype n] [∀ i, Fintype (m i)] [∀ i, DecidableEq (m i)]
    {B : ∀ i, Matrix (m i) (m i) ℝ} (hB : ∀ i, (B i).PosDef)
    {A : Matrix n n ℝ} (hA : A.IsSymm) (R : ∀ i, Matrix (m i) n ℝ)
    {D : ∀ i, Matrix (m i) (m i) ℝ} (hD : ∀ i a b, a ≠ b → D i a b = 0)
    (G : Submodule ℝ (n → ℝ)) (j : ι) :
    (snkLocalOp hB R D G A j).IsSymm := by
  have hDj : (D j)ᵀ = D j := by
    ext a b
    by_cases hab : a = b
    · subst hab; rfl
    · simp [Matrix.transpose_apply, hD j a b hab, hD j b a (Ne.symm hab)]
  have hAj : (localDirichletMatrix A R j).IsSymm := by
    rw [Matrix.IsSymm, localDirichletMatrix_def, Matrix.transpose_mul, Matrix.transpose_mul,
      Matrix.transpose_transpose, hA.eq, Matrix.mul_assoc]
  rw [Matrix.IsSymm, snkLocalOp_def]
  simp only [Matrix.transpose_mul, Matrix.transpose_transpose, hDj, hAj.eq, Matrix.mul_assoc]

private lemma dotProduct_mulVec_adj {p q : Type*} [Fintype p] [Fintype q]
    (M : Matrix p q ℝ) (x : q → ℝ) (y : p → ℝ) :
    y ⬝ᵥ (M *ᵥ x) = (Mᵀ *ᵥ y) ⬝ᵥ x := by
  simp only [dotProduct, Matrix.mulVec, Matrix.transpose_apply, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
  ring

/-- Positive semidefiniteness of `snkLocalOp` when `A` is positive semidefinite and `D j` is
diagonal. -/
theorem posSemidef_snkLocalOp {ι n : Type*} {m : ι → Type*}
    [Fintype n] [∀ i, Fintype (m i)] [∀ i, DecidableEq (m i)]
    {B : ∀ i, Matrix (m i) (m i) ℝ} (hB : ∀ i, (B i).PosDef)
    {A : Matrix n n ℝ} (hA : A.PosSemidef) (R : ∀ i, Matrix (m i) n ℝ)
    {D : ∀ i, Matrix (m i) (m i) ℝ} (hD : ∀ i a b, a ≠ b → D i a b = 0)
    (G : Submodule ℝ (n → ℝ)) (j : ι) :
    (snkLocalOp hB R D G A j).PosSemidef := by
  have hsym := isSymm_snkLocalOp hB hA.isHermitian.isSymm R hD G j
  have hDj : (D j)ᵀ = D j := by
    ext a b
    by_cases hab : a = b
    · subst hab; rfl
    · simp [Matrix.transpose_apply, hD j a b hab, hD j b a (Ne.symm hab)]
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (Matrix.isHermitian_iff_isSymm.mpr hsym)
    fun v ↦ ?_
  simp only [star_trivial]
  have heq : v ⬝ᵥ (snkLocalOp hB R D G A j *ᵥ v) =
      ((R j)ᵀ *ᵥ (D j *ᵥ ((1 - localOrthProj hB R G j) *ᵥ v))) ⬝ᵥ
        (A *ᵥ ((R j)ᵀ *ᵥ (D j *ᵥ ((1 - localOrthProj hB R G j) *ᵥ v)))) := by
    rw [snkLocalOp_def, localDirichletMatrix_def]
    set P := 1 - localOrthProj hB R G j
    rw [Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_assoc,
      ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
      ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
      dotProduct_mulVec_adj Pᵀ, Matrix.transpose_transpose,
      dotProduct_mulVec_adj (D j), hDj,
      dotProduct_mulVec_adj (R j)]
  rw [heq]
  exact hA.dotProduct_mulVec_nonneg _

/-- The one-level SNK generalized Rayleigh constant `\tau_0` (`\eqref{eq:tauOneLevelAS}`),
defined as the supremum over `j` of the guarded pencil Rayleigh maximum
`Matrix.pencilMaxRayleigh (snkLocalOp hB R D G A j) (ANeu j)`. -/
noncomputable def snkTau0 {ι n : Type*} {m : ι → Type*}
    [Fintype n] [∀ i, Fintype (m i)] [∀ i, DecidableEq (m i)]
    {B : ∀ i, Matrix (m i) (m i) ℝ} (hB : ∀ i, (B i).PosDef)
    (R : ∀ i, Matrix (m i) n ℝ) (D : ∀ i, Matrix (m i) (m i) ℝ)
    (G : Submodule ℝ (n → ℝ)) (A : Matrix n n ℝ) (ANeu : ∀ i, Matrix (m i) (m i) ℝ) : ℝ :=
  sSup (Set.range fun j : ι ↦ Matrix.pencilMaxRayleigh (snkLocalOp hB R D G A j) (ANeu j))

theorem snkTau0_def {ι n : Type*} {m : ι → Type*}
    [Fintype n] [∀ i, Fintype (m i)] [∀ i, DecidableEq (m i)]
    {B : ∀ i, Matrix (m i) (m i) ℝ} (hB : ∀ i, (B i).PosDef)
    (R : ∀ i, Matrix (m i) n ℝ) (D : ∀ i, Matrix (m i) (m i) ℝ)
    (G : Submodule ℝ (n → ℝ)) (A : Matrix n n ℝ) (ANeu : ∀ i, Matrix (m i) (m i) ℝ) :
    snkTau0 hB R D G A ANeu =
      sSup (Set.range fun j : ι ↦ Matrix.pencilMaxRayleigh (snkLocalOp hB R D G A j) (ANeu j)) := by
  rfl

/-- Nonnegativity `0 ≤ \tau_0` when `A` is positive semidefinite, `A_j^{\mathrm{Neu}}` are positive
definite, and `D_j` are diagonal. -/
theorem snkTau0_nonneg {ι n : Type*} {m : ι → Type*}
    [Finite ι] [Fintype n] [∀ i, Fintype (m i)] [∀ i, DecidableEq (m i)]
    {B : ∀ i, Matrix (m i) (m i) ℝ} (hB : ∀ i, (B i).PosDef)
    {A : Matrix n n ℝ} (hA : A.PosSemidef) (R : ∀ i, Matrix (m i) n ℝ)
    {D : ∀ i, Matrix (m i) (m i) ℝ} (hD : ∀ i a b, a ≠ b → D i a b = 0)
    (G : Submodule ℝ (n → ℝ)) {ANeu : ∀ i, Matrix (m i) (m i) ℝ}
    (hANeu : ∀ i, (ANeu i).PosDef) :
    0 ≤ snkTau0 hB R D G A ANeu := by
  rcases isEmpty_or_nonempty ι with hemp | ⟨⟨j₀⟩⟩
  · rw [snkTau0_def, Set.range_eq_empty_iff.mpr hemp, Real.sSup_empty]
  · rw [snkTau0_def]
    refine le_trans
      (Matrix.pencilMaxRayleigh_nonneg_of_posSemidef (hANeu j₀)
        (posSemidef_snkLocalOp hB hA R hD G j₀)) ?_
    exact le_csSup (Set.finite_range _).bddAbove ⟨j₀, rfl⟩

/-- Local SNK Rayleigh bound
`(R_j A R_j^T D_j (I - \xi_{0j}) v) \cdot (D_j (I - \xi_{0j}) v)`
`\le \tau_0 (A_j^{\mathrm{Neu}} v \cdot v)` (`\eqref{eq:tauOneLevelAS}`). -/
theorem dotProduct_snkLocalOp_le_snkTau0 {ι n : Type*} {m : ι → Type*}
    [Finite ι] [Fintype n] [∀ i, Fintype (m i)] [∀ i, DecidableEq (m i)]
    {B : ∀ i, Matrix (m i) (m i) ℝ} (hB : ∀ i, (B i).PosDef)
    {A : Matrix n n ℝ} (hA : A.PosSemidef) (R : ∀ i, Matrix (m i) n ℝ)
    {D : ∀ i, Matrix (m i) (m i) ℝ} (hD : ∀ i a b, a ≠ b → D i a b = 0)
    (G : Submodule ℝ (n → ℝ)) {ANeu : ∀ i, Matrix (m i) (m i) ℝ}
    (hANeu : ∀ i, (ANeu i).PosDef) (j : ι) (v : m j → ℝ) :
    (D j *ᵥ ((1 - localOrthProj hB R G j) *ᵥ v)) ⬝ᵥ
        (localDirichletMatrix A R j *ᵥ (D j *ᵥ ((1 - localOrthProj hB R G j) *ᵥ v))) ≤
      snkTau0 hB R D G A ANeu * (v ⬝ᵥ (ANeu j *ᵥ v)) := by
  have hDj : (D j)ᵀ = D j := by
    ext a b
    by_cases hab : a = b
    · subst hab; rfl
    · simp [Matrix.transpose_apply, hD j a b hab, hD j b a (Ne.symm hab)]
  have hrew :
      (D j *ᵥ ((1 - localOrthProj hB R G j) *ᵥ v)) ⬝ᵥ
          (localDirichletMatrix A R j *ᵥ (D j *ᵥ ((1 - localOrthProj hB R G j) *ᵥ v))) =
        v ⬝ᵥ (snkLocalOp hB R D G A j *ᵥ v) := by
    rw [snkLocalOp_def, Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_assoc,
      ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
      ← Matrix.mulVec_mulVec,
      dotProduct_mulVec_adj (1 - localOrthProj hB R G j)ᵀ, Matrix.transpose_transpose,
      dotProduct_mulVec_adj (D j), hDj]
  rw [hrew]
  have h1 := Matrix.dotProduct_mulVec_le_pencilMaxRayleigh_of_posSemidef (hANeu j)
    (posSemidef_snkLocalOp hB hA R hD G j) v
  have h2 : Matrix.pencilMaxRayleigh (snkLocalOp hB R D G A j) (ANeu j) ≤
      snkTau0 hB R D G A ANeu :=
    le_csSup (Set.finite_range _).bddAbove ⟨j, rfl⟩
  have hnonneg : 0 ≤ v ⬝ᵥ (ANeu j *ᵥ v) := (hANeu j).posSemidef.dotProduct_mulVec_nonneg v
  exact h1.trans (mul_le_mul_of_nonneg_right h2 hnonneg)

/-- The stability constant `c_T := (1 + k₁ τ)⁻¹` (`\eqref{eq:c_T}`, `\eqref{eq:c_T-GenEO}`). -/
noncomputable def snkStabilityConst (k₁ : ℕ) (τ : ℝ) : ℝ :=
  (1 + (k₁ : ℝ) * τ)⁻¹

theorem snkStabilityConst_def (k₁ : ℕ) (τ : ℝ) :
    snkStabilityConst k₁ τ = (1 + (k₁ : ℝ) * τ)⁻¹ := by
  rfl

/-- Positivity `0 < c_T` whenever `0 ≤ τ`. -/
theorem snkStabilityConst_pos (k₁ : ℕ) {τ : ℝ} (hτ : 0 ≤ τ) :
    0 < snkStabilityConst k₁ τ := by
  rw [snkStabilityConst_def]
  have : 0 < 1 + (k₁ : ℝ) * τ := by positivity
  exact inv_pos.mpr this

/-- **Lemma**: stable decomposition for `\mathcal{R}_{AS}` whenever
`splitNearKernelSpace R D G ≤ V₀`, with constant `c_T = (1 + k₁ τ₀)⁻¹` (`\eqref{eq:c_T}`). -/
theorem asSNK_stable_decomposition {ι n n₀ Elem : Type*} {m : ι → Type*}
    [Fintype ι] [DecidableEq ι] [Fintype n] [DecidableEq n] [Fintype n₀] [DecidableEq n₀]
    [Fintype Elem] [∀ i, Fintype (m i)] [∀ i, DecidableEq (m i)]
    {A : Matrix n n ℝ} (hA : A.PosDef) {B : ∀ i, Matrix (m i) (m i) ℝ}
    (hB : ∀ i, (B i).PosDef) {R : ∀ i, Matrix (m i) n ℝ}
    {D : ∀ i, Matrix (m i) (m i) ℝ} (hpou : IsAlgebraicPartitionOfUnity R D)
    {ANeu : ∀ i, Matrix (m i) (m i) ℝ} (hANeu : ∀ i, (ANeu i).PosDef)
    {elemMat : Elem → Matrix n n ℝ} (helem : ∀ K, (elemMat K).PosSemidef)
    (hA_asm : A = ∑ K : Elem, elemMat K) (subElems : ι → Finset Elem)
    (hANeu_asm : ∀ i, (R i)ᵀ * ANeu i * R i = ∑ K ∈ subElems i, elemMat K)
    (G : Submodule ℝ (n → ℝ)) {V₀ : Submodule ℝ (n → ℝ)} {Z : Matrix n n₀ ℝ}
    (hZ_inj : Function.Injective Z.mulVecLin) (hZ_range : LinearMap.range Z.mulVecLin = V₀)
    (hVG_le : splitNearKernelSpace R D G ≤ V₀) (u : n → ℝ) :
    ∃ U_D : (n₀ ⊕ Σ i : ι, m i) → ℝ,
      asTransferMatrix A R Z *ᵥ U_D = u ∧
        snkStabilityConst (subdomainIntersectionMultiplicity subElems)
            (snkTau0 hB R D G A ANeu) *
          (U_D ⬝ᵥ (fictitiousBlockMatrix A R Z *ᵥ U_D)) ≤ u ⬝ᵥ (A *ᵥ u) := by
  have hP0_mem : coarseOrthProj A Z *ᵥ u ∈ V₀ :=
    coarseOrthProj_mulVec_mem hA hZ_inj hZ_range u
  rw [← hZ_range] at hP0_mem
  obtain ⟨U₀, hU₀⟩ := hP0_mem
  change Z *ᵥ U₀ = coarseOrthProj A Z *ᵥ u at hU₀
  let U : ∀ i, m i → ℝ := fun i ↦ D i *ᵥ ((1 - localOrthProj hB R G i) *ᵥ (R i *ᵥ u))
  refine ⟨fictitiousVec U₀ U, ?_, ?_⟩
  · rw [asTransferMatrix_mulVec]
    have hsplit_sum :
        (∑ i, (R i)ᵀ *ᵥ (D i *ᵥ (R i *ᵥ u))) =
          (∑ i, (R i)ᵀ *ᵥ U i) +
            ∑ i, (R i)ᵀ *ᵥ (D i *ᵥ (localOrthProj hB R G i *ᵥ (R i *ᵥ u))) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [U, Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.mulVec_sub, sub_add_cancel]
    have hVG_mem :
        (∑ i, (R i)ᵀ *ᵥ (D i *ᵥ (localOrthProj hB R G i *ᵥ (R i *ᵥ u)))) ∈ V₀ := by
      refine hVG_le (Submodule.sum_mem _ fun i _ ↦ ?_)
      apply transpose_mul_diag_mul_mem_splitNearKernelSpace
      exact Matrix.bilinOrthProj_mulVec_mem (hB i) (localNearKernel R G i) (R i *ᵥ u)
    have hkill :
        (1 - coarseOrthProj A Z) *ᵥ
            (∑ i, (R i)ᵀ *ᵥ (D i *ᵥ (localOrthProj hB R G i *ᵥ (R i *ᵥ u)))) = 0 :=
      one_sub_coarseOrthProj_mulVec_of_mem hA hZ_inj hZ_range hVG_mem
    have hu_pou := sum_transpose_mul_diag_mul_mulVec hpou u
    rw [hsplit_sum] at hu_pou
    have hproj_pou := congrArg (fun x ↦ (1 - coarseOrthProj A Z) *ᵥ x) hu_pou
    rw [Matrix.mulVec_add, hkill, add_zero] at hproj_pou
    calc
      Z *ᵥ U₀ + (1 - coarseOrthProj A Z) *ᵥ ∑ i, (R i)ᵀ *ᵥ U i
        = coarseOrthProj A Z *ᵥ u + (1 - coarseOrthProj A Z) *ᵥ u := by rw [hU₀, hproj_pou]
      _ = u := by rw [Matrix.sub_mulVec, Matrix.one_mulVec, add_sub_cancel]
  · rw [fictitiousBlockMatrix_quadForm]
    set k₁ := subdomainIntersectionMultiplicity subElems
    set τ₀ := snkTau0 hB R D G A ANeu
    have hτ₀_nonneg : 0 ≤ τ₀ := snkTau0_nonneg hB hA.posSemidef R hpou.1 G hANeu
    have hcT_pos : 0 < snkStabilityConst k₁ τ₀ := snkStabilityConst_pos k₁ hτ₀_nonneg
    have hcoarse :
        U₀ ⬝ᵥ (coarseGalerkinMatrix A Z *ᵥ U₀) ≤ u ⬝ᵥ (A *ᵥ u) := by
      have heq :
          U₀ ⬝ᵥ (coarseGalerkinMatrix A Z *ᵥ U₀) =
            (coarseOrthProj A Z *ᵥ u) ⬝ᵥ (A *ᵥ (coarseOrthProj A Z *ᵥ u)) := by
        rw [← hU₀, coarseGalerkinMatrix_def, Matrix.mul_assoc, ← Matrix.mulVec_mulVec,
          ← Matrix.mulVec_mulVec, dotProduct_mulVec_adj Zᵀ, Matrix.transpose_transpose]
      rw [heq]
      exact coarseOrthProj_energy_le hA hZ_inj hZ_range u
    have hlocal :
        ∑ i, U i ⬝ᵥ (localDirichletMatrix A R i *ᵥ U i) ≤
          (k₁ : ℝ) * τ₀ * (u ⬝ᵥ (A *ᵥ u)) := by
      calc
        ∑ i, U i ⬝ᵥ (localDirichletMatrix A R i *ᵥ U i)
          ≤ ∑ i, τ₀ * ((R i *ᵥ u) ⬝ᵥ (ANeu i *ᵥ (R i *ᵥ u))) :=
            Finset.sum_le_sum fun i _ ↦
              dotProduct_snkLocalOp_le_snkTau0 hB hA.posSemidef R hpou.1 G hANeu i (R i *ᵥ u)
        _ = τ₀ * ∑ i, (R i *ᵥ u) ⬝ᵥ (ANeu i *ᵥ (R i *ᵥ u)) := by rw [← Finset.mul_sum]
        _ ≤ τ₀ * ((k₁ : ℝ) * (u ⬝ᵥ (A *ᵥ u))) :=
            mul_le_mul_of_nonneg_left
              (lemma_k1_neumann_sum_bound helem hA_asm subElems hANeu_asm u) hτ₀_nonneg
        _ = (k₁ : ℝ) * τ₀ * (u ⬝ᵥ (A *ᵥ u)) := by ring
    have hsum_le :
        U₀ ⬝ᵥ (coarseGalerkinMatrix A Z *ᵥ U₀) +
            ∑ i, U i ⬝ᵥ (localDirichletMatrix A R i *ᵥ U i) ≤
          (1 + (k₁ : ℝ) * τ₀) * (u ⬝ᵥ (A *ᵥ u)) := by
      linarith
    rw [snkStabilityConst_def]
    have hpos : 0 < 1 + (k₁ : ℝ) * τ₀ := by positivity
    rw [inv_mul_le_iff₀ hpos]
    exact hsum_le

/-- **Theorem (Section 3.1, eigenvalue containment for AS-SNK)**: every real eigenvalue `μ` of
`M_{AS,SNK}⁻¹ A` lies in `[(1 + k₁ τ₀)⁻¹, k₀]`. -/
theorem asSNK_eigenvalue_mem_Icc {ι n n₀ Elem : Type*} {m : ι → Type*}
    [Fintype ι] [Fintype n] [DecidableEq n] [Nonempty n]
    [Fintype n₀] [DecidableEq n₀] [Fintype Elem] [∀ i, Fintype (m i)] [∀ i, DecidableEq (m i)]
    {A : Matrix n n ℝ} (hA : A.PosDef) {B : ∀ i, Matrix (m i) (m i) ℝ}
    (hB : ∀ i, (B i).PosDef) {R : ∀ i, Matrix (m i) n ℝ}
    (hR : ∀ i, Function.Surjective (R i).mulVecLin)
    {D : ∀ i, Matrix (m i) (m i) ℝ} (hpou : IsAlgebraicPartitionOfUnity R D)
    {ANeu : ∀ i, Matrix (m i) (m i) ℝ} (hANeu : ∀ i, (ANeu i).PosDef)
    {elemMat : Elem → Matrix n n ℝ} (helem : ∀ K, (elemMat K).PosSemidef)
    (hA_asm : A = ∑ K : Elem, elemMat K) (subElems : ι → Finset Elem)
    (hANeu_asm : ∀ i, (R i)ᵀ * ANeu i * R i = ∑ K ∈ subElems i, elemMat K)
    (G : Submodule ℝ (n → ℝ)) {Z : Matrix n n₀ ℝ}
    (hZ_inj : Function.Injective Z.mulVecLin)
    (hZ_range : LinearMap.range Z.mulVecLin = splitNearKernelSpace R D G)
    {μ : ℝ} {u : n → ℝ} (hu : u ≠ 0)
    (heig : (twoLevelASInv A R Z * A) *ᵥ u = μ • u) :
    μ ∈ Set.Icc
      (snkStabilityConst (subdomainIntersectionMultiplicity subElems)
        (snkTau0 hB R D G A ANeu))
      (ddInteractionMultiplicity A R : ℝ) := by
  classical
  have hBD := posDef_fictitiousBlockMatrix hA hR hZ_inj
  have hτ₀ := snkTau0_nonneg hB hA.posSemidef R hpou.1 G hANeu
  rw [← asPrecondInv_eq_twoLevelASInv hA hR hZ_inj] at heig
  exact fsl_matrix_eigenvalue_mem_Icc hA hBD
    (snkStabilityConst_pos _ hτ₀).le
    (Nat.cast_nonneg _)
    (asTransfer_continuity_bound hA hpou hZ_inj hZ_range)
    (asSNK_stable_decomposition hA hB hpou hANeu helem hA_asm subElems hANeu_asm G
      hZ_inj hZ_range le_rfl)
    hu heig

/-- **Theorem (Section 3.1, condition number estimate for AS-SNK)**: for the two-level additive
Schwarz preconditioner `M_{AS,SNK}⁻¹ = \mathcal{R}_{AS} B⁻¹ \mathcal{R}_{AS}* = twoLevelASInv A R Z`
with split near-kernel coarse space `V₀ = V_G`,
`κ(M_{AS,SNK}⁻¹ A) ≤ (1 + k₁ τ₀) k₀`. -/
theorem asSNK_condition_number_bound {ι n n₀ Elem : Type*} {m : ι → Type*}
    [Fintype ι] [Fintype n] [DecidableEq n] [Nonempty n]
    [Fintype n₀] [DecidableEq n₀] [Fintype Elem] [∀ i, Fintype (m i)] [∀ i, DecidableEq (m i)]
    {A : Matrix n n ℝ} (hA : A.PosDef) {B : ∀ i, Matrix (m i) (m i) ℝ}
    (hB : ∀ i, (B i).PosDef) {R : ∀ i, Matrix (m i) n ℝ}
    (hR : ∀ i, Function.Surjective (R i).mulVecLin)
    {D : ∀ i, Matrix (m i) (m i) ℝ} (hpou : IsAlgebraicPartitionOfUnity R D)
    {ANeu : ∀ i, Matrix (m i) (m i) ℝ} (hANeu : ∀ i, (ANeu i).PosDef)
    {elemMat : Elem → Matrix n n ℝ} (helem : ∀ K, (elemMat K).PosSemidef)
    (hA_asm : A = ∑ K : Elem, elemMat K) (subElems : ι → Finset Elem)
    (hANeu_asm : ∀ i, (R i)ᵀ * ANeu i * R i = ∑ K ∈ subElems i, elemMat K)
    (G : Submodule ℝ (n → ℝ)) {Z : Matrix n n₀ ℝ}
    (hZ_inj : Function.Injective Z.mulVecLin)
    (hZ_range : LinearMap.range Z.mulVecLin = splitNearKernelSpace R D G) :
    let k₁ := subdomainIntersectionMultiplicity subElems
    let k₀ := ddInteractionMultiplicity A R
    let τ₀ := snkTau0 hB R D G A ANeu
    sSup (spectrum ℝ (twoLevelASInv A R Z * A)) /
        sInf (spectrum ℝ (twoLevelASInv A R Z * A)) ≤
      (1 + (k₁ : ℝ) * τ₀) * (k₀ : ℝ) := by
  classical
  intro k₁ k₀ τ₀
  have hBD := posDef_fictitiousBlockMatrix hA hR hZ_inj
  have hτ₀ : 0 ≤ τ₀ := snkTau0_nonneg hB hA.posSemidef R hpou.1 G hANeu
  have hcT_pos := snkStabilityConst_pos k₁ hτ₀
  have hcond := (fsl_matrix_spectralCond_le hA hBD hcT_pos (Nat.cast_nonneg k₀)
    (asTransfer_continuity_bound hA hpou hZ_inj hZ_range)
    (asSNK_stable_decomposition hA hB hpou hANeu helem hA_asm subElems hANeu_asm G
      hZ_inj hZ_range le_rfl)).1
  rw [asPrecondInv_eq_twoLevelASInv hA hR hZ_inj, snkStabilityConst_def, inv_inv] at hcond
  exact hcond

end SplitNearKernelConvergence

end Papers.arxiv_2311_18783
