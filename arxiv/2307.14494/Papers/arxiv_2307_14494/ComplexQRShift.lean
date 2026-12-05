module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hanwen Zhang, Vladimir Rokhlin, "Finding
   roots of complex analytic functions via generalized colleague matrices", arXiv:2307.14494,
   https://arxiv.org/abs/2307.14494, DOI: https://doi.org/10.1007/s10444-024-10174-z. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
public import Papers.arxiv_2307_14494.ComplexQRSweep

/-!
# Explicit Wilkinson Shift, Deflation, and Eigenvalue Readout for Complex Orthogonal QR

This module formalizes Section 4.4 of Hanwen Zhang and Vladimir Rokhlin,
*Finding roots of complex analytic functions via generalized colleague matrices*
(`arXiv:2307.14494`), under standard Lean axioms.

## Main declarations

* `Matrix.wilkinsonShift2x2`: explicit Wilkinson shift selecting the eigenvalue of the leading
  $2 \times 2$ principal submatrix closest to its $(0, 0)$ entry, proved to be a root of its
  characteristic polynomial (`Matrix.isRoot_charpoly_wilkinsonShift2x2`) and an element of its
  spectrum (`Matrix.wilkinsonShift2x2_mem_spectrum`).
* `Matrix.symmFromGenerators_shiftedQrStep_eq`: shifted $O(n)$ complex orthogonal QR step
  compatibility $U (C - \mu I_n) U^T + \mu I_n = U C U^T$.
* `Matrix.trailingOrthogonal`, `Matrix.trailingSubmatrix`,
  `Matrix.trailingOrthogonal_deflation_preserves`: trailing-submatrix deflation invariance when
  leading superdiagonal entries vanish.
* `Matrix.roots_charpoly_of_superdiag_eq_zero`: exact eigenvalue readout $\lambda_i = d_i + p_i q_i$
  (with multiplicity) once all superdiagonal entries vanish.
* `Matrix.exists_nonHermitian_complexQR_witness`: explicit $3 \times 3$ non-Hermitian complex
  symmetric plus rank-one lower Hessenberg witness.

## Source correspondence

* Section 4.4 (`\label{alg:qrshift}`, `main.tex:1016-1020`, `1622-1675`).

## Formalization Notes

None.
-/

public section

namespace Matrix

/-! ### Explicit Wilkinson shift, shifted QR invariance, and deflation -/

/-- Explicit Wilkinson shift for `Matrix.of ![![a00, a01], ![a10, a11]]` closest to `a00`. -/
noncomputable def wilkinsonShift2x2 (a00 a01 a10 a11 : ℂ) : ℂ :=
  let s := Complex.complexSqrt ((a00 + a11) ^ 2 - 4 * (a00 * a11 - a01 * a10))
  let μ₁ := (a00 + a11 + s) / 2; let μ₂ := (a00 + a11 - s) / 2
  @ite _ (‖μ₁ - a00‖ ≤ ‖μ₂ - a00‖) (Classical.propDecidable _) μ₁ μ₂

theorem wilkinsonShift2x2_def (a00 a01 a10 a11 : ℂ) :
    wilkinsonShift2x2 a00 a01 a10 a11 =
      let s := Complex.complexSqrt ((a00 + a11) ^ 2 - 4 * (a00 * a11 - a01 * a10))
      let μ₁ := (a00 + a11 + s) / 2; let μ₂ := (a00 + a11 - s) / 2
      @ite _ (‖μ₁ - a00‖ ≤ ‖μ₂ - a00‖) (Classical.propDecidable _) μ₁ μ₂ := by rfl

private lemma det_twoByTwo_sub_smul_eq_mul (a00 a01 a10 a11 μ : ℂ) :
    let s := Complex.complexSqrt ((a00 + a11) ^ 2 - 4 * (a00 * a11 - a01 * a10))
    (Matrix.of ![![a00, a01], ![a10, a11]] - μ • (1 : Matrix (Fin 2) (Fin 2) ℂ)).det =
      (μ - (a00 + a11 + s) / 2) * (μ - (a00 + a11 - s) / 2) := by
  intro s
  have hs : s ^ 2 = (a00 + a11) ^ 2 - 4 * (a00 * a11 - a01 * a10) := Complex.complexSqrt_sq _
  rw [Matrix.det_fin_two]
  simp only [Fin.isValue, Matrix.sub_apply, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, ↓reduceIte,
    zero_ne_one, one_ne_zero, mul_one, mul_zero, sub_zero]
  linear_combination hs / 4

private lemma eval_charpoly_twoByTwo (a00 a01 a10 a11 μ : ℂ) :
    (Matrix.of ![![a00, a01], ![a10, a11]]).charpoly.eval μ =
      (Matrix.of ![![a00, a01], ![a10, a11]] - μ • (1 : Matrix (Fin 2) (Fin 2) ℂ)).det := by
  rw [Matrix.eval_charpoly, Matrix.det_fin_two, Matrix.det_fin_two]
  simp only [Fin.isValue, Matrix.sub_apply, Matrix.scalar_apply, Matrix.diagonal_apply_eq,
    Matrix.diagonal_apply_ne, ne_eq, zero_ne_one, one_ne_zero, not_false_eq_true, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
    ↓reduceIte, mul_one, mul_zero, zero_sub, sub_zero]; ring

/-- `wilkinsonShift2x2 a00 a01 a10 a11` annihilates `det (block - μ • 1)`. -/
theorem det_sub_wilkinsonShift2x2_eq_zero (a00 a01 a10 a11 : ℂ) :
    (Matrix.of ![![a00, a01], ![a10, a11]] -
      wilkinsonShift2x2 a00 a01 a10 a11 • (1 : Matrix (Fin 2) (Fin 2) ℂ)).det = 0 := by
  rw [det_twoByTwo_sub_smul_eq_mul, wilkinsonShift2x2_def]; dsimp only
  classical split_ifs <;> simp

/-- `wilkinsonShift2x2 a00 a01 a10 a11` is an exact root of the $2 \times 2$ block's `charpoly`. -/
theorem isRoot_charpoly_wilkinsonShift2x2 (a00 a01 a10 a11 : ℂ) :
    Polynomial.IsRoot (Matrix.of ![![a00, a01], ![a10, a11]]).charpoly
      (wilkinsonShift2x2 a00 a01 a10 a11) := by
  rw [Polynomial.IsRoot.def, eval_charpoly_twoByTwo]
  exact det_sub_wilkinsonShift2x2_eq_zero a00 a01 a10 a11

/-- `wilkinsonShift2x2 a00 a01 a10 a11` belongs to the spectrum of the $2 \times 2$ block. -/
theorem wilkinsonShift2x2_mem_spectrum (a00 a01 a10 a11 : ℂ) :
    wilkinsonShift2x2 a00 a01 a10 a11 ∈ spectrum ℂ (Matrix.of ![![a00, a01], ![a10, a11]]) :=
  Matrix.mem_spectrum_iff_isRoot_charpoly.mpr (isRoot_charpoly_wilkinsonShift2x2 a00 a01 a10 a11)

/-- Proximity optimality of `wilkinsonShift2x2` over all eigenvalues `μ'` of the $2 \times 2$
block. -/
theorem norm_wilkinsonShift2x2_sub_le {a00 a01 a10 a11 μ' : ℂ}
    (hμ' : μ' ∈ spectrum ℂ (Matrix.of ![![a00, a01], ![a10, a11]])) :
    ‖wilkinsonShift2x2 a00 a01 a10 a11 - a00‖ ≤ ‖μ' - a00‖ := by
  have hroot : (Matrix.of ![![a00, a01], ![a10, a11]] - μ' • (1 : Matrix (Fin 2) (Fin 2) ℂ)).det =
      0 := by
    rw [← eval_charpoly_twoByTwo]; exact (Matrix.mem_spectrum_iff_isRoot_charpoly.mp hμ').eq_zero
  rw [det_twoByTwo_sub_smul_eq_mul] at hroot; rw [wilkinsonShift2x2_def]; dsimp only
  classical rcases mul_eq_zero.mp hroot with h1 | h2
  · rw [sub_eq_zero.mp h1]; split_ifs with hle; exacts [le_rfl, le_of_not_ge hle]
  · rw [sub_eq_zero.mp h2]; split_ifs with hle; exacts [hle, le_rfl]

/-- Principal $2 \times 2$ block of `symmFromGenerators d β p q + vecMulVec p q` on `(k, k + 1)`. -/
theorem submatrix_twoByTwo_symmFromGenerators_add_vecMulVec {n : ℕ}
    (d : Fin n → ℂ) (β : Fin (n - 1) → ℂ) (p q : Fin n → ℂ) (k : Fin (n - 1)) :
    let k0 : Fin n := ⟨k, by omega⟩; let k1 : Fin n := ⟨(k : ℕ) + 1, by omega⟩
    (symmFromGenerators d β p q + vecMulVec p q).submatrix ![k0, k1] ![k0, k1] =
      Matrix.of ![![d k0 + p k0 * q k0, β k + p k0 * q k1],
        ![β k + p k1 * q k0, d k1 + p k1 * q k1]] := by
  intro k0 k1; ext i j; fin_cases i <;> fin_cases j
  · simp [Matrix.vecMulVec_apply]
  · simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, submatrix_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, of_apply]
    exact symmFromGenerators_add_vecMulVec_apply_superdiag d β p q (i := k0) (j := k1) rfl
  · simp only [Fin.mk_one, Fin.zero_eta, Fin.isValue, submatrix_apply, Matrix.cons_val_one,
      Matrix.cons_val_zero, of_apply]
    exact symmFromGenerators_add_vecMulVec_apply_subdiag d β p q (i := k1) (j := k0) rfl
  · simp [Matrix.vecMulVec_apply]

/-- Updated diagonal generator vector from one shifted QR step with shift `μ`. -/
noncomputable def shiftedQrStepDiag {n : ℕ} (d : Fin n → ℂ) (β : Fin (n - 1) → ℂ)
    (p q : Fin n → ℂ) (μ : ℂ) : Fin n → ℂ := fun i ↦ qrStepDiag (fun j ↦ d j - μ) β p q i + μ

/-- Updated superdiagonal generator vector from one shifted QR step with shift `μ`. -/
noncomputable def shiftedQrStepSuperdiag {n : ℕ} (d : Fin n → ℂ) (β : Fin (n - 1) → ℂ)
    (p q : Fin n → ℂ) (μ : ℂ) : Fin (n - 1) → ℂ := qrStepSuperdiag (fun j ↦ d j - μ) β p q

/-- Updated vector `p'` from one shifted QR step with shift `μ`. -/
noncomputable def shiftedQrStepVecP {n : ℕ} (d : Fin n → ℂ) (β : Fin (n - 1) → ℂ)
    (p q : Fin n → ℂ) (μ : ℂ) : Fin n → ℂ := qrStepVecP (fun j ↦ d j - μ) β p q

/-- Updated vector `q'` from one shifted QR step with shift `μ`. -/
noncomputable def shiftedQrStepVecQ {n : ℕ} (d : Fin n → ℂ) (β : Fin (n - 1) → ℂ)
    (p q : Fin n → ℂ) (μ : ℂ) : Fin n → ℂ := qrStepVecQ (fun j ↦ d j - μ) β p q

/-- Shifted generator QR invariance: shifting `d ↦ d - μ`, executing one generator QR step with
`U_μ = elimOrthogonalMatrix (fun i ↦ d i - μ) β p q`, and adding `μ` back conjugates both `A` and
`A + vecMulVec p q` by `U_μ`, preserving class $\mathcal{F}$ and `charpoly`. -/
theorem symmFromGenerators_shiftedQrStep_eq {n : ℕ} {d : Fin n → ℂ} {β : Fin (n - 1) → ℂ}
    {p q : Fin n → ℂ} {μ : ℂ} (h : IsNonIsotropicElimSweep (fun i ↦ d i - μ) β p q) :
    let Uμ := elimOrthogonalMatrix (fun i ↦ d i - μ) β p q
    let d' := shiftedQrStepDiag d β p q μ; let β' := shiftedQrStepSuperdiag d β p q μ
    let p' := shiftedQrStepVecP d β p q μ; let q' := shiftedQrStepVecQ d β p q μ
    symmFromGenerators d' β' p' q' = Uμ * symmFromGenerators d β p q * Uμᵀ ∧
      symmFromGenerators d' β' p' q' + vecMulVec p' q' =
        Uμ * (symmFromGenerators d β p q + vecMulVec p q) * Uμᵀ ∧
      (symmFromGenerators d' β' p' q' + vecMulVec p' q').charpoly =
        (symmFromGenerators d β p q + vecMulVec p q).charpoly := by
  intro Uμ d' β' p' q'
  have hd_sub : (fun i ↦ d' i - μ) = qrStepDiag (fun j ↦ d j - μ) β p q := by
    ext i; simp [d', shiftedQrStepDiag]
  have hUUT : Uμ * Uμᵀ = 1 := by
    have hmem := elimOrthogonalMatrix_mem_orthogonalGroup (fun i ↦ d i - μ) β p q
    rwa [mem_orthogonalGroup_iff] at hmem
  have hA : symmFromGenerators d' β' p' q' = Uμ * symmFromGenerators d β p q * Uμᵀ := by
    have h1 := symmFromGenerators_sub_const d' β' p' q' μ
    dsimp only [β', p', q', shiftedQrStepSuperdiag, shiftedQrStepVecP, shiftedQrStepVecQ] at h1
    rw [hd_sub, symmFromGenerators_qrStep_eq h, symmFromGenerators_sub_const] at h1
    have h2 : Uμ * (symmFromGenerators d β p q - μ • 1) * Uμᵀ =
        Uμ * symmFromGenerators d β p q * Uμᵀ - μ • 1 := by
      rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hUUT]
    exact sub_left_inj.mp (h1.symm.trans h2)
  have hC : symmFromGenerators d' β' p' q' + vecMulVec p' q' =
      Uμ * (symmFromGenerators d β p q + vecMulVec p q) * Uμᵀ := by
    rw [hA, Matrix.mul_add, Matrix.add_mul, Matrix.mul_vecMulVec, Matrix.vecMulVec_mul,
      Matrix.vecMul_transpose]
    simp [p', q', shiftedQrStepVecP, shiftedQrStepVecQ, qrStepVecP_def, elimVecP_eq,
      qrStepVecQ_def, rotBackVecQ_eq, elimOrthogonalMatrix_def, Uμ]
  exact ⟨hA, hC, hC ▸ charpoly_orthogonal_conj (elimOrthogonalMatrix_mem_orthogonalGroup _ β p q) _⟩

private def finSplitEquiv {n : ℕ} (i : ℕ) (hi : i ≤ n) : Fin i ⊕ Fin (n - i) ≃ Fin n :=
  finSumFinEquiv.trans (finCongr (by omega))

private lemma reindex_finSplitEquiv_mul {n : ℕ} (i : ℕ) (hi : i ≤ n)
    (X Y : Matrix (Fin i ⊕ Fin (n - i)) (Fin i ⊕ Fin (n - i)) ℂ) :
    Matrix.reindex (finSplitEquiv i hi) (finSplitEquiv i hi) X *
      Matrix.reindex (finSplitEquiv i hi) (finSplitEquiv i hi) Y =
      Matrix.reindex (finSplitEquiv i hi) (finSplitEquiv i hi) (X * Y) := by
  let φ := Matrix.reindexAlgEquiv ℂ ℂ (finSplitEquiv i hi)
  change φ X * φ Y = φ (X * Y)
  exact (map_mul φ X Y).symm

/-- Block-diagonal extension $\mathrm{diag}(I_i, U_{\mathrm{trail}}) \in \mathbb{C}^{n \times n}$
acting as the identity on coordinates $< i$ and as `uTrail` on trailing coordinates $\ge i$. -/
def trailingOrthogonal {n : ℕ} (i : ℕ) (hi : i ≤ n)
    (uTrail : Matrix (Fin (n - i)) (Fin (n - i)) ℂ) : Matrix (Fin n) (Fin n) ℂ :=
  Matrix.reindex (finSplitEquiv i hi) (finSplitEquiv i hi) (Matrix.fromBlocks 1 0 0 uTrail)

/-- Trailing $(n - i) \times (n - i)$ principal submatrix $M_{i:n, i:n}$ on coordinates $\ge i$. -/
def trailingSubmatrix {n : ℕ} (i : ℕ) (hi : i ≤ n) (M : Matrix (Fin n) (Fin n) ℂ) :
    Matrix (Fin (n - i)) (Fin (n - i)) ℂ :=
  M.submatrix (fun r ↦ ⟨i + r, by omega⟩) (fun c ↦ ⟨i + c, by omega⟩)

@[simp]
theorem trailingOrthogonal_one {n : ℕ} (i : ℕ) (hi : i ≤ n) : trailingOrthogonal i hi 1 = 1 := by
  simp [trailingOrthogonal, Matrix.fromBlocks_one]

@[simp]
theorem trailingOrthogonal_transpose {n : ℕ} (i : ℕ) (hi : i ≤ n)
    (uTrail : Matrix (Fin (n - i)) (Fin (n - i)) ℂ) :
    (trailingOrthogonal i hi uTrail)ᵀ = trailingOrthogonal i hi uTrailᵀ := by
  simp [trailingOrthogonal, Matrix.fromBlocks_transpose]

@[simp]
theorem trailingOrthogonal_mul {n : ℕ} (i : ℕ) (hi : i ≤ n)
    (U₁ U₂ : Matrix (Fin (n - i)) (Fin (n - i)) ℂ) :
    trailingOrthogonal i hi U₁ * trailingOrthogonal i hi U₂ =
      trailingOrthogonal i hi (U₁ * U₂) := by
  dsimp only [trailingOrthogonal]; rw [reindex_finSplitEquiv_mul, Matrix.fromBlocks_multiply]; simp

/-- Embedding `uTrail ∈ orthogonalGroup (Fin (n - i)) ℂ` via `trailingOrthogonal` produces a
complex orthogonal matrix in `orthogonalGroup (Fin n) ℂ`. -/
theorem trailingOrthogonal_mem_orthogonalGroup {n : ℕ} (i : ℕ) (hi : i ≤ n)
    {uTrail : Matrix (Fin (n - i)) (Fin (n - i)) ℂ}
    (hU : uTrail ∈ orthogonalGroup (Fin (n - i)) ℂ) :
    trailingOrthogonal i hi uTrail ∈ orthogonalGroup (Fin n) ℂ := by
  rw [mem_orthogonalGroup_iff] at hU ⊢
  rw [trailingOrthogonal_transpose, trailingOrthogonal_mul, hU, trailingOrthogonal_one]

/-- The trailing $(n - i) \times (n - i)$ submatrix of `symmFromGenerators d β p q` is generated by
the trailing slices `d_{i:n}`, `β_{i:n-1}`, `p_{i:n}`, and `q_{i:n}`. -/
theorem trailingSubmatrix_symmFromGenerators {n : ℕ} (i : ℕ) (hi : i ≤ n)
    (d : Fin n → ℂ) (β : Fin (n - 1) → ℂ) (p q : Fin n → ℂ) :
    trailingSubmatrix i hi (symmFromGenerators d β p q) =
      symmFromGenerators (fun r ↦ d ⟨i + r, by omega⟩)
        (fun k ↦ β ⟨i + k, by have := k.isLt; omega⟩)
        (fun r ↦ p ⟨i + r, by omega⟩) (fun r ↦ q ⟨i + r, by omega⟩) := by
  ext r c; rw [trailingSubmatrix, submatrix_apply]
  obtain hgt | hsup | heq | hsub | hlt :
      (r : ℕ) + 1 < (c : ℕ) ∨ (r : ℕ) + 1 = (c : ℕ) ∨
        (r : ℕ) = (c : ℕ) ∨ (c : ℕ) + 1 = (r : ℕ) ∨ (c : ℕ) + 1 < (r : ℕ) := by omega
  · rw [symmFromGenerators_apply_gt _ _ _ _ (show i + (r : ℕ) + 1 < i + (c : ℕ) by omega),
      symmFromGenerators_apply_gt _ _ _ _ hgt]
  · rw [symmFromGenerators_apply_superdiag _ _ _ _ (show i + (r : ℕ) + 1 = i + (c : ℕ) by omega),
      symmFromGenerators_apply_superdiag _ _ _ _ hsup]
  · obtain rfl : r = c := Fin.ext heq; simp
  · rw [symmFromGenerators_apply_subdiag _ _ _ _ (show i + (c : ℕ) + 1 = i + (r : ℕ) by omega),
      symmFromGenerators_apply_subdiag _ _ _ _ hsub]
  · rw [symmFromGenerators_apply_lt _ _ _ _ (show i + (c : ℕ) + 1 < i + (r : ℕ) by omega),
      symmFromGenerators_apply_lt _ _ _ _ hlt]

private lemma finSplitEquiv_inl {n : ℕ} (i : ℕ) (hi : i ≤ n) (r : Fin i) :
    finSplitEquiv i hi (Sum.inl r) = ⟨r, by omega⟩ := by ext; simp [finSplitEquiv]

private lemma finSplitEquiv_inr {n : ℕ} (i : ℕ) (hi : i ≤ n) (r : Fin (n - i)) :
    finSplitEquiv i hi (Sum.inr r) = ⟨i + r, by omega⟩ := by ext; simp [finSplitEquiv]

/-- Trailing-submatrix deflation invariance: when `C = symmFromGenerators d β p q + vecMulVec p q`
has deflated superdiagonal entries `C_{r, r+1} = 0` (`r < i`), conjugating by
`Ũ = trailingOrthogonal i hi uTrail` preserves leading diagonals and deflated superdiagonals, keeps
`Ũ * C * Ũᵀ` in class $\mathcal{F}$ with trailing block `uTrail * C_{i:n, i:n} * uTrailᵀ`, and
preserves `charpoly`. -/
theorem trailingOrthogonal_deflation_preserves {n : ℕ} {i : ℕ} (hi : i ≤ n)
    {d : Fin n → ℂ} {β : Fin (n - 1) → ℂ} {p q : Fin n → ℂ}
    {uTrail : Matrix (Fin (n - i)) (Fin (n - i)) ℂ}
    (hU : uTrail ∈ orthogonalGroup (Fin (n - i)) ℂ)
    (hdef : ∀ r : ℕ, r < i → ∀ hr1 : r + 1 < n,
      (symmFromGenerators d β p q + vecMulVec p q) ⟨r, by omega⟩ ⟨r + 1, hr1⟩ = 0)
    (hTrailH : (uTrail *
      trailingSubmatrix i hi (symmFromGenerators d β p q + vecMulVec p q) *
        uTrailᵀ).IsLowerHessenberg) :
    let A := symmFromGenerators d β p q
    let C := A + vecMulVec p q
    let U := trailingOrthogonal i hi uTrail
    (U * A * Uᵀ).IsSymm ∧
      (U * C * Uᵀ = U * A * Uᵀ + vecMulVec (U *ᵥ p) (U *ᵥ q)) ∧
      (U * C * Uᵀ).IsLowerHessenberg ∧
      (∀ r : ℕ, ∀ hr : r < i,
        (U * C * Uᵀ) ⟨r, by omega⟩ ⟨r, by omega⟩ = C ⟨r, by omega⟩ ⟨r, by omega⟩) ∧
      (∀ r : ℕ, r < i → ∀ hr1 : r + 1 < n, (U * C * Uᵀ) ⟨r, by omega⟩ ⟨r + 1, hr1⟩ = 0) ∧
      trailingSubmatrix i hi (U * C * Uᵀ) = uTrail * trailingSubmatrix i hi C * uTrailᵀ ∧
      (U * C * Uᵀ).charpoly = C.charpoly := by
  intro A C U
  let e := finSplitEquiv i hi; let Cblk := Matrix.reindex e.symm e.symm C
  have hCHess :=
    isLowerHessenberg_iff.mp (isLowerHessenberg_symmFromGenerators_add_vecMulVec d β p q)
  have h12 : Cblk.toBlocks₁₂ = 0 := by
    ext r c; have hr_lt := r.isLt; have hc_lt := c.isLt
    simp only [Cblk, Matrix.toBlocks₁₂, reindex_apply, submatrix_apply, Equiv.symm_symm, e,
      finSplitEquiv_inl, finSplitEquiv_inr, Matrix.zero_apply, of_apply]
    by_cases hrc : (r : ℕ) + 1 = i + (c : ℕ)
    · have hidx_eq : (⟨i + (c : ℕ), by omega⟩ : Fin n) = ⟨(r : ℕ) + 1, by omega⟩ :=
        Fin.ext hrc.symm
      rw [hidx_eq]; exact hdef r hr_lt (by omega)
    · exact hCHess _ _ (show (r : ℕ) + 1 < i + (c : ℕ) by omega)
  have h22 : Cblk.toBlocks₂₂ = trailingSubmatrix i hi C := by
    ext r c; simp [Cblk, Matrix.toBlocks₂₂, trailingSubmatrix, e, finSplitEquiv_inr]
  have hConjEq : U * C * Uᵀ = Matrix.reindex e e
      (Matrix.fromBlocks Cblk.toBlocks₁₁ 0 (uTrail * Cblk.toBlocks₂₁)
        (uTrail * trailingSubmatrix i hi C * uTrailᵀ)) := by
    have hC_eq : C = Matrix.reindex e e
        (Matrix.fromBlocks Cblk.toBlocks₁₁ 0 Cblk.toBlocks₂₁ (trailingSubmatrix i hi C)) := by
      rw [← h12, ← h22, Matrix.fromBlocks_toBlocks]; simp [Cblk]
    conv_lhs => rw [hC_eq]
    dsimp only [U]; rw [trailingOrthogonal_transpose]; dsimp only [trailingOrthogonal, e]
    rw [reindex_finSplitEquiv_mul, reindex_finSplitEquiv_mul,
      Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]; simp [Matrix.mul_assoc]
  have hApply₁₁ : ∀ r c : Fin i,
      (U * C * Uᵀ) ⟨r, by omega⟩ ⟨c, by omega⟩ = C ⟨r, by omega⟩ ⟨c, by omega⟩ := fun r c ↦ by
    rw [← finSplitEquiv_inl i hi r, ← finSplitEquiv_inl i hi c, hConjEq]
    simp [Cblk, Matrix.toBlocks₁₁, e]
  have hApply₁₂ : ∀ (r : Fin i) (c : Fin (n - i)),
      (U * C * Uᵀ) ⟨r, by omega⟩ ⟨i + c, by omega⟩ = 0 := fun r c ↦ by
    rw [← finSplitEquiv_inl i hi r, ← finSplitEquiv_inr i hi c, hConjEq]; simp [e]
  have hTrailEq : trailingSubmatrix i hi (U * C * Uᵀ) =
      uTrail * trailingSubmatrix i hi C * uTrailᵀ := by
    ext r c; simp only [trailingSubmatrix, submatrix_apply]
    rw [← finSplitEquiv_inr i hi r, ← finSplitEquiv_inr i hi c, hConjEq]
    simp only [e, reindex_apply, submatrix_apply, Equiv.symm_apply_apply, Matrix.fromBlocks_apply₂₂]
    rfl
  refine ⟨?_, ?_, ?_, fun r hr ↦ hApply₁₁ ⟨r, hr⟩ ⟨r, hr⟩, ?_, hTrailEq,
    charpoly_orthogonal_conj (trailingOrthogonal_mem_orthogonalGroup i hi hU) C⟩
  · refine IsSymm.ext fun r c ↦ ?_
    have hT : (U * A * Uᵀ)ᵀ = U * A * Uᵀ := by
      rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
        (isSymm_symmFromGenerators d β p q).eq, Matrix.mul_assoc]
    exact congr_arg (fun M : Matrix (Fin n) (Fin n) ℂ ↦ M r c) hT
  · dsimp only [C]
    rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_vecMulVec, Matrix.vecMulVec_mul,
      Matrix.vecMul_transpose]
  · rw [isLowerHessenberg_iff]; intro r c hrc
    by_cases hr : (r : ℕ) < i
    · by_cases hc : (c : ℕ) < i
      · rw [hApply₁₁ ⟨r, hr⟩ ⟨c, hc⟩]; exact hCHess r c hrc
      · let c' : Fin (n - i) := ⟨(c : ℕ) - i, by omega⟩
        have hc_eq : c = ⟨i + c', by omega⟩ := Fin.ext (by dsimp [c']; omega)
        exact (congrArg ((U * C * Uᵀ) r) hc_eq).trans (hApply₁₂ ⟨r, hr⟩ c')
    · have hc : i ≤ (c : ℕ) := by omega
      have hidx : (U * C * Uᵀ) r c =
          trailingSubmatrix i hi (U * C * Uᵀ) ⟨(r : ℕ) - i, by omega⟩ ⟨(c : ℕ) - i, by omega⟩ :=
        congrArg₂ (U * C * Uᵀ) (Fin.ext (by dsimp; omega)) (Fin.ext (by dsimp; omega))
      rw [hidx, hTrailEq]
      exact isLowerHessenberg_iff.mp hTrailH _ _ (show ((r : ℕ) - i) + 1 < (c : ℕ) - i by omega)
  · intro r hr hr1
    by_cases hr1_lt : r + 1 < i
    · rw [hApply₁₁ ⟨r, hr⟩ ⟨r + 1, hr1_lt⟩]; exact hdef r hr hr1
    · let c' : Fin (n - i) := ⟨(r + 1) - i, by omega⟩
      have hc_eq : (⟨r + 1, hr1⟩ : Fin n) = ⟨i + c', by omega⟩ := Fin.ext (by dsimp [c']; omega)
      exact (congrArg ((U * C * Uᵀ) ⟨r, by omega⟩) hc_eq).trans (hApply₁₂ ⟨r, hr⟩ c')

/-- When all superdiagonal entries `β k + p k * q (k + 1)` vanish,
`symmFromGenerators d β p q + vecMulVec p q` is lower triangular. -/
theorem isLowerTriangular_of_superdiag_eq_zero {n : ℕ} {d : Fin n → ℂ} {β : Fin (n - 1) → ℂ}
    {p q : Fin n → ℂ}
    (hzero : ∀ k : Fin (n - 1), β k + p ⟨k, by omega⟩ * q ⟨(k : ℕ) + 1, by omega⟩ = 0) :
    (symmFromGenerators d β p q + vecMulVec p q).IsLowerTriangular := by
  rw [isLowerTriangular_iff_isLowerHessenberg_and_superdiag_eq_zero]
  refine ⟨isLowerHessenberg_symmFromGenerators_add_vecMulVec d β p q, fun k ↦ ?_⟩
  rw [symmFromGenerators_add_vecMulVec_apply_superdiag d β p q
    (show (k : ℕ) + 1 = (k : ℕ) + 1 from rfl)]; exact hzero k

/-- When all superdiagonal entries vanish, `charpoly` factors over `fun i ↦ d i + p i * q i`. -/
theorem charpoly_of_superdiag_eq_zero {n : ℕ} {d : Fin n → ℂ} {β : Fin (n - 1) → ℂ}
    {p q : Fin n → ℂ}
    (hzero : ∀ k : Fin (n - 1), β k + p ⟨k, by omega⟩ * q ⟨(k : ℕ) + 1, by omega⟩ = 0) :
    (symmFromGenerators d β p q + vecMulVec p q).charpoly =
      ∏ i : Fin n, (Polynomial.X - Polynomial.C (d i + p i * q i)) := by
  let C : Matrix (Fin n) (Fin n) ℂ := symmFromGenerators d β p q + vecMulVec p q
  have hUT : Cᵀ.IsUpperTriangular := fun i j hij ↦ isLowerTriangular_of_superdiag_eq_zero hzero hij
  rw [← Matrix.charpoly_transpose, Matrix.charpoly_of_isUpperTriangular Cᵀ hUT]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [Matrix.transpose_apply]; dsimp only [C]; rw [symmFromGenerators_add_vecMulVec_apply_diag]

/-- Exact eigenvalue readout with algebraic multiplicities when all superdiagonal entries vanish. -/
theorem roots_charpoly_of_superdiag_eq_zero {n : ℕ} {d : Fin n → ℂ} {β : Fin (n - 1) → ℂ}
    {p q : Fin n → ℂ}
    (hzero : ∀ k : Fin (n - 1), β k + p ⟨k, by omega⟩ * q ⟨(k : ℕ) + 1, by omega⟩ = 0) :
    let C := symmFromGenerators d β p q + vecMulVec p q
    let eig : Fin n → ℂ := fun i ↦ d i + p i * q i
    C.charpoly.roots = Finset.univ.val.map eig ∧
      (∀ μ : ℂ, Polynomial.rootMultiplicity μ C.charpoly =
        (Finset.univ.filter fun i : Fin n ↦ eig i = μ).card) ∧
      spectrum ℂ C = Set.range eig := by
  intro C eig
  have hcp : C.charpoly = ∏ i : Fin n, (Polynomial.X - Polynomial.C (eig i)) :=
    charpoly_of_superdiag_eq_zero hzero
  have hroots : C.charpoly.roots = Finset.univ.val.map eig := by
    rw [hcp]
    have hprod : (∏ i : Fin n, (Polynomial.X - Polynomial.C (eig i))) =
        ((Finset.univ.val.map eig).map fun a ↦ Polynomial.X - Polynomial.C a).prod := by
      rw [Finset.prod_eq_multiset_prod, Multiset.map_map]; rfl
    rw [hprod, Polynomial.roots_multiset_prod_X_sub_C]
  refine ⟨hroots, fun μ ↦ ?_, ?_⟩
  · classical
    rw [← Polynomial.count_roots, hroots, Multiset.count_map, Finset.card_def, Finset.filter_val]
    congr 2; ext x; exact eq_comm
  · ext μ
    rw [Matrix.mem_spectrum_iff_isRoot_charpoly, hcp, Polynomial.IsRoot.def, Polynomial.eval_prod]
    simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, Finset.prod_eq_zero_iff,
      Finset.mem_univ, true_and, sub_eq_zero, Set.mem_range]
    exact ⟨fun ⟨i, hi⟩ ↦ ⟨i, hi.symm⟩, fun ⟨i, hi⟩ ↦ ⟨i, hi.symm⟩⟩

end Matrix

end
