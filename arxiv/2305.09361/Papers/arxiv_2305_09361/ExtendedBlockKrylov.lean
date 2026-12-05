module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: M. A. Hamadi, K. Jbilou, A. Ratnani, "A
   model reduction method for large-scale linear multidimensional dynamical systems",
   arXiv:2305.09361, https://arxiv.org/abs/2305.09361. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2305_09361/README.md.
-/

public import Papers.arxiv_2305_09361.ExtendedGlobalKrylov

import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.LinearAlgebra.Matrix.Block

/-!
# Extended Tensor Block Arnoldi Process

This module formalizes the extended block tensor Krylov subspace, constructive thin tensor QR
factorization, and the tensor extended block Arnoldi recursion (Section 5.2, up to basis
orthonormality, Krylov membership, and the MGS–QR block Hessenberg identity) of Hamadi, Jbilou,
and Ratnani, *A model reduction method for large-scale linear multidimensional dynamical systems*
(`arXiv:2305.09361`), inside `namespace Papers.arxiv_2305_09361` under standard Lean axioms:

1. **Extended Block Tensor Krylov Subspace**:
   `tensorExtBlockKrylovSubspace`, right-Einstein-multiplication closure
   `mul_mem_tensorExtBlockKrylovSubspace`, generator membership lemmas, global-to-block inclusion
   `tensorExtKrylovSubspace_le_tensorExtBlockKrylovSubspace`, and dimension bound
   `finrank_tensorExtBlockKrylovSubspace_le`.
2. **Constructive Thin Tensor QR** (`tensorQRQ`, `tensorQRR`):
   deterministic column-by-column Gram–Schmidt thin QR transported through `psiUnfold4`, with
   `tensorQRR_isUpperTriangular`, `tensorQR_orth_and_mul`,
   `isUnit_tensorQRR_of_linearIndependent`, `tensorQR_of_orth`, and invertibility of diagonal
   blocks `isUnit_two_block_upperTriangular`.
3. **Tensor Extended Block Arnoldi Recursion** (Algorithm 4 `\label{ETBAA}`):
   block Modified Gram–Schmidt sweep via Einstein product (`etbaaMGSRes`, `etbaaMGSCoeff`,
   `etbaaMGSFinalRes`), paired basis blocks `etbaaPair`, `etbaaR0`, `etbaaWork`, `etbaaHBlock`,
   `etbaaHSubBlock`, stacked basis `etbaaBasis`, block upper-Hessenberg tensor `etbaaHBar`,
   projected tensors `etbaaTBar`, `etbaaT`, `etbaaTSubBlock`, and selection block tensors
   `etbaaE` and `etbaaE1`.
4. **Orthonormality, Krylov Membership, and Work-Block Expansion**:
   `etbaaPair_orth`, `etbaaBasis_succ_transpose_mul_self`, `etbaaBasis_transpose_mul_self`,
   `etbaaBasis_transpose_mul_etbaaPair_eq_zero`, `etbaa_B_eq_slice_zero_mul`,
   `etbaaBasis_transpose_mul_slice_zero`, `rowBlockSlice_etbaaBasis_mem`, and
   `etbaaWork_slice_eq_sum_etbaaHBar`. The decomposition, `A`-free
   column-block recursion, Step 7 erratum counterexample, and multi-input witness live in
   `ExtendedBlockKrylovDecomp`.

## Source correspondence

Corresponds to `ML_MOR_arxiv_ver.tex`, Section 5.2 (lines 892–958,
980–998):
* Equation (`blocktenext`): `tensorExtBlockKrylovSubspace`,
  `mul_mem_tensorExtBlockKrylovSubspace`, `finrank_tensorExtBlockKrylovSubspace_le`.
* Equations (914–916, 980–988): `tensorQRQ`, `tensorQRR`, `tensorQRR_isUpperTriangular`,
  `tensorQR_orth_and_mul`, `isUnit_two_block_upperTriangular`.
* Algorithm 4: `etbaaMGSRes`, `etbaaMGSCoeff`, `etbaaMGSFinalRes`, `etbaaPair`,
  `etbaaR0`, `etbaaWork`, `etbaaHBlock`, `etbaaHSubBlock`, `etbaaBasis`, `etbaaHBar`,
  `etbaaPair_orth`, `etbaaBasis_transpose_mul_self`, `rowBlockSlice_etbaaBasis_mem`,
  `etbaaWork_slice_eq_sum_etbaaHBar`.
* Equations (`decomblock_ext`, lines 942–958, 988–998): `etbaaTBar`, `etbaaT`, `etbaaTSubBlock`,
  `etbaaE`, `etbaaE1`, `etbaa_B_eq_slice_zero_mul`, `etbaaBasis_transpose_mul_slice_zero`.

## Formalization Notes

* Algorithm 4, Step 7 (`arXiv:2305.09361`, line 931) writes `ℋ_{i,j} = 𝒱_i * 𝒲` instead of
  `ℋ_{i,j} = 𝒱_iᵀ * 𝒲`; formalized here with `𝒱_iᵀ * 𝒲` and disproved in
  `ExtendedBlockKrylovDecomp.etbaa_step7_missing_transpose_counterexample`.
* Line 945 writes `𝒱_{2(m+1)}` for the `(m+1)`-st 2-block pair `𝒱_{m+1}` (`etbaaPair A B m`).
* Line 958 writes `|𝒪 ⋯ ℋ_{m+1,m}|` for the last block row `|𝒪 ⋯ 𝒯_{m+1,m}|` of `𝒯̄_m`.
-/

public section

namespace Papers.arxiv_2305_09361

open scoped Matrix Matrix.Norms.Frobenius

/-! ### 1. Extended Block Tensor Krylov Subspace -/

/-- Extended block tensor Krylov subspace `𝒦_m^{b-ext}(𝒜, ℬ)` spanned by all right-Einstein
multiples `(𝒜^r * ℬ) * C` and `((𝒜⁻¹)^{r+1} * ℬ) * D` for `0 ≤ r < m` and coefficient tensors
`C, D ∈ ℝ^{K₁ × K₂ × K₁ × K₂}`. -/
noncomputable def tensorExtBlockKrylovSubspace {J₁ J₂ K₁ K₂ : ℕ}
    (A : Tensor4 J₁ J₂ J₁ J₂ ℝ) (B : Tensor4 J₁ J₂ K₁ K₂ ℝ) (m : ℕ) :
    Submodule ℝ (Tensor4 J₁ J₂ K₁ K₂ ℝ) :=
  Submodule.span ℝ
    ({X | ∃ r < m, ∃ C : Tensor4 K₁ K₂ K₁ K₂ ℝ, X = (A ^ r * B) * C} ∪
      {X | ∃ r < m, ∃ D : Tensor4 K₁ K₂ K₁ K₂ ℝ, X = (A⁻¹ ^ (r + 1) * B) * D})

theorem tensorExtBlockKrylovSubspace_def {J₁ J₂ K₁ K₂ : ℕ}
    (A : Tensor4 J₁ J₂ J₁ J₂ ℝ) (B : Tensor4 J₁ J₂ K₁ K₂ ℝ) (m : ℕ) :
    tensorExtBlockKrylovSubspace A B m =
      Submodule.span ℝ
        ({X | ∃ r < m, ∃ C : Tensor4 K₁ K₂ K₁ K₂ ℝ, X = (A ^ r * B) * C} ∪
          {X | ∃ r < m, ∃ D : Tensor4 K₁ K₂ K₁ K₂ ℝ, X = (A⁻¹ ^ (r + 1) * B) * D}) := by
  rfl

/-- Right-Einstein-multiplication closure of `tensorExtBlockKrylovSubspace`. -/
theorem mul_mem_tensorExtBlockKrylovSubspace {J₁ J₂ K₁ K₂ : ℕ}
    {A : Tensor4 J₁ J₂ J₁ J₂ ℝ} {B : Tensor4 J₁ J₂ K₁ K₂ ℝ} {m : ℕ}
    {X : Tensor4 J₁ J₂ K₁ K₂ ℝ} (hX : X ∈ tensorExtBlockKrylovSubspace A B m)
    (C : Tensor4 K₁ K₂ K₁ K₂ ℝ) :
    X * C ∈ tensorExtBlockKrylovSubspace A B m := by
  rw [tensorExtBlockKrylovSubspace_def] at hX ⊢
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hX
  · rintro Y (⟨r, hr, C₀, rfl⟩ | ⟨r, hr, D₀, rfl⟩)
    · exact Submodule.subset_span (Or.inl ⟨r, hr, C₀ * C, Matrix.mul_assoc _ _ _⟩)
    · exact Submodule.subset_span (Or.inr ⟨r, hr, D₀ * C, Matrix.mul_assoc _ _ _⟩)
  · rw [Matrix.zero_mul]
    exact Submodule.zero_mem _
  · intro x y _ _ hx hy
    rw [Matrix.add_mul]
    exact Submodule.add_mem _ hx hy
  · intro c x _ hx
    rw [Matrix.smul_mul]
    exact Submodule.smul_mem _ c hx

/-- Forward Krylov generators `𝒜^r * ℬ` (`r < m`) belong to `tensorExtBlockKrylovSubspace`. -/
theorem pow_mul_B_mem_tensorExtBlockKrylovSubspace {J₁ J₂ K₁ K₂ : ℕ}
    (A : Tensor4 J₁ J₂ J₁ J₂ ℝ) (B : Tensor4 J₁ J₂ K₁ K₂ ℝ) {r m : ℕ} (hr : r < m) :
    A ^ r * B ∈ tensorExtBlockKrylovSubspace A B m :=
  Submodule.subset_span (Or.inl ⟨r, hr, 1, (Matrix.mul_one _).symm⟩)

/-- Inverse Krylov generators `(𝒜⁻¹)^{r+1} * ℬ` (`r < m`) belong to
`tensorExtBlockKrylovSubspace`. -/
theorem inv_pow_mul_B_mem_tensorExtBlockKrylovSubspace {J₁ J₂ K₁ K₂ : ℕ}
    (A : Tensor4 J₁ J₂ J₁ J₂ ℝ) (B : Tensor4 J₁ J₂ K₁ K₂ ℝ) {r m : ℕ} (hr : r < m) :
    A⁻¹ ^ (r + 1) * B ∈ tensorExtBlockKrylovSubspace A B m :=
  Submodule.subset_span (Or.inr ⟨r, hr, 1, (Matrix.mul_one _).symm⟩)

/-- Monotonicity of `tensorExtBlockKrylovSubspace` in the iteration order `m`. -/
theorem tensorExtBlockKrylovSubspace_mono {J₁ J₂ K₁ K₂ : ℕ}
    (A : Tensor4 J₁ J₂ J₁ J₂ ℝ) (B : Tensor4 J₁ J₂ K₁ K₂ ℝ) {m₁ m₂ : ℕ} (hle : m₁ ≤ m₂) :
    tensorExtBlockKrylovSubspace A B m₁ ≤ tensorExtBlockKrylovSubspace A B m₂ := by
  rw [tensorExtBlockKrylovSubspace_def, tensorExtBlockKrylovSubspace_def]
  refine Submodule.span_mono fun X hX ↦ ?_
  rcases hX with ⟨r, hr, C, rfl⟩ | ⟨r, hr, D, rfl⟩
  · exact Or.inl ⟨r, lt_of_lt_of_le hr hle, C, rfl⟩
  · exact Or.inr ⟨r, lt_of_lt_of_le hr hle, D, rfl⟩

/-- The global extended tensor Krylov subspace is contained in the block extended tensor Krylov
subspace. -/
theorem tensorExtKrylovSubspace_le_tensorExtBlockKrylovSubspace {J₁ J₂ K₁ K₂ : ℕ}
    (A : Tensor4 J₁ J₂ J₁ J₂ ℝ) (B : Tensor4 J₁ J₂ K₁ K₂ ℝ) (m : ℕ) :
    tensorExtKrylovSubspace A B m ≤ tensorExtBlockKrylovSubspace A B m := by
  rw [tensorExtKrylovSubspace_eq_span, Submodule.span_le]
  rintro X (⟨r, hr, rfl⟩ | ⟨r, hr, rfl⟩)
  · exact pow_mul_B_mem_tensorExtBlockKrylovSubspace A B hr
  · exact inv_pow_mul_B_mem_tensorExtBlockKrylovSubspace A B hr

/-- Dimension upper bound `dim 𝒦_m^{b-ext}(𝒜, ℬ) ≤ 2 m (K₁ K₂)²`. -/
theorem finrank_tensorExtBlockKrylovSubspace_le {J₁ J₂ K₁ K₂ : ℕ}
    (A : Tensor4 J₁ J₂ J₁ J₂ ℝ) (B : Tensor4 J₁ J₂ K₁ K₂ ℝ) (m : ℕ) :
    Module.finrank ℝ (tensorExtBlockKrylovSubspace A B m) ≤ 2 * m * (K₁ * K₂) ^ 2 := by
  let φ : ((Fin m → Tensor4 K₁ K₂ K₁ K₂ ℝ) × (Fin m → Tensor4 K₁ K₂ K₁ K₂ ℝ)) →ₗ[ℝ]
      Tensor4 J₁ J₂ K₁ K₂ ℝ :=
    { toFun p :=
        (∑ r : Fin m, (A ^ (r : ℕ) * B) * p.1 r) +
          ∑ r : Fin m, (A⁻¹ ^ ((r : ℕ) + 1) * B) * p.2 r
      map_add' p q := by
        simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, Matrix.mul_add,
          Finset.sum_add_distrib]
        abel
      map_smul' c p := by
        simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, Matrix.mul_smul,
          ← Finset.smul_sum, smul_add, RingHom.id_apply] }
  have hle : tensorExtBlockKrylovSubspace A B m ≤ LinearMap.range φ := by
    rw [tensorExtBlockKrylovSubspace_def, Submodule.span_le]
    rintro X (⟨r, hr, C, rfl⟩ | ⟨r, hr, D, rfl⟩)
    · refine ⟨(fun s ↦ if s.1 = r then C else 0, 0), ?_⟩
      simp only [φ, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply, Matrix.mul_zero,
        Finset.sum_const_zero, add_zero]
      rw [Finset.sum_eq_single ⟨r, hr⟩]
      · simp
      · intro s _ hsne
        have hne : s.1 ≠ r := fun h ↦ hsne (Fin.ext h)
        simp [hne]
      · intro hnot
        exact False.elim (hnot (Finset.mem_univ _))
    · refine ⟨(0, fun s ↦ if s.1 = r then D else 0), ?_⟩
      simp only [φ, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply, Matrix.mul_zero,
        Finset.sum_const_zero, zero_add]
      rw [Finset.sum_eq_single ⟨r, hr⟩]
      · simp
      · intro s _ hsne
        have hne : s.1 ≠ r := fun h ↦ hsne (Fin.ext h)
        simp [hne]
      · intro hnot
        exact False.elim (hnot (Finset.mem_univ _))
  have hdim_dom :
      Module.finrank ℝ ((Fin m → Tensor4 K₁ K₂ K₁ K₂ ℝ) × (Fin m → Tensor4 K₁ K₂ K₁ K₂ ℝ)) =
        2 * m * (K₁ * K₂) ^ 2 := by
    simp only [Module.finrank_prod, Module.finrank_pi_fintype,
      Module.finrank_matrix, Module.finrank_self, Fintype.card_prod, Fintype.card_fin, mul_one,
      Finset.sum_const, Finset.card_univ, smul_eq_mul]
    ring
  exact (Submodule.finrank_mono hle).trans ((LinearMap.finrank_range_le φ).trans_eq hdim_dom)

/-! ### 2. Constructive Thin Tensor QR Factorization -/

private noncomputable def matrixGSQR {N : ℕ} :
    ∀ {P : ℕ}, Matrix (Fin N) (Fin P) ℝ → Matrix (Fin N) (Fin P) ℝ × Matrix (Fin P) (Fin P) ℝ
  | 0, _ => (0, 0)
  | P + 1, M =>
    let M₀ : Matrix (Fin N) (Fin P) ℝ := Matrix.of fun i j ↦ M i j.castSucc
    let qr₀ := matrixGSQR M₀
    let Q₀ := qr₀.1
    let R₀ := qr₀.2
    let w : Fin N → ℝ := fun i ↦ M i (Fin.last P)
    let r_top : Fin P → ℝ := Q₀ᵀ *ᵥ w
    let res : Fin N → ℝ := w - Q₀ *ᵥ r_top
    let ρ : ℝ := Real.sqrt (dotProduct res res)
    let q_last : Fin N → ℝ := ρ⁻¹ • res
    (Matrix.of fun i j ↦ Fin.lastCases (q_last i) (fun j' ↦ Q₀ i j') j,
      Matrix.of fun i j ↦
        Fin.lastCases (Fin.lastCases ρ (fun _ ↦ 0) j)
          (fun i' ↦ Fin.lastCases (r_top i') (fun j' ↦ R₀ i' j') j) i)

private lemma matrixGSQR_upper_and_diag {N : ℕ} :
    ∀ {P : ℕ} (M : Matrix (Fin N) (Fin P) ℝ),
      (matrixGSQR M).2.IsUpperTriangular ∧ ∀ p : Fin P, 0 ≤ (matrixGSQR M).2 p p
  | 0, _ => ⟨fun i ↦ i.elim0, fun p ↦ p.elim0⟩
  | P + 1, M => by
    let M₀ : Matrix (Fin N) (Fin P) ℝ := Matrix.of fun i j ↦ M i j.castSucc
    obtain ⟨hup₀, hdiag₀⟩ := matrixGSQR_upper_and_diag M₀
    refine ⟨?_, ?_⟩
    · intro i j hij
      dsimp only [matrixGSQR, Matrix.of_apply]
      cases i using Fin.lastCases with
      | last =>
        cases j using Fin.lastCases with
        | last => exact False.elim (lt_irrefl _ hij)
        | cast j' => simp
      | cast i' =>
        cases j using Fin.lastCases with
        | last => exact False.elim (not_lt_of_ge (Fin.le_last _) hij)
        | cast j' =>
          simp only [Fin.lastCases_castSucc]
          exact hup₀ (Fin.castSucc_lt_castSucc_iff.mp hij)
    · intro p
      dsimp only [matrixGSQR, Matrix.of_apply]
      cases p using Fin.lastCases with
      | last => simp [Real.sqrt_nonneg]
      | cast p' =>
        simp only [Fin.lastCases_castSucc]
        exact hdiag₀ p'

private lemma matrixGSQR_orth_and_mul_of_diag_pos {N : ℕ} :
    ∀ {P : ℕ} {M : Matrix (Fin N) (Fin P) ℝ},
      (∀ p : Fin P, 0 < (matrixGSQR M).2 p p) →
        (matrixGSQR M).1ᵀ * (matrixGSQR M).1 = 1 ∧ M = (matrixGSQR M).1 * (matrixGSQR M).2
  | 0, M, _ => ⟨Subsingleton.elim _ _, Subsingleton.elim _ _⟩
  | P + 1, M, hpos => by
    let M₀ : Matrix (Fin N) (Fin P) ℝ := Matrix.of fun i j ↦ M i j.castSucc
    have hpos₀ : ∀ p' : Fin P, 0 < (matrixGSQR M₀).2 p' p' := by
      intro p'
      simpa [matrixGSQR, M₀] using hpos p'.castSucc
    obtain ⟨hQ₀, hM₀⟩ := matrixGSQR_orth_and_mul_of_diag_pos hpos₀
    let Q₀ := (matrixGSQR M₀).1
    let R₀ := (matrixGSQR M₀).2
    let w : Fin N → ℝ := fun i ↦ M i (Fin.last P)
    let r_top : Fin P → ℝ := Q₀ᵀ *ᵥ w
    let res : Fin N → ℝ := w - Q₀ *ᵥ r_top
    let ρ : ℝ := Real.sqrt (dotProduct res res)
    let q_last : Fin N → ℝ := ρ⁻¹ • res
    have hρ_pos : 0 < ρ := by
      simpa [matrixGSQR, M₀, Q₀, w, r_top, res, ρ] using hpos (Fin.last P)
    have hρ_ne : ρ ≠ 0 := hρ_pos.ne'
    have hres_nonneg : 0 ≤ dotProduct res res :=
      Finset.sum_nonneg fun i _ ↦ mul_self_nonneg (res i)
    have hQ₀_res : Q₀ᵀ *ᵥ res = 0 := by
      dsimp only [res, r_top]
      rw [Matrix.mulVec_sub, Matrix.mulVec_mulVec, hQ₀, Matrix.one_mulVec, sub_self]
    have hQ₀_qlast : Q₀ᵀ *ᵥ q_last = 0 := by
      dsimp only [q_last]
      rw [Matrix.mulVec_smul, hQ₀_res, smul_zero]
    have hqlast_norm : dotProduct q_last q_last = 1 := by
      dsimp only [q_last]
      rw [dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul, ← Real.sq_sqrt hres_nonneg]
      change ρ⁻¹ * (ρ⁻¹ * ρ ^ 2) = 1
      field_simp [hρ_ne]
    refine ⟨?_, ?_⟩
    · ext a b
      rw [Matrix.mul_apply]
      dsimp only [matrixGSQR, Matrix.transpose_apply, Matrix.of_apply]
      cases a using Fin.lastCases with
      | cast a' =>
        cases b using Fin.lastCases with
        | cast b' =>
          simp only [Fin.lastCases_castSucc]
          have hab := congr_fun (congr_fun hQ₀ a') b'
          rw [Matrix.mul_apply] at hab
          simpa [Q₀, Matrix.one_apply, Fin.castSucc_inj] using hab
        | last =>
          simp only [Fin.lastCases_castSucc, Fin.lastCases_last,
            Matrix.one_apply_ne (Fin.castSucc_lt_last a').ne]
          exact congr_fun hQ₀_qlast a'
      | last =>
        cases b using Fin.lastCases with
        | cast b' =>
          simp only [Fin.lastCases_last, Fin.lastCases_castSucc,
            Matrix.one_apply_ne (Fin.castSucc_lt_last b').ne']
          have hb := congr_fun hQ₀_qlast b'
          rw [Matrix.mulVec, dotProduct] at hb
          calc
            ∑ x : Fin N, q_last x * Q₀ x b' = ∑ x : Fin N, Q₀ᵀ b' x * q_last x :=
              Finset.sum_congr rfl fun x _ ↦ mul_comm _ _
            _ = 0 := hb
        | last =>
          simp only [Fin.lastCases_last, Matrix.one_apply_eq]
          exact hqlast_norm
    · ext i j
      rw [Matrix.mul_apply, Fin.sum_univ_castSucc]
      dsimp only [matrixGSQR, Matrix.of_apply]
      cases j using Fin.lastCases with
      | cast j' =>
        simp only [Fin.lastCases_castSucc, Fin.lastCases_last, mul_zero, add_zero]
        have hij := congr_fun (congr_fun hM₀ i) j'
        rw [Matrix.mul_apply] at hij
        exact hij
      | last =>
        simp only [Fin.lastCases_castSucc, Fin.lastCases_last]
        have hqρ : q_last i * ρ = res i := by
          dsimp only [q_last]
          simp [mul_comm, hρ_ne]
        have hsum_r : (∑ x : Fin P, Q₀ i x * r_top x) = (Q₀ *ᵥ r_top) i := rfl
        change M i (Fin.last P) = (∑ x : Fin P, Q₀ i x * r_top x) + q_last i * ρ
        rw [hsum_r, hqρ]
        dsimp only [res, w, Pi.sub_apply]
        ring

private lemma matrixGSQR_isUnit_iff_diag_pos {N P : ℕ} (M : Matrix (Fin N) (Fin P) ℝ) :
    IsUnit (matrixGSQR M).2 ↔ ∀ p : Fin P, 0 < (matrixGSQR M).2 p p := by
  obtain ⟨hup, hnonneg⟩ := matrixGSQR_upper_and_diag M
  rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, hup.det_ne_zero_iff]
  refine ⟨fun h p ↦ lt_of_le_of_ne (hnonneg p) (Ne.symm (h p)), fun h p ↦ (h p).ne'⟩

private lemma matrixGSQR_diag_pos_of_linearIndependent {N : ℕ} :
    ∀ {P : ℕ} {M : Matrix (Fin N) (Fin P) ℝ},
      (LinearIndependent ℝ fun q : Fin P ↦ fun p : Fin N ↦ M p q) →
        ∀ p : Fin P, 0 < (matrixGSQR M).2 p p
  | 0, _, _ => fun p ↦ p.elim0
  | P + 1, M, hli => by
    let M₀ : Matrix (Fin N) (Fin P) ℝ := Matrix.of fun i j ↦ M i j.castSucc
    have hli₀ : LinearIndependent ℝ fun q : Fin P ↦ fun p : Fin N ↦ M₀ p q :=
      hli.comp Fin.castSucc (Fin.castSucc_injective P)
    have hpos₀ := matrixGSQR_diag_pos_of_linearIndependent hli₀
    obtain ⟨_, hM₀⟩ := matrixGSQR_orth_and_mul_of_diag_pos hpos₀
    have hR₀_unit : IsUnit (matrixGSQR M₀).2 :=
      (matrixGSQR_isUnit_iff_diag_pos M₀).mpr hpos₀
    have hR₀_det : IsUnit (matrixGSQR M₀).2.det :=
      (Matrix.isUnit_iff_isUnit_det _).mp hR₀_unit
    intro p
    cases p using Fin.lastCases with
    | cast p' =>
      simpa [matrixGSQR, M₀] using hpos₀ p'
    | last =>
      let Q₀ := (matrixGSQR M₀).1
      let R₀ := (matrixGSQR M₀).2
      let w : Fin N → ℝ := fun i ↦ M i (Fin.last P)
      let r_top : Fin P → ℝ := Q₀ᵀ *ᵥ w
      let res : Fin N → ℝ := w - Q₀ *ᵥ r_top
      have hgoal : (matrixGSQR M).2 (Fin.last P) (Fin.last P) =
          Real.sqrt (dotProduct res res) := by
        simp [matrixGSQR, M₀, Q₀, w, r_top, res]
      rw [hgoal]
      have hres_nonneg : 0 ≤ dotProduct res res :=
        Finset.sum_nonneg fun i _ ↦ mul_self_nonneg (res i)
      rw [Real.sqrt_pos]
      by_contra hnot
      have hzero_dp : dotProduct res res = 0 := le_antisymm (not_lt.mp hnot) hres_nonneg
      have hres_zero : ∀ i : Fin N, res i = 0 := by
        intro i
        have hsq : res i * res i = 0 :=
          (Finset.sum_eq_zero_iff_of_nonneg (fun j _ ↦ mul_self_nonneg (res j))).mp hzero_dp i
            (Finset.mem_univ i)
        exact mul_self_eq_zero.mp hsq
      have hw_eq : w = Q₀ *ᵥ r_top := by
        ext i
        exact sub_eq_zero.mp (hres_zero i)
      have hQ₀_eq : Q₀ = M₀ * R₀⁻¹ := by
        calc
          Q₀ = Q₀ * (R₀ * R₀⁻¹) := by rw [Matrix.mul_nonsing_inv _ hR₀_det, Matrix.mul_one]
          _ = (Q₀ * R₀) * R₀⁻¹ := (Matrix.mul_assoc _ _ _).symm
          _ = M₀ * R₀⁻¹ := by rw [← hM₀]
      let c : Fin P → ℝ := R₀⁻¹ *ᵥ r_top
      have hw_comb : w = M₀ *ᵥ c := by
        rw [hw_eq, hQ₀_eq, ← Matrix.mulVec_mulVec]
      let coeff : Fin (P + 1) → ℝ := Fin.lastCases (-1) c
      have hcomb_zero : ∑ q : Fin (P + 1), coeff q • (fun i : Fin N ↦ M i q) = 0 := by
        rw [Fin.sum_univ_castSucc]
        ext i
        simp only [Finset.sum_apply, Pi.add_apply, Pi.smul_apply, Pi.zero_apply, coeff,
          Fin.lastCases_castSucc, Fin.lastCases_last, smul_eq_mul, neg_one_mul]
        have hwi := congr_fun hw_comb i
        dsimp only [M₀, Matrix.mulVec, dotProduct, Matrix.of_apply, w] at hwi
        have hsum_c : (∑ x : Fin P, c x * M i x.castSucc) =
            ∑ x : Fin P, M i x.castSucc * c x :=
          Finset.sum_congr rfl fun x _ ↦ mul_comm _ _
        linarith
      have hlast_zero := Fintype.linearIndependent_iff.mp hli coeff hcomb_zero (Fin.last P)
      simp [coeff] at hlast_zero

private lemma matrixGSQR_of_orth {N : ℕ} :
    ∀ {P : ℕ} {M : Matrix (Fin N) (Fin P) ℝ},
      Mᵀ * M = 1 → matrixGSQR M = (M, 1)
  | 0, M, _ => Prod.ext (Subsingleton.elim _ _) (Subsingleton.elim _ _)
  | P + 1, M, hM => by
    let M₀ : Matrix (Fin N) (Fin P) ℝ := Matrix.of fun i j ↦ M i j.castSucc
    have hM₀ : M₀ᵀ * M₀ = 1 := by
      ext a b
      have hab := congr_fun (congr_fun hM a.castSucc) b.castSucc
      simpa [M₀, Matrix.mul_apply, Matrix.one_apply, Fin.castSucc_inj] using hab
    have ih := matrixGSQR_of_orth hM₀
    have hQ₀ : (matrixGSQR M₀).1 = M₀ := congrArg Prod.fst ih
    have hR₀ : (matrixGSQR M₀).2 = 1 := congrArg Prod.snd ih
    let w : Fin N → ℝ := fun i ↦ M i (Fin.last P)
    have hrtop : M₀ᵀ *ᵥ w = 0 := by
      ext j
      have hj := congr_fun (congr_fun hM j.castSucc) (Fin.last P)
      simpa [M₀, w, Matrix.mulVec, dotProduct, Matrix.mul_apply,
        Matrix.one_apply_ne (Fin.castSucc_lt_last j).ne] using hj
    have hww : dotProduct w w = 1 := by
      have hlast := congr_fun (congr_fun hM (Fin.last P)) (Fin.last P)
      simpa [w, dotProduct, Matrix.mul_apply] using hlast
    refine Prod.ext ?_ ?_
    · ext i j
      simp only [matrixGSQR]
      change Fin.lastCases
        ((Real.sqrt (dotProduct (w - (matrixGSQR M₀).1 *ᵥ ((matrixGSQR M₀).1ᵀ *ᵥ w))
          (w - (matrixGSQR M₀).1 *ᵥ ((matrixGSQR M₀).1ᵀ *ᵥ w))))⁻¹ •
          (w - (matrixGSQR M₀).1 *ᵥ ((matrixGSQR M₀).1ᵀ *ᵥ w)) <| i)
        (fun j' ↦ (matrixGSQR M₀).1 i j') j = M i j
      rw [hQ₀, hrtop, Matrix.mulVec_zero, sub_zero, hww]
      cases j using Fin.lastCases with
      | last => simp [w]
      | cast j' => simp [M₀]
    · ext i j
      simp only [matrixGSQR]
      change Fin.lastCases
        (Fin.lastCases
          (Real.sqrt (dotProduct (w - (matrixGSQR M₀).1 *ᵥ ((matrixGSQR M₀).1ᵀ *ᵥ w))
            (w - (matrixGSQR M₀).1 *ᵥ ((matrixGSQR M₀).1ᵀ *ᵥ w))))
          (fun _ ↦ 0) j)
        (fun i' ↦ Fin.lastCases (((matrixGSQR M₀).1ᵀ *ᵥ w) i')
          (fun j' ↦ (matrixGSQR M₀).2 i' j') j) i = (1 : Matrix (Fin (P + 1)) (Fin (P + 1)) ℝ) i j
      rw [hQ₀, hR₀, hrtop, Matrix.mulVec_zero, sub_zero, hww]
      cases i using Fin.lastCases with
      | last =>
        cases j using Fin.lastCases with
        | last => simp
        | cast j' => simp [Matrix.one_apply_ne (Fin.castSucc_lt_last j').ne']
      | cast i' =>
        cases j using Fin.lastCases with
        | last => simp [Matrix.one_apply_ne (Fin.castSucc_lt_last i').ne]
        | cast j' => simp [Matrix.one_apply, Fin.castSucc_inj]

/-- Orthogonal factor `𝒬 ∈ ℝ^{J₁ × J₂ × M₁ × M₂}` of the constructive thin tensor QR
factorization of `W`. -/
noncomputable def tensorQRQ {J₁ J₂ M₁ M₂ : ℕ} (W : Tensor4 J₁ J₂ M₁ M₂ ℝ) :
    Tensor4 J₁ J₂ M₁ M₂ ℝ :=
  (psiUnfold4 J₁ J₂ M₁ M₂ ℝ).symm (matrixGSQR (psiUnfold4 J₁ J₂ M₁ M₂ ℝ W)).1

/-- Upper-triangular factor `ℛ ∈ ℝ^{M₁ × M₂ × M₁ × M₂}` of the constructive thin tensor QR
factorization of `W`. -/
noncomputable def tensorQRR {J₁ J₂ M₁ M₂ : ℕ} (W : Tensor4 J₁ J₂ M₁ M₂ ℝ) :
    Tensor4 M₁ M₂ M₁ M₂ ℝ :=
  (psiUnfold4 M₁ M₂ M₁ M₂ ℝ).symm (matrixGSQR (psiUnfold4 J₁ J₂ M₁ M₂ ℝ W)).2

/-- The `ℛ`-factor of thin tensor QR is always an upper-triangular 4th-order tensor. -/
theorem tensorQRR_isUpperTriangular {J₁ J₂ M₁ M₂ : ℕ} (W : Tensor4 J₁ J₂ M₁ M₂ ℝ) :
    IsUpperTriangularTensor (tensorQRR W) := by
  rw [isUpperTriangularTensor_iff_psiUnfold4, tensorQRR,
    (psiUnfold4 M₁ M₂ M₁ M₂ ℝ).apply_symm_apply]
  intro p q hqp
  exact (matrixGSQR_upper_and_diag _).1 (Fin.lt_def.mpr hqp)

/-- When `tensorQRR W` is invertible, `tensorQRQ W` has orthonormal columns
(`(tensorQRQ W)ᵀ * tensorQRQ W = 1`) and `W = tensorQRQ W * tensorQRR W`. -/
theorem tensorQR_orth_and_mul {J₁ J₂ M₁ M₂ : ℕ} {W : Tensor4 J₁ J₂ M₁ M₂ ℝ}
    (hR : IsUnit (tensorQRR W)) :
    (tensorQRQ W)ᵀ * tensorQRQ W = 1 ∧ W = tensorQRQ W * tensorQRR W := by
  have hR_mat : IsUnit (matrixGSQR (psiUnfold4 J₁ J₂ M₁ M₂ ℝ W)).2 := by
    rw [psiUnfold4_isUnit_iff, tensorQRR, (psiUnfold4 M₁ M₂ M₁ M₂ ℝ).apply_symm_apply] at hR
    exact hR
  have hpos := (matrixGSQR_isUnit_iff_diag_pos _).mp hR_mat
  obtain ⟨horth, hmul⟩ := matrixGSQR_orth_and_mul_of_diag_pos hpos
  refine ⟨?_, ?_⟩
  · apply (psiUnfold4 M₁ M₂ M₁ M₂ ℝ).injective
    rw [psiUnfold4_mul, psiUnfold4_transpose, tensorQRQ,
      (psiUnfold4 J₁ J₂ M₁ M₂ ℝ).apply_symm_apply, psiUnfold4_one]
    exact horth
  · apply (psiUnfold4 J₁ J₂ M₁ M₂ ℝ).injective
    rw [psiUnfold4_mul, tensorQRQ, tensorQRR,
      (psiUnfold4 J₁ J₂ M₁ M₂ ℝ).apply_symm_apply,
      (psiUnfold4 M₁ M₂ M₁ M₂ ℝ).apply_symm_apply]
    exact hmul

/-- Linear independence of the unfolded columns of `W` implies invertibility of `tensorQRR W`. -/
theorem isUnit_tensorQRR_of_linearIndependent {J₁ J₂ M₁ M₂ : ℕ} {W : Tensor4 J₁ J₂ M₁ M₂ ℝ}
    (hli : LinearIndependent ℝ fun q : Fin (M₁ * M₂) ↦ fun p : Fin (J₁ * J₂) ↦
      psiUnfold4 J₁ J₂ M₁ M₂ ℝ W p q) :
    IsUnit (tensorQRR W) := by
  rw [psiUnfold4_isUnit_iff, tensorQRR, (psiUnfold4 M₁ M₂ M₁ M₂ ℝ).apply_symm_apply,
    matrixGSQR_isUnit_iff_diag_pos]
  exact matrixGSQR_diag_pos_of_linearIndependent hli

/-- Thin tensor QR on an already orthonormal tensor `W` (`Wᵀ * W = 1`) returns `Q = W` and
`R = 1`. -/
theorem tensorQR_of_orth {J₁ J₂ M₁ M₂ : ℕ} {W : Tensor4 J₁ J₂ M₁ M₂ ℝ} (hW : Wᵀ * W = 1) :
    tensorQRQ W = W ∧ tensorQRR W = 1 ∧ IsUnit (tensorQRR W) := by
  have hM : (psiUnfold4 J₁ J₂ M₁ M₂ ℝ W)ᵀ * psiUnfold4 J₁ J₂ M₁ M₂ ℝ W = 1 := by
    rw [← psiUnfold4_transpose, ← psiUnfold4_mul, hW, psiUnfold4_one]
  have hqr := matrixGSQR_of_orth hM
  have hQ : tensorQRQ W = W := by
    rw [tensorQRQ, congrArg Prod.fst hqr, (psiUnfold4 J₁ J₂ M₁ M₂ ℝ).symm_apply_apply]
  have hR : tensorQRR W = 1 := by
    apply (psiUnfold4 M₁ M₂ M₁ M₂ ℝ).injective
    rw [tensorQRR, (psiUnfold4 M₁ M₂ M₁ M₂ ℝ).apply_symm_apply, congrArg Prod.snd hqr,
      psiUnfold4_one]
  exact ⟨hQ, hR, hR ▸ isUnit_one⟩

/-- Any diagonal block `blockTensorEntry R b b` of an upper-triangular block tensor `R` is itself
upper triangular. -/
theorem isUpperTriangular_blockTensorEntry_diag {m K₁ K₂ : ℕ}
    {R : Tensor4 K₁ (m * K₂) K₁ (m * K₂) ℝ} (hup : IsUpperTriangularTensor R) (b : Fin m) :
    IsUpperTriangularTensor (blockTensorEntry R b b) := by
  rw [isUpperTriangularTensor_iff_psiUnfold4] at hup ⊢
  intro p q hqp
  rcases hjeq : (colMajorProdEquiv K₁ K₂).symm p with ⟨j₁, j₂⟩
  rcases hieq : (colMajorProdEquiv K₁ K₂).symm q with ⟨i₁, i₂⟩
  have hp : (colMajorProdEquiv K₁ K₂ (j₁, j₂) : ℕ) = p := by
    rw [← hjeq, Equiv.apply_symm_apply]
  have hq : (colMajorProdEquiv K₁ K₂ (i₁, i₂) : ℕ) = q := by
    rw [← hieq, Equiv.apply_symm_apply]
  let p' := colMajorProdEquiv K₁ (m * K₂) (j₁, finProdFinEquiv (b, j₂))
  let q' := colMajorProdEquiv K₁ (m * K₂) (i₁, finProdFinEquiv (b, i₂))
  have hp' : (p' : ℕ) = (b : ℕ) * (K₂ * K₁) + (p : ℕ) := by
    have hj : (j₂ : ℕ) * K₁ + (j₁ : ℕ) = (p : ℕ) := by
      simpa [val_colMajorProdEquiv] using hp
    simp only [p', val_colMajorProdEquiv, finProdFinEquiv, Equiv.coe_fn_mk]
    linarith
  have hq' : (q' : ℕ) = (b : ℕ) * (K₂ * K₁) + (q : ℕ) := by
    have hi : (i₂ : ℕ) * K₁ + (i₁ : ℕ) = (q : ℕ) := by
      simpa [val_colMajorProdEquiv] using hq
    simp only [q', val_colMajorProdEquiv, finProdFinEquiv, Equiv.coe_fn_mk]
    linarith
  have hlt' : (q' : ℕ) < (p' : ℕ) := by omega
  have hzero := hup p' q' hlt'
  simpa [psiUnfold4_apply, blockTensorEntry_apply, hjeq, hieq, p', q'] using hzero

/-- If a `2 × 2` block tensor `R` is upper triangular and invertible, both diagonal blocks
`blockTensorEntry R 0 0` and `blockTensorEntry R 1 1` are invertible. -/
theorem isUnit_two_block_upperTriangular {K₁ K₂ : ℕ}
    {R : Tensor4 K₁ (2 * K₂) K₁ (2 * K₂) ℝ}
    (hup : IsUpperTriangularTensor R) (hR : IsUnit R) :
    IsUnit (blockTensorEntry R 0 0) ∧ IsUnit (blockTensorEntry R 1 1) := by
  have hM_up : (psiUnfold4 K₁ (2 * K₂) K₁ (2 * K₂) ℝ R).IsUpperTriangular := by
    intro p q hqp
    exact (isUpperTriangularTensor_iff_psiUnfold4 R).mp hup p q (Fin.lt_def.mp hqp)
  have hM_det : (psiUnfold4 K₁ (2 * K₂) K₁ (2 * K₂) ℝ R).det ≠ 0 :=
    isUnit_iff_ne_zero.mp
      ((Matrix.isUnit_iff_isUnit_det _).mp ((psiUnfold4_isUnit_iff R).mp hR))
  have hM_diag : ∀ p : Fin (K₁ * (2 * K₂)),
      psiUnfold4 K₁ (2 * K₂) K₁ (2 * K₂) ℝ R p p ≠ 0 :=
    hM_up.det_ne_zero_iff.mp hM_det
  have hblock : ∀ b : Fin 2, IsUnit (blockTensorEntry R b b) := by
    intro b
    have hb_up : (psiUnfold4 K₁ K₂ K₁ K₂ ℝ (blockTensorEntry R b b)).IsUpperTriangular := by
      intro p q hqp
      exact (isUpperTriangularTensor_iff_psiUnfold4 _).mp
        (isUpperTriangular_blockTensorEntry_diag hup b) p q (Fin.lt_def.mp hqp)
    rw [psiUnfold4_isUnit_iff, Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero,
      hb_up.det_ne_zero_iff]
    intro q
    let j := (colMajorProdEquiv K₁ K₂).symm q
    let p' := colMajorProdEquiv K₁ (2 * K₂) (j.1, finProdFinEquiv (b, j.2))
    have hp' := hM_diag p'
    simpa [Matrix.diag_apply, psiUnfold4_apply, blockTensorEntry_apply, j, p'] using hp'
  exact ⟨hblock 0, hblock 1⟩

/-! ### 3. Tensor Extended Block Arnoldi Recursion and Block Operators -/

/-- Block-Einstein identity `(r, s)`-entry of a product `Eᵀ * F`:
`blockTensorEntry (Eᵀ * F) r s = (rowBlockSlice E r)ᵀ * rowBlockSlice F s`. -/
theorem blockTensorEntry_transpose_mul {m n J₁ J₂ K₁ K₂ I₁ I₂ : ℕ} {R : Type*}
    [CommSemiring R] (E : Tensor4 J₁ J₂ K₁ (m * K₂) R) (F : Tensor4 J₁ J₂ I₁ (n * I₂) R)
    (r : Fin m) (s : Fin n) :
    blockTensorEntry (Eᵀ * F) r s = (rowBlockSlice E r)ᵀ * rowBlockSlice F s := by
  ext j i
  simp [blockTensorEntry_apply, rowBlockSlice_apply, Matrix.mul_apply]

/-- Sequential block Modified Gram–Schmidt sweep of `W ∈ ℝ^{J₁ × J₂ × K₁ × 2 K₂}` against
2-block tensors `V : Fin j → Tensor4 J₁ J₂ K₁ (2 * K₂) ℝ` via the Einstein product. -/
def etbaaMGSRes {j J₁ J₂ K₁ K₂ : ℕ}
    (V : Fin j → Tensor4 J₁ J₂ K₁ (2 * K₂) ℝ) (W : Tensor4 J₁ J₂ K₁ (2 * K₂) ℝ) :
    Fin (j + 1) → Tensor4 J₁ J₂ K₁ (2 * K₂) ℝ :=
  Fin.induction W fun i R ↦ R - V i * ((V i)ᵀ * R)

/-- Block MGS projection coefficient `ℋ_{i,j} = 𝒱_iᵀ * R_i` at step `i` of the block sweep. -/
def etbaaMGSCoeff {j J₁ J₂ K₁ K₂ : ℕ}
    (V : Fin j → Tensor4 J₁ J₂ K₁ (2 * K₂) ℝ) (W : Tensor4 J₁ J₂ K₁ (2 * K₂) ℝ) (i : Fin j) :
    Tensor4 K₁ (2 * K₂) K₁ (2 * K₂) ℝ :=
  (V i)ᵀ * etbaaMGSRes V W i.castSucc

theorem etbaaMGSCoeff_def {j J₁ J₂ K₁ K₂ : ℕ}
    (V : Fin j → Tensor4 J₁ J₂ K₁ (2 * K₂) ℝ) (W : Tensor4 J₁ J₂ K₁ (2 * K₂) ℝ) (i : Fin j) :
    etbaaMGSCoeff V W i = (V i)ᵀ * etbaaMGSRes V W i.castSucc := by rfl

/-- Final orthogonalized 2-block residual after sweeping `W` against `V 0, …, V (j - 1)`. -/
def etbaaMGSFinalRes {j J₁ J₂ K₁ K₂ : ℕ}
    (V : Fin j → Tensor4 J₁ J₂ K₁ (2 * K₂) ℝ) (W : Tensor4 J₁ J₂ K₁ (2 * K₂) ℝ) :
    Tensor4 J₁ J₂ K₁ (2 * K₂) ℝ :=
  etbaaMGSRes V W (Fin.last j)

theorem etbaaMGSFinalRes_def {j J₁ J₂ K₁ K₂ : ℕ}
    (V : Fin j → Tensor4 J₁ J₂ K₁ (2 * K₂) ℝ) (W : Tensor4 J₁ J₂ K₁ (2 * K₂) ℝ) :
    etbaaMGSFinalRes V W = etbaaMGSRes V W (Fin.last j) := by rfl

@[simp]
theorem etbaaMGSRes_zero {j J₁ J₂ K₁ K₂ : ℕ}
    (V : Fin j → Tensor4 J₁ J₂ K₁ (2 * K₂) ℝ) (W : Tensor4 J₁ J₂ K₁ (2 * K₂) ℝ) :
    etbaaMGSRes V W 0 = W :=
  Fin.induction_zero _ _

theorem etbaaMGSRes_succ {j J₁ J₂ K₁ K₂ : ℕ}
    (V : Fin j → Tensor4 J₁ J₂ K₁ (2 * K₂) ℝ) (W : Tensor4 J₁ J₂ K₁ (2 * K₂) ℝ) (i : Fin j) :
    etbaaMGSRes V W i.succ = etbaaMGSRes V W i.castSucc - V i * etbaaMGSCoeff V W i :=
  Fin.induction_succ _ _ i

private lemma etbaaMGSRes_comp_castSucc {j J₁ J₂ K₁ K₂ : ℕ}
    (V : Fin (j + 1) → Tensor4 J₁ J₂ K₁ (2 * K₂) ℝ) (W : Tensor4 J₁ J₂ K₁ (2 * K₂) ℝ)
    (k : Fin (j + 1)) :
    etbaaMGSRes (V ∘ Fin.castSucc) W k = etbaaMGSRes V W k.castSucc := by
  induction k using Fin.induction with
  | zero => simp
  | succ i ih =>
    rw [etbaaMGSRes_succ, etbaaMGSCoeff_def, ih, ← Fin.succ_castSucc, etbaaMGSRes_succ,
      etbaaMGSCoeff_def]
    rfl

private lemma etbaaMGSCoeff_castSucc {j J₁ J₂ K₁ K₂ : ℕ}
    (V : Fin (j + 1) → Tensor4 J₁ J₂ K₁ (2 * K₂) ℝ) (W : Tensor4 J₁ J₂ K₁ (2 * K₂) ℝ)
    (i : Fin j) :
    etbaaMGSCoeff V W i.castSucc = etbaaMGSCoeff (V ∘ Fin.castSucc) W i := by
  rw [etbaaMGSCoeff_def, ← etbaaMGSRes_comp_castSucc, etbaaMGSCoeff_def]
  rfl

private lemma etbaaMGSFinalRes_succ {j J₁ J₂ K₁ K₂ : ℕ}
    (V : Fin (j + 1) → Tensor4 J₁ J₂ K₁ (2 * K₂) ℝ) (W : Tensor4 J₁ J₂ K₁ (2 * K₂) ℝ) :
    etbaaMGSFinalRes V W =
      etbaaMGSFinalRes (V ∘ Fin.castSucc) W -
        V (Fin.last j) * etbaaMGSCoeff V W (Fin.last j) := by
  rw [etbaaMGSFinalRes_def, ← Fin.succ_last, etbaaMGSRes_succ, ← etbaaMGSRes_comp_castSucc,
    etbaaMGSFinalRes_def]

/-- Additive decomposition of `W` into MGS projections plus final block residual. -/
theorem eq_sum_etbaaMGSCoeff_add_etbaaMGSFinalRes {j J₁ J₂ K₁ K₂ : ℕ}
    (V : Fin j → Tensor4 J₁ J₂ K₁ (2 * K₂) ℝ) (W : Tensor4 J₁ J₂ K₁ (2 * K₂) ℝ) :
    W = (∑ i : Fin j, V i * etbaaMGSCoeff V W i) + etbaaMGSFinalRes V W := by
  induction j with
  | zero => simp [etbaaMGSFinalRes_def]
  | succ j ih =>
    rw [Fin.sum_univ_castSucc, etbaaMGSFinalRes_succ]
    simp only [etbaaMGSCoeff_castSucc]
    have hprev := ih (V ∘ Fin.castSucc)
    dsimp only [Function.comp_apply] at hprev
    calc
      W = (∑ i : Fin j, V i.castSucc * etbaaMGSCoeff (V ∘ Fin.castSucc) W i) +
            etbaaMGSFinalRes (V ∘ Fin.castSucc) W := hprev
      _ = (∑ i : Fin j, V i.castSucc * etbaaMGSCoeff (V ∘ Fin.castSucc) W i +
            V (Fin.last j) * etbaaMGSCoeff V W (Fin.last j)) +
            (etbaaMGSFinalRes (V ∘ Fin.castSucc) W -
              V (Fin.last j) * etbaaMGSCoeff V W (Fin.last j)) := by abel

private lemma etbaaMGSCoeff_eq_transpose_mul {j J₁ J₂ K₁ K₂ : ℕ}
    {V : Fin j → Tensor4 J₁ J₂ K₁ (2 * K₂) ℝ}
    (hV : Pairwise fun a b ↦ (V a)ᵀ * V b = 0)
    (W : Tensor4 J₁ J₂ K₁ (2 * K₂) ℝ) (i : Fin j) :
    etbaaMGSCoeff V W i = (V i)ᵀ * W := by
  induction j with
  | zero => exact i.elim0
  | succ j ih =>
    have hV' : Pairwise fun a b : Fin j ↦ ((V ∘ Fin.castSucc) a)ᵀ * (V ∘ Fin.castSucc) b = 0 :=
      fun _ _ hab ↦ hV ((Fin.castSucc_injective j).ne hab)
    cases i using Fin.lastCases with
    | cast s =>
      rw [etbaaMGSCoeff_castSucc, ih hV' s]
      rfl
    | last =>
      rw [etbaaMGSCoeff_def, ← etbaaMGSRes_comp_castSucc]
      change (V (Fin.last j))ᵀ * etbaaMGSFinalRes (V ∘ Fin.castSucc) W = (V (Fin.last j))ᵀ * W
      have hres : etbaaMGSFinalRes (V ∘ Fin.castSucc) W =
          W - ∑ s : Fin j, V s.castSucc * etbaaMGSCoeff (V ∘ Fin.castSucc) W s :=
        eq_sub_iff_add_eq'.mpr (eq_sum_etbaaMGSCoeff_add_etbaaMGSFinalRes (V ∘ Fin.castSucc) W).symm
      rw [hres, Matrix.mul_sub, Matrix.mul_sum]
      have h0 : ∑ s : Fin j, (V (Fin.last j))ᵀ *
          (V s.castSucc * etbaaMGSCoeff (V ∘ Fin.castSucc) W s) = 0 := by
        refine Finset.sum_eq_zero fun s _ ↦ ?_
        rw [← Matrix.mul_assoc, hV (Fin.castSucc_lt_last s).ne', Matrix.zero_mul]
      rw [h0, sub_zero]

/-- When `V 0, …, V (j - 1)` are pairwise block-orthonormal, `etbaaMGSFinalRes V W` is
block-orthogonal to each `V i`. -/
theorem transpose_mul_etbaaMGSFinalRes_eq_zero {j J₁ J₂ K₁ K₂ : ℕ}
    {V : Fin j → Tensor4 J₁ J₂ K₁ (2 * K₂) ℝ}
    (hV : ∀ a b : Fin j, (V a)ᵀ * V b = if a = b then 1 else 0)
    (W : Tensor4 J₁ J₂ K₁ (2 * K₂) ℝ) (i : Fin j) :
    (V i)ᵀ * etbaaMGSFinalRes V W = 0 := by
  have hres : etbaaMGSFinalRes V W = W - ∑ s : Fin j, V s * etbaaMGSCoeff V W s :=
    eq_sub_iff_add_eq'.mpr (eq_sum_etbaaMGSCoeff_add_etbaaMGSFinalRes V W).symm
  have hpair : Pairwise fun a b ↦ (V a)ᵀ * V b = 0 := fun a b hab ↦ by simp [hV a b, hab]
  rw [hres, Matrix.mul_sub, Matrix.mul_sum]
  have hsum : (∑ s : Fin j, (V i)ᵀ * (V s * etbaaMGSCoeff V W s)) = (V i)ᵀ * W := by
    have heach : ∀ s : Fin j, (V i)ᵀ * (V s * etbaaMGSCoeff V W s) =
        if s = i then (V i)ᵀ * W else 0 := by
      intro s
      rw [← Matrix.mul_assoc, hV i s]
      by_cases his : s = i
      · subst his
        simp [etbaaMGSCoeff_eq_transpose_mul hpair W s]
      · simp [Ne.symm his, his]
    simp [heach]
  rw [hsum, sub_self]

/-- The `j`-th 2-block basis tensor `𝒱_{j+1} ∈ ℝ^{J₁ × J₂ × K₁ × 2 K₂}` produced by the tensor
extended block Arnoldi process. -/
noncomputable def etbaaPair {J₁ J₂ K₁ K₂ : ℕ}
    (A : Tensor4 J₁ J₂ J₁ J₂ ℝ) (B : Tensor4 J₁ J₂ K₁ K₂ ℝ) :
    ℕ → Tensor4 J₁ J₂ K₁ (2 * K₂) ℝ
  | 0 => tensorQRQ (rowBlock2 B (A⁻¹ * B))
  | j + 1 =>
    let V : Fin (j + 1) → Tensor4 J₁ J₂ K₁ (2 * K₂) ℝ := fun s ↦ etbaaPair A B s
    let W := rowBlock2 (A * rowBlockSlice (V (Fin.last j)) 0)
      (A⁻¹ * rowBlockSlice (V (Fin.last j)) 1)
    tensorQRQ (etbaaMGSFinalRes V W)
termination_by j => j

/-- Initial upper-triangular QR factor `ℛ_0 = QR(|ℬ, 𝒜⁻¹ * ℬ|₂).R` in the extended block
Arnoldi process. -/
noncomputable def etbaaR0 {J₁ J₂ K₁ K₂ : ℕ}
    (A : Tensor4 J₁ J₂ J₁ J₂ ℝ) (B : Tensor4 J₁ J₂ K₁ K₂ ℝ) :
    Tensor4 K₁ (2 * K₂) K₁ (2 * K₂) ℝ :=
  tensorQRR (rowBlock2 B (A⁻¹ * B))

theorem etbaaR0_def {J₁ J₂ K₁ K₂ : ℕ}
    (A : Tensor4 J₁ J₂ J₁ J₂ ℝ) (B : Tensor4 J₁ J₂ K₁ K₂ ℝ) :
    etbaaR0 A B = tensorQRR (rowBlock2 B (A⁻¹ * B)) := by rfl

/-- Work 2-block tensor `𝒲_{j+1} = |𝒜 * 𝒱_{j+1}^1, 𝒜⁻¹ * 𝒱_{j+1}^2|₂` at step `j`. -/
noncomputable def etbaaWork {J₁ J₂ K₁ K₂ : ℕ}
    (A : Tensor4 J₁ J₂ J₁ J₂ ℝ) (B : Tensor4 J₁ J₂ K₁ K₂ ℝ) (j : ℕ) :
    Tensor4 J₁ J₂ K₁ (2 * K₂) ℝ :=
  rowBlock2 (A * rowBlockSlice (etbaaPair A B j) 0) (A⁻¹ * rowBlockSlice (etbaaPair A B j) 1)

theorem etbaaWork_def {J₁ J₂ K₁ K₂ : ℕ}
    (A : Tensor4 J₁ J₂ J₁ J₂ ℝ) (B : Tensor4 J₁ J₂ K₁ K₂ ℝ) (j : ℕ) :
    etbaaWork A B j =
      rowBlock2 (A * rowBlockSlice (etbaaPair A B j) 0)
        (A⁻¹ * rowBlockSlice (etbaaPair A B j) 1) := by rfl

/-- Hessenberg 2-block coefficient `ℋ_{i, j}` (`i ≤ j`) from the block MGS sweep. -/
noncomputable def etbaaHBlock {J₁ J₂ K₁ K₂ : ℕ}
    (A : Tensor4 J₁ J₂ J₁ J₂ ℝ) (B : Tensor4 J₁ J₂ K₁ K₂ ℝ) (j : ℕ) (i : Fin (j + 1)) :
    Tensor4 K₁ (2 * K₂) K₁ (2 * K₂) ℝ :=
  etbaaMGSCoeff (fun s : Fin (j + 1) ↦ etbaaPair A B s) (etbaaWork A B j) i

theorem etbaaHBlock_def {J₁ J₂ K₁ K₂ : ℕ}
    (A : Tensor4 J₁ J₂ J₁ J₂ ℝ) (B : Tensor4 J₁ J₂ K₁ K₂ ℝ) (j : ℕ) (i : Fin (j + 1)) :
    etbaaHBlock A B j i =
      etbaaMGSCoeff (fun s : Fin (j + 1) ↦ etbaaPair A B s) (etbaaWork A B j) i := by rfl

/-- Subdiagonal upper-triangular 2-block `ℋ_{j+1, j}` from the thin tensor QR step. -/
noncomputable def etbaaHSubBlock {J₁ J₂ K₁ K₂ : ℕ}
    (A : Tensor4 J₁ J₂ J₁ J₂ ℝ) (B : Tensor4 J₁ J₂ K₁ K₂ ℝ) (j : ℕ) :
    Tensor4 K₁ (2 * K₂) K₁ (2 * K₂) ℝ :=
  tensorQRR (etbaaMGSFinalRes (fun s : Fin (j + 1) ↦ etbaaPair A B s) (etbaaWork A B j))

theorem etbaaHSubBlock_def {J₁ J₂ K₁ K₂ : ℕ}
    (A : Tensor4 J₁ J₂ J₁ J₂ ℝ) (B : Tensor4 J₁ J₂ K₁ K₂ ℝ) (j : ℕ) :
    etbaaHSubBlock A B j =
      tensorQRR (etbaaMGSFinalRes (fun s : Fin (j + 1) ↦ etbaaPair A B s) (etbaaWork A B j)) := by
  rfl

theorem etbaaPair_zero_eq {J₁ J₂ K₁ K₂ : ℕ}
    (A : Tensor4 J₁ J₂ J₁ J₂ ℝ) (B : Tensor4 J₁ J₂ K₁ K₂ ℝ) :
    etbaaPair A B 0 = tensorQRQ (rowBlock2 B (A⁻¹ * B)) := by
  rw [etbaaPair]

theorem etbaaPair_succ_eq {J₁ J₂ K₁ K₂ : ℕ}
    (A : Tensor4 J₁ J₂ J₁ J₂ ℝ) (B : Tensor4 J₁ J₂ K₁ K₂ ℝ) (j : ℕ) :
    etbaaPair A B (j + 1) =
      tensorQRQ (etbaaMGSFinalRes (fun s : Fin (j + 1) ↦ etbaaPair A B s) (etbaaWork A B j)) := by
  rw [etbaaPair]
  rfl

/-- Stacked extended block tensor basis `𝒱̃_{2m} = |𝒱_1, …, 𝒱_m|₂ ∈ ℝ^{J₁ × J₂ × K₁ × 2 m K₂}`. -/
noncomputable def etbaaBasis {J₁ J₂ K₁ K₂ : ℕ}
    (A : Tensor4 J₁ J₂ J₁ J₂ ℝ) (B : Tensor4 J₁ J₂ K₁ K₂ ℝ) (m : ℕ) :
    Tensor4 J₁ J₂ K₁ (2 * m * K₂) ℝ :=
  rowBlockSeq fun idx : Fin (2 * m) ↦
    rowBlockSlice (etbaaPair A B (idx.1 / 2)) ⟨idx.1 % 2, Nat.mod_lt _ two_pos⟩

theorem etbaaBasis_def {J₁ J₂ K₁ K₂ : ℕ}
    (A : Tensor4 J₁ J₂ J₁ J₂ ℝ) (B : Tensor4 J₁ J₂ K₁ K₂ ℝ) (m : ℕ) :
    etbaaBasis A B m =
      rowBlockSeq fun idx : Fin (2 * m) ↦
        rowBlockSlice (etbaaPair A B (idx.1 / 2)) ⟨idx.1 % 2, Nat.mod_lt _ two_pos⟩ := by rfl

@[simp]
theorem rowBlockSlice_etbaaBasis {J₁ J₂ K₁ K₂ : ℕ}
    (A : Tensor4 J₁ J₂ J₁ J₂ ℝ) (B : Tensor4 J₁ J₂ K₁ K₂ ℝ) (m : ℕ) (i : Fin (2 * m)) :
    rowBlockSlice (etbaaBasis A B m) i =
      rowBlockSlice (etbaaPair A B (i.1 / 2)) ⟨i.1 % 2, Nat.mod_lt _ two_pos⟩ := by
  simp [etbaaBasis_def]

/-- Rectangular `2(m+1) × 2m` block upper-Hessenberg tensor `ℋ̄_m` generated by the extended
block Arnoldi process. -/
noncomputable def etbaaHBar {J₁ J₂ K₁ K₂ : ℕ}
    (A : Tensor4 J₁ J₂ J₁ J₂ ℝ) (B : Tensor4 J₁ J₂ K₁ K₂ ℝ) (m : ℕ) :
    Tensor4 K₁ (2 * (m + 1) * K₂) K₁ (2 * m * K₂) ℝ :=
  blockTensorMatrix fun i c ↦
    let p := i.1 / 2
    let a : Fin 2 := ⟨i.1 % 2, Nat.mod_lt _ two_pos⟩
    let q := c.1 / 2
    let b : Fin 2 := ⟨c.1 % 2, Nat.mod_lt _ two_pos⟩
    if hp : p ≤ q then blockTensorEntry (etbaaHBlock A B q ⟨p, Nat.lt_succ_of_le hp⟩) a b
    else if p = q + 1 then blockTensorEntry (etbaaHSubBlock A B q) a b
    else 0

theorem etbaaHBar_def {J₁ J₂ K₁ K₂ : ℕ}
    (A : Tensor4 J₁ J₂ J₁ J₂ ℝ) (B : Tensor4 J₁ J₂ K₁ K₂ ℝ) (m : ℕ) :
    etbaaHBar A B m =
      blockTensorMatrix fun i c ↦
        let p := i.1 / 2
        let a : Fin 2 := ⟨i.1 % 2, Nat.mod_lt _ two_pos⟩
        let q := c.1 / 2
        let b : Fin 2 := ⟨c.1 % 2, Nat.mod_lt _ two_pos⟩
        if hp : p ≤ q then blockTensorEntry (etbaaHBlock A B q ⟨p, Nat.lt_succ_of_le hp⟩) a b
        else if p = q + 1 then blockTensorEntry (etbaaHSubBlock A B q) a b
        else 0 := by rfl

@[simp]
theorem blockTensorEntry_etbaaHBar {J₁ J₂ K₁ K₂ : ℕ}
    (A : Tensor4 J₁ J₂ J₁ J₂ ℝ) (B : Tensor4 J₁ J₂ K₁ K₂ ℝ) (m : ℕ)
    (i : Fin (2 * (m + 1))) (c : Fin (2 * m)) :
    blockTensorEntry (etbaaHBar A B m) i c =
      let p := i.1 / 2
      let a : Fin 2 := ⟨i.1 % 2, Nat.mod_lt _ two_pos⟩
      let q := c.1 / 2
      let b : Fin 2 := ⟨c.1 % 2, Nat.mod_lt _ two_pos⟩
      if hp : p ≤ q then blockTensorEntry (etbaaHBlock A B q ⟨p, Nat.lt_succ_of_le hp⟩) a b
      else if p = q + 1 then blockTensorEntry (etbaaHSubBlock A B q) a b
      else 0 := by
  simp [etbaaHBar_def]

/-- Rectangular projected Hessenberg tensor
`𝒯̄_m = 𝒱̃_{2(m+1)}ᵀ * (𝒜 * 𝒱̃_{2m}) ∈ ℝ^{K₁ × 2(m+1)K₂ × K₁ × 2mK₂}`. -/
noncomputable def etbaaTBar {J₁ J₂ K₁ K₂ : ℕ}
    (A : Tensor4 J₁ J₂ J₁ J₂ ℝ) (B : Tensor4 J₁ J₂ K₁ K₂ ℝ) (m : ℕ) :
    Tensor4 K₁ (2 * (m + 1) * K₂) K₁ (2 * m * K₂) ℝ :=
  (etbaaBasis A B (m + 1))ᵀ * (A * etbaaBasis A B m)

theorem etbaaTBar_def {J₁ J₂ K₁ K₂ : ℕ}
    (A : Tensor4 J₁ J₂ J₁ J₂ ℝ) (B : Tensor4 J₁ J₂ K₁ K₂ ℝ) (m : ℕ) :
    etbaaTBar A B m = (etbaaBasis A B (m + 1))ᵀ * (A * etbaaBasis A B m) := by rfl

/-- Square projected restriction tensor
`𝒯_m = 𝒱̃_{2m}ᵀ * (𝒜 * 𝒱̃_{2m}) ∈ ℝ^{K₁ × 2mK₂ × K₁ × 2mK₂}`. -/
noncomputable def etbaaT {J₁ J₂ K₁ K₂ : ℕ}
    (A : Tensor4 J₁ J₂ J₁ J₂ ℝ) (B : Tensor4 J₁ J₂ K₁ K₂ ℝ) (m : ℕ) :
    Tensor4 K₁ (2 * m * K₂) K₁ (2 * m * K₂) ℝ :=
  (etbaaBasis A B m)ᵀ * (A * etbaaBasis A B m)

theorem etbaaT_def {J₁ J₂ K₁ K₂ : ℕ}
    (A : Tensor4 J₁ J₂ J₁ J₂ ℝ) (B : Tensor4 J₁ J₂ K₁ K₂ ℝ) (m : ℕ) :
    etbaaT A B m = (etbaaBasis A B m)ᵀ * (A * etbaaBasis A B m) := by rfl

/-- Subdiagonal 2-block `𝒯_{m+1, m} = 𝒱_{m+1}ᵀ * (𝒜 * 𝒱_m)` of `𝒯̄_m`. -/
noncomputable def etbaaTSubBlock {J₁ J₂ K₁ K₂ : ℕ}
    (A : Tensor4 J₁ J₂ J₁ J₂ ℝ) (B : Tensor4 J₁ J₂ K₁ K₂ ℝ) (m : ℕ) :
    Tensor4 K₁ (2 * K₂) K₁ (2 * K₂) ℝ :=
  (etbaaPair A B m)ᵀ * (A * etbaaPair A B (m - 1))

theorem etbaaTSubBlock_def {J₁ J₂ K₁ K₂ : ℕ}
    (A : Tensor4 J₁ J₂ J₁ J₂ ℝ) (B : Tensor4 J₁ J₂ K₁ K₂ ℝ) (m : ℕ) :
    etbaaTSubBlock A B m = (etbaaPair A B m)ᵀ * (A * etbaaPair A B (m - 1)) := by rfl

/-- Selection block tensor `ℰ_{2m} ∈ ℝ^{K₁ × 2mK₂ × K₁ × 2K₂}` extracting the last `2 K₂`
columns of the identity tensor `ℐ_{2m}`. -/
def etbaaE (K₁ K₂ m : ℕ) : Tensor4 K₁ (2 * m * K₂) K₁ (2 * K₂) ℝ :=
  blockTensorMatrix fun (i : Fin (2 * m)) (c : Fin 2) ↦
    if i.1 = 2 * (m - 1) + c.1 then 1 else 0

theorem etbaaE_def (K₁ K₂ m : ℕ) :
    etbaaE K₁ K₂ m =
      blockTensorMatrix fun (i : Fin (2 * m)) (c : Fin 2) ↦
        if i.1 = 2 * (m - 1) + c.1 then 1 else 0 := by rfl

@[simp]
theorem blockTensorEntry_etbaaE (K₁ K₂ m : ℕ) (i : Fin (2 * m)) (c : Fin 2) :
    blockTensorEntry (etbaaE K₁ K₂ m) i c = if i.1 = 2 * (m - 1) + c.1 then 1 else 0 := by
  simp [etbaaE_def]

/-- Selection block tensor `ℰ_{2m}^1 ∈ ℝ^{K₁ × 2mK₂ × K₁ × K₂}` extracting the first `K₂`
columns of the identity tensor `ℐ_{2m}`. -/
def etbaaE1 (K₁ K₂ m : ℕ) : Tensor4 K₁ (2 * m * K₂) K₁ K₂ ℝ :=
  rowBlock1Seq fun i : Fin (2 * m) ↦
    if i.1 = 0 then (1 : Tensor4 K₁ K₂ K₁ K₂ ℝ) else 0

theorem etbaaE1_def (K₁ K₂ m : ℕ) :
    etbaaE1 K₁ K₂ m =
      rowBlock1Seq fun i : Fin (2 * m) ↦
        if i.1 = 0 then (1 : Tensor4 K₁ K₂ K₁ K₂ ℝ) else 0 := by rfl

@[simp]
theorem etbaaE1_apply (K₁ K₂ m : ℕ) (j₁ : Fin K₁) (r : Fin (2 * m)) (j₂ : Fin K₂)
    (k : Fin K₁ × Fin K₂) :
    etbaaE1 K₁ K₂ m (j₁, finProdFinEquiv (r, j₂)) k =
      if r.1 = 0 then (1 : Tensor4 K₁ K₂ K₁ K₂ ℝ) (j₁, j₂) k else 0 := by
  rw [etbaaE1_def, rowBlock1Seq_apply]
  split_ifs <;> rfl

/-- Right-multiplying `etbaaBasis A B m` by `etbaaE1 K₁ K₂ m` (`m > 0`) extracts the initial
block `𝒱_1^1 = rowBlockSlice (etbaaPair A B 0) 0`. -/
theorem etbaaBasis_mul_etbaaE1 {J₁ J₂ K₁ K₂ : ℕ}
    (A : Tensor4 J₁ J₂ J₁ J₂ ℝ) (B : Tensor4 J₁ J₂ K₁ K₂ ℝ) {m : ℕ} (hm : 0 < m) :
    etbaaBasis A B m * etbaaE1 K₁ K₂ m = rowBlockSlice (etbaaPair A B 0) 0 := by
  rw [etbaaBasis_def, etbaaE1_def, rowBlockSeq_mul_rowBlock1Seq]
  rw [Finset.sum_eq_single ⟨0, by omega⟩]
  · simp
  · intro i _ hine
    have hne : i.1 ≠ 0 := fun h ↦ hine (Fin.ext h)
    simp [hne]
  · intro hnot
    exact False.elim (hnot (Finset.mem_univ _))

/-- Orthonormality `(ℰ_{2m}^1)ᵀ * ℰ_{2m}^1 = ℐ_K` for `0 < m`. -/
theorem etbaaE1_transpose_mul_self (K₁ K₂ : ℕ) {m : ℕ} (hm : 0 < m) :
    (etbaaE1 K₁ K₂ m)ᵀ * etbaaE1 K₁ K₂ m = 1 := by
  have htr : (etbaaE1 K₁ K₂ m)ᵀ =
      rowBlockSeq (fun i : Fin (2 * m) ↦
        if i.1 = 0 then (1 : Tensor4 K₁ K₂ K₁ K₂ ℝ) else 0) := by
    ext k ⟨j₁, jp⟩
    rw [← finProdFinEquiv.apply_symm_apply jp]
    rcases finProdFinEquiv.symm jp with ⟨r, j₂⟩
    rw [Matrix.transpose_apply, etbaaE1_apply, rowBlockSeq_apply]
    split_ifs <;> simp [Matrix.one_apply, eq_comm]
  rw [htr, etbaaE1_def, rowBlockSeq_mul_rowBlock1Seq]
  rw [Finset.sum_eq_single ⟨0, by omega⟩]
  · simp
  · intro i _ hine
    have hne : i.1 ≠ 0 := fun h ↦ hine (Fin.ext h)
    simp [hne]
  · intro hnot
    exact False.elim (hnot (Finset.mem_univ _))

/-- Orthonormality `(ℰ_{2m})ᵀ * ℰ_{2m} = ℐ_{2K}` for `0 < m`. -/
theorem etbaaE_transpose_mul_self (K₁ K₂ : ℕ) {m : ℕ} (hm : 0 < m) :
    (etbaaE K₁ K₂ m)ᵀ * etbaaE K₁ K₂ m = 1 := by
  rw [etbaaE_def, blockTensorMatrix_transpose, blockTensorMatrix_mul,
    ← blockTensorMatrix_one 2 K₁ K₂]
  congr 1
  ext a b
  rw [Finset.sum_eq_single ⟨2 * (m - 1) + a.1, by omega⟩]
  · by_cases hab : a = b
    · subst hab
      simp
    · have hval : a.1 ≠ b.1 := Fin.val_ne_of_ne hab
      simp [hab, hval]
  · intro i _ hine
    have hne : i.1 ≠ 2 * (m - 1) + a.1 := fun h ↦ hine (Fin.ext h)
    simp [hne]
  · intro hnot
    exact False.elim (hnot (Finset.mem_univ _))

/-- Slice action of `V * (M * (etbaaE K₁ K₂ m)ᵀ)` (`m > 0`): vanishes on blocks `< 2(m-1)` and
equals `rowBlockSlice (V * M) b` on block `2(m-1) + b`. -/
theorem rowBlockSlice_etbaaPair_mul_subBlock_mul_etbaaE_transpose {J₁ J₂ K₁ K₂ : ℕ}
    (V : Tensor4 J₁ J₂ K₁ (2 * K₂) ℝ) (M : Tensor4 K₁ (2 * K₂) K₁ (2 * K₂) ℝ)
    {m : ℕ} (hm : 0 < m) (c : Fin (2 * m)) :
    rowBlockSlice (V * (M * (etbaaE K₁ K₂ m)ᵀ)) c =
      if c.1 < 2 * (m - 1) then 0
      else rowBlockSlice (V * M) ⟨c.1 - 2 * (m - 1), by omega⟩ := by
  conv_lhs =>
    rw [← rowBlockSeq_rowBlockSlice V, ← blockTensorMatrix_blockTensorEntry M,
      etbaaE_def, blockTensorMatrix_transpose, blockTensorMatrix_mul,
      rowBlockSeq_mul_blockTensorMatrix, rowBlockSlice_rowBlockSeq]
  by_cases hcl : c.1 < 2 * (m - 1)
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hcl h]
    refine Finset.sum_eq_zero fun r _ ↦ ?_
    have h0 : (∑ s : Fin 2, blockTensorEntry M r s *
        (if c.1 = 2 * (m - 1) + s.1 then (1 : Tensor4 K₁ K₂ K₁ K₂ ℝ) else 0)ᵀ) = 0 := by
      refine Finset.sum_eq_zero fun s _ ↦ ?_
      have hne : c.1 ≠ 2 * (m - 1) + s.1 := by omega
      simp [hne]
    rw [h0, Matrix.mul_zero]
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hcl]
    let b : Fin 2 := ⟨c.1 - 2 * (m - 1), by omega⟩
    have hcb : c.1 = 2 * (m - 1) + b.1 := by dsimp [b]; omega
    conv_rhs =>
      rw [← rowBlockSeq_rowBlockSlice V, ← blockTensorMatrix_blockTensorEntry M,
        rowBlockSeq_mul_blockTensorMatrix, rowBlockSlice_rowBlockSeq]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    congr 1
    rw [Finset.sum_eq_single b]
    · simp [hcb]
    · intro s _ hsne
      have hne : c.1 ≠ 2 * (m - 1) + s.1 := fun h ↦ hsne (Fin.ext (by omega))
      simp [hne]
    · intro hnot
      exact False.elim (hnot (Finset.mem_univ _))

/-! ### 4. Orthonormality, Krylov Membership, and Work-Block Expansion -/

/-- Under non-breakdown of the thin tensor QR steps, the 2-block tensors `𝒱_1, …, 𝒱_{m+1}`
satisfy `𝒱_aᵀ * 𝒱_b = δ_{ab} ℐ_{2K}`. -/
theorem etbaaPair_orth {J₁ J₂ K₁ K₂ : ℕ}
    (A : Tensor4 J₁ J₂ J₁ J₂ ℝ) (B : Tensor4 J₁ J₂ K₁ K₂ ℝ) {m : ℕ}
    (hR0 : IsUnit (etbaaR0 A B))
    (hh : ∀ r < m, IsUnit (etbaaHSubBlock A B r)) :
    ∀ a b : ℕ, a ≤ m → b ≤ m →
      (etbaaPair A B a)ᵀ * etbaaPair A B b = if a = b then 1 else 0 := by
  suffices h : ∀ k : ℕ, k ≤ m →
      ∀ a b : ℕ, a ≤ k → b ≤ k →
        (etbaaPair A B a)ᵀ * etbaaPair A B b = if a = b then 1 else 0 from
    h m le_rfl
  intro k hk
  induction k with
  | zero =>
    intro a b ha hb
    obtain rfl : a = 0 := Nat.eq_zero_of_le_zero ha
    obtain rfl : b = 0 := Nat.eq_zero_of_le_zero hb
    simp only [↓reduceIte, etbaaPair_zero_eq]
    exact (tensorQR_orth_and_mul hR0).1
  | succ k ih =>
    have ih' := ih (Nat.le_of_succ_le hk)
    let V : Fin (k + 1) → Tensor4 J₁ J₂ K₁ (2 * K₂) ℝ := fun s ↦ etbaaPair A B s
    have hV : ∀ s t : Fin (k + 1), (V s)ᵀ * V t = if s = t then 1 else 0 := by
      intro s t
      simpa [V, Fin.ext_iff] using ih' s t (Nat.lt_succ_iff.mp s.isLt) (Nat.lt_succ_iff.mp t.isLt)
    let W := etbaaWork A B k
    have horth_res : ∀ s : Fin (k + 1), (V s)ᵀ * etbaaMGSFinalRes V W = 0 :=
      transpose_mul_etbaaMGSFinalRes_eq_zero hV W
    have hHk : IsUnit (etbaaHSubBlock A B k) := hh k (Nat.lt_of_lt_of_le (Nat.lt_succ_self k) hk)
    have hHk_det : IsUnit (etbaaHSubBlock A B k).det :=
      (Matrix.isUnit_iff_isUnit_det _).mp hHk
    obtain ⟨hq_self, hmul⟩ := tensorQR_orth_and_mul hHk
    have hq_res : ∀ s : Fin (k + 1), (V s)ᵀ * etbaaPair A B (k + 1) = 0 := by
      intro s
      have h0 : (V s)ᵀ * etbaaMGSFinalRes V W = 0 := horth_res s
      have hmul' : etbaaMGSFinalRes V W = etbaaPair A B (k + 1) * etbaaHSubBlock A B k := by
        simpa [V, W, etbaaPair_succ_eq, etbaaHSubBlock_def] using hmul
      rw [hmul', ← Matrix.mul_assoc] at h0
      have hmul_inv := congrArg (· * (etbaaHSubBlock A B k)⁻¹) h0
      simpa [Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hHk_det] using hmul_inv
    intro a b ha hb
    rcases Nat.eq_or_lt_of_le ha with rfl | ha' <;> rcases Nat.eq_or_lt_of_le hb with rfl | hb'
    · simp only [↓reduceIte, etbaaPair_succ_eq]
      exact hq_self
    · rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (Nat.ne_of_gt hb' h))]
      have htr := congrArg Matrix.transpose (hq_res ⟨b, hb'⟩)
      simpa [Matrix.transpose_mul] using htr
    · rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (Nat.ne_of_lt ha' h))]
      exact hq_res ⟨a, ha'⟩
    · exact ih' a b (Nat.lt_succ_iff.mp ha') (Nat.lt_succ_iff.mp hb')

/-- Under non-breakdown through step `m - 1` (and `ℛ_0` when `0 < m`), the stacked basis
`etbaaBasis A B m` has orthonormal columns: `(etbaaBasis A B m)ᵀ * etbaaBasis A B m = 1`. -/
theorem etbaaBasis_transpose_mul_self {J₁ J₂ K₁ K₂ : ℕ}
    (A : Tensor4 J₁ J₂ J₁ J₂ ℝ) (B : Tensor4 J₁ J₂ K₁ K₂ ℝ) {m : ℕ}
    (hR0 : 0 < m → IsUnit (etbaaR0 A B))
    (hh : ∀ r, r + 1 < m → IsUnit (etbaaHSubBlock A B r)) :
    (etbaaBasis A B m)ᵀ * etbaaBasis A B m = 1 := by
  rcases m with _ | m'
  · ext ⟨_, kp⟩ ⟨_, _⟩
    exact Fin.elim0 (finProdFinEquiv.symm kp).1
  · have horth := etbaaPair_orth (m := m') A B (hR0 (Nat.succ_pos m'))
      (fun r hr ↦ hh r (Nat.succ_lt_succ hr))
    rw [← blockTensorMatrix_blockTensorEntry ((etbaaBasis A B (m' + 1))ᵀ * etbaaBasis A B (m' + 1)),
      ← blockTensorMatrix_one (2 * (m' + 1)) K₁ K₂]
    congr 1
    ext i j
    rw [blockTensorEntry_transpose_mul, rowBlockSlice_etbaaBasis, rowBlockSlice_etbaaBasis]
    have hp := congrArg (fun M ↦ blockTensorEntry M
        ⟨i.1 % 2, Nat.mod_lt _ two_pos⟩ ⟨j.1 % 2, Nat.mod_lt _ two_pos⟩)
      (horth (i.1 / 2) (j.1 / 2) (by omega) (by omega))
    rw [blockTensorEntry_transpose_mul] at hp
    rw [hp]
    by_cases hij : i = j
    · subst hij
      simp [← blockTensorMatrix_one 2 K₁ K₂]
    · by_cases hdiv : i.1 / 2 = j.1 / 2
      · have hmod : (⟨i.1 % 2, Nat.mod_lt _ two_pos⟩ : Fin 2) ≠
            ⟨j.1 % 2, Nat.mod_lt _ two_pos⟩ := fun h ↦ by
          have hm : i.1 % 2 = j.1 % 2 := congrArg Fin.val h
          exact hij (Fin.ext (by omega))
        simp [hdiv, hij, ← blockTensorMatrix_one 2 K₁ K₂, hmod]
      · simp [hdiv, hij]

/-- Orthonormality `(etbaaBasis A B (m + 1))ᵀ * etbaaBasis A B (m + 1) = 1` under `hR0` and
`∀ r < m, IsUnit (etbaaHSubBlock A B r)`. -/
theorem etbaaBasis_succ_transpose_mul_self {J₁ J₂ K₁ K₂ : ℕ}
    (A : Tensor4 J₁ J₂ J₁ J₂ ℝ) (B : Tensor4 J₁ J₂ K₁ K₂ ℝ) {m : ℕ}
    (hR0 : IsUnit (etbaaR0 A B))
    (hh : ∀ r < m, IsUnit (etbaaHSubBlock A B r)) :
    (etbaaBasis A B (m + 1))ᵀ * etbaaBasis A B (m + 1) = 1 :=
  etbaaBasis_transpose_mul_self A B (fun _ ↦ hR0) (fun r hr ↦ hh r (by omega))

/-- Block orthogonality `(etbaaBasis A B m)ᵀ * etbaaPair A B m = 0` between the first `2m` blocks
and the `(m + 1)`-st 2-block pair. -/
theorem etbaaBasis_transpose_mul_etbaaPair_eq_zero {J₁ J₂ K₁ K₂ : ℕ}
    (A : Tensor4 J₁ J₂ J₁ J₂ ℝ) (B : Tensor4 J₁ J₂ K₁ K₂ ℝ) {m : ℕ}
    (hR0 : IsUnit (etbaaR0 A B))
    (hh : ∀ r < m, IsUnit (etbaaHSubBlock A B r)) :
    (etbaaBasis A B m)ᵀ * etbaaPair A B m = 0 := by
  have horth := etbaaPair_orth A B hR0 hh
  rw [← blockTensorMatrix_blockTensorEntry ((etbaaBasis A B m)ᵀ * etbaaPair A B m)]
  have hzero : blockTensorEntry ((etbaaBasis A B m)ᵀ * etbaaPair A B m) = fun _ _ ↦ 0 := by
    ext i b j k
    have hblk : blockTensorEntry ((etbaaBasis A B m)ᵀ * etbaaPair A B m) i b = 0 := by
      rw [blockTensorEntry_transpose_mul, rowBlockSlice_etbaaBasis]
      have hp := congrArg (fun M ↦ blockTensorEntry M ⟨i.1 % 2, Nat.mod_lt _ two_pos⟩ b)
        (horth (i.1 / 2) m (by omega) le_rfl)
      have hne : i.1 / 2 ≠ m := by omega
      have h0 : blockTensorEntry (0 : Tensor4 K₁ (2 * K₂) K₁ (2 * K₂) ℝ)
          ⟨i.1 % 2, Nat.mod_lt _ two_pos⟩ b = 0 := by
        ext u v; simp
      rw [blockTensorEntry_transpose_mul, ite_eq_right_iff.mpr fun h ↦ absurd h hne, h0] at hp
      exact hp
    exact congr_fun (congr_fun hblk j) k
  rw [hzero]
  ext ⟨_, jp⟩ ⟨_, kp⟩
  rw [← finProdFinEquiv.apply_symm_apply jp, ← finProdFinEquiv.apply_symm_apply kp]
  rcases finProdFinEquiv.symm jp with ⟨r, j₂⟩
  rcases finProdFinEquiv.symm kp with ⟨s, k₂⟩
  simp

/-- Initial input factorization `ℬ = 𝒱_1^1 * ℛ_0^{(1,1)}` and
`(etbaaBasis A B m)ᵀ * ℬ = ℰ_{2m}^1 * ℛ_0^{(1,1)}` (`0 < m`). -/
theorem etbaa_B_eq_slice_zero_mul {J₁ J₂ K₁ K₂ : ℕ}
    (A : Tensor4 J₁ J₂ J₁ J₂ ℝ) (B : Tensor4 J₁ J₂ K₁ K₂ ℝ)
    (hR0 : IsUnit (etbaaR0 A B)) :
    B = rowBlockSlice (etbaaPair A B 0) 0 * blockTensorEntry (etbaaR0 A B) 0 0 := by
  have hqr := (tensorQR_orth_and_mul hR0).2
  rw [← etbaaPair_zero_eq, ← etbaaR0_def] at hqr
  have h10 : blockTensorEntry (etbaaR0 A B) 1 0 = 0 :=
    blockTensorEntry_one_zero_eq_zero_of_isUpperTriangular (tensorQRR_isUpperTriangular _)
  have hs0 := congrArg (fun W ↦ rowBlockSlice W 0) hqr
  rw [rowBlockSlice_rowBlock2_zero,
    ← rowBlockSeq_rowBlockSlice (etbaaPair A B 0),
    ← blockTensorMatrix_blockTensorEntry (etbaaR0 A B),
    rowBlockSeq_mul_blockTensorMatrix, rowBlockSlice_rowBlockSeq, Fin.sum_univ_two, h10,
    Matrix.mul_zero, add_zero] at hs0
  exact hs0

/-- Projection `(etbaaBasis A B m)ᵀ * rowBlockSlice (etbaaPair A B 0) 0 = etbaaE1 K₁ K₂ m`
when `0 < m`. -/
theorem etbaaBasis_transpose_mul_slice_zero {J₁ J₂ K₁ K₂ : ℕ}
    (A : Tensor4 J₁ J₂ J₁ J₂ ℝ) (B : Tensor4 J₁ J₂ K₁ K₂ ℝ) {m : ℕ}
    (hm : 0 < m) (hR0 : IsUnit (etbaaR0 A B))
    (hh : ∀ r, r + 1 < m → IsUnit (etbaaHSubBlock A B r)) :
    (etbaaBasis A B m)ᵀ * rowBlockSlice (etbaaPair A B 0) 0 = etbaaE1 K₁ K₂ m := by
  rw [← etbaaBasis_mul_etbaaE1 A B hm, ← Matrix.mul_assoc,
    etbaaBasis_transpose_mul_self A B (fun _ ↦ hR0) hh, Matrix.one_mul]

private lemma mul_A_and_inv_mem_tensorExtBlockKrylovSubspace {J₁ J₂ K₁ K₂ : ℕ}
    {A : Tensor4 J₁ J₂ J₁ J₂ ℝ} (hA : IsUnit A) (B : Tensor4 J₁ J₂ K₁ K₂ ℝ) {n : ℕ}
    {X : Tensor4 J₁ J₂ K₁ K₂ ℝ} (hX : X ∈ tensorExtBlockKrylovSubspace A B n) :
    A * X ∈ tensorExtBlockKrylovSubspace A B (n + 1) ∧
      A⁻¹ * X ∈ tensorExtBlockKrylovSubspace A B (n + 1) := by
  have hAdet : IsUnit A.det := (Matrix.isUnit_iff_isUnit_det A).mp hA
  have hAAinv : A * A⁻¹ = 1 := Matrix.mul_nonsing_inv A hAdet
  have hAinvA : A⁻¹ * A = 1 := Matrix.nonsing_inv_mul A hAdet
  rw [tensorExtBlockKrylovSubspace_def] at hX
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hX
  · rintro Y (⟨r, hr, C, rfl⟩ | ⟨r, hr, D, rfl⟩)
    · refine ⟨?_, ?_⟩
      · have heq : A * ((A ^ r * B) * C) = (A ^ (r + 1) * B) * C := by
          simp only [pow_succ', Matrix.mul_assoc]
        rw [heq]
        exact mul_mem_tensorExtBlockKrylovSubspace
          (pow_mul_B_mem_tensorExtBlockKrylovSubspace A B (Nat.succ_lt_succ hr)) C
      · rcases r with _ | r'
        · have heq : A⁻¹ * ((A ^ 0 * B) * C) = (A⁻¹ ^ 1 * B) * C := by
            simp [Matrix.mul_assoc]
          rw [heq]
          exact mul_mem_tensorExtBlockKrylovSubspace
            (inv_pow_mul_B_mem_tensorExtBlockKrylovSubspace A B (Nat.succ_pos n)) C
        · have heq : A⁻¹ * ((A ^ (r' + 1) * B) * C) = (A ^ r' * B) * C := by
            rw [pow_succ', ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
              hAinvA, Matrix.one_mul, Matrix.mul_assoc]
          rw [heq]
          exact mul_mem_tensorExtBlockKrylovSubspace
            (pow_mul_B_mem_tensorExtBlockKrylovSubspace A B (by omega)) C
    · refine ⟨?_, ?_⟩
      · rcases r with _ | r'
        · have heq : A * ((A⁻¹ ^ 1 * B) * D) = (A ^ 0 * B) * D := by
            rw [pow_one, pow_zero, Matrix.one_mul, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
              hAAinv, Matrix.one_mul]
          rw [heq]
          exact mul_mem_tensorExtBlockKrylovSubspace
            (pow_mul_B_mem_tensorExtBlockKrylovSubspace A B (Nat.succ_pos n)) D
        · have heq : A * ((A⁻¹ ^ (r' + 1 + 1) * B) * D) = (A⁻¹ ^ (r' + 1) * B) * D := by
            rw [pow_succ' A⁻¹ (r' + 1), ← Matrix.mul_assoc, ← Matrix.mul_assoc,
              ← Matrix.mul_assoc, hAAinv, Matrix.one_mul, Matrix.mul_assoc]
          rw [heq]
          exact mul_mem_tensorExtBlockKrylovSubspace
            (inv_pow_mul_B_mem_tensorExtBlockKrylovSubspace A B (by omega)) D
      · have heq : A⁻¹ * ((A⁻¹ ^ (r + 1) * B) * D) = (A⁻¹ ^ (r + 2) * B) * D := by
          simp only [pow_succ' A⁻¹ (r + 1), Matrix.mul_assoc]
        rw [heq]
        exact mul_mem_tensorExtBlockKrylovSubspace
          (inv_pow_mul_B_mem_tensorExtBlockKrylovSubspace A B (Nat.succ_lt_succ hr)) D
  · simp
  · intro x y _ _ hx hy
    exact ⟨by rw [Matrix.mul_add]; exact Submodule.add_mem _ hx.1 hy.1,
      by rw [Matrix.mul_add]; exact Submodule.add_mem _ hx.2 hy.2⟩
  · intro c x _ hx
    exact ⟨by rw [Matrix.mul_smul]; exact Submodule.smul_mem _ c hx.1,
      by rw [Matrix.mul_smul]; exact Submodule.smul_mem _ c hx.2⟩

private lemma rowBlockSlice_sub {m J₁ J₂ K₁ K₂ : ℕ}
    (U V : Tensor4 J₁ J₂ K₁ (m * K₂) ℝ) (r : Fin m) :
    rowBlockSlice (U - V) r = rowBlockSlice U r - rowBlockSlice V r := by
  ext j k; simp

private lemma rowBlockSlice_mul_two_mem {J₁ J₂ K₁ K₂ : ℕ}
    {S : Submodule ℝ (Tensor4 J₁ J₂ K₁ K₂ ℝ)}
    (hS : ∀ X ∈ S, ∀ C : Tensor4 K₁ K₂ K₁ K₂ ℝ, X * C ∈ S)
    {W : Tensor4 J₁ J₂ K₁ (2 * K₂) ℝ}
    (hW : ∀ b : Fin 2, rowBlockSlice W b ∈ S)
    (M : Tensor4 K₁ (2 * K₂) K₁ (2 * K₂) ℝ) (b : Fin 2) :
    rowBlockSlice (W * M) b ∈ S := by
  rw [← rowBlockSeq_rowBlockSlice W, ← blockTensorMatrix_blockTensorEntry M,
    rowBlockSeq_mul_blockTensorMatrix, rowBlockSlice_rowBlockSeq, Fin.sum_univ_two]
  exact Submodule.add_mem _ (hS _ (hW 0) _) (hS _ (hW 1) _)

/-- Every `K₁ × K₂` block slice of `etbaaBasis A B m` belongs to
`tensorExtBlockKrylovSubspace A B m`. -/
theorem rowBlockSlice_etbaaBasis_mem {J₁ J₂ K₁ K₂ : ℕ}
    {A : Tensor4 J₁ J₂ J₁ J₂ ℝ} (hA : IsUnit A) (B : Tensor4 J₁ J₂ K₁ K₂ ℝ) {m : ℕ}
    (hR0 : IsUnit (etbaaR0 A B))
    (hh : ∀ r, r + 1 < m → IsUnit (etbaaHSubBlock A B r))
    (i : Fin (2 * m)) :
    rowBlockSlice (etbaaBasis A B m) i ∈ tensorExtBlockKrylovSubspace A B m := by
  have hpair_mem : ∀ k < m, ∀ s ≤ k, ∀ b : Fin 2,
      rowBlockSlice (etbaaPair A B s) b ∈ tensorExtBlockKrylovSubspace A B (k + 1) := by
    intro k
    induction k with
    | zero =>
      intro _ s hs b
      obtain rfl : s = 0 := Nat.eq_zero_of_le_zero hs
      have hqr : rowBlock2 B (A⁻¹ * B) = etbaaPair A B 0 * etbaaR0 A B := by
        simpa [etbaaPair_zero_eq, etbaaR0_def] using (tensorQR_orth_and_mul hR0).2
      have hdet : IsUnit (etbaaR0 A B).det := (Matrix.isUnit_iff_isUnit_det _).mp hR0
      have hp0 : etbaaPair A B 0 = rowBlock2 B (A⁻¹ * B) * (etbaaR0 A B)⁻¹ := by
        have hmul_inv := congrArg (fun X : Tensor4 J₁ J₂ K₁ (2 * K₂) ℝ ↦ X * (etbaaR0 A B)⁻¹) hqr
        simpa [Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hdet] using hmul_inv.symm
      rw [hp0]
      refine rowBlockSlice_mul_two_mem (fun _ hX C ↦ mul_mem_tensorExtBlockKrylovSubspace hX C)
        (fun a ↦ ?_) _ b
      fin_cases a
      · change rowBlockSlice (rowBlock2 B (A⁻¹ * B)) 0 ∈ _
        rw [rowBlockSlice_rowBlock2_zero]
        simpa using pow_mul_B_mem_tensorExtBlockKrylovSubspace A B (Nat.zero_lt_one)
      · change rowBlockSlice (rowBlock2 B (A⁻¹ * B)) 1 ∈ _
        rw [rowBlockSlice_rowBlock2_one]
        simpa using inv_pow_mul_B_mem_tensorExtBlockKrylovSubspace A B (Nat.zero_lt_one)
    | succ k ih =>
      intro hk s hs b
      have ih' := ih (Nat.lt_of_succ_lt hk)
      rcases Nat.eq_or_lt_of_le hs with rfl | hlt
      · let V : Fin (k + 1) → Tensor4 J₁ J₂ K₁ (2 * K₂) ℝ := fun r ↦ etbaaPair A B r
        let W := etbaaWork A B k
        have hHk : IsUnit (etbaaHSubBlock A B k) := hh k hk
        have hHk_det : IsUnit (etbaaHSubBlock A B k).det :=
          (Matrix.isUnit_iff_isUnit_det _).mp hHk
        have hqr : etbaaMGSFinalRes V W = etbaaPair A B (k + 1) * etbaaHSubBlock A B k := by
          simpa [V, W, etbaaPair_succ_eq, etbaaHSubBlock_def] using (tensorQR_orth_and_mul hHk).2
        have hpk : etbaaPair A B (k + 1) = etbaaMGSFinalRes V W * (etbaaHSubBlock A B k)⁻¹ := by
          have hmul_inv := congrArg
            (fun X : Tensor4 J₁ J₂ K₁ (2 * K₂) ℝ ↦ X * (etbaaHSubBlock A B k)⁻¹) hqr
          simpa [Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hHk_det] using hmul_inv.symm
        rw [hpk]
        refine rowBlockSlice_mul_two_mem (fun _ hX C ↦ mul_mem_tensorExtBlockKrylovSubspace hX C)
          (fun a ↦ ?_) _ b
        have hres : etbaaMGSFinalRes V W = W - ∑ r : Fin (k + 1), V r * etbaaMGSCoeff V W r :=
          eq_sub_iff_add_eq'.mpr (eq_sum_etbaaMGSCoeff_add_etbaaMGSFinalRes V W).symm
        rw [hres, rowBlockSlice_sub, rowBlockSlice_sum]
        refine Submodule.sub_mem _ ?_ (Submodule.sum_mem _ fun r _ ↦ ?_)
        · fin_cases a
          · change rowBlockSlice (etbaaWork A B k) 0 ∈ _
            rw [etbaaWork_def, rowBlockSlice_rowBlock2_zero]
            exact (mul_A_and_inv_mem_tensorExtBlockKrylovSubspace hA B (ih' k le_rfl 0)).1
          · change rowBlockSlice (etbaaWork A B k) 1 ∈ _
            rw [etbaaWork_def, rowBlockSlice_rowBlock2_one]
            exact (mul_A_and_inv_mem_tensorExtBlockKrylovSubspace hA B (ih' k le_rfl 1)).2
        · exact rowBlockSlice_mul_two_mem (fun _ hX C ↦ mul_mem_tensorExtBlockKrylovSubspace hX C)
            (fun c ↦ tensorExtBlockKrylovSubspace_mono A B (Nat.le_succ (k + 1))
              (ih' r (Nat.lt_succ_iff.mp r.isLt) c))
            _ a
      · exact tensorExtBlockKrylovSubspace_mono A B (Nat.le_succ (k + 1))
          (ih' s (Nat.lt_succ_iff.mp hlt) b)
  rw [rowBlockSlice_etbaaBasis]
  have hi : i.1 < 2 * m := i.isLt
  have hm : 0 < m := by omega
  have hmem := hpair_mem (m - 1) (by omega) (i.1 / 2) (by omega) ⟨i.1 % 2, Nat.mod_lt _ two_pos⟩
  rwa [Nat.sub_add_cancel hm] at hmem

/-- Slice expansion of the step-`r` work tensor `𝒲_{r+1} = |𝒜 * 𝒱_{r+1}^1, 𝒜⁻¹ * 𝒱_{r+1}^2|₂`
in terms of the basis blocks `𝒱_1, …, 𝒱_{r+2}` and the block upper-Hessenberg tensor `ℋ̄_m`. -/
theorem etbaaWork_slice_eq_sum_etbaaHBar {J₁ J₂ K₁ K₂ : ℕ}
    (A : Tensor4 J₁ J₂ J₁ J₂ ℝ) (B : Tensor4 J₁ J₂ K₁ K₂ ℝ) {m r : ℕ} (hr : r < m)
    (hHr : IsUnit (etbaaHSubBlock A B r)) (b : Fin 2) :
    rowBlockSlice (etbaaWork A B r) b =
      ∑ s : Fin (2 * (r + 2)),
        rowBlockSlice (etbaaPair A B (s.1 / 2)) ⟨s.1 % 2, Nat.mod_lt _ two_pos⟩ *
          blockTensorEntry (etbaaHBar A B m) ⟨s.1, by omega⟩ ⟨2 * r + b.1, by omega⟩ := by
  let V : Fin (r + 1) → Tensor4 J₁ J₂ K₁ (2 * K₂) ℝ := fun p ↦ etbaaPair A B p
  have hqr : etbaaMGSFinalRes V (etbaaWork A B r) =
      etbaaPair A B (r + 1) * etbaaHSubBlock A B r := by
    simpa [V, etbaaPair_succ_eq, etbaaHSubBlock_def] using (tensorQR_orth_and_mul hHr).2
  have hW : etbaaWork A B r =
      (∑ p : Fin (r + 1), etbaaPair A B p * etbaaHBlock A B r p) +
        etbaaPair A B (r + 1) * etbaaHSubBlock A B r := by
    simpa [V, etbaaHBlock_def, hqr] using
      eq_sum_etbaaMGSCoeff_add_etbaaMGSFinalRes V (etbaaWork A B r)
  have hslice_mul : ∀ (U : Tensor4 J₁ J₂ K₁ (2 * K₂) ℝ) (M : Tensor4 K₁ (2 * K₂) K₁ (2 * K₂) ℝ),
      rowBlockSlice (U * M) b = ∑ a : Fin 2, rowBlockSlice U a * blockTensorEntry M a b := by
    intro U M
    conv_lhs =>
      rw [← rowBlockSeq_rowBlockSlice U, ← blockTensorMatrix_blockTensorEntry M,
        rowBlockSeq_mul_blockTensorMatrix, rowBlockSlice_rowBlockSeq]
  have hpair_sum : ∀ (n : ℕ) (f : Fin (2 * n) → Tensor4 J₁ J₂ K₁ K₂ ℝ),
      (∑ s : Fin (2 * n), f s) =
        ∑ p : Fin n, ∑ a : Fin 2, f ⟨2 * p.1 + a.1, by omega⟩ := by
    intro n f
    let e : Fin n × Fin 2 ≃ Fin (2 * n) :=
      finProdFinEquiv.trans (finCongr (mul_comm n 2))
    rw [← e.sum_comp, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun a _ ↦ ?_
    congr 1
    ext
    simp [e, finProdFinEquiv]
    ring
  rw [hW, rowBlockSlice_add, rowBlockSlice_sum, hpair_sum (r + 2)]
  conv_rhs => rw [Fin.sum_univ_castSucc]
  congr 1
  · refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [hslice_mul]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    have hdiv1 : (2 * p.1 + a.1) / 2 = p.1 := by omega
    have hmod1 : (2 * p.1 + a.1) % 2 = a.1 := by omega
    have hdiv2 : (2 * r + b.1) / 2 = r := by omega
    have hmod2 : (2 * r + b.1) % 2 = b.1 := by omega
    have ha : (⟨(2 * p.1 + a.1) % 2, Nat.mod_lt _ two_pos⟩ : Fin 2) = a := Fin.ext hmod1
    have hb : (⟨(2 * r + b.1) % 2, Nat.mod_lt _ two_pos⟩ : Fin 2) = b := Fin.ext hmod2
    have hple : p.1 ≤ r := Nat.lt_succ_iff.mp p.isLt
    simp only [Fin.val_castSucc, blockTensorEntry_etbaaHBar, hdiv1, hdiv2, ha, hb, hple,
      ↓reduceDIte]
    have hH : ∀ (q : ℕ) (hq : q = r) (h : p.1 < q + 1),
        etbaaHBlock A B q ⟨p.1, h⟩ = etbaaHBlock A B r p := by
      rintro _ rfl _
      rfl
    rw [hH _ hdiv2 _]
  · rw [hslice_mul]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    have hdiv1 : (2 * (r + 1) + a.1) / 2 = r + 1 := by omega
    have hmod1 : (2 * (r + 1) + a.1) % 2 = a.1 := by omega
    have hdiv2 : (2 * r + b.1) / 2 = r := by omega
    have hmod2 : (2 * r + b.1) % 2 = b.1 := by omega
    have ha : (⟨(2 * (r + 1) + a.1) % 2, Nat.mod_lt _ two_pos⟩ : Fin 2) = a := Fin.ext hmod1
    have hb : (⟨(2 * r + b.1) % 2, Nat.mod_lt _ two_pos⟩ : Fin 2) = b := Fin.ext hmod2
    have hnotle : ¬ (r + 1 ≤ r) := by omega
    simp only [Fin.val_last, blockTensorEntry_etbaaHBar, hdiv1, hdiv2, ha, hb, hnotle, ↓reduceDIte,
      ↓reduceIte]

end Papers.arxiv_2305_09361
