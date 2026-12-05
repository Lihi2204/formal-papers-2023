module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guillaume Aubrun, Jing Bai, "Maximal
   exponent of the Lorentz cones", arXiv:2311.18634, https://arxiv.org/abs/2311.18634, DOI:
   https://doi.org/10.5802/crmath.649. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2311_18634.Defs
public import Papers.arxiv_2311_18634.UpperBound
public import Papers.arxiv_2311_18634.ConesAndSoles
public import Mathlib.Data.Set.Card

import Papers.arxiv_2311_18634.LowerBound
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Matrix.Spectrum
import PaperLib.Analysis.Matrix.HermitianInverse

/-!
# Maximal Exponents for Qubit Channels

This module formalizes Section 4 of Aubrun and Bai, *Maximal exponent of the Lorentz cones*
(`arXiv:2311.18634`), using standard Lean axioms only:

## Main declarations

* `hermitianToBloch` and `blochToHermitian`: the Bloch isomorphism
  `Matrix.HermFrobenius (Fin 2) ≃L[ℝ] EuclideanSpace ℝ (Fin 4)` identifying `psdCone 2`
  with `lorentzCone 4`, yielding `maximalExponent_psdCone_two_eq_lorentz`.
* `exists_quantumChannel_of_cp_primitive`: reduction of `M_2^+`-primitive completely positive maps
  to `M_2^+`-primitive quantum channels (CPTP) preserving the primitivity index.
* `exists_kraus_of_isCompletelyPositiveMap_two`: 4-term Kraus representation for qubit completely
  positive maps.
* `card_contactSet_le_two_of_primitive_qubit_channel` and `cpMaximalExponent_two_le`: the qubit
  no-pancake theorem and upper bound `cpMaximalExponent 2 ≤ 3`.
* `lemma_generic_unitary`, `exists_qubit_channel_index_three`, `cpMaximalExponent_two_eq_three`,
  and `theorem_qubits`: explicit construction of a primitive qubit channel of index `3` and proof
  that `γ(M_2^+) = 4` and `γ^{cp}(M_2^+) = 3`.

## Source correspondence

* Section 4 (`section:qubits`, `main.tex:383-428`): Theorem 9 (`main.tex:397-399`) and Lemma 10
  (`lemma:generic-unitary`, `main.tex:419-421`).

## Formalization Notes

* None.
-/

namespace Papers.arxiv_2311_18634

public section

noncomputable section

open scoped ComplexOrder InnerProductSpace Matrix MatrixOrder RealInnerProductSpace

/-! ### 2×2 Hermitian matrices and the Bloch isomorphism -/

section BlochIsomorphism

private lemma herm_diag_im_zero {X : Matrix (Fin 2) (Fin 2) ℂ} (hX : X.IsHermitian) (i : Fin 2) :
    (X i i).im = 0 := by
  have h := congrArg Complex.im (hX.apply i i)
  simp only [Complex.star_def, Complex.conj_im] at h; linarith

private lemma herm_trace_im_zero {X : Matrix (Fin 2) (Fin 2) ℂ} (hX : X.IsHermitian) :
    X.trace.im = 0 := by
  rw [Matrix.trace_fin_two, Complex.add_im, herm_diag_im_zero hX 0, herm_diag_im_zero hX 1,
    add_zero]

private lemma herm_re_det {X : Matrix (Fin 2) (Fin 2) ℂ} (hX : X.IsHermitian) :
    X.det.re = (X 0 0).re * (X 1 1).re - ‖X 1 0‖ ^ 2 := by
  rw [Matrix.det_fin_two, Complex.sub_re, Complex.mul_re, herm_diag_im_zero hX 0,
    herm_diag_im_zero hX 1, mul_zero, sub_zero, ← hX.apply 0 1, Complex.star_def,
    Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]

private lemma herm_det_im_zero {X : Matrix (Fin 2) (Fin 2) ℂ} (hX : X.IsHermitian) :
    X.det.im = 0 := by
  rw [Matrix.det_fin_two, Complex.sub_im, Complex.mul_im, herm_diag_im_zero hX 0,
    herm_diag_im_zero hX 1, mul_zero, zero_mul, add_zero, zero_sub, ← hX.apply 0 1,
    Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_im, neg_zero]

private lemma posSemidef_fin_two_iff {X : Matrix (Fin 2) (Fin 2) ℂ} (hX : X.IsHermitian) :
    X.PosSemidef ↔ 0 ≤ X.trace.re ∧ 0 ≤ X.det.re := by
  rw [hX.posSemidef_iff_minEigenvalue_nonneg]
  have hsum : hX.maxEigenvalue + hX.minEigenvalue = X.trace.re := hX.add_eigenvalues_fin_two
  have hprod : hX.maxEigenvalue * hX.minEigenvalue = X.det.re := hX.mul_eigenvalues_fin_two
  have hle := hX.minEigenvalue_le_maxEigenvalue
  exact ⟨fun h ↦ ⟨by linarith, hprod ▸ mul_nonneg (h.trans hle) h⟩,
    fun ⟨htr, hdet⟩ ↦ by nlinarith⟩

private lemma posDef_fin_two_iff {X : Matrix (Fin 2) (Fin 2) ℂ} (hX : X.IsHermitian) :
    X.PosDef ↔ 0 < X.trace.re ∧ 0 < X.det.re := by
  rw [hX.posDef_fin_two_iff_trace_pos_and_det_pos]
  have htr : X.trace = (X.trace.re : ℂ) := Complex.ext rfl (herm_trace_im_zero hX)
  have hdet : X.det = (X.det.re : ℂ) := Complex.ext rfl (herm_det_im_zero hX)
  conv_lhs => rw [htr, hdet, Complex.zero_lt_real, Complex.zero_lt_real]

private def hermToBlochFun (X : Matrix.HermFrobenius (Fin 2)) :
    EuclideanSpace ℝ (Fin 4) :=
  WithLp.toLp 2 ![2 * (X.toMatrix 1 0).re, 2 * (X.toMatrix 1 0).im,
    (X.toMatrix 0 0).re - (X.toMatrix 1 1).re, (X.toMatrix 0 0).re + (X.toMatrix 1 1).re]

private def blochToHermFun (x : EuclideanSpace ℝ (Fin 4)) :
    Matrix.HermFrobenius (Fin 2) :=
  Matrix.HermFrobenius.ofIsHermitian
    ((2⁻¹ : ℂ) • Matrix.of ![![((x 3 + x 2 : ℝ) : ℂ), (x 0 : ℂ) - Complex.I * (x 1 : ℂ)],
      ![(x 0 : ℂ) + Complex.I * (x 1 : ℂ), ((x 3 - x 2 : ℝ) : ℂ)]]) (by
      rw [Matrix.IsHermitian]; ext i j
      (fin_cases i <;> fin_cases j <;> simp [Matrix.conjTranspose_apply]); ring)

private def mkNormedCLE {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    (toFun : E → F) (invFun : F → E) (hadd : ∀ x y, toFun (x + y) = toFun x + toFun y)
    (hsmul : ∀ (c : ℝ) x, toFun (c • x) = c • toFun x)
    (hl : Function.LeftInverse invFun toFun) (hr : Function.RightInverse invFun toFun) :
    E ≃L[ℝ] F :=
  let e : E ≃ₗ[ℝ] F :=
    { toFun, invFun, map_add' := hadd, map_smul' := hsmul, left_inv := hl, right_inv := hr }
  have : FiniteDimensional ℝ E := e.symm.finiteDimensional
  { toLinearEquiv := e, continuous_toFun := e.toLinearMap.continuous_of_finiteDimensional,
    continuous_invFun := e.symm.toLinearMap.continuous_of_finiteDimensional }

/-- The Bloch continuous linear equivalence identifying `Matrix.HermFrobenius (Fin 2)` with
`ℝ^4`. -/
def hermitianToBloch := mkNormedCLE (E := Matrix.HermFrobenius (Fin 2))
  (F := EuclideanSpace ℝ (Fin 4)) hermToBlochFun blochToHermFun
    (fun X Y ↦ by
      apply WithLp.ofLp_injective 2; ext i; fin_cases i <;> simp [hermToBlochFun] <;> ring)
    (fun c X ↦ WithLp.ofLp_injective 2 <| by
      ext i; fin_cases i <;> simp [hermToBlochFun, Complex.real_smul] <;> ring)
    (fun X ↦ by
      apply Matrix.HermFrobenius.toMatrix_injective; ext i j
      have hX : X.toMatrix.IsHermitian := X.isHermitian_toMatrix
      have hi0 := herm_diag_im_zero hX 0; have hi1 := herm_diag_im_zero hX 1
      have h01r := congrArg Complex.re (hX.apply 0 1)
      have h01i := congrArg Complex.im (hX.apply 0 1)
      simp only [Complex.star_def, Complex.conj_re, Complex.conj_im] at h01r h01i
      fin_cases i <;> fin_cases j <;>
        simp only [hermToBlochFun, blochToHermFun, Matrix.HermFrobenius.toMatrix_ofIsHermitian,
          Matrix.smul_apply, smul_eq_mul, Matrix.of_apply, Matrix.cons_val_zero,
          Matrix.cons_val_one, Fin.isValue] <;>
        apply Complex.ext <;> simp <;> linarith)
    (fun x ↦ WithLp.ofLp_injective 2 <| by
      ext i; fin_cases i <;> simp [hermToBlochFun, blochToHermFun] <;> ring)

/-- The inverse Bloch continuous linear equivalence sending `x ∈ ℝ^4` to a `2 × 2` Hermitian
matrix via the Pauli decomposition. -/
def blochToHermitian := hermitianToBloch.symm

lemma hermitianToBloch_def :
    (hermitianToBloch : Matrix.HermFrobenius (Fin 2) → EuclideanSpace ℝ (Fin 4)) =
      fun X : Matrix.HermFrobenius (Fin 2) ↦
        WithLp.toLp 2 ![2 * (X.toMatrix 1 0).re,
          2 * (X.toMatrix 1 0).im,
          (X.toMatrix 0 0).re - (X.toMatrix 1 1).re,
          (X.toMatrix 0 0).re + (X.toMatrix 1 1).re] := by
  rfl

@[simp]
lemma hermitianToBloch_apply (X : Matrix.HermFrobenius (Fin 2)) :
    hermitianToBloch X =
      WithLp.toLp 2 ![2 * (X.toMatrix 1 0).re,
        2 * (X.toMatrix 1 0).im,
        (X.toMatrix 0 0).re - (X.toMatrix 1 1).re,
        (X.toMatrix 0 0).re + (X.toMatrix 1 1).re] := by
  rfl

@[simp]
lemma blochToHermitian_apply (x : EuclideanSpace ℝ (Fin 4)) :
    (blochToHermitian x).toMatrix =
      (2⁻¹ : ℂ) • Matrix.of ![![((x 3 + x 2 : ℝ) : ℂ), (x 0 : ℂ) - Complex.I * (x 1 : ℂ)],
        ![(x 0 : ℂ) + Complex.I * (x 1 : ℂ), ((x 3 - x 2 : ℝ) : ℂ)]] := by
  rfl

lemma blochToHermitian_hermitianToBloch (X : Matrix.HermFrobenius (Fin 2)) :
    blochToHermitian (hermitianToBloch X) = X := hermitianToBloch.symm_apply_apply X

lemma hermitianToBloch_blochToHermitian (x : EuclideanSpace ℝ (Fin 4)) :
    hermitianToBloch (blochToHermitian x) = x := hermitianToBloch.apply_symm_apply x

private lemma bloch_trace_re (X : Matrix.HermFrobenius (Fin 2)) :
    (X.toMatrix.trace).re = hermitianToBloch X 3 := by
  simp [Matrix.trace_fin_two, Fin.isValue]

private lemma bloch_det_re (X : Matrix.HermFrobenius (Fin 2)) :
    4 * (X.toMatrix.det).re = (hermitianToBloch X 3) ^ 2 -
      ((hermitianToBloch X 0) ^ 2 + (hermitianToBloch X 1) ^ 2 + (hermitianToBloch X 2) ^ 2) := by
  rw [herm_re_det X.isHermitian_toMatrix, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply, sq, sq]
  simp only [hermitianToBloch_apply, WithLp.ofLp_toLp, Fin.isValue]; norm_num; ring

private lemma bloch_re_trace_mul (X Y : Matrix.HermFrobenius (Fin 2)) :
    ((X.toMatrix * Y.toMatrix).trace).re =
      (2⁻¹ : ℝ) * ⟪hermitianToBloch X, hermitianToBloch Y⟫_ℝ := by
  conv_lhs => rw [← congrArg Matrix.HermFrobenius.toMatrix (blochToHermitian_hermitianToBloch X),
    ← congrArg Matrix.HermFrobenius.toMatrix (blochToHermitian_hermitianToBloch Y)]
  simp only [blochToHermitian_apply, Matrix.trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two,
    Matrix.smul_apply, smul_eq_mul, Matrix.of_apply, Fin.isValue, Matrix.cons_val_zero,
    Matrix.cons_val_one, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_four,
    star_trivial, Complex.add_re, Complex.mul_re, Complex.sub_re, Complex.ofReal_re,
    Complex.ofReal_im, Complex.I_re, Complex.I_im]
  norm_num; ring

private lemma mem_lorentzCone_four_iff {x : EuclideanSpace ℝ (Fin 4)} :
    x ∈ lorentzCone 4 ↔ √(x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2) ≤ x 3 := by
  rw [mem_lorentzCone_succ_iff (m := 3), Fin.sum_univ_three]; rfl

private lemma mem_interior_lorentzCone_four_iff {x : EuclideanSpace ℝ (Fin 4)} :
    x ∈ interior (lorentzCone 4) ↔ √(x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2) < x 3 := by
  rw [mem_interior_lorentzCone_succ_iff (m := 3), Fin.sum_univ_three]; rfl

private lemma hermitianToBloch_mem_lorentzCone_iff
    (X : Matrix.HermFrobenius (Fin 2)) :
    hermitianToBloch X ∈ lorentzCone 4 ↔ X ∈ psdCone 2 := by
  rw [mem_psdCone_iff, posSemidef_fin_two_iff X.isHermitian_toMatrix, mem_lorentzCone_four_iff,
    bloch_trace_re X, Real.sqrt_le_iff]
  exact ⟨fun ⟨hx3, hs⟩ ↦ ⟨hx3, by linarith [bloch_det_re X]⟩,
    fun ⟨hx3, hd⟩ ↦ ⟨hx3, by linarith [bloch_det_re X]⟩⟩

private lemma hermitianToBloch_mem_interior_lorentzCone_iff
    (X : Matrix.HermFrobenius (Fin 2)) :
    hermitianToBloch X ∈ interior (lorentzCone 4) ↔ X.toMatrix.PosDef := by
  rw [posDef_fin_two_iff X.isHermitian_toMatrix, mem_interior_lorentzCone_four_iff,
    bloch_trace_re X]
  refine ⟨fun h ↦ ?_, fun ⟨hx3, hd⟩ ↦ (Real.sqrt_lt' hx3).mpr (by linarith [bloch_det_re X])⟩
  have hx3 : 0 < hermitianToBloch X 3 := (Real.sqrt_nonneg _).trans_lt h
  rw [Real.sqrt_lt' hx3] at h; exact ⟨hx3, by linarith [bloch_det_re X]⟩

private lemma mem_interior_of_normed_congr {V₁ V₂ : Type*}
    [NormedAddCommGroup V₁] [NormedSpace ℝ V₁] [NormedAddCommGroup V₂] [NormedSpace ℝ V₂]
    {C₁ : Set V₁} {C₂ : Set V₂} (e : V₁ ≃L[ℝ] V₂) (he : e '' C₁ = C₂) (x : V₁) :
    x ∈ interior C₁ ↔ e x ∈ interior C₂ := by
  rw [← show e.toHomeomorph '' interior C₁ = interior C₂ by
    rw [e.toHomeomorph.image_interior]; exact congrArg interior he]
  exact ⟨fun hx ↦ ⟨x, hx, rfl⟩, fun ⟨y, hy, hyx⟩ ↦ e.injective hyx ▸ hy⟩

/-- Under the Bloch isomorphism, `psdCone 2` maps onto `lorentzCone 4`. -/
theorem hermitianToBloch_image_psdCone : hermitianToBloch '' psdCone 2 = lorentzCone 4 := by
  ext y
  refine ⟨fun ⟨X, hX, hXy⟩ ↦ hXy ▸ (hermitianToBloch_mem_lorentzCone_iff X).mpr hX, fun hy ↦ ?_⟩
  exact ⟨blochToHermitian y, (hermitianToBloch_mem_lorentzCone_iff (blochToHermitian y)).mp
    ((hermitianToBloch_blochToHermitian y).symm ▸ hy), hermitianToBloch_blochToHermitian y⟩

private lemma isProperCone_congr {V₁ V₂ : Type*} [NormedAddCommGroup V₁] [NormedSpace ℝ V₁]
    [NormedAddCommGroup V₂] [NormedSpace ℝ V₂] {C₁ : Set V₁} {C₂ : Set V₂}
    (e : V₁ ≃L[ℝ] V₂) (he : e '' C₁ = C₂) (hC₂ : IsProperCone C₂) : IsProperCone C₁ := by
  have hpre : C₁ = e ⁻¹' C₂ := by
    rw [← he]; ext x; exact ⟨fun hx ↦ ⟨x, hx, rfl⟩, fun ⟨y, hy, hyx⟩ ↦ e.injective hyx ▸ hy⟩
  have hmem : ∀ x, x ∈ C₁ ↔ e x ∈ C₂ := fun x ↦ by rw [hpre]; rfl
  rw [isProperCone_def]
  refine ⟨hpre ▸ hC₂.isClosed.preimage e.continuous, (hmem 0).mpr (by simpa using hC₂.zero_mem),
    fun x hx y hy ↦ (hmem _).mpr
      (by rw [map_add]; exact hC₂.add_mem ((hmem x).mp hx) ((hmem y).mp hy)),
    fun x hx t ht ↦ (hmem _).mpr (by rw [map_smul]; exact hC₂.smul_mem ((hmem x).mp hx) ht),
    fun x hx hnx ↦ e.injective (by
      simpa using hC₂.salient ((hmem x).mp hx) (by rw [← map_neg]; exact (hmem (-x)).mp hnx)),
    fun v ↦ ?_⟩
  obtain ⟨u, hu, w, hw, hsub⟩ := hC₂.generating (e v)
  exact ⟨e.symm u, (hmem _).mpr (by simpa using hu), e.symm w, (hmem _).mpr (by simpa using hw),
    e.injective (by simp [hsub])⟩

/-- `psdCone 2` is a proper convex cone in `Matrix.HermFrobenius (Fin 2)`. -/
theorem isProperCone_psdCone_two : IsProperCone (psdCone 2) :=
  isProperCone_congr hermitianToBloch hermitianToBloch_image_psdCone
    (isProperCone_lorentzCone (by norm_num))

/-- The maximal exponent of `psdCone 2` equals that of `lorentzCone 4`. -/
theorem maximalExponent_psdCone_two_eq_lorentz :
    maximalExponent (psdCone 2) = maximalExponent (lorentzCone 4) :=
  maximalExponent_congr hermitianToBloch hermitianToBloch_image_psdCone

/-- Restriction of a star-preserving `ℂ`-linear map on `M_2(ℂ)` to an `ℝ`-linear endomorphism of
`Matrix.HermFrobenius (Fin 2)`. -/
def restrictHermitian (Φ : Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℂ] Matrix (Fin 2) (Fin 2) ℂ)
    (hΦ : Matrix.IsStarPreservingMap Φ) :
    Matrix.HermFrobenius (Fin 2) →ₗ[ℝ] Matrix.HermFrobenius (Fin 2) where
  toFun X := Matrix.HermFrobenius.ofIsHermitian (Φ X.toMatrix)
    (hΦ.isHermitian X.isHermitian_toMatrix)
  map_add' X Y := Matrix.HermFrobenius.toMatrix_injective (by simp)
  map_smul' c X := Matrix.HermFrobenius.toMatrix_injective (by
    simp only [Matrix.HermFrobenius.toMatrix_ofIsHermitian, RingHom.id_apply, map_smul]
    exact Φ.map_smul_of_tower c _)

private lemma restrictHermitian_pow_apply
    (Φ : Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℂ] Matrix (Fin 2) (Fin 2) ℂ)
    (hΦ : Matrix.IsStarPreservingMap Φ) (k : ℕ) (X : Matrix.HermFrobenius (Fin 2)) :
    ((restrictHermitian Φ hΦ ^ k) X).toMatrix = (Φ ^ k) X.toMatrix :=
  Nat.rec rfl (fun _ ih ↦ by
    rw [pow_succ', pow_succ', mul_apply_eq_comp, mul_apply_eq_comp]; exact congrArg Φ ih) k

private lemma isStrictlyPsdPositive_pow_iff_restrict
    {Φ : Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℂ] Matrix (Fin 2) (Fin 2) ℂ}
    (hΦ : Matrix.IsStarPreservingMap Φ) (k : ℕ) :
    IsStrictlyPsdPositive (Φ ^ k) ↔
      IsStrictlyConePositive (psdCone 2) (restrictHermitian Φ hΦ ^ k) := by
  simp only [isStrictlyPsdPositive_iff, isStrictlyConePositive_iff, mem_psdCone_iff]
  refine ⟨fun h X hX hX0 ↦ ?_, fun h A hA hA0 ↦ ?_⟩
  · rw [mem_interior_of_normed_congr hermitianToBloch hermitianToBloch_image_psdCone _,
      hermitianToBloch_mem_interior_lorentzCone_iff, restrictHermitian_pow_apply]
    exact h _ hX fun h0 ↦ hX0 (Matrix.HermFrobenius.toMatrix_eq_zero_iff.mp h0)
  · have h1 := h (Matrix.HermFrobenius.ofIsHermitian A hA.isHermitian) hA
      fun h0 ↦ hA0 (by simpa using congrArg Matrix.HermFrobenius.toMatrix h0)
    rwa [mem_interior_of_normed_congr hermitianToBloch hermitianToBloch_image_psdCone _,
      hermitianToBloch_mem_interior_lorentzCone_iff, restrictHermitian_pow_apply,
      Matrix.HermFrobenius.toMatrix_ofIsHermitian] at h1

/-- `Φ` is `M_2^+`-primitive if and only if its restriction to Hermitian matrices is
`psdCone 2`-primitive. -/
theorem isPsdPrimitive_iff_restrict
    {Φ : Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℂ] Matrix (Fin 2) (Fin 2) ℂ}
    (hΦ : Matrix.IsStarPreservingMap Φ) :
    IsPsdPrimitive Φ ↔ IsConePrimitive (psdCone 2) (restrictHermitian Φ hΦ) := by
  have hpos : Matrix.IsPositiveMap Φ ↔ IsConePositive (psdCone 2) (restrictHermitian Φ hΦ) := by
    simp only [Matrix.isPositiveMap_iff, isConePositive_iff, mem_psdCone_iff]
    exact ⟨fun h X hX ↦ h hX, fun h A hA ↦
      h (Matrix.HermFrobenius.ofIsHermitian A hA.isHermitian) hA⟩
  simp only [isPsdPrimitive_iff, isConePrimitive_iff, hpos,
    isStrictlyPsdPositive_pow_iff_restrict hΦ]

/-- The `M_2^+`-primitivity index of `Φ` equals the `psdCone 2`-primitivity index of its
Hermitian restriction. -/
theorem psdPrimitivityIndex_eq_restrict
    {Φ : Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℂ] Matrix (Fin 2) (Fin 2) ℂ}
    (hΦ : Matrix.IsStarPreservingMap Φ) :
    psdPrimitivityIndex Φ = primitivityIndex (psdCone 2) (restrictHermitian Φ hΦ) := by
  simp only [psdPrimitivityIndex_def, primitivityIndex_def,
    isStrictlyPsdPositive_pow_iff_restrict hΦ]

end BlochIsomorphism

/-! ### CP-to-CPTP reduction -/

section CpToCptp

private lemma isCompletelyPositiveMap_unitaryChannel_any (M : Matrix (Fin 2) (Fin 2) ℂ) :
    Matrix.IsCompletelyPositiveMap (Matrix.unitaryChannel M) := by
  intro k X hX
  have hid : Matrix.idTensorMap (Fin k) (Matrix.unitaryChannel M) X =
      (Matrix.kronecker (1 : Matrix (Fin k) (Fin k) ℂ) M) * X *
        (Matrix.kronecker (1 : Matrix (Fin k) (Fin k) ℂ) M)ᴴ := by
    ext ⟨a, i⟩ ⟨b, j⟩
    have hL : ∀ (d : Fin k) (q : Fin 2),
        (Matrix.kronecker (1 : Matrix (Fin k) (Fin k) ℂ) M * X) (a, i) (d, q) =
          ∑ p : Fin 2, M i p * X (a, p) (d, q) := fun d q ↦ by
      simp only [Matrix.mul_apply, Fintype.sum_prod_type]
      rw [Finset.sum_eq_single a] <;> simp (config := {contextual := true}) [eq_comm]
    simp only [Matrix.idTensorMap_apply, Matrix.unitaryChannel_apply, Matrix.mul_apply,
      Fintype.sum_prod_type, hL, Matrix.conjTranspose_apply, Matrix.submatrix_apply]
    rw [Finset.sum_eq_single b] <;> simp (config := {contextual := true}) [eq_comm]
  rw [hid]; exact hX.mul_mul_conjTranspose_same _

private lemma isCompletelyPositiveMap_comp
    {Ψ Φ : Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℂ] Matrix (Fin 2) (Fin 2) ℂ}
    (hΨ : Matrix.IsCompletelyPositiveMap Ψ) (hΦ : Matrix.IsCompletelyPositiveMap Φ) :
    Matrix.IsCompletelyPositiveMap (Ψ.comp Φ) := fun k X hX ↦ by
  rw [Matrix.idTensorMap_comp, LinearMap.comp_apply]; exact hΨ k (hΦ k hX)

private lemma isCompletelyPositiveMap_smul {c : ℝ} (hc : 0 ≤ c)
    {Φ : Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℂ] Matrix (Fin 2) (Fin 2) ℂ}
    (hΦ : Matrix.IsCompletelyPositiveMap Φ) :
    Matrix.IsCompletelyPositiveMap ((c : ℂ) • Φ) := fun k X hX ↦ by
  rw [show Matrix.idTensorMap (Fin k) ((c : ℂ) • Φ) X = c • Matrix.idTensorMap (Fin k) Φ X by
    ext p q; simp [Matrix.idTensorMap_apply, Complex.real_smul]]
  exact (hΦ k hX).smul hc

private lemma trace_mul_vecMulVec_self_star (F : Matrix (Fin 2) (Fin 2) ℂ) (v : Fin 2 → ℂ) :
    (F * Matrix.vecMulVec v (star v)).trace = star v ⬝ᵥ Matrix.mulVec F v := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.vecMulVec_apply,
    dotProduct, Matrix.mulVec, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

private lemma trace_mul_conj_hermitian (F X : Matrix (Fin 2) (Fin 2) ℂ)
    (hF : F.IsHermitian) (hX : X.IsHermitian) :
    (F * X).trace = (((F * X).trace).re : ℂ) := by
  refine Complex.ext rfl ?_
  have hst : star (F * X).trace = (F * X).trace := by
    rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, hF.eq, hX.eq, Matrix.trace_mul_comm]
  have him := congrArg Complex.im hst
  simp only [Complex.star_def, Complex.conj_im, Complex.ofReal_im] at him ⊢; linarith

private lemma exists_dual_eigenvector_matrix
    {Φ : Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℂ] Matrix (Fin 2) (Fin 2) ℂ}
    (hprim : IsPsdPrimitive Φ) :
    ∃ r : ℝ, 0 < r ∧ ∃ F : Matrix (Fin 2) (Fin 2) ℂ,
      F.PosDef ∧ ∀ X : Matrix (Fin 2) (Fin 2) ℂ, (F * Φ X).trace = (r : ℂ) * (F * X).trace := by
  have hstar : Matrix.IsStarPreservingMap Φ := (isPsdPrimitive_iff.mp hprim).1.isStarPreservingMap
  have hcone_prim : IsConePrimitive (psdCone 2) (restrictHermitian Φ hstar) :=
    (isPsdPrimitive_iff_restrict hstar).mp hprim
  obtain ⟨r, hr, f, hf_int, hf_eig⟩ :=
    exists_dual_eigenvector_of_isConePrimitive isProperCone_psdCone_two hcone_prim
  let g : StrongDual ℝ (EuclideanSpace ℝ (Fin 4)) := f.comp blochToHermitian.toContinuousLinearMap
  let y : EuclideanSpace ℝ (Fin 4) := (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 4))).symm g
  set F_H : Matrix.HermFrobenius (Fin 2) := blochToHermitian ((2 : ℝ) • y)
  let F : Matrix (Fin 2) (Fin 2) ℂ := F_H.toMatrix
  have hF_herm : F.IsHermitian := F_H.isHermitian_toMatrix
  have htr_eq : ∀ X : Matrix.HermFrobenius (Fin 2),
      ((F * X.toMatrix).trace).re = f X := fun X ↦ by
    rw [bloch_re_trace_mul F_H X, hermitianToBloch_blochToHermitian, inner_smul_left,
      RCLike.conj_to_real, InnerProductSpace.toDual_symm_apply]
    change 2⁻¹ * (2 * f (blochToHermitian (hermitianToBloch X))) = f X
    rw [blochToHermitian_hermitianToBloch]; ring
  have hF_pd : F.PosDef := by
    rw [Matrix.posDef_iff_dotProduct_mulVec]; refine ⟨hF_herm, fun v hv ↦ ?_⟩
    set P : Matrix (Fin 2) (Fin 2) ℂ := Matrix.vecMulVec v (star v)
    have hP_psd : P.PosSemidef := Matrix.posSemidef_vecMulVec_self_star v
    have hP_ne : P ≠ 0 := fun h0 ↦ hv <| funext fun i ↦ by
      have hii := congrFun (congrFun h0 i) i
      simp only [P, Matrix.zero_apply, Matrix.vecMulVec_apply, Pi.star_apply, mul_eq_zero] at hii
      exact hii.elim id star_eq_zero.mp
    let PH : Matrix.HermFrobenius (Fin 2) :=
      Matrix.HermFrobenius.ofIsHermitian P hP_psd.isHermitian
    have hfP : 0 < f PH :=
      (mem_interior_dualCone_iff_forall_cone_pos isProperCone_psdCone_two).mp hf_int
        PH (mem_psdCone_iff.mpr hP_psd)
        (fun h0 ↦ hP_ne (by simpa [PH] using congrArg Matrix.HermFrobenius.toMatrix h0))
    rw [← trace_mul_vecMulVec_self_star, trace_mul_conj_hermitian F P hF_herm hP_psd.isHermitian,
      show ((F * P).trace).re = f PH from htr_eq PH, Complex.zero_lt_real]
    exact hfP
  have hHerm_eig : ∀ X : Matrix.HermFrobenius (Fin 2),
      (F * Φ X.toMatrix).trace = (r : ℂ) * (F * X.toMatrix).trace := fun X ↦ by
    rw [trace_mul_conj_hermitian F _ hF_herm (hstar.isHermitian X.isHermitian_toMatrix),
      trace_mul_conj_hermitian F _ hF_herm X.isHermitian_toMatrix]
    have hf_val : f (restrictHermitian Φ hstar X) = r * f X := by
      simpa [smul_eq_mul] using ContinuousLinearMap.ext_iff.mp hf_eig X
    rw [show ((F * Φ X.toMatrix).trace).re =
        f (restrictHermitian Φ hstar X) from htr_eq (restrictHermitian Φ hstar X),
      htr_eq X, hf_val, Complex.ofReal_mul]
  refine ⟨r, hr, F, hF_pd, fun X ↦ ?_⟩
  let H₁ : Matrix (Fin 2) (Fin 2) ℂ := (2⁻¹ : ℂ) • (X + Xᴴ)
  let H₂ : Matrix (Fin 2) (Fin 2) ℂ := (-(Complex.I / 2)) • (X - Xᴴ)
  have hH₁ : H₁.IsHermitian := by simp [H₁, Matrix.IsHermitian, add_comm]
  have hH₂ : H₂.IsHermitian := by
    dsimp only [H₂]; rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, Matrix.conjTranspose_sub,
      Matrix.conjTranspose_conjTranspose, ← neg_sub X Xᴴ, smul_neg, ← neg_smul]; simp [neg_div]
  have hX_eq : X = H₁ + Complex.I • H₂ := by
    ext i j; simp only [H₁, H₂, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    linear_combination ((X i j - Xᴴ i j) / 2) * Complex.I_sq
  (conv_lhs => rw [hX_eq]); (conv_rhs => rw [hX_eq])
  simp only [map_add, LinearMap.map_smul, Matrix.mul_add, Matrix.trace_add, Matrix.mul_smul,
    Matrix.trace_smul, smul_eq_mul,
    show (F * Φ H₁).trace = (r : ℂ) * (F * H₁).trace from
      hHerm_eig (Matrix.HermFrobenius.ofIsHermitian H₁ hH₁),
    show (F * Φ H₂).trace = (r : ℂ) * (F * H₂).trace from
      hHerm_eig (Matrix.HermFrobenius.ofIsHermitian H₂ hH₂)]; ring

/-- **CP-to-CPTP reduction** for `M_2^+`-primitive completely positive maps: every
`M_2^+`-primitive CP map can be conjugated to a `M_2^+`-primitive quantum channel (CPTP) with the
same primitivity index. -/
theorem exists_quantumChannel_of_cp_primitive
    {Φ : Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℂ] Matrix (Fin 2) (Fin 2) ℂ}
    (hcp : Matrix.IsCompletelyPositiveMap Φ) (hprim : IsPsdPrimitive Φ) :
    ∃ Ψ : Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℂ] Matrix (Fin 2) (Fin 2) ℂ,
      Matrix.IsQuantumChannel Ψ ∧ IsPsdPrimitive Ψ ∧
        psdPrimitivityIndex Ψ = psdPrimitivityIndex Φ := by
  obtain ⟨r, hr, F, hF_pd, hF_eig⟩ := exists_dual_eigenvector_matrix hprim
  set S : Matrix (Fin 2) (Fin 2) ℂ := CFC.sqrt F
  have hS_herm : S.IsHermitian := (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg F)).isHermitian
  have hSS : S * S = F := CFC.sqrt_mul_sqrt_self F hF_pd.posSemidef.nonneg
  have hS_det : IsUnit S.det := isUnit_of_mul_isUnit_left <| by
    rw [← Matrix.det_mul, hSS]; exact (Matrix.isUnit_iff_isUnit_det F).mp hF_pd.isUnit
  have hS_unit : IsUnit S := (Matrix.isUnit_iff_isUnit_det S).mpr hS_det
  have hS_inv_mul : S⁻¹ * S = 1 := Matrix.nonsing_inv_mul S hS_det
  have hS_mul_inv : S * S⁻¹ = 1 := Matrix.mul_nonsing_inv S hS_det
  have hSinv_herm : S⁻¹.IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_nonsing_inv, hS_herm.eq]
  have hSinv_unit : IsUnit S⁻¹ := Matrix.isUnit_nonsing_inv_iff.mpr hS_unit
  have hconj_id : ∀ A : Matrix (Fin 2) (Fin 2) ℂ, S * (S⁻¹ * A * S⁻¹) * S = A := fun A ↦ by
    simp only [Matrix.mul_assoc, hS_inv_mul, Matrix.mul_one]; rw [← Matrix.mul_assoc, hS_mul_inv,
      Matrix.one_mul]
  have hconj_inv_id : ∀ A : Matrix (Fin 2) (Fin 2) ℂ, S⁻¹ * (S * A * S) * S⁻¹ = A := fun A ↦ by
    simp only [Matrix.mul_assoc, hS_mul_inv, Matrix.mul_one]; rw [← Matrix.mul_assoc, hS_inv_mul,
      Matrix.one_mul]
  let Ψ : Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℂ] Matrix (Fin 2) (Fin 2) ℂ :=
    ((r⁻¹ : ℝ) : ℂ) • ((Matrix.unitaryChannel S).comp (Φ.comp (Matrix.unitaryChannel S⁻¹)))
  have hΨ_apply : ∀ X, Ψ X = ((r⁻¹ : ℝ) : ℂ) • (S * Φ (S⁻¹ * X * S⁻¹) * S) := fun X ↦ by
    change ((r⁻¹ : ℝ) : ℂ) • (S * Φ (S⁻¹ * X * (S⁻¹)ᴴ) * Sᴴ) = _; rw [hS_herm.eq, hSinv_herm.eq]
  have hΨ_cp : Matrix.IsCompletelyPositiveMap Ψ :=
    isCompletelyPositiveMap_smul (inv_nonneg.mpr hr.le)
      (isCompletelyPositiveMap_comp (isCompletelyPositiveMap_unitaryChannel_any S)
        (isCompletelyPositiveMap_comp hcp (isCompletelyPositiveMap_unitaryChannel_any S⁻¹)))
  have hΨ_tp : Matrix.IsTracePreservingMap Ψ := fun X ↦ by
    have h2 : S * S * (S⁻¹ * X * S⁻¹) = S * X * S⁻¹ := by
      rw [Matrix.mul_assoc S S, Matrix.mul_assoc S⁻¹, ← Matrix.mul_assoc S S⁻¹, hS_mul_inv,
        Matrix.one_mul, ← Matrix.mul_assoc]
    rw [hΨ_apply, Matrix.trace_smul, smul_eq_mul, Matrix.trace_mul_cycle S (Φ _) S, hSS,
      hF_eig (S⁻¹ * X * S⁻¹), ← hSS, h2, Matrix.trace_mul_cycle S X S⁻¹, hS_inv_mul,
      Matrix.one_mul]
    simp only [Complex.ofReal_inv]; field_simp [Complex.ofReal_ne_zero.mpr hr.ne']
  have hΨ_qc : Matrix.IsQuantumChannel Ψ := Matrix.isQuantumChannel_iff.mpr ⟨hΨ_cp, hΨ_tp⟩
  have hΨ_pow (k : ℕ) (X : Matrix (Fin 2) (Fin 2) ℂ) :
      (Ψ ^ k) X = ((r⁻¹ ^ k : ℝ) : ℂ) • (S * (Φ ^ k) (S⁻¹ * X * S⁻¹) * S) := by
    induction k generalizing X with
    | zero => simpa using (hconj_id X).symm
    | succ k ih =>
      rw [pow_succ' Ψ k, pow_succ' Φ k, mul_apply_eq_comp, mul_apply_eq_comp, hΨ_apply, ih]
      simp only [Matrix.mul_smul, Matrix.smul_mul, LinearMap.map_smul, hconj_inv_id, smul_smul,
        ← Complex.ofReal_mul, ← pow_succ']
  have hconj_pd : ∀ A, (S * A * S).PosDef ↔ A.PosDef := fun A ↦ by
    simpa [Matrix.star_eq_conjTranspose, hS_herm.eq] using
      Matrix.IsUnit.posDef_star_right_conjugate_iff (x := A) hS_unit
  have hconj_psd_inv : ∀ A, (S⁻¹ * A * S⁻¹).PosSemidef ↔ A.PosSemidef := fun A ↦ by
    simpa [Matrix.star_eq_conjTranspose, hSinv_herm.eq] using
      Matrix.IsUnit.posSemidef_star_right_conjugate_iff (x := A) hSinv_unit
  have hconj_ne_zero_inv : ∀ A, S⁻¹ * A * S⁻¹ ≠ 0 ↔ A ≠ 0 :=
    fun A ↦ ⟨fun h hA ↦ h (by simp [hA]), fun h h0 ↦ h (by rw [← hconj_id A, h0]; simp)⟩
  have hsp_iff : ∀ k : ℕ, IsStrictlyPsdPositive (Ψ ^ k) ↔ IsStrictlyPsdPositive (Φ ^ k) := by
    intro k; simp only [isStrictlyPsdPositive_iff]
    refine ⟨fun h A hA hA0 ↦ ?_, fun h A hA hA0 ↦ ?_⟩
    · have h1 := (h (S * A * S) (by simpa [Matrix.star_eq_conjTranspose, hS_herm.eq] using
        (Matrix.IsUnit.posSemidef_star_right_conjugate_iff (x := A) hS_unit).mpr hA)
        (fun h0 ↦ hA0 (by rw [← hconj_inv_id A, h0]; simp))).smul (pow_pos hr k)
      rw [hΨ_pow, hconj_inv_id, Complex.coe_smul, smul_smul, ← mul_pow,
        mul_inv_cancel₀ hr.ne', one_pow, one_smul] at h1
      exact (hconj_pd _).mp h1
    · rw [hΨ_pow, Complex.coe_smul]
      exact ((hconj_pd _).mpr (h (S⁻¹ * A * S⁻¹) ((hconj_psd_inv A).mpr hA)
        ((hconj_ne_zero_inv A).mpr hA0))).smul (pow_pos (inv_pos.mpr hr) k)
  exact ⟨Ψ, hΨ_qc, isPsdPrimitive_iff.mpr ⟨hΨ_qc.isPositiveMap,
    let ⟨k, hk, hsp⟩ := (isPsdPrimitive_iff.mp hprim).2; ⟨k, hk, (hsp_iff k).mpr hsp⟩⟩,
    by simp only [psdPrimitivityIndex_def, hsp_iff]⟩

end CpToCptp

/-! ### Choi–Kraus representation, no-pancake theorem, and `γ^{cp}(M_2^+) ≤ 3` -/

section ChoiKrausNoPancake

private lemma mat2_ext {A B : Matrix (Fin 2) (Fin 2) ℂ} (h00 : A 0 0 = B 0 0)
    (h01 : A 0 1 = B 0 1) (h10 : A 1 0 = B 1 0) (h11 : A 1 1 = B 1 1) : A = B := by
  ext i j; fin_cases i <;> fin_cases j <;> assumption

private lemma mul_vecMulVec_conjTranspose (M : Matrix (Fin 2) (Fin 2) ℂ) (u : Fin 2 → ℂ) :
    M * Matrix.vecMulVec u (star u) * Mᴴ = Matrix.vecMulVec (M *ᵥ u) (star (M *ᵥ u)) := by
  rw [Matrix.mul_vecMulVec, Matrix.vecMulVec_mul, Matrix.star_mulVec]

private lemma herm_spectral_entry {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι ℂ} (hM : M.IsHermitian) (a b : ι) :
    M a b = ∑ α : ι, (hM.eigenvalues α : ℂ) *
      (hM.eigenvectorUnitary : Matrix ι ι ℂ) a α *
        star ((hM.eigenvectorUnitary : Matrix ι ι ℂ) b α) := by
  have hspec := congrFun (congrFun hM.spectral_theorem a) b
  rw [Unitary.conjStarAlgAut_apply, ← Unitary.coe_star] at hspec
  change M a b = ((hM.eigenvectorUnitary : Matrix ι ι ℂ) *
    Matrix.diagonal (fun α ↦ (hM.eigenvalues α : ℂ)) *
    star (hM.eigenvectorUnitary : Matrix ι ι ℂ)) a b at hspec
  rw [hspec, Matrix.star_eq_conjTranspose, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  rw [Matrix.mul_apply, Finset.sum_eq_single α
    (fun β _ hβα ↦ by simp [Matrix.diagonal_apply_ne _ hβα]) (by simp)]
  simp only [Matrix.diagonal_apply_eq, Matrix.conjTranspose_apply]; ring

/-- **Choi–Kraus representation** for qubit completely positive maps: every completely positive map
`Φ : M_2(ℂ) → M_2(ℂ)` admits a 4-term Kraus decomposition `Φ X = ∑ j, K j * X * (K j)ᴴ`. -/
theorem exists_kraus_of_isCompletelyPositiveMap_two
    {Φ : Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℂ] Matrix (Fin 2) (Fin 2) ℂ}
    (hcp : Matrix.IsCompletelyPositiveMap Φ) :
    ∃ K : Fin 4 → Matrix (Fin 2) (Fin 2) ℂ,
      ∀ X : Matrix (Fin 2) (Fin 2) ℂ, Φ X = ∑ j : Fin 4, K j * X * (K j)ᴴ := by
  let v : Fin 2 × Fin 2 → ℂ := fun p ↦ if p.1 = p.2 then 1 else 0
  let E : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ := Matrix.vecMulVec v (star v)
  let J := Matrix.idTensorMap (Fin 2) Φ E
  have hJ_psd : J.PosSemidef :=
    hcp.isPositiveMap_idTensorMap (Fin 2) (Matrix.posSemidef_vecMulVec_self_star v)
  have hJ_herm : J.IsHermitian := hJ_psd.isHermitian
  let U := (hJ_herm.eigenvectorUnitary : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ)
  let ev : Fin 2 × Fin 2 → ℝ := hJ_herm.eigenvalues
  have hJ_single : ∀ a b i j : Fin 2, Φ (Matrix.single a b (1 : ℂ)) i j = J (a, i) (b, j) :=
    fun a b i j ↦ by
      have hsub : E.submatrix (a, ·) (b, ·) = Matrix.single a b (1 : ℂ) := by
        ext p q; simp only [E, v, Matrix.submatrix_apply, Matrix.vecMulVec_apply, Pi.star_apply,
          Matrix.single_apply]
        by_cases hpa : a = p <;> by_cases hqb : b = q <;> simp [hpa, hqb]
      rw [← hsub, ← Matrix.idTensorMap_apply (Fin 2) Φ E (a, i) (b, j)]
  let K_prod : Fin 2 × Fin 2 → Matrix (Fin 2) (Fin 2) ℂ :=
    fun α ↦ Matrix.of fun i a ↦ (√(ev α) : ℂ) * U (a, i) α
  let K : Fin 4 → Matrix (Fin 2) (Fin 2) ℂ := fun r ↦ K_prod (finProdFinEquiv.symm r)
  have hsingle : ∀ a b : Fin 2,
      Φ (Matrix.single a b (1 : ℂ)) = ∑ r : Fin 4, K r * Matrix.single a b (1 : ℂ) * (K r)ᴴ := by
    intro a b; ext i j
    rw [hJ_single, herm_spectral_entry hJ_herm (a, i) (b, j), Matrix.sum_apply,
      Equiv.sum_comp finProdFinEquiv.symm
        (fun α ↦ (K_prod α * Matrix.single a b (1 : ℂ) * (K_prod α)ᴴ) i j)]
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    have hterm : (K_prod α * Matrix.single a b (1 : ℂ) * (K_prod α)ᴴ) i j =
        K_prod α i a * star (K_prod α j b) := by
      rw [Matrix.mul_apply, Finset.sum_eq_single b]
      · rw [Matrix.mul_apply, Finset.sum_eq_single a]
        · simp [Matrix.conjTranspose_apply]
        · exact fun p _ hpa ↦ by simp [hpa.symm]
        · simp
      · intro q _ hqb; simp [Matrix.mul_apply, hqb.symm]
      · simp
    rw [hterm]; dsimp only [K_prod, Matrix.of_apply]
    rw [Complex.star_def, map_mul, Complex.conj_ofReal, ← Complex.star_def]
    have hsq : ((√(ev α) : ℝ) : ℂ) * ((√(ev α) : ℝ) : ℂ) = (ev α : ℂ) := by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt (hJ_psd.eigenvalues_nonneg α)]
    rw [show ((√(ev α) : ℂ) * U (a, i) α) * ((√(ev α) : ℂ) * star (U (b, j) α)) =
      (((√(ev α) : ℝ) : ℂ) * ((√(ev α) : ℝ) : ℂ)) * U (a, i) α * star (U (b, j) α) by ring, hsq]
  refine ⟨K, fun X ↦ ?_⟩
  have hX : X = ∑ a : Fin 2, ∑ b : Fin 2, X a b • Matrix.single a b (1 : ℂ) := by
    conv_lhs => rw [Matrix.matrix_eq_sum_single X]
    simp [Matrix.smul_single]
  conv_lhs => rw [hX]; simp only [map_sum, LinearMap.map_smul, hsingle, Finset.smul_sum]
  have h1 : ∀ a : Fin 2,
      (∑ b : Fin 2, ∑ r : Fin 4, X a b • (K r * Matrix.single a b (1 : ℂ) * (K r)ᴴ)) =
        ∑ r : Fin 4, ∑ b : Fin 2, K r * (X a b • Matrix.single a b (1 : ℂ)) * (K r)ᴴ :=
    fun a ↦ Finset.sum_comm.trans <| Finset.sum_congr rfl fun r _ ↦
      Finset.sum_congr rfl fun b _ ↦ by rw [Matrix.mul_smul, Matrix.smul_mul]
  simp_rw [h1]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  conv_rhs => rw [hX]; simp only [Matrix.mul_sum, Matrix.sum_mul]

private lemma re_det_sum_vecMulVec {ι : Type*} [Fintype ι] (u : ι → Fin 2 → ℂ) :
    ((∑ j : ι, Matrix.vecMulVec (u j) (star (u j))).det).re =
      (2⁻¹ : ℝ) * ∑ j : ι, ∑ k : ι, ‖u j 0 * u k 1 - u j 1 * u k 0‖ ^ 2 := by
  have h2 : 2 * (∑ j : ι, Matrix.vecMulVec (u j) (star (u j))).det = ∑ j : ι, ∑ k : ι,
      (u j 0 * u k 1 - u j 1 * u k 0) * star (u j 0 * u k 1 - u j 1 * u k 0) := by
    have hterm (j k : ι) : (u j 0 * u k 1 - u j 1 * u k 0) *
        star (u j 0 * u k 1 - u j 1 * u k 0) =
        (u j 0 * star (u j 0)) * (u k 1 * star (u k 1)) +
          (u j 1 * star (u j 1)) * (u k 0 * star (u k 0)) -
          (u j 0 * star (u j 1)) * (u k 1 * star (u k 0)) -
          (u j 1 * star (u j 0)) * (u k 0 * star (u k 1)) := by
      simp only [star_sub, star_mul']; ring
    simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.sum_mul_sum]
    rw [Matrix.det_fin_two]; simp only [Matrix.sum_apply, Matrix.vecMulVec_apply, Pi.star_apply]
    ring
  have h := congrArg Complex.re h2
  have hr : ∀ z : ℂ, (z * star z).re = ‖z‖ ^ 2 := fun z ↦ by
    rw [Complex.star_def, Complex.mul_conj, ← Complex.normSq_eq_norm_sq, Complex.ofReal_re]
  change ((2 : ℝ) * (∑ j : ι, Matrix.vecMulVec (u j) (star (u j))).det).re = _ at h
  rw [Complex.re_ofReal_mul] at h; simp only [Complex.re_sum, hr] at h; linarith

private lemma deg_two_homogeneous_vanishing {a b c : ℂ} {v : Fin 3 → Fin 2 → ℂ}
    (hnonprop : ∀ i j : Fin 3, i ≠ j → v i 0 * v j 1 - v i 1 * v j 0 ≠ 0)
    (hzero : ∀ i : Fin 3, a * (v i 0) ^ 2 + b * (v i 0 * v i 1) + c * (v i 1) ^ 2 = 0) :
    a = 0 ∧ b = 0 ∧ c = 0 := by
  let M : Matrix (Fin 3) (Fin 3) ℂ := fun i ↦ ![(v i 0) ^ 2, v i 0 * v i 1, (v i 1) ^ 2]
  have hdet_ne : M.det ≠ 0 := by
    rw [show M.det = (v 0 0 * v 1 1 - v 0 1 * v 1 0) * (v 0 0 * v 2 1 - v 0 1 * v 2 0) *
        (v 1 0 * v 2 1 - v 1 1 * v 2 0) by
      rw [Matrix.det_fin_three]; simp only [M, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val]; ring]
    exact mul_ne_zero (mul_ne_zero (hnonprop 0 1 (by decide))
      (hnonprop 0 2 (by decide))) (hnonprop 1 2 (by decide))
  let coeffs : Fin 3 → ℂ := ![a, b, c]
  have hmul : M *ᵥ coeffs = 0 := by
    ext i; simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, M, coeffs,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.zero_apply]
    linear_combination hzero i
  have hadj : M.det • coeffs = 0 := by
    rw [← Matrix.one_mulVec coeffs, ← Matrix.smul_mulVec, ← Matrix.adjugate_mul M,
      ← Matrix.mulVec_mulVec, hmul, Matrix.mulVec_zero]
  have hcoeffs : coeffs = 0 := (smul_eq_zero.mp hadj).resolve_left hdet_ne
  exact ⟨congrFun hcoeffs 0, congrFun hcoeffs 1, congrFun hcoeffs 2⟩

private def embed3 (v : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 4) :=
  WithLp.toLp 2 ![v 0, v 1, v 2, 1]

private def proj3 (x : EuclideanSpace ℝ (Fin 4)) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![x 0, x 1, x 2]

private lemma proj3_add (x y : EuclideanSpace ℝ (Fin 4)) : proj3 (x + y) = proj3 x + proj3 y :=
  WithLp.ofLp_injective 2 <| by ext i; fin_cases i <;> rfl

private lemma proj3_smul (r : ℝ) (x : EuclideanSpace ℝ (Fin 4)) :
    proj3 (r • x) = r • proj3 x :=
  WithLp.ofLp_injective 2 <| by ext i; fin_cases i <;> rfl

private def blochState (v : EuclideanSpace ℝ (Fin 3)) :
    Matrix.HermFrobenius (Fin 2) :=
  blochToHermitian (embed3 v)

private lemma blochState_trace (v : EuclideanSpace ℝ (Fin 3)) :
    (blochState v).toMatrix.trace = 1 := by
  have hre : ((blochState v).toMatrix.trace).re = 1 := by
    rw [bloch_trace_re (blochState v), blochState, hermitianToBloch_blochToHermitian]; simp [embed3]
  exact Complex.ext hre (herm_trace_im_zero (blochState v).isHermitian_toMatrix)

private lemma norm_sq_fin_three (v : EuclideanSpace ℝ (Fin 3)) :
    ‖v‖ ^ 2 = v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]; simp only [Real.norm_eq_abs, sq_abs]

private lemma blochState_posSemidef_iff (v : EuclideanSpace ℝ (Fin 3)) :
    (blochState v).toMatrix.PosSemidef ↔ v ∈ unitBall 3 := by
  rw [← mem_psdCone_iff, ← hermitianToBloch_mem_lorentzCone_iff, blochState,
    hermitianToBloch_blochToHermitian, mem_lorentzCone_four_iff, mem_unitBall_iff]
  change √(v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2) ≤ 1 ↔ ‖v‖ ≤ 1
  rw [← norm_sq_fin_three v, Real.sqrt_sq (norm_nonneg v)]

private lemma blochState_posDef_iff (v : EuclideanSpace ℝ (Fin 3)) :
    (blochState v).toMatrix.PosDef ↔ v ∈ interior (unitBall 3) := by
  rw [← hermitianToBloch_mem_interior_lorentzCone_iff, blochState,
    hermitianToBloch_blochToHermitian, mem_interior_lorentzCone_four_iff, mem_interior_unitBall_iff]
  change √(v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2) < 1 ↔ ‖v‖ < 1
  rw [← norm_sq_fin_three v, Real.sqrt_sq (norm_nonneg v)]

private lemma blochState_re_det (v : EuclideanSpace ℝ (Fin 3)) :
    4 * ((blochState v).toMatrix.det).re = 1 - ‖v‖ ^ 2 := by
  rw [bloch_det_re (blochState v), blochState, hermitianToBloch_blochToHermitian, norm_sq_fin_three]
  simp [embed3]

private lemma blochState_eq_vecMulVec_of_mem_unitSphere {v : EuclideanSpace ℝ (Fin 3)}
    (hv : v ∈ unitSphere 3) :
    ∃ ψ : Fin 2 → ℂ, star ψ ⬝ᵥ ψ = 1 ∧
      (blochState v).toMatrix = Matrix.vecMulVec ψ (star ψ) := by
  have hnorm : v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 = 1 := by
    rw [← norm_sq_fin_three, mem_unitSphere_iff.mp hv, one_pow]
  have hv2_sq : v 2 ^ 2 ≤ 1 := by linarith [sq_nonneg (v 0), sq_nonneg (v 1)]
  by_cases hv2 : v 2 = -1
  · have hv0 : v 0 = 0 := by nlinarith [sq_nonneg (v 1)]
    have hv1 : v 1 = 0 := by nlinarith
    refine ⟨![0, 1], by simp [dotProduct], mat2_ext ?_ ?_ ?_ ?_⟩ <;>
      simp [blochState, embed3, blochToHermitian_apply, Matrix.vecMulVec_apply, hv0, hv1, hv2]
    norm_num
  · have hv2_gt : -1 < v 2 := lt_of_le_of_ne (by nlinarith) (Ne.symm hv2)
    set t : ℝ := (1 + v 2) / 2
    have ht_pos : 0 < t := by dsimp [t]; linarith
    have ht_sq : √t * √t = t := Real.mul_self_sqrt ht_pos.le
    have hrtℂ : ((√t : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr ht_pos).ne'
    let ψ : Fin 2 → ℂ := fun i ↦ if i = 0 then ((√t : ℝ) : ℂ)
      else ((v 0 : ℂ) + Complex.I * (v 1 : ℂ)) / ((2 * √t : ℝ) : ℂ)
    have hψ0 : ψ 0 = ((√t : ℝ) : ℂ) := rfl
    have hψ1 : ψ 1 = ((v 0 : ℂ) + Complex.I * (v 1 : ℂ)) / ((2 * √t : ℝ) : ℂ) := rfl
    have hs0 : star (ψ 0) = ((√t : ℝ) : ℂ) := by simp [hψ0]
    have hs1 : star (ψ 1) = ((v 0 : ℂ) - Complex.I * (v 1 : ℂ)) / ((2 * √t : ℝ) : ℂ) := by
      rw [hψ1, Complex.star_def, map_div₀, map_add, map_mul, Complex.conj_ofReal,
        Complex.conj_ofReal, Complex.conj_I, Complex.conj_ofReal]; ring
    have h00 : ψ 0 * star (ψ 0) = (t : ℂ) := by rw [hs0, hψ0, ← Complex.ofReal_mul, ht_sq]
    have h11 : ψ 1 * star (ψ 1) = ((1 - v 2 : ℝ) : ℂ) / 2 := by
      rw [hs1, hψ1, div_mul_div_comm]
      have hnum : ((v 0 : ℂ) + Complex.I * (v 1 : ℂ)) * ((v 0 : ℂ) - Complex.I * (v 1 : ℂ)) =
          ((v 0 ^ 2 + v 1 ^ 2 : ℝ) : ℂ) := by
        rw [show ((v 0 : ℂ) + Complex.I * v 1) * (v 0 - Complex.I * v 1) =
          v 0 ^ 2 - Complex.I ^ 2 * v 1 ^ 2 by ring, Complex.I_sq]; push_cast; ring
      have hden : ((2 * √t : ℝ) : ℂ) * ((2 * √t : ℝ) : ℂ) = ((2 * (1 + v 2) : ℝ) : ℂ) := by
        rw [← Complex.ofReal_mul]; congr 1; nlinarith [ht_sq, show t = (1 + v 2) / 2 from rfl]
      rw [hnum, hden, show v 0 ^ 2 + v 1 ^ 2 = (1 - v 2) * (1 + v 2) by linarith]
      have ht2 : (1 + (v 2 : ℂ)) ≠ 0 := by exact_mod_cast (by linarith : (1 + v 2 : ℝ) ≠ 0)
      push_cast; field_simp [ht2]
    have hnorm_ψ : star ψ ⬝ᵥ ψ = 1 := by
      simp only [dotProduct, Fin.sum_univ_two, Pi.star_apply]
      rw [mul_comm (star (ψ 0)), mul_comm (star (ψ 1)), h00, h11]; simp [t]; ring
    refine ⟨ψ, hnorm_ψ, mat2_ext ?_ ?_ ?_ ?_⟩ <;>
      simp only [blochState, embed3, blochToHermitian_apply, Matrix.smul_apply, smul_eq_mul,
        Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        Fin.isValue, Matrix.vecMulVec_apply, Pi.star_apply]
    · rw [h00]; simp [t]; ring
    · rw [hψ0, hs1]; push_cast; field_simp [hrtℂ]
    · rw [hψ1, hs0]; push_cast; field_simp [hrtℂ]
    · rw [h11]; push_cast; ring

private lemma vecMulVec_nonprop_of_ne {ψ₁ ψ₂ : Fin 2 → ℂ}
    (h1 : star ψ₁ ⬝ᵥ ψ₁ = 1) (h2 : star ψ₂ ⬝ᵥ ψ₂ = 1)
    (hne : Matrix.vecMulVec ψ₁ (star ψ₁) ≠ Matrix.vecMulVec ψ₂ (star ψ₂)) :
    ψ₁ 0 * ψ₂ 1 - ψ₁ 1 * ψ₂ 0 ≠ 0 := by
  intro hdet; have hcross : ψ₁ 0 * ψ₂ 1 = ψ₁ 1 * ψ₂ 0 := sub_eq_zero.mp hdet
  have hnz : ψ₁ 0 ≠ 0 ∨ ψ₁ 1 ≠ 0 := by
    by_contra h0; push Not at h0; simp [dotProduct, Fin.sum_univ_two, h0.1, h0.2] at h1
  have hprop : ∃ c : ℂ, ψ₂ = c • ψ₁ := by
    rcases hnz with h0 | h1'
    · refine ⟨ψ₂ 0 / ψ₁ 0, funext fun i ↦ ?_⟩; fin_cases i
      · simp [smul_eq_mul, div_mul_cancel₀ _ h0]
      · change ψ₂ 1 = ψ₂ 0 / ψ₁ 0 * ψ₁ 1; field_simp [h0]; linear_combination hcross
    · refine ⟨ψ₂ 1 / ψ₁ 1, funext fun i ↦ ?_⟩; fin_cases i
      · change ψ₂ 0 = ψ₂ 1 / ψ₁ 1 * ψ₁ 0; field_simp [h1']; linear_combination -hcross
      · simp [smul_eq_mul, div_mul_cancel₀ _ h1']
  obtain ⟨c, hc⟩ := hprop
  have hcs : c * star c = 1 := by
    have h2' := h2; rw [hc] at h2'
    simp only [dotProduct, Fin.sum_univ_two, Pi.star_apply, Pi.smul_apply, smul_eq_mul,
      star_mul'] at h1 h2'; linear_combination h2' - (c * star c) * h1
  apply hne; ext i j; rw [hc]
  simp only [Matrix.vecMulVec_apply, Pi.star_apply, Pi.smul_apply, smul_eq_mul, star_mul']
  linear_combination -(ψ₁ i * star (ψ₁ j)) * hcs

private lemma trace_pos_re_of_posSemidef_ne_zero {A : Matrix (Fin 2) (Fin 2) ℂ}
    (hA : A.PosSemidef) (hA0 : A ≠ 0) : 0 < A.trace.re := by
  have htr_nn : 0 ≤ A.trace.re := (posSemidef_fin_two_iff hA.isHermitian).mp hA |>.1
  refine lt_of_le_of_ne htr_nn fun h0 ↦ hA0 <| hA.trace_eq_zero_iff.mp ?_
  exact Complex.ext h0.symm (herm_trace_im_zero hA.isHermitian)

private def embed0 (w : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 4) :=
  WithLp.toLp 2 ![w 0, w 1, w 2, 0]

/-- The affine endomorphism of `ℝ^3` induced by a qubit quantum channel on the Bloch ball. -/
def blochAffine (Φ : Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℂ] Matrix (Fin 2) (Fin 2) ℂ)
    (hqc : Matrix.IsQuantumChannel Φ) :
    EuclideanSpace ℝ (Fin 3) →ᵃ[ℝ] EuclideanSpace ℝ (Fin 3) where
  toFun v :=
    proj3 (hermitianToBloch (restrictHermitian Φ hqc.isStarPreservingMap (blochState v)))
  linear :=
    { toFun := fun w ↦
        proj3 (hermitianToBloch (restrictHermitian Φ hqc.isStarPreservingMap
          (blochToHermitian (embed0 w))))
      map_add' := fun w₁ w₂ ↦ by
        rw [show embed0 (w₁ + w₂) = embed0 w₁ + embed0 w₂ from WithLp.ofLp_injective 2 <| by
          ext i; fin_cases i <;> simp [embed0], map_add, map_add, map_add, proj3_add]
      map_smul' := fun r w ↦ by
        rw [show embed0 (r • w) = r • embed0 w from WithLp.ofLp_injective 2 <| by
          ext i; fin_cases i <;> simp [embed0], map_smul, map_smul, map_smul, proj3_smul]; rfl }
  map_vadd' := fun p v ↦ by
    have hsum : embed3 (v +ᵥ p) = embed0 v + embed3 p := WithLp.ofLp_injective 2 <| by
      ext i; fin_cases i <;> simp [embed3, embed0, vadd_eq_add, add_comm]
    rw [show blochState (v +ᵥ p) = blochToHermitian (embed3 (v +ᵥ p)) from rfl, hsum, map_add,
      map_add, map_add, proj3_add]; rfl

private lemma blochState_blochAffine
    {Φ : Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℂ] Matrix (Fin 2) (Fin 2) ℂ}
    (hqc : Matrix.IsQuantumChannel Φ) (v : EuclideanSpace ℝ (Fin 3)) :
    blochState (blochAffine Φ hqc v) =
      restrictHermitian Φ hqc.isStarPreservingMap (blochState v) := by
  set Y := restrictHermitian Φ hqc.isStarPreservingMap (blochState v)
  have htr : Y.toMatrix.trace = 1 := by
    change (Φ (blochState v).toMatrix).trace = 1
    rw [hqc.isTracePreservingMap, blochState_trace]
  have hy3 : hermitianToBloch Y 3 = 1 := by rw [← bloch_trace_re Y, htr, Complex.one_re]
  have hemb : embed3 (blochAffine Φ hqc v) = hermitianToBloch Y := by
    apply WithLp.ofLp_injective 2; ext i; fin_cases i <;> first | rfl | exact hy3.symm
  rw [blochState, hemb, blochToHermitian_hermitianToBloch]

private lemma blochState_affineIterate
    {Φ : Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℂ] Matrix (Fin 2) (Fin 2) ℂ}
    (hqc : Matrix.IsQuantumChannel Φ) (k : ℕ) (v : EuclideanSpace ℝ (Fin 3)) :
    blochState (affineIterate (blochAffine Φ hqc) k v) =
      (restrictHermitian Φ hqc.isStarPreservingMap ^ k) (blochState v) :=
  Nat.rec (by simp) (fun _ ih ↦ by
    rw [affineIterate_succ, AffineMap.comp_apply, blochState_blochAffine, ih, pow_succ',
      mul_apply_eq_comp]) k

private lemma isAffinePositive_blochAffine
    {Φ : Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℂ] Matrix (Fin 2) (Fin 2) ℂ}
    (hqc : Matrix.IsQuantumChannel Φ) :
    IsAffinePositive (unitBall 3) (blochAffine Φ hqc) := by
  rw [isAffinePositive_iff]; intro v hv
  rw [← blochState_posSemidef_iff, blochState_blochAffine]
  exact hqc.isPositiveMap ((blochState_posSemidef_iff v).mpr hv)

private lemma isStrictlyAffinePositive_blochAffine_iterate_iff
    {Φ : Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℂ] Matrix (Fin 2) (Fin 2) ℂ}
    (hqc : Matrix.IsQuantumChannel Φ) (k : ℕ) :
    IsStrictlyAffinePositive (unitBall 3) (affineIterate (blochAffine Φ hqc) k) ↔
      IsStrictlyPsdPositive (Φ ^ k) := by
  simp only [isStrictlyAffinePositive_iff, isStrictlyPsdPositive_iff]
  constructor
  · intro h A hA hA0
    have htr_pos : 0 < A.trace.re := trace_pos_re_of_posSemidef_ne_zero hA hA0
    let A₁ : Matrix (Fin 2) (Fin 2) ℂ := (A.trace.re)⁻¹ • A
    have hA₁_psd : A₁.PosSemidef := hA.smul (inv_pos.mpr htr_pos).le
    have hA₁_tr : A₁.trace = 1 := by
      have htr : A.trace = (A.trace.re : ℂ) := Complex.ext rfl (herm_trace_im_zero hA.isHermitian)
      rw [Matrix.trace_smul, Complex.real_smul]; conv_lhs => rhs; rw [htr]
      rw [← Complex.ofReal_mul, inv_mul_cancel₀ htr_pos.ne', Complex.ofReal_one]
    let A₁H : Matrix.HermFrobenius (Fin 2) :=
      Matrix.HermFrobenius.ofIsHermitian A₁ hA₁_psd.isHermitian
    let v : EuclideanSpace ℝ (Fin 3) := proj3 (hermitianToBloch A₁H)
    have hbv : blochState v = A₁H := by
      have hx3 : hermitianToBloch A₁H 3 = 1 := by
        rw [← bloch_trace_re A₁H, show A₁H.toMatrix = A₁ from rfl, hA₁_tr, Complex.one_re]
      have hemb : embed3 v = hermitianToBloch A₁H := by
        apply WithLp.ofLp_injective 2; ext i; fin_cases i <;> first | rfl | exact hx3.symm
      rw [blochState, hemb, blochToHermitian_hermitianToBloch]
    have hk_pd : ((Φ ^ k) A₁).PosDef := by
      have hk := h v ((blochState_posSemidef_iff v).mp (by rw [hbv]; exact hA₁_psd))
      rwa [← blochState_posDef_iff, blochState_affineIterate, hbv,
        restrictHermitian_pow_apply] at hk
    rw [show A = A.trace.re • A₁ by dsimp [A₁]; rw [smul_smul, mul_inv_cancel₀ htr_pos.ne',
      one_smul], (Φ ^ k).map_smul_of_tower]
    exact hk_pd.smul htr_pos
  · intro h v hv
    rw [← blochState_posDef_iff, blochState_affineIterate, restrictHermitian_pow_apply]
    exact h _ ((blochState_posSemidef_iff v).mpr hv) fun h0 ↦ by
      have ht := blochState_trace v; rw [h0, Matrix.trace_zero] at ht; exact zero_ne_one ht

private lemma isAffinePrimitive_blochAffine_iff
    {Φ : Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℂ] Matrix (Fin 2) (Fin 2) ℂ}
    (hqc : Matrix.IsQuantumChannel Φ) :
    IsAffinePrimitive (unitBall 3) (blochAffine Φ hqc) ↔ IsPsdPrimitive Φ := by
  simp only [isAffinePrimitive_iff, isPsdPrimitive_iff,
    isStrictlyAffinePositive_blochAffine_iterate_iff hqc]
  exact ⟨fun h ↦ ⟨hqc.isPositiveMap, h.2⟩, fun h ↦ ⟨isAffinePositive_blochAffine hqc, h.2⟩⟩

private lemma affinePrimitivityIndex_blochAffine
    {Φ : Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℂ] Matrix (Fin 2) (Fin 2) ℂ}
    (hqc : Matrix.IsQuantumChannel Φ) :
    affinePrimitivityIndex (unitBall 3) (blochAffine Φ hqc) = psdPrimitivityIndex Φ := by
  simp only [affinePrimitivityIndex_def, psdPrimitivityIndex_def,
    isStrictlyAffinePositive_blochAffine_iterate_iff hqc]

/-- **No-pancake theorem** for primitive qubit quantum channels: the contact set `C(T)` of the
induced Bloch-ball affine map has at most two points. -/
theorem card_contactSet_le_two_of_primitive_qubit_channel
    {Φ : Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℂ] Matrix (Fin 2) (Fin 2) ℂ}
    (hqc : Matrix.IsQuantumChannel Φ) (hprim : IsPsdPrimitive Φ) :
    (contactSet 3 (blochAffine Φ hqc)).Finite ∧
      (contactSet 3 (blochAffine Φ hqc)).ncard ≤ 2 := by
  set T := blochAffine Φ hqc
  have hT_prim : IsAffinePrimitive (unitBall 3) T :=
    (isAffinePrimitive_blochAffine_iff hqc).mpr hprim
  have hle2 : ∀ q₀ q₁ q₂ : EuclideanSpace ℝ (Fin 3),
      q₀ ∈ contactSet 3 T → q₁ ∈ contactSet 3 T → q₂ ∈ contactSet 3 T →
        q₀ = q₁ ∨ q₀ = q₂ ∨ q₁ = q₂ := by
    intro q₀ q₁ q₂ hq₀ hq₁ hq₂
    by_contra hdist; push Not at hdist; obtain ⟨h01, h02, h12⟩ := hdist
    let q : Fin 3 → EuclideanSpace ℝ (Fin 3) := ![q₀, q₁, q₂]
    have hqC : ∀ i : Fin 3, q i ∈ contactSet 3 T := fun i ↦ by fin_cases i <;> assumption
    have hqS : ∀ i : Fin 3, q i ∈ unitSphere 3 := fun i ↦ (mem_contactSet_iff.mp (hqC i)).1
    choose p hpS hpq using fun i ↦ (mem_contactSet_iff.mp (hqC i)).2
    have hp_ne : ∀ i j : Fin 3, i ≠ j → p i ≠ p j := fun i j hij heq ↦ by
      have hqe : q i = q j := by rw [← hpq i, ← hpq j, heq]
      fin_cases i <;> fin_cases j <;> simp_all [q]
    choose ψ hψ_norm hψ_eq using fun i ↦ blochState_eq_vecMulVec_of_mem_unitSphere (hpS i)
    have hnonprop : ∀ i j : Fin 3, i ≠ j → ψ i 0 * ψ j 1 - ψ i 1 * ψ j 0 ≠ 0 := fun i j hij ↦
      vecMulVec_nonprop_of_ne (hψ_norm i) (hψ_norm j) fun heq ↦ hp_ne i j hij <| by
        rw [← hψ_eq i, ← hψ_eq j] at heq
        have hemb := congrArg WithLp.ofLp
          (blochToHermitian.injective (Matrix.HermFrobenius.toMatrix_injective heq))
        apply WithLp.ofLp_injective 2; ext k; fin_cases k <;>
          [exact congrFun hemb 0; exact congrFun hemb 1; exact congrFun hemb 2]
    obtain ⟨K, hK⟩ := exists_kraus_of_isCompletelyPositiveMap_two hqc.isCompletelyPositiveMap
    have hΦ_vec : ∀ u : Fin 2 → ℂ, Φ (Matrix.vecMulVec u (star u)) =
        ∑ m : Fin 4, Matrix.vecMulVec (K m *ᵥ u) (star (K m *ᵥ u)) := fun u ↦ by
      rw [hK]; exact Finset.sum_congr rfl fun m _ ↦ mul_vecMulVec_conjTranspose (K m) u
    have hdet_zero : ∀ m n : Fin 4, ∀ i : Fin 3,
        (K m *ᵥ ψ i) 0 * (K n *ᵥ ψ i) 1 - (K m *ᵥ ψ i) 1 * (K n *ᵥ ψ i) 0 = 0 := fun m n i ↦ by
      have hdet_q : ((blochState (q i)).toMatrix.det).re = 0 := by
        have h4 := blochState_re_det (q i)
        rw [mem_unitSphere_iff.mp (hqS i), one_pow, sub_self] at h4; linarith
      rw [show (blochState (q i)).toMatrix =
          Φ (Matrix.vecMulVec (ψ i) (star (ψ i))) by
        rw [← hpq i, ← hψ_eq i]
        exact congrArg Matrix.HermFrobenius.toMatrix (blochState_blochAffine hqc (p i)),
        hΦ_vec, re_det_sum_vecMulVec] at hdet_q
      have hm := (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ Finset.sum_nonneg fun k _ ↦
        sq_nonneg _).mp (by linarith : (∑ j : Fin 4, ∑ k : Fin 4,
          ‖(K j *ᵥ ψ i) 0 * (K k *ᵥ ψ i) 1 - (K j *ᵥ ψ i) 1 * (K k *ᵥ ψ i) 0‖ ^ 2) = 0)
        m (Finset.mem_univ m)
      exact norm_eq_zero.mp <| sq_eq_zero_iff.mp <|
        (Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦ sq_nonneg _).mp hm n (Finset.mem_univ n)
    have hcoeff_zero : ∀ m n : Fin 4,
        (K m 0 0 * K n 1 0 - K m 1 0 * K n 0 0) = 0 ∧
        (K m 0 0 * K n 1 1 + K m 0 1 * K n 1 0 - K m 1 0 * K n 0 1 - K m 1 1 * K n 0 0) = 0 ∧
        (K m 0 1 * K n 1 1 - K m 1 1 * K n 0 1) = 0 := fun m n ↦
      deg_two_homogeneous_vanishing hnonprop fun i ↦ by
        have h1 := hdet_zero m n i
        simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two] at h1; linear_combination h1
    have hT_sphere : ∀ x ∈ unitSphere 3, T x ∈ unitSphere 3 := fun x hxS ↦ by
      obtain ⟨u, _, hu_eq⟩ := blochState_eq_vecMulVec_of_mem_unitSphere hxS
      have hdet_Tx : ((blochState (T x)).toMatrix.det).re = 0 := by
        rw [show (blochState (T x)).toMatrix =
            Φ (Matrix.vecMulVec u (star u)) by
          rw [← hu_eq]
          exact congrArg Matrix.HermFrobenius.toMatrix (blochState_blochAffine hqc x),
          hΦ_vec, re_det_sum_vecMulVec]
        have hzero (m n : Fin 4) :
            (K m *ᵥ u) 0 * (K n *ᵥ u) 1 - (K m *ᵥ u) 1 * (K n *ᵥ u) 0 = 0 := by
          obtain ⟨ha, hb, hc⟩ := hcoeff_zero m n
          simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
          linear_combination (u 0) ^ 2 * ha + (u 0 * u 1) * hb + (u 1) ^ 2 * hc
        simp [hzero]
      have h4 := blochState_re_det (T x); rw [hdet_Tx, mul_zero] at h4
      rw [mem_unitSphere_iff]; nlinarith [norm_nonneg (T x)]
    have hiter_sphere : ∀ k : ℕ, ∀ x ∈ unitSphere 3, affineIterate T k x ∈ unitSphere 3 :=
      Nat.rec (fun x hx ↦ by simpa using hx) fun _ ih x hx ↦ by
        rw [affineIterate_succ, AffineMap.comp_apply]; exact hT_sphere _ (ih x hx)
    obtain ⟨_, k, _, hk_sp⟩ := isAffinePrimitive_iff.mp hT_prim
    let e₀ : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![1, 0, 0]
    have he₀S : e₀ ∈ unitSphere 3 := by
      rw [mem_unitSphere_iff]
      nlinarith [norm_nonneg e₀, show ‖e₀‖ ^ 2 = 1 by rw [norm_sq_fin_three]; simp [e₀]]
    have hk_int := mem_interior_unitBall_iff.mp <| isStrictlyAffinePositive_iff.mp hk_sp e₀ <|
      mem_unitBall_iff.mpr (mem_unitSphere_iff.mp he₀S).le
    linarith [mem_unitSphere_iff.mp (hiter_sphere k e₀ he₀S)]
  set s := contactSet 3 T
  by_cases h0 : s = ∅
  · simp [h0]
  · obtain ⟨a, ha⟩ := Set.nonempty_iff_ne_empty.mpr h0
    have hsub : ∃ b, s ⊆ ({a, b} : Set (EuclideanSpace ℝ (Fin 3))) := by
      by_cases h1 : ∃ b ∈ s, b ≠ a
      · obtain ⟨b, hb, hba⟩ := h1; exact ⟨b, fun x hx ↦ by
          rcases hle2 a b x ha hb hx with h | rfl | rfl <;>
            [exact absurd h.symm hba; simp; simp]⟩
      · push Not at h1; exact ⟨a, fun x hx ↦ by simp [h1 x hx]⟩
    obtain ⟨b, hsub⟩ := hsub
    exact ⟨(Set.finite_singleton b |>.insert a).subset hsub,
      (Set.ncard_le_ncard hsub (Set.finite_singleton b |>.insert a)).trans
        (by simpa using Set.ncard_insert_le a {b})⟩

/-- Upper bound on the completely positive maximal exponent for qubits: `γ^{cp}(M_2^+) ≤ 3`. -/
theorem cpMaximalExponent_two_le : cpMaximalExponent 2 ≤ 3 := by
  rw [cpMaximalExponent_le_iff]; intro Φ hcp hprim
  obtain ⟨Ψ, hΨ_qc, hΨ_prim, hidx_eq⟩ := exists_quantumChannel_of_cp_primitive hcp hprim
  rw [← hidx_eq, ← affinePrimitivityIndex_blochAffine hΨ_qc]
  set T := blochAffine Ψ hΨ_qc
  have hT_prim : IsAffinePrimitive (unitBall 3) T :=
    (isAffinePrimitive_blochAffine_iff hΨ_qc).mpr hΨ_prim
  have hT_pos : IsAffinePositive (unitBall 3) T := isAffinePositive_blochAffine hΨ_qc
  have hiter : ∀ k, ∀ y ∈ unitBall 3, affineIterate T k y ∈ unitBall 3 :=
    Nat.rec (fun y hy ↦ by simpa using hy) fun _ ih y hy ↦ by
      rw [affineIterate_succ, AffineMap.comp_apply]
      exact isAffinePositive_iff.mp hT_pos _ (ih y hy)
  suffices hempty : contactSet 3 (affineIterate T 3) = ∅ by
    exact_mod_cast affinePrimitivityIndex_le (by norm_num)
      (isStrictlyAffinePositive_of_contactSet_empty (by norm_num)
        (isAffinePositive_iff.mpr (hiter 3)) hempty)
  let A : ℕ → Set (EuclideanSpace ℝ (Fin 3)) := fun k ↦ contactSet 3 (affineIterate T k)
  obtain ⟨hA1_fin, hA1_card⟩ := card_contactSet_le_two_of_primitive_qubit_channel hΨ_qc hΨ_prim
  have hA1_eq : A 1 = contactSet 3 T := affineIterate_one T ▸ rfl
  rw [← hA1_eq] at hA1_fin hA1_card
  have hsub21 : A 2 ⊆ A 1 := contactSet_iterate_antitone hT_pos 1
  have hsub32 : A 3 ⊆ A 2 := contactSet_iterate_antitone hT_pos 2
  by_cases h21 : A 2 = A 1
  · exact Set.subset_empty_iff.mp <|
      hsub32.trans (hsub21.trans (contactSet_iterate_eq_empty_of_eq hT_prim h21).subset)
  · by_cases h32 : A 3 = A 2
    · exact Set.subset_empty_iff.mp <|
        hsub32.trans (contactSet_iterate_eq_empty_of_eq hT_prim h32).subset
    · have hlt21 := Set.ncard_lt_ncard (lt_of_le_of_ne hsub21 h21) hA1_fin
      have hlt32 := Set.ncard_lt_ncard (lt_of_le_of_ne hsub32 h32) (hA1_fin.subset hsub21)
      exact (Set.ncard_eq_zero ((hA1_fin.subset hsub21).subset hsub32)).mp (by omega)

end ChoiKrausNoPancake

/-! ### Extremal qubit channel with `γ(M_2^+, Φ) = 3` and `γ^{cp}(M_2^+) = 3` -/

section ExtremalQubitChannel

private def colMat (v₀ v₁ : Fin 2 → ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i j ↦ if j = 0 then v₀ i else v₁ i

private lemma colMat_conjTranspose_mul (v₀ v₁ : Fin 2 → ℂ)
    (h00 : star v₀ ⬝ᵥ v₀ = 1) (h01 : star v₀ ⬝ᵥ v₁ = 0)
    (h10 : star v₁ ⬝ᵥ v₀ = 0) (h11 : star v₁ ⬝ᵥ v₁ = 1) :
    (colMat v₀ v₁)ᴴ * colMat v₀ v₁ = 1 := by
  refine mat2_ext ?_ ?_ ?_ ?_ <;>
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, colMat, Matrix.of_apply,
      Fin.sum_univ_two, ite_true, ite_false, one_ne_zero, Matrix.one_apply_eq,
      Matrix.one_apply_ne, ne_eq, zero_ne_one, not_false_eq_true]
  · simpa [dotProduct, Fin.sum_univ_two] using h00
  · simpa [dotProduct, Fin.sum_univ_two] using h01
  · simpa [dotProduct, Fin.sum_univ_two] using h10
  · simpa [dotProduct, Fin.sum_univ_two] using h11

private lemma colMat_mulVec (v₀ v₁ w : Fin 2 → ℂ) :
    colMat v₀ v₁ *ᵥ w = w 0 • v₀ + w 1 • v₁ := by
  ext i; simp [colMat, Matrix.mulVec, dotProduct, Fin.sum_univ_two, mul_comm]

private lemma colMat_conjTranspose_mulVec (v₀ v₁ w : Fin 2 → ℂ) :
    (colMat v₀ v₁)ᴴ *ᵥ w = fun j ↦ if j = 0 then star v₀ ⬝ᵥ w else star v₁ ⬝ᵥ w := by
  ext j; fin_cases j <;> simp [colMat, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

private lemma norm_toLp_of_sq_two {a b : ℂ} (h : ‖a‖ ^ 2 + ‖b‖ ^ 2 = 1) :
    ‖WithLp.toLp 2 ![a, b]‖ = 1 := by
  have hsq : ‖WithLp.toLp 2 ![a, b]‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; exact h
  nlinarith [norm_nonneg (WithLp.toLp 2 ![a, b])]

private lemma star_dot_self_of_norm_one {u : EuclideanSpace ℂ (Fin 2)} (hu : ‖u‖ = 1) :
    star u.ofLp ⬝ᵥ u.ofLp = 1 := by
  have h1 : ⟪u, u⟫_ℂ = ((‖u‖ : ℂ) ^ 2) := inner_self_eq_norm_sq_to_K (𝕜 := ℂ) u
  rwa [hu, Complex.ofReal_one, one_pow, EuclideanSpace.inner_eq_star_dotProduct,
    dotProduct_comm] at h1

/-- Given unit vectors `φ_+, φ_-, ψ_+, ψ_- ∈ ℂ^2` with `0 < |⟪φ_+, φ_-⟫| < 1`, there exists a
unitary matrix `U ∈ U(2)` mapping `φ_+` to `ψ_-` such that `U φ_-` is neither proportional to
`ψ_+` nor to `ψ_-`. -/
theorem lemma_generic_unitary
    {φ_pos φ_neg ψ_pos ψ_neg : EuclideanSpace ℂ (Fin 2)}
    (hφp : ‖φ_pos‖ = 1) (hφn : ‖φ_neg‖ = 1)
    (hψp : ‖ψ_pos‖ = 1) (hψn : ‖ψ_neg‖ = 1)
    (hpos : 0 < ‖⟪φ_pos, φ_neg⟫_ℂ‖) (hlt : ‖⟪φ_pos, φ_neg⟫_ℂ‖ < 1) :
    ∃ U : Matrix.unitaryGroup (Fin 2) ℂ,
      (U.1 *ᵥ φ_pos.ofLp) = ψ_neg.ofLp ∧
        (∀ c : ℂ, (U.1 *ᵥ φ_neg.ofLp) ≠ c • ψ_pos.ofLp) ∧
        (∀ c : ℂ, (U.1 *ᵥ φ_neg.ofLp) ≠ c • ψ_neg.ofLp) := by
  have hφp1 := star_dot_self_of_norm_one hφp; have hφn1 := star_dot_self_of_norm_one hφn
  have hψp1 := star_dot_self_of_norm_one hψp; have hψn1 := star_dot_self_of_norm_one hψn
  let perp (u : Fin 2 → ℂ) : Fin 2 → ℂ := fun i ↦ if i = 0 then -(star (u 1)) else star (u 0)
  have hperp1 : ∀ u : Fin 2 → ℂ, star u ⬝ᵥ u = 1 → star (perp u) ⬝ᵥ perp u = 1 := fun u hu ↦ by
    simp only [dotProduct, Fin.sum_univ_two, Pi.star_apply, perp, ite_true, ite_false,
      one_ne_zero, star_neg, star_star] at hu ⊢; linear_combination hu
  have hperp_orth : ∀ u : Fin 2 → ℂ, star u ⬝ᵥ perp u = 0 := fun u ↦ by
    simp [dotProduct, Fin.sum_univ_two, perp]; ring
  have hperp_orth' : ∀ u : Fin 2 → ℂ, star (perp u) ⬝ᵥ u = 0 := fun u ↦ by
    simp [dotProduct, Fin.sum_univ_two, perp]; ring
  let χ : Fin 2 → ℂ := perp φ_pos.ofLp; let ω : Fin 2 → ℂ := perp ψ_neg.ofLp
  have hχ1 : star χ ⬝ᵥ χ = 1 := hperp1 _ hφp1; have hω1 : star ω ⬝ᵥ ω = 1 := hperp1 _ hψn1
  let W₁ : Matrix (Fin 2) (Fin 2) ℂ := colMat φ_pos.ofLp χ
  have hW₁_mul : W₁ᴴ * W₁ = 1 :=
    colMat_conjTranspose_mul _ _ hφp1 (hperp_orth _) (hperp_orth' _) hχ1
  have hW₁_mul' : W₁ * W₁ᴴ = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp
      (Matrix.mem_unitaryGroup_iff'.mpr (by simpa [Matrix.star_eq_conjTranspose] using hW₁_mul))
  let mkU (ε : ℂ) (hε : star ε * ε = 1) : Matrix.unitaryGroup (Fin 2) ℂ :=
    let W₂ : Matrix (Fin 2) (Fin 2) ℂ := colMat ψ_neg.ofLp (ε • ω)
    have hW₂_mul : W₂ᴴ * W₂ = 1 := colMat_conjTranspose_mul _ _ hψn1
      (by rw [dotProduct_smul, hperp_orth ψ_neg.ofLp, smul_zero])
      (by rw [star_smul, smul_dotProduct, hperp_orth' ψ_neg.ofLp, smul_zero])
      (by rw [star_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, hω1,
        mul_one]; simpa [mul_comm] using hε)
    ⟨W₂ * W₁ᴴ, Matrix.mem_unitaryGroup_iff'.mpr <| by
      rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_mul,
        Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc, ← Matrix.mul_assoc W₂ᴴ W₂,
        hW₂_mul, Matrix.one_mul, hW₁_mul']⟩
  let a : ℂ := star φ_pos.ofLp ⬝ᵥ φ_neg.ofLp; let b : ℂ := star χ ⬝ᵥ φ_neg.ofLp
  have ha_eq : a = ⟪φ_pos, φ_neg⟫_ℂ := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
  have ha0 : a ≠ 0 := by rw [← norm_pos_iff, ha_eq]; exact hpos
  have hab : ‖a‖ ^ 2 + ‖b‖ ^ 2 = 1 := by
    have hw_eq : W₁ᴴ *ᵥ φ_neg.ofLp = fun j ↦ if j = 0 then a else b :=
      colMat_conjTranspose_mulVec _ _ _
    have hw : star (W₁ᴴ *ᵥ φ_neg.ofLp) ⬝ᵥ (W₁ᴴ *ᵥ φ_neg.ofLp) = 1 := by
      rw [Matrix.star_mulVec, Matrix.conjTranspose_conjTranspose, Matrix.dotProduct_mulVec,
        Matrix.vecMul_vecMul, hW₁_mul', Matrix.vecMul_one]; exact hφn1
    rw [hw_eq] at hw; simp only [dotProduct, Fin.sum_univ_two, Pi.star_apply, ite_true,
      ite_false, one_ne_zero] at hw
    have hn (z : ℂ) : (star z * z).re = ‖z‖ ^ 2 := by
      rw [mul_comm, Complex.star_def, Complex.mul_conj, ← Complex.normSq_eq_norm_sq,
        Complex.ofReal_re]
    rw [← hn a, ← hn b, ← Complex.add_re, hw, Complex.one_re]
  have hb0 : b ≠ 0 := fun hb ↦ by
    rw [hb, norm_zero, zero_pow two_ne_zero, add_zero, ha_eq, sq] at hab
    nlinarith [norm_nonneg ⟪φ_pos, φ_neg⟫_ℂ]
  have hU_pos : ∀ ε hε, ((mkU ε hε).1 *ᵥ φ_pos.ofLp) = ψ_neg.ofLp := fun ε hε ↦ by
    have hWφ : W₁ᴴ *ᵥ φ_pos.ofLp = ![1, 0] := by
      rw [colMat_conjTranspose_mulVec]; ext j
      fin_cases j <;> [simpa using hφp1; simpa using hperp_orth' φ_pos.ofLp]
    change (colMat ψ_neg.ofLp (ε • ω) * W₁ᴴ) *ᵥ φ_pos.ofLp = ψ_neg.ofLp
    rw [← Matrix.mulVec_mulVec, hWφ, colMat_mulVec]; simp
  have hU_neg : ∀ ε hε, ((mkU ε hε).1 *ᵥ φ_neg.ofLp) = a • ψ_neg.ofLp + (ε * b) • ω :=
    fun ε hε ↦ by
      have hWφ : W₁ᴴ *ᵥ φ_neg.ofLp = ![a, b] := by
        rw [colMat_conjTranspose_mulVec]; ext j; fin_cases j <;> rfl
      change (colMat ψ_neg.ofLp (ε • ω) * W₁ᴴ) *ᵥ φ_neg.ofLp = _
      rw [← Matrix.mulVec_mulVec, hWφ, colMat_mulVec]; simp [smul_smul, mul_comm b ε]
  have hnot_ψn : ∀ ε hε, ε ≠ 0 → ∀ c : ℂ, ((mkU ε hε).1 *ᵥ φ_neg.ofLp) ≠ c • ψ_neg.ofLp :=
    fun ε hε hε0 c hc ↦ by
      rw [hU_neg ε hε] at hc; have hd := congrArg (fun v ↦ star ω ⬝ᵥ v) hc
      have hωψ : star ω ⬝ᵥ ψ_neg.ofLp = 0 := hperp_orth' ψ_neg.ofLp
      simp only [dotProduct_add, dotProduct_smul, smul_eq_mul, hωψ, hω1] at hd
      exact mul_ne_zero hε0 hb0 (by linear_combination hd)
  have h1ε : star (1 : ℂ) * 1 = 1 := by norm_num
  have hm1ε : star (-1 : ℂ) * (-1) = 1 := by norm_num
  by_cases h1 : ∀ c : ℂ, ((mkU 1 h1ε).1 *ᵥ φ_neg.ofLp) ≠ c • ψ_pos.ofLp
  · exact ⟨mkU 1 h1ε, hU_pos 1 h1ε, h1, hnot_ψn 1 h1ε one_ne_zero⟩
  · push Not at h1; obtain ⟨c₁, hc₁⟩ := h1
    by_cases h2 : ∀ c : ℂ, ((mkU (-1) hm1ε).1 *ᵥ φ_neg.ofLp) ≠ c • ψ_pos.ofLp
    · exact ⟨mkU (-1) hm1ε, hU_pos (-1) hm1ε, h2, hnot_ψn (-1) hm1ε (by norm_num)⟩
    · push Not at h2; obtain ⟨c₂, hc₂⟩ := h2
      rw [hU_neg 1 h1ε] at hc₁; rw [hU_neg (-1) hm1ε] at hc₂; exfalso
      have hψn_eq : ψ_neg.ofLp = ((c₁ + c₂) / (2 * a)) • ψ_pos.ofLp := by
        ext i; have hi := congrFun hc₁ i; have hj := congrFun hc₂ i
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hi hj ⊢
        field_simp [ha0]; linear_combination hi + hj
      have hω_eq : ω = ((c₁ - c₂) / (2 * b)) • ψ_pos.ofLp := by
        ext i; have hi := congrFun hc₁ i; have hj := congrFun hc₂ i
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hi hj ⊢
        field_simp [hb0]; linear_combination hi - hj
      have horth : star ω ⬝ᵥ ψ_neg.ofLp = 0 := hperp_orth' ψ_neg.ofLp
      rw [hω_eq, hψn_eq, star_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul,
        hψp1, mul_one] at horth
      rcases mul_eq_zero.mp horth with hk₂ | hk₁
      · rw [star_eq_zero.mp hk₂, zero_smul] at hω_eq; simp [hω_eq] at hω1
      · rw [hk₁, zero_smul] at hψn_eq; simp [hψn_eq] at hψn1

/-- Existence of a primitive qubit quantum channel with `M_2^+`-primitivity index `3`. -/
theorem exists_qubit_channel_index_three :
    ∃ Φ : Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℂ] Matrix (Fin 2) (Fin 2) ℂ,
      Matrix.IsQuantumChannel Φ ∧ IsPsdPrimitive Φ ∧ psdPrimitivityIndex Φ = 3 := by
  let s : ℝ := √3 / 2; let c : ℝ := 1 / 2; let r2 : ℝ := √2
  have hs_sq : s ^ 2 = 3 / 4 := by dsimp [s]; rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num
  have hc_sq : c ^ 2 = 1 / 4 := by dsimp [c]; norm_num
  have hr2_sq : r2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hr2_ne : (r2 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by norm_num)).ne'
  have hs_pos : 0 < s := by dsimp [s]; positivity
  have hc_pos : 0 < c := by dsimp [c]; positivity
  let A : Matrix (Fin 2) (Fin 2) ℂ := !![(s : ℂ), 0; 0, (c : ℂ)]
  let B : Matrix (Fin 2) (Fin 2) ℂ := !![0, (s : ℂ); (c : ℂ), 0]
  let Ψ : Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℂ] Matrix (Fin 2) (Fin 2) ℂ := Matrix.krausChannel ![A, B]
  have hsc_c : (s : ℂ) * (s : ℂ) + (c : ℂ) * (c : ℂ) = 1 := by
    norm_cast; rw [← sq, ← sq, hs_sq, hc_sq]; norm_num
  have hcs_c : (c : ℂ) * (c : ℂ) + (s : ℂ) * (s : ℂ) = 1 := by rw [add_comm, hsc_c]
  have hΨ_qc : Matrix.IsQuantumChannel Ψ := Matrix.isQuantumChannel_krausChannel <| by
    rw [Fin.sum_univ_two]; refine mat2_ext ?_ ?_ ?_ ?_ <;>
      simp [A, B, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two, hsc_c, hcs_c]
  let ψ_pos : EuclideanSpace ℂ (Fin 2) := WithLp.toLp 2 ![(1 / r2 : ℂ), (1 / r2 : ℂ)]
  let ψ_neg : EuclideanSpace ℂ (Fin 2) := WithLp.toLp 2 ![(1 / r2 : ℂ), -(1 / r2 : ℂ)]
  let φ_pos : EuclideanSpace ℂ (Fin 2) := WithLp.toLp 2 ![(s : ℂ), (c : ℂ)]
  let φ_neg : EuclideanSpace ℂ (Fin 2) := WithLp.toLp 2 ![(s : ℂ), -(c : ℂ)]
  have hr2_norm : ‖(1 / (r2 : ℂ))‖ ^ 2 = 1 / 2 := by
    rw [show (1 / (r2 : ℂ)) = ((1 / r2 : ℝ) : ℂ) by push_cast; rfl]
    simp [one_div, inv_pow, hr2_sq]
  have hψp_norm : ‖ψ_pos‖ = 1 := norm_toLp_of_sq_two (by rw [hr2_norm]; norm_num)
  have hψn_norm : ‖ψ_neg‖ = 1 := norm_toLp_of_sq_two (by rw [norm_neg, hr2_norm]; norm_num)
  have hφp_norm : ‖φ_pos‖ = 1 := norm_toLp_of_sq_two (by simp [hs_sq, hc_sq]; norm_num)
  have hφn_norm : ‖φ_neg‖ = 1 := norm_toLp_of_sq_two (by simp [hs_sq, hc_sq]; norm_num)
  have hinner : ⟪φ_pos, φ_neg⟫_ℂ = ((1 / 2 : ℝ) : ℂ) := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
    simp only [φ_pos, φ_neg, Matrix.cons_val_zero, Matrix.cons_val_one, Pi.star_apply,
      Complex.star_def, Complex.conj_ofReal, Fin.isValue]
    norm_cast; rw [← sq, neg_mul, ← sq, hs_sq, hc_sq]; norm_num
  have hnorm_in : ‖⟪φ_pos, φ_neg⟫_ℂ‖ = 1 / 2 := by
    rw [hinner, Complex.norm_real, Real.norm_of_nonneg (by norm_num)]
  obtain ⟨U, hU_pos, hU_nψp, hU_nψn⟩ := lemma_generic_unitary hφp_norm hφn_norm hψp_norm hψn_norm
    (by rw [hnorm_in]; norm_num) (by rw [hnorm_in]; norm_num)
  let Φ := (Matrix.unitaryChannel U.1).comp Ψ
  have hΦ_qc : Matrix.IsQuantumChannel Φ :=
    (Matrix.isQuantumChannel_unitaryChannel_of_mem_unitaryGroup U.2).comp hΨ_qc
  let ρ_pos := Matrix.vecMulVec ψ_pos.ofLp (star ψ_pos.ofLp)
  let ρ_neg := Matrix.vecMulVec ψ_neg.ofLp (star ψ_neg.ofLp)
  have hΨ_vec : ∀ u : Fin 2 → ℂ, Ψ (Matrix.vecMulVec u (star u)) =
      Matrix.vecMulVec (A *ᵥ u) (star (A *ᵥ u)) +
        Matrix.vecMulVec (B *ᵥ u) (star (B *ᵥ u)) := fun u ↦ by
    rw [Matrix.krausChannel_apply, Fin.sum_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, mul_vecMulVec_conjTranspose]
  have hsmul_vec : ∀ (k : ℂ) (v : Fin 2 → ℂ),
      Matrix.vecMulVec (k • v) (star (k • v)) = (k * star k) • Matrix.vecMulVec v (star v) :=
    fun k v ↦ by ext i j; simp [Matrix.vecMulVec_apply]; ring
  have hr2_sq_c : (1 / (r2 : ℂ)) * star (1 / (r2 : ℂ)) = 1 / 2 := by
    rw [Complex.star_def, map_div₀, map_one, Complex.conj_ofReal]
    field_simp [hr2_ne]; rw [← Complex.ofReal_pow, hr2_sq]; norm_num
  have hΨ_pair : ∀ (u φ : Fin 2 → ℂ) (k₁ k₂ : ℂ),
      A *ᵥ u = k₁ • φ → B *ᵥ u = k₂ • φ → k₁ * star k₁ + k₂ * star k₂ = 1 →
        Ψ (Matrix.vecMulVec u (star u)) = Matrix.vecMulVec φ (star φ) := fun u φ k₁ k₂ hA hB hk ↦
    by rw [hΨ_vec, hA, hB, hsmul_vec, hsmul_vec, ← add_smul, hk, one_smul]
  have hΨ_pos : Ψ ρ_pos = Matrix.vecMulVec φ_pos.ofLp (star φ_pos.ofLp) := by
    refine hΨ_pair _ _ (1 / (r2 : ℂ)) (1 / (r2 : ℂ)) ?_ ?_ (by rw [hr2_sq_c]; norm_num) <;>
      (ext i; fin_cases i <;>
        (simp [A, B, ψ_pos, φ_pos, Matrix.mulVec, dotProduct, Fin.sum_univ_two]; ring))
  have hΨ_neg : Ψ ρ_neg = Matrix.vecMulVec φ_neg.ofLp (star φ_neg.ofLp) := by
    refine hΨ_pair _ _ (1 / (r2 : ℂ)) (-(1 / (r2 : ℂ))) ?_ ?_
      (by rw [star_neg, neg_mul_neg, hr2_sq_c]; norm_num) <;>
      (ext i; fin_cases i <;>
        (simp [A, B, ψ_neg, φ_neg, Matrix.mulVec, dotProduct, Fin.sum_univ_two]; ring))
  have hΦ_pos : Φ ρ_pos = ρ_neg := by
    change U.1 * Ψ ρ_pos * U.1ᴴ = ρ_neg; rw [hΨ_pos, mul_vecMulVec_conjTranspose, hU_pos]
  have hΦ_neg : Φ ρ_neg = Matrix.vecMulVec (U.1 *ᵥ φ_neg.ofLp) (star (U.1 *ᵥ φ_neg.ofLp)) := by
    change U.1 * Ψ ρ_neg * U.1ᴴ = _; rw [hΨ_neg, mul_vecMulVec_conjTranspose]
  have hρ_pos_psd : ρ_pos.PosSemidef := Matrix.posSemidef_vecMulVec_self_star _
  have hρ_pos_ne : ρ_pos ≠ 0 := fun h0 ↦ by
    have h00 := congrFun (congrFun h0 0) 0; simp [ρ_pos, ψ_pos, hr2_ne] at h00
  have hnot_pd : ∀ w : Fin 2 → ℂ, ¬ (Matrix.vecMulVec w (star w)).PosDef := fun w hpd ↦ by
    have hdet0 := hpd.det_pos
    rw [show (Matrix.vecMulVec w (star w)).det = 0 by
      rw [Matrix.det_fin_two]; simp [Matrix.vecMulVec_apply]; ring] at hdet0
    exact lt_irrefl 0 hdet0
  have hnot1 : ¬ IsStrictlyPsdPositive (Φ ^ 1) := fun h ↦ hnot_pd _ <| by
    simpa [pow_one, hΦ_pos] using (isStrictlyPsdPositive_iff.mp h) ρ_pos hρ_pos_psd hρ_pos_ne
  have hnot2 : ¬ IsStrictlyPsdPositive (Φ ^ 2) := fun h ↦ hnot_pd _ <| by
    have hpd : (Φ (Φ ρ_pos)).PosDef :=
      (isStrictlyPsdPositive_iff.mp h) ρ_pos hρ_pos_psd hρ_pos_ne
    rwa [hΦ_pos, hΦ_neg] at hpd
  have hU_unit : IsUnit U.1 := (Matrix.isUnit_iff_isUnit_det U.1).mpr <|
    isUnit_of_mul_isUnit_left (y := (star U.1).det) <| by
      rw [← Matrix.det_mul, Matrix.mem_unitaryGroup_iff.mp U.2, Matrix.det_one]; exact isUnit_one
  have hU_pd : ∀ X, (Ψ X).PosDef → (Φ X).PosDef := fun X hX ↦ by
    change (U.1 * Ψ X * U.1ᴴ).PosDef
    simpa only [Matrix.star_eq_conjTranspose] using
      (Matrix.IsUnit.posDef_star_right_conjugate_iff (x := Ψ X) hU_unit).mpr hX
  have hA_unit : IsUnit A := (Matrix.isUnit_iff_isUnit_det A).mpr <| by
    rw [Matrix.det_fin_two]; simp only [A, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, mul_zero, sub_zero]
    exact IsUnit.mk0 _ (mul_ne_zero (Complex.ofReal_ne_zero.mpr hs_pos.ne')
      (Complex.ofReal_ne_zero.mpr hc_pos.ne'))
  have hΦ_pd : ∀ X : Matrix (Fin 2) (Fin 2) ℂ, X.PosDef → (Φ X).PosDef := fun X hX ↦
    hU_pd X <| by
      change (∑ r : Fin 2, ![A, B] r * X * (![A, B] r)ᴴ).PosDef; rw [Fin.sum_univ_two]
      exact Matrix.PosDef.add_posSemidef (by
        simpa only [Matrix.cons_val_zero, Matrix.star_eq_conjTranspose] using
          (Matrix.IsUnit.posDef_star_right_conjugate_iff (x := X) hA_unit).mpr hX)
        (hX.posSemidef.mul_mul_conjTranspose_same B)
  have hΦ_rank1 : ∀ u : Fin 2 → ℂ, u ≠ 0 →
      (∀ k : ℂ, u ≠ k • ψ_pos.ofLp) → (∀ k : ℂ, u ≠ k • ψ_neg.ofLp) →
        (Φ (Matrix.vecMulVec u (star u))).PosDef := by
    intro u hu0 hnp hnn
    have hdet_pos : 0 < ((Ψ (Matrix.vecMulVec u (star u))).det).re := by
      have hre := re_det_sum_vecMulVec ![A *ᵥ u, B *ᵥ u]
      simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at hre
      rw [hΨ_vec, hre]
      have hcross : (A *ᵥ u) 0 * (B *ᵥ u) 1 - (A *ᵥ u) 1 * (B *ᵥ u) 0 =
          ((s * c : ℝ) : ℂ) * (u 0 ^ 2 - u 1 ^ 2) := by
        simp [A, B, Matrix.mulVec, dotProduct, Fin.sum_univ_two]; ring
      have hdiff_ne : u 0 ^ 2 - u 1 ^ 2 ≠ 0 := fun hd ↦ by
        rcases mul_eq_zero.mp (show (u 0 - u 1) * (u 0 + u 1) = 0 by linear_combination hd) with
          h | h
        · refine hnp (u 0 * (r2 : ℂ)) (funext fun i ↦ ?_)
          fin_cases i <;> simp [ψ_pos, hr2_ne]; linear_combination -h
        · refine hnn (u 0 * (r2 : ℂ)) (funext fun i ↦ ?_)
          fin_cases i <;> simp [ψ_neg, hr2_ne]; linear_combination h
      have hnorm_pos : 0 < ‖(A *ᵥ u) 0 * (B *ᵥ u) 1 - (A *ᵥ u) 1 * (B *ᵥ u) 0‖ ^ 2 :=
        sq_pos_of_pos (norm_pos_iff.mpr <| by
          rw [hcross]
          exact mul_ne_zero (Complex.ofReal_ne_zero.mpr (mul_pos hs_pos hc_pos).ne') hdiff_ne)
      linarith [hnorm_pos, sq_nonneg ‖(A *ᵥ u) 0 * (A *ᵥ u) 1 - (A *ᵥ u) 1 * (A *ᵥ u) 0‖,
        sq_nonneg ‖(B *ᵥ u) 0 * (A *ᵥ u) 1 - (B *ᵥ u) 1 * (A *ᵥ u) 0‖,
        sq_nonneg ‖(B *ᵥ u) 0 * (B *ᵥ u) 1 - (B *ᵥ u) 1 * (B *ᵥ u) 0‖]
    have hΨ_psd := hΨ_qc.isPositiveMap (Matrix.posSemidef_vecMulVec_self_star u)
    have hΨ_ne0 : Ψ (Matrix.vecMulVec u (star u)) ≠ 0 := fun h0 ↦ by
      rw [h0, Matrix.det_zero, Complex.zero_re] at hdet_pos; exact lt_irrefl 0 hdet_pos
    exact hU_pd _ <| (posDef_fin_two_iff hΨ_psd.isHermitian).mpr
      ⟨trace_pos_re_of_posSemidef_ne_zero hΨ_psd hΨ_ne0, hdet_pos⟩
  have hpow3 : ∀ X, (Φ ^ 3) X = Φ (Φ (Φ X)) := fun X ↦ by simp [pow_succ, mul_apply_eq_comp]
  have hΦ3_smul : ∀ (k : ℂ) (w : Fin 2 → ℂ), k ≠ 0 →
      ((Φ ^ 3) (Matrix.vecMulVec w (star w))).PosDef →
      ((Φ ^ 3) (Matrix.vecMulVec (k • w) (star (k • w)))).PosDef := fun k w hk hpw ↦ by
    have hks : k * star k = ((‖k‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.star_def, Complex.mul_conj, ← Complex.normSq_eq_norm_sq]
    rw [hsmul_vec, hks, Complex.coe_smul, (Φ ^ 3).map_smul_of_tower]
    exact hpw.smul (sq_pos_of_pos (norm_pos_iff.mpr hk))
  have hΦ3_rank1 : ∀ u : Fin 2 → ℂ, u ≠ 0 → ((Φ ^ 3) (Matrix.vecMulVec u (star u))).PosDef := by
    intro u hu0
    have hUφ_ne : U.1 *ᵥ φ_neg.ofLp ≠ 0 := fun h0 ↦ by
      have hU_mul : U.1ᴴ * U.1 = 1 := by
        simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp U.2
      have h2 := congrArg (fun z ↦ U.1ᴴ *ᵥ z) h0
      rw [Matrix.mulVec_mulVec, hU_mul, Matrix.one_mulVec, Matrix.mulVec_zero] at h2
      simpa [h2] using star_dot_self_of_norm_one hφn_norm
    by_cases hp : ∃ k : ℂ, u = k • ψ_pos.ofLp
    · obtain ⟨k, rfl⟩ := hp; refine hΦ3_smul k _ (fun hk ↦ hu0 (by simp [hk])) ?_
      rw [hpow3, hΦ_pos, hΦ_neg]; exact hΦ_rank1 _ hUφ_ne hU_nψp hU_nψn
    · by_cases hn : ∃ k : ℂ, u = k • ψ_neg.ofLp
      · obtain ⟨k, rfl⟩ := hn; refine hΦ3_smul k _ (fun hk ↦ hu0 (by simp [hk])) ?_
        rw [hpow3, hΦ_neg]; exact hΦ_pd _ (hΦ_rank1 _ hUφ_ne hU_nψp hU_nψn)
      · push Not at hp hn; rw [hpow3]; exact hΦ_pd _ (hΦ_pd _ (hΦ_rank1 u hu0 hp hn))
  have hsp3 : IsStrictlyPsdPositive (Φ ^ 3) := by
    rw [isStrictlyPsdPositive_iff]; intro X hX hX0
    have hX_herm : X.IsHermitian := hX.isHermitian
    let V := (hX_herm.eigenvectorUnitary : Matrix (Fin 2) (Fin 2) ℂ)
    let ev : Fin 2 → ℝ := hX_herm.eigenvalues; let v : Fin 2 → Fin 2 → ℂ := fun j i ↦ V i j
    have hv_ne : ∀ j : Fin 2, v j ≠ 0 := fun j hj ↦ by
      have hVV : Vᴴ * V = 1 := by simpa [Matrix.star_eq_conjTranspose] using
        Matrix.mem_unitaryGroup_iff'.mp hX_herm.eigenvectorUnitary.2
      have hjj := congrFun (congrFun hVV j) j
      have h0 : V 0 j = 0 := congrFun hj 0; have h1 : V 1 j = 0 := congrFun hj 1
      simp [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two, h0, h1] at hjj
    have hX_spec : X = ∑ j : Fin 2, (ev j : ℝ) • Matrix.vecMulVec (v j) (star (v j)) := by
      ext a b; rw [herm_spectral_entry hX_herm a b]
      simp [Matrix.sum_apply, Matrix.smul_apply, Complex.real_smul, Matrix.vecMulVec_apply,
        v, ev, V, mul_assoc]
    have hev_exists : ∃ j₀ : Fin 2, 0 < ev j₀ := by
      by_contra hall; push Not at hall; apply hX0; rw [hX_spec]
      simp [fun j ↦ le_antisymm (hall j) (hX.eigenvalues_nonneg j)]
    rw [hX_spec, map_sum, Fin.sum_univ_two, (Φ ^ 3).map_smul_of_tower, (Φ ^ 3).map_smul_of_tower]
    rcases hev_exists with ⟨j₀, hj₀⟩; fin_cases j₀
    · exact ((hΦ3_rank1 (v 0) (hv_ne 0)).smul hj₀).add_posSemidef
        (((hΦ3_rank1 (v 1) (hv_ne 1)).posSemidef).smul (hX.eigenvalues_nonneg 1))
    · rw [add_comm]
      exact ((hΦ3_rank1 (v 1) (hv_ne 1)).smul hj₀).add_posSemidef
        (((hΦ3_rank1 (v 0) (hv_ne 0)).posSemidef).smul (hX.eigenvalues_nonneg 0))
  have hΦ_prim : IsPsdPrimitive Φ :=
    isPsdPrimitive_iff.mpr ⟨hΦ_qc.isPositiveMap, 3, by norm_num, hsp3⟩
  refine ⟨Φ, hΦ_qc, hΦ_prim, (psdPrimitivityIndex_eq_iff hΦ_prim (by norm_num)).mpr ⟨hsp3, ?_⟩⟩
  intro j hj hj3; interval_cases j <;> [exact hnot1; exact hnot2]

/-- Exact value of the completely positive maximal exponent for qubits: `γ^{cp}(M_2^+) = 3`. -/
theorem cpMaximalExponent_two_eq_three : cpMaximalExponent 2 = 3 := by
  refine le_antisymm cpMaximalExponent_two_le ?_
  obtain ⟨Φ, hqc, hprim, hidx⟩ := exists_qubit_channel_index_three
  simpa [hidx] using le_cpMaximalExponent hqc.isCompletelyPositiveMap hprim

/-- Maximal exponents for `2 × 2` positive semidefinite complex matrices:
`γ(M_2^+) = 4` and `γ^{cp}(M_2^+) = 3`. -/
theorem theorem_qubits :
    maximalExponent (psdCone 2) = 4 ∧ cpMaximalExponent 2 = 3 := by
  refine ⟨?_, cpMaximalExponent_two_eq_three⟩
  rw [maximalExponent_psdCone_two_eq_lorentz, maximalExponent_lorentzCone (by omega)]
  rfl

end ExtremalQubitChannel

end

end

end Papers.arxiv_2311_18634
