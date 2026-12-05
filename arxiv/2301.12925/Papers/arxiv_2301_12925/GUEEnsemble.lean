module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aadil Oufkir, "Sample-Optimal Quantum
   Process Tomography with Non-Adaptive Incoherent Measurements", arXiv:2301.12925,
   https://arxiv.org/abs/2301.12925, DOI: https://doi.org/10.1109/ISIT54713.2023.10206538.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/


public import Papers.arxiv_2301_12925.Defs
public import Papers.arxiv_2301_12925.GaussianMeasure

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Gaussian Unitary Ensemble (GUE) Parametrization and Fourth-Moment Wick Calculus

Constructs the standard `D × D` GUE matrix `gueMatrix D z` on `(Fin D × Fin D → ℝ, gaussPi)`
together with its Frobenius isometry, exact unitary conjugation invariance, coordinate-sum
measure equivalence `sumGaussEquiv`, 4-factor Wick formula, and exact second/fourth moments
`E[Tr(G²)] = D` and `E[Tr(G⁴)] = 2 D + 1 / D`.
-/

public section

namespace Papers.arxiv_2301_12925

open Matrix Finset MeasureTheory Filter Topology Cslib.Quantum
open scoped BigOperators ENNReal Real Kronecker ComplexOrder MatrixOrder Matrix.Norms.L2Operator

section GUEEnsemble

private local instance instIsProbGaussPiGUE (ι : Type*) [Fintype ι] :
    IsProbabilityMeasure (gaussPi ι) :=
  isProbabilityMeasure_gaussPi ι

/-- Standard `D × D` GUE Hermitian matrix parameterized by `D²` real coordinates `z`:
diagonal entries `z(i,i)/√D` and off-diagonal entries `(z(i,j) + i z(j,i))/√(2D)` for `i < j`. -/
noncomputable def gueMatrix (D : ℕ) (z : Fin D × Fin D → ℝ) : Matrix (Fin D) (Fin D) ℂ :=
  Matrix.of fun i j ↦
    if i = j then
      (((Real.sqrt D)⁻¹ * z (i, i) : ℝ) : ℂ)
    else if i < j then
      (((Real.sqrt (2 * D))⁻¹ * z (i, j) : ℝ) : ℂ) +
        (((Real.sqrt (2 * D))⁻¹ * z (j, i) : ℝ) : ℂ) * Complex.I
    else
      (((Real.sqrt (2 * D))⁻¹ * z (j, i) : ℝ) : ℂ) -
        (((Real.sqrt (2 * D))⁻¹ * z (i, j) : ℝ) : ℂ) * Complex.I

/-- Real coordinate inverse of `gueMatrix` on Hermitian matrices. -/
noncomputable def gueCoords (D : ℕ) (H : Matrix (Fin D) (Fin D) ℂ) : Fin D × Fin D → ℝ :=
  fun p ↦
    if p.1 = p.2 then Real.sqrt D * (H p.1 p.1).re
    else if p.1 < p.2 then Real.sqrt (2 * D) * (H p.1 p.2).re
    else Real.sqrt (2 * D) * (H p.2 p.1).im

/-- Every `gueMatrix D z` is Hermitian. -/
theorem gueMatrix_isHermitian (D : ℕ) (z : Fin D × Fin D → ℝ) :
    (gueMatrix D z).IsHermitian := by
  ext i j
  simp only [Matrix.conjTranspose_apply, gueMatrix, Matrix.of_apply, Complex.star_def]
  rcases lt_trichotomy i j with hij | rfl | hji
  · have hne : j ≠ i := ne_of_gt hij
    have hnot : ¬ j < i := not_lt_of_gt hij
    simp only [hne, hnot, hij, hij.ne, ite_false, ite_true, map_sub, map_mul, Complex.conj_ofReal,
      Complex.conj_I]
    ring
  · simp
  · have hne : j ≠ i := ne_of_lt hji
    have hnot : ¬ i < j := not_lt_of_gt hji
    simp only [hne, hji, hnot, hne.symm, ite_false, ite_true, map_add, map_mul, Complex.conj_ofReal,
      Complex.conj_I]
    ring

theorem gueMatrix_add (D : ℕ) (z w : Fin D × Fin D → ℝ) :
    gueMatrix D (z + w) = gueMatrix D z + gueMatrix D w := by
  ext i j
  simp only [gueMatrix, Matrix.of_apply, Matrix.add_apply, Pi.add_apply]
  split_ifs <;> push_cast <;> ring

theorem gueMatrix_smul (D : ℕ) (c : ℝ) (z : Fin D × Fin D → ℝ) :
    gueMatrix D (c • z) = (c : ℂ) • gueMatrix D z := by
  ext i j
  simp only [gueMatrix, Matrix.of_apply, Matrix.smul_apply, Pi.smul_apply, smul_eq_mul]
  split_ifs <;> push_cast <;> ring

theorem gueMatrix_neg (D : ℕ) (z : Fin D × Fin D → ℝ) :
    gueMatrix D (-z) = -gueMatrix D z := by
  have h := gueMatrix_smul D (-1) z
  simpa using h

theorem gueMatrix_sub (D : ℕ) (z w : Fin D × Fin D → ℝ) :
    gueMatrix D (z - w) = gueMatrix D z - gueMatrix D w := by
  rw [sub_eq_add_neg, gueMatrix_add, gueMatrix_neg, sub_eq_add_neg]

theorem continuous_gueMatrix (D : ℕ) : Continuous (gueMatrix D) := by
  let L : (Fin D × Fin D → ℝ) →ₗ[ℝ] Matrix (Fin D) (Fin D) ℂ :=
    { toFun := gueMatrix D
      map_add' := gueMatrix_add D
      map_smul' := fun c z ↦ by
        rw [RingHom.id_apply, gueMatrix_smul]; ext i j; simp [Complex.real_smul] }
  exact L.continuous_of_finiteDimensional

/-- Exact Hilbert–Schmidt isometry: `‖gueMatrix D z‖₂² = D⁻¹ · ‖z‖₂²`. -/
theorem frobNorm_gueMatrix_sq {D : ℕ} (hD : 0 < D) (z : Fin D × Fin D → ℝ) :
    frobNorm (gueMatrix D z) ^ 2 = (D : ℝ)⁻¹ * eucNorm z ^ 2 := by
  have hDpos : (0 : ℝ) < D := Nat.cast_pos.mpr hD
  have h2Dpos : (0 : ℝ) < 2 * (D : ℝ) := by positivity
  rw [frobNorm_sq, re_trace_conjTranspose_mul_self, eucNorm_sq, Fintype.sum_prod_type]
  have hterm : ∀ i j : Fin D, Complex.normSq (gueMatrix D z i j) =
      if i = j then (D : ℝ)⁻¹ * z (i, i) ^ 2
      else (2 * (D : ℝ))⁻¹ * (z (i, j) ^ 2 + z (j, i) ^ 2) := fun i j ↦ by
    simp only [gueMatrix, Matrix.of_apply]
    rcases lt_trichotomy i j with hij | rfl | hji
    · simp only [hij.ne, hij, ite_false, ite_true, Complex.normSq_apply, Complex.add_re,
        Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero, Complex.ofReal_im,
        Complex.I_im, mul_one, sub_zero, add_zero, Complex.add_im, Complex.mul_im, zero_add]
      have hsq : (Real.sqrt (2 * (D : ℝ)))⁻¹ ^ 2 = (2 * (D : ℝ))⁻¹ := by
        rw [inv_pow, Real.sq_sqrt h2Dpos.le]
      calc ((Real.sqrt (2 * (D : ℝ)))⁻¹ * z (i, j)) * ((Real.sqrt (2 * (D : ℝ)))⁻¹ * z (i, j)) +
            ((Real.sqrt (2 * (D : ℝ)))⁻¹ * z (j, i)) * ((Real.sqrt (2 * (D : ℝ)))⁻¹ * z (j, i))
          = (Real.sqrt (2 * (D : ℝ)))⁻¹ ^ 2 * (z (i, j) ^ 2 + z (j, i) ^ 2) := by ring
        _ = (2 * (D : ℝ))⁻¹ * (z (i, j) ^ 2 + z (j, i) ^ 2) := by rw [hsq]
    · simp only [ite_true, Complex.normSq_ofReal]
      have hsq : (Real.sqrt (D : ℝ))⁻¹ ^ 2 = (D : ℝ)⁻¹ := by
        rw [inv_pow, Real.sq_sqrt hDpos.le]
      calc ((Real.sqrt (D : ℝ))⁻¹ * z (i, i)) * ((Real.sqrt (D : ℝ))⁻¹ * z (i, i))
          = (Real.sqrt (D : ℝ))⁻¹ ^ 2 * z (i, i) ^ 2 := by ring
        _ = (D : ℝ)⁻¹ * z (i, i) ^ 2 := by rw [hsq]
    · have hne : i ≠ j := ne_of_gt hji
      have hnot : ¬ i < j := not_lt_of_gt hji
      simp only [hne, hnot, ite_false, Complex.normSq_apply, Complex.sub_re, Complex.ofReal_re,
        Complex.mul_re, Complex.I_re, mul_zero, Complex.ofReal_im, Complex.I_im, mul_one,
        sub_zero, add_zero, Complex.sub_im, Complex.mul_im, zero_sub]
      have hsq : (Real.sqrt (2 * (D : ℝ)))⁻¹ ^ 2 = (2 * (D : ℝ))⁻¹ := by
        rw [inv_pow, Real.sq_sqrt h2Dpos.le]
      calc ((Real.sqrt (2 * (D : ℝ)))⁻¹ * z (j, i)) * ((Real.sqrt (2 * (D : ℝ)))⁻¹ * z (j, i)) +
            (-((Real.sqrt (2 * (D : ℝ)))⁻¹ * z (i, j))) *
              (-((Real.sqrt (2 * (D : ℝ)))⁻¹ * z (i, j)))
          = (Real.sqrt (2 * (D : ℝ)))⁻¹ ^ 2 * (z (i, j) ^ 2 + z (j, i) ^ 2) := by ring
        _ = (2 * (D : ℝ))⁻¹ * (z (i, j) ^ 2 + z (j, i) ^ 2) := by rw [hsq]
  simp_rw [hterm]
  have hsplit : ∀ i j : Fin D,
      (if i = j then (D : ℝ)⁻¹ * z (i, i) ^ 2
        else (2 * (D : ℝ))⁻¹ * (z (i, j) ^ 2 + z (j, i) ^ 2)) =
      (if i = j then (D : ℝ)⁻¹ * z (i, i) ^ 2 else (2 * (D : ℝ))⁻¹ * z (i, j) ^ 2) +
      (if i = j then 0 else (2 * (D : ℝ))⁻¹ * z (j, i) ^ 2) := fun i j ↦ by
    split_ifs <;> ring
  simp_rw [hsplit, Finset.sum_add_distrib]
  have hswap : ∑ i : Fin D, ∑ j : Fin D,
      (if i = j then (0 : ℝ) else (2 * (D : ℝ))⁻¹ * z (j, i) ^ 2) =
      ∑ i : Fin D, ∑ j : Fin D,
        (if i = j then (0 : ℝ) else (2 * (D : ℝ))⁻¹ * z (i, j) ^ 2) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases h : i = j
    · subst h; simp
    · simp [h, Ne.symm h]
  rw [hswap, ← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  by_cases h : i = j
  · subst h; simp
  · simp only [h, ite_false]
    field_simp [hDpos.ne']
    ring

theorem frobNorm_gueMatrix {D : ℕ} (hD : 0 < D) (z : Fin D × Fin D → ℝ) :
    frobNorm (gueMatrix D z) = (Real.sqrt D)⁻¹ * eucNorm z := by
  have h1 := frobNorm_gueMatrix_sq hD z
  have hDpos : (0 : ℝ) < D := Nat.cast_pos.mpr hD
  have h2 : ((Real.sqrt D)⁻¹ * eucNorm z) ^ 2 = (D : ℝ)⁻¹ * eucNorm z ^ 2 := by
    rw [mul_pow, inv_pow, Real.sq_sqrt hDpos.le]
  have hL := frobNorm_nonneg (gueMatrix D z)
  have hR : 0 ≤ (Real.sqrt D)⁻¹ * eucNorm z :=
    mul_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)) (eucNorm_nonneg z)
  nlinarith

theorem gueMatrix_gueCoords {D : ℕ} (hD : 0 < D) {H : Matrix (Fin D) (Fin D) ℂ}
    (hH : H.IsHermitian) :
    gueMatrix D (gueCoords D H) = H := by
  have hDpos : (0 : ℝ) < D := Nat.cast_pos.mpr hD
  have h2Dpos : (0 : ℝ) < 2 * (D : ℝ) := by positivity
  have hsqD : (Real.sqrt D)⁻¹ * Real.sqrt D = 1 := inv_mul_cancel₀ (Real.sqrt_pos.mpr hDpos).ne'
  have hsq2D : (Real.sqrt (2 * D))⁻¹ * Real.sqrt (2 * D) = 1 :=
    inv_mul_cancel₀ (Real.sqrt_pos.mpr h2Dpos).ne'
  ext i j
  simp only [gueMatrix, gueCoords, Matrix.of_apply]
  rcases lt_trichotomy i j with hij | rfl | hji
  · have hne : j ≠ i := ne_of_gt hij
    have hnot : ¬ j < i := not_lt_of_gt hij
    simp only [hij.ne, hij, hne, hnot, ite_false, ite_true, ← mul_assoc, hsq2D, one_mul]
    exact Complex.re_add_im (H i j)
  · simp only [ite_true, ← mul_assoc, hsqD, one_mul]
    have him : (H i i).im = 0 := by
      have hself := congrFun (congrFun hH.eq i) i
      simp only [Matrix.conjTranspose_apply, Complex.star_def] at hself
      have := congrArg Complex.im hself
      simp only [Complex.conj_im] at this
      linarith
    exact Complex.ext rfl (by simp [him])
  · have hne : j ≠ i := ne_of_lt hji
    have hnot : ¬ i < j := not_lt_of_gt hji
    simp only [hne.symm, hnot, hne, hji, ite_false, ite_true, ← mul_assoc, hsq2D, one_mul]
    have hsym := congrFun (congrFun hH.eq i) j
    simp only [Matrix.conjTranspose_apply, Complex.star_def] at hsym
    have hre : (H j i).re = (H i j).re := by
      have := congrArg Complex.re hsym; simpa using this
    have him : -(H j i).im = (H i j).im := by
      have := congrArg Complex.im hsym; simpa using this
    exact Complex.ext (by simp [hre]) (by simp [him])

/-- Unitary conjugation on GUE coordinates: `z ↦ gueCoords (U * gueMatrix z * Uᴴ)`. -/
noncomputable def gueConjMap (D : ℕ) (U : Matrix.unitaryGroup (Fin D) ℂ) :
    (Fin D × Fin D → ℝ) →ₗ[ℝ] (Fin D × Fin D → ℝ) where
  toFun z := gueCoords D (U.1 * gueMatrix D z * U.1ᴴ)
  map_add' z w := funext fun p ↦ by
    simp only [gueCoords, gueMatrix_add, Matrix.mul_add, Matrix.add_mul, Pi.add_apply,
      Matrix.add_apply, Complex.add_re, Complex.add_im]
    split_ifs <;> ring
  map_smul' c z := funext fun p ↦ by
    simp only [gueCoords, gueMatrix_smul, Matrix.mul_smul, Matrix.smul_mul, Pi.smul_apply,
      RingHom.id_apply, Matrix.smul_apply, smul_eq_mul, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, add_zero]
    split_ifs <;> ring

theorem gueMatrix_gueConjMap {D : ℕ} (hD : 0 < D) (U : Matrix.unitaryGroup (Fin D) ℂ)
    (z : Fin D × Fin D → ℝ) :
    gueMatrix D (gueConjMap D U z) = U.1 * gueMatrix D z * U.1ᴴ := by
  have hH : (U.1 * gueMatrix D z * U.1ᴴ).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose, (gueMatrix_isHermitian D z).eq, Matrix.mul_assoc]
  exact gueMatrix_gueCoords hD hH

/-- `frobNorm` is invariant under unitary conjugation. -/
theorem frobNorm_unitary_conj {n : Type*} [Fintype n] [DecidableEq n]
    (U : Matrix.unitaryGroup n ℂ) (A : Matrix n n ℂ) :
    frobNorm (U.1 * A * U.1ᴴ) = frobNorm A := by
  have hUhU : U.1ᴴ * U.1 = 1 := by
    rw [← Matrix.star_eq_conjTranspose, Matrix.mem_unitaryGroup_iff'.mp U.2]
  have htr : ((U.1 * A * U.1ᴴ)ᴴ * (U.1 * A * U.1ᴴ)).trace = (Aᴴ * A).trace := by
    calc ((U.1 * A * U.1ᴴ)ᴴ * (U.1 * A * U.1ᴴ)).trace
        = (U.1 * Aᴴ * (U.1ᴴ * U.1) * A * U.1ᴴ).trace := by
          simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
      _ = ((U.1 * Aᴴ * A) * U.1ᴴ).trace := by rw [hUhU, Matrix.mul_one]
      _ = ((U.1ᴴ * U.1) * (Aᴴ * A)).trace := by
          rw [Matrix.trace_mul_cycle]; simp only [Matrix.mul_assoc]
      _ = (Aᴴ * A).trace := by rw [hUhU, Matrix.one_mul]
  have hsq : frobNorm (U.1 * A * U.1ᴴ) ^ 2 = frobNorm A ^ 2 := by
    rw [frobNorm_sq, frobNorm_sq, htr]
  nlinarith [frobNorm_nonneg (U.1 * A * U.1ᴴ), frobNorm_nonneg A]

/-- Unitary conjugation preserves the Gaussian law `gaussPi (Fin D × Fin D)`. -/
theorem measurePreserving_gueConjMap {D : ℕ} (hD : 0 < D) (U : Matrix.unitaryGroup (Fin D) ℂ) :
    MeasurePreserving (gueConjMap D U) (gaussPi (Fin D × Fin D)) (gaussPi (Fin D × Fin D)) := by
  refine measurePreserving_orth_gaussPi (gueConjMap D U) fun z ↦ ?_
  have hDpos : (0 : ℝ) < D := Nat.cast_pos.mpr hD
  have h1 := frobNorm_gueMatrix_sq hD (gueConjMap D U z)
  have h2 := frobNorm_gueMatrix_sq hD z
  rw [gueMatrix_gueConjMap hD U z, frobNorm_unitary_conj U] at h1
  have heq : (D : ℝ)⁻¹ * eucNorm (gueConjMap D U z) ^ 2 = (D : ℝ)⁻¹ * eucNorm z ^ 2 :=
    h1.symm.trans h2
  have heq2 := mul_left_cancel₀ (inv_ne_zero hDpos.ne') heq
  simpa only [eucNorm_sq] using heq2

/-- Negation preserves `gaussPi ι`. -/
theorem measurePreserving_neg_gaussPi (ι : Type*) [Fintype ι] :
    MeasurePreserving (fun z : ι → ℝ ↦ -z) (gaussPi ι) (gaussPi ι) :=
  measurePreserving_orth_gaussPi (-LinearMap.id) fun z ↦ by
    simp

/-- Coordinate-product measure equivalence between `gaussPi (ι ⊕ ι)` and
`(gaussPi ι).prod (gaussPi ι)`. -/
noncomputable def sumGaussEquiv (ι : Type*) : (ι ⊕ ι → ℝ) ≃ᵐ (ι → ℝ) × (ι → ℝ) where
  toFun z := (fun i ↦ z (Sum.inl i), fun i ↦ z (Sum.inr i))
  invFun p := Sum.elim p.1 p.2
  left_inv z := funext fun k ↦ by cases k <;> rfl
  right_inv := fun ⟨_, _⟩ ↦ by ext i <;> rfl
  measurable_toFun :=
    (measurable_pi_iff.mpr fun i ↦ measurable_pi_apply (Sum.inl i)).prodMk
      (measurable_pi_iff.mpr fun i ↦ measurable_pi_apply (Sum.inr i))
  measurable_invFun := measurable_pi_iff.mpr fun k ↦ by
    cases k with
    | inl i => exact (measurable_pi_apply i).comp measurable_fst
    | inr i => exact (measurable_pi_apply i).comp measurable_snd

theorem sumGaussEquiv_apply (ι : Type*) (z : ι ⊕ ι → ℝ) :
    sumGaussEquiv ι z = (fun i ↦ z (Sum.inl i), fun i ↦ z (Sum.inr i)) := by
  unfold sumGaussEquiv; rfl

theorem sumGaussEquiv_symm_apply (ι : Type*) (p : (ι → ℝ) × (ι → ℝ)) :
    (sumGaussEquiv ι).symm p = Sum.elim p.1 p.2 := by
  unfold sumGaussEquiv; rfl

theorem measurePreserving_sumGaussEquiv (ι : Type*) [Fintype ι] :
    MeasurePreserving (sumGaussEquiv ι) (gaussPi (ι ⊕ ι)) ((gaussPi ι).prod (gaussPi ι)) := by
  classical
  refine ⟨(sumGaussEquiv ι).measurable, ?_⟩
  have hboxes : ∀ (S T : ι → Set ℝ), (∀ i, MeasurableSet (S i)) → (∀ i, MeasurableSet (T i)) →
      ((gaussPi (ι ⊕ ι)).map (sumGaussEquiv ι)) (Set.univ.pi S ×ˢ Set.univ.pi T) =
      gaussPi ι (Set.univ.pi S) * gaussPi ι (Set.univ.pi T) := fun S T hS hT ↦ by
    rw [Measure.map_apply (sumGaussEquiv ι).measurable ((MeasurableSet.univ_pi hS).prod
      (MeasurableSet.univ_pi hT))]
    have hpre : (sumGaussEquiv ι) ⁻¹' (Set.univ.pi S ×ˢ Set.univ.pi T) =
        Set.univ.pi (Sum.elim S T) := by
      ext z
      simp only [Set.mem_preimage, Set.mem_prod, Set.mem_pi, Set.mem_univ, forall_true_left,
        Sum.forall, Sum.elim_inl, Sum.elim_inr]
      rfl
    rw [hpre, gaussPi_pi, gaussPi_pi, gaussPi_pi, Fintype.prod_sum_type]
    simp
  have hmap_prob : IsProbabilityMeasure ((gaussPi (ι ⊕ ι)).map (sumGaussEquiv ι)) :=
    ⟨by rw [Measure.map_apply (sumGaussEquiv ι).measurable MeasurableSet.univ,
      Set.preimage_univ, measure_univ]⟩
  refine Measure.ext_of_generateFrom_of_iUnion
    (C := Set.image2 (· ×ˢ ·)
      (Set.univ.pi '' {S : ι → Set ℝ | ∀ i, MeasurableSet (S i)})
      (Set.univ.pi '' {T : ι → Set ℝ | ∀ i, MeasurableSet (T i)}))
    (B := fun _ : ℕ ↦ Set.univ) ?_ ?_ ?_ ?_ ?_ ?_
  · have hgen : (MeasurableSpace.pi : MeasurableSpace (ι → ℝ)) =
        MeasurableSpace.generateFrom
          (Set.univ.pi '' {S : ι → Set ℝ | ∀ i, MeasurableSet (S i)}) := by
      refine le_antisymm ?_ ?_
      · rw [MeasurableSpace.pi, iSup_le_iff]
        intro i t ⟨s, hs, ht⟩
        subst ht
        refine MeasurableSpace.measurableSet_generateFrom
          ⟨fun j ↦ if j = i then s else Set.univ, fun j ↦ ?_, ?_⟩
        · dsimp only; split_ifs; exacts [hs, MeasurableSet.univ]
        · ext x; simp [Set.mem_pi]
      · rw [MeasurableSpace.generateFrom_le_iff]
        rintro _ ⟨S, hS, rfl⟩
        exact MeasurableSet.univ_pi hS
    have hspan : IsCountablySpanning
        (Set.univ.pi '' {S : ι → Set ℝ | ∀ i, MeasurableSet (S i)}) :=
      ⟨fun _ ↦ Set.univ.pi (fun _ ↦ Set.univ),
        fun _ ↦ ⟨fun _ ↦ Set.univ, fun _ ↦ MeasurableSet.univ, rfl⟩,
        by simp [Set.iUnion_const]⟩
    have hprod_m : (Prod.instMeasurableSpace : MeasurableSpace ((ι → ℝ) × (ι → ℝ))) =
        @Prod.instMeasurableSpace _ _
          (MeasurableSpace.generateFrom
            (Set.univ.pi '' {S : ι → Set ℝ | ∀ i, MeasurableSet (S i)}))
          (MeasurableSpace.generateFrom
            (Set.univ.pi '' {T : ι → Set ℝ | ∀ i, MeasurableSet (T i)})) := by
      rw [← hgen]
    rw [hprod_m]
    exact generateFrom_prod_eq hspan hspan
  · rintro _ ⟨_, ⟨S₁, hS₁, rfl⟩, _, ⟨T₁, hT₁, rfl⟩, rfl⟩
      _ ⟨_, ⟨S₂, hS₂, rfl⟩, _, ⟨T₂, hT₂, rfl⟩, rfl⟩ _
    rw [Set.prod_inter_prod, ← Set.pi_inter_distrib, ← Set.pi_inter_distrib]
    exact ⟨_, ⟨fun i ↦ S₁ i ∩ S₂ i, fun i ↦ (hS₁ i).inter (hS₂ i), rfl⟩,
      _, ⟨fun i ↦ T₁ i ∩ T₂ i, fun i ↦ (hT₁ i).inter (hT₂ i), rfl⟩, rfl⟩
  · simp [Set.iUnion_const]
  · intro _
    refine ⟨Set.univ, ⟨fun _ ↦ Set.univ, fun _ ↦ MeasurableSet.univ, by simp⟩,
      Set.univ, ⟨fun _ ↦ Set.univ, fun _ ↦ MeasurableSet.univ, by simp⟩, by simp⟩
  · intro _
    rw [measure_univ]; exact ENNReal.one_ne_top
  · rintro _ ⟨_, ⟨S, hS, rfl⟩, _, ⟨T, hT, rfl⟩, rfl⟩
    rw [hboxes S T hS hT, Measure.prod_prod]

end GUEEnsemble

section GUEMoments

private local instance instIsProbGaussPiMom (ι : Type*) [Fintype ι] :
    IsProbabilityMeasure (gaussPi ι) :=
  isProbabilityMeasure_gaussPi ι

/-- 4-factor Wick formula on `gaussPi ι`:
`E[z_p z_q z_s z_t] = δ_{pq} δ_{st} + δ_{ps} δ_{qt} + δ_{pt} δ_{qs}`. -/
theorem integral_four_coord_gaussPi {ι : Type*} [Fintype ι] [DecidableEq ι] (p q s t : ι) :
    (∫ z : ι → ℝ, z p * z q * z s * z t ∂gaussPi ι) =
      (if p = q ∧ s = t then (1 : ℝ) else 0) +
      (if p = s ∧ q = t then (1 : ℝ) else 0) +
      (if p = t ∧ q = s then (1 : ℝ) else 0) := by
  let mult : ι → ℕ := fun i ↦
    (if i = p then 1 else 0) + (if i = q then 1 else 0) +
      (if i = s then 1 else 0) + (if i = t then 1 else 0)
  have hprod : ∀ z : ι → ℝ, z p * z q * z s * z t = ∏ i : ι, (z i) ^ mult i := fun z ↦ by
    have h1 : ∀ a : ι, ∏ i : ι, (z i) ^ (if i = a then 1 else 0) = z a := fun a ↦ by
      rw [Finset.prod_eq_single a]
      · simp
      · intro i _ hia; simp [hia]
      · intro h; exact (h (Finset.mem_univ _)).elim
    simp_rw [mult, pow_add, Finset.prod_mul_distrib, h1]
  simp_rw [hprod]
  rw [integral_prod_gaussPi (fun i u ↦ u ^ mult i)
    (fun i ↦ integrable_pow_gauss1D (mult i))]
  have h1d : ∀ k : ℕ, k ≤ 4 →
      (∫ u : ℝ, u ^ k ∂gauss1D) =
        if k = 0 then 1 else if k = 2 then 1 else if k = 4 then 3 else 0 := fun k hk ↦ by
    have : IsProbabilityMeasure gauss1D := isProbabilityMeasure_gauss1D
    interval_cases k
    · simp [integral_const, probReal_univ]
    · simpa using integral_id_gauss1D
    · exact integral_sq_gauss1D
    · exact integral_cube_gauss1D
    · exact integral_pow_four_gauss1D
  have hmult_le : ∀ i : ι, mult i ≤ 4 := fun i ↦ by
    dsimp only [mult]; split_ifs <;> omega
  have hfac : ∀ i : ι, (∫ u : ℝ, u ^ mult i ∂gauss1D) =
      if mult i = 0 then 1 else if mult i = 2 then 1 else if mult i = 4 then 3 else 0 :=
    fun i ↦ h1d (mult i) (hmult_le i)
  simp_rw [hfac]
  have hpair2 : ∀ a b : ι, a ≠ b →
      (∀ i : ι, mult i = (if i = a then 2 else 0) + (if i = b then 2 else 0)) →
      (∏ i : ι, (if mult i = 0 then (1 : ℝ)
        else if mult i = 2 then 1 else if mult i = 4 then 3 else 0)) = 1 := fun a b hab hm ↦ by
    refine Finset.prod_eq_one fun i _ ↦ ?_
    rw [hm i]
    by_cases hia : i = a
    · subst hia; simp [hab]
    · by_cases hib : i = b
      · subst hib; simp [hia]
      · simp [hia, hib]
  by_cases hpq : p = q
  · subst hpq
    by_cases hst : s = t
    · subst hst
      by_cases hps : p = s
      · subst hps
        rw [Finset.prod_eq_single p (fun i _ hip ↦ by simp [mult, hip]) (by simp)]
        simp [mult]; norm_num
      · rw [hpair2 p s hps (fun i ↦ by dsimp only [mult]; split_ifs <;> omega)]
        simp [hps]
    · by_cases hps : p = s
      · subst hps
        have hmt : mult t = 1 := by simp [mult, Ne.symm hst]
        rw [Finset.prod_eq_zero (Finset.mem_univ t) (by simp [hmt])]
        simp [hst]
      · by_cases hpt : p = t
        · subst hpt
          have hms : mult s = 1 := by simp [mult, hst]
          rw [Finset.prod_eq_zero (Finset.mem_univ s) (by simp [hms])]
          simp [hps, hst]
        · have hms : mult s = 1 := by simp [mult, hst, Ne.symm hps]
          rw [Finset.prod_eq_zero (Finset.mem_univ s) (by simp [hms])]
          simp [hst, hps, hpt]
  · by_cases hps : p = s
    · subst hps
      by_cases hqt : q = t
      · subst hqt
        rw [hpair2 p q hpq (fun i ↦ by dsimp only [mult]; split_ifs <;> omega)]
        simp [hpq]
      · by_cases hpt : p = t
        · subst hpt
          have hmq : mult q = 1 := by simp [mult, Ne.symm hpq]
          rw [Finset.prod_eq_zero (Finset.mem_univ q) (by simp [hmq])]
          simp [hpq, hqt]
        · have hmq : mult q = 1 := by simp [mult, Ne.symm hpq, hqt]
          rw [Finset.prod_eq_zero (Finset.mem_univ q) (by simp [hmq])]
          simp [hpq, hqt, hpt]
    · by_cases hpt : p = t
      · subst hpt
        by_cases hqs : q = s
        · subst hqs
          rw [hpair2 p q hpq (fun i ↦ by dsimp only [mult]; split_ifs <;> omega)]
          simp [hpq]
        · have hmq : mult q = 1 := by simp [mult, Ne.symm hpq, hqs]
          rw [Finset.prod_eq_zero (Finset.mem_univ q) (by simp [hmq])]
          simp [hpq, hps, hqs]
      · have hmp : mult p = 1 := by simp [mult, hpq, hps, hpt]
        rw [Finset.prod_eq_zero (Finset.mem_univ p) (by simp [hmp])]
        simp [hpq, hps, hpt]

/-- Linear basis coefficient of `gueMatrix D z i j` in coordinate `p : Fin D × Fin D`. -/
private noncomputable def gueCoeff (D : ℕ) (i j : Fin D) (p : Fin D × Fin D) : ℂ :=
  if i = j then
    if p = (i, i) then (((Real.sqrt D)⁻¹ : ℝ) : ℂ) else 0
  else if i < j then
    if p = (i, j) then (((Real.sqrt (2 * D))⁻¹ : ℝ) : ℂ)
    else if p = (j, i) then (((Real.sqrt (2 * D))⁻¹ : ℝ) : ℂ) * Complex.I
    else 0
  else
    if p = (j, i) then (((Real.sqrt (2 * D))⁻¹ : ℝ) : ℂ)
    else if p = (i, j) then -((((Real.sqrt (2 * D))⁻¹ : ℝ) : ℂ) * Complex.I)
    else 0

private theorem gueMatrix_eq_sum_gueCoeff (D : ℕ) (z : Fin D × Fin D → ℝ) (i j : Fin D) :
    gueMatrix D z i j = ∑ p : Fin D × Fin D, gueCoeff D i j p * (z p : ℂ) := by
  simp only [gueMatrix, gueCoeff, Matrix.of_apply]
  rcases lt_trichotomy i j with hij | rfl | hji
  · have hpair : (i, j) ≠ (j, i) := fun h ↦ hij.ne (congrArg Prod.fst h)
    simp only [hij.ne, hij, ite_false, ite_true]
    rw [← Finset.add_sum_erase univ _ (Finset.mem_univ (i, j))]
    rw [← Finset.add_sum_erase (univ.erase (i, j)) _
      (Finset.mem_erase.mpr ⟨hpair.symm, mem_univ _⟩)]
    have hrest : ∑ p ∈ (univ.erase (i, j)).erase (j, i),
        (if p = (i, j) then (((Real.sqrt (2 * D))⁻¹ : ℝ) : ℂ)
         else if p = (j, i) then (((Real.sqrt (2 * D))⁻¹ : ℝ) : ℂ) * Complex.I else 0) *
          (z p : ℂ) = 0 :=
      Finset.sum_eq_zero fun p hp ↦ by
        have h1 : p ≠ (j, i) := Finset.ne_of_mem_erase hp
        have h2 : p ≠ (i, j) := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hp)
        simp [h1, h2]
    rw [hrest, add_zero]
    simp only [ite_true, hpair.symm, ite_false]
    push_cast; ring
  · simp only [ite_true]
    rw [Finset.sum_eq_single (i, i)]
    · simp
    · intro p _ hp; simp [hp]
    · intro h; exact (h (Finset.mem_univ _)).elim
  · have hne : i ≠ j := ne_of_gt hji
    have hnot : ¬ i < j := not_lt_of_gt hji
    have hpair : (j, i) ≠ (i, j) := fun h ↦ hne (congrArg Prod.fst h).symm
    simp only [hne, hnot, ite_false]
    rw [← Finset.add_sum_erase univ _ (Finset.mem_univ (j, i))]
    rw [← Finset.add_sum_erase (univ.erase (j, i)) _
      (Finset.mem_erase.mpr ⟨hpair.symm, mem_univ _⟩)]
    have hrest : ∑ p ∈ (univ.erase (j, i)).erase (i, j),
        (if p = (j, i) then (((Real.sqrt (2 * D))⁻¹ : ℝ) : ℂ)
         else if p = (i, j) then -((((Real.sqrt (2 * D))⁻¹ : ℝ) : ℂ) * Complex.I) else 0) *
          (z p : ℂ) = 0 :=
      Finset.sum_eq_zero fun p hp ↦ by
        have h1 : p ≠ (i, j) := Finset.ne_of_mem_erase hp
        have h2 : p ≠ (j, i) := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hp)
        simp [h1, h2]
    rw [hrest, add_zero]
    simp only [ite_true, hpair.symm, ite_false]
    push_cast; ring

private theorem sum_gueCoeff_mul {D : ℕ} (hD : 0 < D) (i j k l : Fin D) :
    ∑ p : Fin D × Fin D, gueCoeff D i j p * gueCoeff D k l p =
      if i = l ∧ j = k then (D : ℂ)⁻¹ else 0 := by
  have hDpos : (0 : ℝ) < D := Nat.cast_pos.mpr hD
  have h2Dpos : (0 : ℝ) < 2 * (D : ℝ) := by positivity
  have hsqD : (((Real.sqrt D)⁻¹ : ℝ) : ℂ) * (((Real.sqrt D)⁻¹ : ℝ) : ℂ) = (D : ℂ)⁻¹ := by
    rw [← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt hDpos.le, Complex.ofReal_inv,
      Complex.ofReal_natCast]
  have hsq2D : (((Real.sqrt (2 * D))⁻¹ : ℝ) : ℂ) * (((Real.sqrt (2 * D))⁻¹ : ℝ) : ℂ) =
      (2 * (D : ℂ))⁻¹ := by
    rw [← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt h2Dpos.le]
    push_cast; rfl
  rcases lt_trichotomy i j with hij | rfl | hji
  · have hpair : (i, j) ≠ (j, i) := fun h ↦ hij.ne (congrArg Prod.fst h)
    have hsum : ∑ p : Fin D × Fin D, gueCoeff D i j p * gueCoeff D k l p =
        (((Real.sqrt (2 * D))⁻¹ : ℝ) : ℂ) * gueCoeff D k l (i, j) +
        (((Real.sqrt (2 * D))⁻¹ : ℝ) : ℂ) * Complex.I * gueCoeff D k l (j, i) := by
      rw [← Finset.add_sum_erase univ _ (Finset.mem_univ (i, j))]
      rw [← Finset.add_sum_erase (univ.erase (i, j)) _
        (Finset.mem_erase.mpr ⟨hpair.symm, mem_univ _⟩)]
      have hrest : ∑ p ∈ (univ.erase (i, j)).erase (j, i),
          gueCoeff D i j p * gueCoeff D k l p = 0 :=
        Finset.sum_eq_zero fun p hp ↦ by
          have h1 : p ≠ (j, i) := Finset.ne_of_mem_erase hp
          have h2 : p ≠ (i, j) := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hp)
          simp [gueCoeff, hij.ne, hij, h1, h2]
      rw [hrest, add_zero]
      simp [gueCoeff, hij.ne, hij, hpair.symm]
    rw [hsum]
    rcases lt_trichotomy k l with hkl | rfl | hlk
    · have hnot : ¬ (i = l ∧ j = k) := by
        rintro ⟨rfl, rfl⟩; exact lt_asymm hij hkl
      simp only [hnot, ite_false, gueCoeff, hkl.ne, hkl]
      by_cases h1 : (i, j) = (k, l)
      · rcases Prod.mk.inj h1 with ⟨rfl, rfl⟩
        simp only [ite_true, hpair.symm, ite_false]
        calc (((Real.sqrt (2 * D))⁻¹ : ℝ) : ℂ) * (((Real.sqrt (2 * D))⁻¹ : ℝ) : ℂ) +
              (((Real.sqrt (2 * D))⁻¹ : ℝ) : ℂ) * Complex.I *
                ((((Real.sqrt (2 * D))⁻¹ : ℝ) : ℂ) * Complex.I)
            = (((Real.sqrt (2 * D))⁻¹ : ℝ) : ℂ) * (((Real.sqrt (2 * D))⁻¹ : ℝ) : ℂ) *
                (1 + Complex.I ^ 2) := by ring
          _ = 0 := by rw [Complex.I_sq]; ring
      · have h2 : (i, j) ≠ (l, k) := by
          intro h; rcases Prod.mk.inj h with ⟨rfl, rfl⟩; exact lt_asymm hij hkl
        have h3 : (j, i) ≠ (k, l) := by
          intro h; rcases Prod.mk.inj h with ⟨rfl, rfl⟩; exact lt_asymm hij hkl
        have h4 : (j, i) ≠ (l, k) := by
          intro h; rcases Prod.mk.inj h with ⟨rfl, rfl⟩; exact h1 rfl
        simp [h1, h2, h3, h4]
    · have hnot : ¬ (i = k ∧ j = k) := by rintro ⟨rfl, rfl⟩; exact hij.ne rfl
      have h1 : (i, j) ≠ (k, k) := by
        intro h; rcases Prod.mk.inj h with ⟨rfl, rfl⟩; exact hij.ne rfl
      have h2 : (j, i) ≠ (k, k) := by
        intro h; rcases Prod.mk.inj h with ⟨rfl, rfl⟩; exact hij.ne rfl
      simp [gueCoeff, hnot, h1, h2]
    · have hne : k ≠ l := ne_of_gt hlk
      have hnot : ¬ k < l := not_lt_of_gt hlk
      simp only [gueCoeff, hne, hnot, ite_false]
      by_cases h1 : i = l ∧ j = k
      · rcases h1 with ⟨rfl, rfl⟩
        simp only [and_self, ite_true, hpair.symm, ite_false]
        calc (((Real.sqrt (2 * D))⁻¹ : ℝ) : ℂ) * (((Real.sqrt (2 * D))⁻¹ : ℝ) : ℂ) +
              (((Real.sqrt (2 * D))⁻¹ : ℝ) : ℂ) * Complex.I *
                -((((Real.sqrt (2 * D))⁻¹ : ℝ) : ℂ) * Complex.I)
            = (((Real.sqrt (2 * D))⁻¹ : ℝ) : ℂ) * (((Real.sqrt (2 * D))⁻¹ : ℝ) : ℂ) *
                (1 - Complex.I ^ 2) := by ring
          _ = (2 * (D : ℂ))⁻¹ * 2 := by rw [hsq2D, Complex.I_sq]; ring
          _ = (D : ℂ)⁻¹ := by
              have hd : (D : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hD.ne'
              field_simp [hd]
      · have h2 : (i, j) ≠ (l, k) := fun h ↦ h1 (Prod.mk.inj h)
        have h3 : (i, j) ≠ (k, l) := by
          intro h; rcases Prod.mk.inj h with ⟨rfl, rfl⟩; exact lt_asymm hij hlk
        have h4 : (j, i) ≠ (l, k) := by
          intro h; rcases Prod.mk.inj h with ⟨rfl, rfl⟩; exact lt_asymm hij hlk
        have h5 : (j, i) ≠ (k, l) := fun h ↦ h1 ⟨(Prod.mk.inj h).2, (Prod.mk.inj h).1⟩
        simp [h1, h2, h3, h4, h5]
  · have hsum : ∑ p : Fin D × Fin D, gueCoeff D i i p * gueCoeff D k l p =
        (((Real.sqrt D)⁻¹ : ℝ) : ℂ) * gueCoeff D k l (i, i) := by
      rw [Finset.sum_eq_single (i, i)]
      · simp [gueCoeff]
      · intro p _ hp; simp [gueCoeff, hp]
      · intro h; exact (h (Finset.mem_univ _)).elim
    rw [hsum]
    by_cases hkl : k = l
    · subst hkl
      by_cases hik : i = k
      · subst hik; simp only [ite_true, gueCoeff, and_self]; exact hsqD
      · have hpair : (i, i) ≠ (k, k) := fun h ↦ hik (Prod.mk.inj h).1
        simp [gueCoeff, hik, hpair]
    · have hnot : ¬ (i = l ∧ i = k) := by rintro ⟨rfl, rfl⟩; exact hkl rfl
      have h1 : (i, i) ≠ (k, l) := fun h ↦ hkl ((Prod.mk.inj h).1.symm.trans (Prod.mk.inj h).2)
      have h2 : (i, i) ≠ (l, k) := fun h ↦ hkl ((Prod.mk.inj h).2.symm.trans (Prod.mk.inj h).1)
      simp only [gueCoeff, hkl, hnot, ite_false]
      split_ifs <;> simp_all
  · have hne : i ≠ j := ne_of_gt hji
    have hnot : ¬ i < j := not_lt_of_gt hji
    have hpair : (j, i) ≠ (i, j) := fun h ↦ hne (congrArg Prod.fst h).symm
    have hsum : ∑ p : Fin D × Fin D, gueCoeff D i j p * gueCoeff D k l p =
        (((Real.sqrt (2 * D))⁻¹ : ℝ) : ℂ) * gueCoeff D k l (j, i) +
        -((((Real.sqrt (2 * D))⁻¹ : ℝ) : ℂ) * Complex.I) * gueCoeff D k l (i, j) := by
      rw [← Finset.add_sum_erase univ _ (Finset.mem_univ (j, i))]
      rw [← Finset.add_sum_erase (univ.erase (j, i)) _
        (Finset.mem_erase.mpr ⟨hpair.symm, mem_univ _⟩)]
      have hrest : ∑ p ∈ (univ.erase (j, i)).erase (i, j),
          gueCoeff D i j p * gueCoeff D k l p = 0 :=
        Finset.sum_eq_zero fun p hp ↦ by
          have h1 : p ≠ (i, j) := Finset.ne_of_mem_erase hp
          have h2 : p ≠ (j, i) := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hp)
          simp [gueCoeff, hne, hnot, h1, h2]
      rw [hrest, add_zero]
      simp [gueCoeff, hne, hnot, hpair.symm]
    rw [hsum]
    rcases lt_trichotomy k l with hkl | rfl | hlk
    · simp only [gueCoeff, hkl.ne, hkl, ite_false, ite_true]
      by_cases h1 : i = l ∧ j = k
      · rcases h1 with ⟨rfl, rfl⟩
        simp only [and_self, ite_true, hpair.symm, ite_false]
        calc (((Real.sqrt (2 * D))⁻¹ : ℝ) : ℂ) * (((Real.sqrt (2 * D))⁻¹ : ℝ) : ℂ) +
              -((((Real.sqrt (2 * D))⁻¹ : ℝ) : ℂ) * Complex.I) *
                ((((Real.sqrt (2 * D))⁻¹ : ℝ) : ℂ) * Complex.I)
            = (((Real.sqrt (2 * D))⁻¹ : ℝ) : ℂ) * (((Real.sqrt (2 * D))⁻¹ : ℝ) : ℂ) *
                (1 - Complex.I ^ 2) := by ring
          _ = (2 * (D : ℂ))⁻¹ * 2 := by rw [hsq2D, Complex.I_sq]; ring
          _ = (D : ℂ)⁻¹ := by
              have hd : (D : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hD.ne'
              field_simp [hd]
      · have h2 : (j, i) ≠ (k, l) := fun h ↦ h1 ⟨(Prod.mk.inj h).2, (Prod.mk.inj h).1⟩
        have h3 : (j, i) ≠ (l, k) := by
          intro h; rcases Prod.mk.inj h with ⟨rfl, rfl⟩; exact lt_asymm hji hkl
        have h4 : (i, j) ≠ (k, l) := by
          intro h; rcases Prod.mk.inj h with ⟨rfl, rfl⟩; exact lt_asymm hji hkl
        have h5 : (i, j) ≠ (l, k) := fun h ↦ h1 (Prod.mk.inj h)
        simp [h1, h2, h3, h4, h5]
    · have hnot' : ¬ (i = k ∧ j = k) := by rintro ⟨rfl, rfl⟩; exact hne rfl
      have h1 : (j, i) ≠ (k, k) := by intro h; rcases Prod.mk.inj h with ⟨rfl, rfl⟩; exact hne rfl
      have h2 : (i, j) ≠ (k, k) := by intro h; rcases Prod.mk.inj h with ⟨rfl, rfl⟩; exact hne rfl
      simp [gueCoeff, hnot', h1, h2]
    · have hnot' : ¬ (i = l ∧ j = k) := by
        rintro ⟨rfl, rfl⟩; exact lt_asymm hji hlk
      have hne' : k ≠ l := ne_of_gt hlk
      have hnotk : ¬ k < l := not_lt_of_gt hlk
      simp only [hnot', ite_false, gueCoeff, hne', hnotk]
      by_cases h1 : (j, i) = (l, k)
      · rcases Prod.mk.inj h1 with ⟨rfl, rfl⟩
        simp only [ite_true, hpair.symm, ite_false]
        calc (((Real.sqrt (2 * D))⁻¹ : ℝ) : ℂ) * (((Real.sqrt (2 * D))⁻¹ : ℝ) : ℂ) +
              -((((Real.sqrt (2 * D))⁻¹ : ℝ) : ℂ) * Complex.I) *
                -((((Real.sqrt (2 * D))⁻¹ : ℝ) : ℂ) * Complex.I)
            = (((Real.sqrt (2 * D))⁻¹ : ℝ) : ℂ) * (((Real.sqrt (2 * D))⁻¹ : ℝ) : ℂ) *
                (1 + Complex.I ^ 2) := by ring
          _ = 0 := by rw [Complex.I_sq]; ring
      · have h2 : (j, i) ≠ (k, l) := by
          intro h; rcases Prod.mk.inj h with ⟨rfl, rfl⟩; exact lt_asymm hji hlk
        have h3 : (i, j) ≠ (l, k) := by
          intro h; rcases Prod.mk.inj h with ⟨rfl, rfl⟩; exact lt_asymm hji hlk
        have h4 : (i, j) ≠ (k, l) := fun h ↦ h1 (Prod.ext (Prod.mk.inj h).2 (Prod.mk.inj h).1)
        simp [h1, h2, h3, h4]

/-- Exact second moment of the GUE ensemble: `E[Tr(G²)] = D`. -/
theorem integral_trace_gueMatrix_sq {D : ℕ} (hD : 0 < D) :
    (∫ z : Fin D × Fin D → ℝ, ((gueMatrix D z * gueMatrix D z).trace.re)
      ∂gaussPi (Fin D × Fin D)) = (D : ℝ) := by
  have hrew : ∀ z : Fin D × Fin D → ℝ,
      (gueMatrix D z * gueMatrix D z).trace.re = (D : ℝ)⁻¹ * ∑ p : Fin D × Fin D, (z p) ^ 2 :=
    fun z ↦ by
      have hH := (gueMatrix_isHermitian D z).eq
      have hsq : (gueMatrix D z * gueMatrix D z).trace.re = frobNorm (gueMatrix D z) ^ 2 := by
        rw [frobNorm_sq, hH]
      rw [hsq, frobNorm_gueMatrix_sq hD z, eucNorm_sq]
  simp_rw [hrew]
  rw [integral_const_mul]
  have hint : ∀ p : Fin D × Fin D,
      Integrable (fun z : Fin D × Fin D → ℝ ↦ (z p) ^ 2) (gaussPi (Fin D × Fin D)) := fun p ↦
    (integrable_eucNorm_pow_gaussPi (ι := Fin D × Fin D) 2).mono'
      ((continuous_apply p).pow 2).aestronglyMeasurable
      (ae_of_all _ fun z ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), eucNorm_sq]
        exact Finset.single_le_sum (f := fun q ↦ (z q) ^ 2)
          (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ p))
  rw [integral_finsetSum univ fun p _ ↦ hint p]
  have hterm : ∀ p : Fin D × Fin D,
      (∫ z : Fin D × Fin D → ℝ, (z p) ^ 2 ∂gaussPi (Fin D × Fin D)) = 1 := fun p ↦ by
    rw [integral_eval_gaussPi p (fun u ↦ u ^ 2) (continuous_pow 2).aestronglyMeasurable,
      integral_sq_gauss1D]
  simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
    nsmul_eq_mul, mul_one, Nat.cast_mul]
  have hDne : (D : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hD.ne'
  field_simp [hDne]

/-- Exact fourth moment of the GUE ensemble: `E[Tr(G⁴)] = 2 D + 1 / D`. -/
theorem integral_trace_gueMatrix_pow_four {D : ℕ} (hD : 0 < D) :
    (∫ z : Fin D × Fin D → ℝ, ((gueMatrix D z ^ 4).trace.re)
      ∂gaussPi (Fin D × Fin D)) = 2 * (D : ℝ) + (D : ℝ)⁻¹ := by
  let μ := gaussPi (Fin D × Fin D)
  have hint_prod4 : ∀ p q s t : Fin D × Fin D,
      Integrable (fun z : Fin D × Fin D → ℝ ↦ z p * z q * z s * z t) μ := fun p q s t ↦ by
    refine (integrable_eucNorm_pow_gaussPi (ι := Fin D × Fin D) 4).mono'
      ((((continuous_apply p).mul (continuous_apply q)).mul (continuous_apply s)).mul
        (continuous_apply t)).aestronglyMeasurable (ae_of_all _ fun z ↦ ?_)
    have hcoord : ∀ r : Fin D × Fin D, |z r| ≤ eucNorm z := fun r ↦ by
      have hsq : |z r| ^ 2 ≤ eucNorm z ^ 2 := by
        rw [sq_abs, eucNorm_sq]
        exact Finset.single_le_sum (f := fun a ↦ (z a) ^ 2)
          (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ r)
      nlinarith [abs_nonneg (z r), eucNorm_nonneg z]
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul]
    have h1 := mul_le_mul (hcoord p) (hcoord q) (abs_nonneg _) (eucNorm_nonneg z)
    have h2 := mul_le_mul (hcoord s) (hcoord t) (abs_nonneg _) (eucNorm_nonneg z)
    have h3 := mul_le_mul h1 h2 (mul_nonneg (abs_nonneg _) (abs_nonneg _))
      (mul_nonneg (eucNorm_nonneg z) (eucNorm_nonneg z))
    linarith [show eucNorm z * eucNorm z * (eucNorm z * eucNorm z) = eucNorm z ^ 4 by ring]
  have hint_c : ∀ i j k l : Fin D,
      Integrable (fun z : Fin D × Fin D → ℝ ↦
        gueMatrix D z i j * gueMatrix D z j k * gueMatrix D z k l * gueMatrix D z l i) μ := by
    intro i j k l
    have hcont : Continuous (fun z : Fin D × Fin D → ℝ ↦
        gueMatrix D z i j * gueMatrix D z j k * gueMatrix D z k l * gueMatrix D z l i) :=
      ((((continuous_apply j).comp ((continuous_apply i).comp (continuous_gueMatrix D))).mul
        ((continuous_apply k).comp ((continuous_apply j).comp (continuous_gueMatrix D)))).mul
        ((continuous_apply l).comp ((continuous_apply k).comp (continuous_gueMatrix D)))).mul
        ((continuous_apply i).comp ((continuous_apply l).comp (continuous_gueMatrix D)))
    refine ((integrable_eucNorm_pow_gaussPi (ι := Fin D × Fin D) 4).const_mul
      ((Real.sqrt D)⁻¹ ^ 4)).mono' hcont.aestronglyMeasurable (ae_of_all _ fun z ↦ ?_)
    have hent : ∀ a b : Fin D, ‖gueMatrix D z a b‖ ≤ (Real.sqrt D)⁻¹ * eucNorm z := fun a b ↦ by
      have hsq : ‖gueMatrix D z a b‖ ^ 2 ≤ frobNorm (gueMatrix D z) ^ 2 := by
        rw [frobNorm_sq, re_trace_conjTranspose_mul_self, ← Complex.normSq_eq_norm_sq]
        exact (Finset.single_le_sum (f := fun c ↦ Complex.normSq (gueMatrix D z a c))
          (fun _ _ ↦ Complex.normSq_nonneg _) (Finset.mem_univ b)).trans
          (Finset.single_le_sum (f := fun r ↦ ∑ c, Complex.normSq (gueMatrix D z r c))
            (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ Complex.normSq_nonneg _) (Finset.mem_univ a))
      rw [frobNorm_gueMatrix hD z] at hsq
      have hr : 0 ≤ (Real.sqrt D)⁻¹ * eucNorm z :=
        mul_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)) (eucNorm_nonneg z)
      nlinarith [norm_nonneg (gueMatrix D z a b)]
    rw [norm_mul, norm_mul, norm_mul]
    have hr : 0 ≤ (Real.sqrt D)⁻¹ * eucNorm z :=
      mul_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)) (eucNorm_nonneg z)
    have h1 := mul_le_mul (hent i j) (hent j k) (norm_nonneg _) hr
    have h2 := mul_le_mul (hent k l) (hent l i) (norm_nonneg _) hr
    have h3 := mul_le_mul h1 h2 (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (mul_nonneg hr hr)
    linarith [show ((Real.sqrt D)⁻¹ * eucNorm z) * ((Real.sqrt D)⁻¹ * eucNorm z) *
        (((Real.sqrt D)⁻¹ * eucNorm z) * ((Real.sqrt D)⁻¹ * eucNorm z)) =
        (Real.sqrt D)⁻¹ ^ 4 * eucNorm z ^ 4 by ring]
  have hwick : ∀ i j k l : Fin D,
      (∫ z : Fin D × Fin D → ℝ,
        gueMatrix D z i j * gueMatrix D z j k * gueMatrix D z k l * gueMatrix D z l i ∂μ) =
      (D : ℂ)⁻¹ ^ 2 *
        ((if i = k then (1 : ℂ) else 0) +
         (if i = j ∧ j = k ∧ k = l then (1 : ℂ) else 0) +
         (if j = l then (1 : ℂ) else 0)) := fun i j k l ↦ by
    have hexp : ∀ z : Fin D × Fin D → ℝ,
        gueMatrix D z i j * gueMatrix D z j k * gueMatrix D z k l * gueMatrix D z l i =
        ∑ p : Fin D × Fin D, ∑ q : Fin D × Fin D, ∑ s : Fin D × Fin D, ∑ t : Fin D × Fin D,
          (gueCoeff D i j p * gueCoeff D j k q * gueCoeff D k l s * gueCoeff D l i t) *
            ((z p * z q * z s * z t : ℝ) : ℂ) := fun z ↦ by
      rw [gueMatrix_eq_sum_gueCoeff D z i j, gueMatrix_eq_sum_gueCoeff D z j k,
        gueMatrix_eq_sum_gueCoeff D z k l, gueMatrix_eq_sum_gueCoeff D z l i]
      rw [mul_assoc, mul_assoc, Finset.sum_mul]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      rw [Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun q _ ↦ ?_
      rw [Finset.sum_mul, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun t _ ↦ ?_
      push_cast; ring
    simp_rw [hexp]
    have hint4 : ∀ p q s t : Fin D × Fin D,
        Integrable (fun z : Fin D × Fin D → ℝ ↦
          (gueCoeff D i j p * gueCoeff D j k q * gueCoeff D k l s * gueCoeff D l i t) *
            ((z p * z q * z s * z t : ℝ) : ℂ)) μ := fun p q s t ↦
      ((Complex.ofRealCLM.integrable_comp (hint_prod4 p q s t)).const_mul _)
    rw [integral_finsetSum univ fun p _ ↦
      integrable_finsetSum univ fun q _ ↦
        integrable_finsetSum univ fun s _ ↦
          integrable_finsetSum univ fun t _ ↦ hint4 p q s t]
    have hstep : ∀ p : Fin D × Fin D,
        (∫ z, ∑ q, ∑ s, ∑ t,
          (gueCoeff D i j p * gueCoeff D j k q * gueCoeff D k l s * gueCoeff D l i t) *
            ((z p * z q * z s * z t : ℝ) : ℂ) ∂μ) =
        ∑ q, ∑ s, ∑ t,
          (gueCoeff D i j p * gueCoeff D j k q * gueCoeff D k l s * gueCoeff D l i t) *
            (((if p = q ∧ s = t then (1 : ℝ) else 0) +
              (if p = s ∧ q = t then (1 : ℝ) else 0) +
              (if p = t ∧ q = s then (1 : ℝ) else 0) : ℝ) : ℂ) := fun p ↦ by
      rw [integral_finsetSum univ fun q _ ↦
        integrable_finsetSum univ fun s _ ↦
          integrable_finsetSum univ fun t _ ↦ hint4 p q s t]
      refine Finset.sum_congr rfl fun q _ ↦ ?_
      rw [integral_finsetSum univ fun s _ ↦ integrable_finsetSum univ fun t _ ↦ hint4 p q s t]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      rw [integral_finsetSum univ fun t _ ↦ hint4 p q s t]
      refine Finset.sum_congr rfl fun t _ ↦ ?_
      rw [integral_const_mul]
      congr 1
      change (∫ a : Fin D × Fin D → ℝ, Complex.ofRealCLM (a p * a q * a s * a t) ∂μ) = _
      rw [Complex.ofRealCLM.integral_comp_comm (hint_prod4 p q s t)]
      exact congrArg Complex.ofReal (integral_four_coord_gaussPi p q s t)
    simp_rw [hstep]
    have hcast : ∀ p q s t : Fin D × Fin D,
        (((if p = q ∧ s = t then (1 : ℝ) else 0) +
          (if p = s ∧ q = t then (1 : ℝ) else 0) +
          (if p = t ∧ q = s then (1 : ℝ) else 0) : ℝ) : ℂ) =
        (if p = q ∧ s = t then (1 : ℂ) else 0) +
        (if p = s ∧ q = t then (1 : ℂ) else 0) +
        (if p = t ∧ q = s then (1 : ℂ) else 0) := fun p q s t ↦ by
      push_cast; simp only [apply_ite Complex.ofReal, Complex.ofReal_one, Complex.ofReal_zero]
    simp_rw [hcast, mul_add, Finset.sum_add_distrib]
    have hT1 : (∑ p, ∑ q, ∑ s, ∑ t,
        gueCoeff D i j p * gueCoeff D j k q * gueCoeff D k l s * gueCoeff D l i t *
          (if p = q ∧ s = t then (1 : ℂ) else 0)) =
        (∑ p, gueCoeff D i j p * gueCoeff D j k p) *
          (∑ s, gueCoeff D k l s * gueCoeff D l i s) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      rw [Finset.sum_eq_single p (fun q _ hqp ↦ Finset.sum_eq_zero fun s _ ↦
        Finset.sum_eq_zero fun t _ ↦ by simp [Ne.symm hqp]) (by simp)]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      rw [Finset.sum_eq_single s (fun t _ hts ↦ by simp [Ne.symm hts]) (by simp)]
      simp; ring
    have hT2 : (∑ p, ∑ q, ∑ s, ∑ t,
        gueCoeff D i j p * gueCoeff D j k q * gueCoeff D k l s * gueCoeff D l i t *
          (if p = s ∧ q = t then (1 : ℂ) else 0)) =
        (∑ p, gueCoeff D i j p * gueCoeff D k l p) *
          (∑ q, gueCoeff D j k q * gueCoeff D l i q) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun q _ ↦ ?_
      rw [Finset.sum_eq_single p (fun s _ hsp ↦ Finset.sum_eq_zero fun t _ ↦ by
        simp [Ne.symm hsp]) (by simp)]
      rw [Finset.sum_eq_single q (fun t _ htq ↦ by simp [Ne.symm htq]) (by simp)]
      simp; ring
    have hT3 : (∑ p, ∑ q, ∑ s, ∑ t,
        gueCoeff D i j p * gueCoeff D j k q * gueCoeff D k l s * gueCoeff D l i t *
          (if p = t ∧ q = s then (1 : ℂ) else 0)) =
        (∑ p, gueCoeff D i j p * gueCoeff D l i p) *
          (∑ q, gueCoeff D j k q * gueCoeff D k l q) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun q _ ↦ ?_
      rw [Finset.sum_eq_single q (fun s _ hsq ↦ Finset.sum_eq_zero fun t _ ↦ by
        simp [Ne.symm hsq]) (by simp)]
      rw [Finset.sum_eq_single p (fun t _ htp ↦ by simp [Ne.symm htp]) (by simp)]
      simp; ring
    rw [hT1, hT2, hT3, sum_gueCoeff_mul hD, sum_gueCoeff_mul hD, sum_gueCoeff_mul hD,
      sum_gueCoeff_mul hD, sum_gueCoeff_mul hD, sum_gueCoeff_mul hD]
    have hA : (if i = k ∧ j = j then (D : ℂ)⁻¹ else 0) *
        (if k = i ∧ l = l then (D : ℂ)⁻¹ else 0) =
        (D : ℂ)⁻¹ ^ 2 * (if i = k then (1 : ℂ) else 0) := by
      by_cases hik : i = k
      · subst hik; simp [sq]
      · simp [hik, Ne.symm hik]
    have hB : (if i = l ∧ j = k then (D : ℂ)⁻¹ else 0) *
        (if j = i ∧ k = l then (D : ℂ)⁻¹ else 0) =
        (D : ℂ)⁻¹ ^ 2 * (if i = j ∧ j = k ∧ k = l then (1 : ℂ) else 0) := by
      by_cases h1 : i = j ∧ j = k ∧ k = l
      · rcases h1 with ⟨rfl, rfl, rfl⟩; simp [sq]
      · have hnot : ¬ ((i = l ∧ j = k) ∧ (j = i ∧ k = l)) := by
          rintro ⟨⟨_, hjk⟩, ⟨hji, hkl⟩⟩; exact h1 ⟨hji.symm, hjk, hkl⟩
        simp only [h1, ite_false, mul_zero]
        by_cases ha : i = l ∧ j = k
        · have hb : ¬ (j = i ∧ k = l) := fun hb ↦ hnot ⟨ha, hb⟩
          simp [hb]
        · simp [ha]
    have hC : (if i = i ∧ j = l then (D : ℂ)⁻¹ else 0) *
        (if j = l ∧ k = k then (D : ℂ)⁻¹ else 0) =
        (D : ℂ)⁻¹ ^ 2 * (if j = l then (1 : ℂ) else 0) := by
      by_cases hjl : j = l
      · subst hjl; simp [sq]
      · simp [hjl]
    rw [hA, hB, hC]
  have htr4 : ∀ z : Fin D × Fin D → ℝ,
      (gueMatrix D z ^ 4).trace =
        ∑ i : Fin D, ∑ j : Fin D, ∑ k : Fin D, ∑ l : Fin D,
          gueMatrix D z i j * gueMatrix D z j k * gueMatrix D z k l * gueMatrix D z l i := by
    intro z
    have hpow : gueMatrix D z ^ 4 =
        gueMatrix D z * (gueMatrix D z * (gueMatrix D z * gueMatrix D z)) := by
      simp [pow_succ, pow_zero, Matrix.mul_assoc]
    rw [hpow, Matrix.trace]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [Matrix.diag_apply, Matrix.mul_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦
      Finset.sum_congr rfl fun l _ ↦ by ring
  have hint_tr : Integrable (fun z : Fin D × Fin D → ℝ ↦ (gueMatrix D z ^ 4).trace) μ := by
    simp_rw [htr4]
    exact integrable_finsetSum univ fun i _ ↦
      integrable_finsetSum univ fun j _ ↦
        integrable_finsetSum univ fun k _ ↦
          integrable_finsetSum univ fun l _ ↦ hint_c i j k l
  have hre : (∫ z : Fin D × Fin D → ℝ, (gueMatrix D z ^ 4).trace.re ∂μ) =
      (∫ z : Fin D × Fin D → ℝ, (gueMatrix D z ^ 4).trace ∂μ).re :=
    Complex.reCLM.integral_comp_comm hint_tr
  rw [hre]
  simp_rw [htr4]
  rw [integral_finsetSum univ fun i _ ↦
    integrable_finsetSum univ fun j _ ↦
      integrable_finsetSum univ fun k _ ↦
        integrable_finsetSum univ fun l _ ↦ hint_c i j k l]
  have hsum_eval : ∑ i : Fin D,
      (∫ z, ∑ j, ∑ k, ∑ l,
        gueMatrix D z i j * gueMatrix D z j k * gueMatrix D z k l * gueMatrix D z l i ∂μ) =
      ((2 * (D : ℝ) + (D : ℝ)⁻¹ : ℝ) : ℂ) := by
    have hi : ∀ i : Fin D,
        (∫ z, ∑ j, ∑ k, ∑ l,
          gueMatrix D z i j * gueMatrix D z j k * gueMatrix D z k l * gueMatrix D z l i ∂μ) =
        ∑ j, ∑ k, ∑ l, (D : ℂ)⁻¹ ^ 2 *
          ((if i = k then (1 : ℂ) else 0) +
           (if i = j ∧ j = k ∧ k = l then (1 : ℂ) else 0) +
           (if j = l then (1 : ℂ) else 0)) := fun i ↦ by
      rw [integral_finsetSum univ fun j _ ↦
        integrable_finsetSum univ fun k _ ↦
          integrable_finsetSum univ fun l _ ↦ hint_c i j k l]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [integral_finsetSum univ fun k _ ↦ integrable_finsetSum univ fun l _ ↦ hint_c i j k l]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [integral_finsetSum univ fun l _ ↦ hint_c i j k l]
      exact Finset.sum_congr rfl fun l _ ↦ hwick i j k l
    simp_rw [hi, ← Finset.mul_sum, Finset.sum_add_distrib]
    have hS1 : ∑ i : Fin D, ∑ j : Fin D, ∑ k : Fin D, ∑ l : Fin D,
        (if i = k then (1 : ℂ) else 0) = (D : ℂ) ^ 3 := by
      simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
      ring
    have hS2 : ∑ i : Fin D, ∑ j : Fin D, ∑ k : Fin D, ∑ l : Fin D,
        (if i = j ∧ j = k ∧ k = l then (1 : ℂ) else 0) = (D : ℂ) := by
      have hinner : ∀ i : Fin D,
          ∑ j : Fin D, ∑ k : Fin D, ∑ l : Fin D,
            (if i = j ∧ j = k ∧ k = l then (1 : ℂ) else 0) = 1 := fun i ↦ by
        rw [Finset.sum_eq_single i (fun j _ hji ↦ Finset.sum_eq_zero fun k _ ↦
          Finset.sum_eq_zero fun l _ ↦ by simp [Ne.symm hji]) (by simp)]
        rw [Finset.sum_eq_single i (fun k _ hki ↦ Finset.sum_eq_zero fun l _ ↦ by
          simp [Ne.symm hki]) (by simp)]
        rw [Finset.sum_eq_single i (fun l _ hli ↦ by simp [Ne.symm hli]) (by simp)]
        simp
      simp only [hinner, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        mul_one]
    have hS3 : ∑ i : Fin D, ∑ j : Fin D, ∑ k : Fin D, ∑ l : Fin D,
        (if j = l then (1 : ℂ) else 0) = (D : ℂ) ^ 3 := by
      simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
      ring
    rw [hS1, hS2, hS3]
    have hd : (D : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hD.ne'
    push_cast
    field_simp [hd]
    ring
  rw [hsum_eval, Complex.ofReal_re]

end GUEMoments

end Papers.arxiv_2301_12925
