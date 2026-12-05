module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mahdi Khojastehnia, Ioannis Lambadaris,
   Ramy H Gohary, Sergey Loyka, "Optimal Power Assignment for MIMO Channels Under Joint Total
   and Per-Group Power Constraints", arXiv:2305.01106 (v1), https://arxiv.org/abs/2305.01106v1.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Convex.Majorization
public import PaperLib.Analysis.Convex.SchurConcave
public import PaperLib.Analysis.Matrix.LogDet
public import Mathlib.MeasureTheory.Constructions.Pi
public import Papers.arxiv_2305_01106.Defs
public import TauCeti.Analysis.InnerProductSpace.SchurHorn
public import TauCeti.Analysis.Matrix.PosSemidef.Basic
public import TauCeti.Analysis.Matrix.PosSemidef.Determinant
public import TauCeti.Analysis.Matrix.Realify
public import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Affine
public import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Moments

import TauCeti.Analysis.Convex.PermutationOrbit
import TauCeti.Analysis.Matrix.Spectrum

/-!
# Majorization, Complex Log-Determinant Concavity, and Rayleigh Fading MIMO Rate Theory

This module formalizes the majorization recall matching Definition 1, complex Hermitian
eigenvalue-diagonal majorization (Schur–Horn), complex log-determinant concavity on positive
semidefinite transmit covariance matrices, and the canonical i.i.d. Rayleigh fading MIMO channel
Gaussian measure, right unitary invariance, Schur-concavity, and diagonal covariance reduction
(Appendix E) from Khojastehnia, Lambadaris, Gohary, and Loyka (`arXiv:2305.01106v1`), under
standard Lean axioms.

## Main declarations

* **Majorization Recall (Appendix C Definition 1)**:
  `majorizedBy_iff_prefixSum`, `majorizedBy_iff_fin`, `majorizedBy_iff_of_antitone`.
* **Schur–Horn Eigenvalue-Diagonal Majorization (Appendix E)**:
  `diagVec_eq_schurWeight_mulVec_eigenvalues`, `majorizedBy_diagVec_eigVec`.
* **Complex Log-Determinant Positivity, Concavity, and Monotonicity (Appendix E)**:
  `posDef_one_add_mul_conjTranspose_of_posSemidef`, `one_le_det_re_one_add_mul_conjTranspose`,
  `det_realify_one_add_mul_conjTranspose`,
  `log_det_re_one_add_mul_conjTranspose_eq_half_log_det_realify`,
  `log_det_re_nonneg_one_add_mul_conjTranspose`,
  `log_det_re_one_add_mul_conjTranspose_le_trace_re`,
  `concaveOn_log_det_one_add_conjTranspose`, `concaveOn_log_det_one_add_diagonal`,
  `log_det_one_add_diagonal_mono`.
* **Canonical i.i.d. Rayleigh Fading MIMO Measure & Diagonal Reduction (Section IV & Appendix E)**:
  `rayleighRowMeasure`, `rayleighMimoMeasure`,
  `measurePreserving_mul_unitary_rayleighMimoMeasure`, `map_mul_unitary_rayleighMimoMeasure`,
  `ergodicMimoRate`, `ergodicMimoDiagRate`, `integrable_log_det_rayleighMimoMeasure`,
  `ergodicMimoRate_eq_ergodicMimoDiagRate_eigenvalues`, `ergodicMimoDiagRate_comp_perm`,
  `concaveOn_ergodicMimoDiagRate`, `ergodicMimoDiagRate_mono`,
  `isSchurConcaveOn_ergodicMimoDiagRate`, `ergodicMimoRate_le_ergodicMimoDiagRate_diagVec`.

## Source correspondence

- Appendix C Definition 1 (`\label{remark.maj}`, lines 563–571): reuses canonical
  `TauCeti.MajorizedBy`, `TauCeti.IsSchurConcaveOn`, and `TauCeti.IsSchurConcave` from
  `PaperLib.Analysis.Convex.{Majorization,SchurConcave}`, bridged via `majorizedBy_iff_fin` and
  `majorizedBy_iff_of_antitone`.
- Appendix E (`\label{fading.MIMO.general.proof1}`–`\label{fading.MIMO.general.proof3}`,
  lines 745–761): `majorizedBy_diagVec_eigVec`, `concaveOn_log_det_one_add_conjTranspose`,
  `concaveOn_log_det_one_add_diagonal`, `measurePreserving_mul_unitary_rayleighMimoMeasure`,
  `ergodicMimoRate_eq_ergodicMimoDiagRate_eigenvalues`, `isSchurConcaveOn_ergodicMimoDiagRate`,
  `ergodicMimoRate_le_ergodicMimoDiagRate_diagVec`.

## Formalization Notes

None in this module; see `README.md#formalization-notes` for Section III errata.
-/

public section

noncomputable section

open Finset Function Matrix MeasureTheory ProbabilityTheory Set Filter
open scoped ComplexOrder Matrix MatrixOrder Topology ENNReal

namespace Papers.arxiv_2305_01106

/-! ### 1. Majorization Characterization Recall (Appendix C Definition 1) -/

section MajorizationRecall

variable {m : ℕ}

/-- Prefix-sum characterization of canonical `TauCeti.MajorizedBy` over all `k : ℕ`. -/
theorem majorizedBy_iff_prefixSum (x y : Fin m → ℝ) :
    TauCeti.MajorizedBy x y ↔
      (∀ k : ℕ, TauCeti.prefixSum k (TauCeti.decSort x) ≤
        TauCeti.prefixSum k (TauCeti.decSort y)) ∧ ∑ i, x i = ∑ i, y i := by
  rw [TauCeti.majorizedBy_iff_weaklySubmajorizedBy_and_sum_eq,
    TauCeti.weaklySubmajorizedBy_iff]

/-- Prefix-sum characterization of `TauCeti.MajorizedBy` matching Definition 1 (`k = 1, ..., m`). -/
theorem majorizedBy_iff_fin (x y : Fin m → ℝ) :
    TauCeti.MajorizedBy x y ↔
      (∀ k < m, TauCeti.prefixSum (k + 1) (TauCeti.decSort x) ≤
        TauCeti.prefixSum (k + 1) (TauCeti.decSort y)) ∧ ∑ i, x i = ∑ i, y i := by
  rw [majorizedBy_iff_prefixSum]
  refine and_congr_left fun hsum ↦ ⟨fun h k _ ↦ h (k + 1), fun h k ↦ ?_⟩
  rcases Nat.eq_zero_or_pos k with rfl | hkpos
  · simp
  · rcases lt_or_ge k m with hkm | hmk
    · simpa [Nat.sub_add_cancel hkpos] using h (k - 1) (by omega)
    · rw [TauCeti.prefixSum_of_le hmk, TauCeti.prefixSum_of_le hmk,
        TauCeti.sum_decSort, TauCeti.sum_decSort, hsum]

/-- For nonincreasing (antitone) vectors `x` and `y`, `TauCeti.MajorizedBy x y` matches
Definition 1 directly. -/
theorem majorizedBy_iff_of_antitone {x y : Fin m → ℝ} (hx : Antitone x) (hy : Antitone y) :
    TauCeti.MajorizedBy x y ↔
      (∀ k < m, TauCeti.prefixSum (k + 1) x ≤ TauCeti.prefixSum (k + 1) y) ∧
        ∑ i, x i = ∑ i, y i := by
  rw [majorizedBy_iff_fin, TauCeti.decSort_eq_self_of_antitone hx,
    TauCeti.decSort_eq_self_of_antitone hy]

end MajorizationRecall

/-! ### 2. Schur–Horn Eigenvalue-Diagonal Majorization for Complex Hermitian Matrices -/

section SchurHornHermitian

variable {m : ℕ}

/-- The diagonal vector of a complex Hermitian matrix `R` is the image of its eigenvalue vector
under the doubly stochastic Schur weight matrix of the standard basis and `hR.eigenvectorBasis`. -/
theorem diagVec_eq_schurWeight_mulVec_eigenvalues {R : Matrix (Fin m) (Fin m) ℂ}
    (hR : R.IsHermitian) :
    diagVec R =
      ((EuclideanSpace.basisFun (Fin m) ℂ).schurWeight hR.eigenvectorBasis) *ᵥ hR.eigenvalues := by
  ext i
  rw [diagVec_apply, hR.apply_eq_sum_eigenvalues i i]
  simp only [mulVec, dotProduct, OrthonormalBasis.schurWeight_apply,
    EuclideanSpace.basisFun_apply, EuclideanSpace.inner_single_left, Complex.re_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [hR.eigenvectorUnitary_apply i k, mul_assoc, Complex.star_def, Complex.mul_conj]
  simp [Complex.normSq_eq_norm_sq, -Complex.ofReal_pow, mul_comm]

/-- **Schur–Horn majorization for complex Hermitian matrices**: the diagonal vector `diagVec R`
of any complex Hermitian matrix `R` is majorized by its eigenvalue vector `hR.eigenvalues`. -/
theorem majorizedBy_diagVec_eigVec {R : Matrix (Fin m) (Fin m) ℂ} (hR : R.IsHermitian) :
    TauCeti.MajorizedBy (diagVec R) hR.eigenvalues := by
  let e := EuclideanSpace.basisFun (Fin m) ℂ
  have hds : e.schurWeight hR.eigenvectorBasis ∈ doublyStochastic ℝ (Fin m) :=
    e.schurWeight_mem_doublyStochastic hR.eigenvectorBasis
  have hmem : diagVec R ∈
      convexHull ℝ (Set.range fun σ : Equiv.Perm (Fin m) ↦ hR.eigenvalues ∘ σ) := by
    rw [diagVec_eq_schurWeight_mulVec_eigenvalues hR]
    exact Matrix.mulVec_mem_convexHull_range_comp_perm hds hR.eigenvalues
  have hrange : (Set.range fun σ : Equiv.Perm (Fin m) ↦ hR.eigenvalues ∘ σ) =
      Set.range fun σ : Equiv.Perm (Fin m) ↦ TauCeti.decSort hR.eigenvalues ∘ σ := by
    ext v
    simp only [Set.mem_range, TauCeti.decSort_eq_comp_sortDesc, Function.comp_assoc]
    refine ⟨fun ⟨σ, hσ⟩ ↦ ⟨(Tuple.sortDesc hR.eigenvalues).symm * σ, ?_⟩,
      fun ⟨σ, hσ⟩ ↦ ⟨Tuple.sortDesc hR.eigenvalues * σ, hσ⟩⟩
    ext i
    simpa using congrFun hσ i
  rw [hrange, TauCeti.mem_convexHull_range_comp_perm_iff
    (TauCeti.decSort_antitone hR.eigenvalues)] at hmem
  rw [majorizedBy_iff_prefixSum]
  refine ⟨fun k ↦ ?_, by rw [hmem.2, TauCeti.sum_decSort]⟩
  rw [TauCeti.decSort_eq_comp_sortDesc (diagVec R)]
  exact hmem.1 k

end SchurHornHermitian

/-! ### 3. Complex Log-Determinant Concavity on Positive Semidefinite Matrices (Appendix E) -/

section ComplexLogDetConcavity

variable {n m : ℕ}

/-- For any complex channel matrix `H` and positive semidefinite covariance `R`, `1 + H * R * Hᴴ`
is positive definite. -/
theorem posDef_one_add_mul_conjTranspose_of_posSemidef (H : Matrix (Fin n) (Fin m) ℂ)
    {R : Matrix (Fin m) (Fin m) ℂ} (hR : R.PosSemidef) :
    (1 + H * R * Hᴴ).PosDef :=
  Matrix.PosDef.one.add_posSemidef (hR.mul_mul_conjTranspose_same H)

/-- For any complex channel matrix `H` and positive semidefinite covariance `R`,
`1 ≤ Re(det(1 + H * R * Hᴴ))`. -/
theorem one_le_det_re_one_add_mul_conjTranspose (H : Matrix (Fin n) (Fin m) ℂ)
    {R : Matrix (Fin m) (Fin m) ℂ} (hR : R.PosSemidef) :
    1 ≤ (1 + H * R * Hᴴ).det.re := by
  have hle : (1 : ℂ) ≤ (1 + H * R * Hᴴ).det :=
    (hR.mul_mul_conjTranspose_same H).one_le_det_one_add
  exact (Complex.le_def.mp hle).1

theorem det_re_pos_one_add_mul_conjTranspose (H : Matrix (Fin n) (Fin m) ℂ)
    {R : Matrix (Fin m) (Fin m) ℂ} (hR : R.PosSemidef) :
    0 < (1 + H * R * Hᴴ).det.re :=
  lt_of_lt_of_le zero_lt_one (one_le_det_re_one_add_mul_conjTranspose H hR)

theorem det_im_eq_zero_one_add_mul_conjTranspose (H : Matrix (Fin n) (Fin m) ℂ)
    {R : Matrix (Fin m) (Fin m) ℂ} (hR : R.PosSemidef) :
    (1 + H * R * Hᴴ).det.im = 0 := by
  have h := (posDef_one_add_mul_conjTranspose_of_posSemidef H hR).isHermitian.ofReal_re_det
  have him := congrArg Complex.im h
  simpa using him.symm

/-- For positive semidefinite `R`, the determinant of the realified matrix
`(1 + H * R * Hᴴ).realify` is the square of `Re(det(1 + H * R * Hᴴ))`. -/
theorem det_realify_one_add_mul_conjTranspose (H : Matrix (Fin n) (Fin m) ℂ)
    {R : Matrix (Fin m) (Fin m) ℂ} (hR : R.PosSemidef) :
    (1 + H * R * Hᴴ).realify.det = ((1 + H * R * Hᴴ).det.re) ^ 2 := by
  rw [Matrix.det_realify, RCLike.normSq_eq_def', ← Complex.normSq_eq_norm_sq,
    Complex.normSq_apply, det_im_eq_zero_one_add_mul_conjTranspose H hR]
  ring

/-- Bridge between complex `log Re(det(1 + H * R * Hᴴ))` and the realified log-determinant
`(1 / 2) * log det((1 + H * R * Hᴴ).realify)`. -/
theorem log_det_re_one_add_mul_conjTranspose_eq_half_log_det_realify
    (H : Matrix (Fin n) (Fin m) ℂ) {R : Matrix (Fin m) (Fin m) ℂ} (hR : R.PosSemidef) :
    Real.log (1 + H * R * Hᴴ).det.re =
      (1 / 2 : ℝ) * Real.log (1 + H * R * Hᴴ).realify.det := by
  rw [det_realify_one_add_mul_conjTranspose H hR, Real.log_pow, Nat.cast_ofNat]
  ring

theorem log_det_re_nonneg_one_add_mul_conjTranspose (H : Matrix (Fin n) (Fin m) ℂ)
    {R : Matrix (Fin m) (Fin m) ℂ} (hR : R.PosSemidef) :
    0 ≤ Real.log (1 + H * R * Hᴴ).det.re :=
  Real.log_nonneg (one_le_det_re_one_add_mul_conjTranspose H hR)

/-- First-order trace upper bound `log Re(det(1 + H * R * Hᴴ)) ≤ Re(tr(H * R * Hᴴ))`. -/
theorem log_det_re_one_add_mul_conjTranspose_le_trace_re (H : Matrix (Fin n) (Fin m) ℂ)
    {R : Matrix (Fin m) (Fin m) ℂ} (hR : R.PosSemidef) :
    Real.log (1 + H * R * Hᴴ).det.re ≤ ∑ i : Fin n, ((H * R * Hᴴ) i i).re := by
  have hpd : (1 + H * R * Hᴴ).realify.PosDef :=
    Matrix.posDef_realify_iff.mpr (posDef_one_add_mul_conjTranspose_of_posSemidef H hR)
  have htr_bound := Matrix.log_det_le_trace_sub_card hpd
  have htr_eq : (1 + H * R * Hᴴ).realify.trace - Fintype.card (Fin n ⊕ Fin n) =
      2 * ∑ i : Fin n, ((H * R * Hᴴ) i i).re := by
    simp only [Matrix.trace, Matrix.diag_apply, Fintype.sum_sum_type,
      Matrix.realify_apply_inl_inl, Matrix.realify_apply_inr_inr, RCLike.re_eq_complex_re,
      Matrix.add_apply, Matrix.one_apply_eq, Complex.add_re, Complex.one_re,
      Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one, Fintype.card_sum, Nat.cast_add]
    ring
  rw [log_det_re_one_add_mul_conjTranspose_eq_half_log_det_realify H hR]
  linarith

/-- **Complex log-determinant concavity**: for any channel matrix `H : Matrix (Fin n) (Fin m) ℂ`,
`R ↦ Real.log (1 + H * R * Hᴴ).det.re` is concave on the positive semidefinite cone
`{R : Matrix (Fin m) (Fin m) ℂ | R.PosSemidef}`. -/
theorem concaveOn_log_det_one_add_conjTranspose (H : Matrix (Fin n) (Fin m) ℂ) :
    ConcaveOn ℝ {R : Matrix (Fin m) (Fin m) ℂ | R.PosSemidef}
      (fun R ↦ Real.log (1 + H * R * Hᴴ).det.re) := by
  refine ⟨fun R₁ hR₁ R₂ hR₂ a b ha hb _ ↦ (hR₁.smul ha).add (hR₂.smul hb), ?_⟩
  intro R₁ hR₁ R₂ hR₂ a b ha hb hab
  have hA₁ : (1 + H * R₁ * Hᴴ).realify.PosDef :=
    Matrix.posDef_realify_iff.mpr (posDef_one_add_mul_conjTranspose_of_posSemidef H hR₁)
  have hA₂ : (1 + H * R₂ * Hᴴ).realify.PosDef :=
    Matrix.posDef_realify_iff.mpr (posDef_one_add_mul_conjTranspose_of_posSemidef H hR₂)
  have hR₁₂ : (a • R₁ + b • R₂).PosSemidef := (hR₁.smul ha).add (hR₂.smul hb)
  have hlin : (1 + H * (a • R₁ + b • R₂) * Hᴴ).realify =
      a • (1 + H * R₁ * Hᴴ).realify + b • (1 + H * R₂ * Hᴴ).realify := by
    have h1 : (1 : Matrix (Fin n) (Fin n) ℂ) =
        a • (1 : Matrix (Fin n) (Fin n) ℂ) + b • (1 : Matrix (Fin n) (Fin n) ℂ) := by
      rw [← add_smul, hab, one_smul]
    have h2 : 1 + H * (a • R₁ + b • R₂) * Hᴴ =
        a • (1 + H * R₁ * Hᴴ) + b • (1 + H * R₂ * Hᴴ) := by
      conv_lhs => rw [h1]
      simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, smul_add]
      abel
    rw [h2, Matrix.realify_add, Matrix.realify_smul, Matrix.realify_smul]
  have hconc := Matrix.log_det_convex_combination_ge hA₁ hA₂ ha hb hab
  simp only [smul_eq_mul]
  rw [log_det_re_one_add_mul_conjTranspose_eq_half_log_det_realify H hR₁,
    log_det_re_one_add_mul_conjTranspose_eq_half_log_det_realify H hR₂,
    log_det_re_one_add_mul_conjTranspose_eq_half_log_det_realify H hR₁₂, hlin]
  linarith

/-- **Diagonal power-allocation log-determinant concavity**: for any channel matrix
`H : Matrix (Fin n) (Fin m) ℂ`, `p ↦ Real.log (1 + H * diagComplex p * Hᴴ).det.re` is concave on
the nonnegative orthant `{p : Fin m → ℝ | ∀ i, 0 ≤ p i}`. -/
theorem concaveOn_log_det_one_add_diagonal (H : Matrix (Fin n) (Fin m) ℂ) :
    ConcaveOn ℝ {p : Fin m → ℝ | ∀ i, 0 ≤ p i}
      (fun p ↦ Real.log (1 + H * diagComplex p * Hᴴ).det.re) := by
  have hconc := concaveOn_log_det_one_add_conjTranspose H
  refine ⟨fun p hp q hq a b ha hb _ i ↦
    add_nonneg (mul_nonneg ha (hp i)) (mul_nonneg hb (hq i)), ?_⟩
  intro p hp q hq a b ha hb hab
  have hlin : diagComplex (a • p + b • q) = a • diagComplex p + b • diagComplex q := by
    rw [diagComplex_add, diagComplex_smul, diagComplex_smul]
  dsimp only
  rw [hlin]
  exact hconc.2 (posSemidef_diagComplex hp) (posSemidef_diagComplex hq) ha hb hab

/-- **Coordinatewise monotonicity of log-determinant in transmit powers**: if `0 ≤ p ≤ q`, then
`Real.log (1 + H * diagComplex p * Hᴴ).det.re ≤ Real.log (1 + H * diagComplex q * Hᴴ).det.re`. -/
theorem log_det_one_add_diagonal_mono (H : Matrix (Fin n) (Fin m) ℂ) {p q : Fin m → ℝ}
    (hp : ∀ i, 0 ≤ p i) (hpq : p ≤ q) :
    Real.log (1 + H * diagComplex p * Hᴴ).det.re ≤
      Real.log (1 + H * diagComplex q * Hᴴ).det.re := by
  have hdiff : ∀ i, 0 ≤ (q - p) i := fun i ↦ sub_nonneg.mpr (hpq i)
  have hA : (1 + H * diagComplex p * Hᴴ).PosSemidef :=
    (posDef_one_add_mul_conjTranspose_of_posSemidef H (posSemidef_diagComplex hp)).posSemidef
  have hB : (H * diagComplex (q - p) * Hᴴ).PosSemidef :=
    (posSemidef_diagComplex hdiff).mul_mul_conjTranspose_same H
  have hdecomp : 1 + H * diagComplex q * Hᴴ =
      (1 + H * diagComplex p * Hᴴ) + H * diagComplex (q - p) * Hᴴ := by
    have hq : diagComplex q = diagComplex p + diagComplex (q - p) := by
      rw [← diagComplex_add, add_sub_cancel]
    rw [hq, Matrix.mul_add, Matrix.add_mul, add_assoc]
  have hdet_le : (1 + H * diagComplex p * Hᴴ).det ≤ (1 + H * diagComplex q * Hᴴ).det := by
    rw [hdecomp]
    exact hA.det_le_det_add hB
  exact Real.log_le_log (det_re_pos_one_add_mul_conjTranspose H (posSemidef_diagComplex hp))
    (Complex.le_def.mp hdet_le).1

end ComplexLogDetConcavity

/-! ### 4. Canonical i.i.d. Rayleigh Fading MIMO Measure & Unitary Invariance -/

section RayleighMimoMeasure

variable {n m : ℕ}

private theorem MeasurePreserving.integral_comp' {α β : Type*} [MeasurableSpace α]
    [MeasurableSpace β] {μ : Measure α} {ν : Measure β} {f : α → β}
    (hf : MeasurePreserving f μ ν) {g : β → ℝ} (hg : AEStronglyMeasurable g ν) :
    (∫ x, g (f x) ∂μ) = ∫ y, g y ∂ν := by
  have hg' : AEStronglyMeasurable g (μ.map f) := hf.map_eq.symm ▸ hg
  rw [← hf.map_eq, integral_map hf.measurable.aemeasurable hg']

private theorem MeasurePreserving.integrable_comp_of_integrable {α β : Type*}
    [MeasurableSpace α] [MeasurableSpace β] {μ : Measure α} {ν : Measure β} {f : α → β}
    (hf : MeasurePreserving f μ ν) {g : β → ℝ} (hg : Integrable g ν) :
    Integrable (g ∘ f) μ :=
  memLp_one_iff_integrable.mp ((memLp_one_iff_integrable.mpr hg).comp_measurePreserving hf)

/-- The standard proper complex Gaussian row law $\mathcal{CN}(0, I_m)$ on `Fin m → ℂ`. -/
def rayleighRowMeasure (m : ℕ) : Measure (Fin m → ℂ) :=
  TauCeti.Probability.properComplexGaussianMeasure 0 (1 : Matrix (Fin m) (Fin m) ℂ)

theorem rayleighRowMeasure_def (m : ℕ) :
    rayleighRowMeasure m =
      TauCeti.Probability.properComplexGaussianMeasure 0 (1 : Matrix (Fin m) (Fin m) ℂ) := by rfl

instance isProbabilityMeasure_rayleighRowMeasure (m : ℕ) :
    IsProbabilityMeasure (rayleighRowMeasure m) := by
  rw [rayleighRowMeasure_def]
  infer_instance

/-- The canonical i.i.d. Rayleigh fading $n \times m$ MIMO channel law on
`Matrix (Fin n) (Fin m) ℂ`, defined as the product of `n` independent standard proper complex
Gaussian row measures `rayleighRowMeasure m`. -/
def rayleighMimoMeasure (n m : ℕ) : Measure (Matrix (Fin n) (Fin m) ℂ) :=
  Measure.pi fun _ : Fin n ↦ rayleighRowMeasure m

theorem rayleighMimoMeasure_def (n m : ℕ) :
    rayleighMimoMeasure n m = Measure.pi fun _ : Fin n ↦ rayleighRowMeasure m := by rfl

instance isProbabilityMeasure_rayleighMimoMeasure (n m : ℕ) :
    IsProbabilityMeasure (rayleighMimoMeasure n m) :=
  Measure.pi.instIsProbabilityMeasure fun _ : Fin n ↦ rayleighRowMeasure m

/-- Right multiplication of a row vector by a unitary matrix `U` (`z ↦ Uᵀ *ᵥ z`) preserves
`rayleighRowMeasure m`. -/
theorem measurePreserving_mulVec_transpose_rayleighRowMeasure {U : Matrix (Fin m) (Fin m) ℂ}
    (hU : U ∈ Matrix.unitaryGroup (Fin m) ℂ) :
    MeasurePreserving (fun z : Fin m → ℂ ↦ Uᵀ *ᵥ z) (rayleighRowMeasure m)
      (rayleighRowMeasure m) := by
  refine ⟨by fun_prop, ?_⟩
  have hcov : Uᵀ * (1 : Matrix (Fin m) (Fin m) ℂ) * (Uᵀ)ᴴ = 1 := by
    have hstar : Uᴴ * U = 1 := by
      simpa only [Matrix.star_eq_conjTranspose] using (Unitary.mem_iff.mp hU).1
    calc Uᵀ * 1 * (Uᵀ)ᴴ = Uᵀ * (Uᵀ)ᴴ := by rw [Matrix.mul_one]
      _ = (Uᴴ * U)ᵀ := by ext i j; simp [Matrix.mul_apply, mul_comm]
      _ = 1 := by rw [hstar, Matrix.transpose_one]
  have hmap := TauCeti.Probability.map_affine_properComplexGaussianMeasure
    (0 : Fin m → ℂ) Matrix.PosSemidef.one Uᵀ 0
  simpa only [rayleighRowMeasure_def, Matrix.mulVec_zero, add_zero, hcov] using hmap

/-- **Right unitary invariance of the i.i.d. Rayleigh fading MIMO channel measure**: for any
unitary matrix `U ∈ Matrix.unitaryGroup (Fin m) ℂ`, the map `H ↦ H * U` is measure-preserving on
`rayleighMimoMeasure n m`. -/
theorem measurePreserving_mul_unitary_rayleighMimoMeasure {U : Matrix (Fin m) (Fin m) ℂ}
    (hU : U ∈ Matrix.unitaryGroup (Fin m) ℂ) :
    MeasurePreserving (fun H : Matrix (Fin n) (Fin m) ℂ ↦ H * U) (rayleighMimoMeasure n m)
      (rayleighMimoMeasure n m) := by
  have hfun : (fun H : Matrix (Fin n) (Fin m) ℂ ↦ H * U) =
      Pi.map fun _ : Fin n ↦ fun z : Fin m → ℂ ↦ Uᵀ *ᵥ z := by
    ext H i j
    simp [Pi.map, Matrix.mul_apply, Matrix.mulVec, dotProduct, mul_comm]
  rw [hfun, rayleighMimoMeasure_def]
  exact measurePreserving_pi _ _ fun _ ↦
    measurePreserving_mulVec_transpose_rayleighRowMeasure hU

@[simp]
theorem map_mul_unitary_rayleighMimoMeasure {U : Matrix (Fin m) (Fin m) ℂ}
    (hU : U ∈ Matrix.unitaryGroup (Fin m) ℂ) :
    (rayleighMimoMeasure n m).map (fun H : Matrix (Fin n) (Fin m) ℂ ↦ H * U) =
      rayleighMimoMeasure n m :=
  (measurePreserving_mul_unitary_rayleighMimoMeasure hU).map_eq

/-- Coordinate permutation of a row vector preserves `rayleighRowMeasure m`. -/
theorem measurePreserving_comp_perm_rayleighRowMeasure (σ : Equiv.Perm (Fin m)) :
    MeasurePreserving (fun z : Fin m → ℂ ↦ z ∘ σ) (rayleighRowMeasure m)
      (rayleighRowMeasure m) := by
  refine ⟨Measurable.of_eval fun k ↦ measurable_pi_apply (σ k), ?_⟩
  have hsub : (1 : Matrix (Fin m) (Fin m) ℂ).submatrix σ σ = 1 := by
    ext i j
    simp [Matrix.one_apply, σ.injective.eq_iff]
  have hmap := TauCeti.Probability.map_comp_properComplexGaussianMeasure
    (0 : Fin m → ℂ) Matrix.PosSemidef.one σ
  simpa only [rayleighRowMeasure_def, Pi.zero_comp, hsub] using hmap

/-- Column permutation `H ↦ H.submatrix id σ` preserves `rayleighMimoMeasure n m`. -/
theorem measurePreserving_submatrix_perm_rayleighMimoMeasure (σ : Equiv.Perm (Fin m)) :
    MeasurePreserving (fun H : Matrix (Fin n) (Fin m) ℂ ↦ H.submatrix id σ)
      (rayleighMimoMeasure n m) (rayleighMimoMeasure n m) := by
  have hfun : (fun H : Matrix (Fin n) (Fin m) ℂ ↦ H.submatrix id σ) =
      Pi.map fun _ : Fin n ↦ fun z : Fin m → ℂ ↦ z ∘ σ := by rfl
  rw [hfun, rayleighMimoMeasure_def]
  exact measurePreserving_pi _ _ fun _ ↦ measurePreserving_comp_perm_rayleighRowMeasure σ

/-- The ergodic MIMO rate functional
`C(R) = E_H[ln det(I_n + H R Hᴴ)]` under the i.i.d. Rayleigh fading MIMO channel law. -/
def ergodicMimoRate (n m : ℕ) (R : Matrix (Fin m) (Fin m) ℂ) : ℝ :=
  ∫ H, Real.log (1 + H * R * Hᴴ).det.re ∂(rayleighMimoMeasure n m)

theorem ergodicMimoRate_def (n m : ℕ) (R : Matrix (Fin m) (Fin m) ℂ) :
    ergodicMimoRate n m R =
      ∫ H, Real.log (1 + H * R * Hᴴ).det.re ∂(rayleighMimoMeasure n m) := by rfl

/-- The diagonal-covariance ergodic MIMO rate functional
`C_diag(p) = E_H[ln det(I_n + H D(p) Hᴴ)]` for transmit power vector `p : Fin m → ℝ`. -/
def ergodicMimoDiagRate (n m : ℕ) (p : Fin m → ℝ) : ℝ :=
  ergodicMimoRate n m (diagComplex p)

theorem ergodicMimoDiagRate_def (n m : ℕ) (p : Fin m → ℝ) :
    ergodicMimoDiagRate n m p = ergodicMimoRate n m (diagComplex p) := by rfl

private theorem integrable_row_quadratic_rayleighRowMeasure (R : Matrix (Fin m) (Fin m) ℂ) :
    Integrable (fun z : Fin m → ℂ ↦ ∑ j : Fin m, ∑ k : Fin m, (z j * R j k * star (z k)).re)
      (rayleighRowMeasure m) := by
  refine integrable_finsetSum _ fun j _ ↦ integrable_finsetSum _ fun k _ ↦ ?_
  have hprod : Integrable (fun z : Fin m → ℂ ↦ z j * star (z k)) (rayleighRowMeasure m) := by
    simpa [rayleighRowMeasure_def] using
      TauCeti.Probability.integrable_mul_conj_sub_properComplexGaussianMeasure
        (0 : Fin m → ℂ) (1 : Matrix (Fin m) (Fin m) ℂ) j k
  have hmul : Integrable (fun z : Fin m → ℂ ↦ R j k * (z j * star (z k)))
      (rayleighRowMeasure m) := hprod.const_mul (R j k)
  have heq : (fun z : Fin m → ℂ ↦ (z j * R j k * star (z k)).re) =
      fun z : Fin m → ℂ ↦ (R j k * (z j * star (z k))).re := by
    funext z; ring_nf
  rw [heq]
  exact hmul.re

private theorem integrable_trace_quad_rayleighMimoMeasure (R : Matrix (Fin m) (Fin m) ℂ) :
    Integrable (fun H : Matrix (Fin n) (Fin m) ℂ ↦ ∑ i : Fin n, ((H * R * Hᴴ) i i).re)
      (rayleighMimoMeasure n m) := by
  refine integrable_finsetSum _ fun i _ ↦ ?_
  have hmp : MeasurePreserving (Function.eval i) (rayleighMimoMeasure n m)
      (rayleighRowMeasure m) := by
    rw [rayleighMimoMeasure_def]
    exact MeasureTheory.measurePreserving_eval (fun _ : Fin n ↦ rayleighRowMeasure m) i
  have hrow := hmp.integrable_comp_of_integrable
    (integrable_row_quadratic_rayleighRowMeasure R)
  refine hrow.congr (Filter.Eventually.of_forall fun (H : Matrix (Fin n) (Fin m) ℂ) ↦ ?_)
  change (∑ j : Fin m, ∑ k : Fin m, (H i j * R j k * star (H i k)).re) = ((H * R * Hᴴ) i i).re
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Complex.re_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Finset.sum_mul, Complex.re_sum]

private theorem continuous_log_det_re_one_add (R : Matrix (Fin m) (Fin m) ℂ)
    (hR : R.PosSemidef) :
    Continuous (fun H : Matrix (Fin n) (Fin m) ℂ ↦ Real.log (1 + H * R * Hᴴ).det.re) := by
  have hinner : Continuous (fun H : Matrix (Fin n) (Fin m) ℂ ↦ (1 + H * R * Hᴴ).det.re) :=
    Complex.continuous_re.comp
      ((continuous_const.add ((continuous_id.matrix_mul continuous_const).matrix_mul
        continuous_id.matrix_conjTranspose)).matrix_det)
  exact hinner.log fun H ↦ (det_re_pos_one_add_mul_conjTranspose H hR).ne'

/-- **Bochner integrability of the MIMO log-determinant rate**: for any positive semidefinite
transmit covariance `R`, `H ↦ Real.log (1 + H * R * Hᴴ).det.re` is integrable under
`rayleighMimoMeasure n m`. -/
theorem integrable_log_det_rayleighMimoMeasure {R : Matrix (Fin m) (Fin m) ℂ}
    (hR : R.PosSemidef) :
    Integrable (fun H : Matrix (Fin n) (Fin m) ℂ ↦ Real.log (1 + H * R * Hᴴ).det.re)
      (rayleighMimoMeasure n m) := by
  refine (integrable_trace_quad_rayleighMimoMeasure (n := n) R).mono'
    (continuous_log_det_re_one_add R hR).aestronglyMeasurable (ae_of_all _ fun H ↦ ?_)
  rw [Real.norm_of_nonneg (log_det_re_nonneg_one_add_mul_conjTranspose H hR)]
  exact log_det_re_one_add_mul_conjTranspose_le_trace_re H hR

theorem integrable_log_det_diagComplex_rayleighMimoMeasure {p : Fin m → ℝ}
    (hp : ∀ i, 0 ≤ p i) :
    Integrable (fun H : Matrix (Fin n) (Fin m) ℂ ↦ Real.log (1 + H * diagComplex p * Hᴴ).det.re)
      (rayleighMimoMeasure n m) :=
  integrable_log_det_rayleighMimoMeasure (posSemidef_diagComplex hp)

/-- **Eigenvalue reduction of the ergodic MIMO rate** (Appendix E equations (64)–(65)): for any
positive semidefinite covariance `R`, `ergodicMimoRate n m R` equals the diagonal ergodic rate at
the eigenvalue vector `hR.isHermitian.eigenvalues`. -/
theorem ergodicMimoRate_eq_ergodicMimoDiagRate_eigenvalues {R : Matrix (Fin m) (Fin m) ℂ}
    (hR : R.PosSemidef) :
    ergodicMimoRate n m R = ergodicMimoDiagRate n m hR.isHermitian.eigenvalues := by
  let U := hR.isHermitian.eigenvectorUnitary
  let D := diagComplex hR.isHermitian.eigenvalues
  have hU : (U : Matrix (Fin m) (Fin m) ℂ) ∈ Matrix.unitaryGroup (Fin m) ℂ := U.2
  have hspec : R = (U : Matrix (Fin m) (Fin m) ℂ) * D * (U : Matrix (Fin m) (Fin m) ℂ)ᴴ := by
    have hst := hR.isHermitian.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at hst
    exact hst.trans (by congr 2; rw [show D = diagComplex hR.isHermitian.eigenvalues from rfl,
      diagComplex_def]; rfl)
  have hmp := measurePreserving_mul_unitary_rayleighMimoMeasure (n := n) hU
  have hD : D.PosSemidef := posSemidef_diagComplex hR.eigenvalues_nonneg
  have hrew : ergodicMimoRate n m R =
      ∫ H, (fun H' : Matrix (Fin n) (Fin m) ℂ ↦
        Real.log (1 + H' * D * H'ᴴ).det.re) (H * (U : Matrix (Fin m) (Fin m) ℂ))
        ∂(rayleighMimoMeasure n m) := by
    rw [ergodicMimoRate_def]
    refine integral_congr_ae (ae_of_all _ fun H ↦ ?_)
    have hmul : H * R * Hᴴ =
        (H * (U : Matrix (Fin m) (Fin m) ℂ)) * D * (H * (U : Matrix (Fin m) (Fin m) ℂ))ᴴ := by
      conv_lhs => rw [hspec]
      rw [Matrix.conjTranspose_mul]
      simp only [Matrix.mul_assoc]
    exact congrArg (fun M : Matrix (Fin n) (Fin n) ℂ ↦ Real.log (1 + M).det.re) hmul
  rw [hrew, ergodicMimoDiagRate_def, ergodicMimoRate_def]
  exact MeasurePreserving.integral_comp' hmp
    (continuous_log_det_re_one_add D hD).aestronglyMeasurable

/-- **Permutation invariance (symmetry) of the diagonal ergodic MIMO rate**:
`ergodicMimoDiagRate n m (p ∘ σ) = ergodicMimoDiagRate n m p` for every permutation `σ`. -/
theorem ergodicMimoDiagRate_comp_perm (p : Fin m → ℝ) (σ : Equiv.Perm (Fin m)) :
    ergodicMimoDiagRate n m (p ∘ σ) = ergodicMimoDiagRate n m p := by
  have hmp := measurePreserving_submatrix_perm_rayleighMimoMeasure (n := n) σ.symm
  have hmeas : Measurable (fun H : Matrix (Fin n) (Fin m) ℂ ↦
      Real.log (1 + H * diagComplex p * Hᴴ).det.re) := by
    refine Real.measurable_log.comp (Complex.continuous_re.measurable.comp ?_)
    exact (continuous_const.add ((continuous_id.matrix_mul continuous_const).matrix_mul
      continuous_id.matrix_conjTranspose)).matrix_det.measurable
  have hrew : ergodicMimoDiagRate n m (p ∘ σ) =
      ∫ H, (fun H' : Matrix (Fin n) (Fin m) ℂ ↦
        Real.log (1 + H' * diagComplex p * H'ᴴ).det.re) (H.submatrix id σ.symm)
        ∂(rayleighMimoMeasure n m) := by
    rw [ergodicMimoDiagRate_def, ergodicMimoRate_def]
    refine integral_congr_ae (ae_of_all _ fun H ↦ ?_)
    have hmul : H * diagComplex (p ∘ σ) * Hᴴ =
        H.submatrix id σ.symm * diagComplex p * (H.submatrix id σ.symm)ᴴ := by
      ext i j
      simp only [Matrix.mul_apply, diagComplex_def, Matrix.diagonal_apply, Matrix.submatrix_apply,
        id_eq, Matrix.conjTranspose_apply, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
        ↓reduceIte, Function.comp_apply]
      rw [← Equiv.sum_comp σ.symm]
      simp
    exact congrArg (fun M : Matrix (Fin n) (Fin n) ℂ ↦ Real.log (1 + M).det.re) hmul
  rw [hrew, ergodicMimoDiagRate_def, ergodicMimoRate_def]
  exact MeasurePreserving.integral_comp' hmp hmeas.aestronglyMeasurable

/-- **Concavity of the diagonal ergodic MIMO rate** on `{p : Fin m → ℝ | ∀ i, 0 ≤ p i}`. -/
theorem concaveOn_ergodicMimoDiagRate (n m : ℕ) :
    ConcaveOn ℝ {p : Fin m → ℝ | ∀ i, 0 ≤ p i} (ergodicMimoDiagRate n m) := by
  refine ⟨fun p hp q hq a b ha hb _ i ↦
    add_nonneg (mul_nonneg ha (hp i)) (mul_nonneg hb (hq i)), ?_⟩
  intro p hp q hq a b ha hb hab
  have hint_p := integrable_log_det_diagComplex_rayleighMimoMeasure (n := n) hp
  have hint_q := integrable_log_det_diagComplex_rayleighMimoMeasure (n := n) hq
  have hint_pq := integrable_log_det_diagComplex_rayleighMimoMeasure (n := n)
    (p := a • p + b • q) (fun i ↦ add_nonneg (mul_nonneg ha (hp i)) (mul_nonneg hb (hq i)))
  simp only [ergodicMimoDiagRate_def, ergodicMimoRate_def, smul_eq_mul]
  rw [← integral_const_mul, ← integral_const_mul,
    ← integral_add (hint_p.const_mul a) (hint_q.const_mul b)]
  refine integral_mono ((hint_p.const_mul a).add (hint_q.const_mul b)) hint_pq fun H ↦ ?_
  exact (concaveOn_log_det_one_add_diagonal H).2 hp hq ha hb hab

/-- **Coordinatewise monotonicity of the diagonal ergodic MIMO rate** on nonnegative powers. -/
theorem ergodicMimoDiagRate_mono {p q : Fin m → ℝ} (hp : ∀ i, 0 ≤ p i) (hpq : p ≤ q) :
    ergodicMimoDiagRate n m p ≤ ergodicMimoDiagRate n m q := by
  have hq : ∀ i, 0 ≤ q i := fun i ↦ (hp i).trans (hpq i)
  refine integral_mono (integrable_log_det_diagComplex_rayleighMimoMeasure hp)
    (integrable_log_det_diagComplex_rayleighMimoMeasure hq) fun H ↦ ?_
  exact log_det_one_add_diagonal_mono H hp hpq

/-- **Schur-concavity of the diagonal ergodic MIMO rate** on `{p : Fin m → ℝ | ∀ i, 0 ≤ p i}`,
proved via canonical `ConcaveOn.isSchurConcaveOn_of_isPermInvariantOn`. -/
theorem isSchurConcaveOn_ergodicMimoDiagRate (n m : ℕ) :
    TauCeti.IsSchurConcaveOn {p : Fin m → ℝ | ∀ i, 0 ≤ p i} (ergodicMimoDiagRate n m) :=
  (concaveOn_ergodicMimoDiagRate n m).isSchurConcaveOn_of_isPermInvariantOn
    TauCeti.isSymmetricSet_nonneg
    (TauCeti.isPermInvariantOn_iff.mpr fun p _ σ ↦ ergodicMimoDiagRate_comp_perm p σ)

/-- **Optimality of diagonal transmit covariance for i.i.d. Rayleigh fading MIMO** (Appendix E
equation (66)): for any positive semidefinite transmit
covariance `R`, replacing `R` by the diagonal matrix of its diagonal entries `diagVec R` does not
decrease the ergodic MIMO rate. -/
theorem ergodicMimoRate_le_ergodicMimoDiagRate_diagVec {R : Matrix (Fin m) (Fin m) ℂ}
    (hR : R.PosSemidef) :
    ergodicMimoRate n m R ≤ ergodicMimoDiagRate n m (diagVec R) := by
  rw [ergodicMimoRate_eq_ergodicMimoDiagRate_eigenvalues hR]
  exact TauCeti.isSchurConcaveOn_iff.mp (isSchurConcaveOn_ergodicMimoDiagRate n m)
    (fun i ↦ diagVec_nonneg_of_posSemidef hR i)
    (fun i ↦ eigVec_nonneg_of_posSemidef hR i)
    (majorizedBy_diagVec_eigVec hR.isHermitian)

end RayleighMimoMeasure

end Papers.arxiv_2305_01106
