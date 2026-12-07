module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Olivier Leblanc, Mathias Hofer, Siddharth
   Sivankutty, Hervé Rigneault, Laurent Jacques, "Interferometric lensless imaging: rank-one
   projections of image frequencies with speckle illuminations", arXiv:2306.12698 (v3),
   https://arxiv.org/abs/2306.12698v3, DOI: https://doi.org/10.1109/TCI.2024.3359178. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2306_12698.DiscretizationAndBPDN
public import Papers.arxiv_2306_12698.SROPConcentrationAndRIP
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Data.Nat.Prime.Infinite
import Mathlib.Data.ZMod.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod

/-!
# 2-D Fourier Discretization Bridge, Paley–Wiener Analysis, and Visibility RIP Witnesses

This module formalizes the continuous-to-discrete 2-D Fourier bridge, conjugate symmetry of the
shaped discrete interferometric matrix, geometric on-grid distinct visibilities on $\mathbb{R}^2$,
the 2-D Paley–Wiener analysis of bounded-FOV bandlimitedness, and concrete 2-D visibility
$\mathrm{RIP}_{\ell_2/\ell_2}$ witnesses under standard Lean axioms:

1. **1-D/2-D DFT conjugate symmetry, Hermitian shaping, and zero-mean DC equivalence**:
   modular negation indices `dftConjIdx1D` and `dftConjIdx2D`, entrywise and real-image DFT
   conjugate symmetry (`star_dftMatrix1D_eq`, `star_dftMatrix2D_eq`,
   `star_dftMatrix2D_mulVec_ofReal`), conjugate-symmetric visibility maps `IsConjSymmVisMap`,
   Hermitian structure of `shapingOp` and `discreteInterferoMatrix`
   (`isHermitian_shapingOp_dftMatrix2D`, `isHermitian_discreteInterferoMatrix_dftMatrix2D`), and
   the DC zero-mean equivalence `dftMatrix2D_mulVec_dc_eq_zero_iff`.
2. **Geometric on-grid distinct visibilities on `Plane2D`**:
   centered signed grid coordinates `gridSignedCoord`, 2-D frequency grid points `freqGridPoint`,
   geometric visibility hypothesis `HasOnGridDistinctVisibilities` with canonical grid index map
   `visGridIndex`, and automatic derivation of `HasDistinctOnGridVisibilities` and
   `IsConjSymmVisMap` for all $N_1 > 0$.
3. **2-D Paley–Wiener analysis and finite-FOV trigonometric interpolation bridge**:
   2-D Paley–Wiener vanishing `realFourierTransform2D_eq_zero_of_isBoundedFOV_of_isBandlimitedImage`
   and genuine-carrier tent-window counterexample `exists_boundedFOV_pos_not_isBandlimitedImage`;
   finite-FOV trigonometric polynomial interpolant `trigPoly2D` / `trigInterp2D`, exact grid-point
   interpolation `trigInterp2D_spatialGridPoint`, continuous-to-discrete interferometric matrix
   equivalence `interferometricMatrix_trigInterp2D_eq_discreteInterferoMatrix`, and zero-mean
   Frobenius-to-$\ell_2$ norm equivalence
   `inv_sq_shannonScale_mul_frobNorm_sq_interferometricMatrix_trigInterp2D`.
4. **Unified 2-D `HasVisibilityRIP` criterion and concrete witnesses**:
   Parseval and Cauchy–Schwarz visibility RIP criterion
   `hasVisibilityRIP_dftMatrix2D_of_compl_card`, planar 3-core MCF witness `planarThreeCorePos`
   (`Q = 3`, `N₁ = 3`, `K₀ = 2`, `δ = 1/2`), and arbitrary-sparsity prime-field quadratic
   visibility witnesses `exists_conjSymm_hasVisibilityRIP_dftMatrix2D`.

## Main declarations

- `Papers.arxiv_2306_12698.dftConjIdx1D`, `Papers.arxiv_2306_12698.dftConjIdx2D`,
  `Papers.arxiv_2306_12698.star_dftMatrix1D_eq`, `Papers.arxiv_2306_12698.star_dftMatrix2D_eq`,
  `Papers.arxiv_2306_12698.star_dftMatrix2D_mulVec_ofReal`,
  `Papers.arxiv_2306_12698.IsConjSymmVisMap`,
  `Papers.arxiv_2306_12698.isHermitian_shapingOp_dftMatrix2D`,
  `Papers.arxiv_2306_12698.dftMatrix2D_mulVec_dc_eq_zero_iff`.
- `Papers.arxiv_2306_12698.gridSignedCoord`, `Papers.arxiv_2306_12698.freqGridPoint`,
  `Papers.arxiv_2306_12698.HasOnGridDistinctVisibilities`,
  `Papers.arxiv_2306_12698.visGridIndex`,
  `Papers.arxiv_2306_12698.HasOnGridDistinctVisibilities.hasDistinctOnGridVisibilities`,
  `Papers.arxiv_2306_12698.HasOnGridDistinctVisibilities.isConjSymmVisMap`.
- `Papers.arxiv_2306_12698.realFourierTransform2D_eq_zero_of_isBoundedFOV_of_isBandlimitedImage`,
  `Papers.arxiv_2306_12698.exists_boundedFOV_pos_not_isBandlimitedImage`,
  `Papers.arxiv_2306_12698.spatialGridPoint`, `Papers.arxiv_2306_12698.fovOpenIndicator`,
  `Papers.arxiv_2306_12698.trigPoly2D`, `Papers.arxiv_2306_12698.trigInterp2D`,
  `Papers.arxiv_2306_12698.trigInterp2D_spatialGridPoint`,
  `Papers.arxiv_2306_12698.interferometricMatrix_trigInterp2D_eq_discreteInterferoMatrix`,
  `Papers.arxiv_2306_12698.inv_sq_shannonScale_mul_frobNorm_sq_interferometricMatrix_trigInterp2D`
- `Papers.arxiv_2306_12698.hasVisibilityRIP_dftMatrix2D_of_compl_card`,
  `Papers.arxiv_2306_12698.planarThreeCorePos`,
  `Papers.arxiv_2306_12698.hasOnGridDistinctVisibilities_planarThreeCorePos`,
  `Papers.arxiv_2306_12698.hasVisibilityRIP_planarThreeCorePos`,
  `Papers.arxiv_2306_12698.exists_conjSymm_hasVisibilityRIP_dftMatrix2D`.

## Source correspondence

Corresponds to `paper.tex` (`arXiv:2306.12698v3`):
- Section IV-A: Assumptions A.1–A.3, spatial and frequency grids
  $\mathcal{G}_N$ and $\hat{\mathcal{G}}_N$ (`paper.tex:595-602`), continuous-to-discrete
  interferometric equivalence Eq. (19), and zero-mean
  Frobenius-to-$\ell_2$ equivalence Eq. (20).
- Section IV-A and IV-B: existence of
  conjugate-symmetric 2-D DFT visibility sets satisfying $\mathrm{RIP}_{\ell_2/\ell_2}$.

## Formalization Notes

- At `paper.tex:580-591, 753, 1105`, imposing literal compact support
  $\mathrm{supp}(f^\circ) \subseteq \mathcal{D}_L$ simultaneously with strict bandlimitedness
  $\mathcal{F}[f^\circ](\boldsymbol{\chi}) = 0$ for $\|\boldsymbol{\chi}\|_\infty \ge N_1 / (2L)$
  forces $\mathcal{F}[f^\circ] \equiv 0$ by analytic continuation
  (`realFourierTransform2D_eq_zero_of_isBoundedFOV_of_isBandlimitedImage`, with continuous tent
  window counterexample `exists_boundedFOV_pos_not_isBandlimitedImage`). Modeling $f^\circ$ as the
  finite-FOV truncated trigonometric polynomial `trigInterp2D` (for odd $N_1$, avoiding the
  even-$N_1$ frontier grid point $-L/2$ where $w = 0$ and ensuring every grid frequency has a
  conjugate partner inside $\hat{\mathcal{G}}_N$) satisfies `IsBoundedFOV`, exact grid
  interpolation `trigInterp2D_spatialGridPoint`, and both continuous-to-discrete identities
  Eq. (19) and Eq. (20) non-vacuously; all discrete RIP and recovery theorems hold for all
  $N_1 > 0$.
-/

public section

namespace Papers.arxiv_2306_12698

open PaperLib MeasureTheory Complex Matrix Filter Set
open scoped BigOperators InnerProductSpace Topology

/-! ### 1. 1-D/2-D DFT Conjugate Symmetry, Hermitian `shapingOp`, and Zero-Mean DC Equivalence -/

section DFTConjugateSymmetry
/-- Modular negation index $k \mapsto (-k) \bmod N_1$ on `Fin N₁`. -/
def dftConjIdx1D (N₁ : ℕ) (k : Fin N₁) : Fin N₁ :=
  if h : k.1 = 0 then k else ⟨N₁ - k.1, by omega⟩
lemma dftConjIdx1D_def (N₁ : ℕ) (k : Fin N₁) :
    dftConjIdx1D N₁ k = if h : k.1 = 0 then k else ⟨N₁ - k.1, by omega⟩ := by rfl
@[simp] lemma dftConjIdx1D_zero {N₁ : ℕ} (hN₁ : 0 < N₁) :
    dftConjIdx1D N₁ ⟨0, hN₁⟩ = ⟨0, hN₁⟩ := by simp [dftConjIdx1D_def]

/-- Modular negation on `Fin N₁` is an involution. -/
theorem dftConjIdx1D_involutive (N₁ : ℕ) : Function.Involutive (dftConjIdx1D N₁) := by
  intro k; by_cases hk : k.1 = 0
  · simp [dftConjIdx1D_def, hk]
  · have hsub : N₁ - k.1 ≠ 0 := by omega
    simp only [dftConjIdx1D_def, hk, ↓reduceDIte, hsub]
    ext; dsimp only; have := k.2; omega

@[simp] lemma dftConjIdx1D_dftConjIdx1D (N₁ : ℕ) (k : Fin N₁) :
    dftConjIdx1D N₁ (dftConjIdx1D N₁ k) = k := dftConjIdx1D_involutive N₁ k

/-- Entrywise complex conjugation of `dftMatrix1D` corresponds to `dftConjIdx1D` on frequencies. -/
theorem star_dftMatrix1D_eq (N₁ : ℕ) (k l : Fin N₁) :
    star (dftMatrix1D N₁ k l) = dftMatrix1D N₁ (dftConjIdx1D N₁ k) l := by
  rw [dftMatrix1D_apply, dftMatrix1D_apply, star_mul']
  have hsqrt : star ((Real.sqrt N₁ : ℂ)⁻¹) = (Real.sqrt N₁ : ℂ)⁻¹ := by
    rw [star_inv₀, Complex.star_def, Complex.conj_ofReal]
  rw [hsqrt]; congr 1
  have hstar_exp :
      star (Complex.exp (-Complex.I * (2 * Real.pi * (k.1 : ℝ) * (l.1 : ℝ) / (N₁ : ℝ)))) =
        Complex.exp (Complex.I * (2 * Real.pi * (k.1 : ℝ) * (l.1 : ℝ) / (N₁ : ℝ))) := by
    rw [Complex.star_def, ← Complex.exp_conj]; congr 1
    rw [show -Complex.I * (2 * Real.pi * (k.1 : ℝ) * (l.1 : ℝ) / (N₁ : ℝ)) =
      -Complex.I * ((2 * Real.pi * (k.1 : ℝ) * (l.1 : ℝ) / (N₁ : ℝ) : ℝ) : ℂ) by push_cast; ring]
    rw [map_mul, map_neg, Complex.conj_I, Complex.conj_ofReal, neg_neg]; push_cast; ring
  rw [hstar_exp]; by_cases hk : k.1 = 0
  · simp [dftConjIdx1D_def, hk]
  · have hN₁_ne : (N₁ : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hidx : (dftConjIdx1D N₁ k).1 = N₁ - k.1 := by simp [dftConjIdx1D_def, hk]
    rw [hidx, Nat.cast_sub k.2.le]
    have harg : -Complex.I *
          (2 * Real.pi * (((N₁ : ℝ) - (k.1 : ℝ) : ℝ) : ℂ) * (l.1 : ℝ) / (N₁ : ℝ)) =
        Complex.I * (2 * Real.pi * (k.1 : ℝ) * (l.1 : ℝ) / (N₁ : ℝ)) +
          ((-(l.1 : ℤ) : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
      push_cast; field_simp [hN₁_ne]; ring
    rw [harg, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

/-- Coordinatewise 2-D modular negation index on `Fin N₁ × Fin N₁`. -/
def dftConjIdx2D (N₁ : ℕ) (p : Fin N₁ × Fin N₁) : Fin N₁ × Fin N₁ :=
  (dftConjIdx1D N₁ p.1, dftConjIdx1D N₁ p.2)
lemma dftConjIdx2D_def (N₁ : ℕ) (p : Fin N₁ × Fin N₁) :
    dftConjIdx2D N₁ p = (dftConjIdx1D N₁ p.1, dftConjIdx1D N₁ p.2) := by rfl
@[simp] lemma dftConjIdx2D_dc {N₁ : ℕ} (hN₁ : 0 < N₁) :
    dftConjIdx2D N₁ (⟨0, hN₁⟩, ⟨0, hN₁⟩) = (⟨0, hN₁⟩, ⟨0, hN₁⟩) := by simp [dftConjIdx2D_def]

/-- Coordinatewise 2-D modular negation is an involution. -/
theorem dftConjIdx2D_involutive (N₁ : ℕ) : Function.Involutive (dftConjIdx2D N₁) := by
  intro ⟨p₁, p₂⟩; simp [dftConjIdx2D_def]
@[simp] lemma dftConjIdx2D_dftConjIdx2D (N₁ : ℕ) (p : Fin N₁ × Fin N₁) :
    dftConjIdx2D N₁ (dftConjIdx2D N₁ p) = p := dftConjIdx2D_involutive N₁ p

/-- Entrywise complex conjugation of `dftMatrix2D` corresponds to `dftConjIdx2D` on frequencies. -/
theorem star_dftMatrix2D_eq (N₁ : ℕ) (p q : Fin N₁ × Fin N₁) :
    star (dftMatrix2D N₁ p q) = dftMatrix2D N₁ (dftConjIdx2D N₁ p) q := by
  rw [dftMatrix2D_apply, dftMatrix2D_apply, dftConjIdx2D_def, star_mul',
    star_dftMatrix1D_eq, star_dftMatrix1D_eq]

/-- Conjugate symmetry of the 2-D DFT of any real-valued discrete image. -/
theorem star_dftMatrix2D_mulVec_ofReal (N₁ : ℕ) (v : Fin N₁ × Fin N₁ → ℝ)
    (p : Fin N₁ × Fin N₁) :
    star ((dftMatrix2D N₁ *ᵥ fun i ↦ (v i : ℂ)) p) =
      (dftMatrix2D N₁ *ᵥ fun i ↦ (v i : ℂ)) (dftConjIdx2D N₁ p) := by
  simp only [Matrix.mulVec, dotProduct, star_sum, star_mul']
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  rw [Complex.star_def, Complex.conj_ofReal, ← Complex.star_def, star_dftMatrix2D_eq]

/-- Conjugate-symmetric visibility index map predicate: swapping core indices $(j, k)$ for $j \ne k$
applies the frequency-conjugation map `conjIdx`. -/
def IsConjSymmVisMap {Q : ℕ} {ι : Type*} (conjIdx : ι → ι) (lBar : Fin Q → Fin Q → ι) : Prop :=
  ∀ j k : Fin Q, j ≠ k → lBar k j = conjIdx (lBar j k)
lemma isConjSymmVisMap_def {Q : ℕ} {ι : Type*} (conjIdx : ι → ι) (lBar : Fin Q → Fin Q → ι) :
    IsConjSymmVisMap conjIdx lBar = (∀ j k : Fin Q, j ≠ k → lBar k j = conjIdx (lBar j k)) := by
  rfl
@[simp] lemma isConjSymmVisMap_iff {Q : ℕ} {ι : Type*} {conjIdx : ι → ι}
    {lBar : Fin Q → Fin Q → ι} :
    IsConjSymmVisMap conjIdx lBar ↔ ∀ j k : Fin Q, j ≠ k → lBar k j = conjIdx (lBar j k) := by
  rfl

/-- Under a conjugate-symmetric visibility index map, shaping the 2-D DFT of any real discrete
image produces a Hermitian matrix. -/
theorem isHermitian_shapingOp_dftMatrix2D {Q N₁ : ℕ} (hN₁ : 0 < N₁)
    {lBar : Fin Q → Fin Q → Fin N₁ × Fin N₁} (hcs : IsConjSymmVisMap (dftConjIdx2D N₁) lBar)
    (v : Fin N₁ × Fin N₁ → ℝ) :
    (shapingOp (⟨0, hN₁⟩, ⟨0, hN₁⟩) lBar (dftMatrix2D N₁ *ᵥ fun i ↦ (v i : ℂ))).IsHermitian := by
  ext j k; rw [Matrix.conjTranspose_apply, shapingOp_apply, shapingOp_apply]
  by_cases hjk : j = k
  · subst hjk; simp [star_dftMatrix2D_mulVec_ofReal]
  · have hkj : k ≠ j := Ne.symm hjk
    simp only [hjk, hkj, ↓reduceIte, star_dftMatrix2D_mulVec_ofReal, ← hcs k j hkj]

/-- Under a conjugate-symmetric visibility index map, the scaled discrete interferometric matrix of
any real discrete image is Hermitian. -/
theorem isHermitian_discreteInterferoMatrix_dftMatrix2D {Q N₁ : ℕ} (ϖ : ℝ) (hN₁ : 0 < N₁)
    {lBar : Fin Q → Fin Q → Fin N₁ × Fin N₁} (hcs : IsConjSymmVisMap (dftConjIdx2D N₁) lBar)
    (v : Fin N₁ × Fin N₁ → ℝ) :
    (discreteInterferoMatrix ϖ (⟨0, hN₁⟩, ⟨0, hN₁⟩) lBar
      (dftMatrix2D N₁ *ᵥ fun i ↦ (v i : ℂ))).IsHermitian := by
  rw [discreteInterferoMatrix_def]; ext j k
  rw [Matrix.conjTranspose_apply, Matrix.smul_apply, Matrix.smul_apply, smul_eq_mul, smul_eq_mul,
    star_mul', Complex.star_def, Complex.conj_ofReal, ← Complex.star_def,
    ← Matrix.conjTranspose_apply, (isHermitian_shapingOp_dftMatrix2D hN₁ hcs v).eq]

/-- Explicit formula for the DC entry of the 2-D DFT of a real discrete image. -/
theorem dftMatrix2D_mulVec_dc {N₁ : ℕ} (hN₁ : 0 < N₁) (v : Fin N₁ × Fin N₁ → ℝ) :
    (dftMatrix2D N₁ *ᵥ fun i ↦ (v i : ℂ)) (⟨0, hN₁⟩, ⟨0, hN₁⟩) =
      (N₁ : ℂ)⁻¹ * ((∑ i : Fin N₁ × Fin N₁, v i : ℝ) : ℂ) := by
  have hsqrt : (Real.sqrt N₁ : ℂ)⁻¹ * (Real.sqrt N₁ : ℂ)⁻¹ = (N₁ : ℂ)⁻¹ := by
    rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (Nat.cast_nonneg N₁),
      Complex.ofReal_natCast]
  simp only [Matrix.mulVec, dotProduct, dftMatrix2D_apply, dftMatrix1D_apply]
  rw [Complex.ofReal_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  simp [hsqrt]

/-- The DC component of the 2-D DFT of a real discrete image vanishes if and only if the pixel sum
is zero. -/
theorem dftMatrix2D_mulVec_dc_eq_zero_iff {N₁ : ℕ} (hN₁ : 0 < N₁) (v : Fin N₁ × Fin N₁ → ℝ) :
    (dftMatrix2D N₁ *ᵥ fun i ↦ (v i : ℂ)) (⟨0, hN₁⟩, ⟨0, hN₁⟩) = 0 ↔
      ∑ i : Fin N₁ × Fin N₁, v i = 0 := by
  have hN₁_ne : (N₁ : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN₁.ne'
  rw [dftMatrix2D_mulVec_dc hN₁, mul_eq_zero, inv_eq_zero, or_iff_right hN₁_ne,
    Complex.ofReal_eq_zero]
end DFTConjugateSymmetry

/-! ### 2. Geometric On-Grid Distinct Visibilities on `Plane2D` -/

section GeometricVisibilities
/-- Centered signed grid coordinate mapping `Fin N₁` into $\{-N_1/2, \dots, (N_1 + 1)/2 - 1\}$. -/
def gridSignedCoord (N₁ : ℕ) (k : Fin N₁) : ℤ :=
  if k.1 < (N₁ + 1) / 2 then (k.1 : ℤ) else (k.1 : ℤ) - (N₁ : ℤ)
lemma gridSignedCoord_def (N₁ : ℕ) (k : Fin N₁) :
    gridSignedCoord N₁ k = if k.1 < (N₁ + 1) / 2 then (k.1 : ℤ) else (k.1 : ℤ) - (N₁ : ℤ) := by
  rfl
@[simp] lemma gridSignedCoord_zero {N₁ : ℕ} (hN₁ : 0 < N₁) :
    gridSignedCoord N₁ ⟨0, hN₁⟩ = 0 := by
  have hlt : 0 < (N₁ + 1) / 2 := by omega
  simp [gridSignedCoord_def, hlt]

/-- Centered signed grid coordinates are injective on `Fin N₁`. -/
theorem gridSignedCoord_injective (N₁ : ℕ) : Function.Injective (gridSignedCoord N₁) := by
  intro j k hjk; simp only [gridSignedCoord_def] at hjk
  split_ifs at hjk <;> exact Fin.ext (by omega)

/-- Every centered signed grid coordinate is congruent to its unsigned index modulo $N_1$. -/
theorem gridSignedCoord_modEq (N₁ : ℕ) (k : Fin N₁) :
    gridSignedCoord N₁ k ≡ (k.1 : ℤ) [ZMOD (N₁ : ℤ)] := by
  rw [Int.modEq_iff_dvd, gridSignedCoord_def]
  split_ifs
  · simp
  · exact ⟨1, by ring⟩

private lemma two_mul_abs_gridSignedCoord_le (N₁ : ℕ) (k : Fin N₁) :
    2 * |gridSignedCoord N₁ k| ≤ (N₁ : ℤ) := by
  rw [gridSignedCoord_def]; split_ifs with hk
  · rw [abs_of_nonneg (Nat.cast_nonneg k.1)]; omega
  · rw [abs_of_neg (by omega : (k.1 : ℤ) - (N₁ : ℤ) < 0)]; omega

private lemma two_mul_abs_gridSignedCoord_lt_of_odd {N₁ : ℕ} (hOdd : Odd N₁) (k : Fin N₁) :
    2 * |gridSignedCoord N₁ k| < (N₁ : ℤ) := by
  rcases hOdd with ⟨m, rfl⟩; rw [gridSignedCoord_def]; split_ifs with hk
  · rw [abs_of_nonneg (Nat.cast_nonneg k.1)]; omega
  · rw [abs_of_neg (by omega : (k.1 : ℤ) - ((2 * m + 1 : ℕ) : ℤ) < 0)]; omega

private lemma gridSignedCoord_dftConjIdx1D_of_two_mul_ne {N₁ : ℕ} {k : Fin N₁}
    (hne : 2 * k.1 ≠ N₁) :
    gridSignedCoord N₁ (dftConjIdx1D N₁ k) = -gridSignedCoord N₁ k := by
  by_cases hk0 : k.1 = 0
  · have hN₁ : 0 < N₁ := Nat.zero_lt_of_lt k.2
    have hk_eq : k = ⟨0, hN₁⟩ := Fin.ext hk0
    subst hk_eq; simp
  · have hsub : (dftConjIdx1D N₁ k).1 = N₁ - k.1 := by simp [dftConjIdx1D_def, hk0]
    rw [gridSignedCoord_def, gridSignedCoord_def, hsub]
    split_ifs <;> [omega; (push_cast [k.2.le]; ring); (push_cast [k.2.le]; ring); omega]

private lemma gridSignedCoord_dftConjIdx1D_of_odd {N₁ : ℕ} (hOdd : Odd N₁) (k : Fin N₁) :
    gridSignedCoord N₁ (dftConjIdx1D N₁ k) = -gridSignedCoord N₁ k := by
  refine gridSignedCoord_dftConjIdx1D_of_two_mul_ne ?_; rcases hOdd with ⟨m, rfl⟩; omega

private lemma eq_dftConjIdx1D_of_gridSignedCoord_eq_neg {N₁ : ℕ} {j k : Fin N₁}
    (h : gridSignedCoord N₁ j = -gridSignedCoord N₁ k) : j = dftConjIdx1D N₁ k := by
  have hne : 2 * k.1 ≠ N₁ := by
    intro heq
    have hk_val : gridSignedCoord N₁ k = -(k.1 : ℤ) := by
      rw [gridSignedCoord_def]; have := k.2; split_ifs <;> omega
    have hj_val : gridSignedCoord N₁ j = (k.1 : ℤ) := by omega
    rw [gridSignedCoord_def] at hj_val; have := k.2; split_ifs at hj_val <;> omega
  exact gridSignedCoord_injective N₁ (h.trans (gridSignedCoord_dftConjIdx1D_of_two_mul_ne hne).symm)

/-- 2-D discrete frequency grid point
$\hat{\mathcal{G}}_N(\mathrm{idx}) = L^{-1}(\chi_1, \chi_2) \in \mathbb{R}^2$. -/
noncomputable def freqGridPoint (L : ℝ) (N₁ : ℕ) (idx : Fin N₁ × Fin N₁) : Plane2D :=
  WithLp.toLp 2 ![(gridSignedCoord N₁ idx.1 : ℝ) / L, (gridSignedCoord N₁ idx.2 : ℝ) / L]
lemma freqGridPoint_def (L : ℝ) (N₁ : ℕ) (idx : Fin N₁ × Fin N₁) :
    freqGridPoint L N₁ idx =
      WithLp.toLp 2 ![(gridSignedCoord N₁ idx.1 : ℝ) / L, (gridSignedCoord N₁ idx.2 : ℝ) / L] := by
  rfl
@[simp] lemma freqGridPoint_apply_zero (L : ℝ) (N₁ : ℕ) (idx : Fin N₁ × Fin N₁) :
    freqGridPoint L N₁ idx 0 = (gridSignedCoord N₁ idx.1 : ℝ) / L := by rfl
@[simp] lemma freqGridPoint_apply_one (L : ℝ) (N₁ : ℕ) (idx : Fin N₁ × Fin N₁) :
    freqGridPoint L N₁ idx 1 = (gridSignedCoord N₁ idx.2 : ℝ) / L := by rfl

/-- The DC grid index maps to the zero spatial frequency in `Plane2D`. -/
@[simp] theorem freqGridPoint_dc (L : ℝ) {N₁ : ℕ} (hN₁ : 0 < N₁) :
    freqGridPoint L N₁ (⟨0, hN₁⟩, ⟨0, hN₁⟩) = 0 := by
  ext i; fin_cases i <;> simp [freqGridPoint_def]

/-- For $L \ne 0$, the 2-D frequency grid embedding `freqGridPoint L N₁` is injective. -/
theorem freqGridPoint_injective {L : ℝ} (hL : L ≠ 0) (N₁ : ℕ) :
    Function.Injective (freqGridPoint L N₁) := by
  intro p q hpq
  have h0 := congrArg (fun x : Plane2D ↦ x 0) hpq
  have h1 := congrArg (fun x : Plane2D ↦ x 1) hpq
  simp only [freqGridPoint_apply_zero, freqGridPoint_apply_one, div_left_inj₀ hL,
    Int.cast_inj] at h0 h1
  exact Prod.ext (gridSignedCoord_injective N₁ h0) (gridSignedCoord_injective N₁ h1)

/-- Geometric distinct on-grid non-zero visibilities hypothesis on planar core positions:
$L > 0$, $N_1 > 0$, every off-diagonal visibility is non-zero and lies in $\hat{\mathcal{G}}_N$,
and off-diagonal visibilities are pairwise distinct. -/
def HasOnGridDistinctVisibilities {Q : ℕ} (p : Fin Q → Plane2D) (lam z L : ℝ) (N₁ : ℕ) : Prop :=
  0 < L ∧ 0 < N₁ ∧
    (∀ j k : Fin Q, j ≠ k →
      visibility p lam z j k ≠ 0 ∧
        ∃ idx : Fin N₁ × Fin N₁, visibility p lam z j k = freqGridPoint L N₁ idx) ∧
    (∀ p₁ p₂ : Fin Q × Fin Q, p₁.1 ≠ p₁.2 → p₂.1 ≠ p₂.2 →
      visibility p lam z p₁.1 p₁.2 = visibility p lam z p₂.1 p₂.2 → p₁ = p₂)

lemma hasOnGridDistinctVisibilities_def {Q : ℕ} (p : Fin Q → Plane2D) (lam z L : ℝ) (N₁ : ℕ) :
    HasOnGridDistinctVisibilities p lam z L N₁ =
      (0 < L ∧ 0 < N₁ ∧
        (∀ j k : Fin Q, j ≠ k →
          visibility p lam z j k ≠ 0 ∧
            ∃ idx : Fin N₁ × Fin N₁, visibility p lam z j k = freqGridPoint L N₁ idx) ∧
        (∀ p₁ p₂ : Fin Q × Fin Q, p₁.1 ≠ p₁.2 → p₂.1 ≠ p₂.2 →
          visibility p lam z p₁.1 p₁.2 = visibility p lam z p₂.1 p₂.2 → p₁ = p₂)) := by rfl

@[simp] lemma hasOnGridDistinctVisibilities_iff {Q : ℕ} {p : Fin Q → Plane2D} {lam z L : ℝ}
    {N₁ : ℕ} :
    HasOnGridDistinctVisibilities p lam z L N₁ ↔
      0 < L ∧ 0 < N₁ ∧
        (∀ j k : Fin Q, j ≠ k →
          visibility p lam z j k ≠ 0 ∧
            ∃ idx : Fin N₁ × Fin N₁, visibility p lam z j k = freqGridPoint L N₁ idx) ∧
        (∀ p₁ p₂ : Fin Q × Fin Q, p₁.1 ≠ p₁.2 → p₂.1 ≠ p₂.2 →
          visibility p lam z p₁.1 p₁.2 = visibility p lam z p₂.1 p₂.2 → p₁ = p₂) := by rfl

lemma HasOnGridDistinctVisibilities.fovLength_pos {Q : ℕ} {p : Fin Q → Plane2D} {lam z L : ℝ}
    {N₁ : ℕ} (h : HasOnGridDistinctVisibilities p lam z L N₁) : 0 < L :=
  (hasOnGridDistinctVisibilities_iff.mp h).1

lemma HasOnGridDistinctVisibilities.gridSize_pos {Q : ℕ} {p : Fin Q → Plane2D} {lam z L : ℝ}
    {N₁ : ℕ} (h : HasOnGridDistinctVisibilities p lam z L N₁) : 0 < N₁ :=
  (hasOnGridDistinctVisibilities_iff.mp h).2.1

/-- Canonical grid index map $\bar{l}(j, k) \in \mathrm{Fin}\,N_1 \times \mathrm{Fin}\,N_1$
associated with `HasOnGridDistinctVisibilities`. -/
noncomputable def visGridIndex {Q : ℕ} {p : Fin Q → Plane2D} {lam z L : ℝ} {N₁ : ℕ}
    (h : HasOnGridDistinctVisibilities p lam z L N₁) (j k : Fin Q) : Fin N₁ × Fin N₁ :=
  if hjk : j = k then (⟨0, h.gridSize_pos⟩, ⟨0, h.gridSize_pos⟩)
  else Classical.choose ((hasOnGridDistinctVisibilities_iff.mp h).2.2.1 j k hjk).2

lemma visGridIndex_def {Q : ℕ} {p : Fin Q → Plane2D} {lam z L : ℝ} {N₁ : ℕ}
    (h : HasOnGridDistinctVisibilities p lam z L N₁) (j k : Fin Q) :
    visGridIndex h j k =
      if hjk : j = k then (⟨0, h.gridSize_pos⟩, ⟨0, h.gridSize_pos⟩)
      else Classical.choose ((hasOnGridDistinctVisibilities_iff.mp h).2.2.1 j k hjk).2 := by rfl

@[simp] lemma visGridIndex_self {Q : ℕ} {p : Fin Q → Plane2D} {lam z L : ℝ} {N₁ : ℕ}
    (h : HasOnGridDistinctVisibilities p lam z L N₁) (j : Fin Q) :
    visGridIndex h j j = (⟨0, h.gridSize_pos⟩, ⟨0, h.gridSize_pos⟩) := by simp [visGridIndex_def]

/-- Every pair $(j, k)$ is mapped by `visGridIndex h` to the unique grid point equal to
`visibility p lam z j k`. -/
@[simp] theorem freqGridPoint_visGridIndex {Q : ℕ} {p : Fin Q → Plane2D} {lam z L : ℝ} {N₁ : ℕ}
    (h : HasOnGridDistinctVisibilities p lam z L N₁) (j k : Fin Q) :
    freqGridPoint L N₁ (visGridIndex h j k) = visibility p lam z j k := by
  rw [visGridIndex_def]; split_ifs with hjk
  · subst hjk; rw [freqGridPoint_dc L h.gridSize_pos, visibility_self]
  · exact (Classical.choose_spec ((hasOnGridDistinctVisibilities_iff.mp h).2.2.1 j k hjk).2).symm

/-- Uniqueness characterization of `visGridIndex h`: an index equals `visGridIndex h j k` if and
only if its `freqGridPoint` equals `visibility p lam z j k`. -/
theorem visGridIndex_eq_iff {Q : ℕ} {p : Fin Q → Plane2D} {lam z L : ℝ} {N₁ : ℕ}
    (h : HasOnGridDistinctVisibilities p lam z L N₁) (j k : Fin Q) (idx : Fin N₁ × Fin N₁) :
    visGridIndex h j k = idx ↔ freqGridPoint L N₁ idx = visibility p lam z j k := by
  refine ⟨fun heq ↦ heq ▸ freqGridPoint_visGridIndex h j k, fun hfreq ↦ ?_⟩
  exact freqGridPoint_injective h.fovLength_pos.ne' N₁
    ((freqGridPoint_visGridIndex h j k).trans hfreq.symm)

/-- Geometric `HasOnGridDistinctVisibilities` induces combinatorial
`HasDistinctOnGridVisibilities` on `visGridIndex h`. -/
theorem HasOnGridDistinctVisibilities.hasDistinctOnGridVisibilities {Q : ℕ}
    {p : Fin Q → Plane2D} {lam z L : ℝ} {N₁ : ℕ}
    (h : HasOnGridDistinctVisibilities p lam z L N₁) :
    HasDistinctOnGridVisibilities (⟨0, h.gridSize_pos⟩, ⟨0, h.gridSize_pos⟩) (visGridIndex h) := by
  rw [hasDistinctOnGridVisibilities_iff]
  refine ⟨visGridIndex_self h, fun j k hjk hdc ↦ ?_, fun p₁ p₂ hp₁ hp₂ heq ↦ ?_⟩
  · have h0 : visibility p lam z j k = 0 := by
      rw [← freqGridPoint_visGridIndex h j k, hdc, freqGridPoint_dc L h.gridSize_pos]
    exact ((hasOnGridDistinctVisibilities_iff.mp h).2.2.1 j k hjk).1 h0
  · refine (hasOnGridDistinctVisibilities_iff.mp h).2.2.2 p₁ p₂ hp₁ hp₂ ?_
    rw [← freqGridPoint_visGridIndex h p₁.1 p₁.2, ← freqGridPoint_visGridIndex h p₂.1 p₂.2, heq]

/-- Geometric `HasOnGridDistinctVisibilities` automatically induces 2-D DFT conjugate symmetry
`IsConjSymmVisMap (dftConjIdx2D N₁) (visGridIndex h)` for every $N_1 > 0$ (even or odd). -/
theorem HasOnGridDistinctVisibilities.isConjSymmVisMap {Q : ℕ}
    {p : Fin Q → Plane2D} {lam z L : ℝ} {N₁ : ℕ}
    (h : HasOnGridDistinctVisibilities p lam z L N₁) :
    IsConjSymmVisMap (dftConjIdx2D N₁) (visGridIndex h) := by
  intro j k _hjk
  have hL : L ≠ 0 := h.fovLength_pos.ne'
  have hswap : freqGridPoint L N₁ (visGridIndex h k j) =
      -freqGridPoint L N₁ (visGridIndex h j k) := by
    rw [freqGridPoint_visGridIndex, freqGridPoint_visGridIndex, visibility_swap]
  have h0 := congrArg (fun x : Plane2D ↦ x 0) hswap
  have h1 := congrArg (fun x : Plane2D ↦ x 1) hswap
  simp only [PiLp.neg_apply, freqGridPoint_apply_zero, freqGridPoint_apply_one,
    ← neg_div, div_left_inj₀ hL, ← Int.cast_neg, Int.cast_inj] at h0 h1
  exact Prod.ext (eq_dftConjIdx1D_of_gridSignedCoord_eq_neg h0)
    (eq_dftConjIdx1D_of_gridSignedCoord_eq_neg h1)
end GeometricVisibilities

/-! ### 3. 2-D Paley–Wiener Analysis and Finite-FOV Trigonometric Interpolation Bridge -/

section PaleyWienerAndTrigBridge
private noncomputable def prodToPlane2D : ℝ × ℝ ≃ᵐ Plane2D :=
  MeasurableEquiv.finTwoArrow.symm.trans (MeasurableEquiv.toLp 2 (Fin 2 → ℝ))

private lemma prodToPlane2D_apply (p : ℝ × ℝ) :
    prodToPlane2D p = WithLp.toLp 2 ![p.1, p.2] := by rfl

private lemma measurePreserving_prodToPlane2D :
    MeasurePreserving prodToPlane2D volume volume :=
  (volume_preserving_finTwoArrow ℝ).symm.trans
    (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (ι := Fin 2)).symm

private lemma integral_plane2D_eq_prod {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F : Plane2D → E) :
    (∫ x : Plane2D, F x) = ∫ p : ℝ × ℝ, F (WithLp.toLp 2 ![p.1, p.2]) := by
  rw [← measurePreserving_prodToPlane2D.integral_comp prodToPlane2D.measurableEmbedding]; rfl

private lemma measurableSet_fovSquare (L : ℝ) : MeasurableSet (fovSquare L) := by
  have heq : fovSquare L = ⋂ i : Fin 2, (fun x : Plane2D ↦ x i) ⁻¹' Set.Icc (-L / 2) (L / 2) := by
    ext x; simp [fovSquare_def]
  rw [heq]
  exact MeasurableSet.iInter fun i ↦
    measurableSet_Icc.preimage (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) i).measurable

private lemma volume_fovSquare_lt_top (L : ℝ) : volume (fovSquare L) < ⊤ := by
  have hpre : prodToPlane2D ⁻¹' fovSquare L =
      Set.Icc (-L / 2) (L / 2) ×ˢ Set.Icc (-L / 2) (L / 2) := by
    ext ⟨x₀, x₁⟩
    simp only [Set.mem_preimage, mem_fovSquare_iff, prodToPlane2D_apply, Set.mem_prod,
      Fin.forall_fin_two]; rfl
  rw [← measurePreserving_prodToPlane2D.measure_preimage
    (measurableSet_fovSquare L).nullMeasurableSet, hpre, Measure.volume_eq_prod, Measure.prod_prod,
    Real.volume_Icc]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top

private lemma inner_plane2D_eq (x y : Plane2D) : ⟪x, y⟫_ℝ = x 0 * y 0 + x 1 * y 1 := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]; simp [mul_comm]

private lemma abs_le_of_mem_fovSquare {L : ℝ} {x : Plane2D} (hx : x ∈ fovSquare L) (i : Fin 2) :
    |x i| ≤ L / 2 := by
  rcases mem_fovSquare_iff.mp hx i with ⟨hl, hu⟩
  exact abs_le.mpr ⟨by linarith, hu⟩

/-- **2-D Paley–Wiener Collapse of Simultaneous Bounded-FOV and Bandlimitedness**:
if $f^\circ = w \cdot f$ is measurable, bounded, supported in $\mathcal{D}_L$ via
`IsBoundedFOV w c lam z d` ($L = c \lambda z / d$), and bandlimited via
`IsBandlimitedImage w f L N₁`, then $\mathcal{F}[f^\circ](\boldsymbol{\chi}) = 0$ for every
$\boldsymbol{\chi} \in \mathbb{R}^2$. -/
theorem realFourierTransform2D_eq_zero_of_isBoundedFOV_of_isBandlimitedImage
    {w f : Plane2D → ℝ} {c lam z d : ℝ} {N₁ : ℕ}
    (hw : IsBoundedFOV w c lam z d)
    (hw_meas : AEStronglyMeasurable (vignettedImage w f) volume)
    (hw_bdd : ∃ M ≥ 0, ∀ x, |vignettedImage w f x| ≤ M)
    (hbl : IsBandlimitedImage w f (c * lam * z / d) N₁) (χ : Plane2D) :
    realFourierTransform2D (vignettedImage w f) χ = 0 := by
  set L : ℝ := c * lam * z / d
  set g : Plane2D → ℝ := vignettedImage w f
  rcases hw_bdd with ⟨M, hM0, hMbdd⟩
  rcases isBandlimitedImage_iff.mp hbl with ⟨-, -, hL_pos, hN₁_pos, hband⟩
  have hsupp : Function.support g ⊆ fovSquare L := by
    have hg_eq : g = fun x ↦ w x * f x := by ext x; exact vignettedImage_apply w f x
    exact hg_eq ▸ hw.support_mul_subset f
  let F : ℂ → Plane2D → ℂ := fun ζ x ↦
    (g x : ℂ) * Complex.exp (-Complex.I * (2 * Real.pi) *
      (ζ * (x 0 : ℂ) + (χ 1 : ℂ) * (x 1 : ℂ)))
  let F' : ℂ → Plane2D → ℂ := fun ζ x ↦ F ζ x * (-Complex.I * (2 * Real.pi) * (x 0 : ℂ))
  let G : ℂ → ℂ := fun ζ ↦ ∫ x : Plane2D, F ζ x
  have hc0 : Continuous (fun x : Plane2D ↦ x 0) := PiLp.continuous_apply 2 _ 0
  have hc1 : Continuous (fun x : Plane2D ↦ x 1) := PiLp.continuous_apply 2 _ 1
  have hF_meas (ζ : ℂ) : AEStronglyMeasurable (F ζ) volume :=
    (Complex.continuous_ofReal.comp_aestronglyMeasurable hw_meas).mul
      (Continuous.aestronglyMeasurable (by fun_prop))
  have hcexp_bound (ζ₀ ζ : ℂ) (hζ : ζ ∈ Metric.ball ζ₀ 1) (x : Plane2D) (hx : x ∈ fovSquare L) :
      ‖Complex.exp (-Complex.I * (2 * Real.pi) *
          (ζ * (x 0 : ℂ) + (χ 1 : ℂ) * (x 1 : ℂ)))‖ ≤
        Real.exp (2 * Real.pi * (‖ζ₀‖ + 1 + |χ 1|) * (L / 2)) := by
    rw [Complex.norm_exp]; apply Real.exp_le_exp.mpr
    have hx0 : |x 0| ≤ L / 2 := abs_le_of_mem_fovSquare hx 0
    have hx1 : |x 1| ≤ L / 2 := abs_le_of_mem_fovSquare hx 1
    have hζ_norm : ‖ζ‖ ≤ ‖ζ₀‖ + 1 := by
      rw [Metric.mem_ball, dist_eq_norm] at hζ; linarith [norm_sub_norm_le ζ ζ₀]
    calc (-Complex.I * (2 * Real.pi) * (ζ * (x 0 : ℂ) + (χ 1 : ℂ) * (x 1 : ℂ))).re
        ≤ ‖-Complex.I * (2 * Real.pi) * (ζ * (x 0 : ℂ) + (χ 1 : ℂ) * (x 1 : ℂ))‖ :=
          Complex.re_le_norm _
      _ = 2 * Real.pi * ‖ζ * (x 0 : ℂ) + (χ 1 : ℂ) * (x 1 : ℂ)‖ := by
          simp [abs_of_pos Real.pi_pos]
      _ ≤ 2 * Real.pi * (‖ζ‖ * |x 0| + |χ 1| * |x 1|) := by
          gcongr; refine (norm_add_le _ _).trans ?_; simp
      _ ≤ 2 * Real.pi * ((‖ζ₀‖ + 1) * (L / 2) + |χ 1| * (L / 2)) := by gcongr
      _ = 2 * Real.pi * (‖ζ₀‖ + 1 + |χ 1|) * (L / 2) := by ring
  have hDiff : Differentiable ℂ G := by
    intro ζ₀
    let C₀ : ℝ := M * Real.exp (2 * Real.pi * (‖ζ₀‖ + 1 + |χ 1|) * (L / 2))
    let C₁ : ℝ := C₀ * (Real.pi * L)
    let bound : Plane2D → ℝ := (fovSquare L).indicator fun _ ↦ C₁
    have hbound_int : Integrable bound volume :=
      (integrableOn_const (hs := (volume_fovSquare_lt_top L).ne)).integrable_indicator
        (measurableSet_fovSquare L)
    have hF0_int : Integrable (F ζ₀) volume := by
      let bound₀ : Plane2D → ℝ := (fovSquare L).indicator fun _ ↦ C₀
      have hb₀ : Integrable bound₀ volume :=
        (integrableOn_const (hs := (volume_fovSquare_lt_top L).ne)).integrable_indicator
          (measurableSet_fovSquare L)
      refine hb₀.mono' (hF_meas ζ₀) (Eventually.of_forall fun x ↦ ?_)
      by_cases hx : x ∈ fovSquare L
      · simp only [bound₀, Set.indicator_of_mem hx, F, norm_mul, Complex.norm_real,
          Real.norm_eq_abs, C₀]
        exact mul_le_mul (hMbdd x) (hcexp_bound ζ₀ ζ₀ (Metric.mem_ball_self zero_lt_one) x hx)
          (norm_nonneg _) hM0
      · have hg0 : g x = 0 := Function.notMem_support.mp fun hmem ↦ hx (hsupp hmem)
        simp [bound₀, Set.indicator_of_notMem hx, F, hg0]
    have hF'_meas : AEStronglyMeasurable (F' ζ₀) volume :=
      (hF_meas ζ₀).mul (Continuous.aestronglyMeasurable (by fun_prop))
    have hderiv (x : Plane2D) (ζ : ℂ) : HasDerivAt (fun z ↦ F z x) (F' ζ x) ζ := by
      have hlin : HasDerivAt (fun z : ℂ ↦ -Complex.I * (2 * Real.pi) *
          (z * (x 0 : ℂ) + (χ 1 : ℂ) * (x 1 : ℂ)))
          (-Complex.I * (2 * Real.pi) * (x 0 : ℂ)) ζ := by
        simpa [mul_one] using HasDerivAt.const_mul (-Complex.I * (2 * Real.pi))
          (((hasDerivAt_id ζ).mul_const (x 0 : ℂ)).add_const ((χ 1 : ℂ) * (x 1 : ℂ)))
      simpa [F, F', mul_assoc] using HasDerivAt.const_mul (g x : ℂ) hlin.cexp
    have hdom : ∀ᵐ x : Plane2D, ∀ ζ ∈ Metric.ball ζ₀ 1, ‖F' ζ x‖ ≤ bound x := by
      refine Eventually.of_forall fun x ζ hζ ↦ ?_
      by_cases hx : x ∈ fovSquare L
      · dsimp only [bound, F', F, C₁]
        rw [Set.indicator_of_mem hx, norm_mul, norm_mul (g x : ℂ), Complex.norm_real,
          Real.norm_eq_abs]
        have hx0 : |x 0| ≤ L / 2 := abs_le_of_mem_fovSquare hx 0
        have hF_le : |g x| * ‖Complex.exp (-Complex.I * (2 * Real.pi) *
              (ζ * (x 0 : ℂ) + (χ 1 : ℂ) * (x 1 : ℂ)))‖ ≤ C₀ :=
          mul_le_mul (hMbdd x) (hcexp_bound ζ₀ ζ hζ x hx) (norm_nonneg _) hM0
        have hfac : ‖-Complex.I * (2 * Real.pi) * (x 0 : ℂ)‖ ≤ Real.pi * L := by
          have hnorm : ‖-Complex.I * (2 * Real.pi) * (x 0 : ℂ)‖ = 2 * Real.pi * |x 0| := by
            simp [abs_of_pos Real.pi_pos]
          rw [hnorm]; nlinarith [Real.pi_pos]
        exact mul_le_mul hF_le hfac (norm_nonneg _) (by positivity)
      · have hg0 : g x = 0 := Function.notMem_support.mp fun hmem ↦ hx (hsupp hmem)
        simp [bound, Set.indicator_of_notMem hx, F', F, hg0]
    exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.ball_mem_nhds ζ₀ zero_lt_one)
      (Eventually.of_forall hF_meas) hF0_int hF'_meas hdom hbound_int
      (Eventually.of_forall fun x ζ _ ↦ hderiv x ζ)).2.differentiableAt
  have hAnalytic : AnalyticOnNhd ℂ G Set.univ := fun ζ _ ↦ hDiff.analyticAt ζ
  let a : ℝ := (N₁ : ℝ) / L / 2
  have ha_pos : 0 < a := by have : (0 : ℝ) < N₁ := Nat.cast_pos.mpr hN₁_pos; positivity
  have hfreq : ∃ᶠ z in 𝓝[≠] (a : ℂ), G z = 0 := by
    rw [Filter.frequently_iff]; intro U hU
    rcases Metric.mem_nhdsWithin_iff.mp hU with ⟨ε, hε, hball⟩
    set t : ℝ := a + ε / 2 with ht_def
    refine ⟨(t : ℂ), hball ⟨?_, ?_⟩, ?_⟩
    · rw [Metric.mem_ball, Complex.dist_eq, ← Complex.ofReal_sub, Complex.norm_real,
        Real.norm_eq_abs, show t - a = ε / 2 by linarith [ht_def], abs_of_pos (half_pos hε)]
      linarith
    · rw [Set.mem_compl_iff, Set.mem_singleton_iff, Complex.ofReal_inj]; linarith [ht_def]
    · have hGt : G (t : ℂ) = realFourierTransform2D g (WithLp.toLp 2 ![t, χ 1]) := by
        rw [realFourierTransform2D_apply]
        refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
        simp only [F, inner_plane2D_eq]; congr 2
        change -Complex.I * (2 * Real.pi) * ((t : ℂ) * (x 0 : ℂ) + (χ 1 : ℂ) * (x 1 : ℂ)) =
          -Complex.I * (2 * Real.pi) * (((t * x 0 + χ 1 * x 1 : ℝ) : ℂ))
        push_cast; ring
      rw [hGt]; refine hband (WithLp.toLp 2 ![t, χ 1]) ?_
      have ht_le : a ≤ |t| := by rw [abs_of_pos (by linarith [ht_def])]; linarith [ht_def]
      exact ht_le.trans (le_max_left |t| |χ 1|)
  have hG0 := hAnalytic.eqOn_zero_of_preconnected_of_frequently_eq_zero isPreconnected_univ
    (Set.mem_univ (a : ℂ)) hfreq (Set.mem_univ (χ 0 : ℂ))
  have hGχ : G (χ 0 : ℂ) = realFourierTransform2D g χ := by
    rw [realFourierTransform2D_apply]
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    simp only [F, inner_plane2D_eq]; push_cast; ring_nf
  exact hGχ ▸ hG0

/-- Under simultaneous literal `IsBoundedFOV` and `IsBandlimitedImage` with bounded measurable
$f^\circ = w \cdot f$, the entire $Q \times Q$ interferometric matrix vanishes identically. -/
theorem interferometricMatrix_eq_zero_of_isBoundedFOV_of_isBandlimitedImage {Q : ℕ}
    (p : Fin Q → Plane2D) {w f : Plane2D → ℝ} {c lam z d : ℝ} {N₁ : ℕ}
    (hw : IsBoundedFOV w c lam z d)
    (hw_meas : AEStronglyMeasurable (vignettedImage w f) volume)
    (hw_bdd : ∃ M ≥ 0, ∀ x, |vignettedImage w f x| ≤ M)
    (hbl : IsBandlimitedImage w f (c * lam * z / d) N₁) :
    interferometricMatrix p lam z (vignettedImage w f) = 0 := by
  ext j k; rw [interferometricMatrix_apply, Matrix.zero_apply]
  exact realFourierTransform2D_eq_zero_of_isBoundedFOV_of_isBandlimitedImage hw hw_meas hw_bdd
    hbl (visibility p lam z j k)

private lemma notMem_frontier_fovSquare_of_abs_lt {L : ℝ} {x : Plane2D}
    (hx : ∀ i : Fin 2, |x i| < L / 2) : x ∉ frontier (fovSquare L) := by
  intro hfr
  let U : Set Plane2D := ⋂ i : Fin 2, (fun y : Plane2D ↦ |y i|) ⁻¹' Set.Iio (L / 2)
  have hU_open : IsOpen U := isOpen_iInter_of_finite fun i ↦
    isOpen_Iio.preimage (continuous_abs.comp (PiLp.continuous_apply 2 _ i))
  have hU_sub : U ⊆ fovSquare L := fun y hy ↦ mem_fovSquare_iff.mpr fun i ↦ by
    rcases abs_lt.mp (Set.mem_iInter.mp hy i) with ⟨hyl, hyu⟩; exact ⟨by linarith, hyu.le⟩
  exact hfr.2 (mem_interior.mpr ⟨U, hU_sub, hU_open, Set.mem_iInter.mpr hx⟩)

/-- Genuine-carrier counterexample to literal simultaneous bounded-FOV and strict bandlimitedness:
a continuous separable tent vignetting window $w$ and constant image $f \equiv 1$ satisfy
`IsBoundedFOV w 1 1 1 1` and $f^\circ(\boldsymbol{0}) = 1 > 0$, yet fail
`IsBandlimitedImage w f 1 N₁` for every $N_1 \in \mathbb{N}$. -/
theorem exists_boundedFOV_pos_not_isBandlimitedImage :
    ∃ w f : Plane2D → ℝ,
      Continuous w ∧ Continuous f ∧ IsBoundedFOV w 1 1 1 1 ∧
      (∃ B ≥ 0, ∀ x, |f x| ≤ B) ∧ 0 < vignettedImage w f 0 ∧
      ∀ N₁ : ℕ, ¬ IsBandlimitedImage w f 1 N₁ := by
  let tent : ℝ → ℝ := fun t ↦ max 0 (1 - 2 * |t|)
  let w : Plane2D → ℝ := fun x ↦ tent (x 0) * tent (x 1)
  let f : Plane2D → ℝ := fun _ ↦ 1
  have htent_cont : Continuous tent := by fun_prop
  have hw_cont : Continuous w :=
    (htent_cont.comp (PiLp.continuous_apply 2 _ 0)).mul
      (htent_cont.comp (PiLp.continuous_apply 2 _ 1))
  have hf_cont : Continuous f := continuous_const
  have htent_nonneg (t : ℝ) : 0 ≤ tent t := le_max_left 0 _
  have htent_le_one (t : ℝ) : tent t ≤ 1 := max_le zero_le_one (by linarith [abs_nonneg t])
  have hw_nonneg (x : Plane2D) : 0 ≤ w x := mul_nonneg (htent_nonneg _) (htent_nonneg _)
  have hw_le_one (x : Plane2D) : w x ≤ 1 := by
    nlinarith [htent_nonneg (x 0), htent_nonneg (x 1), htent_le_one (x 0), htent_le_one (x 1)]
  have htent_abs_lt {t : ℝ} (ht : tent t ≠ 0) : |t| < 1 / 2 := by
    by_contra hle; push Not at hle; exact ht (max_eq_left (by linarith))
  have hw_fov : IsBoundedFOV w 1 1 1 1 := by
    rw [isBoundedFOV_iff, show (1 : ℝ) * 1 * 1 / 1 = 1 by norm_num]
    refine ⟨zero_lt_one, zero_lt_one, zero_lt_one, zero_lt_one,
      fun x hx ↦ mem_fovSquare_iff.mpr fun i ↦ ?_, fun x hxfr ↦ ?_⟩
    · rw [Function.mem_support] at hx
      have hi : |x i| < 1 / 2 := by
        fin_cases i
        · exact htent_abs_lt (left_ne_zero_of_mul hx)
        · exact htent_abs_lt (right_ne_zero_of_mul hx)
      rcases abs_lt.mp hi with ⟨hl, hu⟩; exact ⟨by linarith, hu.le⟩
    · by_contra hne
      refine notMem_frontier_fovSquare_of_abs_lt (fun i ↦ ?_) hxfr
      fin_cases i
      · exact htent_abs_lt (left_ne_zero_of_mul hne)
      · exact htent_abs_lt (right_ne_zero_of_mul hne)
  have hw0 : 0 < vignettedImage w f 0 := by simp [vignettedImage_apply, w, f, tent]
  refine ⟨w, f, hw_cont, hf_cont, hw_fov, ⟨1, zero_le_one, fun _ ↦ by simp [f]⟩, hw0,
    fun N₁ hbl ↦ ?_⟩
  have hL1 : (1 : ℝ) * 1 * 1 / 1 = 1 := by norm_num
  have hbl' : IsBandlimitedImage w f (1 * 1 * 1 / 1) N₁ := hL1.symm ▸ hbl
  have hvf_eq : (fun x ↦ w x * f x) = vignettedImage w f := by
    ext x; exact (vignettedImage_apply w f x).symm
  have hzero := realFourierTransform2D_eq_zero_of_isBoundedFOV_of_isBandlimitedImage hw_fov
    (hvf_eq ▸ (hw_cont.mul hf_cont).aestronglyMeasurable)
    ⟨1, zero_le_one, fun x ↦ by
      simp only [vignettedImage_apply, f, mul_one, abs_of_nonneg (hw_nonneg x)]
      exact hw_le_one x⟩ hbl' 0
  rw [realFourierTransform2D_zero, integral_complex_ofReal, Complex.ofReal_eq_zero] at hzero
  have hint_g : Integrable (vignettedImage w f) volume := by
    let bound : Plane2D → ℝ := (fovSquare 1).indicator fun _ ↦ (1 : ℝ)
    have hb : Integrable bound volume :=
      (integrableOn_const (hs := (volume_fovSquare_lt_top 1).ne)).integrable_indicator
        (measurableSet_fovSquare 1)
    have hsupp1 : Function.support (vignettedImage w f) ⊆ fovSquare 1 := by
      simpa [← hvf_eq, hL1] using hw_fov.support_mul_subset f
    refine hb.mono' (hvf_eq ▸ (hw_cont.mul hf_cont).aestronglyMeasurable)
      (Eventually.of_forall fun x ↦ ?_)
    by_cases hx : x ∈ fovSquare 1
    · rw [Real.norm_eq_abs, vignettedImage_apply]
      dsimp only [f, bound]
      rw [Set.indicator_of_mem hx, mul_one, abs_of_nonneg (hw_nonneg x)]
      exact hw_le_one x
    · have hg0 : vignettedImage w f x = 0 :=
        Function.notMem_support.mp fun hmem ↦ hx (hsupp1 hmem)
      dsimp only [bound]
      rw [Set.indicator_of_notMem hx, hg0, norm_zero]
  have hpos_int : 0 < ∫ x : Plane2D, vignettedImage w f x := by
    rw [integral_pos_iff_support_of_nonneg_ae
      (Eventually.of_forall fun x ↦ by simp [vignettedImage_apply, f, hw_nonneg x]) hint_g]
    have hopen : IsOpen {x : Plane2D | 0 < vignettedImage w f x} :=
      hvf_eq ▸ isOpen_Ioi.preimage (hw_cont.mul hf_cont)
    exact (hopen.measure_pos volume ⟨0, hw0⟩).trans_le
      (measure_mono fun _ hx ↦ ne_of_gt hx)
  exact hpos_int.ne' hzero

/-- 2-D spatial sample grid point
$\mathcal{G}_N(s) = (L / N_1)(s_1, s_2) \in \mathcal{D}_L \subset \mathbb{R}^2$. -/
noncomputable def spatialGridPoint (L : ℝ) (N₁ : ℕ) (s : Fin N₁ × Fin N₁) : Plane2D :=
  WithLp.toLp 2 ![(L / (N₁ : ℝ)) * (gridSignedCoord N₁ s.1 : ℝ),
    (L / (N₁ : ℝ)) * (gridSignedCoord N₁ s.2 : ℝ)]

lemma spatialGridPoint_def (L : ℝ) (N₁ : ℕ) (s : Fin N₁ × Fin N₁) :
    spatialGridPoint L N₁ s =
      WithLp.toLp 2 ![(L / (N₁ : ℝ)) * (gridSignedCoord N₁ s.1 : ℝ),
        (L / (N₁ : ℝ)) * (gridSignedCoord N₁ s.2 : ℝ)] := by rfl

/-- Every spatial grid point $\mathcal{G}_N(s)$ belongs to the closed field-of-view square
$\mathcal{D}_L$ when $L \ge 0$. -/
theorem spatialGridPoint_mem_fovSquare {L : ℝ} (hL : 0 ≤ L) (N₁ : ℕ) (s : Fin N₁ × Fin N₁) :
    spatialGridPoint L N₁ s ∈ fovSquare L := by
  rcases Nat.eq_zero_or_pos N₁ with rfl | hN₁
  · exact s.1.elim0
  · have hN₁_pos : (0 : ℝ) < N₁ := Nat.cast_pos.mpr hN₁
    have hcoord (k : Fin N₁) : |(L / (N₁ : ℝ)) * (gridSignedCoord N₁ k : ℝ)| ≤ L / 2 := by
      rw [abs_mul, abs_of_nonneg (div_nonneg hL hN₁_pos.le), ← Int.cast_abs]
      have hb : (2 : ℝ) * |(gridSignedCoord N₁ k : ℤ)| ≤ (N₁ : ℝ) := by
        exact_mod_cast two_mul_abs_gridSignedCoord_le N₁ k
      rw [div_mul_eq_mul_div, div_le_div_iff₀ hN₁_pos zero_lt_two]; nlinarith
    rw [mem_fovSquare_iff]; intro i; fin_cases i
    · change -L / 2 ≤ (L / (N₁ : ℝ)) * (gridSignedCoord N₁ s.1 : ℝ) ∧
        (L / (N₁ : ℝ)) * (gridSignedCoord N₁ s.1 : ℝ) ≤ L / 2
      rcases abs_le.mp (hcoord s.1) with ⟨hl, hu⟩; exact ⟨by linarith, hu⟩
    · change -L / 2 ≤ (L / (N₁ : ℝ)) * (gridSignedCoord N₁ s.2 : ℝ) ∧
        (L / (N₁ : ℝ)) * (gridSignedCoord N₁ s.2 : ℝ) ≤ L / 2
      rcases abs_le.mp (hcoord s.2) with ⟨hl, hu⟩; exact ⟨by linarith, hu⟩

private lemma abs_spatialGridPoint_lt_of_odd {L : ℝ} (hL : 0 < L) {N₁ : ℕ} (hOdd : Odd N₁)
    (s : Fin N₁ × Fin N₁) (i : Fin 2) : |spatialGridPoint L N₁ s i| < L / 2 := by
  have hN₁_pos : (0 : ℝ) < N₁ := Nat.cast_pos.mpr hOdd.pos
  have hcoord (k : Fin N₁) : |(L / (N₁ : ℝ)) * (gridSignedCoord N₁ k : ℝ)| < L / 2 := by
    rw [abs_mul, abs_of_pos (div_pos hL hN₁_pos), ← Int.cast_abs]
    have hb : (2 : ℝ) * |(gridSignedCoord N₁ k : ℤ)| < (N₁ : ℝ) := by
      exact_mod_cast two_mul_abs_gridSignedCoord_lt_of_odd hOdd k
    rw [div_mul_eq_mul_div, div_lt_div_iff₀ hN₁_pos zero_lt_two]; nlinarith
  fin_cases i
  · exact hcoord s.1
  · exact hcoord s.2

/-- Open-interior field-of-view indicator window $\mathbf{1}_{(-L/2, L/2)^2}$ on `Plane2D`. -/
noncomputable def fovOpenIndicator (L : ℝ) (x : Plane2D) : ℝ :=
  if ∀ i : Fin 2, |x i| < L / 2 then 1 else 0
lemma fovOpenIndicator_def (L : ℝ) (x : Plane2D) :
    fovOpenIndicator L x = if ∀ i : Fin 2, |x i| < L / 2 then 1 else 0 := by rfl

/-- The open-interior FOV indicator window satisfies `IsBoundedFOV` for all positive optical
parameters $c, \lambda, z, d > 0$. -/
theorem isBoundedFOV_fovOpenIndicator {c lam z d : ℝ}
    (hc : 0 < c) (hlam : 0 < lam) (hz : 0 < z) (hd : 0 < d) :
    IsBoundedFOV (fovOpenIndicator (c * lam * z / d)) c lam z d := by
  rw [isBoundedFOV_iff]
  refine ⟨hc, hlam, hz, hd, fun x hx ↦ mem_fovSquare_iff.mpr fun i ↦ ?_, fun x hxfr ↦ ?_⟩
  · rw [Function.mem_support, fovOpenIndicator_def] at hx
    split_ifs at hx with hlt
    · rcases abs_lt.mp (hlt i) with ⟨hl, hu⟩; exact ⟨by linarith, hu.le⟩
    · exact (hx rfl).elim
  · rw [fovOpenIndicator_def]; split_ifs with hlt
    · exact (notMem_frontier_fovSquare_of_abs_lt hlt hxfr).elim
    · rfl

/-- 2-D trigonometric polynomial associated with discrete image $v \in \mathbb{R}^{N_1 \times N_1}$
on period $L$:
$P_v(\boldsymbol{x}) = \Re\big(N_1^{-1} \sum_k (\boldsymbol{F}\boldsymbol{v})_k
e^{\mathrm{i} 2\pi \langle \hat{\mathcal{G}}_N(k), \boldsymbol{x} \rangle}\big)$. -/
noncomputable def trigPoly2D (L : ℝ) (N₁ : ℕ) (v : Fin N₁ × Fin N₁ → ℝ) (x : Plane2D) : ℝ :=
  ((N₁ : ℂ)⁻¹ * ∑ k : Fin N₁ × Fin N₁,
    (dftMatrix2D N₁ *ᵥ fun l ↦ (v l : ℂ)) k *
      Complex.exp (Complex.I * (2 * Real.pi) * (⟪freqGridPoint L N₁ k, x⟫_ℝ : ℂ))).re

lemma trigPoly2D_def (L : ℝ) (N₁ : ℕ) (v : Fin N₁ × Fin N₁ → ℝ) (x : Plane2D) :
    trigPoly2D L N₁ v x =
      ((N₁ : ℂ)⁻¹ * ∑ k : Fin N₁ × Fin N₁,
        (dftMatrix2D N₁ *ᵥ fun l ↦ (v l : ℂ)) k *
          Complex.exp (Complex.I * (2 * Real.pi) * (⟪freqGridPoint L N₁ k, x⟫_ℝ : ℂ))).re := by
  rfl

/-- Finite-FOV trigonometric interpolant $f^\circ_v = \mathbf{1}_{(-L/2, L/2)^2} \cdot P_v$
vanishing on $\partial \mathcal{D}_L$ and outside $\mathcal{D}_L$. -/
noncomputable def trigInterp2D (L : ℝ) (N₁ : ℕ) (v : Fin N₁ × Fin N₁ → ℝ) (x : Plane2D) : ℝ :=
  if ∀ i : Fin 2, |x i| < L / 2 then trigPoly2D L N₁ v x else 0

lemma trigInterp2D_def (L : ℝ) (N₁ : ℕ) (v : Fin N₁ × Fin N₁ → ℝ) (x : Plane2D) :
    trigInterp2D L N₁ v x = if ∀ i : Fin 2, |x i| < L / 2 then trigPoly2D L N₁ v x else 0 := by
  rfl

/-- `trigInterp2D` is the vignetted image of `trigPoly2D` under `fovOpenIndicator L`. -/
theorem trigInterp2D_eq_vignettedImage (L : ℝ) (N₁ : ℕ) (v : Fin N₁ × Fin N₁ → ℝ) :
    trigInterp2D L N₁ v = vignettedImage (fovOpenIndicator L) (trigPoly2D L N₁ v) := by
  ext x; rw [trigInterp2D_def, vignettedImage_apply, fovOpenIndicator_def]; split_ifs <;> ring

private lemma freqGridPoint_dftConjIdx2D_of_odd {N₁ : ℕ} (hOdd : Odd N₁) (L : ℝ)
    (k : Fin N₁ × Fin N₁) :
    freqGridPoint L N₁ (dftConjIdx2D N₁ k) = -freqGridPoint L N₁ k := by
  ext i; fin_cases i <;>
    simp [freqGridPoint_def, dftConjIdx2D_def, gridSignedCoord_dftConjIdx1D_of_odd hOdd, neg_div]

/-- When $N_1$ is odd, pairing each frequency index $k$ with `dftConjIdx2D N₁ k` cancels the
imaginary part of the exponential sum in `trigPoly2D`. -/
theorem ofReal_trigPoly2D_eq {N₁ : ℕ} (hOdd : Odd N₁) (L : ℝ) (v : Fin N₁ × Fin N₁ → ℝ)
    (x : Plane2D) :
    (trigPoly2D L N₁ v x : ℂ) =
      (N₁ : ℂ)⁻¹ * ∑ k : Fin N₁ × Fin N₁,
        (dftMatrix2D N₁ *ᵥ fun l ↦ (v l : ℂ)) k *
          Complex.exp (Complex.I * (2 * Real.pi) * (⟪freqGridPoint L N₁ k, x⟫_ℝ : ℂ)) := by
  set S : ℂ := (N₁ : ℂ)⁻¹ * ∑ k : Fin N₁ × Fin N₁,
    (dftMatrix2D N₁ *ᵥ fun l ↦ (v l : ℂ)) k *
      Complex.exp (Complex.I * (2 * Real.pi) * (⟪freqGridPoint L N₁ k, x⟫_ℝ : ℂ))
  have hstar : star S = S := by
    simp only [S, star_mul', star_inv₀, Complex.star_def, map_sum, Complex.conj_natCast]
    congr 1
    let e : (Fin N₁ × Fin N₁) ≃ (Fin N₁ × Fin N₁) := (dftConjIdx2D_involutive N₁).toPerm
    refine Fintype.sum_equiv e
      (fun k ↦ (starRingEnd ℂ) ((dftMatrix2D N₁ *ᵥ fun l ↦ (v l : ℂ)) k *
        Complex.exp (Complex.I * (2 * Real.pi) * (⟪freqGridPoint L N₁ k, x⟫_ℝ : ℂ))))
      (fun k ↦ (dftMatrix2D N₁ *ᵥ fun l ↦ (v l : ℂ)) k *
        Complex.exp (Complex.I * (2 * Real.pi) * (⟪freqGridPoint L N₁ k, x⟫_ℝ : ℂ)))
      fun k ↦ ?_
    rw [map_mul, ← Complex.exp_conj, ← Complex.star_def, star_dftMatrix2D_mulVec_ofReal N₁ v k]
    congr 2
    have hneg : ⟪freqGridPoint L N₁ (e k), x⟫_ℝ = -⟪freqGridPoint L N₁ k, x⟫_ℝ := by
      change ⟪freqGridPoint L N₁ (dftConjIdx2D N₁ k), x⟫_ℝ = _
      rw [freqGridPoint_dftConjIdx2D_of_odd hOdd, inner_neg_left]
    rw [hneg, Complex.ofReal_neg]
    simp only [Complex.star_def, map_mul, Complex.conj_I, map_ofNat, Complex.conj_ofReal]; ring
  rw [trigPoly2D_def]
  exact Complex.ext rfl (Complex.conj_eq_iff_im.mp hstar).symm

private lemma cexp_gridSignedCoord_mul_eq_star_dftMatrix1D {N₁ : ℕ} (hN₁ : 0 < N₁)
    (k s : Fin N₁) :
    (Real.sqrt N₁ : ℂ)⁻¹ *
      Complex.exp (Complex.I * (2 * Real.pi) *
        (((gridSignedCoord N₁ k : ℝ) * (gridSignedCoord N₁ s : ℝ) / (N₁ : ℝ) : ℝ) : ℂ)) =
      star (dftMatrix1D N₁ k s) := by
  have hN₁_ne : (N₁ : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN₁.ne'
  rw [dftMatrix1D_apply, star_mul', star_inv₀, Complex.star_def, Complex.conj_ofReal]
  congr 1; rw [← Complex.exp_conj]
  have hconj : (starRingEnd ℂ) (-Complex.I * (2 * Real.pi * (k.1 : ℝ) * (s.1 : ℝ) / (N₁ : ℝ))) =
      Complex.I * (2 * Real.pi * (k.1 : ℝ) * (s.1 : ℝ) / (N₁ : ℝ)) := by
    rw [show -Complex.I * (2 * Real.pi * (k.1 : ℝ) * (s.1 : ℝ) / (N₁ : ℝ)) =
      -Complex.I * ((2 * Real.pi * (k.1 : ℝ) * (s.1 : ℝ) / (N₁ : ℝ) : ℝ) : ℂ) by push_cast; ring]
    rw [map_mul, map_neg, Complex.conj_I, Complex.conj_ofReal, neg_neg]; push_cast; ring
  rw [hconj]
  have hmod : gridSignedCoord N₁ k * gridSignedCoord N₁ s ≡
      (k.1 : ℤ) * (s.1 : ℤ) [ZMOD (N₁ : ℤ)] :=
    (gridSignedCoord_modEq N₁ k).mul (gridSignedCoord_modEq N₁ s)
  rcases Int.modEq_iff_dvd.mp hmod.symm with ⟨m, hm⟩
  have hprod : (gridSignedCoord N₁ k : ℂ) * (gridSignedCoord N₁ s : ℂ) =
      (k.1 : ℂ) * (s.1 : ℂ) + (m : ℂ) * (N₁ : ℂ) := by
    exact_mod_cast (by linarith : gridSignedCoord N₁ k * gridSignedCoord N₁ s =
      (k.1 : ℤ) * (s.1 : ℤ) + m * (N₁ : ℤ))
  have hexp_arg : Complex.I * (2 * Real.pi) *
        (((gridSignedCoord N₁ k : ℝ) * (gridSignedCoord N₁ s : ℝ) / (N₁ : ℝ) : ℝ) : ℂ) =
      Complex.I * (2 * Real.pi * (k.1 : ℝ) * (s.1 : ℝ) / (N₁ : ℝ)) +
        (m : ℂ) * (2 * Real.pi * Complex.I) := by
    push_cast; rw [hprod]; field_simp [hN₁_ne]
  rw [hexp_arg, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

/-- Exact sample interpolation on $\mathcal{G}_N$: for $L > 0$ and odd $N_1$, `trigInterp2D L N₁ v`
evaluates to $v(s)$ at every spatial grid point `spatialGridPoint L N₁ s`. -/
theorem trigInterp2D_spatialGridPoint {L : ℝ} (hL : 0 < L) {N₁ : ℕ} (hOdd : Odd N₁)
    (v : Fin N₁ × Fin N₁ → ℝ) (s : Fin N₁ × Fin N₁) :
    trigInterp2D L N₁ v (spatialGridPoint L N₁ s) = v s := by
  have hN₁ : 0 < N₁ := hOdd.pos
  have hL_ne : L ≠ 0 := hL.ne'
  rw [trigInterp2D_def]
  split_ifs with hin
  swap
  · exact (hin (abs_spatialGridPoint_lt_of_odd hL hOdd s)).elim
  rw [trigPoly2D_def]
  set u : Fin N₁ × Fin N₁ → ℂ := dftMatrix2D N₁ *ᵥ fun l ↦ (v l : ℂ)
  have hsqrt_mul : (Real.sqrt N₁ : ℂ)⁻¹ * (Real.sqrt N₁ : ℂ)⁻¹ = (N₁ : ℂ)⁻¹ := by
    rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (Nat.cast_nonneg N₁),
      Complex.ofReal_natCast]
  have hsum : (N₁ : ℂ)⁻¹ * (∑ k : Fin N₁ × Fin N₁, u k *
          Complex.exp (Complex.I * (2 * Real.pi) *
            (⟪freqGridPoint L N₁ k, spatialGridPoint L N₁ s⟫_ℝ : ℂ))) =
      ((dftMatrix2D N₁)ᴴ *ᵥ u) s := by
    rw [Finset.mul_sum, Matrix.mulVec, dotProduct]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hinner : ⟪freqGridPoint L N₁ k, spatialGridPoint L N₁ s⟫_ℝ =
        (gridSignedCoord N₁ k.1 : ℝ) * (gridSignedCoord N₁ s.1 : ℝ) / (N₁ : ℝ) +
          (gridSignedCoord N₁ k.2 : ℝ) * (gridSignedCoord N₁ s.2 : ℝ) / (N₁ : ℝ) := by
      rw [inner_plane2D_eq]
      simp only [freqGridPoint_apply_zero, freqGridPoint_apply_one, spatialGridPoint_def]
      change ((gridSignedCoord N₁ k.1 : ℝ) / L) * ((L / (N₁ : ℝ)) * (gridSignedCoord N₁ s.1 : ℝ)) +
        ((gridSignedCoord N₁ k.2 : ℝ) / L) * ((L / (N₁ : ℝ)) * (gridSignedCoord N₁ s.2 : ℝ)) = _
      field_simp [hL_ne]
    rw [hinner, Complex.ofReal_add, mul_add, Complex.exp_add, ← hsqrt_mul]
    have h1 := cexp_gridSignedCoord_mul_eq_star_dftMatrix1D hN₁ k.1 s.1
    have h2 := cexp_gridSignedCoord_mul_eq_star_dftMatrix1D hN₁ k.2 s.2
    calc ((Real.sqrt N₁ : ℂ)⁻¹ * (Real.sqrt N₁ : ℂ)⁻¹) * (u k *
            (Complex.exp (Complex.I * (2 * Real.pi) *
                (((gridSignedCoord N₁ k.1 : ℝ) *
                  (gridSignedCoord N₁ s.1 : ℝ) / (N₁ : ℝ) : ℝ) : ℂ)) *
              Complex.exp (Complex.I * (2 * Real.pi) *
                (((gridSignedCoord N₁ k.2 : ℝ) *
                  (gridSignedCoord N₁ s.2 : ℝ) / (N₁ : ℝ) : ℝ) : ℂ))))
        = (((Real.sqrt N₁ : ℂ)⁻¹ * Complex.exp (Complex.I * (2 * Real.pi) *
              (((gridSignedCoord N₁ k.1 : ℝ) *
                (gridSignedCoord N₁ s.1 : ℝ) / (N₁ : ℝ) : ℝ) : ℂ))) *
            ((Real.sqrt N₁ : ℂ)⁻¹ * Complex.exp (Complex.I * (2 * Real.pi) *
              (((gridSignedCoord N₁ k.2 : ℝ) *
                (gridSignedCoord N₁ s.2 : ℝ) / (N₁ : ℝ) : ℝ) : ℂ)))) * u k := by ring
      _ = (dftMatrix2D N₁)ᴴ s k * u k := by
          rw [h1, h2, ← star_mul', ← dftMatrix2D_apply, ← Matrix.conjTranspose_apply]
  rw [hsum, Matrix.mulVec_mulVec, conjTranspose_mul_dftMatrix2D, Matrix.one_mulVec,
    Complex.ofReal_re]

private lemma integral_indicator_Ioo_cexp_int {L : ℝ} (hL : 0 < L) (d : ℤ) :
    (∫ t : ℝ, (Set.Ioo (-L / 2) (L / 2)).indicator
        (fun t : ℝ ↦ Complex.exp (Complex.I * (2 * Real.pi) * ((d : ℂ) / (L : ℂ)) * (t : ℂ))) t) =
      if d = 0 then (L : ℂ) else 0 := by
  have hL_ne : (L : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hL.ne'
  rw [integral_indicator measurableSet_Ioo, Measure.restrict_congr_set Ioo_ae_eq_Ioc,
    ← intervalIntegral.integral_of_le (by linarith)]
  split_ifs with hd
  · subst hd
    simp only [Int.cast_zero, zero_div, mul_zero, zero_mul, Complex.exp_zero,
      intervalIntegral.integral_const, Complex.real_smul, mul_one]
    push_cast; ring
  · set c : ℂ := Complex.I * (2 * Real.pi) * ((d : ℂ) / (L : ℂ))
    have hc_ne : c ≠ 0 :=
      mul_ne_zero (mul_ne_zero Complex.I_ne_zero (by exact_mod_cast Real.two_pi_pos.ne'))
        (div_ne_zero (Int.cast_ne_zero.mpr hd) hL_ne)
    have hderiv (t : ℝ) :
        HasDerivAt (fun u : ℝ ↦ c⁻¹ * Complex.exp (c * (u : ℂ)))
          (Complex.exp (c * (t : ℂ))) t := by
      have h1 : HasDerivAt (fun u : ℝ ↦ c * (u : ℂ)) c t := by
        simpa [mul_one] using HasDerivAt.const_mul c Complex.ofRealCLM.hasDerivAt
      have h2 := HasDerivAt.const_mul c⁻¹ h1.cexp
      rwa [mul_comm (Complex.exp _) c, inv_mul_cancel_left₀ hc_ne] at h2
    have hint :
        IntervalIntegrable (fun t : ℝ ↦ Complex.exp (c * (t : ℂ))) volume (-L / 2) (L / 2) :=
      Continuous.intervalIntegrable (by fun_prop) _ _
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hderiv t) hint]
    have hper : c * ((L / 2 : ℝ) : ℂ) =
        c * ((-L / 2 : ℝ) : ℂ) + (d : ℂ) * (2 * Real.pi * Complex.I) := by
      simp only [c]; push_cast; field_simp [hL_ne]; ring
    rw [hper, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one, sub_self]

private lemma realFourierTransform2D_trigInterp2D_freqGridPoint {L : ℝ} (hL : 0 < L)
    {N₁ : ℕ} (hOdd : Odd N₁) (v : Fin N₁ × Fin N₁ → ℝ) (m : Fin N₁ × Fin N₁) :
    realFourierTransform2D (trigInterp2D L N₁ v) (freqGridPoint L N₁ m) =
      (shannonScale L (N₁ * N₁) : ℂ) * (dftMatrix2D N₁ *ᵥ fun l ↦ (v l : ℂ)) m := by
  let u : Fin N₁ × Fin N₁ → ℂ := dftMatrix2D N₁ *ᵥ fun l ↦ (v l : ℂ)
  let phi (d : ℤ) (t : ℝ) : ℂ :=
    (Set.Ioo (-L / 2) (L / 2)).indicator
      (fun t : ℝ ↦ Complex.exp (Complex.I * (2 * Real.pi) * ((d : ℂ) / (L : ℂ)) * (t : ℂ))) t
  let term (q : Fin N₁ × Fin N₁) (x : Plane2D) : ℂ :=
    (N₁ : ℂ)⁻¹ * u q *
      (phi (gridSignedCoord N₁ q.1 - gridSignedCoord N₁ m.1) (x 0) *
        phi (gridSignedCoord N₁ q.2 - gridSignedCoord N₁ m.2) (x 1))
  have hpt (x : Plane2D) :
      (trigInterp2D L N₁ v x : ℂ) *
          Complex.exp (-Complex.I * (2 * Real.pi) * (⟪freqGridPoint L N₁ m, x⟫_ℝ : ℂ)) =
        ∑ q : Fin N₁ × Fin N₁, term q x := by
    rw [trigInterp2D_def]
    split_ifs with hx
    · have hx0 : x 0 ∈ Set.Ioo (-L / 2) (L / 2) := by
        rcases abs_lt.mp (hx 0) with ⟨hl, hu⟩; exact ⟨by linarith, hu⟩
      have hx1 : x 1 ∈ Set.Ioo (-L / 2) (L / 2) := by
        rcases abs_lt.mp (hx 1) with ⟨hl, hu⟩; exact ⟨by linarith, hu⟩
      rw [ofReal_trigPoly2D_eq hOdd, mul_assoc, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun q _ ↦ ?_
      dsimp only [term, phi]
      rw [Set.indicator_of_mem hx0, Set.indicator_of_mem hx1]
      have hexp : Complex.exp (Complex.I * (2 * Real.pi) * (⟪freqGridPoint L N₁ q, x⟫_ℝ : ℂ)) *
            Complex.exp (-Complex.I * (2 * Real.pi) * (⟪freqGridPoint L N₁ m, x⟫_ℝ : ℂ)) =
          Complex.exp (Complex.I * (2 * Real.pi) *
              (((gridSignedCoord N₁ q.1 - gridSignedCoord N₁ m.1 : ℤ) : ℂ) / (L : ℂ)) *
                (x 0 : ℂ)) *
            Complex.exp (Complex.I * (2 * Real.pi) *
              (((gridSignedCoord N₁ q.2 - gridSignedCoord N₁ m.2 : ℤ) : ℂ) / (L : ℂ)) *
                (x 1 : ℂ)) := by
        rw [← Complex.exp_add, ← Complex.exp_add]; congr 1
        rw [inner_plane2D_eq, inner_plane2D_eq]
        simp only [freqGridPoint_apply_zero, freqGridPoint_apply_one]; push_cast; ring
      dsimp only [u]; rw [mul_assoc, hexp]; ring
    · rw [Complex.ofReal_zero, zero_mul]
      symm; refine Finset.sum_eq_zero fun q _ ↦ ?_
      have hnot : ¬ (x 0 ∈ Set.Ioo (-L / 2) (L / 2) ∧ x 1 ∈ Set.Ioo (-L / 2) (L / 2)) := by
        intro ⟨h0, h1⟩; refine hx fun i ↦ ?_; fin_cases i
        · change |x 0| < L / 2; exact abs_lt.mpr ⟨by linarith [h0.1], h0.2⟩
        · change |x 1| < L / 2; exact abs_lt.mpr ⟨by linarith [h1.1], h1.2⟩
      rcases not_and_or.mp hnot with h0 | h1
      · simp [term, phi, Set.indicator_of_notMem h0]
      · simp [term, phi, Set.indicator_of_notMem h1]
  have hphi_int (d : ℤ) : Integrable (phi d) volume := by
    have hbdd : IntegrableOn (fun _ : ℝ ↦ (1 : ℝ)) (Set.Ioo (-L / 2) (L / 2)) volume :=
      integrableOn_const (hs := Real.volume_Ioo.trans_lt ENNReal.ofReal_lt_top |>.ne)
    have hcont : Continuous (fun t : ℝ ↦
        Complex.exp (Complex.I * (2 * Real.pi) * ((d : ℂ) / (L : ℂ)) * (t : ℂ))) := by fun_prop
    refine (integrable_indicator_iff measurableSet_Ioo).mpr
      (hbdd.mono' hcont.aestronglyMeasurable (Eventually.of_forall fun t ↦ ?_))
    have harg : Complex.I * (2 * Real.pi) * ((d : ℂ) / (L : ℂ)) * (t : ℂ) =
        ((2 * Real.pi * (d : ℝ) / L * t : ℝ) : ℂ) * Complex.I := by push_cast; ring
    rw [harg, Complex.norm_exp_ofReal_mul_I]
  have hterm_int (q : Fin N₁ × Fin N₁) : Integrable (term q) volume := by
    let d₁ : ℤ := gridSignedCoord N₁ q.1 - gridSignedCoord N₁ m.1
    let d₂ : ℤ := gridSignedCoord N₁ q.2 - gridSignedCoord N₁ m.2
    have hprod : Integrable (fun p : ℝ × ℝ ↦ phi d₁ p.1 * phi d₂ p.2) volume := by
      rw [Measure.volume_eq_prod]; exact (hphi_int d₁).mul_prod (hphi_int d₂)
    have hcomp : Integrable (fun x : Plane2D ↦ phi d₁ (x 0) * phi d₂ (x 1)) volume :=
      (measurePreserving_prodToPlane2D.integrable_comp_emb (g := fun x : Plane2D ↦
        phi d₁ (x 0) * phi d₂ (x 1)) prodToPlane2D.measurableEmbedding).mp hprod
    simpa [term, d₁, d₂, mul_assoc] using hcomp.const_mul ((N₁ : ℂ)⁻¹ * u q)
  rw [realFourierTransform2D_apply]
  simp_rw [hpt]
  rw [integral_finsetSum Finset.univ fun q _ ↦ hterm_int q]
  have heval (q : Fin N₁ × Fin N₁) :
      (∫ x : Plane2D, term q x) = if q = m then (N₁ : ℂ)⁻¹ * u m * (L : ℂ) ^ 2 else 0 := by
    simp only [term]
    rw [integral_const_mul, integral_plane2D_eq_prod]
    have hprod_eq : (∫ p : ℝ × ℝ,
          phi (gridSignedCoord N₁ q.1 - gridSignedCoord N₁ m.1) (WithLp.toLp 2 ![p.1, p.2] 0) *
            phi (gridSignedCoord N₁ q.2 - gridSignedCoord N₁ m.2)
              (WithLp.toLp 2 ![p.1, p.2] 1)) =
        (∫ t : ℝ, phi (gridSignedCoord N₁ q.1 - gridSignedCoord N₁ m.1) t) *
          (∫ t : ℝ, phi (gridSignedCoord N₁ q.2 - gridSignedCoord N₁ m.2) t) := by
      rw [Measure.volume_eq_prod]; exact integral_prod_mul _ _
    rw [hprod_eq, integral_indicator_Ioo_cexp_int hL, integral_indicator_Ioo_cexp_int hL]
    have h1 : gridSignedCoord N₁ q.1 - gridSignedCoord N₁ m.1 = 0 ↔ q.1 = m.1 := by
      rw [sub_eq_zero, (gridSignedCoord_injective N₁).eq_iff]
    have h2 : gridSignedCoord N₁ q.2 - gridSignedCoord N₁ m.2 = 0 ↔ q.2 = m.2 := by
      rw [sub_eq_zero, (gridSignedCoord_injective N₁).eq_iff]
    simp only [h1, h2]
    by_cases hqm : q = m
    · subst hqm; simp [sq]
    · have hnot : ¬ (q.1 = m.1 ∧ q.2 = m.2) := fun ⟨hq1, hq2⟩ ↦ hqm (Prod.ext hq1 hq2)
      rcases not_and_or.mp hnot with hq1 | hq2
      · simp [hqm, hq1]
      · simp [hqm, hq2]
  simp only [heval, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  have hscale : (shannonScale L (N₁ * N₁) : ℂ) = (L : ℂ) ^ 2 * (N₁ : ℂ)⁻¹ := by
    rw [shannonScale_def, Nat.cast_mul, Real.sqrt_mul_self (Nat.cast_nonneg N₁)]
    push_cast; ring
  rw [hscale]; ring

/-- **Continuous-to-Discrete Interferometric Matrix Equivalence**:
under `h : HasOnGridDistinctVisibilities p lam z L N₁` and odd $N_1$, the continuous
interferometric matrix of `trigInterp2D L N₁ v` equals the discrete interferometric matrix
$\varpi\,\mathcal{T}(\boldsymbol{F}\boldsymbol{v})$ with $\varpi = L^2 / \sqrt{N_1^2}$. -/
theorem interferometricMatrix_trigInterp2D_eq_discreteInterferoMatrix {Q : ℕ}
    {p : Fin Q → Plane2D} {lam z L : ℝ} {N₁ : ℕ}
    (h : HasOnGridDistinctVisibilities p lam z L N₁) (hOdd : Odd N₁)
    (v : Fin N₁ × Fin N₁ → ℝ) :
    interferometricMatrix p lam z (trigInterp2D L N₁ v) =
      discreteInterferoMatrix (shannonScale L (N₁ * N₁))
        (⟨0, h.gridSize_pos⟩, ⟨0, h.gridSize_pos⟩)
        (visGridIndex h) (dftMatrix2D N₁ *ᵥ fun l ↦ (v l : ℂ)) := by
  ext j k
  rw [interferometricMatrix_apply, ← freqGridPoint_visGridIndex h j k,
    realFourierTransform2D_trigInterp2D_freqGridPoint h.fovLength_pos hOdd v (visGridIndex h j k),
    discreteInterferoMatrix_apply]
  by_cases hjk : j = k
  · subst hjk; simp
  · simp [hjk]

/-- Zero-mean equivalence between the continuous integral of `trigInterp2D L N₁ v` and the discrete
pixel sum of $v$ for $L > 0$ and odd $N_1$. -/
theorem integral_trigInterp2D_eq_zero_iff {L : ℝ} (hL : 0 < L) {N₁ : ℕ} (hOdd : Odd N₁)
    (v : Fin N₁ × Fin N₁ → ℝ) :
    ∫ x : Plane2D, trigInterp2D L N₁ v x = 0 ↔ ∑ l : Fin N₁ × Fin N₁, v l = 0 := by
  have hN₁ : 0 < N₁ := hOdd.pos
  have h0 := realFourierTransform2D_trigInterp2D_freqGridPoint hL hOdd v (⟨0, hN₁⟩, ⟨0, hN₁⟩)
  rw [freqGridPoint_dc L hN₁, realFourierTransform2D_zero, integral_complex_ofReal] at h0
  have hscale_ne : (shannonScale L (N₁ * N₁) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (shannonScale_pos hL.ne' (Nat.mul_pos hN₁ hN₁)).ne'
  rw [← Complex.ofReal_eq_zero, h0, mul_eq_zero, or_iff_right hscale_ne,
    dftMatrix2D_mulVec_dc_eq_zero_iff hN₁ v]

/-- **Continuous-to-Discrete Frobenius-to-$\ell_2$ Norm Equivalence**:
under `h : HasOnGridDistinctVisibilities p lam z L N₁`, odd $N_1$, and zero pixel mean
$\sum_l v_l = 0$, the scaled squared Frobenius norm of the continuous interferometric matrix of
`trigInterp2D L N₁ v` equals $\|\boldsymbol{R}_{\overline{\mathcal{V}}_0} \boldsymbol{F} v\|_2^2$.
-/
theorem inv_sq_shannonScale_mul_frobNorm_sq_interferometricMatrix_trigInterp2D {Q : ℕ}
    {p : Fin Q → Plane2D} {lam z L : ℝ} {N₁ : ℕ}
    (h : HasOnGridDistinctVisibilities p lam z L N₁) (hOdd : Odd N₁)
    {v : Fin N₁ × Fin N₁ → ℝ} (hsum : ∑ l : Fin N₁ × Fin N₁, v l = 0) :
    (1 / shannonScale L (N₁ * N₁) ^ 2) *
        frobNorm (interferometricMatrix p lam z (trigInterp2D L N₁ v)) ^ 2 =
      restrictedCNormSq (offDiagVisIndexSet (visGridIndex h))
        (dftMatrix2D N₁ *ᵥ fun l ↦ (v l : ℂ)) := by
  have hϖ : shannonScale L (N₁ * N₁) ≠ 0 :=
    (shannonScale_pos h.fovLength_pos.ne' (Nat.mul_pos h.gridSize_pos h.gridSize_pos)).ne'
  have hdc : (dftMatrix2D N₁ *ᵥ fun l ↦ (v l : ℂ)) (⟨0, h.gridSize_pos⟩, ⟨0, h.gridSize_pos⟩) =
      0 := (dftMatrix2D_mulVec_dc_eq_zero_iff h.gridSize_pos v).mpr hsum
  rw [interferometricMatrix_trigInterp2D_eq_discreteInterferoMatrix h hOdd v, sq_frobNorm]
  exact h.hasDistinctOnGridVisibilities.inv_sq_mul_frobNormSq_discreteInterferoMatrix hϖ hdc
end PaleyWienerAndTrigBridge

/-! ### 4. Unified 2-D `HasVisibilityRIP` Criterion and Concrete Witnesses -/

section VisibilityRIPWitnesses
private lemma sum_norm_sq_dftMatrix2D_mulVec (N₁ : ℕ) (v : Fin N₁ × Fin N₁ → ℝ) :
    (∑ l : Fin N₁ × Fin N₁, ‖(dftMatrix2D N₁ *ᵥ fun i ↦ (v i : ℂ)) l‖ ^ 2) =
      Matrix.vecL2NormSq v := by
  let w : Fin N₁ × Fin N₁ → ℂ := fun i ↦ (v i : ℂ)
  let u : Fin N₁ × Fin N₁ → ℂ := dftMatrix2D N₁ *ᵥ w
  have hparseval : dotProduct (star u) u = dotProduct (star w) w := by
    rw [Matrix.star_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul,
      conjTranspose_mul_dftMatrix2D, Matrix.vecMul_one]
  have hlhs : (dotProduct (star u) u).re = ∑ l : Fin N₁ × Fin N₁, ‖u l‖ ^ 2 := by
    simp only [dotProduct, Pi.star_apply, Complex.re_sum]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.ofReal_re,
      Complex.normSq_eq_norm_sq]
  have hrhs : (dotProduct (star w) w).re = Matrix.vecL2NormSq v := by
    rw [Matrix.vecL2NormSq_def]
    simp only [dotProduct, Pi.star_apply, Complex.re_sum, w]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul, Complex.ofReal_re, sq]
  exact hlhs ▸ hrhs ▸ congrArg Complex.re hparseval

private lemma norm_dftMatrix2D_entry (N₁ : ℕ) (l i : Fin N₁ × Fin N₁) :
    ‖dftMatrix2D N₁ l i‖ = (N₁ : ℝ)⁻¹ := by
  have h1 (a b : Fin N₁) : ‖dftMatrix1D N₁ a b‖ = (Real.sqrt N₁)⁻¹ := by
    rw [dftMatrix1D_apply, norm_mul, norm_inv, Complex.norm_real,
      Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    have hexp : -Complex.I * (2 * Real.pi * (a.1 : ℝ) * (b.1 : ℝ) / (N₁ : ℝ)) =
        ((-2 * Real.pi * (a.1 : ℝ) * (b.1 : ℝ) / (N₁ : ℝ) : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [hexp, Complex.norm_exp_ofReal_mul_I, mul_one]
  rw [dftMatrix2D_apply, norm_mul, h1, h1, ← mul_inv, Real.mul_self_sqrt (Nat.cast_nonneg N₁)]

/-- **Unified Parseval and Cauchy–Schwarz Criterion for 2-D DFT `HasVisibilityRIP`**:
if $N_1^2 \le (1 + \delta)|V_0|$ and $(1 - \delta)|V_0| + |V_0^{\mathrm{c}}| K_0 \le N_1^2$, then
`dftMatrix2D N₁` satisfies `HasVisibilityRIP (dftMatrix2D N₁) V₀ K₀ δ`. -/
theorem hasVisibilityRIP_dftMatrix2D_of_compl_card {N₁ : ℕ} (hN₁ : 0 < N₁)
    {V₀ : Finset (Fin N₁ × Fin N₁)} (hV₀ : 0 < V₀.card) {K₀ : ℕ} {δ : ℝ} (hδ : 0 < δ)
    (hup : (N₁ * N₁ : ℝ) ≤ (1 + δ) * (V₀.card : ℝ))
    (hlo : (1 - δ) * (V₀.card : ℝ) + (V₀ᶜ.card * K₀ : ℝ) ≤ (N₁ * N₁ : ℝ)) :
    HasVisibilityRIP (dftMatrix2D N₁) V₀ K₀ δ := by
  have hV₀_pos : (0 : ℝ) < V₀.card := Nat.cast_pos.mpr hV₀
  have hN₁_pos : (0 : ℝ) < N₁ := Nat.cast_pos.mpr hN₁
  have hN_pos : (0 : ℝ) < (N₁ * N₁ : ℝ) := mul_pos hN₁_pos hN₁_pos
  rw [hasVisibilityRIP_iff]; refine ⟨hδ, Finset.card_pos.mp hV₀, fun v hv ↦ ?_⟩
  let u : Fin N₁ × Fin N₁ → ℂ := dftMatrix2D N₁ *ᵥ fun i ↦ (v i : ℂ)
  have hsplit : (∑ l ∈ V₀, ‖u l‖ ^ 2) + (∑ l ∈ V₀ᶜ, ‖u l‖ ^ 2) = Matrix.vecL2NormSq v :=
    (Finset.sum_add_sum_compl V₀ _).trans (sum_norm_sq_dftMatrix2D_mulVec N₁ v)
  have hcard : (Fintype.card (Fin N₁ × Fin N₁) : ℝ) = (N₁ * N₁ : ℝ) := by simp [Fintype.card_prod]
  have hpt_le (l : Fin N₁ × Fin N₁) :
      ‖u l‖ ^ 2 ≤ (K₀ : ℝ) / (N₁ * N₁ : ℝ) * Matrix.vecL2NormSq v := by
    rcases hv with ⟨S, hScard, hvS⟩
    have hul : u l = ∑ i ∈ S, dftMatrix2D N₁ l i * (v i : ℂ) := by
      simp only [u, Matrix.mulVec, dotProduct]
      exact (Finset.sum_subset (Finset.subset_univ S) fun i _ hiS ↦ by simp [hvS i hiS]).symm
    have hnorm_le : ‖u l‖ ≤ (N₁ : ℝ)⁻¹ * ∑ i ∈ S, (1 : ℝ) * |v i| := by
      rw [hul]
      calc ‖∑ i ∈ S, dftMatrix2D N₁ l i * (v i : ℂ)‖
          ≤ ∑ i ∈ S, ‖dftMatrix2D N₁ l i * (v i : ℂ)‖ := norm_sum_le S _
        _ = (N₁ : ℝ)⁻¹ * ∑ i ∈ S, (1 : ℝ) * |v i| := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [norm_mul, norm_dftMatrix2D_entry N₁ l i, Complex.norm_real, Real.norm_eq_abs,
              one_mul]
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq S (fun _ ↦ (1 : ℝ)) (fun i ↦ |v i|)
    have hS_v : (∑ i ∈ S, |v i| ^ 2) ≤ Matrix.vecL2NormSq v := by
      rw [Matrix.vecL2NormSq_def]; simp_rw [sq_abs]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S) fun _ _ _ ↦ sq_nonneg _
    have hS_1 : (∑ _i ∈ S, (1 : ℝ) ^ 2) ≤ (K₀ : ℝ) := by
      simp only [one_pow, Finset.sum_const, nsmul_eq_mul, mul_one]; exact Nat.cast_le.mpr hScard
    have hsq1 : ‖u l‖ ^ 2 ≤ ((N₁ : ℝ)⁻¹) ^ 2 * (∑ i ∈ S, (1 : ℝ) * |v i|) ^ 2 := by
      nlinarith [mul_self_le_mul_self (norm_nonneg _) hnorm_le]
    have hsq2 : (∑ i ∈ S, (1 : ℝ) * |v i|) ^ 2 ≤ (K₀ : ℝ) * Matrix.vecL2NormSq v :=
      hcs.trans (mul_le_mul hS_1 hS_v (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
        (Nat.cast_nonneg K₀))
    calc ‖u l‖ ^ 2
        ≤ ((N₁ : ℝ)⁻¹) ^ 2 * ((K₀ : ℝ) * Matrix.vecL2NormSq v) :=
          hsq1.trans (mul_le_mul_of_nonneg_left hsq2 (sq_nonneg _))
      _ = (K₀ : ℝ) / (N₁ * N₁ : ℝ) * Matrix.vecL2NormSq v := by field_simp [hN₁_pos.ne']
  have hcompl_le :
      (N₁ * N₁ : ℝ) * (∑ l ∈ V₀ᶜ, ‖u l‖ ^ 2) ≤ (V₀ᶜ.card * K₀ : ℝ) * Matrix.vecL2NormSq v := by
    have hsum_c : (∑ l ∈ V₀ᶜ, ‖u l‖ ^ 2) ≤
        (V₀ᶜ.card : ℝ) * ((K₀ : ℝ) / (N₁ * N₁ : ℝ) * Matrix.vecL2NormSq v) := by
      simpa [nsmul_eq_mul] using Finset.sum_le_card_nsmul V₀ᶜ (fun l ↦ ‖u l‖ ^ 2) _
        fun l _ ↦ hpt_le l
    have hmul := mul_le_mul_of_nonneg_left hsum_c hN_pos.le
    have hrhs : (N₁ * N₁ : ℝ) * ((V₀ᶜ.card : ℝ) *
        ((K₀ : ℝ) / (N₁ * N₁ : ℝ) * Matrix.vecL2NormSq v)) =
        (V₀ᶜ.card * K₀ : ℝ) * Matrix.vecL2NormSq v := by field_simp [hN_pos.ne']
    exact hrhs ▸ hmul
  rw [visibilitySampleNormSq_def, hcard]
  constructor
  · rw [le_inv_mul_iff₀' hV₀_pos]; nlinarith [Matrix.vecL2NormSq_nonneg v]
  · rw [inv_mul_le_iff₀' hV₀_pos]
    have hcompl_nn : 0 ≤ ∑ l ∈ V₀ᶜ, ‖u l‖ ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    nlinarith [Matrix.vecL2NormSq_nonneg v]

/-- Concrete planar 3-core MCF arrangement $\{(0, 0), (1, 0), (0, 1)\} \subset \mathbb{R}^2$. -/
noncomputable def planarThreeCorePos : Fin 3 → Plane2D :=
  ![WithLp.toLp 2 ![0, 0], WithLp.toLp 2 ![1, 0], WithLp.toLp 2 ![0, 1]]

lemma planarThreeCorePos_def :
    planarThreeCorePos =
      ![WithLp.toLp 2 ![0, 0], WithLp.toLp 2 ![1, 0], WithLp.toLp 2 ![0, 1]] := by rfl

private def threeCoreGridMap : Fin 3 → Fin 3 → Fin 3 × Fin 3
  | 1, 0 => (1, 0)
  | 0, 1 => (2, 0)
  | 2, 0 => (0, 1)
  | 0, 2 => (0, 2)
  | 1, 2 => (1, 2)
  | 2, 1 => (2, 1)
  | _, _ => (0, 0)

private lemma visibility_planarThreeCorePos_eq (j k : Fin 3) :
    visibility planarThreeCorePos 1 1 j k = freqGridPoint 1 3 (threeCoreGridMap j k) := by
  fin_cases j <;> fin_cases k <;>
    (ext i; fin_cases i <;>
      simp [visibility_apply, planarThreeCorePos_def, freqGridPoint_def, threeCoreGridMap,
        gridSignedCoord_def])

private lemma threeCoreGridMap_ne_dc :
    ∀ j k : Fin 3, j ≠ k → threeCoreGridMap j k ≠ (0, 0) := by decide

private lemma threeCoreGridMap_inj_offDiag :
    ∀ p₁ p₂ : Fin 3 × Fin 3, p₁.1 ≠ p₁.2 → p₂.1 ≠ p₂.2 →
      threeCoreGridMap p₁.1 p₁.2 = threeCoreGridMap p₂.1 p₂.2 → p₁ = p₂ := by decide

/-- The planar 3-core MCF arrangement `planarThreeCorePos` satisfies
`HasOnGridDistinctVisibilities` at $\lambda = z = L = 1$ and $N_1 = 3$. -/
theorem hasOnGridDistinctVisibilities_planarThreeCorePos :
    HasOnGridDistinctVisibilities planarThreeCorePos 1 1 1 3 := by
  refine ⟨zero_lt_one, by decide, fun j k hjk ↦ ⟨?_, threeCoreGridMap j k,
    visibility_planarThreeCorePos_eq j k⟩, fun p₁ p₂ hp₁ hp₂ heq ↦ ?_⟩
  · rw [visibility_planarThreeCorePos_eq j k]; intro h0
    have hdc : freqGridPoint 1 3 (0, 0) = 0 := freqGridPoint_dc 1 (by decide)
    exact threeCoreGridMap_ne_dc j k hjk (freqGridPoint_injective one_ne_zero 3 (h0.trans hdc.symm))
  · rw [visibility_planarThreeCorePos_eq, visibility_planarThreeCorePos_eq] at heq
    exact threeCoreGridMap_inj_offDiag p₁ p₂ hp₁ hp₂ (freqGridPoint_injective one_ne_zero 3 heq)

/-- Concrete planar 3-core visibility RIP witness: `planarThreeCorePos` satisfies 2-sparse
`HasVisibilityRIP` on `dftMatrix2D 3` with distortion $\delta = 1/2$. -/
theorem hasVisibilityRIP_planarThreeCorePos :
    HasVisibilityRIP (dftMatrix2D 3)
      (offDiagVisIndexSet (visGridIndex hasOnGridDistinctVisibilities_planarThreeCorePos))
      2 (1 / 2) := by
  set h3 := hasOnGridDistinctVisibilities_planarThreeCorePos
  set V₀ := offDiagVisIndexSet (visGridIndex h3)
  have hcard : V₀.card = 6 := by
    simpa using h3.hasDistinctOnGridVisibilities.card_offDiagVisIndexSet
  have hcompl : V₀ᶜ.card = 3 := by
    rw [Finset.card_compl, Fintype.card_prod, Fintype.card_fin, hcard]
  refine hasVisibilityRIP_dftMatrix2D_of_compl_card (by decide) (by omega) (by norm_num) ?_ ?_
  · rw [hcard]; norm_num
  · rw [hcard, hcompl]; norm_num

private def zmodToFin (p : ℕ) [NeZero p] (x : ZMod p) : Fin p := ⟨x.val, x.val_lt⟩

private lemma natCast_zmodToFin (p : ℕ) [NeZero p] (x : ZMod p) :
    ((zmodToFin p x).1 : ZMod p) = x := ZMod.natCast_zmod_val x

private lemma zmodToFin_natCast_fin (p : ℕ) [NeZero p] (j : Fin p) :
    zmodToFin p (j.1 : ZMod p) = j := by
  ext; simp [zmodToFin, ZMod.val_natCast, Nat.mod_eq_of_lt j.2]

private lemma zmodToFin_neg (p : ℕ) [NeZero p] (x : ZMod p) :
    zmodToFin p (-x) = dftConjIdx1D p (zmodToFin p x) := by
  ext; by_cases hx : x = 0
  · subst hx; simp [zmodToFin, dftConjIdx1D_def]
  · have hval : x.val ≠ 0 := fun h0 ↦ hx (by rw [← ZMod.natCast_zmod_val x, h0, Nat.cast_zero])
    simp [zmodToFin, dftConjIdx1D_def, hval, ZMod.neg_val, hx]

private lemma zmod_mul_left_cancel {p : ℕ} [NeZero p] (hp : p.Prime) {a b c : ZMod p}
    (ha : a ≠ 0) (h : a * b = a * c) : b = c := by
  have h0 : a * (b - c) = 0 := by linear_combination h
  have hdvd : p ∣ a.val * (b - c).val := Nat.dvd_of_mod_eq_zero (by
    simpa [ZMod.val_mul, ZMod.val_zero] using congrArg ZMod.val h0)
  rcases hp.dvd_mul.mp hdvd with ha_dvd | hbc_dvd
  · exact (ha (by
      rw [← ZMod.natCast_zmod_val a, Nat.eq_zero_of_dvd_of_lt ha_dvd a.val_lt, Nat.cast_zero])).elim
  · refine sub_eq_zero.mp ?_
    rw [← ZMod.natCast_zmod_val (b - c),
      Nat.eq_zero_of_dvd_of_lt hbc_dvd (b - c).val_lt, Nat.cast_zero]

private def primeQuadVisMap (p : ℕ) [NeZero p] (j k : Fin p) : Fin p × Fin p :=
  (zmodToFin p ((j.1 : ZMod p) - (k.1 : ZMod p)),
    zmodToFin p ((j.1 : ZMod p) ^ 2 - (k.1 : ZMod p) ^ 2))

private lemma primeQuadVisMap_props {p : ℕ} [NeZero p] (hp : p.Prime) (hp3 : 3 ≤ p) :
    HasDistinctOnGridVisibilities (⟨0, by omega⟩, ⟨0, by omega⟩) (primeQuadVisMap p) ∧
      IsConjSymmVisMap (dftConjIdx2D p) (primeQuadVisMap p) := by
  refine ⟨hasDistinctOnGridVisibilities_iff.mpr
    ⟨fun j ↦ ?_, fun j k hjk hdc ↦ ?_, fun p₁ p₂ hp₁ _hp₂ heq ↦ ?_⟩, fun j k _ ↦ ?_⟩
  · ext <;> simp [primeQuadVisMap, zmodToFin]
  · have h1 : (((primeQuadVisMap p j k).1).1 : ZMod p) = 0 := by
      have := congrArg Prod.fst hdc; simp [this]
    have hsub : (j.1 : ZMod p) - (k.1 : ZMod p) = 0 := by
      simpa [primeQuadVisMap, natCast_zmodToFin] using h1
    exact hjk
      (by rw [← zmodToFin_natCast_fin p j, ← zmodToFin_natCast_fin p k, sub_eq_zero.mp hsub])
  · have h1 := congrArg (fun x : Fin p × Fin p ↦ (x.1.1 : ZMod p)) heq
    have h2 := congrArg (fun x : Fin p × Fin p ↦ (x.2.1 : ZMod p)) heq
    simp only [primeQuadVisMap, natCast_zmodToFin] at h1 h2
    have hdiff_ne : (p₁.1.1 : ZMod p) - (p₁.2.1 : ZMod p) ≠ 0 := fun h0 ↦ hp₁
      (by rw [← zmodToFin_natCast_fin p p₁.1, ← zmodToFin_natCast_fin p p₁.2, sub_eq_zero.mp h0])
    have hmul : ((p₁.1.1 : ZMod p) - (p₁.2.1 : ZMod p)) * ((p₁.1.1 : ZMod p) + (p₁.2.1 : ZMod p)) =
        ((p₁.1.1 : ZMod p) - (p₁.2.1 : ZMod p)) * ((p₂.1.1 : ZMod p) + (p₂.2.1 : ZMod p)) := by
      calc ((p₁.1.1 : ZMod p) - (p₁.2.1 : ZMod p)) * ((p₁.1.1 : ZMod p) + (p₁.2.1 : ZMod p))
          = (p₁.1.1 : ZMod p) ^ 2 - (p₁.2.1 : ZMod p) ^ 2 := by ring
        _ = (p₂.1.1 : ZMod p) ^ 2 - (p₂.2.1 : ZMod p) ^ 2 := h2
        _ = ((p₂.1.1 : ZMod p) - (p₂.2.1 : ZMod p)) *
            ((p₂.1.1 : ZMod p) + (p₂.2.1 : ZMod p)) := by ring
        _ = ((p₁.1.1 : ZMod p) - (p₁.2.1 : ZMod p)) *
            ((p₂.1.1 : ZMod p) + (p₂.2.1 : ZMod p)) := by rw [h1]
    have hsum := zmod_mul_left_cancel hp hdiff_ne hmul
    have htwo_ne : (2 : ZMod p) ≠ 0 := by
      intro h20
      have hval := congrArg ZMod.val h20
      rw [show (2 : ZMod p) = ((2 : ℕ) : ZMod p) by norm_num, ZMod.val_natCast,
        Nat.mod_eq_of_lt (by omega : 2 < p), ZMod.val_zero] at hval
      omega
    have ha : (p₁.1.1 : ZMod p) = (p₂.1.1 : ZMod p) :=
      zmod_mul_left_cancel hp htwo_ne (by linear_combination h1 + hsum)
    have hb : (p₁.2.1 : ZMod p) = (p₂.2.1 : ZMod p) :=
      zmod_mul_left_cancel hp htwo_ne (by linear_combination hsum - h1)
    exact Prod.ext
      (by rw [← zmodToFin_natCast_fin p p₁.1, ← zmodToFin_natCast_fin p p₂.1, ha])
      (by rw [← zmodToFin_natCast_fin p p₁.2, ← zmodToFin_natCast_fin p p₂.2, hb])
  · simp only [primeQuadVisMap, dftConjIdx2D_def, ← zmodToFin_neg]
    congr 2 <;> ring

/-- **Arbitrary-Sparsity Conjugate-Symmetric 2-D DFT Visibility RIP Witness**:
for every sparsity level $K_0 \in \mathbb{N}$, there exist an odd integer $Q \ge 3$ and a
conjugate-symmetric distinct on-grid visibility map $\bar{l}$ on `Fin Q × Fin Q` whose
off-diagonal visibility set satisfies `HasVisibilityRIP (dftMatrix2D Q) V₀ K₀ (1 / 2)`. -/
theorem exists_conjSymm_hasVisibilityRIP_dftMatrix2D (K₀ : ℕ) :
    ∃ (Q : ℕ) (hQ : 3 ≤ Q) (lBar : Fin Q → Fin Q → Fin Q × Fin Q),
      Odd Q ∧
      HasDistinctOnGridVisibilities (⟨0, by omega⟩, ⟨0, by omega⟩) lBar ∧
      IsConjSymmVisMap (dftConjIdx2D Q) lBar ∧
      HasVisibilityRIP (dftMatrix2D Q) (offDiagVisIndexSet lBar) K₀ (1 / 2) := by
  rcases Nat.exists_infinite_primes (max 3 (2 * K₀)) with ⟨p, hp_max, hp_prime⟩
  have hp3 : 3 ≤ p := (le_max_left 3 (2 * K₀)).trans hp_max
  have hpK : 2 * K₀ ≤ p := (le_max_right 3 (2 * K₀)).trans hp_max
  have hp_pos : 0 < p := by omega
  have hp_odd : Odd p := hp_prime.odd_of_ne_two (by omega)
  let lBar : Fin p → Fin p → Fin p × Fin p := @primeQuadVisMap p ⟨hp_pos.ne'⟩
  obtain ⟨hdist, hcs⟩ := @primeQuadVisMap_props p ⟨hp_pos.ne'⟩ hp_prime hp3
  have hrip : HasVisibilityRIP (dftMatrix2D p) (offDiagVisIndexSet lBar) K₀ (1 / 2) := by
    set V₀ := offDiagVisIndexSet lBar
    have hcard : V₀.card = p * (p - 1) := hdist.card_offDiagVisIndexSet
    have hV₀_pos : 0 < V₀.card := by rw [hcard]; exact Nat.mul_pos hp_pos (by omega)
    have hcompl : V₀ᶜ.card = p := by
      rw [Finset.card_compl, Fintype.card_prod, Fintype.card_fin, hcard]
      refine Nat.sub_eq_of_eq_add ?_
      rcases p with _ | m
      · omega
      · simp only [Nat.add_sub_cancel]; ring
    have hp_sub : ((p - 1 : ℕ) : ℝ) = (p : ℝ) - 1 := by
      simpa using Nat.cast_sub (R := ℝ) (by omega : 1 ≤ p)
    refine hasVisibilityRIP_dftMatrix2D_of_compl_card hp_pos hV₀_pos (by norm_num) ?_ ?_
    · rw [hcard, Nat.cast_mul, hp_sub]
      have hp3_r : (3 : ℝ) ≤ (p : ℝ) := Nat.ofNat_le_cast.mpr hp3
      nlinarith
    · rw [hcard, hcompl, Nat.cast_mul, hp_sub]
      have hpK_r : (2 : ℝ) * (K₀ : ℝ) ≤ (p : ℝ) := by exact_mod_cast hpK
      nlinarith [Nat.cast_nonneg (α := ℝ) p]
  exact ⟨p, hp3, lBar, hp_odd, hdist, hcs, hrip⟩
end VisibilityRIPWitnesses

end Papers.arxiv_2306_12698
