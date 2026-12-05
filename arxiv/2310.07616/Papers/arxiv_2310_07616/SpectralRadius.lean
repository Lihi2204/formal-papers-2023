module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Swati Patel, Patrick De Leenheer, "On the
   spectral radius properties of a key matrix in periodic impulse control", arXiv:2310.07616,
   https://arxiv.org/abs/2310.07616. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.Analysis.Normed.Algebra.Spectrum
public import Papers.arxiv_2310_07616.DiagonallySymmetrizable

import PaperLib.Analysis.Complex.UnitDiskStability
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import TauCeti.Analysis.Matrix.Spectrum
import TauCeti.Analysis.Normed.Algebra.Exponential
import TauCeti.Analysis.Normed.Algebra.MatrixExponential

/-!
# Matrix Spectral Radius, Rayleigh Quotients, and Impulsive Floquet Monodromy

Formalization of the matrix spectral radius `matSpectralRadius`, its similarity and cyclic-product
invariance (`r(A B) = r(B A)`), diagonal/triangular/Hermitian spectral evaluations, Rayleigh
quotient variational formula, Schur-stability exponential decay, and the impulsive differential
equation / `(τ + 1)`-periodic Floquet reformulation from Section 2.1 of Swati Patel and
Patrick De Leenheer, *"On the spectral radius properties of a key matrix in periodic impulse
control"* (`arXiv:2310.07616`).

## Main declarations

* `Papers.arxiv_2310_07616.matSpectralRadius`,
  `Papers.arxiv_2310_07616.matSpectralRadius_def`,
  `Papers.arxiv_2310_07616.matSpectralRadius_nonneg`,
  `Papers.arxiv_2310_07616.matSpectralRadius_eq_sSup`,
  `Papers.arxiv_2310_07616.matSpectralRadius_eq_of_charpoly_eq`,
  `Papers.arxiv_2310_07616.matSpectralRadius_units_conj'`,
  `Papers.arxiv_2310_07616.matSpectralRadius_conj_of_isUnit`,
  `Papers.arxiv_2310_07616.matSpectralRadius_mul_comm`,
  `Papers.arxiv_2310_07616.matSpectralRadius_transpose`,
  `Papers.arxiv_2310_07616.matSpectralRadius_diagonal`,
  `Papers.arxiv_2310_07616.matSpectralRadius_of_isUpperTriangular`,
  `Papers.arxiv_2310_07616.matSpectralRadius_of_isLowerTriangular`:
  spectral radius of real matrices, characteristic-polynomial and cyclic invariance, and evaluation
  on diagonal and triangular matrices.
* `Papers.arxiv_2310_07616.matSpectralRadius_isHermitian_eq`,
  `Papers.arxiv_2310_07616.matSpectralRadius_posSemidef_eq_largestEigenvalue`,
  `Papers.arxiv_2310_07616.largestEigenvalue_isHermitian_eq_iSup_dotProduct`,
  `Papers.arxiv_2310_07616.matSpectralRadius_posDef_eq_iSup_dotProduct`:
  Rayleigh quotient variational formulas for Hermitian and positive-definite matrices.
* `Papers.arxiv_2310_07616.exists_pow_bound_of_matSpectralRadius_lt_one`,
  `Papers.arxiv_2310_07616.exp_add_smul_matrix`,
  `Papers.arxiv_2310_07616.impulsiveTrajectory`,
  `Papers.arxiv_2310_07616.impulsiveTrajectory_zero`,
  `Papers.arxiv_2310_07616.hasDerivAt_impulsiveTrajectory`,
  `Papers.arxiv_2310_07616.tendsto_impulsiveTrajectory_left_and_jump`,
  `Papers.arxiv_2310_07616.repairedPeriodicGenerator`,
  `Papers.arxiv_2310_07616.principalFundMatrix`,
  `Papers.arxiv_2310_07616.principalFundMatrix_monodromy`,
  `Papers.arxiv_2310_07616.tendsto_impulsiveTrajectory_zero_of_matSpectralRadius_lt_one`,
  `Papers.arxiv_2310_07616.sourcePeriodicIntervals_overlap`:
  matrix exponential splitting, impulsive ODE trajectories, repaired `(τ + 1)`-periodic Floquet
  reformulation, monodromy matrix, asymptotic stability under `r(D e^{τ A}) < 1`, and
  interval-overlap witness.

## Source correspondence

* `Manuscript_arXiv.tex`:
  - Section 2.1 (Model `\label{model}`, footnotes 1 and 3): `matSpectralRadius`,
    `matSpectralRadius_mul_comm`, `impulsiveTrajectory`, `repairedPeriodicGenerator`,
    `principalFundMatrix`, `principalFundMatrix_monodromy`,
    `tendsto_impulsiveTrajectory_zero_of_matSpectralRadius_lt_one`,
    `sourcePeriodicIntervals_overlap`.
  - Section 3 (Rayleigh quotient for `D^{1/2} e^{τ \tilde A} D^{1/2}`):
    `matSpectralRadius_posDef_eq_iSup_dotProduct`.
  - Section 6 (triangular spectral radius): `matSpectralRadius_of_isUpperTriangular`,
    `matSpectralRadius_of_isLowerTriangular`.

## Formalization Notes

* Section 2.1 (lines 128–137): the piecewise definition of `B(t)` uses intervals `[nτ, nτ + 1)`
  and `[nτ + 1, (n + 1)τ + 1)`, which overlap on `(max 1 τ, τ + 1)` for every `τ > 0`
  (`sourcePeriodicIntervals_overlap`); `repairedPeriodicGenerator` uses `[n(τ + 1), n(τ + 1) + 1)`
  and `[n(τ + 1) + 1, (n + 1)(τ + 1))`.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2310_07616

open Filter Matrix Polynomial Set Topology
open scoped ENNReal InnerProductSpace Matrix NNReal

/-! ### 1. Matrix Spectral Radius and Invariance -/

section SpectralRadius

variable {N : ℕ}

/-- The spectral radius `r(M) = max { |λ| | λ is a complex eigenvalue of M }` of a real `N × N`
matrix `M`, defined as `(spectralRadius ℂ (M.map Complex.ofReal)).toReal`. -/
def matSpectralRadius (M : Matrix (Fin N) (Fin N) ℝ) : ℝ :=
  (spectralRadius ℂ (M.map Complex.ofReal)).toReal

/-- Definitional unfolding of `matSpectralRadius`. -/
theorem matSpectralRadius_def (M : Matrix (Fin N) (Fin N) ℝ) :
    matSpectralRadius M = (spectralRadius ℂ (M.map Complex.ofReal)).toReal := rfl

/-- The spectral radius `matSpectralRadius M` is always nonnegative. -/
theorem matSpectralRadius_nonneg (M : Matrix (Fin N) (Fin N) ℝ) :
    0 ≤ matSpectralRadius M :=
  ENNReal.toReal_nonneg

/-- On `Fin 0`, `matSpectralRadius M` vanishes. -/
@[simp]
theorem matSpectralRadius_fin_zero (M : Matrix (Fin 0) (Fin 0) ℝ) :
    matSpectralRadius M = 0 := by
  simp [matSpectralRadius]

private lemma spectrum_complex_eq_roots (M : Matrix (Fin N) (Fin N) ℝ) :
    spectrum ℂ (M.map Complex.ofReal) =
      {z : ℂ | (M.charpoly.map (Complex.ofRealHom : ℝ →+* ℂ)).IsRoot z} := by
  ext z
  change z ∈ spectrum ℂ (M.map (Complex.ofRealHom : ℝ →+* ℂ)) ↔
    (M.charpoly.map (Complex.ofRealHom : ℝ →+* ℂ)).IsRoot z
  rw [Matrix.mem_spectrum_iff_isRoot_charpoly, Matrix.charpoly_map]

/-- The complex `spectralRadius` of a finite matrix over `ℂ` is finite (`≠ ⊤`). -/
theorem spectralRadius_complex_ne_top (M : Matrix (Fin N) (Fin N) ℝ) :
    spectralRadius ℂ (M.map Complex.ofReal) ≠ ⊤ := by
  classical
  have hfin : (spectrum ℂ (M.map Complex.ofReal)).Finite :=
    (M.map Complex.ofReal).finite_spectrum
  let B : ℝ≥0 := hfin.toFinset.sup fun z : ℂ ↦ ‖z‖₊
  have hle : spectralRadius ℂ (M.map Complex.ofReal) ≤ (B : ℝ≥0∞) := by
    rw [spectralRadius_eq_of_unital]
    refine iSup₂_le fun z hz ↦ ?_
    exact ENNReal.coe_le_coe.mpr (Finset.le_sup (hfin.mem_toFinset.mpr hz))
  exact ne_top_of_le_ne_top ENNReal.coe_ne_top hle

/-- Exact `ENNReal.ofReal` lift of `matSpectralRadius M`. -/
theorem ofReal_matSpectralRadius (M : Matrix (Fin N) (Fin N) ℝ) :
    ENNReal.ofReal (matSpectralRadius M) = spectralRadius ℂ (M.map Complex.ofReal) :=
  ENNReal.ofReal_toReal (spectralRadius_complex_ne_top M)

/-- Every complex eigenvalue `μ` of `M` satisfies `‖μ‖ ≤ matSpectralRadius M`. -/
theorem norm_le_matSpectralRadius_of_mem_spectrum {M : Matrix (Fin N) (Fin N) ℝ} {μ : ℂ}
    (hμ : μ ∈ spectrum ℂ (M.map Complex.ofReal)) :
    ‖μ‖ ≤ matSpectralRadius M := by
  have hle : (‖μ‖₊ : ℝ≥0∞) ≤ spectralRadius ℂ (M.map Complex.ofReal) := by
    rw [spectralRadius_eq_of_unital]
    exact le_iSup₂ (f := fun k _ ↦ (‖k‖₊ : ℝ≥0∞)) μ hμ
  have hreal : ((‖μ‖₊ : ℝ≥0) : ℝ) ≤ (spectralRadius ℂ (M.map Complex.ofReal)).toReal :=
    ENNReal.toReal_le_of_le_ofReal (matSpectralRadius_nonneg M)
      (hle.trans_eq (ofReal_matSpectralRadius M).symm)
  simpa [matSpectralRadius] using hreal

/-- When `0 < N`, the spectral radius `matSpectralRadius M` is attained by some complex eigenvalue
of `M`. -/
theorem exists_mem_spectrum_norm_eq_matSpectralRadius (hN : 0 < N)
    (M : Matrix (Fin N) (Fin N) ℝ) :
    ∃ μ ∈ spectrum ℂ (M.map Complex.ofReal), ‖μ‖ = matSpectralRadius M := by
  classical
  have hne : (spectrum ℂ (M.map Complex.ofReal)).Nonempty := by
    have hdeg : (M.charpoly.map (Complex.ofRealHom : ℝ →+* ℂ)).natDegree = N := by
      rw [Polynomial.natDegree_map_eq_of_injective Complex.ofRealHom.injective,
        Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
    have hnpos : 0 < (M.charpoly.map (Complex.ofRealHom : ℝ →+* ℂ)).degree := by
      rw [Polynomial.degree_eq_natDegree
          (fun h ↦ by rw [h, Polynomial.natDegree_zero] at hdeg; omega), hdeg]
      exact_mod_cast hN
    obtain ⟨μ, hμ⟩ := IsAlgClosed.exists_root _ (ne_of_gt hnpos)
    refine ⟨μ, ?_⟩
    rw [spectrum_complex_eq_roots]
    exact hμ
  have hfin : (spectrum ℂ (M.map Complex.ofReal)).Finite :=
    (M.map Complex.ofReal).finite_spectrum
  obtain ⟨μ, hμ_mem, hmax⟩ :=
    hfin.toFinset.exists_max_image (fun z : ℂ ↦ ‖z‖) (hfin.toFinset_nonempty.mpr hne)
  have hμ : μ ∈ spectrum ℂ (M.map Complex.ofReal) := hfin.mem_toFinset.mp hμ_mem
  refine ⟨μ, hμ, le_antisymm (norm_le_matSpectralRadius_of_mem_spectrum hμ) ?_⟩
  have hsup : spectralRadius ℂ (M.map Complex.ofReal) ≤ ENNReal.ofReal ‖μ‖ := by
    rw [spectralRadius_eq_of_unital]
    refine iSup₂_le fun z hz ↦ ?_
    have hle := hmax z (hfin.mem_toFinset.mpr hz)
    simpa [← ENNReal.ofReal_coe_nnreal] using ENNReal.ofReal_le_ofReal hle
  exact ENNReal.toReal_le_of_le_ofReal (norm_nonneg μ) hsup

/-- When `0 < N`, `matSpectralRadius M` equals `sSup {‖μ‖ | μ ∈ spectrum ℂ (M.map Complex.ofReal)}`.
-/
theorem matSpectralRadius_eq_sSup (hN : 0 < N) (M : Matrix (Fin N) (Fin N) ℝ) :
    matSpectralRadius M = sSup ((fun z : ℂ ↦ ‖z‖) '' spectrum ℂ (M.map Complex.ofReal)) := by
  obtain ⟨μ, hμ, hnorm⟩ := exists_mem_spectrum_norm_eq_matSpectralRadius hN M
  apply le_antisymm
  · rw [← hnorm]
    refine le_csSup ((M.map Complex.ofReal).finite_spectrum.image _).bddAbove ⟨μ, hμ, rfl⟩
  · refine csSup_le ⟨‖μ‖, μ, hμ, rfl⟩ ?_
    rintro _ ⟨z, hz, rfl⟩
    exact norm_le_matSpectralRadius_of_mem_spectrum hz

/-- Strict upper bound characterization for `matSpectralRadius M` when `0 < r`. -/
theorem matSpectralRadius_lt_iff_forall_mem_spectrum {M : Matrix (Fin N) (Fin N) ℝ} {r : ℝ}
    (hr : 0 < r) :
    matSpectralRadius M < r ↔ ∀ μ ∈ spectrum ℂ (M.map Complex.ofReal), ‖μ‖ < r := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp only [matSpectralRadius_fin_zero, hr, true_iff]
    intro μ hμ
    rw [spectrum_complex_eq_roots] at hμ
    have hdeg : (M.charpoly.map (Complex.ofRealHom : ℝ →+* ℂ)).natDegree = 0 := by
      rw [Polynomial.natDegree_map_eq_of_injective Complex.ofRealHom.injective,
        Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
    have hmonic : (M.charpoly.map (Complex.ofRealHom : ℝ →+* ℂ)).Monic :=
      M.charpoly_monic.map _
    have h1 : M.charpoly.map (Complex.ofRealHom : ℝ →+* ℂ) = 1 :=
      Polynomial.eq_one_of_monic_natDegree_zero hmonic hdeg
    rw [h1, Set.mem_ofPred_eq, Polynomial.IsRoot.def, Polynomial.eval_one] at hμ
    exact absurd hμ one_ne_zero
  · constructor
    · exact fun hlt μ hμ ↦ (norm_le_matSpectralRadius_of_mem_spectrum hμ).trans_lt hlt
    · intro hlt
      obtain ⟨μ, hμ, hnorm⟩ := exists_mem_spectrum_norm_eq_matSpectralRadius hN M
      exact hnorm ▸ hlt μ hμ

/-- Non-strict upper bound characterization for `matSpectralRadius M` when `0 ≤ r`. -/
theorem matSpectralRadius_le_iff_forall_mem_spectrum {M : Matrix (Fin N) (Fin N) ℝ} {r : ℝ}
    (hr : 0 ≤ r) :
    matSpectralRadius M ≤ r ↔ ∀ μ ∈ spectrum ℂ (M.map Complex.ofReal), ‖μ‖ ≤ r := by
  constructor
  · exact fun hle μ hμ ↦ (norm_le_matSpectralRadius_of_mem_spectrum hμ).trans hle
  · intro hle
    rcases Nat.eq_zero_or_pos N with rfl | hN
    · simpa using hr
    · obtain ⟨μ, hμ, hnorm⟩ := exists_mem_spectrum_norm_eq_matSpectralRadius hN M
      exact hnorm ▸ hle μ hμ

/-- Matrices with equal characteristic polynomials have equal spectral radii. -/
theorem matSpectralRadius_eq_of_charpoly_eq {M₁ M₂ : Matrix (Fin N) (Fin N) ℝ}
    (hchar : M₁.charpoly = M₂.charpoly) :
    matSpectralRadius M₁ = matSpectralRadius M₂ := by
  have hspec : spectrum ℂ (M₁.map Complex.ofReal) = spectrum ℂ (M₂.map Complex.ofReal) := by
    rw [spectrum_complex_eq_roots, spectrum_complex_eq_roots, hchar]
  rw [matSpectralRadius_def, matSpectralRadius_def, spectralRadius_eq_of_unital,
    spectralRadius_eq_of_unital, hspec]

/-- Conjugation by an invertible matrix preserves `matSpectralRadius`. -/
theorem matSpectralRadius_units_conj' (P : (Matrix (Fin N) (Fin N) ℝ)ˣ)
    (M : Matrix (Fin N) (Fin N) ℝ) :
    matSpectralRadius ((P⁻¹ : Matrix (Fin N) (Fin N) ℝ) * M * (P : Matrix (Fin N) (Fin N) ℝ)) =
      matSpectralRadius M :=
  matSpectralRadius_eq_of_charpoly_eq (Matrix.charpoly_units_conj' P M)

/-- Conjugation by a unit `P` preserves `matSpectralRadius`. -/
theorem matSpectralRadius_conj_of_isUnit {P : Matrix (Fin N) (Fin N) ℝ} (hP : IsUnit P)
    (M : Matrix (Fin N) (Fin N) ℝ) :
    matSpectralRadius (P⁻¹ * M * P) = matSpectralRadius M := by
  obtain ⟨u, rfl⟩ := hP
  simpa using matSpectralRadius_units_conj' u M

/-- Cyclic product invariance of the spectral radius: `r(M₁ * M₂) = r(M₂ * M₁)`. -/
theorem matSpectralRadius_mul_comm (M₁ M₂ : Matrix (Fin N) (Fin N) ℝ) :
    matSpectralRadius (M₁ * M₂) = matSpectralRadius (M₂ * M₁) :=
  matSpectralRadius_eq_of_charpoly_eq (Matrix.charpoly_mul_comm M₁ M₂)

/-- Transposition preserves `matSpectralRadius`. -/
@[simp]
theorem matSpectralRadius_transpose (M : Matrix (Fin N) (Fin N) ℝ) :
    matSpectralRadius Mᵀ = matSpectralRadius M :=
  matSpectralRadius_eq_of_charpoly_eq M.charpoly_transpose

/-- For `0 < N`, the spectral radius of a diagonal matrix `diagonal d` equals `max_i |d i|`. -/
theorem matSpectralRadius_diagonal (hN : 0 < N) (d : Fin N → ℝ) :
    matSpectralRadius (diagonal d) =
      Finset.univ.sup' ⟨⟨0, hN⟩, Finset.mem_univ _⟩ fun i ↦ |d i| := by
  have hne : (Finset.univ : Finset (Fin N)).Nonempty := ⟨⟨0, hN⟩, Finset.mem_univ _⟩
  have hspec : spectrum ℂ ((diagonal d).map Complex.ofReal) =
      Set.range fun i : Fin N ↦ (d i : ℂ) := by
    rw [spectrum_complex_eq_roots]
    have hmap : (diagonal d).charpoly.map (Complex.ofRealHom : ℝ →+* ℂ) =
        ∏ i : Fin N, (Polynomial.X - Polynomial.C (d i : ℂ)) := by
      rw [Matrix.charpoly_diagonal, Polynomial.map_prod]
      refine Finset.prod_congr rfl fun i _ ↦ by simp
    ext z
    rw [Set.mem_ofPred_eq, Polynomial.IsRoot.def, hmap, Polynomial.eval_prod]
    simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C,
      Finset.prod_eq_zero_iff, Finset.mem_univ, true_and, sub_eq_zero, Set.mem_range]
    exact ⟨fun ⟨i, hi⟩ ↦ ⟨i, hi.symm⟩, fun ⟨i, hi⟩ ↦ ⟨i, hi.symm⟩⟩
  rw [matSpectralRadius_eq_sSup hN, hspec]
  have hset : (fun z : ℂ ↦ ‖z‖) '' Set.range (fun i : Fin N ↦ (d i : ℂ)) =
      Set.range (fun i : Fin N ↦ |d i|) := by
    ext r
    simp [Complex.norm_real, Real.norm_eq_abs]
  rw [hset]
  apply le_antisymm
  · refine csSup_le ⟨|d ⟨0, hN⟩|, ⟨0, hN⟩, rfl⟩ ?_
    rintro _ ⟨i, rfl⟩
    exact Finset.le_sup' (fun j ↦ |d j|) (Finset.mem_univ i)
  · refine Finset.sup'_le hne _ fun i _ ↦ ?_
    exact le_csSup (Set.finite_range _).bddAbove ⟨i, rfl⟩

/-- For `0 < N` and nonnegative diagonal entries `0 ≤ d i`, `matSpectralRadius (diagonal d)` equals
`max_i d i`. -/
theorem matSpectralRadius_diagonal_nonneg (hN : 0 < N) {d : Fin N → ℝ} (hd : ∀ i, 0 ≤ d i) :
    matSpectralRadius (diagonal d) = Finset.univ.sup' ⟨⟨0, hN⟩, Finset.mem_univ _⟩ d := by
  have hne : (Finset.univ : Finset (Fin N)).Nonempty := ⟨⟨0, hN⟩, Finset.mem_univ _⟩
  rw [matSpectralRadius_diagonal hN]
  apply le_antisymm
  · refine Finset.sup'_le hne _ fun i _ ↦ ?_
    rw [abs_of_nonneg (hd i)]
    exact Finset.le_sup' d (Finset.mem_univ i)
  · refine Finset.sup'_le hne _ fun i _ ↦ ?_
    rw [← abs_of_nonneg (hd i)]
    exact Finset.le_sup' (fun j ↦ |d j|) (Finset.mem_univ i)

/-- For `0 < N` and an upper-triangular matrix `M` (`M.BlockTriangular id`),
`matSpectralRadius M = max_i |M i i|`. -/
theorem matSpectralRadius_of_isUpperTriangular (hN : 0 < N) {M : Matrix (Fin N) (Fin N) ℝ}
    (hM : M.BlockTriangular id) :
    matSpectralRadius M = Finset.univ.sup' ⟨⟨0, hN⟩, Finset.mem_univ _⟩ fun i ↦ |M i i| := by
  rw [← matSpectralRadius_diagonal hN (fun i ↦ M i i)]
  refine matSpectralRadius_eq_of_charpoly_eq ?_
  rw [Matrix.charpoly_of_isUpperTriangular M hM, Matrix.charpoly_diagonal]

/-- For `0 < N` and a lower-triangular matrix `M` (`Mᵀ.BlockTriangular id`),
`matSpectralRadius M = max_i |M i i|`. -/
theorem matSpectralRadius_of_isLowerTriangular (hN : 0 < N) {M : Matrix (Fin N) (Fin N) ℝ}
    (hM : Mᵀ.BlockTriangular id) :
    matSpectralRadius M = Finset.univ.sup' ⟨⟨0, hN⟩, Finset.mem_univ _⟩ fun i ↦ |M i i| := by
  rw [← matSpectralRadius_transpose M, matSpectralRadius_of_isUpperTriangular hN hM]
  simp

end SpectralRadius

/-! ### 2. Hermitian Spectra, Rayleigh Quotients, and Positive-Definite Exponential Bounds -/

section Rayleigh

variable {N : ℕ}

/-- For `0 < N` and a real symmetric (`IsHermitian`) matrix `S`, `matSpectralRadius S` equals
`max_i |hS.eigenvalues i|`. -/
theorem matSpectralRadius_isHermitian_eq (hN : 0 < N) {S : Matrix (Fin N) (Fin N) ℝ}
    (hS : S.IsHermitian) :
    matSpectralRadius S =
      Finset.univ.sup' ⟨⟨0, hN⟩, Finset.mem_univ _⟩ fun i ↦ |hS.eigenvalues i| := by
  have hne : (Finset.univ : Finset (Fin N)).Nonempty := ⟨⟨0, hN⟩, Finset.mem_univ _⟩
  have hchar : (S.charpoly.map (Complex.ofRealHom : ℝ →+* ℂ)) =
      ∏ i : Fin N, (Polynomial.X - Polynomial.C (hS.eigenvalues i : ℂ)) := by
    rw [hS.charpoly_eq, Polynomial.map_prod]
    refine Finset.prod_congr rfl fun i _ ↦ by simp
  have hspec : spectrum ℂ (S.map Complex.ofReal) =
      Set.range fun i : Fin N ↦ (hS.eigenvalues i : ℂ) := by
    rw [spectrum_complex_eq_roots, hchar]
    ext z
    rw [Set.mem_ofPred_eq, Polynomial.IsRoot.def, Polynomial.eval_prod]
    simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C,
      Finset.prod_eq_zero_iff, Finset.mem_univ, true_and, sub_eq_zero, Set.mem_range]
    exact ⟨fun ⟨i, hi⟩ ↦ ⟨i, hi.symm⟩, fun ⟨i, hi⟩ ↦ ⟨i, hi.symm⟩⟩
  rw [matSpectralRadius_eq_sSup hN, hspec]
  have hset : (fun z : ℂ ↦ ‖z‖) '' Set.range (fun i : Fin N ↦ (hS.eigenvalues i : ℂ)) =
      Set.range (fun i : Fin N ↦ |hS.eigenvalues i|) := by
    ext r
    simp [Complex.norm_real, Real.norm_eq_abs]
  rw [hset]
  apply le_antisymm
  · refine csSup_le ⟨|hS.eigenvalues ⟨0, hN⟩|, ⟨0, hN⟩, rfl⟩ ?_
    rintro _ ⟨i, rfl⟩
    exact Finset.le_sup' (fun j ↦ |hS.eigenvalues j|) (Finset.mem_univ i)
  · refine Finset.sup'_le hne _ fun i _ ↦ ?_
    exact le_csSup (Set.finite_range _).bddAbove ⟨i, rfl⟩

/-- For `0 < N` and a positive semidefinite real matrix `S`, `matSpectralRadius S` equals
`largestEigenvalue S`. -/
theorem matSpectralRadius_posSemidef_eq_largestEigenvalue (hN : 0 < N)
    {S : Matrix (Fin N) (Fin N) ℝ} (hS : S.PosSemidef) :
    matSpectralRadius S = largestEigenvalue S := by
  have hne : (Finset.univ : Finset (Fin N)).Nonempty := ⟨⟨0, hN⟩, Finset.mem_univ _⟩
  have hspec : spectrum ℝ S = Set.range hS.isHermitian.eigenvalues :=
    hS.isHermitian.spectrum_real_eq_range_eigenvalues
  rw [matSpectralRadius_isHermitian_eq hN hS.isHermitian, largestEigenvalue_def, hspec]
  apply le_antisymm
  · refine Finset.sup'_le hne _ fun i _ ↦ ?_
    rw [abs_of_nonneg (hS.eigenvalues_nonneg i)]
    exact le_csSup (Set.finite_range _).bddAbove ⟨i, rfl⟩
  · refine csSup_le ⟨hS.isHermitian.eigenvalues ⟨0, hN⟩, ⟨0, hN⟩, rfl⟩ ?_
    rintro _ ⟨i, rfl⟩
    rw [← abs_of_nonneg (hS.eigenvalues_nonneg i)]
    exact Finset.le_sup' (fun j ↦ |hS.isHermitian.eigenvalues j|) (Finset.mem_univ i)

/-- **Rayleigh quotient formula** for a real symmetric (`IsHermitian`) matrix `S` with `0 < N`:
the largest eigenvalue equals the supremum of `x ⬝ᵥ (S *ᵥ x)` over unit vectors
`{x : Fin N → ℝ // x ⬝ᵥ x = 1}`. -/
theorem largestEigenvalue_isHermitian_eq_iSup_dotProduct (hN : 0 < N)
    {S : Matrix (Fin N) (Fin N) ℝ} (hS : S.IsHermitian) :
    largestEigenvalue S = ⨆ x : {x : Fin N → ℝ // x ⬝ᵥ x = 1}, x.1 ⬝ᵥ (S *ᵥ x.1) := by
  let _ : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin N)))
  let i₀ : Fin N := e 0
  have hlam : largestEigenvalue S = hS.eigenvalues i₀ := by
    rw [largestEigenvalue_def, hS.spectrum_real_eq_range_eigenvalues]
    apply le_antisymm
    · refine csSup_le (Set.range_nonempty _) ?_
      rintro _ ⟨j, rfl⟩
      rw [Matrix.IsHermitian.eigenvalues, Matrix.IsHermitian.eigenvalues]
      simpa [i₀, e] using hS.eigenvalues₀_antitone (Fin.zero_le (e.symm j))
    · exact le_csSup (Set.finite_range _).bddAbove ⟨i₀, rfl⟩
  let b := hS.eigenvectorBasis
  let x₀ : Fin N → ℝ := ⇑(b i₀)
  have hx₀_norm : x₀ ⬝ᵥ x₀ = 1 := by
    have hnorm := b.orthonormal.1 i₀
    have hsq1 : ‖b i₀‖ ^ 2 = 1 := by rw [hnorm, one_pow]
    rw [EuclideanSpace.norm_sq_eq] at hsq1
    have hsum : x₀ ⬝ᵥ x₀ = ∑ j : Fin N, ‖b i₀ j‖ ^ 2 := by
      rw [dotProduct]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp [x₀, Real.norm_eq_abs, sq]
    linarith [hsum, hsq1]
  have hx₀_val : x₀ ⬝ᵥ (S *ᵥ x₀) = hS.eigenvalues i₀ := by
    rw [show S *ᵥ x₀ = hS.eigenvalues i₀ • x₀ from hS.mulVec_eigenvectorBasis i₀,
      dotProduct_smul, hx₀_norm, smul_eq_mul, mul_one]
  have hquad : ∀ x : Fin N → ℝ, x ⬝ᵥ (S *ᵥ x) =
      ∑ j : Fin N, hS.eigenvalues j * (b.repr (WithLp.toLp 2 x) j) ^ 2 := by
    intro x
    let u : EuclideanSpace ℝ (Fin N) := WithLp.toLp 2 x
    have hrepr : u = ∑ j : Fin N, b.repr u j • b j := (b.sum_repr u).symm
    have hinner : ⟪u, S.toEuclideanLin u⟫_ℝ =
        ∑ j : Fin N, hS.eigenvalues j * (b.repr u j) ^ 2 := by
      conv_lhs => rw [hrepr]
      rw [hS.inner_toEuclideanLin_sum_smul_eigenvectorBasis]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp [Real.norm_eq_abs, sq_abs]
    have hlhs : ⟪u, S.toEuclideanLin u⟫_ℝ = x ⬝ᵥ (S *ᵥ x) := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]
      simp [u, Matrix.toLpLin_apply]
    exact hlhs.symm.trans hinner
  have hunit_sum : ∀ x : Fin N → ℝ, x ⬝ᵥ x = 1 →
      ∑ j : Fin N, (b.repr (WithLp.toLp 2 x) j) ^ 2 = 1 := by
    intro x hx
    let u : EuclideanSpace ℝ (Fin N) := WithLp.toLp 2 x
    have hparseval := b.sum_sq_norm_inner_right u
    simp_rw [← b.repr_apply_apply, Real.norm_eq_abs, sq_abs] at hparseval
    have hu : ‖u‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq]
      have hsum : ∑ i : Fin N, ‖u i‖ ^ 2 = x ⬝ᵥ x := by
        rw [dotProduct]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        simp [u, Real.norm_eq_abs, sq]
      rw [hsum, hx]
    linarith [hparseval, hu]
  have hupper : ∀ x : {x : Fin N → ℝ // x ⬝ᵥ x = 1}, x.1 ⬝ᵥ (S *ᵥ x.1) ≤ largestEigenvalue S := by
    intro x
    rw [hquad x.1, hlam]
    calc
      ∑ j : Fin N, hS.eigenvalues j * (b.repr (WithLp.toLp 2 x.1) j) ^ 2
          ≤ ∑ j : Fin N, hS.eigenvalues i₀ * (b.repr (WithLp.toLp 2 x.1) j) ^ 2 := by
          refine Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
          rw [Matrix.IsHermitian.eigenvalues, Matrix.IsHermitian.eigenvalues]
          simpa [i₀, e] using hS.eigenvalues₀_antitone (Fin.zero_le (e.symm j))
      _ = hS.eigenvalues i₀ * ∑ j : Fin N, (b.repr (WithLp.toLp 2 x.1) j) ^ 2 :=
          (Finset.mul_sum _ _ _).symm
      _ = hS.eigenvalues i₀ := by rw [hunit_sum x.1 x.2, mul_one]
  let _ : Nonempty {x : Fin N → ℝ // x ⬝ᵥ x = 1} := ⟨⟨x₀, hx₀_norm⟩⟩
  have hbdd : BddAbove (Set.range fun x : {x : Fin N → ℝ // x ⬝ᵥ x = 1} ↦ x.1 ⬝ᵥ (S *ᵥ x.1)) :=
    ⟨largestEigenvalue S, by rintro _ ⟨x, rfl⟩; exact hupper x⟩
  apply le_antisymm
  · rw [hlam, ← hx₀_val]
    exact le_ciSup hbdd ⟨x₀, hx₀_norm⟩
  · exact ciSup_le hupper

/-- **Rayleigh quotient formula** for a positive semidefinite real matrix `S` with `0 < N`:
`matSpectralRadius S = ⨆ x : {x : Fin N → ℝ // x ⬝ᵥ x = 1}, x.1 ⬝ᵥ (S *ᵥ x.1)`. -/
theorem matSpectralRadius_posSemidef_eq_iSup_dotProduct (hN : 0 < N)
    {S : Matrix (Fin N) (Fin N) ℝ} (hS : S.PosSemidef) :
    matSpectralRadius S = ⨆ x : {x : Fin N → ℝ // x ⬝ᵥ x = 1}, x.1 ⬝ᵥ (S *ᵥ x.1) := by
  rw [matSpectralRadius_posSemidef_eq_largestEigenvalue hN hS,
    largestEigenvalue_isHermitian_eq_iSup_dotProduct hN hS.isHermitian]

/-- **Rayleigh quotient formula** for a positive definite real matrix `S` with `0 < N`. -/
theorem matSpectralRadius_posDef_eq_iSup_dotProduct (hN : 0 < N)
    {S : Matrix (Fin N) (Fin N) ℝ} (hS : S.PosDef) :
    matSpectralRadius S = ⨆ x : {x : Fin N → ℝ // x ⬝ᵥ x = 1}, x.1 ⬝ᵥ (S *ᵥ x.1) :=
  matSpectralRadius_posSemidef_eq_iSup_dotProduct hN hS.posSemidef

end Rayleigh

/-! ### 3. Exponential Decay, Impulsive Trajectories, and Floquet Monodromy -/

section ImpulsiveFloquet

/-- If `matSpectralRadius M < 1`, then powers `M ^ n` decay exponentially in the Frobenius norm
(`Matrix.Norms.Frobenius`). -/
theorem exists_pow_bound_of_matSpectralRadius_lt_one {N : ℕ}
    {M : Matrix (Fin N) (Fin N) ℝ} (hM : matSpectralRadius M < 1) :
    ∃ C > 0, ∃ η ∈ Ioo (0 : ℝ) 1,
      ∀ k : ℕ, (let _ := Matrix.frobeniusNormedAddCommGroup (m := Fin N) (n := Fin N) (α := ℝ);
        ‖M ^ k‖ ≤ C * η ^ k) := by
  open scoped Matrix.Norms.Frobenius in
  have hspec : ∀ z : ℂ, Polynomial.aeval z M.charpoly = 0 → ‖z‖ < 1 := by
    intro z hz
    have hroot : (M.charpoly.map (Complex.ofRealHom : ℝ →+* ℂ)).IsRoot z := by
      rw [Polynomial.IsRoot.def]
      change (M.charpoly.map (algebraMap ℝ ℂ)).eval z = 0
      simpa [Polynomial.eval_map_algebraMap] using hz
    have hmem : z ∈ spectrum ℂ (M.map Complex.ofReal) := by
      rw [spectrum_complex_eq_roots]
      exact hroot
    exact (matSpectralRadius_lt_iff_forall_mem_spectrum zero_lt_one).mp hM z hmem
  have hschur : M.IsSchurStable :=
    (Matrix.isSchurStable_iff_charpoly_hasRootsInUnitDisk (A := M)).mpr hspec
  exact hschur.exists_frobenius_pow_bound

/-- If `matSpectralRadius M < 1`, then `M ^ k *ᵥ x₀ → 0` as `k → ∞` for every vector `x₀`. -/
theorem tendsto_pow_mulVec_zero_of_matSpectralRadius_lt_one {N : ℕ}
    {M : Matrix (Fin N) (Fin N) ℝ} (hM : matSpectralRadius M < 1) (x₀ : Fin N → ℝ) :
    Tendsto (fun k : ℕ ↦ M ^ k *ᵥ x₀) atTop (𝓝 0) := by
  open scoped Matrix.Norms.Frobenius in
  obtain ⟨C, hC, η, hη, hpow⟩ := exists_pow_bound_of_matSpectralRadius_lt_one hM
  have hC_mat : ∀ k : ℕ, ∀ i j : Fin N, |(M ^ k) i j| ≤ C * η ^ k := fun k i j ↦ by
    have hij := Matrix.norm_apply_le_frobenius_norm (M ^ k) i j
    simpa [Real.norm_eq_abs] using hij.trans (hpow k)
  rw [tendsto_pi_nhds]
  intro i
  have hbound : ∀ k : ℕ, ‖(M ^ k *ᵥ x₀) i‖ ≤ (C * ∑ j : Fin N, |x₀ j|) * η ^ k := fun k ↦ by
    rw [Real.norm_eq_abs, Matrix.mulVec, dotProduct]
    calc
      |∑ j : Fin N, (M ^ k) i j * x₀ j|
          ≤ ∑ j : Fin N, |(M ^ k) i j * x₀ j| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ j : Fin N, |(M ^ k) i j| * |x₀ j| := by
          refine Finset.sum_congr rfl fun j _ ↦ abs_mul _ _
      _ ≤ ∑ j : Fin N, (C * η ^ k) * |x₀ j| := by
          refine Finset.sum_le_sum fun j _ ↦ ?_
          exact mul_le_mul_of_nonneg_right (hC_mat k i j) (abs_nonneg _)
      _ = (C * ∑ j : Fin N, |x₀ j|) * η ^ k := by
          rw [← Finset.mul_sum]; ring
  have hzero : Tendsto (fun k : ℕ ↦ (C * ∑ j : Fin N, |x₀ j|) * η ^ k) atTop (𝓝 0) := by
    simpa using tendsto_const_nhds.mul (tendsto_pow_atTop_nhds_zero_of_lt_one hη.1.le hη.2)
  exact tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero (fun _ ↦ norm_nonneg _) hbound hzero)

/-- Closed-form solution `x(t)` of the periodic impulsive ODE `x'(t) = A x(t)` (`t ∉ ℕ • τ`),
`x(n τ⁺) = D x(n τ⁻)` (`x(0⁻) = x₀`): on `[n τ, (n + 1) τ)`,
`x(n τ + s) = exp (s • A) *ᵥ ((D * exp (τ • A)) ^ n *ᵥ (D *ᵥ x₀))`. -/
def impulsiveTrajectory {N : ℕ} (A D : Matrix (Fin N) (Fin N) ℝ) (τ : ℝ)
    (x₀ : Fin N → ℝ) (t : ℝ) : Fin N → ℝ :=
  let n : ℕ := ⌊t / τ⌋₊
  NormedSpace.exp ((t - (n : ℝ) * τ) • A) *ᵥ ((D * NormedSpace.exp (τ • A)) ^ n *ᵥ (D *ᵥ x₀))

/-- Definitional formula for `impulsiveTrajectory`. -/
theorem impulsiveTrajectory_def {N : ℕ} (A D : Matrix (Fin N) (Fin N) ℝ) (τ : ℝ)
    (x₀ : Fin N → ℝ) (t : ℝ) :
    impulsiveTrajectory A D τ x₀ t =
      NormedSpace.exp ((t - (⌊t / τ⌋₊ : ℝ) * τ) • A) *ᵥ
        ((D * NormedSpace.exp (τ • A)) ^ ⌊t / τ⌋₊ *ᵥ (D *ᵥ x₀)) := rfl

/-- Right-hand value of `impulsiveTrajectory` at `t = 0`: `x(0⁺) = D *ᵥ x₀`. -/
@[simp]
theorem impulsiveTrajectory_zero {N : ℕ} (A D : Matrix (Fin N) (Fin N) ℝ) (τ : ℝ)
    (x₀ : Fin N → ℝ) :
    impulsiveTrajectory A D τ x₀ 0 = D *ᵥ x₀ := by
  simp [impulsiveTrajectory_def]

private lemma natFloor_add_mul_of_mem_Ico {τ s : ℝ} (hτ : 0 < τ) (hs0 : 0 ≤ s) (hs1 : s < τ)
    (n : ℕ) :
    ⌊((n : ℝ) * τ + s) / τ⌋₊ = n := by
  have hdiv : ((n : ℝ) * τ + s) / τ = (n : ℝ) + s / τ := by field_simp [hτ.ne']
  rw [hdiv]
  have hge : (n : ℝ) ≤ (n : ℝ) + s / τ := le_add_of_nonneg_right (div_nonneg hs0 hτ.le)
  have hlt : (n : ℝ) + s / τ < (n : ℝ) + 1 := by linarith [(div_lt_one hτ).mpr hs1]
  exact (Nat.floor_eq_iff (by positivity)).mpr ⟨hge, by simpa using hlt⟩

/-- Evaluation of `impulsiveTrajectory` on the `n`-th inter-impulse interval `[n τ, (n + 1) τ)`.
-/
theorem impulsiveTrajectory_nat_mul_add {N : ℕ} (A D : Matrix (Fin N) (Fin N) ℝ) {τ s : ℝ}
    (hτ : 0 < τ) (hs0 : 0 ≤ s) (hs1 : s < τ) (x₀ : Fin N → ℝ) (n : ℕ) :
    impulsiveTrajectory A D τ x₀ ((n : ℝ) * τ + s) =
      NormedSpace.exp (s • A) *ᵥ ((D * NormedSpace.exp (τ • A)) ^ n *ᵥ (D *ᵥ x₀)) := by
  rw [impulsiveTrajectory_def, natFloor_add_mul_of_mem_Ico hτ hs0 hs1 n]
  simp only [add_sub_cancel_left]

section OperatorNormScope

open scoped Matrix.Norms.Operator

private lemma hasDerivAt_matrix_of_normed {N : ℕ} {f : ℝ → Matrix (Fin N) (Fin N) ℝ}
    {f' : Matrix (Fin N) (Fin N) ℝ} {t : ℝ}
    (h : @HasDerivAt ℝ _ (Matrix (Fin N) (Fin N) ℝ)
      Matrix.linftyOpNormedRing.toAddCommGroup
      (NormedAlgebra.toNormedSpace (Matrix (Fin N) (Fin N) ℝ)).toModule
      (Matrix.linftyOpTopologicalSpace (Fin N) (Fin N) ℝ) _ f f' t) :
    @HasDerivAt ℝ _ (Matrix (Fin N) (Fin N) ℝ)
      Matrix.addCommGroup Matrix.module instTopologicalSpaceMatrix _ f f' t := by
  let _ : ContinuousSMul ℝ (Matrix (Fin N) (Fin N) ℝ) := inferInstance
  let e : @ContinuousLinearMap ℝ ℝ _ _ (RingHom.id ℝ)
      (Matrix (Fin N) (Fin N) ℝ) (Matrix.linftyOpTopologicalSpace (Fin N) (Fin N) ℝ)
      Matrix.linftyOpNormedRing.toAddCommGroup.toAddCommMonoid
      (Matrix (Fin N) (Fin N) ℝ) instTopologicalSpaceMatrix
      Matrix.addCommGroup.toAddCommMonoid
      (NormedAlgebra.toNormedSpace (Matrix (Fin N) (Fin N) ℝ)).toModule Matrix.module :=
    { toFun := id
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      cont := by rw [Matrix.linftyOpTopologicalSpace_eq]; exact continuous_id }
  exact (ContinuousLinearMap.hasFDerivAt e).comp_hasDerivAt t h

/-- Exponential of a sum of real scalar multiples of a square real matrix splits as a product:
`NormedSpace.exp ((s + t) • A) = NormedSpace.exp (s • A) * NormedSpace.exp (t • A)`. -/
theorem exp_add_smul_matrix {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ) (s t : ℝ) :
    NormedSpace.exp ((s + t) • A) = NormedSpace.exp (s • A) * NormedSpace.exp (t • A) := by
  let _ : NormedAlgebra ℚ (Matrix (Fin N) (Fin N) ℝ) := .restrictScalars ℚ ℝ _
  rw [add_smul]
  exact NormedSpace.exp_add_of_commute (((Commute.refl A).smul_left s).smul_right t)

/-- On each open inter-impulse interval `(n τ, (n + 1) τ)`, `impulsiveTrajectory` solves the ODE
`dx/dt = A *ᵥ x(t)`. -/
theorem hasDerivAt_impulsiveTrajectory {N : ℕ} (A D : Matrix (Fin N) (Fin N) ℝ) {τ : ℝ}
    (hτ : 0 < τ) (x₀ : Fin N → ℝ) (n : ℕ) {t : ℝ}
    (ht : t ∈ Ioo ((n : ℝ) * τ) (((n : ℝ) + 1) * τ)) :
    HasDerivAt (impulsiveTrajectory A D τ x₀) (A *ᵥ impulsiveTrajectory A D τ x₀ t) t := by
  let v : Fin N → ℝ := (D * NormedSpace.exp (τ • A)) ^ n *ᵥ (D *ᵥ x₀)
  let g : ℝ → Fin N → ℝ := fun u ↦ NormedSpace.exp ((u - (n : ℝ) * τ) • A) *ᵥ v
  have heq : impulsiveTrajectory A D τ x₀ =ᶠ[𝓝 t] g := by
    filter_upwards [isOpen_Ioo.mem_nhds ht] with u hu
    have hs0 : 0 ≤ u - (n : ℝ) * τ := sub_nonneg.mpr hu.1.le
    have hs1 : u - (n : ℝ) * τ < τ := by linarith [hu.2]
    rw [show u = (n : ℝ) * τ + (u - (n : ℝ) * τ) by ring]
    rw [impulsiveTrajectory_nat_mul_add A D hτ hs0 hs1 x₀ n]
    simp [g, v]
  have hgt : g t = impulsiveTrajectory A D τ x₀ t := by
    have hs0 : 0 ≤ t - (n : ℝ) * τ := sub_nonneg.mpr ht.1.le
    have hs1 : t - (n : ℝ) * τ < τ := by linarith [ht.2]
    rw [show t = (n : ℝ) * τ + (t - (n : ℝ) * τ) by ring]
    rw [impulsiveTrajectory_nat_mul_add A D hτ hs0 hs1 x₀ n]
    simp [g, v]
  have h_exp : HasDerivAt (fun u : ℝ ↦ NormedSpace.exp ((u - (n : ℝ) * τ) • A))
      (A * NormedSpace.exp ((t - (n : ℝ) * τ) • A)) t := by
    let _ : NormedAlgebra ℚ (Matrix (Fin N) (Fin N) ℝ) := .restrictScalars ℚ ℝ _
    have hfun : (fun u : ℝ ↦ NormedSpace.exp ((u - (n : ℝ) * τ) • A)) =
        fun u ↦ NormedSpace.exp (u • A) * NormedSpace.exp (-((n : ℝ) * τ) • A) := by
      funext u; rw [sub_eq_add_neg, exp_add_smul_matrix]
    have hderiv : A * NormedSpace.exp ((t - (n : ℝ) * τ) • A) =
        A * NormedSpace.exp (t • A) * NormedSpace.exp (-((n : ℝ) * τ) • A) := by
      rw [Matrix.mul_assoc, ← exp_add_smul_matrix, ← sub_eq_add_neg]
    rw [hfun, hderiv]
    exact hasDerivAt_matrix_of_normed
      ((hasDerivAt_exp_smul_const' (𝕂 := ℝ) A t).mul_const (NormedSpace.exp (-((n : ℝ) * τ) • A)))
  have h_mul : HasDerivAt g (A *ᵥ g t) t := by
    let L : Matrix (Fin N) (Fin N) ℝ →L[ℝ] (Fin N → ℝ) :=
      { toFun := fun M ↦ M *ᵥ v
        map_add' := fun M₁ M₂ ↦ Matrix.add_mulVec M₁ M₂ v
        map_smul' := fun c M ↦ by ext k; simp [Matrix.smul_mulVec]
        cont := by
          rw [continuous_pi_iff]
          intro i
          change Continuous fun M : Matrix (Fin N) (Fin N) ℝ ↦ ∑ j : Fin N, M i j * v j
          exact continuous_finsetSum _ fun j _ ↦
            (continuous_apply_apply i j).mul continuous_const }
    have hd := L.hasFDerivAt.comp_hasDerivAt t h_exp
    refine hd.congr_deriv ?_
    change (A * NormedSpace.exp ((t - (n : ℝ) * τ) • A)) *ᵥ v = A *ᵥ g t
    simp [g, Matrix.mulVec_mulVec]
  rw [← hgt]
  exact h_mul.congr_of_eventuallyEq heq

/-- Impulse jump condition at `t = (n + 1) τ`: the left limit of `impulsiveTrajectory` at
`(n + 1) τ` exists, and `x((n + 1) τ⁺) = D *ᵥ x((n + 1) τ⁻)`. -/
theorem tendsto_impulsiveTrajectory_left_and_jump {N : ℕ} (A D : Matrix (Fin N) (Fin N) ℝ)
    {τ : ℝ} (hτ : 0 < τ) (x₀ : Fin N → ℝ) (n : ℕ) :
    let xLeft := NormedSpace.exp (τ • A) *ᵥ ((D * NormedSpace.exp (τ • A)) ^ n *ᵥ (D *ᵥ x₀))
    Tendsto (impulsiveTrajectory A D τ x₀) (𝓝[<] (((n : ℝ) + 1) * τ)) (𝓝 xLeft) ∧
      impulsiveTrajectory A D τ x₀ (((n : ℝ) + 1) * τ) = D *ᵥ xLeft := by
  intro xLeft
  let v : Fin N → ℝ := (D * NormedSpace.exp (τ • A)) ^ n *ᵥ (D *ᵥ x₀)
  let g : ℝ → Fin N → ℝ := fun u ↦ NormedSpace.exp ((u - (n : ℝ) * τ) • A) *ᵥ v
  have hcont : Continuous g := by
    let _ : NormedAlgebra ℚ (Matrix (Fin N) (Fin N) ℝ) := .restrictScalars ℚ ℝ _
    let e : ℝ → Matrix (Fin N) (Fin N) ℝ := fun u ↦ NormedSpace.exp ((u - (n : ℝ) * τ) • A)
    have he : Continuous e :=
      NormedSpace.exp_continuous.comp ((continuous_id.sub continuous_const).smul continuous_const)
    rw [continuous_pi_iff]
    intro i
    change Continuous fun u ↦ ∑ j, e u i j * v j
    exact continuous_finsetSum _ fun j _ ↦
      ((continuous_apply_apply i j).comp he).mul continuous_const
  have hev : impulsiveTrajectory A D τ x₀ =ᶠ[𝓝[<] (((n : ℝ) + 1) * τ)] g := by
    have hIoo : Ioo ((n : ℝ) * τ) (((n : ℝ) + 1) * τ) ∈ 𝓝[<] (((n : ℝ) + 1) * τ) :=
      Ioo_mem_nhdsLT (by linarith)
    filter_upwards [hIoo] with u hu
    have hs0 : 0 ≤ u - (n : ℝ) * τ := sub_nonneg.mpr hu.1.le
    have hs1 : u - (n : ℝ) * τ < τ := by linarith [hu.2]
    rw [show u = (n : ℝ) * τ + (u - (n : ℝ) * τ) by ring]
    rw [impulsiveTrajectory_nat_mul_add A D hτ hs0 hs1 x₀ n]
    simp [g, v]
  have hlim : Tendsto (impulsiveTrajectory A D τ x₀) (𝓝[<] (((n : ℝ) + 1) * τ)) (𝓝 xLeft) := by
    refine Tendsto.congr' hev.symm ?_
    have hgt : g (((n : ℝ) + 1) * τ) = xLeft := by
      dsimp only [g, v, xLeft]
      rw [show ((n : ℝ) + 1) * τ - (n : ℝ) * τ = τ by ring]
    rw [← hgt]
    exact hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hjump : impulsiveTrajectory A D τ x₀ (((n : ℝ) + 1) * τ) = D *ᵥ xLeft := by
    have hrw : (((n : ℝ) + 1) * τ) = (((n + 1 : ℕ) : ℝ) * τ + 0) := by push_cast; ring
    rw [hrw, impulsiveTrajectory_nat_mul_add A D hτ le_rfl hτ x₀ (n + 1), zero_smul,
      NormedSpace.exp_zero, one_mulVec, pow_succ', ← Matrix.mulVec_mulVec,
      ← Matrix.mulVec_mulVec]
  exact ⟨hlim, hjump⟩

/-- If `matSpectralRadius (D * NormedSpace.exp (τ • A)) < 1` (equivalently
`matSpectralRadius (NormedSpace.exp (τ • A) * D) < 1`), then the zero solution of the impulsive
system is asymptotically stable: `impulsiveTrajectory A D τ x₀ t → 0` as `t → +∞` for every
initial vector `x₀`. -/
theorem tendsto_impulsiveTrajectory_zero_of_matSpectralRadius_lt_one {N : ℕ}
    {A D : Matrix (Fin N) (Fin N) ℝ} {τ : ℝ} (hτ : 0 < τ)
    (hr : matSpectralRadius (D * NormedSpace.exp (τ • A)) < 1) (x₀ : Fin N → ℝ) :
    Tendsto (impulsiveTrajectory A D τ x₀) atTop (𝓝 0) := by
  let M : Matrix (Fin N) (Fin N) ℝ := D * NormedSpace.exp (τ • A)
  have hcont_exp : ContinuousOn (fun s : ℝ ↦ NormedSpace.exp (s • A)) (Icc 0 τ) := by
    let _ : NormedAlgebra ℚ (Matrix (Fin N) (Fin N) ℝ) := .restrictScalars ℚ ℝ _
    exact (NormedSpace.exp_continuous.comp (continuous_id.smul continuous_const)).continuousOn
  obtain ⟨K, hK⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (E := Matrix (Fin N) (Fin N) ℝ) hcont_exp
  let K₀ : ℝ := max K 0
  have hK_entry : ∀ s ∈ Icc (0 : ℝ) τ, ∀ a b : Fin N, |NormedSpace.exp (s • A) a b| ≤ K₀ := by
    intro s hs a b
    have hnorm : |NormedSpace.exp (s • A) a b| ≤ ‖NormedSpace.exp (s • A)‖ := by
      simpa [Real.norm_eq_abs] using
        Matrix.norm_apply_le_linfty_opNorm (NormedSpace.exp (s • A)) a b
    exact (hnorm.trans (hK s hs)).trans (le_max_left K 0)
  have hpow_lim : Tendsto (fun n : ℕ ↦ M ^ n *ᵥ (D *ᵥ x₀)) atTop (𝓝 0) :=
    tendsto_pow_mulVec_zero_of_matSpectralRadius_lt_one hr (D *ᵥ x₀)
  rw [tendsto_pi_nhds]
  intro i
  rw [Metric.tendsto_atTop]
  intro ε hε
  let δ : ℝ := ε / (K₀ + 2)
  have hδ : 0 < δ := by positivity
  have hnorm_lim : Tendsto (fun n : ℕ ↦ ∑ j : Fin N, |(M ^ n *ᵥ (D *ᵥ x₀)) j|) atTop (𝓝 0) := by
    have hpi := tendsto_pi_nhds.mp hpow_lim
    simpa using tendsto_finsetSum Finset.univ fun j _ ↦ (hpi j).abs
  obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.mp hnorm_lim δ hδ
  refine ⟨(N₀ : ℝ) * τ, fun t ht ↦ ?_⟩
  have ht0 : 0 ≤ t := le_trans (mul_nonneg (Nat.cast_nonneg N₀) hτ.le) ht
  have hn_ge : N₀ ≤ ⌊t / τ⌋₊ := Nat.le_floor ((le_div_iff₀ hτ).mpr ht)
  let n : ℕ := ⌊t / τ⌋₊
  let s : ℝ := t - (n : ℝ) * τ
  have hs0 : 0 ≤ s := sub_nonneg.mpr ((le_div_iff₀ hτ).mp (Nat.floor_le (div_nonneg ht0 hτ.le)))
  have hs1 : s < τ := by
    have hlt := Nat.lt_floor_add_one (t / τ)
    have hmul := (div_lt_iff₀ hτ).mp hlt
    dsimp only [s, n]
    linarith
  have hsum_δ : ∑ j : Fin N, |(M ^ n *ᵥ (D *ᵥ x₀)) j| < δ := by
    have hd := hN₀ n hn_ge
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)] at hd
    exact hd
  rw [Real.dist_eq]
  change |impulsiveTrajectory A D τ x₀ t i - 0| < ε
  rw [sub_zero, impulsiveTrajectory_def]
  change |∑ j : Fin N, NormedSpace.exp (s • A) i j * (M ^ n *ᵥ (D *ᵥ x₀)) j| < ε
  calc
    |∑ j : Fin N, NormedSpace.exp (s • A) i j * (M ^ n *ᵥ (D *ᵥ x₀)) j|
        ≤ ∑ j : Fin N, |NormedSpace.exp (s • A) i j * (M ^ n *ᵥ (D *ᵥ x₀)) j| :=
        Finset.abs_sum_le_sum_abs _ _
    _ = ∑ j : Fin N, |NormedSpace.exp (s • A) i j| * |(M ^ n *ᵥ (D *ᵥ x₀)) j| := by
        refine Finset.sum_congr rfl fun j _ ↦ abs_mul _ _
    _ ≤ ∑ j : Fin N, (K₀ + 1) * |(M ^ n *ᵥ (D *ᵥ x₀)) j| := by
        refine Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
        exact (hK_entry s ⟨hs0, hs1.le⟩ i j).trans (le_add_of_nonneg_right zero_le_one)
    _ = (K₀ + 1) * ∑ j : Fin N, |(M ^ n *ᵥ (D *ᵥ x₀)) j| := (Finset.mul_sum _ _ _).symm
    _ ≤ (K₀ + 1) * δ := mul_le_mul_of_nonneg_left hsum_δ.le (by positivity)
    _ < ε := by
        rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
        nlinarith [show 0 ≤ K₀ by exact le_max_right K 0]

/-- Repaired `(τ + 1)`-periodic generator `B(t)` corresponding to the impulsive system:
`B(t) = diagonal (Real.log ∘ d)` on `[n (τ + 1), n (τ + 1) + 1)` and `B(t) = A` on
`[n (τ + 1) + 1, (n + 1) (τ + 1))` for all `n : ℤ`. -/
def repairedPeriodicGenerator {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ) (d : Fin N → ℝ)
    (τ t : ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  let s : ℝ := t - (⌊t / (τ + 1)⌋ : ℝ) * (τ + 1)
  if s < 1 then diagonal (fun i ↦ Real.log (d i)) else A

/-- Periodicity of `repairedPeriodicGenerator` with period `τ + 1`. -/
theorem repairedPeriodicGenerator_periodic {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ)
    (d : Fin N → ℝ) {τ : ℝ} (hτ : 0 < τ) :
    Function.Periodic (repairedPeriodicGenerator A d τ) (τ + 1) := by
  intro t
  have hτ1 : τ + 1 ≠ 0 := by linarith
  have hdiv : (t + (τ + 1)) / (τ + 1) = t / (τ + 1) + 1 := by field_simp [hτ1]
  simp only [repairedPeriodicGenerator, hdiv, Int.floor_add_one, Int.cast_add, Int.cast_one]
  have hs : t + (τ + 1) - (↑⌊t / (τ + 1)⌋ + 1) * (τ + 1) =
      t - ↑⌊t / (τ + 1)⌋ * (τ + 1) := by ring
  rw [hs]

/-- Principal fundamental matrix `φ(t)` on `[0, τ + 1]` for `repairedPeriodicGenerator`:
`φ(t) = exp (t • diagonal (Real.log ∘ d))` for `t < 1` and `exp ((t - 1) • A) * diagonal d`
for `1 ≤ t`. -/
def principalFundMatrix {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ) (d : Fin N → ℝ)
    (t : ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  if t < 1 then NormedSpace.exp (t • diagonal (fun i ↦ Real.log (d i)))
  else NormedSpace.exp ((t - 1) • A) * diagonal d

/-- At `t = 0`, `principalFundMatrix` equals the identity matrix `1`. -/
@[simp]
theorem principalFundMatrix_zero {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ) (d : Fin N → ℝ) :
    principalFundMatrix A d 0 = 1 := by
  simp [principalFundMatrix]

/-- Continuity matching at `t = 1` when `0 < d i` for all `i`:
`exp (diagonal (Real.log ∘ d)) = diagonal d`. -/
theorem principalFundMatrix_one {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ) {d : Fin N → ℝ}
    (hd : ∀ i, 0 < d i) :
    principalFundMatrix A d 1 = diagonal d ∧
      Tendsto (principalFundMatrix A d) (𝓝[<] 1) (𝓝 (diagonal d)) := by
  have hexp : NormedSpace.exp (diagonal fun i ↦ Real.log (d i)) = diagonal d := by
    rw [Matrix.exp_diagonal]
    congr 1
    ext i
    rw [Pi.coe_exp, ← Real.exp_eq_exp_ℝ, Real.exp_log (hd i)]
  have h1 : principalFundMatrix A d 1 = diagonal d := by simp [principalFundMatrix]
  have hcont : Continuous fun t : ℝ ↦
      NormedSpace.exp (t • diagonal (fun i ↦ Real.log (d i))) := by
    let _ : NormedAlgebra ℚ (Matrix (Fin N) (Fin N) ℝ) := .restrictScalars ℚ ℝ _
    exact NormedSpace.exp_continuous.comp (continuous_id.smul continuous_const)
  have hlim : Tendsto (principalFundMatrix A d) (𝓝[<] 1) (𝓝 (diagonal d)) := by
    have hev : principalFundMatrix A d =ᶠ[𝓝[<] (1 : ℝ)]
        fun t ↦ NormedSpace.exp (t • diagonal (fun i ↦ Real.log (d i))) := by
      filter_upwards [self_mem_nhdsWithin] with t (ht : t < 1)
      simp [principalFundMatrix, ht]
    refine Tendsto.congr' hev.symm ?_
    have hlim0 : Tendsto (fun t : ℝ ↦ NormedSpace.exp (t • diagonal (fun i ↦ Real.log (d i))))
        (𝓝[<] (1 : ℝ)) (𝓝 (NormedSpace.exp ((1 : ℝ) • diagonal fun i ↦ Real.log (d i)))) :=
      hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    simpa only [one_smul, hexp] using hlim0
  exact ⟨h1, hlim⟩

/-- Monodromy matrix identity: for `0 ≤ τ`,
`(principalFundMatrix A d 0)⁻¹ * principalFundMatrix A d (τ + 1) = exp (τ • A) * diagonal d`. -/
theorem principalFundMatrix_monodromy {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ) (d : Fin N → ℝ)
    {τ : ℝ} (hτ : 0 ≤ τ) :
    (principalFundMatrix A d 0)⁻¹ * principalFundMatrix A d (τ + 1) =
      NormedSpace.exp (τ • A) * diagonal d := by
  simp [principalFundMatrix, show ¬ τ + 1 < 1 by linarith]

/-- `principalFundMatrix` solves `φ'(t) = B(t) * φ(t)` on `(0, 1)` and `(1, τ + 1)`. -/
theorem hasDerivAt_principalFundMatrix {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ) (d : Fin N → ℝ)
    {τ : ℝ} (hτ : 0 < τ) :
    (∀ t ∈ Ioo (0 : ℝ) 1, HasDerivAt (principalFundMatrix A d)
      (repairedPeriodicGenerator A d τ t * principalFundMatrix A d t) t) ∧
    (∀ t ∈ Ioo (1 : ℝ) (τ + 1), HasDerivAt (principalFundMatrix A d)
      (repairedPeriodicGenerator A d τ t * principalFundMatrix A d t) t) := by
  let L : Matrix (Fin N) (Fin N) ℝ := diagonal (fun i ↦ Real.log (d i))
  have hfloor0 : ∀ t ∈ Ico (0 : ℝ) (τ + 1), ⌊t / (τ + 1)⌋ = 0 := fun t ht ↦
    Int.floor_eq_zero_iff.mpr ⟨div_nonneg ht.1 (by linarith), (div_lt_one (by linarith)).mpr ht.2⟩
  constructor
  · intro t ht
    have hτ1 : 1 < τ + 1 := by linarith
    have hev : principalFundMatrix A d =ᶠ[𝓝 t] fun u ↦ NormedSpace.exp (u • L) := by
      filter_upwards [isOpen_Ioo.mem_nhds ht] with u hu
      simp [principalFundMatrix, L, hu.2]
    have hB : repairedPeriodicGenerator A d τ t = L := by
      have ht_ico : t ∈ Ico (0 : ℝ) (τ + 1) := ⟨ht.1.le, ht.2.trans hτ1⟩
      simp [repairedPeriodicGenerator, L, hfloor0 t ht_ico, ht.2]
    have hd : @HasDerivAt ℝ _ (Matrix (Fin N) (Fin N) ℝ)
        Matrix.linftyOpNormedRing.toAddCommGroup
        (NormedAlgebra.toNormedSpace (Matrix (Fin N) (Fin N) ℝ)).toModule
        (Matrix.linftyOpTopologicalSpace (Fin N) (Fin N) ℝ) _
        (principalFundMatrix A d) (L * NormedSpace.exp (t • L)) t := by
      let _ : NormedAlgebra ℚ (Matrix (Fin N) (Fin N) ℝ) := .restrictScalars ℚ ℝ _
      exact (hasDerivAt_exp_smul_const' L t).congr_of_eventuallyEq hev
    rw [hB, principalFundMatrix]
    simp only [ht.2, ↓reduceIte]
    exact hasDerivAt_matrix_of_normed hd
  · intro t ht
    have hev : principalFundMatrix A d =ᶠ[𝓝 t]
        fun u ↦ NormedSpace.exp ((u - 1) • A) * diagonal d := by
      filter_upwards [isOpen_Ioo.mem_nhds ht] with u hu
      simp [principalFundMatrix, not_lt.mpr hu.1.le]
    have hB : repairedPeriodicGenerator A d τ t = A := by
      have ht_ico : t ∈ Ico (0 : ℝ) (τ + 1) := ⟨zero_le_one.trans ht.1.le, ht.2⟩
      simp [repairedPeriodicGenerator, hfloor0 t ht_ico, ht.1.le]
    have hd : @HasDerivAt ℝ _ (Matrix (Fin N) (Fin N) ℝ)
        Matrix.linftyOpNormedRing.toAddCommGroup
        (NormedAlgebra.toNormedSpace (Matrix (Fin N) (Fin N) ℝ)).toModule
        (Matrix.linftyOpTopologicalSpace (Fin N) (Fin N) ℝ) _
        (principalFundMatrix A d)
        (A * (NormedSpace.exp ((t - 1) • A) * diagonal d)) t := by
      let _ : NormedAlgebra ℚ (Matrix (Fin N) (Fin N) ℝ) := .restrictScalars ℚ ℝ _
      let C : Matrix (Fin N) (Fin N) ℝ := NormedSpace.exp ((-1 : ℝ) • A) * diagonal d
      have hfun : (fun u : ℝ ↦ NormedSpace.exp ((u - 1) • A) * diagonal d) =
          fun u ↦ NormedSpace.exp (u • A) * C := by
        funext u
        rw [sub_eq_add_neg, exp_add_smul_matrix, Matrix.mul_assoc]
      have hderiv : A * (NormedSpace.exp ((t - 1) • A) * diagonal d) =
          A * NormedSpace.exp (t • A) * C := by
        dsimp only [C]
        rw [Matrix.mul_assoc A (NormedSpace.exp (t • A)),
          ← Matrix.mul_assoc (NormedSpace.exp (t • A)), ← exp_add_smul_matrix,
          ← sub_eq_add_neg]
      have hd0 : @HasDerivAt ℝ _ (Matrix (Fin N) (Fin N) ℝ)
          Matrix.linftyOpNormedRing.toAddCommGroup
          (NormedAlgebra.toNormedSpace (Matrix (Fin N) (Fin N) ℝ)).toModule
          (Matrix.linftyOpTopologicalSpace (Fin N) (Fin N) ℝ) _
          (fun u : ℝ ↦ NormedSpace.exp (u • A) * C) (A * NormedSpace.exp (t • A) * C) t :=
        (hasDerivAt_exp_smul_const' (𝕂 := ℝ) A t).mul_const C
      rw [← hfun, ← hderiv] at hd0
      exact hd0.congr_of_eventuallyEq hev
    rw [hB, principalFundMatrix]
    simp only [not_lt.mpr ht.1.le, ↓reduceIte]
    exact hasDerivAt_matrix_of_normed hd

end OperatorNormScope

/-- Counterexample witness for the interval overlap in the unshifted `n τ` periodic generator
definition: for every `τ > 0`, the `n = 0` `A`-interval `[1, τ + 1)` and the `n = 1`
`ln D`-interval `[τ, τ + 1)` intersect nontrivially at `t = (max 1 τ + (τ + 1)) / 2`. -/
theorem sourcePeriodicIntervals_overlap {τ : ℝ} (hτ : 0 < τ) :
    ∃ t : ℝ, t ∈ Ico ((0 : ℝ) * τ + 1) (((0 : ℝ) + 1) * τ + 1) ∧
      t ∈ Ico ((1 : ℝ) * τ) ((1 : ℝ) * τ + 1) := by
  refine ⟨(max 1 τ + (τ + 1)) / 2, ?_, ?_⟩
  · have hlt : max 1 τ < τ + 1 := max_lt (by linarith) (by linarith)
    constructor <;> linarith [le_max_left (1 : ℝ) τ, hlt]
  · have hlt : max 1 τ < τ + 1 := max_lt (by linarith) (by linarith)
    constructor <;> linarith [le_max_right (1 : ℝ) τ, hlt]

end ImpulsiveFloquet

end Papers.arxiv_2310_07616
