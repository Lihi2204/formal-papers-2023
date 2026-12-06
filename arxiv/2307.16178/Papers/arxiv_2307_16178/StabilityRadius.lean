module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: MirSaleh Bahavarnia, Ahmad F. Taha, "Quick
   Updates for the Perturbed Static Output Feedback Control Problem in Linear Systems with
   Applications to Power Systems", arXiv:2307.16178 (v5), https://arxiv.org/abs/2307.16178.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.TransientGrowth.Basic
public import PaperLib.Analysis.ODE.Observability
public import PaperLib.NumericalAnalysis.LinearAlgebra.RandomizedSketching
public import PaperLib.NumericalAnalysis.LinearAlgebra.RankReduction.UnitarySVD
public import Papers.arxiv_2307_16178.ResolventHInf
public import TauCeti.Analysis.Matrix.Frobenius

import PaperLib.Analysis.Matrix.OperatorNormFrobenius
import PaperLib.Analysis.ODE.RouthHurwitz
import PaperLib.Topology.Instances.Matrix
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Topology.Order.IntermediateValue
import TauCeti.Analysis.InnerProductSpace.SingularValues
import TauCeti.Analysis.Polynomial.ContinuityOfRoots.Basic

/-!
# Stability Radius and Minimum Destabilizing Real Perturbation for Static Output Feedback

This module formalizes the stability-radius framework for perturbed static output feedback (SOF)
linear systems from MirSaleh Bahavarnia and Ahmad F. Taha, *Quick Updates for the Perturbed Static
Output Feedback Control Problem in Linear Systems with Applications to Power Systems*
(`arXiv:2307.16178v5`), under standard Lean axioms:

1. **Closed-loop and updated state-space matrices**: `closedLoopMatrix`,
   `updatedClosedLoopMatrix`, and the additive decomposition `updatedClosedLoopMatrix_eq_add`.
2. **Continuity of the spectral abscissa**: `continuous_spectralAbscissa`, proving continuity of
   `A ↦ A.spectralAbscissa` on `Matrix (Fin n) (Fin n) ℝ` via characteristic-polynomial
   coefficient continuity and multiset root continuity.
3. **Minimum destabilizing real perturbation (MDRP)**: `mdrp`, nonnegativity (`mdrp_nonneg`),
   attainment (`exists_frobenius_norm_eq_mdrp`), strict positivity for Hurwitz-stable matrices
   (`mdrp_pos`), and the Frobenius-norm sufficiency conditions
   `isHurwitzStable_of_frobenius_norm_lt_mdrp` and
   `isHurwitzStable_updatedClosedLoopMatrix_of_norm_lt`.
4. **Continuity-based lower bound**: `exists_spectralAbscissa_modulus`, `deltaSup`,
   `deltaSup_pos_and_le_mdrp`, `exists_deltaSup_pos_and_le_mdrp`, and the corresponding stability
   implications `isHurwitzStable_of_frobenius_norm_lt_delta` and
   `isHurwitzStable_updatedClosedLoopMatrix_of_norm_lt_delta`.
5. **Resolvent `H_∞` norm and complex stability radius lower bound**: `resolventHInfNorm`, its
   imaginary-axis supremum identification (`resolventHInfNorm_eq_sSup_imag`), positivity
   (`resolventHInfNorm_pos`), the reciprocal complex-stability-radius lower bound
   (`inv_resolventHInfNorm_le_mdrp`), and the singular-value frequency form
   `exists_freq_minSingularValue_le_mdrp`.
6. **Frobenius and minimum-singular-value bounds**: `mdrp_le_neg_sqrt_mul_spectralAbscissa`,
   `mdrp_le_minSingularValue` (on canonical `Matrix.minSingularValue`), `mdrpUpperBound`,
   `mdrp_le_mdrpUpperBound`, the symmetric minimum-singular-value lower bound
   `minSingularValue_le_mdrp`, and the explicit `2 × 2` non-symmetric witness
   `exists_hurwitzStable_mdrp_lt_minSingularValue`.
7. **Exact symmetric formula**: `minSingularValue_eq_neg_spectralAbscissa_of_isSymm`,
   `mdrpUpperBound_eq_neg_spectralAbscissa_of_isSymm`, `mdrp_eq_neg_spectralAbscissa_of_isSymm`,
   and `mdrp_le_neg_spectralAbscissa_of_isSymm` showing `mdrp 𝒜 = -𝒜.spectralAbscissa` for
   Hurwitz-stable real symmetric matrices.
8. **Rank-one SVD perturbation counterexample**: explicit `3 × 3` rational matrices `errata1U`,
   `errata1V`, `errata1Sigma` (with strictly distinct singular values `9/2 > 3/5 > 1/2`),
   `errata1Matrix`, and `errata1Perturb` proving that `errata1Matrix` is Hurwitz stable
   (`errata1Matrix_isHurwitzStable`) with full unitary SVD `(errata1U, errata1Sigma, errata1V)`
   (`errata1_isUnitaryFullSVD`) and minimum singular value `1/2`
   (`errata1Matrix_minSingularValue`), while the rank-one minimum-singular-value perturbation
   produces a strictly positive eigenvalue (`errata1_perturbed_spectralAbscissa_pos`), refuting
   the claim that `(𝒜 + X).spectralAbscissa = 0` for `X = -σ_min u_min v_minᵀ`.

## Main declarations

- Closed-loop matrices & continuity: `Papers.arxiv_2307_16178.closedLoopMatrix`,
  `Papers.arxiv_2307_16178.updatedClosedLoopMatrix`,
  `Papers.arxiv_2307_16178.updatedClosedLoopMatrix_eq_add`,
  `Papers.arxiv_2307_16178.continuous_spectralAbscissa`.
- MDRP & stability sufficiency: `Papers.arxiv_2307_16178.mdrp`,
  `Papers.arxiv_2307_16178.mdrp_nonneg`,
  `Papers.arxiv_2307_16178.mdrp_le_of_spectralAbscissa_eq_zero`,
  `Papers.arxiv_2307_16178.exists_frobenius_norm_eq_mdrp`, `Papers.arxiv_2307_16178.mdrp_pos`,
  `Papers.arxiv_2307_16178.isHurwitzStable_of_frobenius_norm_lt_mdrp`,
  `Papers.arxiv_2307_16178.isHurwitzStable_updatedClosedLoopMatrix_of_norm_lt`.
- Continuity bounds: `Papers.arxiv_2307_16178.exists_spectralAbscissa_modulus`,
  `Papers.arxiv_2307_16178.deltaSup`, `Papers.arxiv_2307_16178.deltaSup_pos_and_le_mdrp`,
  `Papers.arxiv_2307_16178.exists_deltaSup_pos_and_le_mdrp`,
  `Papers.arxiv_2307_16178.isHurwitzStable_of_frobenius_norm_lt_delta`,
  `Papers.arxiv_2307_16178.isHurwitzStable_updatedClosedLoopMatrix_of_norm_lt_delta`.
- Resolvent `H_∞` & singular-value bounds: `Papers.arxiv_2307_16178.resolventHInfNorm`,
  `Papers.arxiv_2307_16178.resolventHInfNorm_eq_sSup_imag`,
  `Papers.arxiv_2307_16178.resolventHInfNorm_pos`,
  `Papers.arxiv_2307_16178.inv_resolventHInfNorm_le_mdrp`,
  `Papers.arxiv_2307_16178.mdrp_le_neg_sqrt_mul_spectralAbscissa`,
  `Papers.arxiv_2307_16178.mdrp_le_minSingularValue`, `Papers.arxiv_2307_16178.mdrpUpperBound`,
  `Papers.arxiv_2307_16178.mdrp_le_mdrpUpperBound`,
  `Papers.arxiv_2307_16178.exists_freq_minSingularValue_le_mdrp`,
  `Papers.arxiv_2307_16178.minSingularValue_le_mdrp`,
  `Papers.arxiv_2307_16178.exists_hurwitzStable_mdrp_lt_minSingularValue`.
- Symmetric exactness & SVD counterexample:
  `Papers.arxiv_2307_16178.minSingularValue_eq_neg_spectralAbscissa_of_isSymm`,
  `Papers.arxiv_2307_16178.mdrpUpperBound_eq_neg_spectralAbscissa_of_isSymm`,
  `Papers.arxiv_2307_16178.mdrp_eq_neg_spectralAbscissa_of_isSymm`,
  `Papers.arxiv_2307_16178.mdrp_le_neg_spectralAbscissa_of_isSymm`,
  `Papers.arxiv_2307_16178.errata1U`, `Papers.arxiv_2307_16178.errata1V`,
  `Papers.arxiv_2307_16178.errata1Sigma`, `Papers.arxiv_2307_16178.errata1Sigma_strictAnti`,
  `Papers.arxiv_2307_16178.errata1Matrix`, `Papers.arxiv_2307_16178.errata1Perturb`,
  `Papers.arxiv_2307_16178.errata1Matrix_isHurwitzStable`,
  `Papers.arxiv_2307_16178.errata1_isUnitaryFullSVD`,
  `Papers.arxiv_2307_16178.errata1Matrix_minSingularValue`,
  `Papers.arxiv_2307_16178.errata1_perturbed_spectralAbscissa_pos`.

## Source correspondence

- `root.tex` (`arXiv:2307.16178v5`), Section 2 (`root.tex:64-97`) and Section 3.1
  (`root.tex:101-157`):
  - Equations `(1)` (`root.tex:67-69`), `(2)` (`root.tex:73-75`), `(3)` (`root.tex:104-106`):
    `closedLoopMatrix`, `updatedClosedLoopMatrix`, `updatedClosedLoopMatrix_eq_add`.
  - Minimum destabilizing real perturbation (`root.tex:109-118`) and Equation `(4)`:
    `mdrp`, `exists_frobenius_norm_eq_mdrp`, `mdrp_pos`,
    `isHurwitzStable_of_frobenius_norm_lt_mdrp`,
    `isHurwitzStable_updatedClosedLoopMatrix_of_norm_lt`.
  - Continuity of spectral abscissa and Equations `(5a)`–`(5b)` (`root.tex:121-131`):
    `continuous_spectralAbscissa`, `exists_spectralAbscissa_modulus`, `deltaSup`,
    `deltaSup_pos_and_le_mdrp`, `exists_deltaSup_pos_and_le_mdrp`,
    `isHurwitzStable_of_frobenius_norm_lt_delta`,
    `isHurwitzStable_updatedClosedLoopMatrix_of_norm_lt_delta`.
  - Equation `(6)` (`root.tex:133-136`, complex stability radius `H_∞` lower bound):
    `resolventHInfNorm`, `resolventHInfNorm_eq_sSup_imag`, `resolventHInfNorm_pos`,
    `inv_resolventHInfNorm_le_mdrp`, `exists_freq_minSingularValue_le_mdrp`.
  - Equations `(7)` (`root.tex:139-141`), `(8a)`–`(8b)` (`root.tex:142-147`), and `(9)`
    (`root.tex:149-152`, citing Van Loan 1984 and Hinrichsen–Pritchard 1986):
    `mdrp_le_neg_sqrt_mul_spectralAbscissa`, `mdrp_le_minSingularValue`, `mdrpUpperBound`,
    `mdrp_le_mdrpUpperBound`, `minSingularValue_le_mdrp`,
    `exists_hurwitzStable_mdrp_lt_minSingularValue`,
    `minSingularValue_eq_neg_spectralAbscissa_of_isSymm`,
    `mdrpUpperBound_eq_neg_spectralAbscissa_of_isSymm`, `mdrp_eq_neg_spectralAbscissa_of_isSymm`,
    `mdrp_le_neg_spectralAbscissa_of_isSymm`.

## Formalization Notes

- In Section 3.1.2 (`root.tex:142-147`, leading to Equations `(8a)`–`(8b)`), the text states that
  for a full SVD `𝒜 = U Σ Vᵀ` of a Hurwitz-stable matrix `𝒜` and rank-one perturbation
  `X = -σ_min u_min v_minᵀ`, `(𝒜 + X).spectralAbscissa = 0` holds. While `0` is always an
  eigenvalue of `𝒜 + X` (so `0 ≤ (𝒜 + X).spectralAbscissa`), in dimension `n ≥ 3` another
  eigenvalue can simultaneously enter the open right half-plane; `errata1Matrix` and
  `errata1Perturb` give an explicit `3 × 3` rational counterexample with strictly distinct singular
  values `9/2 > 3/5 > 1/2` and `0 < (𝒜 + X).spectralAbscissa`. The upper bound
  `mdrp 𝒜 ≤ 𝒜.minSingularValue` itself remains valid via intermediate-value scaling along
  `t ↦ (𝒜 + t • X).spectralAbscissa` (`mdrp_le_minSingularValue`).
-/

public section

noncomputable section

namespace Papers.arxiv_2307_16178

open Filter Metric Polynomial Topology
open scoped InnerProductSpace Matrix Matrix.Norms.Frobenius

/-! ### 1. Closed-Loop and Perturbed State-Space Matrices -/

section ClosedLoopMatrices

/-- Nominal static output feedback closed-loop state matrix `A + B * F * C`. -/
@[expose, nolint defsWithUnderscore]
def closedLoopMatrix {n m p : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (C : Matrix (Fin p) (Fin n) ℝ)
    (F : Matrix (Fin m) (Fin p) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  A + B * F * C

/-- Definitional expansion of `closedLoopMatrix`. -/
theorem closedLoopMatrix_def {n m p : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (C : Matrix (Fin p) (Fin n) ℝ)
    (F : Matrix (Fin m) (Fin p) ℝ) :
    closedLoopMatrix A B C F = A + B * F * C :=
  rfl

/-- Entrywise evaluation of `closedLoopMatrix`. -/
@[simp, grind =]
theorem closedLoopMatrix_apply {n m p : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (C : Matrix (Fin p) (Fin n) ℝ)
    (F : Matrix (Fin m) (Fin p) ℝ) (i j : Fin n) :
    closedLoopMatrix A B C F i j = (A + B * F * C) i j :=
  rfl

/-- Updated static output feedback closed-loop state matrix `A + Δ + B * (F + G) * C`. -/
@[expose, nolint defsWithUnderscore]
def updatedClosedLoopMatrix {n m p : ℕ} (A Δ : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (C : Matrix (Fin p) (Fin n) ℝ)
    (F G : Matrix (Fin m) (Fin p) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  A + Δ + B * (F + G) * C

/-- Definitional expansion of `updatedClosedLoopMatrix`. -/
theorem updatedClosedLoopMatrix_def {n m p : ℕ} (A Δ : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (C : Matrix (Fin p) (Fin n) ℝ)
    (F G : Matrix (Fin m) (Fin p) ℝ) :
    updatedClosedLoopMatrix A Δ B C F G = A + Δ + B * (F + G) * C :=
  rfl

/-- Entrywise evaluation of `updatedClosedLoopMatrix`. -/
@[simp, grind =]
theorem updatedClosedLoopMatrix_apply {n m p : ℕ} (A Δ : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (C : Matrix (Fin p) (Fin n) ℝ)
    (F G : Matrix (Fin m) (Fin p) ℝ) (i j : Fin n) :
    updatedClosedLoopMatrix A Δ B C F G i j = (A + Δ + B * (F + G) * C) i j :=
  rfl

/-- Additive decomposition of `updatedClosedLoopMatrix` as the nominal closed-loop matrix plus
`B * G * C + Δ`. -/
theorem updatedClosedLoopMatrix_eq_add {n m p : ℕ} (A Δ : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (C : Matrix (Fin p) (Fin n) ℝ)
    (F G : Matrix (Fin m) (Fin p) ℝ) :
    updatedClosedLoopMatrix A Δ B C F G = closedLoopMatrix A B C F + (B * G * C + Δ) := by
  simp only [updatedClosedLoopMatrix_def, closedLoopMatrix_def, Matrix.mul_add, Matrix.add_mul]
  abel

end ClosedLoopMatrices

/-! ### 2. Continuity of the Spectral Abscissa -/

section ContinuityOfSpectralAbscissa

/-- The spectral abscissa `A ↦ A.spectralAbscissa` is continuous on `Matrix (Fin n) (Fin n) ℝ`. -/
theorem continuous_spectralAbscissa {n : ℕ} :
    Continuous (fun A : Matrix (Fin n) (Fin n) ℝ ↦ A.spectralAbscissa) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hconst : (fun A : Matrix (Fin 0) (Fin 0) ℝ ↦ A.spectralAbscissa) = fun _ ↦ 0 := by
      ext A
      exact Matrix.spectralAbscissa_of_isEmpty A
    rw [hconst]
    exact continuous_const
  · have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    refine Metric.continuous_iff.mpr fun A₀ ε hε ↦ ?_
    let F : Matrix (Fin n) (Fin n) ℝ → ℂ[X] := fun A ↦ A.charpoly.map (algebraMap ℝ ℂ)
    have hF : ∀ i ≤ n, ContinuousAt (fun A ↦ (F A).coeff i) A₀ := fun i _ ↦ by
      have hc : Continuous (fun A : Matrix (Fin n) (Fin n) ℝ ↦
          algebraMap ℝ ℂ (A.charpoly.coeff i)) :=
        Complex.continuous_ofReal.comp (Matrix.continuous_charpoly_coeff i)
      simpa only [F, Polynomial.coeff_map] using hc.continuousAt
    have hmon : ∀ A : Matrix (Fin n) (Fin n) ℝ, (F A).Monic := fun A ↦
      (Matrix.charpoly_monic A).map (algebraMap ℝ ℂ)
    have hdeg : ∀ᶠ A in 𝓝 A₀, (F A).degree = n :=
      Filter.Eventually.of_forall fun A ↦ by
        rw [Polynomial.degree_eq_natDegree (hmon A).ne_zero,
          Polynomial.natDegree_map_eq_of_injective (RingHom.injective (algebraMap ℝ ℂ)),
          Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
    have hmem_iff : ∀ (A : Matrix (Fin n) (Fin n) ℝ) (z : ℂ),
        z ∈ (F A).roots ↔ z ∈ spectrum ℂ A.toComplex := fun A z ↦ by
      rw [Polynomial.mem_roots (hmon A).ne_zero, Polynomial.IsRoot.def]
      dsimp only [F]
      rw [Polynomial.eval_map_algebraMap, Matrix.mem_spectrum_toComplex_iff_aeval_eq_zero]
    have hev := Polynomial.eventually_rel_roots_norm_sub_lt hF hdeg hε
    obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp hev
    refine ⟨δ, hδ, fun A hA ↦ ?_⟩
    obtain ⟨k, a, b, ha, hb, hab⟩ := Multiset.rel_iff_exists_fin.mp (hball hA)
    obtain ⟨w₀, hw₀, hre_w₀⟩ := Matrix.exists_mem_spectrum_re_eq_spectralAbscissa A
    have hw₀' : w₀ ∈ Multiset.map b Finset.univ.val := hb ▸ (hmem_iff A w₀).mpr hw₀
    obtain ⟨i₀, _, rfl⟩ := Multiset.mem_map.mp hw₀'
    have hai₀ : a i₀ ∈ spectrum ℂ A₀.toComplex :=
      (hmem_iff A₀ (a i₀)).mp (ha ▸ Multiset.mem_map_of_mem a (Finset.mem_univ i₀))
    have hre_a : (a i₀).re ≤ A₀.spectralAbscissa := Matrix.re_le_spectralAbscissa hai₀
    have hsub_a : (b i₀).re - (a i₀).re < ε := by
      have h1 : (b i₀).re - (a i₀).re = (b i₀ - a i₀).re := rfl
      have h2 : (b i₀ - a i₀).re ≤ ‖b i₀ - a i₀‖ := Complex.re_le_norm _
      rw [norm_sub_rev] at h2
      linarith [hab i₀]
    have hupper : A.spectralAbscissa - A₀.spectralAbscissa < ε := by linarith
    obtain ⟨z₁, hz₁, hre_z₁⟩ := Matrix.exists_mem_spectrum_re_eq_spectralAbscissa A₀
    have hz₁' : z₁ ∈ Multiset.map a Finset.univ.val := ha ▸ (hmem_iff A₀ z₁).mpr hz₁
    obtain ⟨i₁, _, rfl⟩ := Multiset.mem_map.mp hz₁'
    have hbi₁ : b i₁ ∈ spectrum ℂ A.toComplex :=
      (hmem_iff A (b i₁)).mp (hb ▸ Multiset.mem_map_of_mem b (Finset.mem_univ i₁))
    have hre_b : (b i₁).re ≤ A.spectralAbscissa := Matrix.re_le_spectralAbscissa hbi₁
    have hsub_b : (a i₁).re - (b i₁).re < ε := by
      have h1 : (a i₁).re - (b i₁).re = (a i₁ - b i₁).re := rfl
      have h2 : (a i₁ - b i₁).re ≤ ‖a i₁ - b i₁‖ := Complex.re_le_norm _
      linarith [hab i₁]
    have hlower : A₀.spectralAbscissa - A.spectralAbscissa < ε := by linarith
    rw [Real.dist_eq, abs_lt]
    exact ⟨by linarith, by linarith⟩

end ContinuityOfSpectralAbscissa

/-! ### 3. Minimum Destabilizing Real Perturbation and Stability Sufficiency -/

section MinimumDestabilizingRealPerturbation

/-- The **minimum destabilizing real perturbation** (MDRP) of a square real matrix `𝒜`, defined
as the infimum of the Frobenius norms of real perturbations `X` satisfying
`(𝒜 + X).spectralAbscissa = 0`. -/
@[expose, nolint defsWithUnderscore]
def mdrp {n : ℕ} (𝒜 : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  sInf { r : ℝ | ∃ X : Matrix (Fin n) (Fin n) ℝ, (𝒜 + X).spectralAbscissa = 0 ∧ ‖X‖ = r }

/-- Definitional characterization of `mdrp`. -/
theorem mdrp_def {n : ℕ} (𝒜 : Matrix (Fin n) (Fin n) ℝ) :
    mdrp 𝒜 =
      sInf { r : ℝ | ∃ X : Matrix (Fin n) (Fin n) ℝ, (𝒜 + X).spectralAbscissa = 0 ∧ ‖X‖ = r } :=
  rfl

/-- The minimum destabilizing real perturbation `mdrp 𝒜` is always nonnegative. -/
theorem mdrp_nonneg {n : ℕ} (𝒜 : Matrix (Fin n) (Fin n) ℝ) : 0 ≤ mdrp 𝒜 := by
  refine Real.sInf_nonneg ?_
  rintro r ⟨X, _, rfl⟩
  exact norm_nonneg X

/-- Any real perturbation `X` satisfying `(𝒜 + X).spectralAbscissa = 0` upper-bounds `mdrp 𝒜`
by its Frobenius norm `‖X‖`. -/
theorem mdrp_le_of_spectralAbscissa_eq_zero {n : ℕ} {𝒜 X : Matrix (Fin n) (Fin n) ℝ}
    (h : (𝒜 + X).spectralAbscissa = 0) : mdrp 𝒜 ≤ ‖X‖ := by
  refine csInf_le ⟨0, ?_⟩ ⟨X, h, rfl⟩
  rintro r ⟨Y, _, rfl⟩
  exact norm_nonneg Y

/-- On a positive-dimensional state space, any square real matrix `𝒜` admits a real perturbation
`X` attaining `(𝒜 + X).spectralAbscissa = 0` and `‖X‖ = mdrp 𝒜`. -/
theorem exists_frobenius_norm_eq_mdrp {n : ℕ} (hn : 0 < n) (𝒜 : Matrix (Fin n) (Fin n) ℝ) :
    ∃ X : Matrix (Fin n) (Fin n) ℝ, (𝒜 + X).spectralAbscissa = 0 ∧ ‖X‖ = mdrp 𝒜 := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  let X₀ : Matrix (Fin n) (Fin n) ℝ := (-𝒜.spectralAbscissa) • (1 : Matrix (Fin n) (Fin n) ℝ)
  have hX₀ : (𝒜 + X₀).spectralAbscissa = 0 := by
    have h := Matrix.spectralAbscissa_add_ofReal_smul_one 𝒜 (-𝒜.spectralAbscissa)
    rw [add_neg_cancel] at h
    exact h
  let S : Set ℝ :=
    { r : ℝ | ∃ X : Matrix (Fin n) (Fin n) ℝ, (𝒜 + X).spectralAbscissa = 0 ∧ ‖X‖ = r }
  have hSne : S.Nonempty := ⟨‖X₀‖, X₀, hX₀, rfl⟩
  let R : ℝ := ‖X₀‖ + 1
  let K : Set (Matrix (Fin n) (Fin n) ℝ) := Metric.closedBall 0 R
  let Z : Set (Matrix (Fin n) (Fin n) ℝ) :=
    { X : Matrix (Fin n) (Fin n) ℝ | (𝒜 + X).spectralAbscissa = 0 }
  have hK : IsCompact K := isCompact_closedBall (0 : Matrix (Fin n) (Fin n) ℝ) R
  have hZ : IsClosed Z :=
    isClosed_singleton.preimage
      (continuous_spectralAbscissa.comp (continuous_const.add continuous_id))
  have hKZ : IsCompact (K ∩ Z) := hK.inter_right hZ
  have hX₀_mem : X₀ ∈ K ∩ Z := ⟨by simp [K, R], hX₀⟩
  have him_comp : IsCompact ((fun X ↦ ‖X‖) '' (K ∩ Z)) := hKZ.image continuous_norm
  have him_ne : ((fun X ↦ ‖X‖) '' (K ∩ Z)).Nonempty := ⟨‖X₀‖, X₀, hX₀_mem, rfl⟩
  obtain ⟨X, ⟨_, hXZ⟩, hXnorm⟩ := him_comp.sInf_mem him_ne
  dsimp only at hXnorm
  refine ⟨X, hXZ, le_antisymm ?_ (mdrp_le_of_spectralAbscissa_eq_zero hXZ)⟩
  refine le_csInf hSne ?_
  rintro s ⟨Y, hYZ, rfl⟩
  by_cases hYR : ‖Y‖ ≤ R
  · rw [hXnorm]
    exact csInf_le him_comp.bddBelow ⟨Y, ⟨by simpa [K] using hYR, hYZ⟩, rfl⟩
  · have hleX₀ : ‖X‖ ≤ ‖X₀‖ := by
      rw [hXnorm]
      exact csInf_le him_comp.bddBelow ⟨X₀, hX₀_mem, rfl⟩
    linarith [not_le.mp hYR]

/-- The minimum destabilizing real perturbation of a Hurwitz-stable matrix in positive dimension
is strictly positive. -/
theorem mdrp_pos {n : ℕ} (hn : 0 < n) {𝒜 : Matrix (Fin n) (Fin n) ℝ}
    (h𝒜 : 𝒜.IsHurwitzStable) : 0 < mdrp 𝒜 := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  obtain ⟨X, hX0, hXnorm⟩ := exists_frobenius_norm_eq_mdrp hn 𝒜
  refine lt_of_le_of_ne (mdrp_nonneg 𝒜) ?_
  intro hzero
  have hXzero : X = 0 := norm_eq_zero.mp (hXnorm.trans hzero.symm)
  rw [hXzero, add_zero] at hX0
  have hlt : 𝒜.spectralAbscissa < 0 :=
    (Matrix.isHurwitzStable_iff_spectralAbscissa_lt_zero 𝒜).mp h𝒜
  linarith

/-- If `𝒜` is Hurwitz stable and `‖X‖ < mdrp 𝒜` in Frobenius norm, then `𝒜 + X` remains Hurwitz
stable. -/
theorem isHurwitzStable_of_frobenius_norm_lt_mdrp {n : ℕ} (hn : 0 < n)
    {𝒜 X : Matrix (Fin n) (Fin n) ℝ} (h𝒜 : 𝒜.IsHurwitzStable)
    (hX : ‖X‖ < mdrp 𝒜) : (𝒜 + X).IsHurwitzStable := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  rw [Matrix.isHurwitzStable_iff_spectralAbscissa_lt_zero]
  by_contra hnot
  have hnonneg : 0 ≤ (𝒜 + X).spectralAbscissa := not_lt.mp hnot
  let f : ℝ → ℝ := fun t ↦ (𝒜 + t • X).spectralAbscissa
  have hf : Continuous f :=
    continuous_spectralAbscissa.comp (continuous_const.add (continuous_id.smul continuous_const))
  have hf0 : f 0 < 0 := by
    simpa [f] using (Matrix.isHurwitzStable_iff_spectralAbscissa_lt_zero 𝒜).mp h𝒜
  have hf1 : 0 ≤ f 1 := by simpa [f] using hnonneg
  have hmem : (0 : ℝ) ∈ Set.Icc (f 0) (f 1) := ⟨hf0.le, hf1⟩
  obtain ⟨t, ht, hft⟩ := intermediate_value_Icc zero_le_one hf.continuousOn hmem
  have hmdrp : mdrp 𝒜 ≤ ‖t • X‖ := mdrp_le_of_spectralAbscissa_eq_zero hft
  have hnorm_le : ‖t • X‖ ≤ ‖X‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1]
    exact mul_le_of_le_one_left (norm_nonneg X) ht.2
  linarith

/-- Sufficient Frobenius-norm condition for stability of the updated closed-loop system: if
`closedLoopMatrix A B C F` is Hurwitz stable and
`‖B * G * C + Δ‖ < mdrp (closedLoopMatrix A B C F)`,
then `updatedClosedLoopMatrix A Δ B C F G` is Hurwitz stable. -/
theorem isHurwitzStable_updatedClosedLoopMatrix_of_norm_lt {n m p : ℕ} (hn : 0 < n)
    {A Δ : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin m) ℝ}
    {C : Matrix (Fin p) (Fin n) ℝ} {F G : Matrix (Fin m) (Fin p) ℝ}
    (hnom : (closedLoopMatrix A B C F).IsHurwitzStable)
    (hnorm : ‖B * G * C + Δ‖ < mdrp (closedLoopMatrix A B C F)) :
    (updatedClosedLoopMatrix A Δ B C F G).IsHurwitzStable := by
  rw [updatedClosedLoopMatrix_eq_add]
  exact isHurwitzStable_of_frobenius_norm_lt_mdrp hn hnom hnorm

end MinimumDestabilizingRealPerturbation

/-! ### 4. Continuity-Based Lower Bound on MDRP -/

section ContinuityLowerBound

/-- Continuity of `Matrix.spectralAbscissa` yields a Frobenius-norm modulus `δ : ℝ → ℝ` around any
real matrix `𝒜` such that `‖X‖ < δ ε` implies
`𝒜.spectralAbscissa - ε < (𝒜 + X).spectralAbscissa < 𝒜.spectralAbscissa + ε`. -/
theorem exists_spectralAbscissa_modulus {n : ℕ} (𝒜 : Matrix (Fin n) (Fin n) ℝ) :
    ∃ δ : ℝ → ℝ, ∀ ε > 0, 0 < δ ε ∧
      ∀ X : Matrix (Fin n) (Fin n) ℝ, ‖X‖ < δ ε →
        |(𝒜 + X).spectralAbscissa - 𝒜.spectralAbscissa| < ε ∧
          𝒜.spectralAbscissa - ε < (𝒜 + X).spectralAbscissa ∧
          (𝒜 + X).spectralAbscissa < 𝒜.spectralAbscissa + ε := by
  have hcont : Continuous (fun X : Matrix (Fin n) (Fin n) ℝ ↦ (𝒜 + X).spectralAbscissa) :=
    continuous_spectralAbscissa.comp (continuous_const.add continuous_id)
  have hex : ∀ ε : ℝ, ∃ d : ℝ, 0 < ε → 0 < d ∧
      ∀ X : Matrix (Fin n) (Fin n) ℝ, ‖X‖ < d →
        |(𝒜 + X).spectralAbscissa - 𝒜.spectralAbscissa| < ε := fun ε ↦ by
    by_cases hε : 0 < ε
    · obtain ⟨d, hd, hball⟩ := Metric.continuousAt_iff.mp hcont.continuousAt ε hε
      refine ⟨d, fun _ ↦ ⟨hd, fun X hX ↦ ?_⟩⟩
      have hdX : dist X 0 < d := by simpa [dist_zero_right] using hX
      simpa [Real.dist_eq] using hball hdX
    · exact ⟨1, fun h ↦ absurd h hε⟩
  choose δ hδ using hex
  refine ⟨δ, fun ε hε ↦ ⟨(hδ ε hε).1, fun X hX ↦ ?_⟩⟩
  have habs := (hδ ε hε).2 X hX
  obtain ⟨hl, hu⟩ := abs_lt.mp habs
  exact ⟨habs, by linarith, by linarith⟩

/-- Supremum of continuity-modulus radii `δ ε` over `ε ∈ Set.Ioo 0 (-𝒜.spectralAbscissa)`. -/
@[expose, nolint defsWithUnderscore]
def deltaSup {n : ℕ} (𝒜 : Matrix (Fin n) (Fin n) ℝ) (δ : ℝ → ℝ) : ℝ :=
  sSup { δ ε | ε ∈ Set.Ioo 0 (-𝒜.spectralAbscissa) }

/-- Definitional expansion of `deltaSup`. -/
theorem deltaSup_def {n : ℕ} (𝒜 : Matrix (Fin n) (Fin n) ℝ) (δ : ℝ → ℝ) :
    deltaSup 𝒜 δ = sSup { δ ε | ε ∈ Set.Ioo 0 (-𝒜.spectralAbscissa) } :=
  rfl

/-- At `𝒜 = 0`, `deltaSup 0 δ = 0`. -/
@[simp]
theorem deltaSup_zero {n : ℕ} (δ : ℝ → ℝ) :
    deltaSup (0 : Matrix (Fin n) (Fin n) ℝ) δ = 0 := by
  rw [deltaSup_def]
  have h0 : (0 : Matrix (Fin n) (Fin n) ℝ).spectralAbscissa = 0 := by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · exact Matrix.spectralAbscissa_of_isEmpty 0
    · have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
      simp
  simp [h0]

/-- Any modulus function `δ : ℝ → ℝ` witnessing continuity of `spectralAbscissa` at a Hurwitz-stable
matrix `𝒜` satisfies `0 < deltaSup 𝒜 δ ≤ mdrp 𝒜`. -/
theorem deltaSup_pos_and_le_mdrp {n : ℕ} (hn : 0 < n) {𝒜 : Matrix (Fin n) (Fin n) ℝ}
    (h𝒜 : 𝒜.IsHurwitzStable) (δ : ℝ → ℝ)
    (hδ : ∀ ε > 0, 0 < δ ε ∧
      ∀ X : Matrix (Fin n) (Fin n) ℝ, ‖X‖ < δ ε →
        |(𝒜 + X).spectralAbscissa - 𝒜.spectralAbscissa| < ε) :
    0 < deltaSup 𝒜 δ ∧ deltaSup 𝒜 δ ≤ mdrp 𝒜 := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have hα_neg : 𝒜.spectralAbscissa < 0 :=
    (Matrix.isHurwitzStable_iff_spectralAbscissa_lt_zero 𝒜).mp h𝒜
  obtain ⟨X₀, hX₀, hX₀_norm⟩ := exists_frobenius_norm_eq_mdrp hn 𝒜
  let S : Set ℝ := { δ ε | ε ∈ Set.Ioo 0 (-𝒜.spectralAbscissa) }
  have hmem_ub : ∀ r ∈ S, r ≤ mdrp 𝒜 := by
    rintro r ⟨ε, hε, rfl⟩
    by_contra hlt
    have hX₀_lt : ‖X₀‖ < δ ε := hX₀_norm.symm ▸ not_le.mp hlt
    have habs := (hδ ε hε.1).2 X₀ hX₀_lt
    rw [hX₀, zero_sub, abs_neg, abs_of_neg hα_neg] at habs
    linarith [hε.2]
  have hbdd : BddAbove S := ⟨mdrp 𝒜, hmem_ub⟩
  let ε₀ : ℝ := (-𝒜.spectralAbscissa) / 2
  have hε₀ : ε₀ ∈ Set.Ioo 0 (-𝒜.spectralAbscissa) := by
    dsimp only [ε₀]
    constructor <;> linarith
  have hle : deltaSup 𝒜 δ ≤ mdrp 𝒜 := csSup_le ⟨δ ε₀, ε₀, hε₀, rfl⟩ hmem_ub
  have hpos : 0 < deltaSup 𝒜 δ :=
    lt_of_lt_of_le (hδ ε₀ hε₀.1).1 (le_csSup hbdd ⟨ε₀, hε₀, rfl⟩)
  exact ⟨hpos, hle⟩

/-- Every Hurwitz-stable matrix `𝒜` in positive dimension admits a continuity modulus `δ : ℝ → ℝ`
whose supremum `deltaSup 𝒜 δ` satisfies `0 < deltaSup 𝒜 δ ≤ mdrp 𝒜`. -/
theorem exists_deltaSup_pos_and_le_mdrp {n : ℕ} (hn : 0 < n) {𝒜 : Matrix (Fin n) (Fin n) ℝ}
    (h𝒜 : 𝒜.IsHurwitzStable) :
    ∃ δ : ℝ → ℝ,
      (∀ ε > 0, 0 < δ ε ∧
        ∀ X : Matrix (Fin n) (Fin n) ℝ, ‖X‖ < δ ε →
          |(𝒜 + X).spectralAbscissa - 𝒜.spectralAbscissa| < ε) ∧
      0 < deltaSup 𝒜 δ ∧ deltaSup 𝒜 δ ≤ mdrp 𝒜 := by
  obtain ⟨δ, hδ⟩ := exists_spectralAbscissa_modulus 𝒜
  have hδ' : ∀ ε > 0, 0 < δ ε ∧
      ∀ X : Matrix (Fin n) (Fin n) ℝ, ‖X‖ < δ ε →
        |(𝒜 + X).spectralAbscissa - 𝒜.spectralAbscissa| < ε :=
    fun ε hε ↦ ⟨(hδ ε hε).1, fun X hX ↦ (hδ ε hε).2 X hX |>.1⟩
  exact ⟨δ, hδ', deltaSup_pos_and_le_mdrp hn h𝒜 δ hδ'⟩

/-- Stability implication from a continuity modulus `δ`: for `ε ∈ Set.Ioo 0 (-𝒜.spectralAbscissa)`,
if `‖X‖ < δ ε` then `𝒜 + X` is Hurwitz stable. -/
theorem isHurwitzStable_of_frobenius_norm_lt_delta {n : ℕ} (hn : 0 < n)
    {𝒜 X : Matrix (Fin n) (Fin n) ℝ} {δ : ℝ → ℝ} {ε : ℝ}
    (hε : ε ∈ Set.Ioo 0 (-𝒜.spectralAbscissa))
    (hδ : ∀ Y : Matrix (Fin n) (Fin n) ℝ, ‖Y‖ < δ ε →
      |(𝒜 + Y).spectralAbscissa - 𝒜.spectralAbscissa| < ε)
    (hX : ‖X‖ < δ ε) : (𝒜 + X).IsHurwitzStable := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  rw [Matrix.isHurwitzStable_iff_spectralAbscissa_lt_zero]
  have habs := hδ X hX
  have hdiff : (𝒜 + X).spectralAbscissa - 𝒜.spectralAbscissa < ε := (abs_lt.mp habs).2
  linarith [hε.2]

/-- Updated closed-loop stability implication from a continuity modulus `δ`: for
`ε ∈ Set.Ioo 0 (-(closedLoopMatrix A B C F).spectralAbscissa)`, if `‖B * G * C + Δ‖ < δ ε` then
`updatedClosedLoopMatrix A Δ B C F G` is Hurwitz stable. -/
theorem isHurwitzStable_updatedClosedLoopMatrix_of_norm_lt_delta {n m p : ℕ} (hn : 0 < n)
    {A Δ : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin m) ℝ}
    {C : Matrix (Fin p) (Fin n) ℝ} {F G : Matrix (Fin m) (Fin p) ℝ}
    {δ : ℝ → ℝ} {ε : ℝ}
    (hε : ε ∈ Set.Ioo 0 (-(closedLoopMatrix A B C F).spectralAbscissa))
    (hδ : ∀ Y : Matrix (Fin n) (Fin n) ℝ, ‖Y‖ < δ ε →
      |(closedLoopMatrix A B C F + Y).spectralAbscissa -
        (closedLoopMatrix A B C F).spectralAbscissa| < ε)
    (hnorm : ‖B * G * C + Δ‖ < δ ε) :
    (updatedClosedLoopMatrix A Δ B C F G).IsHurwitzStable := by
  rw [updatedClosedLoopMatrix_eq_add]
  exact isHurwitzStable_of_frobenius_norm_lt_delta hn hε hδ hnorm

end ContinuityLowerBound

/-! ### 5. Frobenius and Minimum-Singular-Value Bounds on MDRP -/

section UpperAndSingularValueBounds

/-- Scalar-identity upper bound on MDRP: for a Hurwitz-stable matrix `𝒜` in dimension `n > 0`,
`mdrp 𝒜 ≤ -Real.sqrt n * 𝒜.spectralAbscissa`. -/
theorem mdrp_le_neg_sqrt_mul_spectralAbscissa {n : ℕ} (hn : 0 < n)
    {𝒜 : Matrix (Fin n) (Fin n) ℝ} (h𝒜 : 𝒜.IsHurwitzStable) :
    mdrp 𝒜 ≤ -Real.sqrt n * 𝒜.spectralAbscissa := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have hα : 𝒜.spectralAbscissa < 0 :=
    (Matrix.isHurwitzStable_iff_spectralAbscissa_lt_zero 𝒜).mp h𝒜
  let X : Matrix (Fin n) (Fin n) ℝ := (-𝒜.spectralAbscissa) • (1 : Matrix (Fin n) (Fin n) ℝ)
  have hspec : (𝒜 + X).spectralAbscissa = 0 := by
    have h := Matrix.spectralAbscissa_add_ofReal_smul_one 𝒜 (-𝒜.spectralAbscissa)
    rw [add_neg_cancel] at h
    exact h
  have hle : mdrp 𝒜 ≤ ‖X‖ := mdrp_le_of_spectralAbscissa_eq_zero hspec
  have hnorm : ‖X‖ = -Real.sqrt n * 𝒜.spectralAbscissa := by
    rw [Matrix.frobenius_norm_smul_one, Fintype.card_fin, Real.norm_eq_abs,
      abs_of_pos (neg_pos.mpr hα)]
    ring
  exact hnorm ▸ hle

private lemma frobenius_norm_rankOne_unit_cols {n : ℕ}
    (U V : Matrix.unitaryGroup (Fin n) ℝ) (k : Fin n) :
    ‖Matrix.of fun i j ↦ (U : Matrix (Fin n) (Fin n) ℝ) i k *
      (V : Matrix (Fin n) (Fin n) ℝ) j k‖ = 1 := by
  let E : Matrix (Fin n) (Fin n) ℝ := Matrix.diagonal (Pi.single k (1 : ℝ))
  have hmat : (Matrix.of fun i j ↦ (U : Matrix (Fin n) (Fin n) ℝ) i k *
      (V : Matrix (Fin n) (Fin n) ℝ) j k) =
      (U : Matrix (Fin n) (Fin n) ℝ) * E * (V : Matrix (Fin n) (Fin n) ℝ)ᴴ := by
    ext i j
    rw [Matrix.mul_apply]
    simp only [Matrix.of_apply, Matrix.mul_diagonal, Matrix.conjTranspose_apply, star_trivial, E]
    rw [Finset.sum_eq_single k]
    · simp
    · intro a _ ha
      simp [ha]
    · intro hk
      exact absurd (Finset.mem_univ k) hk
  have hstar : (V : Matrix (Fin n) (Fin n) ℝ)ᴴ =
      ((star V : Matrix.unitaryGroup (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) := rfl
  rw [hmat, hstar, Matrix.frobenius_norm_mul_unitary, Matrix.frobenius_norm_unitary_mul]
  simp [E, Matrix.frobenius_norm_diagonal, PiLp.norm_single]

/-- Minimum-singular-value upper bound on MDRP: for any Hurwitz-stable matrix `𝒜` in dimension
`n > 0`, `mdrp 𝒜 ≤ 𝒜.minSingularValue`. -/
theorem mdrp_le_minSingularValue {n : ℕ} (hn : 0 < n) {𝒜 : Matrix (Fin n) (Fin n) ℝ}
    (h𝒜 : 𝒜.IsHurwitzStable) : mdrp 𝒜 ≤ 𝒜.minSingularValue := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  obtain ⟨U, V, σ, hSVD, hσ⟩ := Matrix.exists_unitary_full_svd 𝒜
  obtain ⟨hσ_nonneg, _, h𝒜_eq⟩ := (Matrix.isUnitaryFullSVD_def 𝒜 U σ V).mp hSVD
  let k : Fin (min n n) := ⟨min n n - 1, Nat.sub_lt (by omega) zero_lt_one⟩
  let k₀ : Fin n := ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩
  have hk_val : (k : ℕ) = (k₀ : ℕ) := by simp [k, k₀]
  let R₁ : Matrix (Fin n) (Fin n) ℝ :=
    Matrix.of fun i j ↦ (U : Matrix (Fin n) (Fin n) ℝ) i k₀ *
      (V : Matrix (Fin n) (Fin n) ℝ) j k₀
  let X : Matrix (Fin n) (Fin n) ℝ := -(σ k) • R₁
  have hX_norm : ‖X‖ = σ k := by
    rw [norm_smul, frobenius_norm_rankOne_unit_cols U V k₀, mul_one, Real.norm_eq_abs,
      abs_neg, abs_of_nonneg (hσ_nonneg k)]
  let v : Fin n → ℝ := fun j ↦ (V : Matrix (Fin n) (Fin n) ℝ) j k₀
  have hv_ne : v ≠ 0 := by
    intro hv0
    have hVV : ((V : Matrix (Fin n) (Fin n) ℝ)ᴴ * (V : Matrix (Fin n) (Fin n) ℝ)) k₀ k₀ = 1 := by
      have hunit : (V : Matrix (Fin n) (Fin n) ℝ)ᴴ * (V : Matrix (Fin n) (Fin n) ℝ) = 1 := by
        simpa only [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp V.2
      rw [hunit, Matrix.one_apply_eq]
    have hzero : ((V : Matrix (Fin n) (Fin n) ℝ)ᴴ * (V : Matrix (Fin n) (Fin n) ℝ)) k₀ k₀ = 0 := by
      rw [Matrix.mul_apply]
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      have hj : v j = 0 := congrFun hv0 j
      simp [v, hj]
    linarith
  have hVv : (V : Matrix (Fin n) (Fin n) ℝ)ᴴ *ᵥ v = Pi.single k₀ 1 := by
    ext a
    have hVV : ((V : Matrix (Fin n) (Fin n) ℝ)ᴴ * (V : Matrix (Fin n) (Fin n) ℝ)) a k₀ =
        (1 : Matrix (Fin n) (Fin n) ℝ) a k₀ := by
      have hunit : (V : Matrix (Fin n) (Fin n) ℝ)ᴴ * (V : Matrix (Fin n) (Fin n) ℝ) = 1 := by
        simpa only [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp V.2
      rw [hunit]
    simpa only [Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Matrix.one_apply, Pi.single_apply, eq_comm, v] using hVV
  have hAX_mulVec : (𝒜 + X) *ᵥ v = 0 := by
    have hR₁v : R₁ *ᵥ v = fun i ↦ (U : Matrix (Fin n) (Fin n) ℝ) i k₀ := by
      ext i
      simp only [Matrix.mulVec, dotProduct, R₁, Matrix.of_apply]
      calc ∑ j : Fin n, (U : Matrix (Fin n) (Fin n) ℝ) i k₀ * v j * v j
          = (U : Matrix (Fin n) (Fin n) ℝ) i k₀ * ∑ j : Fin n, v j * v j := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ ↦ by ring
        _ = (U : Matrix (Fin n) (Fin n) ℝ) i k₀ * 1 := by
            congr 1
            have h1 := congrFun hVv k₀
            simpa [Matrix.mulVec, dotProduct, v] using h1
        _ = (U : Matrix (Fin n) (Fin n) ℝ) i k₀ := mul_one _
    have hSv : Matrix.rectDiagMatrix (fun i ↦ algebraMap ℝ ℝ (σ i)) *ᵥ Pi.single k₀ 1 =
        (σ k) • Pi.single k₀ 1 := by
      ext i
      simp only [Matrix.mulVec, dotProduct, Pi.single_apply, mul_ite, mul_one, mul_zero,
        Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Pi.smul_apply, smul_eq_mul]
      by_cases hik : i = k₀
      · subst hik
        simp only [Matrix.rectDiagMatrix_apply, ↓reduceDIte]
        change σ ⟨(k₀ : ℕ), _⟩ = σ k
        congr 1
        exact Fin.ext hk_val.symm
      · have hne : (i : ℕ) ≠ (k₀ : ℕ) := Fin.val_ne_of_ne hik
        simp [Matrix.rectDiagMatrix_apply, hne, hik]
    have h𝒜v : 𝒜 *ᵥ v = (σ k) • fun i ↦ (U : Matrix (Fin n) (Fin n) ℝ) i k₀ := by
      have h1 : (V : Matrix (Fin n) (Fin n) ℝ)ᴴ *ᵥ v = Pi.single k₀ 1 := hVv
      have h2 : Matrix.rectDiagMatrix (fun i ↦ algebraMap ℝ ℝ (σ i)) *ᵥ Pi.single k₀ 1 =
          (σ k) • Pi.single k₀ 1 := hSv
      rw [h𝒜_eq, Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, h1, h2,
        Matrix.mulVec_smul]
      ext i
      simp only [Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct, Pi.single_apply,
        mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    rw [Matrix.add_mulVec, Matrix.smul_mulVec, h𝒜v, hR₁v, neg_smul, add_neg_cancel]
  have hdet : (𝒜 + X).det = 0 := Matrix.exists_mulVec_eq_zero_iff.mp ⟨v, hv_ne, hAX_mulVec⟩
  have h0_spec : (0 : ℂ) ∈ spectrum ℂ (𝒜 + X).toComplex := by
    have hreal : (𝒜 + X).charpoly.eval 0 = 0 := by
      rw [Matrix.eval_charpoly, Matrix.scalar_apply, ← Matrix.smul_one_eq_diagonal, zero_smul,
        zero_sub, Matrix.det_neg, hdet, mul_zero]
    rw [Matrix.mem_spectrum_toComplex_iff_aeval_eq_zero]
    have hmap : Polynomial.aeval (0 : ℂ) (𝒜 + X).charpoly =
        (((𝒜 + X).charpoly.eval 0 : ℝ) : ℂ) := by
      rw [Polynomial.aeval_def]
      exact Polynomial.eval₂_hom (algebraMap ℝ ℂ) 0
    rw [hmap, hreal, Complex.ofReal_zero]
  have hspec1 : 0 ≤ (𝒜 + X).spectralAbscissa := by
    simpa using Matrix.re_le_spectralAbscissa h0_spec
  let f : ℝ → ℝ := fun t ↦ (𝒜 + t • X).spectralAbscissa
  have hf : Continuous f :=
    continuous_spectralAbscissa.comp (continuous_const.add (continuous_id.smul continuous_const))
  have hf0 : f 0 < 0 := by
    simpa [f] using (Matrix.isHurwitzStable_iff_spectralAbscissa_lt_zero 𝒜).mp h𝒜
  have hf1 : 0 ≤ f 1 := by simpa [f] using hspec1
  obtain ⟨t, ht, hft⟩ := intermediate_value_Icc zero_le_one hf.continuousOn ⟨hf0.le, hf1⟩
  have hmdrp : mdrp 𝒜 ≤ ‖t • X‖ := mdrp_le_of_spectralAbscissa_eq_zero hft
  have hnorm_le : ‖t • X‖ ≤ σ k := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1, hX_norm]
    exact mul_le_of_le_one_left (hσ_nonneg k) ht.2
  rw [Matrix.minSingularValue_def, Fintype.card_fin]
  have hk_sub : (k : ℕ) = n - 1 := by simp [k]
  exact hmdrp.trans (hnorm_le.trans_eq ((hσ k).trans (congrArg _ hk_sub)))

/-- Combined upper bound `min 𝒜.minSingularValue (-Real.sqrt n * 𝒜.spectralAbscissa)` on
`mdrp 𝒜`. -/
@[expose, nolint defsWithUnderscore]
def mdrpUpperBound {n : ℕ} (𝒜 : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  min 𝒜.minSingularValue (-Real.sqrt n * 𝒜.spectralAbscissa)

/-- Definitional expansion of `mdrpUpperBound`. -/
theorem mdrpUpperBound_def {n : ℕ} (𝒜 : Matrix (Fin n) (Fin n) ℝ) :
    mdrpUpperBound 𝒜 = min 𝒜.minSingularValue (-Real.sqrt n * 𝒜.spectralAbscissa) :=
  rfl

/-- At the zero matrix, `mdrpUpperBound 0 = 0`. -/
@[simp]
theorem mdrpUpperBound_zero {n : ℕ} : mdrpUpperBound (0 : Matrix (Fin n) (Fin n) ℝ) = 0 := by
  rw [mdrpUpperBound_def, Matrix.minSingularValue_zero]
  have h0 : (0 : Matrix (Fin n) (Fin n) ℝ).spectralAbscissa = 0 := by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · exact Matrix.spectralAbscissa_of_isEmpty 0
    · have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
      simp
  simp [h0]

/-- Combined upper bound on `mdrp 𝒜`: for a Hurwitz-stable matrix `𝒜` in dimension `n > 0`,
`mdrp 𝒜 ≤ mdrpUpperBound 𝒜`. -/
theorem mdrp_le_mdrpUpperBound {n : ℕ} (hn : 0 < n) {𝒜 : Matrix (Fin n) (Fin n) ℝ}
    (h𝒜 : 𝒜.IsHurwitzStable) : mdrp 𝒜 ≤ mdrpUpperBound 𝒜 :=
  le_min (mdrp_le_minSingularValue hn h𝒜) (mdrp_le_neg_sqrt_mul_spectralAbscissa hn h𝒜)

private lemma norm_toEuclideanLin_complex_le_frobenius {n : ℕ}
    (X : Matrix (Fin n) (Fin n) ℝ) (v : EuclideanSpace ℂ (Fin n)) :
    ‖X.toComplex.toEuclideanLin v‖ ≤ ‖X‖ * ‖v‖ := by
  refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg X) (norm_nonneg v))).mp ?_
  rw [mul_pow, EuclideanSpace.norm_sq_eq]
  have hXsq : ‖X‖ ^ 2 = ∑ i : Fin n, ∑ j : Fin n, ‖X i j‖ ^ 2 := by
    rw [Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow,
      Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity)]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    simp
  rw [hXsq, Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  let row : EuclideanSpace ℂ (Fin n) := WithLp.toLp 2 (fun j ↦ (X i j : ℂ))
  have hinner : (X.toComplex.toEuclideanLin v).ofLp i = ⟪row, v⟫_ℂ := by
    simp only [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, PiLp.inner_apply,
      RCLike.inner_apply, row, Matrix.toComplex_apply, RCLike.re_to_real, RCLike.im_to_real,
      Complex.ofReal_zero, zero_mul, add_zero, Complex.conj_ofReal]
    refine Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
  have hcs := norm_inner_le_norm (𝕜 := ℂ) row v
  rw [← hinner] at hcs
  have hsq : ‖(X.toComplex.toEuclideanLin v).ofLp i‖ ^ 2 ≤ ‖row‖ ^ 2 * ‖v‖ ^ 2 := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) hcs 2
  have hrow : ‖row‖ ^ 2 = ∑ j : Fin n, ‖X i j‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp [row]
  exact hrow ▸ hsq

/-- General Hinrichsen–Pritchard complex-stability-radius lower bound: for any square real matrix
`𝒜` in dimension `n > 0`, there exists a frequency `ω : ℝ` such that the minimum singular value of
`𝒜 - i ω I` is at most `mdrp 𝒜`. -/
theorem exists_freq_minSingularValue_le_mdrp {n : ℕ} (hn : 0 < n)
    (𝒜 : Matrix (Fin n) (Fin n) ℝ) :
    ∃ ω : ℝ,
      (𝒜.toComplex - ((ω : ℂ) * Complex.I) • (1 : Matrix (Fin n) (Fin n) ℂ)).minSingularValue ≤
        mdrp 𝒜 := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  obtain ⟨X, hX0, hXnorm⟩ := exists_frobenius_norm_eq_mdrp hn 𝒜
  obtain ⟨z, hz, hz_re⟩ := Matrix.exists_mem_spectrum_re_eq_spectralAbscissa (𝒜 + X)
  have hzero_re : z.re = 0 := hz_re.trans hX0
  have hz_eq : z = (z.im : ℂ) * Complex.I :=
    Complex.ext (by simp [hzero_re]) (by simp)
  have hdet : (z • (1 : Matrix (Fin n) (Fin n) ℂ) - (𝒜 + X).toComplex).det = 0 := by
    have hcp := (Matrix.mem_spectrum_iff_charpoly_eval_eq_zero (𝒜 + X).toComplex z).mp hz
    rwa [Matrix.eval_charpoly, Matrix.scalar_apply, ← Matrix.smul_one_eq_diagonal] at hcp
  obtain ⟨v₀, hv₀_ne, hv₀_mul⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  let v : EuclideanSpace ℂ (Fin n) := WithLp.toLp 2 v₀
  have hv_ne : v ≠ 0 := fun h ↦ hv₀_ne (congrArg WithLp.ofLp h)
  have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv_ne
  let M : Matrix (Fin n) (Fin n) ℂ :=
    𝒜.toComplex - ((z.im : ℂ) * Complex.I) • (1 : Matrix (Fin n) (Fin n) ℂ)
  have hMv : M.toEuclideanLin v = -X.toComplex.toEuclideanLin v := by
    apply PiLp.ext
    intro i
    have hrow := congrFun hv₀_mul i
    simp only [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, Pi.sub_apply,
      Pi.smul_apply, smul_eq_mul, Matrix.toComplex_add, Matrix.add_mulVec, Pi.add_apply,
      Pi.zero_apply] at hrow
    simp only [Matrix.toLpLin_apply, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
      Pi.sub_apply, Pi.smul_apply, smul_eq_mul, PiLp.neg_apply, M, v]
    rw [← hz_eq]
    linear_combination -hrow
  have hsing := M.minSingularValue_mul_norm_le v
  have hTv_le : ‖M.toEuclideanLin v‖ ≤ ‖X‖ * ‖v‖ := calc
    ‖M.toEuclideanLin v‖ = ‖-X.toComplex.toEuclideanLin v‖ := by rw [hMv]
    _ = ‖X.toComplex.toEuclideanLin v‖ := norm_neg _
    _ ≤ ‖X‖ * ‖v‖ := norm_toEuclideanLin_complex_le_frobenius X v
  have hle : M.minSingularValue * ‖v‖ ≤ ‖X‖ * ‖v‖ := hsing.trans hTv_le
  refine ⟨z.im, ?_⟩
  rw [← hXnorm]
  exact le_of_mul_le_mul_right hle hv_pos

/-- Hinrichsen–Pritchard complex-stability-radius `H_∞` lower bound on MDRP: for any
Hurwitz-stable matrix `𝒜` in dimension `n > 0`, `(resolventHInfNorm 𝒜)⁻¹ ≤ mdrp 𝒜`. -/
theorem inv_resolventHInfNorm_le_mdrp {n : ℕ} (hn : 0 < n)
    {𝒜 : Matrix (Fin n) (Fin n) ℝ} (h𝒜 : 𝒜.IsHurwitzStable) :
    (resolventHInfNorm 𝒜)⁻¹ ≤ mdrp 𝒜 := by
  obtain ⟨ω, hω⟩ := exists_freq_minSingularValue_le_mdrp hn 𝒜
  have hop_eq := opNorm_resolvent_imag_eq_inv_minSingularValue hn h𝒜 ω
  have hop_le :
      ‖((((ω : ℂ) * Complex.I) • (1 : Matrix (Fin n) (Fin n) ℂ) -
        𝒜.toComplex)⁻¹).toEuclideanLin.toContinuousLinearMap‖ ≤ resolventHInfNorm 𝒜 := by
    rw [resolventHInfNorm_eq_sSup_imag hn h𝒜]
    exact le_csSup (resolvent_imag_bddAbove hn h𝒜) ⟨ω, rfl⟩
  have hinv_le : (resolventHInfNorm 𝒜)⁻¹ ≤
      (𝒜.toComplex - ((ω : ℂ) * Complex.I) • (1 : Matrix (Fin n) (Fin n) ℂ)).minSingularValue := by
    rw [← inv_inv (𝒜.toComplex - ((ω : ℂ) * Complex.I) • 1).minSingularValue, ← hop_eq]
    exact inv_anti₀ (hop_eq ▸ inv_pos.mpr (minSingularValue_pos_of_isUnit_imag hn h𝒜 ω)) hop_le
  exact hinv_le.trans hω

private lemma singularValues_real_eq_toComplex {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (i : Fin (min m n)) :
    (Matrix.toEuclideanLin A).singularValues i =
      (Matrix.toEuclideanLin A.toComplex).singularValues i := by
  obtain ⟨U, V, σ, hSVD, hσ⟩ := Matrix.exists_unitary_full_svd A
  obtain ⟨hnonneg, hanti, hA⟩ := (Matrix.isUnitaryFullSVD_def A U σ V).mp hSVD
  have hUc : (U : Matrix (Fin m) (Fin m) ℝ).toComplex ∈ Matrix.unitaryGroup (Fin m) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose,
      ← Matrix.toComplex_conjTranspose, ← Matrix.toComplex_mul]
    have hU : (U : Matrix (Fin m) (Fin m) ℝ)ᴴ * (U : Matrix (Fin m) (Fin m) ℝ) = 1 := by
      simpa only [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp U.2
    rw [hU, Matrix.toComplex_one]
  have hVc : (V : Matrix (Fin n) (Fin n) ℝ).toComplex ∈ Matrix.unitaryGroup (Fin n) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose,
      ← Matrix.toComplex_conjTranspose, ← Matrix.toComplex_mul]
    have hV : (V : Matrix (Fin n) (Fin n) ℝ)ᴴ * (V : Matrix (Fin n) (Fin n) ℝ) = 1 := by
      simpa only [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp V.2
    rw [hV, Matrix.toComplex_one]
  have hSVDc : Matrix.IsUnitaryFullSVD A.toComplex ⟨_, hUc⟩ σ ⟨_, hVc⟩ := by
    refine (Matrix.isUnitaryFullSVD_def A.toComplex ⟨_, hUc⟩ σ ⟨_, hVc⟩).mpr
      ⟨hnonneg, hanti, ?_⟩
    conv_lhs => rw [hA]
    simp only [Matrix.toComplex_mul, Matrix.toComplex_conjTranspose]
    congr 2
    ext a b
    simp only [Matrix.toComplex_apply, Matrix.rectDiagMatrix_apply, RCLike.re_to_real,
      RCLike.im_to_real, Complex.ofReal_zero, zero_mul, add_zero]
    split_ifs <;> simp
  rw [← hσ i, Matrix.singularValues_eq_of_isUnitaryFullSVD hSVDc i]

/-- Hinrichsen–Pritchard singular-value lower bound for symmetric matrices: if `𝒜.IsSymm` in
dimension `n > 0`, then `𝒜.minSingularValue ≤ mdrp 𝒜`. -/
theorem minSingularValue_le_mdrp {n : ℕ} (hn : 0 < n) {𝒜 : Matrix (Fin n) (Fin n) ℝ}
    (hsymm : 𝒜.IsSymm) :
    𝒜.minSingularValue ≤ mdrp 𝒜 := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  obtain ⟨X, hX0, hXnorm⟩ := exists_frobenius_norm_eq_mdrp hn 𝒜
  obtain ⟨z, hz, hz_re⟩ := Matrix.exists_mem_spectrum_re_eq_spectralAbscissa (𝒜 + X)
  have hzero_re : z.re = 0 := hz_re.trans hX0
  have hz_star : star z = -z := Complex.ext (by simp [hzero_re]) (by simp)
  have hdet : (z • (1 : Matrix (Fin n) (Fin n) ℂ) - (𝒜 + X).toComplex).det = 0 := by
    have hcp := (Matrix.mem_spectrum_iff_charpoly_eval_eq_zero (𝒜 + X).toComplex z).mp hz
    rwa [Matrix.eval_charpoly, Matrix.scalar_apply, ← Matrix.smul_one_eq_diagonal] at hcp
  obtain ⟨v₀, hv₀_ne, hv₀_mul⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  let v : EuclideanSpace ℂ (Fin n) := WithLp.toLp 2 v₀
  have hv_ne : v ≠ 0 := fun h ↦ hv₀_ne (congrArg WithLp.ofLp h)
  have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv_ne
  let w : EuclideanSpace ℂ (Fin n) := 𝒜.toComplex.toEuclideanLin v
  have hXv : X.toComplex.toEuclideanLin v = z • v - w := by
    apply PiLp.ext
    intro i
    have hrow := congrFun hv₀_mul i
    simp only [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, Pi.sub_apply,
      Pi.smul_apply, smul_eq_mul, Matrix.toComplex_add, Matrix.add_mulVec, Pi.add_apply,
      Pi.zero_apply] at hrow
    simp only [Matrix.toLpLin_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, w, v]
    linear_combination -hrow
  have h𝒜H : 𝒜.toComplexᴴ = 𝒜.toComplex := by
    have hAT : 𝒜ᴴ = 𝒜 := hsymm
    rw [← Matrix.toComplex_conjTranspose, hAT]
  have hinner_symm : ⟪w, v⟫_ℂ = ⟪v, w⟫_ℂ := by
    dsimp only [w]
    rw [← LinearMap.adjoint_inner_right, ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint, h𝒜H]
  have hnorm_sq : ‖w‖ ^ 2 ≤ ‖X.toComplex.toEuclideanLin v‖ ^ 2 := by
    have hre_zero : RCLike.re ⟪z • v, w⟫_ℂ = 0 := by
      have h1 : ⟪z • v, w⟫_ℂ = (-z) * ⟪v, w⟫_ℂ := by
        rw [inner_smul_left]
        change star z * ⟪v, w⟫_ℂ = (-z) * ⟪v, w⟫_ℂ
        rw [hz_star]
      have h2 : ⟪w, z • v⟫_ℂ = z * ⟪v, w⟫_ℂ := by
        rw [inner_smul_right, hinner_symm]
      have hsum : ⟪z • v, w⟫_ℂ + ⟪w, z • v⟫_ℂ = 0 := by
        rw [h1, h2]
        ring
      have hconj : ⟪w, z • v⟫_ℂ = star ⟪z • v, w⟫_ℂ := (inner_conj_symm w (z • v)).symm
      rw [hconj] at hsum
      have hre := congrArg Complex.re hsum
      simp only [Complex.add_re, Complex.star_def, Complex.conj_re, Complex.zero_re] at hre
      change (⟪z • v, w⟫_ℂ).re = 0
      linarith
    have hexp : ‖z • v - w‖ ^ 2 = ‖z • v‖ ^ 2 + ‖w‖ ^ 2 := by
      rw [norm_sub_sq (𝕜 := ℂ) (z • v) w, hre_zero]
      ring
    rw [hXv, hexp]
    linarith [sq_nonneg ‖z • v‖]
  have hw_le : ‖w‖ ≤ ‖X‖ * ‖v‖ :=
    (sq_le_sq₀ (norm_nonneg w) (mul_nonneg (norm_nonneg X) (norm_nonneg v))).mp
      (hnorm_sq.trans ((sq_le_sq₀ (norm_nonneg _)
        (mul_nonneg (norm_nonneg X) (norm_nonneg v))).mpr
        (norm_toEuclideanLin_complex_le_frobenius X v)))
  have hsing := 𝒜.toComplex.minSingularValue_mul_norm_le v
  have hsing_le : 𝒜.toComplex.minSingularValue ≤ ‖X‖ :=
    le_of_mul_le_mul_right (hsing.trans hw_le) hv_pos
  rw [Matrix.minSingularValue_def, Fintype.card_fin] at hsing_le
  let k : Fin (min n n) := ⟨min n n - 1, Nat.sub_lt (by omega) zero_lt_one⟩
  have hk_val : (k : ℕ) = n - 1 := by simp [k]
  rw [Matrix.minSingularValue_def, Fintype.card_fin, ← hk_val,
    singularValues_real_eq_toComplex 𝒜 k, hk_val, ← hXnorm]
  exact hsing_le

/-- Explicit `2 × 2` non-symmetric Hurwitz-stable matrix `![![-1, 10], ![-10, -1]]` showing that
`mdrp 𝒜 < 𝒜.minSingularValue` can hold when `𝒜` is not symmetric (`mdrp 𝒜 ≤ √2 < √101`). -/
theorem exists_hurwitzStable_mdrp_lt_minSingularValue :
    ∃ 𝒜 : Matrix (Fin 2) (Fin 2) ℝ,
      𝒜.IsHurwitzStable ∧ mdrp 𝒜 < 𝒜.minSingularValue := by
  let 𝒜 : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![-1, 10], ![-10, -1]]
  have h𝒜 : 𝒜.IsHurwitzStable := by
    rw [Matrix.isHurwitzStable_fin_two_iff, Matrix.trace_fin_two, Matrix.det_fin_two]
    norm_num [𝒜]
  have hmdrp : mdrp 𝒜 ≤ Real.sqrt 2 := by
    have hspec : (𝒜 + (1 : Matrix (Fin 2) (Fin 2) ℝ)).spectralAbscissa = 0 := by
      have hchar : (𝒜 + (1 : Matrix (Fin 2) (Fin 2) ℝ)).charpoly = X ^ 2 + C 100 := by
        have htr : (𝒜 + (1 : Matrix (Fin 2) (Fin 2) ℝ)).trace = 0 := by
          rw [Matrix.trace_fin_two]
          norm_num [𝒜]
        have hdt : (𝒜 + (1 : Matrix (Fin 2) (Fin 2) ℝ)).det = 100 := by
          rw [Matrix.det_fin_two]
          norm_num [𝒜]
        rw [Matrix.charpoly_fin_two, htr, hdt]
        simp
      have hmem : ∀ z : ℂ, z ∈ spectrum ℂ (𝒜 + (1 : Matrix (Fin 2) (Fin 2) ℝ)).toComplex ↔
          z ^ 2 + 100 = 0 := fun z ↦ by
        rw [Matrix.mem_spectrum_toComplex_iff_aeval_eq_zero, hchar]
        simp
      have h10i :
          (10 * Complex.I) ∈ spectrum ℂ (𝒜 + (1 : Matrix (Fin 2) (Fin 2) ℝ)).toComplex := by
        rw [hmem]
        have hpow : (10 * Complex.I) ^ 2 + 100 = (0 : ℂ) := by
          calc (10 * Complex.I) ^ 2 + 100
              = 100 * Complex.I ^ 2 + 100 := by ring
            _ = 100 * (-1) + 100 := by rw [Complex.I_sq]
            _ = 0 := by norm_num
        exact hpow
      refine le_antisymm ?_ ?_
      · rw [Matrix.spectralAbscissa_le_iff_forall_re_le]
        intro z hz
        have hz2 : z ^ 2 = -100 := add_eq_zero_iff_eq_neg.mp ((hmem z).mp hz)
        have him : z.re * z.im = 0 := by
          have := congrArg Complex.im hz2
          simp [sq] at this
          linarith
        rcases mul_eq_zero.mp him with hre | him0
        · exact hre.le
        · have hre2 : z.re ^ 2 = -100 := by
            have := congrArg Complex.re hz2
            simp [sq, him0] at this
            linarith
          nlinarith [sq_nonneg z.re]
      · simpa using Matrix.re_le_spectralAbscissa h10i
    have hle := mdrp_le_of_spectralAbscissa_eq_zero hspec
    simpa [Matrix.frobenius_norm_one] using hle
  have hsing : Real.sqrt 101 ≤ 𝒜.minSingularValue := by
    rw [Matrix.minSingularValue_def, Fintype.card_fin]
    set T := Matrix.toEuclideanLin 𝒜
    have hfin : Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2 := finrank_euclideanSpace_fin
    let idx : Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2))) := Fin.cast hfin.symm 1
    let v : EuclideanSpace ℝ (Fin 2) := T.rightSingularBasis idx
    have hv1 : ‖v‖ = 1 := T.rightSingularBasis.norm_eq_one idx
    have hidx : (idx : ℕ) = 1 := rfl
    have hnorm_v : ‖T v‖ = T.singularValues 1 :=
      (T.norm_apply_rightSingularBasis idx).trans (congrArg T.singularValues hidx)
    have hTv_sq : ‖T v‖ ^ 2 = 101 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp only [T, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two, 𝒜,
        Matrix.of_apply, Real.norm_eq_abs, sq_abs]
      have hv_sq : v.ofLp 0 ^ 2 + v.ofLp 1 ^ 2 = 1 := by
        have := congrArg (· ^ 2) hv1
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two] at this
        simpa [Real.norm_eq_abs, sq_abs] using this
      calc ((-1 : ℝ) * v.ofLp 0 + 10 * v.ofLp 1) ^ 2 +
            ((-10 : ℝ) * v.ofLp 0 + (-1 : ℝ) * v.ofLp 1) ^ 2
          = 101 * (v.ofLp 0 ^ 2 + v.ofLp 1 ^ 2) := by ring
        _ = 101 * 1 := by rw [hv_sq]
        _ = 101 := mul_one 101
    have hsing_sq : T.singularValues 1 ^ 2 = 101 := hnorm_v ▸ hTv_sq
    rw [← Real.sqrt_sq (T.singularValues_nonneg 1), hsing_sq]
  have hlt : Real.sqrt 2 < Real.sqrt 101 := Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  exact ⟨𝒜, h𝒜, lt_of_le_of_lt hmdrp (lt_of_lt_of_le hlt hsing)⟩

end UpperAndSingularValueBounds

/-! ### 6. Exact MDRP Formula for Symmetric Closed-Loop Matrices -/

section SymmetricExactness

/-- For a Hurwitz-stable real symmetric matrix `𝒜` in dimension `n > 0`, the minimum singular value
equals `-𝒜.spectralAbscissa`. -/
theorem minSingularValue_eq_neg_spectralAbscissa_of_isSymm {n : ℕ} (hn : 0 < n)
    {𝒜 : Matrix (Fin n) (Fin n) ℝ} (hsymm : 𝒜.IsSymm) (h𝒜 : 𝒜.IsHurwitzStable) :
    𝒜.minSingularValue = -𝒜.spectralAbscissa := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have : NeZero n := ⟨hn.ne'⟩
  have hHerm : 𝒜.IsHermitian := hsymm
  have hSymmLin : LinearMap.IsSymmetric (Matrix.toEuclideanLin 𝒜) :=
    Matrix.isSymmetric_toEuclideanLin_iff.mpr hHerm
  have hfin : Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) = n := finrank_euclideanSpace_fin
  let e := hSymmLin.eigenvectorBasis hfin
  let μ := hSymmLin.eigenvalues hfin
  have hμ_anti : Antitone μ := hSymmLin.eigenvalues_antitone hfin
  have hlin : Matrix.toEuclideanLin 𝒜 =
      Matrix.toLin e.toBasis e.toBasis (Matrix.diagonal μ) := by
    refine e.toBasis.ext fun j ↦ ?_
    rw [OrthonormalBasis.coe_toBasis, Matrix.toLin_diagonal_apply_self]
    exact hSymmLin.apply_eigenvectorBasis hfin j
  have hchar : 𝒜.charpoly = ∏ i : Fin n, (X - C (μ i)) := by
    let b₀ := (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
    let P : Matrix (Fin n) (Fin n) ℝ := b₀.toMatrix e.toBasis
    let Q : Matrix (Fin n) (Fin n) ℝ := e.toBasis.toMatrix b₀
    have hQP : Q * P = 1 := by
      rw [basis_toMatrix_mul e.toBasis b₀ e.toBasis P, b₀.toLin_toMatrix, LinearMap.toMatrix_id]
    have h𝒜_eq : 𝒜 = P * (Matrix.diagonal μ * Q) := by
      apply Matrix.toEuclideanLin.injective
      rw [Matrix.toEuclideanLin_eq_toLin_orthonormal]
      change Matrix.toLin b₀ b₀ 𝒜 = Matrix.toLin b₀ b₀ (P * (Matrix.diagonal μ * Q))
      rw [Matrix.toLin_mul b₀ e.toBasis b₀, Matrix.toLin_mul b₀ e.toBasis e.toBasis,
        b₀.toLin_toMatrix, e.toBasis.toLin_toMatrix, LinearMap.id_comp, LinearMap.comp_id]
      exact hlin
    rw [h𝒜_eq, Matrix.charpoly_mul_comm, Matrix.mul_assoc, hQP, Matrix.mul_one,
      Matrix.charpoly_diagonal]
  have heig_spec : ∀ i : Fin n, (μ i : ℂ) ∈ spectrum ℂ 𝒜.toComplex := fun i ↦ by
    rw [Matrix.mem_spectrum_toComplex_iff_aeval_eq_zero, hchar, map_prod]
    refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
    simp
  have heig_neg : ∀ i : Fin n, μ i < 0 := fun i ↦ by
    have hlt := (Matrix.isHurwitzStable_iff_spectralAbscissa_lt_zero 𝒜).mp h𝒜
    exact_mod_cast (Matrix.re_le_spectralAbscissa (heig_spec i)).trans_lt hlt
  have hα_eq : 𝒜.spectralAbscissa = μ ⟨0, hn⟩ := by
    refine le_antisymm ?_ (by simpa using Matrix.re_le_spectralAbscissa (heig_spec ⟨0, hn⟩))
    rw [Matrix.spectralAbscissa_le_iff_forall_re_le]
    intro z hz
    rw [Matrix.mem_spectrum_toComplex_iff_aeval_eq_zero, hchar, map_prod,
      Finset.prod_eq_zero_iff] at hz
    obtain ⟨i, _, hi⟩ := hz
    simp only [map_sub, Polynomial.aeval_X, Polynomial.aeval_C, sub_eq_zero] at hi
    have hre : z.re = μ i := by
      have := congrArg Complex.re hi
      simpa using this
    rw [hre]
    exact hμ_anti (Fin.zero_le i)
  have hanti_norm : Antitone fun k : Fin n ↦ ‖μ (Fin.revPerm k)‖ := by
    intro a b hab
    dsimp only
    have hrev : Fin.revPerm b ≤ Fin.revPerm a := Fin.rev_le_rev.mpr hab
    have hle : μ (Fin.revPerm a) ≤ μ (Fin.revPerm b) := hμ_anti hrev
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_neg (heig_neg _), abs_of_neg (heig_neg _)]
    linarith
  let k₀ : Fin n := ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩
  have hsing := Matrix.singularValues_toLin_diagonal e μ Fin.revPerm hanti_norm k₀
  have hrev0 : Fin.revPerm k₀ = ⟨0, hn⟩ := by
    ext
    simp [k₀]
    omega
  rw [Matrix.minSingularValue_def, Fintype.card_fin, show (n - 1 : ℕ) = (k₀ : ℕ) from rfl, hlin,
    hsing, hrev0, Real.norm_eq_abs, abs_of_neg (heig_neg ⟨0, hn⟩), hα_eq]

/-- For a symmetric Hurwitz-stable matrix `𝒜` in dimension `n > 0`, the combined upper bound
`mdrpUpperBound 𝒜` simplifies to `-𝒜.spectralAbscissa`. -/
theorem mdrpUpperBound_eq_neg_spectralAbscissa_of_isSymm {n : ℕ} (hn : 0 < n)
    {𝒜 : Matrix (Fin n) (Fin n) ℝ} (hsymm : 𝒜.IsSymm) (h𝒜 : 𝒜.IsHurwitzStable) :
    mdrpUpperBound 𝒜 = -𝒜.spectralAbscissa := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  rw [mdrpUpperBound_def, minSingularValue_eq_neg_spectralAbscissa_of_isSymm hn hsymm h𝒜,
    min_eq_left]
  have h1 : (1 : ℝ) ≤ Real.sqrt n := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt (by exact_mod_cast hn)
  have hα : 0 ≤ -𝒜.spectralAbscissa :=
    neg_nonneg.mpr ((Matrix.isHurwitzStable_iff_spectralAbscissa_lt_zero 𝒜).mp h𝒜).le
  nlinarith

/-- Exact MDRP formula for symmetric Hurwitz-stable matrices: if `𝒜.IsSymm` and
`𝒜.IsHurwitzStable` in dimension `n > 0`, then `mdrp 𝒜 = -𝒜.spectralAbscissa`. -/
theorem mdrp_eq_neg_spectralAbscissa_of_isSymm {n : ℕ} (hn : 0 < n)
    {𝒜 : Matrix (Fin n) (Fin n) ℝ} (hsymm : 𝒜.IsSymm) (h𝒜 : 𝒜.IsHurwitzStable) :
    mdrp 𝒜 = -𝒜.spectralAbscissa := by
  have hmin := minSingularValue_eq_neg_spectralAbscissa_of_isSymm hn hsymm h𝒜
  exact le_antisymm ((mdrp_le_minSingularValue hn h𝒜).trans_eq hmin)
    (hmin ▸ minSingularValue_le_mdrp hn hsymm)

/-- Upper-bound specialization for symmetric Hurwitz-stable matrices:
`mdrp 𝒜 ≤ -𝒜.spectralAbscissa`. -/
theorem mdrp_le_neg_spectralAbscissa_of_isSymm {n : ℕ} (hn : 0 < n)
    {𝒜 : Matrix (Fin n) (Fin n) ℝ} (hsymm : 𝒜.IsSymm) (h𝒜 : 𝒜.IsHurwitzStable) :
    mdrp 𝒜 ≤ -𝒜.spectralAbscissa :=
  (mdrp_eq_neg_spectralAbscissa_of_isSymm hn hsymm h𝒜).le

end SymmetricExactness

/-! ### 7. Rank-One SVD Perturbation Counterexample -/

section RankOneSVDCounterexample

/-- Left singular matrix `U` of the `3 × 3` counterexample. -/
@[expose, nolint defsWithUnderscore]
def errata1U : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of ![![9/25, -116/125, -12/125], ![4/5, 9/25, -12/25], ![12/25, 12/125, 109/125]]

/-- Definitional expansion of `errata1U`. -/
theorem errata1U_def :
    errata1U =
      Matrix.of ![![9/25, -116/125, -12/125], ![4/5, 9/25, -12/25], ![12/25, 12/125, 109/125]] :=
  rfl

/-- Entrywise evaluation of `errata1U`. -/
@[simp, grind =]
theorem errata1U_apply (i j : Fin 3) :
    errata1U i j =
      ![![9/25, -116/125, -12/125], ![4/5, 9/25, -12/25], ![12/25, 12/125, 109/125]] i j :=
  rfl

/-- Right singular matrix `V` of the `3 × 3` counterexample. -/
@[expose, nolint defsWithUnderscore]
def errata1V : Matrix (Fin 3) (Fin 3) ℝ :=
  (Matrix.of ![![3/5, -4/5, 0], ![4/13, 3/13, -12/13], ![-48/65, -36/65, -5/13]])ᵀ

/-- Definitional expansion of `errata1V`. -/
theorem errata1V_def :
    errata1V =
      (Matrix.of ![![3/5, -4/5, 0], ![4/13, 3/13, -12/13], ![-48/65, -36/65, -5/13]])ᵀ :=
  rfl

/-- Entrywise evaluation of `errata1V`. -/
@[simp, grind =]
theorem errata1V_apply (i j : Fin 3) :
    errata1V i j =
      ![![3/5, -4/5, 0], ![4/13, 3/13, -12/13], ![-48/65, -36/65, -5/13]] j i :=
  rfl

/-- Strictly decreasing singular-value vector `σ = ![9/2, 3/5, 1/2]` of the `3 × 3`
counterexample. -/
@[expose, nolint defsWithUnderscore]
def errata1Sigma : Fin 3 → ℝ := ![9/2, 3/5, 1/2]

/-- Definitional expansion of `errata1Sigma`. -/
theorem errata1Sigma_def : errata1Sigma = ![9/2, 3/5, 1/2] := rfl

/-- Entrywise evaluation of `errata1Sigma`. -/
@[simp, grind =]
theorem errata1Sigma_apply (i : Fin 3) : errata1Sigma i = ![9/2, 3/5, 1/2] i := rfl

/-- The singular values `errata1Sigma` are strictly decreasing (`9/2 > 3/5 > 1/2`). -/
theorem errata1Sigma_strictAnti : StrictAnti errata1Sigma := by
  intro a b hab
  fin_cases a <;> fin_cases b <;> simp at hab ⊢ <;> norm_num

/-- Hurwitz-stable `3 × 3` matrix `errata1U * rectDiagMatrix errata1Sigma * errata1Vᵀ`. -/
@[expose, nolint defsWithUnderscore]
def errata1Matrix : Matrix (Fin 3) (Fin 3) ℝ :=
  errata1U * Matrix.rectDiagMatrix errata1Sigma * errata1Vᵀ

/-- Definitional expansion of `errata1Matrix`. -/
theorem errata1Matrix_def :
    errata1Matrix = errata1U * Matrix.rectDiagMatrix errata1Sigma * errata1Vᵀ :=
  rfl

/-- Entrywise evaluation of `errata1Matrix`. -/
@[simp, grind =]
theorem errata1Matrix_apply (i j : Fin 3) :
    errata1Matrix i j =
      (errata1U * Matrix.rectDiagMatrix (m := 3) (n := 3) errata1Sigma * errata1Vᵀ) i j :=
  rfl

/-- Rank-one minimum-singular-value perturbation `-σ_min u_min v_minᵀ` for `errata1Matrix`. -/
@[expose, nolint defsWithUnderscore]
def errata1Perturb : Matrix (Fin 3) (Fin 3) ℝ :=
  -(1/2 : ℝ) • Matrix.of fun i j ↦ errata1U i 2 * errata1V j 2

/-- Definitional expansion of `errata1Perturb`. -/
theorem errata1Perturb_def :
    errata1Perturb = -(1/2 : ℝ) • Matrix.of fun i j ↦ errata1U i 2 * errata1V j 2 :=
  rfl

/-- Entrywise evaluation of `errata1Perturb`. -/
@[simp, grind =]
theorem errata1Perturb_apply (i j : Fin 3) :
    errata1Perturb i j = -(1/2 : ℝ) * (errata1U i 2 * errata1V j 2) :=
  rfl

/-- The `3 × 3` counterexample matrix `errata1Matrix` is Hurwitz stable. -/
theorem errata1Matrix_isHurwitzStable : errata1Matrix.IsHurwitzStable := by
  rw [Matrix.isHurwitzStable_fin_three_iff_entries, Matrix.trace_fin_three, Matrix.det_fin_three]
  simp only [errata1Matrix_apply, Matrix.mul_apply, Matrix.transpose_apply,
    Matrix.rectDiagMatrix_apply, Fin.sum_univ_three]
  norm_num

/-- `(errata1U, errata1Sigma, errata1V)` is a full unitary SVD of `errata1Matrix`. -/
theorem errata1_isUnitaryFullSVD :
    ∃ U V : Matrix.unitaryGroup (Fin 3) ℝ,
      (U : Matrix (Fin 3) (Fin 3) ℝ) = errata1U ∧
      (V : Matrix (Fin 3) (Fin 3) ℝ) = errata1V ∧
      Matrix.IsUnitaryFullSVD errata1Matrix U errata1Sigma V := by
  have hU : errata1U ∈ Matrix.unitaryGroup (Fin 3) ℝ := by
    rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose]
    ext i j
    rw [Matrix.mul_apply, Fin.sum_univ_three]
    fin_cases i <;> fin_cases j <;> simp <;> norm_num
  have hV : errata1V ∈ Matrix.unitaryGroup (Fin 3) ℝ := by
    rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose]
    ext i j
    rw [Matrix.mul_apply, Fin.sum_univ_three]
    fin_cases i <;> fin_cases j <;> simp <;> norm_num
  refine ⟨⟨errata1U, hU⟩, ⟨errata1V, hV⟩, rfl, rfl, ?_⟩
  refine (Matrix.isUnitaryFullSVD_def errata1Matrix ⟨errata1U, hU⟩ errata1Sigma
    ⟨errata1V, hV⟩).mpr ⟨fun i ↦ ?_, errata1Sigma_strictAnti.antitone, rfl⟩
  fin_cases i <;> norm_num

/-- The minimum singular value of `errata1Matrix` is `1 / 2`. -/
theorem errata1Matrix_minSingularValue : errata1Matrix.minSingularValue = 1 / 2 := by
  obtain ⟨U, V, _, _, hSVD⟩ := errata1_isUnitaryFullSVD
  have hsing := Matrix.singularValues_eq_of_isUnitaryFullSVD hSVD ⟨2, by decide⟩
  rw [Matrix.minSingularValue_def, Fintype.card_fin]
  simpa using hsing.symm

/-- The perturbed matrix `errata1Matrix + errata1Perturb` has strictly positive spectral abscissa,
refuting `(𝒜 + X).spectralAbscissa = 0` for the rank-one minimum-singular-value perturbation. -/
theorem errata1_perturbed_spectralAbscissa_pos :
    0 < (errata1Matrix + errata1Perturb).spectralAbscissa := by
  let M : Matrix (Fin 3) (Fin 3) ℝ := errata1Matrix + errata1Perturb
  have hdet : M.det = 0 := by
    rw [Matrix.det_fin_three]
    simp only [M, Matrix.add_apply, errata1Matrix_apply, errata1Perturb_apply, Matrix.mul_apply,
      Matrix.transpose_apply, Matrix.rectDiagMatrix_apply, Fin.sum_univ_three]
    norm_num
  have hm2 : M.principalMinorSum 2 < 0 := by
    rw [Matrix.principalMinorSum_two_fin_three]
    simp only [M, Matrix.add_apply, errata1Matrix_apply, errata1Perturb_apply, Matrix.mul_apply,
      Matrix.transpose_apply, Matrix.rectDiagMatrix_apply, Fin.sum_univ_three]
    norm_num
  let q : ℝ → ℝ := fun x ↦ x ^ 2 - M.trace * x + M.principalMinorSum 2
  have hq_cont : Continuous q := by fun_prop
  have hq0 : q 0 < 0 := by simpa [q] using hm2
  let R : ℝ := |M.trace| + |M.principalMinorSum 2| + 1
  have hR_pos : 0 < R := by positivity
  have hqR : 0 < q R := by
    have htr : M.trace * R ≤ |M.trace| * R :=
      mul_le_mul_of_nonneg_right (le_abs_self M.trace) hR_pos.le
    have hm2_abs : -|M.principalMinorSum 2| ≤ M.principalMinorSum 2 := neg_abs_le _
    have h1 : 1 ≤ R - |M.trace| := by
      simp only [R]
      linarith [abs_nonneg M.trace, abs_nonneg (M.principalMinorSum 2)]
    have h2 : |M.principalMinorSum 2| + 1 ≤ R := by
      simp only [R]
      linarith [abs_nonneg M.trace]
    have hprod : |M.principalMinorSum 2| + 1 ≤ R * (R - |M.trace|) := by
      calc |M.principalMinorSum 2| + 1
          = (|M.principalMinorSum 2| + 1) * 1 := (mul_one _).symm
        _ ≤ R * (R - |M.trace|) := mul_le_mul h2 h1 zero_le_one hR_pos.le
    dsimp only [q]
    nlinarith
  obtain ⟨r, hr_mem, hqr⟩ :=
    intermediate_value_Icc hR_pos.le hq_cont.continuousOn ⟨hq0.le, hqR.le⟩
  have hr_pos : 0 < r := by
    refine lt_of_le_of_ne hr_mem.1 ?_
    rintro rfl
    linarith
  have hchar_r : M.charpoly.eval r = 0 := by
    rw [Matrix.charpoly_fin_three]
    simp only [Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_mul,
      Polynomial.eval_pow, Polynomial.eval_C, Polynomial.eval_X, hdet]
    have hfac : r ^ 3 - M.trace * r ^ 2 + M.principalMinorSum 2 * r - 0 = r * q r := by
      dsimp only [q]
      ring
    rw [hfac, hqr, mul_zero]
  have hr_spec : (r : ℂ) ∈ spectrum ℂ M.toComplex := by
    rw [Matrix.mem_spectrum_toComplex_iff_aeval_eq_zero]
    have hmap : Polynomial.aeval (r : ℂ) M.charpoly = ((M.charpoly.eval r : ℝ) : ℂ) := by
      rw [Polynomial.aeval_def]
      exact Polynomial.eval₂_hom (algebraMap ℝ ℂ) r
    rw [hmap, hchar_r, Complex.ofReal_zero]
  have hle : r ≤ M.spectralAbscissa := by
    simpa using Matrix.re_le_spectralAbscissa hr_spec
  exact lt_of_lt_of_le hr_pos hle

end RankOneSVDCounterexample

end Papers.arxiv_2307_16178

end
