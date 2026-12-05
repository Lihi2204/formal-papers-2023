module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Satarupa Bhattacharjee, Bing Li, Lingzhou
   Xue, "Nonlinear global Fréchet regression for random objects via weak conditional
   expectation", arXiv:2310.07817, https://arxiv.org/abs/2310.07817, DOI:
   https://doi.org/10.1214/24-aos2457. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2310_07817/README.md.
-/

public import PaperLib.InformationTheory.KullbackLeibler.DivergenceBounds
public import PaperLib.MeasureTheory.OptimalTransport.GaussianBures
public import PaperLib.MeasureTheory.OptimalTransport.WeightedSobolevComparison.Linearization
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic
public import Papers.arxiv_2310_07817.ObjectSpaces
public import Papers.arxiv_2310_07817.WeakFrechetExistence
public import TauCeti.Analysis.Matrix.FunctionalCalculus
public import TauCeti.Analysis.SpecialFunctions.Beta.Basic
public import TauCeti.Probability.Distributions.Beta.Basic

import Mathlib.Data.Matrix.Basis
import Mathlib.MeasureTheory.Measure.Typeclasses.NullSingletonClass

/-!
# Population Weak Conditional Fréchet Examples and Distributional Metrics

This module formalizes the concrete population-level examples of Section 3.3 (Examples 1–2) and the
distributional and optimal-transport identities of Sections 6–7 of Bhattacharjee, Li, and Xue,
*Nonlinear global Fréchet regression for random objects via weak conditional expectation*
(`draft3.tex`):

1. **Section 3.3 Example 1 (`draft3.tex` lines 611–620)**: Population existence, uniqueness, and
   `L²(0, 1)`-quantile cone projection characterization of the weak conditional Fréchet mean on
   `TauCeti.WassersteinSpace 2 ℝ` (`existsUnique_weakFrechet_wasserstein`).
2. **Section 3.3 Example 2 & Section 6 Scenario 4 (`draft3.tex` lines 623–632, 1060–1064)**:
   Entrywise weak conditional expectation formula `weakCondExpAt_matrix_entry` under the Frobenius
   inner product and population existence/uniqueness on `correlationMatrixSet r` and
   `graphLaplacianSet r W` (`existsUnique_weakFrechet_correlation`,
   `existsUnique_weakFrechet_graphLaplacian`).
3. **Section 6 Model I.5 (`draft3.tex` line 887)**: Exact closed-form Hellinger affinity and
   Bhattacharyya/Hellinger discrepancy `1 - ∫ √(f_μ f_ν) = (1/2) hellingerSq μ ν` between Beta
   laws (`hellingerAffinity_betaMeasure`, `half_hellingerSq_betaMeasure`).
4. **Section 6 Eq. `\eqref{eq:wass:multDim}` (`draft3.tex` line 921)**: Commuting Gaussian
   Bures–Wasserstein Frobenius identity
   `wassersteinEDist_two_multivariateGaussian_of_commute_frobenius` and explicit `2 × 2`
   non-commuting projection counterexample `exists_multivariateGaussian_noncommute_bures_gap`
   proving necessity of `S₁ * S₂ = S₂ * S₁`.
5. **Section 7 (`draft3.tex` line 1129)**: Exact univariate optimal-transport pushforward identity
   `map_quantile_comp_cdf_of_nullSingleton` (`(Q_μ ∘ F_ν) # ν = μ` for atomless `ν`).

## Formalization Notes

* `draft3.tex` Eq. `\eqref{eq:wass:multDim}` (Eq. (18), line 921) states
  `W_2²(N(m₁, S₁), N(m₂, S₂)) = ‖m₁ - m₂‖² + ‖S₁^{1/2} - S₂^{1/2}‖_F²` without assuming
  `S₁ * S₂ = S₂ * S₁`; `exists_multivariateGaussian_noncommute_bures_gap` refutes the unguarded
  identity for non-commuting `2 × 2` orthogonal projections (`W_2² = 2 - √2` vs `1`), see
  `README.md#formalization-notes` (Item 7).
* Notation and prose clarifications: line 887 writes `H(μ, ν) = 1 - ∫ √(f_μ f_ν)`, which equals
  `(1/2) H_std²(μ, ν)` (`half_hellingerSq_betaMeasure`), and line 1129 writes `T_i = ν_i # ν̂_i`
  in prose where `T_i # ν_i = ν̂_i` with `T_i = Q_{ν̂_i} ∘ F_{ν_i}` is intended
  (`map_quantile_comp_cdf_of_nullSingleton`).
-/

public section

noncomputable section

open ContinuousLinearMap InformationTheory InnerProductSpace MeasureTheory Matrix ProbabilityTheory
  Set
open scoped BigOperators ENNReal InnerProductSpace Matrix ProbabilityTheory

namespace Papers.arxiv_2310_07817

/-! ### 1. Section 3.3 Example 1: Population Univariate Wasserstein-2 Space -/

section PopulationWasserstein

/-- **Section 3.3 Example 1 (`draft3.tex`, lines 611–620)**: on `TauCeti.WassersteinSpace 2 ℝ`,
under the scalar RKHS integrability and normal-equation conditions for the quantile embedding
`quantileLp`, the population weak conditional Fréchet mean exists and is unique at every `x : Ω_X`,
coinciding with the `L²(0, 1)`-orthogonal projection of `weakCondExpAt R_XY X (quantileLp ∘ Y) P x`
onto `Set.range quantileLp`. -/
theorem existsUnique_weakFrechet_wasserstein {Ω Ω_X : Type*} [MeasurableSpace Ω] (M : Type*)
    [NormedAddCommGroup M] [InnerProductSpace ℝ M] [CompleteSpace M] [RKHS ℝ M Ω_X ℝ]
    {X : Ω → Ω_X} {Y : Ω → TauCeti.WassersteinSpace 2 ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
    (hmeas : AEStronglyMeasurable (fun ω ↦ RKHS.kerFun M (X ω) 1) P)
    (hdiag : Integrable (fun ω ↦ RKHS.kernel M (X ω) (X ω) 1) P)
    (hY2 : MemLp (fun ω ↦ TauCeti.WassersteinSpace.quantileLp (Y ω)) 2 P)
    {ν₀ : TauCeti.WassersteinSpace 2 ℝ}
    (hcross₀ : Integrable
      (fun ω ↦ Real.sqrt (RKHS.kernel M (X ω) (X ω) 1) * dist (Y ω) ν₀ ^ 2) P)
    (hself : IsSelfAdjoint (RKHS.centeredCovOp M X P))
    (hran : ∀ ν : TauCeti.WassersteinSpace 2 ℝ,
      LinearMap.range (RKHS.centeredCrossCovOp M X (fun ω ↦ dist (Y ω) ν ^ 2) P : ℝ →ₗ[ℝ] M) ≤
        LinearMap.range (RKHS.centeredCovOp M X P : M →ₗ[ℝ] M))
    {R_XY : Lp ℝ 2 (volume.restrict (Ioo (0 : ℝ) 1)) →L[ℝ] M}
    (hsol : ∀ α, RKHS.centeredCovOp M X P (R_XY α) =
      RKHS.centeredCrossCovOp M X (fun ω ↦ TauCeti.WassersteinSpace.quantileLp (Y ω)) P α)
    (hmem : ∀ α, R_XY α ∈
      (LinearMap.range (RKHS.centeredCovOp M X P : M →ₗ[ℝ] M)).topologicalClosure)
    (x : Ω_X) :
    ∃! ν_min : TauCeti.WassersteinSpace 2 ℝ,
      IsWeakCondFrechetMeanAt M X Y P hself hran x ν_min ∧
      IsMinOn (fun ν ↦ ‖TauCeti.WassersteinSpace.quantileLp ν -
        weakCondExpAt R_XY X (fun ω ↦ TauCeti.WassersteinSpace.quantileLp (Y ω)) P x‖ ^ 2)
        Set.univ ν_min := by
  have hρ := TauCeti.WassersteinSpace.isometry_quantileLp (p := 2)
  have hiff := fun ν ↦ isWeakCondFrechetMeanAt_iff_isMinOn_norm_sub_of_isometry M hmeas hdiag hρ
    hY2 hcross₀ hself hran hsol hmem x ν
  obtain ⟨ν_min, hν_min, huniq⟩ := existsUnique_isWeakCondFrechetMeanAt_of_isometry M hmeas hdiag
    hρ hY2 hcross₀ hself hran hsol hmem MeasureTheory.isClosed_range_quantileLp_two
    MeasureTheory.convex_range_quantileLp_two x
  exact ⟨ν_min, ⟨hν_min, (hiff ν_min).1 hν_min⟩, fun ν' hν' ↦ huniq ν' hν'.1⟩

end PopulationWasserstein

/-! ### 2. Section 3.3 Example 2: Population Correlation Matrices & Graph Laplacians -/

section PopulationMatrixSpaces

open scoped Matrix.Norms.Frobenius

/-- **Entrywise matrix weak conditional expectation (`draft3.tex`, line 628)**: under the Frobenius
inner product (realized via `matrixToEuclidean r`), the `(j, k)`-entry of the weak conditional
expectation `weakCondExpAt R_XY X (matrixToEuclidean r ∘ Y) P x` equals
`E[Y_{j,k}] + ⟪k(·, x) - μ_X, R_XY (matrixToEuclidean r (Matrix.single j k 1))⟫_M`. -/
theorem weakCondExpAt_matrix_entry {Ω Ω_X : Type*} [MeasurableSpace Ω] (M : Type*)
    [NormedAddCommGroup M] [InnerProductSpace ℝ M] [CompleteSpace M] [RKHS ℝ M Ω_X ℝ]
    {r : ℕ} (R_XY : EuclideanSpace ℝ (Fin r × Fin r) →L[ℝ] M) {X : Ω → Ω_X}
    {Y : Ω → Matrix (Fin r) (Fin r) ℝ} {P : Measure Ω}
    (hker : Integrable (fun ω ↦ RKHS.kerFun M (X ω) 1) P)
    (hY : Integrable (fun ω ↦ matrixToEuclidean r (Y ω)) P)
    (x : Ω_X) (j k : Fin r) :
    (weakCondExpAt R_XY X (fun ω ↦ matrixToEuclidean r (Y ω)) P x).ofLp (j, k) =
      (∫ ω, Y ω j k ∂P) +
        ⟪RKHS.kerFun M x 1 - RKHS.featureMean M X P,
          R_XY (matrixToEuclidean r (Matrix.single j k 1))⟫_ℝ := by
  let E_jk := matrixToEuclidean r (Matrix.single j k 1)
  have hin : ∀ v : EuclideanSpace ℝ (Fin r × Fin r), ⟪E_jk, v⟫_ℝ = v.ofLp (j, k) := fun v ↦ by
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp [E_jk, dotProduct, Fintype.sum_prod_type, Matrix.single, ite_and]
  have h1 := inner_weakCondExpAt R_XY (fun ω ↦ matrixToEuclidean r (Y ω)) hker x E_jk
  have hcomm : ⟪E_jk, ∫ ω, matrixToEuclidean r (Y ω) ∂P⟫_ℝ =
      ∫ ω, ⟪E_jk, matrixToEuclidean r (Y ω)⟫_ℝ ∂P :=
    ((innerSL ℝ E_jk).integral_comp_comm hY).symm
  have hint_jk : ∫ ω, ⟪E_jk, matrixToEuclidean r (Y ω)⟫_ℝ ∂P = ∫ ω, Y ω j k ∂P :=
    integral_congr_ae (Filter.Eventually.of_forall fun ω ↦
      (hin (matrixToEuclidean r (Y ω))).trans (matrixToEuclidean_ofLp (Y ω) (j, k)))
  rw [hin, hcomm, hint_jk, ← RKHS.inner_kerFun_one_real M (R_XY E_jk) x,
    ← RKHS.inner_featureMean M hker (R_XY E_jk), add_sub_assoc, ← inner_sub_right,
    real_inner_comm] at h1
  exact h1

/-- Helper: population weak conditional Fréchet existence and uniqueness on any nonempty closed
convex subset `S ⊆ Matrix (Fin r) (Fin r) ℝ` under the Frobenius metric. -/
private lemma existsUnique_weakFrechet_matrixSubtype {Ω Ω_X : Type*} [MeasurableSpace Ω]
    (M : Type*) [NormedAddCommGroup M] [InnerProductSpace ℝ M] [CompleteSpace M] [RKHS ℝ M Ω_X ℝ]
    {r : ℕ} {S : Set (Matrix (Fin r) (Fin r) ℝ)} (hclosed : IsClosed S) (hconv : Convex ℝ S)
    {X : Ω → Ω_X} {Y : Ω → S} {P : Measure Ω} [IsProbabilityMeasure P]
    (hmeas : AEStronglyMeasurable (fun ω ↦ RKHS.kerFun M (X ω) 1) P)
    (hdiag : Integrable (fun ω ↦ RKHS.kernel M (X ω) (X ω) 1) P)
    (hY2 : MemLp (fun ω ↦ matrixToEuclidean r (Y ω : Matrix (Fin r) (Fin r) ℝ)) 2 P) {y₀ : S}
    (hcross₀ : Integrable (fun ω ↦ Real.sqrt (RKHS.kernel M (X ω) (X ω) 1) * dist (Y ω) y₀ ^ 2) P)
    (hself : IsSelfAdjoint (RKHS.centeredCovOp M X P))
    (hran : ∀ y : S,
      LinearMap.range (RKHS.centeredCrossCovOp M X (fun ω ↦ dist (Y ω) y ^ 2) P : ℝ →ₗ[ℝ] M) ≤
        LinearMap.range (RKHS.centeredCovOp M X P : M →ₗ[ℝ] M))
    {R_XY : EuclideanSpace ℝ (Fin r × Fin r) →L[ℝ] M}
    (hsol : ∀ α, RKHS.centeredCovOp M X P (R_XY α) =
      RKHS.centeredCrossCovOp M X
        (fun ω ↦ matrixToEuclidean r (Y ω : Matrix (Fin r) (Fin r) ℝ)) P α)
    (hmem : ∀ α, R_XY α ∈
      (LinearMap.range (RKHS.centeredCovOp M X P : M →ₗ[ℝ] M)).topologicalClosure)
    (x : Ω_X) :
    ∃! C : S,
      IsWeakCondFrechetMeanAt M X Y P hself hran x C ∧
      IsMinOn (fun y : S ↦ ‖matrixToEuclidean r (y : Matrix (Fin r) (Fin r) ℝ) -
        weakCondExpAt R_XY X
          (fun ω ↦ matrixToEuclidean r (Y ω : Matrix (Fin r) (Fin r) ℝ)) P x‖ ^ 2) Set.univ C := by
  let ρ : S → EuclideanSpace ℝ (Fin r × Fin r) := fun y ↦ matrixToEuclidean r y.1
  have hρ : Isometry ρ := (isometry_matrixToEuclidean r).comp isometry_subtype_coe
  have hpre : Set.range ρ =
      (fun v : EuclideanSpace ℝ (Fin r × Fin r) ↦
        Matrix.of fun i j : Fin r ↦ v.ofLp (i, j)) ⁻¹' S := by
    ext v; constructor
    · rintro ⟨⟨A, hA⟩, rfl⟩
      have hEq : (Matrix.of fun i j : Fin r ↦ (ρ ⟨A, hA⟩).ofLp (i, j)) = A := by
        ext i j; exact matrixToEuclidean_ofLp A (i, j)
      simpa only [Set.mem_preimage, hEq] using hA
    · intro hv
      refine ⟨⟨Matrix.of fun i j : Fin r ↦ v.ofLp (i, j), hv⟩, ?_⟩
      ext ⟨i, j⟩
      exact matrixToEuclidean_ofLp (Matrix.of fun i j : Fin r ↦ v.ofLp (i, j)) (i, j)
  have hclosed' : IsClosed (Set.range ρ) :=
    hpre ▸ hclosed.preimage (continuous_matrixToEuclidean_symm r)
  have hconv' : Convex ℝ (Set.range ρ) := by
    have hrng : Set.range ρ = matrixToEuclidean r '' S := by
      ext v; simp [ρ]
    exact hrng ▸ hconv.linear_image (matrixToEuclidean r)
  have hiff := fun C : S ↦ isWeakCondFrechetMeanAt_iff_isMinOn_norm_sub_of_isometry M hmeas hdiag
    hρ hY2 hcross₀ hself hran hsol hmem x C
  obtain ⟨C, hC, huniq⟩ := existsUnique_isWeakCondFrechetMeanAt_of_isometry M hmeas hdiag hρ hY2
    hcross₀ hself hran hsol hmem hclosed' hconv' x
  exact ⟨C, ⟨hC, (hiff C).1 hC⟩, fun C' hC' ↦ huniq C' hC'.1⟩

/-- **Section 3.3 Example 2 (`draft3.tex`, lines 623–632)**: on `correlationMatrixSet r` equipped
with the Frobenius distance, the population weak conditional Fréchet mean exists and is unique at
every `x : Ω_X`, coinciding with the Frobenius orthogonal projection of the matrix weak conditional
expectation onto `correlationMatrixSet r`. -/
theorem existsUnique_weakFrechet_correlation {Ω Ω_X : Type*} [MeasurableSpace Ω] (M : Type*)
    [NormedAddCommGroup M] [InnerProductSpace ℝ M] [CompleteSpace M] [RKHS ℝ M Ω_X ℝ] {r : ℕ}
    {X : Ω → Ω_X} {Y : Ω → correlationMatrixSet r} {P : Measure Ω} [IsProbabilityMeasure P]
    (hmeas : AEStronglyMeasurable (fun ω ↦ RKHS.kerFun M (X ω) 1) P)
    (hdiag : Integrable (fun ω ↦ RKHS.kernel M (X ω) (X ω) 1) P)
    (hY2 : MemLp (fun ω ↦ matrixToEuclidean r (Y ω : Matrix (Fin r) (Fin r) ℝ)) 2 P)
    {y₀ : correlationMatrixSet r}
    (hcross₀ : Integrable (fun ω ↦ Real.sqrt (RKHS.kernel M (X ω) (X ω) 1) * dist (Y ω) y₀ ^ 2) P)
    (hself : IsSelfAdjoint (RKHS.centeredCovOp M X P))
    (hran : ∀ y : correlationMatrixSet r,
      LinearMap.range (RKHS.centeredCrossCovOp M X (fun ω ↦ dist (Y ω) y ^ 2) P : ℝ →ₗ[ℝ] M) ≤
        LinearMap.range (RKHS.centeredCovOp M X P : M →ₗ[ℝ] M))
    {R_XY : EuclideanSpace ℝ (Fin r × Fin r) →L[ℝ] M}
    (hsol : ∀ α, RKHS.centeredCovOp M X P (R_XY α) =
      RKHS.centeredCrossCovOp M X
        (fun ω ↦ matrixToEuclidean r (Y ω : Matrix (Fin r) (Fin r) ℝ)) P α)
    (hmem : ∀ α, R_XY α ∈
      (LinearMap.range (RKHS.centeredCovOp M X P : M →ₗ[ℝ] M)).topologicalClosure)
    (x : Ω_X) :
    ∃! C : correlationMatrixSet r,
      IsWeakCondFrechetMeanAt M X Y P hself hran x C ∧
      IsMinOn (fun y : correlationMatrixSet r ↦
        ‖matrixToEuclidean r (y : Matrix (Fin r) (Fin r) ℝ) -
          weakCondExpAt R_XY X
            (fun ω ↦ matrixToEuclidean r (Y ω : Matrix (Fin r) (Fin r) ℝ)) P x‖ ^ 2) Set.univ C :=
  existsUnique_weakFrechet_matrixSubtype M (isClosed_correlationMatrixSet r)
    (convex_correlationMatrixSet r) hmeas hdiag hY2 hcross₀ hself hran hsol hmem x

/-- **Section 6 Scenario 4 (`draft3.tex`, lines 1060–1064)**: on `graphLaplacianSet r W` equipped
with the Frobenius distance, the population weak conditional Fréchet mean exists and is unique at
every `x : Ω_X`, coinciding with the Frobenius orthogonal projection onto `graphLaplacianSet r W`.
-/
theorem existsUnique_weakFrechet_graphLaplacian {Ω Ω_X : Type*} [MeasurableSpace Ω] (M : Type*)
    [NormedAddCommGroup M] [InnerProductSpace ℝ M] [CompleteSpace M] [RKHS ℝ M Ω_X ℝ]
    {r : ℕ} {W : ℝ} {X : Ω → Ω_X} {Y : Ω → graphLaplacianSet r W} {P : Measure Ω}
    [IsProbabilityMeasure P]
    (hmeas : AEStronglyMeasurable (fun ω ↦ RKHS.kerFun M (X ω) 1) P)
    (hdiag : Integrable (fun ω ↦ RKHS.kernel M (X ω) (X ω) 1) P)
    (hY2 : MemLp (fun ω ↦ matrixToEuclidean r (Y ω : Matrix (Fin r) (Fin r) ℝ)) 2 P)
    {y₀ : graphLaplacianSet r W}
    (hcross₀ : Integrable (fun ω ↦ Real.sqrt (RKHS.kernel M (X ω) (X ω) 1) * dist (Y ω) y₀ ^ 2) P)
    (hself : IsSelfAdjoint (RKHS.centeredCovOp M X P))
    (hran : ∀ y : graphLaplacianSet r W,
      LinearMap.range (RKHS.centeredCrossCovOp M X (fun ω ↦ dist (Y ω) y ^ 2) P : ℝ →ₗ[ℝ] M) ≤
        LinearMap.range (RKHS.centeredCovOp M X P : M →ₗ[ℝ] M))
    {R_XY : EuclideanSpace ℝ (Fin r × Fin r) →L[ℝ] M}
    (hsol : ∀ α, RKHS.centeredCovOp M X P (R_XY α) =
      RKHS.centeredCrossCovOp M X
        (fun ω ↦ matrixToEuclidean r (Y ω : Matrix (Fin r) (Fin r) ℝ)) P α)
    (hmem : ∀ α, R_XY α ∈
      (LinearMap.range (RKHS.centeredCovOp M X P : M →ₗ[ℝ] M)).topologicalClosure)
    (x : Ω_X) :
    ∃! L : graphLaplacianSet r W,
      IsWeakCondFrechetMeanAt M X Y P hself hran x L ∧
      IsMinOn (fun y : graphLaplacianSet r W ↦
        ‖matrixToEuclidean r (y : Matrix (Fin r) (Fin r) ℝ) -
          weakCondExpAt R_XY X
            (fun ω ↦ matrixToEuclidean r (Y ω : Matrix (Fin r) (Fin r) ℝ)) P x‖ ^ 2) Set.univ L :=
  existsUnique_weakFrechet_matrixSubtype M (isClosed_graphLaplacianSet r W)
    (convex_graphLaplacianSet r W) hmeas hdiag hY2 hcross₀ hself hran hsol hmem x

end PopulationMatrixSpaces

/-! ### 3. Section 6 Model I.5: Closed-Form Beta Hellinger Affinity & Distance -/

section BetaHellinger

/-- **Closed-form Hellinger affinity of Beta laws (`draft3.tex`, line 887)**: for positive
parameters `a₁, b₁, a₂, b₂ > 0`,
`hellingerAffinity (betaMeasure a₁ b₁) (betaMeasure a₂ b₂) =
  beta ((a₁ + a₂) / 2) ((b₁ + b₂) / 2) / √(beta a₁ b₁ * beta a₂ b₂)`. -/
theorem hellingerAffinity_betaMeasure {a₁ b₁ a₂ b₂ : ℝ}
    (ha₁ : 0 < a₁) (hb₁ : 0 < b₁) (ha₂ : 0 < a₂) (hb₂ : 0 < b₂) :
    hellingerAffinity (betaMeasure a₁ b₁) (betaMeasure a₂ b₂) =
      ProbabilityTheory.beta ((a₁ + a₂) / 2) ((b₁ + b₂) / 2) /
        Real.sqrt (ProbabilityTheory.beta a₁ b₁ * ProbabilityTheory.beta a₂ b₂) := by
  have : IsProbabilityMeasure (betaMeasure a₁ b₁) := isProbabilityMeasureBeta ha₁ hb₁
  have : IsProbabilityMeasure (betaMeasure a₂ b₂) := isProbabilityMeasureBeta ha₂ hb₂
  have hac₁ : betaMeasure a₁ b₁ ≪ volume := by
    rw [TauCeti.Probability.betaMeasure_eq_withDensity_ofReal]
    exact withDensity_absolutelyContinuous _ _
  have hac₂ : betaMeasure a₂ b₂ ≪ volume := by
    rw [TauCeti.Probability.betaMeasure_eq_withDensity_ofReal]
    exact withDensity_absolutelyContinuous _ _
  have hrn₁ : ∀ᵐ x ∂(volume : Measure ℝ),
      ((betaMeasure a₁ b₁).rnDeriv volume x).toReal = betaPDFReal a₁ b₁ x := by
    filter_upwards [Measure.rnDeriv_withDensity volume
      (f := fun x ↦ ENNReal.ofReal (betaPDFReal a₁ b₁ x))
      (ENNReal.measurable_ofReal.comp (measurable_betaPDFReal a₁ b₁))] with x hx
    rw [TauCeti.Probability.betaMeasure_eq_withDensity_ofReal, hx,
      ENNReal.toReal_ofReal (TauCeti.Probability.betaPDFReal_nonneg ha₁ hb₁ x)]
  have hrn₂ : ∀ᵐ x ∂(volume : Measure ℝ),
      ((betaMeasure a₂ b₂).rnDeriv volume x).toReal = betaPDFReal a₂ b₂ x := by
    filter_upwards [Measure.rnDeriv_withDensity volume
      (f := fun x ↦ ENNReal.ofReal (betaPDFReal a₂ b₂ x))
      (ENNReal.measurable_ofReal.comp (measurable_betaPDFReal a₂ b₂))] with x hx
    rw [TauCeti.Probability.betaMeasure_eq_withDensity_ofReal, hx,
      ENNReal.toReal_ofReal (TauCeti.Probability.betaPDFReal_nonneg ha₂ hb₂ x)]
  rw [hellingerAffinity_eq_integral_of_ac hac₁ hac₂]
  have hcongr : (fun x ↦ Real.sqrt (((betaMeasure a₁ b₁).rnDeriv volume x).toReal *
      ((betaMeasure a₂ b₂).rnDeriv volume x).toReal)) =ᵐ[volume]
      (Ioo (0 : ℝ) 1).indicator (fun x ↦
        (1 / Real.sqrt (ProbabilityTheory.beta a₁ b₁ * ProbabilityTheory.beta a₂ b₂)) *
          (x ^ ((a₁ + a₂) / 2 - 1) * (1 - x) ^ ((b₁ + b₂) / 2 - 1))) := by
    filter_upwards [hrn₁, hrn₂] with x hx₁ hx₂
    rw [hx₁, hx₂]
    by_cases hx : x ∈ Ioo (0 : ℝ) 1
    · have hx0 : 0 < x := hx.1
      have hx1 : 0 < 1 - x := sub_pos.mpr hx.2
      have hB1 : 0 < ProbabilityTheory.beta a₁ b₁ := beta_pos ha₁ hb₁
      have hB2 : 0 < ProbabilityTheory.beta a₂ b₂ := beta_pos ha₂ hb₂
      rw [indicator_of_mem hx, betaPDFReal, betaPDFReal, ite_eq_left ⟨hx.1, hx.2⟩,
        ite_eq_left ⟨hx.1, hx.2⟩]
      calc Real.sqrt ((1 / ProbabilityTheory.beta a₁ b₁ * x ^ (a₁ - 1) * (1 - x) ^ (b₁ - 1)) *
              (1 / ProbabilityTheory.beta a₂ b₂ * x ^ (a₂ - 1) * (1 - x) ^ (b₂ - 1)))
          = Real.sqrt ((1 / (ProbabilityTheory.beta a₁ b₁ * ProbabilityTheory.beta a₂ b₂)) *
              ((x ^ (a₁ - 1) * x ^ (a₂ - 1)) * ((1 - x) ^ (b₁ - 1) * (1 - x) ^ (b₂ - 1)))) := by
            congr 1; ring
        _ = Real.sqrt (1 / (ProbabilityTheory.beta a₁ b₁ * ProbabilityTheory.beta a₂ b₂)) *
              Real.sqrt (x ^ (a₁ + a₂ - 2) * (1 - x) ^ (b₁ + b₂ - 2)) := by
            rw [← Real.rpow_add hx0, ← Real.rpow_add hx1,
              show a₁ - 1 + (a₂ - 1) = a₁ + a₂ - 2 by ring,
              show b₁ - 1 + (b₂ - 1) = b₁ + b₂ - 2 by ring,
              Real.sqrt_mul (by positivity)]
        _ = (1 / Real.sqrt (ProbabilityTheory.beta a₁ b₁ * ProbabilityTheory.beta a₂ b₂)) *
              (x ^ ((a₁ + a₂) / 2 - 1) * (1 - x) ^ ((b₁ + b₂) / 2 - 1)) := by
            rw [Real.sqrt_div zero_le_one, Real.sqrt_one,
              Real.sqrt_mul (Real.rpow_nonneg hx0.le _)]
            have hrx : Real.sqrt (x ^ (a₁ + a₂ - 2)) = x ^ ((a₁ + a₂) / 2 - 1) := by
              rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hx0.le]; congr 1; ring
            have hr1x : Real.sqrt ((1 - x) ^ (b₁ + b₂ - 2)) = (1 - x) ^ ((b₁ + b₂) / 2 - 1) := by
              rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hx1.le]; congr 1; ring
            rw [hrx, hr1x]
    · have hnot : ¬ (0 < x ∧ x < 1) := hx
      rw [indicator_of_notMem hx, betaPDFReal, ite_eq_right hnot, zero_mul, Real.sqrt_zero]
  rw [integral_congr_ae hcongr, integral_indicator measurableSet_Ioo, integral_const_mul,
    ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one,
    TauCeti.integral_rpow_mul_one_sub_rpow (by linarith) (by linarith)]
  ring

/-- **Closed-form Beta Hellinger discrepancy (`draft3.tex`, line 887)**: the paper's functional
`1 - ∫ √(f_μ f_ν)` equals `(1 / 2) * hellingerSq (betaMeasure a₁ b₁) (betaMeasure a₂ b₂)` and has
the exact Beta-function closed form `1 - B((a₁+a₂)/2, (b₁+b₂)/2) / √(B(a₁, b₁) B(a₂, b₂))`. -/
theorem half_hellingerSq_betaMeasure {a₁ b₁ a₂ b₂ : ℝ}
    (ha₁ : 0 < a₁) (hb₁ : 0 < b₁) (ha₂ : 0 < a₂) (hb₂ : 0 < b₂) :
    (1 / 2 : ℝ) * hellingerSq (betaMeasure a₁ b₁) (betaMeasure a₂ b₂) =
      1 - ProbabilityTheory.beta ((a₁ + a₂) / 2) ((b₁ + b₂) / 2) /
        Real.sqrt (ProbabilityTheory.beta a₁ b₁ * ProbabilityTheory.beta a₂ b₂) := by
  have : IsProbabilityMeasure (betaMeasure a₁ b₁) := isProbabilityMeasureBeta ha₁ hb₁
  have : IsProbabilityMeasure (betaMeasure a₂ b₂) := isProbabilityMeasureBeta ha₂ hb₂
  rw [hellingerSq_eq_two_mul_one_sub_hellingerAffinity,
    hellingerAffinity_betaMeasure ha₁ hb₁ ha₂ hb₂]
  ring

end BetaHellinger

/-! ### 4. Section 6 Eq. `eq:wass:multDim`: Multivariate Gaussian Bures–Wasserstein Identity -/

section MultivariateGaussianBures

open scoped Matrix.Norms.Frobenius MatrixOrder

/-- **Commuting multivariate Gaussian `W_2²` Frobenius formula (`draft3.tex` Eq. `eq:wass:multDim`,
line 921)**: for positive-semidefinite `S₁, S₂` that commute (`S₁ * S₂ = S₂ * S₁`),
`W_2(N(m₁, S₁), N(m₂, S₂))² = ‖m₁ - m₂‖² + ‖S₁^{1/2} - S₂^{1/2}‖_F²`. -/
theorem wassersteinEDist_two_multivariateGaussian_of_commute_frobenius {ι : Type*} [Fintype ι]
    [DecidableEq ι] (m₁ m₂ : EuclideanSpace ℝ ι) {S₁ S₂ : Matrix ι ι ℝ}
    (hS₁ : S₁.PosSemidef) (hS₂ : S₂.PosSemidef) (hcomm : S₁ * S₂ = S₂ * S₁) :
    (TauCeti.wassersteinEDist 2
        (multivariateGaussian m₁ S₁) (multivariateGaussian m₂ S₂)).toReal ^ 2 =
      ‖m₁ - m₂‖ ^ 2 + ‖CFC.sqrt S₁ - CFC.sqrt S₂‖ ^ 2 := by
  rw [MeasureTheory.wassersteinEDist_two_multivariateGaussian_toReal_sq_of_posSemidef hS₁ hS₂ m₁ m₂,
    MeasureTheory.gaussianWassersteinSq_of_commute_frobenius m₁ m₂ hS₁ hS₂ hcomm]

/-- **Necessity of commutativity in `draft3.tex` Eq. `eq:wass:multDim` (Erratum 7)**: there exist
`2 × 2` positive-semidefinite covariance matrices `S₁, S₂` (rank-1 orthogonal projections onto
`ℝ · (1, 0)` and `ℝ · (1/√2, 1/√2)`, satisfying `S_k² = S_k` so `CFC.sqrt S_k = S_k`) for which
the true squared Wasserstein-2 distance is `2 - √2` whereas `‖S₁^{1/2} - S₂^{1/2}‖_F² = 1`. -/
theorem exists_multivariateGaussian_noncommute_bures_gap :
    ∃ S₁ S₂ : Matrix (Fin 2) (Fin 2) ℝ,
      S₁.PosSemidef ∧ S₂.PosSemidef ∧ S₁ * S₂ ≠ S₂ * S₁ ∧
      (TauCeti.wassersteinEDist 2
        (multivariateGaussian 0 S₁) (multivariateGaussian 0 S₂)).toReal ^ 2 = 2 - Real.sqrt 2 ∧
      ‖CFC.sqrt S₁ - CFC.sqrt S₂‖ ^ 2 = 1 ∧
      (TauCeti.wassersteinEDist 2
        (multivariateGaussian 0 S₁) (multivariateGaussian 0 S₂)).toReal ^ 2 ≠
        ‖(0 : EuclideanSpace ℝ (Fin 2)) - 0‖ ^ 2 + ‖CFC.sqrt S₁ - CFC.sqrt S₂‖ ^ 2 := by
  let S₁ : Matrix (Fin 2) (Fin 2) ℝ := !![1, 0; 0, 0]
  let S₂ : Matrix (Fin 2) (Fin 2) ℝ := !![1 / 2, 1 / 2; 1 / 2, 1 / 2]
  have hS₁_psd : S₁.PosSemidef := by
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨by ext i j; fin_cases i <;> fin_cases j <;> simp [S₁], fun x ↦ ?_⟩
    have hx : star x ⬝ᵥ (S₁ *ᵥ x) = x 0 ^ 2 := by
      simp [Fin.sum_univ_two, dotProduct, Matrix.mulVec, S₁]; ring
    rw [hx]; exact sq_nonneg _
  have hS₂_psd : S₂.PosSemidef := by
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨by ext i j; fin_cases i <;> fin_cases j <;> simp [S₂], fun x ↦ ?_⟩
    have hx : star x ⬝ᵥ (S₂ *ᵥ x) = (x 0 + x 1) ^ 2 / 2 := by
      simp [Fin.sum_univ_two, dotProduct, Matrix.mulVec, S₂]; ring
    rw [hx]; positivity
  have hS₁_idem : S₁ * S₁ = S₁ := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [S₁, Matrix.mul_apply, Fin.sum_univ_two]
  have hS₂_idem : S₂ * S₂ = S₂ := by
    ext i j; fin_cases i <;> fin_cases j <;>
      norm_num [S₂, Matrix.mul_apply, Fin.sum_univ_two]
  have hsqrt₁ : CFC.sqrt S₁ = S₁ :=
    CFC.sqrt_unique hS₁_idem (hb := Matrix.nonneg_iff_posSemidef.mpr hS₁_psd)
  have hsqrt₂ : CFC.sqrt S₂ = S₂ :=
    CFC.sqrt_unique hS₂_idem (hb := Matrix.nonneg_iff_posSemidef.mpr hS₂_psd)
  have hprod : S₁ * S₂ * S₁ = (1 / 2 : ℝ) • S₁ := by
    ext i j; fin_cases i <;> fin_cases j <;>
      norm_num [S₁, S₂, Matrix.mul_apply, Fin.sum_univ_two]
  have hsqrt_prod : CFC.sqrt (CFC.sqrt S₁ * S₂ * CFC.sqrt S₁) = (1 / Real.sqrt 2) • S₁ := by
    rw [hsqrt₁, hprod]
    refine CFC.sqrt_unique ?_
      (hb := Matrix.nonneg_iff_posSemidef.mpr (hS₁_psd.smul (by positivity)))
    rw [smul_mul_smul_comm, hS₁_idem, one_div_mul_one_div, Real.mul_self_sqrt (by norm_num)]
  have hne_comm : S₁ * S₂ ≠ S₂ * S₁ := by
    intro h
    have h01 := congrFun (congrFun h 0) 1
    norm_num [S₁, S₂, Matrix.mul_apply, Fin.sum_univ_two] at h01
  have hw2 : (TauCeti.wassersteinEDist 2
      (multivariateGaussian 0 S₁) (multivariateGaussian 0 S₂)).toReal ^ 2 = 2 - Real.sqrt 2 := by
    rw [MeasureTheory.wassersteinEDist_two_multivariateGaussian_toReal_sq_of_posSemidef
      hS₁_psd hS₂_psd, TauCeti.gaussianWassersteinSq_def, hsqrt_prod]
    have htr1 : S₁.trace = 1 := by simp [Matrix.trace, Fin.sum_univ_two, S₁]
    have htr2 : S₂.trace = 1 := by norm_num [Matrix.trace, Fin.sum_univ_two, S₂]
    rw [Matrix.trace_smul, htr1, htr2]
    simp only [sub_self, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      zero_add, smul_eq_mul, mul_one]
    have hsq2 : 2 * (1 / Real.sqrt 2) = Real.sqrt 2 := by
      field_simp [Real.sqrt_ne_zero'.mpr (by norm_num : (0 : ℝ) < 2)]
      exact (Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)).symm
    linarith
  have hfrob : ‖CFC.sqrt S₁ - CFC.sqrt S₂‖ ^ 2 = 1 := by
    rw [hsqrt₁, hsqrt₂, ← real_inner_self_eq_norm_sq, Matrix.frobenius_real_inner_eq_sum_mul]
    norm_num [Fin.sum_univ_two, S₁, S₂]
  refine ⟨S₁, S₂, hS₁_psd, hS₂_psd, hne_comm, hw2, hfrob, ?_⟩
  rw [hw2, hfrob, sub_self, norm_zero, zero_pow two_ne_zero, zero_add]
  intro heq
  have hrt : Real.sqrt 2 = 1 := by linarith
  have h2 : (2 : ℝ) = 1 := by
    have := congrArg (fun z : ℝ ↦ z ^ 2) hrt
    simp [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)] at this
  norm_num at h2

end MultivariateGaussianBures

/-! ### 5. Section 7: Univariate Optimal-Transport Quantile–CDF Pushforward -/

section UnivariateOptimalTransport

/-- **Univariate quantile–CDF optimal-transport map (`draft3.tex`, line 1129)**: for an atomless
probability measure `ν` on `ℝ` (`[NullSingletonClass ν]`) and any probability measure `μ` on `ℝ`,
the transport map `x ↦ μ.quantile (cdf ν x)` pushes `ν` forward to `μ`. -/
theorem map_quantile_comp_cdf_of_nullSingleton (ν μ : Measure ℝ) [IsProbabilityMeasure ν]
    [NullSingletonClass ν] [IsProbabilityMeasure μ] :
    ν.map (μ.quantile ∘ cdf ν) = μ := by
  rw [← Measure.map_map (Measure.measurable_quantile μ) (cdf ν).mono.measurable,
    Measure.cdf_map_eq_volume_restrict ν, ← restrict_Ioo_eq_restrict_Icc,
    Measure.map_quantile_volume_Ioo μ]

end UnivariateOptimalTransport

end Papers.arxiv_2310_07817
