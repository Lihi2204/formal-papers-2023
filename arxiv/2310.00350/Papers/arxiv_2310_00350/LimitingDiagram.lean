module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Omer Bobrowski, Primoz Skraba,
   "Cluster-Persistence for Weighted Graphs", arXiv:2310.00350v1,
   https://arxiv.org/abs/2310.00350v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2310_00350.LimitingDiagram.Windowed
public import Papers.arxiv_2310_00350.LimitingDiagram.DiagramMeasure
public import Papers.arxiv_2310_00350.LimitingDiagram.BettiLimits
public import Papers.arxiv_2310_00350.LimitingDiagram.ExpectedLimit
public import Papers.arxiv_2310_00350.LimitingDiagram.ErgodicLimit

/-!
# Limiting $k$-Cluster Persistence Diagrams (Theorem 6.5)

This module re-exports the complete Section 6.2 (`Limiting Persistence Diagrams`,
`main.tex:531–552`) formalization of Bobrowski–Skraba, *Cluster-Persistence for Weighted Graphs*
(`arXiv:2310.00350v1`), and combines the expected and almost-sure ergodic vague limits into
**Theorem 6.5 (`thm:limit_pd`)**:

1. `LimitingDiagram.Windowed`: persistence half-plane `PersistenceHalfPlane`, centered boxes
   `centeredBox`, `HasAllFiniteMoments`, windowed $k$-cluster Betti numbers `windowKClusterBetti`,
   shift covariance, disjoint-union additivity, Minkowski-halo boundary stability, measurability,
   and integrability.
2. `LimitingDiagram.DiagramMeasure`: discrete $k$-cluster persistence diagram measures
   `kClusterWindowDiagramMeasure`, rescaled empirical measures `scaledKClusterDiagramMeasure`,
   expected diagram measures `expectedKClusterDiagramMeasure`, and rectangle inclusion-exclusion
   identities.
3. `LimitingDiagram.BettiLimits`: boundary shells `boxShell`, expected windowed Betti densities,
   and convergence to `limitingKClusterBetti` via the Akcoglu–Krengel / subadditive ergodic
   boundary-stability framework.
4. `LimitingDiagram.ExpectedLimit`: canonical limiting measure `limitingKClusterDiagramMeasure`,
   vague-convergence rectangle criterion `tendsto_of_eventually_mass_le_of_tendsto_rects_eq`, and
   expected vague convergence `tendsto_expectedKClusterDiagramMeasure`.
5. `LimitingDiagram.ErgodicLimit`: joint measurability and measure-preserving shift action for
   Euclidean `PointConfig`, Tempelman pointwise ergodic theorem on growing cubes, almost-sure
   point-density and persistent Betti-density convergence, and almost-sure ergodic vague
   convergence `tendsto_scaledKClusterDiagramMeasure_ae`.

## Main declarations

- `Papers.arxiv_2310_00350.PersistenceHalfPlane`, `Papers.arxiv_2310_00350.centeredBox`,
  `Papers.arxiv_2310_00350.HasAllFiniteMoments`.
- `Papers.arxiv_2310_00350.kClusterWindowDiagramMeasure`,
  `Papers.arxiv_2310_00350.scaledKClusterDiagramMeasure`,
  `Papers.arxiv_2310_00350.expectedKClusterDiagramMeasure`,
  `Papers.arxiv_2310_00350.limitingKClusterDiagramMeasure`.
- `Papers.arxiv_2310_00350.tendsto_expectedKClusterDiagramMeasure`,
  `Papers.arxiv_2310_00350.tendsto_scaledKClusterDiagramMeasure_ae`:
  expected and almost-sure halves of Theorem 6.5 under finite intensity.
- `Papers.arxiv_2310_00350.exists_limitingKClusterDiagramMeasure_and_ae_tendsto`,
  `Papers.arxiv_2310_00350.thm_limit_pd`:
  combined **Theorem 6.5 (`thm:limit_pd`)** in sharp finite-intensity and `HasAllFiniteMoments`
  forms.

## Source correspondence

- `main.tex` Section 6.2 (`Limiting Persistence Diagrams`, lines 531–552): Theorem 6.5
  (`thm:limit_pd`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2310_00350

open Filter MeasureTheory PaperLib.MeasureTheory ProbabilityTheory
open scoped ENNReal Topology

section Theorem65

/-- **Theorem 6.5 (`thm:limit_pd`), sharp finite-intensity form**: for every stationary point
process `P` in `ℝ^d` with finite intensity (`∫⁻ ω, |ω ∩ [0,1)^d| ∂P < ∞`) and every `k : ℕ`,
there exists a deterministic locally finite measure `μ` on `PersistenceHalfPlane` (namely
`limitingKClusterDiagramMeasure P k`) such that:
1. the rescaled expected diagram measures `L^{-d} E[ξ^{(k)}(P ∩ Q_L)]` converge vaguely to `μ` as
   `L → ∞`;
2. if `P` is ergodic under spatial translations `PointConfig.shift`, then `P`-almost surely the
   rescaled empirical diagram measures `L^{-d} ξ^{(k)}(ω ∩ Q_L)` converge vaguely to `μ` as
   `L → ∞`. -/
theorem exists_limitingKClusterDiagramMeasure_and_ae_tendsto {d : ℕ}
    {P : Measure (PointConfig (EuclideanSpace ℝ (Fin d)))} [IsProbabilityMeasure P]
    (hstat : IsStationaryConfigLaw P)
    (hfin : ∫⁻ ω, ((ω.pts ∩ halfOpenUnitCube d).encard : ℝ≥0∞) ∂P ≠ ∞)
    (k : ℕ) :
    ∃ μ : LocallyFiniteMeasure PersistenceHalfPlane,
      Tendsto (fun L : ℝ ↦ expectedKClusterDiagramMeasure P k L) atTop (𝓝 μ) ∧
      (IsErgodicAddAction
        (PointConfig.shift : EuclideanSpace ℝ (Fin d) →
          PointConfig (EuclideanSpace ℝ (Fin d)) →
          PointConfig (EuclideanSpace ℝ (Fin d))) P →
        ∀ᵐ ω ∂P, Tendsto (fun L : ℝ ↦ scaledKClusterDiagramMeasure d k L ω) atTop (𝓝 μ)) :=
  ⟨limitingKClusterDiagramMeasure P k,
    tendsto_expectedKClusterDiagramMeasure hstat hfin k,
    fun herg ↦ tendsto_scaledKClusterDiagramMeasure_ae hstat herg hfin k⟩

/-- **Theorem 6.5 (`thm:limit_pd`)** (`main.tex:542–551`): assume `P` is a stationary point process
in `ℝ^d` with all finite moments (`HasAllFiniteMoments P`). For any `k : ℕ`, there exists a
deterministic measure `μ_k` on `PersistenceHalfPlane` such that
$$\lim_{L \to \infty} \frac{1}{L^d} \mathbb{E}[\xi^{(k)}(\mathcal{P} \cap Q_L)] = \mu_k$$
in the vague topology, and if `P` is ergodic under spatial shifts, then almost surely
$$\lim_{L \to \infty} \frac{1}{L^d} \xi^{(k)}(\mathcal{P} \cap Q_L) = \mu_k$$
in the vague topology. -/
theorem thm_limit_pd {d : ℕ}
    {P : Measure (PointConfig (EuclideanSpace ℝ (Fin d)))} [IsProbabilityMeasure P]
    (hstat : IsStationaryConfigLaw P) (hmom : HasAllFiniteMoments P) (k : ℕ) :
    ∃ μ : LocallyFiniteMeasure PersistenceHalfPlane,
      Tendsto (fun L : ℝ ↦ expectedKClusterDiagramMeasure P k L) atTop (𝓝 μ) ∧
      (IsErgodicAddAction
        (PointConfig.shift : EuclideanSpace ℝ (Fin d) →
          PointConfig (EuclideanSpace ℝ (Fin d)) →
          PointConfig (EuclideanSpace ℝ (Fin d))) P →
        ∀ᵐ ω ∂P, Tendsto (fun L : ℝ ↦ scaledKClusterDiagramMeasure d k L ω) atTop (𝓝 μ)) :=
  exists_limitingKClusterDiagramMeasure_and_ae_tendsto hstat
    hmom.lintegral_halfOpenUnitCube_ne_top k

end Theorem65

end Papers.arxiv_2310_00350
