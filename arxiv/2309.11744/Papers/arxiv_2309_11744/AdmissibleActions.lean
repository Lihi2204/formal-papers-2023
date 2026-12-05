module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Erhan Bayraktar, Ali D. Kara, "Infinite
   Horizon Average Cost Optimality Criteria for Mean-Field Control", arXiv:2309.11744,
   https://arxiv.org/abs/2309.11744, DOI: https://doi.org/10.1137/23m1603649. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.MeasureTheory.Constructions.BergeMaximum
public import PaperLib.MeasureTheory.OptimalTransport.EmpiricalSpace

import Mathlib.Topology.Maps.Proper.Basic
import Mathlib.Topology.Semicontinuity.Hemicontinuity
import TauCeti.MeasureTheory.Measure.Measurability
import TauCeti.MeasureTheory.OptimalTransport.Gluing

/-!
# Admissible State-Action Correspondences and Empirical Representatives

This module formalizes the state-action measure spaces and admissible action correspondences of
Bayraktar and Kara (`arXiv:2309.11744`, SICON 2024, DOI `10.1137/23m1603649`):

1. **Second marginal projection and admissible correspondences**:
   the `1`-Lipschitz marginal projection `sndMarginal : P₁(U × X) → P₁(X)`, admissible
   joint state-action correspondences `infAdmissibleActions` ($U(\mu)$) and
   `finiteAdmissibleActions` ($U_N(\mu)$), and constant-action lifts `constActionLift` and
   `finiteConstActionLift`.
2. **Borel measurable empirical representatives**:
   open-map property of the empirical map onto `↥(empiricalSimplex N 1 Y)`, Effros measurability
   of empirical fibers, Kuratowski–Ryll-Nardzewski Borel selector `empiricalRep`, and
   permutation characterization `empiricalMeasureToWassersteinSpace_eq_iff_exists_perm`.
3. **Closed graphs, $W_1$-coupled lifts, and correspondence continuity**:
   closed/Borel graphs of `finiteAdmissibleActions` and `infAdmissibleActions`, optimal-coupling
   Hausdorff `1`-Lipschitz lifts `exists_finiteAdmissible_dist_le` and
   `exists_infAdmissible_coupling_lift`, compact fibers, and `IsContinuousCorrespondence` for
   both correspondences on compact metric Borel spaces.

## Main declarations

- `Papers.arxiv_2309_11744.sndMarginal`,
  `Papers.arxiv_2309_11744.infAdmissibleActions`,
  `Papers.arxiv_2309_11744.finiteAdmissibleActions`,
  `Papers.arxiv_2309_11744.constActionLift`,
  `Papers.arxiv_2309_11744.finiteConstActionLift`.
- `Papers.arxiv_2309_11744.isOpenMap_empiricalMeasureToWassersteinSpace_one`,
  `Papers.arxiv_2309_11744.isEffrosMeasurable_empiricalFiber`,
  `Papers.arxiv_2309_11744.empiricalRep`,
  `Papers.arxiv_2309_11744.empiricalMeasureToWassersteinSpace_eq_iff_exists_perm`.
- `Papers.arxiv_2309_11744.isClosed_graph_finiteAdmissibleActions`,
  `Papers.arxiv_2309_11744.measurableSet_graph_finiteAdmissibleActions`,
  `Papers.arxiv_2309_11744.isClosed_graph_infAdmissibleActions`,
  `Papers.arxiv_2309_11744.measurableSet_graph_infAdmissibleActions`,
  `Papers.arxiv_2309_11744.exists_finiteAdmissible_dist_le`,
  `Papers.arxiv_2309_11744.exists_infAdmissible_coupling_lift`,
  `Papers.arxiv_2309_11744.isCompact_finiteAdmissibleActions`,
  `Papers.arxiv_2309_11744.isCompact_infAdmissibleActions`,
  `Papers.arxiv_2309_11744.isContinuousCorrespondence_finiteAdmissibleActions`,
  `Papers.arxiv_2309_11744.isContinuousCorrespondence_infAdmissibleActions`.

## Source correspondence

- Section 2: `sndMarginal`, `finiteAdmissibleActions`,
  `empiricalMeasureToWassersteinSpace_eq_iff_exists_perm`, `empiricalRep`.
- Section 2.3 and Section 3.1–3.2: `infAdmissibleActions`, `exists_finiteAdmissible_dist_le`,
  `exists_infAdmissible_coupling_lift`, `isContinuousCorrespondence_finiteAdmissibleActions`,
  `isContinuousCorrespondence_infAdmissibleActions`.

## Formalization Notes

None for the admissible correspondence constructions in this module.
-/

public section

noncomputable section

namespace Papers.arxiv_2309_11744

open Filter MeasureTheory PaperLib.MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal NNReal

private theorem isProbabilityMeasure_of_coe {α : Type*} [MeasurableSpace α]
    (μ : ProbabilityMeasure α) : IsProbabilityMeasure (μ : Measure α) :=
  inferInstance

/-! ### 1. Second Marginal Map and Admissible Action Correspondences -/

section SecondMarginal

/-- The coordinate inclusion `x ↦ (u₀, x)` is `1`-Lipschitz. -/
theorem lipschitzWith_one_prodMk_const {U X : Type*} [PseudoEMetricSpace U]
    [PseudoEMetricSpace X] (u₀ : U) :
    LipschitzWith 1 (fun x : X ↦ (u₀, x)) := by
  intro x y
  simp [Prod.edist_eq]

variable {U X : Type*} [MetricSpace U] [MetricSpace X] [MeasurableSpace U]
  [MeasurableSpace X] [BorelSpace X]

/-- Second marginal projection $\Theta(du, dx) \mapsto \Theta(\mathbb{U}, dx)$ on the
$1$-Wasserstein space `TauCeti.WassersteinSpace 1 (U × X)`. -/
def sndMarginal (Θ : TauCeti.WassersteinSpace 1 (U × X)) :
    TauCeti.WassersteinSpace 1 X :=
  TauCeti.WassersteinSpace.map Prod.snd (fun _ ↦ measurable_edist_right)
    measurable_snd LipschitzWith.prod_snd Θ

/-- Definitional formula for `sndMarginal`. -/
theorem sndMarginal_def :
    (sndMarginal (U := U) (X := X)) =
      TauCeti.WassersteinSpace.map Prod.snd (fun _ ↦ measurable_edist_right)
        measurable_snd LipschitzWith.prod_snd := by
  rfl

/-- Underlying probability measure of `sndMarginal`. -/
@[simp, grind =]
theorem coe_sndMarginal (Θ : TauCeti.WassersteinSpace 1 (U × X)) :
    (sndMarginal Θ : ProbabilityMeasure X) = (Θ : ProbabilityMeasure (U × X)).map Prod.snd :=
  TauCeti.WassersteinSpace.coe_map _ _ _ _ _

/-- `sndMarginal` is measurable for the Giry subtype Borel structure on Wasserstein space. -/
@[fun_prop]
theorem measurable_sndMarginal : Measurable (sndMarginal (U := U) (X := X)) := by
  have hmk : sndMarginal (U := U) (X := X) = fun Θ : TauCeti.WassersteinSpace 1 (U × X) ↦
      TauCeti.WassersteinSpace.mk ((Θ : ProbabilityMeasure (U × X)).map Prod.snd)
        (by rw [← coe_sndMarginal Θ]; exact (sndMarginal Θ).hasFiniteMoment) := by
    funext Θ
    exact TauCeti.WassersteinSpace.ext
      ((coe_sndMarginal Θ).trans (TauCeti.WassersteinSpace.coe_mk _ _).symm)
  rw [hmk]
  exact TauCeti.WassersteinSpace.measurable_mk
    ((TauCeti.MeasureTheory.measurable_probabilityMeasure_map measurable_snd).comp
      TauCeti.WassersteinSpace.measurable_toProbabilityMeasure) _

/-- Second marginal of a joint empirical measure equals the state empirical measure. -/
@[simp]
theorem sndMarginal_empiricalMeasureToWassersteinSpace {N : ℕ} [NeZero N]
    [BorelSpace U] [SecondCountableTopology X]
    (u : Fin N → U) (x : Fin N → X) :
    sndMarginal (empiricalMeasureToWassersteinSpace 1 (fun i ↦ (u i, x i))) =
      empiricalMeasureToWassersteinSpace 1 x := by
  apply TauCeti.WassersteinSpace.ext
  rw [coe_sndMarginal, coe_empiricalMeasureToWassersteinSpace,
    TauCeti.Probability.map_empiricalMeasureOfFintype measurable_snd,
    coe_empiricalMeasureToWassersteinSpace]
  rfl

/-- `sndMarginal` is `1`-Lipschitz in the $W_1$ metric. -/
theorem lipschitzWith_one_sndMarginal [BorelSpace U] [SecondCountableTopology U]
    [SecondCountableTopology X] [StandardBorelSpace U] [StandardBorelSpace X] :
    LipschitzWith 1 (sndMarginal (U := U) (X := X)) := by
  have : Fact ((1 : ℝ≥0∞) ≤ 1) := ⟨le_rfl⟩
  exact TauCeti.WassersteinSpace.lipschitzWith_map measurable_snd LipschitzWith.prod_snd

/-- `sndMarginal` is continuous in the $W_1$ topology. -/
@[fun_prop]
theorem continuous_sndMarginal [BorelSpace U] [SecondCountableTopology U]
    [SecondCountableTopology X] [StandardBorelSpace U] [StandardBorelSpace X] :
    Continuous (sndMarginal (U := U) (X := X)) :=
  lipschitzWith_one_sndMarginal.continuous

/-- Admissible joint state-action measures $U(\mu) = \{\Theta \in \mathcal{P}_1(U \times X) \mid
\Theta_2 = \mu\}$ for the infinite-population control problem. -/
def infAdmissibleActions (μ : TauCeti.WassersteinSpace 1 X) :
    Set (TauCeti.WassersteinSpace 1 (U × X)) :=
  {Θ | sndMarginal Θ = μ}

/-- Definitional formula for `infAdmissibleActions`. -/
theorem infAdmissibleActions_def (μ : TauCeti.WassersteinSpace 1 X) :
    infAdmissibleActions (U := U) μ = {Θ | sndMarginal Θ = μ} := by
  rfl

/-- Membership characterization for `infAdmissibleActions`. -/
@[simp, grind =]
theorem mem_infAdmissibleActions_iff {μ : TauCeti.WassersteinSpace 1 X}
    {Θ : TauCeti.WassersteinSpace 1 (U × X)} :
    Θ ∈ infAdmissibleActions μ ↔ sndMarginal Θ = μ := by
  rfl

/-- Admissible empirical state-action measures $U_N(\mu) = \{\Theta \in \mathcal{P}_N(U \times X)
\mid \Theta_2 = \mu\}$ for the $N$-agent team problem. -/
def finiteAdmissibleActions (N : ℕ) [NeZero N] [BorelSpace U] [SecondCountableTopology X]
    (μ : ↥(empiricalSimplex N 1 X)) :
    Set ↥(empiricalSimplex N 1 (U × X)) :=
  {Θ | sndMarginal Θ.1 = μ.1}

/-- Definitional formula for `finiteAdmissibleActions`. -/
theorem finiteAdmissibleActions_def (N : ℕ) [NeZero N] [BorelSpace U] [SecondCountableTopology X]
    (μ : ↥(empiricalSimplex N 1 X)) :
    finiteAdmissibleActions (U := U) N μ = {Θ | sndMarginal Θ.1 = μ.1} := by
  rfl

/-- Membership characterization for `finiteAdmissibleActions`. -/
@[simp, grind =]
theorem mem_finiteAdmissibleActions_iff {N : ℕ} [NeZero N] [BorelSpace U]
    [SecondCountableTopology X]
    {μ : ↥(empiricalSimplex N 1 X)} {Θ : ↥(empiricalSimplex N 1 (U × X))} :
    Θ ∈ finiteAdmissibleActions N μ ↔ sndMarginal Θ.1 = μ.1 := by
  rfl

/-- Constant-action lift $\mu \mapsto \delta_{u_0} \otimes \mu \in \mathcal{P}_1(U \times X)$
into the infinite-population admissible action set $U(\mu)$. -/
def constActionLift [BorelSpace U] [SecondCountableTopology X]
    (u₀ : U) (μ : TauCeti.WassersteinSpace 1 X) :
    TauCeti.WassersteinSpace 1 (U × X) :=
  TauCeti.WassersteinSpace.map (fun x ↦ (u₀, x)) (fun _ ↦ measurable_edist_right)
    (measurable_const.prodMk measurable_id) (lipschitzWith_one_prodMk_const u₀) μ

/-- Definitional formula for `constActionLift`. -/
theorem constActionLift_def [BorelSpace U] [SecondCountableTopology X] (u₀ : U) :
    constActionLift (X := X) u₀ =
      TauCeti.WassersteinSpace.map (fun x ↦ (u₀, x)) (fun _ ↦ measurable_edist_right)
        (measurable_const.prodMk measurable_id) (lipschitzWith_one_prodMk_const u₀) := by
  rfl

/-- Underlying probability measure of `constActionLift`. -/
@[simp, grind =]
theorem coe_constActionLift [BorelSpace U] [SecondCountableTopology X]
    (u₀ : U) (μ : TauCeti.WassersteinSpace 1 X) :
    (constActionLift u₀ μ : ProbabilityMeasure (U × X)) =
      (μ : ProbabilityMeasure X).map (fun x ↦ (u₀, x)) :=
  TauCeti.WassersteinSpace.coe_map _ _ _ _ _

/-- Second marginal of `constActionLift u₀ μ` is `μ`. -/
@[simp, grind =]
theorem sndMarginal_constActionLift [BorelSpace U] [SecondCountableTopology X]
    (u₀ : U) (μ : TauCeti.WassersteinSpace 1 X) :
    sndMarginal (constActionLift u₀ μ) = μ := by
  apply TauCeti.WassersteinSpace.ext
  apply ProbabilityMeasure.toMeasure_injective
  simp only [coe_sndMarginal, coe_constActionLift, ProbabilityMeasure.toMeasure_map]
  have hf : Measurable (fun x : X ↦ (u₀, x)) := measurable_const.prodMk measurable_id
  rw [Measure.map_map measurable_snd hf]
  simp [Function.comp_def]

/-- `constActionLift u₀` is measurable. -/
@[fun_prop]
theorem measurable_constActionLift [BorelSpace U] [SecondCountableTopology X]
    (u₀ : U) : Measurable (constActionLift (X := X) u₀) := by
  have hf : Measurable (fun x : X ↦ (u₀, x)) := measurable_const.prodMk measurable_id
  have hmk : constActionLift (X := X) u₀ = fun μ : TauCeti.WassersteinSpace 1 X ↦
      TauCeti.WassersteinSpace.mk ((μ : ProbabilityMeasure X).map (fun x ↦ (u₀, x)))
        (by rw [← coe_constActionLift u₀ μ]; exact (constActionLift u₀ μ).hasFiniteMoment) := by
    funext μ
    exact TauCeti.WassersteinSpace.ext
      ((coe_constActionLift u₀ μ).trans (TauCeti.WassersteinSpace.coe_mk _ _).symm)
  rw [hmk]
  exact TauCeti.WassersteinSpace.measurable_mk
    ((TauCeti.MeasureTheory.measurable_probabilityMeasure_map hf).comp
      TauCeti.WassersteinSpace.measurable_toProbabilityMeasure) _

/-- `constActionLift u₀ μ` belongs to `infAdmissibleActions μ`. -/
theorem constActionLift_mem_infAdmissibleActions [BorelSpace U] [SecondCountableTopology X]
    (u₀ : U) (μ : TauCeti.WassersteinSpace 1 X) :
    constActionLift u₀ μ ∈ infAdmissibleActions μ :=
  sndMarginal_constActionLift u₀ μ

private theorem constActionLift_mem_empiricalSimplex {N : ℕ} [NeZero N]
    [BorelSpace U] [SecondCountableTopology X] (u₀ : U)
    {μ : TauCeti.WassersteinSpace 1 X} (hμ : μ ∈ empiricalSimplex N 1 X) :
    constActionLift u₀ μ ∈ empiricalSimplex N 1 (U × X) := by
  obtain ⟨x, rfl⟩ := mem_empiricalSimplex_iff.1 hμ
  have hf : Measurable (fun y : X ↦ (u₀, y)) := measurable_const.prodMk measurable_id
  refine ⟨fun i ↦ (u₀, x i),
    TauCeti.WassersteinSpace.ext <| ProbabilityMeasure.toMeasure_injective ?_⟩
  rw [coe_empiricalMeasureToWassersteinSpace, coe_constActionLift, ProbabilityMeasure.toMeasure_map,
    coe_empiricalMeasureToWassersteinSpace, ← ProbabilityMeasure.toMeasure_map,
    TauCeti.Probability.map_empiricalMeasureOfFintype hf]
  rfl

/-- Constant-action lift into the finite-population empirical admissible action set $U_N(\mu)$. -/
def finiteConstActionLift (N : ℕ) [NeZero N] [BorelSpace U] [SecondCountableTopology X]
    (u₀ : U) (μ : ↥(empiricalSimplex N 1 X)) :
    ↥(empiricalSimplex N 1 (U × X)) :=
  ⟨constActionLift u₀ μ.1, constActionLift_mem_empiricalSimplex u₀ μ.2⟩

/-- Definitional formula for `finiteConstActionLift`. -/
theorem finiteConstActionLift_def (N : ℕ) [NeZero N] [BorelSpace U] [SecondCountableTopology X]
    (u₀ : U) (μ : ↥(empiricalSimplex N 1 X)) :
    (finiteConstActionLift N u₀ μ).1 = constActionLift u₀ μ.1 := by
  rfl

/-- Underlying probability measure of `finiteConstActionLift`. -/
@[simp, grind =]
theorem coe_finiteConstActionLift (N : ℕ) [NeZero N] [BorelSpace U] [SecondCountableTopology X]
    (u₀ : U) (μ : ↥(empiricalSimplex N 1 X)) :
    ((finiteConstActionLift N u₀ μ).1 : ProbabilityMeasure (U × X)) =
      (μ.1 : ProbabilityMeasure X).map (fun x ↦ (u₀, x)) :=
  coe_constActionLift u₀ μ.1

/-- `finiteConstActionLift N u₀` is measurable. -/
@[fun_prop]
theorem measurable_finiteConstActionLift (N : ℕ) [NeZero N] [BorelSpace U]
    [SecondCountableTopology X] (u₀ : U) :
    Measurable (finiteConstActionLift (X := X) N u₀) :=
  ((measurable_constActionLift u₀).comp measurable_subtype_coe).subtype_mk

/-- `finiteConstActionLift N u₀ μ` belongs to `finiteAdmissibleActions N μ`. -/
theorem finiteConstActionLift_mem_finiteAdmissibleActions (N : ℕ) [NeZero N] [BorelSpace U]
    [SecondCountableTopology X] (u₀ : U)
    (μ : ↥(empiricalSimplex N 1 X)) :
    finiteConstActionLift N u₀ μ ∈ finiteAdmissibleActions N μ :=
  sndMarginal_constActionLift u₀ μ.1

end SecondMarginal

/-! ### 2. Borel Measurable Empirical Representatives -/

section EmpiricalRepresentatives

variable {Y : Type*} [MetricSpace Y] [PolishSpace Y] [MeasurableSpace Y] [BorelSpace Y]

private theorem dist_empiricalMeasureToWassersteinSpace_one_le {N : ℕ} [NeZero N]
    [StandardBorelSpace Y] (x y : Fin N → Y) :
    dist (empiricalMeasureToWassersteinSpace 1 x) (empiricalMeasureToWassersteinSpace 1 y) ≤
      (N : ℝ)⁻¹ * ∑ i : Fin N, dist (x i) (y i) := by
  rw [dist_empiricalMeasureToWassersteinSpace_one_eq_iInf_perm]
  exact (ciInf_le (Finite.bddBelow_range _) (1 : Equiv.Perm (Fin N))).trans_eq rfl

/-- The empirical map from `Fin N → Y` onto `↥(empiricalSimplex N 1 Y)` is an open map for any
Polish metric Borel space `Y`. -/
theorem isOpenMap_empiricalMeasureToWassersteinSpace_one (N : ℕ) [NeZero N] :
    IsOpenMap (fun x : Fin N → Y ↦
      (⟨empiricalMeasureToWassersteinSpace 1 x,
        empiricalMeasureToWassersteinSpace_mem_empiricalSimplex 1 x⟩ :
        ↥(empiricalSimplex N 1 Y))) := by
  have : StandardBorelSpace Y := standardBorel_of_polish
  let empSub : (Fin N → Y) → ↥(empiricalSimplex N 1 Y) := fun x ↦
    ⟨empiricalMeasureToWassersteinSpace 1 x,
      empiricalMeasureToWassersteinSpace_mem_empiricalSimplex 1 x⟩
  intro V hV
  rw [Metric.isOpen_iff]
  rintro μ ⟨x, hxV, rfl⟩
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hV x hxV
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.2 (NeZero.pos N)
  refine ⟨ε / N, div_pos hε hNpos, fun ν hν ↦ ?_⟩
  obtain ⟨y, hy⟩ := mem_empiricalSimplex_iff.1 ν.2
  let σ : Equiv.Perm (Fin N) := optimalW1EmpiricalPerm x y
  have hsum_lt : ∑ i : Fin N, dist (x i) (y (σ i)) < ε := by
    have hdist : (N : ℝ)⁻¹ * ∑ i : Fin N, dist (x i) (y (σ i)) < ε / N := by
      rw [optimalW1EmpiricalPerm_dist_eq, hy]
      have hν' : dist ν.1 (empiricalMeasureToWassersteinSpace 1 x) < ε / N := hν
      simpa [dist_comm] using hν'
    calc ∑ i : Fin N, dist (x i) (y (σ i))
        = N * ((N : ℝ)⁻¹ * ∑ i : Fin N, dist (x i) (y (σ i))) := by
          field_simp [hNpos.ne']
      _ < N * (ε / N) := mul_lt_mul_of_pos_left hdist hNpos
      _ = ε := by field_simp [hNpos.ne']
  have hy_mem : y ∘ σ ∈ V := by
    apply hball
    rw [Metric.mem_ball, dist_pi_lt_iff hε]
    intro i
    calc dist ((y ∘ σ) i) (x i) = dist (x i) (y (σ i)) := dist_comm _ _
      _ ≤ ∑ j : Fin N, dist (x j) (y (σ j)) :=
          Finset.single_le_sum (f := fun j ↦ dist (x j) (y (σ j)))
            (fun _ _ ↦ dist_nonneg) (Finset.mem_univ i)
      _ < ε := hsum_lt
  refine ⟨y ∘ σ, hy_mem, Subtype.ext ?_⟩
  dsimp only [empSub]
  apply TauCeti.WassersteinSpace.ext
  rw [coe_empiricalMeasureToWassersteinSpace,
    TauCeti.Probability.empiricalMeasureOfFintype_comp_equiv σ y,
    ← coe_empiricalMeasureToWassersteinSpace, hy]

/-- The empirical-fiber correspondence `μ ↦ {x | empiricalMeasureToWassersteinSpace 1 x = μ.1}`
is Effros measurable on `↥(empiricalSimplex N 1 Y)` for any Polish metric Borel space `Y`. -/
theorem isEffrosMeasurable_empiricalFiber (N : ℕ) [NeZero N] :
    IsEffrosMeasurable (fun μ : ↥(empiricalSimplex N 1 Y) ↦
      {x : Fin N → Y | empiricalMeasureToWassersteinSpace 1 x = μ.1}) := by
  have : BorelSpace (TauCeti.WassersteinSpace 1 Y) := borelSpace_wassersteinSpace_one
  intro V hV
  have hpre : SetValuedMap.preimage
      (fun μ : ↥(empiricalSimplex N 1 Y) ↦
        {x : Fin N → Y | empiricalMeasureToWassersteinSpace 1 x = μ.1}) V =
      (fun x : Fin N → Y ↦
        (⟨empiricalMeasureToWassersteinSpace 1 x,
          empiricalMeasureToWassersteinSpace_mem_empiricalSimplex 1 x⟩ :
          ↥(empiricalSimplex N 1 Y))) '' V := by
    ext μ
    simp [SetValuedMap.mem_preimage_iff, Set.Nonempty, Subtype.ext_iff, and_comm]
  rw [hpre]
  exact (isOpenMap_empiricalMeasureToWassersteinSpace_one N V hV).measurableSet

private theorem exists_measurable_empiricalRep (N : ℕ) [NeZero N] :
    ∃ φ : ↥(empiricalSimplex N 1 Y) → (Fin N → Y),
      Measurable φ ∧ ∀ μ, empiricalMeasureToWassersteinSpace 1 (φ μ) = μ.1 := by
  have : StandardBorelSpace Y := standardBorel_of_polish
  let Φ : ↥(empiricalSimplex N 1 Y) → Set (Fin N → Y) := fun μ ↦
    {x : Fin N → Y | empiricalMeasureToWassersteinSpace 1 x = μ.1}
  have hne : ∀ μ, (Φ μ).Nonempty := fun μ ↦ mem_empiricalSimplex_iff.1 μ.2
  have hclosed : ∀ μ, IsClosed (Φ μ) := fun μ ↦ by
    have hcont : Continuous (fun x : Fin N → Y ↦
        (empiricalMeasureToWassersteinSpace 1 x : ProbabilityMeasure Y)) :=
      TauCeti.WassersteinSpace.continuous_toProbabilityMeasure.comp
        (continuous_empiricalMeasureToWassersteinSpace_of_one_le 1)
    have heq : Φ μ = (fun x : Fin N → Y ↦
        (empiricalMeasureToWassersteinSpace 1 x : ProbabilityMeasure Y)) ⁻¹'
        {(μ.1 : ProbabilityMeasure Y)} := by
      ext x
      simp [Φ, TauCeti.WassersteinSpace.ext_iff]
    rw [heq]
    exact isClosed_singleton.preimage hcont
  obtain ⟨φ, hφ⟩ := exists_everywhereMeasurableSelection_of_isEffrosMeasurable hne hclosed
    (isEffrosMeasurable_empiricalFiber N)
  exact ⟨φ, (isEverywhereMeasurableSelection_iff.1 hφ).1,
    (isEverywhereMeasurableSelection_iff.1 hφ).2⟩

/-- Borel measurable representative selector `empiricalRep N : ↥(empiricalSimplex N 1 Y) →
(Fin N → Y)` choosing an `N`-tuple whose empirical measure is `μ`. -/
def empiricalRep (N : ℕ) [NeZero N] : ↥(empiricalSimplex N 1 Y) → (Fin N → Y) :=
  (exists_measurable_empiricalRep N).choose

/-- `empiricalRep N` is Borel measurable. -/
@[fun_prop]
theorem measurable_empiricalRep (N : ℕ) [NeZero N] :
    Measurable (empiricalRep (Y := Y) N) :=
  (exists_measurable_empiricalRep N).choose_spec.1

/-- Pushing `empiricalRep N μ` back to `TauCeti.WassersteinSpace 1 Y` recovers `μ.1`. -/
@[simp, grind =]
theorem empiricalMeasureToWassersteinSpace_empiricalRep (N : ℕ) [NeZero N]
    (μ : ↥(empiricalSimplex N 1 Y)) :
    empiricalMeasureToWassersteinSpace 1 (empiricalRep N μ) = μ.1 :=
  (exists_measurable_empiricalRep N).choose_spec.2 μ

/-- Two `N`-tuples induce the same empirical measure if and only if they differ by a coordinate
permutation. -/
theorem empiricalMeasureToWassersteinSpace_eq_iff_exists_perm {N : ℕ} [NeZero N]
    (x y : Fin N → Y) :
    empiricalMeasureToWassersteinSpace 1 x = empiricalMeasureToWassersteinSpace 1 y ↔
      ∃ σ : Equiv.Perm (Fin N), ∀ i, x (σ i) = y i := by
  have : StandardBorelSpace Y := standardBorel_of_polish
  constructor
  · intro heq
    let σ := optimalW1EmpiricalPerm y x
    have hsum : (N : ℝ)⁻¹ * ∑ i : Fin N, dist (y i) (x (σ i)) = 0 := by
      rw [optimalW1EmpiricalPerm_dist_eq, ← heq, dist_self]
    have hNinv : (N : ℝ)⁻¹ ≠ 0 := inv_ne_zero (Nat.cast_ne_zero.2 (NeZero.ne N))
    have hsum0 : ∑ i : Fin N, dist (y i) (x (σ i)) = 0 := (mul_eq_zero.1 hsum).resolve_left hNinv
    refine ⟨σ, fun i ↦ ?_⟩
    have hdist0 : dist (y i) (x (σ i)) = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ dist_nonneg).1 hsum0 i (Finset.mem_univ i)
    exact (dist_eq_zero.1 hdist0).symm
  · rintro ⟨σ, hσ⟩
    have hfun : x ∘ σ = y := funext hσ
    apply TauCeti.WassersteinSpace.ext
    rw [coe_empiricalMeasureToWassersteinSpace, coe_empiricalMeasureToWassersteinSpace,
      ← hfun, TauCeti.Probability.empiricalMeasureOfFintype_comp_equiv σ x]

end EmpiricalRepresentatives

/-! ### 3. Closed Graphs, $W_1$-Coupled Lifts, and Correspondence Continuity -/

section CorrespondenceRegularity

private theorem t2Space_wassersteinSpace_one {Y : Type*} [MetricSpace Y] [PolishSpace Y]
    [MeasurableSpace Y] [BorelSpace Y] :
    T2Space (TauCeti.WassersteinSpace 1 Y) :=
  T2Space.of_injective_continuous TauCeti.WassersteinSpace.toProbabilityMeasure_injective
    TauCeti.WassersteinSpace.continuous_toProbabilityMeasure

private theorem upperHemicontinuous_of_isClosed_graph {α β : Type*}
    [TopologicalSpace α] [TopologicalSpace β] [CompactSpace β] {Γ : α → Set β}
    (hG : IsClosed (SetValuedMap.graph Γ)) : UpperHemicontinuous Γ := by
  rw [upperHemicontinuous_iff_forall_isOpen]
  intro x V hV hsub
  let S : Set α := Prod.fst '' (SetValuedMap.graph Γ ∩ (Set.univ ×ˢ Vᶜ))
  have hS_closed : IsClosed S :=
    isClosedMap_fst_of_compactSpace _ (hG.inter (isClosed_univ.prod hV.isClosed_compl))
  have hxS : x ∉ S := by
    rintro ⟨⟨x', y⟩, ⟨hmem, -, hyV⟩, rfl⟩
    exact hyV (hsub hmem)
  filter_upwards [hS_closed.isOpen_compl.mem_nhds hxS] with x' hx' y hy
  by_contra hyV
  exact hx' ⟨(x', y), ⟨hy, trivial, hyV⟩, rfl⟩

section PolishCorrespondences

variable {U X : Type*} [MetricSpace U] [PolishSpace U] [MeasurableSpace U] [BorelSpace U]
  [MetricSpace X] [PolishSpace X] [MeasurableSpace X] [BorelSpace X]

/-- The graph of `finiteAdmissibleActions N` is closed for Polish metric Borel `X, U`. -/
theorem isClosed_graph_finiteAdmissibleActions (N : ℕ) [NeZero N] :
    IsClosed (SetValuedMap.graph (finiteAdmissibleActions (U := U) (X := X) N)) := by
  have : StandardBorelSpace U := standardBorel_of_polish
  have : StandardBorelSpace X := standardBorel_of_polish
  have : T2Space (TauCeti.WassersteinSpace 1 X) := t2Space_wassersteinSpace_one
  change IsClosed {p : ↥(empiricalSimplex N 1 X) × ↥(empiricalSimplex N 1 (U × X)) |
    sndMarginal p.2.1 = p.1.1}
  exact isClosed_eq (continuous_sndMarginal.comp (continuous_subtype_val.comp continuous_snd))
    (continuous_subtype_val.comp continuous_fst)

/-- The graph of `finiteAdmissibleActions N` is Borel measurable for Polish metric Borel
`X, U`. -/
theorem measurableSet_graph_finiteAdmissibleActions (N : ℕ) [NeZero N] :
    MeasurableSet (SetValuedMap.graph (finiteAdmissibleActions (U := U) (X := X) N)) := by
  have : BorelSpace (TauCeti.WassersteinSpace 1 X) := borelSpace_wassersteinSpace_one
  have : BorelSpace (TauCeti.WassersteinSpace 1 (U × X)) := borelSpace_wassersteinSpace_one
  have : PolishSpace (↥(empiricalSimplex N 1 X)) := polishSpace_empiricalSimplex_one N
  have : PolishSpace (↥(empiricalSimplex N 1 (U × X))) := polishSpace_empiricalSimplex_one N
  exact (isClosed_graph_finiteAdmissibleActions N).measurableSet

/-- The graph of `infAdmissibleActions` is closed for Polish metric Borel `X, U`. -/
theorem isClosed_graph_infAdmissibleActions :
    IsClosed (SetValuedMap.graph (infAdmissibleActions (U := U) (X := X))) := by
  have : StandardBorelSpace U := standardBorel_of_polish
  have : StandardBorelSpace X := standardBorel_of_polish
  have : T2Space (TauCeti.WassersteinSpace 1 X) := t2Space_wassersteinSpace_one
  change IsClosed {p : TauCeti.WassersteinSpace 1 X × TauCeti.WassersteinSpace 1 (U × X) |
    sndMarginal p.2 = p.1}
  exact isClosed_eq (continuous_sndMarginal.comp continuous_snd) continuous_fst

/-- The graph of `infAdmissibleActions` is Borel measurable for Polish metric Borel `X, U`. -/
theorem measurableSet_graph_infAdmissibleActions :
    MeasurableSet (SetValuedMap.graph (infAdmissibleActions (U := U) (X := X))) := by
  have : PolishSpace (TauCeti.WassersteinSpace 1 X) := polishSpace_wassersteinSpace_one
  have : BorelSpace (TauCeti.WassersteinSpace 1 X) := borelSpace_wassersteinSpace_one
  have : PolishSpace (TauCeti.WassersteinSpace 1 (U × X)) := polishSpace_wassersteinSpace_one
  have : BorelSpace (TauCeti.WassersteinSpace 1 (U × X)) := borelSpace_wassersteinSpace_one
  exact isClosed_graph_infAdmissibleActions.measurableSet

/-- Finite-population Hausdorff `1`-Lipschitz lift: given $\Theta \in U_N(\mu)$ and $\mu'$, there
exist realizations `x, x'` and `u` achieving $W_1(\mu, \mu')$ such that
$\Theta' = \mu_{(\mathbf{u}, \mathbf{x}')} \in U_N(\mu')$ satisfies
$W_1(\Theta, \Theta') \le W_1(\mu, \mu')$. -/
theorem exists_finiteAdmissible_dist_le {N : ℕ} [NeZero N]
    [StandardBorelSpace U] [StandardBorelSpace X]
    (μ μ' : ↥(empiricalSimplex N 1 X)) {Θ : ↥(empiricalSimplex N 1 (U × X))}
    (hΘ : Θ ∈ finiteAdmissibleActions N μ) :
    ∃ (x x' : Fin N → X) (u : Fin N → U),
      empiricalMeasureToWassersteinSpace 1 x = μ.1 ∧
      empiricalMeasureToWassersteinSpace 1 x' = μ'.1 ∧
      empiricalMeasureToWassersteinSpace 1 (fun i ↦ (u i, x i)) = Θ.1 ∧
      (N : ℝ)⁻¹ * ∑ i : Fin N, dist (x i) (x' i) = dist μ.1 μ'.1 ∧
      let Θ' : ↥(empiricalSimplex N 1 (U × X)) :=
        ⟨empiricalMeasureToWassersteinSpace 1 (fun i ↦ (u i, x' i)),
          empiricalMeasureToWassersteinSpace_mem_empiricalSimplex 1 _⟩
      Θ' ∈ finiteAdmissibleActions N μ' ∧ dist Θ.1 Θ'.1 ≤ dist μ.1 μ'.1 := by
  obtain ⟨z, hz⟩ := mem_empiricalSimplex_iff.1 Θ.2
  let u : Fin N → U := fun i ↦ (z i).1
  let x : Fin N → X := fun i ↦ (z i).2
  have hx_eq : empiricalMeasureToWassersteinSpace 1 x = μ.1 := by
    have : (fun i ↦ (u i, x i)) = z := rfl
    rw [← sndMarginal_empiricalMeasureToWassersteinSpace u x, this, hz]
    exact hΘ
  obtain ⟨y, hy⟩ := mem_empiricalSimplex_iff.1 μ'.2
  let σ : Equiv.Perm (Fin N) := optimalW1EmpiricalPerm x y
  let x' : Fin N → X := y ∘ σ
  have hx'_eq : empiricalMeasureToWassersteinSpace 1 x' = μ'.1 := by
    apply TauCeti.WassersteinSpace.ext
    rw [coe_empiricalMeasureToWassersteinSpace,
      TauCeti.Probability.empiricalMeasureOfFintype_comp_equiv σ y,
      ← coe_empiricalMeasureToWassersteinSpace, hy]
  have hcost : (N : ℝ)⁻¹ * ∑ i : Fin N, dist (x i) (x' i) = dist μ.1 μ'.1 := by
    rw [← hx_eq, ← hy]
    exact optimalW1EmpiricalPerm_dist_eq x y
  let Θ' : ↥(empiricalSimplex N 1 (U × X)) :=
    ⟨empiricalMeasureToWassersteinSpace 1 (fun i ↦ (u i, x' i)),
      empiricalMeasureToWassersteinSpace_mem_empiricalSimplex 1 _⟩
  refine ⟨x, x', u, hx_eq, hx'_eq, hz, hcost, ?_, ?_⟩
  · change sndMarginal Θ'.1 = μ'.1
    rw [sndMarginal_empiricalMeasureToWassersteinSpace, hx'_eq]
  · rw [← hz]
    calc dist (empiricalMeasureToWassersteinSpace 1 (fun i ↦ (u i, x i))) Θ'.1
        ≤ (N : ℝ)⁻¹ * ∑ i : Fin N, dist (u i, x i) (u i, x' i) :=
          dist_empiricalMeasureToWassersteinSpace_one_le _ _
      _ = (N : ℝ)⁻¹ * ∑ i : Fin N, dist (x i) (x' i) := by
          congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Prod.dist_eq, dist_self, max_eq_right dist_nonneg]
      _ = dist μ.1 μ'.1 := hcost

private theorem integrable_edist_of_lintegral_ne_top {α : Type*} [MeasurableSpace α]
    [MetricSpace α] [BorelSpace α] {m : Measure α}
    {μ : TauCeti.WassersteinSpace 1 α} (h : (μ : ProbabilityMeasure α).toMeasure = m) :
    ∀ x₀ : α, ∫⁻ y, edist x₀ y ∂m ≠ ∞ := by
  intro x₀
  subst h
  have hmom := μ.hasFiniteMoment
  rw [TauCeti.hasFiniteMoment_iff_lintegral_edist_rpow_ne_top one_ne_zero ENNReal.one_ne_top
    x₀ _] at hmom
  simpa using hmom

/-- Infinite-population $W_1$-coupled Lipschitz lift via optimal $W_1$-coupling and gluing:
given $\Theta \in U(\mu)$ and $\mu'$, there exist a probability law $\Lambda$ on
$U \times X \times X$ and $\Theta' \in U(\mu')$ realizing $\Theta$, an optimal $W_1$-coupling of
$(\mu, \mu')$, and $\Theta'$ as marginals, with $W_1(\Theta, \Theta') \le W_1(\mu, \mu')$. -/
theorem exists_infAdmissible_coupling_lift
    [StandardBorelSpace U] [StandardBorelSpace X]
    (μ μ' : TauCeti.WassersteinSpace 1 X) {Θ : TauCeti.WassersteinSpace 1 (U × X)}
    (hΘ : Θ ∈ infAdmissibleActions μ) :
    ∃ (Λ : Measure (U × X × X)) (Θ' : TauCeti.WassersteinSpace 1 (U × X)),
      IsProbabilityMeasure Λ ∧
      Λ.map (fun p : U × X × X ↦ (p.1, p.2.1)) =
        ((Θ : ProbabilityMeasure (U × X)) : Measure (U × X)) ∧
      Λ.map (fun p : U × X × X ↦ (p.1, p.2.2)) =
        ((Θ' : ProbabilityMeasure (U × X)) : Measure (U × X)) ∧
      TauCeti.IsOptimalCoupling (fun z : X × X ↦ edist z.1 z.2)
        (Λ.map Prod.snd) ((μ : ProbabilityMeasure X) : Measure X)
        ((μ' : ProbabilityMeasure X) : Measure X) ∧
      (∫ p : U × X × X, dist p.2.1 p.2.2 ∂Λ) = dist μ μ' ∧
      Θ' ∈ infAdmissibleActions μ' ∧
      dist Θ Θ' ≤ dist μ μ' := by
  let mΘ : Measure (U × X) := ((Θ : ProbabilityMeasure (U × X)) : Measure (U × X))
  let mμ : Measure X := ((μ : ProbabilityMeasure X) : Measure X)
  let mμ' : Measure X := ((μ' : ProbabilityMeasure X) : Measure X)
  have : IsProbabilityMeasure mΘ := isProbabilityMeasure_of_coe _
  have : IsProbabilityMeasure mμ := isProbabilityMeasure_of_coe _
  have : IsProbabilityMeasure mμ' := isProbabilityMeasure_of_coe _
  obtain ⟨π, hπ_opt⟩ := TauCeti.exists_isOptimalCoupling_edist mμ mμ'
  have hmid : mΘ.snd = π.fst := by
    have hsnd : mΘ.snd = mμ := by
      rw [Measure.snd, ← ProbabilityMeasure.toMeasure_map, ← coe_sndMarginal, hΘ]
    rw [hsnd, hπ_opt.toIsCoupling.fst_eq]
  obtain ⟨Λ, hΛ_left, hΛ_snd⟩ :=
    MeasureTheory.Measure.exists_glue_of_standardBorel_left (π := mΘ) (σ := π) hmid
  have hΛ_prob : IsProbabilityMeasure Λ := ⟨by
    have h := congrArg (fun ν : Measure (X × X) ↦ ν Set.univ) hΛ_snd
    rw [Measure.snd, Measure.map_apply measurable_snd MeasurableSet.univ, Set.preimage_univ] at h
    exact h.trans hπ_opt.toIsCoupling.isProbabilityMeasure.measure_univ⟩
  let f12 : U × X × X → U × X := fun p ↦ (p.1, p.2.1)
  let f13 : U × X × X → U × X := fun p ↦ (p.1, p.2.2)
  have hf12 : Measurable f12 := measurable_fst.prodMk (measurable_fst.comp measurable_snd)
  have hf13 : Measurable f13 := measurable_fst.prodMk (measurable_snd.comp measurable_snd)
  have hΛ_12 : Λ.map f12 = mΘ := hΛ_left
  let mΘ' : Measure (U × X) := Λ.map f13
  have hmΘ'_prob : IsProbabilityMeasure mΘ' :=
    (Measure.isProbabilityMeasure_map_iff hf13.aemeasurable).2 hΛ_prob
  have hmΘ'_fst : mΘ'.fst = mΘ.fst := by
    rw [Measure.fst, Measure.map_map measurable_fst hf13, ← hΛ_12, Measure.fst,
      Measure.map_map measurable_fst hf12]
    rfl
  have hmΘ'_snd : mΘ'.snd = mμ' := by
    rw [Measure.snd, Measure.map_map measurable_snd hf13]
    change Λ.map (Prod.snd ∘ Prod.snd) = mμ'
    rw [← Measure.map_map measurable_snd measurable_snd]
    exact (congrArg (Measure.map Prod.snd) hΛ_snd).trans hπ_opt.toIsCoupling.snd_eq
  have hmΘ'_mom : TauCeti.HasFiniteMoment 1 mΘ' := by
    obtain ⟨⟨u₀, x₀⟩, _⟩ := (TauCeti.hasFiniteMoment_def.1 Θ.hasFiniteMoment)
    rw [TauCeti.hasFiniteMoment_iff_lintegral_edist_rpow_ne_top one_ne_zero ENNReal.one_ne_top
      (u₀, x₀) mΘ']
    simp only [ENNReal.toReal_one, ENNReal.rpow_one]
    have hle : ∀ z : U × X, edist (u₀, x₀) z ≤ edist u₀ z.1 + edist x₀ z.2 := fun z ↦ by
      rw [Prod.edist_eq]
      exact sup_le (le_add_right le_rfl) (le_add_left le_rfl)
    have h1 : ∫⁻ u, edist u₀ u ∂mΘ'.fst ≠ ∞ := by
      rw [hmΘ'_fst, Measure.fst, lintegral_map measurable_edist_right measurable_fst]
      have hfin := integrable_edist_of_lintegral_ne_top (μ := Θ) rfl (u₀, x₀)
      refine ne_top_of_le_ne_top hfin (lintegral_mono fun z ↦ ?_)
      rw [Prod.edist_eq]
      exact le_sup_left
    have h2 : ∫⁻ x, edist x₀ x ∂mΘ'.snd ≠ ∞ := by
      rw [hmΘ'_snd]
      exact integrable_edist_of_lintegral_ne_top (μ := μ') rfl x₀
    refine ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨h1, h2⟩) ?_
    calc ∫⁻ z, edist (u₀, x₀) z ∂mΘ'
        ≤ ∫⁻ z, edist u₀ z.1 + edist x₀ z.2 ∂mΘ' := lintegral_mono hle
      _ = ∫⁻ z, edist u₀ z.1 ∂mΘ' + ∫⁻ z, edist x₀ z.2 ∂mΘ' :=
          lintegral_add_left (measurable_edist_right.comp measurable_fst) _
      _ = ∫⁻ u, edist u₀ u ∂mΘ'.fst + ∫⁻ x, edist x₀ x ∂mΘ'.snd := by
          rw [Measure.fst, lintegral_map measurable_edist_right measurable_fst, Measure.snd,
            lintegral_map measurable_edist_right measurable_snd]
  let pΘ' : ProbabilityMeasure (U × X) := ⟨mΘ', hmΘ'_prob⟩
  let Θ' : TauCeti.WassersteinSpace 1 (U × X) :=
    TauCeti.WassersteinSpace.mk pΘ' hmΘ'_mom
  have hΘ'_coe : ((Θ' : ProbabilityMeasure (U × X)) : Measure (U × X)) = mΘ' :=
    congrArg ProbabilityMeasure.toMeasure (TauCeti.WassersteinSpace.coe_mk pΘ' hmΘ'_mom)
  have hΘ'_mem : Θ' ∈ infAdmissibleActions μ' := by
    apply TauCeti.WassersteinSpace.ext
    apply ProbabilityMeasure.toMeasure_injective
    rw [coe_sndMarginal, ProbabilityMeasure.toMeasure_map, hΘ'_coe]
    exact hmΘ'_snd
  have hlint_π : ∫⁻ z : X × X, edist z.1 z.2 ∂π = edist μ μ' := by
    rw [hπ_opt.lintegral_eq, ← TauCeti.wassersteinEDist_one_eq_transportCost measurable_edist]
    exact (TauCeti.WassersteinSpace.edist_def μ μ').symm
  have hlint_Λ : ∫⁻ p : U × X × X, edist p.2.1 p.2.2 ∂Λ = edist μ μ' := by
    rw [← hlint_π, ← hΛ_snd, Measure.snd, lintegral_map measurable_edist measurable_snd]
  have hfin : edist μ μ' ≠ ∞ := by
    rw [TauCeti.WassersteinSpace.edist_def]
    exact TauCeti.WassersteinSpace.wassersteinEDist_ne_top measurable_edist μ μ'
  have hint_dist : Integrable (fun p : U × X × X ↦ dist p.2.1 p.2.2) Λ := by
    refine ⟨(continuous_fst.comp continuous_snd).dist
      (continuous_snd.comp continuous_snd) |>.measurable.aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral]
    have hcongr : ∫⁻ p : U × X × X, ‖dist p.2.1 p.2.2‖ₑ ∂Λ =
        ∫⁻ p : U × X × X, edist p.2.1 p.2.2 ∂Λ := by
      refine lintegral_congr fun p ↦ ?_
      rw [Real.eNorm_eq_ofReal dist_nonneg, edist_dist]
    rw [hcongr, hlint_Λ]
    exact hfin.lt_top
  have hbochner : (∫ p : U × X × X, dist p.2.1 p.2.2 ∂Λ) = dist μ μ' := by
    have hof : ENNReal.ofReal (∫ p : U × X × X, dist p.2.1 p.2.2 ∂Λ) =
        ENNReal.ofReal (dist μ μ') := by
      rw [ofReal_integral_eq_lintegral_ofReal hint_dist (ae_of_all _ fun _ ↦ dist_nonneg)]
      have hl : ∫⁻ p : U × X × X, ENNReal.ofReal (dist p.2.1 p.2.2) ∂Λ =
          ∫⁻ p : U × X × X, edist p.2.1 p.2.2 ∂Λ := by
        refine lintegral_congr fun p ↦ (edist_dist _ _).symm
      rw [hl, hlint_Λ, edist_dist]
    exact (ENNReal.ofReal_eq_ofReal_iff (integral_nonneg fun _ ↦ dist_nonneg) dist_nonneg).1 hof
  have hdist_le : dist Θ Θ' ≤ dist μ μ' := by
    let g : U × X × X → (U × X) × (U × X) := fun p ↦ (f12 p, f13 p)
    let ζ : Measure ((U × X) × (U × X)) := Λ.map g
    have hg : Measurable g := hf12.prodMk hf13
    have hζ : TauCeti.IsCoupling ζ mΘ mΘ' :=
      ⟨by rw [Measure.fst, Measure.map_map measurable_fst hg]; exact hΛ_12,
       by rw [Measure.snd, Measure.map_map measurable_snd hg]; rfl⟩
    have hed : edist Θ Θ' ≤ edist μ μ' := by
      rw [TauCeti.WassersteinSpace.edist_def, hΘ'_coe]
      refine (TauCeti.wassersteinEDist_le hζ 1).trans ?_
      rw [eLpNorm_one_eq_lintegral_eNorm measurable_edist.aestronglyMeasurable]
      simp_rw [eNorm_eq_self]
      rw [lintegral_map measurable_edist hg]
      have hcongr : ∫⁻ p : U × X × X, edist (f12 p) (f13 p) ∂Λ =
          ∫⁻ p : U × X × X, edist p.2.1 p.2.2 ∂Λ := by
        refine lintegral_congr fun p ↦ ?_
        simp [f12, f13, Prod.edist_eq]
      rw [hcongr, hlint_Λ]
    rw [dist_edist, dist_edist]
    exact ENNReal.toReal_mono hfin hed
  refine ⟨Λ, Θ', hΛ_prob, hΛ_12, hΘ'_coe.symm, ?_, hbochner, hΘ'_mem, hdist_le⟩
  change TauCeti.IsOptimalCoupling (fun z : X × X ↦ edist z.1 z.2) Λ.snd mμ mμ'
  rw [hΛ_snd]
  exact hπ_opt

end PolishCorrespondences

section CompactCorrespondences

variable {U X : Type*} [MetricSpace U] [CompactSpace U] [MeasurableSpace U] [BorelSpace U]
  [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]

/-- Each fiber `finiteAdmissibleActions N μ` is compact for compact metric Borel `X, U`. -/
theorem isCompact_finiteAdmissibleActions (N : ℕ) [NeZero N]
    (μ : ↥(empiricalSimplex N 1 X)) :
    IsCompact (finiteAdmissibleActions (U := U) N μ) := by
  have : StandardBorelSpace U := standardBorel_of_polish
  have : StandardBorelSpace X := standardBorel_of_polish
  have : CompactSpace (↥(empiricalSimplex N 1 (U × X))) := compactSpace_empiricalSimplex N
  have : T2Space (TauCeti.WassersteinSpace 1 X) := t2Space_wassersteinSpace_one
  refine IsClosed.isCompact ?_
  change IsClosed {Θ : ↥(empiricalSimplex N 1 (U × X)) | sndMarginal Θ.1 = μ.1}
  exact isClosed_eq (continuous_sndMarginal.comp continuous_subtype_val) continuous_const

/-- Each fiber `infAdmissibleActions μ` is compact for compact metric Borel `X, U`. -/
theorem isCompact_infAdmissibleActions (μ : TauCeti.WassersteinSpace 1 X) :
    IsCompact (infAdmissibleActions (U := U) μ) := by
  have : StandardBorelSpace U := standardBorel_of_polish
  have : StandardBorelSpace X := standardBorel_of_polish
  have : CompactSpace (TauCeti.WassersteinSpace 1 (U × X)) :=
    compactSpace_wassersteinSpace ENNReal.one_ne_top
  have : T2Space (TauCeti.WassersteinSpace 1 X) := t2Space_wassersteinSpace_one
  refine IsClosed.isCompact ?_
  change IsClosed {Θ : TauCeti.WassersteinSpace 1 (U × X) | sndMarginal Θ = μ}
  exact isClosed_eq continuous_sndMarginal continuous_const

/-- `finiteAdmissibleActions N` is a continuous correspondence on compact metric Borel `X, U`
with nonempty `U`. -/
theorem isContinuousCorrespondence_finiteAdmissibleActions (N : ℕ) [NeZero N] [Nonempty U] :
    IsContinuousCorrespondence (finiteAdmissibleActions (U := U) (X := X) N) := by
  have : StandardBorelSpace U := standardBorel_of_polish
  have : StandardBorelSpace X := standardBorel_of_polish
  have : CompactSpace (↥(empiricalSimplex N 1 (U × X))) := compactSpace_empiricalSimplex N
  refine ⟨fun μ ↦ ⟨finiteConstActionLift N (Classical.arbitrary U) μ,
      finiteConstActionLift_mem_finiteAdmissibleActions N _ μ⟩,
    fun μ ↦ isCompact_finiteAdmissibleActions N μ,
    upperHemicontinuous_of_isClosed_graph (isClosed_graph_finiteAdmissibleActions N),
    lowerHemicontinuous_iff.2 fun μ ↦ lowerHemicontinuousAt_iff.2 fun V hV ⟨Θ, hΘ_mem, hΘ_V⟩ ↦ ?_⟩
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hV Θ hΘ_V
  filter_upwards [Metric.ball_mem_nhds μ hε] with μ' hμ'
  obtain ⟨_, _, _, _, _, _, _, hΘ'_mem, hdist⟩ :=
    exists_finiteAdmissible_dist_le μ μ' hΘ_mem
  refine ⟨_, hΘ'_mem, hball ?_⟩
  rw [Metric.mem_ball, dist_comm]
  have hμ'' : dist μ.1 μ'.1 < ε := by
    have : dist μ' μ < ε := Metric.mem_ball.1 hμ'
    rwa [dist_comm] at this
  exact hdist.trans_lt hμ''

/-- `infAdmissibleActions` is a continuous correspondence on compact metric Borel `X, U` with
nonempty `U`. -/
theorem isContinuousCorrespondence_infAdmissibleActions [Nonempty U] :
    IsContinuousCorrespondence (infAdmissibleActions (U := U) (X := X)) := by
  have : StandardBorelSpace U := standardBorel_of_polish
  have : StandardBorelSpace X := standardBorel_of_polish
  have : CompactSpace (TauCeti.WassersteinSpace 1 (U × X)) :=
    compactSpace_wassersteinSpace ENNReal.one_ne_top
  refine ⟨fun μ ↦ ⟨constActionLift (Classical.arbitrary U) μ,
      constActionLift_mem_infAdmissibleActions _ μ⟩,
    fun μ ↦ isCompact_infAdmissibleActions μ,
    upperHemicontinuous_of_isClosed_graph isClosed_graph_infAdmissibleActions,
    lowerHemicontinuous_iff.2 fun μ ↦ lowerHemicontinuousAt_iff.2 fun V hV ⟨Θ, hΘ_mem, hΘ_V⟩ ↦ ?_⟩
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hV Θ hΘ_V
  filter_upwards [Metric.ball_mem_nhds μ hε] with μ' hμ'
  obtain ⟨_, Θ', _, _, _, _, _, hΘ'_mem, hdist⟩ :=
    exists_infAdmissible_coupling_lift μ μ' hΘ_mem
  refine ⟨Θ', hΘ'_mem, hball ?_⟩
  rw [Metric.mem_ball, dist_comm]
  exact hdist.trans_lt (by simpa [Metric.mem_ball, dist_comm] using hμ')

end CompactCorrespondences

end CorrespondenceRegularity

end Papers.arxiv_2309_11744
