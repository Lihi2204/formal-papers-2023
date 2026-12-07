module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joonhun Lee, Myeongho Jeon, Myungjoo Kang,
   Kyunghyun Park, "Feature-aligned N-BEATS with Sinkhorn divergence", arXiv:2305.15196 (v3),
   https://arxiv.org/abs/2305.15196. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.MeasureTheory.OptimalTransport.EntropicPushforward
public import Mathlib.MeasureTheory.Function.L2Space
public import Papers.arxiv_2305_15196.Lipschitz

/-!
# Entropic Quadratic Wasserstein Cost and Stack-Wise Sinkhorn Alignment Bound

This module formalizes the entropic regularized quadratic Wasserstein-2 cost, the debiased
Sinkhorn divergence, the dual/pullback intermediate steps of Appendix B.2, and the main stack-wise
Sinkhorn alignment upper bound from Joonhun Lee, Myeongho Jeon, Myungjoo Kang, and Kyunghyun Park,
*Feature-aligned N-BEATS with Sinkhorn divergence* (`arXiv:2305.15196v3`), Sections 3.1–3.2 and
Appendix B.2.

All optimal transport functionals are stated directly on canonical `TauCeti.entropicTransportCost`,
`TauCeti.entropicDualValue`, and `TauCeti.sinkhornDivergence` carriers paired with the pushforward
contraction and pullback invariance API of
`PaperLib.MeasureTheory.OptimalTransport.EntropicPushforward`.

## Main declarations

* `Papers.arxiv_2305_15196.distinctDomainPairs`: ordered pairs `(i, j) ∈ Fin K × Fin K` with
  `i ≠ j` indexing pairwise cross-domain divergences.
* `Papers.arxiv_2305_15196.quadTransportCost`,
  `Papers.arxiv_2305_15196.quadEntropicWasserstein`,
  `Papers.arxiv_2305_15196.quadSinkhornDivergence`: quadratic metric cost `‖x - y‖²`, entropic
  regularized quadratic Wasserstein-2 cost `𝒲_{ε,E}`, and Sinkhorn divergence `Ŵ_{ε,E}`.
* `Papers.arxiv_2305_15196.stackwiseDivergenceRegularizer`,
  `Papers.arxiv_2305_15196.sinkhornAlignmentLoss`,
  `Papers.arxiv_2305_15196.parameterizedSinkhornAlignmentLoss`,
  `Papers.arxiv_2305_15196.stackAlignmentBoundConst`: stack-wise feature alignment regularizer,
  operator-level and parameterized Sinkhorn alignment loss `ℒ_align`, and scaling constant
  `C = ∑_{m=1}^M max{(C_{σ ∘ g^m})², 1}`.
* `Papers.arxiv_2305_15196.quadSinkhornDivergence_le_quadEntropicWasserstein`,
  `Papers.arxiv_2305_15196.pullbackContinuousSet`,
  `Papers.arxiv_2305_15196.iSup_entropicDualValue_continuousMap_eq_pullback`,
  `Papers.arxiv_2305_15196.iSup_entropicDualValue_pullbackContinuousSet_eq`,
  `Papers.arxiv_2305_15196.entropicTransportCost_marginalFeature_le_pullback`,
  `Papers.arxiv_2305_15196.entropicTransportCost_marginalFeature_eq_pullback`,
  `Papers.arxiv_2305_15196.entropicTransportCost_marginalFeature_le_ennreal`: intermediate
  inequalities, dual pullback identities, and unconditional `ℝ≥0∞` Lipschitz contraction from
  Appendix B.2.
* `Papers.arxiv_2305_15196.sum_sup_entropicTransportCost_marginalFeature_le`,
  `Papers.arxiv_2305_15196.ennreal_ofReal_sinkhornAlignmentLoss_le`,
  `Papers.arxiv_2305_15196.sinkhornAlignmentLoss_le_max_quadEntropicWasserstein`,
  `Papers.arxiv_2305_15196.sinkhornAlignmentLoss_le_of_memLp_two`,
  `Papers.arxiv_2305_15196.sinkhornAlignmentLoss_softmax_le`,
  `Papers.arxiv_2305_15196.sinkhornAlignmentLoss_tanh_le`,
  `Papers.arxiv_2305_15196.parameterizedSinkhornAlignmentLoss_softmax_le`,
  `Papers.arxiv_2305_15196.parameterizedSinkhornAlignmentLoss_tanh_le`: unconditional
  `ℝ≥0∞`-valued and finite-cost / finite-second-moment real-valued Sinkhorn alignment
  representation bounds, and concrete `softmax` / `tanh` N-BEATS specializations on
  `NeuralNetwork.ANNChain`.

## Source correspondence

From `iclr2024_final.tex` (`arXiv:2305.15196v3`):
* Eq. (3.3) (lines 221–224): `stackwiseDivergenceRegularizer`.
* Eq. (3.4) (lines 236–239): `quadTransportCost`, `quadEntropicWasserstein`,
  `entropicTransportCost_quadTransportCost_ne_top`.
* Definition 3.5, Eq. (3.5) (lines 243–248): `quadSinkhornDivergence`,
  `quadSinkhornDivergence_eq_sub_half_add`.
* Section 3.3, Eq. (3.6) (lines 271–274): `sinkhornAlignmentLoss`,
  `parameterizedSinkhornAlignmentLoss`.
* Theorem 3.6 (lines 253–259) and Appendix B (lines 541–608):
  `quadSinkhornDivergence_le_quadEntropicWasserstein`, `pullbackContinuousSet`,
  `iSup_entropicDualValue_continuousMap_eq_pullback`,
  `iSup_entropicDualValue_pullbackContinuousSet_eq`,
  `entropicTransportCost_marginalFeature_le_pullback`,
  `entropicTransportCost_marginalFeature_eq_pullback`,
  `entropicTransportCost_marginalFeature_le_ennreal`,
  `sum_sup_entropicTransportCost_marginalFeature_le`,
  `ennreal_ofReal_sinkhornAlignmentLoss_le`,
  `quadSinkhornDivergence_marginalFeatureMeasure_le`, `stackAlignmentBoundConst`,
  `sinkhornAlignmentLoss_le_max_quadEntropicWasserstein`,
  `sinkhornAlignmentLoss_le_of_memLp_two`, `sinkhornAlignmentLoss_softmax_le`,
  `sinkhornAlignmentLoss_tanh_le`, `parameterizedSinkhornAlignmentLoss_softmax_le`,
  `parameterizedSinkhornAlignmentLoss_tanh_le`.

## Formalization notes

The `ℝ≥0∞`-valued contractions `entropicTransportCost_marginalFeature_le_ennreal`,
`sum_sup_entropicTransportCost_marginalFeature_le`, and `ennreal_ofReal_sinkhornAlignmentLoss_le`
hold unconditionally without any finite-cost hypothesis; the finiteness hypothesis `hfin` (implied
by finite second moments `MemLp id 2`) in `quadSinkhornDivergence_marginalFeatureMeasure_le` and
the real-valued Sinkhorn alignment theorems is included solely to prevent `ENNReal.toReal ⊤ = 0`
under subtraction in the debiased Sinkhorn divergence.
-/

public section

namespace Papers.arxiv_2305_15196

open MeasureTheory TauCeti InformationTheory BigOperators
open scoped ENNReal NNReal

/-! ### Distinct domain index pairs -/

/-- Finset of ordered pairs `(i, j) ∈ Fin K × Fin K` with `i ≠ j` indexing pairwise cross-domain
divergences across `K` source domains. -/
@[nolint defsWithUnderscore]
def distinctDomainPairs (K : ℕ) : Finset (Fin K × Fin K) :=
  Finset.univ.filter fun p ↦ p.1 ≠ p.2

@[simp]
theorem mem_distinctDomainPairs_iff {K : ℕ} {p : Fin K × Fin K} :
    p ∈ distinctDomainPairs K ↔ p.1 ≠ p.2 := by
  simp [distinctDomainPairs]

/-- When `2 ≤ K`, there exists at least one pair of distinct source domain indices `(i, j)`. -/
theorem distinctDomainPairs_nonempty {K : ℕ} (hK : 2 ≤ K) :
    (distinctDomainPairs K).Nonempty := by
  refine ⟨(⟨0, by omega⟩, ⟨1, by omega⟩), ?_⟩
  rw [mem_distinctDomainPairs_iff]
  intro h
  have hval : (0 : ℕ) = 1 := congrArg Fin.val h
  omega

/-! ### Regularized quadratic Wasserstein-2 cost and Sinkhorn divergence -/

/-- Squared-distance ground transport cost `c(x, y) = dist(x, y)²` valued in `ℝ≥0∞`. -/
@[nolint defsWithUnderscore]
noncomputable def quadTransportCost {E : Type*} [PseudoMetricSpace E] (z : E × E) : ℝ≥0∞ :=
  ENNReal.ofReal (dist z.1 z.2 ^ 2)

theorem quadTransportCost_def {E : Type*} [PseudoMetricSpace E] (z : E × E) :
    quadTransportCost z = ENNReal.ofReal (dist z.1 z.2 ^ 2) := by
  rfl

@[simp]
theorem quadTransportCost_apply {E : Type*} [PseudoMetricSpace E] (x y : E) :
    quadTransportCost (x, y) = ENNReal.ofReal (dist x y ^ 2) := by
  rfl

/-- On any seminormed additive commutative group, `quadTransportCost (x, y)` equals
`ENNReal.ofReal (‖x - y‖ ^ 2)`. -/
theorem quadTransportCost_norm_eq {F : Type*} [SeminormedAddCommGroup F] (x y : F) :
    quadTransportCost (x, y) = ENNReal.ofReal (‖x - y‖ ^ 2) := by
  rw [quadTransportCost_apply, dist_eq_norm]

/-- On any subset `Ztilde ⊆ ℝ^γ`, `quadTransportCost` coincides with the ambient squared Euclidean
norm `‖u - v‖²`. -/
theorem quadTransportCost_subtype_eq {γ : ℕ} {Ztilde : Set (EuclideanSpace ℝ (Fin γ))}
    (u v : Ztilde) :
    quadTransportCost (u, v) =
      ENNReal.ofReal (‖(u : EuclideanSpace ℝ (Fin γ)) - (v : EuclideanSpace ℝ (Fin γ))‖ ^ 2) := by
  rw [quadTransportCost_apply, Subtype.dist_eq, dist_eq_norm]

/-- Continuity of `quadTransportCost` on any pseudo-metric space. -/
theorem continuous_quadTransportCost {E : Type*} [PseudoMetricSpace E] :
    Continuous (quadTransportCost (E := E)) := by
  unfold quadTransportCost
  exact ENNReal.continuous_ofReal.comp (continuous_dist.pow 2)

/-- Borel measurability of `quadTransportCost` on a second-countable space with measurable open
sets. -/
theorem measurable_quadTransportCost {E : Type*} [PseudoMetricSpace E] [MeasurableSpace E]
    [OpensMeasurableSpace E] [SecondCountableTopology E] :
    Measurable (quadTransportCost (E := E)) :=
  continuous_quadTransportCost.measurable

/-- Real-valued entropic regularized quadratic Wasserstein-2 cost `𝒲_{ε,E}(μ, ν)`. -/
@[nolint defsWithUnderscore]
noncomputable def quadEntropicWasserstein {E : Type*} [MeasurableSpace E] [PseudoMetricSpace E]
    (ε : ℝ≥0) (μ ν : Measure E) : ℝ :=
  (entropicTransportCost quadTransportCost ε μ ν).toReal

theorem quadEntropicWasserstein_def {E : Type*} [MeasurableSpace E] [PseudoMetricSpace E]
    (ε : ℝ≥0) (μ ν : Measure E) :
    quadEntropicWasserstein ε μ ν = (entropicTransportCost quadTransportCost ε μ ν).toReal := by
  rfl

/-- Nonnegativity `0 ≤ 𝒲_{ε,E}(μ, ν)` of the entropic regularized quadratic Wasserstein-2 cost. -/
theorem quadEntropicWasserstein_nonneg {E : Type*} [MeasurableSpace E] [PseudoMetricSpace E]
    (ε : ℝ≥0) (μ ν : Measure E) :
    0 ≤ quadEntropicWasserstein ε μ ν :=
  ENNReal.toReal_nonneg

/-- Whenever two probability measures `μ` and `ν` on a normed space have finite second moments
(`MemLp id 2`), their entropic regularized quadratic Wasserstein-2 cost is finite (`≠ ∞`). -/
theorem entropicTransportCost_quadTransportCost_ne_top {F : Type*}
    [NormedAddCommGroup F] [MeasurableSpace F] [SecondCountableTopology F]
    {μ ν : Measure F} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : MemLp id 2 μ) (hν : MemLp id 2 ν) (ε : ℝ≥0) :
    entropicTransportCost quadTransportCost ε μ ν ≠ ∞ := by
  apply entropicTransportCost_ne_top_of_lintegral_ne_top _ ε
  have hμ_int : Integrable (fun x : F ↦ ‖x‖ ^ 2) μ := by
    simpa using hμ.integrable_norm_pow (by norm_num : (2 : ℕ) ≠ 0)
  have hν_int : Integrable (fun y : F ↦ ‖y‖ ^ 2) ν := by
    simpa using hν.integrable_norm_pow (by norm_num : (2 : ℕ) ≠ 0)
  have hbound_int : Integrable (fun z : F × F ↦ 2 * ‖z.1‖ ^ 2 + 2 * ‖z.2‖ ^ 2) (μ.prod ν) :=
    ((hμ_int.const_mul 2).comp_fst ν).add ((hν_int.const_mul 2).comp_snd μ)
  have hle : ∀ z : F × F,
      quadTransportCost z ≤ ENNReal.ofReal (2 * ‖z.1‖ ^ 2 + 2 * ‖z.2‖ ^ 2) := by
    intro z
    rw [quadTransportCost_norm_eq]
    apply ENNReal.ofReal_le_ofReal
    have htri : ‖z.1 - z.2‖ ≤ ‖z.1‖ + ‖z.2‖ := norm_sub_le z.1 z.2
    have hsq1 : ‖z.1 - z.2‖ ^ 2 ≤ (‖z.1‖ + ‖z.2‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) htri 2
    nlinarith [sq_nonneg (‖z.1‖ - ‖z.2‖)]
  refine ne_top_of_le_ne_top hbound_int.lintegral_lt_top.ne ?_
  exact lintegral_mono hle

/-- Debiased Sinkhorn divergence
`Ŵ_{ε,E}(μ, ν) = 𝒲_{ε,E}(μ, ν) - (1 / 2) (𝒲_{ε,E}(ν, ν) + 𝒲_{ε,E}(μ, μ))` under quadratic ground
cost. -/
@[nolint defsWithUnderscore]
noncomputable def quadSinkhornDivergence {E : Type*} [MeasurableSpace E] [PseudoMetricSpace E]
    (ε : ℝ≥0) (μ ν : Measure E) : ℝ :=
  sinkhornDivergence quadTransportCost ε μ ν

theorem quadSinkhornDivergence_def {E : Type*} [MeasurableSpace E] [PseudoMetricSpace E]
    (ε : ℝ≥0) (μ ν : Measure E) :
    quadSinkhornDivergence ε μ ν = sinkhornDivergence quadTransportCost ε μ ν := by
  rfl

/-- Exact debiased algebraic decomposition
`Ŵ_{ε,E}(μ, ν) = 𝒲_{ε,E}(μ, ν) - (1 / 2) (𝒲_{ε,E}(ν, ν) + 𝒲_{ε,E}(μ, μ))`. -/
theorem quadSinkhornDivergence_eq_sub_half_add {E : Type*} [MeasurableSpace E]
    [PseudoMetricSpace E] (ε : ℝ≥0) (μ ν : Measure E) :
    quadSinkhornDivergence ε μ ν =
      quadEntropicWasserstein ε μ ν -
        (1 / 2 : ℝ) * (quadEntropicWasserstein ε ν ν + quadEntropicWasserstein ε μ μ) := by
  rw [quadSinkhornDivergence_def, sinkhornDivergence_def, quadEntropicWasserstein_def,
     quadEntropicWasserstein_def, quadEntropicWasserstein_def]
  ring

@[simp]
theorem quadSinkhornDivergence_self {E : Type*} [MeasurableSpace E] [PseudoMetricSpace E]
    (ε : ℝ≥0) (μ : Measure E) :
    quadSinkhornDivergence ε μ μ = 0 :=
  sinkhornDivergence_self quadTransportCost ε μ

/-! ### Stack-wise alignment regularizer and Sinkhorn alignment loss -/

/-- General stack-wise pairwise divergence regularizer
`∑_{m=1}^M max_{i ≠ j} d((σ ∘ g^m)_# ℙ^i_𝒳, (σ ∘ g^m)_# ℙ^j_𝒳)` across `M` stacks and `K ≥ 2`
source domains. -/
@[nolint defsWithUnderscore]
noncomputable def stackwiseDivergenceRegularizer {α β γ M K : ℕ}
    {Ztilde : Set (EuclideanSpace ℝ (Fin γ))} (hK : 2 ≤ K) (L : ℕ)
    (d : Measure Ztilde → Measure Ztilde → ℝ)
    (σ : EuclideanSpace ℝ (Fin γ) → Ztilde)
    (ψ : Fin M → EuclideanSpace ℝ (Fin α) → EuclideanSpace ℝ (Fin γ))
    (ξUp : Fin M → EuclideanSpace ℝ (Fin γ) → EuclideanSpace ℝ (Fin α))
    (P : Fin K → Measure (EuclideanSpace ℝ (Fin α) × EuclideanSpace ℝ (Fin β))) : ℝ :=
  ∑ m : Fin M,
    (distinctDomainPairs K).sup' (distinctDomainPairs_nonempty hK) fun p ↦
      d (marginalFeatureMeasure L σ ψ ξUp P m p.1)
        (marginalFeatureMeasure L σ ψ ξUp P m p.2)

theorem stackwiseDivergenceRegularizer_def {α β γ M K : ℕ}
    {Ztilde : Set (EuclideanSpace ℝ (Fin γ))} (hK : 2 ≤ K) (L : ℕ)
    (d : Measure Ztilde → Measure Ztilde → ℝ)
    (σ : EuclideanSpace ℝ (Fin γ) → Ztilde)
    (ψ : Fin M → EuclideanSpace ℝ (Fin α) → EuclideanSpace ℝ (Fin γ))
    (ξUp : Fin M → EuclideanSpace ℝ (Fin γ) → EuclideanSpace ℝ (Fin α))
    (P : Fin K → Measure (EuclideanSpace ℝ (Fin α) × EuclideanSpace ℝ (Fin β))) :
    stackwiseDivergenceRegularizer hK L d σ ψ ξUp P =
      ∑ m : Fin M,
        (distinctDomainPairs K).sup' (distinctDomainPairs_nonempty hK) fun p ↦
           d (marginalFeatureMeasure L σ ψ ξUp P m p.1)
             (marginalFeatureMeasure L σ ψ ξUp P m p.2) := by
  rfl

/-- Stack-wise Sinkhorn alignment loss
`ℒ_align(Ψ, Ξ_↑) = ∑_{m=1}^M max_{i ≠ j} Ŵ_{ε,Z̃}((σ ∘ g^m)_# ℙ^i_𝒳, (σ ∘ g^m)_# ℙ^j_𝒳)`. -/
@[nolint defsWithUnderscore]
noncomputable def sinkhornAlignmentLoss {α β γ M K : ℕ}
    {Ztilde : Set (EuclideanSpace ℝ (Fin γ))} (hK : 2 ≤ K) (L : ℕ) (ε : ℝ≥0)
    (σ : EuclideanSpace ℝ (Fin γ) → Ztilde)
    (ψ : Fin M → EuclideanSpace ℝ (Fin α) → EuclideanSpace ℝ (Fin γ))
    (ξUp : Fin M → EuclideanSpace ℝ (Fin γ) → EuclideanSpace ℝ (Fin α))
    (P : Fin K → Measure (EuclideanSpace ℝ (Fin α) × EuclideanSpace ℝ (Fin β))) : ℝ :=
  stackwiseDivergenceRegularizer hK L (quadSinkhornDivergence ε) σ ψ ξUp P

theorem sinkhornAlignmentLoss_def {α β γ M K : ℕ}
    {Ztilde : Set (EuclideanSpace ℝ (Fin γ))} (hK : 2 ≤ K) (L : ℕ) (ε : ℝ≥0)
    (σ : EuclideanSpace ℝ (Fin γ) → Ztilde)
    (ψ : Fin M → EuclideanSpace ℝ (Fin α) → EuclideanSpace ℝ (Fin γ))
    (ξUp : Fin M → EuclideanSpace ℝ (Fin γ) → EuclideanSpace ℝ (Fin α))
    (P : Fin K → Measure (EuclideanSpace ℝ (Fin α) × EuclideanSpace ℝ (Fin β))) :
    sinkhornAlignmentLoss hK L ε σ ψ ξUp P =
      ∑ m : Fin M,
        (distinctDomainPairs K).sup' (distinctDomainPairs_nonempty hK) fun p ↦
          quadSinkhornDivergence ε
            (marginalFeatureMeasure L σ ψ ξUp P m p.1)
            (marginalFeatureMeasure L σ ψ ξUp P m p.2) := by
  rfl

/-- Parameterized stack-wise Sinkhorn alignment loss `ℒ_align(Φ, Θ_↑)` instantiating
`sinkhornAlignmentLoss` with multilayer ReLU extractors `annChainReluEval (net m)` and linear
basis-expansion backcast branches `basisLinearOp (VUp m) (WUp m)` with per-stack basis dimension
`γUp m`. -/
@[nolint defsWithUnderscore]
noncomputable def parameterizedSinkhornAlignmentLoss {α β γ M K : ℕ} {γUp : Fin M → ℕ}
    {Ztilde : Set (EuclideanSpace ℝ (Fin γ))} (hK : 2 ≤ K) (L : ℕ) (ε : ℝ≥0)
    (σ : EuclideanSpace ℝ (Fin γ) → Ztilde)
    (net : Fin M → NeuralNetwork.ANNChain α γ)
    (VUp : ∀ m : Fin M, Matrix (Fin α) (Fin (γUp m)) ℝ)
    (WUp : ∀ m : Fin M, Matrix (Fin (γUp m)) (Fin γ) ℝ)
    (P : Fin K → Measure (EuclideanSpace ℝ (Fin α) × EuclideanSpace ℝ (Fin β))) : ℝ :=
  sinkhornAlignmentLoss hK L ε σ (fun m ↦ annChainReluEval (net m))
    (fun m ↦ basisLinearOp (VUp m) (WUp m)) P

theorem parameterizedSinkhornAlignmentLoss_def {α β γ M K : ℕ} {γUp : Fin M → ℕ}
    {Ztilde : Set (EuclideanSpace ℝ (Fin γ))} (hK : 2 ≤ K) (L : ℕ) (ε : ℝ≥0)
    (σ : EuclideanSpace ℝ (Fin γ) → Ztilde)
    (net : Fin M → NeuralNetwork.ANNChain α γ)
    (VUp : ∀ m : Fin M, Matrix (Fin α) (Fin (γUp m)) ℝ)
    (WUp : ∀ m : Fin M, Matrix (Fin (γUp m)) (Fin γ) ℝ)
    (P : Fin K → Measure (EuclideanSpace ℝ (Fin α) × EuclideanSpace ℝ (Fin β))) :
    parameterizedSinkhornAlignmentLoss hK L ε σ net VUp WUp P =
      sinkhornAlignmentLoss hK L ε σ (fun m ↦ annChainReluEval (net m))
        (fun m ↦ basisLinearOp (VUp m) (WUp m)) P := by
  rfl

/-! ### Dual/pullback identities and stack-wise Sinkhorn alignment bounds -/

/-- Upper bound `Ŵ_{ε,E}(μ, ν) ≤ 𝒲_{ε,E}(μ, ν)` from nonnegativity of the self-transport terms. -/
theorem quadSinkhornDivergence_le_quadEntropicWasserstein {E : Type*} [MeasurableSpace E]
    [PseudoMetricSpace E] (ε : ℝ≥0) (μ ν : Measure E) :
    quadSinkhornDivergence ε μ ν ≤ quadEntropicWasserstein ε μ ν :=
  MeasureTheory.sinkhornDivergence_le_toReal_entropicTransportCost quadTransportCost ε μ ν

/-- Pullback continuous function space `𝒞(X; T) := {f : X → ℝ | ∃ f̃ ∈ C(Y, ℝ), f = f̃ ∘ T}`. -/
@[nolint defsWithUnderscore]
def pullbackContinuousSet {X Y : Type*} [TopologicalSpace Y] (T : X → Y) : Set (X → ℝ) :=
  {f | ∃ ftilde : C(Y, ℝ), f = ftilde ∘ T}

theorem pullbackContinuousSet_def {X Y : Type*} [TopologicalSpace Y] (T : X → Y) :
    pullbackContinuousSet T = {f | ∃ ftilde : C(Y, ℝ), f = ftilde ∘ T} := by rfl

@[simp]
theorem mem_pullbackContinuousSet_iff {X Y : Type*} [TopologicalSpace Y] {T : X → Y}
    {f : X → ℝ} :
    f ∈ pullbackContinuousSet T ↔ ∃ ftilde : C(Y, ℝ), f = ftilde ∘ T := by rfl

/-- The pullback embedding `f̃ ↦ f̃ ∘ T` maps `C(Y, ℝ)` surjectively onto
`pullbackContinuousSet T`. -/
theorem surjective_comp_pullbackContinuousSet {X Y : Type*} [TopologicalSpace Y] (T : X → Y) :
    Function.Surjective
      (fun ftilde : C(Y, ℝ) ↦
        (⟨ftilde ∘ T, mem_pullbackContinuousSet_iff.mpr ⟨ftilde, rfl⟩⟩ :
          pullbackContinuousSet T)) := by
  rintro ⟨f, hf⟩
  rcases mem_pullbackContinuousSet_iff.mp hf with ⟨ftilde, rfl⟩
  exact ⟨ftilde, rfl⟩

/-- Whenever `T : X → Y` is continuous, every function in `𝒞(X; T)` is continuous on `X`. -/
theorem pullbackContinuousSet_subset_continuous {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] {T : X → Y} (hT : Continuous T) {f : X → ℝ}
    (hf : f ∈ pullbackContinuousSet T) :
    Continuous f := by
  rcases hf with ⟨ftilde, rfl⟩
  exact ftilde.continuous.comp hT

/-- Pullback identity for the entropic dual objective across continuous potentials on `Z̃` and
their compositions with `σ ∘ g^m`. -/
theorem iSup_entropicDualValue_continuousMap_eq_pullback {α β γ M K : ℕ}
    {Ztilde : Set (EuclideanSpace ℝ (Fin γ))} (L : ℕ) (ε : ℝ≥0)
    {Cσ : ℝ≥0} {Cm CmUp : Fin M → ℝ≥0}
    {σ : EuclideanSpace ℝ (Fin γ) → Ztilde}
    {ψ : Fin M → EuclideanSpace ℝ (Fin α) → EuclideanSpace ℝ (Fin γ)}
    {ξUp : Fin M → EuclideanSpace ℝ (Fin γ) → EuclideanSpace ℝ (Fin α)}
    (P : Fin K → Measure (EuclideanSpace ℝ (Fin α) × EuclideanSpace ℝ (Fin β)))
    (hσ : LipschitzWith Cσ σ)
    (hψ : ∀ m, LipschitzWith (Cm m) (ψ m))
    (hξ : ∀ m, LipschitzWith (CmUp m) (ξUp m))
    (m : Fin M) (i j : Fin K) [IsProbabilityMeasure (P j)] :
    (⨆ fg : C(Ztilde, ℝ) × C(Ztilde, ℝ),
      entropicDualValue quadTransportCost ε
        (marginalFeatureMeasure L σ ψ ξUp P m i)
        (marginalFeatureMeasure L σ ψ ξUp P m j) fg.1 fg.2) =
    (⨆ fg : C(Ztilde, ℝ) × C(Ztilde, ℝ),
      entropicDualValue
        (fun p ↦ quadTransportCost
          (normalizedStackFeature L σ ψ ξUp m p.1, normalizedStackFeature L σ ψ ξUp m p.2))
        ε (P i).fst (P j).fst
        (fg.1 ∘ normalizedStackFeature L σ ψ ξUp m)
        (fg.2 ∘ normalizedStackFeature L σ ψ ξUp m)) := by
  have hmeas : Measurable (normalizedStackFeature L σ ψ ξUp m) :=
    measurable_normalizedStackFeature L hσ hψ hξ m
  refine iSup_congr fun fg ↦ ?_
  rw [marginalFeatureMeasure_def, marginalFeatureMeasure_def]
  exact MeasureTheory.entropicDualValue_map_eq measurable_quadTransportCost hmeas hmeas
    fg.1.continuous.aestronglyMeasurable fg.2.continuous.aestronglyMeasurable

/-- Pullback identity matching Appendix B.2: the entropic dual supremum
over continuous potentials `C(Z̃, ℝ)` on the normalized feature image equals the supremum over
pullback potentials in `𝒞(ℝ^α; σ ∘ g^m) × 𝒞(ℝ^α; σ ∘ g^m)`. -/
theorem iSup_entropicDualValue_pullbackContinuousSet_eq {α β γ M K : ℕ}
    {Ztilde : Set (EuclideanSpace ℝ (Fin γ))} (L : ℕ) (ε : ℝ≥0)
    {Cσ : ℝ≥0} {Cm CmUp : Fin M → ℝ≥0}
    {σ : EuclideanSpace ℝ (Fin γ) → Ztilde}
    {ψ : Fin M → EuclideanSpace ℝ (Fin α) → EuclideanSpace ℝ (Fin γ)}
    {ξUp : Fin M → EuclideanSpace ℝ (Fin γ) → EuclideanSpace ℝ (Fin α)}
    (P : Fin K → Measure (EuclideanSpace ℝ (Fin α) × EuclideanSpace ℝ (Fin β)))
    (hσ : LipschitzWith Cσ σ)
    (hψ : ∀ m, LipschitzWith (Cm m) (ψ m))
    (hξ : ∀ m, LipschitzWith (CmUp m) (ξUp m))
    (m : Fin M) (i j : Fin K) [IsProbabilityMeasure (P j)] :
    (⨆ fg : C(Ztilde, ℝ) × C(Ztilde, ℝ),
      entropicDualValue quadTransportCost ε
        (marginalFeatureMeasure L σ ψ ξUp P m i)
        (marginalFeatureMeasure L σ ψ ξUp P m j) fg.1 fg.2) =
    (⨆ fh :
      pullbackContinuousSet (normalizedStackFeature L σ ψ ξUp m) ×
        pullbackContinuousSet (normalizedStackFeature L σ ψ ξUp m),
      entropicDualValue
        (fun p ↦ quadTransportCost
          (normalizedStackFeature L σ ψ ξUp m p.1, normalizedStackFeature L σ ψ ξUp m p.2))
        ε (P i).fst (P j).fst fh.1.1 fh.2.1) := by
  rw [iSup_entropicDualValue_continuousMap_eq_pullback L ε P hσ hψ hξ m i j]
  let T := normalizedStackFeature L σ ψ ξUp m
  let embed : C(Ztilde, ℝ) → pullbackContinuousSet T :=
    fun ftilde ↦ ⟨ftilde ∘ T, mem_pullbackContinuousSet_iff.mpr ⟨ftilde, rfl⟩⟩
  have hsurj : Function.Surjective (Prod.map embed embed) :=
    (surjective_comp_pullbackContinuousSet T).prodMap (surjective_comp_pullbackContinuousSet T)
  let obj : pullbackContinuousSet T × pullbackContinuousSet T → ℝ := fun fh ↦
    entropicDualValue (fun p ↦ quadTransportCost (T p.1, T p.2)) ε (P i).fst (P j).fst
      fh.1.1 fh.2.1
  change sSup (Set.range (obj ∘ Prod.map embed embed)) = sSup (Set.range obj)
  rw [hsurj.range_comp obj]

/-- Pullback inequality
`𝒲_{ε,Z̃}((σ ∘ g^m)_# ℙ^i_𝒳, (σ ∘ g^m)_# ℙ^j_𝒳) ≤ 𝒲̃_{ε,𝒳}(ℙ^i_𝒳, ℙ^j_𝒳; σ ∘ g^m)` holding for all
`ε ≥ 0`. -/
theorem entropicTransportCost_marginalFeature_le_pullback {α β γ M K : ℕ}
    {Ztilde : Set (EuclideanSpace ℝ (Fin γ))} (L : ℕ) (ε : ℝ≥0)
    {Cσ : ℝ≥0} {Cm CmUp : Fin M → ℝ≥0}
    {σ : EuclideanSpace ℝ (Fin γ) → Ztilde}
    {ψ : Fin M → EuclideanSpace ℝ (Fin α) → EuclideanSpace ℝ (Fin γ)}
    {ξUp : Fin M → EuclideanSpace ℝ (Fin γ) → EuclideanSpace ℝ (Fin α)}
    (P : Fin K → Measure (EuclideanSpace ℝ (Fin α) × EuclideanSpace ℝ (Fin β)))
    (hσ : LipschitzWith Cσ σ)
    (hψ : ∀ m, LipschitzWith (Cm m) (ψ m))
    (hξ : ∀ m, LipschitzWith (CmUp m) (ξUp m))
    (m : Fin M) (i j : Fin K) [IsProbabilityMeasure (P i)] [IsProbabilityMeasure (P j)] :
    entropicTransportCost quadTransportCost ε
        (marginalFeatureMeasure L σ ψ ξUp P m i)
        (marginalFeatureMeasure L σ ψ ξUp P m j) ≤
      entropicTransportCost
        (fun p ↦ quadTransportCost
          (normalizedStackFeature L σ ψ ξUp m p.1, normalizedStackFeature L σ ψ ξUp m p.2))
        ε (P i).fst (P j).fst := by
  rw [marginalFeatureMeasure_def, marginalFeatureMeasure_def]
  have hmeas := measurable_normalizedStackFeature L hσ hψ hξ m
  exact MeasureTheory.entropicTransportCost_map_le hmeas hmeas

/-- Exact pullback equality
`𝒲_{ε,Z̃}((σ ∘ g^m)_# ℙ^i_𝒳, (σ ∘ g^m)_# ℙ^j_𝒳) = 𝒲̃_{ε,𝒳}(ℙ^i_𝒳, ℙ^j_𝒳; σ ∘ g^m)` for `ε > 0`. -/
theorem entropicTransportCost_marginalFeature_eq_pullback {α β γ M K : ℕ}
    {Ztilde : Set (EuclideanSpace ℝ (Fin γ))} (L : ℕ) {ε : ℝ≥0} (hε : ε ≠ 0)
    {Cσ : ℝ≥0} {Cm CmUp : Fin M → ℝ≥0}
    {σ : EuclideanSpace ℝ (Fin γ) → Ztilde}
    {ψ : Fin M → EuclideanSpace ℝ (Fin α) → EuclideanSpace ℝ (Fin γ)}
    {ξUp : Fin M → EuclideanSpace ℝ (Fin γ) → EuclideanSpace ℝ (Fin α)}
    (P : Fin K → Measure (EuclideanSpace ℝ (Fin α) × EuclideanSpace ℝ (Fin β)))
    (hσ : LipschitzWith Cσ σ)
    (hψ : ∀ m, LipschitzWith (Cm m) (ψ m))
    (hξ : ∀ m, LipschitzWith (CmUp m) (ξUp m))
    (m : Fin M) (i j : Fin K) [IsProbabilityMeasure (P i)] [IsProbabilityMeasure (P j)] :
    entropicTransportCost quadTransportCost ε
        (marginalFeatureMeasure L σ ψ ξUp P m i)
        (marginalFeatureMeasure L σ ψ ξUp P m j) =
      entropicTransportCost
        (fun p ↦ quadTransportCost
          (normalizedStackFeature L σ ψ ξUp m p.1, normalizedStackFeature L σ ψ ξUp m p.2))
        ε (P i).fst (P j).fst := by
  rw [marginalFeatureMeasure_def, marginalFeatureMeasure_def]
  have hmeas := measurable_normalizedStackFeature L hσ hψ hξ m
  exact MeasureTheory.entropicTransportCost_map_eq measurable_quadTransportCost hε hmeas hmeas

/-- Single-stack `ℝ≥0∞`-valued entropic quadratic Wasserstein contraction without any finite-cost
assumption:
`𝒲_{ε,Z̃}((σ ∘ g^m)_# ℙ^i_𝒳, (σ ∘ g^m)_# ℙ^j_𝒳) ≤ max((C_{σ ∘ g^m})², 1) 𝒲_{ε,𝒳}(ℙ^i_𝒳, ℙ^j_𝒳)`.
This holds unconditionally in `ℝ≥0∞`; the finiteness hypothesis `hfin` (implied by `MemLp id 2`)
in `quadSinkhornDivergence_marginalFeatureMeasure_le` and the real-valued Sinkhorn theorems is
purely to prevent `ENNReal.toReal ⊤ = 0` under subtraction in `quadSinkhornDivergence`. -/
theorem entropicTransportCost_marginalFeature_le_ennreal {α β γ M K : ℕ}
    {Ztilde : Set (EuclideanSpace ℝ (Fin γ))} (L : ℕ) (ε : ℝ≥0)
    {Cσ : ℝ≥0} {Cm CmUp : Fin M → ℝ≥0}
    {σ : EuclideanSpace ℝ (Fin γ) → Ztilde}
    {ψ : Fin M → EuclideanSpace ℝ (Fin α) → EuclideanSpace ℝ (Fin γ)}
    {ξUp : Fin M → EuclideanSpace ℝ (Fin γ) → EuclideanSpace ℝ (Fin α)}
    (P : Fin K → Measure (EuclideanSpace ℝ (Fin α) × EuclideanSpace ℝ (Fin β)))
    (hσ : LipschitzWith Cσ σ)
    (hψ : ∀ m, LipschitzWith (Cm m) (ψ m))
    (hξ : ∀ m, LipschitzWith (CmUp m) (ξUp m))
    (m : Fin M) (i j : Fin K) [IsProbabilityMeasure (P i)] [IsProbabilityMeasure (P j)] :
    entropicTransportCost quadTransportCost ε
        (marginalFeatureMeasure L σ ψ ξUp P m i)
        (marginalFeatureMeasure L σ ψ ξUp P m j) ≤
      ENNReal.ofReal (max (((stackFeatureLipConst L Cσ Cm CmUp m : ℝ≥0) : ℝ) ^ 2) 1) *
        entropicTransportCost quadTransportCost ε (P i).fst (P j).fst := by
  rw [marginalFeatureMeasure_def, marginalFeatureMeasure_def]
  exact MeasureTheory.entropicTransportCost_ofReal_dist_sq_map_le
    (measurable_normalizedStackFeature L hσ hψ hξ m)
    (lipschitzWith_normalizedStackFeature L hσ hψ hξ m)

/-- Single-stack pairwise Sinkhorn bound: for every stack `m` and domains `i, j` with finite input
entropic transport cost (`hfin`, preventing `ENNReal.toReal ⊤ = 0` under subtraction; compare the
unconditional `ℝ≥0∞` bound `entropicTransportCost_marginalFeature_le_ennreal`),
`Ŵ_{ε,Z̃}((σ ∘ g^m)_# ℙ^i_𝒳, (σ ∘ g^m)_# ℙ^j_𝒳) ≤ max((C_{σ ∘ g^m})², 1) 𝒲_{ε,𝒳}(ℙ^i_𝒳, ℙ^j_𝒳)`. -/
theorem quadSinkhornDivergence_marginalFeatureMeasure_le {α β γ M K : ℕ}
    {Ztilde : Set (EuclideanSpace ℝ (Fin γ))} (L : ℕ) (ε : ℝ≥0)
    {Cσ : ℝ≥0} {Cm CmUp : Fin M → ℝ≥0}
    {σ : EuclideanSpace ℝ (Fin γ) → Ztilde}
    {ψ : Fin M → EuclideanSpace ℝ (Fin α) → EuclideanSpace ℝ (Fin γ)}
    {ξUp : Fin M → EuclideanSpace ℝ (Fin γ) → EuclideanSpace ℝ (Fin α)}
    (P : Fin K → Measure (EuclideanSpace ℝ (Fin α) × EuclideanSpace ℝ (Fin β)))
    (hσ : LipschitzWith Cσ σ)
    (hψ : ∀ m, LipschitzWith (Cm m) (ψ m))
    (hξ : ∀ m, LipschitzWith (CmUp m) (ξUp m))
    (m : Fin M) (i j : Fin K) [IsProbabilityMeasure (P i)] [IsProbabilityMeasure (P j)]
    (hfin : entropicTransportCost quadTransportCost ε (P i).fst (P j).fst ≠ ∞) :
    quadSinkhornDivergence ε
        (marginalFeatureMeasure L σ ψ ξUp P m i)
        (marginalFeatureMeasure L σ ψ ξUp P m j) ≤
      max (((stackFeatureLipConst L Cσ Cm CmUp m : ℝ≥0) : ℝ) ^ 2) 1 *
        quadEntropicWasserstein ε (P i).fst (P j).fst := by
  rw [quadSinkhornDivergence_def, quadEntropicWasserstein_def, marginalFeatureMeasure_def,
    marginalFeatureMeasure_def]
  exact MeasureTheory.sinkhornDivergence_ofReal_dist_sq_map_le
    (measurable_normalizedStackFeature L hσ hψ hξ m)
    (lipschitzWith_normalizedStackFeature L hσ hψ hξ m) hfin

/-- Total multi-stack scaling constant `C := ∑_{m=1}^M max{(C_{σ ∘ g^m})², 1}`. -/
@[nolint defsWithUnderscore]
def stackAlignmentBoundConst {M : ℕ} (L : ℕ) (Cσ : ℝ≥0) (Cm CmUp : Fin M → ℝ≥0) : ℝ :=
  ∑ m : Fin M, max (((stackFeatureLipConst L Cσ Cm CmUp m : ℝ≥0) : ℝ) ^ 2) 1

theorem stackAlignmentBoundConst_def {M : ℕ} (L : ℕ) (Cσ : ℝ≥0) (Cm CmUp : Fin M → ℝ≥0) :
    stackAlignmentBoundConst L Cσ Cm CmUp =
      ∑ m : Fin M, max (((stackFeatureLipConst L Cσ Cm CmUp m : ℝ≥0) : ℝ) ^ 2) 1 := by
  rfl

/-- Lower bound `(M : ℝ) ≤ stackAlignmentBoundConst L Cσ Cm CmUp` across `M` stacks. -/
theorem natCast_le_stackAlignmentBoundConst {M : ℕ} (L : ℕ) (Cσ : ℝ≥0)
    (Cm CmUp : Fin M → ℝ≥0) :
    (M : ℝ) ≤ stackAlignmentBoundConst L Cσ Cm CmUp := by
  rw [stackAlignmentBoundConst_def]
  calc
    (M : ℝ) = ∑ _m : Fin M, (1 : ℝ) := by simp
    _ ≤ ∑ m : Fin M, max (((stackFeatureLipConst L Cσ Cm CmUp m : ℝ≥0) : ℝ) ^ 2) 1 :=
      Finset.sum_le_sum fun m _ ↦ le_max_right _ 1

/-- **Stack-wise Sinkhorn alignment representation bound**: for any `ε ≥ 0`, `K ≥ 2` source domains
with finite pairwise input entropic transport cost, and Lipschitz normalizer, feature, and backcast
operators, `sinkhornAlignmentLoss` is bounded above by
`stackAlignmentBoundConst L Cσ Cm CmUp * max_{i ≠ j} 𝒲_{ε,𝒳}(ℙ^i_𝒳, ℙ^j_𝒳)`. -/
theorem sinkhornAlignmentLoss_le_max_quadEntropicWasserstein {α β γ M K : ℕ}
    {Ztilde : Set (EuclideanSpace ℝ (Fin γ))} (hK : 2 ≤ K) (L : ℕ) (ε : ℝ≥0)
    {Cσ : ℝ≥0} {Cm CmUp : Fin M → ℝ≥0}
    {σ : EuclideanSpace ℝ (Fin γ) → Ztilde}
    {ψ : Fin M → EuclideanSpace ℝ (Fin α) → EuclideanSpace ℝ (Fin γ)}
    {ξUp : Fin M → EuclideanSpace ℝ (Fin γ) → EuclideanSpace ℝ (Fin α)}
    (P : Fin K → Measure (EuclideanSpace ℝ (Fin α) × EuclideanSpace ℝ (Fin β)))
    [∀ k, IsProbabilityMeasure (P k)]
    (hσ : LipschitzWith Cσ σ)
    (hψ : ∀ m, LipschitzWith (Cm m) (ψ m))
    (hξ : ∀ m, LipschitzWith (CmUp m) (ξUp m))
    (hfin : ∀ p ∈ distinctDomainPairs K,
      entropicTransportCost quadTransportCost ε (P p.1).fst (P p.2).fst ≠ ∞) :
    sinkhornAlignmentLoss hK L ε σ ψ ξUp P ≤
      stackAlignmentBoundConst L Cσ Cm CmUp *
        (distinctDomainPairs K).sup' (distinctDomainPairs_nonempty hK) fun p ↦
          quadEntropicWasserstein ε (P p.1).fst (P p.2).fst := by
  rw [sinkhornAlignmentLoss_def, stackAlignmentBoundConst_def, Finset.sum_mul]
  refine Finset.sum_le_sum fun m _ ↦ ?_
  rw [Finset.sup'_le_iff]
  intro p hp
  have hsingle :=
    quadSinkhornDivergence_marginalFeatureMeasure_le L ε P hσ hψ hξ m p.1 p.2 (hfin p hp)
  have hmax_nonneg :
      0 ≤ max (((stackFeatureLipConst L Cσ Cm CmUp m : ℝ≥0) : ℝ) ^ 2) 1 :=
    zero_le_one.trans (le_max_right _ 1)
  have hsup_le :
      quadEntropicWasserstein ε (P p.1).fst (P p.2).fst ≤
        (distinctDomainPairs K).sup' (distinctDomainPairs_nonempty hK) fun q ↦
          quadEntropicWasserstein ε (P q.1).fst (P q.2).fst :=
    Finset.le_sup' (f := fun q : Fin K × Fin K ↦
      quadEntropicWasserstein ε (P q.1).fst (P q.2).fst) hp
  exact hsingle.trans (mul_le_mul_of_nonneg_left hsup_le hmax_nonneg)

/-- Unconditional `ℝ≥0∞`-valued multi-stack entropic quadratic Wasserstein representation bound:
for all `ε ≥ 0`, `K ≥ 2` source probability measures, and Lipschitz maps `σ, ψ, ξUp`,
`∑_{m=1}^M max_{i ≠ j} 𝒲_{ε,Z̃}((σ ∘ g^m)_# ℙ^i_𝒳, (σ ∘ g^m)_# ℙ^j_𝒳) ≤`
`ENNReal.ofReal (stackAlignmentBoundConst L Cσ Cm CmUp) * max_{i ≠ j} 𝒲_{ε,𝒳}(ℙ^i_𝒳, ℙ^j_𝒳)`
without any finite-cost assumption. -/
theorem sum_sup_entropicTransportCost_marginalFeature_le {α β γ M K : ℕ}
    {Ztilde : Set (EuclideanSpace ℝ (Fin γ))} (hK : 2 ≤ K) (L : ℕ) (ε : ℝ≥0)
    {Cσ : ℝ≥0} {Cm CmUp : Fin M → ℝ≥0}
    {σ : EuclideanSpace ℝ (Fin γ) → Ztilde}
    {ψ : Fin M → EuclideanSpace ℝ (Fin α) → EuclideanSpace ℝ (Fin γ)}
    {ξUp : Fin M → EuclideanSpace ℝ (Fin γ) → EuclideanSpace ℝ (Fin α)}
    (P : Fin K → Measure (EuclideanSpace ℝ (Fin α) × EuclideanSpace ℝ (Fin β)))
    [∀ k, IsProbabilityMeasure (P k)]
    (hσ : LipschitzWith Cσ σ)
    (hψ : ∀ m, LipschitzWith (Cm m) (ψ m))
    (hξ : ∀ m, LipschitzWith (CmUp m) (ξUp m)) :
    ∑ m : Fin M,
        (distinctDomainPairs K).sup' (distinctDomainPairs_nonempty hK) (fun p ↦
          entropicTransportCost quadTransportCost ε
            (marginalFeatureMeasure L σ ψ ξUp P m p.1)
            (marginalFeatureMeasure L σ ψ ξUp P m p.2)) ≤
      ENNReal.ofReal (stackAlignmentBoundConst L Cσ Cm CmUp) *
        (distinctDomainPairs K).sup' (distinctDomainPairs_nonempty hK) fun p ↦
          entropicTransportCost quadTransportCost ε (P p.1).fst (P p.2).fst := by
  rw [stackAlignmentBoundConst_def, ENNReal.ofReal_sum_of_nonneg fun m _ ↦
    zero_le_one.trans (le_max_right _ 1), Finset.sum_mul]
  refine Finset.sum_le_sum fun m _ ↦ ?_
  rw [Finset.sup'_le_iff]
  intro p hp
  have hsingle := entropicTransportCost_marginalFeature_le_ennreal L ε P hσ hψ hξ m p.1 p.2
  have hsup_le :
      entropicTransportCost quadTransportCost ε (P p.1).fst (P p.2).fst ≤
        (distinctDomainPairs K).sup' (distinctDomainPairs_nonempty hK) fun q ↦
          entropicTransportCost quadTransportCost ε (P q.1).fst (P q.2).fst :=
    Finset.le_sup' (f := fun q : Fin K × Fin K ↦
      entropicTransportCost quadTransportCost ε (P q.1).fst (P q.2).fst) hp
  exact hsingle.trans (mul_le_mul_right hsup_le _)

/-- Unconditional `ℝ≥0∞`-valued Sinkhorn alignment representation bound without any finite-cost
or second-moment assumption: `ENNReal.ofReal (sinkhornAlignmentLoss ...)` is bounded above by
`ENNReal.ofReal (stackAlignmentBoundConst ...) * max_{i ≠ j} 𝒲_{ε,𝒳}(ℙ^i_𝒳, ℙ^j_𝒳)`. -/
theorem ennreal_ofReal_sinkhornAlignmentLoss_le {α β γ M K : ℕ}
    {Ztilde : Set (EuclideanSpace ℝ (Fin γ))} (hK : 2 ≤ K) (L : ℕ) (ε : ℝ≥0)
    {Cσ : ℝ≥0} {Cm CmUp : Fin M → ℝ≥0}
    {σ : EuclideanSpace ℝ (Fin γ) → Ztilde}
    {ψ : Fin M → EuclideanSpace ℝ (Fin α) → EuclideanSpace ℝ (Fin γ)}
    {ξUp : Fin M → EuclideanSpace ℝ (Fin γ) → EuclideanSpace ℝ (Fin α)}
    (P : Fin K → Measure (EuclideanSpace ℝ (Fin α) × EuclideanSpace ℝ (Fin β)))
    [∀ k, IsProbabilityMeasure (P k)]
    (hσ : LipschitzWith Cσ σ)
    (hψ : ∀ m, LipschitzWith (Cm m) (ψ m))
    (hξ : ∀ m, LipschitzWith (CmUp m) (ξUp m)) :
    ENNReal.ofReal (sinkhornAlignmentLoss hK L ε σ ψ ξUp P) ≤
      ENNReal.ofReal (stackAlignmentBoundConst L Cσ Cm CmUp) *
        (distinctDomainPairs K).sup' (distinctDomainPairs_nonempty hK) fun p ↦
          entropicTransportCost quadTransportCost ε (P p.1).fst (P p.2).fst := by
  by_cases htop :
      (∀ p ∈ distinctDomainPairs K,
        entropicTransportCost quadTransportCost ε (P p.1).fst (P p.2).fst ≠ ∞)
  · have hreal := sinkhornAlignmentLoss_le_max_quadEntropicWasserstein hK L ε P hσ hψ hξ htop
    have hsup_ne_top :
        ((distinctDomainPairs K).sup' (distinctDomainPairs_nonempty hK) fun p ↦
          entropicTransportCost quadTransportCost ε (P p.1).fst (P p.2).fst) ≠ ∞ := by
      intro hEq
      obtain ⟨p, hp, hpEq⟩ := Finset.exists_mem_eq_sup' (distinctDomainPairs_nonempty hK)
        (fun p ↦ entropicTransportCost quadTransportCost ε (P p.1).fst (P p.2).fst)
      exact htop p hp (hpEq.symm.trans hEq)
    have hsup_le :
        ((distinctDomainPairs K).sup' (distinctDomainPairs_nonempty hK) fun p ↦
          quadEntropicWasserstein ε (P p.1).fst (P p.2).fst) ≤
          ((distinctDomainPairs K).sup' (distinctDomainPairs_nonempty hK) fun p ↦
            entropicTransportCost quadTransportCost ε (P p.1).fst (P p.2).fst).toReal := by
      rw [Finset.sup'_le_iff]
      intro p hp
      rw [quadEntropicWasserstein_def]
      exact ENNReal.toReal_mono hsup_ne_top
        (Finset.le_sup' (f := fun q : Fin K × Fin K ↦
          entropicTransportCost quadTransportCost ε (P q.1).fst (P q.2).fst) hp)
    have hC_nonneg : 0 ≤ stackAlignmentBoundConst L Cσ Cm CmUp :=
      (Nat.cast_nonneg M).trans (natCast_le_stackAlignmentBoundConst L Cσ Cm CmUp)
    refine (ENNReal.ofReal_le_ofReal
      (hreal.trans (mul_le_mul_of_nonneg_left hsup_le hC_nonneg))).trans ?_
    rw [ENNReal.ofReal_mul hC_nonneg, ENNReal.ofReal_toReal hsup_ne_top]
  · push Not at htop
    obtain ⟨p, hp, hpTop⟩ := htop
    have hsup_top :
        ((distinctDomainPairs K).sup' (distinctDomainPairs_nonempty hK) fun q ↦
          entropicTransportCost quadTransportCost ε (P q.1).fst (P q.2).fst) = ∞ :=
      top_le_iff.mp (hpTop ▸ Finset.le_sup' (f := fun q : Fin K × Fin K ↦
        entropicTransportCost quadTransportCost ε (P q.1).fst (P q.2).fst) hp)
    rcases Nat.eq_zero_or_pos M with rfl | hM
    · simp [sinkhornAlignmentLoss_def]
    · have hC_pos : 0 < ENNReal.ofReal (stackAlignmentBoundConst L Cσ Cm CmUp) := by
        rw [ENNReal.ofReal_pos]
        have hMpos : (0 : ℝ) < M := Nat.cast_pos.mpr hM
        exact hMpos.trans_le (natCast_le_stackAlignmentBoundConst L Cσ Cm CmUp)
      rw [hsup_top, ENNReal.mul_top hC_pos.ne']
      exact le_top

/-- **Stack-wise Sinkhorn alignment bound under finite second marginal moments**: whenever each
source input marginal `ℙ^k_𝒳` has finite second moment (`MemLp id 2 (P k).fst`), pairwise input
entropic transport costs are finite and `sinkhornAlignmentLoss` is bounded by
`stackAlignmentBoundConst * max_{i ≠ j} 𝒲_{ε,𝒳}(ℙ^i_𝒳, ℙ^j_𝒳)` for all `ε ≥ 0`. -/
theorem sinkhornAlignmentLoss_le_of_memLp_two {α β γ M K : ℕ}
    {Ztilde : Set (EuclideanSpace ℝ (Fin γ))} (hK : 2 ≤ K) (L : ℕ) (ε : ℝ≥0)
    {Cσ : ℝ≥0} {Cm CmUp : Fin M → ℝ≥0}
    {σ : EuclideanSpace ℝ (Fin γ) → Ztilde}
    {ψ : Fin M → EuclideanSpace ℝ (Fin α) → EuclideanSpace ℝ (Fin γ)}
    {ξUp : Fin M → EuclideanSpace ℝ (Fin γ) → EuclideanSpace ℝ (Fin α)}
    (P : Fin K → Measure (EuclideanSpace ℝ (Fin α) × EuclideanSpace ℝ (Fin β)))
    [∀ k, IsProbabilityMeasure (P k)]
    (hσ : LipschitzWith Cσ σ)
    (hψ : ∀ m, LipschitzWith (Cm m) (ψ m))
    (hξ : ∀ m, LipschitzWith (CmUp m) (ξUp m))
    (hmom : ∀ k : Fin K, MemLp id 2 (P k).fst) :
    sinkhornAlignmentLoss hK L ε σ ψ ξUp P ≤
      stackAlignmentBoundConst L Cσ Cm CmUp *
        (distinctDomainPairs K).sup' (distinctDomainPairs_nonempty hK) fun p ↦
          quadEntropicWasserstein ε (P p.1).fst (P p.2).fst :=
  sinkhornAlignmentLoss_le_max_quadEntropicWasserstein hK L ε P hσ hψ hξ fun p _ ↦
    entropicTransportCost_quadTransportCost_ne_top (hmom p.1) (hmom p.2) ε

/-- Specialization of the stack-wise Sinkhorn alignment bound to `softmax`-normalized (`2 ≤ γ`)
multilayer ReLU `NeuralNetwork.ANNChain` N-BEATS networks with linear basis-expansion backcast
operators. -/
theorem sinkhornAlignmentLoss_softmax_le {α β γ M K : ℕ} {dBasisUp : Fin M → ℕ}
    (hK : 2 ≤ K) (L : ℕ) (ε : ℝ≥0) (hγ : 2 ≤ γ)
    (net : Fin M → NeuralNetwork.ANNChain α γ)
    (VUp : ∀ n : Fin M, Matrix (Fin α) (Fin (dBasisUp n)) ℝ)
    (WUp : ∀ n : Fin M, Matrix (Fin (dBasisUp n)) (Fin γ) ℝ)
    (P : Fin K → Measure (EuclideanSpace ℝ (Fin α) × EuclideanSpace ℝ (Fin β)))
    [∀ k, IsProbabilityMeasure (P k)]
    (hmom : ∀ k : Fin K, MemLp id 2 (P k).fst) :
    sinkhornAlignmentLoss hK L ε (softmaxNormalizer hγ)
        (fun n ↦ annChainReluEval (net n)) (fun n ↦ basisLinearOp (VUp n) (WUp n)) P ≤
      stackAlignmentBoundConst L 1 (fun n ↦ annChainLipBound (net n))
          (fun n ↦ matrixEuclideanOpNorm (VUp n * WUp n)) *
        (distinctDomainPairs K).sup' (distinctDomainPairs_nonempty hK) fun p ↦
          quadEntropicWasserstein ε (P p.1).fst (P p.2).fst :=
  sinkhornAlignmentLoss_le_of_memLp_two hK L ε P (lipschitzWith_softmaxNormalizer hγ)
    (fun n ↦ lipschitzWith_annChainReluEval (net n))
    (fun n ↦ lipschitzWith_basisLinearOp (VUp n) (WUp n)) hmom

/-- Specialization of the stack-wise Sinkhorn alignment bound to `tanh`-normalized multilayer ReLU
`NeuralNetwork.ANNChain` N-BEATS networks with linear basis-expansion backcast operators. -/
theorem sinkhornAlignmentLoss_tanh_le {α β γ M K : ℕ} {dBasisUp : Fin M → ℕ}
    (hK : 2 ≤ K) (L : ℕ) (ε : ℝ≥0)
    (net : Fin M → NeuralNetwork.ANNChain α γ)
    (VUp : ∀ n : Fin M, Matrix (Fin α) (Fin (dBasisUp n)) ℝ)
    (WUp : ∀ n : Fin M, Matrix (Fin (dBasisUp n)) (Fin γ) ℝ)
    (P : Fin K → Measure (EuclideanSpace ℝ (Fin α) × EuclideanSpace ℝ (Fin β)))
    [∀ k, IsProbabilityMeasure (P k)]
    (hmom : ∀ k : Fin K, MemLp id 2 (P k).fst) :
    sinkhornAlignmentLoss hK L ε tanhNormalizer
        (fun n ↦ annChainReluEval (net n)) (fun n ↦ basisLinearOp (VUp n) (WUp n)) P ≤
      stackAlignmentBoundConst L 1 (fun n ↦ annChainLipBound (net n))
          (fun n ↦ matrixEuclideanOpNorm (VUp n * WUp n)) *
        (distinctDomainPairs K).sup' (distinctDomainPairs_nonempty hK) fun p ↦
          quadEntropicWasserstein ε (P p.1).fst (P p.2).fst :=
  sinkhornAlignmentLoss_le_of_memLp_two hK L ε P lipschitzWith_tanhNormalizer
    (fun n ↦ lipschitzWith_annChainReluEval (net n))
    (fun n ↦ lipschitzWith_basisLinearOp (VUp n) (WUp n)) hmom

/-- Stack-wise Sinkhorn alignment bound for `parameterizedSinkhornAlignmentLoss` with
`softmax`-normalized (`2 ≤ γ`) multilayer ReLU `NeuralNetwork.ANNChain` feature extractors. -/
theorem parameterizedSinkhornAlignmentLoss_softmax_le {α β γ M K : ℕ} {γUp : Fin M → ℕ}
    (hK : 2 ≤ K) (L : ℕ) (ε : ℝ≥0) (hγ : 2 ≤ γ)
    (net : Fin M → NeuralNetwork.ANNChain α γ)
    (VUp : ∀ m : Fin M, Matrix (Fin α) (Fin (γUp m)) ℝ)
    (WUp : ∀ m : Fin M, Matrix (Fin (γUp m)) (Fin γ) ℝ)
    (P : Fin K → Measure (EuclideanSpace ℝ (Fin α) × EuclideanSpace ℝ (Fin β)))
    [∀ k, IsProbabilityMeasure (P k)]
    (hmom : ∀ k : Fin K, MemLp id 2 (P k).fst) :
    parameterizedSinkhornAlignmentLoss hK L ε (softmaxNormalizer hγ) net VUp WUp P ≤
      stackAlignmentBoundConst L 1 (fun m ↦ annChainLipBound (net m))
          (fun m ↦ matrixEuclideanOpNorm (VUp m * WUp m)) *
        (distinctDomainPairs K).sup' (distinctDomainPairs_nonempty hK) fun p ↦
          quadEntropicWasserstein ε (P p.1).fst (P p.2).fst := by
  rw [parameterizedSinkhornAlignmentLoss_def]
  exact sinkhornAlignmentLoss_softmax_le hK L ε hγ net VUp WUp P hmom

/-- Stack-wise Sinkhorn alignment bound for `parameterizedSinkhornAlignmentLoss` with
`tanh`-normalized multilayer ReLU `NeuralNetwork.ANNChain` feature extractors. -/
theorem parameterizedSinkhornAlignmentLoss_tanh_le {α β γ M K : ℕ} {γUp : Fin M → ℕ}
    (hK : 2 ≤ K) (L : ℕ) (ε : ℝ≥0)
    (net : Fin M → NeuralNetwork.ANNChain α γ)
    (VUp : ∀ m : Fin M, Matrix (Fin α) (Fin (γUp m)) ℝ)
    (WUp : ∀ m : Fin M, Matrix (Fin (γUp m)) (Fin γ) ℝ)
    (P : Fin K → Measure (EuclideanSpace ℝ (Fin α) × EuclideanSpace ℝ (Fin β)))
    [∀ k, IsProbabilityMeasure (P k)]
    (hmom : ∀ k : Fin K, MemLp id 2 (P k).fst) :
    parameterizedSinkhornAlignmentLoss hK L ε tanhNormalizer net VUp WUp P ≤
      stackAlignmentBoundConst L 1 (fun m ↦ annChainLipBound (net m))
          (fun m ↦ matrixEuclideanOpNorm (VUp m * WUp m)) *
        (distinctDomainPairs K).sup' (distinctDomainPairs_nonempty hK) fun p ↦
          quadEntropicWasserstein ε (P p.1).fst (P p.2).fst := by
  rw [parameterizedSinkhornAlignmentLoss_def]
  exact sinkhornAlignmentLoss_tanh_le hK L ε net VUp WUp P hmom

end Papers.arxiv_2305_15196
