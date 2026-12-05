module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yvann Gaudillot--Estrada, Walter D van
   Suijlekom, "Convergence of Spectral Truncations for Compact Metric Groups", arXiv:2310.14733,
   https://arxiv.org/abs/2310.14733, DOI: https://doi.org/10.1093/imrn/rnaf197. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2310_14733.LipschitzAlgebra
public import Papers.arxiv_2310_14733.QuantumMetric
public import Papers.arxiv_2310_14733.TranslationAction
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Space

import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Classical Lipschitz Quantum Metric Spaces and Compact-Group Spectral Truncations

This module formalizes under standard Lean axioms the classical Lipschitz quantum metric space on
a compact metric space together with its Kantorovich–Rubinstein metric state-space identification,
the multiplication embedding and translation actions on the Lipschitz algebra of a compact
bi-invariant metric group, and the finite-dimensional Peter–Weyl spectral truncations
$(\mathcal{A}_\Lambda, L_\Lambda)$ for Gaudillot–Estrada and van Suijlekom (`arXiv:2310.14733`,
Section 2.2 Example 5, Section 3, and Section 3.1).

On any compact metric space $X$, we prove that the optimal Lipschitz constant seminorm
`lipSeminorm X` satisfies Rieffel's Lip-norm axioms (`isLipNorm_lipSeminorm`), equipping
`LipschitzAlgebra X` with its canonical `QuantumMetricSpace` instance
(`instQuantumMetricSpaceLipschitzAlgebra`). When $X$ is endowed with its Borel measurable
structure, we combine the Riesz–Markov–Kakutani state bijection and Kantorovich–Rubinstein duality
to construct the isometric equivalence
`lipschitzStateSpaceIsometryEquiv : StateSpace (LipschitzAlgebra X) ≃ᵢ TauCeti.WassersteinSpace 1 X`
between the Monge–Kantorovich state space and the $1$-Wasserstein space of Borel probability
measures.

For a compact group $G$ equipped with a bi-invariant metric, we construct the isometric
order-reflecting multiplication embedding
`lipschitzMulHom : OrderUnitHom (LipschitzAlgebra G) (BoundedSelfAdjoint (L2Group G))`, the left and
right translation quantum metric automorphisms `lipschitzLeftTranslate` and
`lipschitzRightTranslate`, their equivariance with the regular unitary conjugation actions
`leftConj` and `rightConj`, and the operator-norm characterization of `lipSeminorm G` via
`leftOpLipENorm`, `rightOpLipENorm`, and `biOpLipENorm`.

Finally, for every finite subset $\Lambda$ of the unitary dual of $G$, we construct the finite-
dimensional spectral truncation order-unit space `TruncatedAlgebra G Λ` realized as the compressed
image $\mathcal{A}_\Lambda = P_\Lambda \mathcal{A}(G) P_\Lambda$ inside
`BoundedSelfAdjoint (peterWeylSubspace G Λ)`, equip it with its induced translation actions
`truncLeftAction`, `truncRightAction`, nested restriction morphisms `truncTransitionHom`, and
restricted bi-invariant operator Lip-seminorm `truncatedLipSeminorm G Λ`, prove via Haar operator
averaging that `truncatedLipSeminorm G Λ` is a Lip-norm (`isLipNorm_truncatedLipSeminorm`), and
package the compression, translation, and nested transition maps as morphisms of quantum metric
spaces.

## Main declarations

* `Papers.arxiv_2310_14733.isLipNorm_lipSeminorm`,
  `Papers.arxiv_2310_14733.instQuantumMetricSpaceLipschitzAlgebra`: the classical Lipschitz
  quantum metric space structure on `LipschitzAlgebra X` for a compact metric space `X`.
* `Papers.arxiv_2310_14733.lipschitzStateSpaceIsometryEquiv`: isometric equivalence between
  `StateSpace (LipschitzAlgebra X)` and `TauCeti.WassersteinSpace 1 X`.
* `Papers.arxiv_2310_14733.lipschitzMulHom`,
  `Papers.arxiv_2310_14733.lipschitzLeftTranslate`,
  `Papers.arxiv_2310_14733.lipschitzRightTranslate`,
  `Papers.arxiv_2310_14733.ofReal_lipSeminorm_eq_leftOpLipENorm`,
  `Papers.arxiv_2310_14733.ofReal_lipSeminorm_eq_rightOpLipENorm`,
  `Papers.arxiv_2310_14733.ofReal_lipSeminorm_eq_biOpLipENorm`: isometric order-reflecting
  multiplication embedding into `BoundedSelfAdjoint (L2Group G)`, left/right translation actions on
  `LipschitzAlgebra G`, equivariance with `leftConj` and `rightConj`, and equality of the classical
  and operator Lip-seminorms.
* `Papers.arxiv_2310_14733.TruncatedAlgebra`,
  `Papers.arxiv_2310_14733.instOrderUnitSpaceTruncatedAlgebra`,
  `Papers.arxiv_2310_14733.toOpOrderUnitHom`,
  `Papers.arxiv_2310_14733.truncCompressionHom`,
  `Papers.arxiv_2310_14733.truncLeftAction`,
  `Papers.arxiv_2310_14733.truncRightAction`,
  `Papers.arxiv_2310_14733.truncTransitionHom`: finite-dimensional Peter–Weyl spectral truncation
  order-unit spaces $\mathcal{A}_\Lambda = P_\Lambda \mathcal{A}(G) P_\Lambda$ and their canonical
  order-unit morphisms.
* `Papers.arxiv_2310_14733.truncatedLipSeminorm`,
  `Papers.arxiv_2310_14733.isLipNorm_truncatedLipSeminorm`,
  `Papers.arxiv_2310_14733.instQuantumMetricSpaceTruncatedAlgebra`,
  `Papers.arxiv_2310_14733.truncCompressionQuantumMetricHom`,
  `Papers.arxiv_2310_14733.truncLeftQuantumMetricHom`,
  `Papers.arxiv_2310_14733.truncRightQuantumMetricHom`,
  `Papers.arxiv_2310_14733.truncTransitionQuantumMetricHom`: the restricted operator Lip-norm
  $L_\Lambda$ on $\mathcal{A}_\Lambda$, its `QuantumMetricSpace` instance, and the compression,
  translation, and nested transition quantum metric morphisms.

## Source correspondence

* Section 2.2, Example 5 (`main.tex`, lines 150–156): `isLipNorm_lipSeminorm`,
  `instQuantumMetricSpaceLipschitzAlgebra`, `lipschitzStateSpaceIsometryEquiv`.
* Section 3, multiplication embedding, Equation `(2)` (`eq:G-action-A`), and Equation `(3)`
  (`otherlipnorm`) (`main.tex`, lines 212–237): `lipschitzMulHom`, `norm_lipschitzMulHom`,
  `lipschitzMulHom_le_iff`, `lipschitzLeftTranslate`, `lipschitzRightTranslate`,
  `leftConj_lipschitzMulHom`, `rightConj_lipschitzMulHom`, `ofReal_lipSeminorm_eq_leftOpLipENorm`,
  `ofReal_lipSeminorm_eq_rightOpLipENorm`, `ofReal_lipSeminorm_eq_biOpLipENorm`.
* Section 3.1, spectral truncations $\mathcal{A}_\Lambda$, $L_\Lambda$, and Proposition 9
  (`lipnorm`) (`main.tex`, lines 240–268), plus nested restriction used in Section 4 Remark 13
  (`main.tex`, lines 288–290): `TruncatedAlgebra`, `instOrderUnitSpaceTruncatedAlgebra`,
  `instFiniteDimensionalTruncatedAlgebra`, `nontrivial_truncatedAlgebra_of_nonempty`,
  `subsingleton_truncatedAlgebra_empty`, `toOpOrderUnitHom`, `truncCompressionHom`,
  `truncLeftAction`, `truncRightAction`, `truncTransitionHom`, `truncatedLipSeminorm`,
  `isLipNorm_truncatedLipSeminorm`, `instQuantumMetricSpaceTruncatedAlgebra`,
  `truncCompressionQuantumMetricHom`, `truncLeftQuantumMetricHom`, `truncRightQuantumMetricHom`,
  `truncTransitionQuantumMetricHom`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal

namespace Papers.arxiv_2310_14733

/-! ### Classical Lipschitz quantum metric space and Kantorovich–Rubinstein isometry -/

section ClassicalLipschitzQuantumMetric

/-- On any compact metric space `X`, the optimal Lipschitz constant seminorm `lipSeminorm X` is a
Lip-norm on `LipschitzAlgebra X`. -/
theorem isLipNorm_lipSeminorm (X : Type*) [MetricSpace X] [CompactSpace X] :
    IsLipNorm (lipSeminorm X) := by
  rw [isLipNorm_iff_totallyBounded]
  refine ⟨lipSeminorm_eq_zero_iff, ?_, ?_⟩
  · by_cases hX : Nonempty X
    · refine ⟨2 * Metric.diam (Set.univ : Set X),
        mul_nonneg zero_le_two Metric.diam_nonneg, fun σ τ ↦ ?_⟩
      exact stateEDist_le_two_mul_of_quotient_bound
        (fun f hf ↦ exists_scalar_norm_sub_le_diam (mem_lipClosedUnitBall.mp hf)) σ τ
    · have : IsEmpty X := not_nonempty_iff.mp hX
      exact ⟨0, le_rfl, fun σ ↦ isEmptyElim σ⟩
  · rw [lipNormUnitBall_def]
    exact totallyBounded_lipSeminorm_unitBall

/-- Canonical `QuantumMetricSpace` structure on `LipschitzAlgebra X` for a compact metric space `X`,
with distinguished Lip-norm `lipSeminorm X`. -/
instance instQuantumMetricSpaceLipschitzAlgebra (X : Type*) [MetricSpace X] [CompactSpace X] :
    QuantumMetricSpace (LipschitzAlgebra X) where
  lipNorm := lipSeminorm X
  isLipNorm_lipNorm := by exact isLipNorm_lipSeminorm X

/-- The Lip-norm of `LipschitzAlgebra X` is `lipSeminorm X`. -/
@[simp]
theorem lipNorm_lipschitzAlgebra (X : Type*) [MetricSpace X] [CompactSpace X] :
    (QuantumMetricSpace.lipNorm : Seminorm ℝ (LipschitzAlgebra X)) = lipSeminorm X := by
  rfl

/-- Every Borel probability measure on a compact metric space `X` has finite `p`-moment for all
`p : ℝ≥0∞`. -/
theorem hasFiniteMoment_probabilityMeasure {X : Type*} [MetricSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X] (p : ℝ≥0∞) (μ : MeasureTheory.ProbabilityMeasure X) :
    TauCeti.HasFiniteMoment p (μ : Measure X) := by
  have : Nonempty X := nonempty_of_isProbabilityMeasure (μ : Measure X)
  exact TauCeti.hasFiniteMoment_of_boundedSpace (μ : Measure X)

private theorem isometry_measureStateSpaceMap (X : Type*) [MetricSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X] :
    Isometry (fun μ : TauCeti.WassersteinSpace 1 X ↦
      (⟨measureState (μ : MeasureTheory.ProbabilityMeasure X)⟩ :
        StateSpace (LipschitzAlgebra X))) := by
  intro μ ν
  rw [StateSpace.edist_eq_stateEDist, stateEDist_def, lipNorm_lipschitzAlgebra,
    lipClosedUnitBall_def, ← wassersteinEDist_one_eq_iSup_lipSeminorm,
    TauCeti.WassersteinSpace.edist_def]

/-- **Kantorovich–Rubinstein isometric equivalence**: for any compact metric space `X` equipped with
its Borel σ-algebra, the metric state space `StateSpace (LipschitzAlgebra X)` is isometrically
equivalent to the `1`-Wasserstein space `TauCeti.WassersteinSpace 1 X` of Borel probability measures
on `X`. -/
def lipschitzStateSpaceIsometryEquiv (X : Type*) [MetricSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X] :
    StateSpace (LipschitzAlgebra X) ≃ᵢ TauCeti.WassersteinSpace 1 X :=
  (IsometryEquiv.mk
    { toFun := fun μ ↦ ⟨measureState (μ : MeasureTheory.ProbabilityMeasure X)⟩
      invFun := fun σ ↦ TauCeti.WassersteinSpace.mk (measureStateHomeomorph.symm σ.toState)
        (hasFiniteMoment_probabilityMeasure 1 _)
      left_inv := by
        intro μ
        apply TauCeti.WassersteinSpace.ext
        dsimp only
        rw [TauCeti.WassersteinSpace.coe_mk, ← measureStateHomeomorph_apply]
        exact measureStateHomeomorph.symm_apply_apply (μ : MeasureTheory.ProbabilityMeasure X)
      right_inv := by
        intro σ
        ext f
        dsimp only
        rw [TauCeti.WassersteinSpace.coe_mk, ← measureStateHomeomorph_apply,
          measureStateHomeomorph.apply_symm_apply] }
    (isometry_measureStateSpaceMap X)).symm

/-- Underlying Borel probability measure of `lipschitzStateSpaceIsometryEquiv X σ`. -/
@[simp, grind =]
theorem coe_lipschitzStateSpaceIsometryEquiv {X : Type*} [MetricSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X] (σ : StateSpace (LipschitzAlgebra X)) :
    (lipschitzStateSpaceIsometryEquiv X σ : MeasureTheory.ProbabilityMeasure X) =
      measureStateHomeomorph.symm σ.toState := by
  exact TauCeti.WassersteinSpace.coe_mk _ _

/-- Inverse of `lipschitzStateSpaceIsometryEquiv X`, sending a `1`-Wasserstein probability measure
`μ` to its integration state `⟨measureState μ⟩` in `StateSpace (LipschitzAlgebra X)`. -/
@[simp, grind =]
theorem lipschitzStateSpaceIsometryEquiv_symm_apply {X : Type*} [MetricSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X] (μ : TauCeti.WassersteinSpace 1 X) :
    (lipschitzStateSpaceIsometryEquiv X).symm μ =
      ⟨measureState (μ : MeasureTheory.ProbabilityMeasure X)⟩ := by
  rfl

/-- Evaluating `(lipschitzStateSpaceIsometryEquiv X).symm μ` at `f : LipschitzAlgebra X` integrates
`f` against `μ`. -/
theorem lipschitzStateSpaceIsometryEquiv_symm_apply_eval {X : Type*} [MetricSpace X]
    [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
    (μ : TauCeti.WassersteinSpace 1 X) (f : LipschitzAlgebra X) :
    (lipschitzStateSpaceIsometryEquiv X).symm μ f =
      ∫ x : X, f x ∂((μ : MeasureTheory.ProbabilityMeasure X) : Measure X) := by
  simp

end ClassicalLipschitzQuantumMetric

/-! ### Translation actions, multiplication embedding, and operator Lip-norm identity -/

section GroupTranslationOnLipschitzAlgebra

variable (G : Type*) [Group G] [MetricSpace G] [IsBiInvariantMetric G] [CompactSpace G]

private theorem exists_lipschitzWith_comp_mulLeft_inv (g : G) (f : LipschitzAlgebra G) :
    ∃ K : ℝ≥0, LipschitzWith K (f.toContinuousMap.comp (ContinuousMap.mulLeft g⁻¹)) := by
  obtain ⟨K, hK⟩ := f.exists_lipschitzWith
  refine ⟨K, LipschitzWith.of_dist_le_mul fun x y ↦ ?_⟩
  change dist (f.toContinuousMap (g⁻¹ * x)) (f.toContinuousMap (g⁻¹ * y)) ≤ K * dist x y
  rw [← IsBiInvariantMetric.dist_mul_left g⁻¹ x y]
  exact hK.dist_le_mul (g⁻¹ * x) (g⁻¹ * y)

private theorem exists_lipschitzWith_comp_mulRight (g : G) (f : LipschitzAlgebra G) :
    ∃ K : ℝ≥0, LipschitzWith K (f.toContinuousMap.comp (ContinuousMap.mulRight g)) := by
  obtain ⟨K, hK⟩ := f.exists_lipschitzWith
  refine ⟨K, LipschitzWith.of_dist_le_mul fun x y ↦ ?_⟩
  change dist (f.toContinuousMap (x * g)) (f.toContinuousMap (y * g)) ≤ K * dist x y
  rw [← IsBiInvariantMetric.dist_mul_right g x y]
  exact hK.dist_le_mul (x * g) (y * g)

private def lipschitzLeftTranslateOrderUnitHom (g : G) :
    OrderUnitHom (LipschitzAlgebra G) (LipschitzAlgebra G) :=
  OrderUnitHom.ofMapNonneg
    { toFun f := ⟨f.toContinuousMap.comp (ContinuousMap.mulLeft g⁻¹),
        exists_lipschitzWith_comp_mulLeft_inv G g f⟩
      map_add' _ _ := by exact LipschitzAlgebra.ext rfl
      map_smul' _ _ := by exact LipschitzAlgebra.ext rfl }
    (by exact LipschitzAlgebra.ext rfl)
    (by intro f hf x; exact hf (g⁻¹ * x))

private def lipschitzRightTranslateOrderUnitHom (g : G) :
    OrderUnitHom (LipschitzAlgebra G) (LipschitzAlgebra G) :=
  OrderUnitHom.ofMapNonneg
    { toFun f := ⟨f.toContinuousMap.comp (ContinuousMap.mulRight g),
        exists_lipschitzWith_comp_mulRight G g f⟩
      map_add' _ _ := by exact LipschitzAlgebra.ext rfl
      map_smul' _ _ := by exact LipschitzAlgebra.ext rfl }
    (by exact LipschitzAlgebra.ext rfl)
    (by intro f hf x; exact hf (x * g))

private theorem lipSeminorm_leftTranslate_le (g : G) (f : LipschitzAlgebra G) :
    lipSeminorm G (lipschitzLeftTranslateOrderUnitHom G g f) ≤ lipSeminorm G f := by
  refine (lipSeminorm_le_iff (lipSeminorm_nonneg f)).mpr fun x y ↦ ?_
  change |f (g⁻¹ * x) - f (g⁻¹ * y)| ≤ lipSeminorm G f * dist x y
  rw [← IsBiInvariantMetric.dist_mul_left g⁻¹ x y]
  exact abs_sub_apply_le_lipSeminorm_mul f (g⁻¹ * x) (g⁻¹ * y)

private theorem lipSeminorm_rightTranslate_le (g : G) (f : LipschitzAlgebra G) :
    lipSeminorm G (lipschitzRightTranslateOrderUnitHom G g f) ≤ lipSeminorm G f := by
  refine (lipSeminorm_le_iff (lipSeminorm_nonneg f)).mpr fun x y ↦ ?_
  change |f (x * g) - f (y * g)| ≤ lipSeminorm G f * dist x y
  rw [← IsBiInvariantMetric.dist_mul_right g x y]
  exact abs_sub_apply_le_lipSeminorm_mul f (x * g) (y * g)

/-- Left translation `λ_g(f)(x) = f(g⁻¹ * x)` as an automorphism of the quantum metric space
`LipschitzAlgebra G`. -/
def lipschitzLeftTranslate (g : G) :
    QuantumMetricHom (LipschitzAlgebra G) (LipschitzAlgebra G) where
  toOrderUnitHom := lipschitzLeftTranslateOrderUnitHom G g
  map_lipNorm_le' f := by exact lipSeminorm_leftTranslate_le G g f

/-- Right translation `ρ_g(f)(x) = f(x * g)` as an automorphism of the quantum metric space
`LipschitzAlgebra G`. -/
def lipschitzRightTranslate (g : G) :
    QuantumMetricHom (LipschitzAlgebra G) (LipschitzAlgebra G) where
  toOrderUnitHom := lipschitzRightTranslateOrderUnitHom G g
  map_lipNorm_le' f := by exact lipSeminorm_rightTranslate_le G g f

variable {G}

private theorem lipschitzLeftTranslateOrderUnitHom_apply (g : G) (f : LipschitzAlgebra G) (x : G) :
    lipschitzLeftTranslateOrderUnitHom G g f x = f (g⁻¹ * x) :=
  rfl

private theorem lipschitzRightTranslateOrderUnitHom_apply (g : G) (f : LipschitzAlgebra G) (x : G) :
    lipschitzRightTranslateOrderUnitHom G g f x = f (x * g) :=
  rfl

/-- Pointwise evaluation of `lipschitzLeftTranslate G g f`. -/
@[simp, grind =]
theorem lipschitzLeftTranslate_apply (g : G) (f : LipschitzAlgebra G) (x : G) :
    lipschitzLeftTranslate G g f x = f (g⁻¹ * x) := by
  rw [lipschitzLeftTranslate, QuantumMetricHom.mk_apply, lipschitzLeftTranslateOrderUnitHom_apply]

/-- Pointwise evaluation of `lipschitzRightTranslate G g f`. -/
@[simp, grind =]
theorem lipschitzRightTranslate_apply (g : G) (f : LipschitzAlgebra G) (x : G) :
    lipschitzRightTranslate G g f x = f (x * g) := by
  rw [lipschitzRightTranslate, QuantumMetricHom.mk_apply, lipschitzRightTranslateOrderUnitHom_apply]

/-- Underlying continuous map of `lipschitzLeftTranslate G g f`. -/
@[simp]
theorem toContinuousMap_lipschitzLeftTranslate (g : G) (f : LipschitzAlgebra G) :
    (lipschitzLeftTranslate G g f).toContinuousMap =
      f.toContinuousMap.comp (ContinuousMap.mulLeft g⁻¹) := by
  ext x
  exact lipschitzLeftTranslate_apply g f x

/-- Underlying continuous map of `lipschitzRightTranslate G g f`. -/
@[simp]
theorem toContinuousMap_lipschitzRightTranslate (g : G) (f : LipschitzAlgebra G) :
    (lipschitzRightTranslate G g f).toContinuousMap =
      f.toContinuousMap.comp (ContinuousMap.mulRight g) := by
  ext x
  exact lipschitzRightTranslate_apply g f x

variable (G) in
/-- Identity action law `lipschitzLeftTranslate G 1 = id`. -/
@[simp]
theorem lipschitzLeftTranslate_one :
    lipschitzLeftTranslate G (1 : G) = QuantumMetricHom.id (LipschitzAlgebra G) := by
  ext f x
  simp

/-- Multiplicativity law `lipschitzLeftTranslate G (g * h) = ...` for left translation on
`LipschitzAlgebra G`. -/
theorem lipschitzLeftTranslate_mul (g h : G) :
    lipschitzLeftTranslate G (g * h) =
      (lipschitzLeftTranslate G g).comp (lipschitzLeftTranslate G h) := by
  ext f x
  simp [mul_assoc]

variable (G) in
/-- Identity action law `lipschitzRightTranslate G 1 = id`. -/
@[simp]
theorem lipschitzRightTranslate_one :
    lipschitzRightTranslate G (1 : G) = QuantumMetricHom.id (LipschitzAlgebra G) := by
  ext f x
  simp

/-- Multiplicativity law `lipschitzRightTranslate G (g * h) = ...` for right translation on
`LipschitzAlgebra G`. -/
theorem lipschitzRightTranslate_mul (g h : G) :
    lipschitzRightTranslate G (g * h) =
      (lipschitzRightTranslate G g).comp (lipschitzRightTranslate G h) := by
  ext f x
  simp [mul_assoc]

/-- Left and right translation actions commute on `LipschitzAlgebra G`. -/
theorem lipschitzLeftTranslate_comp_lipschitzRightTranslate (g h : G) :
    (lipschitzLeftTranslate G g).comp (lipschitzRightTranslate G h) =
      (lipschitzRightTranslate G h).comp (lipschitzLeftTranslate G g) := by
  ext f x
  simp [mul_assoc]

/-- Left translation preserves the supremum norm on `LipschitzAlgebra G`. -/
@[simp]
theorem norm_lipschitzLeftTranslate (g : G) (f : LipschitzAlgebra G) :
    ‖lipschitzLeftTranslate G g f‖ = ‖f‖ := by
  refine le_antisymm ((lipschitzLeftTranslate G g).norm_map_le f) ?_
  have hinv : lipschitzLeftTranslate G g⁻¹ (lipschitzLeftTranslate G g f) = f := by
    rw [← QuantumMetricHom.comp_apply, ← lipschitzLeftTranslate_mul, inv_mul_cancel,
      lipschitzLeftTranslate_one, QuantumMetricHom.id_apply]
  simpa [hinv] using (lipschitzLeftTranslate G g⁻¹).norm_map_le (lipschitzLeftTranslate G g f)

/-- Right translation preserves the supremum norm on `LipschitzAlgebra G`. -/
@[simp]
theorem norm_lipschitzRightTranslate (g : G) (f : LipschitzAlgebra G) :
    ‖lipschitzRightTranslate G g f‖ = ‖f‖ := by
  refine le_antisymm ((lipschitzRightTranslate G g).norm_map_le f) ?_
  have hinv : lipschitzRightTranslate G g⁻¹ (lipschitzRightTranslate G g f) = f := by
    rw [← QuantumMetricHom.comp_apply, ← lipschitzRightTranslate_mul, inv_mul_cancel,
      lipschitzRightTranslate_one, QuantumMetricHom.id_apply]
  simpa [hinv] using (lipschitzRightTranslate G g⁻¹).norm_map_le (lipschitzRightTranslate G g f)

/-- Left translation preserves `lipSeminorm G` on `LipschitzAlgebra G`. -/
@[simp]
theorem lipSeminorm_lipschitzLeftTranslate (g : G) (f : LipschitzAlgebra G) :
    lipSeminorm G (lipschitzLeftTranslate G g f) = lipSeminorm G f := by
  refine le_antisymm ((lipschitzLeftTranslate G g).map_lipNorm_le f) ?_
  have hinv : lipschitzLeftTranslate G g⁻¹ (lipschitzLeftTranslate G g f) = f := by
    rw [← QuantumMetricHom.comp_apply, ← lipschitzLeftTranslate_mul, inv_mul_cancel,
      lipschitzLeftTranslate_one, QuantumMetricHom.id_apply]
  have hle := (lipschitzLeftTranslate G g⁻¹).map_lipNorm_le (lipschitzLeftTranslate G g f)
  simpa [hinv] using hle

/-- Right translation preserves `lipSeminorm G` on `LipschitzAlgebra G`. -/
@[simp]
theorem lipSeminorm_lipschitzRightTranslate (g : G) (f : LipschitzAlgebra G) :
    lipSeminorm G (lipschitzRightTranslate G g f) = lipSeminorm G f := by
  refine le_antisymm ((lipschitzRightTranslate G g).map_lipNorm_le f) ?_
  have hinv : lipschitzRightTranslate G g⁻¹ (lipschitzRightTranslate G g f) = f := by
    rw [← QuantumMetricHom.comp_apply, ← lipschitzRightTranslate_mul, inv_mul_cancel,
      lipschitzRightTranslate_one, QuantumMetricHom.id_apply]
  have hle := (lipschitzRightTranslate G g⁻¹).map_lipNorm_le (lipschitzRightTranslate G g f)
  simpa [hinv] using hle

end GroupTranslationOnLipschitzAlgebra

section MultiplicationEmbedding

variable (G : Type*) [Group G] [MetricSpace G] [IsBiInvariantMetric G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]

/-- Unital order-reflecting isometric embedding of `LipschitzAlgebra G` into
`BoundedSelfAdjoint (L2Group G)` via pointwise multiplication on `L²(G)`. -/
def lipschitzMulHom : OrderUnitHom (LipschitzAlgebra G) (BoundedSelfAdjoint (L2Group G)) :=
  OrderUnitHom.ofMapNonneg
    { toFun f := mulSelfAdjoint f.toContinuousMap
      map_add' f g := by exact mulSelfAdjoint_add f.toContinuousMap g.toContinuousMap
      map_smul' r f := by exact mulSelfAdjoint_smul r f.toContinuousMap }
    (by exact mulSelfAdjoint_one)
    (by intro f hf; exact (nonneg_mulSelfAdjoint_iff f.toContinuousMap).mpr hf)

variable {G}

/-- Definitional formula for `lipschitzMulHom G f`. -/
theorem lipschitzMulHom_def (f : LipschitzAlgebra G) :
    lipschitzMulHom G f = mulSelfAdjoint f.toContinuousMap := by rfl

/-- Applying `lipschitzMulHom G` sends `f` to `mulSelfAdjoint f.toContinuousMap`. -/
@[simp, grind =]
theorem lipschitzMulHom_apply (f : LipschitzAlgebra G) :
    lipschitzMulHom G f = mulSelfAdjoint f.toContinuousMap := by rfl

/-- `lipschitzMulHom G` preserves the order-unit norm isometrically. -/
theorem norm_lipschitzMulHom (f : LipschitzAlgebra G) :
    ‖lipschitzMulHom G f‖ = ‖f‖ := by
  rw [lipschitzMulHom_apply, norm_mulSelfAdjoint, LipschitzAlgebra.norm_toContinuousMap]

variable (G) in
/-- `lipschitzMulHom G` is an isometry from `LipschitzAlgebra G` into
`BoundedSelfAdjoint (L2Group G)`. -/
theorem isometry_lipschitzMulHom : Isometry (lipschitzMulHom G) :=
  Isometry.of_dist_eq fun f g ↦ by
    rw [dist_eq_norm, dist_eq_norm, ← map_sub, norm_lipschitzMulHom]

variable (G) in
/-- `lipschitzMulHom G` is injective. -/
theorem lipschitzMulHom_injective : Function.Injective (lipschitzMulHom G) := by
  exact (isometry_lipschitzMulHom G).injective

/-- The Loewner order pulled back along `lipschitzMulHom G` coincides with the pointwise order on
`LipschitzAlgebra G`. -/
theorem lipschitzMulHom_le_iff {f g : LipschitzAlgebra G} :
    lipschitzMulHom G f ≤ lipschitzMulHom G g ↔ f ≤ g := by
  rw [lipschitzMulHom_apply, lipschitzMulHom_apply, mulSelfAdjoint_le_mulSelfAdjoint_iff]; rfl

/-- Intertwining of left regular conjugation `leftConj G g` on `BoundedSelfAdjoint (L2Group G)` with
left translation `lipschitzLeftTranslate G g` on `LipschitzAlgebra G`. -/
theorem leftConj_lipschitzMulHom (g : G) (f : LipschitzAlgebra G) :
    leftConj G g (lipschitzMulHom G f) = lipschitzMulHom G (lipschitzLeftTranslate G g f) := by
  rw [lipschitzMulHom_apply, leftConj_mulSelfAdjoint, lipschitzMulHom_apply,
    toContinuousMap_lipschitzLeftTranslate]

/-- Intertwining of right regular conjugation `rightConj G g` on `BoundedSelfAdjoint (L2Group G)`
with right translation `lipschitzRightTranslate G g` on `LipschitzAlgebra G`. -/
theorem rightConj_lipschitzMulHom (g : G) (f : LipschitzAlgebra G) :
    rightConj G g (lipschitzMulHom G f) = lipschitzMulHom G (lipschitzRightTranslate G g f) := by
  rw [lipschitzMulHom_apply, rightConj_mulSelfAdjoint, lipschitzMulHom_apply,
    toContinuousMap_lipschitzRightTranslate]

/-- Compositional equivariance `(leftConj G g).comp (lipschitzMulHom G) = ...`. -/
theorem leftConj_comp_lipschitzMulHom (g : G) :
    (leftConj G g).comp (lipschitzMulHom G) =
      (lipschitzMulHom G).comp (lipschitzLeftTranslate G g).toOrderUnitHom := by
  exact OrderUnitHom.ext (leftConj_lipschitzMulHom g)

/-- Compositional equivariance `(rightConj G g).comp (lipschitzMulHom G) = ...`. -/
theorem rightConj_comp_lipschitzMulHom (g : G) :
    (rightConj G g).comp (lipschitzMulHom G) =
      (lipschitzMulHom G).comp (lipschitzRightTranslate G g).toOrderUnitHom := by
  exact OrderUnitHom.ext (rightConj_lipschitzMulHom g)

/-- Equality between the classical Lipschitz seminorm `ENNReal.ofReal (lipSeminorm G f)` and the
left-regular operator Lipschitz seminorm `leftOpLipENorm G (lipschitzMulHom G f)`. -/
theorem ofReal_lipSeminorm_eq_leftOpLipENorm (f : LipschitzAlgebra G) :
    ENNReal.ofReal (lipSeminorm G f) = leftOpLipENorm G (lipschitzMulHom G f) := by
  rw [ofReal_lipSeminorm_eq_iSup, lipschitzMulHom_apply, leftOpLipENorm_mulSelfAdjoint]; rfl

/-- Equality between the classical Lipschitz seminorm `ENNReal.ofReal (lipSeminorm G f)` and the
right-regular operator Lipschitz seminorm `rightOpLipENorm G (lipschitzMulHom G f)`. -/
theorem ofReal_lipSeminorm_eq_rightOpLipENorm (f : LipschitzAlgebra G) :
    ENNReal.ofReal (lipSeminorm G f) = rightOpLipENorm G (lipschitzMulHom G f) := by
  rw [ofReal_lipSeminorm_eq_iSup, lipschitzMulHom_apply, rightOpLipENorm_mulSelfAdjoint]; rfl

/-- Equality between the classical Lipschitz seminorm `ENNReal.ofReal (lipSeminorm G f)` and the
combined bi-invariant operator Lipschitz seminorm `biOpLipENorm G (lipschitzMulHom G f)`. -/
theorem ofReal_lipSeminorm_eq_biOpLipENorm (f : LipschitzAlgebra G) :
    ENNReal.ofReal (lipSeminorm G f) = biOpLipENorm G (lipschitzMulHom G f) := by
  rw [ofReal_lipSeminorm_eq_iSup, lipschitzMulHom_apply, biOpLipENorm_mulSelfAdjoint]; rfl

/-- Real-valued form `(leftOpLipENorm G (lipschitzMulHom G f)).toReal = lipSeminorm G f`. -/
theorem toReal_leftOpLipENorm_lipschitzMulHom (f : LipschitzAlgebra G) :
    (leftOpLipENorm G (lipschitzMulHom G f)).toReal = lipSeminorm G f := by
  rw [← ofReal_lipSeminorm_eq_leftOpLipENorm, ENNReal.toReal_ofReal (lipSeminorm_nonneg f)]

/-- Real-valued form `(rightOpLipENorm G (lipschitzMulHom G f)).toReal = lipSeminorm G f`. -/
theorem toReal_rightOpLipENorm_lipschitzMulHom (f : LipschitzAlgebra G) :
    (rightOpLipENorm G (lipschitzMulHom G f)).toReal = lipSeminorm G f := by
  rw [← ofReal_lipSeminorm_eq_rightOpLipENorm, ENNReal.toReal_ofReal (lipSeminorm_nonneg f)]

/-- Real-valued form `(biOpLipENorm G (lipschitzMulHom G f)).toReal = lipSeminorm G f`. -/
theorem toReal_biOpLipENorm_lipschitzMulHom (f : LipschitzAlgebra G) :
    (biOpLipENorm G (lipschitzMulHom G f)).toReal = lipSeminorm G f := by
  rw [← ofReal_lipSeminorm_eq_biOpLipENorm, ENNReal.toReal_ofReal (lipSeminorm_nonneg f)]

end MultiplicationEmbedding

/-! ### Spectral truncation order-unit spaces `𝒜_Λ` and restricted Lip-norms `L_Λ` -/

/-- The finite-dimensional Peter–Weyl spectral truncation space `𝒜_Λ = P_Λ 𝒜(G) P_Λ` associated to
a finite subset `Λ` of the unitary dual of a compact bi-invariant metric group `G`, realized as the
image of `LipschitzAlgebra G` under `(tauCompression G Λ).comp (lipschitzMulHom G)` inside
`BoundedSelfAdjoint (peterWeylSubspace G Λ)`. -/
@[ext]
structure TruncatedAlgebra (G : Type*) [Group G] [MetricSpace G] [IsBiInvariantMetric G]
    [CompactSpace G] [MeasurableSpace G] [BorelSpace G] (Λ : Finset (UnitaryDual G)) where
  /-- The underlying compressed self-adjoint operator on `peterWeylSubspace G Λ`. -/
  toOp : BoundedSelfAdjoint (peterWeylSubspace G Λ)
  /-- Existence of a Lipschitz function `f : LipschitzAlgebra G` compressing to `toOp`. -/
  exists_lipschitz : ∃ f : LipschitzAlgebra G, tauCompression G Λ (lipschitzMulHom G f) = toOp

namespace TruncatedAlgebra

section StructureInstances

variable {G : Type*} [Group G] [MetricSpace G] [IsBiInvariantMetric G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G] {Λ : Finset (UnitaryDual G)}

/-- The forgetful map `toOp : TruncatedAlgebra G Λ → BoundedSelfAdjoint (peterWeylSubspace G Λ)`
is injective. -/
theorem toOp_injective : Function.Injective (TruncatedAlgebra.toOp (G := G) (Λ := Λ)) := by
  exact fun _ _ ↦ TruncatedAlgebra.ext

/-- Zero operator in `TruncatedAlgebra G Λ`. -/
instance instZero : Zero (TruncatedAlgebra G Λ) where
  zero := ⟨0, ⟨0, by simp⟩⟩

/-- Distinguished identity unit `1` in `TruncatedAlgebra G Λ`. -/
instance instOne : One (TruncatedAlgebra G Λ) where
  one := ⟨1, ⟨1, by
    have h := ((tauCompression G Λ).comp (lipschitzMulHom G)).map_orderUnit
    simpa using h⟩⟩

/-- Addition on `TruncatedAlgebra G Λ`. -/
instance instAdd : Add (TruncatedAlgebra G Λ) where
  add S T := ⟨S.toOp + T.toOp, by
    obtain ⟨f, hf⟩ := S.exists_lipschitz
    obtain ⟨g, hg⟩ := T.exists_lipschitz
    exact ⟨f + g, by rw [map_add, map_add, hf, hg]⟩⟩

/-- Negation on `TruncatedAlgebra G Λ`. -/
instance instNeg : Neg (TruncatedAlgebra G Λ) where
  neg T := ⟨-T.toOp, by
    obtain ⟨f, hf⟩ := T.exists_lipschitz
    exact ⟨-f, by rw [map_neg, map_neg, hf]⟩⟩

/-- Subtraction on `TruncatedAlgebra G Λ`. -/
instance instSub : Sub (TruncatedAlgebra G Λ) where
  sub S T := ⟨S.toOp - T.toOp, by
    obtain ⟨f, hf⟩ := S.exists_lipschitz
    obtain ⟨g, hg⟩ := T.exists_lipschitz
    exact ⟨f - g, by rw [map_sub, map_sub, hf, hg]⟩⟩

/-- Natural-number scalar multiplication on `TruncatedAlgebra G Λ`. -/
instance instNSMul : SMul ℕ (TruncatedAlgebra G Λ) where
  smul n T := ⟨n • T.toOp, by
    obtain ⟨f, hf⟩ := T.exists_lipschitz
    exact ⟨n • f, by rw [map_nsmul, map_nsmul, hf]⟩⟩

/-- Integer scalar multiplication on `TruncatedAlgebra G Λ`. -/
instance instZSMul : SMul ℤ (TruncatedAlgebra G Λ) where
  smul z T := ⟨z • T.toOp, by
    obtain ⟨f, hf⟩ := T.exists_lipschitz
    exact ⟨z • f, by rw [map_zsmul, map_zsmul, hf]⟩⟩

/-- Real scalar multiplication on `TruncatedAlgebra G Λ`. -/
instance instSMul : SMul ℝ (TruncatedAlgebra G Λ) where
  smul r T := ⟨r • T.toOp, by
    obtain ⟨f, hf⟩ := T.exists_lipschitz
    exact ⟨r • f, by rw [map_smul, map_smul, hf]⟩⟩

/-- Underlying operator of `0 : TruncatedAlgebra G Λ`. -/
@[simp, grind =]
theorem toOp_zero : (0 : TruncatedAlgebra G Λ).toOp = 0 := by rfl

/-- Underlying operator of `1 : TruncatedAlgebra G Λ`. -/
@[simp, grind =]
theorem toOp_one : (1 : TruncatedAlgebra G Λ).toOp = 1 := by rfl

/-- Underlying operator of a sum in `TruncatedAlgebra G Λ`. -/
@[simp, grind =]
theorem toOp_add (S T : TruncatedAlgebra G Λ) : (S + T).toOp = S.toOp + T.toOp := by rfl

/-- Underlying operator of a negation in `TruncatedAlgebra G Λ`. -/
@[simp, grind =]
theorem toOp_neg (T : TruncatedAlgebra G Λ) : (-T).toOp = -T.toOp := by rfl

/-- Underlying operator of a difference in `TruncatedAlgebra G Λ`. -/
@[simp, grind =]
theorem toOp_sub (S T : TruncatedAlgebra G Λ) : (S - T).toOp = S.toOp - T.toOp := by rfl

/-- Underlying operator of a real scalar multiple in `TruncatedAlgebra G Λ`. -/
@[simp, grind =]
theorem toOp_smul (r : ℝ) (T : TruncatedAlgebra G Λ) : (r • T).toOp = r • T.toOp := by rfl

/-- Additive commutative group structure on `TruncatedAlgebra G Λ`. -/
instance instAddCommGroup : AddCommGroup (TruncatedAlgebra G Λ) :=
  toOp_injective.addCommGroup toOp
    (by rfl) (by intro _ _; rfl) (by intro _; rfl) (by intro _ _; rfl)
    (by intro _ _; rfl) (by intro _ _; rfl)

/-- Operator norm and induced metric structure on `TruncatedAlgebra G Λ`, pulled back isometrically
from `BoundedSelfAdjoint (peterWeylSubspace G Λ)`. -/
instance instNormedAddCommGroup : NormedAddCommGroup (TruncatedAlgebra G Λ) where
  __ := MetricSpace.induced toOp toOp_injective inferInstance
  __ := instAddCommGroup
  norm T := ‖T.toOp‖
  dist_eq S T := by exact dist_eq_norm_neg_add S.toOp T.toOp

/-- Definitional formula `‖T‖ = ‖T.toOp‖` for the norm on `TruncatedAlgebra G Λ`. -/
theorem norm_def (T : TruncatedAlgebra G Λ) : ‖T‖ = ‖T.toOp‖ := by rfl

/-- The operator norm of `T.toOp` agrees with `‖T‖`. -/
@[simp]
theorem norm_toOp (T : TruncatedAlgebra G Λ) : ‖T.toOp‖ = ‖T‖ := by rfl

/-- Distance in `TruncatedAlgebra G Λ` agrees with operator distance in
`BoundedSelfAdjoint (peterWeylSubspace G Λ)`. -/
@[simp]
theorem dist_toOp (S T : TruncatedAlgebra G Λ) : dist S.toOp T.toOp = dist S T := by rfl

/-- The inclusion `toOp : TruncatedAlgebra G Λ → BoundedSelfAdjoint (peterWeylSubspace G Λ)` is an
isometry. -/
theorem isometry_toOp : Isometry (TruncatedAlgebra.toOp (G := G) (Λ := Λ)) :=
  Isometry.of_dist_eq fun _ _ ↦ by rfl

/-- Real normed vector space structure on `TruncatedAlgebra G Λ`. -/
instance instNormedSpace : NormedSpace ℝ (TruncatedAlgebra G Λ) where
  one_smul T := by exact TruncatedAlgebra.ext (one_smul ℝ T.toOp)
  mul_smul r s T := by exact TruncatedAlgebra.ext (mul_smul r s T.toOp)
  smul_zero r := by exact TruncatedAlgebra.ext (smul_zero r)
  smul_add r S T := by exact TruncatedAlgebra.ext (smul_add r S.toOp T.toOp)
  add_smul r s T := by exact TruncatedAlgebra.ext (add_smul r s T.toOp)
  zero_smul T := by exact TruncatedAlgebra.ext (zero_smul ℝ T.toOp)
  norm_smul_le r T := by exact norm_smul_le r T.toOp

/-- Loewner partial order on `TruncatedAlgebra G Λ` induced from
`BoundedSelfAdjoint (peterWeylSubspace G Λ)`. -/
instance instPartialOrder : PartialOrder (TruncatedAlgebra G Λ) :=
  PartialOrder.lift toOp (by exact toOp_injective)

/-- Definitional characterization of the Loewner order on `TruncatedAlgebra G Λ`. -/
theorem le_def {S T : TruncatedAlgebra G Λ} : S ≤ T ↔ S.toOp ≤ T.toOp := by rfl

/-- Characterization of `S ≤ T` in `TruncatedAlgebra G Λ` via `toOp`. -/
@[grind =]
theorem le_iff {S T : TruncatedAlgebra G Λ} : S ≤ T ↔ S.toOp ≤ T.toOp := by rfl

/-- Translation invariance of the Loewner partial order on `TruncatedAlgebra G Λ`. -/
instance instIsOrderedAddMonoid : IsOrderedAddMonoid (TruncatedAlgebra G Λ) where
  add_le_add_left S T hST U := by
    have h : S.toOp ≤ T.toOp := hST
    change S.toOp + U.toOp ≤ T.toOp + U.toOp
    exact add_le_add_left h U.toOp

/-- Monotonicity of nonnegative real scalar multiplication on `TruncatedAlgebra G Λ`. -/
instance instPosSMulMono : PosSMulMono ℝ (TruncatedAlgebra G Λ) where
  smul_le_smul_of_nonneg_left r hr S T hST := by
    have h : S.toOp ≤ T.toOp := hST
    change r • S.toOp ≤ r • T.toOp
    exact smul_le_smul_of_nonneg_left h hr

end StructureInstances

end TruncatedAlgebra

section TruncatedOrderUnitAndMorphisms

variable (G : Type*) [Group G] [MetricSpace G] [IsBiInvariantMetric G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]

/-- Canonical `OrderUnitSpace` structure on `TruncatedAlgebra G Λ` with distinguished order unit `1`
and operator norm inherited from `BoundedSelfAdjoint (peterWeylSubspace G Λ)`. -/
instance instOrderUnitSpaceTruncatedAlgebra (Λ : Finset (UnitaryDual G)) :
    OrderUnitSpace (TruncatedAlgebra G Λ) where
  orderUnit := 1
  orderUnit_nonneg := by
    change (0 : BoundedSelfAdjoint (peterWeylSubspace G Λ)) ≤ 1
    simpa using (OrderUnitSpace.orderUnit_nonneg :
      (0 : BoundedSelfAdjoint (peterWeylSubspace G Λ)) ≤ OrderUnitSpace.orderUnit)
  exists_le_smul T := by
    refine ⟨‖T‖, ?_⟩
    change T.toOp ≤ ‖T.toOp‖ • (1 : BoundedSelfAdjoint (peterWeylSubspace G Λ))
    simpa using le_norm_smul_orderUnit T.toOp
  archimedean T hT := by
    change T.toOp ≤ 0
    refine OrderUnitSpace.archimedean T.toOp fun r hr ↦ ?_
    have hrT : T.toOp ≤ r • (1 : BoundedSelfAdjoint (peterWeylSubspace G Λ)) := hT r hr
    simpa using hrT
  norm_eq_sInf T := by exact OrderUnitSpace.norm_eq_sInf T.toOp

/-- The distinguished order unit of `TruncatedAlgebra G Λ` is `1`. -/
@[simp]
theorem orderUnit_truncatedAlgebra (Λ : Finset (UnitaryDual G)) :
    (OrderUnitSpace.orderUnit : TruncatedAlgebra G Λ) = 1 := by rfl

/-- Every spectral truncation space `TruncatedAlgebra G Λ` is finite-dimensional over `ℝ`. -/
instance instFiniteDimensionalTruncatedAlgebra (Λ : Finset (UnitaryDual G)) :
    FiniteDimensional ℝ (TruncatedAlgebra G Λ) :=
  FiniteDimensional.of_injective
    { toFun := TruncatedAlgebra.toOp, map_add' := by intro _ _; rfl,
      map_smul' := by intro _ _; rfl }
    TruncatedAlgebra.toOp_injective

variable {G} in
/-- Whenever `Λ` is nonempty, `TruncatedAlgebra G Λ` is nontrivial. -/
theorem nontrivial_truncatedAlgebra_of_nonempty {Λ : Finset (UnitaryDual G)} (hΛ : Λ.Nonempty) :
    Nontrivial (TruncatedAlgebra G Λ) := by
  have : Nontrivial (peterWeylSubspace G Λ) := nontrivial_peterWeylSubspace_of_nonempty hΛ
  refine ⟨⟨1, 0, fun h ↦ ?_⟩⟩
  have h10 : (1 : BoundedSelfAdjoint (peterWeylSubspace G Λ)) = 0 :=
    congrArg TruncatedAlgebra.toOp h
  exact orderUnit_ne_zero (by simpa using h10 :
    (OrderUnitSpace.orderUnit : BoundedSelfAdjoint (peterWeylSubspace G Λ)) = 0)

/-- For the empty subset `∅` of the unitary dual, `TruncatedAlgebra G ∅` is a subsingleton. -/
instance subsingleton_truncatedAlgebra_empty : Subsingleton (TruncatedAlgebra G ∅) := by
  have hsub : Subsingleton (peterWeylSubspace G ∅) := by
    rw [peterWeylSubspace_empty]; infer_instance
  exact ⟨fun S T ↦ TruncatedAlgebra.ext
    (BoundedSelfAdjoint.ext_apply fun _ ↦ Subsingleton.elim _ _)⟩

/-- Canonical isometric order-unit inclusion embedding `TruncatedAlgebra G Λ` into
`BoundedSelfAdjoint (peterWeylSubspace G Λ)`. -/
def toOpOrderUnitHom (Λ : Finset (UnitaryDual G)) :
    OrderUnitHom (TruncatedAlgebra G Λ) (BoundedSelfAdjoint (peterWeylSubspace G Λ)) :=
  OrderUnitHom.ofMapNonneg
    { toFun := TruncatedAlgebra.toOp, map_add' _ _ := by rfl, map_smul' _ _ := by rfl }
    (by simp) (by intro _ hT; exact hT)

/-- Surjective spectral compression order-unit morphism
`τ_Λ : LipschitzAlgebra G → TruncatedAlgebra G Λ` sending `f` to `P_Λ M_f P_Λ`. -/
def truncCompressionHom (Λ : Finset (UnitaryDual G)) :
    OrderUnitHom (LipschitzAlgebra G) (TruncatedAlgebra G Λ) :=
  OrderUnitHom.ofMapNonneg
    { toFun f := ⟨tauCompression G Λ (lipschitzMulHom G f), ⟨f, rfl⟩⟩
      map_add' f g := by
        apply TruncatedAlgebra.ext
        change tauCompression G Λ (lipschitzMulHom G (f + g)) =
          tauCompression G Λ (lipschitzMulHom G f) + tauCompression G Λ (lipschitzMulHom G g)
        rw [map_add, map_add]
      map_smul' r f := by
        apply TruncatedAlgebra.ext
        change tauCompression G Λ (lipschitzMulHom G (r • f)) =
          r • tauCompression G Λ (lipschitzMulHom G f)
        rw [map_smul, map_smul] }
    (by
      apply TruncatedAlgebra.ext
      simpa using ((tauCompression G Λ).comp (lipschitzMulHom G)).map_orderUnit)
    (by intro f hf; exact ((tauCompression G Λ).comp (lipschitzMulHom G)).map_nonneg hf)

variable {G}

/-- Definitional characterization of `toOpOrderUnitHom`. -/
theorem toOpOrderUnitHom_def (Λ : Finset (UnitaryDual G)) (T : TruncatedAlgebra G Λ) :
    toOpOrderUnitHom G Λ T = T.toOp := by rfl

/-- Applying `toOpOrderUnitHom G Λ` extracts `T.toOp`. -/
@[simp, grind =]
theorem toOpOrderUnitHom_apply (Λ : Finset (UnitaryDual G)) (T : TruncatedAlgebra G Λ) :
    toOpOrderUnitHom G Λ T = T.toOp := by rfl

/-- `toOpOrderUnitHom G Λ` preserves norms isometrically. -/
theorem norm_toOpOrderUnitHom (Λ : Finset (UnitaryDual G)) (T : TruncatedAlgebra G Λ) :
    ‖toOpOrderUnitHom G Λ T‖ = ‖T‖ := by rfl

variable (G) in
/-- `toOpOrderUnitHom G Λ` is an isometry. -/
theorem isometry_toOpOrderUnitHom (Λ : Finset (UnitaryDual G)) :
    Isometry (toOpOrderUnitHom G Λ) := by exact TruncatedAlgebra.isometry_toOp

variable (G) in
/-- `toOpOrderUnitHom G Λ` is injective. -/
theorem toOpOrderUnitHom_injective (Λ : Finset (UnitaryDual G)) :
    Function.Injective (toOpOrderUnitHom G Λ) := by exact TruncatedAlgebra.toOp_injective

/-- `toOpOrderUnitHom G Λ` reflects and preserves the Loewner partial order. -/
theorem toOpOrderUnitHom_le_iff {Λ : Finset (UnitaryDual G)} {S T : TruncatedAlgebra G Λ} :
    toOpOrderUnitHom G Λ S ≤ toOpOrderUnitHom G Λ T ↔ S ≤ T := by rfl

/-- Compatibility of `toOp` with `scalarOrderUnitHom`. -/
theorem toOp_scalarOrderUnitHom (Λ : Finset (UnitaryDual G)) (r : ℝ) :
    (scalarOrderUnitHom (TruncatedAlgebra G Λ) r).toOp =
      scalarOrderUnitHom (BoundedSelfAdjoint (peterWeylSubspace G Λ)) r := by
  simp [scalarOrderUnitHom_apply]

/-- Underlying operator of `truncCompressionHom G Λ f`. -/
@[simp, grind =]
theorem toOp_truncCompressionHom (Λ : Finset (UnitaryDual G)) (f : LipschitzAlgebra G) :
    (truncCompressionHom G Λ f).toOp = tauCompression G Λ (lipschitzMulHom G f) := by rfl

/-- Factorization `(toOpOrderUnitHom G Λ).comp (truncCompressionHom G Λ) = ...` into
`BoundedSelfAdjoint (peterWeylSubspace G Λ)`. -/
theorem toOpOrderUnitHom_comp_truncCompressionHom (Λ : Finset (UnitaryDual G)) :
    (toOpOrderUnitHom G Λ).comp (truncCompressionHom G Λ) =
      (tauCompression G Λ).comp (lipschitzMulHom G) := by rfl

variable (G) in
/-- Surjectivity of `truncCompressionHom G Λ : LipschitzAlgebra G → TruncatedAlgebra G Λ`. -/
theorem surjective_truncCompressionHom (Λ : Finset (UnitaryDual G)) :
    Function.Surjective (truncCompressionHom G Λ) := by
  intro T; obtain ⟨f, hf⟩ := T.exists_lipschitz; exact ⟨f, TruncatedAlgebra.ext hf⟩

variable (G) in
/-- Contravariant state pullback along `truncCompressionHom G Λ` is injective. -/
theorem injective_pullbackState_truncCompressionHom (Λ : Finset (UnitaryDual G)) :
    Function.Injective (truncCompressionHom G Λ).pullbackState :=
  (truncCompressionHom G Λ).pullbackState_injective_of_surjective
    (surjective_truncCompressionHom G Λ)

private theorem exists_lipschitz_leftConjTrunc (Λ : Finset (UnitaryDual G)) (g : G)
    (T : TruncatedAlgebra G Λ) :
    ∃ f : LipschitzAlgebra G,
      tauCompression G Λ (lipschitzMulHom G f) = leftConjTrunc G Λ g T.toOp := by
  obtain ⟨f, hf⟩ := T.exists_lipschitz
  refine ⟨lipschitzLeftTranslate G g f, ?_⟩
  rw [← leftConj_lipschitzMulHom, ← OrderUnitHom.comp_apply, tauCompression_comp_leftConj,
    OrderUnitHom.comp_apply, hf]

private theorem exists_lipschitz_rightConjTrunc (Λ : Finset (UnitaryDual G)) (g : G)
    (T : TruncatedAlgebra G Λ) :
    ∃ f : LipschitzAlgebra G,
      tauCompression G Λ (lipschitzMulHom G f) = rightConjTrunc G Λ g T.toOp := by
  obtain ⟨f, hf⟩ := T.exists_lipschitz
  refine ⟨lipschitzRightTranslate G g f, ?_⟩
  rw [← rightConj_lipschitzMulHom, ← OrderUnitHom.comp_apply, tauCompression_comp_rightConj,
    OrderUnitHom.comp_apply, hf]

private theorem exists_lipschitz_tauCompressionNested {Λ₀ Λ : Finset (UnitaryDual G)}
    (hΛ : Λ₀ ⊆ Λ) (T : TruncatedAlgebra G Λ) :
    ∃ f : LipschitzAlgebra G,
      tauCompression G Λ₀ (lipschitzMulHom G f) = tauCompressionNested G hΛ T.toOp := by
  obtain ⟨f, hf⟩ := T.exists_lipschitz
  refine ⟨f, ?_⟩
  rw [← hf, ← DFunLike.congr_fun (tauCompressionNested_comp_tauCompression hΛ)
    (lipschitzMulHom G f), OrderUnitHom.comp_apply]

variable (G) in
/-- Induced left regular conjugation action `λ_g` as an order-unit automorphism of
`TruncatedAlgebra G Λ`. -/
def truncLeftAction (Λ : Finset (UnitaryDual G)) (g : G) :
    OrderUnitHom (TruncatedAlgebra G Λ) (TruncatedAlgebra G Λ) :=
  OrderUnitHom.ofMapNonneg
    { toFun T := ⟨leftConjTrunc G Λ g T.toOp, exists_lipschitz_leftConjTrunc Λ g T⟩
      map_add' S T := by exact TruncatedAlgebra.ext (map_add (leftConjTrunc G Λ g) S.toOp T.toOp)
      map_smul' r T := by exact TruncatedAlgebra.ext (map_smul (leftConjTrunc G Λ g) r T.toOp) }
    (by apply TruncatedAlgebra.ext; simpa using (leftConjTrunc G Λ g).map_orderUnit)
    (by intro T hT; exact (leftConjTrunc G Λ g).map_nonneg hT)

variable (G) in
/-- Induced right regular conjugation action `ρ_g` as an order-unit automorphism of
`TruncatedAlgebra G Λ`. -/
def truncRightAction (Λ : Finset (UnitaryDual G)) (g : G) :
    OrderUnitHom (TruncatedAlgebra G Λ) (TruncatedAlgebra G Λ) :=
  OrderUnitHom.ofMapNonneg
    { toFun T := ⟨rightConjTrunc G Λ g T.toOp, exists_lipschitz_rightConjTrunc Λ g T⟩
      map_add' S T := by exact TruncatedAlgebra.ext (map_add (rightConjTrunc G Λ g) S.toOp T.toOp)
      map_smul' r T := by exact TruncatedAlgebra.ext (map_smul (rightConjTrunc G Λ g) r T.toOp) }
    (by apply TruncatedAlgebra.ext; simpa using (rightConjTrunc G Λ g).map_orderUnit)
    (by intro T hT; exact (rightConjTrunc G Λ g).map_nonneg hT)

variable (G) in
/-- Nested restriction order-unit morphism
`τ_{Λ₀|𝒜_Λ} : TruncatedAlgebra G Λ → TruncatedAlgebra G Λ₀` for `Λ₀ ⊆ Λ`. -/
def truncTransitionHom {Λ₀ Λ : Finset (UnitaryDual G)} (hΛ : Λ₀ ⊆ Λ) :
    OrderUnitHom (TruncatedAlgebra G Λ) (TruncatedAlgebra G Λ₀) :=
  OrderUnitHom.ofMapNonneg
    { toFun T := ⟨tauCompressionNested G hΛ T.toOp, exists_lipschitz_tauCompressionNested hΛ T⟩
      map_add' S T := by
        exact TruncatedAlgebra.ext (map_add (tauCompressionNested G hΛ) S.toOp T.toOp)
      map_smul' r T := by
        exact TruncatedAlgebra.ext (map_smul (tauCompressionNested G hΛ) r T.toOp) }
    (by apply TruncatedAlgebra.ext; simpa using (tauCompressionNested G hΛ).map_orderUnit)
    (by intro T hT; exact (tauCompressionNested G hΛ).map_nonneg hT)

/-- Underlying operator of `truncLeftAction G Λ g T`. -/
@[simp, grind =]
theorem toOp_truncLeftAction (Λ : Finset (UnitaryDual G)) (g : G) (T : TruncatedAlgebra G Λ) :
    (truncLeftAction G Λ g T).toOp = leftConjTrunc G Λ g T.toOp := by rfl

/-- Underlying operator of `truncRightAction G Λ g T`. -/
@[simp, grind =]
theorem toOp_truncRightAction (Λ : Finset (UnitaryDual G)) (g : G) (T : TruncatedAlgebra G Λ) :
    (truncRightAction G Λ g T).toOp = rightConjTrunc G Λ g T.toOp := by rfl

/-- Underlying operator of `truncTransitionHom G hΛ T`. -/
@[simp, grind =]
theorem toOp_truncTransitionHom {Λ₀ Λ : Finset (UnitaryDual G)} (hΛ : Λ₀ ⊆ Λ)
    (T : TruncatedAlgebra G Λ) :
    (truncTransitionHom G hΛ T).toOp = tauCompressionNested G hΛ T.toOp := by rfl

variable (G) in
/-- Identity action law `truncLeftAction G Λ 1 = id`. -/
@[simp]
theorem truncLeftAction_one (Λ : Finset (UnitaryDual G)) :
    truncLeftAction G Λ (1 : G) = OrderUnitHom.id (TruncatedAlgebra G Λ) := by
  refine OrderUnitHom.ext fun T ↦ TruncatedAlgebra.ext ?_; simp

/-- Multiplicativity law `truncLeftAction G Λ (g * h) = ...`. -/
theorem truncLeftAction_mul (Λ : Finset (UnitaryDual G)) (g h : G) :
    truncLeftAction G Λ (g * h) = (truncLeftAction G Λ g).comp (truncLeftAction G Λ h) := by
  refine OrderUnitHom.ext fun T ↦ TruncatedAlgebra.ext ?_; simp [leftConjTrunc_mul]

variable (G) in
/-- Identity action law `truncRightAction G Λ 1 = id`. -/
@[simp]
theorem truncRightAction_one (Λ : Finset (UnitaryDual G)) :
    truncRightAction G Λ (1 : G) = OrderUnitHom.id (TruncatedAlgebra G Λ) := by
  refine OrderUnitHom.ext fun T ↦ TruncatedAlgebra.ext ?_; simp

/-- Multiplicativity law `truncRightAction G Λ (g * h) = ...`. -/
theorem truncRightAction_mul (Λ : Finset (UnitaryDual G)) (g h : G) :
    truncRightAction G Λ (g * h) = (truncRightAction G Λ g).comp (truncRightAction G Λ h) := by
  refine OrderUnitHom.ext fun T ↦ TruncatedAlgebra.ext ?_; simp [rightConjTrunc_mul]

/-- Left and right regular actions commute on `TruncatedAlgebra G Λ`. -/
theorem truncLeftAction_comp_truncRightAction (Λ : Finset (UnitaryDual G)) (g h : G) :
    (truncLeftAction G Λ g).comp (truncRightAction G Λ h) =
      (truncRightAction G Λ h).comp (truncLeftAction G Λ g) := by
  refine OrderUnitHom.ext fun T ↦ TruncatedAlgebra.ext ?_
  simpa using DFunLike.congr_fun (leftConjTrunc_comp_rightConjTrunc Λ g h) T.toOp

/-- `truncLeftAction G Λ g` preserves the operator norm on `TruncatedAlgebra G Λ`. -/
@[simp]
theorem norm_truncLeftAction (Λ : Finset (UnitaryDual G)) (g : G) (T : TruncatedAlgebra G Λ) :
    ‖truncLeftAction G Λ g T‖ = ‖T‖ := by
  rw [← TruncatedAlgebra.norm_toOp, toOp_truncLeftAction, norm_leftConjTrunc,
    TruncatedAlgebra.norm_toOp]

/-- `truncRightAction G Λ g` preserves the operator norm on `TruncatedAlgebra G Λ`. -/
@[simp]
theorem norm_truncRightAction (Λ : Finset (UnitaryDual G)) (g : G) (T : TruncatedAlgebra G Λ) :
    ‖truncRightAction G Λ g T‖ = ‖T‖ := by
  rw [← TruncatedAlgebra.norm_toOp, toOp_truncRightAction, norm_rightConjTrunc,
    TruncatedAlgebra.norm_toOp]

/-- Left-translation equivariance of `truncCompressionHom G Λ`. -/
theorem truncCompressionHom_lipschitzLeftTranslate (Λ : Finset (UnitaryDual G)) (g : G)
    (f : LipschitzAlgebra G) :
    truncCompressionHom G Λ (lipschitzLeftTranslate G g f) =
      truncLeftAction G Λ g (truncCompressionHom G Λ f) := by
  refine TruncatedAlgebra.ext ?_
  rw [toOp_truncCompressionHom, toOp_truncLeftAction, toOp_truncCompressionHom,
    ← leftConj_lipschitzMulHom, ← OrderUnitHom.comp_apply, tauCompression_comp_leftConj,
    OrderUnitHom.comp_apply]

/-- Right-translation equivariance of `truncCompressionHom G Λ`. -/
theorem truncCompressionHom_lipschitzRightTranslate (Λ : Finset (UnitaryDual G)) (g : G)
    (f : LipschitzAlgebra G) :
    truncCompressionHom G Λ (lipschitzRightTranslate G g f) =
      truncRightAction G Λ g (truncCompressionHom G Λ f) := by
  refine TruncatedAlgebra.ext ?_
  rw [toOp_truncCompressionHom, toOp_truncRightAction, toOp_truncCompressionHom,
    ← rightConj_lipschitzMulHom, ← OrderUnitHom.comp_apply, tauCompression_comp_rightConj,
    OrderUnitHom.comp_apply]

/-- Compositional left-translation equivariance of `truncCompressionHom G Λ`. -/
theorem truncCompressionHom_comp_lipschitzLeftTranslate (Λ : Finset (UnitaryDual G)) (g : G) :
    (truncCompressionHom G Λ).comp (lipschitzLeftTranslate G g).toOrderUnitHom =
      (truncLeftAction G Λ g).comp (truncCompressionHom G Λ) :=
  OrderUnitHom.ext (truncCompressionHom_lipschitzLeftTranslate Λ g)

/-- Compositional right-translation equivariance of `truncCompressionHom G Λ`. -/
theorem truncCompressionHom_comp_lipschitzRightTranslate (Λ : Finset (UnitaryDual G)) (g : G) :
    (truncCompressionHom G Λ).comp (lipschitzRightTranslate G g).toOrderUnitHom =
      (truncRightAction G Λ g).comp (truncCompressionHom G Λ) :=
  OrderUnitHom.ext (truncCompressionHom_lipschitzRightTranslate Λ g)

/-- Functorial compatibility `(truncTransitionHom G hΛ).comp (truncCompressionHom G Λ) = ...` of
nested spectral truncations. -/
theorem truncTransitionHom_comp_truncCompressionHom {Λ₀ Λ : Finset (UnitaryDual G)}
    (hΛ : Λ₀ ⊆ Λ) :
    (truncTransitionHom G hΛ).comp (truncCompressionHom G Λ) = truncCompressionHom G Λ₀ := by
  refine OrderUnitHom.ext fun f ↦ TruncatedAlgebra.ext ?_
  rw [OrderUnitHom.comp_apply, toOp_truncTransitionHom, toOp_truncCompressionHom,
    toOp_truncCompressionHom, ← OrderUnitHom.comp_apply, tauCompressionNested_comp_tauCompression]

/-- Pointwise compatibility `truncTransitionHom G hΛ (truncCompressionHom G Λ f) = ...`. -/
theorem truncTransitionHom_truncCompressionHom {Λ₀ Λ : Finset (UnitaryDual G)} (hΛ : Λ₀ ⊆ Λ)
    (f : LipschitzAlgebra G) :
    truncTransitionHom G hΛ (truncCompressionHom G Λ f) = truncCompressionHom G Λ₀ f :=
  DFunLike.congr_fun (truncTransitionHom_comp_truncCompressionHom hΛ) f

variable (G) in
/-- Surjectivity of `truncTransitionHom G hΛ` for `Λ₀ ⊆ Λ`. -/
theorem surjective_truncTransitionHom {Λ₀ Λ : Finset (UnitaryDual G)} (hΛ : Λ₀ ⊆ Λ) :
    Function.Surjective (truncTransitionHom G hΛ) := by
  intro T₀; obtain ⟨f, rfl⟩ := surjective_truncCompressionHom G Λ₀ T₀
  exact ⟨truncCompressionHom G Λ f, truncTransitionHom_truncCompressionHom hΛ f⟩

variable (G) in
/-- Reflexivity `truncTransitionHom G hΛ = id` for `hΛ : Λ ⊆ Λ`. -/
@[simp]
theorem truncTransitionHom_refl {Λ : Finset (UnitaryDual G)} (hΛ : Λ ⊆ Λ) :
    truncTransitionHom G hΛ = OrderUnitHom.id (TruncatedAlgebra G Λ) := by
  refine OrderUnitHom.ext fun T ↦ ?_
  obtain ⟨f, rfl⟩ := surjective_truncCompressionHom G Λ T
  exact truncTransitionHom_truncCompressionHom hΛ f

/-- Transitivity of `truncTransitionHom` across nested subsets `Λ₀ ⊆ Λ₁ ⊆ Λ₂`. -/
theorem truncTransitionHom_trans {Λ₀ Λ₁ Λ₂ : Finset (UnitaryDual G)}
    (h₀₁ : Λ₀ ⊆ Λ₁) (h₁₂ : Λ₁ ⊆ Λ₂) :
    (truncTransitionHom G h₀₁).comp (truncTransitionHom G h₁₂) =
      truncTransitionHom G (h₀₁.trans h₁₂) := by
  refine OrderUnitHom.ext fun T ↦ ?_
  obtain ⟨f, rfl⟩ := surjective_truncCompressionHom G Λ₂ T
  simp only [OrderUnitHom.comp_apply, truncTransitionHom_truncCompressionHom]

/-- Left-action equivariance of `truncTransitionHom G hΛ`. -/
theorem truncTransitionHom_truncLeftAction {Λ₀ Λ : Finset (UnitaryDual G)} (hΛ : Λ₀ ⊆ Λ)
    (g : G) (T : TruncatedAlgebra G Λ) :
    truncTransitionHom G hΛ (truncLeftAction G Λ g T) =
      truncLeftAction G Λ₀ g (truncTransitionHom G hΛ T) := by
  obtain ⟨f, rfl⟩ := surjective_truncCompressionHom G Λ T
  rw [← truncCompressionHom_lipschitzLeftTranslate, truncTransitionHom_truncCompressionHom,
    truncCompressionHom_lipschitzLeftTranslate, truncTransitionHom_truncCompressionHom]

/-- Right-action equivariance of `truncTransitionHom G hΛ`. -/
theorem truncTransitionHom_truncRightAction {Λ₀ Λ : Finset (UnitaryDual G)} (hΛ : Λ₀ ⊆ Λ)
    (g : G) (T : TruncatedAlgebra G Λ) :
    truncTransitionHom G hΛ (truncRightAction G Λ g T) =
      truncRightAction G Λ₀ g (truncTransitionHom G hΛ T) := by
  obtain ⟨f, rfl⟩ := surjective_truncCompressionHom G Λ T
  rw [← truncCompressionHom_lipschitzRightTranslate, truncTransitionHom_truncCompressionHom,
    truncCompressionHom_lipschitzRightTranslate, truncTransitionHom_truncCompressionHom]

/-- Compositional left-action equivariance of `truncTransitionHom G hΛ`. -/
theorem truncTransitionHom_comp_truncLeftAction {Λ₀ Λ : Finset (UnitaryDual G)} (hΛ : Λ₀ ⊆ Λ)
    (g : G) :
    (truncTransitionHom G hΛ).comp (truncLeftAction G Λ g) =
      (truncLeftAction G Λ₀ g).comp (truncTransitionHom G hΛ) :=
  OrderUnitHom.ext (truncTransitionHom_truncLeftAction hΛ g)

/-- Compositional right-action equivariance of `truncTransitionHom G hΛ`. -/
theorem truncTransitionHom_comp_truncRightAction {Λ₀ Λ : Finset (UnitaryDual G)} (hΛ : Λ₀ ⊆ Λ)
    (g : G) :
    (truncTransitionHom G hΛ).comp (truncRightAction G Λ g) =
      (truncRightAction G Λ₀ g).comp (truncTransitionHom G hΛ) :=
  OrderUnitHom.ext (truncTransitionHom_truncRightAction hΛ g)

end TruncatedOrderUnitAndMorphisms

section TruncatedLipNorm

variable (G : Type*) [Group G] [MetricSpace G] [IsBiInvariantMetric G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]

variable {G} in
/-- Extended Lip-seminorm contraction `biOpLipENormTrunc G Λ (truncCompressionHom G Λ f).toOp ≤ ...`
for every `f : LipschitzAlgebra G`. -/
theorem biOpLipENormTrunc_toOp_truncCompressionHom_le (Λ : Finset (UnitaryDual G))
    (f : LipschitzAlgebra G) :
    biOpLipENormTrunc G Λ (truncCompressionHom G Λ f).toOp ≤
      ENNReal.ofReal (lipSeminorm G f) := by
  rw [toOp_truncCompressionHom, ofReal_lipSeminorm_eq_biOpLipENorm]
  exact biOpLipENormTrunc_tauCompression_le Λ (lipschitzMulHom G f)

variable {G} in
/-- Finiteness of `biOpLipENormTrunc G Λ T.toOp` for every `T : TruncatedAlgebra G Λ`. -/
theorem biOpLipENormTrunc_toOp_lt_top {Λ : Finset (UnitaryDual G)} (T : TruncatedAlgebra G Λ) :
    biOpLipENormTrunc G Λ T.toOp < ⊤ := by
  obtain ⟨f, rfl⟩ := surjective_truncCompressionHom G Λ T
  exact (biOpLipENormTrunc_toOp_truncCompressionHom_le Λ f).trans_lt ENNReal.ofReal_lt_top

variable {G} in
/-- Finiteness of `leftOpLipENormTrunc G Λ T.toOp` for every `T : TruncatedAlgebra G Λ`. -/
theorem leftOpLipENormTrunc_toOp_lt_top {Λ : Finset (UnitaryDual G)} (T : TruncatedAlgebra G Λ) :
    leftOpLipENormTrunc G Λ T.toOp < ⊤ :=
  (le_max_left _ _).trans_lt (biOpLipENormTrunc_toOp_lt_top T)

variable {G} in
/-- Finiteness of `rightOpLipENormTrunc G Λ T.toOp` for every `T : TruncatedAlgebra G Λ`. -/
theorem rightOpLipENormTrunc_toOp_lt_top {Λ : Finset (UnitaryDual G)} (T : TruncatedAlgebra G Λ) :
    rightOpLipENormTrunc G Λ T.toOp < ⊤ :=
  (le_max_right _ _).trans_lt (biOpLipENormTrunc_toOp_lt_top T)

/-- Restricted bi-invariant operator Lip-seminorm `L_Λ` on `TruncatedAlgebra G Λ`, defined as
`T ↦ (biOpLipENormTrunc G Λ T.toOp).toReal`. -/
def truncatedLipSeminorm (Λ : Finset (UnitaryDual G)) : Seminorm ℝ (TruncatedAlgebra G Λ) :=
  Seminorm.ofSMulLE (fun T ↦ (biOpLipENormTrunc G Λ T.toOp).toReal)
    (by rw [TruncatedAlgebra.toOp_zero, biOpLipENormTrunc_zero, ENNReal.toReal_zero])
    (fun S T ↦ by
      rw [TruncatedAlgebra.toOp_add, ← ENNReal.toReal_add (biOpLipENormTrunc_toOp_lt_top S).ne
        (biOpLipENormTrunc_toOp_lt_top T).ne]
      exact ENNReal.toReal_mono
        (ENNReal.add_ne_top.mpr ⟨(biOpLipENormTrunc_toOp_lt_top S).ne,
          (biOpLipENormTrunc_toOp_lt_top T).ne⟩)
        (biOpLipENormTrunc_add_le Λ S.toOp T.toOp))
    (fun r T ↦ by
      rw [TruncatedAlgebra.toOp_smul, biOpLipENormTrunc_smul, ENNReal.toReal_mul,
        ENNReal.toReal_ofReal (abs_nonneg r), Real.norm_eq_abs])

variable {G}

/-- Definitional formula for `truncatedLipSeminorm G Λ T`. -/
theorem truncatedLipSeminorm_def (Λ : Finset (UnitaryDual G)) (T : TruncatedAlgebra G Λ) :
    truncatedLipSeminorm G Λ T = (biOpLipENormTrunc G Λ T.toOp).toReal := by rfl

/-- Nonnegativity of `truncatedLipSeminorm G Λ T`. -/
theorem truncatedLipSeminorm_nonneg (Λ : Finset (UnitaryDual G)) (T : TruncatedAlgebra G Λ) :
    0 ≤ truncatedLipSeminorm G Λ T := ENNReal.toReal_nonneg

/-- Exact recovery `ENNReal.ofReal (truncatedLipSeminorm G Λ T) = biOpLipENormTrunc G Λ T.toOp`. -/
theorem ofReal_truncatedLipSeminorm (Λ : Finset (UnitaryDual G)) (T : TruncatedAlgebra G Λ) :
    ENNReal.ofReal (truncatedLipSeminorm G Λ T) = biOpLipENormTrunc G Λ T.toOp :=
  ENNReal.ofReal_toReal (biOpLipENormTrunc_toOp_lt_top T).ne

/-- Bound `(leftOpLipENormTrunc G Λ T.toOp).toReal ≤ truncatedLipSeminorm G Λ T`. -/
theorem toReal_leftOpLipENormTrunc_le_truncatedLipSeminorm (Λ : Finset (UnitaryDual G))
    (T : TruncatedAlgebra G Λ) :
    (leftOpLipENormTrunc G Λ T.toOp).toReal ≤ truncatedLipSeminorm G Λ T :=
  ENNReal.toReal_mono (biOpLipENormTrunc_toOp_lt_top T).ne (le_max_left _ _)

/-- Bound `(rightOpLipENormTrunc G Λ T.toOp).toReal ≤ truncatedLipSeminorm G Λ T`. -/
theorem toReal_rightOpLipENormTrunc_le_truncatedLipSeminorm (Λ : Finset (UnitaryDual G))
    (T : TruncatedAlgebra G Λ) :
    (rightOpLipENormTrunc G Λ T.toOp).toReal ≤ truncatedLipSeminorm G Λ T :=
  ENNReal.toReal_mono (biOpLipENormTrunc_toOp_lt_top T).ne (le_max_right _ _)

/-- Left-action Lipschitz bound `‖truncLeftAction G Λ x T - truncLeftAction G Λ y T‖ ≤ ...` in
terms of `(leftOpLipENormTrunc G Λ T.toOp).toReal`. -/
theorem norm_truncLeftAction_sub_le_toReal_leftOpLipENormTrunc (Λ : Finset (UnitaryDual G))
    (T : TruncatedAlgebra G Λ) (x y : G) :
    ‖truncLeftAction G Λ x T - truncLeftAction G Λ y T‖ ≤
      (leftOpLipENormTrunc G Λ T.toOp).toReal * dist x y := by
  rw [← TruncatedAlgebra.norm_toOp, TruncatedAlgebra.toOp_sub, toOp_truncLeftAction,
    toOp_truncLeftAction]
  exact norm_action_sub_le_of_actionLipENorm_lt_top (leftOpLipENormTrunc_toOp_lt_top T) x y

/-- Right-action Lipschitz bound `‖truncRightAction G Λ x T - truncRightAction G Λ y T‖ ≤ ...` in
terms of `(rightOpLipENormTrunc G Λ T.toOp).toReal`. -/
theorem norm_truncRightAction_sub_le_toReal_rightOpLipENormTrunc (Λ : Finset (UnitaryDual G))
    (T : TruncatedAlgebra G Λ) (x y : G) :
    ‖truncRightAction G Λ x T - truncRightAction G Λ y T‖ ≤
      (rightOpLipENormTrunc G Λ T.toOp).toReal * dist x y := by
  rw [← TruncatedAlgebra.norm_toOp, TruncatedAlgebra.toOp_sub, toOp_truncRightAction,
    toOp_truncRightAction]
  exact norm_action_sub_le_of_actionLipENorm_lt_top (rightOpLipENormTrunc_toOp_lt_top T) x y

/-- Left-action Lipschitz bound
`‖truncLeftAction G Λ x T - truncLeftAction G Λ y T‖ ≤ L_Λ T * dist x y`. -/
theorem norm_truncLeftAction_sub_le (Λ : Finset (UnitaryDual G)) (T : TruncatedAlgebra G Λ)
    (x y : G) :
    ‖truncLeftAction G Λ x T - truncLeftAction G Λ y T‖ ≤
      truncatedLipSeminorm G Λ T * dist x y :=
  (norm_truncLeftAction_sub_le_toReal_leftOpLipENormTrunc Λ T x y).trans
    (mul_le_mul_of_nonneg_right (toReal_leftOpLipENormTrunc_le_truncatedLipSeminorm Λ T)
      dist_nonneg)

/-- Right-action Lipschitz bound
`‖truncRightAction G Λ x T - truncRightAction G Λ y T‖ ≤ L_Λ T * dist x y`. -/
theorem norm_truncRightAction_sub_le (Λ : Finset (UnitaryDual G)) (T : TruncatedAlgebra G Λ)
    (x y : G) :
    ‖truncRightAction G Λ x T - truncRightAction G Λ y T‖ ≤
      truncatedLipSeminorm G Λ T * dist x y :=
  (norm_truncRightAction_sub_le_toReal_rightOpLipENormTrunc Λ T x y).trans
    (mul_le_mul_of_nonneg_right (toReal_rightOpLipENormTrunc_le_truncatedLipSeminorm Λ T)
      dist_nonneg)

/-- Continuity of the left-translation orbit `g ↦ truncLeftAction G Λ g T`. -/
theorem continuous_truncLeftAction_orbit (Λ : Finset (UnitaryDual G)) (T : TruncatedAlgebra G Λ) :
    Continuous (fun g : G ↦ truncLeftAction G Λ g T) :=
  (LipschitzWith.of_dist_le_mul (K := Real.toNNReal (truncatedLipSeminorm G Λ T)) fun x y ↦ by
    rw [dist_eq_norm, Real.coe_toNNReal _ (truncatedLipSeminorm_nonneg Λ T)]
    exact norm_truncLeftAction_sub_le Λ T x y).continuous

/-- Continuity of the right-translation orbit `g ↦ truncRightAction G Λ g T`. -/
theorem continuous_truncRightAction_orbit (Λ : Finset (UnitaryDual G)) (T : TruncatedAlgebra G Λ) :
    Continuous (fun g : G ↦ truncRightAction G Λ g T) :=
  (LipschitzWith.of_dist_le_mul (K := Real.toNNReal (truncatedLipSeminorm G Λ T)) fun x y ↦ by
    rw [dist_eq_norm, Real.coe_toNNReal _ (truncatedLipSeminorm_nonneg Λ T)]
    exact norm_truncRightAction_sub_le Λ T x y).continuous

/-- Invariance of `truncatedLipSeminorm G Λ` under `truncLeftAction G Λ g`. -/
@[simp]
theorem truncatedLipSeminorm_truncLeftAction (Λ : Finset (UnitaryDual G)) (g : G)
    (T : TruncatedAlgebra G Λ) :
    truncatedLipSeminorm G Λ (truncLeftAction G Λ g T) = truncatedLipSeminorm G Λ T := by
  rw [truncatedLipSeminorm_def, toOp_truncLeftAction, biOpLipENormTrunc_leftConjTrunc,
    ← truncatedLipSeminorm_def]

/-- Invariance of `truncatedLipSeminorm G Λ` under `truncRightAction G Λ g`. -/
@[simp]
theorem truncatedLipSeminorm_truncRightAction (Λ : Finset (UnitaryDual G)) (g : G)
    (T : TruncatedAlgebra G Λ) :
    truncatedLipSeminorm G Λ (truncRightAction G Λ g T) = truncatedLipSeminorm G Λ T := by
  rw [truncatedLipSeminorm_def, toOp_truncRightAction, biOpLipENormTrunc_rightConjTrunc,
    ← truncatedLipSeminorm_def]

/-- Lip-seminorm contractivity
`truncatedLipSeminorm G Λ (truncCompressionHom G Λ f) ≤ lipSeminorm G f` of spectral compression. -/
theorem truncatedLipSeminorm_truncCompressionHom_le (Λ : Finset (UnitaryDual G))
    (f : LipschitzAlgebra G) :
    truncatedLipSeminorm G Λ (truncCompressionHom G Λ f) ≤ lipSeminorm G f := by
  refine (ENNReal.ofReal_le_ofReal_iff (lipSeminorm_nonneg f)).mp ?_
  rw [ofReal_truncatedLipSeminorm]; exact biOpLipENormTrunc_toOp_truncCompressionHom_le Λ f

private theorem leftOpLipENormTrunc_eq_actionLipENorm_truncLeftAction (Λ : Finset (UnitaryDual G))
    (T : TruncatedAlgebra G Λ) :
    leftOpLipENormTrunc G Λ T.toOp =
      actionLipENorm (fun g ↦ (truncLeftAction G Λ g).toContinuousLinearMap) T := by
  rw [leftOpLipENormTrunc_def, actionLipENorm_def]
  refine iSup_congr fun x ↦ iSup_congr fun y ↦ iSup_congr fun _ ↦ ?_
  rw [← TruncatedAlgebra.norm_toOp]; rfl

private theorem rightOpLipENormTrunc_eq_actionLipENorm_truncRightAction (Λ : Finset (UnitaryDual G))
    (T : TruncatedAlgebra G Λ) :
    rightOpLipENormTrunc G Λ T.toOp =
      actionLipENorm (fun g ↦ (truncRightAction G Λ g).toContinuousLinearMap) T := by
  rw [rightOpLipENormTrunc_def, actionLipENorm_def]
  refine iSup_congr fun x ↦ iSup_congr fun y ↦ iSup_congr fun _ ↦ ?_
  rw [← TruncatedAlgebra.norm_toOp]; rfl

/-- Lip-seminorm contractivity of `truncTransitionHom G hΛ` across nested subsets `Λ₀ ⊆ Λ`. -/
theorem truncatedLipSeminorm_truncTransitionHom_le {Λ₀ Λ : Finset (UnitaryDual G)} (hΛ : Λ₀ ⊆ Λ)
    (T : TruncatedAlgebra G Λ) :
    truncatedLipSeminorm G Λ₀ (truncTransitionHom G hΛ T) ≤ truncatedLipSeminorm G Λ T := by
  refine (ENNReal.ofReal_le_ofReal_iff (truncatedLipSeminorm_nonneg Λ T)).mp ?_
  rw [ofReal_truncatedLipSeminorm, ofReal_truncatedLipSeminorm, biOpLipENormTrunc_def,
    biOpLipENormTrunc_def]
  refine max_le_max ?_ ?_
  · rw [leftOpLipENormTrunc_eq_actionLipENorm_truncLeftAction,
      leftOpLipENormTrunc_eq_actionLipENorm_truncLeftAction]
    exact actionLipENorm_map_le (truncTransitionHom G hΛ).toContinuousLinearMap
      (fun g S ↦ (truncTransitionHom_truncLeftAction hΛ g S).symm)
      (truncTransitionHom G hΛ).norm_map_le T
  · rw [rightOpLipENormTrunc_eq_actionLipENorm_truncRightAction,
      rightOpLipENormTrunc_eq_actionLipENorm_truncRightAction]
    exact actionLipENorm_map_le (truncTransitionHom G hΛ).toContinuousLinearMap
      (fun g S ↦ (truncTransitionHom_truncRightAction hΛ g S).symm)
      (truncTransitionHom G hΛ).norm_map_le T

/-- Scalar-kernel characterization of `truncatedLipSeminorm G Λ`: `L_Λ T = 0` holds if and only if
`T` is a real scalar multiple of the order unit `1` in `TruncatedAlgebra G Λ`. -/
theorem truncatedLipSeminorm_eq_zero_iff (Λ : Finset (UnitaryDual G)) (T : TruncatedAlgebra G Λ) :
    truncatedLipSeminorm G Λ T = 0 ↔
      T ∈ Set.range (scalarOrderUnitHom (TruncatedAlgebra G Λ)) := by
  constructor
  · intro h0
    have hbi0 : biOpLipENormTrunc G Λ T.toOp = 0 := by
      rw [← ofReal_truncatedLipSeminorm, h0, ENNReal.ofReal_zero]
    have hinv : ∀ x : G, leftConjTrunc G Λ x T.toOp = T.toOp :=
      ((biOpLipENormTrunc_eq_zero_iff Λ T.toOp).mp hbi0).1
    obtain ⟨f, hf⟩ := T.exists_lipschitz
    have hf' : tauCompression G Λ (mulSelfAdjoint f.toContinuousMap) = T.toOp := by simpa using hf
    have hhaar := tauCompression_mulSelfAdjoint_eq_scalarOrderUnitHom_of_forall_leftConjTrunc_eq
      Λ f.toContinuousMap (by intro x; rw [hf']; exact hinv x)
    refine ⟨∫ z : G, f z ∂TauCeti.haarProb G, TruncatedAlgebra.ext ?_⟩
    rw [toOp_scalarOrderUnitHom, ← hf']; simpa using hhaar.symm
  · rintro ⟨r, rfl⟩
    have hbi0 : biOpLipENormTrunc G Λ (scalarOrderUnitHom (TruncatedAlgebra G Λ) r).toOp = 0 := by
      rw [toOp_scalarOrderUnitHom, biOpLipENormTrunc_eq_zero_iff]
      exact ⟨fun x ↦ (leftConjTrunc G Λ x).map_smul_orderUnit r,
        fun x ↦ (rightConjTrunc G Λ x).map_smul_orderUnit r⟩
    rw [truncatedLipSeminorm_def, hbi0, ENNReal.toReal_zero]

/-- Haar quotient-diameter estimate on `TruncatedAlgebra G Λ`: every `T` lies within norm distance
`truncatedLipSeminorm G Λ T * ∫ x : G, dist 1 x dμ` of a scalar multiple of the order unit. -/
theorem exists_scalar_norm_sub_le_truncatedLipSeminorm_mul_integral_dist
    (Λ : Finset (UnitaryDual G)) (T : TruncatedAlgebra G Λ) :
    ∃ c : ℝ, ‖T - scalarOrderUnitHom (TruncatedAlgebra G Λ) c‖ ≤
      truncatedLipSeminorm G Λ T * ∫ x : G, dist (1 : G) x ∂TauCeti.haarProb G := by
  obtain ⟨f, hf⟩ := T.exists_lipschitz
  have hf' : tauCompression G Λ (mulSelfAdjoint f.toContinuousMap) = T.toOp := by simpa using hf
  refine ⟨∫ z : G, f z ∂TauCeti.haarProb G, ?_⟩
  have hlt : leftOpLipENormTrunc G Λ (tauCompression G Λ (mulSelfAdjoint f.toContinuousMap)) < ⊤ :=
    by rw [hf']; exact leftOpLipENormTrunc_toOp_lt_top T
  have hle := norm_tauCompression_mulSelfAdjoint_sub_scalarOrderUnitHom_le Λ f.toContinuousMap hlt
  have hnorm_eq : ‖T - scalarOrderUnitHom (TruncatedAlgebra G Λ)
        (∫ z : G, f z ∂TauCeti.haarProb G)‖ =
      ‖tauCompression G Λ (mulSelfAdjoint f.toContinuousMap) -
        scalarOrderUnitHom (BoundedSelfAdjoint (peterWeylSubspace G Λ))
          (∫ z : G, f.toContinuousMap z ∂TauCeti.haarProb G)‖ := by
    rw [← TruncatedAlgebra.norm_toOp, TruncatedAlgebra.toOp_sub, toOp_scalarOrderUnitHom, ← hf']
    rfl
  rw [hnorm_eq]
  refine hle.trans (mul_le_mul_of_nonneg_right ?_ (integral_nonneg fun _ ↦ dist_nonneg))
  rw [hf']; exact toReal_leftOpLipENormTrunc_le_truncatedLipSeminorm Λ T

variable (G) in
/-- **Lip-norm theorem for compact-group spectral truncations**: for every finite subset `Λ` of the
unitary dual of `G`, `truncatedLipSeminorm G Λ` is a Lip-norm on `TruncatedAlgebra G Λ`. -/
theorem isLipNorm_truncatedLipSeminorm (Λ : Finset (UnitaryDual G)) :
    IsLipNorm (truncatedLipSeminorm G Λ) := by
  rw [isLipNorm_iff_totallyBounded]
  refine ⟨truncatedLipSeminorm_eq_zero_iff Λ, ?_, ?_⟩
  · let R : ℝ := ∫ x : G, dist (1 : G) x ∂TauCeti.haarProb G
    have hR0 : 0 ≤ R := integral_nonneg fun _ ↦ dist_nonneg
    refine ⟨2 * R, mul_nonneg zero_le_two hR0, fun σ τ ↦ ?_⟩
    refine stateEDist_le_two_mul_of_quotient_bound (R := R) (fun T hT ↦ ?_) σ τ
    obtain ⟨c, hc⟩ := exists_scalar_norm_sub_le_truncatedLipSeminorm_mul_integral_dist Λ T
    refine ⟨c, hc.trans ?_⟩
    simpa only [one_mul] using mul_le_mul_of_nonneg_right (mem_lipClosedUnitBall.mp hT) hR0
  · refine (isCompact_closedBall (0 : TruncatedAlgebra G Λ) 1).totallyBounded.subset ?_
    intro T hT
    rw [Metric.mem_closedBall, dist_zero_right]
    exact (mem_lipNormUnitBall.mp hT).2

variable (G) in
/-- Canonical `QuantumMetricSpace` structure on `TruncatedAlgebra G Λ` equipped with
`truncatedLipSeminorm G Λ`. -/
instance instQuantumMetricSpaceTruncatedAlgebra (Λ : Finset (UnitaryDual G)) :
    QuantumMetricSpace (TruncatedAlgebra G Λ) where
  lipNorm := truncatedLipSeminorm G Λ
  isLipNorm_lipNorm := by exact isLipNorm_truncatedLipSeminorm G Λ

variable (G) in
/-- The Lip-norm of `TruncatedAlgebra G Λ` is `truncatedLipSeminorm G Λ`. -/
@[simp]
theorem lipNorm_truncatedAlgebra (Λ : Finset (UnitaryDual G)) :
    (QuantumMetricSpace.lipNorm : Seminorm ℝ (TruncatedAlgebra G Λ)) =
      truncatedLipSeminorm G Λ := by rfl

variable (G) in
/-- Spectral compression `τ_Λ : (LipschitzAlgebra G, L) → (TruncatedAlgebra G Λ, L_Λ)` as a
morphism of quantum metric spaces. -/
def truncCompressionQuantumMetricHom (Λ : Finset (UnitaryDual G)) :
    QuantumMetricHom (LipschitzAlgebra G) (TruncatedAlgebra G Λ) where
  toOrderUnitHom := truncCompressionHom G Λ
  map_lipNorm_le' f := by exact truncatedLipSeminorm_truncCompressionHom_le Λ f

variable (G) in
/-- Left regular conjugation action `λ_g` on `TruncatedAlgebra G Λ` as a morphism of quantum metric
spaces. -/
def truncLeftQuantumMetricHom (Λ : Finset (UnitaryDual G)) (g : G) :
    QuantumMetricHom (TruncatedAlgebra G Λ) (TruncatedAlgebra G Λ) where
  toOrderUnitHom := truncLeftAction G Λ g
  map_lipNorm_le' T := by exact (truncatedLipSeminorm_truncLeftAction Λ g T).le

variable (G) in
/-- Right regular conjugation action `ρ_g` on `TruncatedAlgebra G Λ` as a morphism of quantum
metric spaces. -/
def truncRightQuantumMetricHom (Λ : Finset (UnitaryDual G)) (g : G) :
    QuantumMetricHom (TruncatedAlgebra G Λ) (TruncatedAlgebra G Λ) where
  toOrderUnitHom := truncRightAction G Λ g
  map_lipNorm_le' T := by exact (truncatedLipSeminorm_truncRightAction Λ g T).le

variable (G) in
/-- Nested restriction `τ_{Λ₀|𝒜_Λ} : (TruncatedAlgebra G Λ, L_Λ) → (TruncatedAlgebra G Λ₀, L_{Λ₀})`
for `Λ₀ ⊆ Λ` as a morphism of quantum metric spaces. -/
def truncTransitionQuantumMetricHom {Λ₀ Λ : Finset (UnitaryDual G)} (hΛ : Λ₀ ⊆ Λ) :
    QuantumMetricHom (TruncatedAlgebra G Λ) (TruncatedAlgebra G Λ₀) where
  toOrderUnitHom := truncTransitionHom G hΛ
  map_lipNorm_le' T := by exact truncatedLipSeminorm_truncTransitionHom_le hΛ T

/-- Pointwise evaluation of `truncCompressionQuantumMetricHom G Λ`. -/
@[simp, grind =]
theorem truncCompressionQuantumMetricHom_apply (Λ : Finset (UnitaryDual G))
    (f : LipschitzAlgebra G) :
    truncCompressionQuantumMetricHom G Λ f = truncCompressionHom G Λ f := by
  simp [truncCompressionQuantumMetricHom]

/-- Underlying order-unit morphism of `truncCompressionQuantumMetricHom G Λ`. -/
@[simp]
theorem toOrderUnitHom_truncCompressionQuantumMetricHom (Λ : Finset (UnitaryDual G)) :
    (truncCompressionQuantumMetricHom G Λ).toOrderUnitHom = truncCompressionHom G Λ := by
  ext f; simp [truncCompressionQuantumMetricHom]

/-- Pointwise evaluation of `truncLeftQuantumMetricHom G Λ g`. -/
@[simp, grind =]
theorem truncLeftQuantumMetricHom_apply (Λ : Finset (UnitaryDual G)) (g : G)
    (T : TruncatedAlgebra G Λ) :
    truncLeftQuantumMetricHom G Λ g T = truncLeftAction G Λ g T := by
  simp [truncLeftQuantumMetricHom]

/-- Underlying order-unit morphism of `truncLeftQuantumMetricHom G Λ g`. -/
@[simp]
theorem toOrderUnitHom_truncLeftQuantumMetricHom (Λ : Finset (UnitaryDual G)) (g : G) :
    (truncLeftQuantumMetricHom G Λ g).toOrderUnitHom = truncLeftAction G Λ g := by
  ext T; simp [truncLeftQuantumMetricHom]

/-- Pointwise evaluation of `truncRightQuantumMetricHom G Λ g`. -/
@[simp, grind =]
theorem truncRightQuantumMetricHom_apply (Λ : Finset (UnitaryDual G)) (g : G)
    (T : TruncatedAlgebra G Λ) :
    truncRightQuantumMetricHom G Λ g T = truncRightAction G Λ g T := by
  simp [truncRightQuantumMetricHom]

/-- Underlying order-unit morphism of `truncRightQuantumMetricHom G Λ g`. -/
@[simp]
theorem toOrderUnitHom_truncRightQuantumMetricHom (Λ : Finset (UnitaryDual G)) (g : G) :
    (truncRightQuantumMetricHom G Λ g).toOrderUnitHom = truncRightAction G Λ g := by
  ext T; simp [truncRightQuantumMetricHom]

/-- Pointwise evaluation of `truncTransitionQuantumMetricHom G hΛ`. -/
@[simp, grind =]
theorem truncTransitionQuantumMetricHom_apply {Λ₀ Λ : Finset (UnitaryDual G)} (hΛ : Λ₀ ⊆ Λ)
    (T : TruncatedAlgebra G Λ) :
    truncTransitionQuantumMetricHom G hΛ T = truncTransitionHom G hΛ T := by
  simp [truncTransitionQuantumMetricHom]

/-- Underlying order-unit morphism of `truncTransitionQuantumMetricHom G hΛ`. -/
@[simp]
theorem toOrderUnitHom_truncTransitionQuantumMetricHom {Λ₀ Λ : Finset (UnitaryDual G)}
    (hΛ : Λ₀ ⊆ Λ) :
    (truncTransitionQuantumMetricHom G hΛ).toOrderUnitHom = truncTransitionHom G hΛ := by
  ext T; simp [truncTransitionQuantumMetricHom]

/-- Functorial compatibility of `truncTransitionQuantumMetricHom` with
`truncCompressionQuantumMetricHom` for `Λ₀ ⊆ Λ`. -/
theorem truncTransitionQuantumMetricHom_comp_truncCompressionQuantumMetricHom
    {Λ₀ Λ : Finset (UnitaryDual G)} (hΛ : Λ₀ ⊆ Λ) :
    (truncTransitionQuantumMetricHom G hΛ).comp (truncCompressionQuantumMetricHom G Λ) =
      truncCompressionQuantumMetricHom G Λ₀ := by
  refine QuantumMetricHom.ext fun f ↦ ?_; simp [truncTransitionHom_truncCompressionHom hΛ f]

variable (G) in
/-- Reflexivity `truncTransitionQuantumMetricHom G hΛ = id` for `hΛ : Λ ⊆ Λ`. -/
@[simp]
theorem truncTransitionQuantumMetricHom_refl {Λ : Finset (UnitaryDual G)} (hΛ : Λ ⊆ Λ) :
    truncTransitionQuantumMetricHom G hΛ = QuantumMetricHom.id (TruncatedAlgebra G Λ) := by
  refine QuantumMetricHom.ext fun T ↦ ?_; simp

/-- Transitivity of `truncTransitionQuantumMetricHom` across nested subsets `Λ₀ ⊆ Λ₁ ⊆ Λ₂`. -/
theorem truncTransitionQuantumMetricHom_trans {Λ₀ Λ₁ Λ₂ : Finset (UnitaryDual G)}
    (h₀₁ : Λ₀ ⊆ Λ₁) (h₁₂ : Λ₁ ⊆ Λ₂) :
    (truncTransitionQuantumMetricHom G h₀₁).comp (truncTransitionQuantumMetricHom G h₁₂) =
      truncTransitionQuantumMetricHom G (h₀₁.trans h₁₂) := by
  refine QuantumMetricHom.ext fun T ↦ ?_
  simpa using DFunLike.congr_fun (truncTransitionHom_trans h₀₁ h₁₂) T

/-- Left-translation equivariance of `truncCompressionQuantumMetricHom G Λ`. -/
theorem truncCompressionQuantumMetricHom_comp_lipschitzLeftTranslate
    (Λ : Finset (UnitaryDual G)) (g : G) :
    (truncCompressionQuantumMetricHom G Λ).comp (lipschitzLeftTranslate G g) =
      (truncLeftQuantumMetricHom G Λ g).comp (truncCompressionQuantumMetricHom G Λ) := by
  refine QuantumMetricHom.ext fun f ↦ ?_; simp [truncCompressionHom_lipschitzLeftTranslate Λ g f]

/-- Right-translation equivariance of `truncCompressionQuantumMetricHom G Λ`. -/
theorem truncCompressionQuantumMetricHom_comp_lipschitzRightTranslate
    (Λ : Finset (UnitaryDual G)) (g : G) :
    (truncCompressionQuantumMetricHom G Λ).comp (lipschitzRightTranslate G g) =
      (truncRightQuantumMetricHom G Λ g).comp (truncCompressionQuantumMetricHom G Λ) := by
  refine QuantumMetricHom.ext fun f ↦ ?_; simp [truncCompressionHom_lipschitzRightTranslate Λ g f]

variable (G) in
/-- Contravariant metric state-space pullback
`(truncCompressionQuantumMetricHom G Λ).stateSpaceMap` is injective. -/
theorem injective_stateSpaceMap_truncCompressionQuantumMetricHom (Λ : Finset (UnitaryDual G)) :
    Function.Injective (truncCompressionQuantumMetricHom G Λ).stateSpaceMap := by
  intro σ τ hστ
  have h1 := congrArg StateSpace.toState hστ
  rw [QuantumMetricHom.toState_stateSpaceMap, QuantumMetricHom.toState_stateSpaceMap,
    toOrderUnitHom_truncCompressionQuantumMetricHom] at h1
  exact StateSpace.ext (injective_pullbackState_truncCompressionHom G Λ h1)

end TruncatedLipNorm

end Papers.arxiv_2310_14733

end

end
