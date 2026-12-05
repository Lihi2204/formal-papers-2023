module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vered Paslev, Wasim Huleihel, "Testing
   Dependency of Unlabeled Databases", arXiv:2311.05874, https://arxiv.org/abs/2311.05874, DOI:
   https://doi.org/10.1109/tit.2024.3442977. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.KullbackLeibler.DivergenceBounds
public import PaperLib.Probability.Decision.NeymanPearson
public import PaperLib.Probability.StatisticalMechanics.LocalSpecification

import PaperLib.InformationTheory.KullbackLeibler.ChiSqMoments
import TauCeti.MeasureTheory.Measure.PiWithDensity

/-!
# Statistical Model, Minimax/Average Risks, and Detection Criteria (arXiv:2311.05874)

Formalization of the probabilistic hypothesis-testing setup, deterministic minimax risk,
strong/weak detection admissibility, average-case reduction, and second-moment / total-variation
impossibility criteria from Section 2 (`\label{sec:model}`, lines 156--224) and the opening of
Section 4 (`\label{sec:proofLowerBounds}`, lines 497--523) of Vered Paslev and Wasim Huleihel,
*Testing Dependency of Unlabeled Databases* (arXiv:2311.05874v1).

## Main declarations

- **Carriers & database measures**: `Papers.arxiv_2311_05874.DbPair`,
  `Papers.arxiv_2311_05874.rowPairToDbPair`, `Papers.arxiv_2311_05874.rowPermuteDb`,
  `Papers.arxiv_2311_05874.alignedDbMeasure`, `Papers.arxiv_2311_05874.nullDbMeasure`,
  `Papers.arxiv_2311_05874.nullDbMeasure_prod_eq`, `Papers.arxiv_2311_05874.altDbMeasure`,
  `Papers.arxiv_2311_05874.map_rowPermuteDb_altDbMeasure`,
  `Papers.arxiv_2311_05874.altDbMeasure_map_fst`,
  `Papers.arxiv_2311_05874.altDbMeasure_map_snd`,
  `Papers.arxiv_2311_05874.avgAltDbMeasure`,
  `Papers.arxiv_2311_05874.avgAltDbMeasure_real_apply`,
  `Papers.arxiv_2311_05874.measurePreserving_rowPermuteDb_nullDbMeasure`,
  `Papers.arxiv_2311_05874.altDbMeasure_absolutelyContinuous`,
  `Papers.arxiv_2311_05874.avgAltDbMeasure_absolutelyContinuous`.
- **Tests & risks**: `Papers.arxiv_2311_05874.worstCaseRisk`,
  `Papers.arxiv_2311_05874.minimaxRisk`, `Papers.arxiv_2311_05874.minimaxRisk_nonneg`,
  `Papers.arxiv_2311_05874.minimaxRisk_le_one`,
  `Papers.arxiv_2311_05874.minimaxRisk_le_worstCaseRisk`,
  `Papers.arxiv_2311_05874.avgRisk`, `Papers.arxiv_2311_05874.minAvgRisk`,
  `Papers.arxiv_2311_05874.avgRisk_le_worstCaseRisk`,
  `Papers.arxiv_2311_05874.minAvgRisk_le_minimaxRisk`,
  `Papers.arxiv_2311_05874.minAvgRisk_eq_one_sub_probTvDist`,
  `Papers.arxiv_2311_05874.one_sub_probTvDist_le_minimaxRisk`.
- **Admissibility & total-variation bounds**:
  `Papers.arxiv_2311_05874.IsStrongDetectionAdmissible`,
  `Papers.arxiv_2311_05874.IsWeakDetectionAdmissible`,
  `Papers.arxiv_2311_05874.IsStrongDetectionAdmissible.isWeakDetectionAdmissible`,
  `Papers.arxiv_2311_05874.isStrongDetectionAdmissible_of_tendsto_worstCaseRisk`,
  `Papers.arxiv_2311_05874.isWeakDetectionAdmissible_of_limsup_worstCaseRisk_lt_one`,
  `Papers.arxiv_2311_05874.tendsto_minimaxRisk_one_of_tendsto_probTvDist_zero`,
  `Papers.arxiv_2311_05874.not_isWeakDetectionAdmissible_of_tendsto_probTvDist_zero`,
  `Papers.arxiv_2311_05874.pos_liminf_minimaxRisk_of_probTvDist_le`,
  `Papers.arxiv_2311_05874.not_isStrongDetectionAdmissible_of_probTvDist_le`.
- **Second-moment & Bretagnolle--Huber bounds**:
  `Papers.arxiv_2311_05874.probTvDist_le_half_sqrt_chiSqDiv`,
  `Papers.arxiv_2311_05874.one_sub_half_sqrt_chiSqDiv_le_minimaxRisk`,
  `Papers.arxiv_2311_05874.probTvDist_le_half_sqrt_integral_sq_rnDeriv_sub_one`,
  `Papers.arxiv_2311_05874.one_sub_half_sqrt_integral_sq_rnDeriv_sub_one_le_minimaxRisk`,
  `Papers.arxiv_2311_05874.not_isWeakDetectionAdmissible_of_tendsto_chiSqDiv_zero`,
  `Papers.arxiv_2311_05874.not_isWeakDetectionAdmissible_of_tendsto_integral_sq_rnDeriv_one`,
  `Papers.arxiv_2311_05874.probTvDist_le_sqrt_one_sub_inv_of_chiSqDiv_le`,
  `Papers.arxiv_2311_05874.one_sub_sqrt_one_sub_inv_le_minimaxRisk_of_chiSqDiv_le`,
  `Papers.arxiv_2311_05874.probTvDist_le_sqrt_one_sub_inv_of_integral_sq_rnDeriv_le`,
  `Papers.arxiv_2311_05874.one_sub_sqrt_one_sub_inv_le_minimaxRisk_of_integral_sq_rnDeriv_le`,
  `Papers.arxiv_2311_05874.not_isStrongDetectionAdmissible_of_eventually_chiSqDiv_le`,
  `Papers.arxiv_2311_05874.not_isStrongDetectionAdmissible_of_eventually_integral_sq_rnDeriv_le`.
- **Concrete Bernoulli witness**: `Papers.arxiv_2311_05874.exists_bernoulli_db_detection_witness`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2311.05874v1`):
- Section 2 (`\label{sec:model}`, `\eqref{eqn:compositeTesting}`, lines 156--166): `DbPair`,
  `rowPairToDbPair`, `rowPermuteDb`, `alignedDbMeasure`, `nullDbMeasure`, `nullDbMeasure_prod_eq`,
  `altDbMeasure`, `map_rowPermuteDb_altDbMeasure`, `altDbMeasure_map_fst`, `altDbMeasure_map_snd`,
  `measurePreserving_rowPermuteDb_nullDbMeasure`, `altDbMeasure_absolutelyContinuous`.
- Section 2 (`\eqref{eqn:worstCaseRisk}`, `\eqref{eqn:optimalworstCaseRisk}`, lines 191--199):
  `worstCaseRisk`, `minimaxRisk`, `minimaxRisk_nonneg`, `minimaxRisk_le_one`,
  `minimaxRisk_le_worstCaseRisk`.
- Section 2 Definition 1 (lines 203--213): `IsStrongDetectionAdmissible`,
  `IsWeakDetectionAdmissible`, `IsStrongDetectionAdmissible.isWeakDetectionAdmissible`,
  `isStrongDetectionAdmissible_of_tendsto_worstCaseRisk`,
  `isWeakDetectionAdmissible_of_limsup_worstCaseRisk_lt_one`.
- Section 2 (`\eqref{eq:TV1}`, `\eqref{eq:TV2}`, lines 215--223) and Section 4 (lines 499--509):
  `avgAltDbMeasure`, `avgAltDbMeasure_real_apply`, `avgAltDbMeasure_absolutelyContinuous`,
  `avgRisk`, `minAvgRisk`, `avgRisk_le_worstCaseRisk`, `minAvgRisk_le_minimaxRisk`,
  `minAvgRisk_eq_one_sub_probTvDist`, `tendsto_minimaxRisk_one_of_tendsto_probTvDist_zero`,
  `not_isWeakDetectionAdmissible_of_tendsto_probTvDist_zero`,
  `pos_liminf_minimaxRisk_of_probTvDist_le`, `not_isStrongDetectionAdmissible_of_probTvDist_le`.
- Section 4 (`\eqref{eq:LikeBound2}`, `\eqref{eq:ImpStrongDet0}`, lines 509--522):
  `one_sub_half_sqrt_chiSqDiv_le_minimaxRisk`,
  `one_sub_half_sqrt_integral_sq_rnDeriv_sub_one_le_minimaxRisk`,
  `not_isWeakDetectionAdmissible_of_tendsto_chiSqDiv_zero`,
  `not_isWeakDetectionAdmissible_of_tendsto_integral_sq_rnDeriv_one`,
  `probTvDist_le_sqrt_one_sub_inv_of_chiSqDiv_le`,
  `one_sub_sqrt_one_sub_inv_le_minimaxRisk_of_chiSqDiv_le`,
  `probTvDist_le_sqrt_one_sub_inv_of_integral_sq_rnDeriv_le`,
  `one_sub_sqrt_one_sub_inv_le_minimaxRisk_of_integral_sq_rnDeriv_le`,
  `not_isStrongDetectionAdmissible_of_eventually_chiSqDiv_le`,
  `not_isStrongDetectionAdmissible_of_eventually_integral_sq_rnDeriv_le`.

## Formalization Notes

In the informal prose of Section 2 (line 215), the remark equating average-case strong detection
($\bar{\mathsf{R}}^\star \to 0$) with $d_{\mathrm{TV}}(\mathbb{P}_{\mathcal{H}_0},
\mathbb{P}_{\mathcal{H}_1}) \to 0$ should read $d_{\mathrm{TV}}(\mathbb{P}_{\mathcal{H}_0},
\mathbb{P}_{\mathcal{H}_1}) \to 1$; the formal implications `\eqref{eq:TV1}` and
`\eqref{eq:TV2}` immediately below it are stated with the correct total-variation limits.
-/

@[expose] public section

namespace Papers.arxiv_2311_05874

open MeasureTheory ProbabilityTheory InformationTheory Set Filter
open scoped ENNReal NNReal Topology BigOperators

/-! ### Database pairs, row permutations, and generative measures -/

section CarriersAndEquivs

/-- Pair `(X, Y)` of `n × d` unlabeled databases with `X i j : α` and `Y i j : β`. -/
abbrev DbPair (α β : Type*) (n d : ℕ) : Type _ :=
  (Fin n → Fin d → α) × (Fin n → Fin d → β)

section MeasurableEquivs
variable (α β : Type*) [MeasurableSpace α] [MeasurableSpace β]

/-- Canonical measurable equivalence regrouping `n` rows of `d` paired observations
`Fin n → Fin d → α × β` into a pair of `n × d` databases `DbPair α β n d`. -/
def rowPairToDbPair (n d : ℕ) :
    (Fin n → Fin d → α × β) ≃ᵐ DbPair α β n d where
  toFun f := (fun i j ↦ (f i j).1, fun i j ↦ (f i j).2)
  invFun p i j := (p.1 i j, p.2 i j)
  left_inv _ := rfl
  right_inv p := by cases p; rfl
  measurable_toFun :=
    (measurable_pi_iff.mpr fun i ↦ measurable_pi_iff.mpr fun j ↦
      measurable_fst.comp ((measurable_pi_apply j).comp (measurable_pi_apply i))).prodMk
    (measurable_pi_iff.mpr fun i ↦ measurable_pi_iff.mpr fun j ↦
      measurable_snd.comp ((measurable_pi_apply j).comp (measurable_pi_apply i)))
  measurable_invFun :=
    measurable_pi_iff.mpr fun i ↦ measurable_pi_iff.mpr fun j ↦
      ((measurable_pi_apply j).comp ((measurable_pi_apply i).comp measurable_fst)).prodMk
        ((measurable_pi_apply j).comp ((measurable_pi_apply i).comp measurable_snd))

/-- Forward evaluation of `rowPairToDbPair`. -/
@[simp, grind =]
theorem rowPairToDbPair_apply (n d : ℕ) (f : Fin n → Fin d → α × β) :
    rowPairToDbPair α β n d f = (fun i j ↦ (f i j).1, fun i j ↦ (f i j).2) := rfl

/-- Inverse evaluation of `rowPairToDbPair`. -/
@[simp, grind =]
theorem rowPairToDbPair_symm_apply (n d : ℕ) (p : DbPair α β n d) :
    (rowPairToDbPair α β n d).symm p = fun i j ↦ (p.1 i j, p.2 i j) := rfl

end MeasurableEquivs

section Permute
variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] {n d : ℕ}

/-- Permuting the rows of the second database `Y` by `σ : Equiv.Perm (Fin n)` while keeping `X`
fixed: `(X, Y) ↦ (X, fun i ↦ Y (σ i))`. -/
def rowPermuteDb (σ : Equiv.Perm (Fin n)) : DbPair α β n d ≃ᵐ DbPair α β n d where
  toFun p := (p.1, fun i ↦ p.2 (σ i))
  invFun p := (p.1, fun i ↦ p.2 (σ⁻¹ i))
  left_inv p := by cases p; simp only [Prod.mk.injEq, true_and]; ext i j; simp
  right_inv p := by cases p; simp only [Prod.mk.injEq, true_and]; ext i j; simp
  measurable_toFun :=
    measurable_fst.prodMk
      (measurable_pi_iff.mpr fun i ↦ (measurable_pi_apply (σ i)).comp measurable_snd)
  measurable_invFun :=
    measurable_fst.prodMk
      (measurable_pi_iff.mpr fun i ↦ (measurable_pi_apply (σ⁻¹ i)).comp measurable_snd)

/-- Forward evaluation of `rowPermuteDb`. -/
@[simp, grind =]
theorem rowPermuteDb_apply (σ : Equiv.Perm (Fin n)) (p : DbPair α β n d) :
    rowPermuteDb σ p = (p.1, fun i ↦ p.2 (σ i)) := rfl

/-- Inverse evaluation of `rowPermuteDb`. -/
theorem rowPermuteDb_symm_apply (σ : Equiv.Perm (Fin n)) (p : DbPair α β n d) :
    (rowPermuteDb σ).symm p = (p.1, fun i ↦ p.2 (σ⁻¹ i)) := rfl

/-- Permuting by `1` is `MeasurableEquiv.refl`. -/
@[simp]
theorem rowPermuteDb_one :
    rowPermuteDb (α := α) (β := β) (n := n) (d := d) 1 = MeasurableEquiv.refl _ := by
  ext p <;> rfl

/-- The inverse of `rowPermuteDb σ` is `rowPermuteDb σ⁻¹`. -/
@[simp]
theorem rowPermuteDb_symm (σ : Equiv.Perm (Fin n)) :
    (rowPermuteDb (α := α) (β := β) (n := n) (d := d) σ).symm = rowPermuteDb σ⁻¹ := rfl

/-- Composition of row permutations multiplies permutations as `(σ * τ) i = σ (τ i)`. -/
@[simp]
theorem rowPermuteDb_trans (σ τ : Equiv.Perm (Fin n)) :
    (rowPermuteDb (α := α) (β := β) (n := n) (d := d) σ).trans (rowPermuteDb τ) =
      rowPermuteDb (σ * τ) := by
  ext p <;> rfl

/-- Applying `rowPermuteDb τ` after `rowPermuteDb σ` applies `rowPermuteDb (σ * τ)`. -/
theorem rowPermuteDb_comp_apply (σ τ : Equiv.Perm (Fin n)) (p : DbPair α β n d) :
    rowPermuteDb τ (rowPermuteDb σ p) = rowPermuteDb (σ * τ) p := rfl

end Permute

end CarriersAndEquivs

section Measures
variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]

/-- Joint law of aligned `n × d` databases `(X, Y)` whose rows are i.i.d. draws from
`μ^{⊗ d}`. -/
noncomputable def alignedDbMeasure (n d : ℕ) (μ : Measure (α × β)) : Measure (DbPair α β n d) :=
  (Measure.pi fun _ : Fin n ↦ Measure.pi fun _ : Fin d ↦ μ).map (rowPairToDbPair α β n d)

/-- Definitional unfolding of `alignedDbMeasure`. -/
theorem alignedDbMeasure_def (n d : ℕ) (μ : Measure (α × β)) :
    alignedDbMeasure n d μ =
      (Measure.pi fun _ : Fin n ↦ Measure.pi fun _ : Fin d ↦ μ).map
        (rowPairToDbPair α β n d) := rfl

/-- `alignedDbMeasure n d μ` is a probability measure whenever `μ` is. -/
instance isProbabilityMeasure_alignedDbMeasure (n d : ℕ) (μ : Measure (α × β))
    [IsProbabilityMeasure μ] : IsProbabilityMeasure (alignedDbMeasure n d μ) :=
  (Measure.isProbabilityMeasure_map_iff
    (rowPairToDbPair α β n d).measurable.aemeasurable).mpr inferInstance

/-- `alignedDbMeasure n d μ` is a finite measure whenever `μ` is. -/
instance isFiniteMeasure_alignedDbMeasure (n d : ℕ) (μ : Measure (α × β))
    [IsFiniteMeasure μ] : IsFiniteMeasure (alignedDbMeasure n d μ) :=
  Measure.isFiniteMeasure_map _ _

/-- `alignedDbMeasure n d μ` is `σ`-finite whenever `μ` is. -/
instance sigmaFinite_alignedDbMeasure (n d : ℕ) (μ : Measure (α × β)) [SigmaFinite μ] :
    SigmaFinite (alignedDbMeasure n d μ) :=
  (rowPairToDbPair α β n d).measurableEmbedding.sigmaFinite_map

/-- Null-hypothesis distribution `P_{H_0}` on database pairs `(X, Y)` generated i.i.d. from
`Q^{⊗ d}`. -/
noncomputable def nullDbMeasure (n d : ℕ) (Q : Measure (α × β)) : Measure (DbPair α β n d) :=
  alignedDbMeasure n d Q

/-- Definitional unfolding of `nullDbMeasure`. -/
theorem nullDbMeasure_def (n d : ℕ) (Q : Measure (α × β)) :
    nullDbMeasure n d Q = alignedDbMeasure n d Q := rfl

/-- `nullDbMeasure n d Q` is a probability measure whenever `Q` is. -/
instance isProbabilityMeasure_nullDbMeasure (n d : ℕ) (Q : Measure (α × β))
    [IsProbabilityMeasure Q] : IsProbabilityMeasure (nullDbMeasure n d Q) := by
  rw [nullDbMeasure_def]; infer_instance

/-- `nullDbMeasure n d Q` is a finite measure whenever `Q` is. -/
instance isFiniteMeasure_nullDbMeasure (n d : ℕ) (Q : Measure (α × β))
    [IsFiniteMeasure Q] : IsFiniteMeasure (nullDbMeasure n d Q) := by
  rw [nullDbMeasure_def]; infer_instance

/-- `nullDbMeasure n d Q` is `σ`-finite whenever `Q` is. -/
instance sigmaFinite_nullDbMeasure (n d : ℕ) (Q : Measure (α × β)) [SigmaFinite Q] :
    SigmaFinite (nullDbMeasure n d Q) := by
  rw [nullDbMeasure_def]; infer_instance

/-- Under `Q = μX.prod μY`, `nullDbMeasure n d Q` factors as the product of the i.i.d.
database laws `(μX^{⊗ d})^{⊗ n}` and `(μY^{⊗ d})^{⊗ n}`. -/
theorem nullDbMeasure_prod_eq (n d : ℕ) (μX : Measure α) (μY : Measure β)
    [SigmaFinite μX] [SigmaFinite μY] :
    nullDbMeasure n d (μX.prod μY) =
      (Measure.pi fun _ : Fin n ↦ Measure.pi fun _ : Fin d ↦ μX).prod
        (Measure.pi fun _ : Fin n ↦ Measure.pi fun _ : Fin d ↦ μY) := by
  have hrow := measurePreserving_arrowProdEquivProdArrow α β (Fin d) (fun _ ↦ μX) (fun _ ↦ μY)
  have hrows := measurePreserving_pi _ _ fun (_ : Fin n) ↦ hrow
  have houter := measurePreserving_arrowProdEquivProdArrow (Fin d → α) (Fin d → β) (Fin n)
    (fun _ ↦ Measure.pi fun _ ↦ μX) (fun _ ↦ Measure.pi fun _ ↦ μY)
  have hfun : (⇑(MeasurableEquiv.arrowProdEquivProdArrow (Fin d → α) (Fin d → β) (Fin n)) ∘
      fun (f : Fin n → Fin d → α × β) i ↦
        MeasurableEquiv.arrowProdEquivProdArrow α β (Fin d) (f i)) =
      ⇑(rowPairToDbPair α β n d) := by
    ext f i j <;> rfl
  rw [nullDbMeasure_def, alignedDbMeasure_def, ← hfun]
  exact (houter.comp hrows).map_eq

/-- Under `alignedDbMeasure n d μ`, the marginal law of `X` is `(μ.map Prod.fst)^{⊗ (n × d)}`. -/
theorem alignedDbMeasure_map_fst (n d : ℕ) (μ : Measure (α × β)) [IsFiniteMeasure μ] :
    (alignedDbMeasure n d μ).map Prod.fst =
      Measure.pi fun _ : Fin n ↦ Measure.pi fun _ : Fin d ↦ μ.map Prod.fst := by
  rw [alignedDbMeasure_def, Measure.map_map measurable_fst (rowPairToDbPair α β n d).measurable]
  change (Measure.pi fun _ : Fin n ↦ Measure.pi fun _ : Fin d ↦ μ).map
      (fun f i ↦ fun j ↦ (f i j).1) = _
  rw [Measure.pi_map_pi (μ := fun _ : Fin n ↦ Measure.pi fun _ : Fin d ↦ μ)
    (f := fun _ (r : Fin d → α × β) j ↦ (r j).1)
    (fun _ ↦ (measurable_pi_iff.mpr fun j ↦
      measurable_fst.comp (measurable_pi_apply j)).aemeasurable)]
  congr 1; funext _
  exact Measure.pi_map_pi (μ := fun _ : Fin d ↦ μ) (f := fun _ ↦ Prod.fst)
    (fun _ ↦ measurable_fst.aemeasurable)

/-- Under `alignedDbMeasure n d μ`, the marginal law of `Y` is `(μ.map Prod.snd)^{⊗ (n × d)}`. -/
theorem alignedDbMeasure_map_snd (n d : ℕ) (μ : Measure (α × β)) [IsFiniteMeasure μ] :
    (alignedDbMeasure n d μ).map Prod.snd =
      Measure.pi fun _ : Fin n ↦ Measure.pi fun _ : Fin d ↦ μ.map Prod.snd := by
  rw [alignedDbMeasure_def, Measure.map_map measurable_snd (rowPairToDbPair α β n d).measurable]
  change (Measure.pi fun _ : Fin n ↦ Measure.pi fun _ : Fin d ↦ μ).map
      (fun f i ↦ fun j ↦ (f i j).2) = _
  rw [Measure.pi_map_pi (μ := fun _ : Fin n ↦ Measure.pi fun _ : Fin d ↦ μ)
    (f := fun _ (r : Fin d → α × β) j ↦ (r j).2)
    (fun _ ↦ (measurable_pi_iff.mpr fun j ↦
      measurable_snd.comp (measurable_pi_apply j)).aemeasurable)]
  congr 1; funext _
  exact Measure.pi_map_pi (μ := fun _ : Fin d ↦ μ) (f := fun _ ↦ Prod.snd)
    (fun _ ↦ measurable_snd.aemeasurable)

/-- Marginal law of `X` under `nullDbMeasure n d Q`. -/
theorem nullDbMeasure_map_fst (n d : ℕ) (Q : Measure (α × β)) [IsFiniteMeasure Q] :
    (nullDbMeasure n d Q).map Prod.fst =
      Measure.pi fun _ : Fin n ↦ Measure.pi fun _ : Fin d ↦ Q.map Prod.fst :=
  alignedDbMeasure_map_fst n d Q

/-- Marginal law of `Y` under `nullDbMeasure n d Q`. -/
theorem nullDbMeasure_map_snd (n d : ℕ) (Q : Measure (α × β)) [IsFiniteMeasure Q] :
    (nullDbMeasure n d Q).map Prod.snd =
      Measure.pi fun _ : Fin n ↦ Measure.pi fun _ : Fin d ↦ Q.map Prod.snd :=
  alignedDbMeasure_map_snd n d Q

/-- `alignedDbMeasure` preserves absolute continuity between `σ`-finite laws on `α × β`. -/
theorem alignedDbMeasure_absolutelyContinuous (n d : ℕ) {P Q : Measure (α × β)}
    [SigmaFinite P] [SigmaFinite Q] (h : P ≪ Q) :
    alignedDbMeasure n d P ≪ alignedDbMeasure n d Q :=
  (Measure.AbsolutelyContinuous.pi fun _ ↦
    Measure.AbsolutelyContinuous.pi fun _ ↦ h).map (rowPairToDbPair α β n d).measurable

/-- Any row permutation `rowPermuteDb σ` preserves `nullDbMeasure n d (μX.prod μY)`. -/
theorem measurePreserving_rowPermuteDb_nullDbMeasure (n d : ℕ) (μX : Measure α) (μY : Measure β)
    [SigmaFinite μX] [SigmaFinite μY] (σ : Equiv.Perm (Fin n)) :
    MeasurePreserving (rowPermuteDb σ)
      (nullDbMeasure n d (μX.prod μY)) (nullDbMeasure n d (μX.prod μY)) := by
  rw [nullDbMeasure_prod_eq]
  have hmpY := measurePreserving_piCongrLeft
    (fun _ : Fin n ↦ Measure.pi fun _ : Fin d ↦ μY) σ⁻¹
  have hmp := (MeasurePreserving.id
    (Measure.pi fun _ : Fin n ↦ Measure.pi fun _ : Fin d ↦ μX)).prod hmpY
  have hfun : Prod.map id (⇑(MeasurableEquiv.piCongrLeft
      (fun _ : Fin n ↦ Fin d → β) σ⁻¹)) =
      ⇑(rowPermuteDb (α := α) (β := β) (n := n) (d := d) σ) := by
    funext ⟨X, Y⟩; ext i j
    · rfl
    · simpa [MeasurableEquiv.coe_piCongrLeft] using
        congrFun (Equiv.piCongrLeft_apply_apply (fun _ : Fin n ↦ Fin d → β) σ⁻¹ Y (σ i)) j
  rwa [hfun] at hmp

/-- Alternative-hypothesis distribution `P_{H_1 | σ}` under latent row permutation `σ`, so that
`(X_i, Y_{σ i})_i` are i.i.d. draws from `P^{⊗ d}`. -/
noncomputable def altDbMeasure (n d : ℕ) (P : Measure (α × β)) (σ : Equiv.Perm (Fin n)) :
    Measure (DbPair α β n d) :=
  (alignedDbMeasure n d P).map (rowPermuteDb σ⁻¹)

/-- Definitional unfolding of `altDbMeasure`. -/
theorem altDbMeasure_def (n d : ℕ) (P : Measure (α × β)) (σ : Equiv.Perm (Fin n)) :
    altDbMeasure n d P σ = (alignedDbMeasure n d P).map (rowPermuteDb σ⁻¹) := rfl

/-- At `σ = 1`, `altDbMeasure n d P 1` equals `alignedDbMeasure n d P`. -/
@[simp]
theorem altDbMeasure_one (n d : ℕ) (P : Measure (α × β)) :
    altDbMeasure n d P 1 = alignedDbMeasure n d P := by
  rw [altDbMeasure_def, inv_one, rowPermuteDb_one]
  exact Measure.map_id

/-- `altDbMeasure n d P σ` is a probability measure whenever `P` is. -/
instance isProbabilityMeasure_altDbMeasure (n d : ℕ) (P : Measure (α × β))
    [IsProbabilityMeasure P] (σ : Equiv.Perm (Fin n)) :
    IsProbabilityMeasure (altDbMeasure n d P σ) :=
  (Measure.isProbabilityMeasure_map_iff (rowPermuteDb σ⁻¹).measurable.aemeasurable).mpr
    inferInstance

/-- `altDbMeasure n d P σ` is a finite measure whenever `P` is. -/
instance isFiniteMeasure_altDbMeasure (n d : ℕ) (P : Measure (α × β)) [IsFiniteMeasure P]
    (σ : Equiv.Perm (Fin n)) : IsFiniteMeasure (altDbMeasure n d P σ) :=
  Measure.isFiniteMeasure_map _ _

/-- `altDbMeasure n d P σ` is `σ`-finite whenever `P` is. -/
instance sigmaFinite_altDbMeasure (n d : ℕ) (P : Measure (α × β)) [SigmaFinite P]
    (σ : Equiv.Perm (Fin n)) : SigmaFinite (altDbMeasure n d P σ) :=
  (rowPermuteDb σ⁻¹).measurableEmbedding.sigmaFinite_map

/-- Applying `rowPermuteDb τ` to `altDbMeasure n d P σ` shifts the latent permutation to
`τ⁻¹ * σ`. -/
theorem map_rowPermuteDb_altDbMeasure_comp (n d : ℕ) (P : Measure (α × β))
    (σ τ : Equiv.Perm (Fin n)) :
    (altDbMeasure n d P σ).map (rowPermuteDb τ) = altDbMeasure n d P (τ⁻¹ * σ) := by
  rw [altDbMeasure_def, altDbMeasure_def,
    Measure.map_map (rowPermuteDb τ).measurable (rowPermuteDb σ⁻¹).measurable]
  have hcomp : ⇑(rowPermuteDb (α := α) (β := β) (n := n) (d := d) τ) ∘ ⇑(rowPermuteDb σ⁻¹) =
      ⇑(rowPermuteDb (α := α) (β := β) (n := n) (d := d) (τ⁻¹ * σ)⁻¹) := by
    ext ⟨X, Y⟩ i j <;> simp [Equiv.Perm.mul_apply]
  rw [hcomp]

/-- Un-permuting the second database by `σ` under `altDbMeasure n d P σ` recovers
`alignedDbMeasure n d P`, i.e., `(X_i, Y_{σ i})_i ~ P^{⊗ d}`. -/
@[simp]
theorem map_rowPermuteDb_altDbMeasure (n d : ℕ) (P : Measure (α × β)) (σ : Equiv.Perm (Fin n)) :
    (altDbMeasure n d P σ).map (rowPermuteDb σ) = alignedDbMeasure n d P := by
  rw [map_rowPermuteDb_altDbMeasure_comp, inv_mul_cancel, altDbMeasure_one]

/-- Marginal law of `X` under `altDbMeasure n d P σ` when `P.map Prod.fst = μX`. -/
theorem altDbMeasure_map_fst (n d : ℕ) {P : Measure (α × β)} [IsFiniteMeasure P]
    {μX : Measure α} (hX : P.map Prod.fst = μX) (σ : Equiv.Perm (Fin n)) :
    (altDbMeasure n d P σ).map Prod.fst =
      Measure.pi fun _ : Fin n ↦ Measure.pi fun _ : Fin d ↦ μX := by
  rw [altDbMeasure_def, Measure.map_map measurable_fst (rowPermuteDb σ⁻¹).measurable]
  have hfst : Prod.fst ∘ ⇑(rowPermuteDb (α := α) (β := β) (n := n) (d := d) σ⁻¹) = Prod.fst := rfl
  rw [hfst, alignedDbMeasure_map_fst, hX]

/-- Marginal law of `Y` under `altDbMeasure n d P σ` when `P.map Prod.snd = μY`. -/
theorem altDbMeasure_map_snd (n d : ℕ) {P : Measure (α × β)} [IsFiniteMeasure P]
    {μY : Measure β} (hY : P.map Prod.snd = μY) (σ : Equiv.Perm (Fin n)) :
    (altDbMeasure n d P σ).map Prod.snd =
      Measure.pi fun _ : Fin n ↦ Measure.pi fun _ : Fin d ↦ μY := by
  have : IsFiniteMeasure μY := hY ▸ inferInstance
  rw [altDbMeasure_def, Measure.map_map measurable_snd (rowPermuteDb σ⁻¹).measurable]
  have hsnd : Prod.snd ∘ ⇑(rowPermuteDb (α := α) (β := β) (n := n) (d := d) σ⁻¹) =
      ⇑(MeasurableEquiv.piCongrLeft (fun _ : Fin n ↦ Fin d → β) σ) ∘ Prod.snd := by
    funext ⟨X, Y⟩; ext i j
    simpa [MeasurableEquiv.coe_piCongrLeft] using
      (congrFun (Equiv.piCongrLeft_apply_apply (fun _ : Fin n ↦ Fin d → β) σ Y (σ⁻¹ i)) j).symm
  rw [hsnd, ← Measure.map_map
    (MeasurableEquiv.piCongrLeft (fun _ : Fin n ↦ Fin d → β) σ).measurable measurable_snd,
    alignedDbMeasure_map_snd, hY]
  exact (measurePreserving_piCongrLeft
    (fun _ : Fin n ↦ Measure.pi fun _ : Fin d ↦ μY) σ).map_eq

/-- If `P ≪ μX.prod μY`, then `altDbMeasure n d P σ ≪ nullDbMeasure n d (μX.prod μY)`. -/
theorem altDbMeasure_absolutelyContinuous (n d : ℕ) {P : Measure (α × β)} {μX : Measure α}
    {μY : Measure β} [SigmaFinite P] [SigmaFinite μX] [SigmaFinite μY]
    (σ : Equiv.Perm (Fin n)) (hP : P ≪ μX.prod μY) :
    altDbMeasure n d P σ ≪ nullDbMeasure n d (μX.prod μY) := by
  rw [altDbMeasure_def,
    ← (measurePreserving_rowPermuteDb_nullDbMeasure n d μX μY σ⁻¹).map_eq]
  exact (alignedDbMeasure_absolutelyContinuous n d hP).map (rowPermuteDb σ⁻¹).measurable

/-- Uniform mixture alternative distribution `P_{H_1} = E_{σ ~ Unif(S_n)}[P_{H_1 | σ}]`. -/
noncomputable def avgAltDbMeasure (n d : ℕ) (P : Measure (α × β)) : Measure (DbPair α β n d) :=
  ((n.factorial : ℝ≥0∞)⁻¹) • ∑ σ : Equiv.Perm (Fin n), altDbMeasure n d P σ

/-- Definitional unfolding of `avgAltDbMeasure`. -/
theorem avgAltDbMeasure_def (n d : ℕ) (P : Measure (α × β)) :
    avgAltDbMeasure n d P =
      ((n.factorial : ℝ≥0∞)⁻¹) • ∑ σ : Equiv.Perm (Fin n), altDbMeasure n d P σ := rfl

/-- Evaluation of `avgAltDbMeasure` in `ℝ≥0∞` on any set `s`. -/
theorem avgAltDbMeasure_apply (n d : ℕ) (P : Measure (α × β)) (s : Set (DbPair α β n d)) :
    avgAltDbMeasure n d P s =
      (n.factorial : ℝ≥0∞)⁻¹ * ∑ σ : Equiv.Perm (Fin n), altDbMeasure n d P σ s := by
  rw [avgAltDbMeasure_def, smul_apply, smul_eq_mul, ← Measure.sum_fintype,
    Measure.sum_apply_of_countable, tsum_fintype]

/-- Real-valued evaluation of `avgAltDbMeasure` as the uniform average over `Equiv.Perm (Fin n)`
when `P` is a finite measure. -/
theorem avgAltDbMeasure_real_apply (n d : ℕ) (P : Measure (α × β)) [IsFiniteMeasure P]
    (s : Set (DbPair α β n d)) :
    (avgAltDbMeasure n d P).real s =
      (n.factorial : ℝ)⁻¹ * ∑ σ : Equiv.Perm (Fin n), (altDbMeasure n d P σ).real s := by
  rw [measureReal_def, avgAltDbMeasure_apply, ENNReal.toReal_mul, ENNReal.toReal_inv,
    ENNReal.toReal_natCast, ENNReal.toReal_sum fun σ _ ↦ measure_ne_top _ _]
  rfl

/-- `avgAltDbMeasure n d P` is a probability measure whenever `P` is. -/
instance isProbabilityMeasure_avgAltDbMeasure (n d : ℕ) (P : Measure (α × β))
    [IsProbabilityMeasure P] : IsProbabilityMeasure (avgAltDbMeasure n d P) := by
  refine ⟨?_⟩
  rw [avgAltDbMeasure_apply]
  simp only [measure_univ, Finset.sum_const, Finset.card_univ, Fintype.card_perm,
    Fintype.card_fin, nsmul_eq_mul, mul_one]
  exact ENNReal.inv_mul_cancel (Nat.cast_ne_zero.mpr (Nat.factorial_pos n).ne')
    (ENNReal.natCast_ne_top _)

/-- `avgAltDbMeasure n d P` is a finite measure whenever `P` is. -/
instance isFiniteMeasure_avgAltDbMeasure (n d : ℕ) (P : Measure (α × β))
    [IsFiniteMeasure P] : IsFiniteMeasure (avgAltDbMeasure n d P) := by
  refine ⟨?_⟩
  rw [avgAltDbMeasure_apply]
  exact ENNReal.mul_lt_top (ENNReal.inv_lt_top.mpr (by simpa using Nat.factorial_pos n))
    (ENNReal.sum_lt_top.mpr fun σ _ ↦ measure_lt_top (altDbMeasure n d P σ) Set.univ)

/-- `avgAltDbMeasure n d P` is `σ`-finite whenever `P` is. -/
instance sigmaFinite_avgAltDbMeasure (n d : ℕ) (P : Measure (α × β)) [SigmaFinite P] :
    SigmaFinite (avgAltDbMeasure n d P) := by
  have : SigmaFinite (∑ σ : Equiv.Perm (Fin n), altDbMeasure n d P σ) := by
    rw [← Measure.sum_fintype]; infer_instance
  refine ⟨⟨⟨spanningSets (∑ σ : Equiv.Perm (Fin n), altDbMeasure n d P σ),
    fun _ ↦ trivial, fun i ↦ ?_, iUnion_spanningSets _⟩⟩⟩
  rw [avgAltDbMeasure_def, smul_apply, smul_eq_mul]
  exact ENNReal.mul_lt_top (ENNReal.inv_lt_top.mpr (by simpa using Nat.factorial_pos n))
    (measure_spanningSets_lt_top _ i)

private lemma measure_map_finset_sum {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {ι : Type*} (s : Finset ι) (μ : ι → Measure X) {f : X → Y} (hf : Measurable f) :
    (∑ i ∈ s, μ i).map f = ∑ i ∈ s, (μ i).map f := by
  simp_rw [← Measure.mapₗ_apply_of_measurable hf]
  exact map_sum (Measure.mapₗ f) μ s

/-- Marginal law of `X` under `avgAltDbMeasure n d P` when `P.map Prod.fst = μX`. -/
theorem avgAltDbMeasure_map_fst (n d : ℕ) {P : Measure (α × β)} [IsFiniteMeasure P]
    {μX : Measure α} (hX : P.map Prod.fst = μX) :
    (avgAltDbMeasure n d P).map Prod.fst =
      Measure.pi fun _ : Fin n ↦ Measure.pi fun _ : Fin d ↦ μX := by
  rw [avgAltDbMeasure_def, Measure.map_smul _ measurable_fst.aemeasurable,
    measure_map_finset_sum Finset.univ _ measurable_fst]
  simp_rw [altDbMeasure_map_fst n d hX, Finset.sum_const, Finset.card_univ, Fintype.card_perm,
    Fintype.card_fin]
  change ((n.factorial : ℝ≥0∞)⁻¹) • (n.factorial •
      Measure.pi fun _ : Fin n ↦ Measure.pi fun _ : Fin d ↦ μX) = _
  rw [← smul_one_smul ℝ≥0∞ n.factorial, smul_smul, nsmul_eq_mul, mul_one,
    ENNReal.inv_mul_cancel (Nat.cast_ne_zero.mpr (Nat.factorial_pos n).ne')
      (ENNReal.natCast_ne_top _), one_smul]

/-- Marginal law of `Y` under `avgAltDbMeasure n d P` when `P.map Prod.snd = μY`. -/
theorem avgAltDbMeasure_map_snd (n d : ℕ) {P : Measure (α × β)} [IsFiniteMeasure P]
    {μY : Measure β} (hY : P.map Prod.snd = μY) :
    (avgAltDbMeasure n d P).map Prod.snd =
      Measure.pi fun _ : Fin n ↦ Measure.pi fun _ : Fin d ↦ μY := by
  rw [avgAltDbMeasure_def, Measure.map_smul _ measurable_snd.aemeasurable,
    measure_map_finset_sum Finset.univ _ measurable_snd]
  simp_rw [altDbMeasure_map_snd n d hY, Finset.sum_const, Finset.card_univ, Fintype.card_perm,
    Fintype.card_fin]
  change ((n.factorial : ℝ≥0∞)⁻¹) • (n.factorial •
      Measure.pi fun _ : Fin n ↦ Measure.pi fun _ : Fin d ↦ μY) = _
  rw [← smul_one_smul ℝ≥0∞ n.factorial, smul_smul, nsmul_eq_mul, mul_one,
    ENNReal.inv_mul_cancel (Nat.cast_ne_zero.mpr (Nat.factorial_pos n).ne')
      (ENNReal.natCast_ne_top _), one_smul]

/-- If `P ≪ μX.prod μY`, then `avgAltDbMeasure n d P ≪ nullDbMeasure n d (μX.prod μY)`. -/
theorem avgAltDbMeasure_absolutelyContinuous (n d : ℕ) {P : Measure (α × β)} {μX : Measure α}
    {μY : Measure β} [SigmaFinite P] [SigmaFinite μX] [SigmaFinite μY]
    (hP : P ≪ μX.prod μY) :
    avgAltDbMeasure n d P ≪ nullDbMeasure n d (μX.prod μY) := by
  rw [avgAltDbMeasure_def, ← Measure.sum_fintype]
  exact (Measure.absolutelyContinuous_sum_left fun σ ↦
    altDbMeasure_absolutelyContinuous n d σ hP).smul_left _

end Measures

/-! ### Tests, worst-case risk, minimax risk, and average risk -/

section Risks
variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]

/-- Worst-case risk `R(φ)` of a deterministic test `φ : DbPair α β n d → Fin 2`. -/
noncomputable def worstCaseRisk (n d : ℕ) (Q P : Measure (α × β))
    (φ : DbPair α β n d → Fin 2) : ℝ :=
  (nullDbMeasure n d Q).real {z | φ z = 1} +
    (Finset.univ : Finset (Equiv.Perm (Fin n))).sup' Finset.univ_nonempty
      fun σ ↦ (altDbMeasure n d P σ).real {z | φ z = 0}

/-- Definitional unfolding of `worstCaseRisk`. -/
theorem worstCaseRisk_def (n d : ℕ) (Q P : Measure (α × β)) (φ : DbPair α β n d → Fin 2) :
    worstCaseRisk n d Q P φ =
      (nullDbMeasure n d Q).real {z | φ z = 1} +
        (Finset.univ : Finset (Equiv.Perm (Fin n))).sup' Finset.univ_nonempty
          fun σ ↦ (altDbMeasure n d P σ).real {z | φ z = 0} := rfl

/-- `worstCaseRisk` is always nonnegative. -/
theorem worstCaseRisk_nonneg (n d : ℕ) (Q P : Measure (α × β))
    (φ : DbPair α β n d → Fin 2) : 0 ≤ worstCaseRisk n d Q P φ := by
  rw [worstCaseRisk_def]
  exact add_nonneg measureReal_nonneg
    (Finset.le_sup'_of_le _ (Finset.mem_univ (1 : Equiv.Perm (Fin n))) measureReal_nonneg)

/-- For probability measures `Q` and `P`, `worstCaseRisk` is at most `2`. -/
theorem worstCaseRisk_le_two (n d : ℕ) (Q P : Measure (α × β))
    [IsProbabilityMeasure Q] [IsProbabilityMeasure P] (φ : DbPair α β n d → Fin 2) :
    worstCaseRisk n d Q P φ ≤ 2 := by
  have h1 : (nullDbMeasure n d Q).real {z | φ z = 1} ≤ 1 := measureReal_le_one
  have h2 : (Finset.univ : Finset (Equiv.Perm (Fin n))).sup' Finset.univ_nonempty
      (fun σ ↦ (altDbMeasure n d P σ).real {z | φ z = 0}) ≤ 1 :=
    Finset.sup'_le _ _ fun _ _ ↦ measureReal_le_one
  rw [worstCaseRisk_def]
  linarith

/-- The constant-`0` test has worst-case risk `1` whenever `P` is a probability measure. -/
theorem worstCaseRisk_const_zero (n d : ℕ) (Q P : Measure (α × β)) [IsProbabilityMeasure P] :
    worstCaseRisk n d Q P (fun _ ↦ 0) = 1 := by
  rw [worstCaseRisk_def]
  have h0 : {z : DbPair α β n d | (0 : Fin 2) = 1} = ∅ := Set.ext fun _ ↦ by simp
  have h1 : {z : DbPair α β n d | (0 : Fin 2) = 0} = Set.univ := Set.ext fun _ ↦ by simp
  rw [h0, h1, measureReal_empty, zero_add]
  simp_rw [probReal_univ]
  exact Finset.sup'_const (Finset.univ_nonempty (α := Equiv.Perm (Fin n))) (1 : ℝ)

/-- The constant-`1` test has worst-case risk `1` whenever `Q` is a probability measure. -/
theorem worstCaseRisk_const_one (n d : ℕ) (Q P : Measure (α × β)) [IsProbabilityMeasure Q] :
    worstCaseRisk n d Q P (fun _ ↦ 1) = 1 := by
  rw [worstCaseRisk_def]
  have h0 : {z : DbPair α β n d | (1 : Fin 2) = 1} = Set.univ := Set.ext fun _ ↦ by simp
  have h1 : {z : DbPair α β n d | (1 : Fin 2) = 0} = ∅ := Set.ext fun _ ↦ by simp
  rw [h0, h1, probReal_univ]
  simp_rw [measureReal_empty]
  rw [Finset.sup'_const (Finset.univ_nonempty (α := Equiv.Perm (Fin n))) (0 : ℝ), add_zero]

private lemma worstCaseRisk_set_nonempty (n d : ℕ) (Q P : Measure (α × β)) :
    {r : ℝ | ∃ φ : DbPair α β n d → Fin 2, Measurable φ ∧ r = worstCaseRisk n d Q P φ}.Nonempty :=
  ⟨worstCaseRisk n d Q P (fun _ ↦ 0), fun _ ↦ 0, measurable_const, rfl⟩

private lemma worstCaseRisk_set_bddBelow (n d : ℕ) (Q P : Measure (α × β)) :
    BddBelow {r : ℝ | ∃ φ : DbPair α β n d → Fin 2, Measurable φ ∧ r = worstCaseRisk n d Q P φ} :=
  ⟨0, by rintro _ ⟨φ, _, rfl⟩; exact worstCaseRisk_nonneg n d Q P φ⟩

/-- Minimax risk `R^\star`, the infimum of `worstCaseRisk n d Q P φ` over all measurable
deterministic tests `φ : DbPair α β n d → Fin 2`. -/
noncomputable def minimaxRisk (n d : ℕ) (Q P : Measure (α × β)) : ℝ :=
  sInf {r : ℝ | ∃ φ : DbPair α β n d → Fin 2, Measurable φ ∧ r = worstCaseRisk n d Q P φ}

/-- Definitional unfolding of `minimaxRisk`. -/
theorem minimaxRisk_def (n d : ℕ) (Q P : Measure (α × β)) :
    minimaxRisk n d Q P =
      sInf {r : ℝ | ∃ φ : DbPair α β n d → Fin 2, Measurable φ ∧ r = worstCaseRisk n d Q P φ} := rfl

/-- `minimaxRisk` is always nonnegative. -/
theorem minimaxRisk_nonneg (n d : ℕ) (Q P : Measure (α × β)) : 0 ≤ minimaxRisk n d Q P :=
  le_csInf (worstCaseRisk_set_nonempty n d Q P) fun _ ⟨φ, _, hφ⟩ ↦
    hφ ▸ worstCaseRisk_nonneg n d Q P φ

/-- For any measurable test `φ`, `minimaxRisk n d Q P ≤ worstCaseRisk n d Q P φ`. -/
theorem minimaxRisk_le_worstCaseRisk (n d : ℕ) (Q P : Measure (α × β))
    {φ : DbPair α β n d → Fin 2} (hφ : Measurable φ) :
    minimaxRisk n d Q P ≤ worstCaseRisk n d Q P φ :=
  csInf_le (worstCaseRisk_set_bddBelow n d Q P) ⟨φ, hφ, rfl⟩

/-- Whenever `P` is a probability measure, `minimaxRisk n d Q P ≤ 1`. -/
theorem minimaxRisk_le_one (n d : ℕ) (Q P : Measure (α × β)) [IsProbabilityMeasure P] :
    minimaxRisk n d Q P ≤ 1 :=
  (minimaxRisk_le_worstCaseRisk n d Q P measurable_const).trans_eq
    (worstCaseRisk_const_zero n d Q P)

/-- Average/Bayesian risk `\bar{R}(φ)` under a uniform prior on `Equiv.Perm (Fin n)`. -/
noncomputable def avgRisk (n d : ℕ) (Q P : Measure (α × β)) (φ : DbPair α β n d → Fin 2) : ℝ :=
  (nullDbMeasure n d Q).real {z | φ z = 1} + (avgAltDbMeasure n d P).real {z | φ z = 0}

/-- Definitional unfolding of `avgRisk`. -/
theorem avgRisk_def (n d : ℕ) (Q P : Measure (α × β)) (φ : DbPair α β n d → Fin 2) :
    avgRisk n d Q P φ =
      (nullDbMeasure n d Q).real {z | φ z = 1} + (avgAltDbMeasure n d P).real {z | φ z = 0} := rfl

/-- `avgRisk` is always nonnegative. -/
theorem avgRisk_nonneg (n d : ℕ) (Q P : Measure (α × β)) (φ : DbPair α β n d → Fin 2) :
    0 ≤ avgRisk n d Q P φ :=
  add_nonneg measureReal_nonneg measureReal_nonneg

/-- For any finite measure `P` and test `φ`, `avgRisk n d Q P φ ≤ worstCaseRisk n d Q P φ`. -/
theorem avgRisk_le_worstCaseRisk (n d : ℕ) (Q P : Measure (α × β)) [IsFiniteMeasure P]
    (φ : DbPair α β n d → Fin 2) :
    avgRisk n d Q P φ ≤ worstCaseRisk n d Q P φ := by
  rw [avgRisk_def, worstCaseRisk_def, add_le_add_iff_left, avgAltDbMeasure_real_apply]
  set M := (Finset.univ : Finset (Equiv.Perm (Fin n))).sup' Finset.univ_nonempty
    fun σ ↦ (altDbMeasure n d P σ).real {z | φ z = 0}
  have hsum_le : ∑ σ : Equiv.Perm (Fin n), (altDbMeasure n d P σ).real {z | φ z = 0} ≤
      (n.factorial : ℝ) * M := by
    calc ∑ σ : Equiv.Perm (Fin n), (altDbMeasure n d P σ).real {z | φ z = 0}
        ≤ ∑ _σ : Equiv.Perm (Fin n), M := Finset.sum_le_sum fun σ _ ↦
            Finset.le_sup' (fun τ ↦ (altDbMeasure n d P τ).real {z | φ z = 0}) (Finset.mem_univ σ)
      _ = (n.factorial : ℝ) * M := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
              nsmul_eq_mul]
  have hpos : (0 : ℝ) < (n.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos n)
  calc (n.factorial : ℝ)⁻¹ *
          ∑ σ : Equiv.Perm (Fin n), (altDbMeasure n d P σ).real {z | φ z = 0}
      ≤ (n.factorial : ℝ)⁻¹ * ((n.factorial : ℝ) * M) :=
          mul_le_mul_of_nonneg_left hsum_le (inv_nonneg.mpr hpos.le)
    _ = M := by rw [← mul_assoc, inv_mul_cancel₀ hpos.ne', one_mul]

private lemma avgRisk_set_nonempty (n d : ℕ) (Q P : Measure (α × β)) :
    {r : ℝ | ∃ φ : DbPair α β n d → Fin 2, Measurable φ ∧ r = avgRisk n d Q P φ}.Nonempty :=
  ⟨avgRisk n d Q P (fun _ ↦ 0), fun _ ↦ 0, measurable_const, rfl⟩

private lemma avgRisk_set_bddBelow (n d : ℕ) (Q P : Measure (α × β)) :
    BddBelow {r : ℝ | ∃ φ : DbPair α β n d → Fin 2, Measurable φ ∧ r = avgRisk n d Q P φ} :=
  ⟨0, by rintro _ ⟨φ, _, rfl⟩; exact avgRisk_nonneg n d Q P φ⟩

/-- Optimal average/Bayesian risk `\bar{R}^\star`, the infimum of `avgRisk n d Q P φ` over all
measurable deterministic tests `φ : DbPair α β n d → Fin 2`. -/
noncomputable def minAvgRisk (n d : ℕ) (Q P : Measure (α × β)) : ℝ :=
  sInf {r : ℝ | ∃ φ : DbPair α β n d → Fin 2, Measurable φ ∧ r = avgRisk n d Q P φ}

/-- Definitional unfolding of `minAvgRisk`. -/
theorem minAvgRisk_def (n d : ℕ) (Q P : Measure (α × β)) :
    minAvgRisk n d Q P =
      sInf {r : ℝ | ∃ φ : DbPair α β n d → Fin 2, Measurable φ ∧ r = avgRisk n d Q P φ} := rfl

/-- `minAvgRisk` is always nonnegative. -/
theorem minAvgRisk_nonneg (n d : ℕ) (Q P : Measure (α × β)) : 0 ≤ minAvgRisk n d Q P :=
  le_csInf (avgRisk_set_nonempty n d Q P) fun _ ⟨φ, _, hφ⟩ ↦ hφ ▸ avgRisk_nonneg n d Q P φ

/-- For any measurable test `φ`, `minAvgRisk n d Q P ≤ avgRisk n d Q P φ`. -/
theorem minAvgRisk_le_avgRisk (n d : ℕ) (Q P : Measure (α × β)) {φ : DbPair α β n d → Fin 2}
    (hφ : Measurable φ) : minAvgRisk n d Q P ≤ avgRisk n d Q P φ :=
  csInf_le (avgRisk_set_bddBelow n d Q P) ⟨φ, hφ, rfl⟩

/-- For any finite measure `P`, `minAvgRisk n d Q P ≤ minimaxRisk n d Q P`. -/
theorem minAvgRisk_le_minimaxRisk (n d : ℕ) (Q P : Measure (α × β)) [IsFiniteMeasure P] :
    minAvgRisk n d Q P ≤ minimaxRisk n d Q P :=
  le_csInf (worstCaseRisk_set_nonempty n d Q P) fun _ ⟨φ, hφ, hr⟩ ↦
    hr ▸ (minAvgRisk_le_avgRisk n d Q P hφ).trans (avgRisk_le_worstCaseRisk n d Q P φ)

private lemma set_eq_one_compl_eq_zero {X : Type*} (φ : X → Fin 2) :
    {z | φ z = 1}ᶜ = {z | φ z = 0} := by
  ext z; simp only [mem_compl_iff, mem_ofPred_eq, Fin.ext_iff]; have := (φ z).isLt; omega

private lemma avgRisk_eq_errorSum_indicator (n d : ℕ) (Q P : Measure (α × β))
    [IsProbabilityMeasure P] {φ : DbPair α β n d → Fin 2} (hφ : Measurable φ) :
    avgRisk n d Q P φ =
      testPower ({z | φ z = 1}.indicator 1) (nullDbMeasure n d Q) +
        (1 - testPower ({z | φ z = 1}.indicator 1) (avgAltDbMeasure n d P)) := by
  have hm : MeasurableSet {z | φ z = 1} := hφ (measurableSet_singleton 1)
  rw [avgRisk_def, testPower_indicator_one hm, testPower_indicator_one hm,
    ← probReal_compl_eq_one_sub hm, set_eq_one_compl_eq_zero]

/-- **Kraft--Le Cam total-variation identity**: for probability measures `Q` and `P`, the optimal
average risk equals `1 - probTvDist (nullDbMeasure n d Q) (avgAltDbMeasure n d P)`. -/
theorem minAvgRisk_eq_one_sub_probTvDist (n d : ℕ) (Q P : Measure (α × β))
    [IsProbabilityMeasure Q] [IsProbabilityMeasure P] :
    minAvgRisk n d Q P = 1 - probTvDist (nullDbMeasure n d Q) (avgAltDbMeasure n d P) := by
  set P₀ := nullDbMeasure n d Q
  set P₁ := avgAltDbMeasure n d P
  have hklc := errorSum_npTest_one_zero_eq_one_sub_half_tvDist P₀ P₁
  rw [← probTvDist_def] at hklc
  refine le_antisymm ?_ ?_
  · let AStar : Set (DbPair α β n d) :=
      {z | (P₀.rnDeriv (P₀ + P₁) z).toReal < (P₁.rnDeriv (P₀ + P₁) z).toReal}
    have hAStar : MeasurableSet AStar :=
      measurableSet_lt (Measure.measurable_rnDeriv P₀ (P₀ + P₁)).ennreal_toReal
        (Measure.measurable_rnDeriv P₁ (P₀ + P₁)).ennreal_toReal
    let φStar : DbPair α β n d → Fin 2 := fun z ↦
      @ite _ (z ∈ AStar) (Classical.propDecidable (z ∈ AStar)) 1 0
    have hφStar : Measurable φStar := Measurable.ite hAStar measurable_const measurable_const
    have hset1 : {z | φStar z = 1} = AStar := by
      ext z; dsimp [φStar]; split_ifs with hz <;> simp [hz]
    have hind_eq : AStar.indicator (1 : DbPair α β n d → ℝ) = npTest P₀ P₁ 1 0 := by
      ext z; rw [npTest_apply]
      by_cases hz : z ∈ AStar
      · have hlt : 1 * (P₀.rnDeriv (P₀ + P₁) z).toReal < (P₁.rnDeriv (P₀ + P₁) z).toReal := by
          simpa [AStar] using hz
        rw [indicator_of_mem hz, Pi.one_apply, ite_eq_left hlt]
      · have hlt : ¬ 1 * (P₀.rnDeriv (P₀ + P₁) z).toReal <
            (P₁.rnDeriv (P₀ + P₁) z).toReal := by
          simpa [AStar] using hz
        rw [indicator_of_notMem hz, ite_eq_right hlt]; split_ifs <;> rfl
    have hrisk : avgRisk n d Q P φStar = 1 - probTvDist P₀ P₁ := by
      rw [avgRisk_eq_errorSum_indicator n d Q P hφStar, hset1, hind_eq, hklc]
    exact (minAvgRisk_le_avgRisk n d Q P hφStar).trans_eq hrisk
  · refine le_csInf (avgRisk_set_nonempty n d Q P) ?_
    rintro _ ⟨φ, hφ, rfl⟩
    rw [avgRisk_eq_errorSum_indicator n d Q P hφ, ← hklc]
    exact errorSum_npTest_one_zero_le P₀ P₁
      (isRandomizedTest_indicator_one (hφ (measurableSet_singleton 1)))

/-- Total-variation lower bound on minimax risk:
`1 - probTvDist (nullDbMeasure n d Q) (avgAltDbMeasure n d P) ≤ minimaxRisk n d Q P`. -/
theorem one_sub_probTvDist_le_minimaxRisk (n d : ℕ) (Q P : Measure (α × β))
    [IsProbabilityMeasure Q] [IsProbabilityMeasure P] :
    1 - probTvDist (nullDbMeasure n d Q) (avgAltDbMeasure n d P) ≤ minimaxRisk n d Q P :=
  (minAvgRisk_eq_one_sub_probTvDist n d Q P).symm.trans_le (minAvgRisk_le_minimaxRisk n d Q P)

end Risks

/-! ### Strong and weak detection admissibility and total-variation bounds -/

section AdmissibilityAndTV
variable {α β : ℕ → Type*} [∀ k, MeasurableSpace (α k)] [∀ k, MeasurableSpace (β k)]

/-- A sequence `(Q_k, P_k, n_k, d_k)` is admissible for strong detection if
`minimaxRisk (n k) (d k) (Q k) (P k) → 0` as `k → ∞`. -/
def IsStrongDetectionAdmissible (n d : ℕ → ℕ) (Q P : ∀ k, Measure (α k × β k)) : Prop :=
  Filter.Tendsto (fun k ↦ minimaxRisk (n k) (d k) (Q k) (P k)) Filter.atTop (𝓝 0)

/-- Definitional unfolding of `IsStrongDetectionAdmissible`. -/
theorem isStrongDetectionAdmissible_def (n d : ℕ → ℕ) (Q P : ∀ k, Measure (α k × β k)) :
    IsStrongDetectionAdmissible n d Q P =
      Filter.Tendsto (fun k ↦ minimaxRisk (n k) (d k) (Q k) (P k)) Filter.atTop (𝓝 0) := rfl

/-- Characterization of `IsStrongDetectionAdmissible`. -/
@[simp, grind =]
theorem isStrongDetectionAdmissible_iff (n d : ℕ → ℕ) (Q P : ∀ k, Measure (α k × β k)) :
    IsStrongDetectionAdmissible n d Q P ↔
      Filter.Tendsto (fun k ↦ minimaxRisk (n k) (d k) (Q k) (P k)) Filter.atTop (𝓝 0) := Iff.rfl

/-- A sequence `(Q_k, P_k, n_k, d_k)` is admissible for weak detection if
`limsup_{k → ∞} minimaxRisk (n k) (d k) (Q k) (P k) < 1`. -/
def IsWeakDetectionAdmissible (n d : ℕ → ℕ) (Q P : ∀ k, Measure (α k × β k)) : Prop :=
  Filter.limsup (fun k ↦ minimaxRisk (n k) (d k) (Q k) (P k)) Filter.atTop < 1

/-- Definitional unfolding of `IsWeakDetectionAdmissible`. -/
theorem isWeakDetectionAdmissible_def (n d : ℕ → ℕ) (Q P : ∀ k, Measure (α k × β k)) :
    IsWeakDetectionAdmissible n d Q P =
      (Filter.limsup (fun k ↦ minimaxRisk (n k) (d k) (Q k) (P k)) Filter.atTop < 1) := rfl

/-- Characterization of `IsWeakDetectionAdmissible`. -/
@[simp, grind =]
theorem isWeakDetectionAdmissible_iff (n d : ℕ → ℕ) (Q P : ∀ k, Measure (α k × β k)) :
    IsWeakDetectionAdmissible n d Q P ↔
      Filter.limsup (fun k ↦ minimaxRisk (n k) (d k) (Q k) (P k)) Filter.atTop < 1 := Iff.rfl

/-- Strong detection admissibility implies weak detection admissibility. -/
theorem IsStrongDetectionAdmissible.isWeakDetectionAdmissible {n d : ℕ → ℕ}
    {Q P : ∀ k, Measure (α k × β k)} (h : IsStrongDetectionAdmissible n d Q P) :
    IsWeakDetectionAdmissible n d Q P := by
  rw [isWeakDetectionAdmissible_iff, h.limsup_eq]; norm_num

/-- A sequence of measurable tests whose worst-case risks tend to `0` witnesses strong
detection admissibility. -/
theorem isStrongDetectionAdmissible_of_tendsto_worstCaseRisk {n d : ℕ → ℕ}
    {Q P : ∀ k, Measure (α k × β k)}
    {φ : ∀ k, DbPair (α k) (β k) (n k) (d k) → Fin 2} (hφ : ∀ k, Measurable (φ k))
    (h : Filter.Tendsto (fun k ↦ worstCaseRisk (n k) (d k) (Q k) (P k) (φ k))
      Filter.atTop (𝓝 0)) :
    IsStrongDetectionAdmissible n d Q P :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h
    (fun k ↦ minimaxRisk_nonneg (n k) (d k) (Q k) (P k))
    (fun k ↦ minimaxRisk_le_worstCaseRisk (n k) (d k) (Q k) (P k) (hφ k))

/-- A sequence of measurable tests with bounded worst-case risks whose `limsup` is `< 1`
witnesses weak detection admissibility. -/
theorem isWeakDetectionAdmissible_of_limsup_worstCaseRisk_lt_one_of_isBoundedUnder
    {n d : ℕ → ℕ} {Q P : ∀ k, Measure (α k × β k)}
    {φ : ∀ k, DbPair (α k) (β k) (n k) (d k) → Fin 2} (hφ : ∀ k, Measurable (φ k))
    (hbdd : Filter.IsBoundedUnder (· ≤ ·) Filter.atTop
      fun k ↦ worstCaseRisk (n k) (d k) (Q k) (P k) (φ k))
    (h : Filter.limsup (fun k ↦ worstCaseRisk (n k) (d k) (Q k) (P k) (φ k))
      Filter.atTop < 1) :
    IsWeakDetectionAdmissible n d Q P := by
  have hc : Filter.IsCoboundedUnder (· ≤ ·) Filter.atTop
      fun k ↦ minimaxRisk (n k) (d k) (Q k) (P k) :=
    Filter.isCoboundedUnder_le_of_le Filter.atTop fun k ↦
      minimaxRisk_nonneg (n k) (d k) (Q k) (P k)
  exact (Filter.limsup_le_limsup (Eventually.of_forall fun k ↦
    minimaxRisk_le_worstCaseRisk (n k) (d k) (Q k) (P k) (hφ k)) hc hbdd).trans_lt h

/-- For probability measures `Q_k` and `P_k`, a sequence of measurable tests whose worst-case
risks satisfy `limsup < 1` witnesses weak detection admissibility. -/
theorem isWeakDetectionAdmissible_of_limsup_worstCaseRisk_lt_one {n d : ℕ → ℕ}
    {Q P : ∀ k, Measure (α k × β k)}
    [∀ k, IsProbabilityMeasure (Q k)] [∀ k, IsProbabilityMeasure (P k)]
    {φ : ∀ k, DbPair (α k) (β k) (n k) (d k) → Fin 2} (hφ : ∀ k, Measurable (φ k))
    (h : Filter.limsup (fun k ↦ worstCaseRisk (n k) (d k) (Q k) (P k) (φ k))
      Filter.atTop < 1) :
    IsWeakDetectionAdmissible n d Q P :=
  isWeakDetectionAdmissible_of_limsup_worstCaseRisk_lt_one_of_isBoundedUnder hφ
    ⟨(2 : ℝ), eventually_map.mpr (Eventually.of_forall fun k ↦
      worstCaseRisk_le_two (n k) (d k) (Q k) (P k) (φ k))⟩ h

/-- If `probTvDist (nullDbMeasure ...) (avgAltDbMeasure ...) → 0`, then `minimaxRisk → 1`. -/
theorem tendsto_minimaxRisk_one_of_tendsto_probTvDist_zero {n d : ℕ → ℕ}
    {Q P : ∀ k, Measure (α k × β k)}
    [∀ k, IsProbabilityMeasure (Q k)] [∀ k, IsProbabilityMeasure (P k)]
    (htv : Filter.Tendsto
      (fun k ↦ probTvDist (nullDbMeasure (n k) (d k) (Q k)) (avgAltDbMeasure (n k) (d k) (P k)))
      Filter.atTop (𝓝 0)) :
    Filter.Tendsto (fun k ↦ minimaxRisk (n k) (d k) (Q k) (P k)) Filter.atTop (𝓝 1) := by
  have hlow : Filter.Tendsto
      (fun k ↦ 1 - probTvDist (nullDbMeasure (n k) (d k) (Q k))
        (avgAltDbMeasure (n k) (d k) (P k))) Filter.atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub htv
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le hlow tendsto_const_nhds
    (fun k ↦ one_sub_probTvDist_le_minimaxRisk (n k) (d k) (Q k) (P k))
    (fun k ↦ minimaxRisk_le_one (n k) (d k) (Q k) (P k))

/-- If `probTvDist (nullDbMeasure ...) (avgAltDbMeasure ...) → 0`, then weak detection is
impossible. -/
theorem not_isWeakDetectionAdmissible_of_tendsto_probTvDist_zero {n d : ℕ → ℕ}
    {Q P : ∀ k, Measure (α k × β k)}
    [∀ k, IsProbabilityMeasure (Q k)] [∀ k, IsProbabilityMeasure (P k)]
    (htv : Filter.Tendsto
      (fun k ↦ probTvDist (nullDbMeasure (n k) (d k) (Q k)) (avgAltDbMeasure (n k) (d k) (P k)))
      Filter.atTop (𝓝 0)) :
    ¬ IsWeakDetectionAdmissible n d Q P := by
  intro hw
  rw [isWeakDetectionAdmissible_iff,
    (tendsto_minimaxRisk_one_of_tendsto_probTvDist_zero htv).limsup_eq] at hw
  exact lt_irrefl (1 : ℝ) hw

/-- If `probTvDist (nullDbMeasure ...) (avgAltDbMeasure ...) ≤ 1 - c` eventually for some
`c > 0`, then `0 < liminf minimaxRisk`. -/
theorem pos_liminf_minimaxRisk_of_probTvDist_le {n d : ℕ → ℕ}
    {Q P : ∀ k, Measure (α k × β k)}
    [∀ k, IsProbabilityMeasure (Q k)] [∀ k, IsProbabilityMeasure (P k)]
    {c : ℝ} (hc : 0 < c)
    (htv : ∀ᶠ k in Filter.atTop,
      probTvDist (nullDbMeasure (n k) (d k) (Q k)) (avgAltDbMeasure (n k) (d k) (P k)) ≤ 1 - c) :
    0 < Filter.liminf (fun k ↦ minimaxRisk (n k) (d k) (Q k) (P k)) Filter.atTop := by
  have hcob : Filter.IsCoboundedUnder (· ≥ ·) Filter.atTop
      fun k ↦ minimaxRisk (n k) (d k) (Q k) (P k) :=
    Filter.isCoboundedUnder_ge_of_le Filter.atTop fun k ↦
      minimaxRisk_le_one (n k) (d k) (Q k) (P k)
  have hev : ∀ᶠ k in Filter.atTop, c ≤ minimaxRisk (n k) (d k) (Q k) (P k) := by
    filter_upwards [htv] with k hk
    linarith [one_sub_probTvDist_le_minimaxRisk (n k) (d k) (Q k) (P k)]
  exact hc.trans_le (Filter.le_liminf_of_le hcob hev)

/-- If `probTvDist (nullDbMeasure ...) (avgAltDbMeasure ...) ≤ 1 - c` eventually for some
`c > 0`, then strong detection is impossible. -/
theorem not_isStrongDetectionAdmissible_of_probTvDist_le {n d : ℕ → ℕ}
    {Q P : ∀ k, Measure (α k × β k)}
    [∀ k, IsProbabilityMeasure (Q k)] [∀ k, IsProbabilityMeasure (P k)]
    {c : ℝ} (hc : 0 < c)
    (htv : ∀ᶠ k in Filter.atTop,
      probTvDist (nullDbMeasure (n k) (d k) (Q k)) (avgAltDbMeasure (n k) (d k) (P k)) ≤ 1 - c) :
    ¬ IsStrongDetectionAdmissible n d Q P := by
  intro hs
  have hpos := pos_liminf_minimaxRisk_of_probTvDist_le hc htv
  rw [hs.liminf_eq] at hpos
  exact lt_irrefl (0 : ℝ) hpos

end AdmissibilityAndTV

/-! ### Second-moment and Bretagnolle--Huber impossibility bounds -/

section SecondMomentBounds

section SingleN
variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]

/-- Total-variation bound via Pearson `χ²`-divergence:
`probTvDist (nullDbMeasure n d Q) (avgAltDbMeasure n d P) ≤ (1 / 2) * √(chiSqDiv P₁ P₀).toReal`. -/
theorem probTvDist_le_half_sqrt_chiSqDiv (n d : ℕ) (Q P : Measure (α × β))
    [IsProbabilityMeasure Q] [IsProbabilityMeasure P]
    (hχ : chiSqDiv (avgAltDbMeasure n d P) (nullDbMeasure n d Q) ≠ ⊤) :
    probTvDist (nullDbMeasure n d Q) (avgAltDbMeasure n d P) ≤
      (1 / 2 : ℝ) * √(chiSqDiv (avgAltDbMeasure n d P) (nullDbMeasure n d Q)).toReal := by
  rw [probTvDist_comm, probTvDist_eq_iSup_abs_measureReal_sub]
  refine ciSup_le fun s ↦ ?_
  by_cases hs : MeasurableSet s
  · rw [ciSup_pos hs]
    simpa only [one_div] using abs_measureReal_sub_measureReal_le_half_sqrt_chiSqDiv hs hχ
  · simp [hs, Real.sqrt_nonneg]

/-- Second-moment minimax risk lower bound via `chiSqDiv`:
`1 - (1 / 2) * √(chiSqDiv P₁ P₀).toReal ≤ minimaxRisk n d Q P`. -/
theorem one_sub_half_sqrt_chiSqDiv_le_minimaxRisk (n d : ℕ) (Q P : Measure (α × β))
    [IsProbabilityMeasure Q] [IsProbabilityMeasure P]
    (hχ : chiSqDiv (avgAltDbMeasure n d P) (nullDbMeasure n d Q) ≠ ⊤) :
    1 - (1 / 2 : ℝ) * √(chiSqDiv (avgAltDbMeasure n d P) (nullDbMeasure n d Q)).toReal ≤
      minimaxRisk n d Q P := by
  linarith [probTvDist_le_half_sqrt_chiSqDiv n d Q P hχ, one_sub_probTvDist_le_minimaxRisk n d Q P]

/-- Finiteness of `chiSqDiv` when `avgAltDbMeasure ≪ nullDbMeasure` and `dP₁/dP₀` is
square-integrable under `nullDbMeasure`. -/
theorem chiSqDiv_avgAlt_ne_top_of_integrable_sq_rnDeriv (n d : ℕ) (Q P : Measure (α × β))
    [IsProbabilityMeasure Q] [IsProbabilityMeasure P]
    (hac : avgAltDbMeasure n d P ≪ nullDbMeasure n d Q)
    (hint : Integrable (fun z ↦
      ((avgAltDbMeasure n d P).rnDeriv (nullDbMeasure n d Q) z).toReal ^ 2)
      (nullDbMeasure n d Q)) :
    chiSqDiv (avgAltDbMeasure n d P) (nullDbMeasure n d Q) ≠ ⊤ := by
  set P₀ := nullDbMeasure n d Q
  set P₁ := avgAltDbMeasure n d P
  let r : DbPair α β n d → ℝ := fun z ↦ (P₁.rnDeriv P₀ z).toReal
  have hr_int : Integrable r P₀ := Measure.integrable_toReal_rnDeriv
  have hsub_eq : (fun z ↦ (r z - 1) ^ 2) = fun z ↦ r z ^ 2 - 2 * r z + 1 := by ext z; ring
  have hsq_int : Integrable (fun z ↦ (r z - 1) ^ 2) P₀ := by
    rw [hsub_eq]; exact (hint.sub (hr_int.const_mul 2)).add (integrable_const 1)
  rw [chiSqDiv_of_ac hac,
    ← ofReal_integral_eq_lintegral_ofReal hsq_int (Eventually.of_forall fun _ ↦ sq_nonneg _)]
  exact ENNReal.ofReal_ne_top

/-- Under `avgAltDbMeasure ≪ nullDbMeasure` and square-integrability of `dP₁/dP₀`,
`E_{H_0}[L_n^2] = (chiSqDiv P₁ P₀).toReal + 1`. -/
theorem integral_sq_rnDeriv_avgAlt_eq_toReal_chiSqDiv_add_one (n d : ℕ)
    (Q P : Measure (α × β)) [IsProbabilityMeasure Q] [IsProbabilityMeasure P]
    (hac : avgAltDbMeasure n d P ≪ nullDbMeasure n d Q)
    (hint : Integrable (fun z ↦
      ((avgAltDbMeasure n d P).rnDeriv (nullDbMeasure n d Q) z).toReal ^ 2)
      (nullDbMeasure n d Q)) :
    ∫ z, ((avgAltDbMeasure n d P).rnDeriv (nullDbMeasure n d Q) z).toReal ^ 2
        ∂(nullDbMeasure n d Q) =
      (chiSqDiv (avgAltDbMeasure n d P) (nullDbMeasure n d Q)).toReal + 1 :=
  integral_sq_rnDeriv_eq_toReal_chiSqDiv_add_one
    (chiSqDiv_avgAlt_ne_top_of_integrable_sq_rnDeriv n d Q P hac hint)

/-- Under `avgAltDbMeasure ≪ nullDbMeasure` and square-integrability of `dP₁/dP₀`,
`1 ≤ E_{H_0}[L_n^2]`. -/
theorem one_le_integral_sq_rnDeriv_avgAlt (n d : ℕ) (Q P : Measure (α × β))
    [IsProbabilityMeasure Q] [IsProbabilityMeasure P]
    (hac : avgAltDbMeasure n d P ≪ nullDbMeasure n d Q)
    (hint : Integrable (fun z ↦
      ((avgAltDbMeasure n d P).rnDeriv (nullDbMeasure n d Q) z).toReal ^ 2)
      (nullDbMeasure n d Q)) :
    1 ≤ ∫ z, ((avgAltDbMeasure n d P).rnDeriv (nullDbMeasure n d Q) z).toReal ^ 2
      ∂(nullDbMeasure n d Q) := by
  rw [integral_sq_rnDeriv_avgAlt_eq_toReal_chiSqDiv_add_one n d Q P hac hint]
  linarith [ENNReal.toReal_nonneg
    (a := chiSqDiv (avgAltDbMeasure n d P) (nullDbMeasure n d Q))]

/-- Second-moment total-variation bound:
`probTvDist (nullDbMeasure n d Q) (avgAltDbMeasure n d P) ≤ (1 / 2) * √(E_{H_0}[L_n^2] - 1)`. -/
theorem probTvDist_le_half_sqrt_integral_sq_rnDeriv_sub_one (n d : ℕ) (Q P : Measure (α × β))
    [IsProbabilityMeasure Q] [IsProbabilityMeasure P]
    (hac : avgAltDbMeasure n d P ≪ nullDbMeasure n d Q)
    (hint : Integrable (fun z ↦
      ((avgAltDbMeasure n d P).rnDeriv (nullDbMeasure n d Q) z).toReal ^ 2)
      (nullDbMeasure n d Q)) :
    probTvDist (nullDbMeasure n d Q) (avgAltDbMeasure n d P) ≤
      (1 / 2 : ℝ) * √(∫ z, ((avgAltDbMeasure n d P).rnDeriv (nullDbMeasure n d Q) z).toReal ^ 2
        ∂(nullDbMeasure n d Q) - 1) := by
  have hχ := chiSqDiv_avgAlt_ne_top_of_integrable_sq_rnDeriv n d Q P hac hint
  have heq := integral_sq_rnDeriv_avgAlt_eq_toReal_chiSqDiv_add_one n d Q P hac hint
  have hsub : ∫ z, ((avgAltDbMeasure n d P).rnDeriv (nullDbMeasure n d Q) z).toReal ^ 2
      ∂(nullDbMeasure n d Q) - 1 =
      (chiSqDiv (avgAltDbMeasure n d P) (nullDbMeasure n d Q)).toReal := by linarith
  rw [hsub]
  exact probTvDist_le_half_sqrt_chiSqDiv n d Q P hχ

/-- Second-moment minimax risk lower bound:
`1 - (1 / 2) * √(E_{H_0}[L_n^2] - 1) ≤ minimaxRisk n d Q P`. -/
theorem one_sub_half_sqrt_integral_sq_rnDeriv_sub_one_le_minimaxRisk (n d : ℕ)
    (Q P : Measure (α × β)) [IsProbabilityMeasure Q] [IsProbabilityMeasure P]
    (hac : avgAltDbMeasure n d P ≪ nullDbMeasure n d Q)
    (hint : Integrable (fun z ↦
      ((avgAltDbMeasure n d P).rnDeriv (nullDbMeasure n d Q) z).toReal ^ 2)
      (nullDbMeasure n d Q)) :
    1 - (1 / 2 : ℝ) * √(∫ z, ((avgAltDbMeasure n d P).rnDeriv (nullDbMeasure n d Q) z).toReal ^ 2
        ∂(nullDbMeasure n d Q) - 1) ≤
      minimaxRisk n d Q P := by
  linarith [probTvDist_le_half_sqrt_integral_sq_rnDeriv_sub_one n d Q P hac hint,
    one_sub_probTvDist_le_minimaxRisk n d Q P]

/-- Bretagnolle--Huber total-variation bound via `chiSqDiv`:
`probTvDist P₀ P₁ ≤ √(1 - M⁻¹)` whenever `1 + (chiSqDiv P₁ P₀).toReal ≤ M`. -/
theorem probTvDist_le_sqrt_one_sub_inv_of_chiSqDiv_le (n d : ℕ) (Q P : Measure (α × β))
    [IsProbabilityMeasure Q] [IsProbabilityMeasure P] {M : ℝ}
    (hχ : chiSqDiv (avgAltDbMeasure n d P) (nullDbMeasure n d Q) ≠ ⊤)
    (hM : 1 + (chiSqDiv (avgAltDbMeasure n d P) (nullDbMeasure n d Q)).toReal ≤ M) :
    probTvDist (nullDbMeasure n d Q) (avgAltDbMeasure n d P) ≤ √(1 - M⁻¹) := by
  set P₀ := nullDbMeasure n d Q
  set P₁ := avgAltDbMeasure n d P
  have hM1 : 1 ≤ M := by linarith [ENNReal.toReal_nonneg (a := chiSqDiv P₁ P₀)]
  have hMpos : 0 < M := zero_lt_one.trans_le hM1
  have hkl_le := klDiv_le_ofReal_log_one_add_toReal_chiSqDiv hχ
  have hkl_ne : klDiv P₁ P₀ ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hkl_le
  have h1pos : 0 < 1 + (chiSqDiv P₁ P₀).toReal := by
    linarith [ENNReal.toReal_nonneg (a := chiSqDiv P₁ P₀)]
  have hkl_real : (klDiv P₁ P₀).toReal ≤ Real.log M := by
    have hlog_nonneg : 0 ≤ Real.log (1 + (chiSqDiv P₁ P₀).toReal) :=
      Real.log_nonneg (by linarith [ENNReal.toReal_nonneg (a := chiSqDiv P₁ P₀)])
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hkl_le).trans
      ((ENNReal.toReal_ofReal hlog_nonneg).le.trans (Real.log_le_log h1pos hM))
  have hexp_ge : M⁻¹ ≤ Real.exp (-(klDiv P₁ P₀).toReal) := by
    rw [← Real.exp_log (inv_pos.mpr hMpos), Real.log_inv]
    exact Real.exp_le_exp.mpr (neg_le_neg hkl_real)
  have hbh := tvDist_sq_le_four_mul_one_sub_exp_neg_toReal_klDiv hkl_ne
  have htv_sq : probTvDist P₀ P₁ ^ 2 ≤ 1 - M⁻¹ := by
    rw [probTvDist_comm, probTvDist_def]
    nlinarith [sq_nonneg (tvDist P₁ P₀)]
  calc probTvDist P₀ P₁ = √(probTvDist P₀ P₁ ^ 2) := (Real.sqrt_sq (probTvDist_nonneg _ _)).symm
    _ ≤ √(1 - M⁻¹) := Real.sqrt_le_sqrt htv_sq

/-- Bretagnolle--Huber minimax risk lower bound via `chiSqDiv`:
`1 - √(1 - M⁻¹) ≤ minimaxRisk n d Q P`. -/
theorem one_sub_sqrt_one_sub_inv_le_minimaxRisk_of_chiSqDiv_le (n d : ℕ)
    (Q P : Measure (α × β)) [IsProbabilityMeasure Q] [IsProbabilityMeasure P] {M : ℝ}
    (hχ : chiSqDiv (avgAltDbMeasure n d P) (nullDbMeasure n d Q) ≠ ⊤)
    (hM : 1 + (chiSqDiv (avgAltDbMeasure n d P) (nullDbMeasure n d Q)).toReal ≤ M) :
    1 - √(1 - M⁻¹) ≤ minimaxRisk n d Q P := by
  linarith [probTvDist_le_sqrt_one_sub_inv_of_chiSqDiv_le n d Q P hχ hM,
    one_sub_probTvDist_le_minimaxRisk n d Q P]

/-- Bretagnolle--Huber total-variation bound via the second moment of `L_n = dP₁/dP₀`:
`probTvDist (nullDbMeasure n d Q) (avgAltDbMeasure n d P) ≤ √(1 - M⁻¹)` when
`E_{H_0}[L_n^2] ≤ M`. -/
theorem probTvDist_le_sqrt_one_sub_inv_of_integral_sq_rnDeriv_le (n d : ℕ)
    (Q P : Measure (α × β)) [IsProbabilityMeasure Q] [IsProbabilityMeasure P] {M : ℝ}
    (hac : avgAltDbMeasure n d P ≪ nullDbMeasure n d Q)
    (hint : Integrable (fun z ↦
      ((avgAltDbMeasure n d P).rnDeriv (nullDbMeasure n d Q) z).toReal ^ 2)
      (nullDbMeasure n d Q))
    (hle : ∫ z, ((avgAltDbMeasure n d P).rnDeriv (nullDbMeasure n d Q) z).toReal ^ 2
      ∂(nullDbMeasure n d Q) ≤ M) :
    probTvDist (nullDbMeasure n d Q) (avgAltDbMeasure n d P) ≤ √(1 - M⁻¹) := by
  have hχ := chiSqDiv_avgAlt_ne_top_of_integrable_sq_rnDeriv n d Q P hac hint
  have heq := integral_sq_rnDeriv_avgAlt_eq_toReal_chiSqDiv_add_one n d Q P hac hint
  exact probTvDist_le_sqrt_one_sub_inv_of_chiSqDiv_le n d Q P hχ (by linarith)

/-- Bretagnolle--Huber minimax risk lower bound via the second moment of `L_n = dP₁/dP₀`:
`1 - √(1 - M⁻¹) ≤ minimaxRisk n d Q P` when `E_{H_0}[L_n^2] ≤ M`. -/
theorem one_sub_sqrt_one_sub_inv_le_minimaxRisk_of_integral_sq_rnDeriv_le (n d : ℕ)
    (Q P : Measure (α × β)) [IsProbabilityMeasure Q] [IsProbabilityMeasure P] {M : ℝ}
    (hac : avgAltDbMeasure n d P ≪ nullDbMeasure n d Q)
    (hint : Integrable (fun z ↦
      ((avgAltDbMeasure n d P).rnDeriv (nullDbMeasure n d Q) z).toReal ^ 2)
      (nullDbMeasure n d Q))
    (hle : ∫ z, ((avgAltDbMeasure n d P).rnDeriv (nullDbMeasure n d Q) z).toReal ^ 2
      ∂(nullDbMeasure n d Q) ≤ M) :
    1 - √(1 - M⁻¹) ≤ minimaxRisk n d Q P := by
  linarith [probTvDist_le_sqrt_one_sub_inv_of_integral_sq_rnDeriv_le n d Q P hac hint hle,
    one_sub_probTvDist_le_minimaxRisk n d Q P]

end SingleN

section Asymptotics
variable {α β : ℕ → Type*} [∀ k, MeasurableSpace (α k)] [∀ k, MeasurableSpace (β k)]

/-- If `chiSqDiv (avgAltDbMeasure ...) (nullDbMeasure ...)` is eventually finite and converges to
`0`, then weak detection is impossible. -/
theorem not_isWeakDetectionAdmissible_of_tendsto_chiSqDiv_zero {n d : ℕ → ℕ}
    {Q P : ∀ k, Measure (α k × β k)}
    [∀ k, IsProbabilityMeasure (Q k)] [∀ k, IsProbabilityMeasure (P k)]
    (hfin : ∀ᶠ k in Filter.atTop,
      chiSqDiv (avgAltDbMeasure (n k) (d k) (P k)) (nullDbMeasure (n k) (d k) (Q k)) ≠ ⊤)
    (htend : Filter.Tendsto (fun k ↦
      (chiSqDiv (avgAltDbMeasure (n k) (d k) (P k)) (nullDbMeasure (n k) (d k) (Q k))).toReal)
      Filter.atTop (𝓝 0)) :
    ¬ IsWeakDetectionAdmissible n d Q P := by
  have hsqrt : Filter.Tendsto (fun k ↦ √(chiSqDiv (avgAltDbMeasure (n k) (d k) (P k))
      (nullDbMeasure (n k) (d k) (Q k))).toReal) Filter.atTop (𝓝 0) := by
    simpa using htend.sqrt
  have hbound : Filter.Tendsto (fun k ↦
      (1 / 2 : ℝ) * √(chiSqDiv (avgAltDbMeasure (n k) (d k) (P k))
        (nullDbMeasure (n k) (d k) (Q k))).toReal) Filter.atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := (1 / 2 : ℝ))).mul hsqrt
  exact not_isWeakDetectionAdmissible_of_tendsto_probTvDist_zero
    (tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hbound
      (Eventually.of_forall fun k ↦ probTvDist_nonneg _ _)
      (hfin.mono fun k hk ↦ probTvDist_le_half_sqrt_chiSqDiv (n k) (d k) (Q k) (P k) hk))

/-- If `avgAltDbMeasure ≪ nullDbMeasure` and `L_n` is square-integrable eventually, with
`E_{H_0}[L_n^2] → 1`, then weak detection is impossible. -/
theorem not_isWeakDetectionAdmissible_of_tendsto_integral_sq_rnDeriv_one {n d : ℕ → ℕ}
    {Q P : ∀ k, Measure (α k × β k)}
    [∀ k, IsProbabilityMeasure (Q k)] [∀ k, IsProbabilityMeasure (P k)]
    (hreg : ∀ᶠ k in Filter.atTop,
      avgAltDbMeasure (n k) (d k) (P k) ≪ nullDbMeasure (n k) (d k) (Q k) ∧
      Integrable (fun z ↦
        ((avgAltDbMeasure (n k) (d k) (P k)).rnDeriv (nullDbMeasure (n k) (d k) (Q k)) z).toReal ^
          2)
        (nullDbMeasure (n k) (d k) (Q k)))
    (htend : Filter.Tendsto (fun k ↦
      ∫ z, ((avgAltDbMeasure (n k) (d k) (P k)).rnDeriv
        (nullDbMeasure (n k) (d k) (Q k)) z).toReal ^ 2 ∂(nullDbMeasure (n k) (d k) (Q k)))
      Filter.atTop (𝓝 1)) :
    ¬ IsWeakDetectionAdmissible n d Q P := by
  have hsub : Filter.Tendsto (fun k ↦
      ∫ z, ((avgAltDbMeasure (n k) (d k) (P k)).rnDeriv
        (nullDbMeasure (n k) (d k) (Q k)) z).toReal ^ 2 ∂(nullDbMeasure (n k) (d k) (Q k)) - 1)
      Filter.atTop (𝓝 0) := by
    simpa using htend.sub (tendsto_const_nhds (x := (1 : ℝ)))
  have hsqrt : Filter.Tendsto (fun k ↦
      √(∫ z, ((avgAltDbMeasure (n k) (d k) (P k)).rnDeriv
        (nullDbMeasure (n k) (d k) (Q k)) z).toReal ^ 2 ∂(nullDbMeasure (n k) (d k) (Q k)) - 1))
      Filter.atTop (𝓝 0) := by
    simpa using hsub.sqrt
  have hbound : Filter.Tendsto (fun k ↦
      (1 / 2 : ℝ) * √(∫ z, ((avgAltDbMeasure (n k) (d k) (P k)).rnDeriv
        (nullDbMeasure (n k) (d k) (Q k)) z).toReal ^ 2 ∂(nullDbMeasure (n k) (d k) (Q k)) - 1))
      Filter.atTop (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_const_nhds (x := (1 / 2 : ℝ))).mul hsqrt
  exact not_isWeakDetectionAdmissible_of_tendsto_probTvDist_zero
    (tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hbound
      (Eventually.of_forall fun k ↦ probTvDist_nonneg _ _)
      (hreg.mono fun k ⟨hac, hint⟩ ↦
        probTvDist_le_half_sqrt_integral_sq_rnDeriv_sub_one (n k) (d k) (Q k) (P k) hac hint))

/-- If `chiSqDiv (avgAltDbMeasure ...) (nullDbMeasure ...)` is eventually finite and bounded above
by `C`, then `0 < liminf minimaxRisk` and strong detection is impossible. -/
theorem not_isStrongDetectionAdmissible_of_eventually_chiSqDiv_le {n d : ℕ → ℕ}
    {Q P : ∀ k, Measure (α k × β k)}
    [∀ k, IsProbabilityMeasure (Q k)] [∀ k, IsProbabilityMeasure (P k)] {C : ℝ}
    (hχ : ∀ᶠ k in Filter.atTop,
      chiSqDiv (avgAltDbMeasure (n k) (d k) (P k)) (nullDbMeasure (n k) (d k) (Q k)) ≠ ⊤ ∧
      (chiSqDiv (avgAltDbMeasure (n k) (d k) (P k)) (nullDbMeasure (n k) (d k) (Q k))).toReal ≤
        C) :
    0 < Filter.liminf (fun k ↦ minimaxRisk (n k) (d k) (Q k) (P k)) Filter.atTop ∧
      ¬ IsStrongDetectionAdmissible n d Q P := by
  let M : ℝ := 1 + max C 0
  have hM1 : 1 ≤ M := by simp [M]
  have hc : 0 < 1 - √(1 - M⁻¹) := by
    have hsqrt_lt : √(1 - M⁻¹) < 1 :=
      (Real.sqrt_lt' zero_lt_one).mpr (by linarith [inv_pos.mpr (zero_lt_one.trans_le hM1)])
    linarith
  have htv : ∀ᶠ k in Filter.atTop,
      probTvDist (nullDbMeasure (n k) (d k) (Q k)) (avgAltDbMeasure (n k) (d k) (P k)) ≤
        1 - (1 - √(1 - M⁻¹)) := by
    filter_upwards [hχ] with k ⟨hfin, hle⟩
    have hleM : 1 + (chiSqDiv (avgAltDbMeasure (n k) (d k) (P k))
        (nullDbMeasure (n k) (d k) (Q k))).toReal ≤ M := by
      dsimp [M]; linarith [le_max_left C 0]
    simpa only [sub_sub_cancel] using
      probTvDist_le_sqrt_one_sub_inv_of_chiSqDiv_le (n k) (d k) (Q k) (P k) hfin hleM
  exact ⟨pos_liminf_minimaxRisk_of_probTvDist_le hc htv,
    not_isStrongDetectionAdmissible_of_probTvDist_le hc htv⟩

/-- If `avgAltDbMeasure ≪ nullDbMeasure` and `L_n` is square-integrable eventually, with
`E_{H_0}[L_n^2] ≤ M` eventually (`O(1)` second moment), then `0 < liminf minimaxRisk` and strong
detection is impossible. -/
theorem not_isStrongDetectionAdmissible_of_eventually_integral_sq_rnDeriv_le {n d : ℕ → ℕ}
    {Q P : ∀ k, Measure (α k × β k)}
    [∀ k, IsProbabilityMeasure (Q k)] [∀ k, IsProbabilityMeasure (P k)] {M : ℝ}
    (hbound : ∀ᶠ k in Filter.atTop,
      avgAltDbMeasure (n k) (d k) (P k) ≪ nullDbMeasure (n k) (d k) (Q k) ∧
      Integrable (fun z ↦
        ((avgAltDbMeasure (n k) (d k) (P k)).rnDeriv (nullDbMeasure (n k) (d k) (Q k)) z).toReal ^
          2)
        (nullDbMeasure (n k) (d k) (Q k)) ∧
      ∫ z, ((avgAltDbMeasure (n k) (d k) (P k)).rnDeriv
        (nullDbMeasure (n k) (d k) (Q k)) z).toReal ^ 2 ∂(nullDbMeasure (n k) (d k) (Q k)) ≤ M) :
    0 < Filter.liminf (fun k ↦ minimaxRisk (n k) (d k) (Q k) (P k)) Filter.atTop ∧
      ¬ IsStrongDetectionAdmissible n d Q P := by
  have hχ : ∀ᶠ k in Filter.atTop,
      chiSqDiv (avgAltDbMeasure (n k) (d k) (P k)) (nullDbMeasure (n k) (d k) (Q k)) ≠ ⊤ ∧
      (chiSqDiv (avgAltDbMeasure (n k) (d k) (P k)) (nullDbMeasure (n k) (d k) (Q k))).toReal ≤
        M - 1 := by
    filter_upwards [hbound] with k ⟨hac, hint, hle⟩
    refine ⟨chiSqDiv_avgAlt_ne_top_of_integrable_sq_rnDeriv (n k) (d k) (Q k) (P k) hac hint, ?_⟩
    linarith [integral_sq_rnDeriv_avgAlt_eq_toReal_chiSqDiv_add_one
      (n k) (d k) (Q k) (P k) hac hint]
  exact not_isStrongDetectionAdmissible_of_eventually_chiSqDiv_le hχ

end Asymptotics

end SecondMomentBounds

/-! ### Concrete correlated Bernoulli witness on `Bool` (`n = 2`, `d = 1`) -/

section Witnesses

private noncomputable def fairBoolMeasure : Measure Bool :=
  ((1 / 2 : ℝ≥0) : ℝ≥0∞) • Measure.dirac false +
    ((1 / 2 : ℝ≥0) : ℝ≥0∞) • Measure.dirac true

private lemma isProbabilityMeasure_fairBoolMeasure : IsProbabilityMeasure fairBoolMeasure := by
  refine ⟨?_⟩
  simp only [fairBoolMeasure, add_apply, smul_apply, Measure.dirac_apply' _ MeasurableSet.univ,
    Set.indicator_univ, Pi.one_apply, smul_eq_mul, mul_one]
  exact_mod_cast (by norm_num : (1 / 2 : ℝ≥0) + 1 / 2 = 1)

private noncomputable def corrBernoulliJoint : Measure (Bool × Bool) :=
  ((3 / 8 : ℝ≥0) : ℝ≥0∞) • Measure.dirac (false, false) +
    ((1 / 8 : ℝ≥0) : ℝ≥0∞) • Measure.dirac (false, true) +
    ((1 / 8 : ℝ≥0) : ℝ≥0∞) • Measure.dirac (true, false) +
    ((3 / 8 : ℝ≥0) : ℝ≥0∞) • Measure.dirac (true, true)

private lemma isProbabilityMeasure_corrBernoulliJoint :
    IsProbabilityMeasure corrBernoulliJoint := by
  refine ⟨?_⟩
  simp only [corrBernoulliJoint, add_apply, smul_apply, Measure.dirac_apply' _ MeasurableSet.univ,
    Set.indicator_univ, Pi.one_apply, smul_eq_mul, mul_one]
  exact_mod_cast (by norm_num : (3 / 8 : ℝ≥0) + 1 / 8 + 1 / 8 + 3 / 8 = 1)

private lemma corrBernoulliJoint_singleton (a b : Bool) :
    corrBernoulliJoint {(a, b)} =
      if a = b then ((3 / 8 : ℝ≥0) : ℝ≥0∞) else ((1 / 8 : ℝ≥0) : ℝ≥0∞) := by
  cases a <;> cases b <;>
    simp [corrBernoulliJoint, Measure.dirac_apply' _ (measurableSet_singleton _)]

private lemma fairBoolMeasure_singleton (a : Bool) :
    fairBoolMeasure {a} = ((1 / 2 : ℝ≥0) : ℝ≥0∞) := by
  cases a <;> simp [fairBoolMeasure, Measure.dirac_apply' _ (measurableSet_singleton _)]

private lemma prod_fairBoolMeasure_singleton (a b : Bool) :
    (fairBoolMeasure.prod fairBoolMeasure) {(a, b)} = ((1 / 4 : ℝ≥0) : ℝ≥0∞) := by
  rw [← Set.singleton_prod_singleton, Measure.prod_prod, fairBoolMeasure_singleton,
    fairBoolMeasure_singleton]
  exact_mod_cast (by norm_num : (1 / 2 : ℝ≥0) * (1 / 2) = 1 / 4)

private lemma corrBernoulliJoint_map_fst :
    corrBernoulliJoint.map Prod.fst = fairBoolMeasure := by
  refine Measure.ext_of_singleton fun a ↦ ?_
  rw [Measure.map_apply measurable_fst (measurableSet_singleton a), fairBoolMeasure_singleton]
  have hpre : Prod.fst ⁻¹' {a} = {(a, false)} ∪ {(a, true)} := by
    ext ⟨x, y⟩; cases y <;> simp [eq_comm]
  rw [hpre, measure_union (by simp) (measurableSet_singleton _),
    corrBernoulliJoint_singleton, corrBernoulliJoint_singleton]
  cases a
  · rw [ite_eq_left rfl, ite_eq_right (by decide)]
    exact_mod_cast (by norm_num : (3 / 8 : ℝ≥0) + 1 / 8 = 1 / 2)
  · rw [ite_eq_right (by decide), ite_eq_left rfl]
    exact_mod_cast (by norm_num : (1 / 8 : ℝ≥0) + 3 / 8 = 1 / 2)

private lemma corrBernoulliJoint_map_snd :
    corrBernoulliJoint.map Prod.snd = fairBoolMeasure := by
  refine Measure.ext_of_singleton fun b ↦ ?_
  rw [Measure.map_apply measurable_snd (measurableSet_singleton b), fairBoolMeasure_singleton]
  have hpre : Prod.snd ⁻¹' {b} = {(false, b)} ∪ {(true, b)} := by
    ext ⟨x, y⟩; cases x <;> simp [eq_comm]
  rw [hpre, measure_union (by simp) (measurableSet_singleton _),
    corrBernoulliJoint_singleton, corrBernoulliJoint_singleton]
  cases b
  · rw [ite_eq_left rfl, ite_eq_right (by decide)]
    exact_mod_cast (by norm_num : (3 / 8 : ℝ≥0) + 1 / 8 = 1 / 2)
  · rw [ite_eq_right (by decide), ite_eq_left rfl]
    exact_mod_cast (by norm_num : (1 / 8 : ℝ≥0) + 3 / 8 = 1 / 2)

private def allTrueDb : DbPair Bool Bool 2 1 := (fun _ _ ↦ true, fun _ _ ↦ true)

private lemma rowPermuteDb_preimage_allTrue (σ : Equiv.Perm (Fin 2)) :
    rowPermuteDb σ ⁻¹' {allTrueDb} = {allTrueDb} := by
  ext ⟨X, Y⟩
  simp only [Set.mem_preimage, Set.mem_singleton_iff, Prod.ext_iff, rowPermuteDb_apply, allTrueDb]
  refine ⟨fun ⟨hX, hY⟩ ↦ ⟨hX, ?_⟩, fun ⟨hX, hY⟩ ↦ ⟨hX, ?_⟩⟩
  · ext i j; simpa using congr_fun (congr_fun hY (σ⁻¹ i)) j
  · ext i j; simpa using congr_fun (congr_fun hY (σ i)) j

private lemma alignedDbMeasure_allTrue (μ : Measure (Bool × Bool)) [IsProbabilityMeasure μ] :
    alignedDbMeasure 2 1 μ {allTrueDb} = (μ {(true, true)}) ^ 2 := by
  rw [alignedDbMeasure_def, (rowPairToDbPair Bool Bool 2 1).map_apply]
  have hpre : rowPairToDbPair Bool Bool 2 1 ⁻¹' {allTrueDb} =
      {fun (_ : Fin 2) (_ : Fin 1) ↦ (true, true)} := by
    ext f
    simp only [Set.mem_preimage, Set.mem_singleton_iff, rowPairToDbPair_apply, allTrueDb,
      Prod.ext_iff, funext_iff]
    exact ⟨fun ⟨h1, h2⟩ i j ↦ ⟨h1 i j, h2 i j⟩,
      fun h ↦ ⟨fun i j ↦ (h i j).1, fun i j ↦ (h i j).2⟩⟩
  rw [hpre, Measure.pi_singleton]
  simp [Measure.pi_singleton, sq]

/-- Concrete intended-domain witness on `Bool` (`n = 2`, `d = 1`) for correlated Bernoulli
databases (`P` has correlation `1/2` and fair Bernoulli marginals matching `Q = μ × μ`): both
`altDbMeasure` and `avgAltDbMeasure` match `nullDbMeasure` on the `X` and `Y` marginals,
`avgAltDbMeasure 2 1 P ≪ nullDbMeasure 2 1 Q`, `0 < probTvDist (nullDbMeasure 2 1 Q)
(avgAltDbMeasure 2 1 P)`, and `minimaxRisk 2 1 Q P < 1`. -/
theorem exists_bernoulli_db_detection_witness :
    ∃ (μB : Measure Bool) (Q P : Measure (Bool × Bool)),
      IsProbabilityMeasure μB ∧ IsProbabilityMeasure Q ∧ IsProbabilityMeasure P ∧
      Q = μB.prod μB ∧ P.map Prod.fst = μB ∧ P.map Prod.snd = μB ∧
      (∀ σ : Equiv.Perm (Fin 2),
        (altDbMeasure 2 1 P σ).map Prod.fst = (nullDbMeasure 2 1 Q).map Prod.fst ∧
        (altDbMeasure 2 1 P σ).map Prod.snd = (nullDbMeasure 2 1 Q).map Prod.snd) ∧
      (avgAltDbMeasure 2 1 P).map Prod.fst = (nullDbMeasure 2 1 Q).map Prod.fst ∧
      (avgAltDbMeasure 2 1 P).map Prod.snd = (nullDbMeasure 2 1 Q).map Prod.snd ∧
      avgAltDbMeasure 2 1 P ≪ nullDbMeasure 2 1 Q ∧
      0 < probTvDist (nullDbMeasure 2 1 Q) (avgAltDbMeasure 2 1 P) ∧
      minimaxRisk 2 1 Q P < 1 := by
  have : IsProbabilityMeasure fairBoolMeasure := isProbabilityMeasure_fairBoolMeasure
  have : IsProbabilityMeasure corrBernoulliJoint := isProbabilityMeasure_corrBernoulliJoint
  let Q := fairBoolMeasure.prod fairBoolMeasure
  let P := corrBernoulliJoint
  have hQfst : Q.map Prod.fst = fairBoolMeasure := by
    rw [Measure.map_fst_prod, measure_univ, one_smul]
  have hQsnd : Q.map Prod.snd = fairBoolMeasure := by
    rw [Measure.map_snd_prod, measure_univ, one_smul]
  have hacPQ : P ≪ Q := by
    intro s hs0
    have hsempty : s = ∅ := by
      ext x
      simp only [Set.mem_empty_iff_false, iff_false]
      intro hx
      have hx0 : Q {x} = 0 := measure_mono_null (Set.singleton_subset_iff.mpr hx) hs0
      rw [prod_fairBoolMeasure_singleton] at hx0
      simp at hx0
    simp [hsempty]
  have hQ_at : (nullDbMeasure 2 1 Q).real {allTrueDb} = 1 / 16 := by
    rw [measureReal_def, nullDbMeasure_def, alignedDbMeasure_allTrue,
      prod_fairBoolMeasure_singleton, ← ENNReal.coe_pow]
    norm_num
  have hP_at : ∀ σ : Equiv.Perm (Fin 2), (altDbMeasure 2 1 P σ).real {allTrueDb} = 9 / 64 := by
    intro σ
    rw [measureReal_def, altDbMeasure_def, (rowPermuteDb σ⁻¹).map_apply,
      rowPermuteDb_preimage_allTrue, alignedDbMeasure_allTrue, corrBernoulliJoint_singleton,
      ite_eq_left rfl, ← ENNReal.coe_pow]
    norm_num
  refine ⟨fairBoolMeasure, Q, P, isProbabilityMeasure_fairBoolMeasure, inferInstance,
    isProbabilityMeasure_corrBernoulliJoint, rfl, corrBernoulliJoint_map_fst,
    corrBernoulliJoint_map_snd, fun σ ↦ ?_, ?_, ?_,
    avgAltDbMeasure_absolutelyContinuous 2 1 hacPQ, ?_, ?_⟩
  · refine ⟨?_, ?_⟩
    · rw [altDbMeasure_map_fst 2 1 corrBernoulliJoint_map_fst, nullDbMeasure_map_fst, hQfst]
    · rw [altDbMeasure_map_snd 2 1 corrBernoulliJoint_map_snd, nullDbMeasure_map_snd, hQsnd]
  · rw [avgAltDbMeasure_map_fst 2 1 corrBernoulliJoint_map_fst, nullDbMeasure_map_fst, hQfst]
  · rw [avgAltDbMeasure_map_snd 2 1 corrBernoulliJoint_map_snd, nullDbMeasure_map_snd, hQsnd]
  · have havg_at : (avgAltDbMeasure 2 1 P).real {allTrueDb} = 9 / 64 := by
      rw [avgAltDbMeasure_real_apply]
      simp_rw [hP_at, Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
        nsmul_eq_mul]
      norm_num
    have htv := abs_measureReal_sub_le_probTvDist (nullDbMeasure 2 1 Q) (avgAltDbMeasure 2 1 P)
      (measurableSet_singleton allTrueDb)
    rw [hQ_at, havg_at] at htv
    linarith [show (0 : ℝ) < |(1 / 16 : ℝ) - 9 / 64| by norm_num]
  · let φ : DbPair Bool Bool 2 1 → Fin 2 := fun z ↦ if z = allTrueDb then 1 else 0
    have hφ : Measurable φ := .of_discrete
    have h1 : {z | φ z = 1} = {allTrueDb} := by
      ext z; dsimp [φ]; split_ifs with hz <;> simp [hz]
    have h0 : {z | φ z = 0} = {allTrueDb}ᶜ := by rw [← set_eq_one_compl_eq_zero, h1]
    have hPc_at : ∀ σ : Equiv.Perm (Fin 2),
        (altDbMeasure 2 1 P σ).real {allTrueDb}ᶜ = 55 / 64 := by
      intro σ
      rw [probReal_compl_eq_one_sub (measurableSet_singleton allTrueDb), hP_at]
      norm_num
    have hwc : worstCaseRisk 2 1 Q P φ = 59 / 64 := by
      rw [worstCaseRisk_def, h1, h0, hQ_at]
      simp_rw [hPc_at, Finset.sup'_const]
      norm_num
    exact (minimaxRisk_le_worstCaseRisk 2 1 Q P hφ).trans_lt (by linarith)

end Witnesses

end Papers.arxiv_2311_05874
