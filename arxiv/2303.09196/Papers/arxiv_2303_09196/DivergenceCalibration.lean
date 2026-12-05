module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peter Coppens, Panagiotis Patrinos,
   "Ordered Risk Minimization: Learning More from Less Data", arXiv:2303.09196,
   https://arxiv.org/abs/2303.09196. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2303_09196.DivergenceDuality
public import Papers.arxiv_2303_09196.StatisticalBound
public import TauCeti.Probability.Distributions.OrderStatistic.Basic

import Mathlib.Data.EReal.BigOperators
import TauCeti.Probability.Cdf
import TauCeti.Probability.Distributions.Beta.Cdf

/-!
# Data-Driven $\phi$-Divergence Calibration and Finite-Sample Confidence Bounds

Borel measurability of `phiDivAdjOnSimplex`, scalar distribution-free calibration bound
`calibrationScalarBound` (`eq:calibration-scalar`), quantile upper bound `divergence_bound_pre`
and its factorization `divergence_bound_pre_via_scalar` (`prop:divergence-bound-pre`),
finite-sample order-statistic confidence bounds `divergence_bound`, `divergence_bound_alphaStar`,
and `divergence_bound_of_uniformSimplex_samples` (`thm:divergence-bound`), joint-hypothesis
witness `exists_divergence_bound_alphaStar_witness`, and exact two-point KL evaluation
`phiDivAdj_klFun_two_point`.

## Source correspondence

- `content/statistics.tex`, Section `\label{sec:calibration}` (lines 197–271):
  - `\label{eq:calibration-scalar}` (lines 203–213): `calibrationScalarBound`,
    `calibrationScalarBound_def`, `alphaStar_le_calibrationScalarBound`,
    `calibrationScalarBound_le_divergenceQuantileBound`, `divergence_bound_pre_via_scalar`.
  - `\label{prop:divergence-bound-pre}` and `\label{eq:quantile-function}` (lines 215–225):
    `phiDivAdjOnSimplex`, `IsCalibratedForFamily`, `alphaStarOf`, `divergenceQuantileBound`,
    `divergence_bound_pre`.
  - `\label{thm:divergence-bound}` and `\label{eq:confidence-upper-bound}` (lines 256–271):
    `divergenceAdjLaw`, `divergence_bound`, `divergence_bound_alphaStar`,
    `divergence_bound_of_uniformSimplex_samples`, `exists_divergence_bound_alphaStar_witness`.
-/

@[expose] public section

noncomputable section

open Filter Finset Function MeasureTheory ProbabilityTheory Real Set Topology
open scoped ENNReal Pointwise

namespace Papers.arxiv_2303_09196

/-! ### Quantile calibration bound (`prop:divergence-bound-pre`) -/

section CalibrationQuantile

private lemma ereal_le_of_forall_pos_le_add {a b : EReal}
    (h : ∀ ε : ℝ, 0 < ε → b ≠ ⊤ → a ≤ b + (ε : EReal)) : a ≤ b := by
  refine EReal.le_of_forall_lt_iff_le.mp fun z hz ↦ ?_
  induction b with
  | bot =>
    have hbot : a ≤ ⊥ := by simpa using h 1 one_pos (by simp : (⊥ : EReal) ≠ ⊤)
    exact hbot.trans (EReal.bot_lt_coe z).le
  | top => exact absurd hz not_top_lt
  | coe r =>
    have hr : r < z := EReal.coe_lt_coe_iff.mp hz
    refine (h (z - r) (sub_pos.mpr hr) (EReal.coe_ne_top r)).trans_eq ?_
    rw [← EReal.coe_add, add_sub_cancel]

/-- Measurable real representative of `phiDivAdj φ` supported on `simplex (m + 1)`. -/
def phiDivAdjOnSimplex {m : ℕ} (φ : ℝ → ℝ) (ν : Fin (m + 1) → ℝ) : ℝ := by
  classical
  exact if ν ∈ simplex (m + 1) then (phiDivAdj φ ν).toReal else 0

/-- On `simplex (m + 1)`, `(phiDivAdjOnSimplex φ ν : EReal) = phiDivAdj φ ν`. -/
theorem coe_phiDivAdjOnSimplex_eq {m : ℕ} {φ : ℝ → ℝ}
    (hcvx : ConvexOn ℝ (Set.Ici (0 : ℝ)) φ) (hlsc : LowerSemicontinuousOn φ (Set.Ici (0 : ℝ)))
    {ν : Fin (m + 1) → ℝ} (hν : ν ∈ simplex (m + 1)) :
    (phiDivAdjOnSimplex φ ν : EReal) = phiDivAdj φ ν := by
  classical
  obtain ⟨_, μ₀, _, hval₀⟩ := primal_phiDiv_inf_eq_phiDivAdj hcvx hlsc hν
  rw [phiDivAdjOnSimplex, ite_eq_left hν, ← hval₀, EReal.toReal_coe]

/-- Borel measurability of `phiDivAdjOnSimplex φ` when `φ` is convex and lower semicontinuous on
`[0, ∞)`. -/
theorem measurable_phiDivAdjOnSimplex {m : ℕ} {φ : ℝ → ℝ}
    (hcvx : ConvexOn ℝ (Set.Ici (0 : ℝ)) φ) (hlsc : LowerSemicontinuousOn φ (Set.Ici (0 : ℝ))) :
    Measurable (phiDivAdjOnSimplex (m := m) φ) := by
  classical
  refine measurable_of_Iic fun α ↦ ?_
  have heq : phiDivAdjOnSimplex (m := m) φ ⁻¹' Set.Iic α =
      ((phiDivergenceAmbiguity φ α + majorizationCone (m + 1)) ∩ simplex (m + 1)) ∪
        (if 0 ≤ α then (simplex (m + 1))ᶜ else ∅) := by
    ext ν
    simp only [Set.mem_preimage, Set.mem_Iic, Set.mem_union, Set.mem_inter_iff]
    by_cases hν : ν ∈ simplex (m + 1)
    · have hcoe := coe_phiDivAdjOnSimplex_eq hcvx hlsc hν
      have hiff := mem_phiDivergenceAmbiguity_add_majorizationCone_iff hcvx hlsc hν α
      have h0 : ν ∉ (if 0 ≤ α then (simplex (m + 1))ᶜ else ∅) := by
        split_ifs <;> simp [hν]
      rw [← EReal.coe_le_coe_iff, hcoe, ← hiff]
      simp [hν, h0]
    · have hval : phiDivAdjOnSimplex (m := m) φ ν = 0 := by
        rw [phiDivAdjOnSimplex, ite_eq_right hν]
      rw [hval]
      simp only [hν, and_false, false_or]
      split_ifs with h0 <;> simp [h0, hν]
  rw [heq]
  have hm1 : MeasurableSet
      ((phiDivergenceAmbiguity φ α + majorizationCone (m + 1)) ∩ simplex (m + 1)) :=
    (measurableSet_add_majorizationCone_of_isCompact
      (isCompact_phiDivergenceAmbiguity hlsc α)).inter (isClosed_simplex (m + 1)).measurableSet
  have hm2 : MeasurableSet (if 0 ≤ α then (simplex (m + 1))ᶜ else (∅ : Set _)) := by
    split_ifs
    · exact (isClosed_simplex (m + 1)).measurableSet.compl
    · exact MeasurableSet.empty
  exact hm1.union hm2

/-- Measure identity relating `{ν | phiDivAdj φ ν ≤ α}` to
`phiDivergenceAmbiguity φ α + majorizationCone (m + 1)` under `uniformSimplexMeasure (m + 1)`. -/
theorem uniformSimplexMeasure_real_phiDivAdj_le {m : ℕ} {φ : ℝ → ℝ}
    (hcvx : ConvexOn ℝ (Set.Ici (0 : ℝ)) φ) (hlsc : LowerSemicontinuousOn φ (Set.Ici (0 : ℝ)))
    (α : ℝ) :
    (uniformSimplexMeasure (m + 1)).real {ν | phiDivAdj φ ν ≤ (α : EReal)} =
      (uniformSimplexMeasure (m + 1)).real
        (phiDivergenceAmbiguity φ α + majorizationCone (m + 1)) := by
  have hae : ({ν : Fin (m + 1) → ℝ | phiDivAdj φ ν ≤ (α : EReal)} : Set _) =ᵐ[
      uniformSimplexMeasure (m + 1)]
      (phiDivergenceAmbiguity φ α + majorizationCone (m + 1) : Set _) := by
    filter_upwards [ae_mem_simplex_uniformSimplexMeasure m] with ν hν
    exact (mem_phiDivergenceAmbiguity_add_majorizationCone_iff hcvx hlsc hν α).symm
  exact congrArg ENNReal.toReal (measure_congr hae)

/-- Calibration condition (`eq:calibration`) for an ambiguity set `A` and loss family `Z`. -/
def IsCalibratedForFamily {m : ℕ} {Ω Θ : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (A : Set (Fin (m + 1) → ℝ)) (δ : ℝ) (Z : Θ → Fin m → Ω → ℝ) (zMax : Θ → ℝ)
    (law : Θ → Measure ℝ) : Prop :=
  ∀ θ : Θ, 1 - δ ≤
    P.real {ω | ((∫ x, x ∂law θ : ℝ) : EReal) ≤
      orderedRisk A (Fin.snoc (fun i ↦ Z θ i ω) (zMax θ))}

/-- The smallest radius `α : ℝ` (as an `EReal` infimum) calibrating `phiDivergenceAmbiguity φ α`
on a parameterized family (`eq:calibration`). -/
def alphaStarOf {m : ℕ} {Ω Θ : Type*} [MeasurableSpace Ω] (P : Measure Ω) (φ : ℝ → ℝ) (δ : ℝ)
    (Z : Θ → Fin m → Ω → ℝ) (zMax : Θ → ℝ) (law : Θ → Measure ℝ) : EReal :=
  sInf ((fun α : ℝ ↦ (α : EReal)) ''
    {α : ℝ | IsCalibratedForFamily P (phiDivergenceAmbiguity φ α) δ Z zMax law})

/-- The $(1-\delta)$-quantile upper bound on `I_φ^⋄(ν)` (`eq:quantile-function`). -/
def divergenceQuantileBound (m : ℕ) (φ : ℝ → ℝ) (δ : ℝ) : EReal :=
  sInf ((fun α : ℝ ↦ (α : EReal)) ''
    {α : ℝ | 1 - δ ≤ (uniformSimplexMeasure (m + 1)).real {ν | phiDivAdj φ ν ≤ (α : EReal)}})

/-- **Proposition 2 (`prop:divergence-bound-pre`)**: the calibrated radius `alphaStarOf` is bounded
above by the $(1 - \delta)$-quantile of `phiDivAdj φ` under `uniformSimplexMeasure (m + 1)`. -/
theorem divergence_bound_pre {m : ℕ} {Ω Θ : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {φ : ℝ → ℝ} (hcvx : ConvexOn ℝ (Set.Ici (0 : ℝ)) φ)
    (hlsc : LowerSemicontinuousOn φ (Set.Ici (0 : ℝ))) (δ : ℝ)
    {Z : Θ → Fin m → Ω → ℝ} {zMax : Θ → ℝ} {law : Θ → Measure ℝ}
    (hlaw_prob : ∀ θ, IsProbabilityMeasure (law θ)) (hInt : ∀ θ, Integrable id (law θ))
    (hZmax : ∀ θ, ∀ᵐ x ∂law θ, x ≤ zMax θ) (hindep : ∀ θ, iIndepFun (Z θ) P)
    (hlaw : ∀ θ i, HasLaw (Z θ i) (law θ) P) :
    alphaStarOf P φ δ Z zMax law ≤ divergenceQuantileBound m φ δ := by
  refine le_sInf ?_
  rintro _ ⟨α, hα, rfl⟩
  refine sInf_le ⟨α, fun θ ↦ ?_, rfl⟩
  have hperm := isPermInvariant_phiDivergenceAmbiguity (n := m + 1) φ α
  have hmeas := measurableSet_add_majorizationCone_of_isCompact
    (isCompact_phiDivergenceAmbiguity (n := m + 1) hlsc α)
  have hbound := @mean_bound_uniformSimplex m Ω _ P ‹_› (law θ) (hlaw_prob θ) (hInt θ) (zMax θ)
    (hZmax θ) (Z θ) (hindep θ) (hlaw θ) (phiDivergenceAmbiguity φ α) hperm hmeas
  rw [← uniformSimplexMeasure_real_phiDivAdj_le hcvx hlsc α] at hbound
  exact hα.trans hbound

/-- Distribution-free scalar calibration infimum over all integrable bounded-above random variables
(`eq:calibration-scalar`):
$\inf\{\alpha \in \mathbb{R} : \forall Z,\; \mathbb{P}[\sup_{\mu \in \mathcal{A}_\alpha}
\sum_{i=1}^{m+1} \mu_i Z_i \ge \mathbb{E}[Z]] \ge 1 - \delta\}$. -/
def calibrationScalarBound (m : ℕ) (φ : ℝ → ℝ) (δ : ℝ) : EReal :=
  sInf ((fun α : ℝ ↦ (α : EReal)) '' {α : ℝ |
    ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (law : Measure ℝ) [IsProbabilityMeasure law], Integrable id law →
      ∀ (zMax : ℝ), (∀ᵐ x ∂law, x ≤ zMax) →
      ∀ (Z : Fin m → Ω → ℝ), iIndepFun Z P → (∀ i, HasLaw (Z i) law P) →
      1 - δ ≤ P.real {ω | ((∫ x, x ∂law : ℝ) : EReal) ≤
        orderedRisk (phiDivergenceAmbiguity φ α) (Fin.snoc (fun i ↦ Z i ω) zMax)}})

/-- Definitional unfolding of `calibrationScalarBound`. -/
lemma calibrationScalarBound_def (m : ℕ) (φ : ℝ → ℝ) (δ : ℝ) :
    calibrationScalarBound m φ δ =
      sInf ((fun α : ℝ ↦ (α : EReal)) '' {α : ℝ |
        ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
          (law : Measure ℝ) [IsProbabilityMeasure law], Integrable id law →
          ∀ (zMax : ℝ), (∀ᵐ x ∂law, x ≤ zMax) →
          ∀ (Z : Fin m → Ω → ℝ), iIndepFun Z P → (∀ i, HasLaw (Z i) law P) →
          1 - δ ≤ P.real {ω | ((∫ x, x ∂law : ℝ) : EReal) ≤
            orderedRisk (phiDivergenceAmbiguity φ α) (Fin.snoc (fun i ↦ Z i ω) zMax)}}) :=
  rfl

private lemma measurable_orderedRisk_snoc {m : ℕ} (A : Set (Fin (m + 1) → ℝ)) (zMax : ℝ) :
    Measurable fun x : Fin m → ℝ ↦ orderedRisk A (Fin.snoc x zMax) := by
  have hlsc : LowerSemicontinuous fun x : Fin m → ℝ ↦ orderedRisk A (Fin.snoc x zMax) := by
    have heq : (fun x : Fin m → ℝ ↦ orderedRisk A (Fin.snoc x zMax)) =
        fun x ↦ ⨆ μ : A, (((μ.1 ⬝ᵥ Fin.snoc x zMax : ℝ) : EReal)) := by
      ext x
      rw [orderedRisk_def, iSup_subtype']
    rw [heq]
    refine lowerSemicontinuous_iSup fun μ ↦ Continuous.lowerSemicontinuous ?_
    refine continuous_coe_real_ereal.comp ?_
    have hcoord : ∀ i : Fin (m + 1), Continuous fun x : Fin m → ℝ ↦
        μ.1 i * (Fin.snoc x zMax : Fin (m + 1) → ℝ) i := fun i ↦ by
      refine continuous_const.mul ?_
      induction i using Fin.lastCases with
      | last =>
        simpa only [Fin.snoc_last] using (continuous_const : Continuous fun _ : Fin m → ℝ ↦ zMax)
      | cast j =>
        simpa only [Fin.snoc_castSucc] using continuous_apply j
    change Continuous fun x : Fin m → ℝ ↦
      ∑ i : Fin (m + 1), μ.1 i * (Fin.snoc x zMax : Fin (m + 1) → ℝ) i
    have hsum : ∀ s : Finset (Fin (m + 1)),
        Continuous fun x : Fin m → ℝ ↦
          ∑ i ∈ s, μ.1 i * (Fin.snoc x zMax : Fin (m + 1) → ℝ) i := fun s ↦ by
      induction s using Finset.induction with
      | empty =>
        simp only [Finset.sum_empty]
        exact continuous_const
      | @insert a s ha ih =>
        simp_rw [Finset.sum_insert ha]
        exact (hcoord a).add ih
    exact hsum Finset.univ
  exact hlsc.measurable

/-- The calibrated radius `alphaStarOf` of any loss family `(Z, zMax, law)` is bounded above by the
distribution-free scalar calibration infimum `calibrationScalarBound`. -/
theorem alphaStar_le_calibrationScalarBound {m : ℕ} {Ω Θ : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} (φ : ℝ → ℝ) (δ : ℝ)
    {Z : Θ → Fin m → Ω → ℝ} {zMax : Θ → ℝ} {law : Θ → Measure ℝ}
    (hlaw_prob : ∀ θ, IsProbabilityMeasure (law θ)) (hInt : ∀ θ, Integrable id (law θ))
    (hZmax : ∀ θ, ∀ᵐ x ∂law θ, x ≤ zMax θ) (hindep : ∀ θ, iIndepFun (Z θ) P)
    (hlaw : ∀ θ i, HasLaw (Z θ i) (law θ) P) :
    alphaStarOf P φ δ Z zMax law ≤ calibrationScalarBound m φ δ := by
  refine le_sInf ?_
  rintro _ ⟨α, hα, rfl⟩
  refine sInf_le ⟨α, fun θ ↦ ?_, rfl⟩
  have hprobθ : IsProbabilityMeasure (law θ) := hlaw_prob θ
  let P₀ : Measure (Fin m → ℝ) := Measure.pi fun _ : Fin m ↦ law θ
  have hcoord_indep : iIndepFun (fun (i : Fin m) (x : Fin m → ℝ) ↦ x i) P₀ :=
    ProbabilityTheory.iIndepFun_pi fun _ ↦ aemeasurable_id
  have hcoord_law : ∀ i : Fin m, HasLaw (fun x : Fin m → ℝ ↦ x i) (law θ) P₀ := fun i ↦
    ⟨(measurable_pi_apply i).aemeasurable,
      (measurePreserving_eval (fun _ : Fin m ↦ law θ) i).map_eq⟩
  have h0 := hα (Fin m → ℝ) P₀ (law θ) (hInt θ) (zMax θ) (hZmax θ)
    (fun i x ↦ x i) hcoord_indep hcoord_law
  have hmeas_set : MeasurableSet {x : Fin m → ℝ | ((∫ t, t ∂law θ : ℝ) : EReal) ≤
      orderedRisk (phiDivergenceAmbiguity φ α) (Fin.snoc x (zMax θ))} :=
    (measurable_orderedRisk_snoc (phiDivergenceAmbiguity φ α) (zMax θ)) measurableSet_Ici
  have hpi := (hindep θ).hasLaw_pi (hlaw θ)
  have heq : P.real {ω | ((∫ x, x ∂law θ : ℝ) : EReal) ≤
      orderedRisk (phiDivergenceAmbiguity φ α) (Fin.snoc (fun i ↦ Z θ i ω) (zMax θ))} =
      P₀.real {x : Fin m → ℝ | ((∫ t, t ∂law θ : ℝ) : EReal) ≤
        orderedRisk (phiDivergenceAmbiguity φ α) (Fin.snoc x (zMax θ))} :=
    hpi.measureReal_eq (p := fun x : Fin m → ℝ ↦ ((∫ t, t ∂law θ : ℝ) : EReal) ≤
      orderedRisk (phiDivergenceAmbiguity φ α) (Fin.snoc x (zMax θ))) hmeas_set
  rw [heq]
  exact h0

/-- For convex lower semicontinuous `φ` on `[0, ∞)`, the distribution-free scalar calibration
infimum `calibrationScalarBound` is bounded above by `divergenceQuantileBound`. -/
theorem calibrationScalarBound_le_divergenceQuantileBound {m : ℕ} {φ : ℝ → ℝ}
    (hcvx : ConvexOn ℝ (Set.Ici (0 : ℝ)) φ) (hlsc : LowerSemicontinuousOn φ (Set.Ici (0 : ℝ)))
    (δ : ℝ) :
    calibrationScalarBound m φ δ ≤ divergenceQuantileBound m φ δ := by
  refine le_sInf ?_
  rintro _ ⟨α, hα, rfl⟩
  refine sInf_le ⟨α, fun Ω _ P _ law _ hInt zMax hZmax Z hindep hlaw ↦ ?_, rfl⟩
  have hperm := isPermInvariant_phiDivergenceAmbiguity (n := m + 1) φ α
  have hmeas := measurableSet_add_majorizationCone_of_isCompact
    (isCompact_phiDivergenceAmbiguity (n := m + 1) hlsc α)
  have hbound := mean_bound_uniformSimplex hInt hZmax hindep hlaw hperm hmeas
  rw [← uniformSimplexMeasure_real_phiDivAdj_le hcvx hlsc α] at hbound
  exact hα.trans hbound

/-- Factorization of `divergence_bound_pre` through the distribution-free scalar calibration
infimum `calibrationScalarBound`. -/
theorem divergence_bound_pre_via_scalar {m : ℕ} {Ω Θ : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} (φ : ℝ → ℝ)
    (hcvx : ConvexOn ℝ (Set.Ici (0 : ℝ)) φ) (hlsc : LowerSemicontinuousOn φ (Set.Ici (0 : ℝ)))
    (δ : ℝ) {Z : Θ → Fin m → Ω → ℝ} {zMax : Θ → ℝ} {law : Θ → Measure ℝ}
    (hlaw_prob : ∀ θ, IsProbabilityMeasure (law θ)) (hInt : ∀ θ, Integrable id (law θ))
    (hZmax : ∀ θ, ∀ᵐ x ∂law θ, x ≤ zMax θ) (hindep : ∀ θ, iIndepFun (Z θ) P)
    (hlaw : ∀ θ i, HasLaw (Z θ i) (law θ) P) :
    alphaStarOf P φ δ Z zMax law ≤ divergenceQuantileBound m φ δ :=
  (alphaStar_le_calibrationScalarBound φ δ hlaw_prob hInt hZmax hindep hlaw).trans
    (calibrationScalarBound_le_divergenceQuantileBound hcvx hlsc δ)

end CalibrationQuantile

/-! ### Finite-sample order-statistic confidence bound (`thm:divergence-bound`) -/

section ConfidenceBound

/-- Law of the real adjoint divergence `phiDivAdjOnSimplex φ ν` for
`ν ~ uniformSimplexMeasure (m + 1)`. -/
def divergenceAdjLaw (m : ℕ) (φ : ℝ → ℝ) : Measure ℝ :=
  (uniformSimplexMeasure (m + 1)).map (phiDivAdjOnSimplex φ)

/-- When `φ` is convex and lower semicontinuous on `[0, ∞)`, `divergenceAdjLaw m φ` is a
probability measure. -/
theorem isProbabilityMeasure_divergenceAdjLaw {m : ℕ} {φ : ℝ → ℝ}
    (hcvx : ConvexOn ℝ (Set.Ici (0 : ℝ)) φ) (hlsc : LowerSemicontinuousOn φ (Set.Ici (0 : ℝ))) :
    IsProbabilityMeasure (divergenceAdjLaw m φ) :=
  (Measure.isProbabilityMeasure_map_iff
    (measurable_phiDivAdjOnSimplex hcvx hlsc).aemeasurable).mpr
      (instIsProbabilityMeasure_uniformSimplexMeasure m)

private lemma divergenceAdjLaw_real_Iic {m : ℕ} {φ : ℝ → ℝ}
    (hcvx : ConvexOn ℝ (Set.Ici (0 : ℝ)) φ) (hlsc : LowerSemicontinuousOn φ (Set.Ici (0 : ℝ)))
    (α : ℝ) :
    (divergenceAdjLaw m φ).real (Set.Iic α) =
      (uniformSimplexMeasure (m + 1)).real {ν | phiDivAdj φ ν ≤ (α : EReal)} := by
  rw [divergenceAdjLaw, map_measureReal_apply (measurable_phiDivAdjOnSimplex hcvx hlsc)
    measurableSet_Iic]
  refine congrArg ENNReal.toReal (measure_congr ?_)
  filter_upwards [ae_mem_simplex_uniformSimplexMeasure m] with ν hν
  change (phiDivAdjOnSimplex φ ν ≤ α) ↔ (phiDivAdj φ ν ≤ (α : EReal))
  rw [← EReal.coe_le_coe_iff, coe_phiDivAdjOnSimplex_eq hcvx hlsc hν]

/-- **Theorem 2 (`thm:divergence-bound`, quantile-bound form)**: given `M > 0` iid samples
`A : Fin M → Ω → ℝ` from `divergenceAdjLaw m φ`, for any `δ ∈ [0, 1]` and `k : Fin M`,
$\mathbb{P}[\alpha_{\mathrm{ub}} \le \alpha_{(k+1)}] \ge 1 - I_{1-\delta}(k+1, M-k)$. -/
theorem divergence_bound {m M : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {φ : ℝ → ℝ} (hcvx : ConvexOn ℝ (Set.Ici (0 : ℝ)) φ)
    (hlsc : LowerSemicontinuousOn φ (Set.Ici (0 : ℝ)))
    {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) (k : Fin M)
    {A : Fin M → Ω → ℝ} (hindep : iIndepFun A P)
    (hlaw : ∀ j, HasLaw (A j) (divergenceAdjLaw m φ) P) :
    1 - TauCeti.regularizedIncompleteBeta ((k.1 : ℝ) + 1) ((M : ℝ) - k.1) (1 - δ) ≤
      P.real {ω | divergenceQuantileBound m φ δ ≤
        ((TauCeti.orderStatistic k (fun j ↦ A j ω) : ℝ) : EReal)} := by
  have hP_prob : IsProbabilityMeasure P := by
    refine ⟨?_⟩
    have h1 := (hlaw k).aemeasurable
    have hp := isProbabilityMeasure_divergenceAdjLaw (m := m) hcvx hlsc
    have hmap := (hlaw k).map_eq
    have huniv : P.map (A k) Set.univ = 1 := by rw [hmap]; exact measure_univ
    rwa [Measure.map_apply_of_aemeasurable h1 MeasurableSet.univ, Set.preimage_univ] at huniv
  let μ_adj := divergenceAdjLaw m φ
  have hμ_prob : IsProbabilityMeasure μ_adj := isProbabilityMeasure_divergenceAdjLaw hcvx hlsc
  rcases eq_or_lt_of_le hδ1 with rfl | hδ_lt
  · have hzero : 1 - (1 : ℝ) = 0 := sub_self 1
    have hbeta0 : TauCeti.regularizedIncompleteBeta ((k.1 : ℝ) + 1) ((M : ℝ) - k.1) 0 = 0 :=
      TauCeti.regularizedIncompleteBeta_eq_zero_of_nonpos (by positivity) _ le_rfl
    have hset : {ω | divergenceQuantileBound m φ 1 ≤
        ((TauCeti.orderStatistic k (fun j ↦ A j ω) : ℝ) : EReal)} = Set.univ := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
      exact sInf_le ⟨TauCeti.orderStatistic k (fun j ↦ A j ω),
        by simp only [Set.mem_ofPred_eq, sub_self]; exact measureReal_nonneg, rfl⟩
    rw [hzero, hbeta0, sub_zero, hset, probReal_univ]
  · let F_div : (Fin (m + 1) → ℝ) → ℝ := centeredPhiDiv φ
    have hF_ub : ∀ ν ∈ simplex (m + 1), F_div ν ≤ max (φ 0) (φ ((m + 1 : ℕ) : ℝ)) :=
      fun ν hν ↦ by
        let Mtop : ℝ := max (φ 0) (φ ((m + 1 : ℕ) : ℝ))
        have hm_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
        have hterm : ∀ i : Fin (m + 1), φ (((m + 1 : ℕ) : ℝ) * ν i) ≤ Mtop := fun i ↦ by
          have hi := mem_Icc_of_mem_simplex hν i
          let a : ℝ := 1 - ν i
          let b : ℝ := ν i
          have hcomb : a • (0 : ℝ) + b • ((m + 1 : ℕ) : ℝ) = ((m + 1 : ℕ) : ℝ) * ν i := by
            simp [a, b, smul_eq_mul, mul_comm]
          have hcv := hcvx.2 (show (0 : ℝ) ∈ Set.Ici 0 from le_rfl)
            (show ((m + 1 : ℕ) : ℝ) ∈ Set.Ici 0 from hm_pos.le)
            (sub_nonneg.mpr hi.2) hi.1 (by ring)
          rw [hcomb] at hcv
          simp only [smul_eq_mul] at hcv
          calc φ (((m + 1 : ℕ) : ℝ) * ν i) ≤ a * φ 0 + b * φ ((m + 1 : ℕ) : ℝ) := hcv
            _ ≤ a * Mtop + b * Mtop :=
              add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) (sub_nonneg.mpr hi.2))
                (mul_le_mul_of_nonneg_left (le_max_right _ _) hi.1)
            _ = Mtop := by simp only [a, b]; ring
        calc F_div ν = ∑ i : Fin (m + 1), φ (((m + 1 : ℕ) : ℝ) * ν i) / ((m + 1 : ℕ) : ℝ) := rfl
          _ ≤ ∑ _ : Fin (m + 1), Mtop / ((m + 1 : ℕ) : ℝ) :=
            Finset.sum_le_sum fun i _ ↦ div_le_div_of_nonneg_right (hterm i) hm_pos.le
          _ = Mtop := by
            rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul,
              mul_div_cancel₀ _ hm_pos.ne']
    have hF_lsc : LowerSemicontinuousOn F_div (simplex (m + 1)) :=
      (lowerSemicontinuousOn_centeredPhiDiv hlsc).mono fun μ hμ ↦ (mem_simplex_iff.mp hμ).1
    obtain ⟨μ_bot, -, hμ_bot⟩ := hF_lsc.exists_isMinOn
      ⟨barycenter (m + 1), barycenter_succ_mem_simplex m⟩ (isCompact_simplex (m + 1))
    let L_bot : ℝ := F_div μ_bot
    let U_top : ℝ := max (φ 0) (φ ((m + 1 : ℕ) : ℝ))
    let S_α : Set ℝ := {α : ℝ | 1 - δ ≤ (uniformSimplexMeasure (m + 1)).real
      {ν | phiDivAdj φ ν ≤ (α : EReal)}}
    have hU_mem : U_top ∈ S_α := by
      change 1 - δ ≤ (uniformSimplexMeasure (m + 1)).real {ν | phiDivAdj φ ν ≤ (U_top : EReal)}
      have hae : ∀ᵐ ν ∂uniformSimplexMeasure (m + 1), phiDivAdj φ ν ≤ (U_top : EReal) := by
        filter_upwards [ae_mem_simplex_uniformSimplexMeasure m] with ν hν
        obtain ⟨hinf, _, _, _⟩ := primal_phiDiv_inf_eq_phiDivAdj hcvx hlsc hν
        have hle_ν : phiDivAdj φ ν ≤ (F_div ν : EReal) := by
          rw [← hinf]
          exact iInf₂_le ν ⟨(mem_simplex_iff.mp hν).1, by simp⟩
        exact hle_ν.trans (EReal.coe_le_coe_iff.mpr (hF_ub ν hν))
      have h1 : (uniformSimplexMeasure (m + 1)).real {ν | phiDivAdj φ ν ≤ (U_top : EReal)} = 1 := by
        have hae_univ : ({ν | phiDivAdj φ ν ≤ (U_top : EReal)} : Set (Fin (m + 1) → ℝ)) =ᵐ[
            uniformSimplexMeasure (m + 1)] Set.univ := by
          filter_upwards [hae] with ν hν
          exact ⟨fun _ ↦ Set.mem_univ ν, fun _ ↦ hν⟩
        rw [Measure.real, measure_congr hae_univ, measure_univ, ENNReal.toReal_one]
      rw [h1]
      exact sub_le_self 1 hδ0
    have hL_lb : ∀ α ∈ S_α, L_bot ≤ α := fun α hα ↦ by
      by_contra! hlt
      have hzero : (uniformSimplexMeasure (m + 1)).real {ν | phiDivAdj φ ν ≤ (α : EReal)} = 0 := by
        have hae : ∀ᵐ ν ∂uniformSimplexMeasure (m + 1), ¬ (phiDivAdj φ ν ≤ (α : EReal)) := by
          filter_upwards [ae_mem_simplex_uniformSimplexMeasure m] with ν hν
          obtain ⟨_, μ₀, hμ₀, hval₀⟩ := primal_phiDiv_inf_eq_phiDivAdj hcvx hlsc hν
          have hμ₀_sum : ∑ i : Fin (m + 1), μ₀ i = 1 := by
            have h := hμ₀.2.2
            simp only [Pi.sub_apply, Finset.sum_sub_distrib, (mem_simplex_iff.mp hν).2] at h
            linarith
          have hL_le : L_bot ≤ F_div μ₀ := hμ_bot (mem_simplex_iff.mpr ⟨hμ₀.1, hμ₀_sum⟩)
          rw [← hval₀, EReal.coe_le_coe_iff]
          exact not_le_of_gt (hlt.trans_le hL_le)
        have hae_empty : ({ν | phiDivAdj φ ν ≤ (α : EReal)} : Set (Fin (m + 1) → ℝ)) =ᵐ[
            uniformSimplexMeasure (m + 1)] (∅ : Set (Fin (m + 1) → ℝ)) := by
          filter_upwards [hae] with ν hν
          exact ⟨fun h ↦ False.elim (hν h), fun h ↦ False.elim h⟩
        rw [Measure.real, measure_congr hae_empty, measure_empty, ENNReal.toReal_zero]
      change 1 - δ ≤ (uniformSimplexMeasure (m + 1)).real {ν | phiDivAdj φ ν ≤ (α : EReal)} at hα
      rw [hzero] at hα
      linarith
    let α_q : ℝ := sInf S_α
    have hq_eq : divergenceQuantileBound m φ δ = (α_q : EReal) := by
      rw [divergenceQuantileBound]
      apply le_antisymm
      · refine ereal_le_of_forall_pos_le_add fun ε hε _ ↦ ?_
        have hlt : α_q < α_q + ε := lt_add_of_pos_right α_q hε
        dsimp only [α_q] at hlt
        obtain ⟨x, hxS, hx_lt⟩ := (csInf_lt_iff ⟨L_bot, hL_lb⟩ ⟨U_top, hU_mem⟩).mp hlt
        have hx_mem : (x : EReal) ∈ (fun α : ℝ ↦ (α : EReal)) '' S_α := ⟨x, hxS, rfl⟩
        exact (sInf_le hx_mem).trans ((EReal.coe_le_coe_iff.mpr hx_lt.le).trans_eq
          (EReal.coe_add α_q ε))
      · refine le_sInf ?_
        rintro _ ⟨α, hα, rfl⟩
        exact EReal.coe_le_coe_iff.mpr (csInf_le ⟨L_bot, hL_lb⟩ hα)
    rw [hq_eq]
    let X : Ω → ℝ := fun ω ↦ TauCeti.orderStatistic k (fun j ↦ A j ω)
    have hX_aem : AEMeasurable X P :=
      (TauCeti.measurable_orderStatistic k).comp_aemeasurable (hindep.hasLaw_pi hlaw).aemeasurable
    have hcompl_eq : {ω | (α_q : EReal) ≤ (X ω : EReal)} = ({ω | X ω < α_q})ᶜ := by
      ext ω; simp [EReal.coe_le_coe_iff]
    have hnull_lt : NullMeasurableSet {ω | X ω < α_q} P := by
      have hm : NullMeasurableSet (hX_aem.mk X ⁻¹' Set.Iio α_q) P :=
        (hX_aem.measurable_mk measurableSet_Iio).nullMeasurableSet
      refine hm.congr ?_
      filter_upwards [hX_aem.ae_eq_mk] with ω hω
      simp [hω]
    rw [hcompl_eq, probReal_compl_eq_one_sub₀ hnull_lt]
    refine sub_le_sub_left ?_ 1
    let B : ℝ := TauCeti.regularizedIncompleteBeta ((k.1 : ℝ) + 1) ((M : ℝ) - k.1) (1 - δ)
    have hB_nn : 0 ≤ B := TauCeti.regularizedIncompleteBeta_nonneg _ _ _
    let E : ℕ → Set Ω := fun n ↦ {ω | X ω ≤ α_q - ((n : ℝ) + 1)⁻¹}
    have hE_mono : Monotone E := fun a b hab ω hω ↦ by
      have hinv : ((b : ℝ) + 1)⁻¹ ≤ ((a : ℝ) + 1)⁻¹ :=
        inv_anti₀ (by positivity) (by exact_mod_cast Nat.add_le_add_right hab 1)
      exact hω.trans (sub_le_sub_left hinv α_q)
    have hE_union : {ω | X ω < α_q} = ⋃ n : ℕ, E n := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_iUnion, E]
      constructor
      · intro hlt
        obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.mpr hlt)
        refine ⟨n, ?_⟩
        rw [one_div] at hn
        linarith
      · rintro ⟨n, hn⟩
        have hpos : (0 : ℝ) < ((n : ℝ) + 1)⁻¹ := by positivity
        linarith
    have hE_le : ∀ n : ℕ, P (E n) ≤ ENNReal.ofReal B := fun n ↦ by
      let t : ℝ := α_q - ((n : ℝ) + 1)⁻¹
      have ht_lt : t < α_q := sub_lt_self α_q (by positivity)
      have hnot : t ∉ S_α := fun hmem ↦ not_lt_of_ge (csInf_le ⟨L_bot, hL_lb⟩ hmem) ht_lt
      have hcdf_lt : ProbabilityTheory.cdf μ_adj t < 1 - δ := by
        rw [cdf_eq_real, divergenceAdjLaw_real_Iic hcvx hlsc t]
        exact not_le.mp hnot
      have hpi := hindep.hasLaw_pi hlaw
      have hmeas_E : P.real (E n) =
          TauCeti.regularizedIncompleteBeta ((k.1 : ℝ) + 1) ((M : ℝ) - k.1)
            (ProbabilityTheory.cdf μ_adj t) := by
        have h1 : P.real (E n) =
            ProbabilityTheory.cdf ((Measure.pi fun _ : Fin M ↦ μ_adj).map
              (TauCeti.orderStatistic k)) t := by
          rw [Measure.cdf_map _ _ (TauCeti.measurable_orderStatistic k).aemeasurable]
          exact hpi.measureReal_eq (p := fun x ↦ TauCeti.orderStatistic k x ≤ t)
            (TauCeti.measurable_orderStatistic k measurableSet_Iic)
        rw [h1, TauCeti.Probability.cdf_map_orderStatistic_pi_eq_regularizedIncompleteBeta]
      have hreal_le : P.real (E n) ≤ B := by
        rw [hmeas_E]
        exact TauCeti.regularizedIncompleteBeta_monotone _ _ hcdf_lt.le
      rw [← ENNReal.ofReal_toReal (measure_ne_top P (E n))]
      exact ENNReal.ofReal_le_ofReal hreal_le
    have hP_le : P {ω | X ω < α_q} ≤ ENNReal.ofReal B := by
      rw [hE_union, hE_mono.measure_iUnion]
      exact iSup_le hE_le
    change (P {ω | X ω < α_q}).toReal ≤ B
    rw [← ENNReal.toReal_ofReal hB_nn]
    exact ENNReal.toReal_mono ENNReal.ofReal_ne_top hP_le

/-- **Theorem 2 (`thm:divergence-bound`, calibrated-radius form)**: for any loss family `(Z, zMax,
law)` calibrated via `alphaStarOf` on `(Ω, P)` and `M` iid samples `A : Fin M → Ω' → ℝ` from
`divergenceAdjLaw m φ` on `(Ω', P')`,
$\mathbb{P}[\alpha_\star \le \alpha_{(k+1)}] \ge 1 - I_{1-\delta}(k+1, M-k)$. -/
theorem divergence_bound_alphaStar {m M : ℕ} {Ω Ω' Θ : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ω'] {P : Measure Ω} [IsProbabilityMeasure P]
    {P' : Measure Ω'} {φ : ℝ → ℝ} (hcvx : ConvexOn ℝ (Set.Ici (0 : ℝ)) φ)
    (hlsc : LowerSemicontinuousOn φ (Set.Ici (0 : ℝ))) {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1)
    {Z : Θ → Fin m → Ω → ℝ} {zMax : Θ → ℝ} {law : Θ → Measure ℝ}
    (hlaw_prob : ∀ θ, IsProbabilityMeasure (law θ)) (hInt : ∀ θ, Integrable id (law θ))
    (hZmax : ∀ θ, ∀ᵐ x ∂law θ, x ≤ zMax θ) (hindepZ : ∀ θ, iIndepFun (Z θ) P)
    (hlawZ : ∀ θ i, HasLaw (Z θ i) (law θ) P) (k : Fin M) {A : Fin M → Ω' → ℝ}
    (hindepA : iIndepFun A P') (hlawA : ∀ j, HasLaw (A j) (divergenceAdjLaw m φ) P') :
    1 - TauCeti.regularizedIncompleteBeta ((k.1 : ℝ) + 1) ((M : ℝ) - k.1) (1 - δ) ≤
      P'.real {ω' | alphaStarOf P φ δ Z zMax law ≤
        ((TauCeti.orderStatistic k (fun j ↦ A j ω') : ℝ) : EReal)} := by
  have hP'_prob : IsProbabilityMeasure P' := by
    refine ⟨?_⟩
    have := isProbabilityMeasure_divergenceAdjLaw (m := m) hcvx hlsc
    have huniv : P'.map (A k) Set.univ = 1 := by rw [(hlawA k).map_eq]; exact measure_univ
    rwa [Measure.map_apply_of_aemeasurable (hlawA k).aemeasurable MeasurableSet.univ,
      Set.preimage_univ] at huniv
  have hpre := divergence_bound_pre hcvx hlsc δ hlaw_prob hInt hZmax hindepZ hlawZ
  have hbound := divergence_bound hcvx hlsc hδ0 hδ1 k hindepA hlawA
  have hsub : {ω' | divergenceQuantileBound m φ δ ≤
      ((TauCeti.orderStatistic k (fun j ↦ A j ω') : ℝ) : EReal)} ⊆
      {ω' | alphaStarOf P φ δ Z zMax law ≤
        ((TauCeti.orderStatistic k (fun j ↦ A j ω') : ℝ) : EReal)} :=
    fun _ hω ↦ hpre.trans hω
  exact hbound.trans (measureReal_mono hsub)

/-- Finite-sample order-statistic confidence bounds (`thm:divergence-bound`) directly from `M`
iid samples `ν : Fin M → Ω' → Fin (m + 1) → ℝ` drawn from `uniformSimplexMeasure (m + 1)` and
evaluated via `phiDivAdjOnSimplex φ`, yielding both the `divergenceQuantileBound` and `alphaStarOf`
coverage guarantees. -/
theorem divergence_bound_of_uniformSimplex_samples {m M : ℕ} {Ω Ω' Θ : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ω'] {P : Measure Ω} [IsProbabilityMeasure P]
    {P' : Measure Ω'} {φ : ℝ → ℝ} (hcvx : ConvexOn ℝ (Set.Ici (0 : ℝ)) φ)
    (hlsc : LowerSemicontinuousOn φ (Set.Ici (0 : ℝ))) {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1)
    {Z : Θ → Fin m → Ω → ℝ} {zMax : Θ → ℝ} {law : Θ → Measure ℝ}
    (hlaw_prob : ∀ θ, IsProbabilityMeasure (law θ)) (hInt : ∀ θ, Integrable id (law θ))
    (hZmax : ∀ θ, ∀ᵐ x ∂law θ, x ≤ zMax θ) (hindepZ : ∀ θ, iIndepFun (Z θ) P)
    (hlawZ : ∀ θ i, HasLaw (Z θ i) (law θ) P) (k : Fin M)
    {ν : Fin M → Ω' → Fin (m + 1) → ℝ} (hindepν : iIndepFun ν P')
    (hlawν : ∀ j, HasLaw (ν j) (uniformSimplexMeasure (m + 1)) P') :
    1 - TauCeti.regularizedIncompleteBeta ((k.1 : ℝ) + 1) ((M : ℝ) - k.1) (1 - δ) ≤
        P'.real {ω' | divergenceQuantileBound m φ δ ≤
          ((TauCeti.orderStatistic k (fun j ↦ phiDivAdjOnSimplex φ (ν j ω')) : ℝ) : EReal)} ∧
      1 - TauCeti.regularizedIncompleteBeta ((k.1 : ℝ) + 1) ((M : ℝ) - k.1) (1 - δ) ≤
        P'.real {ω' | alphaStarOf P φ δ Z zMax law ≤
          ((TauCeti.orderStatistic k (fun j ↦ phiDivAdjOnSimplex φ (ν j ω')) : ℝ) : EReal)} := by
  have hm : Measurable (phiDivAdjOnSimplex (m := m) φ) :=
    measurable_phiDivAdjOnSimplex hcvx hlsc
  have hindepA : iIndepFun (fun j ω' ↦ phiDivAdjOnSimplex φ (ν j ω')) P' :=
    hindepν.comp (fun _ ↦ phiDivAdjOnSimplex φ) (fun _ ↦ hm)
  have hlawA : ∀ j, HasLaw (fun ω' ↦ phiDivAdjOnSimplex φ (ν j ω'))
      (divergenceAdjLaw m φ) P' := fun j ↦
    HasLaw.comp (Y := phiDivAdjOnSimplex φ) ⟨hm.aemeasurable, rfl⟩ (hlawν j)
  exact ⟨divergence_bound hcvx hlsc hδ0 hδ1 k hindepA hlawA,
    divergence_bound_alphaStar hcvx hlsc hδ0 hδ1 hlaw_prob hInt hZmax hindepZ hlawZ
      k hindepA hlawA⟩

/-- Unconditional non-degenerate joint-hypothesis witness for `divergence_bound_alphaStar` and
`divergence_bound_of_uniformSimplex_samples` (`m = 1`, `M = 2`, `Θ = Fin 2`,
`φ = InformationTheory.klFun`, `δ = 1 / 2`, `law = TauCeti.Probability.uniformMeasure 0 1`,
`zMax = 1`, `k = ⟨0, by decide⟩`). -/
theorem exists_divergence_bound_alphaStar_witness :
    ∃ (m M : ℕ) (Ω Ω' Θ : Type) (_ : MeasurableSpace Ω) (_ : MeasurableSpace Ω')
      (P : Measure Ω) (P' : Measure Ω') (φ : ℝ → ℝ) (δ : ℝ)
      (Z : Θ → Fin m → Ω → ℝ) (zMax : Θ → ℝ) (law : Θ → Measure ℝ)
      (k : Fin M) (ν : Fin M → Ω' → Fin (m + 1) → ℝ) (A : Fin M → Ω' → ℝ),
      0 < m ∧ 1 < M ∧ k.1 < M ∧ Nontrivial Θ ∧ IsProbabilityMeasure P ∧ IsProbabilityMeasure P' ∧
        ConvexOn ℝ (Set.Ici (0 : ℝ)) φ ∧ LowerSemicontinuousOn φ (Set.Ici (0 : ℝ)) ∧ φ 1 = 0 ∧
        0 < δ ∧ δ < 1 ∧ (∀ θ, IsProbabilityMeasure (law θ)) ∧
        (∀ θ, Integrable id (law θ)) ∧ (∀ θ, ∀ᵐ x ∂law θ, x ≤ zMax θ) ∧
        (∀ θ, iIndepFun (Z θ) P) ∧ (∀ θ i, HasLaw (Z θ i) (law θ) P) ∧
        iIndepFun ν P' ∧ (∀ j, HasLaw (ν j) (uniformSimplexMeasure (m + 1)) P') ∧
        (∀ j ω', A j ω' = phiDivAdjOnSimplex φ (ν j ω')) ∧
        iIndepFun A P' ∧ (∀ j, HasLaw (A j) (divergenceAdjLaw m φ) P') ∧
        alphaStarOf P φ δ Z zMax law ≤ calibrationScalarBound m φ δ ∧
        calibrationScalarBound m φ δ ≤ divergenceQuantileBound m φ δ ∧
        1 - TauCeti.regularizedIncompleteBeta ((k.1 : ℝ) + 1) ((M : ℝ) - k.1) (1 - δ) ≤
          P'.real {ω' | alphaStarOf P φ δ Z zMax law ≤
            ((TauCeti.orderStatistic k (fun j ↦ A j ω') : ℝ) : EReal)} := by
  let U : Measure ℝ := TauCeti.Probability.uniformMeasure (0 : ℝ) 1
  have hU_prob : IsProbabilityMeasure U :=
    TauCeti.Probability.isProbabilityMeasure_uniformMeasure zero_lt_one
  have hU_vol : U = volume.restrict (Set.Ioc (0 : ℝ) 1) := by
    ext s hs
    rw [TauCeti.Probability.uniformMeasure_apply, Measure.restrict_apply hs]
    simp
  have hInt : Integrable id U := by
    rw [hU_vol]
    exact (continuous_id.continuousOn.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self).integrable
  have hZmax : ∀ᵐ x ∂U, x ≤ (1 : ℝ) := by
    rw [hU_vol]
    exact (ae_restrict_mem measurableSet_Ioc).mono fun _ hx ↦ hx.2
  let P : Measure (Fin 1 → ℝ) := Measure.pi fun _ : Fin 1 ↦ U
  have hP_prob : IsProbabilityMeasure P := Measure.pi.instIsProbabilityMeasure _
  let P' : Measure (Fin 2 → Fin 2 → ℝ) := Measure.pi fun _ : Fin 2 ↦ uniformSimplexMeasure 2
  have hP'_prob : IsProbabilityMeasure P' := Measure.pi.instIsProbabilityMeasure _
  have hm : Measurable (phiDivAdjOnSimplex (m := 1) InformationTheory.klFun) :=
    measurable_phiDivAdjOnSimplex convexOn_klFun lowerSemicontinuousOn_klFun
  have hindepZ : ∀ _ : Fin 2,
      iIndepFun (fun (i : Fin 1) (ω : Fin 1 → ℝ) ↦ ω i) P :=
    fun _ ↦ ProbabilityTheory.iIndepFun_pi fun _ ↦ aemeasurable_id
  have hlawZ : ∀ (_ : Fin 2) (i : Fin 1),
      HasLaw (fun ω : Fin 1 → ℝ ↦ ω i) U P := fun _ i ↦
    ⟨(measurable_pi_apply i).aemeasurable,
      (measurePreserving_eval (fun _ : Fin 1 ↦ U) i).map_eq⟩
  have hindepν : iIndepFun (fun (j : Fin 2) (ω' : Fin 2 → Fin 2 → ℝ) ↦ ω' j) P' :=
    ProbabilityTheory.iIndepFun_pi fun _ ↦ aemeasurable_id
  have hlawν : ∀ j : Fin 2, HasLaw (fun ω' : Fin 2 → Fin 2 → ℝ ↦ ω' j)
      (uniformSimplexMeasure 2) P' := fun j ↦
    ⟨(measurable_pi_apply j).aemeasurable,
      (measurePreserving_eval (fun _ : Fin 2 ↦ uniformSimplexMeasure 2) j).map_eq⟩
  have hindepA : iIndepFun
      (fun (j : Fin 2) (ω' : Fin 2 → Fin 2 → ℝ) ↦
        phiDivAdjOnSimplex InformationTheory.klFun (ω' j)) P' :=
    hindepν.comp (fun _ ↦ phiDivAdjOnSimplex InformationTheory.klFun) (fun _ ↦ hm)
  have hlawA : ∀ j : Fin 2,
      HasLaw (fun ω' : Fin 2 → Fin 2 → ℝ ↦
        phiDivAdjOnSimplex InformationTheory.klFun (ω' j))
          (divergenceAdjLaw 1 InformationTheory.klFun)
        P' :=
    fun j ↦ HasLaw.comp (Y := phiDivAdjOnSimplex InformationTheory.klFun)
      ⟨hm.aemeasurable, rfl⟩ (hlawν j)
  refine ⟨1, 2, Fin 1 → ℝ, Fin 2 → Fin 2 → ℝ, Fin 2, inferInstance, inferInstance, P, P',
    InformationTheory.klFun, 1 / 2, fun _ i ω ↦ ω i, fun _ ↦ 1, fun _ ↦ U,
    ⟨0, by decide⟩, fun j ω' ↦ ω' j, fun j ω' ↦ phiDivAdjOnSimplex InformationTheory.klFun (ω' j),
    Nat.zero_lt_one, by decide, by decide, inferInstance, hP_prob, hP'_prob, convexOn_klFun,
    lowerSemicontinuousOn_klFun, InformationTheory.klFun_one, by norm_num, by norm_num,
    fun _ ↦ hU_prob, fun _ ↦ hInt, fun _ ↦ hZmax, hindepZ, hlawZ, hindepν, hlawν,
    fun _ _ ↦ rfl, hindepA, hlawA,
    alphaStar_le_calibrationScalarBound InformationTheory.klFun (1 / 2)
      (fun _ ↦ hU_prob) (fun _ ↦ hInt) (fun _ ↦ hZmax) hindepZ hlawZ,
    calibrationScalarBound_le_divergenceQuantileBound convexOn_klFun lowerSemicontinuousOn_klFun
      (1 / 2),
    divergence_bound_alphaStar convexOn_klFun lowerSemicontinuousOn_klFun
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) ≤ 1)
      (fun _ ↦ hU_prob) (fun _ ↦ hInt) (fun _ ↦ hZmax) hindepZ hlawZ
      ⟨0, by decide⟩ hindepA hlawA⟩

/-- Explicit two-point evaluation confirming non-vacuity of `phiDivAdj` on `InformationTheory.klFun`
and `simplex 2`: `phiDivAdj klFun (barycenter 2) = 0` and
`phiDivAdj klFun ![0, 1] = ((Real.log 2 : ℝ) : EReal)`. -/
theorem phiDivAdj_klFun_two_point :
    phiDivAdj InformationTheory.klFun (barycenter 2) = 0 ∧
      phiDivAdj InformationTheory.klFun ![0, 1] = ((Real.log 2 : ℝ) : EReal) := by
  constructor
  · rw [phiDivAdj_def]
    refine le_antisymm (iSup₂_le fun lam _ ↦ ?_) ?_
    · simp only [barycenter_apply, Nat.cast_ofNat, phiDivConjugate_klFun, ← EReal.coe_mul,
        ← EReal.coe_sub, ← EReal.coe_finsetSum, ← EReal.coe_zero, EReal.coe_le_coe_iff,
        Fin.sum_univ_two]
      have h0 : 2⁻¹ * lam 0 - 2⁻¹ * (Real.exp (lam 0) - 1) ≤ 0 := by
        linarith [Real.add_one_le_exp (lam 0)]
      have h1 : 2⁻¹ * lam 1 - 2⁻¹ * (Real.exp (lam 1) - 1) ≤ 0 := by
        linarith [Real.add_one_le_exp (lam 1)]
      exact add_nonpos h0 h1
    · refine le_iSup₂_of_le (0 : Fin 2 → ℝ) (fun _ _ _ ↦ le_rfl) ?_
      simp [phiDivConjugate_klFun]
  · rw [phiDivAdj_def]
    refine le_antisymm (iSup₂_le fun lam _ ↦ ?_) ?_
    · simp only [phiDivConjugate_klFun, ← EReal.coe_mul, ← EReal.coe_sub,
        ← EReal.coe_finsetSum, EReal.coe_le_coe_iff, Fin.sum_univ_two, Matrix.cons_val_zero,
        Matrix.cons_val_one, zero_mul, one_mul, zero_sub]
      have hexp0 : 0 < Real.exp (lam 0) := Real.exp_pos _
      have hexp_opt : lam 1 - Real.log 2 + 1 ≤ Real.exp (lam 1) / 2 := by
        have h := Real.add_one_le_exp (lam 1 - Real.log 2)
        rw [Real.exp_sub, Real.exp_log two_pos] at h
        exact h
      linarith
    · refine ereal_le_of_forall_pos_le_add fun ε hε _ ↦ ?_
      have hexp_tend : Tendsto (fun t : ℝ ↦ (2 : ℝ)⁻¹ * Real.exp (-t)) atTop (𝓝 0) := by
        have ht : Tendsto (fun t : ℝ ↦ Real.exp (-t)) atTop (𝓝 0) :=
          Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot
        simpa using tendsto_const_nhds.mul ht
      obtain ⟨N, hN⟩ := eventually_atTop.mp (hexp_tend.eventually (gt_mem_nhds hε))
      let K : ℝ := max N 0
      have hK_le : -K ≤ Real.log 2 := by
        have : 0 ≤ K := le_max_right N 0
        have : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
        linarith
      let lam : Fin 2 → ℝ := ![-K, Real.log 2]
      have hlam : lam ∈ monotoneCone 2 := by
        rw [mem_monotoneCone_iff, Fin.monotone_iff_le_succ]
        intro i
        fin_cases i
        simpa [lam] using hK_le
      have hval_ge : ((Real.log 2 : ℝ) : EReal) ≤
          (∑ i : Fin 2, (((![(0 : ℝ), 1] i * lam i : ℝ) : EReal) -
            ((((2 : ℕ) : ℝ)⁻¹ : ℝ) : EReal) * phiDivConjugate InformationTheory.klFun (lam i))) +
            (ε : EReal) := by
        simp only [Nat.cast_ofNat, phiDivConjugate_klFun, ← EReal.coe_mul, ← EReal.coe_sub,
          ← EReal.coe_finsetSum, ← EReal.coe_add, EReal.coe_le_coe_iff, Fin.sum_univ_two,
          lam, Matrix.cons_val_zero, Matrix.cons_val_one, zero_mul, one_mul, zero_sub,
          Real.exp_log two_pos]
        have hK_eps : (2 : ℝ)⁻¹ * Real.exp (-K) < ε := hN K (le_max_left N 0)
        linarith
      exact hval_ge.trans (add_le_add (le_iSup₂_of_le lam hlam le_rfl) le_rfl)

end ConfidenceBound

end Papers.arxiv_2303_09196
