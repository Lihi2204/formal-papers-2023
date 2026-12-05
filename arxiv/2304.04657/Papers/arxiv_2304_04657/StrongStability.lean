module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: László Györfi, Attila Lovas, Miklós
   Rásonyi, "On the strong stability of ergodic iterations", arXiv:2304.04657,
   https://arxiv.org/abs/2304.04657, DOI: https://doi.org/10.1017/jpr.2024.70. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2304_04657.Basic

import Mathlib.Analysis.Asymptotics.SpecificAsymptotics
import Mathlib.MeasureTheory.Measure.Portmanteau

/-!
# Stationary Solutions, Strong Stability, Forward Coupling, and Strong Laws

This module develops stationary solution concepts, strong stability, forward coupling, and the
strong law of large numbers (SLLN) interfaces for Györfi, Lovas, and Rásonyi, *On the strong
stability of ergodic iterations* (`arXiv:2304.04657`):

- Strong and weak stationary solutions (`IsStrongIterSolution`, `IsWeakIterSolution`) and their
  trajectory realization properties.
- Strong stability (`IsStronglyStable`), uniqueness of the invariant witness law
  (`identDistrib_witness_of_isStronglyStable`), and forward coupling (`IsForwardCoupled`) including
  the integer-valued coupling implication.
- The strong law of large numbers (`SatisfiesSLLN`, `SatisfiesSLLNMap`, Definition 2) and its
  general deduction from strong stability and witness integrability (`Remark 1`).

## Main declarations

- `Papers.arxiv_2304_04657.IsStrongIterSolution`, `Papers.arxiv_2304_04657.IsWeakIterSolution`.
- `Papers.arxiv_2304_04657.IsStronglyStable`,
  `Papers.arxiv_2304_04657.identDistrib_witness_of_isStronglyStable`,
  `Papers.arxiv_2304_04657.IsForwardCoupled`,
  `Papers.arxiv_2304_04657.isForwardCoupled_of_tendsto_sub_zero_of_intValued`.
- `Papers.arxiv_2304_04657.SatisfiesSLLN`, `Papers.arxiv_2304_04657.SatisfiesSLLNMap`,
  `Papers.arxiv_2304_04657.satisfiesSLLNMap_of_witness_integrable`,
  `Papers.arxiv_2304_04657.satisfiesSLLN_of_witness_integrable`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2304.04657`):
- Section 1 (lines 154–160): `IsStrongIterSolution`, `IsWeakIterSolution`.
- Section 1 (`\label{def1}`, lines 165–180) & Section 4 (line 711): `IsStronglyStable`,
  `IsForwardCoupled`, `isForwardCoupled_of_tendsto_sub_zero_of_intValued`.
- Section 2 (Definition 2, lines 386–394; Remark 1, lines 396–407): `SatisfiesSLLN`,
  `SatisfiesSLLNMap`, `satisfiesSLLNMap_of_witness_integrable`,
  `satisfiesSLLN_of_witness_integrable`.

## Formalization Notes

None in this module.
-/

public section

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2304_04657

section Solutions

section StrongSolution
variable {Ω S α : Type*} [MeasurableSpace Ω] [MeasurableSpace S]

/-- A two-sided process `X : ℤ → Ω → S` is a *strong solution* of the iteration driven by
`(F, Z)` under `μ` if `X` is two-sided strictly stationary and satisfies
`X (i + 1) ω = F (X i ω) (Z (i + 1) ω)` `μ`-almost everywhere for every `i : ℤ`. -/
def IsStrongIterSolution (F : S → α → S) (X : ℤ → Ω → S) (Z : ℤ → Ω → α)
    (μ : Measure Ω) : Prop :=
  IsTwoSidedStationaryProcess X μ ∧ ∀ i : ℤ, ∀ᵐ ω ∂μ, X (i + 1) ω = F (X i ω) (Z (i + 1) ω)

/-- Definitional expansion of `IsStrongIterSolution`. -/
lemma isStrongIterSolution_def (F : S → α → S) (X : ℤ → Ω → S) (Z : ℤ → Ω → α) (μ : Measure Ω) :
    IsStrongIterSolution F X Z μ = (IsTwoSidedStationaryProcess X μ ∧
      ∀ i : ℤ, ∀ᵐ ω ∂μ, X (i + 1) ω = F (X i ω) (Z (i + 1) ω)) := by rfl

@[simp, grind =] lemma isStrongIterSolution_iff {F : S → α → S} {X : ℤ → Ω → S}
    {Z : ℤ → Ω → α} {μ : Measure Ω} :
    IsStrongIterSolution F X Z μ ↔ IsTwoSidedStationaryProcess X μ ∧
      ∀ i : ℤ, ∀ᵐ ω ∂μ, X (i + 1) ω = F (X i ω) (Z (i + 1) ω) := by rfl

/-- Any strong solution satisfies `forwardIterRand F Z (X 0) n =ᵐ[μ] X n` for every `n : ℕ`. -/
theorem IsStrongIterSolution.forwardIterRand_ae_eq {F : S → α → S} {X : ℤ → Ω → S}
    {Z : ℤ → Ω → α} {μ : Measure Ω} (hX : IsStrongIterSolution F X Z μ) (n : ℕ) :
    forwardIterRand F Z (X 0) n =ᵐ[μ] X n := by
  rcases isStrongIterSolution_iff.mp hX with ⟨_, hrec⟩
  induction n with
  | zero => simp
  | succ n ih =>
    filter_upwards [ih, hrec (n : ℤ)] with ω hω_eq hω_rec
    rw [forwardIterRand_succ, hω_eq, ← hω_rec]; simp

/-- The forward iteration initialized at `X 0` for a strong solution is strictly stationary. -/
theorem IsStrongIterSolution.isStationaryProcess_forwardIterRand {F : S → α → S} {X : ℤ → Ω → S}
    {Z : ℤ → Ω → α} {μ : Measure Ω} (hX : IsStrongIterSolution F X Z μ) :
    IsStationaryProcess (forwardIterRand F Z (X 0)) μ :=
  (isStrongIterSolution_iff.mp hX).1.toOneSided_zero.congr_ae
    fun n ↦ (hX.forwardIterRand_ae_eq n).symm

/-- If a strong solution is two-sided ergodic, then the forward iteration initialized at `X 0` is
ergodic. -/
theorem IsStrongIterSolution.isErgodicProcess_forwardIterRand {F : S → α → S} {X : ℤ → Ω → S}
    {Z : ℤ → Ω → α} {μ : Measure Ω} (hX : IsStrongIterSolution F X Z μ)
    (hX_erg : IsTwoSidedErgodicProcess X μ) : IsErgodicProcess (forwardIterRand F Z (X 0)) μ :=
  hX_erg.toOneSided_zero.congr_ae fun n ↦ (hX.forwardIterRand_ae_eq n).symm

end StrongSolution

section WeakSolution
variable {Ω Ω' S α : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
  [MeasurableSpace S] [MeasurableSpace α]

/-- A two-sided process `X' : ℤ → Ω' → S` under `μ'` is a *weak solution* of the iteration driven
by `(F, Z)` under `μ` if `X'` is two-sided strictly stationary and there exists a coordinatewise
a.e. measurable process `Z' : ℤ → Ω' → α` with the same two-sided path law as `Z` such that
`(X', Z')` satisfies the recursion `μ'`-almost everywhere. -/
def IsWeakIterSolution (F : S → α → S) (X' : ℤ → Ω' → S) (μ' : Measure Ω')
    (Z : ℤ → Ω → α) (μ : Measure Ω) : Prop :=
  IsTwoSidedStationaryProcess X' μ' ∧
    ∃ Z' : ℤ → Ω' → α, (∀ i : ℤ, AEMeasurable (Z' i) μ') ∧
      twoSidedPathLaw μ' Z' = twoSidedPathLaw μ Z ∧
      ∀ i : ℤ, ∀ᵐ ω' ∂μ', X' (i + 1) ω' = F (X' i ω') (Z' (i + 1) ω')

/-- Definitional expansion of `IsWeakIterSolution`. -/
lemma isWeakIterSolution_def (F : S → α → S) (X' : ℤ → Ω' → S) (μ' : Measure Ω')
    (Z : ℤ → Ω → α) (μ : Measure Ω) :
    IsWeakIterSolution F X' μ' Z μ = (IsTwoSidedStationaryProcess X' μ' ∧
      ∃ Z' : ℤ → Ω' → α, (∀ i : ℤ, AEMeasurable (Z' i) μ') ∧
        twoSidedPathLaw μ' Z' = twoSidedPathLaw μ Z ∧
        ∀ i : ℤ, ∀ᵐ ω' ∂μ', X' (i + 1) ω' = F (X' i ω') (Z' (i + 1) ω')) := by rfl

@[simp, grind =] lemma isWeakIterSolution_iff {F : S → α → S} {X' : ℤ → Ω' → S} {μ' : Measure Ω'}
    {Z : ℤ → Ω → α} {μ : Measure Ω} :
    IsWeakIterSolution F X' μ' Z μ ↔ IsTwoSidedStationaryProcess X' μ' ∧
      ∃ Z' : ℤ → Ω' → α, (∀ i : ℤ, AEMeasurable (Z' i) μ') ∧
        twoSidedPathLaw μ' Z' = twoSidedPathLaw μ Z ∧
        ∀ i : ℤ, ∀ᵐ ω' ∂μ', X' (i + 1) ω' = F (X' i ω') (Z' (i + 1) ω') := by rfl

/-- Every strong iteration solution with a.e. measurable driving sequence is a weak iteration
solution on the same probability space. -/
theorem IsStrongIterSolution.isWeakIterSolution {F : S → α → S} {X : ℤ → Ω → S}
    {Z : ℤ → Ω → α} {μ : Measure Ω} (hX : IsStrongIterSolution F X Z μ)
    (hZ : ∀ i : ℤ, AEMeasurable (Z i) μ) : IsWeakIterSolution F X μ Z μ := by
  rcases isStrongIterSolution_iff.mp hX with ⟨hstat, hrec⟩
  exact isWeakIterSolution_iff.mpr ⟨hstat, Z, hZ, rfl, hrec⟩

end WeakSolution

end Solutions

section StrongStabilityAndCoupling

/-- Strong stability (`Definition 1`) of the random iteration generated by `(F, Z)`
under `μ`: there exists a random initialization `VStar` yielding an ergodic process
`n ↦ forwardIterRand F Z VStar n`, and for every measurable initialization `V`,
`dist (forwardIterRand F Z V n ω) (forwardIterRand F Z VStar n ω)` converges to `0`
`μ`-almost surely. -/
def IsStronglyStable {Ω S α : Type*} [MeasurableSpace Ω] [PseudoMetricSpace S]
    [MeasurableSpace S] (F : S → α → S) (Z : ℤ → Ω → α) (μ : Measure Ω) : Prop :=
  ∃ VStar : Ω → S, IsErgodicProcess (forwardIterRand F Z VStar) μ ∧
    ∀ V : Ω → S, Measurable V → ∀ᵐ ω ∂μ,
      Tendsto (fun n : ℕ ↦ dist (forwardIterRand F Z V n ω) (forwardIterRand F Z VStar n ω))
        atTop (𝓝 0)

/-- Definitional expansion of `IsStronglyStable`. -/
lemma isStronglyStable_def {Ω S α : Type*} [MeasurableSpace Ω] [PseudoMetricSpace S]
    [MeasurableSpace S] (F : S → α → S) (Z : ℤ → Ω → α) (μ : Measure Ω) :
    IsStronglyStable F Z μ =
      (∃ VStar : Ω → S, IsErgodicProcess (forwardIterRand F Z VStar) μ ∧
        ∀ V : Ω → S, Measurable V → ∀ᵐ ω ∂μ,
          Tendsto (fun n : ℕ ↦ dist (forwardIterRand F Z V n ω) (forwardIterRand F Z VStar n ω))
            atTop (𝓝 0)) := by rfl

@[simp, grind =] lemma isStronglyStable_iff {Ω S α : Type*} [MeasurableSpace Ω]
    [PseudoMetricSpace S] [MeasurableSpace S] {F : S → α → S} {Z : ℤ → Ω → α} {μ : Measure Ω} :
    IsStronglyStable F Z μ ↔
      ∃ VStar : Ω → S, IsErgodicProcess (forwardIterRand F Z VStar) μ ∧
        ∀ V : Ω → S, Measurable V → ∀ᵐ ω ∂μ,
          Tendsto (fun n : ℕ ↦ dist (forwardIterRand F Z V n ω) (forwardIterRand F Z VStar n ω))
            atTop (𝓝 0) := by rfl

/-- Normed-group characterization of `IsStronglyStable` using difference convergence to `0`. -/
theorem isStronglyStable_iff_tendsto_sub_zero {Ω E α : Type*} [MeasurableSpace Ω]
    [SeminormedAddCommGroup E] [MeasurableSpace E] {F : E → α → E} {Z : ℤ → Ω → α}
    {μ : Measure Ω} :
    IsStronglyStable F Z μ ↔
      ∃ VStar : Ω → E, IsErgodicProcess (forwardIterRand F Z VStar) μ ∧
        ∀ V : Ω → E, Measurable V → ∀ᵐ ω ∂μ,
          Tendsto (fun n : ℕ ↦ forwardIterRand F Z V n ω - forwardIterRand F Z VStar n ω)
            atTop (𝓝 0) := by
  simp only [isStronglyStable_iff, dist_eq_norm, ← tendsto_zero_iff_norm_tendsto_zero]

/-- Constructor for `IsStronglyStable` from unrestricted convergence over all initial vectors
`V : Ω → S`. -/
theorem IsStronglyStable.of_forall_init {Ω S α : Type*} [MeasurableSpace Ω] [PseudoMetricSpace S]
    [MeasurableSpace S] {F : S → α → S} {Z : ℤ → Ω → α} {μ : Measure Ω} (VStar : Ω → S)
    (hErg : IsErgodicProcess (forwardIterRand F Z VStar) μ)
    (hconv : ∀ V : Ω → S, ∀ᵐ ω ∂μ,
      Tendsto (fun n : ℕ ↦ dist (forwardIterRand F Z V n ω) (forwardIterRand F Z VStar n ω))
        atTop (𝓝 0)) :
    IsStronglyStable F Z μ := isStronglyStable_iff.mpr ⟨VStar, hErg, fun V _ ↦ hconv V⟩

/-- Pathwise upgrade of measurable-initialization convergence to any `μ`-a.e. measurable
initialization `V` via `hV.mk V`. -/
theorem ae_tendsto_forwardIterRand_of_aemeasurable {Ω S α : Type*} [MeasurableSpace Ω]
    [PseudoMetricSpace S] [MeasurableSpace S] {F : S → α → S} {Z : ℤ → Ω → α}
    {μ : Measure Ω} {Y : ℕ → Ω → S}
    (h : ∀ V : Ω → S, Measurable V → ∀ᵐ ω ∂μ,
      Tendsto (fun n : ℕ ↦ dist (forwardIterRand F Z V n ω) (Y n ω)) atTop (𝓝 0))
    {V : Ω → S} (hV : AEMeasurable V μ) :
    ∀ᵐ ω ∂μ, Tendsto (fun n : ℕ ↦ dist (forwardIterRand F Z V n ω) (Y n ω)) atTop (𝓝 0) := by
  filter_upwards [h (hV.mk V) hV.measurable_mk, hV.ae_eq_mk] with ω hω hmk
  exact hω.congr fun n ↦ by rw [forwardIterRand_def, forwardIterRand_def, hmk]

/-- Uniqueness of the invariant initial law: any two initial random vectors generating ergodic
forward iterations whose trajectories converge a.s. in distance are identically distributed. -/
theorem identDistrib_witness_of_isStronglyStable {Ω S α : Type*} [MeasurableSpace Ω]
    [MetricSpace S] [MeasurableSpace S] [BorelSpace S] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {F : S → α → S} {Z : ℤ → Ω → α} {V₁ V₂ : Ω → S}
    (hV₁ : IsErgodicProcess (forwardIterRand F Z V₁) μ)
    (hV₂ : IsErgodicProcess (forwardIterRand F Z V₂) μ)
    (hdist : ∀ᵐ ω ∂μ,
      Tendsto (fun n : ℕ ↦ dist (forwardIterRand F Z V₁ n ω) (forwardIterRand F Z V₂ n ω))
        atTop (𝓝 0)) :
    IdentDistrib V₁ V₂ μ μ := by
  have hV₁_meas : AEMeasurable V₁ μ := by simpa using hV₁.aemeasurable 0
  have hV₂_meas : AEMeasurable V₂ μ := by simpa using hV₂.aemeasurable 0
  let ν₁ : ProbabilityMeasure S :=
    ⟨μ.map V₁, (Measure.isProbabilityMeasure_map_iff hV₁_meas).mpr inferInstance⟩
  let ν₂ : ProbabilityMeasure S :=
    ⟨μ.map V₂, (Measure.isProbabilityMeasure_map_iff hV₂_meas).mpr inferInstance⟩
  have htend_prob : Tendsto (fun _ : ℕ ↦ ν₁) atTop (𝓝 ν₂) := by
    rw [tendsto_iff_forall_lipschitz_integral_tendsto]
    intro f ⟨C, hC⟩ ⟨L, hL⟩
    have hf_meas : Measurable f := hL.continuous.measurable
    let x₀ : S := V₁ (nonempty_of_isProbabilityMeasure μ).some
    have hint_f : ∀ n, Integrable (fun ω ↦ f (forwardIterRand F Z V₁ n ω)) μ ∧
        Integrable (fun ω ↦ f (forwardIterRand F Z V₂ n ω)) μ := fun n ↦ by
      refine ⟨Integrable.of_bound
        (hf_meas.comp_aemeasurable (hV₁.aemeasurable n)).aestronglyMeasurable
        (|f x₀| + C) (Eventually.of_forall fun ω ↦ ?_),
        Integrable.of_bound
        (hf_meas.comp_aemeasurable (hV₂.aemeasurable n)).aestronglyMeasurable
        (|f x₀| + C) (Eventually.of_forall fun ω ↦ ?_)⟩
      · rw [Real.norm_eq_abs]
        exact sub_le_iff_le_add'.mp
          ((abs_sub_abs_le_abs_sub (f (forwardIterRand F Z V₁ n ω)) (f x₀)).trans
            (by simpa only [Real.dist_eq] using hC _ x₀))
      · rw [Real.norm_eq_abs]
        exact sub_le_iff_le_add'.mp
          ((abs_sub_abs_le_abs_sub (f (forwardIterRand F Z V₂ n ω)) (f x₀)).trans
            (by simpa only [Real.dist_eq] using hC _ x₀))
    have hdiff_tend : Tendsto (fun n : ℕ ↦
        ∫ ω, |f (forwardIterRand F Z V₁ n ω) - f (forwardIterRand F Z V₂ n ω)| ∂μ) atTop
          (𝓝 0) := by
      rw [← integral_zero Ω ℝ]
      refine tendsto_integral_of_dominated_convergence (fun _ ↦ C)
        (fun n ↦ ((hint_f n).1.sub (hint_f n).2).aestronglyMeasurable.norm)
        (integrable_const C) (fun n ↦ Eventually.of_forall fun ω ↦ ?_) ?_
      · rw [Real.norm_eq_abs, abs_abs, ← Real.dist_eq]; exact hC _ _
      · filter_upwards [hdist] with ω hω
        have hle : ∀ n, |f (forwardIterRand F Z V₁ n ω) - f (forwardIterRand F Z V₂ n ω)| ≤
            (L : ℝ) * dist (forwardIterRand F Z V₁ n ω) (forwardIterRand F Z V₂ n ω) := fun n ↦ by
          simpa only [← Real.dist_eq] using
            hL.dist_le_mul (forwardIterRand F Z V₁ n ω) (forwardIterRand F Z V₂ n ω)
        exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
          (by simpa only [mul_zero] using hω.const_mul (L : ℝ)) (fun _ ↦ abs_nonneg _) hle
    have hconst_eq : ∫ x, f x ∂(ν₁ : Measure S) = ∫ x, f x ∂(ν₂ : Measure S) := by
      have h_le : ∀ n : ℕ, |∫ x, f x ∂(ν₁ : Measure S) - ∫ x, f x ∂(ν₂ : Measure S)| ≤
          ∫ ω, |f (forwardIterRand F Z V₁ n ω) - f (forwardIterRand F Z V₂ n ω)| ∂μ := fun n ↦ by
        have h1 : ∫ x, f x ∂(ν₁ : Measure S) = ∫ ω, f (forwardIterRand F Z V₁ n ω) ∂μ := by
          change ∫ x, f x ∂(μ.map V₁) = _
          rw [integral_map hV₁_meas hf_meas.aestronglyMeasurable]
          have hid := (hV₁.isStationaryProcess.identDistrib_coord n).comp hf_meas
          simpa using hid.integral_eq.symm
        have h2 : ∫ x, f x ∂(ν₂ : Measure S) = ∫ ω, f (forwardIterRand F Z V₂ n ω) ∂μ := by
          change ∫ x, f x ∂(μ.map V₂) = _
          rw [integral_map hV₂_meas hf_meas.aestronglyMeasurable]
          have hid := (hV₂.isStationaryProcess.identDistrib_coord n).comp hf_meas
          simpa using hid.integral_eq.symm
        rw [h1, h2, ← integral_sub (hint_f n).1 (hint_f n).2, ← Real.norm_eq_abs]
        exact norm_integral_le_integral_norm _
      exact sub_eq_zero.mp (abs_nonpos_iff.mp
        (le_of_tendsto_of_tendsto' tendsto_const_nhds hdiff_tend h_le))
    simpa only [hconst_eq] using tendsto_const_nhds
  exact ⟨hV₁_meas, hV₂_meas, congrArg ProbabilityMeasure.toMeasure
    (tendsto_nhds_unique tendsto_const_nhds htend_prob)⟩

/-- Any two witnesses of strong stability for `(F, Z)` have identical marginal distributions. -/
theorem identDistrib_of_isStronglyStable_witnesses {Ω S α : Type*} [MeasurableSpace Ω]
    [MetricSpace S] [MeasurableSpace S] [BorelSpace S] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {F : S → α → S} {Z : ℤ → Ω → α} {V₁ V₂ : Ω → S}
    (hV₁ : IsErgodicProcess (forwardIterRand F Z V₁) μ)
    (hV₂ : IsErgodicProcess (forwardIterRand F Z V₂) μ)
    (hconv₂ : ∀ V : Ω → S, Measurable V → ∀ᵐ ω ∂μ,
      Tendsto (fun n : ℕ ↦ dist (forwardIterRand F Z V n ω) (forwardIterRand F Z V₂ n ω))
        atTop (𝓝 0)) :
    IdentDistrib V₁ V₂ μ μ :=
  identDistrib_witness_of_isStronglyStable hV₁ hV₂
    (ae_tendsto_forwardIterRand_of_aemeasurable hconv₂ (by simpa using hV₁.aemeasurable 0))

/-- Two processes `X, X' : ℕ → Ω → S` are *forward coupled* under `μ` if almost surely they agree
from some random index `τ : ℕ` onward (`∀ n > τ, X' n ω = X n ω`). -/
def IsForwardCoupled {Ω S : Type*} [MeasurableSpace Ω] (X X' : ℕ → Ω → S)
    (μ : Measure Ω) : Prop :=
  ∀ᵐ ω ∂μ, ∃ τ : ℕ, ∀ n > τ, X' n ω = X n ω

/-- Definitional expansion of `IsForwardCoupled`. -/
lemma isForwardCoupled_def {Ω S : Type*} [MeasurableSpace Ω] (X X' : ℕ → Ω → S)
    (μ : Measure Ω) :
    IsForwardCoupled X X' μ = (∀ᵐ ω ∂μ, ∃ τ : ℕ, ∀ n > τ, X' n ω = X n ω) := by rfl

@[simp, grind =] lemma isForwardCoupled_iff {Ω S : Type*} [MeasurableSpace Ω] {X X' : ℕ → Ω → S}
    {μ : Measure Ω} : IsForwardCoupled X X' μ ↔ ∀ᵐ ω ∂μ, ∃ τ : ℕ, ∀ n > τ, X' n ω = X n ω := by
  rfl

/-- Symmetry of forward coupling. -/
theorem IsForwardCoupled.symm {Ω S : Type*} [MeasurableSpace Ω] {X X' : ℕ → Ω → S}
    {μ : Measure Ω} (h : IsForwardCoupled X X' μ) : IsForwardCoupled X' X μ := by
  rw [isForwardCoupled_iff] at h ⊢
  filter_upwards [h] with ω ⟨τ, hτ⟩; exact ⟨τ, fun n hn ↦ (hτ n hn).symm⟩

/-- Transitivity of forward coupling. -/
theorem IsForwardCoupled.trans {Ω S : Type*} [MeasurableSpace Ω] {X X' X'' : ℕ → Ω → S}
    {μ : Measure Ω} (h₁ : IsForwardCoupled X X' μ) (h₂ : IsForwardCoupled X' X'' μ) :
    IsForwardCoupled X X'' μ := by
  rw [isForwardCoupled_iff] at h₁ h₂ ⊢
  filter_upwards [h₁, h₂] with ω ⟨τ₁, hτ₁⟩ ⟨τ₂, hτ₂⟩
  exact ⟨max τ₁ τ₂, fun n hn ↦ (hτ₂ n (lt_of_le_of_lt (le_max_right _ _) hn)).trans
    (hτ₁ n (lt_of_le_of_lt (le_max_left _ _) hn))⟩

/-- Forward coupling implies almost sure convergence of distances to `0`. -/
theorem ae_tendsto_dist_zero_of_isForwardCoupled {Ω S : Type*} [MeasurableSpace Ω]
    [PseudoMetricSpace S] {X X' : ℕ → Ω → S} {μ : Measure Ω} (h : IsForwardCoupled X X' μ) :
    ∀ᵐ ω ∂μ, Tendsto (fun n : ℕ ↦ dist (X n ω) (X' n ω)) atTop (𝓝 0) := by
  rw [isForwardCoupled_iff] at h
  filter_upwards [h] with ω ⟨τ, hτ⟩
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_gt_atTop τ] with n hn; simp [hτ n hn]

/-- Integer-valued Euclidean processes whose difference tends to `0` almost surely are forward
coupled. -/
theorem isForwardCoupled_of_tendsto_sub_zero_of_intValued {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {d : ℕ} {X X' : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    (hint : ∀ n : ℕ, ∀ᵐ ω ∂μ, IsIntValuedVec (X n ω) ∧ IsIntValuedVec (X' n ω))
    (htend : ∀ᵐ ω ∂μ, Tendsto (fun n : ℕ ↦ X n ω - X' n ω) atTop (𝓝 0)) :
    IsForwardCoupled X X' μ := by
  rw [isForwardCoupled_iff]
  filter_upwards [ae_all_iff.mpr hint, htend] with ω hω_int hω_tend
  have hnorm : Tendsto (fun n : ℕ ↦ ‖X n ω - X' n ω‖) atTop (𝓝 0) := by
    simpa only [norm_zero] using hω_tend.norm
  obtain ⟨τ, hτ⟩ := eventually_atTop.mp (hnorm.eventually_lt_const zero_lt_one)
  exact ⟨τ, fun n hn ↦ ((hω_int n).1.eq_of_norm_sub_lt_one (hω_int n).2 (hτ n hn.le)).symm⟩

end StrongStabilityAndCoupling

section SLLN

/-- A strongly stable random iteration on a normed space `E` satisfies the *strong law of large
numbers (SLLN)* (`Definition 2`) under `μ` if there is a strong-stability witness `VStar` that is
`μ`-integrable and for every deterministic `v : E`, the Cesàro averages
`(n : ℝ)⁻¹ • ∑ i ∈ Icc 1 n, X_i(v)` converge `μ`-a.s. to `∫ ω', VStar ω' ∂μ`. -/
def SatisfiesSLLN {Ω E α : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] (F : E → α → E) (Z : ℤ → Ω → α) (μ : Measure Ω) : Prop :=
  ∃ VStar : Ω → E, IsErgodicProcess (forwardIterRand F Z VStar) μ ∧
    (∀ V : Ω → E, Measurable V → ∀ᵐ ω ∂μ,
      Tendsto (fun n : ℕ ↦ forwardIterRand F Z V n ω - forwardIterRand F Z VStar n ω)
        atTop (𝓝 0)) ∧
    Integrable VStar μ ∧
    ∀ v : E, ∀ᵐ ω ∂μ,
      Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ • ∑ i ∈ Finset.Icc 1 n, forwardIter F Z v i ω)
        atTop (𝓝 (∫ ω', VStar ω' ∂μ))

/-- Definitional expansion of `SatisfiesSLLN`. -/
lemma satisfiesSLLN_def {Ω E α : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E]
    [NormedSpace ℝ E] [MeasurableSpace E] (F : E → α → E) (Z : ℤ → Ω → α) (μ : Measure Ω) :
    SatisfiesSLLN F Z μ =
      (∃ VStar : Ω → E, IsErgodicProcess (forwardIterRand F Z VStar) μ ∧
        (∀ V : Ω → E, Measurable V → ∀ᵐ ω ∂μ, Tendsto
          (fun n : ℕ ↦ forwardIterRand F Z V n ω - forwardIterRand F Z VStar n ω) atTop (𝓝 0)) ∧
        Integrable VStar μ ∧ ∀ v : E, ∀ᵐ ω ∂μ, Tendsto
          (fun n : ℕ ↦ (n : ℝ)⁻¹ • ∑ i ∈ Finset.Icc 1 n, forwardIter F Z v i ω)
          atTop (𝓝 (∫ ω', VStar ω' ∂μ))) := by rfl

@[simp, grind =] lemma satisfiesSLLN_iff {Ω E α : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] {F : E → α → E}
    {Z : ℤ → Ω → α} {μ : Measure Ω} :
    SatisfiesSLLN F Z μ ↔
      ∃ VStar : Ω → E, IsErgodicProcess (forwardIterRand F Z VStar) μ ∧
        (∀ V : Ω → E, Measurable V → ∀ᵐ ω ∂μ, Tendsto
          (fun n : ℕ ↦ forwardIterRand F Z V n ω - forwardIterRand F Z VStar n ω) atTop (𝓝 0)) ∧
        Integrable VStar μ ∧ ∀ v : E, ∀ᵐ ω ∂μ, Tendsto
          (fun n : ℕ ↦ (n : ℝ)⁻¹ • ∑ i ∈ Finset.Icc 1 n, forwardIter F Z v i ω)
          atTop (𝓝 (∫ ω', VStar ω' ∂μ)) := by rfl

/-- SLLN implies strong stability. -/
theorem SatisfiesSLLN.isStronglyStable {Ω E α : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] {F : E → α → E}
    {Z : ℤ → Ω → α} {μ : Measure Ω} (h : SatisfiesSLLN F Z μ) : IsStronglyStable F Z μ := by
  rcases satisfiesSLLN_iff.mp h with ⟨VStar, hErg, hConv, _, _⟩
  exact isStronglyStable_iff_tendsto_sub_zero.mpr ⟨VStar, hErg, hConv⟩

/-- SLLN predicate for an iteration on a metric state space `S` embedded into a normed space `E`
via `ι : S → E` (such as `Subtype.val : NonnegOrthant d → EuclideanSpace ℝ (Fin d)`). -/
def SatisfiesSLLNMap {Ω S E α : Type*} [MeasurableSpace Ω] [PseudoMetricSpace S]
    [MeasurableSpace S] [NormedAddCommGroup E] [NormedSpace ℝ E]
    (ι : S → E) (F : S → α → S) (Z : ℤ → Ω → α) (μ : Measure Ω) : Prop :=
  ∃ VStar : Ω → S, IsErgodicProcess (forwardIterRand F Z VStar) μ ∧
    (∀ V : Ω → S, Measurable V → ∀ᵐ ω ∂μ,
      Tendsto (fun n : ℕ ↦ dist (forwardIterRand F Z V n ω) (forwardIterRand F Z VStar n ω))
        atTop (𝓝 0)) ∧
    Integrable (fun ω ↦ ι (VStar ω)) μ ∧
    ∀ v : S, ∀ᵐ ω ∂μ,
      Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ • ∑ i ∈ Finset.Icc 1 n, ι (forwardIter F Z v i ω))
        atTop (𝓝 (∫ ω', ι (VStar ω') ∂μ))

/-- Definitional expansion of `SatisfiesSLLNMap`. -/
lemma satisfiesSLLNMap_def {Ω S E α : Type*} [MeasurableSpace Ω] [PseudoMetricSpace S]
    [MeasurableSpace S] [NormedAddCommGroup E] [NormedSpace ℝ E]
    (ι : S → E) (F : S → α → S) (Z : ℤ → Ω → α) (μ : Measure Ω) :
    SatisfiesSLLNMap ι F Z μ =
      (∃ VStar : Ω → S, IsErgodicProcess (forwardIterRand F Z VStar) μ ∧
        (∀ V : Ω → S, Measurable V → ∀ᵐ ω ∂μ, Tendsto
          (fun n : ℕ ↦ dist (forwardIterRand F Z V n ω) (forwardIterRand F Z VStar n ω))
          atTop (𝓝 0)) ∧
        Integrable (fun ω ↦ ι (VStar ω)) μ ∧ ∀ v : S, ∀ᵐ ω ∂μ, Tendsto
          (fun n : ℕ ↦ (n : ℝ)⁻¹ • ∑ i ∈ Finset.Icc 1 n, ι (forwardIter F Z v i ω))
          atTop (𝓝 (∫ ω', ι (VStar ω') ∂μ))) := by rfl

@[simp, grind =] lemma satisfiesSLLNMap_iff {Ω S E α : Type*} [MeasurableSpace Ω]
    [PseudoMetricSpace S] [MeasurableSpace S] [NormedAddCommGroup E] [NormedSpace ℝ E]
    {ι : S → E} {F : S → α → S} {Z : ℤ → Ω → α} {μ : Measure Ω} :
    SatisfiesSLLNMap ι F Z μ ↔
      ∃ VStar : Ω → S, IsErgodicProcess (forwardIterRand F Z VStar) μ ∧
        (∀ V : Ω → S, Measurable V → ∀ᵐ ω ∂μ, Tendsto
          (fun n : ℕ ↦ dist (forwardIterRand F Z V n ω) (forwardIterRand F Z VStar n ω))
          atTop (𝓝 0)) ∧
        Integrable (fun ω ↦ ι (VStar ω)) μ ∧ ∀ v : S, ∀ᵐ ω ∂μ, Tendsto
          (fun n : ℕ ↦ (n : ℝ)⁻¹ • ∑ i ∈ Finset.Icc 1 n, ι (forwardIter F Z v i ω))
          atTop (𝓝 (∫ ω', ι (VStar ω') ∂μ)) := by rfl

/-- `SatisfiesSLLNMap` implies strong stability on `S`. -/
theorem SatisfiesSLLNMap.isStronglyStable {Ω S E α : Type*} [MeasurableSpace Ω]
    [PseudoMetricSpace S] [MeasurableSpace S] [NormedAddCommGroup E] [NormedSpace ℝ E]
    {ι : S → E} {F : S → α → S} {Z : ℤ → Ω → α} {μ : Measure Ω}
    (h : SatisfiesSLLNMap ι F Z μ) : IsStronglyStable F Z μ := by
  rcases satisfiesSLLNMap_iff.mp h with ⟨VStar, hErg, hConv, _, _⟩
  exact isStronglyStable_iff.mpr ⟨VStar, hErg, hConv⟩

lemma satisfiesSLLNMap_id_iff {Ω E α : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E]
    [NormedSpace ℝ E] [MeasurableSpace E] {F : E → α → E} {Z : ℤ → Ω → α} {μ : Measure Ω} :
    SatisfiesSLLNMap id F Z μ ↔ SatisfiesSLLN F Z μ := by
  rw [satisfiesSLLNMap_def, satisfiesSLLN_iff]
  simp only [id_eq, dist_eq_norm, ← tendsto_zero_iff_norm_tendsto_zero]

private lemma sum_Icc_one_eq_sum_range {M : Type*} [AddCommMonoid M] (f : ℕ → M) (n : ℕ) :
    ∑ i ∈ Finset.Icc 1 n, f i = ∑ i ∈ Finset.range n, f (i + 1) := by
  let succEmb : ℕ ↪ ℕ := ⟨(· + 1), add_left_injective 1⟩
  have hIcc : Finset.Icc 1 n = (Finset.range n).map succEmb := by
    ext k; simp only [Finset.mem_Icc, Finset.mem_map, Finset.mem_range]
    exact ⟨fun ⟨h1, hn⟩ ↦ ⟨k - 1, by omega, by change (k - 1) + 1 = k; omega⟩,
      fun ⟨j, hj, hjk⟩ ↦ by change j + 1 = k at hjk; omega⟩
  rw [hIcc, Finset.sum_map]; rfl

/-- General mapped strong law (`Remark 1`) from strong stability and witness integrability: if
`VStar` witnesses strong stability on `S` and `ι : S → E` is measurable, `K`-Lipschitz into a real
Banach space `E`, with `Integrable (fun ω ↦ ι (VStar ω)) μ`, then `SatisfiesSLLNMap ι F Z μ`
holds. -/
theorem satisfiesSLLNMap_of_witness_integrable {Ω S E α : Type*} [MeasurableSpace Ω]
    [PseudoMetricSpace S] [MeasurableSpace S] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] [MeasurableSpace E] [BorelSpace E] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {ι : S → E} {K : ℝ≥0} (hι_lip : LipschitzWith K ι)
    (hι_meas : Measurable ι) {F : S → α → S} {Z : ℤ → Ω → α} {VStar : Ω → S}
    (hErg : IsErgodicProcess (forwardIterRand F Z VStar) μ)
    (hConv : ∀ V : Ω → S, Measurable V → ∀ᵐ ω ∂μ,
      Tendsto (fun n : ℕ ↦ dist (forwardIterRand F Z V n ω) (forwardIterRand F Z VStar n ω))
        atTop (𝓝 0))
    (hInt : Integrable (fun ω ↦ ι (VStar ω)) μ) :
    SatisfiesSLLNMap ι F Z μ := by
  rw [satisfiesSLLNMap_iff]
  refine ⟨VStar, hErg, hConv, hInt, fun v ↦ ?_⟩
  let Y : ℕ → Ω → E := fun n ω ↦ ι (forwardIterRand F Z VStar n ω)
  have hcesaro := (hErg.comp_measurable hι_meas).ae_tendsto_bochner_cesaro_Icc
    (by simpa only [Y, forwardIterRand_zero] using hInt)
  filter_upwards [hcesaro, hConv (fun _ ↦ v) measurable_const] with ω hω_ces hω_dist
  have hω_ces' : Tendsto (fun n : ℕ ↦
      (n : ℝ)⁻¹ • ∑ i ∈ Finset.Icc 1 n, ι (forwardIterRand F Z VStar i ω))
      atTop (𝓝 (∫ ω', ι (VStar ω') ∂μ)) := by
    simpa only [Y, forwardIterRand_zero] using hω_ces
  have hdist_ces : Tendsto (fun n : ℕ ↦
      (n : ℝ)⁻¹ * ∑ i ∈ Finset.Icc 1 n,
        (K : ℝ) * dist (forwardIter F Z v i ω) (forwardIterRand F Z VStar i ω))
      atTop (𝓝 0) := by
    have hshift : Tendsto (fun i : ℕ ↦
        (K : ℝ) * dist (forwardIter F Z v (i + 1) ω) (forwardIterRand F Z VStar (i + 1) ω))
        atTop (𝓝 0) := by
      have h1 := ((hω_dist.comp (tendsto_add_atTop_nat 1)).const_mul (K : ℝ))
      simp only [mul_zero, Function.comp_apply, forwardIterRand_def] at h1 ⊢
      exact h1
    simpa only [sum_Icc_one_eq_sum_range, smul_eq_mul] using hshift.cesaro
  have hΔ_tend : Tendsto (fun n : ℕ ↦
      (n : ℝ)⁻¹ • ∑ i ∈ Finset.Icc 1 n,
        (ι (forwardIter F Z v i ω) - ι (forwardIterRand F Z VStar i ω))) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hdist_ces
      (fun _ ↦ norm_nonneg _) fun n ↦ ?_
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n))]
    refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr (Nat.cast_nonneg n))
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
    rw [← dist_eq_norm]
    exact hι_lip.dist_le_mul (forwardIter F Z v i ω) (forwardIterRand F Z VStar i ω)
  have hsum_eq : (fun n : ℕ ↦ (n : ℝ)⁻¹ • ∑ i ∈ Finset.Icc 1 n, ι (forwardIter F Z v i ω)) =
      fun n : ℕ ↦
        ((n : ℝ)⁻¹ • ∑ i ∈ Finset.Icc 1 n,
          (ι (forwardIter F Z v i ω) - ι (forwardIterRand F Z VStar i ω))) +
        ((n : ℝ)⁻¹ • ∑ i ∈ Finset.Icc 1 n, ι (forwardIterRand F Z VStar i ω)) := by
    ext n; rw [← smul_add, ← Finset.sum_add_distrib]
    exact congrArg _ (Finset.sum_congr rfl fun i _ ↦ (sub_add_cancel _ _).symm)
  rw [hsum_eq]; simpa only [zero_add] using hΔ_tend.add hω_ces'

/-- Strong law of large numbers (`Remark 1`) for any strong-stability witness `VStar` with
`Integrable VStar μ` on a real Banach space `E` (in particular `EuclideanSpace ℝ (Fin d)`). -/
theorem satisfiesSLLN_of_witness_integrable {Ω E α : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [MeasurableSpace E] [BorelSpace E]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {F : E → α → E} {Z : ℤ → Ω → α} {VStar : Ω → E}
    (hErg : IsErgodicProcess (forwardIterRand F Z VStar) μ)
    (hConv : ∀ V : Ω → E, Measurable V → ∀ᵐ ω ∂μ,
      Tendsto (fun n : ℕ ↦ forwardIterRand F Z V n ω - forwardIterRand F Z VStar n ω)
        atTop (𝓝 0))
    (hInt : Integrable VStar μ) :
    SatisfiesSLLN F Z μ := by
  have hConvDist : ∀ V : Ω → E, Measurable V → ∀ᵐ ω ∂μ,
      Tendsto (fun n : ℕ ↦ dist (forwardIterRand F Z V n ω) (forwardIterRand F Z VStar n ω))
        atTop (𝓝 0) := fun V hV ↦ by
    simpa only [dist_eq_norm, ← tendsto_zero_iff_norm_tendsto_zero] using hConv V hV
  exact satisfiesSLLNMap_id_iff.mp
    (satisfiesSLLNMap_of_witness_integrable LipschitzWith.id measurable_id hErg hConvDist hInt)

end SLLN

end Papers.arxiv_2304_04657
