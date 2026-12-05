module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matti Richter, "Positive Harmonic Functions
   on Graphs with Nilpotent Group Actions", arXiv:2305.01354, https://arxiv.org/abs/2305.01354.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Extreme
public import Mathlib.GroupTheory.Nilpotent
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.MeasurableSpace.Pi
public import «Papers».arxiv_2305_01354.Harnack

import PaperLib.Analysis.Convex.ChoquetRepresentation
import PaperLib.Topology.FixedPoint.FanGlicksberg
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.PiProd
import Mathlib.Topology.Algebra.Module.LocallyConvex

/-!
# Choquet Concentration and Margulis' Theorem for Nilpotent Group Actions

This module formalizes Lemma 1.5 (`\label{harmEx}`) from Section 1.2 and all definitions, lemmas,
theorems, and corollaries of Section 2.1 (`\label{Qcomm}`, `\label{lem1}`, `\label{lem2}`,
`\label{thm1}`, and `\label{CorChoq}`) of Matti Richter, *Positive Harmonic Functions on Graphs
with Nilpotent Group Actions*, `arXiv:2305.01354v1`, under standard Lean axioms.

## Main declarations

* `WeightedDigraph.ae_mem_harmonicSet_of_barycenter`,
  `WeightedDigraph.measure_compl_harmonicSet_eq_zero`,
  `WeightedDigraph.measure_extremePoints_sdiff_harmonicSet_eq_zero`,
  `WeightedDigraph.exists_choquet_measure_normPosHarmonicClosureInv`: Choquet concentration on
  harmonic functions (`Lemma harmEx`) and Choquet barycentric representation on `𝒦^R`.
* `quotientCenterPreimage`, `shiftOp_comm_of_mem_quotientCenterPreimage`,
  `WeightedDigraph.shiftOp_comm_of_mem_normPosHarmonicClosureInv`: the normal subgroup
  `Q(R) = π⁻¹(Z(G / R))` and shift commutation on `R`-invariant functions (`Lemma Qcomm`).
* `WeightedDigraph.exists_isSubgroupMultiplicative_quotientCenterPreimage`: `Q(R)`-multiplicativity
  of harmonic extreme points of `𝒦^R` (`Lemma lem1`).
* `WeightedDigraph.shiftOp_eq_of_mem_normPosHarmonicClosureInv_of_commutator`: invariance of
  harmonic functions in `𝒦^R` under commutators lying in `Q(R)` (`Lemma lem2`).
* `WeightedDigraph.isSubgroupInvariant_commutator_of_mem_normPosHarmonicClosure`,
  `WeightedDigraph.normPosHarmonicClosureInv_commutator`,
  `WeightedDigraph.isSubgroupInvariant_commutator_of_mem_posHarmonicSet`,
  `WeightedDigraph.exists_isMultiplicative_of_mem_extremePoints_normPosHarmonicClosure`,
  `WeightedDigraph.margulis_group_action`: Margulis' theorem for cocompact nilpotent group actions
  (`Theorem thm1`).
* `WeightedDigraph.choquet_posHarmonic_representation`: Choquet integral representation of positive
  harmonic functions over harmonic multiplicative extreme points of `𝒦` (`Corollary CorChoq`).

## Source correspondence

* `\label{harmEx}` (`main.tex` lines 252–274):
  `WeightedDigraph.ae_mem_harmonicSet_of_barycenter`,
  `WeightedDigraph.measure_compl_harmonicSet_eq_zero`,
  `WeightedDigraph.measure_extremePoints_sdiff_harmonicSet_eq_zero`,
  `WeightedDigraph.exists_choquet_measure_normPosHarmonicClosureInv`.
* Section 2.1 definition of `Q(R)` (`main.tex` lines 306–311): `quotientCenterPreimage`,
  `le_quotientCenterPreimage`, `quotientCenterPreimage_normal`,
  `mem_quotientCenterPreimage_iff_commutator_mem`,
  `mem_quotientCenterPreimage_iff_inv_commutator_mem`.
* `\label{Qcomm}` (`main.tex` lines 312–320): `shiftOp_comm_of_mem_quotientCenterPreimage`,
  `WeightedDigraph.shiftOp_comm_of_mem_normPosHarmonicClosureInv`.
* `\label{lem1}` (`main.tex` lines 331–349):
  `WeightedDigraph.exists_isSubgroupMultiplicative_quotientCenterPreimage`.
* `\label{lem2}` (`main.tex` lines 351–388):
  `WeightedDigraph.shiftOp_eq_of_mem_normPosHarmonicClosureInv_of_commutator`.
* `\label{thm1}` (`main.tex` lines 286–292, proof lines 392–398):
  `WeightedDigraph.isSubgroupInvariant_commutator_of_mem_normPosHarmonicClosure`,
  `WeightedDigraph.normPosHarmonicClosureInv_commutator`,
  `WeightedDigraph.isSubgroupInvariant_commutator_of_mem_posHarmonicSet`,
  `WeightedDigraph.exists_isMultiplicative_of_mem_extremePoints_normPosHarmonicClosure`,
  `WeightedDigraph.margulis_group_action`.
* `\label{CorChoq}` (`main.tex` lines 296–303):
  `WeightedDigraph.choquet_posHarmonic_representation`.
-/

public section

namespace Papers.arxiv_2305_01354

open Function MeasureTheory Set
open scoped Topology ENNReal commutatorElement

/-! ### Section 1.2: Choquet Concentration on Harmonic Functions (`harmEx`) -/

private lemma measure_eq_one_of_ae_mem {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsProbabilityMeasure μ] {s : Set α} (hs : ∀ᵐ x ∂μ, x ∈ s) :
    μ s = 1 := by
  have hcompl : μ sᶜ = 0 := ae_iff.mp hs
  refine le_antisymm prob_le_one ?_
  calc
    (1 : ℝ≥0∞) = μ Set.univ := measure_univ.symm
    _ = μ (s ∪ sᶜ) := by rw [Set.union_compl_self]
    _ ≤ μ s + μ sᶜ := measure_union_le s sᶜ
    _ = μ s := by rw [hcompl, add_zero]

namespace WeightedDigraph

section ChoquetConcentration

variable {G X : Type*} [Group G] [MulAction G X]

private lemma ae_mem_harmonicSet_of_subset_posSuperharmonicSetOne [Countable X]
    (W : WeightedDigraph X) {x₀ : X} {S : Set (X → ℝ)}
    (hS : S ⊆ W.posSuperharmonicSetOne x₀) {f : X → ℝ} (hf : f ∈ W.harmonicSet)
    (μ : Measure S)
    (hbary : ∀ x : X, Integrable (fun k : S ↦ k.1 x) μ ∧ f x = ∫ k, k.1 x ∂μ) :
    ∀ᵐ k ∂μ, k.1 ∈ W.harmonicSet := by
  have hf_tsum := (W.mem_harmonicSet_iff_tsum_eq).mp hf
  have hk_props : ∀ k : S, k.1 ∈ W.schrodingerDom ∧
      (∀ x, 0 ≤ W.schrodingerOp k.1 x) ∧ ∀ y, 0 ≤ k.1 y := by
    intro k
    have hk1 := (W.mem_posSuperharmonicSetOne_iff x₀).mp (hS k.2)
    have hk2 := (W.mem_posSuperharmonicSet_iff).mp hk1.1
    have hk3 := (W.mem_superharmonicSet_iff).mp hk2.1
    exact ⟨hk3.1, hk3.2, hk2.2.1⟩
  have hf_nonneg : ∀ y : X, 0 ≤ f y := fun y ↦ by
    rw [(hbary y).2]
    exact integral_nonneg fun k ↦ (hk_props k).2.2 y
  have hae_x : ∀ x : X, ∀ᵐ k ∂μ, W.schrodingerOp k.1 x = 0 := by
    intro x
    have hk_decomp : ∀ k : S,
        W.deg x * k.1 x = W.schrodingerOp k.1 x + ∑' y, W.b x y * k.1 y := by
      intro k
      have heq := W.schrodingerOp_eq_deg_mul_sub_tsum (hk_props k).1 x
      linarith
    have hk_tsum_nonneg : ∀ k : S, 0 ≤ ∑' y, W.b x y * k.1 y := fun k ↦
      tsum_nonneg fun y ↦ mul_nonneg (W.b_nonneg x y) ((hk_props k).2.2 y)
    have hk_deg_nonneg : ∀ k : S, 0 ≤ W.deg x * k.1 x := fun k ↦ by
      rw [hk_decomp k]
      exact add_nonneg ((hk_props k).2.1 x) (hk_tsum_nonneg k)
    have hk_ennreal : ∀ k : S,
        ENNReal.ofReal (W.deg x * k.1 x) =
          ENNReal.ofReal (W.schrodingerOp k.1 x) +
            ∑' y, ENNReal.ofReal (W.b x y * k.1 y) := by
      intro k
      rw [hk_decomp k, ENNReal.ofReal_add ((hk_props k).2.1 x) (hk_tsum_nonneg k),
        ENNReal.ofReal_tsum_of_nonneg
          (fun y ↦ mul_nonneg (W.b_nonneg x y) ((hk_props k).2.2 y))
          (W.summable_b_mul_of_mem_schrodingerDom (hk_props k).1 x)]
    have hmeas_eval : ∀ y : X, Measurable (fun k : S ↦ k.1 y) :=
      fun y ↦ (measurable_pi_apply y).comp measurable_subtype_coe
    have hmeas_tsum : Measurable (fun k : S ↦ ∑' y, ENNReal.ofReal (W.b x y * k.1 y)) :=
      Measurable.tsum fun y ↦
        ENNReal.measurable_ofReal.comp (measurable_const.mul (hmeas_eval y))
    have hmeas_deg : Measurable (fun k : S ↦ ENNReal.ofReal (W.deg x * k.1 x)) :=
      ENNReal.measurable_ofReal.comp (measurable_const.mul (hmeas_eval x))
    have hmeas_op : Measurable (fun k : S ↦ ENNReal.ofReal (W.schrodingerOp k.1 x)) := by
      have hsub_eq : (fun k : S ↦ ENNReal.ofReal (W.schrodingerOp k.1 x)) =
          fun k : S ↦ ENNReal.ofReal (W.deg x * k.1 x) -
            ∑' y, ENNReal.ofReal (W.b x y * k.1 y) := by
        ext k
        rw [hk_ennreal k]
        have hfin : (∑' y, ENNReal.ofReal (W.b x y * k.1 y)) ≠ ⊤ := by
          rw [← ENNReal.ofReal_tsum_of_nonneg
            (fun y ↦ mul_nonneg (W.b_nonneg x y) ((hk_props k).2.2 y))
            (W.summable_b_mul_of_mem_schrodingerDom (hk_props k).1 x)]
          exact ENNReal.ofReal_ne_top
        exact (ENNReal.add_sub_cancel_right hfin).symm
      rw [hsub_eq]
      exact hmeas_deg.sub hmeas_tsum
    have h_lhs : ∫⁻ k : S, ENNReal.ofReal (W.deg x * k.1 x) ∂μ =
        ENNReal.ofReal (W.deg x * f x) := by
      rw [← ofReal_integral_eq_lintegral_ofReal ((hbary x).1.const_mul (W.deg x))
        (Filter.Eventually.of_forall hk_deg_nonneg), integral_const_mul, ← (hbary x).2]
    have h_rhs_tsum : ∫⁻ k : S, (∑' y, ENNReal.ofReal (W.b x y * k.1 y)) ∂μ =
        ENNReal.ofReal (W.deg x * f x) := by
      rw [MeasureTheory.lintegral_tsum
        (f := fun y (k : S) ↦ ENNReal.ofReal (W.b x y * k.1 y))
        fun y ↦ (ENNReal.measurable_ofReal.comp (measurable_const.mul (hmeas_eval y))).aemeasurable]
      have hterm : ∀ y : X,
          ∫⁻ k : S, ENNReal.ofReal (W.b x y * k.1 y) ∂μ = ENNReal.ofReal (W.b x y * f y) := by
        intro y
        rw [← ofReal_integral_eq_lintegral_ofReal ((hbary y).1.const_mul (W.b x y))
          (Filter.Eventually.of_forall fun k ↦
            mul_nonneg (W.b_nonneg x y) ((hk_props k).2.2 y)),
          integral_const_mul, ← (hbary y).2]
      simp_rw [hterm]
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun y ↦ mul_nonneg (W.b_nonneg x y) (hf_nonneg y))
        (W.summable_b_mul_of_mem_schrodingerDom hf_tsum.1 x), hf_tsum.2 x]
    have h_eq : ENNReal.ofReal (W.deg x * f x) =
        (∫⁻ k : S, ENNReal.ofReal (W.schrodingerOp k.1 x) ∂μ) +
          ENNReal.ofReal (W.deg x * f x) := by
      calc
        ENNReal.ofReal (W.deg x * f x)
            = ∫⁻ k : S, ENNReal.ofReal (W.deg x * k.1 x) ∂μ := h_lhs.symm
        _ = ∫⁻ k : S, (ENNReal.ofReal (W.schrodingerOp k.1 x) +
              ∑' y, ENNReal.ofReal (W.b x y * k.1 y)) ∂μ :=
            lintegral_congr hk_ennreal
        _ = (∫⁻ k : S, ENNReal.ofReal (W.schrodingerOp k.1 x) ∂μ) +
              ∫⁻ k : S, (∑' y, ENNReal.ofReal (W.b x y * k.1 y)) ∂μ :=
            lintegral_add_left hmeas_op _
        _ = (∫⁻ k : S, ENNReal.ofReal (W.schrodingerOp k.1 x) ∂μ) +
              ENNReal.ofReal (W.deg x * f x) := by
            rw [h_rhs_tsum]
    have h_zero : ∫⁻ k : S, ENNReal.ofReal (W.schrodingerOp k.1 x) ∂μ = 0 := by
      have h_eq' : 0 + ENNReal.ofReal (W.deg x * f x) =
          (∫⁻ k : S, ENNReal.ofReal (W.schrodingerOp k.1 x) ∂μ) +
            ENNReal.ofReal (W.deg x * f x) := by
        simpa only [zero_add] using h_eq
      exact ((ENNReal.add_left_inj ENNReal.ofReal_ne_top).mp h_eq').symm
    filter_upwards [(lintegral_eq_zero_iff hmeas_op).mp h_zero] with k hk0
    have hle : W.schrodingerOp k.1 x ≤ 0 := ENNReal.ofReal_eq_zero.mp hk0
    exact le_antisymm hle ((hk_props k).2.1 x)
  filter_upwards [ae_all_iff.mpr hae_x] with k hk_all
  exact (W.mem_harmonicSet_iff).mpr ⟨(hk_props k).1, hk_all⟩

private lemma exists_choquet_measure_of_subset_posSuperharmonicSetOne [Countable X]
    (W : WeightedDigraph X) {x₀ : X} {S : Set (X → ℝ)}
    (hS_conv : Convex ℝ S) (hS_comp : IsCompact S)
    (hS_sub : S ⊆ W.posSuperharmonicSetOne x₀) {f : X → ℝ} (hfS : f ∈ S)
    (hf : f ∈ W.harmonicSet) :
    ∃ μ : Measure S,
      IsProbabilityMeasure μ ∧
      (∀ᵐ k ∂μ, k.1 ∈ S.extremePoints ℝ ∧ k.1 ∈ W.harmonicSet) ∧
      μ {k : S | k.1 ∈ S.extremePoints ℝ ∧ k.1 ∈ W.harmonicSet} = 1 ∧
      (∀ l : StrongDual ℝ (X → ℝ),
        Integrable (fun k : S ↦ l k.1) μ ∧ l f = ∫ k, l k.1 ∂μ) ∧
      ∀ x : X, Integrable (fun k : S ↦ k.1 x) μ ∧ f x = ∫ k, k.1 x ∂μ := by
  obtain ⟨μ, hμ_prob, hGδ, hμ_ext, hμ_bary⟩ :=
    hS_conv.exists_measure_subtype_extremePoints_barycenter hS_comp hfS
  have hbary_x : ∀ x : X, Integrable (fun k : S ↦ k.1 x) μ ∧ f x = ∫ k, k.1 x ∂μ := by
    intro x
    simpa [ContinuousLinearMap.proj_apply] using
      hμ_bary (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : X ↦ ℝ) x)
  have hae_harm : ∀ᵐ k ∂μ, k.1 ∈ W.harmonicSet :=
    W.ae_mem_harmonicSet_of_subset_posSuperharmonicSetOne hS_sub hf μ hbary_x
  have hae_ext : ∀ᵐ k ∂μ, k.1 ∈ S.extremePoints ℝ := by
    rw [ae_iff]
    exact (prob_compl_eq_zero_iff hGδ.measurableSet).mpr hμ_ext
  have hae_both : ∀ᵐ k ∂μ, k.1 ∈ S.extremePoints ℝ ∧ k.1 ∈ W.harmonicSet :=
    hae_ext.and hae_harm
  exact ⟨μ, hμ_prob, hae_both, measure_eq_one_of_ae_mem hae_both, hμ_bary, hbary_x⟩

/-- Choquet concentration lemma (`Lemma harmEx`, a.e. form): on a countable graph `X`, any measure
`μ` on `𝒦^R` representing a harmonic function `f` coordinatewise is concentrated almost everywhere
on `W.harmonicSet`. -/
theorem ae_mem_harmonicSet_of_barycenter [Countable X]
    (W : WeightedDigraph X) (x₀ : X) (R : Subgroup G) {f : X → ℝ} (hf : f ∈ W.harmonicSet)
    (μ : Measure (W.normPosHarmonicClosureInv x₀ R))
    (hbary : ∀ x : X, Integrable (fun k : W.normPosHarmonicClosureInv x₀ R ↦ k.1 x) μ ∧
      f x = ∫ k, k.1 x ∂μ) :
    ∀ᵐ k ∂μ, k.1 ∈ W.harmonicSet :=
  W.ae_mem_harmonicSet_of_subset_posSuperharmonicSetOne
    ((W.normPosHarmonicClosureInv_subset x₀ R).trans
      (W.normPosHarmonicClosure_subset_posSuperharmonicSetOne x₀))
    hf μ hbary

/-- Choquet concentration lemma (`Lemma harmEx`, null-complement form): any coordinatewise
representing measure `μ` on `𝒦^R` of a harmonic function `f` assigns measure zero to
`{k ∈ 𝒦^R | k ∉ ℋ}`. -/
theorem measure_compl_harmonicSet_eq_zero [Countable X]
    (W : WeightedDigraph X) (x₀ : X) (R : Subgroup G) {f : X → ℝ} (hf : f ∈ W.harmonicSet)
    (μ : Measure (W.normPosHarmonicClosureInv x₀ R))
    (hbary : ∀ x : X, Integrable (fun k : W.normPosHarmonicClosureInv x₀ R ↦ k.1 x) μ ∧
      f x = ∫ k, k.1 x ∂μ) :
    μ {k : W.normPosHarmonicClosureInv x₀ R | k.1 ∉ W.harmonicSet} = 0 :=
  ae_iff.mp (W.ae_mem_harmonicSet_of_barycenter x₀ R hf μ hbary)

/-- Choquet concentration lemma (`Lemma harmEx`, extreme-point form): any coordinatewise
representing measure `μ` on `𝒦^R` of a harmonic function `f` assigns measure zero to the
non-harmonic extreme points `{k ∈ ex 𝒦^R | H k ≠ 0}`. -/
theorem measure_extremePoints_sdiff_harmonicSet_eq_zero [Countable X]
    (W : WeightedDigraph X) (x₀ : X) (R : Subgroup G) {f : X → ℝ} (hf : f ∈ W.harmonicSet)
    (μ : Measure (W.normPosHarmonicClosureInv x₀ R))
    (hbary : ∀ x : X, Integrable (fun k : W.normPosHarmonicClosureInv x₀ R ↦ k.1 x) μ ∧
      f x = ∫ k, k.1 x ∂μ) :
    μ {k : W.normPosHarmonicClosureInv x₀ R |
      k.1 ∈ (W.normPosHarmonicClosureInv x₀ R).extremePoints ℝ ∧ k.1 ∉ W.harmonicSet} = 0 :=
  measure_mono_null (fun _ hk ↦ hk.2) (W.measure_compl_harmonicSet_eq_zero x₀ R hf μ hbary)

/-- Combined Choquet representation and harmonic concentration on `𝒦^R`: on a countable connected
graph, every harmonic `f ∈ 𝒦^R` is the barycenter of a Borel probability measure `μ` on `𝒦^R`
giving measure `1` to the harmonic extreme points of `𝒦^R`. -/
theorem exists_choquet_measure_normPosHarmonicClosureInv [Countable X]
    (W : WeightedDigraph X) (hconn : W.IsConnected) (x₀ : X) (R : Subgroup G) {f : X → ℝ}
    (hfK : f ∈ W.normPosHarmonicClosureInv x₀ R) (hf : f ∈ W.harmonicSet) :
    ∃ μ : Measure (W.normPosHarmonicClosureInv x₀ R),
      IsProbabilityMeasure μ ∧
      (∀ᵐ k ∂μ, k.1 ∈ (W.normPosHarmonicClosureInv x₀ R).extremePoints ℝ ∧
        k.1 ∈ W.harmonicSet) ∧
      μ {k : W.normPosHarmonicClosureInv x₀ R |
        k.1 ∈ (W.normPosHarmonicClosureInv x₀ R).extremePoints ℝ ∧ k.1 ∈ W.harmonicSet} = 1 ∧
      (∀ l : StrongDual ℝ (X → ℝ),
        Integrable (fun k : W.normPosHarmonicClosureInv x₀ R ↦ l k.1) μ ∧
          l f = ∫ k, l k.1 ∂μ) ∧
      ∀ x : X, Integrable (fun k : W.normPosHarmonicClosureInv x₀ R ↦ k.1 x) μ ∧
        f x = ∫ k, k.1 x ∂μ :=
  W.exists_choquet_measure_of_subset_posSuperharmonicSetOne
    (W.convex_normPosHarmonicClosureInv x₀ R)
    (W.isCompact_normPosHarmonicClosureInv hconn x₀ R)
    ((W.normPosHarmonicClosureInv_subset x₀ R).trans
      (W.normPosHarmonicClosure_subset_posSuperharmonicSetOne x₀))
    hfK hf

end ChoquetConcentration

end WeightedDigraph

/-! ### Section 2.1: Quotient Center Preimage `Q(R)` and Shift Commutation (`Qcomm`) -/

section QuotientCenterPreimage

/-- Preimage `Q(R) = π⁻¹(Z(G / R))` of the center of the quotient group `G ⧸ R` under the natural
projection `π : G →* G ⧸ R`. -/
def quotientCenterPreimage {G : Type*} [Group G] (R : Subgroup G) [R.Normal] : Subgroup G :=
  (Subgroup.center (G ⧸ R)).comap (QuotientGroup.mk' R)

/-- Definitional unfolding of `quotientCenterPreimage`. -/
theorem quotientCenterPreimage_def {G : Type*} [Group G] (R : Subgroup G) [R.Normal] :
    quotientCenterPreimage R = (Subgroup.center (G ⧸ R)).comap (QuotientGroup.mk' R) := by rfl

/-- Every normal subgroup `R` is contained in `Q(R) = quotientCenterPreimage R`. -/
theorem le_quotientCenterPreimage {G : Type*} [Group G] (R : Subgroup G) [R.Normal] :
    R ≤ quotientCenterPreimage R := by
  intro r hr
  rw [quotientCenterPreimage_def, Subgroup.mem_comap]
  have hmk : QuotientGroup.mk' R r = 1 := (QuotientGroup.eq_one_iff r).mpr hr
  rw [hmk]
  exact Subgroup.one_mem _

/-- `Q(R) = quotientCenterPreimage R` is a normal subgroup of `G`. -/
instance quotientCenterPreimage_normal {G : Type*} [Group G] (R : Subgroup G) [R.Normal] :
    (quotientCenterPreimage R).Normal := by
  rw [quotientCenterPreimage_def]
  infer_instance

/-- Membership in `Q(R)` characterized via Mathlib commutators `⁅q, g⁆ = q * g * q⁻¹ * g⁻¹ ∈ R`. -/
theorem mem_quotientCenterPreimage_iff_commutator_mem {G : Type*} [Group G]
    (R : Subgroup G) [R.Normal] {q : G} :
    q ∈ quotientCenterPreimage R ↔ ∀ g : G, ⁅q, g⁆ ∈ R := by
  rw [quotientCenterPreimage_def, Subgroup.mem_comap, Subgroup.mem_center_iff]
  constructor
  · intro h g
    rw [← QuotientGroup.eq_one_iff]
    change QuotientGroup.mk' R ⁅q, g⁆ = 1
    rw [commutatorElement_def, map_mul, map_mul, map_mul, map_inv, map_inv,
      ← h (QuotientGroup.mk' R g)]
    group
  · intro h x
    obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective R x
    have h1 : QuotientGroup.mk' R ⁅q, g⁆ = 1 := (QuotientGroup.eq_one_iff _).mpr (h g)
    rw [commutatorElement_def, map_mul, map_mul, map_mul, map_inv, map_inv] at h1
    have h2 := congrArg (· * (QuotientGroup.mk' R g * QuotientGroup.mk' R q)) h1
    group at h2
    exact h2.symm

/-- Membership in `Q(R)` characterized via inverse commutators `q⁻¹ * g⁻¹ * q * g ∈ R`. -/
theorem mem_quotientCenterPreimage_iff_inv_commutator_mem {G : Type*} [Group G]
    (R : Subgroup G) [R.Normal] {q : G} :
    q ∈ quotientCenterPreimage R ↔ ∀ g : G, q⁻¹ * g⁻¹ * q * g ∈ R := by
  rw [quotientCenterPreimage_def, Subgroup.mem_comap, Subgroup.mem_center_iff]
  constructor
  · intro h g
    rw [← QuotientGroup.eq_one_iff]
    change QuotientGroup.mk' R (q⁻¹ * g⁻¹ * q * g) = 1
    rw [map_mul, map_mul, map_mul, map_inv, map_inv,
      mul_assoc ((QuotientGroup.mk' R q)⁻¹), h ((QuotientGroup.mk' R g)⁻¹)]
    group
  · intro h x
    obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective R x
    have h1 : QuotientGroup.mk' R (q⁻¹ * g⁻¹ * q * g) = 1 :=
      (QuotientGroup.eq_one_iff _).mpr (h g)
    rw [map_mul, map_mul, map_mul, map_inv, map_inv] at h1
    have h2 := congrArg (QuotientGroup.mk' R g * QuotientGroup.mk' R q * ·) h1
    group at h2
    exact h2.symm

/-- `Q([G, G]) = G` because the abelianization `G ⧸ commutator G` is commutative. -/
theorem quotientCenterPreimage_commutator_eq_top {G : Type*} [Group G] :
    quotientCenterPreimage (commutator G) = (⊤ : Subgroup G) := by
  rw [Subgroup.eq_top_iff']
  intro q
  rw [mem_quotientCenterPreimage_iff_commutator_mem]
  intro g
  rw [commutator_def]
  exact Subgroup.commutator_mem_commutator (Subgroup.mem_top q) (Subgroup.mem_top g)

/-- `Lemma Qcomm` (general `R`-invariant form): if `f : X → ℝ` is `R`-invariant and `q ∈ Q(R)`,
then `T_q` commutes with `T_g` on `f` for every `g : G`. -/
theorem shiftOp_comm_of_mem_quotientCenterPreimage {G X : Type*} [Group G] [MulAction G X]
    {R : Subgroup G} [R.Normal] {f : X → ℝ} (hf : IsSubgroupInvariant R f)
    {q : G} (hq : q ∈ quotientCenterPreimage R) (g : G) :
    shiftOp (G := G) q (shiftOp (G := G) g f) =
      shiftOp (G := G) g (shiftOp (G := G) q f) := by
  have hcomm : q⁻¹ * g⁻¹ * q * g ∈ R :=
    (mem_quotientCenterPreimage_iff_inv_commutator_mem R).mp hq g
  have hinv : shiftOp (G := G) (q⁻¹ * g⁻¹ * q * g) f = f :=
    (isSubgroupInvariant_def R f).mp hf _ hcomm
  have hgrp : q * g = g * q * (q⁻¹ * g⁻¹ * q * g) := by group
  calc
    shiftOp (G := G) q (shiftOp (G := G) g f)
        = shiftOp (G := G) (q * g) f := (shiftOp_mul q g f).symm
    _ = shiftOp (G := G) (g * q * (q⁻¹ * g⁻¹ * q * g)) f := by rw [hgrp]
    _ = shiftOp (G := G) (g * q) (shiftOp (G := G) (q⁻¹ * g⁻¹ * q * g) f) :=
        shiftOp_mul (g * q) _ f
    _ = shiftOp (G := G) (g * q) f := by rw [hinv]
    _ = shiftOp (G := G) g (shiftOp (G := G) q f) := shiftOp_mul g q f

end QuotientCenterPreimage

/-! ### Section 2.1: Key Lemmas (`lem1`, `lem2`), Margulis' Theorem (`thm1`), and `CorChoq` -/

private lemma eq_one_of_pow_bdd {r M₁ M₂ : ℝ} (hr : 0 < r)
    (h₁ : ∀ n : ℕ, r ^ n ≤ M₁) (h₂ : ∀ n : ℕ, (r⁻¹) ^ n ≤ M₂) :
    r = 1 := by
  have h_not_gt : ∀ {a B : ℝ}, 1 < a → (∀ n : ℕ, a ^ n ≤ B) → False := by
    intro a B ha hB
    have hbern : ∀ n : ℕ, 1 + (n : ℝ) * (a - 1) ≤ a ^ n := by
      intro n
      induction n with
      | zero => simp
      | succ n ih =>
        have ha0 : 0 ≤ a - 1 := by linarith
        have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
        have hsq : 0 ≤ (n : ℝ) * (a - 1) ^ 2 := mul_nonneg hn0 (sq_nonneg (a - 1))
        calc
          1 + ((n + 1 : ℕ) : ℝ) * (a - 1)
              = (1 + (n : ℝ) * (a - 1)) * a - (n : ℝ) * (a - 1) ^ 2 := by push_cast; ring
          _ ≤ (1 + (n : ℝ) * (a - 1)) * a := by linarith
          _ ≤ a ^ n * a := mul_le_mul_of_nonneg_right ih (by linarith)
          _ = a ^ (n + 1) := (pow_succ a n).symm
    obtain ⟨n, hn⟩ := exists_nat_gt (B / (a - 1))
    have hlt : B < (n : ℝ) * (a - 1) := (div_lt_iff₀ (by linarith)).mp hn
    linarith [hbern n, hB n]
  rcases lt_trichotomy r 1 with hlt | rfl | hgt
  · exact (h_not_gt ((one_lt_inv₀ hr).mpr hlt) h₂).elim
  · rfl
  · exact (h_not_gt hgt h₁).elim

namespace WeightedDigraph

section MargulisTheorem

variable {G X : Type*} [Group G] [MulAction G X]

private lemma pos_and_eval_one_of_mem_normPosHarmonicClosure
    (W : WeightedDigraph X) (hconn : W.IsConnected) {x₀ : X} {f : X → ℝ}
    (hf : f ∈ W.normPosHarmonicClosure x₀) :
    (∀ x : X, 0 < f x) ∧ f x₀ = 1 := by
  have hf1 := (W.mem_posSuperharmonicSetOne_iff x₀).mp
    (W.normPosHarmonicClosure_subset_posSuperharmonicSetOne x₀ hf)
  exact ⟨W.pos_of_mem_posSuperharmonicSet hconn hf1.1, hf1.2⟩

private lemma continuousOn_normShiftOp (g : G) (x₀ : X) :
    ContinuousOn (fun f : X → ℝ ↦ (f (g⁻¹ • x₀))⁻¹ • shiftOp (G := G) g f)
      {f : X → ℝ | 0 < f (g⁻¹ • x₀)} :=
  ((continuous_apply (g⁻¹ • x₀)).continuousOn.inv₀ fun _ hf ↦ ne_of_gt hf).smul
    (shiftOp (G := G) g).continuous.continuousOn

private lemma normShiftOp_mem_normPosHarmonicClosure
    (W : WeightedDigraph X) (hconn : W.IsConnected) (hG : W.IsOpInvariant (⊤ : Subgroup G))
    {x₀ : X} (g : G) {h : X → ℝ} (hh : h ∈ W.normPosHarmonicClosure x₀) :
    (h (g⁻¹ • x₀))⁻¹ • shiftOp (G := G) g h ∈ W.normPosHarmonicClosure x₀ := by
  let U : Set (X → ℝ) := {f : X → ℝ | 0 < f (g⁻¹ • x₀)}
  let Φ : (X → ℝ) → (X → ℝ) := fun f ↦ (f (g⁻¹ • x₀))⁻¹ • shiftOp (G := G) g f
  have hU_open : IsOpen U := isOpen_lt continuous_const (continuous_apply (g⁻¹ • x₀))
  have hhU : h ∈ U := (W.pos_and_eval_one_of_mem_normPosHarmonicClosure hconn hh).1 (g⁻¹ • x₀)
  have hcontAt : ContinuousAt Φ h :=
    (continuousOn_normShiftOp g x₀).continuousAt (hU_open.mem_nhds hhU)
  have hmaps : MapsTo Φ (W.posHarmonicSetOne x₀) (W.posHarmonicSetOne x₀) := by
    intro f hf
    rw [W.mem_posHarmonicSetOne_iff] at hf ⊢
    have hpos : 0 < f (g⁻¹ • x₀) := W.pos_of_mem_posHarmonicSet hconn hf.1 (g⁻¹ • x₀)
    refine ⟨W.smul_mem_posHarmonicSet (inv_pos.mpr hpos)
      (W.shiftOp_mem_posHarmonicSet hG (Subgroup.mem_top g) hf.1), ?_⟩
    simp [Φ, shiftOp_apply, inv_mul_cancel₀ hpos.ne']
  rw [W.normPosHarmonicClosure_def] at hh ⊢
  exact closure_mono hmaps.image_subset (mem_closure_image hcontAt hh)

/-- `Lemma Qcomm` on `𝒦^R`: for any `f ∈ 𝒦^R`, `q ∈ Q(R)`, and `g : G`, the shift operators
`T_q` and `T_g` commute on `f`. -/
theorem shiftOp_comm_of_mem_normPosHarmonicClosureInv
    (W : WeightedDigraph X) {x₀ : X} {R : Subgroup G} [R.Normal]
    {f : X → ℝ} (hf : f ∈ W.normPosHarmonicClosureInv x₀ R)
    {q : G} (hq : q ∈ quotientCenterPreimage R) (g : G) :
    shiftOp (G := G) q (shiftOp (G := G) g f) =
      shiftOp (G := G) g (shiftOp (G := G) q f) :=
  shiftOp_comm_of_mem_quotientCenterPreimage
    ((W.mem_normPosHarmonicClosureInv_iff x₀ R).mp hf).2 hq g

/-- `Lemma lem1`: for any normal subgroup `R` of `G`, every harmonic extreme point `k` of `𝒦^R`
is `Q(R)`-multiplicative with character `q ↦ k (q • x₀)`. -/
theorem exists_isSubgroupMultiplicative_quotientCenterPreimage
    (W : WeightedDigraph X) (hconn : W.IsConnected) (hcocomp : IsCocompactAction G X)
    (hG : W.IsOpInvariant (⊤ : Subgroup G)) {x₀ : X} (R : Subgroup G) [R.Normal]
    {k : X → ℝ} (hk_ext : k ∈ (W.normPosHarmonicClosureInv x₀ R).extremePoints ℝ)
    (hk_harm : k ∈ W.harmonicSet) :
    ∃ γ : quotientCenterPreimage R →* ℝ,
      IsSubgroupMultiplicative (quotientCenterPreimage R) k γ ∧
      ∀ q : quotientCenterPreimage R, γ q = k ((q : G) • x₀) := by
  have hk_mem : k ∈ W.normPosHarmonicClosureInv x₀ R := extremePoints_subset hk_ext
  have hk_K : k ∈ W.normPosHarmonicClosure x₀ :=
    ((W.mem_normPosHarmonicClosureInv_iff x₀ R).mp hk_mem).1
  have hk_inv : IsSubgroupInvariant R k :=
    ((W.mem_normPosHarmonicClosureInv_iff x₀ R).mp hk_mem).2
  obtain ⟨hk_pos, hk_x₀⟩ := W.pos_and_eval_one_of_mem_normPosHarmonicClosure hconn hk_K
  have hk_super : k ∈ W.posSuperharmonicSet :=
    ((W.mem_posSuperharmonicSetOne_iff x₀).mp
      (W.normPosHarmonicClosure_subset_posSuperharmonicSetOne x₀ hk_K)).1
  obtain ⟨V, hV, hx₀V⟩ := exists_isFundamentalDomain_mem hcocomp x₀
  have hV_fin : V.Finite := (isFundamentalDomain_def.mp hV).1
  have hV_ne : hV_fin.toFinset.Nonempty := ⟨x₀, hV_fin.mem_toFinset.mpr hx₀V⟩
  have hshift_eq : ∀ q ∈ quotientCenterPreimage R,
      shiftOp (G := G) q k = k (q⁻¹ • x₀) • k := by
    intro q hq
    choose C_fun hC_pos hC_le using fun v : X ↦ W.harnack hconn ⊤ hG v (q⁻¹ • v)
    let m : ℝ := hV_fin.toFinset.inf' hV_ne C_fun
    have hm_pos : 0 < m := (Finset.lt_inf'_iff hV_ne).mpr fun v _ ↦ hC_pos v
    let C : ℝ := m / 2
    have hC_pos' : 0 < C := half_pos hm_pos
    have hstrict : ∀ x : X, C * shiftOp (G := G) q k x < k x := by
      intro x
      obtain ⟨g₁, v, hvV, rfl⟩ := hV.exists_smul_eq x
      let g : G := g₁⁻¹
      have hgv : g⁻¹ • v = g₁ • v := inv_inv g₁ ▸ rfl
      have hC_lt : C < C_fun v :=
        (half_lt_self hm_pos).trans_le (Finset.inf'_le C_fun (hV_fin.mem_toFinset.mpr hvV))
      have hcomm_v : shiftOp (G := G) g k (q⁻¹ • v) = shiftOp (G := G) q k (g₁ • v) := by
        calc
          shiftOp (G := G) g k (q⁻¹ • v)
              = shiftOp (G := G) q (shiftOp (G := G) g k) v :=
                (shiftOp_apply q (shiftOp (G := G) g k) v).symm
          _ = shiftOp (G := G) g (shiftOp (G := G) q k) v := by
              rw [shiftOp_comm_of_mem_quotientCenterPreimage hk_inv hq g]
          _ = shiftOp (G := G) q k (g₁ • v) := by rw [shiftOp_apply, hgv]
      have hpos_rhs : 0 < shiftOp (G := G) q k (g₁ • v) := by
        rw [shiftOp_apply]
        exact hk_pos _
      calc
        C * shiftOp (G := G) q k (g₁ • v)
            < C_fun v * shiftOp (G := G) q k (g₁ • v) :=
            mul_lt_mul_of_pos_right hC_lt hpos_rhs
        _ = C_fun v * shiftOp (G := G) g k (q⁻¹ • v) := by rw [hcomm_v]
        _ ≤ shiftOp (G := G) g k v := hC_le v k hk_super g (Subgroup.mem_top g)
        _ = k (g₁ • v) := by rw [shiftOp_apply, hgv]
    let s : X → ℝ := k - C • shiftOp (G := G) q k
    have hs_pos : ∀ x : X, 0 < s x := fun x ↦ sub_pos.mpr (hstrict x)
    have hTq_harm : shiftOp (G := G) q k ∈ W.harmonicSet :=
      W.shiftOp_mem_harmonicSet hG (Subgroup.mem_top q) hk_harm
    have hs_harm : s ∈ W.harmonicSet :=
      W.sub_mem_harmonicSet hk_harm (W.smul_mem_harmonicSet C hTq_harm)
    have hTq_inv : IsSubgroupInvariant R (shiftOp (G := G) q k) := by
      rw [isSubgroupInvariant_def]
      intro r hr
      rw [← shiftOp_comm_of_mem_quotientCenterPreimage hk_inv hq r,
        (isSubgroupInvariant_def R k).mp hk_inv r hr]
    let u : X → ℝ := (k (q⁻¹ • x₀))⁻¹ • shiftOp (G := G) q k
    have hu_mem : u ∈ W.normPosHarmonicClosureInv x₀ R := by
      rw [W.mem_normPosHarmonicClosureInv_iff]
      refine ⟨W.normShiftOp_mem_normPosHarmonicClosure hconn hG q hk_K, ?_⟩
      rw [isSubgroupInvariant_def]
      intro r hr
      rw [shiftOp_smul, (isSubgroupInvariant_def R _).mp hTq_inv r hr]
    let w : X → ℝ := (s x₀)⁻¹ • s
    have hw_mem : w ∈ W.normPosHarmonicClosureInv x₀ R := by
      rw [W.mem_normPosHarmonicClosureInv_iff]
      have hs_posHarm : s ∈ W.posHarmonicSet :=
        (W.mem_posHarmonicSet_iff).mpr ⟨hs_harm, fun x ↦ (hs_pos x).le, ⟨x₀, hs_pos x₀⟩⟩
      have hw_one : w ∈ W.posHarmonicSetOne x₀ :=
        (W.mem_posHarmonicSetOne_iff x₀).mpr
          ⟨W.smul_mem_posHarmonicSet (inv_pos.mpr (hs_pos x₀)) hs_posHarm,
            inv_mul_cancel₀ (hs_pos x₀).ne'⟩
      refine ⟨W.subset_normPosHarmonicClosure x₀ hw_one, ?_⟩
      rw [isSubgroupInvariant_def]
      intro r hr
      simp only [w, s, shiftOp_smul, shiftOp_sub,
        (isSubgroupInvariant_def R k).mp hk_inv r hr,
        (isSubgroupInvariant_def R _).mp hTq_inv r hr]
    let a : ℝ := C * k (q⁻¹ • x₀)
    let b : ℝ := s x₀
    have ha_pos : 0 < a := mul_pos hC_pos' (hk_pos (q⁻¹ • x₀))
    have hb_pos : 0 < b := hs_pos x₀
    have hab : a + b = 1 := by
      change C * k (q⁻¹ • x₀) + (k x₀ - C * shiftOp (G := G) q k x₀) = 1
      rw [shiftOp_apply, ← hk_x₀]
      ring
    have hcomb : a • u + b • w = k := by
      ext x
      have hkx₀_ne : k (q⁻¹ • x₀) ≠ 0 := (hk_pos (q⁻¹ • x₀)).ne'
      have hsx₀_ne : s x₀ ≠ 0 := (hs_pos x₀).ne'
      simp only [u, w, a, b, s, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
      calc
        C * k (q⁻¹ • x₀) * ((k (q⁻¹ • x₀))⁻¹ * shiftOp (G := G) q k x) +
            (k x₀ - C * shiftOp (G := G) q k x₀) *
              ((k x₀ - C * shiftOp (G := G) q k x₀)⁻¹ * (k x - C * shiftOp (G := G) q k x))
            = C * (k (q⁻¹ • x₀) * (k (q⁻¹ • x₀))⁻¹) * shiftOp (G := G) q k x +
              ((s x₀ * (s x₀)⁻¹) * (k x - C * shiftOp (G := G) q k x)) := by
            simp only [s, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
            ring
        _ = k x := by
            rw [mul_inv_cancel₀ hkx₀_ne, mul_inv_cancel₀ hsx₀_ne]
            ring
    have hseg : k ∈ openSegment ℝ u w := ⟨a, b, ha_pos, hb_pos, hab, hcomb⟩
    have hu_eq : u = k := ((mem_extremePoints.mp hk_ext).2 u hu_mem w hw_mem hseg).1
    calc
      shiftOp (G := G) q k = k (q⁻¹ • x₀) • u := by
        simp [u, smul_smul, mul_inv_cancel₀ (hk_pos (q⁻¹ • x₀)).ne']
      _ = k (q⁻¹ • x₀) • k := by rw [hu_eq]
  have heval_mul : ∀ (q : quotientCenterPreimage R) (x : X),
      k ((q : G) • x) = k ((q : G) • x₀) * k x := by
    intro q x
    have h := congrFun (hshift_eq (q : G)⁻¹ ((quotientCenterPreimage R).inv_mem q.2)) x
    simpa [shiftOp_apply] using h
  let γ : quotientCenterPreimage R →* ℝ :=
    { toFun := fun q ↦ k ((q : G) • x₀)
      map_one' := by simpa using hk_x₀
      map_mul' := fun q₁ q₂ ↦ by
        change k (((q₁ : G) * (q₂ : G)) • x₀) = k ((q₁ : G) • x₀) * k ((q₂ : G) • x₀)
        rw [mul_smul]
        exact heval_mul q₁ ((q₂ : G) • x₀) }
  refine ⟨γ, ?_, fun _ ↦ rfl⟩
  rw [isSubgroupMultiplicative_iff_eval]
  exact ⟨fun q ↦ hk_pos ((q : G) • x₀), heval_mul⟩

private lemma shiftOp_eq_of_mem_extremePoints_of_commutator
    (W : WeightedDigraph X) (hconn : W.IsConnected) (hcocomp : IsCocompactAction G X)
    (hG : W.IsOpInvariant (⊤ : Subgroup G)) {x₀ : X} (R : Subgroup G) [R.Normal]
    {q : G} (hq : q ∈ quotientCenterPreimage R) (hcomm : ∃ g l : G, q = ⁅g, l⁆)
    {k : X → ℝ} (hk_ext : k ∈ (W.normPosHarmonicClosureInv x₀ R).extremePoints ℝ)
    (hk_harm : k ∈ W.harmonicSet) :
    shiftOp (G := G) q k = k := by
  obtain ⟨g_orig, l_orig, rfl⟩ := hcomm
  let g₀ : G := g_orig⁻¹
  let l₀ : G := l_orig⁻¹
  have hq_eq : ⁅g_orig, l_orig⁆ = g₀⁻¹ * l₀⁻¹ * g₀ * l₀ := by
    simp [g₀, l₀, commutatorElement_def]
  obtain ⟨γ, hγ, -⟩ :=
    W.exists_isSubgroupMultiplicative_quotientCenterPreimage hconn hcocomp hG R hk_ext hk_harm
  let Q := quotientCenterPreimage R
  let C₁ : Set (X → ℝ) :=
    {h ∈ W.normPosHarmonicClosureInv x₀ R | IsSubgroupMultiplicative Q h γ}
  have hk_C₁ : k ∈ C₁ := ⟨extremePoints_subset hk_ext, hγ⟩
  have hγ_pos : ∀ p : Q, 0 < γ p := ((isSubgroupMultiplicative_def Q k γ).mp hγ).1
  have hmult_closed : IsClosed {h : X → ℝ | IsSubgroupMultiplicative Q h γ} := by
    have heq : {h : X → ℝ | IsSubgroupMultiplicative Q h γ} =
        ⋂ (p : Q) (x : X), {h : X → ℝ | h ((p : G) • x) = γ p * h x} := by
      ext h
      simp [isSubgroupMultiplicative_iff_eval, hγ_pos]
    rw [heq]
    exact isClosed_iInter fun p ↦ isClosed_iInter fun x ↦
      isClosed_eq (continuous_apply ((p : G) • x)) (continuous_const.mul (continuous_apply x))
  have hC₁_comp : IsCompact C₁ :=
    (W.isCompact_normPosHarmonicClosureInv hconn x₀ R).of_isClosed_subset
      ((W.isClosed_normPosHarmonicClosureInv x₀ R).inter hmult_closed)
      (fun _ hh ↦ hh.1)
  have hC₁_conv : Convex ℝ C₁ := by
    intro h₁ hh₁ h₂ hh₂ a b ha hb hab
    refine ⟨W.convex_normPosHarmonicClosureInv x₀ R hh₁.1 hh₂.1 ha hb hab, ?_⟩
    rw [isSubgroupMultiplicative_def]
    refine ⟨hγ_pos, fun p ↦ ?_⟩
    have hp₁ := ((isSubgroupMultiplicative_def Q h₁ γ).mp hh₁.2).2 p
    have hp₂ := ((isSubgroupMultiplicative_def Q h₂ γ).mp hh₂.2).2 p
    rw [shiftOp_add, shiftOp_smul, shiftOp_smul, hp₁, hp₂, smul_comm a, smul_comm b, ← smul_add]
  let Φ : (X → ℝ) → (X → ℝ) := fun h ↦ (h (g₀⁻¹ • x₀))⁻¹ • shiftOp (G := G) g₀ h
  have hC₁_sub_U : C₁ ⊆ {h : X → ℝ | 0 < h (g₀⁻¹ • x₀)} := by
    intro h hh
    have hhK := ((W.mem_normPosHarmonicClosureInv_iff x₀ R).mp hh.1).1
    exact (W.pos_and_eval_one_of_mem_normPosHarmonicClosure hconn hhK).1 (g₀⁻¹ • x₀)
  have hΦ_cont : ContinuousOn Φ C₁ := (continuousOn_normShiftOp g₀ x₀).mono hC₁_sub_U
  have hΦ_maps : MapsTo Φ C₁ C₁ := by
    intro h hh
    have hhK := ((W.mem_normPosHarmonicClosureInv_iff x₀ R).mp hh.1).1
    have hh_inv := ((W.mem_normPosHarmonicClosureInv_iff x₀ R).mp hh.1).2
    refine ⟨(W.mem_normPosHarmonicClosureInv_iff x₀ R).mpr
      ⟨W.normShiftOp_mem_normPosHarmonicClosure hconn hG g₀ hhK, ?_⟩, ?_⟩
    · rw [isSubgroupInvariant_def]
      intro r hr
      have hconj : g₀⁻¹ * r * g₀ ∈ R := by
        simpa using Subgroup.Normal.conj_mem r hr g₀⁻¹
      have hgrp : r * g₀ = g₀ * (g₀⁻¹ * r * g₀) := by group
      have hshift_r : shiftOp (G := G) r (shiftOp (G := G) g₀ h) = shiftOp (G := G) g₀ h := by
        rw [← shiftOp_mul, hgrp, shiftOp_mul,
          (isSubgroupInvariant_def R h).mp hh_inv _ hconj]
      simp [Φ, hshift_r]
    · rw [isSubgroupMultiplicative_def]
      refine ⟨hγ_pos, fun p ↦ ?_⟩
      have hp := ((isSubgroupMultiplicative_def Q h γ).mp hh.2).2 p
      simp only [Φ, shiftOp_smul]
      rw [shiftOp_comm_of_mem_quotientCenterPreimage hh_inv p.2 g₀, hp, shiftOp_smul, smul_comm]
  obtain ⟨h₁, hh₁, hfix⟩ :=
    exists_isFixedPt_of_locallyConvexSpace ⟨k, hk_C₁⟩ hC₁_comp hC₁_conv hΦ_cont hΦ_maps
  have hh₁K := ((W.mem_normPosHarmonicClosureInv_iff x₀ R).mp hh₁.1).1
  have hh₁_inv := ((W.mem_normPosHarmonicClosureInv_iff x₀ R).mp hh₁.1).2
  have hh₁_pos := (W.pos_and_eval_one_of_mem_normPosHarmonicClosure hconn hh₁K).1
  have hh₁_super : h₁ ∈ W.posSuperharmonicSet :=
    ((W.mem_posSuperharmonicSetOne_iff x₀).mp
      (W.normPosHarmonicClosure_subset_posSuperharmonicSetOne x₀ hh₁K)).1
  have hg₀_h₁ : shiftOp (G := G) g₀ h₁ = h₁ (g₀⁻¹ • x₀) • h₁ := by
    calc
      shiftOp (G := G) g₀ h₁ = h₁ (g₀⁻¹ • x₀) • Φ h₁ := by
        simp [Φ, smul_smul, mul_inv_cancel₀ (hh₁_pos (g₀⁻¹ • x₀)).ne']
      _ = h₁ (g₀⁻¹ • x₀) • h₁ := by rw [hfix.eq]
  let π := QuotientGroup.mk' R
  have hπq_center : π ⁅g_orig, l_orig⁆ ∈ Subgroup.center (G ⧸ R) := hq
  have hpow_quot : ∀ n : ℕ,
      π (g₀⁻¹ * (l₀ ^ n)⁻¹ * g₀ * l₀ ^ n) = (π ⁅g_orig, l_orig⁆) ^ n := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      have hcenter_pow : (π ⁅g_orig, l_orig⁆) ^ n ∈ Subgroup.center (G ⧸ R) :=
        Subgroup.pow_mem _ hπq_center n
      have hcomm_y : (π l₀)⁻¹ * (π ⁅g_orig, l_orig⁆) ^ n =
          (π ⁅g_orig, l_orig⁆) ^ n * (π l₀)⁻¹ :=
        Subgroup.mem_center_iff.mp hcenter_pow (π l₀)⁻¹
      have hsplit : g₀⁻¹ * (l₀ ^ (n + 1))⁻¹ * g₀ * l₀ ^ (n + 1) =
          (g₀⁻¹ * l₀⁻¹ * g₀ * l₀) * l₀⁻¹ * (g₀⁻¹ * (l₀ ^ n)⁻¹ * g₀ * l₀ ^ n) * l₀ := by
        rw [pow_succ]
        group
      rw [hsplit, ← hq_eq, map_mul, map_mul, map_mul, map_inv, ih]
      calc
        π ⁅g_orig, l_orig⁆ * (π l₀)⁻¹ * (π ⁅g_orig, l_orig⁆) ^ n * π l₀
            = π ⁅g_orig, l_orig⁆ * ((π l₀)⁻¹ * (π ⁅g_orig, l_orig⁆) ^ n) * π l₀ := by group
        _ = π ⁅g_orig, l_orig⁆ * ((π ⁅g_orig, l_orig⁆) ^ n * (π l₀)⁻¹) * π l₀ := by rw [hcomm_y]
        _ = (π ⁅g_orig, l_orig⁆) ^ (n + 1) := by rw [pow_succ']; group
  let q_sub : Q := ⟨⁅g_orig, l_orig⁆, hq⟩
  have hiter_eq : ∀ n : ℕ,
      shiftOp (G := G) (l₀ ^ n) h₁ (g₀⁻¹ • x₀) =
        ((γ q_sub)⁻¹ ^ n * h₁ (g₀⁻¹ • x₀)) * shiftOp (G := G) (l₀ ^ n) h₁ x₀ := by
    intro n
    let r_n : G := (⁅g_orig, l_orig⁆ ^ n)⁻¹ * (g₀⁻¹ * (l₀ ^ n)⁻¹ * g₀ * l₀ ^ n)
    have hr_n : r_n ∈ R := by
      rw [← QuotientGroup.eq_one_iff]
      change π r_n = 1
      rw [map_mul, map_inv, map_pow, hpow_quot n, inv_mul_cancel]
    have hgrp_n : g₀ * l₀ ^ n = l₀ ^ n * g₀ * (⁅g_orig, l_orig⁆ ^ n * r_n) := by
      dsimp only [r_n]
      group
    have hqn_mult : shiftOp (G := G) (⁅g_orig, l_orig⁆ ^ n) h₁ =
        ((γ q_sub)⁻¹ ^ n) • h₁ := by
      have hp := ((isSubgroupMultiplicative_def Q h₁ γ).mp hh₁.2).2 (q_sub ^ n)
      rw [map_inv, map_pow, ← inv_pow] at hp
      exact hp
    have hfn_eq : shiftOp (G := G) g₀ (shiftOp (G := G) (l₀ ^ n) h₁) =
        ((γ q_sub)⁻¹ ^ n * h₁ (g₀⁻¹ • x₀)) • shiftOp (G := G) (l₀ ^ n) h₁ := by
      calc
        shiftOp (G := G) g₀ (shiftOp (G := G) (l₀ ^ n) h₁)
            = shiftOp (G := G) (g₀ * l₀ ^ n) h₁ := (shiftOp_mul g₀ (l₀ ^ n) h₁).symm
        _ = shiftOp (G := G) (l₀ ^ n * g₀ * (⁅g_orig, l_orig⁆ ^ n * r_n)) h₁ := by rw [hgrp_n]
        _ = shiftOp (G := G) (l₀ ^ n) (shiftOp (G := G) g₀
              (shiftOp (G := G) (⁅g_orig, l_orig⁆ ^ n) (shiftOp (G := G) r_n h₁))) := by
            rw [shiftOp_mul, shiftOp_mul, shiftOp_mul]
        _ = shiftOp (G := G) (l₀ ^ n) (shiftOp (G := G) g₀
              (shiftOp (G := G) (⁅g_orig, l_orig⁆ ^ n) h₁)) := by
            rw [(isSubgroupInvariant_def R h₁).mp hh₁_inv r_n hr_n]
        _ = ((γ q_sub)⁻¹ ^ n * h₁ (g₀⁻¹ • x₀)) • shiftOp (G := G) (l₀ ^ n) h₁ := by
            rw [hqn_mult, shiftOp_smul, hg₀_h₁, smul_smul, shiftOp_smul]
    simpa [shiftOp_apply] using congrFun hfn_eq x₀
  obtain ⟨C₁_h, hC₁_pos, hC₁_le⟩ := W.harnack hconn ⊤ hG x₀ (g₀⁻¹ • x₀)
  obtain ⟨C₂_h, hC₂_pos, hC₂_le⟩ := W.harnack hconn ⊤ hG (g₀⁻¹ • x₀) x₀
  have hbnd_inv : ∀ n : ℕ, ((γ q_sub)⁻¹) ^ n ≤ (C₁_h * h₁ (g₀⁻¹ • x₀))⁻¹ := by
    intro n
    have hln_pos : 0 < shiftOp (G := G) (l₀ ^ n) h₁ x₀ := by
      rw [shiftOp_apply]
      exact hh₁_pos _
    have hle := hC₁_le h₁ hh₁_super (l₀ ^ n) (Subgroup.mem_top _)
    rw [hiter_eq n] at hle
    have hle' : C₁_h * ((γ q_sub)⁻¹ ^ n * h₁ (g₀⁻¹ • x₀)) ≤ 1 := by
      nlinarith
    have hden_pos : 0 < C₁_h * h₁ (g₀⁻¹ • x₀) := mul_pos hC₁_pos (hh₁_pos (g₀⁻¹ • x₀))
    calc
      ((γ q_sub)⁻¹) ^ n
          = ((γ q_sub)⁻¹ ^ n) * ((C₁_h * h₁ (g₀⁻¹ • x₀)) * (C₁_h * h₁ (g₀⁻¹ • x₀))⁻¹) := by
          rw [mul_inv_cancel₀ hden_pos.ne', mul_one]
      _ = (C₁_h * ((γ q_sub)⁻¹ ^ n * h₁ (g₀⁻¹ • x₀))) * (C₁_h * h₁ (g₀⁻¹ • x₀))⁻¹ := by ring
      _ ≤ 1 * (C₁_h * h₁ (g₀⁻¹ • x₀))⁻¹ :=
          mul_le_mul_of_nonneg_right hle' (inv_nonneg.mpr hden_pos.le)
      _ = (C₁_h * h₁ (g₀⁻¹ • x₀))⁻¹ := one_mul _
  have hbnd_dir : ∀ n : ℕ, (γ q_sub) ^ n ≤ h₁ (g₀⁻¹ • x₀) * C₂_h⁻¹ := by
    intro n
    have hln_pos : 0 < shiftOp (G := G) (l₀ ^ n) h₁ x₀ := by
      rw [shiftOp_apply]
      exact hh₁_pos _
    have hle := hC₂_le h₁ hh₁_super (l₀ ^ n) (Subgroup.mem_top _)
    rw [hiter_eq n] at hle
    have hle' : C₂_h ≤ (γ q_sub)⁻¹ ^ n * h₁ (g₀⁻¹ • x₀) := by
      nlinarith
    have hqn_pos : 0 < (γ q_sub) ^ n := pow_pos (hγ_pos q_sub) n
    have hprod := mul_le_mul_of_nonneg_left hle' (mul_nonneg hqn_pos.le (inv_nonneg.mpr hC₂_pos.le))
    have hcancel₁ : (γ q_sub) ^ n * C₂_h⁻¹ * C₂_h = (γ q_sub) ^ n := by
      rw [mul_assoc, inv_mul_cancel₀ hC₂_pos.ne', mul_one]
    have hcancel₂ : (γ q_sub) ^ n * C₂_h⁻¹ * ((γ q_sub)⁻¹ ^ n * h₁ (g₀⁻¹ • x₀)) =
        h₁ (g₀⁻¹ • x₀) * C₂_h⁻¹ := by
      rw [inv_pow]
      calc
        (γ q_sub) ^ n * C₂_h⁻¹ * (((γ q_sub) ^ n)⁻¹ * h₁ (g₀⁻¹ • x₀))
            = ((γ q_sub) ^ n * ((γ q_sub) ^ n)⁻¹) * (h₁ (g₀⁻¹ • x₀) * C₂_h⁻¹) := by ring
        _ = h₁ (g₀⁻¹ • x₀) * C₂_h⁻¹ := by rw [mul_inv_cancel₀ hqn_pos.ne', one_mul]
    linarith
  have hγ_one : γ q_sub = 1 := eq_one_of_pow_bdd (hγ_pos q_sub) hbnd_dir hbnd_inv
  have hk_q := ((isSubgroupMultiplicative_def Q k γ).mp hγ).2 q_sub
  simpa [q_sub, hγ_one] using hk_q

/-- `Lemma lem2`: on a countable connected graph with cocompact `G`-action and `G`-invariant
operator `H_{b, c}`, for any normal subgroup `R` of `G` and any commutator `q = ⁅g, l⁆` belonging
to `Q(R)`, every harmonic `f ∈ 𝒦^R` satisfies `T_q f = f`. -/
theorem shiftOp_eq_of_mem_normPosHarmonicClosureInv_of_commutator [Countable X]
    (W : WeightedDigraph X) (hconn : W.IsConnected) (hcocomp : IsCocompactAction G X)
    (hG : W.IsOpInvariant (⊤ : Subgroup G)) {x₀ : X} (R : Subgroup G) [R.Normal]
    {q : G} (hq : q ∈ quotientCenterPreimage R) (hcomm : ∃ g l : G, q = ⁅g, l⁆)
    {f : X → ℝ} (hfK : f ∈ W.normPosHarmonicClosureInv x₀ R) (hf : f ∈ W.harmonicSet) :
    shiftOp (G := G) q f = f := by
  obtain ⟨μ, _, hae, _, _, hbary⟩ :=
    W.exists_choquet_measure_normPosHarmonicClosureInv hconn x₀ R hfK hf
  ext x
  rw [shiftOp_apply, (hbary (q⁻¹ • x)).2, (hbary x).2]
  refine integral_congr_ae ?_
  filter_upwards [hae] with k hk
  have hkq := W.shiftOp_eq_of_mem_extremePoints_of_commutator hconn hcocomp hG R hq hcomm hk.1 hk.2
  simpa [shiftOp_apply] using congrFun hkq x

private def shiftStabilizerSubgroup (f : X → ℝ) : Subgroup G where
  carrier := {g : G | shiftOp (G := G) g f = f}
  one_mem' := by simp
  mul_mem' {a b} ha hb := by
    change shiftOp (G := G) (a * b) f = f
    rw [shiftOp_mul, hb, ha]
  inv_mem' {a} ha := by
    change shiftOp (G := G) a⁻¹ f = f
    calc
      shiftOp (G := G) a⁻¹ f = shiftOp (G := G) a⁻¹ (shiftOp (G := G) a f) := by rw [ha]
      _ = f := shiftOp_inv_shiftOp a f

private lemma lowerCentralSeries_step_invariance [Countable X]
    (W : WeightedDigraph X) (hconn : W.IsConnected) (hcocomp : IsCocompactAction G X)
    (hG : W.IsOpInvariant (⊤ : Subgroup G)) {x₀ : X} (n : ℕ) {f : X → ℝ}
    (hfK : f ∈ W.normPosHarmonicClosure x₀) (hf_harm : f ∈ W.harmonicSet)
    (hinv : IsSubgroupInvariant ((⊤ : Subgroup G).lowerCentralSeries (n + 2)) f) :
    IsSubgroupInvariant ((⊤ : Subgroup G).lowerCentralSeries (n + 1)) f := by
  let L := (⊤ : Subgroup G).lowerCentralSeries
  have hsub_Q : L (n + 1) ≤ quotientCenterPreimage (L (n + 2)) := by
    intro q hq
    rw [mem_quotientCenterPreimage_iff_commutator_mem]
    intro g
    dsimp only [L] at hq ⊢
    rw [Subgroup.lowerCentralSeries_succ]
    exact Subgroup.commutator_mem_commutator hq (Subgroup.mem_top g)
  have hfK_inv : f ∈ W.normPosHarmonicClosureInv x₀ (L (n + 2)) :=
    (W.mem_normPosHarmonicClosureInv_iff x₀ _).mpr ⟨hfK, hinv⟩
  have hle_stab : L (n + 1) ≤ shiftStabilizerSubgroup f := by
    dsimp only [L]
    rw [Subgroup.lowerCentralSeries_succ, Subgroup.commutator_def, Subgroup.closure_le]
    rintro q ⟨a, ha, b, hb, rfl⟩
    have hq_mem : ⁅a, b⁆ ∈ L (n + 1) := by
      dsimp only [L]
      rw [Subgroup.lowerCentralSeries_succ]
      exact Subgroup.commutator_mem_commutator ha hb
    exact W.shiftOp_eq_of_mem_normPosHarmonicClosureInv_of_commutator hconn hcocomp hG
      (L (n + 2)) (hsub_Q hq_mem) ⟨a, b, rfl⟩ hfK_inv hf_harm
  rw [isSubgroupInvariant_def]
  exact fun g hg ↦ hle_stab hg

/-- `Theorem thm1` (a): for a cocompact nilpotent group action `G` with `G`-invariant Schrödinger
operator `H_{b, c}` on a countable connected graph, every element of `𝒦` is `[G, G]`-invariant. -/
theorem isSubgroupInvariant_commutator_of_mem_normPosHarmonicClosure [Countable X]
    [Group.IsNilpotent G] (W : WeightedDigraph X) (hconn : W.IsConnected)
    (hcocomp : IsCocompactAction G X) (hG : W.IsOpInvariant (⊤ : Subgroup G)) {x₀ : X}
    {f : X → ℝ} (hf : f ∈ W.normPosHarmonicClosure x₀) :
    IsSubgroupInvariant (commutator G) f := by
  let L := (⊤ : Subgroup G).lowerCentralSeries
  have hdesc : ∀ (m : ℕ) {h : X → ℝ}, h ∈ W.normPosHarmonicClosure x₀ → h ∈ W.harmonicSet →
      IsSubgroupInvariant (L (m + 1)) h → IsSubgroupInvariant (L 1) h := by
    intro m
    induction m with
    | zero => exact fun _ _ hinv ↦ hinv
    | succ m ih =>
      intro h hhK hh_harm hinv
      exact ih hhK hh_harm
        (W.lowerCentralSeries_step_invariance hconn hcocomp hG m hhK hh_harm hinv)
  obtain ⟨N, hN⟩ := Subgroup.nilpotent_iff_lowerCentralSeries.mp ‹Group.IsNilpotent G›
  have hN1 : L (N + 1) = ⊥ :=
    le_bot_iff.mp ((Subgroup.lowerCentralSeries_antitone ⊤ (Nat.le_succ N)).trans hN.le)
  have hsub : W.posHarmonicSetOne x₀ ⊆ {h : X → ℝ | IsSubgroupInvariant (commutator G) h} := by
    intro h hh
    have hhK : h ∈ W.normPosHarmonicClosure x₀ := W.subset_normPosHarmonicClosure x₀ hh
    have hh_harm : h ∈ W.harmonicSet :=
      ((W.mem_posHarmonicSet_iff).mp ((W.mem_posHarmonicSetOne_iff x₀).mp hh).1).1
    have hbot_inv : IsSubgroupInvariant (L (N + 1)) h := by
      rw [hN1, isSubgroupInvariant_def]
      intro g hg
      rw [Subgroup.mem_bot] at hg
      subst hg
      simp
    have hL1 : IsSubgroupInvariant ((⊤ : Subgroup G).lowerCentralSeries 1) h :=
      hdesc N hhK hh_harm hbot_inv
    rwa [Subgroup.top_lowerCentralSeries_one] at hL1
  rw [W.normPosHarmonicClosure_def] at hf
  exact closure_minimal hsub (isClosed_setOf_isSubgroupInvariant (commutator G)) hf

/-- Identity `𝒦^{[G, G]} = 𝒦` (`main.tex` line 396) under the hypotheses of `Theorem thm1`. -/
theorem normPosHarmonicClosureInv_commutator [Countable X] [Group.IsNilpotent G]
    (W : WeightedDigraph X) (hconn : W.IsConnected) (hcocomp : IsCocompactAction G X)
    (hG : W.IsOpInvariant (⊤ : Subgroup G)) (x₀ : X) :
    W.normPosHarmonicClosureInv x₀ (commutator G) = W.normPosHarmonicClosure x₀ := by
  ext f
  rw [W.mem_normPosHarmonicClosureInv_iff, and_iff_left_iff_imp]
  exact W.isSubgroupInvariant_commutator_of_mem_normPosHarmonicClosure hconn hcocomp hG

/-- Immediate consequence of `Theorem thm1` (a): every positive harmonic function `f ∈ ℋ⁺` is
`[G, G]`-invariant. -/
theorem isSubgroupInvariant_commutator_of_mem_posHarmonicSet [Countable X] [Group.IsNilpotent G]
    (W : WeightedDigraph X) (hconn : W.IsConnected) (hcocomp : IsCocompactAction G X)
    (hG : W.IsOpInvariant (⊤ : Subgroup G)) {f : X → ℝ} (hf : f ∈ W.posHarmonicSet) :
    IsSubgroupInvariant (commutator G) f := by
  obtain ⟨x₀, hx₀⟩ := ((W.mem_posHarmonicSet_iff).mp hf).2.2
  let f_norm : X → ℝ := (f x₀)⁻¹ • f
  have hf_one : f_norm ∈ W.posHarmonicSetOne x₀ :=
    (W.mem_posHarmonicSetOne_iff x₀).mpr
      ⟨W.smul_mem_posHarmonicSet (inv_pos.mpr hx₀) hf, inv_mul_cancel₀ hx₀.ne'⟩
  have hinv_norm := W.isSubgroupInvariant_commutator_of_mem_normPosHarmonicClosure
    hconn hcocomp hG (W.subset_normPosHarmonicClosure x₀ hf_one)
  rw [isSubgroupInvariant_def] at hinv_norm ⊢
  intro g hg
  have hf_eq : f = f x₀ • f_norm := by
    simp [f_norm, smul_smul, mul_inv_cancel₀ hx₀.ne']
  rw [hf_eq, shiftOp_smul, hinv_norm g hg]

/-- `Theorem thm1` (b): under a cocompact nilpotent group action `G` with `G`-invariant Schrödinger
operator `H_{b, c}` on a countable connected graph, every harmonic extreme point of `𝒦` is
`G`-multiplicative. -/
theorem exists_isMultiplicative_of_mem_extremePoints_normPosHarmonicClosure [Countable X]
    [Group.IsNilpotent G] (W : WeightedDigraph X) (hconn : W.IsConnected)
    (hcocomp : IsCocompactAction G X) (hG : W.IsOpInvariant (⊤ : Subgroup G)) {x₀ : X}
    {k : X → ℝ} (hk_ext : k ∈ (W.normPosHarmonicClosure x₀).extremePoints ℝ)
    (hk_harm : k ∈ W.harmonicSet) :
    ∃ γ : G →* ℝ, IsMultiplicative k γ := by
  rw [← W.normPosHarmonicClosureInv_commutator hconn hcocomp hG x₀] at hk_ext
  obtain ⟨γ₀, hγ₀, -⟩ :=
    W.exists_isSubgroupMultiplicative_quotientCenterPreimage hconn hcocomp hG
      (commutator G) hk_ext hk_harm
  let ι : G →* quotientCenterPreimage (commutator G) :=
    { toFun := fun g ↦ ⟨g, by rw [quotientCenterPreimage_commutator_eq_top]; trivial⟩
      map_one' := rfl
      map_mul' := fun _ _ ↦ rfl }
  refine ⟨γ₀.comp ι, ?_⟩
  rw [isMultiplicative_def]
  have hγ₀_def := (isSubgroupMultiplicative_def _ k γ₀).mp hγ₀
  refine ⟨fun g ↦ hγ₀_def.1 (ι g), fun g ↦ ?_⟩
  rw [MonoidHom.comp_apply, map_inv]
  exact hγ₀_def.2 (ι g)

/-- **Margulis' theorem for group actions (`Theorem thm1`)**: on a countable connected graph with a
nilpotent cocompact group action `G` and `G`-invariant Schrödinger operator `H_{b, c}`, (a) every
element of `𝒦` is `[G, G]`-invariant and (b) every harmonic extreme point of `𝒦` is
`G`-multiplicative. -/
theorem margulis_group_action [Countable X] [Group.IsNilpotent G]
    (W : WeightedDigraph X) (hconn : W.IsConnected) (hcocomp : IsCocompactAction G X)
    (hG : W.IsOpInvariant (⊤ : Subgroup G)) (x₀ : X) :
    (∀ f ∈ W.normPosHarmonicClosure x₀, IsSubgroupInvariant (commutator G) f) ∧
      ∀ k ∈ (W.normPosHarmonicClosure x₀).extremePoints ℝ,
        k ∈ W.harmonicSet → ∃ γ : G →* ℝ, IsMultiplicative k γ :=
  ⟨fun _ hf ↦ W.isSubgroupInvariant_commutator_of_mem_normPosHarmonicClosure hconn hcocomp hG hf,
    fun _ hk_ext hk_harm ↦
      W.exists_isMultiplicative_of_mem_extremePoints_normPosHarmonicClosure
        hconn hcocomp hG hk_ext hk_harm⟩

/-- `Corollary CorChoq`: in the setting of `Theorem thm1`, every positive harmonic function
`f ∈ ℋ⁺` admits a Borel probability measure `μ` on `𝒦` concentrated on the harmonic multiplicative
extreme points of `𝒦` such that `l f = f x₀ * ∫ k, l k ∂μ` for all `l : StrongDual ℝ (X → ℝ)` (and
in particular `f x = f x₀ * ∫ k, k x ∂μ` for all `x : X`). -/
theorem choquet_posHarmonic_representation [Countable X] [Group.IsNilpotent G]
    (W : WeightedDigraph X) (hconn : W.IsConnected) (hcocomp : IsCocompactAction G X)
    (hG : W.IsOpInvariant (⊤ : Subgroup G)) (x₀ : X)
    {f : X → ℝ} (hf : f ∈ W.posHarmonicSet) :
    ∃ μ : Measure (W.normPosHarmonicClosure x₀),
      IsProbabilityMeasure μ ∧
      μ {k : W.normPosHarmonicClosure x₀ |
        k.1 ∈ (W.normPosHarmonicClosure x₀).extremePoints ℝ ∧
        k.1 ∈ W.harmonicSet ∧ ∃ γ : G →* ℝ, IsMultiplicative k.1 γ} = 1 ∧
      (∀ l : StrongDual ℝ (X → ℝ),
        Integrable (fun k : W.normPosHarmonicClosure x₀ ↦ l k.1) μ ∧
          l f = f x₀ * ∫ k, l k.1 ∂μ) ∧
      ∀ x : X, Integrable (fun k : W.normPosHarmonicClosure x₀ ↦ k.1 x) μ ∧
        f x = f x₀ * ∫ k, k.1 x ∂μ := by
  have hfx₀_pos : 0 < f x₀ := W.pos_of_mem_posHarmonicSet hconn hf x₀
  let f_tilde : X → ℝ := (f x₀)⁻¹ • f
  have hf_tilde_one : f_tilde ∈ W.posHarmonicSetOne x₀ :=
    (W.mem_posHarmonicSetOne_iff x₀).mpr
      ⟨W.smul_mem_posHarmonicSet (inv_pos.mpr hfx₀_pos) hf, inv_mul_cancel₀ hfx₀_pos.ne'⟩
  have hf_tilde_K : f_tilde ∈ W.normPosHarmonicClosure x₀ :=
    W.subset_normPosHarmonicClosure x₀ hf_tilde_one
  have hf_tilde_harm : f_tilde ∈ W.harmonicSet :=
    W.smul_mem_harmonicSet (f x₀)⁻¹ ((W.mem_posHarmonicSet_iff).mp hf).1
  obtain ⟨μ, hμ_prob, hae_ext_harm, _, hμ_bary, hbary_x⟩ :=
    W.exists_choquet_measure_of_subset_posSuperharmonicSetOne
      (W.convex_normPosHarmonicClosure x₀)
      (W.isCompact_normPosHarmonicClosure hconn x₀)
      (W.normPosHarmonicClosure_subset_posSuperharmonicSetOne x₀)
      hf_tilde_K hf_tilde_harm
  have hae_full : ∀ᵐ k ∂μ, k.1 ∈ (W.normPosHarmonicClosure x₀).extremePoints ℝ ∧
      k.1 ∈ W.harmonicSet ∧ ∃ γ : G →* ℝ, IsMultiplicative k.1 γ := by
    filter_upwards [hae_ext_harm] with k hk
    exact ⟨hk.1, hk.2,
      W.exists_isMultiplicative_of_mem_extremePoints_normPosHarmonicClosure
        hconn hcocomp hG hk.1 hk.2⟩
  refine ⟨μ, hμ_prob, measure_eq_one_of_ae_mem hae_full, fun l ↦ ?_, fun x ↦ ?_⟩
  · obtain ⟨hl_int, hl_eq⟩ := hμ_bary l
    refine ⟨hl_int, ?_⟩
    have hl_smul : l f_tilde = (f x₀)⁻¹ * l f := by simp [f_tilde]
    rw [← hl_eq, hl_smul, ← mul_assoc, mul_inv_cancel₀ hfx₀_pos.ne', one_mul]
  · obtain ⟨hx_int, hx_eq⟩ := hbary_x x
    refine ⟨hx_int, ?_⟩
    have hx_smul : f_tilde x = (f x₀)⁻¹ * f x := rfl
    rw [← hx_eq, hx_smul, ← mul_assoc, mul_inv_cancel₀ hfx₀_pos.ne', one_mul]

end MargulisTheorem

end WeightedDigraph

end Papers.arxiv_2305_01354
