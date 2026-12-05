module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Antesh Upadhyay, Abolfazl Hashemi,
   "Improved Convergence Analysis and SNR Control Strategies for Federated Learning in the
   Presence of Noise", arXiv:2307.07406 (v1), https://arxiv.org/abs/2307.07406, DOI:
   https://doi.org/10.1109/ACCESS.2023.3288613. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Probability.StochasticApproximation.VarianceReduction
public import Mathlib.Probability.Independence.Basic

import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.MeasureTheory.Function.Holder
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Independence.Integration
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Independence Factorization and Without-Replacement Client-Sampling Moments

This module establishes the measure-theoretic expectation factorization, `L²` propagation, and
uniform without-replacement client-sampling moment identities built on
`ProbabilityTheory.miniBatchAvg` for the analysis of `Noisy-SGD` and `Noisy-FedAvg`
(`arXiv:2307.07406v1`, Sections II–III and Appendix) under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Main declarations

* `Papers.arxiv_2307_07406.integral_comp_indepFun`,
  `Papers.arxiv_2307_07406.memLp_two_comp_indepFun`,
  `Papers.arxiv_2307_07406.memLp_two_comp_indepFun_of_quad`: Fubini expectation factorization
  and `L²` propagation for independent random variables.
* `Papers.arxiv_2307_07406.integral_inner_comp_indepFun_eq_zero`,
  `Papers.arxiv_2307_07406.integral_norm_add_sq_comp_indepFun_le`,
  `Papers.arxiv_2307_07406.integral_inner_eq_zero_of_indepFun`: conditional orthogonality and
  Pythagorean second-moment bounds for independent zero-mean noise increments.
* `Papers.arxiv_2307_07406.integral_avg_norm_sq_eq_of_pairwise_indepFun`,
  `Papers.arxiv_2307_07406.integral_sub_avg_norm_sq_eq_of_pairwise_indepFun`: variance and
  centered dispersion identities for pairwise independent client noises.
* `Papers.arxiv_2307_07406.integral_uniformSubset_inner_eq`,
  `Papers.arxiv_2307_07406.integral_uniformSubset_norm_sq_eq`: unbiasedness and exact
  second-moment decomposition for uniform without-replacement client selection of size `r` out of
  `n` clients.

## Source correspondence

* Section II (`root_one_column.tex`, lines 169–171, 251–254) and Appendix:
  `integral_uniformSubset_inner_eq`, `integral_uniformSubset_norm_sq_eq`,
  `integral_avg_norm_sq_eq_of_pairwise_indepFun`,
  `integral_sub_avg_norm_sq_eq_of_pairwise_indepFun`.

## Formalization Notes

None.
-/

public section

open Filter Finset MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal NNReal RealInnerProductSpace

namespace Papers.arxiv_2307_07406

/-- Fubini expectation factorization for two independent measurable maps `X ⟂ᵢ[μ] Y`:
`∫ ω, φ (X ω) (Y ω) ∂μ = ∫ x, ∫ y, φ x y ∂(μ.map Y) ∂(μ.map X)`. -/
theorem integral_comp_indepFun {Ω α β G : Type*}
    {mΩ : MeasurableSpace Ω} {mα : MeasurableSpace α} {mβ : MeasurableSpace β}
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : Ω → α} {Y : Ω → β} (hXY : IndepFun X Y μ)
    (hX : Measurable X) (hY : Measurable Y)
    {φ : α → β → G} (hφ : StronglyMeasurable (Function.uncurry φ))
    (hint : Integrable (fun ω ↦ φ (X ω) (Y ω)) μ) :
    ∫ ω, φ (X ω) (Y ω) ∂μ = ∫ x, ∫ y, φ x y ∂(μ.map Y) ∂(μ.map X) := by
  have hmap : μ.map (fun ω ↦ (X ω, Y ω)) = (μ.map X).prod (μ.map Y) :=
    hXY.map_prod_eq_prod_map_map hX.aemeasurable hY.aemeasurable
  have hint_prod : Integrable (Function.uncurry φ) ((μ.map X).prod (μ.map Y)) := by
    rw [← hmap]
    exact (integrable_map_measure hφ.aestronglyMeasurable (hX.prodMk hY).aemeasurable).mpr hint
  calc ∫ ω, φ (X ω) (Y ω) ∂μ
      = ∫ p, Function.uncurry φ p ∂(μ.map (fun ω ↦ (X ω, Y ω))) :=
        (integral_map (hX.prodMk hY).aemeasurable hφ.aestronglyMeasurable).symm
    _ = ∫ p, Function.uncurry φ p ∂((μ.map X).prod (μ.map Y)) := by rw [hmap]
    _ = ∫ x, ∫ y, φ x y ∂(μ.map Y) ∂(μ.map X) := integral_prod _ hint_prod

/-- Automatic `L²(μ)` membership for `ω ↦ ψ (X ω) (Y ω)` when `X ⟂ᵢ[μ] Y` and `ψ x` has
uniformly bounded second moment under `μ.map Y`. -/
theorem memLp_two_comp_indepFun {Ω α β H : Type*}
    {mΩ : MeasurableSpace Ω} {mα : MeasurableSpace α} {mβ : MeasurableSpace β}
    [NormedAddCommGroup H]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : Ω → α} {Y : Ω → β} (hXY : IndepFun X Y μ)
    (hX : Measurable X) (hY : Measurable Y)
    {ψ : α → β → H} (hψ : StronglyMeasurable (Function.uncurry ψ))
    (hψ_L2 : ∀ x, MemLp (ψ x) 2 (μ.map Y))
    {C : ℝ} (hbd : ∀ x, ∫ y, ‖ψ x y‖ ^ 2 ∂(μ.map Y) ≤ C) :
    MemLp (fun ω ↦ ψ (X ω) (Y ω)) 2 μ := by
  have hmeas : AEStronglyMeasurable (fun ω ↦ ψ (X ω) (Y ω)) μ :=
    (hψ.comp_measurable (hX.prodMk hY)).aestronglyMeasurable
  have hlt : eLpNorm (fun ω ↦ ψ (X ω) (Y ω)) 2 μ < ⊤ := by
    rw [eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top (by norm_num) (by norm_num) hmeas]
    simp only [ENNReal.toReal_ofNat]
    have hmap : μ.map (fun ω ↦ (X ω, Y ω)) = (μ.map X).prod (μ.map Y) :=
      hXY.map_prod_eq_prod_map_map hX.aemeasurable hY.aemeasurable
    have hmeas_enorm : Measurable (fun p : α × β ↦ ‖Function.uncurry ψ p‖ₑ ^ (2 : ℝ)) :=
      hψ.eNorm.pow_const (2 : ℝ)
    have hlint_eq : ∫⁻ ω, ‖ψ (X ω) (Y ω)‖ₑ ^ (2 : ℝ) ∂μ =
        ∫⁻ x, ∫⁻ y, ‖ψ x y‖ₑ ^ (2 : ℝ) ∂(μ.map Y) ∂(μ.map X) := by
      calc ∫⁻ ω, ‖ψ (X ω) (Y ω)‖ₑ ^ (2 : ℝ) ∂μ
          = ∫⁻ p, ‖Function.uncurry ψ p‖ₑ ^ (2 : ℝ) ∂(μ.map (fun ω ↦ (X ω, Y ω))) :=
            (lintegral_map hmeas_enorm (hX.prodMk hY)).symm
        _ = ∫⁻ p, ‖Function.uncurry ψ p‖ₑ ^ (2 : ℝ) ∂((μ.map X).prod (μ.map Y)) := by rw [hmap]
        _ = ∫⁻ x, ∫⁻ y, ‖ψ x y‖ₑ ^ (2 : ℝ) ∂(μ.map Y) ∂(μ.map X) :=
            lintegral_prod _ hmeas_enorm.aemeasurable
    have hinner_le : ∀ x, ∫⁻ y, ‖ψ x y‖ₑ ^ (2 : ℝ) ∂(μ.map Y) ≤ ENNReal.ofReal C := by
      intro x
      have hint_sq : Integrable (fun y ↦ ‖ψ x y‖ ^ 2) (μ.map Y) :=
        (hψ_L2 x).integrable_norm_pow (by norm_num)
      have hae_eq : (fun y ↦ ‖ψ x y‖ₑ ^ (2 : ℝ)) = fun y ↦ ENNReal.ofReal (‖ψ x y‖ ^ 2) := by
        ext y
        norm_num
      rw [hae_eq, ← ofReal_integral_eq_lintegral_ofReal hint_sq
        (Eventually.of_forall fun _ ↦ sq_nonneg _)]
      exact ENNReal.ofReal_le_ofReal (hbd x)
    have houter_le : ∫⁻ ω, ‖ψ (X ω) (Y ω)‖ₑ ^ (2 : ℝ) ∂μ ≤ ENNReal.ofReal C := by
      rw [hlint_eq]
      calc ∫⁻ x, ∫⁻ y, ‖ψ x y‖ₑ ^ (2 : ℝ) ∂(μ.map Y) ∂(μ.map X)
          ≤ ∫⁻ _x, ENNReal.ofReal C ∂(μ.map X) := lintegral_mono hinner_le
        _ = ENNReal.ofReal C := by
            rw [lintegral_const, Measure.map_apply hX MeasurableSet.univ, Set.preimage_univ,
              measure_univ, mul_one]
    simpa using lt_of_le_of_lt houter_le ENNReal.ofReal_lt_top
  exact hlt

/-- Second-moment upper bound for `ω ↦ ψ (X ω) (Y ω)` when `X ⟂ᵢ[μ] Y` and
`∀ x, ∫ y, ‖ψ x y‖ ^ 2 ∂(μ.map Y) ≤ C`. -/
theorem integral_norm_sq_comp_indepFun_le {Ω α β H : Type*}
    {mΩ : MeasurableSpace Ω} {mα : MeasurableSpace α} {mβ : MeasurableSpace β}
    [NormedAddCommGroup H]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : Ω → α} {Y : Ω → β} (hXY : IndepFun X Y μ)
    (hX : Measurable X) (hY : Measurable Y)
    {ψ : α → β → H} (hψ : StronglyMeasurable (Function.uncurry ψ))
    (hψ_L2 : ∀ x, MemLp (ψ x) 2 (μ.map Y))
    {C : ℝ} (hbd : ∀ x, ∫ y, ‖ψ x y‖ ^ 2 ∂(μ.map Y) ≤ C) :
    ∫ ω, ‖ψ (X ω) (Y ω)‖ ^ 2 ∂μ ≤ C := by
  have hL2 := memLp_two_comp_indepFun hXY hX hY hψ hψ_L2 hbd
  have hint : Integrable (fun ω ↦ ‖ψ (X ω) (Y ω)‖ ^ 2) μ :=
    hL2.integrable_norm_pow (by norm_num)
  have hsm : StronglyMeasurable (Function.uncurry fun x y ↦ ‖ψ x y‖ ^ 2) :=
    hψ.norm.pow 2
  rw [integral_comp_indepFun hXY hX hY hsm hint]
  calc ∫ x, ∫ y, ‖ψ x y‖ ^ 2 ∂(μ.map Y) ∂(μ.map X)
      ≤ ∫ _x, C ∂(μ.map X) := by
        refine integral_mono_of_nonneg (Eventually.of_forall fun _ ↦
          integral_nonneg fun _ ↦ sq_nonneg _) (integrable_const C) (Eventually.of_forall hbd)
    _ = C := by
        rw [integral_const, probReal_univ, one_smul]

/-- Orthogonality of `h (X ω)` and `ψ (X ω) (Y ω)` when `X ⟂ᵢ[μ] Y` and `ψ x` has mean zero
under `μ.map Y`. -/
theorem integral_inner_comp_indepFun_eq_zero {Ω α β H : Type*}
    {mΩ : MeasurableSpace Ω} {mα : MeasurableSpace α} {mβ : MeasurableSpace β}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : Ω → α} {Y : Ω → β} (hXY : IndepFun X Y μ)
    (hX : Measurable X) (hY : Measurable Y)
    {h : α → H} (hh : StronglyMeasurable h) (hh_L2 : MemLp (fun ω ↦ h (X ω)) 2 μ)
    {ψ : α → β → H} (hψ : StronglyMeasurable (Function.uncurry ψ))
    (hψ_L2 : MemLp (fun ω ↦ ψ (X ω) (Y ω)) 2 μ)
    (hψ_int : ∀ x, Integrable (ψ x) (μ.map Y))
    (hmean : ∀ x, ∫ y, ψ x y ∂(μ.map Y) = 0) :
    ∫ ω, ⟪h (X ω), ψ (X ω) (Y ω)⟫ ∂μ = 0 := by
  have hint : Integrable (fun ω ↦ ⟪h (X ω), ψ (X ω) (Y ω)⟫) μ :=
    memLp_one_iff_integrable.mp ((innerSL ℝ).memLp_of_bilin 1 hh_L2 hψ_L2)
  have hsm : StronglyMeasurable (Function.uncurry fun x y ↦ ⟪h x, ψ x y⟫) :=
    (hh.comp_measurable measurable_fst).inner hψ
  rw [integral_comp_indepFun hXY hX hY hsm hint]
  have hzero : ∀ x, ∫ y, ⟪h x, ψ x y⟫ ∂(μ.map Y) = 0 := by
    intro x
    have hcomm := (innerSL ℝ (h x)).integral_comp_comm (hψ_int x)
    change ∫ y, ⟪h x, ψ x y⟫ ∂(μ.map Y) = ⟪h x, ∫ y, ψ x y ∂(μ.map Y)⟫ at hcomm
    rw [hcomm, hmean x, inner_zero_right]
  simp [hzero]

/-- Conditional Pythagorean second-moment bound for `h (X ω) + ψ (X ω) (Y ω)` when `X ⟂ᵢ[μ] Y`,
`ψ x` has mean zero, and `∫ y, ‖ψ x y‖ ^ 2 ∂(μ.map Y) ≤ C`. -/
theorem integral_norm_add_sq_comp_indepFun_le {Ω α β H : Type*}
    {mΩ : MeasurableSpace Ω} {mα : MeasurableSpace α} {mβ : MeasurableSpace β}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : Ω → α} {Y : Ω → β} (hXY : IndepFun X Y μ)
    (hX : Measurable X) (hY : Measurable Y)
    {h : α → H} (hh : StronglyMeasurable h) (hh_L2 : MemLp (fun ω ↦ h (X ω)) 2 μ)
    {ψ : α → β → H} (hψ : StronglyMeasurable (Function.uncurry ψ))
    (hψ_L2 : ∀ x, MemLp (ψ x) 2 (μ.map Y))
    (hmean : ∀ x, ∫ y, ψ x y ∂(μ.map Y) = 0)
    {C : ℝ} (hbd : ∀ x, ∫ y, ‖ψ x y‖ ^ 2 ∂(μ.map Y) ≤ C) :
    ∫ ω, ‖h (X ω) + ψ (X ω) (Y ω)‖ ^ 2 ∂μ ≤ ∫ ω, ‖h (X ω)‖ ^ 2 ∂μ + C := by
  have hψ_comp_L2 := memLp_two_comp_indepFun hXY hX hY hψ hψ_L2 hbd
  have hh_sq : Integrable (fun ω ↦ ‖h (X ω)‖ ^ 2) μ := hh_L2.integrable_norm_pow (by norm_num)
  have hψ_sq : Integrable (fun ω ↦ ‖ψ (X ω) (Y ω)‖ ^ 2) μ :=
    hψ_comp_L2.integrable_norm_pow (by norm_num)
  have hinner_int : Integrable (fun ω ↦ 2 * ⟪h (X ω), ψ (X ω) (Y ω)⟫) μ :=
    (memLp_one_iff_integrable.mp ((innerSL ℝ).memLp_of_bilin 1 hh_L2 hψ_comp_L2)).const_mul 2
  have hint12 : Integrable (fun ω ↦ ‖h (X ω)‖ ^ 2 + 2 * ⟪h (X ω), ψ (X ω) (Y ω)⟫) μ :=
    hh_sq.add hinner_int
  have hpt : (fun ω ↦ ‖h (X ω) + ψ (X ω) (Y ω)‖ ^ 2) =
      fun ω ↦ (‖h (X ω)‖ ^ 2 + 2 * ⟪h (X ω), ψ (X ω) (Y ω)⟫) +
        ‖ψ (X ω) (Y ω)‖ ^ 2 := by
    ext ω
    exact norm_add_sq_real _ _
  have horth : ∫ ω, ⟪h (X ω), ψ (X ω) (Y ω)⟫ ∂μ = 0 :=
    integral_inner_comp_indepFun_eq_zero hXY hX hY hh hh_L2 hψ hψ_comp_L2
      (fun x ↦ (hψ_L2 x).integrable one_le_two) hmean
  have hsec : ∫ ω, ‖ψ (X ω) (Y ω)‖ ^ 2 ∂μ ≤ C :=
    integral_norm_sq_comp_indepFun_le hXY hX hY hψ hψ_L2 hbd
  rw [hpt, integral_add hint12 hψ_sq, integral_add hh_sq hinner_int,
    integral_const_mul, horth, mul_zero, add_zero]
  linarith

/-- Expectation of `⟪g ω, r⁻¹ • ∑ i ∈ S ω, v i ω⟫` under independent uniform without-replacement
client selection `S : Ω → Finset (Fin n)` of cardinality `r` equals
`∫ ω, ⟪g ω, n⁻¹ • ∑ i : Fin n, v i ω⟫ ∂μ`. -/
theorem integral_uniformSubset_inner_eq {Ω H : Type*} {mΩ : MeasurableSpace Ω}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {n r : ℕ} (hr1 : 1 ≤ r) (hrn : r ≤ n)
    {S : Ω → Finset (Fin n)} (hS_meas : Measurable S)
    (hS_card : ∀ ω, S ω ∈ (Finset.univ : Finset (Fin n)).powersetCard r)
    (hS_unif : ∀ B ∈ (Finset.univ : Finset (Fin n)).powersetCard r,
      μ.real {ω | S ω = B} = (Nat.choose n r : ℝ)⁻¹)
    {g : Ω → H} {v : Fin n → Ω → H}
    (hIndep : IndepFun S (fun ω ↦ (g ω, fun i ↦ v i ω)) μ)
    (hinner_int : ∀ B ∈ (Finset.univ : Finset (Fin n)).powersetCard r,
      Integrable (fun ω ↦ ⟪g ω, (r : ℝ)⁻¹ • ∑ i ∈ B, v i ω⟫) μ) :
    ∫ ω, ⟪g ω, (r : ℝ)⁻¹ • ∑ i ∈ S ω, v i ω⟫ ∂μ =
      ∫ ω, ⟪g ω, (n : ℝ)⁻¹ • ∑ i : Fin n, v i ω⟫ ∂μ := by
  classical
  let P : Finset (Finset (Fin n)) := (Finset.univ : Finset (Fin n)).powersetCard r
  let ind : Finset (Fin n) → Ω → ℝ := fun B ω ↦ ({B} : Set (Finset (Fin n))).indicator 1 (S ω)
  have hind_meas : ∀ B, Measurable (ind B) := fun B ↦
    (measurable_const.indicator (measurableSet_singleton B)).comp hS_meas
  have hind_int : ∀ B, Integrable (ind B) μ := fun B ↦
    (integrable_const (1 : ℝ)).mono' (hind_meas B).aestronglyMeasurable
      (Eventually.of_forall fun ω ↦ by dsimp only [ind]; by_cases h : S ω = B <;> simp [h])
  have hsplit : (fun ω ↦ ⟪g ω, (r : ℝ)⁻¹ • ∑ i ∈ S ω, v i ω⟫) =
      fun ω ↦ ∑ B ∈ P, ind B ω * ⟪g ω, (r : ℝ)⁻¹ • ∑ i ∈ B, v i ω⟫ := by
    ext ω
    rw [Finset.sum_eq_single (S ω)]
    · simp [ind]
    · intro B _ hBS; simp [ind, hBS.symm]
    · intro hmem; exact absurd (hS_card ω) hmem
  have hterm_indep : ∀ B ∈ P,
      IndepFun (ind B) (fun ω ↦ ⟪g ω, (r : ℝ)⁻¹ • ∑ i ∈ B, v i ω⟫) μ := by
    intro B _
    let φ₁ : Finset (Fin n) → ℝ := fun s ↦ ({B} : Set (Finset (Fin n))).indicator 1 s
    let φ₂ : H × (Fin n → H) → ℝ := fun p ↦ ⟪p.1, (r : ℝ)⁻¹ • ∑ i ∈ B, p.2 i⟫
    have hφ₁ : Measurable φ₁ := measurable_const.indicator (measurableSet_singleton B)
    have hφ₂ : Continuous φ₂ := by fun_prop
    exact hIndep.comp hφ₁ hφ₂.measurable
  rw [hsplit, integral_finsetSum P (f := fun B ω ↦ ind B ω * ⟪g ω, (r : ℝ)⁻¹ • ∑ i ∈ B, v i ω⟫)
      (fun B hB ↦ (hterm_indep B hB).integrable_mul (hind_int B) (hinner_int B hB))]
  have hsum_terms : ∑ B ∈ P, ∫ ω, ind B ω * ⟪g ω, (r : ℝ)⁻¹ • ∑ i ∈ B, v i ω⟫ ∂μ =
      ∑ B ∈ P, (Nat.choose n r : ℝ)⁻¹ * ∫ ω, ⟪g ω, (r : ℝ)⁻¹ • ∑ i ∈ B, v i ω⟫ ∂μ := by
    refine Finset.sum_congr rfl fun B hB ↦ ?_
    rw [(hterm_indep B hB).integral_fun_mul_eq_mul_integral
      (hind_meas B).aestronglyMeasurable (hinner_int B hB).aestronglyMeasurable]
    congr 1
    have hpre : ind B = (S ⁻¹' {B}).indicator (1 : Ω → ℝ) := by
      ext ω; by_cases h : S ω = B <;> simp [ind, h]
    rw [hpre, integral_indicator_one (hS_meas (measurableSet_singleton B))]
    exact hS_unif B hB
  rw [hsum_terms, ← Finset.mul_sum,
    ← integral_finsetSum P (f := fun B ω ↦ ⟪g ω, (r : ℝ)⁻¹ • ∑ i ∈ B, v i ω⟫)
      (fun B hB ↦ hinner_int B hB),
    ← integral_const_mul]
  congr 1
  ext ω
  have hmb := ProbabilityTheory.miniBatchAvg_powersetCard_eq (S := (Finset.univ : Finset (Fin n)))
    (v := fun i ↦ v i ω) hr1 (by simpa using hrn)
  have hcard : ∀ B ∈ (Finset.univ : Finset (Fin n)).powersetCard r,
      ProbabilityTheory.miniBatchAvg (fun i ↦ v i ω) B = (r : ℝ)⁻¹ • ∑ i ∈ B, v i ω :=
    fun B hB ↦ by rw [ProbabilityTheory.miniBatchAvg_def, (Finset.mem_powersetCard.mp hB).2]
  rw [Finset.sum_congr rfl hcard, ProbabilityTheory.miniBatchAvg_def, Finset.card_fin] at hmb
  rw [← inner_sum, ← inner_smul_right, ← hmb]

/-- Second-moment decomposition under independent uniform without-replacement client selection
`S : Ω → Finset (Fin n)` (`1 ≤ r ≤ n`, `2 ≤ n`):
`∫ ω, ‖r⁻¹ • ∑ i ∈ S ω, v i ω‖ ^ 2 ∂μ =
  (n * (r - 1)) / (r * (n - 1)) * ∫ ω, ‖n⁻¹ • ∑ i, v i ω‖ ^ 2 ∂μ +
  (n - r) / (r * (n - 1)) * (n⁻¹ * ∑ i, ∫ ω, ‖v i ω‖ ^ 2 ∂μ)`. -/
theorem integral_uniformSubset_norm_sq_eq {Ω H : Type*} {mΩ : MeasurableSpace Ω}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {n r : ℕ} (hn : 2 ≤ n) (hr1 : 1 ≤ r) (hrn : r ≤ n)
    {S : Ω → Finset (Fin n)} (hS_meas : Measurable S)
    (hS_card : ∀ ω, S ω ∈ (Finset.univ : Finset (Fin n)).powersetCard r)
    (hS_unif : ∀ B ∈ (Finset.univ : Finset (Fin n)).powersetCard r,
      μ.real {ω | S ω = B} = (Nat.choose n r : ℝ)⁻¹)
    {v : Fin n → Ω → H}
    (hIndep : IndepFun S (fun ω i ↦ v i ω) μ)
    (hv_L2 : ∀ i : Fin n, MemLp (v i) 2 μ) :
    ∫ ω, ‖(r : ℝ)⁻¹ • ∑ i ∈ S ω, v i ω‖ ^ 2 ∂μ =
      ((n : ℝ) * ((r : ℝ) - 1)) / ((r : ℝ) * ((n : ℝ) - 1)) *
          ∫ ω, ‖(n : ℝ)⁻¹ • ∑ i : Fin n, v i ω‖ ^ 2 ∂μ +
        ((n : ℝ) - (r : ℝ)) / ((r : ℝ) * ((n : ℝ) - 1)) *
          ((n : ℝ)⁻¹ * ∑ i : Fin n, ∫ ω, ‖v i ω‖ ^ 2 ∂μ) := by
  classical
  let P : Finset (Finset (Fin n)) := (Finset.univ : Finset (Fin n)).powersetCard r
  let ind : Finset (Fin n) → Ω → ℝ := fun B ω ↦ ({B} : Set (Finset (Fin n))).indicator 1 (S ω)
  have hind_meas : ∀ B, Measurable (ind B) := fun B ↦
    (measurable_const.indicator (measurableSet_singleton B)).comp hS_meas
  have hind_int : ∀ B, Integrable (ind B) μ := fun B ↦
    (integrable_const (1 : ℝ)).mono' (hind_meas B).aestronglyMeasurable
      (Eventually.of_forall fun ω ↦ by dsimp only [ind]; by_cases h : S ω = B <;> simp [h])
  have hsum_L2 : ∀ B : Finset (Fin n), MemLp (fun ω ↦ ∑ i ∈ B, v i ω) 2 μ := by
    intro B
    induction B using Finset.induction_on with
    | empty => simp
    | @insert i s hi ih =>
      simp_rw [Finset.sum_insert hi]
      exact (hv_L2 i).add ih
  have hB_L2 : ∀ B : Finset (Fin n), MemLp (fun ω ↦ (r : ℝ)⁻¹ • ∑ i ∈ B, v i ω) 2 μ :=
    fun B ↦ (hsum_L2 B).const_smul (r : ℝ)⁻¹
  have hB_sq_int : ∀ B : Finset (Fin n),
      Integrable (fun ω ↦ ‖(r : ℝ)⁻¹ • ∑ i ∈ B, v i ω‖ ^ 2) μ :=
    fun B ↦ (hB_L2 B).integrable_norm_pow (by norm_num)
  have hsplit : (fun ω ↦ ‖(r : ℝ)⁻¹ • ∑ i ∈ S ω, v i ω‖ ^ 2) =
      fun ω ↦ ∑ B ∈ P, ind B ω * ‖(r : ℝ)⁻¹ • ∑ i ∈ B, v i ω‖ ^ 2 := by
    ext ω
    rw [Finset.sum_eq_single (S ω)]
    · simp [ind]
    · intro B _ hBS; simp [ind, hBS.symm]
    · intro hmem; exact absurd (hS_card ω) hmem
  have hterm_indep : ∀ B : Finset (Fin n),
      IndepFun (ind B) (fun ω ↦ ‖(r : ℝ)⁻¹ • ∑ i ∈ B, v i ω‖ ^ 2) μ := by
    intro B
    let φ₁ : Finset (Fin n) → ℝ := fun s ↦ ({B} : Set (Finset (Fin n))).indicator 1 s
    let φ₂ : (Fin n → H) → ℝ := fun f ↦ ‖(r : ℝ)⁻¹ • ∑ i ∈ B, f i‖ ^ 2
    have hφ₁ : Measurable φ₁ := measurable_const.indicator (measurableSet_singleton B)
    have hφ₂ : Continuous φ₂ := by fun_prop
    exact hIndep.comp hφ₁ hφ₂.measurable
  rw [hsplit, integral_finsetSum P (f := fun B ω ↦ ind B ω * ‖(r : ℝ)⁻¹ • ∑ i ∈ B, v i ω‖ ^ 2)
      (fun B _ ↦ (hterm_indep B).integrable_mul (hind_int B) (hB_sq_int B))]
  have hsum_terms : ∑ B ∈ P, ∫ ω, ind B ω * ‖(r : ℝ)⁻¹ • ∑ i ∈ B, v i ω‖ ^ 2 ∂μ =
      ∑ B ∈ P, (Nat.choose n r : ℝ)⁻¹ * ∫ ω, ‖(r : ℝ)⁻¹ • ∑ i ∈ B, v i ω‖ ^ 2 ∂μ := by
    refine Finset.sum_congr rfl fun B hB ↦ ?_
    rw [(hterm_indep B).integral_fun_mul_eq_mul_integral
      (hind_meas B).aestronglyMeasurable (hB_sq_int B).aestronglyMeasurable]
    congr 1
    have hpre : ind B = (S ⁻¹' {B}).indicator (1 : Ω → ℝ) := by
      ext ω; by_cases h : S ω = B <;> simp [ind, h]
    rw [hpre, integral_indicator_one (hS_meas (measurableSet_singleton B))]
    exact hS_unif B hB
  have havg_L2 : MemLp (fun ω ↦ (n : ℝ)⁻¹ • ∑ i : Fin n, v i ω) 2 μ :=
    (hsum_L2 Finset.univ).const_smul (n : ℝ)⁻¹
  have havg_sq_int : Integrable (fun ω ↦ ‖(n : ℝ)⁻¹ • ∑ i : Fin n, v i ω‖ ^ 2) μ :=
    havg_L2.integrable_norm_pow (by norm_num)
  have hv_sq_int : ∀ i : Fin n, Integrable (fun ω ↦ ‖v i ω‖ ^ 2) μ :=
    fun i ↦ (hv_L2 i).integrable_norm_pow (by norm_num)
  have hr_pos : (0 : ℝ) < r := Nat.cast_pos.mpr hr1
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hn1_ne : (n : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have hpt_id : ∀ ω, (Nat.choose n r : ℝ)⁻¹ * ∑ B ∈ P, ‖(r : ℝ)⁻¹ • ∑ i ∈ B, v i ω‖ ^ 2 =
      ((n : ℝ) * ((r : ℝ) - 1)) / ((r : ℝ) * ((n : ℝ) - 1)) *
          ‖(n : ℝ)⁻¹ • ∑ i : Fin n, v i ω‖ ^ 2 +
        ((n : ℝ) - (r : ℝ)) / ((r : ℝ) * ((n : ℝ) - 1)) *
          ((n : ℝ)⁻¹ * ∑ i : Fin n, ‖v i ω‖ ^ 2) := by
    intro ω
    let x : Fin n → H := fun i ↦ v i ω
    let xbar : H := (n : ℝ)⁻¹ • ∑ i : Fin n, x i
    have hcard_univ : #(Finset.univ : Finset (Fin n)) = n := Finset.card_fin n
    have hxbar_mb : ProbabilityTheory.miniBatchAvg x (Finset.univ : Finset (Fin n)) = xbar := by
      rw [ProbabilityTheory.miniBatchAvg_def, hcard_univ]
    have hB_mb : ∀ B ∈ (Finset.univ : Finset (Fin n)).powersetCard r,
        ProbabilityTheory.miniBatchAvg x B = (r : ℝ)⁻¹ • ∑ i ∈ B, x i :=
      fun B hB ↦ by rw [ProbabilityTheory.miniBatchAvg_def, (Finset.mem_powersetCard.mp hB).2]
    have hunb : (Nat.choose n r : ℝ)⁻¹ • ∑ B ∈ P, ((r : ℝ)⁻¹ • ∑ i ∈ B, x i) = xbar := by
      have h := ProbabilityTheory.miniBatchAvg_powersetCard_eq (S := (Finset.univ : Finset (Fin n)))
        hr1 (by simpa [hcard_univ] using hrn) x
      rw [hcard_univ, Finset.sum_congr rfl hB_mb, hxbar_mb] at h
      exact h
    have hfpc : (Nat.choose n r : ℝ)⁻¹ *
        ∑ B ∈ P, ‖(r : ℝ)⁻¹ • ∑ i ∈ B, x i - xbar‖ ^ 2 =
        ((n : ℝ) - (r : ℝ)) / ((r : ℝ) * ((n : ℝ) - 1)) *
          ((n : ℝ)⁻¹ * ∑ i : Fin n, ‖x i - xbar‖ ^ 2) := by
      have h := ProbabilityTheory.inv_choose_mul_sum_powersetCard_norm_miniBatchAvg_sub_sq_eq
        (S := (Finset.univ : Finset (Fin n))) hr1 (by simpa [hcard_univ] using hrn)
        (by simpa [hcard_univ] using hn) x
      have hsum_mb : ∑ B ∈ (Finset.univ : Finset (Fin n)).powersetCard r,
            ‖ProbabilityTheory.miniBatchAvg x B -
              ProbabilityTheory.miniBatchAvg x (Finset.univ : Finset (Fin n))‖ ^ 2 =
          ∑ B ∈ P, ‖(r : ℝ)⁻¹ • ∑ i ∈ B, x i - xbar‖ ^ 2 :=
        Finset.sum_congr rfl fun B hB ↦ by rw [hB_mb B hB, hxbar_mb]
      rw [hcard_univ, hsum_mb, hxbar_mb, mul_comm ((n : ℝ) - 1) (r : ℝ)] at h
      exact h
    have hcardP : (P.card : ℝ) = Nat.choose n r := by
      simp [P]
    have hchoose_pos : (0 : ℝ) < Nat.choose n r :=
      Nat.cast_pos.mpr (Nat.choose_pos hrn)
    have hdecomp1 : (Nat.choose n r : ℝ)⁻¹ * ∑ B ∈ P, ‖(r : ℝ)⁻¹ • ∑ i ∈ B, x i - xbar‖ ^ 2 =
        (Nat.choose n r : ℝ)⁻¹ * ∑ B ∈ P, ‖(r : ℝ)⁻¹ • ∑ i ∈ B, x i‖ ^ 2 - ‖xbar‖ ^ 2 := by
      have hexp : ∀ B ∈ P, ‖(r : ℝ)⁻¹ • ∑ i ∈ B, x i - xbar‖ ^ 2 =
          ‖(r : ℝ)⁻¹ • ∑ i ∈ B, x i‖ ^ 2 -
            2 * ⟪(r : ℝ)⁻¹ • ∑ i ∈ B, x i, xbar⟫ + ‖xbar‖ ^ 2 := fun B _ ↦
        norm_sub_sq_real _ _
      rw [sum_congr rfl hexp, sum_add_distrib, sum_sub_distrib, sum_const, nsmul_eq_mul, hcardP,
        ← mul_sum, ← sum_inner]
      rw [mul_add, mul_sub, mul_left_comm (Nat.choose n r : ℝ)⁻¹ 2,
        ← smul_eq_mul (Nat.choose n r : ℝ)⁻¹, ← real_inner_smul_left, hunb,
        real_inner_self_eq_norm_sq, ← mul_assoc (Nat.choose n r : ℝ)⁻¹,
        inv_mul_cancel₀ hchoose_pos.ne', one_mul]
      ring
    have hdecomp2 : (n : ℝ)⁻¹ * ∑ i : Fin n, ‖x i - xbar‖ ^ 2 =
        (n : ℝ)⁻¹ * ∑ i : Fin n, ‖x i‖ ^ 2 - ‖xbar‖ ^ 2 := by
      have hexp : ∀ i : Fin n, ‖x i - xbar‖ ^ 2 =
          ‖x i‖ ^ 2 - 2 * ⟪x i, xbar⟫ + ‖xbar‖ ^ 2 := fun i ↦ norm_sub_sq_real _ _
      rw [sum_congr rfl (fun i _ ↦ hexp i), sum_add_distrib, sum_sub_distrib, sum_const,
        card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_sum, ← sum_inner]
      rw [mul_add, mul_sub, mul_left_comm (n : ℝ)⁻¹ 2, ← smul_eq_mul (n : ℝ)⁻¹,
        ← real_inner_smul_left]
      change (n : ℝ)⁻¹ * ∑ i : Fin n, ‖x i‖ ^ 2 - 2 * ⟪xbar, xbar⟫ +
          (n : ℝ)⁻¹ * ((n : ℝ) * ‖xbar‖ ^ 2) =
        (n : ℝ)⁻¹ * ∑ i : Fin n, ‖x i‖ ^ 2 - ‖xbar‖ ^ 2
      rw [real_inner_self_eq_norm_sq, ← mul_assoc, inv_mul_cancel₀ hn_pos.ne', one_mul]
      ring
    have hcomb : (Nat.choose n r : ℝ)⁻¹ * ∑ B ∈ P, ‖(r : ℝ)⁻¹ • ∑ i ∈ B, x i‖ ^ 2 =
        (1 - ((n : ℝ) - (r : ℝ)) / ((r : ℝ) * ((n : ℝ) - 1))) * ‖xbar‖ ^ 2 +
          ((n : ℝ) - (r : ℝ)) / ((r : ℝ) * ((n : ℝ) - 1)) *
            ((n : ℝ)⁻¹ * ∑ i : Fin n, ‖x i‖ ^ 2) := by
      rw [hdecomp1, hdecomp2] at hfpc
      linarith
    have hcoeff : 1 - ((n : ℝ) - (r : ℝ)) / ((r : ℝ) * ((n : ℝ) - 1)) =
        ((n : ℝ) * ((r : ℝ) - 1)) / ((r : ℝ) * ((n : ℝ) - 1)) := by
      field_simp [hr_pos.ne', hn1_ne]
      ring
    rwa [hcoeff] at hcomb
  rw [hsum_terms, ← Finset.mul_sum,
    ← integral_finsetSum P (f := fun B ω ↦ ‖(r : ℝ)⁻¹ • ∑ i ∈ B, v i ω‖ ^ 2)
      (fun B _ ↦ hB_sq_int B),
    ← integral_const_mul]
  simp_rw [hpt_id]
  have hint_right : Integrable (fun ω ↦
      ((n : ℝ) - (r : ℝ)) / ((r : ℝ) * ((n : ℝ) - 1)) *
        ((n : ℝ)⁻¹ * ∑ i : Fin n, ‖v i ω‖ ^ 2)) μ :=
    ((integrable_finsetSum Finset.univ (f := fun i ω ↦ ‖v i ω‖ ^ 2)
      fun i _ ↦ hv_sq_int i).const_mul _).const_mul _
  rw [integral_add (havg_sq_int.const_mul _) hint_right,
    integral_const_mul, integral_const_mul, integral_const_mul,
    integral_finsetSum Finset.univ (f := fun i ω ↦ ‖v i ω‖ ^ 2) fun i _ ↦ hv_sq_int i]

/-- Automatic `L²(μ)` membership for `ω ↦ ψ (X ω) (Y ω)` when `X ⟂ᵢ[μ] Y` and `ψ x` satisfies a
quadratic second-moment bound `∫ y, ‖ψ x y‖ ^ 2 ∂(μ.map Y) ≤ A + B * ‖g x‖ ^ 2` with
`MemLp (fun ω ↦ g (X ω)) 2 μ`. -/
theorem memLp_two_comp_indepFun_of_quad {Ω α β H G : Type*}
    {mΩ : MeasurableSpace Ω} {mα : MeasurableSpace α} {mβ : MeasurableSpace β}
    [NormedAddCommGroup H]
    [NormedAddCommGroup G]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : Ω → α} {Y : Ω → β} (hXY : IndepFun X Y μ)
    (hX : Measurable X) (hY : Measurable Y)
    {ψ : α → β → H} (hψ : StronglyMeasurable (Function.uncurry ψ))
    (hψ_L2 : ∀ x, MemLp (ψ x) 2 (μ.map Y))
    {g : α → G} (hg : StronglyMeasurable g) (hg_L2 : MemLp (fun ω ↦ g (X ω)) 2 μ)
    {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hbd : ∀ x, ∫ y, ‖ψ x y‖ ^ 2 ∂(μ.map Y) ≤ A + B * ‖g x‖ ^ 2) :
    MemLp (fun ω ↦ ψ (X ω) (Y ω)) 2 μ := by
  have hmeas : AEStronglyMeasurable (fun ω ↦ ψ (X ω) (Y ω)) μ :=
    (hψ.comp_measurable (hX.prodMk hY)).aestronglyMeasurable
  have hlt : eLpNorm (fun ω ↦ ψ (X ω) (Y ω)) 2 μ < ⊤ := by
    rw [eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top (by norm_num) (by norm_num) hmeas]
    simp only [ENNReal.toReal_ofNat]
    have hmap : μ.map (fun ω ↦ (X ω, Y ω)) = (μ.map X).prod (μ.map Y) :=
      hXY.map_prod_eq_prod_map_map hX.aemeasurable hY.aemeasurable
    have hmeas_enorm : Measurable (fun p : α × β ↦ ‖Function.uncurry ψ p‖ₑ ^ (2 : ℝ)) :=
      hψ.eNorm.pow_const (2 : ℝ)
    have hg_enorm_meas : Measurable (fun x : α ↦ ‖g x‖ₑ ^ (2 : ℝ)) :=
      hg.eNorm.pow_const (2 : ℝ)
    have hlint_eq : ∫⁻ ω, ‖ψ (X ω) (Y ω)‖ₑ ^ (2 : ℝ) ∂μ =
        ∫⁻ x, ∫⁻ y, ‖ψ x y‖ₑ ^ (2 : ℝ) ∂(μ.map Y) ∂(μ.map X) := by
      calc ∫⁻ ω, ‖ψ (X ω) (Y ω)‖ₑ ^ (2 : ℝ) ∂μ
          = ∫⁻ p, ‖Function.uncurry ψ p‖ₑ ^ (2 : ℝ) ∂(μ.map (fun ω ↦ (X ω, Y ω))) :=
            (lintegral_map hmeas_enorm (hX.prodMk hY)).symm
        _ = ∫⁻ p, ‖Function.uncurry ψ p‖ₑ ^ (2 : ℝ) ∂((μ.map X).prod (μ.map Y)) := by rw [hmap]
        _ = ∫⁻ x, ∫⁻ y, ‖ψ x y‖ₑ ^ (2 : ℝ) ∂(μ.map Y) ∂(μ.map X) :=
            lintegral_prod _ hmeas_enorm.aemeasurable
    have hinner_le : ∀ x,
        ∫⁻ y, ‖ψ x y‖ₑ ^ (2 : ℝ) ∂(μ.map Y) ≤
          ENNReal.ofReal A + ENNReal.ofReal B * ‖g x‖ₑ ^ (2 : ℝ) := by
      intro x
      have hint_sq : Integrable (fun y ↦ ‖ψ x y‖ ^ 2) (μ.map Y) :=
        (hψ_L2 x).integrable_norm_pow (by norm_num)
      have hae_eq : (fun y ↦ ‖ψ x y‖ₑ ^ (2 : ℝ)) = fun y ↦ ENNReal.ofReal (‖ψ x y‖ ^ 2) := by
        ext y
        norm_num
      have h1 : ∫⁻ y, ‖ψ x y‖ₑ ^ (2 : ℝ) ∂(μ.map Y) ≤
          ENNReal.ofReal (A + B * ‖g x‖ ^ 2) := by
        rw [hae_eq, ← ofReal_integral_eq_lintegral_ofReal hint_sq
          (Eventually.of_forall fun _ ↦ sq_nonneg _)]
        exact ENNReal.ofReal_le_ofReal (hbd x)
      have h2 : ENNReal.ofReal (A + B * ‖g x‖ ^ 2) =
          ENNReal.ofReal A + ENNReal.ofReal B * ‖g x‖ₑ ^ (2 : ℝ) := by
        rw [ENNReal.ofReal_add hA (mul_nonneg hB (sq_nonneg _)),
          ENNReal.ofReal_mul hB, ← ofReal_norm]
        norm_num
      exact h1.trans_eq h2
    have hg_lint_eq : ∫⁻ x, ‖g x‖ₑ ^ (2 : ℝ) ∂(μ.map X) =
        ∫⁻ ω, ‖g (X ω)‖ₑ ^ (2 : ℝ) ∂μ :=
      lintegral_map hg_enorm_meas hX
    have hg_lt : ∫⁻ ω, ‖g (X ω)‖ₑ ^ (2 : ℝ) ∂μ < ⊤ := by
      have h := hg_L2.eLpNorm_lt_top
      rw [eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top (by norm_num) (by norm_num)
        hg_L2.aestronglyMeasurable] at h
      simpa using h
    have houter_le : ∫⁻ ω, ‖ψ (X ω) (Y ω)‖ₑ ^ (2 : ℝ) ∂μ ≤
        ENNReal.ofReal A + ENNReal.ofReal B * ∫⁻ ω, ‖g (X ω)‖ₑ ^ (2 : ℝ) ∂μ := by
      rw [hlint_eq]
      calc ∫⁻ x, ∫⁻ y, ‖ψ x y‖ₑ ^ (2 : ℝ) ∂(μ.map Y) ∂(μ.map X)
          ≤ ∫⁻ x, (ENNReal.ofReal A + ENNReal.ofReal B * ‖g x‖ₑ ^ (2 : ℝ)) ∂(μ.map X) :=
            lintegral_mono hinner_le
        _ = ∫⁻ _x, ENNReal.ofReal A ∂(μ.map X) +
              ∫⁻ x, ENNReal.ofReal B * ‖g x‖ₑ ^ (2 : ℝ) ∂(μ.map X) :=
            lintegral_add_left measurable_const _
        _ = ENNReal.ofReal A + ENNReal.ofReal B * ∫⁻ x, ‖g x‖ₑ ^ (2 : ℝ) ∂(μ.map X) := by
            rw [lintegral_const, Measure.map_apply hX MeasurableSet.univ, Set.preimage_univ,
              measure_univ, mul_one, lintegral_const_mul _ hg_enorm_meas]
        _ = ENNReal.ofReal A + ENNReal.ofReal B * ∫⁻ ω, ‖g (X ω)‖ₑ ^ (2 : ℝ) ∂μ := by
            rw [hg_lint_eq]
    have hrhs_lt : ENNReal.ofReal A + ENNReal.ofReal B * ∫⁻ ω, ‖g (X ω)‖ₑ ^ (2 : ℝ) ∂μ < ⊤ :=
      ENNReal.add_lt_top.mpr ⟨ENNReal.ofReal_lt_top,
        ENNReal.mul_lt_top ENNReal.ofReal_lt_top hg_lt⟩
    simpa using lt_of_le_of_lt houter_le hrhs_lt
  exact hlt

/-- Second-moment upper bound for `ω ↦ ψ (X ω) (Y ω)` when `X ⟂ᵢ[μ] Y` and
`∀ x, ∫ y, ‖ψ x y‖ ^ 2 ∂(μ.map Y) ≤ A + B * ‖g x‖ ^ 2` with `MemLp (fun ω ↦ g (X ω)) 2 μ`. -/
theorem integral_norm_sq_comp_indepFun_le_of_quad {Ω α β H G : Type*}
    {mΩ : MeasurableSpace Ω} {mα : MeasurableSpace α} {mβ : MeasurableSpace β}
    [NormedAddCommGroup H]
    [NormedAddCommGroup G]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : Ω → α} {Y : Ω → β} (hXY : IndepFun X Y μ)
    (hX : Measurable X) (hY : Measurable Y)
    {ψ : α → β → H} (hψ : StronglyMeasurable (Function.uncurry ψ))
    (hψ_L2 : ∀ x, MemLp (ψ x) 2 (μ.map Y))
    {g : α → G} (hg : StronglyMeasurable g) (hg_L2 : MemLp (fun ω ↦ g (X ω)) 2 μ)
    {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hbd : ∀ x, ∫ y, ‖ψ x y‖ ^ 2 ∂(μ.map Y) ≤ A + B * ‖g x‖ ^ 2) :
    ∫ ω, ‖ψ (X ω) (Y ω)‖ ^ 2 ∂μ ≤ A + B * ∫ ω, ‖g (X ω)‖ ^ 2 ∂μ := by
  have hL2 := memLp_two_comp_indepFun_of_quad hXY hX hY hψ hψ_L2 hg hg_L2 hA hB hbd
  have hint : Integrable (fun ω ↦ ‖ψ (X ω) (Y ω)‖ ^ 2) μ :=
    hL2.integrable_norm_pow (by norm_num)
  have hsm : StronglyMeasurable (Function.uncurry fun x y ↦ ‖ψ x y‖ ^ 2) :=
    hψ.norm.pow 2
  have hg_sq_map : Integrable (fun x ↦ ‖g x‖ ^ 2) (μ.map X) :=
    (integrable_map_measure (hg.norm.pow 2).aestronglyMeasurable hX.aemeasurable).mpr
      (hg_L2.integrable_norm_pow (by norm_num))
  rw [integral_comp_indepFun hXY hX hY hsm hint]
  calc ∫ x, ∫ y, ‖ψ x y‖ ^ 2 ∂(μ.map Y) ∂(μ.map X)
      ≤ ∫ x, (A + B * ‖g x‖ ^ 2) ∂(μ.map X) := by
        refine integral_mono_of_nonneg (Eventually.of_forall fun _ ↦
          integral_nonneg fun _ ↦ sq_nonneg _)
          ((integrable_const A).add (hg_sq_map.const_mul B)) (Eventually.of_forall hbd)
    _ = A + B * ∫ x, ‖g x‖ ^ 2 ∂(μ.map X) := by
        rw [integral_add (integrable_const A) (hg_sq_map.const_mul B),
          integral_const, probReal_univ, one_smul, integral_const_mul]
    _ = A + B * ∫ ω, ‖g (X ω)‖ ^ 2 ∂μ := by
        congr 2
        exact integral_map hX.aemeasurable (hg.norm.pow 2).aestronglyMeasurable

/-- Orthogonality of two independent `L²(μ)` random vectors `X` and `Y` when `Y` has mean zero:
`∫ ω, ⟪X ω, Y ω⟫ ∂μ = 0`. -/
theorem integral_inner_eq_zero_of_indepFun {Ω H : Type*} {mΩ : MeasurableSpace Ω}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X Y : Ω → H} (hXY : IndepFun X Y μ)
    (hX_meas : Measurable X) (hY_meas : Measurable Y)
    (hX_L2 : MemLp X 2 μ) (hY_L2 : MemLp Y 2 μ)
    (hY_mean : ∫ ω, Y ω ∂μ = 0) :
    ∫ ω, ⟪X ω, Y ω⟫ ∂μ = 0 := by
  have hint : Integrable (fun ω ↦ ⟪X ω, Y ω⟫) μ :=
    memLp_one_iff_integrable.mp ((innerSL ℝ).memLp_of_bilin 1 hX_L2 hY_L2)
  have hcont : Continuous (fun p : H × H ↦ ⟪p.1, p.2⟫) := by fun_prop
  rw [integral_comp_indepFun hXY hX_meas hY_meas hcont.stronglyMeasurable hint]
  have hY_map_int : Integrable (fun y : H ↦ y) (μ.map Y) :=
    (integrable_map_measure aestronglyMeasurable_id hY_meas.aemeasurable).mpr
      (hY_L2.integrable one_le_two)
  have hY_map_mean : ∫ y : H, y ∂(μ.map Y) = 0 :=
    (integral_map hY_meas.aemeasurable aestronglyMeasurable_id).trans hY_mean
  have hzero : ∀ x : H, ∫ y : H, ⟪x, y⟫ ∂(μ.map Y) = 0 := by
    intro x
    have hcomm := (innerSL ℝ x).integral_comp_comm hY_map_int
    change ∫ y : H, ⟪x, y⟫ ∂(μ.map Y) = ⟪x, ∫ y : H, y ∂(μ.map Y)⟫ at hcomm
    rw [hcomm, hY_map_mean, inner_zero_right]
  simp [hzero]

/-- Variance identity for the empirical mean of `n` pairwise independent, mean-zero `L²(μ)` random
vectors: `∫ ω, ‖n⁻¹ • ∑ i : Fin n, v i ω‖ ^ 2 ∂μ = n⁻¹ ^ 2 * ∑ i : Fin n, ∫ ω, ‖v i ω‖ ^ 2 ∂μ`. -/
theorem integral_avg_norm_sq_eq_of_pairwise_indepFun {Ω H : Type*} {mΩ : MeasurableSpace Ω}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {n : ℕ} {v : Fin n → Ω → H}
    (hv_meas : ∀ i, Measurable (v i)) (hv_L2 : ∀ i, MemLp (v i) 2 μ)
    (hv_mean : ∀ i, ∫ ω, v i ω ∂μ = 0)
    (hv_indep : ∀ {i j : Fin n}, i ≠ j → IndepFun (v i) (v j) μ) :
    ∫ ω, ‖(n : ℝ)⁻¹ • ∑ i : Fin n, v i ω‖ ^ 2 ∂μ =
      (n : ℝ)⁻¹ ^ 2 * ∑ i : Fin n, ∫ ω, ‖v i ω‖ ^ 2 ∂μ := by
  have hint_ij : ∀ i j : Fin n, Integrable (fun ω ↦ ⟪v i ω, v j ω⟫) μ := fun i j ↦
    memLp_one_iff_integrable.mp ((innerSL ℝ).memLp_of_bilin 1 (hv_L2 i) (hv_L2 j))
  have hpt : (fun ω ↦ ‖(n : ℝ)⁻¹ • ∑ i : Fin n, v i ω‖ ^ 2) =
      fun ω ↦ (n : ℝ)⁻¹ ^ 2 * ∑ i : Fin n, ∑ j : Fin n, ⟪v i ω, v j ω⟫ := by
    ext ω
    rw [norm_smul, Real.norm_of_nonneg (by positivity), mul_pow,
      ← real_inner_self_eq_norm_sq (∑ i : Fin n, v i ω), sum_inner]
    simp_rw [inner_sum]
  rw [hpt, integral_const_mul, integral_finsetSum Finset.univ
    (f := fun i ω ↦ ∑ j : Fin n, ⟪v i ω, v j ω⟫)
    (fun i _ ↦ integrable_finsetSum Finset.univ (fun j _ ↦ hint_ij i j))]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [integral_finsetSum Finset.univ (f := fun j ω ↦ ⟪v i ω, v j ω⟫) (fun j _ ↦ hint_ij i j),
    Finset.sum_eq_single i]
  · simp_rw [real_inner_self_eq_norm_sq]
  · intro j _ hji
    exact integral_inner_eq_zero_of_indepFun (hv_indep hji.symm)
      (hv_meas i) (hv_meas j) (hv_L2 i) (hv_L2 j) (hv_mean j)
  · intro hi; exact absurd (Finset.mem_univ i) hi

/-- Centered second-moment identity for `n` pairwise independent, mean-zero `L²(μ)` random vectors:
`n⁻¹ * ∑ i : Fin n, ∫ ω, ‖v i ω - n⁻¹ • ∑ j : Fin n, v j ω‖ ^ 2 ∂μ =
  (1 - n⁻¹) * (n⁻¹ * ∑ i : Fin n, ∫ ω, ‖v i ω‖ ^ 2 ∂μ)`. -/
theorem integral_sub_avg_norm_sq_eq_of_pairwise_indepFun {Ω H : Type*} {mΩ : MeasurableSpace Ω}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {n : ℕ} (hn : 1 ≤ n) {v : Fin n → Ω → H}
    (hv_meas : ∀ i, Measurable (v i)) (hv_L2 : ∀ i, MemLp (v i) 2 μ)
    (hv_mean : ∀ i, ∫ ω, v i ω ∂μ = 0)
    (hv_indep : ∀ {i j : Fin n}, i ≠ j → IndepFun (v i) (v j) μ) :
    (n : ℝ)⁻¹ * ∑ i : Fin n, ∫ ω, ‖v i ω - (n : ℝ)⁻¹ • ∑ j : Fin n, v j ω‖ ^ 2 ∂μ =
      (1 - (n : ℝ)⁻¹) * ((n : ℝ)⁻¹ * ∑ i : Fin n, ∫ ω, ‖v i ω‖ ^ 2 ∂μ) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have havg_L2 : MemLp (fun ω ↦ (n : ℝ)⁻¹ • ∑ j : Fin n, v j ω) 2 μ := by
    have hsum_L2 : ∀ s : Finset (Fin n), MemLp (fun ω ↦ ∑ j ∈ s, v j ω) 2 μ := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | @insert a s ha ih =>
        simp_rw [Finset.sum_insert ha]
        exact (hv_L2 a).add ih
    exact (hsum_L2 Finset.univ).const_smul (n : ℝ)⁻¹
  have hv_sq_int : ∀ i : Fin n, Integrable (fun ω ↦ ‖v i ω‖ ^ 2) μ :=
    fun i ↦ (hv_L2 i).integrable_norm_pow (by norm_num)
  have havg_sq_int : Integrable (fun ω ↦ ‖(n : ℝ)⁻¹ • ∑ j : Fin n, v j ω‖ ^ 2) μ :=
    havg_L2.integrable_norm_pow (by norm_num)
  have hsub_sq_int : ∀ i : Fin n,
      Integrable (fun ω ↦ ‖v i ω - (n : ℝ)⁻¹ • ∑ j : Fin n, v j ω‖ ^ 2) μ :=
    fun i ↦ ((hv_L2 i).sub havg_L2).integrable_norm_pow (by norm_num)
  have hpt : ∀ ω, (n : ℝ)⁻¹ * ∑ i : Fin n, ‖v i ω - (n : ℝ)⁻¹ • ∑ j : Fin n, v j ω‖ ^ 2 =
      (n : ℝ)⁻¹ * ∑ i : Fin n, ‖v i ω‖ ^ 2 - ‖(n : ℝ)⁻¹ • ∑ j : Fin n, v j ω‖ ^ 2 := by
    intro ω
    let x : Fin n → H := fun i ↦ v i ω
    let xbar : H := (n : ℝ)⁻¹ • ∑ j : Fin n, x j
    have hexp : ∀ i : Fin n, ‖x i - xbar‖ ^ 2 = ‖x i‖ ^ 2 - 2 * ⟪x i, xbar⟫ + ‖xbar‖ ^ 2 :=
      fun i ↦ norm_sub_sq_real _ _
    rw [sum_congr rfl (fun i _ ↦ hexp i), sum_add_distrib, sum_sub_distrib, sum_const,
      card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_sum, ← sum_inner]
    rw [mul_add, mul_sub, mul_left_comm (n : ℝ)⁻¹ 2, ← smul_eq_mul (n : ℝ)⁻¹,
      ← real_inner_smul_left]
    change (n : ℝ)⁻¹ * ∑ i : Fin n, ‖x i‖ ^ 2 - 2 * ⟪xbar, xbar⟫ +
        (n : ℝ)⁻¹ * ((n : ℝ) * ‖xbar‖ ^ 2) =
      (n : ℝ)⁻¹ * ∑ i : Fin n, ‖x i‖ ^ 2 - ‖xbar‖ ^ 2
    rw [real_inner_self_eq_norm_sq, ← mul_assoc, inv_mul_cancel₀ hn_pos.ne', one_mul]
    ring
  have hsum_eq : (n : ℝ)⁻¹ * ∑ i : Fin n,
        ∫ ω, ‖v i ω - (n : ℝ)⁻¹ • ∑ j : Fin n, v j ω‖ ^ 2 ∂μ =
      ∫ ω, (n : ℝ)⁻¹ * ∑ i : Fin n, ‖v i ω - (n : ℝ)⁻¹ • ∑ j : Fin n, v j ω‖ ^ 2 ∂μ := by
    rw [← integral_finsetSum Finset.univ
      (f := fun i ω ↦ ‖v i ω - (n : ℝ)⁻¹ • ∑ j : Fin n, v j ω‖ ^ 2)
      (fun i _ ↦ hsub_sq_int i),
      ← integral_const_mul]
  rw [hsum_eq]
  simp_rw [hpt]
  have hint_left : Integrable (fun ω ↦ (n : ℝ)⁻¹ * ∑ i : Fin n, ‖v i ω‖ ^ 2) μ :=
    (integrable_finsetSum Finset.univ (f := fun i ω ↦ ‖v i ω‖ ^ 2)
      (fun i _ ↦ hv_sq_int i)).const_mul _
  rw [integral_sub hint_left havg_sq_int, integral_const_mul,
    integral_finsetSum Finset.univ (f := fun i ω ↦ ‖v i ω‖ ^ 2) (fun i _ ↦ hv_sq_int i),
    integral_avg_norm_sq_eq_of_pairwise_indepFun hv_meas hv_L2 hv_mean hv_indep]
  ring

end Papers.arxiv_2307_07406

end
