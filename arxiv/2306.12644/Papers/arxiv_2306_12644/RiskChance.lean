module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yifu Ding, Benjamin Hobbs, "Joint
   Chance-constrained Game for Coordinating Renewable Microgrids with Service Delivery Risk: A
   Bayesian Optimization Approach", arXiv:2306.12644, https://arxiv.org/abs/2306.12644. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2306_12644.Defs
public import PaperLib.Optimization.DistributionallyRobust.WassersteinTailRisk

import PaperLib.Optimization.Stochastic.MomentChance.Bonferroni
import PaperLib.Optimization.WassersteinDRO.Duality

/-!
# Ambiguity Set, Chance Constraints, CVaR Reformulation, and Linear DRO Penalty

Formalizes the distributionally robust risk and chance-constraint theory of `arXiv:2306.12644`
under standard Lean axioms:

1. **Empirical 1-Wasserstein ambiguity ball**: probability measure property, membership of the
   empirical measure, nonemptiness, and singleton collapse at zero Wasserstein radius.
2. **Joint versus individual chance constraints and Bonferroni allocation**: implication from joint
   to individual reserve contract compliance, budget monotonicity, general and uniform Bonferroni
   sufficiency for joint compliance, and exploration interval bounds.
3. **Nemirovski–Shapiro CVaR approximation and dual-norm equivalence**: exact equivalence between
   the repaired `ℓ∞` dual-norm CVaR constraints and distributionally robust CVaR feasibility over
   the empirical 1-Wasserstein ball, and conservative implication to individual and joint reserve
   chance constraints.
4. **Linear 1-Wasserstein DRO penalty duality**: exact closed-form worst-case load-shedding
   penalty via strong Wasserstein duality and attainment of the linear-DRO lower-level objective.

## Main declarations

- **Ambiguity set**: `isProbabilityMeasure_of_mem_ambiguitySet`,
  `ambiguitySet_forall_isProbabilityMeasure`, `empiricalMeasure_mem_ambiguitySet`,
  `ambiguitySet_nonempty`, `ambiguitySet_zero_eq_singleton`.
- **Bonferroni & chance constraints**: `isDRCCCompliant_of_isDRJCCCompliant`,
  `isDRCCCompliant_mono_eps`, `isDRJCCCompliant_of_bonferroni`,
  `isDRJCCCompliant_of_uniform_bonferroni`, `epsInd_uniform_mem_epsIndRange`,
  `epsJot_mem_epsIndRange`, `epsInd_uniform_mem_Ioo`.
- **CVaR & dual-norm equivalence**: `isDRCVaR_iff_isCVaRRepaired`,
  `isCVaRRepaired_iff_forall_isDRCVaRFeasible`, `isDRCCCompliant_of_isCVaRRepaired`,
  `isDRJCCCompliant_of_isCVaRRepaired_bonferroni`, `isDRJCCCompliant_of_isCVaRRepaired_uniform`,
  `convex_setOf_exists_isCVaRRepaired`, `isClosed_setOf_exists_isCVaRRepaired`.
- **Linear DRO duality**: `mgDROPenalty_eq_lin_dual`, `mgDROPenalty_eq_voll_mul_lin_dual`,
  `mgLinearDROObj_eq_mgObjComponents`, `isLeast_mgLinearDROObj_norm`, `isLeast_mgLinearDROObj`.

## Source correspondence

Corresponds to `root.tex` Section III (`Model formulation`):
- Subsection `A` (`ambiguity set_2`): empirical 1-Wasserstein ball properties.
- Subsection `B` (`DRJCC`, `DRCC`, `range`, Remark 1, and
  `convex_constraint_1`–`convex_constraint_4` in repaired dual-norm form): Bonferroni
  decomposition and CVaR-to-DRCC theory.
- Subsection `C` (`objective2`, `lower_0`–`lower_4` in repaired linear-DRO form): exact linear
  1-Wasserstein expectation penalty duality.
-/

public section

namespace Papers.arxiv_2306_12644

open MeasureTheory Set
open scoped BigOperators ENNReal NNReal

/-! ### 1. Ambiguity ball structural properties -/

section AmbiguitySet

/-- Every measure in `ambiguitySet M` is a probability measure. -/
theorem isProbabilityMeasure_of_mem_ambiguitySet {M : MarketSpec}
    {P : Measure (PiLp 1 (fun _ : Fin M.nT ↦ ℝ))} (hP : P ∈ ambiguitySet M) :
    IsProbabilityMeasure P := by
  rw [mem_ambiguitySet_iff, ChanceConstrained.mem_empiricalWassersteinBall_iff] at hP
  exact hP.1

/-- Every measure in `ambiguitySet M` is a probability measure (family form). -/
theorem ambiguitySet_forall_isProbabilityMeasure (M : MarketSpec) :
    ∀ P ∈ ambiguitySet M, IsProbabilityMeasure P :=
  fun _ hP ↦ isProbabilityMeasure_of_mem_ambiguitySet (M := M) hP

/-- When `0 < M.nS`, the empirical measure of `M.samples` belongs to `ambiguitySet M`. -/
theorem empiricalMeasure_mem_ambiguitySet {M : MarketSpec} (hS : 0 < M.nS) :
    (TauCeti.Probability.empiricalFiniteMeasure M.samples :
        Measure (PiLp 1 (fun _ : Fin M.nT ↦ ℝ))) ∈ ambiguitySet M := by
  rw [mem_ambiguitySet_iff]
  exact ChanceConstrained.empiricalMeasure_mem_empiricalWassersteinBall
    1 Set.univ M.samples M.nu hS (fun _ ↦ Set.mem_univ _)

/-- When `0 < M.nS`, `ambiguitySet M` is nonempty. -/
theorem ambiguitySet_nonempty {M : MarketSpec} (hS : 0 < M.nS) :
    (ambiguitySet M).Nonempty :=
  ⟨_, empiricalMeasure_mem_ambiguitySet hS⟩

/-- When `0 < M.nS` and `M.nu = 0`, `ambiguitySet M` collapses to the singleton containing the
empirical measure of `M.samples`. -/
theorem ambiguitySet_zero_eq_singleton {M : MarketSpec} (hS : 0 < M.nS) (hnu : M.nu = 0) :
    ambiguitySet M =
      {(TauCeti.Probability.empiricalFiniteMeasure M.samples :
        Measure (PiLp 1 (fun _ : Fin M.nT ↦ ℝ)))} := by
  rw [ambiguitySet_def, hnu]
  exact ChanceConstrained.empiricalWassersteinBall_zero_eq_singleton
    1 Set.univ M.samples one_ne_zero hS (fun _ ↦ Set.mem_univ _)

end AmbiguitySet

/-! ### 2. Joint vs individual chance constraints and Bonferroni decomposition -/

section Bonferroni

private lemma continuous_underDeliveredReserve (M : MarketSpec) (Rup_i : Fin M.nT → ℝ) :
    Continuous (underDeliveredReserve M Rup_i) := by
  have hfun : underDeliveredReserve M Rup_i =
      fun ζ : PiLp 1 (fun _ : Fin M.nT ↦ ℝ) ↦ ∑ t : Fin M.nT, M.dt * ζ t * Rup_i t :=
    funext (underDeliveredReserve_apply M Rup_i)
  rw [hfun]
  refine continuous_finsetSum _ fun t _ ↦ ?_
  exact (continuous_const.mul (PiLp.continuous_apply 1 (fun _ : Fin M.nT ↦ ℝ) t)).mul
    continuous_const

private lemma measurableSet_underDeliveredReserve_le (M : MarketSpec) (Rup_i : Fin M.nT → ℝ) :
    MeasurableSet {ζ | underDeliveredReserve M Rup_i ζ ≤ M.rFupMax} :=
  measurableSet_le (continuous_underDeliveredReserve M Rup_i).measurable measurable_const

private lemma measurableSet_contractViolationFun_le (M : MarketSpec)
    (Rup : Fin M.nMG → Fin M.nT → ℝ) (i : Fin M.nMG) :
    MeasurableSet {ζ | contractViolationFun M i Rup ζ ≤ 0} := by
  have heq : {ζ | contractViolationFun M i Rup ζ ≤ 0} =
      {ζ | underDeliveredReserve M (Rup i) ζ ≤ M.rFupMax} := by
    ext ζ
    simp only [Set.mem_ofPred_eq, contractViolationFun_apply, sub_nonpos]
  rw [heq]
  exact measurableSet_underDeliveredReserve_le M (Rup i)

/-- Joint DRJCC compliance implies individual DRCC compliance for every microgrid at risk budget
`M.epsJot`. -/
theorem isDRCCCompliant_of_isDRJCCCompliant {M : MarketSpec} {Rup : Fin M.nMG → Fin M.nT → ℝ}
    (h : IsDRJCCCompliant M Rup) :
    ∀ i : Fin M.nMG, IsDRCCCompliant M i (Rup i) M.epsJot := by
  rw [isDRJCCCompliant_def] at h
  have hfin : ∀ P ∈ ambiguitySet M, IsFiniteMeasure P := fun P hP ↦ by
    have hP_prob : IsProbabilityMeasure P := isProbabilityMeasure_of_mem_ambiguitySet hP
    exact inferInstance
  have hicc := PaperLib.ChanceConstrained.IsDRJCCFeasible.forall_icc h hfin
  intro i
  rw [isDRCCCompliant_iff]
  intro P hP
  simpa only [contractViolationFun_apply, sub_nonpos] using hicc i P hP

/-- Monotonicity of individual DRCC compliance with respect to the violation budget `eps`. -/
theorem isDRCCCompliant_mono_eps {M : MarketSpec} {i : Fin M.nMG} {Rup_i : Fin M.nT → ℝ}
    {eps₁ eps₂ : ℝ} (h : IsDRCCCompliant M i Rup_i eps₁) (heps : eps₁ ≤ eps₂) :
    IsDRCCCompliant M i Rup_i eps₂ := by
  rw [isDRCCCompliant_def] at h ⊢
  exact ChanceConstrained.IsDRJCCFeasible.mono_eps h heps

/-- **Bonferroni sufficiency**: individual DRCC compliance with budgets `epsInd` satisfying
`∑ i, epsInd i ≤ M.epsJot` implies joint DRJCC compliance at budget `M.epsJot`. -/
theorem isDRJCCCompliant_of_bonferroni {M : MarketSpec} {Rup : Fin M.nMG → Fin M.nT → ℝ}
    {epsInd : Fin M.nMG → ℝ} (hsum : ∑ i : Fin M.nMG, epsInd i ≤ M.epsJot)
    (hicc : ∀ i : Fin M.nMG, IsDRCCCompliant M i (Rup i) (epsInd i)) :
    IsDRJCCCompliant M Rup := by
  rw [isDRJCCCompliant_def]
  refine PaperLib.ChanceConstrained.isDRJCCFeasible_of_bonferroni
    (ambiguitySet_forall_isProbabilityMeasure M)
    (measurableSet_contractViolationFun_le M Rup) hsum ?_
  intro i P hP
  have hicc_i := (isDRCCCompliant_iff M i (Rup i) (epsInd i)).mp (hicc i) P hP
  simpa only [contractViolationFun_apply, sub_nonpos] using hicc_i

/-- **Uniform Bonferroni sufficiency**: when `0 < M.nMG`, individual DRCC compliance at the
uniform budget `M.epsJot / M.nMG` implies joint DRJCC compliance at budget `M.epsJot`. -/
theorem isDRJCCCompliant_of_uniform_bonferroni {M : MarketSpec} (hMG : 0 < M.nMG)
    {Rup : Fin M.nMG → Fin M.nT → ℝ}
    (hicc : ∀ i : Fin M.nMG, IsDRCCCompliant M i (Rup i) (M.epsJot / (M.nMG : ℝ))) :
    IsDRJCCCompliant M Rup := by
  rw [isDRJCCCompliant_def]
  refine PaperLib.ChanceConstrained.isDRJCCFeasible_of_uniform_bonferroni hMG.ne'
    (ambiguitySet_forall_isProbabilityMeasure M)
    (measurableSet_contractViolationFun_le M Rup) ?_
  intro i P hP
  have hicc_i := (isDRCCCompliant_iff M i (Rup i) (M.epsJot / (M.nMG : ℝ))).mp (hicc i) P hP
  simpa only [contractViolationFun_apply, sub_nonpos] using hicc_i

/-- When `0 < M.nMG` and `0 ≤ M.epsJot`, the uniform Bonferroni budget `M.epsJot / M.nMG` belongs
to `epsIndRange M.epsJot M.nMG`. -/
theorem epsInd_uniform_mem_epsIndRange (M : MarketSpec) (hMG : 0 < M.nMG)
    (heps : 0 ≤ M.epsJot) :
    M.epsJot / (M.nMG : ℝ) ∈ epsIndRange M.epsJot M.nMG := by
  rw [mem_epsIndRange_iff]
  have hMG_ge : (1 : ℝ) ≤ M.nMG := by exact_mod_cast hMG
  exact ⟨le_rfl, div_le_self heps hMG_ge⟩

/-- When `0 < M.nMG` and `0 ≤ M.epsJot`, the joint budget `M.epsJot` belongs to
`epsIndRange M.epsJot M.nMG`. -/
theorem epsJot_mem_epsIndRange (M : MarketSpec) (hMG : 0 < M.nMG) (heps : 0 ≤ M.epsJot) :
    M.epsJot ∈ epsIndRange M.epsJot M.nMG := by
  rw [mem_epsIndRange_iff]
  have hMG_ge : (1 : ℝ) ≤ M.nMG := by exact_mod_cast hMG
  exact ⟨div_le_self heps hMG_ge, le_rfl⟩

/-- When `0 < M.nMG` and `M.epsJot ∈ Set.Ioo 0 1`, the uniform Bonferroni budget
`M.epsJot / M.nMG` lies in `Set.Ioo 0 1`. -/
theorem epsInd_uniform_mem_Ioo (M : MarketSpec) (hMG : 0 < M.nMG)
    (heps : M.epsJot ∈ Set.Ioo (0 : ℝ) 1) :
    M.epsJot / (M.nMG : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := by
  have hMG_pos : (0 : ℝ) < M.nMG := Nat.cast_pos.mpr hMG
  have hMG_ge : (1 : ℝ) ≤ M.nMG := by exact_mod_cast hMG
  exact ⟨div_pos heps.1 hMG_pos, (div_le_self heps.1.le hMG_ge).trans_lt heps.2⟩

end Bonferroni

/-! ### 3. Nemirovski–Shapiro CVaR-to-DRCC implication and dual-norm equivalence -/

section CVaRReformulation

private lemma underDeliveredReserve_sub_eq_dotProduct (M : MarketSpec) (Rup_i : Fin M.nT → ℝ) :
    (fun ζ : PiLp 1 (fun _ : Fin M.nT ↦ ℝ) ↦ underDeliveredReserve M Rup_i ζ - M.rFupMax) =
      fun ζ : PiLp 1 (fun _ : Fin M.nT ↦ ℝ) ↦
        (fun t : Fin M.nT ↦ M.dt * Rup_i t) ⬝ᵥ WithLp.ofLp ζ + (-M.rFupMax) := by
  ext ζ
  rw [underDeliveredReserve_apply, dotProduct, sub_eq_add_neg]
  congr 1
  exact Finset.sum_congr rfl fun t _ ↦ by ring

private lemma dotProduct_samples_eq_dt_mul_sum (M : MarketSpec) (Rup_i : Fin M.nT → ℝ)
    (s : Fin M.nS) :
    (fun t : Fin M.nT ↦ M.dt * Rup_i t) ⬝ᵥ WithLp.ofLp (M.samples s) =
      M.dt * ∑ t : Fin M.nT, M.samples s t * Rup_i t := by
  rw [dotProduct, Finset.mul_sum]
  exact Finset.sum_congr rfl fun t _ ↦ by ring

/-- **Single-microgrid 1-Wasserstein CVaR dual-norm equivalence**: for `0 < M.nS`, `0 ≤ M.nu`,
and `epsInd i ∈ Set.Ioo 0 1`, distributionally robust CVaR feasibility of microgrid `i`'s
contract violation residual holds over `ambiguitySet M` if and only if there exist slice
variables `(etaU_i, lU_i, Wu_i)` satisfying the `i`-th slice of `IsCVaRRepaired`. -/
theorem isDRCVaR_iff_isCVaRRepaired {M : MarketSpec} (hS : 0 < M.nS) (hnu : 0 ≤ M.nu)
    (Rup : Fin M.nMG → Fin M.nT → ℝ) (epsInd : Fin M.nMG → ℝ) (i : Fin M.nMG)
    (heps : epsInd i ∈ Set.Ioo (0 : ℝ) 1) :
    ChanceConstrained.IsDRCVaRFeasible (ambiguitySet M)
        (fun ζ ↦ underDeliveredReserve M (Rup i) ζ - M.rFupMax) (epsInd i) ↔
      ∃ (etaU_i lU_i : ℝ) (Wu_i : Fin M.nS → ℝ),
        0 ≤ -etaU_i - (epsInd i)⁻¹ * (M.nu * lU_i + (∑ s : Fin M.nS, Wu_i s) / (M.nS : ℝ)) ∧
        (∀ s : Fin M.nS,
          0 ≤ Wu_i s - M.dt * (∑ t : Fin M.nT, M.samples s t * Rup i t) + M.rFupMax + etaU_i) ∧
        (∀ s : Fin M.nS, 0 ≤ Wu_i s) ∧
        ‖WithLp.toLp ⊤ (fun t : Fin M.nT ↦ M.dt * Rup i t)‖ ≤ lU_i := by
  let a : Fin M.nT → ℝ := fun t ↦ M.dt * Rup i t
  rw [ambiguitySet_def, underDeliveredReserve_sub_eq_dotProduct M (Rup i),
    ChanceConstrained.isDRCVaRFeasible_univ_iff_exists_slack
      (ι := Fin M.nT) 1 ⊤ hS M.samples a (-M.rFupMax) hnu heps]
  constructor
  · rintro ⟨t, s, hs0, hs_ineq, hle⟩
    refine ⟨-t, ‖WithLp.toLp ⊤ a‖, s, ?_, fun k ↦ ?_, hs0, le_rfl⟩
    · have hmul : M.nu * ‖WithLp.toLp ⊤ a‖ + (∑ k : Fin M.nS, s k) / (M.nS : ℝ) ≤
          t * epsInd i := by
        rw [div_eq_inv_mul]
        linarith
      have hinv : (epsInd i)⁻¹ * (M.nu * ‖WithLp.toLp ⊤ a‖ +
          (∑ k : Fin M.nS, s k) / (M.nS : ℝ)) ≤ t := by
        rw [inv_mul_le_iff₀ heps.1]
        linarith
      linarith
    · have hk := hs_ineq k
      rw [dotProduct_samples_eq_dt_mul_sum M (Rup i) k] at hk
      linarith
  · rintro ⟨etaU_i, lU_i, Wu_i, hbudget, hslack, hW0, hnorm⟩
    refine ⟨-etaU_i, Wu_i, hW0, fun k ↦ ?_, ?_⟩
    · have hk := hslack k
      rw [dotProduct_samples_eq_dt_mul_sum M (Rup i) k]
      linarith
    · have hinv : (epsInd i)⁻¹ * (M.nu * lU_i + (∑ k : Fin M.nS, Wu_i k) / (M.nS : ℝ)) ≤
          -etaU_i := by
        linarith
      have hmul : M.nu * lU_i + (∑ k : Fin M.nS, Wu_i k) / (M.nS : ℝ) ≤ -etaU_i * epsInd i := by
        rw [inv_mul_le_iff₀ heps.1] at hinv
        linarith
      have hnu_le : M.nu * ‖WithLp.toLp ⊤ a‖ ≤ M.nu * lU_i :=
        mul_le_mul_of_nonneg_left hnorm hnu
      rw [div_eq_inv_mul] at hmul
      linarith

/-- **Aggregate CVaR dual-norm equivalence**: under `0 < M.nS`, `0 ≤ M.nu`, and
`∀ i, epsInd i ∈ Set.Ioo 0 1`, existence of auxiliary variables `c : CVaRAux M.nMG M.nS`
satisfying `IsCVaRRepaired M Rup epsInd c` is equivalent to distributionally robust CVaR
feasibility of every microgrid's contract violation residual over `ambiguitySet M`. -/
theorem isCVaRRepaired_iff_forall_isDRCVaRFeasible {M : MarketSpec} (hS : 0 < M.nS)
    (hnu : 0 ≤ M.nu) (Rup : Fin M.nMG → Fin M.nT → ℝ) (epsInd : Fin M.nMG → ℝ)
    (heps : ∀ i : Fin M.nMG, epsInd i ∈ Set.Ioo (0 : ℝ) 1) :
    (∃ c : CVaRAux M.nMG M.nS, IsCVaRRepaired M Rup epsInd c) ↔
      ∀ i : Fin M.nMG, ChanceConstrained.IsDRCVaRFeasible (ambiguitySet M)
        (fun ζ ↦ underDeliveredReserve M (Rup i) ζ - M.rFupMax) (epsInd i) := by
  constructor
  · rintro ⟨c, hc⟩ i
    rw [isCVaRRepaired_def] at hc
    exact (isDRCVaR_iff_isCVaRRepaired hS hnu Rup epsInd i (heps i)).mpr
      ⟨c.etaU i, c.lU i, c.Wu i, hc i⟩
  · intro hall
    have hslice : ∀ i : Fin M.nMG, ∃ (etaU_i lU_i : ℝ) (Wu_i : Fin M.nS → ℝ),
        0 ≤ -etaU_i - (epsInd i)⁻¹ * (M.nu * lU_i + (∑ s : Fin M.nS, Wu_i s) / (M.nS : ℝ)) ∧
        (∀ s : Fin M.nS,
          0 ≤ Wu_i s - M.dt * (∑ t : Fin M.nT, M.samples s t * Rup i t) + M.rFupMax + etaU_i) ∧
        (∀ s : Fin M.nS, 0 ≤ Wu_i s) ∧
        ‖WithLp.toLp ⊤ (fun t : Fin M.nT ↦ M.dt * Rup i t)‖ ≤ lU_i :=
      fun i ↦ (isDRCVaR_iff_isCVaRRepaired hS hnu Rup epsInd i (heps i)).mp (hall i)
    choose etaU lU Wu hprop using hslice
    refine ⟨⟨etaU, lU, Wu⟩, ?_⟩
    rw [isCVaRRepaired_def]
    exact hprop

/-- **Nemirovski–Shapiro CVaR-to-DRCC implication**: any feasible solution to `IsCVaRRepaired`
with `0 < M.nS`, `0 ≤ M.nu`, and `∀ i, epsInd i ∈ Set.Ioo 0 1` satisfies the individual DRCC for
every microgrid `i`. -/
theorem isDRCCCompliant_of_isCVaRRepaired {M : MarketSpec} (hS : 0 < M.nS) (hnu : 0 ≤ M.nu)
    {Rup : Fin M.nMG → Fin M.nT → ℝ} {epsInd : Fin M.nMG → ℝ} {c : CVaRAux M.nMG M.nS}
    (heps : ∀ i : Fin M.nMG, epsInd i ∈ Set.Ioo (0 : ℝ) 1)
    (hc : IsCVaRRepaired M Rup epsInd c) :
    ∀ i : Fin M.nMG, IsDRCCCompliant M i (Rup i) (epsInd i) := by
  have hdrcvar := (isCVaRRepaired_iff_forall_isDRCVaRFeasible hS hnu Rup epsInd heps).mp ⟨c, hc⟩
  intro i
  rw [isDRCCCompliant_def]
  refine ChanceConstrained.isDRJCCFeasible_fin_one_of_isDRCVaRFeasible
    (ambiguitySet_forall_isProbabilityMeasure M)
    (fun (_ : Fin 1) (R : Fin M.nT → ℝ) ζ ↦ contractViolationFun M i (fun _ ↦ R) ζ)
    (Rup i) (heps i) ?_
  simpa only [contractViolationFun_apply] using hdrcvar i

/-- Combining the Nemirovski–Shapiro CVaR reformulation with Bonferroni risk allocation yields
joint DRJCC compliance `IsDRJCCCompliant M Rup`. -/
theorem isDRJCCCompliant_of_isCVaRRepaired_bonferroni {M : MarketSpec} (hS : 0 < M.nS)
    (hnu : 0 ≤ M.nu) {Rup : Fin M.nMG → Fin M.nT → ℝ} {epsInd : Fin M.nMG → ℝ}
    {c : CVaRAux M.nMG M.nS} (heps : ∀ i : Fin M.nMG, epsInd i ∈ Set.Ioo (0 : ℝ) 1)
    (hsum : ∑ i : Fin M.nMG, epsInd i ≤ M.epsJot) (hc : IsCVaRRepaired M Rup epsInd c) :
    IsDRJCCCompliant M Rup :=
  isDRJCCCompliant_of_bonferroni hsum (isDRCCCompliant_of_isCVaRRepaired hS hnu heps hc)

/-- Specialization of `isDRJCCCompliant_of_isCVaRRepaired_bonferroni` to the uniform Bonferroni
allocation `epsInd i = M.epsJot / M.nMG`. -/
theorem isDRJCCCompliant_of_isCVaRRepaired_uniform {M : MarketSpec} (hMG : 0 < M.nMG)
    (hS : 0 < M.nS) (hnu : 0 ≤ M.nu) (heps : M.epsJot ∈ Set.Ioo (0 : ℝ) 1)
    {Rup : Fin M.nMG → Fin M.nT → ℝ} {c : CVaRAux M.nMG M.nS}
    (hc : IsCVaRRepaired M Rup (fun _ ↦ M.epsJot / (M.nMG : ℝ)) c) :
    IsDRJCCCompliant M Rup := by
  have heps_unif : ∀ _i : Fin M.nMG, M.epsJot / (M.nMG : ℝ) ∈ Set.Ioo (0 : ℝ) 1 :=
    fun _ ↦ epsInd_uniform_mem_Ioo M hMG heps
  have hsum : ∑ _i : Fin M.nMG, M.epsJot / (M.nMG : ℝ) ≤ M.epsJot := by
    rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul,
      mul_div_cancel₀ M.epsJot (Nat.cast_ne_zero.mpr hMG.ne')]
  exact isDRJCCCompliant_of_isCVaRRepaired_bonferroni hS hnu heps_unif hsum hc

private lemma cvar_piecewise_min_attained {nS : ℕ} (hnS : 0 < nS) (L : Fin nS → ℝ)
    {C eps : ℝ} (heps0 : 0 < eps) (heps1 : eps ≤ 1) (η : ℝ) :
    ∃ s₀ : Fin nS,
      L s₀ + eps⁻¹ * (C + (∑ s : Fin nS, max (L s - L s₀) 0) / (nS : ℝ)) ≤
        η + eps⁻¹ * (C + (∑ s : Fin nS, max (L s - η) 0) / (nS : ℝ)) := by
  let S : Finset ℝ := Finset.univ.image L
  have hS : S.Nonempty := ⟨L ⟨0, hnS⟩, Finset.mem_image_of_mem L (Finset.mem_univ _)⟩
  have hnS_pos : (0 : ℝ) < (nS : ℝ) := Nat.cast_pos.mpr hnS
  have hnS_ne : (nS : ℝ) ≠ 0 := ne_of_gt hnS_pos
  have heps_inv : 1 ≤ eps⁻¹ := (one_le_inv₀ heps0).mpr heps1
  by_cases hle_min : η ≤ S.min' hS
  · obtain ⟨s₀, _, hs₀⟩ := Finset.mem_image.mp (S.min'_mem hS)
    refine ⟨s₀, ?_⟩
    have hL : ∀ s : Fin nS, η ≤ L s :=
      fun s ↦ hle_min.trans (S.min'_le _ (Finset.mem_image_of_mem L (Finset.mem_univ s)))
    have hL0 : ∀ s : Fin nS, L s₀ ≤ L s :=
      fun s ↦ hs₀ ▸ S.min'_le _ (Finset.mem_image_of_mem L (Finset.mem_univ s))
    have hsum1 : ∑ s : Fin nS, max (L s - L s₀) 0 = (∑ s : Fin nS, L s) - (nS : ℝ) * L s₀ := by
      calc ∑ s : Fin nS, max (L s - L s₀) 0
          = ∑ s : Fin nS, (L s - L s₀) :=
            Finset.sum_congr rfl fun s _ ↦ max_eq_left (sub_nonneg.mpr (hL0 s))
        _ = (∑ s : Fin nS, L s) - (nS : ℝ) * L s₀ := by
            simp [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
    have hsum2 : ∑ s : Fin nS, max (L s - η) 0 = (∑ s : Fin nS, L s) - (nS : ℝ) * η := by
      calc ∑ s : Fin nS, max (L s - η) 0
          = ∑ s : Fin nS, (L s - η) :=
            Finset.sum_congr rfl fun s _ ↦ max_eq_left (sub_nonneg.mpr (hL s))
        _ = (∑ s : Fin nS, L s) - (nS : ℝ) * η := by
            simp [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
    rw [hsum1, hsum2]
    have hdiv1 : ((∑ s : Fin nS, L s) - (nS : ℝ) * L s₀) / (nS : ℝ) =
        (∑ s : Fin nS, L s) / (nS : ℝ) - L s₀ := by field_simp [hnS_ne]
    have hdiv2 : ((∑ s : Fin nS, L s) - (nS : ℝ) * η) / (nS : ℝ) =
        (∑ s : Fin nS, L s) / (nS : ℝ) - η := by field_simp [hnS_ne]
    rw [hdiv1, hdiv2]
    have hdiff : 0 ≤ (eps⁻¹ - 1) * (L s₀ - η) :=
      mul_nonneg (sub_nonneg.mpr heps_inv) (sub_nonneg.mpr (hL s₀))
    linarith
  · by_cases hmax_le : S.max' hS ≤ η
    · obtain ⟨s₀, _, hs₀⟩ := Finset.mem_image.mp (S.max'_mem hS)
      refine ⟨s₀, ?_⟩
      have hL : ∀ s : Fin nS, L s ≤ η :=
        fun s ↦ (S.le_max' _ (Finset.mem_image_of_mem L (Finset.mem_univ s))).trans hmax_le
      have hL0 : ∀ s : Fin nS, L s ≤ L s₀ :=
        fun s ↦ hs₀ ▸ S.le_max' _ (Finset.mem_image_of_mem L (Finset.mem_univ s))
      have hsum1 : ∑ s : Fin nS, max (L s - L s₀) 0 = 0 :=
        Finset.sum_eq_zero fun s _ ↦ max_eq_right (sub_nonpos.mpr (hL0 s))
      have hsum2 : ∑ s : Fin nS, max (L s - η) 0 = 0 :=
        Finset.sum_eq_zero fun s _ ↦ max_eq_right (sub_nonpos.mpr (hL s))
      rw [hsum1, hsum2, zero_div]
      linarith [hL s₀]
    · push Not at hle_min hmax_le
      let A : Finset ℝ := S.filter (fun x ↦ η ≤ x)
      let B : Finset ℝ := S.filter (fun x ↦ x < η)
      have hA : A.Nonempty := ⟨S.max' hS, Finset.mem_filter.mpr ⟨S.max'_mem hS, le_of_lt hmax_le⟩⟩
      have hB : B.Nonempty := ⟨S.min' hS, Finset.mem_filter.mpr ⟨S.min'_mem hS, hle_min⟩⟩
      let a : ℝ := A.min' hA
      let b : ℝ := B.max' hB
      have ha_mem : a ∈ A := A.min'_mem hA
      have hb_mem : b ∈ B := B.max'_mem hB
      have ha_ge : η ≤ a := (Finset.mem_filter.mp ha_mem).2
      have hb_lt : b < η := (Finset.mem_filter.mp hb_mem).2
      obtain ⟨sa, _, hsa⟩ := Finset.mem_image.mp (Finset.mem_filter.mp ha_mem).1
      obtain ⟨sb, _, hsb⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hb_mem).1
      let F : Finset (Fin nS) := Finset.univ.filter (fun s ↦ a ≤ L s)
      have hgap : ∀ s : Fin nS, a ≤ L s ∨ L s ≤ b := fun s ↦ by
        by_cases hs : η ≤ L s
        · exact Or.inl (A.min'_le _ (Finset.mem_filter.mpr
            ⟨Finset.mem_image_of_mem L (Finset.mem_univ s), hs⟩))
        · exact Or.inr (B.le_max' _ (Finset.mem_filter.mpr
            ⟨Finset.mem_image_of_mem L (Finset.mem_univ s), lt_of_not_ge hs⟩))
      let α : ℝ := 1 - eps⁻¹ * (F.card : ℝ) / (nS : ℝ)
      let β : ℝ := eps⁻¹ * (C + (∑ s ∈ F, L s) / (nS : ℝ))
      have hlin : ∀ y : ℝ, b ≤ y → y ≤ a →
          y + eps⁻¹ * (C + (∑ s : Fin nS, max (L s - y) 0) / (nS : ℝ)) = α * y + β := by
        intro y hby hya
        have hsum : ∑ s : Fin nS, max (L s - y) 0 = ∑ s ∈ F, (L s - y) := by
          rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun s ↦ a ≤ L s)]
          have h1 : ∑ s ∈ F, max (L s - y) 0 = ∑ s ∈ F, (L s - y) :=
            Finset.sum_congr rfl fun s hs ↦
              max_eq_left (sub_nonneg.mpr (hya.trans (Finset.mem_filter.mp hs).2))
          have h2 : ∑ s ∈ Finset.univ.filter (fun s ↦ ¬ a ≤ L s), max (L s - y) 0 = 0 :=
            Finset.sum_eq_zero fun s hs ↦ by
              have hsb' : L s ≤ b := (hgap s).resolve_left (Finset.mem_filter.mp hs).2
              exact max_eq_right (sub_nonpos.mpr (hsb'.trans hby))
          change (∑ s ∈ F, max (L s - y) 0) +
              (∑ s ∈ Finset.univ.filter (fun s ↦ ¬ a ≤ L s), max (L s - y) 0) =
            ∑ s ∈ F, (L s - y)
          rw [h1, h2, add_zero]
        rw [hsum, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
        dsimp [α, β]
        field_simp [hnS_ne]
        ring
      have hba : b ≤ a := (le_of_lt hb_lt).trans ha_ge
      have hg_η := hlin η (le_of_lt hb_lt) ha_ge
      have hg_b := hlin b le_rfl hba
      have hg_a := hlin a hba le_rfl
      by_cases hα : 0 ≤ α
      · refine ⟨sb, ?_⟩
        rw [hsb, hg_b, hg_η]
        linarith [mul_nonneg hα (sub_nonneg.mpr (le_of_lt hb_lt))]
      · refine ⟨sa, ?_⟩
        rw [hsa, hg_a, hg_η]
        have := mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge hα) (sub_nonneg.mpr ha_ge)
        linarith

private lemma exists_isCVaRRepaired_iff_breakpoints (M : MarketSpec) (hnS : 0 < M.nS)
    (hnu : 0 ≤ M.nu) {epsInd : Fin M.nMG → ℝ} (heps : ∀ i, epsInd i ∈ Set.Ioc (0 : ℝ) 1)
    (rup : Fin M.nMG → Fin M.nT → ℝ) :
    (∃ c : CVaRAux M.nMG M.nS, IsCVaRRepaired M rup epsInd c) ↔
      ∀ i : Fin M.nMG, ∃ s₀ : Fin M.nS,
        let L : Fin M.nS → ℝ :=
          fun s ↦ M.dt * (∑ t : Fin M.nT, M.samples s t * rup i t) - M.rFupMax
        L s₀ + (epsInd i)⁻¹ *
          (M.nu * ‖WithLp.toLp ⊤ (fun t : Fin M.nT ↦ M.dt * rup i t)‖ +
            (∑ s : Fin M.nS, max (L s - L s₀) 0) / (M.nS : ℝ)) ≤ 0 := by
  constructor
  · rintro ⟨c, hc⟩ i
    have hci := hc i
    have heps_pos : 0 < (epsInd i)⁻¹ := inv_pos.mpr (heps i).1
    let L : Fin M.nS → ℝ :=
      fun s ↦ M.dt * (∑ t : Fin M.nT, M.samples s t * rup i t) - M.rFupMax
    have hWu_ge : ∀ s, max (L s - c.etaU i) 0 ≤ c.Wu i s := fun s ↦
      max_le (by dsimp [L]; linarith [hci.2.1 s]) (hci.2.2.1 s)
    have hsum_le : (∑ s : Fin M.nS, max (L s - c.etaU i) 0) / (M.nS : ℝ) ≤
        (∑ s : Fin M.nS, c.Wu i s) / (M.nS : ℝ) :=
      div_le_div_of_nonneg_right (Finset.sum_le_sum fun s _ ↦ hWu_ge s) (Nat.cast_nonneg _)
    have hnu_le : M.nu * ‖WithLp.toLp ⊤ (fun t : Fin M.nT ↦ M.dt * rup i t)‖ ≤ M.nu * c.lU i :=
      mul_le_mul_of_nonneg_left hci.2.2.2 hnu
    have hη_le : c.etaU i + (epsInd i)⁻¹ *
        (M.nu * ‖WithLp.toLp ⊤ (fun t : Fin M.nT ↦ M.dt * rup i t)‖ +
          (∑ s : Fin M.nS, max (L s - c.etaU i) 0) / (M.nS : ℝ)) ≤ 0 := by
      have h1 := add_le_add hnu_le hsum_le
      have h2 := mul_le_mul_of_nonneg_left h1 (le_of_lt heps_pos)
      linarith [hci.1]
    obtain ⟨s₀, hs₀⟩ := cvar_piecewise_min_attained hnS L (heps i).1 (heps i).2 (c.etaU i)
    exact ⟨s₀, hs₀.trans hη_le⟩
  · intro h
    choose s₀ hs₀ using h
    refine ⟨⟨fun i ↦ M.dt * (∑ t : Fin M.nT, M.samples (s₀ i) t * rup i t) - M.rFupMax,
        fun i ↦ ‖WithLp.toLp ⊤ (fun t : Fin M.nT ↦ M.dt * rup i t)‖,
        fun i s ↦ max (M.dt * (∑ t : Fin M.nT, M.samples s t * rup i t) - M.rFupMax -
          (M.dt * (∑ t : Fin M.nT, M.samples (s₀ i) t * rup i t) - M.rFupMax)) 0⟩,
      fun i ↦ ?_⟩
    refine ⟨by linarith [hs₀ i], fun s ↦ ?_, fun s ↦ le_max_right _ _, le_rfl⟩
    have hmax := le_max_left (M.dt * (∑ t : Fin M.nT, M.samples s t * rup i t) - M.rFupMax -
      (M.dt * (∑ t : Fin M.nT, M.samples (s₀ i) t * rup i t) - M.rFupMax)) (0 : ℝ)
    linarith

/-- Convexity of the projected CVaR-feasible reserve set
`{rup | ∃ c : CVaRAux M.nMG M.nS, IsCVaRRepaired M rup epsInd c}`. -/
theorem convex_setOf_exists_isCVaRRepaired (M : MarketSpec) (epsInd : Fin M.nMG → ℝ) :
    Convex ℝ {rup : Fin M.nMG → Fin M.nT → ℝ |
      ∃ c : CVaRAux M.nMG M.nS, IsCVaRRepaired M rup epsInd c} := by
  rintro rup₁ ⟨c₁, hc₁⟩ rup₂ ⟨c₂, hc₂⟩ a b ha hb hab
  refine ⟨⟨fun i ↦ a * c₁.etaU i + b * c₂.etaU i,
      fun i ↦ a * c₁.lU i + b * c₂.lU i,
      fun i s ↦ a * c₁.Wu i s + b * c₂.Wu i s⟩, fun i ↦ ?_⟩
  have h1 := hc₁ i
  have h2 := hc₂ i
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hsumWu : ∑ s : Fin M.nS, (a * c₁.Wu i s + b * c₂.Wu i s) =
        a * ∑ s : Fin M.nS, c₁.Wu i s + b * ∑ s : Fin M.nS, c₂.Wu i s := by
      simp [Finset.sum_add_distrib, Finset.mul_sum]
    rw [hsumWu]
    have hnonneg :
        0 ≤ a * (-c₁.etaU i - (epsInd i)⁻¹ * (M.nu * c₁.lU i + (∑ s, c₁.Wu i s) / M.nS)) +
          b * (-c₂.etaU i - (epsInd i)⁻¹ * (M.nu * c₂.lU i + (∑ s, c₂.Wu i s) / M.nS)) :=
      add_nonneg (mul_nonneg ha h1.1) (mul_nonneg hb h2.1)
    dsimp only
    calc 0 ≤ a * (-c₁.etaU i - (epsInd i)⁻¹ * (M.nu * c₁.lU i + (∑ s, c₁.Wu i s) / M.nS)) +
          b * (-c₂.etaU i - (epsInd i)⁻¹ * (M.nu * c₂.lU i + (∑ s, c₂.Wu i s) / M.nS)) := hnonneg
      _ = -(a * c₁.etaU i + b * c₂.etaU i) -
          (epsInd i)⁻¹ * (M.nu * (a * c₁.lU i + b * c₂.lU i) +
            (a * ∑ s, c₁.Wu i s + b * ∑ s, c₂.Wu i s) / M.nS) := by ring
  · intro s
    have hsumR : ∑ t : Fin M.nT, M.samples s t * (a • rup₁ + b • rup₂) i t =
        a * (∑ t : Fin M.nT, M.samples s t * rup₁ i t) +
          b * (∑ t : Fin M.nT, M.samples s t * rup₂ i t) := by
      simp [Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_add, Finset.sum_add_distrib,
        Finset.mul_sum, mul_left_comm]
    rw [hsumR]
    have hnonneg := add_nonneg (mul_nonneg ha (h1.2.1 s)) (mul_nonneg hb (h2.2.1 s))
    have hr : M.rFupMax = a * M.rFupMax + b * M.rFupMax := by
      calc M.rFupMax = (a + b) * M.rFupMax := by rw [hab, one_mul]
        _ = a * M.rFupMax + b * M.rFupMax := add_mul a b M.rFupMax
    linarith
  · intro s; exact add_nonneg (mul_nonneg ha (h1.2.2.1 s)) (mul_nonneg hb (h2.2.2.1 s))
  · let x₁ : PiLp ⊤ (fun _ : Fin M.nT ↦ ℝ) := WithLp.toLp ⊤ (fun t ↦ M.dt * rup₁ i t)
    let x₂ : PiLp ⊤ (fun _ : Fin M.nT ↦ ℝ) := WithLp.toLp ⊤ (fun t ↦ M.dt * rup₂ i t)
    have heq : WithLp.toLp ⊤ (fun t : Fin M.nT ↦ M.dt * (a • rup₁ + b • rup₂) i t) =
        a • x₁ + b • x₂ := by
      ext t; simp [x₁, x₂, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
    rw [heq]
    calc ‖a • x₁ + b • x₂‖ ≤ ‖a • x₁‖ + ‖b • x₂‖ := norm_add_le _ _
      _ = |a| * ‖x₁‖ + |b| * ‖x₂‖ := by
          rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
      _ = a * ‖x₁‖ + b * ‖x₂‖ := by rw [abs_of_nonneg ha, abs_of_nonneg hb]
      _ ≤ a * c₁.lU i + b * c₂.lU i :=
          add_le_add (mul_le_mul_of_nonneg_left h1.2.2.2 ha)
            (mul_le_mul_of_nonneg_left h2.2.2.2 hb)

/-- Closedness of the projected CVaR-feasible reserve set
`{rup | ∃ c : CVaRAux M.nMG M.nS, IsCVaRRepaired M rup epsInd c}` under `0 < M.nS`, `0 ≤ M.nu`,
and `∀ i, epsInd i ∈ Set.Ioc 0 1`. -/
theorem isClosed_setOf_exists_isCVaRRepaired (M : MarketSpec) (hnS : 0 < M.nS) (hnu : 0 ≤ M.nu)
    {epsInd : Fin M.nMG → ℝ} (heps : ∀ i : Fin M.nMG, epsInd i ∈ Set.Ioc (0 : ℝ) 1) :
    IsClosed {rup : Fin M.nMG → Fin M.nT → ℝ |
      ∃ c : CVaRAux M.nMG M.nS, IsCVaRRepaired M rup epsInd c} := by
  have heq : {rup : Fin M.nMG → Fin M.nT → ℝ |
        ∃ c : CVaRAux M.nMG M.nS, IsCVaRRepaired M rup epsInd c} =
      ⋂ i : Fin M.nMG, ⋃ s₀ : Fin M.nS,
        {rup : Fin M.nMG → Fin M.nT → ℝ |
          let L : Fin M.nS → ℝ :=
            fun s ↦ M.dt * (∑ t : Fin M.nT, M.samples s t * rup i t) - M.rFupMax
          L s₀ + (epsInd i)⁻¹ *
            (M.nu * ‖WithLp.toLp ⊤ (fun t : Fin M.nT ↦ M.dt * rup i t)‖ +
              (∑ s : Fin M.nS, max (L s - L s₀) 0) / (M.nS : ℝ)) ≤ 0} := by
    ext rup
    simp only [Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_iUnion]
    exact exists_isCVaRRepaired_iff_breakpoints M hnS hnu heps rup
  rw [heq]
  refine isClosed_iInter fun i ↦ isClosed_iUnion_of_finite fun s₀ ↦ ?_
  have hc : ∀ t : Fin M.nT, Continuous (fun rup : Fin M.nMG → Fin M.nT → ℝ ↦ rup i t) :=
    fun t ↦ (continuous_apply t).comp (continuous_apply i)
  have hL : ∀ s : Fin M.nS, Continuous (fun rup : Fin M.nMG → Fin M.nT → ℝ ↦
      M.dt * (∑ t : Fin M.nT, M.samples s t * rup i t) - M.rFupMax) := fun s ↦
    (continuous_const.mul (continuous_finsetSum Finset.univ fun t _ ↦
      continuous_const.mul (hc t))).sub continuous_const
  have hnorm : Continuous (fun rup : Fin M.nMG → Fin M.nT → ℝ ↦
      ‖WithLp.toLp ⊤ (fun t : Fin M.nT ↦ M.dt * rup i t)‖) :=
    Continuous.norm ((PiLp.continuous_toLp ⊤ (fun _ : Fin M.nT ↦ ℝ)).comp
      (continuous_pi fun t ↦ continuous_const.mul (hc t)))
  have hg : Continuous (fun rup : Fin M.nMG → Fin M.nT → ℝ ↦
      (M.dt * (∑ t : Fin M.nT, M.samples s₀ t * rup i t) - M.rFupMax) +
        (epsInd i)⁻¹ *
          (M.nu * ‖WithLp.toLp ⊤ (fun t : Fin M.nT ↦ M.dt * rup i t)‖ +
            (∑ s : Fin M.nS,
              max ((M.dt * (∑ t : Fin M.nT, M.samples s t * rup i t) - M.rFupMax) -
                (M.dt * (∑ t : Fin M.nT, M.samples s₀ t * rup i t) - M.rFupMax)) 0) /
              (M.nS : ℝ))) :=
    (hL s₀).add (continuous_const.mul ((continuous_const.mul hnorm).add
      ((continuous_finsetSum Finset.univ fun s _ ↦
        ((hL s).sub (hL s₀)).max continuous_const).div_const _)))
  exact isClosed_le hg continuous_const

end CVaRReformulation

/-! ### 4. Exact linear 1-Wasserstein DRO penalty duality -/

section LinearDROPenalty

private lemma voll_mul_underDeliveredReserve_eq_dotProduct (M : MarketSpec) (i : Fin M.nMG)
    (Rup_i : Fin M.nT → ℝ) :
    (fun ζ : PiLp 1 (fun _ : Fin M.nT ↦ ℝ) ↦ M.voll i * underDeliveredReserve M Rup_i ζ) =
      fun ζ : PiLp 1 (fun _ : Fin M.nT ↦ ℝ) ↦
        (fun t : Fin M.nT ↦ M.dt * Rup_i t * M.voll i) ⬝ᵥ WithLp.ofLp ζ + 0 := by
  ext ζ
  rw [underDeliveredReserve_apply, dotProduct, Finset.mul_sum, add_zero]
  exact Finset.sum_congr rfl fun t _ ↦ by ring

/-- **Exact linear 1-Wasserstein DRO penalty formula**: for `0 < M.nS` and `0 ≤ M.nu`, the
worst-case expected load-shedding penalty `mgDROPenalty M i Rup_i` equals
`M.nu * ‖WithLp.toLp ⊤ (fun t ↦ M.dt * Rup_i t * M.voll i)‖` plus the empirical average loss. -/
theorem mgDROPenalty_eq_lin_dual {M : MarketSpec} (hS : 0 < M.nS) (hnu : 0 ≤ M.nu)
    (i : Fin M.nMG) (Rup_i : Fin M.nT → ℝ) :
    mgDROPenalty M i Rup_i =
      M.nu * ‖WithLp.toLp ⊤ (fun t : Fin M.nT ↦ M.dt * Rup_i t * M.voll i)‖ +
        (M.nS : ℝ)⁻¹ *
          ∑ s : Fin M.nS, M.voll i * underDeliveredReserve M Rup_i (M.samples s) := by
  have hS_ne : Nonempty (Fin M.nS) := Fin.pos_iff_nonempty.mp hS
  let E := PiLp 1 (fun _ : Fin M.nT ↦ ℝ)
  let a : Fin M.nT → ℝ := fun t ↦ M.dt * Rup_i t * M.voll i
  let f : E → ℝ := fun ζ ↦ M.voll i * underDeliveredReserve M Rup_i ζ
  let w : Fin M.nS → ℝ := fun _ ↦ (M.nS : ℝ)⁻¹
  have hw : IsWeightVec w := by
    have hcard : (Fintype.card (Fin M.nS) : ℝ) = M.nS := by simp
    simpa only [w, hcard] using isWeightVec_uniform (ι := Fin M.nS)
  have hf_eq : f = fun ζ ↦ a ⬝ᵥ WithLp.ofLp ζ + 0 :=
    voll_mul_underDeliveredReserve_eq_dotProduct M i Rup_i
  have hfact_one : Fact (1 ≤ (1 : ℝ≥0∞)) := ⟨le_rfl⟩
  have hfact_top : Fact (1 ≤ (⊤ : ℝ≥0∞)) := ⟨le_top⟩
  have hf_lip : LipschitzWith ‖WithLp.toLp ⊤ a‖₊ f := by
    rw [hf_eq]
    exact ChanceConstrained.lipschitzWith_affine_dotProduct 1 ⊤ a 0
  have hemp : (TauCeti.Probability.empiricalFiniteMeasure M.samples : Measure E) =
      finiteProbMeasure M.samples w := by
    simpa only [w] using
      ChanceConstrained.empiricalFiniteMeasure_eq_finiteProbMeasure hS M.samples
  have hball : ambiguitySet M =
      ChanceConstrained.wassersteinAmbiguityBall 1 Set.univ
        (finiteProbMeasure M.samples w) M.nu := by
    rw [ambiguitySet_def, ChanceConstrained.empiricalWassersteinBall_def, hemp]
  have hduality := Optimization.sSup_integral_wassersteinAmbiguityBall_eq_sInf_of_lipschitz
    (S := (Set.univ : Set E)) (ξHat := M.samples) (fun _ ↦ Set.mem_univ _) hw hnu hf_lip
  rw [mgDROPenalty_def, hball, hduality]
  set A : ℝ := ‖WithLp.toLp ⊤ a‖
  set target : ℝ := M.nu * A + (M.nS : ℝ)⁻¹ * ∑ s : Fin M.nS, f (M.samples s)
  have hbdd_A : ∀ s : Fin M.nS,
      BddAbove ((fun ζ ↦ f ζ - A * ‖ζ - M.samples s‖) '' Set.univ) := fun s ↦ by
    refine ⟨f (M.samples s), ?_⟩
    rintro _ ⟨ζ, _, rfl⟩
    have hdist := hf_lip.dist_le_mul ζ (M.samples s)
    rw [Real.dist_eq, dist_eq_norm, coe_nnNorm] at hdist
    linarith [(le_abs_self (f ζ - f (M.samples s))).trans hdist]
  have hdual_A : Optimization.wassersteinDualObj Set.univ M.samples w M.nu f A = target := by
    rw [Optimization.wassersteinDualObj_apply]
    have hsup_s : ∀ s : Fin M.nS,
        sSup ((fun ζ ↦ f ζ - A * ‖ζ - M.samples s‖) '' Set.univ) = f (M.samples s) := fun s ↦ by
      refine le_antisymm (csSup_le ⟨_, ⟨M.samples s, Set.mem_univ _, rfl⟩⟩ ?_)
        (le_csSup (hbdd_A s) ⟨M.samples s, Set.mem_univ _, by simp⟩)
      rintro _ ⟨ζ, _, rfl⟩
      have hdist := hf_lip.dist_le_mul ζ (M.samples s)
      rw [Real.dist_eq, dist_eq_norm, coe_nnNorm] at hdist
      linarith [(le_abs_self (f ζ - f (M.samples s))).trans hdist]
    have hsum_eq :
        ∑ s : Fin M.nS, w s * sSup ((fun ζ ↦ f ζ - A * ‖ζ - M.samples s‖) '' Set.univ) =
          ∑ s : Fin M.nS, w s * f (M.samples s) :=
      Finset.sum_congr rfl fun s _ ↦ congrArg (w s * ·) (hsup_s s)
    rw [hsum_eq]
    dsimp only [target, w]
    rw [← Finset.mul_sum, mul_comm A M.nu]
  have h_lb : ∀ y ∈ Optimization.wassersteinDualObj Set.univ M.samples w M.nu f ''
      {lam : ℝ | 0 ≤ lam ∧ ∀ s, BddAbove ((fun ζ ↦ f ζ - lam * ‖ζ - M.samples s‖) '' Set.univ)},
      target ≤ y := by
    rintro _ ⟨lam, ⟨hlam, hbdd⟩, rfl⟩
    have hA_le : A ≤ lam := by
      by_contra hlt
      push Not at hlt
      let s₀ : Fin M.nS := ⟨0, hS⟩
      obtain ⟨B, hB⟩ := hbdd s₀
      obtain ⟨v, hv_norm, hv_dot⟩ :=
        ChanceConstrained.exists_piLp_norm_le_one_dotProduct_eq 1 ⊤ a
      let R : ℝ := (|B - f (M.samples s₀)| + 1) / (A - lam)
      have hgap : 0 < A - lam := sub_pos.mpr hlt
      have hR_pos : 0 < R := div_pos (by positivity) hgap
      let ζ : E := M.samples s₀ + R • WithLp.toLp 1 v
      have hf_ζ : f ζ = f (M.samples s₀) + R * A := by
        have hdot : a ⬝ᵥ WithLp.ofLp ζ = a ⬝ᵥ WithLp.ofLp (M.samples s₀) + R * (v ⬝ᵥ a) := by
          rw [WithLp.ofLp_add, WithLp.ofLp_smul, dotProduct_add, dotProduct_smul,
            smul_eq_mul, dotProduct_comm a v]
        rw [hf_eq]
        dsimp only
        rw [add_zero, add_zero, hdot, hv_dot]
      have hnorm_ζ : ‖ζ - M.samples s₀‖ ≤ R := by
        rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hR_pos.le]
        exact mul_le_of_le_one_right hR_pos.le hv_norm
      have hB_le : f ζ - lam * ‖ζ - M.samples s₀‖ ≤ B :=
        hB ⟨ζ, Set.mem_univ _, rfl⟩
      have hlam_le : lam * ‖ζ - M.samples s₀‖ ≤ lam * R :=
        mul_le_mul_of_nonneg_left hnorm_ζ hlam
      have hRA : R * (A - lam) = |B - f (M.samples s₀)| + 1 := by
        dsimp only [R]
        exact div_mul_cancel₀ _ hgap.ne'
      linarith [le_abs_self (B - f (M.samples s₀))]
    have hpt : ∀ s : Fin M.nS, f (M.samples s) ≤
        sSup ((fun ζ ↦ f ζ - lam * ‖ζ - M.samples s‖) '' Set.univ) := fun s ↦ by
      simpa using le_csSup (hbdd s) ⟨M.samples s, Set.mem_univ _, by simp⟩
    rw [Optimization.wassersteinDualObj_apply]
    have hnu_mul : M.nu * A ≤ lam * M.nu := by
      rw [mul_comm M.nu A]
      exact mul_le_mul_of_nonneg_right hA_le hnu
    have hsum_le : (M.nS : ℝ)⁻¹ * ∑ s : Fin M.nS, f (M.samples s) ≤
        ∑ s : Fin M.nS, w s * sSup ((fun ζ ↦ f ζ - lam * ‖ζ - M.samples s‖) '' Set.univ) := by
      dsimp only [w]
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun s _ ↦
        mul_le_mul_of_nonneg_left (hpt s) (inv_nonneg.mpr (Nat.cast_nonneg _))
    dsimp only [target]
    linarith
  exact le_antisymm
    (csInf_le ⟨target, h_lb⟩ ⟨A, ⟨norm_nonneg _, hbdd_A⟩, hdual_A⟩)
    (le_csInf ⟨_, ⟨A, ⟨norm_nonneg _, hbdd_A⟩, rfl⟩⟩ h_lb)

/-- Factorization of `M.voll i` in `mgDROPenalty_eq_lin_dual` when `0 ≤ M.voll i`. -/
theorem mgDROPenalty_eq_voll_mul_lin_dual {M : MarketSpec} (hS : 0 < M.nS) (hnu : 0 ≤ M.nu)
    {i : Fin M.nMG} (hvoll : 0 ≤ M.voll i) (Rup_i : Fin M.nT → ℝ) :
    mgDROPenalty M i Rup_i =
      M.voll i * (M.nu * ‖WithLp.toLp ⊤ (fun t : Fin M.nT ↦ M.dt * Rup_i t)‖ +
        (M.nS : ℝ)⁻¹ * ∑ s : Fin M.nS, underDeliveredReserve M Rup_i (M.samples s)) := by
  rw [mgDROPenalty_eq_lin_dual hS hnu i Rup_i]
  have hsmul : WithLp.toLp ⊤ (fun t : Fin M.nT ↦ M.dt * Rup_i t * M.voll i) =
      M.voll i • WithLp.toLp ⊤ (fun t : Fin M.nT ↦ M.dt * Rup_i t) := by
    ext t
    simp [mul_comm (M.voll i)]
  rw [hsmul, norm_smul, Real.norm_of_nonneg hvoll, ← Finset.mul_sum]
  ring

/-- Equality between the exact linear-DRO objective evaluated at the minimal dual-norm epigraph
`lL_i = ‖WithLp.toLp ⊤ (fun t ↦ M.dt * Rup_i t * M.voll i)‖` and `mgObjComponents`. -/
theorem mgLinearDROObj_eq_mgObjComponents {M : MarketSpec} (hS : 0 < M.nS) (hnu : 0 ≤ M.nu)
    (i : Fin M.nMG) (piR_i piE_i : ℝ) (Ps_i Pex_i Rup_i : Fin M.nT → ℝ) :
    mgLinearDROObj M i piR_i piE_i Ps_i Pex_i Rup_i
        ‖WithLp.toLp ⊤ (fun t : Fin M.nT ↦ M.dt * Rup_i t * M.voll i)‖ =
      mgObjComponents M i piR_i piE_i Ps_i Pex_i Rup_i := by
  rw [mgLinearDROObj_def, mgObjComponents_def, mgDROPenalty_eq_lin_dual hS hnu i Rup_i, add_assoc]

/-- Attainment of `IsLeast` for `mgLinearDROObj` over `{lL_i | IsM2LinearDRO M i Rup_i lL_i}`
at `lL_i = ‖WithLp.toLp ⊤ (fun t ↦ M.dt * Rup_i t * M.voll i)‖` when `0 ≤ M.nu`. -/
theorem isLeast_mgLinearDROObj_norm {M : MarketSpec} (hnu : 0 ≤ M.nu) (i : Fin M.nMG)
    (piR_i piE_i : ℝ) (Ps_i Pex_i Rup_i : Fin M.nT → ℝ) :
    IsLeast
      ((fun lL_i ↦ mgLinearDROObj M i piR_i piE_i Ps_i Pex_i Rup_i lL_i) ''
        {lL_i : ℝ | IsM2LinearDRO M i Rup_i lL_i})
      (mgLinearDROObj M i piR_i piE_i Ps_i Pex_i Rup_i
        ‖WithLp.toLp ⊤ (fun t : Fin M.nT ↦ M.dt * Rup_i t * M.voll i)‖) := by
  refine ⟨⟨‖WithLp.toLp ⊤ (fun t : Fin M.nT ↦ M.dt * Rup_i t * M.voll i)‖,
    (isM2LinearDRO_iff M i Rup_i _).mpr le_rfl, rfl⟩, ?_⟩
  rintro _ ⟨lL_i, hlL, rfl⟩
  rw [Set.mem_ofPred_eq, isM2LinearDRO_iff] at hlL
  dsimp only
  rw [mgLinearDROObj_def, mgLinearDROObj_def]
  have hmul : M.nu * ‖WithLp.toLp ⊤ (fun t : Fin M.nT ↦ M.dt * Rup_i t * M.voll i)‖ ≤
      M.nu * lL_i := mul_le_mul_of_nonneg_left hlL hnu
  linarith

/-- For fixed `Rup_i`, when `0 < M.nS` and `0 ≤ M.nu`, the minimum of `mgLinearDROObj` over
`{lL_i | IsM2LinearDRO M i Rup_i lL_i}` equals `mgObjComponents M i piR_i piE_i Ps_i Pex_i Rup_i`,
attained at `lL_i = ‖WithLp.toLp ⊤ (fun t ↦ M.dt * Rup_i t * M.voll i)‖`. -/
theorem isLeast_mgLinearDROObj {M : MarketSpec} (hS : 0 < M.nS) (hnu : 0 ≤ M.nu)
    (i : Fin M.nMG) (piR_i piE_i : ℝ) (Ps_i Pex_i Rup_i : Fin M.nT → ℝ) :
    IsLeast
      ((fun lL_i ↦ mgLinearDROObj M i piR_i piE_i Ps_i Pex_i Rup_i lL_i) ''
        {lL_i : ℝ | IsM2LinearDRO M i Rup_i lL_i})
      (mgObjComponents M i piR_i piE_i Ps_i Pex_i Rup_i) := by
  rw [← mgLinearDROObj_eq_mgObjComponents hS hnu i piR_i piE_i Ps_i Pex_i Rup_i]
  exact isLeast_mgLinearDROObj_norm hnu i piR_i piE_i Ps_i Pex_i Rup_i

end LinearDROPenalty

end Papers.arxiv_2306_12644
