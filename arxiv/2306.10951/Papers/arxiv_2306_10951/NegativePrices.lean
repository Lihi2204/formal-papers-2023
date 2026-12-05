module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Enrica Raheli, Yannick Werner, Jalal
   Kazempour, "A Conic Model for Electrolyzer Scheduling", arXiv:2306.10951,
   https://arxiv.org/abs/2306.10951. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2306_10951.Tightness

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Negative-Price Inexactness and A Priori Exactness Criteria (`arXiv:2306.10951v2`)

Formalization of optimal upper-bound saturation at strictly negative electricity prices, strict
inexactness under binding negative-price demand, and repaired a priori sub-period exactness
criteria for `HYP-SOC` from Enrica Raheli, Yannick Werner, and Jalal Kazempour, *A Conic Model
for Electrolyzer Scheduling* (`arXiv:2306.10951v2`, Section 4 and Appendix A).

## Main declarations

- **Negative-price saturation and inexactness**: `onPower_eq_powerCap_of_neg_price_fixedMode`,
  `onPower_eq_powerCap_of_neg_price`, `onPower_eq_powerCap_of_neg_price_of_monotoneOn_fixedMode`,
  `onPower_eq_powerCap_of_neg_price_of_monotoneOn`,
  `exists_not_isSocExactAt_of_neg_price_fixedMode`, `exists_not_isSocExactAt_of_neg_price`,
  `exists_not_isSocExactAt_of_demand_eq_neg_price_fixedMode`,
  `exists_not_isSocExactAt_of_demand_eq_neg_price`.
- **A priori exactness criteria**: `aPrioriMaxNegProd`, `aPrioriRawNegProd`,
  `aPrioriRawNegProd_le_aPrioriMaxNegProd`, `isSocExactOn_of_aPrioriMaxNegProd_lt_fixedMode`,
  `isSocExactOn_of_aPrioriMaxNegProd_lt`,
  `isSocExactOn_of_aPrioriMaxNegProd_add_minLoad_le_fixedMode`,
  `isSocExactOn_of_aPrioriMaxNegProd_add_minLoad_le`,
  `isSocExactOn_of_aPrioriMaxNegProd_add_card_minLoad_le_fixedMode`,
  `isSocExactOn_of_aPrioriMaxNegProd_add_card_minLoad_le`.

## Source correspondence

Corresponds to `03A_Tightness.tex` and `Appendix_proofs.tex` (`arXiv:2306.10951v2`):
- Theorem 3 (Section 4, `03A_Tightness.tex:24–26`; Appendix A.3, `Appendix_proofs.tex:49–52`):
  `onPower_eq_powerCap_of_neg_price`, `exists_not_isSocExactAt_of_neg_price`,
  `exists_not_isSocExactAt_of_demand_eq_neg_price`.
- Equation `(9)` a priori exactness condition (Section 4, `03A_Tightness.tex:35–39`):
  `aPrioriMaxNegProd`, `aPrioriRawNegProd`, `isSocExactOn_of_aPrioriMaxNegProd_lt`,
  `isSocExactOn_of_aPrioriMaxNegProd_add_minLoad_le`,
  `isSocExactOn_of_aPrioriMaxNegProd_add_card_minLoad_le`.

## Formalization notes

See `README.md#formalization-notes` and `Papers/arxiv_2306_10951/Witnesses.lean` for the
boundary analysis of Theorem 3 (exact capacity saturation and `\lambda_t = 0` vs `\lambda_t < 0`)
and Equation `(9)` (unclipped negative `C < 0` summands at low/zero wind hours) and the sharp
amended formulations proved below under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2306_10951

/-! ### Negative-price upper-bound saturation and active-sum inexactness -/

section NegativePriceInexactness

variable {T : ℕ} {N : Type*}

/-- Optimal upper-bound saturation at strictly negative prices (fixed-mode): if `\lambda_t < 0`,
`z^{\mathrm{on}}_t = 1`, and `curve.eval` is monotone on `[\widetilde{p}_t, \overline{P}_t]`,
then `\widetilde{p}_t = \overline{P}_t`. -/
theorem onPower_eq_powerCap_of_neg_price_fixedMode {plant : HybridPlant T N}
    {curve : QuadraticCurve} {z : ElectrolyzerModes T} {x : PlantDispatch T}
    {onPower : Fin T → ℝ} {t : Fin T}
    (hopt : IsHypSocOptimalFixedMode plant curve z x onPower)
    (hprice : plant.powerPrice t < 0) (hon : z.on t = 1)
    (hmono : MonotoneOn curve.eval (Set.Icc (onPower t) (plant.powerCap t))) :
    onPower t = plant.powerCap t := by
  classical
  rw [isHypSocOptimalFixedMode_iff, mem_hypSocFixedModeFeasibleSet_iff] at hopt
  rcases hopt with ⟨⟨hx, hz, hsoc⟩, hmax⟩
  dsimp only at hx hz hsoc
  have hsb0 : z.sb t = 0 := (hz.off_and_sb_eq_zero_of_on hon).2
  have helec : x.elecPower t = onPower t := by
    have := (isHypSocFeasible_iff.mp hsoc).2.2 t
    rwa [hsb0, mul_zero, add_zero] at this
  have hbounds := (isHypSocFeasible_iff.mp hsoc).2.1 t
  rw [hon, mul_one, mul_one] at hbounds
  have hle_cap : onPower t ≤ plant.powerCap t := by
    rw [HybridPlant.powerCap_apply]
    exact le_min (helec ▸ hx.elecPower_le_wind t) hbounds.2
  refine le_antisymm hle_cap ?_
  by_contra hlt_cap
  push Not at hlt_cap
  let δ : ℝ := plant.powerCap t - onPower t
  have hδ_pos : 0 < δ := sub_pos.mpr hlt_cap
  have hx' := isPlantFeasible_iff.mp hx
  have hgrid : 0 ≤ x.gridPower t - δ := by
    have h1 : x.gridPower t - δ = plant.wind t - plant.powerCap t := by linarith [hx'.1 t, helec]
    rw [h1, HybridPlant.powerCap_apply]
    linarith [min_le_left (plant.wind t) plant.maxPower]
  have hmin : plant.minPower ≤ onPower t + δ := by linarith [hbounds.1]
  have hmax_le : onPower t + δ ≤ plant.maxPower := by
    have : onPower t + δ = plant.powerCap t := by dsimp [δ]; ring
    rw [this, HybridPlant.powerCap_apply]
    exact min_le_right _ _
  have heval : x.hydrogen t ≤ curve.eval (onPower t + δ) := by
    have hcap_eq : onPower t + δ = plant.powerCap t := by dsimp [δ]; ring
    have heval_le := hmono ⟨le_rfl, hle_cap⟩ ⟨hle_cap, le_rfl⟩ hle_cap
    have hle := (isHypSocFeasible_iff.mp hsoc).1 t
    rw [hon, mul_one] at hle
    rw [hcap_eq]
    exact hle.trans (by simpa [QuadraticCurve.eval_apply] using heval_le)
  have hfeas' :=
    mem_hypSocFixedModeFeasibleSet_shift_power hx hz hsoc hon hgrid hmin hmax_le heval
  have hprof_le : profit plant
      ⟨fun t1 ↦ if t1 = t then x.gridPower t1 - δ else x.gridPower t1,
        fun t1 ↦ if t1 = t then x.elecPower t1 + δ else x.elecPower t1, x.hydrogen⟩ z ≤
      profit plant x z := hmax hfeas'
  have hprof_eq := profit_shift_grid_elec plant x z t δ
  have hpos : 0 < -(δ * plant.powerPrice t) :=
    neg_pos.mpr (mul_neg_of_pos_of_neg hδ_pos hprice)
  linarith

/-- Optimal upper-bound saturation at strictly negative prices (global). -/
theorem onPower_eq_powerCap_of_neg_price {plant : HybridPlant T N} {curve : QuadraticCurve}
    {x : PlantDispatch T} {onPower : Fin T → ℝ} {z : ElectrolyzerModes T} {t : Fin T}
    (hopt : IsHypSocOptimal plant curve x onPower z)
    (hprice : plant.powerPrice t < 0) (hon : z.on t = 1)
    (hmono : MonotoneOn curve.eval (Set.Icc (onPower t) (plant.powerCap t))) :
    onPower t = plant.powerCap t :=
  onPower_eq_powerCap_of_neg_price_fixedMode hopt.to_fixedMode hprice hon hmono

/-- Corollary of optimal upper-bound saturation when `curve.eval` is monotone on
`[P^{\mathrm{min}}, P^{\mathrm{max}}]` (fixed-mode). -/
theorem onPower_eq_powerCap_of_neg_price_of_monotoneOn_fixedMode {plant : HybridPlant T N}
    {curve : QuadraticCurve} {z : ElectrolyzerModes T} {x : PlantDispatch T}
    {onPower : Fin T → ℝ} {t : Fin T}
    (hopt : IsHypSocOptimalFixedMode plant curve z x onPower)
    (hprice : plant.powerPrice t < 0) (hon : z.on t = 1)
    (hmono : MonotoneOn curve.eval (Set.Icc plant.minPower plant.maxPower)) :
    onPower t = plant.powerCap t := by
  have hsoc := (isHypSocOptimalFixedMode_iff.mp hopt).1
  rw [mem_hypSocFixedModeFeasibleSet_iff, isHypSocFeasible_iff] at hsoc
  have hp_min : plant.minPower ≤ onPower t := by
    have := (hsoc.2.2.2.1 t).1
    rwa [hon, mul_one] at this
  have hcap_max : plant.powerCap t ≤ plant.maxPower := by
    rw [HybridPlant.powerCap_apply]
    exact min_le_right _ _
  have hsub : Set.Icc (onPower t) (plant.powerCap t) ⊆ Set.Icc plant.minPower plant.maxPower :=
    fun _ hu ↦ ⟨hp_min.trans hu.1, hu.2.trans hcap_max⟩
  exact onPower_eq_powerCap_of_neg_price_fixedMode hopt hprice hon (hmono.mono hsub)

/-- Corollary of optimal upper-bound saturation when `curve.eval` is monotone on
`[P^{\mathrm{min}}, P^{\mathrm{max}}]` (global). -/
theorem onPower_eq_powerCap_of_neg_price_of_monotoneOn {plant : HybridPlant T N}
    {curve : QuadraticCurve} {x : PlantDispatch T} {onPower : Fin T → ℝ}
    {z : ElectrolyzerModes T} {t : Fin T}
    (hopt : IsHypSocOptimal plant curve x onPower z)
    (hprice : plant.powerPrice t < 0) (hon : z.on t = 1)
    (hmono : MonotoneOn curve.eval (Set.Icc plant.minPower plant.maxPower)) :
    onPower t = plant.powerCap t :=
  onPower_eq_powerCap_of_neg_price_of_monotoneOn_fixedMode hopt.to_fixedMode hprice hon hmono

/-- On any subset `T_neg` of strictly negative electricity prices where total realized hydrogen
is strictly below the sum of active capacity evaluations, there exists an active step `t ∈ T_neg`
at which the conic production relaxation is strictly inexact (fixed-mode). -/
theorem exists_not_isSocExactAt_of_neg_price_fixedMode {plant : HybridPlant T N}
    {curve : QuadraticCurve} {z : ElectrolyzerModes T} {x : PlantDispatch T}
    {onPower : Fin T → ℝ} {T_neg : Finset (Fin T)}
    (hopt : IsHypSocOptimalFixedMode plant curve z x onPower)
    (hprice : ∀ t ∈ T_neg, plant.powerPrice t < 0)
    (hmono : MonotoneOn curve.eval (Set.Icc plant.minPower plant.maxPower))
    (hlt :
      ∑ t ∈ T_neg, x.hydrogen t <
        ∑ t ∈ T_neg.filter (fun t ↦ z.on t = 1), curve.eval (plant.powerCap t)) :
    ∃ t ∈ T_neg,
      z.on t = 1 ∧ ¬ IsSocExactAt curve x z onPower t ∧
        x.hydrogen t < curve.eval (onPower t) := by
  classical
  have hopt' := hopt
  rw [isHypSocOptimalFixedMode_iff, mem_hypSocFixedModeFeasibleSet_iff] at hopt'
  rcases hopt' with ⟨⟨hx, hz, hsoc⟩, _⟩
  dsimp only at hx hz hsoc
  let I_on := T_neg.filter (fun t ↦ z.on t = 1)
  have hsum_eq := sum_filter_on_hydrogen hx hz hsoc T_neg
  have hex : ∃ t ∈ I_on, x.hydrogen t < curve.eval (plant.powerCap t) := by
    by_contra hnone
    push Not at hnone
    have hge_sum : ∑ t ∈ I_on, curve.eval (plant.powerCap t) ≤ ∑ t ∈ I_on, x.hydrogen t :=
      Finset.sum_le_sum hnone
    linarith
  obtain ⟨t, ht_on, ht_lt⟩ := hex
  have ht_mem := Finset.mem_filter.mp ht_on
  have hcap := onPower_eq_powerCap_of_neg_price_of_monotoneOn_fixedMode hopt
    (hprice t ht_mem.1) ht_mem.2 hmono
  rw [← hcap] at ht_lt
  refine ⟨t, ht_mem.1, ht_mem.2, ?_, ht_lt⟩
  intro hexact
  rw [isSocExactAt_iff, ht_mem.2, mul_one] at hexact
  simp only [QuadraticCurve.eval_apply] at ht_lt
  linarith

/-- Global `IsHypSocOptimal` version of strict negative-price inexactness. -/
theorem exists_not_isSocExactAt_of_neg_price {plant : HybridPlant T N} {curve : QuadraticCurve}
    {x : PlantDispatch T} {onPower : Fin T → ℝ} {z : ElectrolyzerModes T}
    {T_neg : Finset (Fin T)}
    (hopt : IsHypSocOptimal plant curve x onPower z)
    (hprice : ∀ t ∈ T_neg, plant.powerPrice t < 0)
    (hmono : MonotoneOn curve.eval (Set.Icc plant.minPower plant.maxPower))
    (hlt :
      ∑ t ∈ T_neg, x.hydrogen t <
        ∑ t ∈ T_neg.filter (fun t ↦ z.on t = 1), curve.eval (plant.powerCap t)) :
    ∃ t ∈ T_neg,
      z.on t = 1 ∧ ¬ IsSocExactAt curve x z onPower t ∧
        x.hydrogen t < curve.eval (onPower t) :=
  exists_not_isSocExactAt_of_neg_price_fixedMode hopt.to_fixedMode hprice hmono hlt

/-- When hydrogen production over `T_neg ⊆ plant.subperiod n` equals `plant.maxDemand n` and is
strictly less than the active capacity sum over `T_neg`, the sub-period demand constraint is
binding and the conic relaxation is strictly inexact at some active step `t ∈ T_neg`
(fixed-mode). -/
theorem exists_not_isSocExactAt_of_demand_eq_neg_price_fixedMode {plant : HybridPlant T N}
    {curve : QuadraticCurve} {z : ElectrolyzerModes T} {x : PlantDispatch T}
    {onPower : Fin T → ℝ} {n : N} {T_neg : Finset (Fin T)}
    (hopt : IsHypSocOptimalFixedMode plant curve z x onPower)
    (hsub : T_neg ⊆ plant.subperiod n)
    (hprice : ∀ t ∈ T_neg, plant.powerPrice t < 0)
    (hmono : MonotoneOn curve.eval (Set.Icc plant.minPower plant.maxPower))
    (hdem_neg : ∑ t ∈ T_neg, x.hydrogen t = plant.maxDemand n)
    (hlt_cap :
      plant.maxDemand n <
        ∑ t ∈ T_neg.filter (fun t ↦ z.on t = 1), curve.eval (plant.powerCap t)) :
    ∑ t ∈ plant.subperiod n, x.hydrogen t = plant.maxDemand n ∧
      ∃ t ∈ T_neg,
        z.on t = 1 ∧ ¬ IsSocExactAt curve x z onPower t ∧
          x.hydrogen t < curve.eval (onPower t) := by
  have hx := isPlantFeasible_iff.mp (mem_hypSocFixedModeFeasibleSet_iff.mp
    (isHypSocOptimalFixedMode_iff.mp hopt).1).1
  have hle_sub : ∑ t ∈ plant.subperiod n, x.hydrogen t ≤ plant.maxDemand n := hx.2.2.1 n
  have hle_neg : ∑ t ∈ T_neg, x.hydrogen t ≤ ∑ t ∈ plant.subperiod n, x.hydrogen t :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ hx.2.2.2 _
  refine ⟨le_antisymm hle_sub (hdem_neg ▸ hle_neg), ?_⟩
  exact exists_not_isSocExactAt_of_neg_price_fixedMode hopt hprice hmono (hdem_neg ▸ hlt_cap)

/-- Global `IsHypSocOptimal` demand-binding corollary for strict negative-price inexactness. -/
theorem exists_not_isSocExactAt_of_demand_eq_neg_price {plant : HybridPlant T N}
    {curve : QuadraticCurve} {x : PlantDispatch T} {onPower : Fin T → ℝ}
    {z : ElectrolyzerModes T} {n : N} {T_neg : Finset (Fin T)}
    (hopt : IsHypSocOptimal plant curve x onPower z)
    (hsub : T_neg ⊆ plant.subperiod n)
    (hprice : ∀ t ∈ T_neg, plant.powerPrice t < 0)
    (hmono : MonotoneOn curve.eval (Set.Icc plant.minPower plant.maxPower))
    (hdem_neg : ∑ t ∈ T_neg, x.hydrogen t = plant.maxDemand n)
    (hlt_cap :
      plant.maxDemand n <
        ∑ t ∈ T_neg.filter (fun t ↦ z.on t = 1), curve.eval (plant.powerCap t)) :
    ∑ t ∈ plant.subperiod n, x.hydrogen t = plant.maxDemand n ∧
      ∃ t ∈ T_neg,
        z.on t = 1 ∧ ¬ IsSocExactAt curve x z onPower t ∧
          x.hydrogen t < curve.eval (onPower t) :=
  exists_not_isSocExactAt_of_demand_eq_neg_price_fixedMode hopt.to_fixedMode hsub hprice hmono
    hdem_neg hlt_cap

end NegativePriceInexactness

/-! ### Repaired A Priori Exactness Criteria -/

section APrioriCondition

variable {T : ℕ} {N : Type*}

/-- Clipped a priori upper bound on hydrogen production during non-positive electricity price
hours of sub-period `n`: `\sum_{t \in \mathcal{T}_n^-} \max(0, A \overline{P}_t^2 +
B \overline{P}_t + C)`. -/
noncomputable def aPrioriMaxNegProd (plant : HybridPlant T N) (curve : QuadraticCurve)
    (n : N) : ℝ :=
  ∑ t ∈ plant.nonposPriceSteps n, max 0 (curve.eval (plant.powerCap t))

lemma aPrioriMaxNegProd_def (plant : HybridPlant T N) (curve : QuadraticCurve) (n : N) :
    aPrioriMaxNegProd plant curve n =
      ∑ t ∈ plant.nonposPriceSteps n, max 0 (curve.eval (plant.powerCap t)) := by rfl

@[simp, grind =]
lemma aPrioriMaxNegProd_apply (plant : HybridPlant T N) (curve : QuadraticCurve) (n : N) :
    aPrioriMaxNegProd plant curve n =
      ∑ t ∈ plant.nonposPriceSteps n, max 0 (curve.eval (plant.powerCap t)) := by rfl

/-- Raw a priori non-positive-price production sum
`\sum_{t \in \mathcal{T}_n^-} (A \overline{P}_t^2 + B \overline{P}_t + C)` without clipping
negative values at zero. -/
noncomputable def aPrioriRawNegProd (plant : HybridPlant T N) (curve : QuadraticCurve)
    (n : N) : ℝ :=
  ∑ t ∈ plant.nonposPriceSteps n, curve.eval (plant.powerCap t)

lemma aPrioriRawNegProd_def (plant : HybridPlant T N) (curve : QuadraticCurve) (n : N) :
    aPrioriRawNegProd plant curve n =
      ∑ t ∈ plant.nonposPriceSteps n, curve.eval (plant.powerCap t) := by rfl

@[simp, grind =]
lemma aPrioriRawNegProd_apply (plant : HybridPlant T N) (curve : QuadraticCurve) (n : N) :
    aPrioriRawNegProd plant curve n =
      ∑ t ∈ plant.nonposPriceSteps n, curve.eval (plant.powerCap t) := by rfl

/-- The clipped upper bound dominates the unclipped raw sum. -/
theorem aPrioriRawNegProd_le_aPrioriMaxNegProd (plant : HybridPlant T N) (curve : QuadraticCurve)
    (n : N) :
    aPrioriRawNegProd plant curve n ≤ aPrioriMaxNegProd plant curve n := by
  rw [aPrioriRawNegProd_apply, aPrioriMaxNegProd_apply]
  exact Finset.sum_le_sum fun _ _ ↦ le_max_right _ _

private lemma hydrogen_le_eval_powerCap {plant : HybridPlant T N} {curve : QuadraticCurve}
    {x : PlantDispatch T} {z : ElectrolyzerModes T} {onPower : Fin T → ℝ}
    (hx : IsPlantFeasible plant x) (hz : IsModeFeasible plant x z)
    (hsoc : IsHypSocFeasible plant curve x z onPower)
    (hmono : MonotoneOn curve.eval (Set.Icc plant.minPower plant.maxPower))
    {t : Fin T} (hon1 : z.on t = 1) :
    x.hydrogen t ≤ curve.eval (plant.powerCap t) := by
  have hsb0 : z.sb t = 0 := (hz.off_and_sb_eq_zero_of_on hon1).2
  have helec : x.elecPower t = onPower t := by
    have := (isHypSocFeasible_iff.mp hsoc).2.2 t
    rwa [hsb0, mul_zero, add_zero] at this
  have hbounds := (isHypSocFeasible_iff.mp hsoc).2.1 t
  rw [hon1, mul_one, mul_one] at hbounds
  have hle_cap : onPower t ≤ plant.powerCap t := by
    rw [HybridPlant.powerCap_apply]
    exact le_min (helec ▸ hx.elecPower_le_wind t) hbounds.2
  have hcap_max : plant.powerCap t ≤ plant.maxPower := by
    rw [HybridPlant.powerCap_apply]
    exact min_le_right _ _
  have heval_le : curve.eval (onPower t) ≤ curve.eval (plant.powerCap t) :=
    hmono hbounds ⟨hbounds.1.trans hle_cap, hcap_max⟩ hle_cap
  have hle := (isHypSocFeasible_iff.mp hsoc).1 t
  rw [hon1, mul_one] at hle
  exact hle.trans (by simpa [QuadraticCurve.eval_apply] using heval_le)

private lemma hydrogen_le_max_zero_eval_powerCap {plant : HybridPlant T N} {curve : QuadraticCurve}
    {x : PlantDispatch T} {z : ElectrolyzerModes T} {onPower : Fin T → ℝ}
    (hx : IsPlantFeasible plant x) (hz : IsModeFeasible plant x z)
    (hsoc : IsHypSocFeasible plant curve x z onPower)
    (hmono : MonotoneOn curve.eval (Set.Icc plant.minPower plant.maxPower)) (t : Fin T) :
    x.hydrogen t ≤ max 0 (curve.eval (plant.powerCap t)) := by
  have hbin := (isModeFeasible_iff.mp hz).2.2.2.2.2 t
  rcases (Optimization.isBinary_iff _).mp hbin.1 with hon0 | hon1
  · rw [(isSocExactAt_of_on_eq_zero hx hsoc hon0).2.2.1]
    exact le_max_left _ _
  · exact (hydrogen_le_eval_powerCap hx hz hsoc hmono hon1).trans (le_max_right _ _)

private lemma sum_nonposPriceSteps_hydrogen_le_aPrioriMaxNegProd {plant : HybridPlant T N}
    {curve : QuadraticCurve} {x : PlantDispatch T} {z : ElectrolyzerModes T}
    {onPower : Fin T → ℝ}
    (hx : IsPlantFeasible plant x) (hz : IsModeFeasible plant x z)
    (hsoc : IsHypSocFeasible plant curve x z onPower)
    (hmono : MonotoneOn curve.eval (Set.Icc plant.minPower plant.maxPower)) (n : N) :
    ∑ t ∈ plant.nonposPriceSteps n, x.hydrogen t ≤ aPrioriMaxNegProd plant curve n := by
  rw [aPrioriMaxNegProd_apply]
  exact Finset.sum_le_sum fun t _ ↦ hydrogen_le_max_zero_eval_powerCap hx hz hsoc hmono t

/-- Under fixed operational modes, if `aPrioriMaxNegProd plant curve n < plant.maxDemand n`,
`curve.eval` is monotone on `[P^{\mathrm{min}}, P^{\mathrm{max}}]`, and every active
positive-price step in `subperiod n` operates strictly above `P^{\mathrm{min}}`, then the conic
relaxation is exact on `plant.subperiod n`. -/
theorem isSocExactOn_of_aPrioriMaxNegProd_lt_fixedMode {plant : HybridPlant T N}
    {curve : QuadraticCurve} {z : ElectrolyzerModes T} {x : PlantDispatch T}
    {onPower : Fin T → ℝ} {n : N}
    (hopt : IsHypSocOptimalFixedMode plant curve z x onPower)
    (hlt : aPrioriMaxNegProd plant curve n < plant.maxDemand n)
    (hmono : MonotoneOn curve.eval (Set.Icc plant.minPower plant.maxPower))
    (hmin :
      ∀ t ∈ plant.subperiod n \ plant.nonposPriceSteps n,
        z.on t = 1 → plant.minPower < onPower t) :
    IsSocExactOn curve x z onPower (plant.subperiod n) := by
  classical
  have hopt' := hopt
  rw [isHypSocOptimalFixedMode_iff, mem_hypSocFixedModeFeasibleSet_iff] at hopt'
  rcases hopt' with ⟨⟨hx, hz, hsoc⟩, _⟩
  dsimp only at hx hz hsoc
  have hdem_le := (isPlantFeasible_iff.mp hx).2.2.1 n
  rcases lt_or_eq_of_le hdem_le with hdem_lt | hdem_eq
  · exact isSocExactOn_of_demand_lt_fixedMode hopt hdem_lt
  rw [isSocExactOn_iff]
  intro τ hτ
  by_cases hτ_neg : τ ∈ plant.nonposPriceSteps n
  · have hsum_neg_le := sum_nonposPriceSteps_hydrogen_le_aPrioriMaxNegProd hx hz hsoc hmono n
    have hsplit :
        ∑ t ∈ plant.subperiod n \ plant.nonposPriceSteps n, x.hydrogen t +
            ∑ t ∈ plant.nonposPriceSteps n, x.hydrogen t =
          ∑ t ∈ plant.subperiod n, x.hydrogen t :=
      Finset.sum_sdiff (plant.nonposPriceSteps_subset_subperiod n)
    have hpos_sum : 0 < ∑ t ∈ plant.subperiod n \ plant.nonposPriceSteps n, x.hydrogen t := by
      linarith
    have hex_pos : ∃ t2 ∈ plant.subperiod n \ plant.nonposPriceSteps n, 0 < x.hydrogen t2 := by
      by_contra hnone
      push Not at hnone
      have hle0 := Finset.sum_nonpos hnone
      linarith
    obtain ⟨t2, ht2_diff, ht2_pos⟩ := hex_pos
    have ht2_mem := Finset.mem_sdiff.mp ht2_diff
    have ht2_price : 0 < plant.powerPrice t2 := by
      by_contra hle0
      push Not at hle0
      exact ht2_mem.2 (HybridPlant.mem_nonposPriceSteps.mpr ⟨ht2_mem.1, hle0⟩)
    have hon2 : z.on t2 = 1 := by
      have hbin := (isModeFeasible_iff.mp hz).2.2.2.2.2 t2
      rcases (Optimization.isBinary_iff _).mp hbin.1 with hon0 | hon1
      · have hzero := (isSocExactAt_of_on_eq_zero hx hsoc hon0).2.2.1
        linarith
      · exact hon1
    have hne : t2 ≠ τ := fun h ↦ ht2_mem.2 (h ▸ hτ_neg)
    exact isSocExactAt_of_exists_pos_price_interior_fixedMode hopt
      (curve.strictMonoOn_of_monotoneOn hmono) hτ ht2_mem.1 hne ht2_price hon2
      (hmin t2 ht2_diff hon2) ht2_pos
  · have hτ_diff := Finset.mem_sdiff.mpr ⟨hτ, hτ_neg⟩
    have hτ_price : 0 < plant.powerPrice τ := by
      by_contra hle0
      push Not at hle0
      exact hτ_neg (HybridPlant.mem_nonposPriceSteps.mpr ⟨hτ, hle0⟩)
    exact isSocExactAt_of_pos_price_of_minPower_lt_fixedMode hopt hτ_price (hmin τ hτ_diff)

/-- Global `IsHypSocOptimal` version of the a priori exactness condition under interior positive
price load. -/
theorem isSocExactOn_of_aPrioriMaxNegProd_lt {plant : HybridPlant T N} {curve : QuadraticCurve}
    {x : PlantDispatch T} {onPower : Fin T → ℝ} {z : ElectrolyzerModes T} {n : N}
    (hopt : IsHypSocOptimal plant curve x onPower z)
    (hlt : aPrioriMaxNegProd plant curve n < plant.maxDemand n)
    (hmono : MonotoneOn curve.eval (Set.Icc plant.minPower plant.maxPower))
    (hmin :
      ∀ t ∈ plant.subperiod n \ plant.nonposPriceSteps n,
        z.on t = 1 → plant.minPower < onPower t) :
    IsSocExactOn curve x z onPower (plant.subperiod n) :=
  isSocExactOn_of_aPrioriMaxNegProd_lt_fixedMode hopt.to_fixedMode hlt hmono hmin

/-- When `aPrioriMaxNegProd` plus the active positive-price minimum-load production does not
exceed `plant.maxDemand n` (under `StrictMonoOn` and `0 ≤ curve.eval P^{\mathrm{min}}`), the
conic relaxation is exact on `plant.subperiod n` (fixed-mode). -/
theorem isSocExactOn_of_aPrioriMaxNegProd_add_minLoad_le_fixedMode {plant : HybridPlant T N}
    {curve : QuadraticCurve} {z : ElectrolyzerModes T} {x : PlantDispatch T}
    {onPower : Fin T → ℝ} {n : N}
    (hopt : IsHypSocOptimalFixedMode plant curve z x onPower)
    (hmono : StrictMonoOn curve.eval (Set.Icc plant.minPower plant.maxPower))
    (hmin_nn : 0 ≤ curve.eval plant.minPower)
    (hsuff :
      aPrioriMaxNegProd plant curve n +
          ∑ _t ∈ (plant.subperiod n \ plant.nonposPriceSteps n).filter (fun t ↦ z.on t = 1),
            curve.eval plant.minPower ≤
        plant.maxDemand n) :
    IsSocExactOn curve x z onPower (plant.subperiod n) := by
  classical
  have hopt' := hopt
  rw [isHypSocOptimalFixedMode_iff, mem_hypSocFixedModeFeasibleSet_iff] at hopt'
  rcases hopt' with ⟨⟨hx, hz, hsoc⟩, _⟩
  dsimp only at hx hz hsoc
  have hdem_le := (isPlantFeasible_iff.mp hx).2.2.1 n
  rcases lt_or_eq_of_le hdem_le with hdem_lt | hdem_eq
  · exact isSocExactOn_of_demand_lt_fixedMode hopt hdem_lt
  let I_pos_on := (plant.subperiod n \ plant.nonposPriceSteps n).filter (fun t ↦ z.on t = 1)
  have hsum_pos_eq :=
    sum_filter_on_hydrogen hx hz hsoc (plant.subperiod n \ plant.nonposPriceSteps n)
  have hsplit :
      ∑ t ∈ I_pos_on, x.hydrogen t + ∑ t ∈ plant.nonposPriceSteps n, x.hydrogen t =
        plant.maxDemand n := by
    rw [hsum_pos_eq, Finset.sum_sdiff (plant.nonposPriceSteps_subset_subperiod n), hdem_eq]
  have hsum_neg_le :=
    sum_nonposPriceSteps_hydrogen_le_aPrioriMaxNegProd hx hz hsoc hmono.monotoneOn n
  have hpos_sum_ge :
      ∑ _t ∈ I_pos_on, curve.eval plant.minPower ≤ ∑ t ∈ I_pos_on, x.hydrogen t := by
    linarith
  have hex_shift :
      ∀ {τ : Fin T}, τ ∈ plant.subperiod n → ¬ IsSocExactAt curve x z onPower τ →
        (∃ t2 ∈ I_pos_on, curve.eval plant.minPower < x.hydrogen t2) → False := by
    intro τ hτ hinexact ⟨t2, ht2_on, ht2_gt⟩
    have ht2_diff := (Finset.mem_filter.mp ht2_on).1
    have hon2 := (Finset.mem_filter.mp ht2_on).2
    have ht2_mem := Finset.mem_sdiff.mp ht2_diff
    have ht2_price : 0 < plant.powerPrice t2 := by
      by_contra hle0
      push Not at hle0
      exact ht2_mem.2 (HybridPlant.mem_nonposPriceSteps.mpr ⟨ht2_mem.1, hle0⟩)
    have hbounds2 := (isHypSocFeasible_iff.mp hsoc).2.1 t2
    rw [hon2, mul_one, mul_one] at hbounds2
    have heval2_gt : curve.eval plant.minPower < curve.eval (onPower t2) := by
      have hle := (isHypSocFeasible_iff.mp hsoc).1 t2
      rw [hon2, mul_one] at hle
      exact lt_of_lt_of_le ht2_gt (by simpa [QuadraticCurve.eval_apply] using hle)
    have hmin_lt2 : plant.minPower < onPower t2 :=
      lt_of_le_of_ne hbounds2.1 fun h ↦ by rw [← h] at heval2_gt; exact lt_irrefl _ heval2_gt
    have hne : t2 ≠ τ := fun h ↦ by
      subst h
      exact hinexact (isSocExactAt_of_pos_price_of_minPower_lt_fixedMode hopt ht2_price
        (fun _ ↦ hmin_lt2))
    exact hinexact (isSocExactAt_of_exists_pos_price_interior_fixedMode hopt hmono hτ ht2_mem.1
      hne ht2_price hon2 hmin_lt2 (lt_of_le_of_lt hmin_nn ht2_gt))
  rw [isSocExactOn_iff]
  intro τ hτ
  by_contra hinexact
  have hon_τ : z.on τ = 1 := by
    have hbin := (isModeFeasible_iff.mp hz).2.2.2.2.2 τ
    rcases (Optimization.isBinary_iff _).mp hbin.1 with hon0 | hon1
    · exact False.elim (hinexact (isSocExactAt_of_on_eq_zero hx hsoc hon0).2.2.2)
    · exact hon1
  by_cases hτ_neg : τ ∈ plant.nonposPriceSteps n
  · have hτ_lt_max : x.hydrogen τ < max 0 (curve.eval (plant.powerCap τ)) := by
      have hbounds_τ := (isHypSocFeasible_iff.mp hsoc).2.1 τ
      rw [hon_τ, mul_one, mul_one] at hbounds_τ
      have hsb0 : z.sb τ = 0 := (hz.off_and_sb_eq_zero_of_on hon_τ).2
      have helec : x.elecPower τ = onPower τ := by
        have := (isHypSocFeasible_iff.mp hsoc).2.2 τ; rwa [hsb0, mul_zero, add_zero] at this
      have hle_cap : onPower τ ≤ plant.powerCap τ := by
        rw [HybridPlant.powerCap_apply]
        exact le_min (helec ▸ hx.elecPower_le_wind τ) hbounds_τ.2
      have hcap_max : plant.powerCap τ ≤ plant.maxPower := by
        rw [HybridPlant.powerCap_apply]; exact min_le_right _ _
      have heval_le : curve.eval (onPower τ) ≤ curve.eval (plant.powerCap τ) :=
        hmono.monotoneOn hbounds_τ ⟨hbounds_τ.1.trans hle_cap, hcap_max⟩ hle_cap
      have hlt_eval : x.hydrogen τ < curve.eval (onPower τ) := by
        have hle := (isHypSocFeasible_iff.mp hsoc).1 τ
        rw [hon_τ, mul_one, ← QuadraticCurve.eval_apply] at hle
        refine lt_of_le_of_ne hle fun h ↦ hinexact ?_
        rw [isSocExactAt_iff, hon_τ, mul_one, ← QuadraticCurve.eval_apply]
        exact h
      exact (lt_of_lt_of_le hlt_eval heval_le).trans_le (le_max_right _ _)
    have hneg_lt :
        ∑ t ∈ plant.nonposPriceSteps n, x.hydrogen t < aPrioriMaxNegProd plant curve n := by
      rw [aPrioriMaxNegProd_apply]
      exact Finset.sum_lt_sum
        (fun t _ ↦ hydrogen_le_max_zero_eval_powerCap hx hz hsoc hmono.monotoneOn t)
        ⟨τ, hτ_neg, hτ_lt_max⟩
    have hex_gt : ∃ t2 ∈ I_pos_on, curve.eval plant.minPower < x.hydrogen t2 := by
      by_contra hnone
      push Not at hnone
      have hle_sum : ∑ t ∈ I_pos_on, x.hydrogen t ≤ ∑ _t ∈ I_pos_on, curve.eval plant.minPower :=
        Finset.sum_le_sum hnone
      linarith
    exact hex_shift hτ hinexact hex_gt
  · have hτ_diff := Finset.mem_sdiff.mpr ⟨hτ, hτ_neg⟩
    have hτ_on : τ ∈ I_pos_on := Finset.mem_filter.mpr ⟨hτ_diff, hon_τ⟩
    have hτ_price : 0 < plant.powerPrice τ := by
      by_contra hle0
      push Not at hle0
      exact hτ_neg (HybridPlant.mem_nonposPriceSteps.mpr ⟨hτ, hle0⟩)
    have hbounds_τ := (isHypSocFeasible_iff.mp hsoc).2.1 τ
    rw [hon_τ, mul_one, mul_one] at hbounds_τ
    rcases lt_or_eq_of_le hbounds_τ.1 with hlt_min | heq_min
    · exact hinexact (isSocExactAt_of_pos_price_of_minPower_lt_fixedMode hopt hτ_price
        (fun _ ↦ hlt_min))
    have hh_lt_min : x.hydrogen τ < curve.eval plant.minPower := by
      have hle := (isHypSocFeasible_iff.mp hsoc).1 τ
      rw [hon_τ, mul_one, ← heq_min, ← QuadraticCurve.eval_apply] at hle
      refine lt_of_le_of_ne hle fun h ↦ hinexact ?_
      rw [isSocExactAt_iff, hon_τ, mul_one, ← heq_min, ← QuadraticCurve.eval_apply]
      exact h
    have hex_gt : ∃ t2 ∈ I_pos_on, curve.eval plant.minPower < x.hydrogen t2 := by
      by_contra hnone
      push Not at hnone
      have hlt_sum : ∑ t ∈ I_pos_on, x.hydrogen t < ∑ _t ∈ I_pos_on, curve.eval plant.minPower :=
        Finset.sum_lt_sum hnone ⟨τ, hτ_on, hh_lt_min⟩
      linarith
    exact hex_shift hτ hinexact hex_gt

/-- Global `IsHypSocOptimal` version of the sufficient-demand a priori exactness condition. -/
theorem isSocExactOn_of_aPrioriMaxNegProd_add_minLoad_le {plant : HybridPlant T N}
    {curve : QuadraticCurve} {x : PlantDispatch T} {onPower : Fin T → ℝ}
    {z : ElectrolyzerModes T} {n : N}
    (hopt : IsHypSocOptimal plant curve x onPower z)
    (hmono : StrictMonoOn curve.eval (Set.Icc plant.minPower plant.maxPower))
    (hmin_nn : 0 ≤ curve.eval plant.minPower)
    (hsuff :
      aPrioriMaxNegProd plant curve n +
          ∑ _t ∈ (plant.subperiod n \ plant.nonposPriceSteps n).filter (fun t ↦ z.on t = 1),
            curve.eval plant.minPower ≤
        plant.maxDemand n) :
    IsSocExactOn curve x z onPower (plant.subperiod n) :=
  isSocExactOn_of_aPrioriMaxNegProd_add_minLoad_le_fixedMode hopt.to_fixedMode hmono hmin_nn hsuff

/-- Mode-independent a priori exactness condition (fixed-mode): if `aPrioriMaxNegProd` plus the
number of strictly positive-price hours times `curve.eval P^{\mathrm{min}}` does not exceed
`plant.maxDemand n` (depending solely on `(plant, curve, n)`), then the conic relaxation is
exact on `plant.subperiod n`. -/
theorem isSocExactOn_of_aPrioriMaxNegProd_add_card_minLoad_le_fixedMode {plant : HybridPlant T N}
    {curve : QuadraticCurve} {z : ElectrolyzerModes T} {x : PlantDispatch T}
    {onPower : Fin T → ℝ} {n : N}
    (hopt : IsHypSocOptimalFixedMode plant curve z x onPower)
    (hmono : StrictMonoOn curve.eval (Set.Icc plant.minPower plant.maxPower))
    (hmin_nn : 0 ≤ curve.eval plant.minPower)
    (hsuff :
      aPrioriMaxNegProd plant curve n +
          ((plant.subperiod n \ plant.nonposPriceSteps n).card : ℝ) * curve.eval plant.minPower ≤
        plant.maxDemand n) :
    IsSocExactOn curve x z onPower (plant.subperiod n) := by
  classical
  refine isSocExactOn_of_aPrioriMaxNegProd_add_minLoad_le_fixedMode hopt hmono hmin_nn ?_
  have hsub :
      (plant.subperiod n \ plant.nonposPriceSteps n).filter (fun t ↦ z.on t = 1) ⊆
        plant.subperiod n \ plant.nonposPriceSteps n :=
    Finset.filter_subset _ _
  have hcard :
      (((plant.subperiod n \ plant.nonposPriceSteps n).filter (fun t ↦ z.on t = 1)).card : ℝ) ≤
        ((plant.subperiod n \ plant.nonposPriceSteps n).card : ℝ) :=
    Nat.cast_le.mpr (Finset.card_le_card hsub)
  have hsum :
      ∑ _t ∈ (plant.subperiod n \ plant.nonposPriceSteps n).filter (fun t ↦ z.on t = 1),
          curve.eval plant.minPower =
        (((plant.subperiod n \ plant.nonposPriceSteps n).filter (fun t ↦ z.on t = 1)).card : ℝ) *
          curve.eval plant.minPower := by
    rw [Finset.sum_const, nsmul_eq_mul]
  have hmul :
      (((plant.subperiod n \ plant.nonposPriceSteps n).filter (fun t ↦ z.on t = 1)).card : ℝ) *
          curve.eval plant.minPower ≤
        ((plant.subperiod n \ plant.nonposPriceSteps n).card : ℝ) * curve.eval plant.minPower :=
    mul_le_mul_of_nonneg_right hcard hmin_nn
  linarith

/-- Mode-independent a priori exactness condition at a global `HYP-SOC` optimum. -/
theorem isSocExactOn_of_aPrioriMaxNegProd_add_card_minLoad_le {plant : HybridPlant T N}
    {curve : QuadraticCurve} {x : PlantDispatch T} {onPower : Fin T → ℝ}
    {z : ElectrolyzerModes T} {n : N}
    (hopt : IsHypSocOptimal plant curve x onPower z)
    (hmono : StrictMonoOn curve.eval (Set.Icc plant.minPower plant.maxPower))
    (hmin_nn : 0 ≤ curve.eval plant.minPower)
    (hsuff :
      aPrioriMaxNegProd plant curve n +
          ((plant.subperiod n \ plant.nonposPriceSteps n).card : ℝ) * curve.eval plant.minPower ≤
        plant.maxDemand n) :
    IsSocExactOn curve x z onPower (plant.subperiod n) :=
  isSocExactOn_of_aPrioriMaxNegProd_add_card_minLoad_le_fixedMode hopt.to_fixedMode hmono hmin_nn
    hsuff

end APrioriCondition

end Papers.arxiv_2306_10951
