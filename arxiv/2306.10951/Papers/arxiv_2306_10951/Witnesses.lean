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

public import Papers.arxiv_2306_10951.NegativePrices

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Boundary Counterexamples and Multi-Step Case-Study Witnesses (`arXiv:2306.10951v2`)

Concrete wind–electrolyzer scheduling instances with realistic physical parameters from Enrica
Raheli, Yannick Werner, and Jalal Kazempour, *A Conic Model for Electrolyzer Scheduling*
(`arXiv:2306.10951v2`), establishing genuine-carrier counterexamples (under both `IsHypSocOptimal`
and `IsHypSocOptimalFixedMode`) to the literal boundary statements in Section 4 and multi-step
(`T = 2`) analytical witnesses jointly inhabiting all hypotheses of the repaired theorems.

## Main declarations

- **Reference curve & plant constructor**: `refCurve`, `refCurve_eval_minPower`,
  `refCurve_strictMonoOn`, `refCurve_monotoneOn`, `refCurve_eval_le_twenty_mul`,
  `mkRealisticPlant`, `alwaysOnModes`.
- **Boundary counterexamples**: `lowDemandPosPrice_counterexample`,
  `satCapNegPrice_counterexample`, `zeroPrice_counterexample`,
  `unclippedHeuristic_aPriori_bounds`, `unclippedHeuristic_forall_optimal_not_exact`,
  `unclippedHeuristic_counterexample`.
- **Multi-step case-study witnesses (`T = 2`)**: `negPriceLowWind_witness`,
  `posPriceHighWind_witness`, `posPriceHighWind_exact_of_minPower_lt`,
  `posPriceHighWind_exact_of_minLoad_le`, `mixedPriceHighWind_witness`,
  `mixedPriceHighWind_exact_of_aPrioriMaxNegProd_lt`,
  `mixedPriceHighWind_exact_of_aPrioriMaxNegProd_add_minLoad_le`, `negPriceHighWind_witness`.

## Source correspondence

Corresponds to `03A_Tightness.tex` and `04_Results.tex` (`arXiv:2306.10951v2`): physical
parameters `(0.01, 0.15, 1.0, 2.1, 50)` (Section 5, `04_Results.tex:3`, `mkRealisticPlant`), and
Section 5.1 (`04_Results.tex:7–37`) Cases (a)–(d) (Theorem 1, Theorem 2, Equation `(9)`, and
Theorem 3).

## Formalization notes

Compiling genuine-carrier counterexamples for `README.md#formalization-notes`
(`arXiv:2306.10951v2`): Theorem 2 (Section 4, `03A_Tightness.tex:15–17`) when
`0 < D^{\mathrm{max}}_n < q(P^{\mathrm{min}})` (`lowDemandPosPrice_counterexample`);
Theorem 3 (Section 4, `03A_Tightness.tex:24–26`) at capacity saturation under `\lambda_t < 0` and
below capacity under `\lambda_t = 0` (`satCapNegPrice_counterexample`, `zeroPrice_counterexample`);
and Equation `(9)` (Section 4, `03A_Tightness.tex:35–39`) under zero-wind `C < 0` summands
(`unclippedHeuristic_aPriori_bounds`, `unclippedHeuristic_forall_optimal_not_exact`).
-/

public section

namespace Papers.arxiv_2306_10951

noncomputable section

/-! ### Shared realistic reference curve, plant constructor, and feasibility helpers -/

/-- Reference concave quadratic hydrogen production curve `q(p) = -4 p^2 + 24 p - 1`. -/
def refCurve : QuadraticCurve := ⟨-4, 24, -1, by norm_num, by norm_num, by norm_num⟩

@[simp, grind =] lemma refCurve_quadCoeff : refCurve.quadCoeff = -4 := by rfl
@[simp, grind =] lemma refCurve_linCoeff : refCurve.linCoeff = 24 := by rfl
@[simp, grind =] lemma refCurve_constCoeff : refCurve.constCoeff = -1 := by rfl

/-- Evaluation of `refCurve` at the minimum operating load `3 / 20` equals `251 / 100`. -/
theorem refCurve_eval_minPower : refCurve.eval (3 / 20) = 251 / 100 := by
  norm_num [QuadraticCurve.eval_apply]

/-- The reference quadratic curve `-4 p^2 + 24 p - 1` is strictly increasing on `[3 / 20, 1]`. -/
theorem refCurve_strictMonoOn : StrictMonoOn refCurve.eval (Set.Icc (3 / 20) 1) := by
  intro p₁ hp₁ p₂ hp₂ hlt
  simp only [QuadraticCurve.eval_apply, refCurve_quadCoeff, refCurve_linCoeff, refCurve_constCoeff]
  have hdiff : (-4 * p₂ ^ 2 + 24 * p₂ + -1) - (-4 * p₁ ^ 2 + 24 * p₁ + -1) =
      (p₂ - p₁) * (24 - 4 * (p₁ + p₂)) := by ring
  linarith [mul_pos (sub_pos.mpr hlt) (by linarith [hp₁.2, hp₂.2] : 0 < 24 - 4 * (p₁ + p₂))]

/-- The reference quadratic curve `-4 p^2 + 24 p - 1` is monotone on `[3 / 20, 1]`. -/
theorem refCurve_monotoneOn : MonotoneOn refCurve.eval (Set.Icc (3 / 20) 1) :=
  refCurve_strictMonoOn.monotoneOn

/-- Global linear upper bound `refCurve.eval p ≤ 20 * p` with equality at `p = 1 / 2`. -/
theorem refCurve_eval_le_twenty_mul (p : ℝ) : refCurve.eval p ≤ 20 * p := by
  simp only [QuadraticCurve.eval_apply, refCurve_quadCoeff, refCurve_linCoeff, refCurve_constCoeff]
  nlinarith [sq_nonneg (2 * p - 1)]

/-- Single-subperiod hybrid power plant over horizon `T` with realistic physical parameters
`(1 / 100, 3 / 20, 1, 21 / 10, 50)` and specified wind, electricity price, and demand limit. -/
def mkRealisticPlant (T : ℕ) (wind powerPrice : Fin T → ℝ) (maxDemand : ℝ) :
    HybridPlant T Unit :=
  ⟨fun _ ↦ Finset.univ, fun _ _ h ↦ absurd (Subsingleton.elim _ _) h,
    fun _ ↦ ⟨(), Finset.mem_univ _⟩, wind, powerPrice, 21 / 10, by norm_num, 50,
    fun _ ↦ maxDemand, 1 / 100, 3 / 20, 1⟩

section RealisticPlantSimp
variable {T : ℕ} (w p : Fin T → ℝ) (d : ℝ)
@[simp, grind =] lemma mkRealisticPlant_subperiod (n) :
    (mkRealisticPlant T w p d).subperiod n = Finset.univ := by rfl
@[simp, grind =] lemma mkRealisticPlant_wind (t) : (mkRealisticPlant T w p d).wind t = w t := by rfl
@[simp, grind =] lemma mkRealisticPlant_powerPrice (t) :
    (mkRealisticPlant T w p d).powerPrice t = p t := by rfl
@[simp, grind =] lemma mkRealisticPlant_hydrogenPrice :
    (mkRealisticPlant T w p d).hydrogenPrice = 21 / 10 := by rfl
@[simp, grind =] lemma mkRealisticPlant_startupCost :
    (mkRealisticPlant T w p d).startupCost = 50 := by rfl
@[simp, grind =] lemma mkRealisticPlant_maxDemand (n) :
    (mkRealisticPlant T w p d).maxDemand n = d := by rfl
@[simp, grind =] lemma mkRealisticPlant_standbyPower :
    (mkRealisticPlant T w p d).standbyPower = 1 / 100 := by rfl
@[simp, grind =] lemma mkRealisticPlant_minPower :
    (mkRealisticPlant T w p d).minPower = 3 / 20 := by rfl
@[simp, grind =] lemma mkRealisticPlant_maxPower : (mkRealisticPlant T w p d).maxPower = 1 := by rfl
end RealisticPlantSimp

/-- Always-on operational mode profile `(1, 0, 0, 0)` over horizon `T`. -/
def alwaysOnModes (T : ℕ) : ElectrolyzerModes T := ⟨fun _ ↦ 1, fun _ ↦ 0, fun _ ↦ 0, fun _ ↦ 0⟩

@[simp, grind =] lemma alwaysOnModes_on (T : ℕ) (t : Fin T) : (alwaysOnModes T).on t = 1 := by rfl
@[simp, grind =] lemma alwaysOnModes_off (T : ℕ) (t : Fin T) : (alwaysOnModes T).off t = 0 := by rfl
@[simp, grind =] lemma alwaysOnModes_sb (T : ℕ) (t : Fin T) : (alwaysOnModes T).sb t = 0 := by rfl
@[simp, grind =] lemma alwaysOnModes_su (T : ℕ) (t : Fin T) : (alwaysOnModes T).su t = 0 := by rfl

private lemma filter_alwaysOn_eq {T : ℕ} (s : Finset (Fin T)) :
    s.filter (fun t ↦ (alwaysOnModes T).on t = 1) = s := by ext t; simp

private lemma sum_fin_one (f : Fin 1 → ℝ) : ∑ t : Fin 1, f t = f 0 := by
  have huniv : (Finset.univ : Finset (Fin 1)) = {0} := by ext t; fin_cases t; simp
  rw [huniv, Finset.sum_singleton]

private lemma sum_fin_two (f : Fin 2 → ℝ) : ∑ t : Fin 2, f t = f 0 + f 1 := by
  have huniv : (Finset.univ : Finset (Fin 2)) = insert 0 {1} := by ext t; fin_cases t <;> simp
  rw [huniv, Finset.sum_insert (by simp), Finset.sum_singleton]

private lemma feasible_sum_hydrogen_le {T : ℕ} {w pr : Fin T → ℝ} {d : ℝ}
    {x : PlantDispatch T} {onPower : Fin T → ℝ} {z : ElectrolyzerModes T}
    (hu : (x, onPower, z) ∈ hypSocFeasibleSet (mkRealisticPlant T w pr d) refCurve) :
    ∑ t : Fin T, x.hydrogen t ≤ d := by
  simpa using (isPlantFeasible_iff.mp (mem_hypSocFeasibleSet_iff.mp hu).1).2.2.1 ()

private lemma isHypSocOptimal_of_eq {T : ℕ} {plant : HybridPlant T Unit} {w pr : Fin T → ℝ}
    {d : ℝ} {x x₀ : PlantDispatch T} (hp : plant = mkRealisticPlant T w pr d) (hx : x = x₀)
    (hstep : ∀ t, w t - x₀.gridPower t - x₀.elecPower t = 0 ∧ 0 ≤ x₀.gridPower t ∧
      0 ≤ x₀.hydrogen t ∧ 3 / 20 ≤ x₀.elecPower t ∧ x₀.elecPower t ≤ 1 ∧
      x₀.hydrogen t ≤ refCurve.eval (x₀.elecPower t))
    (hdem : ∑ t : Fin T, x₀.hydrogen t ≤ d)
    (hmax : ∀ x' onPower' z',
      (x', onPower', z') ∈ hypSocFeasibleSet (mkRealisticPlant T w pr d) refCurve →
        ∑ t : Fin T, (x'.gridPower t * pr t + x'.hydrogen t * (21 / 10) - z'.su t * 50) ≤
          ∑ t : Fin T, (x₀.gridPower t * pr t + x₀.hydrogen t * (21 / 10) - 0 * 50)) :
    IsHypSocOptimal plant refCurve x x.elecPower (alwaysOnModes T) := by
  subst hp hx
  rw [isHypSocOptimal_iff]
  refine ⟨mem_hypSocFeasibleSet_iff.mpr
    ⟨isPlantFeasible_iff.mpr ⟨fun t ↦ (hstep t).1, fun t ↦ (hstep t).2.1, fun _ ↦ hdem,
        fun t ↦ (hstep t).2.2.1⟩,
      isModeFeasible_iff.mpr ⟨fun _ ↦ by norm_num, fun t ↦ by simp [(hstep t).2.2.2.2.1],
        fun t ↦ by simp [(hstep t).2.2.2.1], fun _ _ ↦ by norm_num, fun _ ↦ rfl,
        fun _ ↦ ⟨Optimization.isBinary_one, Optimization.isBinary_zero,
          Optimization.isBinary_zero, Optimization.isBinary_zero⟩⟩,
      isHypSocFeasible_iff.mpr
        ⟨fun t ↦ by simpa [QuadraticCurve.eval_apply] using (hstep t).2.2.2.2.2,
          fun t ↦ by simpa using ⟨(hstep t).2.2.2.1, (hstep t).2.2.2.2.1⟩, fun _ ↦ by simp⟩⟩,
    fun ⟨x', onPower', z'⟩ hu ↦ ?_⟩
  dsimp only
  simp only [profit_apply, mkRealisticPlant_powerPrice, mkRealisticPlant_hydrogenPrice,
    mkRealisticPlant_startupCost, alwaysOnModes_su]
  exact hmax x' onPower' z' hu

private lemma realistic_feasible_step_bounds {T : ℕ} {w pr : Fin T → ℝ} {d : ℝ}
    {x : PlantDispatch T} {onPower : Fin T → ℝ} {z : ElectrolyzerModes T}
    (hfeas : (x, onPower, z) ∈ hypSocFeasibleSet (mkRealisticPlant T w pr d) refCurve) (t : Fin T) :
    x.gridPower t = w t - x.elecPower t ∧ 0 ≤ x.gridPower t ∧ 0 ≤ x.elecPower t ∧
      0 ≤ x.hydrogen t ∧ 0 ≤ z.su t ∧ x.hydrogen t ≤ 20 * x.elecPower t ∧
      x.hydrogen t ≤ max 0 (refCurve.eval (min (w t) 1)) := by
  rcases mem_hypSocFeasibleSet_iff.mp hfeas with ⟨hx, hz, hsoc⟩
  dsimp only at hx hz hsoc
  have hx' := isPlantFeasible_iff.mp hx
  have hz' := isModeFeasible_iff.mp hz
  have hsoc' := isHypSocFeasible_iff.mp hsoc
  have hbin := hz'.2.2.2.2.2 t
  have hgrid_eq : x.gridPower t = w t - x.elecPower t := by
    have hb := hx'.1 t; simp only [mkRealisticPlant_wind] at hb; linarith
  rcases (Optimization.isBinary_iff _).mp hbin.1 with hon0 | hon1
  · obtain ⟨_, hp0, hh0, _⟩ := isSocExactAt_of_on_eq_zero hx hsoc hon0
    have helec_nn : 0 ≤ x.elecPower t := by
      have he := hsoc'.2.2 t; simp only [mkRealisticPlant_standbyPower, hp0, zero_add] at he
      linarith [hbin.2.2.1.nonneg]
    exact ⟨hgrid_eq, hx'.2.1 t, helec_nn, hx'.2.2.2 t, hbin.2.2.2.nonneg, by linarith,
      hh0 ▸ le_max_left _ _⟩
  · have hsb0 : z.sb t = 0 := (hz.off_and_sb_eq_zero_of_on hon1).2
    have helec_eq : x.elecPower t = onPower t := by
      have he := hsoc'.2.2 t
      simp only [mkRealisticPlant_standbyPower, hsb0, mul_zero, add_zero] at he; exact he
    have hbounds := hsoc'.2.1 t
    simp only [mkRealisticPlant_minPower, mkRealisticPlant_maxPower, hon1, mul_one] at hbounds
    have hh_eval : x.hydrogen t ≤ refCurve.eval (onPower t) := by
      simpa [QuadraticCurve.eval_apply, hon1] using hsoc'.1 t
    have hle_cap : onPower t ≤ min (w t) 1 :=
      le_min (by linarith [hx'.2.1 t, helec_eq, hgrid_eq]) hbounds.2
    have heval_cap : refCurve.eval (onPower t) ≤ refCurve.eval (min (w t) 1) :=
      refCurve_monotoneOn hbounds ⟨hbounds.1.trans hle_cap, min_le_right _ _⟩ hle_cap
    exact ⟨hgrid_eq, hx'.2.1 t, by linarith [hbounds.1, helec_eq], hx'.2.2.2 t, hbin.2.2.2.nonneg,
      helec_eq ▸ hh_eval.trans (refCurve_eval_le_twenty_mul _),
      (hh_eval.trans heval_cap).trans (le_max_right _ _)⟩

/-! ### Part 1: Genuine-carrier counterexamples for boundary discrepancies -/

section Counterexamples

/-- One-period hybrid plant with positive price `1` and demand `1 < 251 / 100`. -/
def lowDemandPosPricePlant : HybridPlant 1 Unit := mkRealisticPlant 1 (fun _ ↦ 1) (fun _ ↦ 1) 1
lemma lowDemandPosPricePlant_def :
    lowDemandPosPricePlant = mkRealisticPlant 1 (fun _ ↦ 1) (fun _ ↦ 1) 1 := by rfl

/-- Optimal plant dispatch `(17 / 20, 3 / 20, 1)` for `lowDemandPosPricePlant`. -/
def lowDemandPosPriceDispatch : PlantDispatch 1 := ⟨fun _ ↦ 17 / 20, fun _ ↦ 3 / 20, fun _ ↦ 1⟩
lemma lowDemandPosPriceDispatch_def :
    lowDemandPosPriceDispatch = ⟨fun _ ↦ 17 / 20, fun _ ↦ 3 / 20, fun _ ↦ 1⟩ := by rfl

/-- Under strictly positive electricity prices and binding sub-period demand strictly below
`refCurve.eval plant.minPower`, optimal active power sits at `plant.minPower` and the conic
relaxation is strictly inexact at both the global and fixed-mode optima. -/
theorem lowDemandPosPrice_counterexample :
    IsHypSocOptimal lowDemandPosPricePlant refCurve lowDemandPosPriceDispatch
        lowDemandPosPriceDispatch.elecPower (alwaysOnModes 1) ∧
      IsHypSocOptimalFixedMode lowDemandPosPricePlant refCurve (alwaysOnModes 1)
        lowDemandPosPriceDispatch lowDemandPosPriceDispatch.elecPower ∧
      ∑ t ∈ lowDemandPosPricePlant.subperiod (), lowDemandPosPriceDispatch.hydrogen t =
        lowDemandPosPricePlant.maxDemand () ∧
      (∀ t ∈ lowDemandPosPricePlant.subperiod (), 0 < lowDemandPosPricePlant.powerPrice t) ∧
      StrictMonoOn refCurve.eval
        (Set.Icc lowDemandPosPricePlant.minPower lowDemandPosPricePlant.maxPower) ∧
      0 < refCurve.eval lowDemandPosPricePlant.minPower ∧
      ¬ IsSocExactOn refCurve lowDemandPosPriceDispatch (alwaysOnModes 1)
        lowDemandPosPriceDispatch.elecPower (lowDemandPosPricePlant.subperiod ()) := by
  have hopt := isHypSocOptimal_of_eq lowDemandPosPricePlant_def lowDemandPosPriceDispatch_def
    (fun _ ↦ by norm_num [QuadraticCurve.eval_apply]) (by rw [sum_fin_one]) fun x' _ z' hu ↦ by
      obtain ⟨hgrid, _, helec_nn, _, hsu_nn, _, _⟩ := realistic_feasible_step_bounds hu 0
      have hdem : x'.hydrogen 0 ≤ 1 := by simpa [sum_fin_one] using feasible_sum_hydrogen_le hu
      rcases mem_hypSocFeasibleSet_iff.mp hu with ⟨hx', hz', hsoc'⟩
      dsimp only at hx' hz' hsoc'
      have hbin := (isModeFeasible_iff.mp hz').2.2.2.2.2 0
      rw [sum_fin_one, sum_fin_one]
      rcases (Optimization.isBinary_iff _).mp hbin.1 with hon0 | hon1
      · linarith [(isSocExactAt_of_on_eq_zero hx' hsoc' hon0).2.2.1]
      · have hmin := (isModeFeasible_iff.mp hz').2.2.1 0
        rw [mkRealisticPlant_minPower, mkRealisticPlant_standbyPower, hon1, mul_one] at hmin
        linarith [hbin.2.2.1.nonneg]
  refine ⟨hopt, hopt.to_fixedMode,
    by rw [lowDemandPosPricePlant_def, lowDemandPosPriceDispatch_def]; simp,
    by rw [lowDemandPosPricePlant_def]; simp,
    by rw [lowDemandPosPricePlant_def]; exact refCurve_strictMonoOn,
    by rw [lowDemandPosPricePlant_def, mkRealisticPlant_minPower, refCurve_eval_minPower]; norm_num,
    fun hall ↦ ?_⟩
  have hex := (isSocExactOn_iff.mp hall) 0 (by rw [lowDemandPosPricePlant_def]; simp)
  rw [isSocExactAt_iff, lowDemandPosPriceDispatch_def] at hex; norm_num at hex

/-- One-period hybrid plant with negative price `-1`, wind `1`, and capacity demand `19`. -/
def satCapNegPricePlant : HybridPlant 1 Unit := mkRealisticPlant 1 (fun _ ↦ 1) (fun _ ↦ -1) 19
lemma satCapNegPricePlant_def :
    satCapNegPricePlant = mkRealisticPlant 1 (fun _ ↦ 1) (fun _ ↦ -1) 19 := by rfl

/-- Optimal full-load plant dispatch `(0, 1, 19)` for `satCapNegPricePlant`. -/
def satCapNegPriceDispatch : PlantDispatch 1 := ⟨fun _ ↦ 0, fun _ ↦ 1, fun _ ↦ 19⟩
lemma satCapNegPriceDispatch_def : satCapNegPriceDispatch = ⟨fun _ ↦ 0, fun _ ↦ 1, fun _ ↦ 19⟩ :=
  by rfl

/-- Under strictly negative electricity prices with binding demand on `nonposPriceSteps`, exact
capacity saturation `maxDemand = 19` yields a globally optimal and conic-exact `HYP-SOC`
dispatch. -/
theorem satCapNegPrice_counterexample :
    IsHypSocOptimal satCapNegPricePlant refCurve satCapNegPriceDispatch
        satCapNegPriceDispatch.elecPower (alwaysOnModes 1) ∧
      IsHypSocOptimalFixedMode satCapNegPricePlant refCurve (alwaysOnModes 1)
        satCapNegPriceDispatch satCapNegPriceDispatch.elecPower ∧
      (satCapNegPricePlant.negPriceSteps ()).Nonempty ∧
      ∑ t ∈ satCapNegPricePlant.nonposPriceSteps (), satCapNegPriceDispatch.hydrogen t =
        satCapNegPricePlant.maxDemand () ∧
      IsSocExact refCurve satCapNegPriceDispatch (alwaysOnModes 1)
        satCapNegPriceDispatch.elecPower ∧
      ¬ ∃ t ∈ satCapNegPricePlant.nonposPriceSteps (),
        ¬ IsSocExactAt refCurve satCapNegPriceDispatch (alwaysOnModes 1)
            satCapNegPriceDispatch.elecPower t := by
  have hopt := isHypSocOptimal_of_eq satCapNegPricePlant_def satCapNegPriceDispatch_def
    (fun _ ↦ by norm_num [QuadraticCurve.eval_apply]) (by rw [sum_fin_one]) fun x' _ z' hu ↦ by
      obtain ⟨_, hgrid_nn, _, _, hsu_nn, _, _⟩ := realistic_feasible_step_bounds hu 0
      have hdem : x'.hydrogen 0 ≤ 19 := by simpa [sum_fin_one] using feasible_sum_hydrogen_le hu
      rw [sum_fin_one, sum_fin_one]; linarith
  have hnonpos : satCapNegPricePlant.nonposPriceSteps () = Finset.univ := by
    ext t; rw [HybridPlant.mem_nonposPriceSteps, satCapNegPricePlant_def]; simp
  have hexact : IsSocExact refCurve satCapNegPriceDispatch (alwaysOnModes 1)
      satCapNegPriceDispatch.elecPower := by
    rw [isSocExact_iff]; intro t; rw [isSocExactAt_iff, satCapNegPriceDispatch_def]; norm_num
  exact ⟨hopt, hopt.to_fixedMode,
    ⟨0, by rw [HybridPlant.mem_negPriceSteps, satCapNegPricePlant_def]; simp⟩,
    by rw [hnonpos, satCapNegPricePlant_def, satCapNegPriceDispatch_def]; simp,
    hexact, fun ⟨t, _, hnot⟩ ↦ hnot (isSocExact_iff.mp hexact t)⟩

/-- One-period hybrid plant with zero electricity price `0`, wind `1`, and demand `10 < 19`. -/
def zeroPricePlant : HybridPlant 1 Unit := mkRealisticPlant 1 (fun _ ↦ 1) (fun _ ↦ 0) 10
lemma zeroPricePlant_def : zeroPricePlant = mkRealisticPlant 1 (fun _ ↦ 1) (fun _ ↦ 0) 10 := by rfl

/-- Optimal half-load plant dispatch `(1 / 2, 1 / 2, 10)` for `zeroPricePlant`. -/
def zeroPriceDispatch : PlantDispatch 1 := ⟨fun _ ↦ 1 / 2, fun _ ↦ 1 / 2, fun _ ↦ 10⟩
lemma zeroPriceDispatch_def : zeroPriceDispatch = ⟨fun _ ↦ 1 / 2, fun _ ↦ 1 / 2, fun _ ↦ 10⟩ :=
  by rfl

/-- When electricity price is `0 ≤ 0` and demand `10` is strictly below capacity `19`, exporting
surplus wind `1 / 2` incurs zero revenue penalty, yielding a globally optimal and conic-exact
`HYP-SOC` solution despite binding demand on `nonposPriceSteps`. -/
theorem zeroPrice_counterexample :
    IsHypSocOptimal zeroPricePlant refCurve zeroPriceDispatch zeroPriceDispatch.elecPower
        (alwaysOnModes 1) ∧
      IsHypSocOptimalFixedMode zeroPricePlant refCurve (alwaysOnModes 1) zeroPriceDispatch
        zeroPriceDispatch.elecPower ∧
      zeroPricePlant.nonposPriceSteps () = Finset.univ ∧
      ∑ t ∈ zeroPricePlant.nonposPriceSteps (), zeroPriceDispatch.hydrogen t =
        zeroPricePlant.maxDemand () ∧
      zeroPricePlant.maxDemand () <
        ∑ t ∈ (zeroPricePlant.nonposPriceSteps ()).filter (fun t ↦ (alwaysOnModes 1).on t = 1),
          refCurve.eval (zeroPricePlant.powerCap t) ∧
      IsSocExact refCurve zeroPriceDispatch (alwaysOnModes 1) zeroPriceDispatch.elecPower := by
  have hopt := isHypSocOptimal_of_eq zeroPricePlant_def zeroPriceDispatch_def
    (fun _ ↦ by norm_num [QuadraticCurve.eval_apply]) (by rw [sum_fin_one]) fun x' _ z' hu ↦ by
      obtain ⟨_, _, _, _, hsu_nn, _, _⟩ := realistic_feasible_step_bounds hu 0
      have hdem : x'.hydrogen 0 ≤ 10 := by simpa [sum_fin_one] using feasible_sum_hydrogen_le hu
      rw [sum_fin_one, sum_fin_one]; linarith
  have hnonpos : zeroPricePlant.nonposPriceSteps () = Finset.univ := by
    ext t; rw [HybridPlant.mem_nonposPriceSteps, zeroPricePlant_def]; simp
  refine ⟨hopt, hopt.to_fixedMode, hnonpos,
    by rw [hnonpos, zeroPricePlant_def, zeroPriceDispatch_def]; simp, ?_, ?_⟩
  · rw [hnonpos, filter_alwaysOn_eq, sum_fin_one, HybridPlant.powerCap_apply, zeroPricePlant_def]
    norm_num [QuadraticCurve.eval_apply]
  · rw [isSocExact_iff]; intro t; rw [isSocExactAt_iff, zeroPriceDispatch_def]; norm_num

/-- Two-period hybrid plant with wind `(1, 0)`, strictly negative prices `(-1, -1)`, and demand
`37 / 2`. -/
def unclippedHeuristicPlant : HybridPlant 2 Unit :=
  mkRealisticPlant 2 (fun t ↦ if t = 0 then 1 else 0) (fun _ ↦ -1) (37 / 2)
lemma unclippedHeuristicPlant_def : unclippedHeuristicPlant =
    mkRealisticPlant 2 (fun t ↦ if t = 0 then 1 else 0) (fun _ ↦ -1) (37 / 2) := by rfl

/-- Operational mode profile active at `t = 0` and shut off at `t = 1`. -/
def unclippedHeuristicMode : ElectrolyzerModes 2 :=
  ⟨fun t ↦ if t = 0 then 1 else 0, fun t ↦ if t = 0 then 0 else 1, fun _ ↦ 0, fun _ ↦ 0⟩
lemma unclippedHeuristicMode_def : unclippedHeuristicMode =
    ⟨fun t ↦ if t = 0 then 1 else 0, fun t ↦ if t = 0 then 0 else 1, fun _ ↦ 0, fun _ ↦ 0⟩ := by rfl

/-- Optimal dispatch `((0, 0), (1, 0), (37 / 2, 0))` for `unclippedHeuristicPlant`. -/
def unclippedHeuristicDispatch : PlantDispatch 2 :=
  ⟨fun _ ↦ 0, fun t ↦ if t = 0 then 1 else 0, fun t ↦ if t = 0 then 37 / 2 else 0⟩
lemma unclippedHeuristicDispatch_def : unclippedHeuristicDispatch =
    ⟨fun _ ↦ 0, fun t ↦ if t = 0 then 1 else 0, fun t ↦ if t = 0 then 37 / 2 else 0⟩ := by rfl

private lemma unclippedHeuristicPlant_nonposPriceSteps :
    unclippedHeuristicPlant.nonposPriceSteps () = Finset.univ := by
  ext t; rw [HybridPlant.mem_nonposPriceSteps, unclippedHeuristicPlant_def]; simp

/-- On `unclippedHeuristicPlant`, the unclipped raw sum `aPrioriRawNegProd` equals `18 < 37 / 2`
because the zero-wind hour `t = 1` contributes `C = -1`, whereas `aPrioriMaxNegProd = 19`. -/
theorem unclippedHeuristic_aPriori_bounds :
    aPrioriRawNegProd unclippedHeuristicPlant refCurve () = 18 ∧
      aPrioriRawNegProd unclippedHeuristicPlant refCurve () <
        unclippedHeuristicPlant.maxDemand () ∧
      aPrioriMaxNegProd unclippedHeuristicPlant refCurve () = 19 ∧
      unclippedHeuristicPlant.maxDemand () ≤
        aPrioriMaxNegProd unclippedHeuristicPlant refCurve () := by
  have hraw : aPrioriRawNegProd unclippedHeuristicPlant refCurve () = 18 := by
    rw [aPrioriRawNegProd_apply, unclippedHeuristicPlant_nonposPriceSteps, sum_fin_two]
    norm_num [HybridPlant.powerCap_apply, unclippedHeuristicPlant_def, QuadraticCurve.eval_apply]
  have hmax : aPrioriMaxNegProd unclippedHeuristicPlant refCurve () = 19 := by
    rw [aPrioriMaxNegProd_apply, unclippedHeuristicPlant_nonposPriceSteps, sum_fin_two]
    norm_num [HybridPlant.powerCap_apply, unclippedHeuristicPlant_def, QuadraticCurve.eval_apply]
  exact ⟨hraw, by rw [hraw, unclippedHeuristicPlant_def]; norm_num, hmax,
    by rw [hmax, unclippedHeuristicPlant_def]; norm_num⟩

private lemma unclippedHeuristic_feasible :
    (unclippedHeuristicDispatch, unclippedHeuristicDispatch.elecPower, unclippedHeuristicMode) ∈
      hypSocFeasibleSet unclippedHeuristicPlant refCurve := by
  rw [unclippedHeuristicPlant_def, unclippedHeuristicDispatch_def, unclippedHeuristicMode_def,
    mem_hypSocFeasibleSet_iff]
  refine ⟨isPlantFeasible_iff.mpr ⟨fun t ↦ by fin_cases t <;> norm_num, fun _ ↦ by norm_num,
      fun _ ↦ by simp only [mkRealisticPlant_subperiod, mkRealisticPlant_maxDemand, sum_fin_two]
                 norm_num,
      fun t ↦ by fin_cases t <;> norm_num⟩,
    isModeFeasible_iff.mpr ⟨fun t ↦ by fin_cases t <;> norm_num,
      fun t ↦ by fin_cases t <;> norm_num, fun t ↦ by fin_cases t <;> norm_num,
      fun t ht ↦ match t with
        | ⟨0, _⟩ => by dsimp at ht; omega
        | ⟨1, _⟩ => by dsimp; norm_num,
      fun _ ↦ rfl, fun t ↦ by
        by_cases ht : t = 0 <;> simp only [ht, ↓reduceIte]
        · exact ⟨Optimization.isBinary_one, Optimization.isBinary_zero,
            Optimization.isBinary_zero, Optimization.isBinary_zero⟩
        · exact ⟨Optimization.isBinary_zero, Optimization.isBinary_one,
            Optimization.isBinary_zero, Optimization.isBinary_zero⟩⟩,
    isHypSocFeasible_iff.mpr ⟨fun t ↦ by fin_cases t <;> norm_num,
      fun t ↦ by fin_cases t <;> norm_num, fun t ↦ by fin_cases t <;> norm_num⟩⟩

/-- Every global `HYP-SOC` optimum of `unclippedHeuristicPlant` is conic-inexact on `subperiod ()`
even though the unclipped sum `aPrioriRawNegProd` is strictly less than `maxDemand`. -/
theorem unclippedHeuristic_forall_optimal_not_exact
    (x' : PlantDispatch 2) (onPower' : Fin 2 → ℝ) (z' : ElectrolyzerModes 2)
    (hopt : IsHypSocOptimal unclippedHeuristicPlant refCurve x' onPower' z') :
    ¬ IsSocExactOn refCurve x' z' onPower' (unclippedHeuristicPlant.subperiod ()) := by
  rcases isHypSocOptimal_iff.mp hopt with ⟨hu, hmax⟩
  have hge : profit unclippedHeuristicPlant unclippedHeuristicDispatch unclippedHeuristicMode ≤
      profit unclippedHeuristicPlant x' z' :=
    @hmax (unclippedHeuristicDispatch, unclippedHeuristicDispatch.elecPower, unclippedHeuristicMode)
      unclippedHeuristic_feasible
  have hu' := unclippedHeuristicPlant_def ▸ hu
  obtain ⟨hbal0, hgrid0, _, _, hsu0, _, _⟩ := realistic_feasible_step_bounds hu' 0
  obtain ⟨hbal1, hgrid1, helec1_nn, _, hsu1, _, _⟩ := realistic_feasible_step_bounds hu' 1
  rcases mem_hypSocFeasibleSet_iff.mp hu' with ⟨hx', hz', hsoc'⟩
  dsimp only at hx' hz' hsoc'
  have hdem : x'.hydrogen 0 + x'.hydrogen 1 ≤ 37 / 2 := by
    simpa [sum_fin_two] using feasible_sum_hydrogen_le hu'
  rw [unclippedHeuristicPlant_def, unclippedHeuristicDispatch_def, unclippedHeuristicMode_def,
    profit_apply, profit_apply, sum_fin_two, sum_fin_two] at hge
  norm_num at hge
  have hgrid0_eq : x'.gridPower 0 = 0 := by linarith
  have helec1_zero : x'.elecPower 1 = 0 := by norm_num at hbal1; linarith
  have hon1_zero : z'.on 1 = 0 := by
    have hbin1 := (isModeFeasible_iff.mp hz').2.2.2.2.2 1
    rcases (Optimization.isBinary_iff _).mp hbin1.1 with h0 | h1
    · exact h0
    · have hmin1 := (isModeFeasible_iff.mp hz').2.2.1 1
      rw [mkRealisticPlant_minPower, mkRealisticPlant_standbyPower, h1, mul_one] at hmin1
      linarith [hbin1.2.2.1.nonneg]
  have hh0_eq : x'.hydrogen 0 = 37 / 2 := by
    linarith [(isSocExactAt_of_on_eq_zero hx' hsoc' hon1_zero).2.2.1]
  have hon0_one : z'.on 0 = 1 := by
    rcases (Optimization.isBinary_iff _).mp ((isModeFeasible_iff.mp hz').2.2.2.2.2 0).1 with h0 | h1
    · linarith [(isSocExactAt_of_on_eq_zero hx' hsoc' h0).2.2.1]
    · exact h1
  have honPower0 : onPower' 0 = 1 := by
    have he0 := (isHypSocFeasible_iff.mp hsoc').2.2 0
    rw [mkRealisticPlant_standbyPower, (hz'.off_and_sb_eq_zero_of_on hon0_one).2,
      mul_zero, add_zero] at he0
    norm_num at hbal0; linarith
  intro hall
  have hex0 := (isSocExactOn_iff.mp hall) 0 (by rw [unclippedHeuristicPlant_def]; simp)
  rw [isSocExactAt_iff, hh0_eq, honPower0, hon0_one] at hex0; norm_num at hex0

/-- Explicit global and fixed-mode optimum of `unclippedHeuristicPlant` that is strictly inexact
despite `aPrioriRawNegProd < maxDemand`. -/
theorem unclippedHeuristic_counterexample :
    aPrioriRawNegProd unclippedHeuristicPlant refCurve () <
        unclippedHeuristicPlant.maxDemand () ∧
      IsHypSocOptimal unclippedHeuristicPlant refCurve unclippedHeuristicDispatch
        unclippedHeuristicDispatch.elecPower unclippedHeuristicMode ∧
      IsHypSocOptimalFixedMode unclippedHeuristicPlant refCurve unclippedHeuristicMode
        unclippedHeuristicDispatch unclippedHeuristicDispatch.elecPower ∧
      ¬ IsSocExactOn refCurve unclippedHeuristicDispatch unclippedHeuristicMode
        unclippedHeuristicDispatch.elecPower (unclippedHeuristicPlant.subperiod ()) := by
  have hopt : IsHypSocOptimal unclippedHeuristicPlant refCurve unclippedHeuristicDispatch
      unclippedHeuristicDispatch.elecPower unclippedHeuristicMode := by
    rw [isHypSocOptimal_iff]
    refine ⟨unclippedHeuristic_feasible, fun ⟨x', onPower', z'⟩ hu ↦ ?_⟩
    rw [unclippedHeuristicPlant_def] at hu ⊢
    obtain ⟨_, hgrid0, _, _, hsu0, _, _⟩ := realistic_feasible_step_bounds hu 0
    obtain ⟨_, hgrid1, _, _, hsu1, _, _⟩ := realistic_feasible_step_bounds hu 1
    have hdem : x'.hydrogen 0 + x'.hydrogen 1 ≤ 37 / 2 := by
      simpa [sum_fin_two] using feasible_sum_hydrogen_le hu
    rw [unclippedHeuristicDispatch_def, unclippedHeuristicMode_def]
    dsimp only
    simp only [profit_apply, sum_fin_two, mkRealisticPlant_powerPrice,
      mkRealisticPlant_hydrogenPrice, mkRealisticPlant_startupCost]
    norm_num; linarith
  exact ⟨unclippedHeuristic_aPriori_bounds.2.1, hopt, hopt.to_fixedMode,
    unclippedHeuristic_forall_optimal_not_exact _ _ _ hopt⟩

end Counterexamples

/-! ### Part 2: Multi-step (`T = 2`) analytical case-study witnesses -/

section CaseStudyWitnesses

/-- Two-period hybrid plant with strictly negative prices `(-1, -1)`, low wind `(1 / 2, 1 / 2)`,
and non-binding maximum hydrogen demand `25`. -/
def negPriceLowWindPlant : HybridPlant 2 Unit := mkRealisticPlant 2 (fun _ ↦ 1 / 2) (fun _ ↦ -1) 25
lemma negPriceLowWindPlant_def :
    negPriceLowWindPlant = mkRealisticPlant 2 (fun _ ↦ 1 / 2) (fun _ ↦ -1) 25 := by rfl

/-- Optimal dispatch `((0, 0), (1 / 2, 1 / 2), (10, 10))` for `negPriceLowWindPlant`. -/
def negPriceLowWindDispatch : PlantDispatch 2 := ⟨fun _ ↦ 0, fun _ ↦ 1 / 2, fun _ ↦ 10⟩
lemma negPriceLowWindDispatch_def :
    negPriceLowWindDispatch = ⟨fun _ ↦ 0, fun _ ↦ 1 / 2, fun _ ↦ 10⟩ := by rfl

/-- Under negative electricity prices and low wind availability (`20 < 25`), maximum hydrogen
demand is non-binding and `isSocExact_of_forall_demand_lt` certifies global `HYP-SOC` exactness. -/
theorem negPriceLowWind_witness :
    IsHypSocOptimal negPriceLowWindPlant refCurve negPriceLowWindDispatch
        negPriceLowWindDispatch.elecPower (alwaysOnModes 2) ∧
      IsHypSocOptimalFixedMode negPriceLowWindPlant refCurve (alwaysOnModes 2)
        negPriceLowWindDispatch negPriceLowWindDispatch.elecPower ∧
      (∀ t : Fin 2, negPriceLowWindPlant.powerPrice t < 0) ∧
      (∀ n : Unit, ∑ t ∈ negPriceLowWindPlant.subperiod n, negPriceLowWindDispatch.hydrogen t <
        negPriceLowWindPlant.maxDemand n) ∧
      IsSocExact refCurve negPriceLowWindDispatch (alwaysOnModes 2)
        negPriceLowWindDispatch.elecPower := by
  have hopt := isHypSocOptimal_of_eq negPriceLowWindPlant_def negPriceLowWindDispatch_def
    (fun _ ↦ by norm_num [QuadraticCurve.eval_apply]) (by rw [sum_fin_two]; norm_num)
    fun x' _ z' hu ↦ by
      obtain ⟨_, hgrid0, _, _, hsu0, _, hcap0⟩ := realistic_feasible_step_bounds hu 0
      obtain ⟨_, hgrid1, _, _, hsu1, _, hcap1⟩ := realistic_feasible_step_bounds hu 1
      norm_num [QuadraticCurve.eval_apply] at hcap0 hcap1
      rw [sum_fin_two, sum_fin_two]; linarith
  have hlt : ∀ n : Unit, ∑ t ∈ negPriceLowWindPlant.subperiod n,
      negPriceLowWindDispatch.hydrogen t < negPriceLowWindPlant.maxDemand n := fun _ ↦ by
    rw [negPriceLowWindPlant_def, negPriceLowWindDispatch_def, mkRealisticPlant_subperiod,
      sum_fin_two, mkRealisticPlant_maxDemand]; norm_num
  exact ⟨hopt, hopt.to_fixedMode, fun _ ↦ by rw [negPriceLowWindPlant_def]; norm_num, hlt,
    isSocExact_of_forall_demand_lt hopt hlt⟩

/-- Two-period hybrid plant with strictly positive prices `(1, 1)`, high wind `(1, 1)`, and
binding maximum hydrogen demand `20`. -/
def posPriceHighWindPlant : HybridPlant 2 Unit := mkRealisticPlant 2 (fun _ ↦ 1) (fun _ ↦ 1) 20
lemma posPriceHighWindPlant_def :
    posPriceHighWindPlant = mkRealisticPlant 2 (fun _ ↦ 1) (fun _ ↦ 1) 20 := by rfl

/-- Optimal dispatch `((1 / 2, 1 / 2), (1 / 2, 1 / 2), (10, 10))` for `posPriceHighWindPlant`. -/
def posPriceHighWindDispatch : PlantDispatch 2 := ⟨fun _ ↦ 1 / 2, fun _ ↦ 1 / 2, fun _ ↦ 10⟩
lemma posPriceHighWindDispatch_def : posPriceHighWindDispatch =
    ⟨fun _ ↦ 1 / 2, fun _ ↦ 1 / 2, fun _ ↦ 10⟩ := by rfl

/-- Joint witness for the positive-price binding-demand regime, inhabiting all hypotheses of the
positive-price exactness theorems and instantiating
`isSocExactOn_of_demand_eq_of_pos_price_of_card_minLoad_le`. -/
theorem posPriceHighWind_witness :
    IsHypSocOptimal posPriceHighWindPlant refCurve posPriceHighWindDispatch
        posPriceHighWindDispatch.elecPower (alwaysOnModes 2) ∧
      IsHypSocOptimalFixedMode posPriceHighWindPlant refCurve (alwaysOnModes 2)
        posPriceHighWindDispatch posPriceHighWindDispatch.elecPower ∧
      ∑ t ∈ posPriceHighWindPlant.subperiod (), posPriceHighWindDispatch.hydrogen t =
        posPriceHighWindPlant.maxDemand () ∧
      (∀ t ∈ posPriceHighWindPlant.subperiod (), 0 < posPriceHighWindPlant.powerPrice t) ∧
      (∀ t ∈ posPriceHighWindPlant.subperiod (), (alwaysOnModes 2).on t = 1 →
        posPriceHighWindPlant.minPower < posPriceHighWindDispatch.elecPower t) ∧
      ((posPriceHighWindPlant.subperiod ()).card : ℝ) *
          refCurve.eval posPriceHighWindPlant.minPower ≤ posPriceHighWindPlant.maxDemand () ∧
      IsSocExactOn refCurve posPriceHighWindDispatch (alwaysOnModes 2)
        posPriceHighWindDispatch.elecPower (posPriceHighWindPlant.subperiod ()) := by
  have hopt := isHypSocOptimal_of_eq posPriceHighWindPlant_def posPriceHighWindDispatch_def
    (fun _ ↦ by norm_num [QuadraticCurve.eval_apply]) (by rw [sum_fin_two]; norm_num)
    fun x' _ z' hu ↦ by
      obtain ⟨hbal0, _, _, _, hsu0, htw0, _⟩ := realistic_feasible_step_bounds hu 0
      obtain ⟨hbal1, _, _, _, hsu1, htw1, _⟩ := realistic_feasible_step_bounds hu 1
      have hdem := sum_fin_two x'.hydrogen ▸ feasible_sum_hydrogen_le hu
      rw [sum_fin_two, sum_fin_two]; linarith
  have hdem_eq : ∑ t ∈ posPriceHighWindPlant.subperiod (), posPriceHighWindDispatch.hydrogen t =
      posPriceHighWindPlant.maxDemand () := by
    rw [posPriceHighWindPlant_def, posPriceHighWindDispatch_def, mkRealisticPlant_subperiod,
      sum_fin_two, mkRealisticPlant_maxDemand]; norm_num
  have hprice : ∀ t ∈ posPriceHighWindPlant.subperiod (), 0 < posPriceHighWindPlant.powerPrice t :=
    fun _ _ ↦ by rw [posPriceHighWindPlant_def]; norm_num
  have hcard_le : ((posPriceHighWindPlant.subperiod ()).card : ℝ) *
      refCurve.eval posPriceHighWindPlant.minPower ≤ posPriceHighWindPlant.maxDemand () := by
    rw [posPriceHighWindPlant_def]; norm_num [QuadraticCurve.eval_apply]
  exact ⟨hopt, hopt.to_fixedMode, hdem_eq, hprice,
    fun _ _ _ ↦ by rw [posPriceHighWindPlant_def, posPriceHighWindDispatch_def]; norm_num,
    hcard_le, isSocExactOn_of_demand_eq_of_pos_price_of_card_minLoad_le hopt hdem_eq hprice
      (by rw [posPriceHighWindPlant_def]; exact refCurve_strictMonoOn)
      (by rw [posPriceHighWindPlant_def, mkRealisticPlant_minPower, refCurve_eval_minPower]
          norm_num) hcard_le⟩

/-- Instantiation of `isSocExactOn_of_pos_price_of_minPower_lt` on `posPriceHighWindPlant`. -/
theorem posPriceHighWind_exact_of_minPower_lt :
    IsSocExactOn refCurve posPriceHighWindDispatch (alwaysOnModes 2)
      posPriceHighWindDispatch.elecPower (posPriceHighWindPlant.subperiod ()) :=
  isSocExactOn_of_pos_price_of_minPower_lt posPriceHighWind_witness.1
    posPriceHighWind_witness.2.2.2.1 posPriceHighWind_witness.2.2.2.2.1

/-- Instantiation of `isSocExactOn_of_demand_eq_of_pos_price_of_minLoad_le` on
`posPriceHighWindPlant`. -/
theorem posPriceHighWind_exact_of_minLoad_le :
    IsSocExactOn refCurve posPriceHighWindDispatch (alwaysOnModes 2)
      posPriceHighWindDispatch.elecPower (posPriceHighWindPlant.subperiod ()) := by
  obtain ⟨hopt, _, hdem, hprice, _, hcard_le, _⟩ := posPriceHighWind_witness
  refine isSocExactOn_of_demand_eq_of_pos_price_of_minLoad_le hopt hdem hprice
    (by rw [posPriceHighWindPlant_def]; exact refCurve_strictMonoOn)
    (by rw [posPriceHighWindPlant_def, mkRealisticPlant_minPower, refCurve_eval_minPower]; norm_num)
    (by rwa [filter_alwaysOn_eq, Finset.sum_const, nsmul_eq_mul])

/-- Two-period hybrid plant with mixed prices `(-1, 1)`, high wind `(1, 1)`, and binding total
hydrogen demand `29` exceeding negative-price capacity `19`. -/
def mixedPriceHighWindPlant : HybridPlant 2 Unit :=
  mkRealisticPlant 2 (fun _ ↦ 1) (fun t ↦ if t = 0 then -1 else 1) 29
lemma mixedPriceHighWindPlant_def : mixedPriceHighWindPlant =
    mkRealisticPlant 2 (fun _ ↦ 1) (fun t ↦ if t = 0 then -1 else 1) 29 := by rfl

/-- Optimal dispatch `((0, 1 / 2), (1, 1 / 2), (19, 10))` for `mixedPriceHighWindPlant`. -/
def mixedPriceHighWindDispatch : PlantDispatch 2 :=
  ⟨fun t ↦ if t = 0 then 0 else 1 / 2, fun t ↦ if t = 0 then 1 else 1 / 2,
    fun t ↦ if t = 0 then 19 else 10⟩
lemma mixedPriceHighWindDispatch_def : mixedPriceHighWindDispatch =
    ⟨fun t ↦ if t = 0 then 0 else 1 / 2, fun t ↦ if t = 0 then 1 else 1 / 2,
      fun t ↦ if t = 0 then 19 else 10⟩ := by rfl

private lemma mixedPriceHighWindPlant_nonposPriceSteps :
    mixedPriceHighWindPlant.nonposPriceSteps () = {0} := by
  ext t; rw [HybridPlant.mem_nonposPriceSteps, mixedPriceHighWindPlant_def]; fin_cases t <;> simp

private lemma mixedPriceHighWindPlant_posSteps :
    mixedPriceHighWindPlant.subperiod () \ mixedPriceHighWindPlant.nonposPriceSteps () = {1} := by
  ext t
  rw [Finset.mem_sdiff, mixedPriceHighWindPlant_nonposPriceSteps, mixedPriceHighWindPlant_def]
  fin_cases t <;> simp

/-- Joint witness for the mixed negative/positive price regime with binding total demand,
inhabiting all hypotheses of the mixed-price a priori exactness theorems and instantiating
`isSocExactOn_of_aPrioriMaxNegProd_add_card_minLoad_le`. -/
theorem mixedPriceHighWind_witness :
    IsHypSocOptimal mixedPriceHighWindPlant refCurve mixedPriceHighWindDispatch
        mixedPriceHighWindDispatch.elecPower (alwaysOnModes 2) ∧
      IsHypSocOptimalFixedMode mixedPriceHighWindPlant refCurve (alwaysOnModes 2)
        mixedPriceHighWindDispatch mixedPriceHighWindDispatch.elecPower ∧
      ∑ t ∈ mixedPriceHighWindPlant.subperiod (), mixedPriceHighWindDispatch.hydrogen t =
        mixedPriceHighWindPlant.maxDemand () ∧
      (mixedPriceHighWindPlant.negPriceSteps ()).Nonempty ∧
      aPrioriMaxNegProd mixedPriceHighWindPlant refCurve () <
        mixedPriceHighWindPlant.maxDemand () ∧
      (∀ t ∈ mixedPriceHighWindPlant.subperiod () \ mixedPriceHighWindPlant.nonposPriceSteps (),
        (alwaysOnModes 2).on t = 1 →
          mixedPriceHighWindPlant.minPower < mixedPriceHighWindDispatch.elecPower t) ∧
      aPrioriMaxNegProd mixedPriceHighWindPlant refCurve () +
          ((mixedPriceHighWindPlant.subperiod () \
            mixedPriceHighWindPlant.nonposPriceSteps ()).card : ℝ) *
            refCurve.eval mixedPriceHighWindPlant.minPower ≤
        mixedPriceHighWindPlant.maxDemand () ∧
      IsSocExactOn refCurve mixedPriceHighWindDispatch (alwaysOnModes 2)
        mixedPriceHighWindDispatch.elecPower (mixedPriceHighWindPlant.subperiod ()) := by
  have hopt := isHypSocOptimal_of_eq mixedPriceHighWindPlant_def mixedPriceHighWindDispatch_def
    (fun t ↦ by fin_cases t <;> norm_num [QuadraticCurve.eval_apply])
    (by rw [sum_fin_two]; norm_num) fun x' _ z' hu ↦ by
      obtain ⟨_, hgrid0, _, _, hsu0, _, hcap0⟩ := realistic_feasible_step_bounds hu 0
      obtain ⟨hbal1, _, _, _, hsu1, htw1, _⟩ := realistic_feasible_step_bounds hu 1
      norm_num [QuadraticCurve.eval_apply] at hcap0
      have hdem : x'.hydrogen 0 + x'.hydrogen 1 ≤ 29 := by
        simpa [sum_fin_two] using feasible_sum_hydrogen_le hu
      rw [sum_fin_two, sum_fin_two]; norm_num; linarith
  have hapriori : aPrioriMaxNegProd mixedPriceHighWindPlant refCurve () = 19 := by
    rw [aPrioriMaxNegProd_apply, mixedPriceHighWindPlant_nonposPriceSteps, Finset.sum_singleton,
      HybridPlant.powerCap_apply, mixedPriceHighWindPlant_def]; norm_num [QuadraticCurve.eval_apply]
  have hcard_le : aPrioriMaxNegProd mixedPriceHighWindPlant refCurve () +
      ((mixedPriceHighWindPlant.subperiod () \
        mixedPriceHighWindPlant.nonposPriceSteps ()).card : ℝ) *
        refCurve.eval mixedPriceHighWindPlant.minPower ≤
      mixedPriceHighWindPlant.maxDemand () := by
    rw [hapriori, mixedPriceHighWindPlant_posSteps, Finset.card_singleton,
      mixedPriceHighWindPlant_def]; norm_num [QuadraticCurve.eval_apply]
  refine ⟨hopt, hopt.to_fixedMode,
    by rw [mixedPriceHighWindPlant_def, mixedPriceHighWindDispatch_def, mkRealisticPlant_subperiod,
         sum_fin_two, mkRealisticPlant_maxDemand]; norm_num,
    ⟨0, by rw [HybridPlant.mem_negPriceSteps, mixedPriceHighWindPlant_def]; simp⟩,
    by rw [hapriori, mixedPriceHighWindPlant_def]; norm_num,
    fun t ht _ ↦ by
      rw [mixedPriceHighWindPlant_posSteps, Finset.mem_singleton] at ht
      subst ht; rw [mixedPriceHighWindPlant_def, mixedPriceHighWindDispatch_def]; norm_num,
    hcard_le,
    isSocExactOn_of_aPrioriMaxNegProd_add_card_minLoad_le hopt
      (by rw [mixedPriceHighWindPlant_def]; exact refCurve_strictMonoOn)
      (by rw [mixedPriceHighWindPlant_def, mkRealisticPlant_minPower, refCurve_eval_minPower]
          norm_num) hcard_le⟩

/-- Direct instantiation of `isSocExactOn_of_aPrioriMaxNegProd_lt` on
`mixedPriceHighWindPlant`. -/
theorem mixedPriceHighWind_exact_of_aPrioriMaxNegProd_lt :
    IsSocExactOn refCurve mixedPriceHighWindDispatch (alwaysOnModes 2)
      mixedPriceHighWindDispatch.elecPower (mixedPriceHighWindPlant.subperiod ()) :=
  isSocExactOn_of_aPrioriMaxNegProd_lt mixedPriceHighWind_witness.1
    mixedPriceHighWind_witness.2.2.2.2.1
    (by rw [mixedPriceHighWindPlant_def]; exact refCurve_monotoneOn)
    mixedPriceHighWind_witness.2.2.2.2.2.1

/-- Instantiation of `isSocExactOn_of_aPrioriMaxNegProd_add_minLoad_le` on
`mixedPriceHighWindPlant`. -/
theorem mixedPriceHighWind_exact_of_aPrioriMaxNegProd_add_minLoad_le :
    IsSocExactOn refCurve mixedPriceHighWindDispatch (alwaysOnModes 2)
      mixedPriceHighWindDispatch.elecPower (mixedPriceHighWindPlant.subperiod ()) := by
  obtain ⟨hopt, _, _, _, _, _, hcard_le, _⟩ := mixedPriceHighWind_witness
  exact isSocExactOn_of_aPrioriMaxNegProd_add_minLoad_le hopt
    (by rw [mixedPriceHighWindPlant_def]; exact refCurve_strictMonoOn)
    (by rw [mixedPriceHighWindPlant_def, mkRealisticPlant_minPower, refCurve_eval_minPower]
        norm_num) (by rwa [filter_alwaysOn_eq, Finset.sum_const, nsmul_eq_mul])

/-- Two-period hybrid plant with negative prices `(-1, -1)`, wind `(1, 1)`, and demand `25 < 38`. -/
def negPriceHighWindPlant : HybridPlant 2 Unit := mkRealisticPlant 2 (fun _ ↦ 1) (fun _ ↦ -1) 25
lemma negPriceHighWindPlant_def :
    negPriceHighWindPlant = mkRealisticPlant 2 (fun _ ↦ 1) (fun _ ↦ -1) 25 := by rfl

/-- Optimal dispatch `((0, 0), (1, 1), (25 / 2, 25 / 2))` for `negPriceHighWindPlant`. -/
def negPriceHighWindDispatch : PlantDispatch 2 := ⟨fun _ ↦ 0, fun _ ↦ 1, fun _ ↦ 25 / 2⟩
lemma negPriceHighWindDispatch_def : negPriceHighWindDispatch =
    ⟨fun _ ↦ 0, fun _ ↦ 1, fun _ ↦ 25 / 2⟩ := by rfl

/-- Under negative electricity prices and high wind availability with `maxDemand = 25 < 38`,
hydrogen demand binds during negative-price hours and
`exists_not_isSocExactAt_of_demand_eq_neg_price` certifies strict conic relaxation inexactness. -/
theorem negPriceHighWind_witness :
    IsHypSocOptimal negPriceHighWindPlant refCurve negPriceHighWindDispatch
        negPriceHighWindDispatch.elecPower (alwaysOnModes 2) ∧
      IsHypSocOptimalFixedMode negPriceHighWindPlant refCurve (alwaysOnModes 2)
        negPriceHighWindDispatch negPriceHighWindDispatch.elecPower ∧
      ∑ t ∈ negPriceHighWindPlant.subperiod (), negPriceHighWindDispatch.hydrogen t =
        negPriceHighWindPlant.maxDemand () ∧
      ∃ t ∈ negPriceHighWindPlant.negPriceSteps (), (alwaysOnModes 2).on t = 1 ∧
        ¬ IsSocExactAt refCurve negPriceHighWindDispatch (alwaysOnModes 2)
            negPriceHighWindDispatch.elecPower t ∧
        negPriceHighWindDispatch.hydrogen t <
          refCurve.eval (negPriceHighWindDispatch.elecPower t) := by
  have hopt := isHypSocOptimal_of_eq negPriceHighWindPlant_def negPriceHighWindDispatch_def
    (fun _ ↦ by norm_num [QuadraticCurve.eval_apply]) (by rw [sum_fin_two]; norm_num)
    fun x' _ z' hu ↦ by
      obtain ⟨_, hgrid0, _, _, hsu0, _, _⟩ := realistic_feasible_step_bounds hu 0
      obtain ⟨_, hgrid1, _, _, hsu1, _, _⟩ := realistic_feasible_step_bounds hu 1
      have hdem := sum_fin_two x'.hydrogen ▸ feasible_sum_hydrogen_le hu
      rw [sum_fin_two, sum_fin_two]; linarith
  have hneg_univ : negPriceHighWindPlant.negPriceSteps () = Finset.univ := by
    ext t; rw [HybridPlant.mem_negPriceSteps, negPriceHighWindPlant_def]; simp
  obtain ⟨hdem_sub, hex⟩ := exists_not_isSocExactAt_of_demand_eq_neg_price hopt
    (negPriceHighWindPlant.negPriceSteps_subset_subperiod ())
    (fun _ ht ↦ (HybridPlant.mem_negPriceSteps.mp ht).2)
    (by rw [negPriceHighWindPlant_def]; exact refCurve_monotoneOn)
    (by rw [hneg_univ, negPriceHighWindPlant_def, negPriceHighWindDispatch_def, sum_fin_two,
          mkRealisticPlant_maxDemand]; norm_num)
    (by rw [filter_alwaysOn_eq, hneg_univ, sum_fin_two, HybridPlant.powerCap_apply,
          HybridPlant.powerCap_apply, negPriceHighWindPlant_def]
        norm_num [QuadraticCurve.eval_apply])
  exact ⟨hopt, hopt.to_fixedMode, hdem_sub, hex⟩

end CaseStudyWitnesses

end

end Papers.arxiv_2306_10951
