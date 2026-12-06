module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
François Rottenberg, "Information-Theoretic Study of Time-Domain Energy-Saving Techniques in
Radio Access", arXiv:2303.17898 (v1), https://arxiv.org/abs/2303.17898v1. Original paper
copyright (c) 2023 François Rottenberg, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# System and Power Consumption Models

Formalization of Sections 1 and 2 (`Section/Introduction.tex` and
`Section/Power_consumption_model.tex`) of François Rottenberg, *Information-Theoretic Study of
Time-Domain Energy-Saving Techniques in Radio Access* (`arXiv:2303.17898v1`).

## Main declarations

- **Channel capacity and ideal consumption benchmark**: `slotRate`, `avgRate`, `idealConsPower`,
  and `idealConsPower_jensen_le` (Jensen optimality of uniform power allocation under ideal power
  consumption).
- **Power amplifier (PA) and active consumption models `(As1)`**: `paPower`, `paIdeal`,
  `paClassA`, `paClassB`, `paEnvelopeTracking`, `paDoherty`, `supplyEfficiency`,
  `supplyEfficiency_table1_eq`, `activeEnergy`, `loadDepPower`, `avgConsPower`, and concavity
  `paPower_concaveOn`.
- **Sleep energy models `(As2)`–`(As4)`**: `sleepEnergy`, `sleepEnergy_concaveOn`
  (`prop:concavity_E_sleep`), `IsSuccessiveSleep`, `cumSleepEnergy`, `modeAffineEnergy`,
  `piecewiseSleepPower`, `piecewiseSleepEnergy`, `sleepEnergy_piecewiseSleepPower_eq`,
  `avgConsPowerConstSleep`, and the 3GPP Table 2 schedule `table2_isSuccessiveSleep`.

## Source correspondence

- `Section/Introduction.tex`: `slotRate`, `avgRate`, `idealConsPower`, `idealConsPower_jensen_le`.
- `Section/Power_consumption_model.tex`: `paPower` (`eq:PA_model`), `supplyEfficiency`
  (`table:loss_efficiency`), `activeEnergy` (`eq:E_active_model`), `loadDepPower` (`eq:def_P_ld`),
  `avgConsPower` (`eq:P_cons`, `eq:P_cons_As1`), `sleepEnergy_concaveOn` (`prop:concavity_E_sleep`),
  `IsSuccessiveSleep` / `piecewiseSleepEnergy` (`As3`), `avgConsPowerConstSleep` (`eq:P_cons_As4`),
  and `table2Thresh` / `table2Power` (`table:P_sleep`).
-/

public section

noncomputable section

open Finset MeasureTheory intervalIntegral
open scoped BigOperators

namespace Papers.arxiv_2303_17898

/-! ### Channel Rate and Ideal Consumption Benchmark -/

/-- Single-slot AWGN channel capacity `log₂(1 + p / σ²)` in bits per channel use. -/
@[nolint defsWithUnderscore]
def slotRate (σSq p : ℝ) : ℝ :=
  Real.logb 2 (1 + p / σSq)

/-- Definitional unfolding of `slotRate`. -/
theorem slotRate_def (σSq p : ℝ) :
    slotRate σSq p = Real.logb 2 (1 + p / σSq) := by
  rfl

/-- Zero transmit power yields zero rate. -/
@[simp]
theorem slotRate_zero (σSq : ℝ) : slotRate σSq 0 = 0 := by
  simp [slotRate]

private lemma one_add_div_pos {σSq p : ℝ} (hσ : 0 < σSq) (hp : 0 ≤ p) :
    0 < 1 + p / σSq := by
  positivity

/-- Non-negativity of `slotRate` for `σ² > 0` and `p ≥ 0`. -/
theorem slotRate_nonneg {σSq p : ℝ} (hσ : 0 < σSq) (hp : 0 ≤ p) :
    0 ≤ slotRate σSq p := by
  rw [slotRate_def]
  exact Real.logb_nonneg one_lt_two (by linarith [div_nonneg hp hσ.le])

/-- Positivity of `slotRate` when `σ² > 0` and `p > 0`. -/
theorem slotRate_pos {σSq p : ℝ} (hσ : 0 < σSq) (hp : 0 < p) :
    0 < slotRate σSq p := by
  rw [slotRate_def]
  exact Real.logb_pos one_lt_two (by linarith [div_pos hp hσ])

/-- `slotRate σSq` is strictly increasing on `[0, ∞)` when `σ² > 0`. -/
theorem slotRate_strictMonoOn {σSq : ℝ} (hσ : 0 < σSq) :
    StrictMonoOn (slotRate σSq) (Set.Ici 0) := by
  intro x hx y hy hxy
  rw [slotRate_def, slotRate_def]
  exact Real.logb_lt_logb one_lt_two (one_add_div_pos hσ hx) (by gcongr)

/-- Exact inversion of `slotRate σSq p = r` for `σ² > 0` and `p ≥ 0`. -/
theorem slotRate_eq_iff {σSq p r : ℝ} (hσ : 0 < σSq) (hp : 0 ≤ p) :
    slotRate σSq p = r ↔ p = (2 ^ r - 1) * σSq := by
  rw [slotRate_def]
  have hpos : 0 < 1 + p / σSq := one_add_div_pos hσ hp
  constructor
  · intro h
    have h2 : (2 : ℝ) ^ Real.logb 2 (1 + p / σSq) = (2 : ℝ) ^ r := by rw [h]
    rw [Real.rpow_logb zero_lt_two one_lt_two.ne' hpos] at h2
    have hdiv : p / σSq = 2 ^ r - 1 := by linarith
    exact (div_eq_iff hσ.ne').mp hdiv
  · rintro rfl
    have h1 : 1 + (2 ^ r - 1) * σSq / σSq = 2 ^ r := by
      field_simp [hσ.ne']
      ring
    rw [h1, Real.logb_rpow zero_lt_two one_lt_two.ne']

/-- Order equivalence `slotRate σSq p ≤ r ↔ p ≤ (2 ^ r - 1) * σ²` for `σ² > 0` and `p ≥ 0`. -/
theorem slotRate_le_iff {σSq p r : ℝ} (hσ : 0 < σSq) (hp : 0 ≤ p) :
    slotRate σSq p ≤ r ↔ p ≤ (2 ^ r - 1) * σSq := by
  rw [slotRate_def]
  have hpos : 0 < 1 + p / σSq := one_add_div_pos hσ hp
  rw [Real.logb_le_iff_le_rpow one_lt_two hpos]
  constructor
  · intro h
    have hmul : (1 + p / σSq) * σSq ≤ 2 ^ r * σSq :=
      mul_le_mul_of_nonneg_right h hσ.le
    have hid : (1 + p / σSq) * σSq = σSq + p := by
      field_simp [hσ.ne']
    linarith
  · intro h
    have hdiv : p / σSq ≤ 2 ^ r - 1 := (div_le_iff₀ hσ).mpr h
    linarith

/-- Order equivalence `r ≤ slotRate σSq p ↔ (2 ^ r - 1) * σ² ≤ p` for `σ² > 0` and `p ≥ 0`. -/
theorem le_slotRate_iff {σSq p r : ℝ} (hσ : 0 < σSq) (hp : 0 ≤ p) :
    r ≤ slotRate σSq p ↔ (2 ^ r - 1) * σSq ≤ p := by
  rw [slotRate_def]
  have hpos : 0 < 1 + p / σSq := one_add_div_pos hσ hp
  rw [Real.le_logb_iff_rpow_le one_lt_two hpos]
  constructor
  · intro h
    have hmul : 2 ^ r * σSq ≤ (1 + p / σSq) * σSq :=
      mul_le_mul_of_nonneg_right h hσ.le
    have hid : (1 + p / σSq) * σSq = σSq + p := by
      field_simp [hσ.ne']
    linarith
  · intro h
    have hdiv : 2 ^ r - 1 ≤ p / σSq := (le_div_iff₀ hσ).mpr h
    linarith

/-- Concavity of `p ↦ slotRate σSq p` on `[0, ∞)` for `σ² > 0`. -/
theorem slotRate_concaveOn {σSq : ℝ} (hσ : 0 < σSq) :
    ConcaveOn ℝ (Set.Ici 0) (slotRate σSq) := by
  refine ⟨convex_Ici 0, fun x hx y hy a b ha hb hab ↦ ?_⟩
  simp only [smul_eq_mul, slotRate_def, Real.logb]
  have hlog2 : 0 ≤ Real.log 2 := Real.log_nonneg one_le_two
  have hx' : 1 + x / σSq ∈ Set.Ioi (0 : ℝ) := one_add_div_pos hσ hx
  have hy' : 1 + y / σSq ∈ Set.Ioi (0 : ℝ) := one_add_div_pos hσ hy
  have hconc := (strictConcaveOn_log_Ioi.concaveOn).2 hx' hy' ha hb hab
  simp only [smul_eq_mul] at hconc
  have hid : a * (1 + x / σSq) + b * (1 + y / σSq) = 1 + (a * x + b * y) / σSq := by
    calc a * (1 + x / σSq) + b * (1 + y / σSq)
        = (a + b) + (a * x + b * y) / σSq := by ring
      _ = 1 + (a * x + b * y) / σSq := by rw [hab]
  rw [hid] at hconc
  calc a * (Real.log (1 + x / σSq) / Real.log 2) + b * (Real.log (1 + y / σSq) / Real.log 2)
      = (a * Real.log (1 + x / σSq) + b * Real.log (1 + y / σSq)) / Real.log 2 := by ring
    _ ≤ Real.log (1 + (a * x + b * y) / σSq) / Real.log 2 :=
        div_le_div_of_nonneg_right hconc hlog2

/-- Frame-averaged rate `(1 / N) ∑ n, log₂(1 + pₙ / σ²)` over `N` symbols. -/
@[nolint defsWithUnderscore]
def avgRate (N : ℕ) (σSq : ℝ) (p : Fin N → ℝ) : ℝ :=
  (∑ n : Fin N, slotRate σSq (p n)) / N

/-- Definitional unfolding of `avgRate`. -/
theorem avgRate_def (N : ℕ) (σSq : ℝ) (p : Fin N → ℝ) :
    avgRate N σSq p = (∑ n : Fin N, slotRate σSq (p n)) / N := by
  rfl

/-- Non-negativity of `avgRate` when `σ² > 0` and all slot powers are non-negative. -/
theorem avgRate_nonneg {N : ℕ} {σSq : ℝ} {p : Fin N → ℝ}
    (hσ : 0 < σSq) (hp : ∀ n, 0 ≤ p n) : 0 ≤ avgRate N σSq p := by
  rw [avgRate_def]
  exact div_nonneg (Finset.sum_nonneg fun n _ ↦ slotRate_nonneg hσ (hp n)) (Nat.cast_nonneg N)

/-- If slots with index `≥ activeCount` carry zero power, `avgRate` sums only over
`n.1 < activeCount`. -/
theorem avgRate_eq_sum_lt {N activeCount : ℕ} {σSq : ℝ} {p : Fin N → ℝ}
    (hzero : ∀ n : Fin N, activeCount ≤ n.1 → p n = 0) :
    avgRate N σSq p =
      (∑ n : Fin N with n.1 < activeCount, slotRate σSq (p n)) / N := by
  rw [avgRate_def]
  congr 1
  symm
  refine Finset.sum_subset (Finset.filter_subset _ _) fun n _ hn ↦ ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hn
  rw [hzero n hn, slotRate_zero]

/-- Frame-averaged rate of a uniform allocation on `activeCount ≤ N` slots (`N ≥ 1`). -/
theorem avgRate_uniform {N activeCount : ℕ} (hle : activeCount ≤ N)
    {σSq q : ℝ} :
    avgRate N σSq (fun n : Fin N ↦ if n.1 < activeCount then q else 0) =
      (activeCount : ℝ) / N * slotRate σSq q := by
  rw [avgRate_eq_sum_lt (activeCount := activeCount)]
  · have hcard : (Finset.univ.filter fun n : Fin N ↦ n.1 < activeCount).card = activeCount := by
      let e : {n : Fin N // n.1 < activeCount} ≃ Fin activeCount :=
        { toFun := fun n ↦ ⟨n.1.1, n.2⟩
          invFun := fun i ↦ ⟨⟨i.1, lt_of_lt_of_le i.2 hle⟩, i.2⟩
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl }
      rw [← Fintype.card_coe]
      simpa using Fintype.card_congr e
    have hsum :
        ∑ n : Fin N with n.1 < activeCount,
          slotRate σSq (if n.1 < activeCount then q else 0) =
            (activeCount : ℝ) * slotRate σSq q := by
      calc ∑ n : Fin N with n.1 < activeCount,
            slotRate σSq (if n.1 < activeCount then q else 0)
          = ∑ _n : Fin N with _n.1 < activeCount, slotRate σSq q := by
              refine Finset.sum_congr rfl fun n hn ↦ ?_
              have hlt : n.1 < activeCount := (Finset.mem_filter.mp hn).2
              split_ifs
              rfl
        _ = (activeCount : ℝ) * slotRate σSq q := by
              rw [Finset.sum_const, hcard, nsmul_eq_mul]
    rw [hsum]
    ring
  · intro n hn
    split_ifs with hlt
    · omega
    · rfl

/-- Ideal power consumption `P_cons^ideal = (1 / N) ∑ n, pₙ` (`eq:ideal_cons_model`). -/
@[nolint defsWithUnderscore]
def idealConsPower (N : ℕ) (p : Fin N → ℝ) : ℝ :=
  (∑ n : Fin N, p n) / N

/-- Definitional unfolding of `idealConsPower`. -/
theorem idealConsPower_def (N : ℕ) (p : Fin N → ℝ) :
    idealConsPower N p = (∑ n : Fin N, p n) / N := by
  rfl

/-- Jensen optimality of uniform power allocation under the ideal consumption model
(Section 1): `(2 ^ R - 1) * σ² ≤ P_cons^ideal`, with equality for `pₙ = (2 ^ R - 1) * σ²`. -/
theorem idealConsPower_jensen_le {N : ℕ} (hN : 0 < N) {σSq R : ℝ} (hσ : 0 < σSq)
    {p : Fin N → ℝ} (hp : ∀ n, 0 ≤ p n) (hRate : avgRate N σSq p = R) :
    (2 ^ R - 1) * σSq ≤ idealConsPower N p := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hsum_w : ∑ _n : Fin N, (1 / (N : ℝ)) = 1 := by
    simp [hNpos.ne']
  have hjensen := (slotRate_concaveOn hσ).le_map_sum
    (t := Finset.univ) (w := fun _ : Fin N ↦ 1 / (N : ℝ)) (p := p)
    (fun _ _ ↦ by positivity) hsum_w (fun n _ ↦ hp n)
  have havg_p : ∑ n : Fin N, (1 / (N : ℝ)) • p n = idealConsPower N p := by
    simp only [smul_eq_mul, one_div, ← Finset.mul_sum, idealConsPower_def]
    ring
  have havg_r : ∑ n : Fin N, (1 / (N : ℝ)) • slotRate σSq (p n) = R := by
    simp only [smul_eq_mul]
    rw [← hRate, avgRate_def, ← Finset.mul_sum]
    ring
  rw [havg_p, havg_r] at hjensen
  have hnonneg : 0 ≤ idealConsPower N p :=
    div_nonneg (Finset.sum_nonneg fun n _ ↦ hp n) hNpos.le
  exact (le_slotRate_iff hσ hnonneg).mp hjensen

/-- Uniform allocation across all `N` slots achieves `(2 ^ R - 1) * σ²` under `idealConsPower`
and satisfies `avgRate = R`. -/
theorem idealConsPower_uniform_eq {N : ℕ} (hN : 0 < N) {σSq R : ℝ}
    (hσ : 0 < σSq) (hR : 0 ≤ R) :
    let pStar : Fin N → ℝ := fun _ ↦ (2 ^ R - 1) * σSq
    avgRate N σSq pStar = R ∧ idealConsPower N pStar = (2 ^ R - 1) * σSq := by
  intro pStar
  have hp0 : 0 ≤ (2 ^ R - 1) * σSq := by
    have h1 : (1 : ℝ) ≤ 2 ^ R := Real.one_le_rpow one_le_two hR
    positivity
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  constructor
  · dsimp [pStar]
    rw [avgRate_def]
    have hslot : slotRate σSq ((2 ^ R - 1) * σSq) = R :=
      (slotRate_eq_iff hσ hp0).mpr rfl
    simp [hslot, hNpos.ne']
  · dsimp [pStar]
    rw [idealConsPower_def]
    simp [hNpos.ne']

/-! ### Power Amplifier Models and Active Consumption `(As1)` -/

/-- General PA power model `P_PA(p) = P_{PA,0} + β p^α` (`eq:PA_model`). -/
@[nolint defsWithUnderscore]
def paPower (pPA0 beta alpha p : ℝ) : ℝ :=
  pPA0 + beta * p ^ alpha

/-- Definitional unfolding of `paPower`. -/
theorem paPower_def (pPA0 beta alpha p : ℝ) :
    paPower pPA0 beta alpha p = pPA0 + beta * p ^ alpha := by
  rfl

/-- Concavity of `p ↦ paPower pPA0 beta alpha p` on `[0, ∞)` when `β ≥ 0` and `α ∈ (0, 1]`. -/
theorem paPower_concaveOn {pPA0 beta alpha : ℝ} (hβ : 0 ≤ beta)
    (hα : alpha ∈ Set.Ioc 0 1) :
    ConcaveOn ℝ (Set.Ici 0) (paPower pPA0 beta alpha) := by
  have hrpow : ConcaveOn ℝ (Set.Ici (0 : ℝ)) (fun p : ℝ ↦ p ^ alpha) :=
    Real.concaveOn_rpow hα.1.le hα.2
  refine ⟨convex_Ici 0, fun x hx y hy a b ha hb hab ↦ ?_⟩
  simp only [smul_eq_mul, paPower_def]
  have h1 := hrpow.2 hx hy ha hb hab
  simp only [smul_eq_mul] at h1
  calc a * (pPA0 + beta * x ^ alpha) + b * (pPA0 + beta * y ^ alpha)
      = (a + b) * pPA0 + beta * (a * x ^ alpha + b * y ^ alpha) := by ring
    _ = pPA0 + beta * (a * x ^ alpha + b * y ^ alpha) := by rw [hab, one_mul]
    _ ≤ pPA0 + beta * (a * x + b * y) ^ alpha := by gcongr

/-- Ideal linear PA model `P_PA^ideal(p) = p` (Section 2.1.1). -/
@[nolint defsWithUnderscore]
def paIdeal (p : ℝ) : ℝ := p

/-- Ideal PA equals `paPower 0 1 1`. -/
theorem paIdeal_eq_paPower (p : ℝ) : paIdeal p = paPower 0 1 1 p := by
  simp [paIdeal, paPower]

/-- Class A PA model `P_PA^A(p) = 2 P_sat` (Section 2.1.2). -/
@[nolint defsWithUnderscore]
def paClassA (pSat _p : ℝ) : ℝ := 2 * pSat

/-- Class A PA equals `paPower (2 * pSat) 0 1`. -/
theorem paClassA_eq_paPower (pSat p : ℝ) :
    paClassA pSat p = paPower (2 * pSat) 0 1 p := by
  simp [paClassA, paPower]

/-- Class B PA model `P_PA^B(p) = (4 / π) √P_sat √p` (Section 2.1.3). -/
@[nolint defsWithUnderscore]
def paClassB (pSat p : ℝ) : ℝ := (4 / Real.pi) * Real.sqrt pSat * Real.sqrt p

/-- Class B PA equals `paPower 0 ((4 / π) * √P_sat) (1 / 2)` for `p ≥ 0`. -/
theorem paClassB_eq_paPower (pSat p : ℝ) :
    paClassB pSat p = paPower 0 ((4 / Real.pi) * Real.sqrt pSat) (1 / 2) p := by
  rw [paClassB, paPower_def, zero_add, Real.sqrt_eq_rpow p]

/-- Envelope-tracking PA model (Section 2.1.4). -/
@[nolint defsWithUnderscore]
def paEnvelopeTracking (pSat etaMax a p : ℝ) : ℝ :=
  (a * pSat) / ((1 + a) * etaMax) + p / ((1 + a) * etaMax)

/-- Envelope-tracking PA equals `paPower` with `α = 1`. -/
theorem paEnvelopeTracking_eq_paPower (pSat etaMax a p : ℝ) :
    paEnvelopeTracking pSat etaMax a p =
      paPower ((a * pSat) / ((1 + a) * etaMax)) (1 / ((1 + a) * etaMax)) 1 p := by
  rw [paEnvelopeTracking, paPower_def, Real.rpow_one]
  ring

/-- `ℓ`-way Doherty PA model (Section 2.1.5). -/
@[nolint defsWithUnderscore]
def paDoherty (ell pSat p : ℝ) : ℝ :=
  (4 * pSat / (ell * Real.pi)) *
    if p / pSat ≤ 1 / ell ^ 2 then Real.sqrt (p / pSat)
    else (ell + 1) * Real.sqrt (p / pSat) - 1

/-- For `ℓ = 1` and `0 ≤ p ≤ P_sat` with `P_sat > 0`, the Doherty PA reduces to Class B. -/
theorem paDoherty_one_eq_paClassB {pSat p : ℝ} (hSat : 0 < pSat)
    (hp0 : 0 ≤ p) (hpSat : p ≤ pSat) :
    paDoherty 1 pSat p = paClassB pSat p := by
  rw [paDoherty, paClassB]
  have hle : p / pSat ≤ 1 / (1 : ℝ) ^ 2 := by
    rw [one_pow, div_one]
    exact (div_le_one hSat).mpr hpSat
  split_ifs
  rw [one_mul, Real.sqrt_div hp0]
  calc (4 * pSat / Real.pi) * (Real.sqrt p / Real.sqrt pSat)
      = (4 / Real.pi) * ((pSat / Real.sqrt pSat) * Real.sqrt p) := by ring
    _ = (4 / Real.pi) * Real.sqrt pSat * Real.sqrt p := by
        rw [Real.div_sqrt]
        ring

/-- Power-supply efficiency `η = (1 - σ_DC)(1 - σ_MS)(1 - σ_cool)` (`table:loss_efficiency`). -/
@[nolint defsWithUnderscore]
def supplyEfficiency (σDC σMS σCool : ℝ) : ℝ :=
  (1 - σDC) * (1 - σMS) * (1 - σCool)

/-- Table 1 loss factors (`σ_DC = 7.5%`, `σ_MS = 9.0%`, `σ_cool = 10.0%`) yield exact rational
efficiency `757575 / 1000000` (reported as `75.8%`). -/
theorem supplyEfficiency_table1_eq :
    supplyEfficiency (75 / 1000) (9 / 100) (1 / 10) = 757575 / 1000000 := by
  rw [supplyEfficiency]
  norm_num

/-- Load-dependent average power `P_ld = (γ / N) ∑ n, pₙ^α` (`eq:def_P_ld`). -/
@[nolint defsWithUnderscore]
def loadDepPower (N : ℕ) (γ α : ℝ) (p : Fin N → ℝ) : ℝ :=
  (γ / N) * ∑ n : Fin N, (p n) ^ α

/-- Definitional unfolding of `loadDepPower`. -/
theorem loadDepPower_def (N : ℕ) (γ α : ℝ) (p : Fin N → ℝ) :
    loadDepPower N γ α p = (γ / N) * ∑ n : Fin N, (p n) ^ α := by
  rfl

/-- Active energy `E_active` across a frame of `N` slots of duration `T` (`eq:E_active_model`),
assuming `pₙ = 0` for `n ≥ activeCount` and `α > 0`. -/
@[nolint defsWithUnderscore]
def activeEnergy (N : ℕ) (T p0 γ α : ℝ) (activeCount : ℕ) (p : Fin N → ℝ) : ℝ :=
  T * (activeCount * p0 + γ * ∑ n : Fin N, (p n) ^ α)

/-- Definitional unfolding of `activeEnergy`. -/
theorem activeEnergy_def (N : ℕ) (T p0 γ α : ℝ) (activeCount : ℕ) (p : Fin N → ℝ) :
    activeEnergy N T p0 γ α activeCount p =
      T * (activeCount * p0 + γ * ∑ n : Fin N, (p n) ^ α) := by
  rfl

/-- When `α > 0` and `pₙ = 0` for `n ≥ activeCount`, `∑ n, pₙ^α` restricts to
`n.1 < activeCount`. -/
theorem sum_rpow_eq_sum_lt {N activeCount : ℕ} {α : ℝ} (hα : 0 < α)
    {p : Fin N → ℝ} (hzero : ∀ n : Fin N, activeCount ≤ n.1 → p n = 0) :
    ∑ n : Fin N, (p n) ^ α = ∑ n : Fin N with n.1 < activeCount, (p n) ^ α := by
  symm
  refine Finset.sum_subset (Finset.filter_subset _ _) fun n _ hn ↦ ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hn
  rw [hzero n hn, Real.zero_rpow hα.ne']

/-- Average consumed power `P_cons` under `(As1)` (`eq:P_cons`, `eq:P_cons_As1`). -/
@[nolint defsWithUnderscore]
def avgConsPower (N : ℕ) (T p0 γ α : ℝ) (eSleep : ℝ → ℝ)
    (activeCount : ℕ) (p : Fin N → ℝ) : ℝ :=
  (activeCount : ℝ) / N * p0 + loadDepPower N γ α p +
    eSleep ((N - activeCount : ℕ) * T) / (N * T)

/-- Definitional unfolding of `avgConsPower`. -/
theorem avgConsPower_def (N : ℕ) (T p0 γ α : ℝ) (eSleep : ℝ → ℝ)
    (activeCount : ℕ) (p : Fin N → ℝ) :
    avgConsPower N T p0 γ α eSleep activeCount p =
      (activeCount : ℝ) / N * p0 + loadDepPower N γ α p +
        eSleep ((N - activeCount : ℕ) * T) / (N * T) := by
  rfl

/-- Equivalence `(E_active + E_sleep) / (N T) = avgConsPower` for `N ≥ 1` and `T > 0`
(`eq:P_cons`). -/
theorem avgConsPower_eq_activeEnergy_add_sleepEnergy {N : ℕ} (hN : 0 < N)
    {T p0 γ α : ℝ} (hT : 0 < T) (eSleep : ℝ → ℝ) (activeCount : ℕ) (p : Fin N → ℝ) :
    (activeEnergy N T p0 γ α activeCount p + eSleep ((N - activeCount : ℕ) * T)) / (N * T) =
      avgConsPower N T p0 γ α eSleep activeCount p := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  rw [avgConsPower_def, activeEnergy_def, loadDepPower_def]
  field_simp [hNpos.ne', hT.ne']

/-! ### Sleep Energy Consumption Models `(As2)`–`(As4)` -/

/-- Sleep energy `E_sleep(t) = ∫ x in 0..t, P_sleep(x)` with `E_sleep(0) = 0`. -/
@[nolint defsWithUnderscore]
def sleepEnergy (pSleep : ℝ → ℝ) (t : ℝ) : ℝ :=
  ∫ x in (0 : ℝ)..t, pSleep x

/-- Definitional unfolding of `sleepEnergy`. -/
theorem sleepEnergy_def (pSleep : ℝ → ℝ) (t : ℝ) :
    sleepEnergy pSleep t = ∫ x in (0 : ℝ)..t, pSleep x := by
  rfl

/-- Zero sleep duration consumes zero energy: `E_sleep(0) = 0`. -/
@[simp]
theorem sleepEnergy_zero (pSleep : ℝ → ℝ) : sleepEnergy pSleep 0 = 0 := by
  simp [sleepEnergy]

/-- Non-negativity of `E_sleep(t)` for `t ≥ 0` when `P_sleep ≥ 0` on `[0, ∞)`. -/
theorem sleepEnergy_nonneg {pSleep : ℝ → ℝ} (hnn : ∀ t, 0 ≤ t → 0 ≤ pSleep t)
    {t : ℝ} (ht : 0 ≤ t) : 0 ≤ sleepEnergy pSleep t := by
  rw [sleepEnergy_def]
  exact intervalIntegral.integral_nonneg ht fun x hx ↦ hnn x hx.1

/-- Under `(As2)` (`P_sleep` monotonically non-increasing on `[0, ∞)`), `E_sleep(t)` is a concave
function of the sleep duration `t` on `[0, ∞)`. -/
theorem sleepEnergy_concaveOn {pSleep : ℝ → ℝ} (hanti : AntitoneOn pSleep (Set.Ici 0)) :
    ConcaveOn ℝ (Set.Ici 0) (sleepEnergy pSleep) := by
  refine ⟨convex_Ici 0, fun x hx y hy a b ha hb hab ↦ ?_⟩
  simp only [smul_eq_mul, sleepEnergy_def]
  wlog hxy : x ≤ y generalizing x y a b
  · have hyx : y ≤ x := le_of_not_ge hxy
    have hsym := this y hy x hx b a hb ha (by linarith) hyx
    have hcomm1 :
        b * (∫ t in (0 : ℝ)..y, pSleep t) + a * (∫ t in (0 : ℝ)..x, pSleep t) =
          a * (∫ t in (0 : ℝ)..x, pSleep t) + b * (∫ t in (0 : ℝ)..y, pSleep t) :=
      add_comm _ _
    have hcomm2 : b * y + a * x = a * x + b * y := add_comm _ _
    rwa [hcomm1, hcomm2] at hsym
  set z : ℝ := a * x + b * y
  have hxz : x ≤ z := by
    dsimp [z]
    calc x = (a + b) * x := by rw [hab, one_mul]
      _ = a * x + b * x := by ring
      _ ≤ a * x + b * y := by gcongr
  have hzy : z ≤ y := by
    dsimp [z]
    calc a * x + b * y ≤ a * y + b * y := by gcongr
      _ = (a + b) * y := by ring
      _ = y := by rw [hab, one_mul]
  have hz_nonneg : 0 ≤ z := le_trans hx hxz
  have hint_xy : IntervalIntegrable pSleep volume 0 y := by
    refine (hanti.mono fun t (ht : t ∈ Set.uIcc 0 y) ↦ ?_).intervalIntegrable
    rw [Set.uIcc_of_le (le_trans hx hxy)] at ht
    exact ht.1
  have hsub_xz : Set.uIcc x z ⊆ Set.uIcc 0 y := by
    rw [Set.uIcc_of_le hxz, Set.uIcc_of_le (le_trans hx hxy)]
    exact Set.Icc_subset_Icc hx hzy
  have hsub_zy : Set.uIcc z y ⊆ Set.uIcc 0 y := by
    rw [Set.uIcc_of_le hzy, Set.uIcc_of_le (le_trans hx hxy)]
    exact Set.Icc_subset_Icc hz_nonneg le_rfl
  have hsub_0x : Set.uIcc 0 x ⊆ Set.uIcc 0 y := by
    rw [Set.uIcc_of_le hx, Set.uIcc_of_le (le_trans hx hxy)]
    exact Set.Icc_subset_Icc le_rfl hxy
  have hsub_0z : Set.uIcc 0 z ⊆ Set.uIcc 0 y := by
    rw [Set.uIcc_of_le hz_nonneg, Set.uIcc_of_le (le_trans hx hxy)]
    exact Set.Icc_subset_Icc le_rfl hzy
  have hint_xz : IntervalIntegrable pSleep volume x z := hint_xy.mono_set hsub_xz
  have hint_zy : IntervalIntegrable pSleep volume z y := hint_xy.mono_set hsub_zy
  have hint_0x : IntervalIntegrable pSleep volume 0 x := hint_xy.mono_set hsub_0x
  have hint_0z : IntervalIntegrable pSleep volume 0 z := hint_xy.mono_set hsub_0z
  have hsplit1 : ∫ t in (0 : ℝ)..z, pSleep t =
      (∫ t in (0 : ℝ)..x, pSleep t) + ∫ t in x..z, pSleep t :=
    (intervalIntegral.integral_add_adjacent_intervals hint_0x hint_xz).symm
  have hsplit2 : ∫ t in (0 : ℝ)..y, pSleep t =
      (∫ t in (0 : ℝ)..z, pSleep t) + ∫ t in z..y, pSleep t :=
    (intervalIntegral.integral_add_adjacent_intervals hint_0z hint_zy).symm
  have hlow : (z - x) * pSleep z ≤ ∫ t in x..z, pSleep t := by
    have hconst : ∫ _t in x..z, pSleep z = (z - x) * pSleep z := by simp [smul_eq_mul]
    rw [← hconst]
    refine intervalIntegral.integral_mono_on hxz intervalIntegrable_const hint_xz fun t ht ↦ ?_
    exact hanti (le_trans hx ht.1) hz_nonneg ht.2
  have hhigh : ∫ t in z..y, pSleep t ≤ (y - z) * pSleep z := by
    have hconst : ∫ _t in z..y, pSleep z = (y - z) * pSleep z := by simp [smul_eq_mul]
    rw [← hconst]
    refine intervalIntegral.integral_mono_on hzy hint_zy intervalIntegrable_const fun t ht ↦ ?_
    exact hanti hz_nonneg (le_trans hz_nonneg ht.1) ht.1
  have hid :
      (∫ t in (0 : ℝ)..z, pSleep t) -
        (a * (∫ t in (0 : ℝ)..x, pSleep t) + b * (∫ t in (0 : ℝ)..y, pSleep t)) =
        a * (∫ t in x..z, pSleep t) - b * (∫ t in z..y, pSleep t) := by
    calc (∫ t in (0 : ℝ)..z, pSleep t) -
          (a * (∫ t in (0 : ℝ)..x, pSleep t) + b * (∫ t in (0 : ℝ)..y, pSleep t))
        = ((∫ t in (0 : ℝ)..x, pSleep t) + ∫ t in x..z, pSleep t) -
            (a * (∫ t in (0 : ℝ)..x, pSleep t) +
              b * (((∫ t in (0 : ℝ)..x, pSleep t) + ∫ t in x..z, pSleep t) +
                ∫ t in z..y, pSleep t)) := by rw [hsplit2, hsplit1]
      _ = (1 - a - b) * (∫ t in (0 : ℝ)..x, pSleep t) +
            (1 - b) * (∫ t in x..z, pSleep t) - b * (∫ t in z..y, pSleep t) := by ring
      _ = a * (∫ t in x..z, pSleep t) - b * (∫ t in z..y, pSleep t) := by
            have ha1 : 1 - b = a := by linarith
            have hab0 : 1 - a - b = 0 := by linarith
            rw [hab0, ha1]
            ring
  have hbound : 0 ≤ a * (∫ t in x..z, pSleep t) - b * (∫ t in z..y, pSleep t) := by
    have hA : a * ((z - x) * pSleep z) ≤ a * ∫ t in x..z, pSleep t :=
      mul_le_mul_of_nonneg_left hlow ha
    have hB : b * ∫ t in z..y, pSleep t ≤ b * ((y - z) * pSleep z) :=
      mul_le_mul_of_nonneg_left hhigh hb
    have hzero : a * ((z - x) * pSleep z) - b * ((y - z) * pSleep z) = 0 := by
      have hzx : z - x = b * (y - x) := by
        dsimp [z]
        calc a * x + b * y - x = (a + b - 1) * x + b * (y - x) := by ring
          _ = b * (y - x) := by rw [hab]; ring
      have hyz : y - z = a * (y - x) := by
        dsimp [z]
        calc y - (a * x + b * y) = (1 - a - b) * y + a * (y - x) := by ring
          _ = a * (y - x) := by rw [← hab]; ring
      rw [hzx, hyz]
      ring
    linarith
  linarith

/-- Piecewise-constant successive sleep-mode schedule condition `(As3)` on `S + 1` modes
`0, ..., S` (mode `0` active until `T₁`, ..., mode `S` from `T_S` onward). -/
@[nolint defsWithUnderscore]
def IsSuccessiveSleep (S : ℕ) (thresh power : Fin (S + 1) → ℝ) : Prop :=
  thresh 0 = 0 ∧ Monotone thresh ∧ Antitone power ∧ ∀ s, 0 ≤ power s

/-- Unfolding of `IsSuccessiveSleep`. -/
theorem isSuccessiveSleep_iff (S : ℕ) (thresh power : Fin (S + 1) → ℝ) :
    IsSuccessiveSleep S thresh power ↔
      thresh 0 = 0 ∧ Monotone thresh ∧ Antitone power ∧ ∀ s, 0 ≤ power s := by
  rfl

/-- Cumulative sleep energy `∑_{j < s} P_j (T_{j+1} - T_j)` up to threshold `T_s`. -/
@[nolint defsWithUnderscore]
def cumSleepEnergy (S : ℕ) (thresh power : Fin (S + 1) → ℝ) (s : Fin (S + 1)) : ℝ :=
  ∑ j : Fin S,
    if j.1 < s.1 then
      power ⟨j.1, Nat.lt_succ_of_lt j.2⟩ *
        (thresh ⟨j.1 + 1, Nat.succ_lt_succ j.2⟩ - thresh ⟨j.1, Nat.lt_succ_of_lt j.2⟩)
    else 0

/-- At mode `0`, cumulative sleep energy is `0`. -/
@[simp]
theorem cumSleepEnergy_zero (S : ℕ) (thresh power : Fin (S + 1) → ℝ) :
    cumSleepEnergy S thresh power 0 = 0 := by
  simp [cumSleepEnergy]

/-- Step recurrence `E_cum(s + 1) = E_cum(s) + P_s (T_{s+1} - T_s)`. -/
theorem cumSleepEnergy_succ {S : ℕ} (thresh power : Fin (S + 1) → ℝ) (s : Fin S) :
    cumSleepEnergy S thresh power ⟨s.1 + 1, Nat.succ_lt_succ s.2⟩ =
      cumSleepEnergy S thresh power ⟨s.1, Nat.lt_succ_of_lt s.2⟩ +
        power ⟨s.1, Nat.lt_succ_of_lt s.2⟩ *
          (thresh ⟨s.1 + 1, Nat.succ_lt_succ s.2⟩ - thresh ⟨s.1, Nat.lt_succ_of_lt s.2⟩) := by
  rw [cumSleepEnergy, cumSleepEnergy]
  have hsplit : ∀ j : Fin S,
      (if j.1 < s.1 + 1 then
        power ⟨j.1, Nat.lt_succ_of_lt j.2⟩ *
          (thresh ⟨j.1 + 1, Nat.succ_lt_succ j.2⟩ - thresh ⟨j.1, Nat.lt_succ_of_lt j.2⟩)
      else 0) =
      (if j.1 < s.1 then
        power ⟨j.1, Nat.lt_succ_of_lt j.2⟩ *
          (thresh ⟨j.1 + 1, Nat.succ_lt_succ j.2⟩ - thresh ⟨j.1, Nat.lt_succ_of_lt j.2⟩)
      else 0) +
      (if j = s then
        power ⟨s.1, Nat.lt_succ_of_lt s.2⟩ *
          (thresh ⟨s.1 + 1, Nat.succ_lt_succ s.2⟩ - thresh ⟨s.1, Nat.lt_succ_of_lt s.2⟩)
      else 0) := by
    intro j
    rcases lt_trichotomy j.1 s.1 with hlt | heq | hgt
    · have hlt1 : j.1 < s.1 + 1 := Nat.lt_succ_of_lt hlt
      have hne : j ≠ s := Fin.ne_of_val_ne hlt.ne
      simp [hlt1, hlt, hne]
    · have hj : j = s := Fin.ext heq
      subst hj
      simp
    · have hnot1 : ¬ j.1 < s.1 + 1 := by omega
      have hnot2 : ¬ j.1 < s.1 := by omega
      have hne : j ≠ s := Fin.ne_of_val_ne hgt.ne'
      simp [hnot1, hnot2, hne]
  simp_rw [hsplit, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

/-- Mode-`s` affine sleep energy tangent `L_s(t) = E_cum(s) + (t - T_s) P_s`. -/
@[nolint defsWithUnderscore]
def modeAffineEnergy (S : ℕ) (thresh power : Fin (S + 1) → ℝ)
    (s : Fin (S + 1)) (t : ℝ) : ℝ :=
  cumSleepEnergy S thresh power s + (t - thresh s) * power s

/-- Residual sleep energy constant `Ẽ_s = E_cum(s) - T_s P_s` (Appendix `Reducing_P_sleep`). -/
@[nolint defsWithUnderscore]
def residualSleepEnergy (S : ℕ) (thresh power : Fin (S + 1) → ℝ)
    (s : Fin (S + 1)) : ℝ :=
  cumSleepEnergy S thresh power s - thresh s * power s

/-- Decomposition `L_s(t) = Ẽ_s + t P_s`. -/
theorem modeAffineEnergy_eq_residual (S : ℕ) (thresh power : Fin (S + 1) → ℝ)
    (s : Fin (S + 1)) (t : ℝ) :
    modeAffineEnergy S thresh power s t =
      residualSleepEnergy S thresh power s + t * power s := by
  rw [modeAffineEnergy, residualSleepEnergy]
  ring

/-- Difference between adjacent mode tangents:
`L_{s+1}(t) - L_s(t) = (t - T_{s+1})(P_{s+1} - P_s)`. -/
theorem modeAffineEnergy_succ_sub {S : ℕ} (thresh power : Fin (S + 1) → ℝ)
    (s : Fin S) (t : ℝ) :
    modeAffineEnergy S thresh power ⟨s.1 + 1, Nat.succ_lt_succ s.2⟩ t -
      modeAffineEnergy S thresh power ⟨s.1, Nat.lt_succ_of_lt s.2⟩ t =
        (t - thresh ⟨s.1 + 1, Nat.succ_lt_succ s.2⟩) *
          (power ⟨s.1 + 1, Nat.succ_lt_succ s.2⟩ - power ⟨s.1, Nat.lt_succ_of_lt s.2⟩) := by
  rw [modeAffineEnergy, modeAffineEnergy, cumSleepEnergy_succ]
  ring

/-- Piecewise-constant sleep energy `E_sleep(t)` under `(As3)`, represented as the pointwise
minimum `min_{0 ≤ s ≤ S} (Ẽ_s + t P_s)` across sleep modes `0, ..., S`. -/
@[nolint defsWithUnderscore]
def piecewiseSleepEnergy (S : ℕ) (thresh power : Fin (S + 1) → ℝ) (t : ℝ) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty fun s : Fin (S + 1) ↦
    modeAffineEnergy S thresh power s t

/-- Definitional unfolding of `piecewiseSleepEnergy`. -/
theorem piecewiseSleepEnergy_def (S : ℕ) (thresh power : Fin (S + 1) → ℝ) (t : ℝ) :
    piecewiseSleepEnergy S thresh power t =
      Finset.univ.inf' Finset.univ_nonempty fun s : Fin (S + 1) ↦
        modeAffineEnergy S thresh power s t := by
  rfl

/-- Upper bound `E_sleep(t) ≤ L_s(t)` for every sleep mode `s` and duration `t`. -/
theorem piecewiseSleepEnergy_le (S : ℕ) (thresh power : Fin (S + 1) → ℝ)
    (s : Fin (S + 1)) (t : ℝ) :
    piecewiseSleepEnergy S thresh power t ≤ modeAffineEnergy S thresh power s t :=
  Finset.inf'_le _ (Finset.mem_univ s)

private lemma modeAffineEnergy_le_succ_of_le {S : ℕ} {thresh power : Fin (S + 1) → ℝ}
    (hanti : Antitone power) (k : Fin S) {t : ℝ}
    (ht : t ≤ thresh ⟨k.1 + 1, Nat.succ_lt_succ k.2⟩) :
    modeAffineEnergy S thresh power ⟨k.1, Nat.lt_succ_of_lt k.2⟩ t ≤
      modeAffineEnergy S thresh power ⟨k.1 + 1, Nat.succ_lt_succ k.2⟩ t := by
  have hsub := modeAffineEnergy_succ_sub thresh power k t
  have hP : power ⟨k.1 + 1, Nat.succ_lt_succ k.2⟩ ≤
      power ⟨k.1, Nat.lt_succ_of_lt k.2⟩ :=
    hanti (Fin.mk_le_mk.mpr (Nat.le_succ k.1))
  have hnonpos :
      (t - thresh ⟨k.1 + 1, Nat.succ_lt_succ k.2⟩) *
        (power ⟨k.1 + 1, Nat.succ_lt_succ k.2⟩ - power ⟨k.1, Nat.lt_succ_of_lt k.2⟩) ≥ 0 :=
    mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr ht) (sub_nonpos.mpr hP)
  linarith

private lemma modeAffineEnergy_succ_le_of_le {S : ℕ} {thresh power : Fin (S + 1) → ℝ}
    (hanti : Antitone power) (k : Fin S) {t : ℝ}
    (ht : thresh ⟨k.1 + 1, Nat.succ_lt_succ k.2⟩ ≤ t) :
    modeAffineEnergy S thresh power ⟨k.1 + 1, Nat.succ_lt_succ k.2⟩ t ≤
      modeAffineEnergy S thresh power ⟨k.1, Nat.lt_succ_of_lt k.2⟩ t := by
  have hsub := modeAffineEnergy_succ_sub thresh power k t
  have hP : power ⟨k.1 + 1, Nat.succ_lt_succ k.2⟩ ≤
      power ⟨k.1, Nat.lt_succ_of_lt k.2⟩ :=
    hanti (Fin.mk_le_mk.mpr (Nat.le_succ k.1))
  have hnonpos :
      (t - thresh ⟨k.1 + 1, Nat.succ_lt_succ k.2⟩) *
        (power ⟨k.1 + 1, Nat.succ_lt_succ k.2⟩ - power ⟨k.1, Nat.lt_succ_of_lt k.2⟩) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr ht) (sub_nonpos.mpr hP)
  linarith

private lemma modeAffineEnergy_chain_left {S : ℕ} {thresh power : Fin (S + 1) → ℝ}
    (hmono : Monotone thresh) (hanti : Antitone power) {t : ℝ} :
    ∀ (d : ℕ) (s₁ s₂ : Fin (S + 1)), s₁.1 + d = s₂.1 → thresh s₂ ≤ t →
      modeAffineEnergy S thresh power s₂ t ≤ modeAffineEnergy S thresh power s₁ t
  | 0, s₁, s₂, hd, _ => by
      have h : s₁ = s₂ := Fin.ext (by omega)
      subst h
      exact le_rfl
  | d + 1, s₁, s₂, hd, ht => by
      have hs2_lt : s₂.1 < S + 1 := s₂.isLt
      have hs1_lt : s₁.1 < S := by omega
      let k : Fin S := ⟨s₁.1, hs1_lt⟩
      let smid : Fin (S + 1) := ⟨k.1 + 1, Nat.succ_lt_succ k.2⟩
      have hmid_le : smid ≤ s₂ := Fin.mk_le_mk.mpr (by dsimp [smid, k]; omega)
      have h1 : modeAffineEnergy S thresh power smid t ≤
          modeAffineEnergy S thresh power s₁ t :=
        modeAffineEnergy_succ_le_of_le hanti k (le_trans (hmono hmid_le) ht)
      have h2 : modeAffineEnergy S thresh power s₂ t ≤
          modeAffineEnergy S thresh power smid t :=
        modeAffineEnergy_chain_left hmono hanti d smid s₂ (by dsimp [smid, k]; omega) ht
      exact le_trans h2 h1

private lemma modeAffineEnergy_chain_right {S : ℕ} {thresh power : Fin (S + 1) → ℝ}
    (hmono : Monotone thresh) (hanti : Antitone power) {t : ℝ} :
    ∀ (d : ℕ) (s₁ s₂ : Fin (S + 1)), s₁.1 + d = s₂.1 →
      (∀ h : s₁.1 + 1 < S + 1, t ≤ thresh ⟨s₁.1 + 1, h⟩) →
      modeAffineEnergy S thresh power s₁ t ≤ modeAffineEnergy S thresh power s₂ t
  | 0, s₁, s₂, hd, _ => by
      have h : s₁ = s₂ := Fin.ext (by omega)
      subst h
      exact le_rfl
  | d + 1, s₁, s₂, hd, ht => by
      have hs2_lt : s₂.1 < S + 1 := s₂.isLt
      have hk_lt : s₂.1 - 1 < S := by omega
      let k : Fin S := ⟨s₂.1 - 1, hk_lt⟩
      let smid : Fin (S + 1) := ⟨k.1, Nat.lt_succ_of_lt k.2⟩
      have hs1_succ_lt : s₁.1 + 1 < S + 1 := by omega
      have hs1_succ_le : (⟨s₁.1 + 1, hs1_succ_lt⟩ : Fin (S + 1)) ≤ s₂ :=
        Fin.mk_le_mk.mpr (by omega)
      have ht_s2 : t ≤ thresh s₂ :=
        le_trans (ht hs1_succ_lt) (hmono hs1_succ_le)
      have h1 : modeAffineEnergy S thresh power smid t ≤
          modeAffineEnergy S thresh power s₂ t := by
        have hs2_eq : (⟨k.1 + 1, Nat.succ_lt_succ k.2⟩ : Fin (S + 1)) = s₂ :=
          Fin.ext (by dsimp [k]; omega)
        rw [← hs2_eq]
        exact modeAffineEnergy_le_succ_of_le hanti k (by rwa [hs2_eq])
      have h2 : modeAffineEnergy S thresh power s₁ t ≤
          modeAffineEnergy S thresh power smid t :=
        modeAffineEnergy_chain_right hmono hanti d s₁ smid (by dsimp [smid, k]; omega) ht
      exact le_trans h2 h1

/-- Exactness of mode `s` when `T_s ≤ t` and (either `s = S` or `t ≤ T_{s+1}`). -/
theorem piecewiseSleepEnergy_eq_of_mem {S : ℕ} {thresh power : Fin (S + 1) → ℝ}
    (hmono : Monotone thresh) (hanti : Antitone power) {s : Fin (S + 1)} {t : ℝ}
    (hlo : thresh s ≤ t)
    (hhi : ∀ h : s.1 + 1 < S + 1, t ≤ thresh ⟨s.1 + 1, h⟩) :
    piecewiseSleepEnergy S thresh power t = modeAffineEnergy S thresh power s t := by
  refine le_antisymm (piecewiseSleepEnergy_le S thresh power s t) ?_
  refine Finset.le_inf' Finset.univ_nonempty _ fun s' _ ↦ ?_
  rcases le_total s'.1 s.1 with hle | hle
  · exact modeAffineEnergy_chain_left hmono hanti (s.1 - s'.1) s' s (by omega) hlo
  · exact modeAffineEnergy_chain_right hmono hanti (s'.1 - s.1) s s' (by omega) hhi

/-- Concavity of `piecewiseSleepEnergy S thresh power` on all of `ℝ`. -/
theorem piecewiseSleepEnergy_concaveOn (S : ℕ) (thresh power : Fin (S + 1) → ℝ) :
    ConcaveOn ℝ Set.univ (piecewiseSleepEnergy S thresh power) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  simp only [smul_eq_mul]
  rw [piecewiseSleepEnergy_def (t := a * x + b * y)]
  refine Finset.le_inf' Finset.univ_nonempty _ fun s _ ↦ ?_
  have hle_x : piecewiseSleepEnergy S thresh power x ≤ modeAffineEnergy S thresh power s x :=
    piecewiseSleepEnergy_le S thresh power s x
  have hle_y : piecewiseSleepEnergy S thresh power y ≤ modeAffineEnergy S thresh power s y :=
    piecewiseSleepEnergy_le S thresh power s y
  have hcomb :
      a * piecewiseSleepEnergy S thresh power x + b * piecewiseSleepEnergy S thresh power y ≤
        a * modeAffineEnergy S thresh power s x + b * modeAffineEnergy S thresh power s y :=
    add_le_add (mul_le_mul_of_nonneg_left hle_x ha) (mul_le_mul_of_nonneg_left hle_y hb)
  have haff :
      a * modeAffineEnergy S thresh power s x + b * modeAffineEnergy S thresh power s y =
        modeAffineEnergy S thresh power s (a * x + b * y) := by
    rw [modeAffineEnergy_eq_residual, modeAffineEnergy_eq_residual, modeAffineEnergy_eq_residual]
    calc a * (residualSleepEnergy S thresh power s + x * power s) +
          b * (residualSleepEnergy S thresh power s + y * power s)
        = (a + b) * residualSleepEnergy S thresh power s + (a * x + b * y) * power s := by ring
      _ = residualSleepEnergy S thresh power s + (a * x + b * y) * power s := by rw [hab, one_mul]
  rw [haff] at hcomb
  exact hcomb

/-- Piecewise-constant sleep power `P_sleep(t)` selecting the deepest sleep mode `s` with
`T_s < t` (and `P_0` for `t ≤ 0`). -/
@[nolint defsWithUnderscore]
def piecewiseSleepPower (S : ℕ) (thresh power : Fin (S + 1) → ℝ) (t : ℝ) : ℝ :=
  if h : ∃ s : Fin (S + 1), thresh s < t then
    power ((Finset.univ.filter fun s : Fin (S + 1) ↦ thresh s < t).max'
      (let ⟨s, hs⟩ := h; ⟨s, Finset.mem_filter.mpr ⟨Finset.mem_univ s, hs⟩⟩))
  else
    power 0

private lemma piecewiseSleepPower_antitone {S : ℕ} {thresh power : Fin (S + 1) → ℝ}
    (hanti : Antitone power) : Antitone (piecewiseSleepPower S thresh power) := by
  intro x y hxy
  rw [piecewiseSleepPower, piecewiseSleepPower]
  split_ifs with hy hx hx
  · apply hanti
    refine Finset.max'_le _ _ _ fun s hs ↦ ?_
    have hsx : thresh s < x := (Finset.mem_filter.mp hs).2
    refine Finset.le_max' (Finset.univ.filter fun s' : Fin (S + 1) ↦ thresh s' < y) s ?_
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ s, lt_of_lt_of_le hsx hxy⟩
  · exact hanti (Fin.zero_le _)
  · exfalso
    obtain ⟨s, hs⟩ := hx
    exact hy ⟨s, lt_of_lt_of_le hs hxy⟩
  · exact le_rfl

private lemma piecewiseSleepPower_eq_of_Ioc {S : ℕ} {thresh power : Fin (S + 1) → ℝ}
    (hmono : Monotone thresh) {s : Fin (S + 1)} {t : ℝ}
    (hlo : thresh s < t)
    (hhi : ∀ h : s.1 + 1 < S + 1, t ≤ thresh ⟨s.1 + 1, h⟩) :
    piecewiseSleepPower S thresh power t = power s := by
  rw [piecewiseSleepPower]
  split_ifs with hex
  · congr 1
    refine le_antisymm ?_ ?_
    · refine Finset.max'_le _ _ _ fun s' hs' ↦ ?_
      have hlt : thresh s' < t := (Finset.mem_filter.mp hs').2
      by_contra hnot
      push Not at hnot
      have hnot_nat : s.1 + 1 ≤ s'.1 := Fin.lt_def.mp hnot
      have hs1 : s.1 + 1 < S + 1 := Nat.lt_of_le_of_lt hnot_nat s'.isLt
      have hle_t : t ≤ thresh s' := le_trans (hhi hs1) (hmono (Fin.mk_le_mk.mpr hnot_nat))
      linarith
    · exact Finset.le_max' _ s (Finset.mem_filter.mpr ⟨Finset.mem_univ s, hlo⟩)
  · exact False.elim (hex ⟨s, hlo⟩)

private lemma integral_piecewiseSleepPower_aux {S : ℕ} {thresh power : Fin (S + 1) → ℝ}
    (hzero : thresh 0 = 0) (hmono : Monotone thresh) (hanti : Antitone power) :
    ∀ (k : ℕ), k < S + 1 → ∀ (t : ℝ), 0 ≤ t →
      (∀ h : k + 1 < S + 1, t ≤ thresh ⟨k + 1, h⟩) →
      ∫ x in (0 : ℝ)..t, piecewiseSleepPower S thresh power x =
        piecewiseSleepEnergy S thresh power t
  | 0, _hk, t, ht0, hhi => by
      have hpe : piecewiseSleepEnergy S thresh power t =
          modeAffineEnergy S thresh power 0 t :=
        piecewiseSleepEnergy_eq_of_mem hmono hanti (by rw [hzero]; exact ht0) hhi
      rw [hpe, modeAffineEnergy, cumSleepEnergy_zero, hzero, zero_add, sub_zero]
      rcases eq_or_lt_of_le ht0 with rfl | htpos
      · simp
      · rw [intervalIntegral.integral_of_le htpos.le]
        have hcongr : Set.EqOn (piecewiseSleepPower S thresh power) (fun _ ↦ power 0)
            (Set.Ioc 0 t) := by
          intro x hx
          exact piecewiseSleepPower_eq_of_Ioc hmono (by rw [hzero]; exact hx.1)
            fun h ↦ le_trans hx.2 (hhi h)
        rw [MeasureTheory.setIntegral_congr_fun measurableSet_Ioc hcongr,
          MeasureTheory.setIntegral_const, smul_eq_mul, Real.volume_real_Ioc_of_le htpos.le,
          sub_zero]
  | k + 1, hk, t, ht0, hhi => by
      have hk_prev : k < S + 1 := Nat.lt_of_succ_lt hk
      let sk : Fin (S + 1) := ⟨k, hk_prev⟩
      let sk1 : Fin (S + 1) := ⟨k + 1, hk⟩
      rcases le_total t (thresh sk1) with hle | hge
      · exact integral_piecewiseSleepPower_aux hzero hmono hanti k hk_prev t ht0
          (fun _ ↦ hle)
      · have hT_nonneg : 0 ≤ thresh sk1 := by
          rw [← hzero]
          exact hmono (Fin.zero_le sk1)
        have ih := integral_piecewiseSleepPower_aux hzero hmono hanti k hk_prev
          (thresh sk1) hT_nonneg (fun _ ↦ le_rfl)
        have hpe_T : piecewiseSleepEnergy S thresh power (thresh sk1) =
            cumSleepEnergy S thresh power sk1 := by
          have hTk_le : thresh sk ≤ thresh sk1 :=
            hmono (Fin.mk_le_mk.mpr (Nat.le_succ k))
          rw [piecewiseSleepEnergy_eq_of_mem hmono hanti hTk_le (fun _ ↦ le_rfl)]
          have hsub := modeAffineEnergy_succ_sub thresh power ⟨k, Nat.lt_succ_iff.mp hk⟩
            (thresh sk1)
          have h0 : modeAffineEnergy S thresh power sk1 (thresh sk1) =
              cumSleepEnergy S thresh power sk1 := by
            rw [modeAffineEnergy, sub_self, zero_mul, add_zero]
          linarith
        have hint1 : IntervalIntegrable (piecewiseSleepPower S thresh power) volume
            0 (thresh sk1) :=
          ((piecewiseSleepPower_antitone hanti).antitoneOn
            (Set.uIcc 0 (thresh sk1))).intervalIntegrable
        have hint2 : IntervalIntegrable (piecewiseSleepPower S thresh power) volume
            (thresh sk1) t := by
          rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hge]
          have hcongr : Set.EqOn (piecewiseSleepPower S thresh power) (fun _ ↦ power sk1)
              (Set.Ioc (thresh sk1) t) := by
            intro x hx
            exact piecewiseSleepPower_eq_of_Ioc hmono hx.1 fun h ↦ le_trans hx.2 (hhi h)
          exact (integrableOn_const (C := power sk1) (hs := measure_Ioc_lt_top.ne)).congr_fun
            hcongr.symm measurableSet_Ioc
        have hsplit := intervalIntegral.integral_add_adjacent_intervals hint1 hint2
        have hint_tail :
            ∫ x in (thresh sk1)..t, piecewiseSleepPower S thresh power x =
              (t - thresh sk1) * power sk1 := by
          rw [intervalIntegral.integral_of_le hge]
          have hcongr : Set.EqOn (piecewiseSleepPower S thresh power) (fun _ ↦ power sk1)
              (Set.Ioc (thresh sk1) t) := by
            intro x hx
            exact piecewiseSleepPower_eq_of_Ioc hmono hx.1 fun h ↦ le_trans hx.2 (hhi h)
          rw [MeasureTheory.setIntegral_congr_fun measurableSet_Ioc hcongr,
            MeasureTheory.setIntegral_const, smul_eq_mul, Real.volume_real_Ioc_of_le hge]
        have hpe_t : piecewiseSleepEnergy S thresh power t =
            modeAffineEnergy S thresh power sk1 t :=
          piecewiseSleepEnergy_eq_of_mem hmono hanti hge hhi
        rw [← hsplit, ih, hpe_T, hint_tail, hpe_t, modeAffineEnergy]

/-- Under `(As3)`, the integral `sleepEnergy (piecewiseSleepPower S thresh power) t` equals the
closed-form piecewise affine minimum `piecewiseSleepEnergy S thresh power t` for all `t ≥ 0`. -/
theorem sleepEnergy_piecewiseSleepPower_eq {S : ℕ} {thresh power : Fin (S + 1) → ℝ}
    (hsched : IsSuccessiveSleep S thresh power) {t : ℝ} (ht : 0 ≤ t) :
    sleepEnergy (piecewiseSleepPower S thresh power) t =
      piecewiseSleepEnergy S thresh power t := by
  rw [sleepEnergy_def]
  exact integral_piecewiseSleepPower_aux hsched.1 hsched.2.1 hsched.2.2.1 S
    (Nat.lt_succ_self S) t ht fun h ↦ False.elim (Nat.lt_irrefl _ h)

/-- Constant sleep power consumption model `(As4)` (`eq:P_cons_As4`):
`P_cons = (N_a / N) P_0 + (γ / N) ∑ n, pₙ^α + ((N - N_a) / N) P_sleep`. -/
@[nolint defsWithUnderscore]
def avgConsPowerConstSleep (N : ℕ) (p0 pSleep γ α : ℝ)
    (activeCount : ℕ) (p : Fin N → ℝ) : ℝ :=
  (activeCount : ℝ) / N * p0 + loadDepPower N γ α p +
    ((N - activeCount : ℕ) : ℝ) / N * pSleep

/-- Definitional unfolding of `avgConsPowerConstSleep`. -/
theorem avgConsPowerConstSleep_def (N : ℕ) (p0 pSleep γ α : ℝ)
    (activeCount : ℕ) (p : Fin N → ℝ) :
    avgConsPowerConstSleep N p0 pSleep γ α activeCount p =
      (activeCount : ℝ) / N * p0 + loadDepPower N γ α p +
        ((N - activeCount : ℕ) : ℝ) / N * pSleep := by
  rfl

/-- Agreement between general `avgConsPower` (with `E_sleep(t) = P_sleep * t`) and
`avgConsPowerConstSleep` for `T > 0`. -/
theorem avgConsPower_constSleep_eq (N : ℕ) {T : ℝ} (hT : 0 < T)
    (p0 pSleep γ α : ℝ) (activeCount : ℕ) (p : Fin N → ℝ) :
    avgConsPower N T p0 γ α (fun t ↦ pSleep * t) activeCount p =
      avgConsPowerConstSleep N p0 pSleep γ α activeCount p := by
  rw [avgConsPower_def, avgConsPowerConstSleep_def]
  have hterm : pSleep * (((N - activeCount : ℕ) : ℝ) * T) / (N * T) =
      ((N - activeCount : ℕ) : ℝ) / N * pSleep := by
    by_cases hN : N = 0
    · subst hN
      simp
    · have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hN)
      field_simp [hNpos.ne', hT.ne']
  rw [hterm]

/-- Table 2 3GPP successive sleep duration thresholds `[0, 0, 6e-3, 50e-3, 1]` (in seconds,
with `S = 4` sleep modes: no sleep, micro, light, deep, hibernating). -/
@[nolint defsWithUnderscore]
def table2Thresh : Fin 5 → ℝ
  | ⟨0, _⟩ => 0
  | ⟨1, _⟩ => 0
  | ⟨2, _⟩ => 6 / 1000
  | ⟨3, _⟩ => 50 / 1000
  | ⟨4, _⟩ => 1

/-- Table 2 3GPP sleep mode powers `[110, 50, 25, 1, 0.1]` (in Watts, with `P_3 = 1` W). -/
@[nolint defsWithUnderscore]
def table2Power : Fin 5 → ℝ
  | ⟨0, _⟩ => 110
  | ⟨1, _⟩ => 50
  | ⟨2, _⟩ => 25
  | ⟨3, _⟩ => 1
  | ⟨4, _⟩ => 1 / 10

/-- Verification that the 3GPP Table 2 parameters satisfy `(As3)` (`IsSuccessiveSleep 4`). -/
theorem table2_isSuccessiveSleep : IsSuccessiveSleep 4 table2Thresh table2Power := by
  refine ⟨rfl, ?_, ?_, ?_⟩
  · intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [table2Thresh] <;> norm_num
  · intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [table2Power] <;> norm_num
  · intro i
    fin_cases i <;> norm_num [table2Power]

end Papers.arxiv_2303_17898

end

