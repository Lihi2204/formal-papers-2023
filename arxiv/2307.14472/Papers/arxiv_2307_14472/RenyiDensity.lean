module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Piotr Bialas, Zdzislaw Burda, Desmond A.
   Johnston, "R\'enyi Entropy of Zeta-Urns", arXiv:2307.14472 (v1),
   https://arxiv.org/abs/2307.14472, DOI: https://doi.org/10.1103/PhysRevE.108.064108. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Basic.ENNReal.Real
public import Papers.arxiv_2307_14472.BetaRegularity

import PaperLib.Analysis.SpecialFunctions.RealPolylog
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Maximal Energy Density, R\'enyi Entropy Density, and R\'enyi Divergence Density

Formalizes the maximal energy density `maxEnergyDensity r`, the extreme-temperature asymptotics
of `thermoPotential β r`, the asymptotic R\'enyi entropy density `renyiDensity`, the asymptotic
R\'enyi divergence density `renyiDivDensity`, the `λ → 0⁺, 1, ∞` limits, and the Case-1
correction to `Eq. (h1)` from *R\'enyi Entropy of Zeta-Urns* (`arXiv:2307.14472v1`):

* `maxEnergyDensity`, `neg_mul_maxEnergyDensity_le_thermoPotential`,
  `tendsto_thermoPotential_div_neg_atBot`, `tendsto_thermoPotential_atTop`: maximal energy per
  particle governing `β → -∞` and large-`β` vanishing `φ(β, r) → 0`.
* `renyiDensity`, `renyiDensity_zero`, `renyiDensity_zero_eq_binEntropy`, `renyiDensity_one`,
  `renyiDensity_top_of_nonneg`, `renyiDensity_top_of_neg`, `renyiDensity_ofReal`,
  `tendsto_renyiDensity_nhdsGT_zero`, `tendsto_renyiDensity_nhdsNE_one`,
  `tendsto_renyiDensity_atTop`: asymptotic R\'enyi entropy density and order limits.
* `renyiDivDensity`, `renyiDivDensity_ofReal`, `renyiDivDensity_one`,
  `tendsto_renyiDivDensity_nhdsNE_one`: asymptotic R\'enyi and Kullback--Leibler divergence
  densities.
* `eq_h1_paper_counterexample`: Case-1 counterexample refuting the unscaled `Eq. (h1)` formula
  `φ - ∂_β φ` at `(β, r) = (2, 1/2)`.

## Main declarations

* `maxEnergyDensity`, `maxEnergyDensity_def`, `maxEnergyDensity_nonneg`,
  `maxEnergyDensity_le_neg_mul_log`, `continuousOn_maxEnergyDensity`,
  `neg_mul_maxEnergyDensity_le_thermoPotential`, `tendsto_thermoPotential_div_neg_atBot`,
  `tendsto_thermoPotential_atTop`.
* `renyiDensity`, `renyiDensity_zero`, `renyiDensity_zero_eq_binEntropy`, `renyiDensity_one`,
  `renyiDensity_top_of_nonneg`, `renyiDensity_top_of_neg`, `renyiDensity_ofReal`,
  `tendsto_renyiDensity_nhdsGT_zero`, `tendsto_renyiDensity_nhdsNE_one`,
  `tendsto_renyiDensity_atTop`, `eq_h1_paper_counterexample`.
* `renyiDivDensity`, `renyiDivDensity_ofReal`, `renyiDivDensity_one`,
  `tendsto_renyiDivDensity_nhdsNE_one`.

## Source correspondence

* `main.tex` (`arXiv:2307.14472v1`):
  - Eqs. `(\ref{hphi})`--`(\ref{h1})` (`L232-L256`): `renyiDensity`,
    `renyiDensity_zero_eq_binEntropy`, `renyiDensity_top_of_nonneg`,
    `tendsto_renyiDensity_nhdsNE_one`, `eq_h1_paper_counterexample`.
  - Eqs. `(23)`, `(27)` (`L497-L531`): `renyiDivDensity`, `tendsto_renyiDivDensity_nhdsNE_one`.

## Formalization Notes

* `eq_h1_paper_counterexample`: `main.tex:252` (`Eq. (h1)`) writes `h_1(β, r) = φ - ∂_β φ`,
  omitting the factor `β` from L'Hôpital's rule on `(φ(λ β, r) - λ φ(β, r)) / (1 - λ)`. The
  exact formula is `renyiDensity 1 β r = φ(β, r) - β * ∂_β φ(β, r)`.
* `renyiDensity_top_of_neg`: `main.tex:238` states `h_∞(β, r) = φ(β, r)`, which holds for
  `β ≥ 0` (`renyiDensity_top_of_nonneg`) whereas for `β < 0`,
  `h_∞(β, r) = φ(β, r) + β * maxEnergyDensity r`.
-/

public section

namespace Papers.arxiv_2307_14472

open scoped BigOperators ENNReal Finset Topology
open Filter

/-! ### Maximal Energy Density and Extreme-`β` Asymptotics -/

private lemma one_le_floor_inv {r : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1) :
    1 ≤ Nat.floor (1 / r) :=
  (Nat.le_floor_iff (div_nonneg zero_le_one hr0.le)).mpr (by simpa using (one_le_div hr0).mpr hr1)

/-- Exact thermodynamic limit of `(1 / S) * max_σ E_σ` for integer box occupancies `s_i ≥ 1`
with `N / S → r ∈ (0, 1)`, attained by concentrating occupancies in `{k, k + 1}` with
`k = ⌊1 / r⌋`. Equals `-r log r` iff `1 / r ∈ ℕ`. -/
noncomputable def maxEnergyDensity (r : ℝ) : ℝ :=
  let k : ℕ := Nat.floor (1 / r)
  ((k + 1 : ℝ) * r - 1) * Real.log (k : ℝ) + (1 - (k : ℝ) * r) * Real.log (k + 1 : ℝ)

/-- Definitional formula for `maxEnergyDensity`. -/
theorem maxEnergyDensity_def (r : ℝ) :
    maxEnergyDensity r =
      let k : ℕ := Nat.floor (1 / r)
      ((k + 1 : ℝ) * r - 1) * Real.log (k : ℝ) + (1 - (k : ℝ) * r) * Real.log (k + 1 : ℝ) := by
  dsimp only [maxEnergyDensity]

/-- For `r ∈ (0, 1)`, `0 ≤ maxEnergyDensity r`. -/
theorem maxEnergyDensity_nonneg {r : ℝ} (hr : r ∈ Set.Ioo 0 1) :
    0 ≤ maxEnergyDensity r := by
  let k : ℕ := Nat.floor (1 / r)
  have hk1 : 1 ≤ k := one_le_floor_inv hr.1 hr.2.le
  have hlo : (k : ℝ) ≤ 1 / r := Nat.floor_le (div_nonneg zero_le_one hr.1.le)
  have hhi : 1 / r < (k : ℝ) + 1 := Nat.lt_floor_add_one (1 / r)
  have hhi' : 1 < ((k : ℝ) + 1) * r := by
    have := (div_lt_iff₀ hr.1).mp hhi
    linarith
  have hlo' : (k : ℝ) * r ≤ 1 := (le_div_iff₀ hr.1).mp hlo
  have hc1 : 0 ≤ (k + 1 : ℝ) * r - 1 := by linarith
  have hc2 : 0 ≤ 1 - (k : ℝ) * r := by linarith
  have hl1 : 0 ≤ Real.log (k : ℝ) := Real.log_nonneg (by exact_mod_cast hk1)
  have hl2 : 0 ≤ Real.log (k + 1 : ℝ) := Real.log_nonneg (by linarith [hk1])
  rw [maxEnergyDensity_def]
  exact add_nonneg (mul_nonneg hc1 hl1) (mul_nonneg hc2 hl2)

/-- For `r ∈ (0, 1)`, `maxEnergyDensity r ≤ -r * Real.log r` (with equality iff `1 / r ∈ ℕ`). -/
theorem maxEnergyDensity_le_neg_mul_log {r : ℝ} (hr : r ∈ Set.Ioo 0 1) :
    maxEnergyDensity r ≤ -r * Real.log r := by
  let k : ℕ := Nat.floor (1 / r)
  have hk1 : 1 ≤ k := one_le_floor_inv hr.1 hr.2.le
  let w₁ : ℝ := (k + 1 : ℝ) - 1 / r
  let w₂ : ℝ := 1 / r - (k : ℝ)
  have hw₁ : 0 ≤ w₁ := by
    dsimp only [w₁]; linarith [Nat.lt_floor_add_one (1 / r)]
  have hw₂ : 0 ≤ w₂ := by
    dsimp only [w₂]; linarith [Nat.floor_le (div_nonneg zero_le_one hr.1.le)]
  have hw : w₁ + w₂ = 1 := by dsimp only [w₁, w₂]; ring
  have hcomb : w₁ * (k : ℝ) + w₂ * (k + 1 : ℝ) = 1 / r := by dsimp only [w₁, w₂]; ring
  have hconc := strictConcaveOn_log_Ioi.concaveOn.2
    (Set.mem_Ioi.mpr (by positivity : (0 : ℝ) < (k : ℝ)))
    (Set.mem_Ioi.mpr (by positivity : (0 : ℝ) < (k : ℝ) + 1)) hw₁ hw₂ hw
  simp only [smul_eq_mul] at hconc
  rw [hcomb, Real.log_div one_ne_zero hr.1.ne', Real.log_one, zero_sub] at hconc
  rw [maxEnergyDensity_def]
  have hmul := mul_le_mul_of_nonneg_left hconc hr.1.le
  calc ((k + 1 : ℝ) * r - 1) * Real.log (k : ℝ) + (1 - (k : ℝ) * r) * Real.log (k + 1 : ℝ)
      = r * (w₁ * Real.log (k : ℝ) + w₂ * Real.log (k + 1 : ℝ)) := by
        dsimp only [w₁, w₂]; field_simp [hr.1.ne']
    _ ≤ r * (-Real.log r) := hmul
    _ = -r * Real.log r := by ring

/-- Continuity of `maxEnergyDensity` on `(0, 1)`. -/
theorem continuousOn_maxEnergyDensity : ContinuousOn maxEnergyDensity (Set.Ioo 0 1) := by
  intro r₀ hr₀
  let k₀ : ℕ := Nat.floor (1 / r₀)
  have hk₀ : 1 ≤ k₀ := one_le_floor_inv hr₀.1 hr₀.2.le
  have hlo : (k₀ : ℝ) ≤ 1 / r₀ := Nat.floor_le (div_nonneg zero_le_one hr₀.1.le)
  have hhi : 1 / r₀ < (k₀ : ℝ) + 1 := Nat.lt_floor_add_one (1 / r₀)
  let gL : ℝ → ℝ := fun r ↦
    ((k₀ + 1 : ℝ) * r - 1) * Real.log (k₀ : ℝ) + (1 - (k₀ : ℝ) * r) * Real.log (k₀ + 1 : ℝ)
  rcases eq_or_lt_of_le hlo with heq | hgt
  · have hk2 : 2 ≤ k₀ := by
      by_contra hlt
      have hk_eq : k₀ = 1 := by omega
      rw [hk_eq, Nat.cast_one, eq_div_iff hr₀.1.ne', one_mul] at heq
      linarith [hr₀.2]
    have hr0_k : (k₀ : ℝ) * r₀ = 1 := by rw [heq, div_mul_cancel₀ _ hr₀.1.ne']
    have hval0 : maxEnergyDensity r₀ = r₀ * Real.log (k₀ : ℝ) := by
      rw [maxEnergyDensity_def]
      change ((k₀ + 1 : ℝ) * r₀ - 1) * Real.log (k₀ : ℝ) +
        (1 - (k₀ : ℝ) * r₀) * Real.log (k₀ + 1 : ℝ) = _
      rw [add_mul, one_mul, hr0_k, add_sub_cancel_left, sub_self, zero_mul, add_zero]
    let gR : ℝ → ℝ := fun r ↦
      ((k₀ : ℝ) * r - 1) * Real.log (k₀ - 1 : ℝ) + (1 - (k₀ - 1 : ℝ) * r) * Real.log (k₀ : ℝ)
    have hgL0 : gL r₀ = maxEnergyDensity r₀ := by
      dsimp only [gL]
      rw [hval0, add_mul, one_mul, hr0_k, add_sub_cancel_left, sub_self, zero_mul, add_zero]
    have hgR0 : gR r₀ = maxEnergyDensity r₀ := by
      dsimp only [gR]
      rw [hval0, hr0_k, sub_self, zero_mul, zero_add]
      congr 1; linarith
    have hcL : ContinuousWithinAt maxEnergyDensity (Set.Iic r₀) r₀ := by
      have hgL_cont : ContinuousAt gL r₀ := by fun_prop
      have ha_lt : 1 / ((k₀ : ℝ) + 1) < r₀ := by
        rw [div_lt_iff₀ (by positivity : (0 : ℝ) < (k₀ : ℝ) + 1)]
        nlinarith [hr0_k, hr₀.1]
      refine (hgL_cont.continuousWithinAt).congr_of_eventuallyEq ?_ hgL0.symm
      filter_upwards [nhdsWithin_le_nhds (s := Set.Iic r₀) (Ioi_mem_nhds ha_lt),
        self_mem_nhdsWithin] with r hr_lo hr_hi
      have hr_pos : 0 < r := lt_trans (by positivity) hr_lo
      have h1 : (k₀ : ℝ) ≤ 1 / r := by
        rw [heq]; exact one_div_le_one_div_of_le hr_pos hr_hi
      have h2 : 1 / r < (k₀ : ℝ) + 1 := by
        rw [div_lt_iff₀ hr_pos]
        have h := (div_lt_iff₀ (by positivity : (0 : ℝ) < (k₀ : ℝ) + 1)).mp hr_lo
        linarith
      have hfl : Nat.floor (1 / r) = k₀ :=
        (Nat.floor_eq_iff (div_nonneg zero_le_one hr_pos.le)).mpr ⟨h1, h2⟩
      rw [maxEnergyDensity_def]
      dsimp only [gL]
      rw [hfl]
    have hcR : ContinuousWithinAt maxEnergyDensity (Set.Ici r₀) r₀ := by
      have hgR_cont : ContinuousAt gR r₀ := by fun_prop
      have hb_pos : (0 : ℝ) < (k₀ : ℝ) - 1 := by
        have : (2 : ℝ) ≤ (k₀ : ℝ) := by exact_mod_cast hk2
        linarith
      have hr_lt_b : r₀ < 1 / ((k₀ : ℝ) - 1) := by
        rw [lt_div_iff₀ hb_pos]
        nlinarith [hr0_k, hr₀.1]
      refine (hgR_cont.continuousWithinAt).congr_of_eventuallyEq ?_ hgR0.symm
      filter_upwards [nhdsWithin_le_nhds (s := Set.Ici r₀) (Iio_mem_nhds hr_lt_b),
        self_mem_nhdsWithin] with r hr_hi hr_lo
      rcases eq_or_lt_of_le (Set.mem_Ici.mp hr_lo) with rfl | hr_gt
      · exact hgR0.symm
      · have hr_pos : 0 < r := hr₀.1.trans hr_gt
        have h1 : ((k₀ - 1 : ℕ) : ℝ) ≤ 1 / r := by
          rw [Nat.cast_sub (by omega), Nat.cast_one]
          have h := (lt_div_iff₀ hb_pos).mp hr_hi
          exact ((lt_div_iff₀ hr_pos).mpr (by linarith)).le
        have h2 : 1 / r < ((k₀ - 1 : ℕ) : ℝ) + 1 := by
          rw [Nat.cast_sub (by omega), Nat.cast_one, sub_add_cancel, heq]
          exact one_div_lt_one_div_of_lt hr₀.1 hr_gt
        have hfl : Nat.floor (1 / r) = k₀ - 1 :=
          (Nat.floor_eq_iff (div_nonneg zero_le_one hr_pos.le)).mpr ⟨h1, h2⟩
        rw [maxEnergyDensity_def]
        dsimp only [gR]
        rw [hfl, Nat.cast_sub (by omega), Nat.cast_one, sub_add_cancel]
    have hc : ContinuousAt maxEnergyDensity r₀ := by
      rw [← continuousWithinAt_univ, ← Set.Iic_union_Ici (a := r₀)]
      exact hcL.union hcR
    exact hc.continuousWithinAt
  · have ha_lt : 1 / ((k₀ : ℝ) + 1) < r₀ := by
      rw [div_lt_iff₀ (by positivity : (0 : ℝ) < (k₀ : ℝ) + 1)]
      have h := (div_lt_iff₀ hr₀.1).mp hhi
      linarith
    have hb_gt : r₀ < 1 / (k₀ : ℝ) := by
      rw [lt_div_iff₀ (by positivity : (0 : ℝ) < (k₀ : ℝ))]
      have h := (lt_div_iff₀ hr₀.1).mp hgt
      linarith
    have heq_nhds : maxEnergyDensity =ᶠ[nhds r₀] gL := by
      filter_upwards [Ioo_mem_nhds ha_lt hb_gt] with r hr
      have hr_pos : 0 < r := lt_trans (by positivity) hr.1
      have h1 : (k₀ : ℝ) ≤ 1 / r := by
        have h := (lt_div_iff₀ (by positivity : (0 : ℝ) < (k₀ : ℝ))).mp hr.2
        exact ((lt_div_iff₀ hr_pos).mpr (by linarith)).le
      have h2 : 1 / r < (k₀ : ℝ) + 1 := by
        rw [div_lt_iff₀ hr_pos]
        have h := (div_lt_iff₀ (by positivity : (0 : ℝ) < (k₀ : ℝ) + 1)).mp hr.1
        linarith
      have hfl : Nat.floor (1 / r) = k₀ :=
        (Nat.floor_eq_iff (div_nonneg zero_le_one hr_pos.le)).mpr ⟨h1, h2⟩
      rw [maxEnergyDensity_def]
      dsimp only [gL]
      rw [hfl]
    exact ((by fun_prop : ContinuousAt gL r₀).congr heq_nhds.symm).continuousWithinAt

/-- Global variational lower bound `-β * maxEnergyDensity r ≤ thermoPotential β r` valid for all
`β : ℝ` and `r ∈ (0, 1)`. -/
theorem neg_mul_maxEnergyDensity_le_thermoPotential (β : ℝ) {r : ℝ} (hr : r ∈ Set.Ioo 0 1) :
    (-β) * maxEnergyDensity r ≤ thermoPotential β r := by
  let k : ℕ := Nat.floor (1 / r)
  have hk1 : 1 ≤ k := one_le_floor_inv hr.1 hr.2.le
  have hlo : (k : ℝ) ≤ 1 / r := Nat.floor_le (div_nonneg zero_le_one hr.1.le)
  have hhi : 1 / r < (k : ℝ) + 1 := Nat.lt_floor_add_one (1 / r)
  let w₁ : ℝ := (k + 1 : ℝ) - 1 / r
  let w₂ : ℝ := 1 / r - (k : ℝ)
  have hw₁ : 0 ≤ w₁ := by dsimp only [w₁]; linarith
  have hw₂ : 0 ≤ w₂ := by dsimp only [w₂]; linarith
  have hw : w₁ + w₂ = 1 := by dsimp only [w₁, w₂]; ring
  have hterm : ∀ α : ℝ, 0 < α →
      (-β) * maxEnergyDensity r ≤ α + r * generatingFun β α := by
    intro α hα
    have hz : |Real.exp (-α)| < 1 := by
      rw [abs_of_pos (Real.exp_pos _), Real.exp_lt_one_iff]; linarith
    have hsum := Real.summable_polylog_term β hz
    have hge_term (m : ℕ) (hm : 1 ≤ m) :
        (Real.exp (-α)) ^ m / (m : ℝ) ^ β ≤ Real.polylog β (Real.exp (-α)) := by
      rw [Real.polylog_def]
      have hterm_eq : (Real.exp (-α)) ^ ((m - 1) + 1) / ((m - 1 : ℕ) + 1 : ℝ) ^ β =
          (Real.exp (-α)) ^ m / (m : ℝ) ^ β := by
        rw [Nat.sub_add_cancel hm]
        congr 2; push_cast [hm]; ring
      simpa only [hterm_eq] using hsum.le_tsum (m - 1) fun _ _ ↦ by positivity
    have hk_le := hge_term k hk1
    have hk1_le := hge_term (k + 1) (by omega)
    have hlog1 : -(k : ℝ) * α - β * Real.log (k : ℝ) ≤ generatingFun β α := by
      rw [generatingFun_def]
      have hlog := Real.log_le_log (div_pos (pow_pos (Real.exp_pos _) k) (by positivity)) hk_le
      rw [Real.log_div (pow_pos (Real.exp_pos _) k).ne' (by positivity), Real.log_pow,
        Real.log_exp, Real.log_rpow (by positivity)] at hlog
      linarith
    have hlog2 : -((k : ℝ) + 1) * α - β * Real.log (k + 1 : ℝ) ≤ generatingFun β α := by
      rw [generatingFun_def]
      have hlog := Real.log_le_log
        (div_pos (pow_pos (Real.exp_pos _) (k + 1)) (by positivity)) hk1_le
      rw [Real.log_div (pow_pos (Real.exp_pos _) (k + 1)).ne' (by positivity), Real.log_pow,
        Real.log_exp, Real.log_rpow (by positivity), Nat.cast_add, Nat.cast_one] at hlog
      linarith
    have hcomb := add_le_add (mul_le_mul_of_nonneg_left hlog1 hw₁)
      (mul_le_mul_of_nonneg_left hlog2 hw₂)
    rw [← add_mul, hw, one_mul] at hcomb
    have hscaled := mul_le_mul_of_nonneg_left hcomb hr.1.le
    have hid_left : r * (w₁ * (-(k : ℝ) * α - β * Real.log (k : ℝ)) +
        w₂ * (-((k : ℝ) + 1) * α - β * Real.log (k + 1 : ℝ))) =
        (-β) * maxEnergyDensity r - α := by
      rw [maxEnergyDensity_def]
      dsimp only [w₁, w₂]
      field_simp [hr.1.ne']
      ring
    linarith
  by_cases hgt : critR β < r
  · rw [thermoPotential_of_gt hgt]
    exact hterm (saddleAlpha β r) (saddleAlpha_pos hgt hr.2)
  · push Not at hgt
    have hβ2 : 2 < β := by
      by_contra hle; push Not at hle; rw [critR_of_le_two hle] at hgt; linarith [hr.1]
    have hlim : Tendsto (fun α : ℝ ↦ α + r * generatingFun β α) (nhdsWithin 0 (Set.Ioi 0))
        (nhds (thermoPotential β r)) := by
      rw [thermoPotential_of_le hgt]
      have hid : Tendsto (fun α : ℝ ↦ α) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) :=
        continuous_id.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
      simpa using hid.add ((tendsto_generatingFun_nhdsGT_zero_of_one_lt (by linarith)).const_mul r)
    exact ge_of_tendsto hlim (Eventually.mono self_mem_nhdsWithin fun α hα ↦ hterm α hα)

/-- As `β → -∞`, `thermoPotential β r / (-β) → maxEnergyDensity r` for `r ∈ (0, 1)`. -/
theorem tendsto_thermoPotential_div_neg_atBot {r : ℝ} (hr : r ∈ Set.Ioo 0 1) :
    Tendsto (fun β : ℝ ↦ thermoPotential β r / (-β)) atBot (nhds (maxEnergyDensity r)) := by
  let k : ℕ := Nat.floor (1 / r)
  have hk1 : 1 ≤ k := one_le_floor_inv hr.1 hr.2.le
  let c : ℝ := Real.log (k + 1 : ℝ) - Real.log (k : ℝ)
  let c₂ : ℝ := Real.log (k + 2 : ℝ) - Real.log (k + 1 : ℝ)
  have hc_pos : 0 < c := sub_pos.mpr (Real.log_lt_log (by positivity) (by linarith))
  have hc₂_lt : c₂ < c := by
    have h1 : ((k : ℝ) + 2) / (k + 1 : ℝ) < (k + 1 : ℝ) / k := by
      rw [div_lt_div_iff₀ (by positivity) (by positivity)]
      nlinarith [(by exact_mod_cast hk1 : (1 : ℝ) ≤ k)]
    dsimp only [c, c₂]
    rw [← Real.log_div (by positivity) (by positivity),
      ← Real.log_div (by positivity) (by positivity)]
    exact Real.log_lt_log (by positivity) h1
  let C₀ : ℝ := (k + 1 : ℝ) * Real.log (k : ℝ) - (k : ℝ) * Real.log (k + 1 : ℝ)
  let f : ℕ → ℝ := fun m ↦ Real.log (m : ℝ) - (m : ℝ) * c
  have hf_k : f k = C₀ := by dsimp only [f, c, C₀]; ring
  have hf_k1 : f (k + 1) = C₀ := by
    dsimp only [f, c, C₀]; push_cast; ring
  have hf_inc : ∀ j : ℕ, 1 ≤ j → j < k → f j ≤ f (j + 1) := by
    intro j hj hjk
    have hdiv : ((k : ℝ) + 1) / k < ((j : ℝ) + 1) / j := by
      rw [div_lt_div_iff₀ (by positivity) (by positivity)]
      nlinarith [(by exact_mod_cast hjk : (j : ℝ) < k)]
    have hlog_lt : c < Real.log (j + 1 : ℝ) - Real.log (j : ℝ) := by
      dsimp only [c]
      rw [← Real.log_div (by positivity) (by positivity),
        ← Real.log_div (by positivity) (by positivity)]
      exact Real.log_lt_log (by positivity) hdiv
    dsimp only [f]; push_cast; linarith
  have hf_le_of_le : ∀ m : ℕ, 1 ≤ m → m ≤ k → f m ≤ C₀ := by
    intro m hm hmk
    have hle_k : ∀ d : ℕ, m + d ≤ k → f m ≤ f (m + d) := by
      intro d hd
      induction d with
      | zero => simp
      | succ d ih =>
        have hstep := hf_inc (m + d) (by omega) (by omega)
        calc f m ≤ f (m + d) := ih (by omega)
          _ ≤ f (m + d + 1) := hstep
    calc f m ≤ f (m + (k - m)) := hle_k (k - m) (by omega)
      _ = f k := by rw [Nat.add_sub_cancel' hmk]
      _ = C₀ := hf_k
  have hf_dec : ∀ d : ℕ, f (k + 1 + d) ≤ C₀ - (d : ℝ) * (c - c₂) := by
    intro d
    induction d with
    | zero => simp [hf_k1]
    | succ d ih =>
      let j : ℕ := k + 1 + d
      have hj_gt : k < j := by omega
      have hdiv : ((j : ℝ) + 1) / j ≤ ((k : ℝ) + 2) / (k + 1 : ℝ) := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith [(by exact_mod_cast hj_gt : (k + 1 : ℝ) ≤ j)]
      have hlog_le : Real.log (j + 1 : ℝ) - Real.log (j : ℝ) ≤ c₂ := by
        dsimp only [c₂]
        rw [← Real.log_div (by positivity) (by positivity),
          ← Real.log_div (by positivity) (by positivity)]
        exact Real.log_le_log (by positivity) hdiv
      have hstep : f (j + 1) ≤ f j - (c - c₂) := by
        dsimp only [f]; push_cast; linarith
      calc f (k + 1 + (d + 1)) = f (j + 1) := by dsimp only [j]; ring_nf
        _ ≤ f j - (c - c₂) := hstep
        _ ≤ (C₀ - (d : ℝ) * (c - c₂)) - (c - c₂) := sub_le_sub_right ih _
        _ = C₀ - ((d + 1 : ℕ) : ℝ) * (c - c₂) := by push_cast; ring
  let q : ℝ := Real.exp (-(c - c₂))
  have hq0 : 0 ≤ q := (Real.exp_pos _).le
  have hq1 : q < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  let K : ℝ := (k : ℝ) + (1 - q)⁻¹
  have hK_pos : 0 < K := by positivity
  have hup_tail : Tendsto (fun β : ℝ ↦ maxEnergyDensity r + r * Real.log K / (-β))
      atBot (nhds (maxEnergyDensity r)) := by
    have hneg : Tendsto (fun β : ℝ ↦ -β) atBot atTop := tendsto_neg_atBot_atTop
    simpa using tendsto_const_nhds.add (tendsto_const_nhds.div_atTop hneg)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup_tail ?_ ?_
  · filter_upwards [eventually_le_atBot (-1 : ℝ)] with β hβ
    have hneg : 0 < -β := by linarith
    exact (le_div_iff₀ hneg).mpr (by linarith [neg_mul_maxEnergyDensity_le_thermoPotential β hr])
  · filter_upwards [eventually_le_atBot (-1 : ℝ)] with β hβ
    let t : ℝ := -β
    have ht1 : 1 ≤ t := by dsimp only [t]; linarith
    let α : ℝ := t * c
    have hα : 0 < α := mul_pos (by linarith) hc_pos
    have hz : |Real.exp (-α)| < 1 := by
      rw [abs_of_pos (Real.exp_pos _), Real.exp_lt_one_iff]; linarith
    have hsum := Real.summable_polylog_term β hz
    have hterm_eq : ∀ n : ℕ,
        (Real.exp (-α)) ^ (n + 1) / (n + 1 : ℝ) ^ β = Real.exp (t * f (n + 1)) := by
      intro n
      have hn : (0 : ℝ) < n + 1 := by positivity
      rw [div_eq_mul_inv, ← Real.rpow_neg hn.le, ← Real.exp_nat_mul, Real.rpow_def_of_pos hn,
        ← Real.exp_add]
      congr 1; dsimp only [f, α, t]; push_cast; ring
    have hsplit : Real.polylog β (Real.exp (-α)) =
        (∑ n ∈ Finset.range k, Real.exp (t * f (n + 1))) +
          ∑' j : ℕ, Real.exp (t * f (j + k + 1)) := by
      rw [Real.polylog_def]
      simp_rw [hterm_eq]
      have hsum' : Summable (fun n : ℕ ↦ Real.exp (t * f (n + 1))) :=
        hsum.congr hterm_eq
      rw [← hsum'.sum_add_tsum_nat_add k]
    have hhead : ∑ n ∈ Finset.range k, Real.exp (t * f (n + 1)) ≤
        (k : ℝ) * Real.exp (t * C₀) := by
      calc ∑ n ∈ Finset.range k, Real.exp (t * f (n + 1))
          ≤ ∑ _ ∈ Finset.range k, Real.exp (t * C₀) := by
            refine Finset.sum_le_sum fun n hn ↦ Real.exp_le_exp.mpr ?_
            exact mul_le_mul_of_nonneg_left
              (hf_le_of_le (n + 1) (by omega) (Finset.mem_range.mp hn)) (by linarith)
        _ = (k : ℝ) * Real.exp (t * C₀) := by simp
    have htail : ∑' j : ℕ, Real.exp (t * f (j + k + 1)) ≤
        (1 - q)⁻¹ * Real.exp (t * C₀) := by
      have hdom : ∀ j : ℕ, Real.exp (t * f (j + k + 1)) ≤ Real.exp (t * C₀) * q ^ j := by
        intro j
        have h1 : f (j + k + 1) ≤ C₀ - (j : ℝ) * (c - c₂) := by
          simpa only [show k + 1 + j = j + k + 1 by ring] using hf_dec j
        have h2 : t * f (j + k + 1) ≤ t * C₀ - (j : ℝ) * (c - c₂) := by
          have hmul : t * f (j + k + 1) ≤ t * (C₀ - (j : ℝ) * (c - c₂)) :=
            mul_le_mul_of_nonneg_left h1 (by linarith)
          have hj_nn : 0 ≤ (j : ℝ) * (c - c₂) := mul_nonneg (Nat.cast_nonneg _) (by linarith)
          nlinarith
        calc Real.exp (t * f (j + k + 1))
            ≤ Real.exp (t * C₀ - (j : ℝ) * (c - c₂)) := Real.exp_le_exp.mpr h2
          _ = Real.exp (t * C₀) * Real.exp (-((j : ℝ) * (c - c₂))) := by
              rw [sub_eq_add_neg, Real.exp_add]
          _ = Real.exp (t * C₀) * q ^ j := by
              congr 1; dsimp only [q]; rw [← Real.exp_nat_mul]; congr 1; ring
      have hgeom : Summable (fun j : ℕ ↦ Real.exp (t * C₀) * q ^ j) :=
        (summable_geometric_of_lt_one hq0 hq1).mul_left _
      have htsum_tail : Summable (fun j : ℕ ↦ Real.exp (t * f (j + k + 1))) :=
        hgeom.of_nonneg_of_le (fun _ ↦ (Real.exp_pos _).le) hdom
      calc ∑' j : ℕ, Real.exp (t * f (j + k + 1))
          ≤ ∑' j : ℕ, Real.exp (t * C₀) * q ^ j := htsum_tail.tsum_le_tsum hdom hgeom
        _ = (1 - q)⁻¹ * Real.exp (t * C₀) := by
            rw [tsum_mul_left, tsum_geometric_of_lt_one hq0 hq1]; ring
    have hpoly_le : Real.polylog β (Real.exp (-α)) ≤ Real.exp (t * C₀) * K := by
      rw [hsplit]
      calc (∑ n ∈ Finset.range k, Real.exp (t * f (n + 1))) +
            ∑' j : ℕ, Real.exp (t * f (j + k + 1))
          ≤ (k : ℝ) * Real.exp (t * C₀) + (1 - q)⁻¹ * Real.exp (t * C₀) :=
            add_le_add hhead htail
        _ = Real.exp (t * C₀) * K := by dsimp only [K]; ring
    have hpoly_pos : 0 < Real.polylog β (Real.exp (-α)) :=
      Real.polylog_pos β ⟨Real.exp_pos _, Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hα)⟩
    have hK_le : generatingFun β α ≤ t * C₀ + Real.log K := by
      rw [generatingFun_def]
      calc Real.log (Real.polylog β (Real.exp (-α)))
          ≤ Real.log (Real.exp (t * C₀) * K) := Real.log_le_log hpoly_pos hpoly_le
        _ = t * C₀ + Real.log K := by
            rw [Real.log_mul (Real.exp_pos _).ne' hK_pos.ne', Real.log_exp]
    have hup := thermoPotential_le_add_mul_generatingFun β hr hα
    have hid_max : c + r * C₀ = maxEnergyDensity r := by
      rw [maxEnergyDensity_def]
      dsimp only [c, C₀]
      ring
    have hpot_le : thermoPotential β r ≤ t * maxEnergyDensity r + r * Real.log K := by
      calc thermoPotential β r
          ≤ α + r * generatingFun β α := hup
        _ ≤ α + r * (t * C₀ + Real.log K) := by
            exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hK_le hr.1.le)
        _ = t * (c + r * C₀) + r * Real.log K := by dsimp only [α]; ring
        _ = t * maxEnergyDensity r + r * Real.log K := by rw [hid_max]
    rw [div_le_iff₀ (by linarith : 0 < t)]
    calc thermoPotential β r
        ≤ t * maxEnergyDensity r + r * Real.log K := hpot_le
      _ = (maxEnergyDensity r + r * Real.log K / t) * t := by
          field_simp [show t ≠ 0 by linarith]

/-- As `β → +∞`, `thermoPotential β r → 0` for every `r ∈ (0, 1)`. -/
theorem tendsto_thermoPotential_atTop {r : ℝ} (hr : r ∈ Set.Ioo 0 1) :
    Tendsto (fun β : ℝ ↦ thermoPotential β r) atTop (nhds 0) := by
  have hz : Tendsto (fun β : ℝ ↦ (riemannZeta (β : ℂ)).re) atTop (nhds 1) := by
    refine (Real.tendsto_polylog_atTop ⟨zero_le_one, le_rfl⟩).congr' ?_
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with β hβ
    exact Real.polylog_one_right_eq_re_riemannZeta hβ
  have hlog : Tendsto (fun β : ℝ ↦ r * Real.log (riemannZeta (β : ℂ)).re) atTop (nhds 0) := by
    simpa [Real.log_one, mul_zero] using
      tendsto_const_nhds.mul ((Real.continuousAt_log one_ne_zero).tendsto.comp hz)
  refine hlog.congr' ?_
  filter_upwards [tendsto_critR_atTop.eventually (Ioi_mem_nhds hr.2)] with β hβ
  exact (thermoPotential_of_le hβ.le).symm

/-! ### Asymptotic R\'enyi Entropy Density and Order Limits -/

/-- Asymptotic R\'enyi entropy density `h_λ(β, r)` (`Eqs. (hphi), (h0), (h1)`), with the
repaired `β * ∂_β φ(β, r)` term at `λ = 1` and the exact `β < 0` correction `+ β * E_max(r)`
at `λ = ∞`. -/
noncomputable def renyiDensity (lam : ℝ≥0∞) (β r : ℝ) : ℝ :=
  if lam = 0 then thermoPotential 0 r
  else if lam = 1 then thermoPotential β r - β * deriv (fun b ↦ thermoPotential b r) β
  else if lam = ∞ then
    if 0 ≤ β then thermoPotential β r else thermoPotential β r + β * maxEnergyDensity r
  else
    (thermoPotential (lam.toReal * β) r - lam.toReal * thermoPotential β r) / (1 - lam.toReal)

/-- Definitional formula for `renyiDensity`. -/
theorem renyiDensity_def (lam : ℝ≥0∞) (β r : ℝ) :
    renyiDensity lam β r =
      if lam = 0 then thermoPotential 0 r
      else if lam = 1 then thermoPotential β r - β * deriv (fun b ↦ thermoPotential b r) β
      else if lam = ∞ then
        if 0 ≤ β then thermoPotential β r else thermoPotential β r + β * maxEnergyDensity r
      else
        (thermoPotential (lam.toReal * β) r - lam.toReal * thermoPotential β r) /
          (1 - lam.toReal) := by
  dsimp only [renyiDensity]

/-- Hartley entropy density `h_0(β, r) = φ(0, r)` (`Eq. (h0)`). -/
@[simp]
theorem renyiDensity_zero (β r : ℝ) : renyiDensity 0 β r = thermoPotential 0 r := by
  simp [renyiDensity_def]

/-- Exact binary-entropy closed form `h_0(β, r) = -r log r - (1 - r) log(1 - r)` (`Eq. (h0)`). -/
theorem renyiDensity_zero_eq_binEntropy (β : ℝ) {r : ℝ} (hr : r ∈ Set.Ioo 0 1) :
    renyiDensity 0 β r = Real.binEntropy r := by
  rw [renyiDensity_zero, thermoPotential_zero_beta hr]

/-- Corrected Shannon entropy density `h_1(β, r) = φ(β, r) - β * ∂_β φ(β, r)`. -/
@[simp]
theorem renyiDensity_one (β r : ℝ) :
    renyiDensity 1 β r = thermoPotential β r - β * deriv (fun b ↦ thermoPotential b r) β := by
  simp [renyiDensity_def]

/-- Min-entropy density `h_∞(β, r) = φ(β, r)` for `0 ≤ β`. -/
theorem renyiDensity_top_of_nonneg {β : ℝ} (hβ : 0 ≤ β) (r : ℝ) :
    renyiDensity ∞ β r = thermoPotential β r := by
  simp [renyiDensity_def, hβ]

/-- Min-entropy density `h_∞(β, r) = φ(β, r) + β * maxEnergyDensity r` for `β < 0`. -/
theorem renyiDensity_top_of_neg {β : ℝ} (hβ : β < 0) (r : ℝ) :
    renyiDensity ∞ β r = thermoPotential β r + β * maxEnergyDensity r := by
  simp [renyiDensity_def, not_le.mpr hβ]

/-- Finite-order R\'enyi entropy density `h_λ(β, r)` (`Eq. (hphi)`) for `0 < λ ≠ 1`. -/
theorem renyiDensity_ofReal {lam : ℝ} (hlam0 : 0 < lam) (hlam1 : lam ≠ 1) (β r : ℝ) :
    renyiDensity (ENNReal.ofReal lam) β r =
      (thermoPotential (lam * β) r - lam * thermoPotential β r) / (1 - lam) := by
  have h0 : ENNReal.ofReal lam ≠ 0 := (ENNReal.ofReal_pos.mpr hlam0).ne'
  have h1 : ENNReal.ofReal lam ≠ 1 := fun h ↦ hlam1 (by
    simpa [ENNReal.toReal_ofReal hlam0.le] using congrArg ENNReal.toReal h)
  have ht : ENNReal.ofReal lam ≠ ∞ := ENNReal.ofReal_ne_top
  simp [renyiDensity_def, h0, h1, ht, ENNReal.toReal_ofReal hlam0.le]

/-- Order limit `λ → 0⁺` of `renyiDensity` recovers `h_0(β, r)`. -/
theorem tendsto_renyiDensity_nhdsGT_zero (β : ℝ) {r : ℝ} (hr : r ∈ Set.Ioo 0 1) :
    Tendsto (fun lam : ℝ ↦ renyiDensity (ENNReal.ofReal lam) β r)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (renyiDensity 0 β r)) := by
  have hc_phi : ContinuousAt (fun b : ℝ ↦ thermoPotential b r) 0 :=
    (continuous_thermoPotential_beta hr).continuousAt
  have hmul : Tendsto (fun lam : ℝ ↦ lam * β) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    have hc : ContinuousAt (fun lam : ℝ ↦ lam * β) 0 := by fun_prop
    simpa using hc.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
  have h1 : Tendsto (fun lam : ℝ ↦ thermoPotential (lam * β) r)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (thermoPotential 0 r)) :=
    hc_phi.tendsto.comp hmul
  have hid : Tendsto (fun lam : ℝ ↦ lam) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) :=
    continuous_id.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hnum : Tendsto (fun lam : ℝ ↦ thermoPotential (lam * β) r - lam * thermoPotential β r)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (thermoPotential 0 r - 0 * thermoPotential β r)) :=
    h1.sub (hid.mul tendsto_const_nhds)
  have hden : Tendsto (fun lam : ℝ ↦ 1 - lam) (nhdsWithin 0 (Set.Ioi 0)) (nhds (1 - 0)) :=
    tendsto_const_nhds.sub hid
  have hq := hnum.div hden (by norm_num)
  rw [zero_mul, sub_zero, sub_zero, div_one, ← renyiDensity_zero β r] at hq
  refine hq.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT one_pos] with lam hlam
  exact (renyiDensity_ofReal hlam.1 hlam.2.ne β r).symm

/-- Order limit `λ → 1` of `renyiDensity` recovers `h_1(β, r) = φ(β, r) - β ∂_β φ(β, r)`. -/
theorem tendsto_renyiDensity_nhdsNE_one (β : ℝ) {r : ℝ} (hr : r ∈ Set.Ioo 0 1) :
    Tendsto (fun lam : ℝ ↦ renyiDensity (ENNReal.ofReal lam) β r)
      (nhdsWithin 1 {1}ᶜ) (nhds (renyiDensity 1 β r)) := by
  rw [renyiDensity_one]
  by_cases hβ : β = 0
  · subst hβ
    have hc : Tendsto (fun _ : ℝ ↦ thermoPotential 0 r) (nhdsWithin 1 {1}ᶜ)
        (nhds (thermoPotential 0 r - 0 * deriv (fun b ↦ thermoPotential b r) 0)) := by
      simp only [zero_mul, sub_zero]
      exact tendsto_const_nhds
    refine hc.congr' ?_
    filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds (by norm_num : (0 : ℝ) < 1)),
      self_mem_nhdsWithin] with lam (hlam0 : 0 < lam) (hlam1 : lam ≠ 1)
    rw [renyiDensity_ofReal hlam0 hlam1, mul_zero]
    have hne : 1 - lam ≠ 0 := sub_ne_zero.mpr (Ne.symm hlam1)
    field_simp [hne]
  · have hd := (hasDerivAt_thermoPotential_beta β hr).differentiableAt.hasDerivAt
    have hsl := hasDerivAt_iff_tendsto_slope.mp hd
    have hmap : Tendsto (fun lam : ℝ ↦ lam * β) (nhdsWithin 1 {1}ᶜ)
        (nhdsWithin β {β}ᶜ) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
      · have hc : ContinuousAt (fun lam : ℝ ↦ lam * β) 1 := by fun_prop
        simpa using hc.tendsto.mono_left (nhdsWithin_le_nhds (s := ({1}ᶜ : Set ℝ)))
      · filter_upwards [self_mem_nhdsWithin] with lam (hlam : lam ≠ 1)
        change lam * β ≠ β
        intro heq
        apply hlam
        exact mul_right_cancel₀ hβ (by simpa using heq)
    have hlim_slope := hsl.comp hmap
    have hlim : Tendsto (fun lam : ℝ ↦
        thermoPotential β r - β * slope (fun b ↦ thermoPotential b r) β (lam * β))
        (nhdsWithin 1 {1}ᶜ)
        (nhds (thermoPotential β r - β * deriv (fun b ↦ thermoPotential b r) β)) :=
      tendsto_const_nhds.sub (tendsto_const_nhds.mul hlim_slope)
    refine hlim.congr' ?_
    filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds (by norm_num : (0 : ℝ) < 1)),
      self_mem_nhdsWithin] with lam (hlam0 : 0 < lam) (hlam1 : lam ≠ 1)
    rw [renyiDensity_ofReal hlam0 hlam1, slope_def_field]
    have hsub1 : 1 - lam ≠ 0 := sub_ne_zero.mpr (Ne.symm hlam1)
    have hsub2 : lam * β - β ≠ 0 := by
      intro h; apply hlam1; exact mul_right_cancel₀ hβ (by linarith)
    field_simp [hsub1, hsub2, hβ]
    ring

/-- Order limit `λ → ∞` of `renyiDensity` recovers `h_∞(β, r)`. -/
theorem tendsto_renyiDensity_atTop (β : ℝ) {r : ℝ} (hr : r ∈ Set.Ioo 0 1) :
    Tendsto (fun lam : ℝ ↦ renyiDensity (ENNReal.ofReal lam) β r)
      atTop (nhds (renyiDensity ∞ β r)) := by
  have hid_top : Tendsto (fun lam : ℝ ↦ lam) atTop atTop := tendsto_id
  have h1 : Tendsto (fun lam : ℝ ↦ lam / (lam - 1)) atTop (nhds 1) := by
    have hsub : Tendsto (fun lam : ℝ ↦ 1 - 1 / lam) atTop (nhds 1) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub
        ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop hid_top)
    have hinv : Tendsto (fun lam : ℝ ↦ (1 - 1 / lam)⁻¹) atTop (nhds 1) := by
      simpa [Function.comp_def] using
        (continuousAt_inv₀ (by norm_num : (1 : ℝ) ≠ 0)).tendsto.comp hsub
    refine hinv.congr' ?_
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with lam hlam
    field_simp [show lam ≠ 0 by linarith, show lam - 1 ≠ 0 by linarith]
  rcases lt_trichotomy β 0 with hβ_neg | rfl | hβ_pos
  · rw [renyiDensity_top_of_neg hβ_neg]
    have hmul : Tendsto (fun lam : ℝ ↦ lam * β) atTop atBot :=
      Tendsto.atTop_mul_const_of_neg hβ_neg hid_top
    have hdiv := (tendsto_thermoPotential_div_neg_atBot hr).comp hmul
    have hterm1 : Tendsto (fun lam : ℝ ↦
        (lam / (lam - 1)) * (thermoPotential (lam * β) r / (-(lam * β))) * β) atTop
        (nhds (1 * maxEnergyDensity r * β)) :=
      ((h1.mul hdiv).mul tendsto_const_nhds)
    have hterm2 : Tendsto (fun lam : ℝ ↦ (lam / (lam - 1)) * thermoPotential β r) atTop
        (nhds (1 * thermoPotential β r)) := h1.mul tendsto_const_nhds
    have hsum := hterm2.add hterm1
    rw [one_mul, one_mul, mul_comm (maxEnergyDensity r) β] at hsum
    refine hsum.congr' ?_
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with lam hlam
    rw [renyiDensity_ofReal (zero_lt_one.trans hlam) hlam.ne']
    field_simp [hβ_neg.ne, show lam - 1 ≠ 0 by linarith, show 1 - lam ≠ 0 by linarith]
    ring
  · rw [renyiDensity_top_of_nonneg le_rfl]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with lam hlam
    rw [renyiDensity_ofReal (zero_lt_one.trans hlam) hlam.ne', mul_zero]
    field_simp [show 1 - lam ≠ 0 by linarith]
  · rw [renyiDensity_top_of_nonneg hβ_pos.le]
    have hmul : Tendsto (fun lam : ℝ ↦ lam * β) atTop atTop :=
      Tendsto.atTop_mul_const hβ_pos hid_top
    have hphi := (tendsto_thermoPotential_atTop hr).comp hmul
    have hsub1 : Tendsto (fun lam : ℝ ↦ 1 - lam) atTop atBot := by
      rw [tendsto_atBot]
      intro b
      filter_upwards [eventually_ge_atTop (1 - b)] with lam hlam
      linarith
    have hterm1 : Tendsto (fun lam : ℝ ↦ thermoPotential (lam * β) r / (1 - lam)) atTop
        (nhds 0) :=
      hphi.div_atBot hsub1
    have hterm2 : Tendsto (fun lam : ℝ ↦ (lam / (lam - 1)) * thermoPotential β r) atTop
        (nhds (1 * thermoPotential β r)) := h1.mul tendsto_const_nhds
    have htot := hterm1.add hterm2
    rw [zero_add, one_mul] at htot
    refine htot.congr' ?_
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with lam hlam
    rw [renyiDensity_ofReal (zero_lt_one.trans hlam) hlam.ne']
    field_simp [show 1 - lam ≠ 0 by linarith, show lam - 1 ≠ 0 by linarith]
    ring

/-- Case-1 counterexample refuting the unscaled `Eq. (h1)` formula `φ - ∂_β φ` (`main.tex:252`):
at `(β, r) = (2, 1/2)`, `φ(2, 1/2) - ∂_β φ(2, 1/2) ≠ renyiDensity 1 2 (1/2)`. -/
theorem eq_h1_paper_counterexample :
    thermoPotential 2 (1 / 2) - deriv (fun b ↦ thermoPotential b (1 / 2)) 2 ≠
      renyiDensity 1 2 (1 / 2) := by
  rw [renyiDensity_one]
  intro heq
  have hneg := deriv_thermoPotential_beta_neg 2 (r := (1 / 2 : ℝ)) ⟨by norm_num, by norm_num⟩
  linarith

/-! ### Asymptotic R\'enyi and Kullback--Leibler Divergence Densities -/

/-- Asymptotic R\'enyi divergence density `δ_λ(β₁ | β₂, r)` (`Eq. (27)`), including the
Kullback--Leibler limit `λ = 1` and `λ = ∞`. -/
noncomputable def renyiDivDensity (lam : ℝ≥0∞) (β₁ β₂ r : ℝ) : ℝ :=
  if lam = 0 then 0
  else if lam = 1 then
    thermoPotential β₂ r - thermoPotential β₁ r +
      (β₁ - β₂) * deriv (fun b ↦ thermoPotential b r) β₁
  else if lam = ∞ then
    if β₂ ≤ β₁ then thermoPotential β₂ r - thermoPotential β₁ r
    else thermoPotential β₂ r - thermoPotential β₁ r + (β₂ - β₁) * maxEnergyDensity r
  else
    (thermoPotential (lam.toReal * β₁ - (lam.toReal - 1) * β₂) r -
        lam.toReal * thermoPotential β₁ r + (lam.toReal - 1) * thermoPotential β₂ r) /
      (lam.toReal - 1)

/-- Defining formula for `renyiDivDensity`. -/
theorem renyiDivDensity_def (lam : ℝ≥0∞) (β₁ β₂ r : ℝ) :
    renyiDivDensity lam β₁ β₂ r =
      if lam = 0 then 0
      else if lam = 1 then
        thermoPotential β₂ r - thermoPotential β₁ r +
          (β₁ - β₂) * deriv (fun b ↦ thermoPotential b r) β₁
      else if lam = ∞ then
        if β₂ ≤ β₁ then thermoPotential β₂ r - thermoPotential β₁ r
        else thermoPotential β₂ r - thermoPotential β₁ r + (β₂ - β₁) * maxEnergyDensity r
      else
        (thermoPotential (lam.toReal * β₁ - (lam.toReal - 1) * β₂) r -
            lam.toReal * thermoPotential β₁ r + (lam.toReal - 1) * thermoPotential β₂ r) /
          (lam.toReal - 1) := by
  dsimp only [renyiDivDensity]

/-- Finite-order R\'enyi divergence density (`Eq. (27)`) for `0 < λ ≠ 1`. -/
theorem renyiDivDensity_ofReal {lam : ℝ} (hlam0 : 0 < lam) (hlam1 : lam ≠ 1) (β₁ β₂ r : ℝ) :
    renyiDivDensity (ENNReal.ofReal lam) β₁ β₂ r =
      (thermoPotential (lam * β₁ - (lam - 1) * β₂) r -
          lam * thermoPotential β₁ r + (lam - 1) * thermoPotential β₂ r) / (lam - 1) := by
  have h0 : ENNReal.ofReal lam ≠ 0 := (ENNReal.ofReal_pos.mpr hlam0).ne'
  have h1 : ENNReal.ofReal lam ≠ 1 := fun h ↦ hlam1 (by
    simpa [ENNReal.toReal_ofReal hlam0.le] using congrArg ENNReal.toReal h)
  have ht : ENNReal.ofReal lam ≠ ∞ := ENNReal.ofReal_ne_top
  simp [renyiDivDensity_def, h0, h1, ht, ENNReal.toReal_ofReal hlam0.le]

/-- Kullback--Leibler divergence density at `λ = 1`. -/
@[simp]
theorem renyiDivDensity_one (β₁ β₂ r : ℝ) :
    renyiDivDensity 1 β₁ β₂ r =
      thermoPotential β₂ r - thermoPotential β₁ r +
        (β₁ - β₂) * deriv (fun b ↦ thermoPotential b r) β₁ := by
  simp [renyiDivDensity_def]

/-- Order limit `λ → 1` of `renyiDivDensity` recovers the Kullback--Leibler divergence density. -/
theorem tendsto_renyiDivDensity_nhdsNE_one (β₁ β₂ : ℝ) {r : ℝ} (hr : r ∈ Set.Ioo 0 1) :
    Tendsto (fun lam : ℝ ↦ renyiDivDensity (ENNReal.ofReal lam) β₁ β₂ r)
      (nhdsWithin 1 {1}ᶜ) (nhds (renyiDivDensity 1 β₁ β₂ r)) := by
  rw [renyiDivDensity_one]
  by_cases hβ : β₁ = β₂
  · subst hβ
    have hc : Tendsto (fun _ : ℝ ↦ (0 : ℝ)) (nhdsWithin 1 {1}ᶜ)
        (nhds (thermoPotential β₁ r - thermoPotential β₁ r +
          (β₁ - β₁) * deriv (fun b ↦ thermoPotential b r) β₁)) := by
      simp only [sub_self, zero_mul, add_zero]
      exact tendsto_const_nhds
    refine hc.congr' ?_
    filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds (by norm_num : (0 : ℝ) < 1)),
      self_mem_nhdsWithin] with lam (hlam0 : 0 < lam) (hlam1 : lam ≠ 1)
    rw [renyiDivDensity_ofReal hlam0 hlam1]
    have harg : lam * β₁ - (lam - 1) * β₁ = β₁ := by ring
    rw [harg]
    ring
  · have hne : β₁ - β₂ ≠ 0 := sub_ne_zero.mpr hβ
    have hd := (hasDerivAt_thermoPotential_beta β₁ hr).differentiableAt.hasDerivAt
    have hsl := hasDerivAt_iff_tendsto_slope.mp hd
    have hmap : Tendsto (fun lam : ℝ ↦ lam * β₁ - (lam - 1) * β₂)
        (nhdsWithin 1 {1}ᶜ) (nhdsWithin β₁ {β₁}ᶜ) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
      · have hc : ContinuousAt (fun lam : ℝ ↦ lam * β₁ - (lam - 1) * β₂) 1 := by fun_prop
        simpa using hc.tendsto.mono_left (nhdsWithin_le_nhds (s := ({1}ᶜ : Set ℝ)))
      · filter_upwards [self_mem_nhdsWithin] with lam (hlam : lam ≠ 1)
        change lam * β₁ - (lam - 1) * β₂ ≠ β₁
        intro heq
        apply hlam
        have : (lam - 1) * (β₁ - β₂) = 0 := by linarith
        exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_right hne)
    have hlim_slope := hsl.comp hmap
    have hlim : Tendsto (fun lam : ℝ ↦
        thermoPotential β₂ r - thermoPotential β₁ r +
          (β₁ - β₂) * slope (fun b ↦ thermoPotential b r) β₁ (lam * β₁ - (lam - 1) * β₂))
        (nhdsWithin 1 {1}ᶜ)
        (nhds (thermoPotential β₂ r - thermoPotential β₁ r +
          (β₁ - β₂) * deriv (fun b ↦ thermoPotential b r) β₁)) :=
      tendsto_const_nhds.add (tendsto_const_nhds.mul hlim_slope)
    refine hlim.congr' ?_
    filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds (by norm_num : (0 : ℝ) < 1)),
      self_mem_nhdsWithin] with lam (hlam0 : 0 < lam) (hlam1 : lam ≠ 1)
    rw [renyiDivDensity_ofReal hlam0 hlam1, slope_def_field]
    have hsub1 : lam - 1 ≠ 0 := sub_ne_zero.mpr hlam1
    have harg : lam * β₁ - (lam - 1) * β₂ - β₁ = (lam - 1) * (β₁ - β₂) := by ring
    rw [harg]
    field_simp [hsub1, hne]
    ring

end Papers.arxiv_2307_14472
