module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Taylor Brysiewicz, Jonathan D. Hauenstein, and Caroline Hills,
"Max-convolution through numerics and tropical geometry", arXiv:2306.11506,
https://arxiv.org/abs/2306.11506. Original paper copyright (c) 2023 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2306_11506.Defs

import Mathlib.Analysis.Analytic.Basic
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import TauCeti.Analysis.Analytic.OfScalars

/-!
# Asymptotic Series Expansions of Log-Exponential Sums and Ratio Approximations

This module formalizes the real asymptotic power-series expansions of $\mathcal{L}_v(t)$, $L_v(t)$,
$R_v(t)$, and $R_v^{(k)}(t)$ for integer exponent vectors $v \in \mathbb{Z}^n$ from Section 2
(Propositions 2.3 and 2.4, eqs. (3)–(9)) of Taylor Brysiewicz, Jonathan D. Hauenstein, and Caroline
Hills, *Max-convolution through numerics and tropical geometry* (`arXiv:2306.11506`), under standard
Lean axioms.

## Main declarations

- **Asymptotic series of $\mathcal{L}_v(t)$ (Proposition 2.3)**:
  `logExpSum_eq_log_add_log_sum_distinctVals`, `seriesCoeff`, `seriesCoeff_def`,
  `seriesCoeff_zero`, `seriesCoeff_eq_zero_of_lt_secondGap`, `seriesCoeff_secondGap`,
  `seriesCoeff_eq_zero_of_numDistinct_eq_one`, `hasSum_logExpSum_sub`, `tsum_logExpSum_sub`,
  `tsum_logExpSum_exp_sub`, and `seriesCoeff_two_neg_witness`.
- **Real asymptotic expansions of $L_v$, $R_v$, and $R_v^{(k)}$ (Proposition 2.4)**:
  `tsum_logApprox`, `tsum_higherRatio`, and `tsum_ratioApprox`.

## Source correspondence

- Proposition 2.3 (`\label{prop:LLexpansion}`, eqs. (3)–(5)):
  `logExpSum_eq_log_add_log_sum_distinctVals`, `seriesCoeff`, `seriesCoeff_def`,
  `seriesCoeff_zero`, `seriesCoeff_eq_zero_of_lt_secondGap`, `seriesCoeff_secondGap`,
  `seriesCoeff_eq_zero_of_numDistinct_eq_one`, `hasSum_logExpSum_sub`, `tsum_logExpSum_sub`,
  `tsum_logExpSum_exp_sub`, `seriesCoeff_two_neg_witness`.
- Proposition 2.4 (`\label{prop:Expansions}`, eqs. (6)–(9)): `tsum_logApprox`,
  `tsum_higherRatio`, `tsum_ratioApprox`.

## Formalization Notes

- In Proposition 2.3, the source states that the expansion coefficients
  $\{\alpha_j\}_{j=1}^\infty$ of $\log(1 + \sum_{i=2}^\ell \frac{\mu_{w_i}}{\mu_M} t^{-g_i})$ are
  nonnegative real numbers. For $v = (0, 1) \in \mathbb{Z}^2$, the logarithmic factor is
  $\log(1 + t^{-1}) = t^{-1} - \tfrac{1}{2} t^{-2} + \cdots$, so $\alpha_2 = -\tfrac{1}{2} < 0$
  (`seriesCoeff_two_neg_witness`).
-/

public section

open Asymptotics Filter MeasureTheory Metric Set Topology
open scoped BigOperators ENNReal Matrix

namespace Papers.arxiv_2306_11506

/-! ### Auxiliary integer-gap and tail-polynomial helpers -/

section TailPolyHelpers

variable {n : ℕ} [NeZero n]

private lemma sub_vecMax_int_pos (v : Fin n → ℤ) {w : ℝ}
    (hw : w ∈ (distinctVals (fun i ↦ (v i : ℝ))).erase (vecMax (fun i ↦ (v i : ℝ)))) :
    ∃ d : ℕ, 1 ≤ d ∧ vecMax (fun i ↦ (v i : ℝ)) - w = (d : ℝ) ∧
      ⌊vecMax (fun i ↦ (v i : ℝ)) - w⌋₊ = d := by
  let vr : Fin n → ℝ := fun i ↦ (v i : ℝ)
  have hmem : w ∈ distinctVals vr := Finset.mem_of_mem_erase hw
  have hne : w ≠ vecMax vr := Finset.ne_of_mem_erase hw
  obtain ⟨i, rfl⟩ := (mem_distinctVals_iff vr w).mp hmem
  have hlt : vr i < vecMax vr := lt_of_le_of_ne (le_vecMax vr i) hne
  have hM : vecMax vr = ((Finset.univ.sup' Finset.univ_nonempty v : ℤ) : ℝ) :=
    vecMax_intCast v
  set m : ℤ := Finset.univ.sup' Finset.univ_nonempty v - v i
  have hm_pos : 0 < m := by
    have hlt_int : v i < Finset.univ.sup' Finset.univ_nonempty v := by
      rw [hM] at hlt
      exact Int.cast_lt.mp hlt
    omega
  have hm_cast : ((m.toNat : ℤ) : ℝ) = (m : ℝ) := by
    exact_mod_cast Int.toNat_of_nonneg hm_pos.le
  have hdiff : vecMax (fun i ↦ (v i : ℝ)) - vr i = (m.toNat : ℝ) := by
    change vecMax vr - vr i = (m.toNat : ℝ)
    rw [hM, ← Int.cast_sub, ← hm_cast, Int.cast_natCast]
  refine ⟨m.toNat, by omega, hdiff, ?_⟩
  rw [hdiff, Nat.floor_natCast]

private lemma secondGap_nat_le_sub_floor (v : Fin n → ℤ) {w : ℝ}
    (hw : w ∈ (distinctVals (fun i ↦ (v i : ℝ))).erase (vecMax (fun i ↦ (v i : ℝ)))) :
    1 ≤ ⌊secondGap (fun i ↦ (v i : ℝ))⌋₊ ∧
      ⌊secondGap (fun i ↦ (v i : ℝ))⌋₊ ≤
        ⌊vecMax (fun i ↦ (v i : ℝ)) - w⌋₊ := by
  let vr : Fin n → ℝ := fun i ↦ (v i : ℝ)
  have hmem : w ∈ distinctVals vr := Finset.mem_of_mem_erase hw
  have hne : w ≠ vecMax vr := Finset.ne_of_mem_erase hw
  obtain ⟨i, rfl⟩ := (mem_distinctVals_iff vr w).mp hmem
  have hlt : vr i < vecMax vr := lt_of_le_of_ne (le_vecMax vr i) hne
  have h2 : 2 ≤ numDistinct vr := (two_le_numDistinct_iff_exists_lt vr).mpr ⟨i, hlt⟩
  obtain ⟨g, hg_pos, hg_eq⟩ := secondGap_intCast v h2
  obtain ⟨d, _, hd_eq, hd_floor⟩ := sub_vecMax_int_pos v hw
  have hle : secondGap vr ≤ vecMax vr - vr i := secondGap_le_vecMax_sub vr hlt
  rw [hg_eq, hd_eq] at hle
  have hgd : g ≤ d := by exact_mod_cast hle
  rw [hg_eq, Nat.floor_natCast, hd_floor]
  exact ⟨hg_pos, hgd⟩

private noncomputable def tailPolyReal (v : Fin n → ℤ) (z : ℝ) : ℝ :=
  let vr : Fin n → ℝ := fun i ↦ (v i : ℝ)
  ∑ w ∈ (distinctVals vr).erase (vecMax vr),
    ((mult vr w : ℝ) / (maxMult vr : ℝ)) * z ^ ⌊vecMax vr - w⌋₊

private lemma tailPolyReal_zero (v : Fin n → ℤ) : tailPolyReal v 0 = 0 := by
  rw [tailPolyReal]
  refine Finset.sum_eq_zero fun w hw ↦ ?_
  obtain ⟨d, hd, _, hd_floor⟩ := sub_vecMax_int_pos v hw
  rw [hd_floor, zero_pow (by omega), mul_zero]

private lemma analyticAt_tailPolyReal (v : Fin n → ℤ) (z₀ : ℝ) :
    AnalyticAt ℝ (tailPolyReal v) z₀ := by
  have h : tailPolyReal v = fun z : ℝ ↦
      let vr : Fin n → ℝ := fun i ↦ (v i : ℝ)
      ∑ w ∈ (distinctVals vr).erase (vecMax vr),
        ((mult vr w : ℝ) / (maxMult vr : ℝ)) * z ^ ⌊vecMax vr - w⌋₊ := rfl
  rw [h]
  refine Finset.analyticAt_fun_sum _ fun w _ ↦ ?_
  exact analyticAt_const.mul (analyticAt_id.pow _)

private lemma analyticAt_log_one_add_tailPolyReal (v : Fin n → ℤ) :
    AnalyticAt ℝ (fun z : ℝ ↦ Real.log (1 + tailPolyReal v z)) 0 := by
  refine (analyticAt_const.add (analyticAt_tailPolyReal v 0)).log ?_
  rw [Pi.add_apply, tailPolyReal_zero, add_zero]
  exact (zero_lt_one : (0 : ℝ) < 1)

private lemma one_add_tailPolyReal_inv_eq (v : Fin n → ℤ) {t : ℝ} (ht : 0 < t) :
    let vr : Fin n → ℝ := fun i ↦ (v i : ℝ)
    1 + tailPolyReal v t⁻¹ =
      ∑ w ∈ distinctVals vr,
        ((mult vr w : ℝ) / (maxMult vr : ℝ)) * t ^ (-(vecMax vr - w)) := by
  intro vr
  have hmax_mem : vecMax vr ∈ distinctVals vr := vecMax_mem_distinctVals vr
  rw [← Finset.add_sum_erase _ _ hmax_mem, tailPolyReal]
  congr 1
  · have hμ : (maxMult vr : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (maxMult_pos vr).ne'
    rw [← maxMult_def, div_self hμ, sub_self, neg_zero, Real.rpow_zero, mul_one]
  · refine Finset.sum_congr rfl fun w hw ↦ ?_
    obtain ⟨d, _, hd_eq, hd_floor⟩ := sub_vecMax_int_pos v hw
    rw [hd_floor, hd_eq, inv_pow, ← Real.rpow_natCast, ← Real.rpow_neg ht.le]

end TailPolyHelpers

/-! ### Proposition 2.3: Asymptotic expansion of $\mathcal{L}_v(t)$ -/

section PropLLexpansion

variable {n : ℕ} [NeZero n]

/-- Factored logarithmic form of `logExpSum` over distinct entries of an integer vector
(Proposition 2.3, eq. (3)). -/
theorem logExpSum_eq_log_add_log_sum_distinctVals (v : Fin n → ℤ) {t : ℝ} (ht : 1 < t) :
    let vr : Fin n → ℝ := fun i ↦ (v i : ℝ)
    logExpSum vr t = Real.log t * vecMax vr + Real.log (maxMult vr) +
      Real.log (∑ w ∈ distinctVals vr,
        ((mult vr w : ℝ) / (maxMult vr : ℝ)) * t ^ (-(vecMax vr - w))) := by
  intro vr
  have ht0 : 0 < t := zero_lt_one.trans ht
  have hμ_pos : (0 : ℝ) < (maxMult vr : ℝ) := Nat.cast_pos.mpr (maxMult_pos vr)
  have htM_pos : 0 < t ^ vecMax vr := Real.rpow_pos_of_pos ht0 _
  have hsum_pos : 0 < ∑ w ∈ distinctVals vr,
      ((mult vr w : ℝ) / (maxMult vr : ℝ)) * t ^ (-(vecMax vr - w)) := by
    rw [← one_add_tailPolyReal_inv_eq v ht0]
    have hnonneg : 0 ≤ tailPolyReal v t⁻¹ := by
      rw [tailPolyReal]
      refine Finset.sum_nonneg fun w _ ↦ ?_
      exact mul_nonneg (div_nonneg (Nat.cast_nonneg _) hμ_pos.le)
        (pow_nonneg (inv_nonneg.mpr ht0.le) _)
    linarith
  rw [logExpSum_def, expSum_eq_rpow_mul_distinctVals vr ht0,
    Real.log_mul (mul_pos hμ_pos htM_pos).ne' hsum_pos.ne',
    Real.log_mul hμ_pos.ne' htM_pos.ne', Real.log_rpow ht0]
  ring

/-- The `j`-th coefficient $\alpha_j$ in the asymptotic expansion of $\mathcal{L}_v(t)$ around
$t = \infty$ for an integer vector `v : Fin n → ℤ`. -/
@[expose] noncomputable def seriesCoeff (v : Fin n → ℤ) (j : ℕ) : ℝ :=
  let vr : Fin n → ℝ := fun i ↦ (v i : ℝ)
  iteratedDeriv j (fun z : ℝ ↦
    Real.log (1 + ∑ w ∈ (distinctVals vr).erase (vecMax vr),
      ((mult vr w : ℝ) / (maxMult vr : ℝ)) * z ^ ⌊vecMax vr - w⌋₊)) 0 /
    (j.factorial : ℝ)

/-- Definitional expansion of `seriesCoeff`. -/
lemma seriesCoeff_def (v : Fin n → ℤ) (j : ℕ) :
    let vr : Fin n → ℝ := fun i ↦ (v i : ℝ)
    seriesCoeff v j =
      iteratedDeriv j (fun z : ℝ ↦
        Real.log (1 + ∑ w ∈ (distinctVals vr).erase (vecMax vr),
          ((mult vr w : ℝ) / (maxMult vr : ℝ)) * z ^ ⌊vecMax vr - w⌋₊)) 0 /
        (j.factorial : ℝ) := rfl

private lemma hasFPowerSeriesAt_log_one_add_tailPolyReal (v : Fin n → ℤ) :
    HasFPowerSeriesAt (fun z : ℝ ↦ Real.log (1 + tailPolyReal v z))
      (FormalMultilinearSeries.ofScalars ℝ (seriesCoeff v)) 0 := by
  have h := (analyticAt_log_one_add_tailPolyReal v).hasFPowerSeriesAt
  have heq : (fun m : ℕ ↦
      iteratedDeriv m (fun z : ℝ ↦ Real.log (1 + tailPolyReal v z)) 0 / (m.factorial : ℝ)) =
      seriesCoeff v := by
    ext m
    rfl
  rwa [heq] at h

/-- The zeroth asymptotic expansion coefficient `seriesCoeff v 0` vanishes. -/
@[simp]
theorem seriesCoeff_zero (v : Fin n → ℤ) : seriesCoeff v 0 = 0 := by
  rw [seriesCoeff_def]
  change Real.log (1 + tailPolyReal v 0) / (Nat.factorial 0 : ℝ) = 0
  rw [tailPolyReal_zero, add_zero, Real.log_one, zero_div]

/-- When all entries of `v` are equal (`numDistinct vr = 1`), all expansion coefficients
`seriesCoeff v j` vanish. -/
theorem seriesCoeff_eq_zero_of_numDistinct_eq_one (v : Fin n → ℤ)
    (h1 : numDistinct (fun i ↦ (v i : ℝ)) = 1) (j : ℕ) :
    seriesCoeff v j = 0 := by
  let vr : Fin n → ℝ := fun i ↦ (v i : ℝ)
  have herase : (distinctVals vr).erase (vecMax vr) = ∅ := by
    rw [Finset.erase_eq_empty_iff]
    right
    exact (Finset.eq_of_subset_of_card_le
      (Finset.singleton_subset_iff.mpr (vecMax_mem_distinctVals vr))
      (by rw [← numDistinct_def, h1, Finset.card_singleton])).symm
  have hconst : (fun z : ℝ ↦
      Real.log (1 + ∑ w ∈ (distinctVals vr).erase (vecMax vr),
        ((mult vr w : ℝ) / (maxMult vr : ℝ)) * z ^ ⌊vecMax vr - w⌋₊)) = fun _ ↦ 0 := by
    ext z
    simp [herase]
  rw [seriesCoeff_def, hconst, iteratedDeriv_fun_const_zero, zero_div]

private lemma coeff_eq_zero_of_hasFPowerSeriesAt_of_bound {h : ℝ → ℝ} {a : ℕ → ℝ}
    (hh : HasFPowerSeriesAt h (FormalMultilinearSeries.ofScalars ℝ a) 0)
    {N : ℕ} {C δ : ℝ} (hδ : 0 < δ)
    (hbound : ∀ z : ℝ, 0 < z → z < δ → |h z| ≤ C * z ^ N) :
    ∀ m < N, a m = 0 := by
  obtain ⟨r, hball⟩ := hh
  have hsum_ev : ∀ᶠ z in 𝓝 (0 : ℝ), HasSum (fun k : ℕ ↦ a k * z ^ k) (h z) := by
    filter_upwards [(hasFPowerSeriesAt_iff.mp ⟨r, hball⟩)] with z hz
    simpa [FormalMultilinearSeries.coeff_ofScalars, mul_comm] using hz
  rw [Metric.eventually_nhds_iff] at hsum_ev
  obtain ⟨ρ, hρ_pos, hρ⟩ := hsum_ev
  obtain ⟨η, hη_def⟩ : ∃ η : ℝ, η = min (min δ (ρ / 2)) 1 := ⟨_, rfl⟩
  have hη_pos : 0 < η := hη_def ▸ lt_min (lt_min hδ (half_pos hρ_pos)) zero_lt_one
  have hη_le1 : η ≤ 1 := hη_def ▸ min_le_right _ _
  have hη_lt_ρ : η < ρ := hη_def ▸
    lt_of_le_of_lt ((min_le_left _ _).trans (min_le_right _ _)) (half_lt_self hρ_pos)
  have hη_le_δ : η ≤ δ := hη_def ▸ (min_le_left _ _).trans (min_le_left _ _)
  have hsum_η : Summable (fun k : ℕ ↦ |a k| * η ^ k) := by
    have hs : Summable (fun k : ℕ ↦ a k * η ^ k) :=
      (hρ (y := η) (by simpa [Real.norm_eq_abs, abs_of_pos hη_pos] using hη_lt_ρ)).summable
    simpa [abs_mul, abs_of_pos (pow_pos hη_pos _)] using hs.abs
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro hmN
    have hshift : Summable (fun k : ℕ ↦ |a (k + (m + 1))| * η ^ (k + (m + 1))) :=
      (summable_nat_add_iff (f := fun k : ℕ ↦ |a k| * η ^ k) (m + 1)).mpr hsum_η
    have htail_summable : Summable (fun k : ℕ ↦ |a (k + (m + 1))| * η ^ k) := by
      have hmul := hshift.mul_left ((η ^ (m + 1))⁻¹)
      have hηm_ne : η ^ (m + 1) ≠ 0 := (pow_pos hη_pos (m + 1)).ne'
      have heq_fn : (fun k : ℕ ↦ (η ^ (m + 1))⁻¹ * (|a (k + (m + 1))| * η ^ (k + (m + 1)))) =
          fun k : ℕ ↦ |a (k + (m + 1))| * η ^ k := by
        ext k
        rw [pow_add η k (m + 1)]
        calc (η ^ (m + 1))⁻¹ * (|a (k + (m + 1))| * (η ^ k * η ^ (m + 1)))
            = ((η ^ (m + 1))⁻¹ * η ^ (m + 1)) * (|a (k + (m + 1))| * η ^ k) := by ring
          _ = |a (k + (m + 1))| * η ^ k := by rw [inv_mul_cancel₀ hηm_ne, one_mul]
      rwa [heq_fn] at hmul
    set M_tail : ℝ := ∑' k : ℕ, |a (k + (m + 1))| * η ^ k
    have h_abs_le : ∀ z : ℝ, 0 < z → z < η →
        |a m| ≤ |C| * z ^ (N - m) + z * M_tail := by
      intro z hz_pos hz_lt
      have hz_lt_ρ : dist z 0 < ρ := by
        simpa [Real.dist_eq, abs_of_pos hz_pos] using hz_lt.trans hη_lt_ρ
      have hz_lt_δ : z < δ := hz_lt.trans_le hη_le_δ
      have hhz : HasSum (fun k : ℕ ↦ a k * z ^ k) (h z) := hρ (y := z) hz_lt_ρ
      have hsplit : (∑ k ∈ Finset.range (m + 1), a k * z ^ k) +
          (∑' k : ℕ, a (k + (m + 1)) * z ^ (k + (m + 1))) = ∑' k : ℕ, a k * z ^ k :=
        Summable.sum_add_tsum_nat_add (m + 1) hhz.summable
      have hfin : ∑ k ∈ Finset.range (m + 1), a k * z ^ k = a m * z ^ m := by
        refine Finset.sum_eq_single m (fun k hk hkm ↦ ?_) (fun hm_not ↦
          absurd (Finset.mem_range.mpr (Nat.lt_succ_self m)) hm_not)
        have hkm' : k < m := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)) hkm
        have hak : a k = 0 := ih k hkm' (hkm'.trans hmN)
        rw [hak, zero_mul]
      have hhz_eq : h z = a m * z ^ m + ∑' k : ℕ, a (k + (m + 1)) * z ^ (k + (m + 1)) := by
        rw [← hhz.tsum_eq, ← hsplit, hfin]
      have htail_bound : |∑' k : ℕ, a (k + (m + 1)) * z ^ (k + (m + 1))| ≤
          z ^ (m + 1) * M_tail := by
        dsimp only [M_tail]
        rw [← tsum_mul_left]
        have hdom : Summable (fun k : ℕ ↦ z ^ (m + 1) * (|a (k + (m + 1))| * η ^ k)) :=
          htail_summable.mul_left (z ^ (m + 1))
        have hterm_le : ∀ k : ℕ, ‖a (k + (m + 1)) * z ^ (k + (m + 1))‖ ≤
            z ^ (m + 1) * (|a (k + (m + 1))| * η ^ k) := by
          intro k
          have hp1 : 0 < z ^ (k + (m + 1)) := pow_pos hz_pos (k + (m + 1))
          have hp2 : 0 ≤ z ^ (m + 1) := pow_nonneg hz_pos.le (m + 1)
          calc ‖a (k + (m + 1)) * z ^ (k + (m + 1))‖
              = |a (k + (m + 1))| * z ^ (k + (m + 1)) := by
                rw [Real.norm_eq_abs, abs_mul, abs_of_pos hp1]
            _ = (|a (k + (m + 1))| * z ^ (m + 1)) * z ^ k := by
                rw [pow_add]; ring
            _ ≤ (|a (k + (m + 1))| * z ^ (m + 1)) * η ^ k :=
                mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hz_pos.le hz_lt.le k)
                  (mul_nonneg (abs_nonneg _) hp2)
            _ = z ^ (m + 1) * (|a (k + (m + 1))| * η ^ k) := by ring
        exact (norm_tsum_le_tsum_norm (hdom.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm_le)).trans
          (Summable.tsum_le_tsum hterm_le
            (hdom.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm_le) hdom)
      have hzm_pos : 0 < z ^ m := pow_pos hz_pos m
      have h1 : |a m| * z ^ m ≤ |h z| + |∑' k : ℕ, a (k + (m + 1)) * z ^ (k + (m + 1))| := by
        have heq : a m * z ^ m = h z - ∑' k : ℕ, a (k + (m + 1)) * z ^ (k + (m + 1)) :=
          sub_eq_of_eq_add hhz_eq |>.symm
        calc |a m| * z ^ m = |a m * z ^ m| := by rw [abs_mul, abs_of_pos hzm_pos]
          _ = |h z - ∑' k : ℕ, a (k + (m + 1)) * z ^ (k + (m + 1))| := by rw [heq]
          _ ≤ |h z| + |∑' k : ℕ, a (k + (m + 1)) * z ^ (k + (m + 1))| := abs_sub _ _
      have h2 : |h z| ≤ |C| * z ^ N :=
        (hbound z hz_pos hz_lt_δ).trans
          (mul_le_mul_of_nonneg_right (le_abs_self C) (pow_nonneg hz_pos.le N))
      have h3 : |a m| * z ^ m ≤
          (|C| * z ^ (N - m) + z * M_tail) * z ^ m := by
        calc |a m| * z ^ m
            ≤ |h z| + |∑' k : ℕ, a (k + (m + 1)) * z ^ (k + (m + 1))| := h1
          _ ≤ |C| * z ^ N + z ^ (m + 1) * M_tail := add_le_add h2 htail_bound
          _ = (|C| * z ^ (N - m) + z * M_tail) * z ^ m := by
              have hN : N = (N - m) + m := (Nat.sub_add_cancel hmN.le).symm
              conv_lhs => rw [hN, pow_add, pow_succ]
              ring
      exact le_of_mul_le_mul_right h3 hzm_pos
    have hlim : Tendsto
        (fun z : ℝ ↦ |C| * z ^ (N - m) + z * M_tail)
        (𝓝[>] 0) (𝓝 0) := by
      have hsub : 1 ≤ N - m := Nat.sub_pos_of_lt hmN
      have hpow0 : Tendsto (fun z : ℝ ↦ z ^ (N - m)) (𝓝[>] 0) (𝓝 0) := by
        have hc : Continuous (fun z : ℝ ↦ z ^ (N - m)) := continuous_pow _
        have h0 : (0 : ℝ) ^ (N - m) = 0 := zero_pow (by omega)
        simpa [h0] using (hc.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds
      have hid0 : Tendsto (fun z : ℝ ↦ z) (𝓝[>] 0) (𝓝 0) :=
        continuous_id.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
      simpa using (tendsto_const_nhds.mul hpow0).add (hid0.mul tendsto_const_nhds)
    have h_ev : ∀ᶠ z in 𝓝[>] (0 : ℝ),
        |a m| ≤ |C| * z ^ (N - m) + z * M_tail := by
      filter_upwards [Ioo_mem_nhdsGT hη_pos] with z hz
      exact h_abs_le z hz.1 hz.2
    have h_le0 : |a m| ≤ 0 := le_of_tendsto_of_tendsto tendsto_const_nhds hlim h_ev
    exact abs_nonpos_iff.mp h_le0

private lemma seriesCoeff_leading_expansion (v : Fin n → ℤ)
    (h2 : 2 ≤ numDistinct (fun i ↦ (v i : ℝ))) :
    let vr : Fin n → ℝ := fun i ↦ (v i : ℝ)
    let g : ℕ := ⌊secondGap vr⌋₊
    ∀ m ≤ g, seriesCoeff v m =
      if m = g then (mult vr (secondMax vr) : ℝ) / (maxMult vr : ℝ) else 0 := by
  intro vr g
  obtain ⟨g₀, hg₀_pos, hg₀_eq⟩ := secondGap_intCast v h2
  have hg_eq : g = g₀ := by
    dsimp [g]
    rw [hg₀_eq, Nat.floor_natCast]
  have hg_pos : 1 ≤ g := by omega
  have hsecondGap_cast : secondGap vr = (g : ℝ) := by rw [hg₀_eq, hg_eq]
  set c : ℝ := (mult vr (secondMax vr) : ℝ) / (maxMult vr : ℝ)
  have hsec_mem : secondMax vr ∈ (distinctVals vr).erase (vecMax vr) :=
    Finset.mem_erase.mpr ⟨(secondMax_lt_vecMax vr h2).ne, secondMax_mem_distinctVals vr h2⟩
  have hsec_floor : ⌊vecMax vr - secondMax vr⌋₊ = g := by
    rw [← secondGap_def, hsecondGap_cast, Nat.floor_natCast]
  set rest : ℝ → ℝ := fun z ↦
    ∑ w ∈ ((distinctVals vr).erase (vecMax vr)).erase (secondMax vr),
      ((mult vr w : ℝ) / (maxMult vr : ℝ)) * z ^ ⌊vecMax vr - w⌋₊
  have htail_split : ∀ z : ℝ, tailPolyReal v z = c * z ^ g + rest z := by
    intro z
    rw [tailPolyReal, ← Finset.add_sum_erase _ _ hsec_mem, hsec_floor]
  have hrest_deg : ∀ w ∈ ((distinctVals vr).erase (vecMax vr)).erase (secondMax vr),
      g + 1 ≤ ⌊vecMax vr - w⌋₊ := by
    intro w hw
    have hw1 : w ∈ (distinctVals vr).erase (vecMax vr) := Finset.mem_of_mem_erase hw
    have hw_ne_sec : w ≠ secondMax vr := Finset.ne_of_mem_erase hw
    obtain ⟨i, rfl⟩ := (mem_distinctVals_iff vr w).mp (Finset.mem_of_mem_erase hw1)
    have hlt_max : vr i < vecMax vr :=
      lt_of_le_of_ne (le_vecMax vr i) (Finset.ne_of_mem_erase hw1)
    have hlt_sec : vr i < secondMax vr :=
      lt_of_le_of_ne (le_secondMax_of_lt_vecMax vr hlt_max) hw_ne_sec
    obtain ⟨d, _, hd_eq, hd_floor⟩ := sub_vecMax_int_pos v hw1
    rw [hd_floor]
    have hlt_gap : (g : ℝ) < (d : ℝ) := by
      rw [← hsecondGap_cast, secondGap_def, ← hd_eq]
      linarith
    have hgd : g < d := by exact_mod_cast hlt_gap
    omega
  set C₁ : ℝ := ∑ w ∈ (distinctVals vr).erase (vecMax vr),
    (mult vr w : ℝ) / (maxMult vr : ℝ)
  set C₂ : ℝ := ∑ w ∈ ((distinctVals vr).erase (vecMax vr)).erase (secondMax vr),
    (mult vr w : ℝ) / (maxMult vr : ℝ)
  have hC₁_nonneg : 0 ≤ C₁ := Finset.sum_nonneg fun w _ ↦
    div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have hC₂_nonneg : 0 ≤ C₂ := Finset.sum_nonneg fun w _ ↦
    div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have htail_bound : ∀ z : ℝ, 0 < z → z ≤ 1 → |tailPolyReal v z| ≤ C₁ * z ^ g := by
    intro z hz0 hz1
    rw [tailPolyReal]
    calc |∑ w ∈ (distinctVals vr).erase (vecMax vr),
          ((mult vr w : ℝ) / (maxMult vr : ℝ)) * z ^ ⌊vecMax vr - w⌋₊|
        ≤ ∑ w ∈ (distinctVals vr).erase (vecMax vr),
            |((mult vr w : ℝ) / (maxMult vr : ℝ)) * z ^ ⌊vecMax vr - w⌋₊| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ w ∈ (distinctVals vr).erase (vecMax vr),
            ((mult vr w : ℝ) / (maxMult vr : ℝ)) * z ^ g := by
          refine Finset.sum_le_sum fun w hw ↦ ?_
          have hcoeff_nonneg : 0 ≤ (mult vr w : ℝ) / (maxMult vr : ℝ) :=
            div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
          rw [abs_of_nonneg (mul_nonneg hcoeff_nonneg (pow_nonneg hz0.le _))]
          exact mul_le_mul_of_nonneg_left
            (pow_le_pow_of_le_one hz0.le hz1 (secondGap_nat_le_sub_floor v hw).2) hcoeff_nonneg
      _ = C₁ * z ^ g := by rw [Finset.sum_mul]
  have hrest_bound : ∀ z : ℝ, 0 < z → z ≤ 1 → |rest z| ≤ C₂ * z ^ (g + 1) := by
    intro z hz0 hz1
    calc |rest z|
        ≤ ∑ w ∈ ((distinctVals vr).erase (vecMax vr)).erase (secondMax vr),
            |((mult vr w : ℝ) / (maxMult vr : ℝ)) * z ^ ⌊vecMax vr - w⌋₊| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ w ∈ ((distinctVals vr).erase (vecMax vr)).erase (secondMax vr),
            ((mult vr w : ℝ) / (maxMult vr : ℝ)) * z ^ (g + 1) := by
          refine Finset.sum_le_sum fun w hw ↦ ?_
          have hcoeff_nonneg : 0 ≤ (mult vr w : ℝ) / (maxMult vr : ℝ) :=
            div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
          rw [abs_of_nonneg (mul_nonneg hcoeff_nonneg (pow_nonneg hz0.le _))]
          exact mul_le_mul_of_nonneg_left
            (pow_le_pow_of_le_one hz0.le hz1 (hrest_deg w hw)) hcoeff_nonneg
      _ = C₂ * z ^ (g + 1) := by rw [Finset.sum_mul]
  set δ : ℝ := min 1 ((2 * (C₁ + 1))⁻¹)
  have hδ_pos : 0 < δ := lt_min zero_lt_one (inv_pos.mpr (by linarith))
  have hlog_bound : ∀ u : ℝ, |u| ≤ 1 / 2 → |Real.log (1 + u) - u| ≤ 2 * u ^ 2 := by
    intro u hu
    have hcomplex : ‖Complex.log (1 + (u : ℂ)) - (u : ℂ)‖ ≤ ‖(u : ℂ)‖ ^ 2 := by
      have hu' : ‖(u : ℂ)‖ ≤ 1 / 2 := by simpa [Complex.norm_real, Real.norm_eq_abs] using hu
      have h1 := Complex.norm_log_one_add_sub_self_le (hu'.trans_lt (by norm_num))
      have h2 : (1 - ‖(u : ℂ)‖)⁻¹ / 2 ≤ 1 := by
        have hpos : (1 : ℝ) / 2 ≤ 1 - ‖(u : ℂ)‖ := by linarith
        have hinv : (1 - ‖(u : ℂ)‖)⁻¹ ≤ 2 := by
          rw [inv_le_comm₀ (by linarith) (by norm_num)]
          linarith
        linarith
      calc ‖Complex.log (1 + (u : ℂ)) - (u : ℂ)‖
          ≤ ‖(u : ℂ)‖ ^ 2 * (1 - ‖(u : ℂ)‖)⁻¹ / 2 := h1
        _ = ‖(u : ℂ)‖ ^ 2 * ((1 - ‖(u : ℂ)‖)⁻¹ / 2) := by ring
        _ ≤ ‖(u : ℂ)‖ ^ 2 * 1 :=
            mul_le_mul_of_nonneg_left h2 (sq_nonneg _)
        _ = ‖(u : ℂ)‖ ^ 2 := mul_one _
    have hre : (Complex.log (1 + (u : ℂ)) - (u : ℂ)).re = Real.log (1 + u) - u := by
      have hpos : (0 : ℝ) < 1 + u := by linarith [(abs_le.mp hu).1]
      rw [Complex.sub_re, Complex.ofReal_re, ← Complex.ofReal_one, ← Complex.ofReal_add,
        ← Complex.ofReal_log hpos.le, Complex.ofReal_re]
    calc |Real.log (1 + u) - u|
        = |(Complex.log (1 + (u : ℂ)) - (u : ℂ)).re| := by rw [hre]
      _ ≤ ‖Complex.log (1 + (u : ℂ)) - (u : ℂ)‖ := Complex.abs_re_le_norm _
      _ ≤ ‖(u : ℂ)‖ ^ 2 := hcomplex
      _ = u ^ 2 := by simp [Complex.norm_real, Real.norm_eq_abs]
      _ ≤ 2 * u ^ 2 := by nlinarith [sq_nonneg u]
  set h : ℝ → ℝ := fun z ↦ Real.log (1 + tailPolyReal v z) - c * z ^ g
  set a : ℕ → ℝ := fun j ↦ seriesCoeff v j - if j = g then c else 0
  have hh_series : HasFPowerSeriesAt h (FormalMultilinearSeries.ofScalars ℝ a) 0 := by
    have hpoly : HasFPowerSeriesAt (fun z : ℝ ↦ c * z ^ g)
        (FormalMultilinearSeries.ofScalars ℝ (fun j : ℕ ↦ if j = g then c else 0)) 0 := by
      rw [hasFPowerSeriesAt_iff]
      refine Eventually.of_forall fun z ↦ ?_
      have hsingle : HasSum (fun j : ℕ ↦ z ^ j •
          (FormalMultilinearSeries.ofScalars ℝ (fun k : ℕ ↦ if k = g then c else 0)).coeff j)
          (z ^ g • (FormalMultilinearSeries.ofScalars ℝ
            (fun k : ℕ ↦ if k = g then c else 0)).coeff g) := by
        refine hasSum_single g fun j hj ↦ ?_
        simp [FormalMultilinearSeries.coeff_ofScalars, hj]
      simpa [FormalMultilinearSeries.coeff_ofScalars, mul_comm] using hsingle
    have hsub_series : FormalMultilinearSeries.ofScalars ℝ a =
        FormalMultilinearSeries.ofScalars ℝ (seriesCoeff v) -
          FormalMultilinearSeries.ofScalars ℝ (fun j : ℕ ↦ if j = g then c else 0) := by
      ext j
      simp [a, FormalMultilinearSeries.ofScalars, sub_smul]
    rw [hsub_series]
    exact (hasFPowerSeriesAt_log_one_add_tailPolyReal v).sub hpoly
  have hh_bound : ∀ z : ℝ, 0 < z → z < δ → |h z| ≤ (2 * C₁ ^ 2 + C₂) * z ^ (g + 1) := by
    intro z hz0 hzδ
    have hz1 : z ≤ 1 := hzδ.le.trans (min_le_left _ _)
    have hz_inv : z ≤ (2 * (C₁ + 1))⁻¹ := hzδ.le.trans (min_le_right _ _)
    have htail_le : |tailPolyReal v z| ≤ 1 / 2 := by
      have hzg : z ^ g ≤ z := pow_le_of_le_one hz0.le hz1 (by omega)
      calc |tailPolyReal v z| ≤ C₁ * z ^ g := htail_bound z hz0 hz1
        _ ≤ (C₁ + 1) * z := by nlinarith
        _ ≤ (C₁ + 1) * (2 * (C₁ + 1))⁻¹ :=
            mul_le_mul_of_nonneg_left hz_inv (by linarith)
        _ = 1 / 2 := by field_simp [(by linarith : C₁ + 1 ≠ 0)]
    have hsq : (tailPolyReal v z) ^ 2 ≤ C₁ ^ 2 * z ^ (g + 1) := by
      have h2g : z ^ (2 * g) ≤ z ^ (g + 1) :=
        pow_le_pow_of_le_one hz0.le hz1 (by omega)
      calc (tailPolyReal v z) ^ 2
          = |tailPolyReal v z| ^ 2 := (sq_abs _).symm
        _ ≤ (C₁ * z ^ g) ^ 2 :=
            pow_le_pow_left₀ (abs_nonneg _) (htail_bound z hz0 hz1) 2
        _ = C₁ ^ 2 * z ^ (2 * g) := by ring
        _ ≤ C₁ ^ 2 * z ^ (g + 1) :=
            mul_le_mul_of_nonneg_left h2g (sq_nonneg C₁)
    have hdiff : h z = (Real.log (1 + tailPolyReal v z) - tailPolyReal v z) + rest z := by
      dsimp [h]
      rw [htail_split]
      ring
    calc |h z|
        ≤ |Real.log (1 + tailPolyReal v z) - tailPolyReal v z| + |rest z| := by
          rw [hdiff]; exact abs_add_le _ _
      _ ≤ 2 * (tailPolyReal v z) ^ 2 + C₂ * z ^ (g + 1) :=
          add_le_add (hlog_bound _ htail_le) (hrest_bound z hz0 hz1)
      _ ≤ 2 * (C₁ ^ 2 * z ^ (g + 1)) + C₂ * z ^ (g + 1) := by linarith
      _ = (2 * C₁ ^ 2 + C₂) * z ^ (g + 1) := by ring
  have ha0 := coeff_eq_zero_of_hasFPowerSeriesAt_of_bound hh_series hδ_pos hh_bound
  intro m hm
  exact sub_eq_zero.mp (ha0 m (Nat.lt_succ_of_le hm))

/-- All asymptotic expansion coefficients `seriesCoeff v j` vanish for `1 ≤ j < secondGap vr`
(Proposition 2.3). -/
theorem seriesCoeff_eq_zero_of_lt_secondGap (v : Fin n → ℤ) {j : ℕ}
    (hj1 : 1 ≤ j) (hj2 : (j : ℝ) < secondGap (fun i ↦ (v i : ℝ))) :
    seriesCoeff v j = 0 := by
  let vr : Fin n → ℝ := fun i ↦ (v i : ℝ)
  have h2 : 2 ≤ numDistinct vr := by
    by_contra hlt2
    have h1 : numDistinct vr = 1 := by
      have hpos : 0 < numDistinct vr := by
        rw [numDistinct_def]
        exact Finset.card_pos.mpr ⟨vecMax vr, vecMax_mem_distinctVals vr⟩
      omega
    have hgap0 : secondGap vr = 0 := by
      rw [secondGap_def, secondMax_def]
      have hemp : ¬ ((distinctVals vr).erase (vecMax vr)).Nonempty := by
        rw [Finset.not_nonempty_iff_eq_empty, Finset.erase_eq_empty_iff]
        right
        exact (Finset.eq_of_subset_of_card_le
          (Finset.singleton_subset_iff.mpr (vecMax_mem_distinctVals vr))
          (by rw [← numDistinct_def, h1, Finset.card_singleton])).symm
      simp [hemp]
    rw [hgap0] at hj2
    have : (0 : ℝ) < (j : ℝ) := Nat.cast_pos.mpr (by omega)
    linarith
  obtain ⟨g, _, hg_eq⟩ := secondGap_intCast v h2
  have hjg : j < ⌊secondGap vr⌋₊ := by
    rw [hg_eq, Nat.floor_natCast]
    rw [hg_eq] at hj2
    exact_mod_cast hj2
  have hlead := seriesCoeff_leading_expansion v h2 j hjg.le
  rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hjg.ne)] at hlead
  exact hlead

/-- The first nonzero expansion coefficient occurs at the second gap $g_2$ and equals
$\mu_{w_2} / \mu_M$ when `2 ≤ numDistinct vr` (Proposition 2.3). -/
theorem seriesCoeff_secondGap (v : Fin n → ℤ)
    (h2 : 2 ≤ numDistinct (fun i ↦ (v i : ℝ))) :
    let vr : Fin n → ℝ := fun i ↦ (v i : ℝ)
    seriesCoeff v ⌊secondGap vr⌋₊ =
      (mult vr (secondMax vr) : ℝ) / (maxMult vr : ℝ) := by
  intro vr
  have hlead := seriesCoeff_leading_expansion v h2 ⌊secondGap vr⌋₊ le_rfl
  rw [ite_eq_left_iff.mpr (fun hne ↦ absurd rfl hne)] at hlead
  exact hlead

/-- Asymptotic series representation of `logExpSum vr t` for large `t`
(Proposition 2.3, eq. (4)). -/
theorem hasSum_logExpSum_sub (v : Fin n → ℤ) :
    let vr : Fin n → ℝ := fun i ↦ (v i : ℝ)
    ∃ R > 1, ∀ t > R,
      HasSum (fun j : ℕ ↦ seriesCoeff v j * t ^ (-(j : ℝ)))
        (logExpSum vr t - Real.log t * vecMax vr - Real.log (maxMult vr)) := by
  intro vr
  have hps := hasFPowerSeriesAt_log_one_add_tailPolyReal v
  have hev : ∀ᶠ z in 𝓝 (0 : ℝ),
      HasSum (fun j : ℕ ↦ seriesCoeff v j * z ^ j) (Real.log (1 + tailPolyReal v z)) := by
    filter_upwards [hasFPowerSeriesAt_iff.mp hps] with z hz
    simpa [FormalMultilinearSeries.coeff_ofScalars, mul_comm] using hz
  rw [Metric.eventually_nhds_iff] at hev
  obtain ⟨r, hr_pos, hr⟩ := hev
  refine ⟨max 2 r⁻¹, lt_of_lt_of_le one_lt_two (le_max_left _ _), fun t ht ↦ ?_⟩
  have ht1 : 1 < t := one_lt_two.trans (lt_of_le_of_lt (le_max_left _ _) ht)
  have ht0 : 0 < t := zero_lt_one.trans ht1
  have htr : r⁻¹ < t := lt_of_le_of_lt (le_max_right _ _) ht
  have htinv_dist : dist t⁻¹ 0 < r := by
    rw [Real.dist_eq, sub_zero, abs_of_pos (inv_pos.mpr ht0)]
    exact inv_lt_of_inv_lt₀ hr_pos htr
  have hsum := hr htinv_dist
  have hterm : (fun j : ℕ ↦ seriesCoeff v j * (t⁻¹) ^ j) =
      fun j : ℕ ↦ seriesCoeff v j * t ^ (-(j : ℝ)) := by
    ext j
    rw [inv_pow, ← Real.rpow_natCast, ← Real.rpow_neg ht0.le]
  have hval : Real.log (1 + tailPolyReal v t⁻¹) =
      logExpSum vr t - Real.log t * vecMax vr - Real.log (maxMult vr) := by
    rw [one_add_tailPolyReal_inv_eq v ht0, logExpSum_eq_log_add_log_sum_distinctVals v ht1]
    ring
  rwa [hterm, hval] at hsum

/-- `tsum` form of the asymptotic series expansion of `logExpSum vr t` for large `t`
(Proposition 2.3, eq. (4)). -/
theorem tsum_logExpSum_sub (v : Fin n → ℤ) :
    let vr : Fin n → ℝ := fun i ↦ (v i : ℝ)
    ∃ R > 1, ∀ t > R,
      Summable (fun j : ℕ ↦ seriesCoeff v j * t ^ (-(j : ℝ))) ∧
      logExpSum vr t = Real.log t * vecMax vr + Real.log (maxMult vr) +
        ∑' j : ℕ, seriesCoeff v j * t ^ (-(j : ℝ)) := by
  intro vr
  obtain ⟨R, hR1, hR⟩ := hasSum_logExpSum_sub v
  refine ⟨R, hR1, fun t ht ↦ ⟨(hR t ht).summable, ?_⟩⟩
  linarith [(hR t ht).tsum_eq]

/-- Exponential-parameter form ($u = \log t$) of the asymptotic expansion of
$\mathcal{L}_v(e^u)$ (Proposition 2.3, eq. (5)). -/
theorem tsum_logExpSum_exp_sub (v : Fin n → ℤ) :
    let vr : Fin n → ℝ := fun i ↦ (v i : ℝ)
    ∃ U > 0, ∀ u > U,
      Summable (fun j : ℕ ↦ seriesCoeff v j * Real.exp (-(j : ℝ) * u)) ∧
      logExpSum vr (Real.exp u) = u * vecMax vr + Real.log (maxMult vr) +
        ∑' j : ℕ, seriesCoeff v j * Real.exp (-(j : ℝ) * u) := by
  intro vr
  obtain ⟨R, hR1, hR⟩ := tsum_logExpSum_sub v
  refine ⟨Real.log R, Real.log_pos hR1, fun u hu ↦ ?_⟩
  have hexp_gt : R < Real.exp u := by
    rw [← Real.log_lt_iff_lt_exp (zero_lt_one.trans hR1)]
    exact hu
  obtain ⟨hsumm, heq⟩ := hR (Real.exp u) hexp_gt
  have hterm : (fun j : ℕ ↦ seriesCoeff v j * (Real.exp u) ^ (-(j : ℝ))) =
      fun j : ℕ ↦ seriesCoeff v j * Real.exp (-(j : ℝ) * u) := by
    ext j
    rw [← Real.exp_mul, mul_comm u]
  rw [hterm] at hsumm heq
  rw [Real.log_exp] at heq
  exact ⟨hsumm, heq⟩

/-- Counterexample witness showing that `seriesCoeff v 2` can be strictly negative (specifically,
for $v = (0, 1)$, $\alpha_2 = -\tfrac{1}{2} < 0$), falsifying the nonnegativity claim for
$\alpha_j$ in Proposition 2.3. -/
theorem seriesCoeff_two_neg_witness :
    seriesCoeff (![0, 1] : Fin 2 → ℤ) 2 = -(1 / 2 : ℝ) ∧
      seriesCoeff (![0, 1] : Fin 2 → ℤ) 2 < 0 := by
  let v : Fin 2 → ℤ := ![0, 1]
  let vr : Fin 2 → ℝ := fun i ↦ (v i : ℝ)
  have hmax : vecMax vr = 1 := by
    apply le_antisymm
    · rw [vecMax_def]
      refine Finset.sup'_le _ _ fun i _ ↦ ?_
      fin_cases i <;> norm_num [vr, v]
    · calc (1 : ℝ) = vr 1 := by norm_num [vr, v]
        _ ≤ vecMax vr := le_vecMax vr 1
  have hdist : distinctVals vr = {0, 1} := by
    ext x
    simp only [mem_distinctVals_iff, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨i, rfl⟩
      fin_cases i <;> simp [vr, v]
    · rintro (rfl | rfl)
      · exact ⟨0, by norm_num [vr, v]⟩
      · exact ⟨1, by norm_num [vr, v]⟩
  have herase : (distinctVals vr).erase (vecMax vr) = {0} := by
    rw [hdist, hmax]
    ext x
    simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨hne, rfl | rfl⟩
      · rfl
      · exact absurd rfl hne
    · rintro rfl
      exact ⟨by norm_num, Or.inl rfl⟩
  have hmult0 : mult vr 0 = 1 := by
    rw [mult_def]
    have hfilt : (Finset.univ.filter fun i : Fin 2 ↦ vr i = 0) = {0} := by
      ext i
      fin_cases i <;> simp [vr, v]
    rw [hfilt, Finset.card_singleton]
  have hmaxMult : maxMult vr = 1 := by
    rw [maxMult_def, hmax, mult_def]
    have hfilt : (Finset.univ.filter fun i : Fin 2 ↦ vr i = 1) = {1} := by
      ext i
      fin_cases i <;> simp [vr, v]
    rw [hfilt, Finset.card_singleton]
  have htail : tailPolyReal v = fun z : ℝ ↦ z := by
    ext z
    rw [tailPolyReal]
    change ∑ w ∈ (distinctVals vr).erase (vecMax vr),
      ((mult vr w : ℝ) / (maxMult vr : ℝ)) * z ^ ⌊vecMax vr - w⌋₊ = z
    rw [herase, Finset.sum_singleton, hmult0, hmaxMult, hmax]
    norm_num
  have hps1 : HasFPowerSeriesAt (fun z : ℝ ↦ Real.log (1 + z))
      (FormalMultilinearSeries.ofScalars ℝ (seriesCoeff v)) 0 := by
    have h := hasFPowerSeriesAt_log_one_add_tailPolyReal v
    rwa [htail] at h
  have heq_series := hps1.eq_formalMultilinearSeries hasFPowerSeriesAt_log_one_add
  have heq_coeff : seriesCoeff v = fun m : ℕ ↦ -(-1 : ℝ) ^ m / m :=
    (FormalMultilinearSeries.ofScalars_series_eq_iff ℝ _ _).mp heq_series
  have hval : seriesCoeff v 2 = -(1 / 2 : ℝ) := by
    rw [heq_coeff]
    norm_num
  exact ⟨hval, by linarith⟩

end PropLLexpansion

/-! ### Proposition 2.4: Asymptotic expansions of $L_v$, $R_v$, $R_v^{(k)}$, and $\|v\|_{\log t}$ -/

section PropExpansions

variable {n : ℕ} [NeZero n]

/-- Asymptotic series expansion of `logApprox vr t` for large `t`
(Proposition 2.4, eqs. (6)–(7)). -/
theorem tsum_logApprox (v : Fin n → ℤ) :
    let vr : Fin n → ℝ := fun i ↦ (v i : ℝ)
    ∃ R > 1, ∀ t > R,
      Summable (fun j : ℕ ↦ seriesCoeff v j * t ^ (-(j : ℝ))) ∧
      logApprox vr t = vecMax vr + (Real.log t)⁻¹ *
        (Real.log (maxMult vr) + ∑' j : ℕ, seriesCoeff v j * t ^ (-(j : ℝ))) := by
  intro vr
  obtain ⟨R, hR1, hR⟩ := tsum_logExpSum_sub v
  refine ⟨R, hR1, fun t ht ↦ ?_⟩
  obtain ⟨hsumm, heq⟩ := hR t ht
  have hlogt : Real.log t ≠ 0 := (Real.log_pos (hR1.trans ht)).ne'
  refine ⟨hsumm, ?_⟩
  rw [logApprox_def, heq]
  field_simp [hlogt]
  ring

private lemma descFactorial_mul_neg_int (j m : ℕ) :
    ((j + m - 1).descFactorial m : ℝ) * (-(j + m : ℤ) : ℝ) =
      -((j + m).descFactorial (m + 1) : ℝ) := by
  cases hjm : j + m with
  | zero =>
    have hj : j = 0 := by omega
    have hm : m = 0 := by omega
    subst hj hm
    simp
  | succ s =>
    have hsub : s + 1 - 1 = s := Nat.add_sub_cancel s 1
    have hjms : (j : ℝ) + (m : ℝ) = (s : ℝ) + 1 := by exact_mod_cast hjm
    rw [hsub, Nat.succ_descFactorial_succ]
    push_cast
    linear_combination -((s.descFactorial m : ℝ)) * hjms

private lemma descFactorial_div_factorial_eq_mul_choose (j m : ℕ) :
    ((j + m).descFactorial (m + 1) : ℝ) / (m.factorial : ℝ) =
      (j : ℝ) * ((j + m).choose m : ℝ) := by
  have hnat : (j + m).descFactorial (m + 1) = ((j + m).choose m * j) * m.factorial := by
    rw [Nat.descFactorial_eq_factorial_mul_choose, mul_comm (m + 1).factorial,
      Nat.factorial_succ, ← mul_assoc, Nat.choose_succ_right_eq]
    have hsub : j + m - m = j := Nat.add_sub_cancel j m
    rw [hsub]
  have hcast : ((j + m).descFactorial (m + 1) : ℝ) =
      ((j : ℝ) * ((j + m).choose m : ℝ)) * (m.factorial : ℝ) := by
    exact_mod_cast (by simpa [mul_comm] using hnat :
      (j + m).descFactorial (m + 1) = (j * (j + m).choose m) * m.factorial)
  have hfac : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
  rw [hcast, mul_div_cancel_right₀ _ hfac]

private lemma descFactorial_le_pow_real (a k : ℕ) :
    (a.descFactorial k : ℝ) ≤ (a : ℝ) ^ k := by
  exact_mod_cast Nat.descFactorial_le_pow a k

private lemma pow_add_const_mul_geom_bounded {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) (d : ℕ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ j : ℕ, ((j + d : ℝ) ^ d) * q ^ j ≤ B := by
  have hlim : Tendsto (fun m : ℕ ↦ (m : ℝ) ^ d * q ^ m) atTop (𝓝 0) :=
    tendsto_pow_const_mul_const_pow_of_lt_one d hq0 hq1
  rw [Metric.tendsto_atTop] at hlim
  obtain ⟨N, hN⟩ := hlim 1 zero_lt_one
  set B₀ : ℝ := ∑ m ∈ Finset.range (N + d), (m : ℝ) ^ d * q ^ m
  have hB₀ : 0 ≤ B₀ := Finset.sum_nonneg fun m _ ↦
    mul_nonneg (pow_nonneg (Nat.cast_nonneg m) d) (pow_nonneg hq0 m)
  rcases eq_or_lt_of_le hq0 with rfl | hq_pos
  · refine ⟨(1 + (d : ℝ)) ^ d, by positivity, fun j ↦ ?_⟩
    cases j with
    | zero =>
      simp only [Nat.cast_zero, zero_add, pow_zero, mul_one]
      exact pow_le_pow_left₀ (Nat.cast_nonneg d) (by linarith) d
    | succ j' =>
      simp only [zero_pow (Nat.succ_ne_zero j'), mul_zero]
      positivity
  · have hqd_pos : 0 < q ^ d := pow_pos hq_pos d
    refine ⟨max (B₀ / q ^ d) ((1 + (d : ℝ)) ^ d), le_max_of_le_right (by positivity), fun j ↦ ?_⟩
    by_cases hlt : j + d < N + d
    · have hmem : j + d ∈ Finset.range (N + d) := Finset.mem_range.mpr hlt
      have hle_sum : ((j + d : ℕ) : ℝ) ^ d * q ^ (j + d) ≤ B₀ :=
        Finset.single_le_sum (fun m _ ↦
          mul_nonneg (pow_nonneg (Nat.cast_nonneg m) d) (pow_nonneg hq0 m)) hmem
      have hmul_q : (((j + d : ℝ) ^ d) * q ^ j) * q ^ d ≤ B₀ := by
        have hcast : ((j + d : ℕ) : ℝ) = (j + d : ℝ) := Nat.cast_add j d
        rw [hcast, pow_add] at hle_sum
        linarith
      exact ((le_div_iff₀ hqd_pos).mpr hmul_q).trans (le_max_left _ _)
    · have hge : N ≤ j + d := by omega
      have hdist := hN (j + d) hge
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg (pow_nonneg (Nat.cast_nonneg _) d)
        (pow_nonneg hq0 _))] at hdist
      have hcast : ((j + d : ℕ) : ℝ) = (j + d : ℝ) := Nat.cast_add j d
      rw [hcast, pow_add] at hdist
      have h1 : (((j + d : ℝ) ^ d) * q ^ j) * q ^ d ≤ 1 := by linarith
      by_cases hd0 : d = 0
      · subst hd0
        simp only [pow_zero, mul_one] at h1
        exact h1.trans (le_max_of_le_right (by norm_num))
      · by_cases hj0 : j = 0
        · subst hj0
          simp only [Nat.cast_zero, zero_add, pow_zero, mul_one]
          exact (pow_le_pow_left₀ (Nat.cast_nonneg d) (by linarith) d).trans
            (le_max_right _ _)
        · have hjN : N ≤ j := by omega
          have hdistj := hN j hjN
          rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg (pow_nonneg (Nat.cast_nonneg j) d)
            (pow_nonneg hq0 j))] at hdistj
          have hratio : ((j + d : ℝ) / (j : ℝ)) ^ d ≤ ((1 + d : ℝ) ^ d) := by
            have hj1 : (1 : ℝ) ≤ (j : ℝ) := by
              have : 1 ≤ j := by omega
              exact_mod_cast this
            have hdiv_le : (j + d : ℝ) / (j : ℝ) ≤ 1 + (d : ℝ) := by
              rw [add_div, div_self (by linarith)]
              have : (d : ℝ) / (j : ℝ) ≤ (d : ℝ) := div_le_self (Nat.cast_nonneg d) hj1
              linarith
            exact pow_le_pow_left₀ (div_nonneg (by positivity) (by linarith)) hdiv_le d
          have hprod : ((j + d : ℝ) ^ d) * q ^ j =
              ((j + d : ℝ) / (j : ℝ)) ^ d * ((j : ℝ) ^ d * q ^ j) := by
            have hj_ne : (j : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hj0
            rw [div_pow]
            field_simp [hj_ne]
          have hbd : ((j + d : ℝ) ^ d) * q ^ j ≤ (1 + (d : ℝ)) ^ d := by
            rw [hprod]
            calc ((j + d : ℝ) / (j : ℝ)) ^ d * ((j : ℝ) ^ d * q ^ j)
                ≤ (1 + (d : ℝ)) ^ d * 1 :=
                  mul_le_mul hratio hdistj.le
                    (mul_nonneg (pow_nonneg (Nat.cast_nonneg j) d) (pow_nonneg hq0 j))
                    (pow_nonneg (by positivity) d)
              _ = (1 + (d : ℝ)) ^ d := mul_one _
          exact hbd.trans (le_max_right _ _)

private lemma iteratedDeriv_real_log_pos (m : ℕ) {t : ℝ} (ht : 0 < t) :
    iteratedDeriv (m + 1) Real.log t =
      (-1 : ℝ) ^ m * (m.factorial : ℝ) * t ^ (-(m + 1 : ℤ)) := by
  induction m generalizing t with
  | zero =>
    rw [iteratedDeriv_one, Real.deriv_log]
    simp
  | succ m ih =>
    have hev : iteratedDeriv (m + 1) Real.log =ᶠ[𝓝 t]
        fun x : ℝ ↦ (-1 : ℝ) ^ m * (m.factorial : ℝ) * x ^ (-(m + 1 : ℤ)) := by
      filter_upwards [Ioi_mem_nhds ht] with x hx
      exact ih hx
    rw [iteratedDeriv_succ, hev.deriv_eq]
    have hd : HasDerivAt (fun x : ℝ ↦ (-1 : ℝ) ^ m * (m.factorial : ℝ) * x ^ (-(m + 1 : ℤ)))
        ((-1 : ℝ) ^ m * (m.factorial : ℝ) * ((-(m + 1 : ℤ) : ℝ) * t ^ (-(m + 1 : ℤ) - 1))) t := by
      convert (hasDerivAt_zpow (-(m + 1 : ℤ)) t (Or.inl ht.ne')).const_mul
        ((-1 : ℝ) ^ m * (m.factorial : ℝ)) using 2
      push_cast
      ring
    rw [hd.deriv, Nat.factorial_succ]
    have hexp : -(m + 1 : ℤ) - 1 = -((m + 1 + 1 : ℕ) : ℤ) := by push_cast; ring
    rw [hexp]
    push_cast
    ring

private lemma iteratedDeriv_tsum_zpow_real {a : ℕ → ℝ} {R₀ R₁ r₀ : ℝ}
    (hR₀ : 1 < R₀) (hR₀R₁ : R₀ < R₁) (hr₀ : 0 < r₀) (hR₀r₀ : R₀⁻¹ < r₀)
    (ha : Summable (fun j : ℕ ↦ |a j| * r₀ ^ j)) (m : ℕ) :
    ∀ x ∈ Ioo R₀ R₁,
      iteratedDeriv m (fun y : ℝ ↦ ∑' j : ℕ, a j * y ^ (-(j : ℤ))) x =
        ∑' j : ℕ, (-1 : ℝ) ^ m * ((j + m - 1).descFactorial m : ℝ) *
          a j * x ^ (-(j + m : ℤ)) := by
  have hR₀_pos : 0 < R₀ := zero_lt_one.trans hR₀
  have hq0 : 0 ≤ R₀⁻¹ / r₀ := div_nonneg (inv_nonneg.mpr hR₀_pos.le) hr₀.le
  have hq1 : R₀⁻¹ / r₀ < 1 := (div_lt_one hr₀).mpr hR₀r₀
  induction m with
  | zero =>
    intro x _
    simp
  | succ m ih =>
    obtain ⟨B, hB0, hB⟩ := pow_add_const_mul_geom_bounded hq0 hq1 (m + 1)
    set u : ℕ → ℝ := fun j ↦
      (R₀⁻¹ ^ (m + 1) * B) * (|a j| * r₀ ^ j)
    have hu : Summable u := ha.mul_left _
    set g : ℕ → ℝ → ℝ := fun j y ↦
      (-1 : ℝ) ^ m * ((j + m - 1).descFactorial m : ℝ) * a j * y ^ (-(j + m : ℤ))
    set g' : ℕ → ℝ → ℝ := fun j y ↦
      (-1 : ℝ) ^ (m + 1) * ((j + m).descFactorial (m + 1) : ℝ) *
        a j * y ^ (-(j + m + 1 : ℤ))
    have hg : ∀ j : ℕ, ∀ y ∈ Ioo R₀ R₁, HasDerivAt (g j) (g' j y) y := by
      intro j y hy
      have hy0 : 0 < y := hR₀_pos.trans hy.1
      have hd := (hasDerivAt_zpow (-(j + m : ℤ)) y (Or.inl hy0.ne')).const_mul
        ((-1 : ℝ) ^ m * ((j + m - 1).descFactorial m : ℝ) * a j)
      convert hd using 1
      dsimp [g']
      have hexp : -(j + m : ℤ) - 1 = -(j + m + 1 : ℤ) := by ring
      rw [hexp]
      calc (-1 : ℝ) ^ (m + 1) * ((j + m).descFactorial (m + 1) : ℝ) * a j *
              y ^ (-(j + m + 1 : ℤ))
          = (-1 : ℝ) ^ m * a j * (-((j + m).descFactorial (m + 1) : ℝ)) *
              y ^ (-(j + m + 1 : ℤ)) := by ring
        _ = (-1 : ℝ) ^ m * a j * (((j + m - 1).descFactorial m : ℝ) * (-(j + m : ℤ) : ℝ)) *
              y ^ (-(j + m + 1 : ℤ)) := by rw [← descFactorial_mul_neg_int j m]
        _ = (-1 : ℝ) ^ m * ((j + m - 1).descFactorial m : ℝ) * a j *
              ((-(j + m : ℤ) : ℝ) * y ^ (-(j + m + 1 : ℤ))) := by ring
      simp
    have hg' : ∀ j : ℕ, ∀ y ∈ Ioo R₀ R₁, ‖g' j y‖ ≤ u j := by
      intro j y hy
      have hy0 : 0 < y := hR₀_pos.trans hy.1
      have hzpow_norm : ‖y ^ (-(j + m + 1 : ℤ))‖ ≤ R₀⁻¹ ^ (j + m + 1) := by
        have hcast_z : -(j + m + 1 : ℤ) = -((j + m + 1 : ℕ) : ℤ) := by push_cast; ring
        rw [Real.norm_eq_abs, abs_of_pos (zpow_pos hy0 _), hcast_z, zpow_neg, zpow_natCast, inv_pow]
        exact inv_anti₀ (pow_pos hR₀_pos _) (pow_le_pow_left₀ hR₀_pos.le hy.1.le _)
      have hdesc : ((j + m).descFactorial (m + 1) : ℝ) ≤ (j + (m + 1) : ℝ) ^ (m + 1) := by
        calc ((j + m).descFactorial (m + 1) : ℝ) ≤ ((j + m : ℕ) : ℝ) ^ (m + 1) :=
              descFactorial_le_pow_real (j + m) (m + 1)
          _ ≤ (j + (m + 1) : ℝ) ^ (m + 1) := by
              rw [Nat.cast_add]
              exact pow_le_pow_left₀ (by positivity) (by linarith) (m + 1)
      have hgeom : R₀⁻¹ ^ j = (R₀⁻¹ / r₀) ^ j * r₀ ^ j := by
        rw [div_pow, div_mul_cancel₀ _ (pow_ne_zero j hr₀.ne')]
      calc ‖g' j y‖
          = |(-1 : ℝ) ^ (m + 1)| * |((j + m).descFactorial (m + 1) : ℝ)| *
              |a j| * ‖y ^ (-(j + m + 1 : ℤ))‖ := by
            dsimp [g']
            conv_lhs => rw [abs_mul, abs_mul, abs_mul]
        _ ≤ 1 * (j + (m + 1) : ℝ) ^ (m + 1) * |a j| * R₀⁻¹ ^ (j + m + 1) := by
            rw [abs_pow, abs_neg, abs_one, one_pow,
              abs_of_nonneg (Nat.cast_nonneg _)]
            gcongr
        _ = (R₀⁻¹ ^ (m + 1) * ((j + (m + 1) : ℝ) ^ (m + 1) * (R₀⁻¹ / r₀) ^ j)) *
              (|a j| * r₀ ^ j) := by
            have hexp : j + m + 1 = (m + 1) + j := by ring
            rw [hexp, pow_add R₀⁻¹ (m + 1) j, hgeom]
            ring
        _ ≤ (R₀⁻¹ ^ (m + 1) * B) * (|a j| * r₀ ^ j) := by
            have h1 : 0 ≤ R₀⁻¹ ^ (m + 1) := pow_nonneg (inv_nonneg.mpr hR₀_pos.le) (m + 1)
            have h2 : 0 ≤ |a j| * r₀ ^ j := mul_nonneg (abs_nonneg _) (pow_nonneg hr₀.le j)
            gcongr
            simpa [Nat.cast_add] using hB j
    set tmid : ℝ := (R₀ + R₁) / 2
    have htmid : tmid ∈ Ioo R₀ R₁ := ⟨by dsimp [tmid]; linarith, by dsimp [tmid]; linarith⟩
    have hg0 : Summable (fun j : ℕ ↦ g j tmid) := by
      have htmid0 : 0 < tmid := hR₀_pos.trans htmid.1
      obtain ⟨Bm, hBm0, hBm⟩ := pow_add_const_mul_geom_bounded hq0 hq1 m
      refine (ha.mul_left (R₀⁻¹ ^ m * Bm)).of_norm_bounded fun j ↦ ?_
      have hzpow_norm : ‖tmid ^ (-(j + m : ℤ))‖ ≤ R₀⁻¹ ^ (j + m) := by
        have hcast_z : -(j + m : ℤ) = -((j + m : ℕ) : ℤ) := by push_cast; ring
        rw [Real.norm_eq_abs, abs_of_pos (zpow_pos htmid0 _), hcast_z, zpow_neg, zpow_natCast,
          inv_pow]
        exact inv_anti₀ (pow_pos hR₀_pos _) (pow_le_pow_left₀ hR₀_pos.le htmid.1.le _)
      have hdesc : ((j + m - 1).descFactorial m : ℝ) ≤ (j + m : ℝ) ^ m := by
        calc ((j + m - 1).descFactorial m : ℝ) ≤ ((j + m - 1 : ℕ) : ℝ) ^ m :=
              descFactorial_le_pow_real (j + m - 1) m
          _ ≤ (j + m : ℝ) ^ m := by
              have hle : ((j + m - 1 : ℕ) : ℝ) ≤ (j + m : ℝ) := by
                have hsub : ((j + m - 1 : ℕ) : ℝ) ≤ ((j + m : ℕ) : ℝ) :=
                  Nat.cast_le.mpr (Nat.sub_le _ _)
                simpa [Nat.cast_add] using hsub
              exact pow_le_pow_left₀ (Nat.cast_nonneg _) hle m
      have hgeom : R₀⁻¹ ^ j = (R₀⁻¹ / r₀) ^ j * r₀ ^ j := by
        rw [div_pow, div_mul_cancel₀ _ (pow_ne_zero j hr₀.ne')]
      calc ‖g j tmid‖
          = 1 * ((j + m - 1).descFactorial m : ℝ) * |a j| * ‖tmid ^ (-(j + m : ℤ))‖ := by
            dsimp [g]
            conv_lhs =>
              rw [abs_mul, abs_mul, abs_mul,
                abs_pow, abs_neg, abs_one, one_pow, abs_of_nonneg (Nat.cast_nonneg _)]
        _ ≤ 1 * (j + m : ℝ) ^ m * |a j| * R₀⁻¹ ^ (j + m) := by gcongr
        _ = (R₀⁻¹ ^ m * ((j + m : ℝ) ^ m * (R₀⁻¹ / r₀) ^ j)) * (|a j| * r₀ ^ j) := by
            have hexp : j + m = m + j := by ring
            rw [hexp, pow_add R₀⁻¹ m j, hgeom]
            ring
        _ ≤ (R₀⁻¹ ^ m * Bm) * (|a j| * r₀ ^ j) := by
            have h1 : 0 ≤ R₀⁻¹ ^ m := pow_nonneg (inv_nonneg.mpr hR₀_pos.le) m
            have h2 : 0 ≤ |a j| * r₀ ^ j := mul_nonneg (abs_nonneg _) (pow_nonneg hr₀.le j)
            gcongr
            exact hBm j
    intro x hx
    have hderiv_all : ∀ y ∈ Ioo R₀ R₁,
        deriv (fun z : ℝ ↦ ∑' j : ℕ, g j z) y = ∑' j : ℕ, g' j y :=
      fun y hy ↦ (hasDerivAt_tsum_of_isPreconnected hu isOpen_Ioo isPreconnected_Ioo
        hg hg' htmid hg0 hy).deriv
    have hev_deriv : deriv (iteratedDeriv m (fun y : ℝ ↦ ∑' j : ℕ, a j * y ^ (-(j : ℤ)))) =ᶠ[𝓝 x]
        fun y : ℝ ↦ ∑' j : ℕ, g' j y := by
      filter_upwards [isOpen_Ioo.mem_nhds hx] with y hy
      have hev_y : iteratedDeriv m (fun z : ℝ ↦ ∑' j : ℕ, a j * z ^ (-(j : ℤ))) =ᶠ[𝓝 y]
          fun z : ℝ ↦ ∑' j : ℕ, g j z := by
        filter_upwards [isOpen_Ioo.mem_nhds hy] with z hz
        exact ih z hz
      rw [hev_y.deriv_eq, hderiv_all y hy]
    rw [iteratedDeriv_succ, hev_deriv.self_of_nhds]
    dsimp [g']
    refine tsum_congr fun j ↦ ?_
    push_cast
    ring

/-- Asymptotic series expansion of the higher-order ratio approximation `higherRatio vr k t`
for any `k ≥ 1` and sufficiently large `t` (Proposition 2.4, eq. (9)). -/
theorem tsum_higherRatio (v : Fin n → ℤ) {k : ℕ} (hk : 1 ≤ k) :
    let vr : Fin n → ℝ := fun i ↦ (v i : ℝ)
    ∃ R > 1, ∀ t > R,
      Summable (fun j : ℕ ↦
        (j : ℝ) * ((j + k - 1).choose (k - 1) : ℝ) *
          seriesCoeff v j * t ^ (-(j : ℝ))) ∧
      higherRatio vr k t =
        vecMax vr - ∑' j : ℕ,
          (j : ℝ) * ((j + k - 1).choose (k - 1) : ℝ) *
            seriesCoeff v j * t ^ (-(j : ℝ)) := by
  intro vr
  obtain ⟨r, hball⟩ := hasFPowerSeriesAt_log_one_add_tailPolyReal v
  obtain ⟨r₀, hr₀_pos, hr₀_lt⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hball.r_pos
  have hr₀_real : (0 : ℝ) < (r₀ : ℝ) := ENNReal.coe_pos.mp hr₀_pos
  have hsum_r₀ : Summable (fun j : ℕ ↦ |seriesCoeff v j| * (r₀ : ℝ) ^ j) := by
    have hs := (hball.hasSum (y := (r₀ : ℝ)) (by
      rw [mem_eball_zero_iff]
      simpa [Real.eNorm_eq_ofReal_abs, abs_of_pos hr₀_real] using hr₀_lt)).summable
    have hs' : Summable (fun j : ℕ ↦ seriesCoeff v j * (r₀ : ℝ) ^ j) := by
      simpa [FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul, mul_comm] using hs
    simpa [abs_mul, abs_of_pos (pow_pos hr₀_real _)] using hs'.abs
  set R : ℝ := max 2 ((r₀ : ℝ)⁻¹ + 1)
  have hR1 : 1 < R := lt_of_lt_of_le one_lt_two (le_max_left _ _)
  have hR_inv : R⁻¹ < (r₀ : ℝ) := by
    have hgt : (r₀ : ℝ)⁻¹ < R := lt_of_lt_of_le (by linarith) (le_max_right _ _)
    exact inv_lt_of_inv_lt₀ hr₀_real hgt
  refine ⟨R, hR1, fun t ht ↦ ?_⟩
  have ht1 : 1 < t := hR1.trans ht
  have ht0 : 0 < t := zero_lt_one.trans ht1
  set R₀ : ℝ := (R + t) / 2
  set R₁ : ℝ := t + 1
  have hR₀1 : 1 < R₀ := by dsimp [R₀]; linarith
  have hR₀_lt_t : R₀ < t := by dsimp [R₀]; linarith
  have ht_lt_R₁ : t < R₁ := by dsimp [R₁]; linarith
  have hR₀r₀ : R₀⁻¹ < (r₀ : ℝ) :=
    (inv_anti₀ (zero_lt_one.trans hR1) (by dsimp [R₀]; linarith)).trans_lt hR_inv
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, k = m + 1 := ⟨k - 1, (Nat.sub_add_cancel hk).symm⟩
  have hsub_add : ∀ j : ℕ, j + (m + 1) - 1 = j + m := fun j ↦ by omega
  have hsub_m : m + 1 - 1 = m := Nat.add_sub_cancel m 1
  have hy_inv_lt : ∀ y ∈ Ioo R₀ R₁, ‖y⁻¹‖ₑ < r := by
    intro y hy
    have hy0 : 0 < y := (zero_lt_one.trans hR₀1).trans hy.1
    have hy_inv_r₀ : y⁻¹ < (r₀ : ℝ) :=
      (inv_anti₀ (zero_lt_one.trans hR₀1) hy.1.le).trans_lt hR₀r₀
    have h1 : ‖y⁻¹‖ₑ < ENNReal.ofReal (r₀ : ℝ) := by
      rw [Real.eNorm_eq_ofReal_abs, abs_of_pos (inv_pos.mpr hy0)]
      exact (ENNReal.ofReal_lt_ofReal_iff hr₀_real).mpr hy_inv_r₀
    rw [ENNReal.ofReal_coe_nnreal] at h1
    exact h1.trans hr₀_lt
  have hsum_y : ∀ y ∈ Ioo R₀ R₁,
      HasSum (fun j : ℕ ↦ seriesCoeff v j * y ^ (-(j : ℤ)))
        (Real.log (1 + tailPolyReal v y⁻¹)) := by
    intro y hy
    have hs := hball.hasSum (y := y⁻¹) (mem_eball_zero_iff.mpr (hy_inv_lt y hy))
    rw [zero_add] at hs
    convert hs using 1
    ext j
    rw [FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul, inv_pow, ← zpow_natCast,
      ← zpow_neg, mul_comm]
  have hlog_eq : ∀ y ∈ Ioo R₀ R₁,
      logExpSum vr y =
        (Real.log y * vecMax vr + Real.log (maxMult vr)) +
          ∑' j : ℕ, seriesCoeff v j * y ^ (-(j : ℤ)) := by
    intro y hy
    have hy1 : 1 < y := hR₀1.trans hy.1
    have hy0 : 0 < y := zero_lt_one.trans hy1
    rw [logExpSum_eq_log_add_log_sum_distinctVals v hy1, ← one_add_tailPolyReal_inv_eq v hy0,
      ← (hsum_y y hy).tsum_eq]
  have hev_log : logExpSum vr =ᶠ[𝓝 t]
      fun y : ℝ ↦ (Real.log y * vecMax vr + Real.log (maxMult vr)) +
        ∑' j : ℕ, seriesCoeff v j * y ^ (-(j : ℤ)) := by
    filter_upwards [isOpen_Ioo.mem_nhds ⟨hR₀_lt_t, ht_lt_R₁⟩] with y hy
    exact hlog_eq y hy
  have hiter_eq : iteratedDeriv (m + 1) (logExpSum vr) t =
      iteratedDeriv (m + 1)
        (fun y : ℝ ↦ (Real.log y * vecMax vr + Real.log (maxMult vr)) +
          ∑' j : ℕ, seriesCoeff v j * y ^ (-(j : ℤ))) t :=
    hev_log.iteratedDeriv_eq (m + 1)
  have hderiv_log_part :
      iteratedDeriv (m + 1) (fun y : ℝ ↦ Real.log y * vecMax vr + Real.log (maxMult vr)) t =
        (-1 : ℝ) ^ m * (m.factorial : ℝ) * vecMax vr * t ^ (-(m + 1 : ℤ)) := by
    have hev1 : (fun y : ℝ ↦ Real.log y * vecMax vr + Real.log (maxMult vr)) =ᶠ[𝓝 t]
        fun y : ℝ ↦ vecMax vr * Real.log y + Real.log (maxMult vr) :=
      Eventually.of_forall fun y ↦ by ring
    have hf_cd : ContDiffAt ℝ (m + 1 : ℕ) (fun y : ℝ ↦ vecMax vr * Real.log y) t :=
      (contDiffAt_const.mul (Real.contDiffAt_log.mpr ht0.ne')).of_le le_top
    have hc_cd : ContDiffAt ℝ (m + 1 : ℕ) (fun _ : ℝ ↦ Real.log (maxMult vr)) t :=
      contDiffAt_const.of_le le_top
    rw [hev1.iteratedDeriv_eq]
    change iteratedDeriv (m + 1)
      ((fun y : ℝ ↦ vecMax vr * Real.log y) + (fun _ : ℝ ↦ Real.log (maxMult vr))) t = _
    rw [iteratedDeriv_add hf_cd hc_cd,
      iteratedDeriv_const_mul_field, iteratedDeriv_real_log_pos m ht0, iteratedDeriv_const]
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, add_zero]
    ring
  have hderiv_tsum_part :=
    iteratedDeriv_tsum_zpow_real hR₀1 (hR₀_lt_t.trans ht_lt_R₁) hr₀_real hR₀r₀ hsum_r₀ (m + 1) t
      ⟨hR₀_lt_t, ht_lt_R₁⟩
  -- Summability of the differentiated series at `t`
  have hsumm_raw : Summable (fun j : ℕ ↦
      (-1 : ℝ) ^ (m + 1) * ((j + m).descFactorial (m + 1) : ℝ) *
        seriesCoeff v j * t ^ (-(j + m + 1 : ℤ))) := by
    obtain ⟨B, _, hB⟩ := pow_add_const_mul_geom_bounded
      (div_nonneg (inv_nonneg.mpr ht0.le) hr₀_real.le)
      ((div_lt_one hr₀_real).mpr ((inv_anti₀ (zero_lt_one.trans hR₀1) hR₀_lt_t.le).trans_lt hR₀r₀))
      (m + 1)
    refine (hsum_r₀.mul_left (t⁻¹ ^ (m + 1) * B)).of_norm_bounded fun j ↦ ?_
    have hcast_z : -(j + m + 1 : ℤ) = -((j + m + 1 : ℕ) : ℤ) := by push_cast; ring
    have hdesc : ((j + m).descFactorial (m + 1) : ℝ) ≤ (j + (m + 1) : ℝ) ^ (m + 1) := by
      calc ((j + m).descFactorial (m + 1) : ℝ) ≤ ((j + m : ℕ) : ℝ) ^ (m + 1) :=
            descFactorial_le_pow_real (j + m) (m + 1)
        _ ≤ (j + (m + 1) : ℝ) ^ (m + 1) := by
            rw [Nat.cast_add]
            exact pow_le_pow_left₀ (by positivity) (by linarith) (m + 1)
    have hgeom : t⁻¹ ^ j = (t⁻¹ / (r₀ : ℝ)) ^ j * (r₀ : ℝ) ^ j := by
      rw [div_pow, div_mul_cancel₀ _ (pow_ne_zero j hr₀_real.ne')]
    calc ‖(-1 : ℝ) ^ (m + 1) * ((j + m).descFactorial (m + 1) : ℝ) *
            seriesCoeff v j * t ^ (-(j + m + 1 : ℤ))‖
        = 1 * ((j + m).descFactorial (m + 1) : ℝ) *
            |seriesCoeff v j| * t⁻¹ ^ (j + m + 1) := by
          rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow,
            abs_of_nonneg (Nat.cast_nonneg _), abs_of_pos (zpow_pos ht0 _), hcast_z, zpow_neg,
            zpow_natCast, inv_pow]
      _ ≤ 1 * (j + (m + 1) : ℝ) ^ (m + 1) * |seriesCoeff v j| * t⁻¹ ^ (j + m + 1) := by gcongr
      _ = (t⁻¹ ^ (m + 1) * ((j + (m + 1) : ℝ) ^ (m + 1) * (t⁻¹ / (r₀ : ℝ)) ^ j)) *
            (|seriesCoeff v j| * (r₀ : ℝ) ^ j) := by
          have hexp : j + m + 1 = (m + 1) + j := by ring
          rw [hexp, pow_add t⁻¹ (m + 1) j, hgeom]
          ring
      _ ≤ (t⁻¹ ^ (m + 1) * B) * (|seriesCoeff v j| * (r₀ : ℝ) ^ j) := by
          have h1 : 0 ≤ t⁻¹ ^ (m + 1) := pow_nonneg (inv_nonneg.mpr ht0.le) (m + 1)
          have h2 : 0 ≤ |seriesCoeff v j| * (r₀ : ℝ) ^ j :=
            mul_nonneg (abs_nonneg _) (pow_nonneg hr₀_real.le j)
          gcongr
          simpa [Nat.cast_add] using hB j
  have hterm_scale : ∀ j : ℕ,
      -((-t) ^ (m + 1) / (m.factorial : ℝ)) *
        ((-1 : ℝ) ^ (m + 1) * ((j + m).descFactorial (m + 1) : ℝ) *
          seriesCoeff v j * t ^ (-(j + m + 1 : ℤ))) =
      -((j : ℝ) * ((j + (m + 1) - 1).choose (m + 1 - 1) : ℝ) *
        seriesCoeff v j * t ^ (-(j : ℝ))) := by
    intro j
    rw [hsub_add, hsub_m]
    have hsign : (-t) ^ (m + 1) * (-1 : ℝ) ^ (m + 1) = t ^ (m + 1) := by
      calc (-t) ^ (m + 1) * (-1 : ℝ) ^ (m + 1)
          = ((-1 : ℝ) * (-1 : ℝ)) ^ (m + 1) * t ^ (m + 1) := by rw [neg_pow, mul_pow]; ring
        _ = t ^ (m + 1) := by norm_num
    have hpow : t ^ (m + 1) * t ^ (-(j + m + 1 : ℤ)) = t ^ (-(j : ℝ)) := by
      rw [← zpow_natCast, ← zpow_add₀ ht0.ne', ← Real.rpow_intCast]
      congr 1
      push_cast
      ring
    calc -((-t) ^ (m + 1) / (m.factorial : ℝ)) *
          ((-1 : ℝ) ^ (m + 1) * ((j + m).descFactorial (m + 1) : ℝ) *
            seriesCoeff v j * t ^ (-(j + m + 1 : ℤ)))
        = -((((-t) ^ (m + 1) * (-1 : ℝ) ^ (m + 1)) * t ^ (-(j + m + 1 : ℤ))) *
            (((j + m).descFactorial (m + 1) : ℝ) / (m.factorial : ℝ)) * seriesCoeff v j) := by
          ring
      _ = -(t ^ (-(j : ℝ)) * ((j : ℝ) * ((j + m).choose m : ℝ)) * seriesCoeff v j) := by
          rw [hsign, hpow, descFactorial_div_factorial_eq_mul_choose j m]
      _ = -((j : ℝ) * ((j + m).choose m : ℝ) * seriesCoeff v j * t ^ (-(j : ℝ))) := by
          ring
  have hsumm_final : Summable (fun j : ℕ ↦
      (j : ℝ) * ((j + (m + 1) - 1).choose (m + 1 - 1) : ℝ) *
        seriesCoeff v j * t ^ (-(j : ℝ))) := by
    have hs := (hsumm_raw.mul_left (-((-t) ^ (m + 1) / (m.factorial : ℝ)))).neg
    convert hs using 1
    ext j
    rw [hterm_scale j, neg_neg]
  refine ⟨hsumm_final, ?_⟩
  have hiter_add : iteratedDeriv (m + 1) (logExpSum vr) t =
      (-1 : ℝ) ^ m * (m.factorial : ℝ) * vecMax vr * t ^ (-(m + 1 : ℤ)) +
        ∑' j : ℕ, (-1 : ℝ) ^ (m + 1) * ((j + m).descFactorial (m + 1) : ℝ) *
          seriesCoeff v j * t ^ (-(j + m + 1 : ℤ)) := by
    rw [hiter_eq]
    change iteratedDeriv (m + 1)
      ((fun y : ℝ ↦ Real.log y * vecMax vr + Real.log (maxMult vr)) +
        (fun y : ℝ ↦ ∑' j : ℕ, seriesCoeff v j * y ^ (-(j : ℤ)))) t = _
    rw [iteratedDeriv_add]
    · rw [hderiv_log_part, hderiv_tsum_part]
      refine congrArg (_ + ·) (tsum_congr fun j ↦ ?_)
      rw [hsub_add j, Nat.cast_add, Nat.cast_one, add_assoc]
    · exact (((Real.contDiffAt_log.mpr ht0.ne').mul contDiffAt_const).add contDiffAt_const).of_le
        le_top
    · have han_log : AnalyticAt ℝ (fun y : ℝ ↦ Real.log (1 + tailPolyReal v y⁻¹)) t :=
        (hball.analyticAt_of_mem (mem_eball_zero_iff.mpr (hy_inv_lt t ⟨hR₀_lt_t, ht_lt_R₁⟩))).comp
          (analyticAt_inv ht0.ne')
      have hev_tsum : (fun y : ℝ ↦ ∑' j : ℕ, seriesCoeff v j * y ^ (-(j : ℤ))) =ᶠ[𝓝 t]
          fun y : ℝ ↦ Real.log (1 + tailPolyReal v y⁻¹) := by
        filter_upwards [isOpen_Ioo.mem_nhds ⟨hR₀_lt_t, ht_lt_R₁⟩] with y hy
        exact (hsum_y y hy).tsum_eq
      exact (han_log.contDiffAt (n := (m + 1 : ℕ))).congr_of_eventuallyEq hev_tsum
  rw [higherRatio_def, hsub_m, hiter_add, mul_add, ← tsum_mul_left]
  have hfirst :
      -((-t) ^ (m + 1) / (m.factorial : ℝ)) *
        ((-1 : ℝ) ^ m * (m.factorial : ℝ) * vecMax vr * t ^ (-(m + 1 : ℤ))) = vecMax vr := by
    have hsign : -((-t) ^ (m + 1) * (-1 : ℝ) ^ m) = t ^ (m + 1) := by
      rw [neg_pow, pow_succ (-1 : ℝ) m]
      have hsq : (-1 : ℝ) ^ m * (-1 : ℝ) ^ m = 1 := by
        rw [← pow_add, ← two_mul, pow_mul]
        norm_num
      calc -((-1 : ℝ) ^ m * -1 * t ^ (m + 1) * (-1 : ℝ) ^ m)
          = ((-1 : ℝ) ^ m * (-1 : ℝ) ^ m) * t ^ (m + 1) := by ring
        _ = t ^ (m + 1) := by rw [hsq, one_mul]
    have hpow : t ^ (m + 1) * t ^ (-(m + 1 : ℤ)) = 1 := by
      rw [← zpow_natCast, ← zpow_add₀ ht0.ne', Nat.cast_add, Nat.cast_one,
        add_neg_cancel, zpow_zero]
    have hfac : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
    calc -((-t) ^ (m + 1) / (m.factorial : ℝ)) *
          ((-1 : ℝ) ^ m * (m.factorial : ℝ) * vecMax vr * t ^ (-(m + 1 : ℤ)))
        = (-((-t) ^ (m + 1) * (-1 : ℝ) ^ m) * t ^ (-(m + 1 : ℤ))) *
            ((m.factorial : ℝ) / (m.factorial : ℝ)) * vecMax vr := by ring
      _ = vecMax vr := by rw [hsign, hpow, div_self hfac, one_mul, one_mul]
  rw [hfirst, sub_eq_add_neg, ← tsum_neg]
  congr 1
  refine tsum_congr fun j ↦ ?_
  exact hterm_scale j

/-- Asymptotic series expansion of `ratioApprox vr t` for large `t`
(Proposition 2.4, eq. (8)). -/
theorem tsum_ratioApprox (v : Fin n → ℤ) :
    let vr : Fin n → ℝ := fun i ↦ (v i : ℝ)
    ∃ R > 1, ∀ t > R,
      Summable (fun j : ℕ ↦ (j : ℝ) * seriesCoeff v j * t ^ (-(j : ℝ))) ∧
      ratioApprox vr t =
        vecMax vr - ∑' j : ℕ, (j : ℝ) * seriesCoeff v j * t ^ (-(j : ℝ)) := by
  intro vr
  obtain ⟨R, hR1, hR⟩ := tsum_higherRatio v (k := 1) le_rfl
  refine ⟨R, hR1, fun t ht ↦ ?_⟩
  obtain ⟨hsumm, heq⟩ := hR t ht
  have ht0 : 0 < t := zero_lt_one.trans (hR1.trans ht)
  simp only [Nat.sub_self, Nat.choose_zero_right, Nat.cast_one, mul_one] at hsumm heq
  rw [higherRatio_one vr ht0] at heq
  exact ⟨hsumm, heq⟩

end PropExpansions

end Papers.arxiv_2306_11506
