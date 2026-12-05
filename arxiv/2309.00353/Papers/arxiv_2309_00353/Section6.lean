module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mumtaz Hussain, Bixuan Li, Nikita Shulga,
   "Metrical properties of the product of partial quotients with geometric mean in continued
   fractions", arXiv:2309.00353, https://arxiv.org/abs/2309.00353. Original paper copyright (c)
   2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Algebra.ContinuedFractions.BandDimension
public import PaperLib.Algebra.ContinuedFractions.LuczakDimension
public import Papers.arxiv_2309_00353.LowerBoundFrostman

import PaperLib.Dynamics.IntervalMap.AffineCantorSet
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Papers.arxiv_2309_00353.PressureThreshold

/-!
# Full Dichotomy for `geomMeanSet`, Linear-Gap Monotonicity, and Concrete Witnesses

Formalization of Section 6 (Theorem 1.3) and Remark 1.5 of `arXiv:2309.00353` under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Growth-rate threshold extraction**: eventual lower bounds and frequent upper bounds from
   `logB d ψ` and `logb d ψ` (`eventually_pow_lt_of_lt_logB`, `frequently_lt_pow_of_logB_lt`,
   `eventually_exp_pow_lt_of_lt_logb`, `frequently_le_exp_pow_of_logb_lt`).
2. **Finite exponential regime (`1 ≤ B < ∞`)**: `dimH_geomMeanSet_of_logB_eq` proving
   `dimH (geomMeanSet d t ψ) = ENNReal.ofReal (critDim (Ici 1) B)` via `dimH_constBaseSet_le`,
   `le_dimH_constBaseSet_cofinal`, and continuity of `critDim (Ici 1)` on `[1, ∞)`.
3. **Super-exponential regime (`B = ∞`)**: `dimH_geomMeanSet_le_of_le_logb`,
   `le_dimH_geomMeanSet_of_logb_le`, `dimH_geomMeanSet_of_logb_gt_one`,
   `dimH_geomMeanSet_of_logb_le_zero`, and `dimH_geomMeanSet_of_logb_top` via comparison with the
   Łuczak sets `superExpSingleSet` and `allSuperExpSingleSet` and `tendsto_critDim_atTop`.
4. **Remark 1.5 (offset independence and linear-gap monotonicity)**:
   `dimH_constBaseSet_indep_offset`, `critDim_rpow_inv_strictMono_gap`, and
   `superExpDim_rpow_inv_strictMono_gap`.
5. **Concrete witnesses**: explicit positive functions `ψ` realizing all five regimes (`B = 1`,
   `1 < B < ∞`, `B = ∞` with `b = 1`, `1 < b < ∞`, and `b = ∞`).
-/

public section

namespace Papers.arxiv_2309_00353

open Filter GenContFract MeasureTheory Set
open scoped ENNReal Topology

/-! ### Growth-Rate Threshold Extraction -/

/-- If `log B₁ < logB d ψ` with `1 ≤ d`, `0 < B₁`, and `ψ` eventually positive, then
`B₁ ^ (d * n) < ψ n` eventually as `n → ∞`. -/
theorem eventually_pow_lt_of_lt_logB {d : ℕ} (hd : 1 ≤ d) {ψ : ℕ → ℝ}
    (hψ : ∀ᶠ n in atTop, 0 < ψ n) {B₁ : ℝ} (hB₁ : 0 < B₁)
    (hlt : (Real.log B₁ : EReal) < logB d ψ) :
    ∀ᶠ n in atTop, B₁ ^ (d * n) < ψ n := by
  rw [logB_def] at hlt
  have hev := Filter.eventually_lt_of_lt_liminf hlt
  filter_upwards [hev, eventually_ge_atTop 1, hψ] with n hn hn1 hψn
  have hdn_pos : (0 : ℝ) < (d : ℝ) * (n : ℝ) := by positivity
  have hlog : Real.log B₁ < Real.log (ψ n) / ((d : ℝ) * (n : ℝ)) := EReal.coe_lt_coe_iff.mp hn
  have hlog' : Real.log (B₁ ^ (d * n)) < Real.log (ψ n) := by
    rw [Real.log_pow, Nat.cast_mul]
    exact (lt_div_iff₀ hdn_pos).mp hlog |>.trans_eq' (by ring)
  exact (Real.log_lt_log_iff (pow_pos hB₁ _) hψn).mp hlog'

/-- If `logB d ψ < log B₂` with `1 ≤ d`, `0 < B₂`, and `ψ` eventually positive, then
`ψ n < B₂ ^ (d * n)` for infinitely many `n`. -/
theorem frequently_lt_pow_of_logB_lt {d : ℕ} (hd : 1 ≤ d) {ψ : ℕ → ℝ}
    (hψ : ∀ᶠ n in atTop, 0 < ψ n) {B₂ : ℝ} (hB₂ : 0 < B₂)
    (hlt : logB d ψ < (Real.log B₂ : EReal)) :
    ∃ᶠ n in atTop, ψ n < B₂ ^ (d * n) := by
  rw [logB_def] at hlt
  have hfreq := Filter.frequently_lt_of_liminf_lt (by isBoundedDefault) hlt
  refine (hfreq.and_eventually ((eventually_ge_atTop 1).and hψ)).mono fun n ⟨hn, hn1, hψn⟩ ↦ ?_
  have hdn_pos : (0 : ℝ) < (d : ℝ) * (n : ℝ) := by positivity
  have hlog : Real.log (ψ n) / ((d : ℝ) * (n : ℝ)) < Real.log B₂ := EReal.coe_lt_coe_iff.mp hn
  have hlog' : Real.log (ψ n) < Real.log (B₂ ^ (d * n)) := by
    rw [Real.log_pow, Nat.cast_mul]
    exact (div_lt_iff₀ hdn_pos).mp hlog |>.trans_eq (by ring)
  exact (Real.log_lt_log_iff hψn (pow_pos hB₂ _)).mp hlog'

/-- If `log b₁ < logb d ψ` with `1 ≤ d` and `0 < b₁`, then `Real.exp (b₁ ^ (d * n ^ 2)) < ψ n`
eventually as `n → ∞`. -/
theorem eventually_exp_pow_lt_of_lt_logb {d : ℕ} (hd : 1 ≤ d) {ψ : ℕ → ℝ} {b₁ : ℝ} (hb₁ : 0 < b₁)
    (hlt : (Real.log b₁ : EReal) < logb d ψ) :
    ∀ᶠ n in atTop, Real.exp (b₁ ^ (d * n ^ 2)) < ψ n := by
  rw [logb_def] at hlt
  have hev := Filter.eventually_lt_of_lt_liminf hlt
  filter_upwards [hev, eventually_ge_atTop 1] with n hn hn1
  split_ifs at hn with h1lt
  · have hdn2_pos : (0 : ℝ) < (d : ℝ) * (n : ℝ) ^ 2 := by positivity
    have hlog_pos : 0 < Real.log (ψ n) := Real.log_pos h1lt
    have hlog : Real.log b₁ < Real.log (Real.log (ψ n)) / ((d : ℝ) * (n : ℝ) ^ 2) :=
      EReal.coe_lt_coe_iff.mp hn
    have hlog' : Real.log (b₁ ^ (d * n ^ 2)) < Real.log (Real.log (ψ n)) := by
      rw [Real.log_pow, Nat.cast_mul, Nat.cast_pow]
      exact (lt_div_iff₀ hdn2_pos).mp hlog |>.trans_eq' (by ring)
    have hmid : b₁ ^ (d * n ^ 2) < Real.log (ψ n) :=
      (Real.log_lt_log_iff (pow_pos hb₁ _) hlog_pos).mp hlog'
    calc Real.exp (b₁ ^ (d * n ^ 2)) < Real.exp (Real.log (ψ n)) := Real.exp_lt_exp.mpr hmid
      _ = ψ n := Real.exp_log (zero_lt_one.trans h1lt)
  · exact absurd hn not_lt_bot

/-- If `logb d ψ < log b₂` with `1 ≤ d` and `0 < b₂`, then `ψ n ≤ Real.exp (b₂ ^ (d * n ^ 2))`
for infinitely many `n`. -/
theorem frequently_le_exp_pow_of_logb_lt {d : ℕ} (hd : 1 ≤ d) {ψ : ℕ → ℝ} {b₂ : ℝ} (hb₂ : 0 < b₂)
    (hlt : logb d ψ < (Real.log b₂ : EReal)) :
    ∃ᶠ n in atTop, ψ n ≤ Real.exp (b₂ ^ (d * n ^ 2)) := by
  rw [logb_def] at hlt
  have hfreq := Filter.frequently_lt_of_liminf_lt (by isBoundedDefault) hlt
  refine (hfreq.and_eventually (eventually_ge_atTop 1)).mono fun n ⟨hn, hn1⟩ ↦ ?_
  split_ifs at hn with h1lt
  · have hdn2_pos : (0 : ℝ) < (d : ℝ) * (n : ℝ) ^ 2 := by positivity
    have hlog_pos : 0 < Real.log (ψ n) := Real.log_pos h1lt
    have hlog : Real.log (Real.log (ψ n)) / ((d : ℝ) * (n : ℝ) ^ 2) < Real.log b₂ :=
      EReal.coe_lt_coe_iff.mp hn
    have hlog' : Real.log (Real.log (ψ n)) < Real.log (b₂ ^ (d * n ^ 2)) := by
      rw [Real.log_pow, Nat.cast_mul, Nat.cast_pow]
      exact (div_lt_iff₀ hdn2_pos).mp hlog |>.trans_eq (by ring)
    have hmid : Real.log (ψ n) < b₂ ^ (d * n ^ 2) :=
      (Real.log_lt_log_iff hlog_pos (pow_pos hb₂ _)).mp hlog'
    have hexp : ψ n < Real.exp (b₂ ^ (d * n ^ 2)) := by
      rw [← Real.exp_log (zero_lt_one.trans h1lt)]
      exact Real.exp_lt_exp.mpr hmid
    exact hexp.le
  · push Not at h1lt
    exact h1lt.trans (Real.one_le_exp (pow_nonneg hb₂.le _))

/-! ### Finite Exponential Regime (`1 ≤ B < ∞`) -/

/-- For every `1 ≤ d`, `t : ℕ`, eventually positive `ψ`, and finite `1 ≤ B` with
`logB d ψ = Real.log B`, the Hausdorff dimension of `geomMeanSet d t ψ` equals
`critDim (Ici 1) B`. -/
theorem dimH_geomMeanSet_of_logB_eq {d : ℕ} (hd : 1 ≤ d) (t : ℕ) {ψ : ℕ → ℝ}
    (hψ : ∀ᶠ n in atTop, 0 < ψ n) {B : ℝ} (hB : 1 ≤ B)
    (hlogB : logB d ψ = (Real.log B : EReal)) :
    dimH (geomMeanSet d t ψ) = ENNReal.ofReal (critDim (Ici 1) B) := by
  have hBpos : 0 < B := zero_lt_one.trans_le hB
  refine le_antisymm ?_ ?_
  · rcases eq_or_lt_of_le hB with rfl | hB1
    · rw [critDim_Ici_one_one, ENNReal.ofReal_one]
      exact Dynamics.dimH_le_one _
    · have htend : Tendsto (fun B₁ : ℝ ↦ ENNReal.ofReal (critDim (Ici 1) B₁))
          (𝓝[<] B) (𝓝 (ENNReal.ofReal (critDim (Ici 1) B))) := by
        have hcont : ContinuousWithinAt (critDim (Ici 1)) (Iio B) B :=
          (continuousOn_critDim_Ici_one B hB).mono_of_mem_nhdsWithin
            (mem_nhdsWithin_of_mem_nhds (Ici_mem_nhds hB1))
        exact (ENNReal.continuous_ofReal.tendsto _).comp hcont.tendsto
      have hev : ∀ᶠ B₁ in 𝓝[<] B,
          dimH (geomMeanSet d t ψ) ≤ ENNReal.ofReal (critDim (Ici 1) B₁) := by
        filter_upwards [Ioo_mem_nhdsLT hB1] with B₁ ⟨h1B₁, hB₁B⟩
        have hlt : (Real.log B₁ : EReal) < logB d ψ := by
          rw [hlogB]
          exact EReal.coe_lt_coe_iff.mpr (Real.log_lt_log (zero_lt_one.trans h1B₁) hB₁B)
        have hsub : geomMeanSet d t ψ ⊆ constBaseSet d t B₁ :=
          geomMeanSet_subset_constBaseSet_of_eventually_gt (zero_lt_one.trans h1B₁).le
            (eventually_pow_lt_of_lt_logB hd hψ (zero_lt_one.trans h1B₁) hlt)
        exact (dimH_mono hsub).trans (dimH_constBaseSet_le hd t h1B₁.le)
      exact ge_of_tendsto htend hev
  · have htend : Tendsto (fun B₂ : ℝ ↦ ENNReal.ofReal (critDim (Ici 1) B₂))
        (𝓝[>] B) (𝓝 (ENNReal.ofReal (critDim (Ici 1) B))) := by
      have hcont : ContinuousWithinAt (critDim (Ici 1)) (Ioi B) B :=
        (continuousOn_critDim_Ici_one B hB).mono fun x hx ↦ hB.trans hx.le
      exact (ENNReal.continuous_ofReal.tendsto _).comp hcont.tendsto
    have hev : ∀ᶠ B₂ in 𝓝[>] B,
        ENNReal.ofReal (critDim (Ici 1) B₂) ≤ dimH (geomMeanSet d t ψ) := by
      filter_upwards [self_mem_nhdsWithin] with B₂ (hBB₂ : B < B₂)
      have h1B₂ : 1 < B₂ := lt_of_le_of_lt hB hBB₂
      have hB₂pos : 0 < B₂ := zero_lt_one.trans h1B₂
      have hlt : logB d ψ < (Real.log B₂ : EReal) := by
        rw [hlogB]
        exact EReal.coe_lt_coe_iff.mpr (Real.log_lt_log hBpos hBB₂)
      let S : Set ℕ := {n : ℕ | ψ n < B₂ ^ (d * n)}
      have hS : ∃ᶠ n in atTop, n ∈ S := frequently_lt_pow_of_logB_lt hd hψ hB₂pos hlt
      have hsub : {x ∈ Ico (0 : ℝ) 1 |
          ∃ᶠ n in atTop, n ∈ S ∧
            B₂ ^ (d * n ^ 2) ≤ ∏ i ∈ Finset.Icc 1 n, (cfDigit x (i * linearGap d t n) : ℝ)} ⊆
          geomMeanSet d t ψ := by
        intro x ⟨hx01, hfreq⟩
        rw [mem_geomMeanSet_iff_pow (hψ.mono fun _ h ↦ h.le)]
        refine ⟨hx01, (hfreq.and_eventually hψ).mono fun n ⟨⟨hnS, hprod⟩, hψn⟩ ↦ ?_⟩
        calc ψ n ^ n ≤ (B₂ ^ (d * n)) ^ n := pow_le_pow_left₀ hψn.le hnS.le n
          _ = B₂ ^ (d * n ^ 2) := by rw [← pow_mul]; congr 1; ring
          _ ≤ ∏ i ∈ Finset.Icc 1 n, (cfDigit x (i * linearGap d t n) : ℝ) := hprod
      exact (le_dimH_constBaseSet_cofinal hd t h1B₂ hS).trans (dimH_mono hsub)
    exact le_of_tendsto htend hev

/-! ### Super-Exponential Regime (`B = ∞`) -/

private lemma geomMeanSet_subset_superExpSingleSet {d : ℕ} (hd : 1 ≤ d) (t : ℕ) {ψ : ℕ → ℝ}
    {b₁ b₂ : ℝ} (hb₂ : 1 < b₂) (hb₂₁ : b₂ < b₁)
    (hlt : (Real.log b₁ : EReal) < logb d ψ) :
    geomMeanSet d t ψ ⊆ superExpSingleSet b₂ (Real.exp 1) := by
  have hb₁ : 1 < b₁ := hb₂.trans hb₂₁
  have hev_ψ := eventually_exp_pow_lt_of_lt_logb hd (zero_lt_one.trans hb₁) hlt
  have hψ_nonneg : ∀ᶠ n in atTop, 0 ≤ ψ n :=
    hev_ψ.mono fun _ h ↦ (Real.exp_pos _).le.trans h.le
  have hratio : 1 < b₁ / b₂ := (one_lt_div (zero_lt_one.trans hb₂)).mpr hb₂₁
  have hlog_ratio : 0 < Real.log (b₁ / b₂) := Real.log_pos hratio
  have hev_exp : ∀ᶠ n : ℕ in atTop, b₂ ^ (n * linearGap d t n) ≤ b₁ ^ (d * n ^ 2) := by
    obtain ⟨N, hN⟩ := exists_nat_gt ((t : ℝ) * Real.log b₂ / ((d : ℝ) * Real.log (b₁ / b₂)))
    filter_upwards [eventually_ge_atTop (max N 1)] with n hn
    have hNle : (N : ℝ) ≤ n := by exact_mod_cast le_trans (le_max_left _ _) hn
    have hn1 : 1 ≤ n := le_trans (le_max_right _ _) hn
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
    have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
    have hlt_n : (t : ℝ) * Real.log b₂ / ((d : ℝ) * Real.log (b₁ / b₂)) < n := hN.trans_le hNle
    have hlin : (t : ℝ) * Real.log b₂ ≤ (d : ℝ) * (n : ℝ) * Real.log (b₁ / b₂) := by
      have h1 := (div_lt_iff₀ (mul_pos hd_pos hlog_ratio)).mp hlt_n
      linarith
    have hquad : ((t * n : ℕ) : ℝ) * Real.log b₂ ≤
        ((d * n ^ 2 : ℕ) : ℝ) * Real.log (b₁ / b₂) := by
      push_cast
      have hmul := mul_le_mul_of_nonneg_right hlin hn_pos.le
      linarith
    have hpow_ratio : b₂ ^ (t * n) ≤ (b₁ / b₂) ^ (d * n ^ 2) := by
      rw [← Real.log_le_log_iff (pow_pos (zero_lt_one.trans hb₂) _)
        (pow_pos (zero_lt_one.trans hratio) _), Real.log_pow, Real.log_pow]
      exact hquad
    have hmul_b₂ : b₂ ^ (d * n ^ 2) * b₂ ^ (t * n) ≤ b₁ ^ (d * n ^ 2) := by
      have h1 := mul_le_mul_of_nonneg_left hpow_ratio
        (pow_nonneg (zero_lt_one.trans hb₂).le (d * n ^ 2))
      refine h1.trans_eq ?_
      rw [← mul_pow, mul_div_cancel₀ _ (zero_lt_one.trans hb₂).ne']
    have hexp_eq : n * linearGap d t n = d * n ^ 2 + t * n := by
      rw [linearGap_apply]; ring
    rw [hexp_eq, pow_add]
    exact hmul_b₂
  intro x hx
  rw [mem_geomMeanSet_iff_pow hψ_nonneg] at hx
  rw [mem_superExpSingleSet_iff]
  refine ⟨hx.1, Filter.frequently_atTop.mpr fun K ↦ ?_⟩
  have hfreq := hx.2.and_eventually
    ((hev_ψ.and hev_exp).and (eventually_ge_atTop (max K 1)))
  obtain ⟨n, hprod, ⟨hψn, hexp_n⟩, hnK⟩ := hfreq.exists
  have hKn : K ≤ n := le_trans (le_max_left _ _) hnK
  have hn1 : 1 ≤ n := le_trans (le_max_right _ _) hnK
  have hpow_le : Real.exp (b₁ ^ (d * n ^ 2)) ^ n ≤
      ∏ i ∈ Finset.Icc 1 n, (cfDigit x (i * linearGap d t n) : ℝ) :=
    (pow_le_pow_left₀ (Real.exp_pos _).le hψn.le n).trans hprod
  have hex_i : ∃ i ∈ Finset.Icc 1 n,
      Real.exp (b₁ ^ (d * n ^ 2)) ≤ (cfDigit x (i * linearGap d t n) : ℝ) := by
    by_contra hall
    push Not at hall
    have h1mem : 1 ∈ Finset.Icc 1 n := Finset.mem_Icc.mpr ⟨le_rfl, hn1⟩
    have hlt_prod : ∏ i ∈ Finset.Icc 1 n, (cfDigit x (i * linearGap d t n) : ℝ) <
        ∏ _i ∈ Finset.Icc 1 n, Real.exp (b₁ ^ (d * n ^ 2)) := by
      rw [← Finset.mul_prod_erase _ _ h1mem, ← Finset.mul_prod_erase _ _ h1mem]
      have hrest : ∏ i ∈ (Finset.Icc 1 n).erase 1, (cfDigit x (i * linearGap d t n) : ℝ) ≤
          ∏ _i ∈ (Finset.Icc 1 n).erase 1, Real.exp (b₁ ^ (d * n ^ 2)) :=
        Finset.prod_le_prod₀ (fun _ _ ↦ Nat.cast_nonneg _)
          fun i hi ↦ (hall i (Finset.mem_of_mem_erase hi)).le
      have hP_pos : 0 < ∏ _i ∈ (Finset.Icc 1 n).erase 1, Real.exp (b₁ ^ (d * n ^ 2)) :=
        Finset.prod_pos fun _ _ ↦ Real.exp_pos _
      calc (cfDigit x (1 * linearGap d t n) : ℝ) *
            ∏ i ∈ (Finset.Icc 1 n).erase 1, (cfDigit x (i * linearGap d t n) : ℝ)
          ≤ (cfDigit x (1 * linearGap d t n) : ℝ) *
            ∏ _i ∈ (Finset.Icc 1 n).erase 1, Real.exp (b₁ ^ (d * n ^ 2)) :=
              mul_le_mul_of_nonneg_left hrest (Nat.cast_nonneg _)
        _ < Real.exp (b₁ ^ (d * n ^ 2)) *
            ∏ _i ∈ (Finset.Icc 1 n).erase 1, Real.exp (b₁ ^ (d * n ^ 2)) :=
              mul_lt_mul_of_pos_right (hall 1 h1mem) hP_pos
    rw [Finset.prod_const, Nat.card_Icc, Nat.add_sub_cancel] at hlt_prod
    exact not_lt_of_ge hpow_le hlt_prod
  obtain ⟨i, hi, hdig⟩ := hex_i
  obtain ⟨hi1, hin⟩ := Finset.mem_Icc.mp hi
  refine ⟨i * linearGap d t n, ?_, ?_⟩
  · have hfn_ge : n ≤ linearGap d t n := by
      rw [linearGap_apply]
      exact (Nat.le_mul_of_pos_left n hd).trans (Nat.le_add_right _ _)
    exact hKn.trans (hfn_ge.trans (Nat.le_mul_of_pos_left _ hi1))
  · rw [Real.exp_one_rpow]
    have hm_le : i * linearGap d t n ≤ n * linearGap d t n :=
      Nat.mul_le_mul_right _ hin
    have hb₂_le : b₂ ^ (i * linearGap d t n) ≤ b₁ ^ (d * n ^ 2) :=
      (pow_le_pow_right₀ hb₂.le hm_le).trans hexp_n
    exact (Real.exp_le_exp.mpr hb₂_le).trans hdig

/-- Upper bound in the super-exponential regime: if `log b ≤ logb d ψ` with `1 ≤ d` and `1 < b`,
then `dimH (geomMeanSet d t ψ) ≤ ENNReal.ofReal (1 / (1 + b))`. -/
theorem dimH_geomMeanSet_le_of_le_logb {d : ℕ} (hd : 1 ≤ d) (t : ℕ) {ψ : ℕ → ℝ} {b : ℝ}
    (hb : 1 < b) (hlogb : (Real.log b : EReal) ≤ logb d ψ) :
    dimH (geomMeanSet d t ψ) ≤ ENNReal.ofReal (1 / (1 + b)) := by
  have htend : Tendsto (fun b₂ : ℝ ↦ ENNReal.ofReal (1 / (1 + b₂)))
      (𝓝[<] b) (𝓝 (ENNReal.ofReal (1 / (1 + b)))) := by
    have hcont : ContinuousAt (fun x : ℝ ↦ ENNReal.ofReal (1 / (1 + x))) b :=
      ENNReal.continuous_ofReal.continuousAt.comp
        (continuousAt_const.div (continuousAt_const.add continuousAt_id) (by linarith))
    exact hcont.tendsto.mono_left nhdsWithin_le_nhds
  have hev : ∀ᶠ b₂ in 𝓝[<] b,
      dimH (geomMeanSet d t ψ) ≤ ENNReal.ofReal (1 / (1 + b₂)) := by
    filter_upwards [Ioo_mem_nhdsLT hb] with b₂ ⟨h1b₂, hb₂b⟩
    let b₁ : ℝ := (b₂ + b) / 2
    have hb₂₁ : b₂ < b₁ := by dsimp [b₁]; linarith
    have hb₁b : b₁ < b := by dsimp [b₁]; linarith
    have hlt : (Real.log b₁ : EReal) < logb d ψ :=
      lt_of_lt_of_le (EReal.coe_lt_coe_iff.mpr
        (Real.log_lt_log (zero_lt_one.trans (h1b₂.trans hb₂₁)) hb₁b)) hlogb
    have hsub := geomMeanSet_subset_superExpSingleSet hd t h1b₂ hb₂₁ hlt
    have hdim := dimH_superExpSingleSet h1b₂ (Real.one_lt_exp_iff.mpr one_pos)
    rw [add_comm b₂ 1] at hdim
    exact (dimH_mono hsub).trans hdim.le
  exact ge_of_tendsto htend hev

private lemma allSuperExpSingleSet_subset_geomMeanSet {d : ℕ} (hd : 1 ≤ d) (t : ℕ) {ψ : ℕ → ℝ}
    (hψ : ∀ᶠ n in atTop, 0 < ψ n) {b₁ b₂ : ℝ} (hb₁ : 1 < b₁) (hb₁₂ : b₁ < b₂)
    (hlt : logb d ψ < (Real.log b₁ : EReal)) :
    allSuperExpSingleSet b₂ (Real.exp 1) ⊆ geomMeanSet d t ψ := by
  have hb₂ : 1 < b₂ := hb₁.trans hb₁₂
  have hfreq_ψ := frequently_le_exp_pow_of_logb_lt hd (zero_lt_one.trans hb₁) hlt
  set c : ℝ := b₂ / b₁ - 1
  have hc_pos : 0 < c := sub_pos.mpr ((one_lt_div (zero_lt_one.trans hb₁)).mpr hb₁₂)
  have hev_dom : ∀ᶠ n : ℕ in atTop,
      (n : ℝ) * b₁ ^ (d * n ^ 2) ≤ b₂ ^ (n * linearGap d t n) := by
    obtain ⟨N, hN⟩ := exists_nat_gt (1 / c)
    filter_upwards [eventually_ge_atTop (max N 1)] with n hn
    have hNle : (N : ℝ) ≤ n := by exact_mod_cast le_trans (le_max_left _ _) hn
    have hn1 : 1 ≤ n := le_trans (le_max_right _ _) hn
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
    have hd_ge1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
    have h1_le_cn : 1 ≤ c * n := by
      have h1 : 1 / c < n := hN.trans_le hNle
      have h2 := (div_lt_iff₀ hc_pos).mp h1
      linarith
    have hbern : 1 + ((d * n ^ 2 : ℕ) : ℝ) * c ≤ (1 + c) ^ (d * n ^ 2) := by
      have h := one_add_mul_le_pow (by linarith : (-2 : ℝ) ≤ c) (d * n ^ 2)
      linarith
    have h1c : 1 + c = b₂ / b₁ := by dsimp [c]; ring
    rw [h1c] at hbern
    have hn_le_ratio : (n : ℝ) ≤ (b₂ / b₁) ^ (d * n ^ 2) := by
      have hstep1 : (n : ℝ) ≤ (n : ℝ) * (c * (n : ℝ)) :=
        le_mul_of_one_le_right hn_pos.le h1_le_cn
      have hstep2 : (n : ℝ) * (c * (n : ℝ)) ≤ (d : ℝ) * (n : ℝ) ^ 2 * c := by
        have hsq : 0 ≤ (n : ℝ) ^ 2 * c := by positivity
        nlinarith [hd_ge1, hsq]
      push_cast at hbern
      linarith
    have hmul := mul_le_mul_of_nonneg_right hn_le_ratio
      (pow_nonneg (zero_lt_one.trans hb₁).le (d * n ^ 2))
    have hcancel : (b₂ / b₁) ^ (d * n ^ 2) * b₁ ^ (d * n ^ 2) = b₂ ^ (d * n ^ 2) := by
      rw [← mul_pow, div_mul_cancel₀ _ (zero_lt_one.trans hb₁).ne']
    rw [hcancel] at hmul
    have hexp_le : d * n ^ 2 ≤ n * linearGap d t n := by
      rw [linearGap_apply]; nlinarith
    exact hmul.trans (pow_le_pow_right₀ hb₂.le hexp_le)
  intro x hx
  rw [mem_allSuperExpSingleSet_iff] at hx
  rw [mem_geomMeanSet_iff_pow (hψ.mono fun _ h ↦ h.le)]
  refine ⟨hx.1, (hfreq_ψ.and_eventually ((hψ.and hev_dom).and (eventually_ge_atTop 1))).mono
    fun n ⟨hψn_le, ⟨hψn_pos, hdom⟩, hn1⟩ ↦ ?_⟩
  have hfac_ge1 : ∀ i ∈ Finset.Icc 1 n, (1 : ℝ) ≤ (cfDigit x (i * linearGap d t n) : ℝ) := by
    intro i hi
    have hm1 : 1 ≤ i * linearGap d t n :=
      Nat.mul_pos (Finset.mem_Icc.mp hi).1 (one_le_linearGap hd t hn1)
    have hdig := hx.2 _ hm1
    rw [Real.exp_one_rpow] at hdig
    exact (Real.one_le_exp (pow_nonneg (zero_lt_one.trans hb₂).le _)).trans hdig
  have hlast : Real.exp (b₂ ^ (n * linearGap d t n)) ≤
      (cfDigit x (n * linearGap d t n) : ℝ) := by
    have hdig := hx.2 (n * linearGap d t n) (Nat.mul_pos hn1 (one_le_linearGap hd t hn1))
    rwa [Real.exp_one_rpow] at hdig
  calc ψ n ^ n ≤ Real.exp (b₁ ^ (d * n ^ 2)) ^ n := pow_le_pow_left₀ hψn_pos.le hψn_le n
    _ = Real.exp ((n : ℝ) * b₁ ^ (d * n ^ 2)) := by rw [← Real.exp_nat_mul]
    _ ≤ Real.exp (b₂ ^ (n * linearGap d t n)) := Real.exp_le_exp.mpr hdom
    _ ≤ (cfDigit x (n * linearGap d t n) : ℝ) := hlast
    _ ≤ ∏ i ∈ Finset.Icc 1 n, (cfDigit x (i * linearGap d t n) : ℝ) := by
        rw [← Finset.mul_prod_erase _ _ (Finset.mem_Icc.mpr ⟨hn1, le_rfl⟩)]
        exact le_mul_of_one_le_right (Nat.cast_nonneg _)
          (Finset.one_le_prod₀ fun i hi ↦ hfac_ge1 i (Finset.mem_of_mem_erase hi))

/-- Lower bound in the super-exponential regime: if `logb d ψ ≤ log b` with `1 ≤ d`, eventually
positive `ψ`, and `1 ≤ b`, then `ENNReal.ofReal (1 / (1 + b)) ≤ dimH (geomMeanSet d t ψ)`. -/
theorem le_dimH_geomMeanSet_of_logb_le {d : ℕ} (hd : 1 ≤ d) (t : ℕ) {ψ : ℕ → ℝ}
    (hψ : ∀ᶠ n in atTop, 0 < ψ n) {b : ℝ} (hb : 1 ≤ b)
    (hlogb : logb d ψ ≤ (Real.log b : EReal)) :
    ENNReal.ofReal (1 / (1 + b)) ≤ dimH (geomMeanSet d t ψ) := by
  have htend : Tendsto (fun b₂ : ℝ ↦ ENNReal.ofReal (1 / (1 + b₂)))
      (𝓝[>] b) (𝓝 (ENNReal.ofReal (1 / (1 + b)))) := by
    have hcont : ContinuousAt (fun x : ℝ ↦ ENNReal.ofReal (1 / (1 + x))) b :=
      ENNReal.continuous_ofReal.continuousAt.comp
        (continuousAt_const.div (continuousAt_const.add continuousAt_id) (by linarith))
    exact hcont.tendsto.mono_left nhdsWithin_le_nhds
  have hev : ∀ᶠ b₂ in 𝓝[>] b,
      ENNReal.ofReal (1 / (1 + b₂)) ≤ dimH (geomMeanSet d t ψ) := by
    filter_upwards [self_mem_nhdsWithin] with b₂ (hbb₂ : b < b₂)
    let b₁ : ℝ := (b + b₂) / 2
    have h1b₁ : 1 < b₁ := by dsimp [b₁]; linarith
    have hbb₁ : b < b₁ := by dsimp [b₁]; linarith
    have hb₁₂ : b₁ < b₂ := by dsimp [b₁]; linarith
    have h1b₂ : 1 < b₂ := h1b₁.trans hb₁₂
    have hlt : logb d ψ < (Real.log b₁ : EReal) :=
      lt_of_le_of_lt hlogb (EReal.coe_lt_coe_iff.mpr
        (Real.log_lt_log (zero_lt_one.trans_le hb) hbb₁))
    have hsub := allSuperExpSingleSet_subset_geomMeanSet hd t hψ h1b₁ hb₁₂ hlt
    have hdim := dimH_allSuperExpSingleSet h1b₂ (Real.one_lt_exp_iff.mpr one_pos)
    rw [add_comm b₂ 1] at hdim
    exact hdim.symm.le.trans (dimH_mono hsub)
  exact le_of_tendsto htend hev

/-- Exact Hausdorff dimension in the intermediate super-exponential regime `1 < b < ∞`: if
`logb d ψ = Real.log b`, then `dimH (geomMeanSet d t ψ) = ENNReal.ofReal (1 / (1 + b))`. -/
theorem dimH_geomMeanSet_of_logb_gt_one {d : ℕ} (hd : 1 ≤ d) (t : ℕ) {ψ : ℕ → ℝ}
    (hψ : ∀ᶠ n in atTop, 0 < ψ n) {b : ℝ} (hb : 1 < b)
    (hlogb : logb d ψ = (Real.log b : EReal)) :
    dimH (geomMeanSet d t ψ) = ENNReal.ofReal (1 / (1 + b)) :=
  le_antisymm
    (dimH_geomMeanSet_le_of_le_logb hd t hb hlogb.ge)
    (le_dimH_geomMeanSet_of_logb_le hd t hψ hb.le hlogb.le)

/-- Exact Hausdorff dimension in the boundary super-exponential regime `B = ∞`, `b ≤ 1`
(`logB d ψ = ⊤` and `logb d ψ ≤ 0`): `dimH (geomMeanSet d t ψ) = ENNReal.ofReal (1 / 2)`. -/
theorem dimH_geomMeanSet_of_logb_le_zero {d : ℕ} (hd : 1 ≤ d) (t : ℕ) {ψ : ℕ → ℝ}
    (hψ : ∀ᶠ n in atTop, 0 < ψ n) (hlogB : logB d ψ = ⊤) (hlogb : logb d ψ ≤ 0) :
    dimH (geomMeanSet d t ψ) = ENNReal.ofReal (1 / 2) := by
  refine le_antisymm ?_ ?_
  · have htend : Tendsto (fun B₁ : ℝ ↦ ENNReal.ofReal (critDim (Ici 1) B₁))
        atTop (𝓝 (ENNReal.ofReal (1 / 2))) :=
      (ENNReal.continuous_ofReal.tendsto _).comp tendsto_critDim_atTop
    have hev : ∀ᶠ B₁ : ℝ in atTop,
        dimH (geomMeanSet d t ψ) ≤ ENNReal.ofReal (critDim (Ici 1) B₁) := by
      filter_upwards [eventually_gt_atTop (1 : ℝ)] with B₁ h1B₁
      have hlt : (Real.log B₁ : EReal) < logB d ψ := by rw [hlogB]; exact EReal.coe_lt_top _
      have hsub : geomMeanSet d t ψ ⊆ constBaseSet d t B₁ :=
        geomMeanSet_subset_constBaseSet_of_eventually_gt (zero_lt_one.trans h1B₁).le
          (eventually_pow_lt_of_lt_logB hd hψ (zero_lt_one.trans h1B₁) hlt)
      exact (dimH_mono hsub).trans (dimH_constBaseSet_le hd t h1B₁.le)
    exact ge_of_tendsto htend hev
  · have hlog1 : logb d ψ ≤ (Real.log 1 : EReal) := by simpa [Real.log_one] using hlogb
    have hlow := le_dimH_geomMeanSet_of_logb_le hd t hψ le_rfl hlog1
    simpa [one_add_one_eq_two] using hlow

/-- Exact Hausdorff dimension in the ultra-fast regime `b = ∞` (`logb d ψ = ⊤`):
`dimH (geomMeanSet d t ψ) = 0`. -/
theorem dimH_geomMeanSet_of_logb_top {d : ℕ} (hd : 1 ≤ d) (t : ℕ) {ψ : ℕ → ℝ}
    (hlogb : logb d ψ = ⊤) :
    dimH (geomMeanSet d t ψ) = 0 := by
  refine nonpos_iff_eq_zero.mp ?_
  have htend_inv : Tendsto (fun b : ℝ ↦ 1 / (1 + b)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_left atTop (1 : ℝ) tendsto_id)
  have htend : Tendsto (fun b : ℝ ↦ ENNReal.ofReal (1 / (1 + b))) atTop (𝓝 0) :=
    ENNReal.ofReal_zero ▸ (ENNReal.continuous_ofReal.tendsto 0).comp htend_inv
  have hev : ∀ᶠ b : ℝ in atTop, dimH (geomMeanSet d t ψ) ≤ ENNReal.ofReal (1 / (1 + b)) := by
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with b hb
    exact dimH_geomMeanSet_le_of_le_logb hd t hb (by rw [hlogb]; exact le_top)
  exact ge_of_tendsto htend hev

/-! ### Offset Independence and Linear-Gap Monotonicity -/

/-- The Hausdorff dimension of `constBaseSet d t B` is independent of the additive offset `t`. -/
theorem dimH_constBaseSet_indep_offset {d : ℕ} (hd : 1 ≤ d) (t₁ t₂ : ℕ) {B : ℝ} (hB : 1 ≤ B) :
    dimH (constBaseSet d t₁ B) = dimH (constBaseSet d t₂ B) := by
  rw [dimH_constBaseSet_eq hd t₁ hB, dimH_constBaseSet_eq hd t₂ hB]

/-- Under the rescaling `B = Btilde ^ (d⁻¹)` (`d * log B = log Btilde`) with `1 < Btilde`, the
critical dimension `critDim (Ici 1) (Btilde ^ (d⁻¹))` strictly increases with `d`. -/
theorem critDim_rpow_inv_strictMono_gap {Btilde : ℝ} (hB : 1 < Btilde) {d₁ d₂ : ℕ}
    (hd₁ : 1 ≤ d₁) (hd : d₁ < d₂) :
    critDim (Ici 1) (Btilde ^ ((d₁ : ℝ)⁻¹)) < critDim (Ici 1) (Btilde ^ ((d₂ : ℝ)⁻¹)) := by
  have hd₁_pos : (0 : ℝ) < d₁ := Nat.cast_pos.mpr hd₁
  have hd₂_pos : (0 : ℝ) < d₂ := Nat.cast_pos.mpr (hd₁.trans hd.le)
  have hinv_lt : ((d₂ : ℝ)⁻¹) < ((d₁ : ℝ)⁻¹) :=
    inv_strictAnti₀ hd₁_pos (by exact_mod_cast hd)
  have hB₂_gt1 : 1 < Btilde ^ ((d₂ : ℝ)⁻¹) := Real.one_lt_rpow hB (inv_pos.mpr hd₂_pos)
  have hB₁_gt1 : 1 < Btilde ^ ((d₁ : ℝ)⁻¹) := Real.one_lt_rpow hB (inv_pos.mpr hd₁_pos)
  have hpow_lt : Btilde ^ ((d₂ : ℝ)⁻¹) < Btilde ^ ((d₁ : ℝ)⁻¹) :=
    Real.rpow_lt_rpow_of_exponent_lt hB hinv_lt
  exact strictAntiOn_critDim hB₂_gt1 hB₁_gt1 hpow_lt

/-- Under the rescaling `b = btilde ^ (d⁻¹)` (`d * log b = log btilde`) with `1 < btilde`, the
super-exponential dimension `1 / (1 + btilde ^ (d⁻¹))` strictly increases with `d`. -/
theorem superExpDim_rpow_inv_strictMono_gap {btilde : ℝ} (hb : 1 < btilde) {d₁ d₂ : ℕ}
    (hd₁ : 1 ≤ d₁) (hd : d₁ < d₂) :
    1 / (1 + btilde ^ ((d₁ : ℝ)⁻¹)) < 1 / (1 + btilde ^ ((d₂ : ℝ)⁻¹)) := by
  have hd₁_pos : (0 : ℝ) < d₁ := Nat.cast_pos.mpr hd₁
  have hd₂_pos : (0 : ℝ) < d₂ := Nat.cast_pos.mpr (hd₁.trans hd.le)
  have hinv_lt : ((d₂ : ℝ)⁻¹) < ((d₁ : ℝ)⁻¹) :=
    inv_strictAnti₀ hd₁_pos (by exact_mod_cast hd)
  have hpow_lt : btilde ^ ((d₂ : ℝ)⁻¹) < btilde ^ ((d₁ : ℝ)⁻¹) :=
    Real.rpow_lt_rpow_of_exponent_lt hb hinv_lt
  have hpos : 0 < 1 + btilde ^ ((d₂ : ℝ)⁻¹) := by
    have := Real.rpow_pos_of_pos (zero_lt_one.trans hb) ((d₂ : ℝ)⁻¹)
    linarith
  exact one_div_lt_one_div_of_lt hpos (by linarith)

/-! ### Concrete Witnesses Across All Five Growth Regimes -/

private lemma tendsto_natCast_ereal_top :
    Tendsto (fun n : ℕ ↦ ((n : ℝ) : EReal)) atTop (𝓝 ⊤) := by
  refine tendsto_order.mpr ⟨fun a ha ↦ ?_, fun _ ha ↦ absurd ha not_top_lt⟩
  induction a using EReal.rec with
  | bot => exact Eventually.of_forall fun _ ↦ EReal.bot_lt_coe _
  | coe r =>
      obtain ⟨N, hN⟩ := exists_nat_gt r
      filter_upwards [eventually_ge_atTop N] with n hn
      exact EReal.coe_lt_coe_iff.mpr (hN.trans_le (by exact_mod_cast hn))
  | top => exact absurd ha (lt_irrefl _)

/-- Witness for the `B = 1` regime: `ψ n = 1` has `logB d ψ = 0` and full Hausdorff
dimension `1`. -/
theorem dimH_geomMeanSet_witness_one {d : ℕ} (hd : 1 ≤ d) (t : ℕ) :
    logB d (fun _ ↦ 1) = (Real.log 1 : EReal) ∧
      dimH (geomMeanSet d t (fun _ ↦ 1)) = 1 := by
  have hlogB : logB d (fun _ ↦ 1) = (Real.log 1 : EReal) := by
    rw [logB_def]
    simp [Real.log_one]
  refine ⟨hlogB, ?_⟩
  rw [dimH_geomMeanSet_of_logB_eq hd t (Eventually.of_forall fun _ ↦ zero_lt_one) le_rfl hlogB,
    critDim_Ici_one_one, ENNReal.ofReal_one]

/-- Witness for the finite exponential regime `1 < B < ∞`: `ψ n = B ^ (d * n)` has
`logB d ψ = Real.log B` and Hausdorff dimension `ENNReal.ofReal (critDim (Ici 1) B)`. -/
theorem dimH_geomMeanSet_witness_exp {d : ℕ} (hd : 1 ≤ d) (t : ℕ) {B : ℝ} (hB : 1 < B) :
    logB d (fun n ↦ B ^ (d * n)) = (Real.log B : EReal) ∧
      dimH (geomMeanSet d t (fun n ↦ B ^ (d * n))) = ENNReal.ofReal (critDim (Ici 1) B) := by
  have hlogB : logB d (fun n ↦ B ^ (d * n)) = (Real.log B : EReal) := by
    rw [logB_def]
    have htend : Tendsto (fun n : ℕ ↦ ((Real.log (B ^ (d * n)) / ((d : ℝ) * (n : ℝ)) : ℝ) : EReal))
        atTop (𝓝 (Real.log B : EReal)) := by
      refine Tendsto.congr' ?_ tendsto_const_nhds
      filter_upwards [eventually_ge_atTop 1] with n hn
      have hdn : (d : ℝ) * (n : ℝ) ≠ 0 := by positivity
      congr 1
      rw [Real.log_pow, Nat.cast_mul, mul_div_cancel_left₀ _ hdn]
    exact htend.liminf_eq
  refine ⟨hlogB, ?_⟩
  exact dimH_geomMeanSet_of_logB_eq hd t
    (Eventually.of_forall fun _ ↦ pow_pos (zero_lt_one.trans hB) _) hB.le hlogB

/-- Witness for the boundary super-exponential regime `B = ∞`, `b = 1`:
`ψ n = Real.exp (d * n ^ 2)` has `logB d ψ = ⊤`, `logb d ψ = 0`, and Hausdorff dimension `1 / 2`. -/
theorem dimH_geomMeanSet_witness_boundary {d : ℕ} (hd : 1 ≤ d) (t : ℕ) :
    logB d (fun n : ℕ ↦ Real.exp ((d : ℝ) * (n : ℝ) ^ 2)) = ⊤ ∧
      logb d (fun n : ℕ ↦ Real.exp ((d : ℝ) * (n : ℝ) ^ 2)) = 0 ∧
      dimH (geomMeanSet d t (fun n : ℕ ↦ Real.exp ((d : ℝ) * (n : ℝ) ^ 2))) =
        ENNReal.ofReal (1 / 2) := by
  have hlogB : logB d (fun n : ℕ ↦ Real.exp ((d : ℝ) * (n : ℝ) ^ 2)) = ⊤ := by
    rw [logB_def]
    have htend : Tendsto
        (fun n : ℕ ↦ ((Real.log (Real.exp ((d : ℝ) * (n : ℝ) ^ 2)) /
          ((d : ℝ) * (n : ℝ)) : ℝ) : EReal)) atTop (𝓝 ⊤) := by
      refine Tendsto.congr' ?_ tendsto_natCast_ereal_top
      filter_upwards [eventually_ge_atTop 1] with n hn
      have hd0 : (d : ℝ) ≠ 0 := by positivity
      have hn0 : (n : ℝ) ≠ 0 := by positivity
      congr 1
      rw [Real.log_exp]
      field_simp [hd0, hn0]
    exact htend.liminf_eq
  have hlogb : logb d (fun n : ℕ ↦ Real.exp ((d : ℝ) * (n : ℝ) ^ 2)) = 0 := by
    rw [logb_def]
    have hreal : Tendsto (fun n : ℕ ↦ Real.log ((d : ℝ) * (n : ℝ) ^ 2) / ((d : ℝ) * (n : ℝ) ^ 2))
        atTop (𝓝 0) := by
      have hquad : Tendsto (fun n : ℕ ↦ (d : ℝ) * (n : ℝ) ^ 2) atTop atTop :=
        Tendsto.const_mul_atTop (Nat.cast_pos.mpr hd)
          ((tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp tendsto_natCast_atTop_atTop)
      have hlog_div : Tendsto (fun x : ℝ ↦ Real.log x / x) atTop (𝓝 0) := by
        simpa [Real.rpow_one] using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
      exact hlog_div.comp hquad
    have hcoe : Tendsto (fun n : ℕ ↦
        ((Real.log ((d : ℝ) * (n : ℝ) ^ 2) / ((d : ℝ) * (n : ℝ) ^ 2) : ℝ) : EReal))
        atTop (𝓝 (0 : EReal)) :=
      (EReal.continuous_coe_iff.mpr continuous_id).tendsto 0 |>.comp hreal
    have htend : Tendsto (fun n : ℕ ↦
        if 1 < Real.exp ((d : ℝ) * (n : ℝ) ^ 2) then
          ((Real.log (Real.log (Real.exp ((d : ℝ) * (n : ℝ) ^ 2))) /
            ((d : ℝ) * (n : ℝ) ^ 2) : ℝ) : EReal)
        else ⊥) atTop (𝓝 (0 : EReal)) := by
      refine Tendsto.congr' ?_ hcoe
      filter_upwards [eventually_ge_atTop 1] with n hn
      have hpos : (0 : ℝ) < (d : ℝ) * (n : ℝ) ^ 2 := by positivity
      rw [ite_eq_left_iff.mpr fun h ↦ absurd (Real.one_lt_exp_iff.mpr hpos) h, Real.log_exp]
    exact htend.liminf_eq
  refine ⟨hlogB, hlogb, ?_⟩
  exact dimH_geomMeanSet_of_logb_le_zero hd t
    (Eventually.of_forall fun _ ↦ Real.exp_pos _) hlogB hlogb.le

/-- Witness for the intermediate super-exponential regime `1 < b < ∞`:
`ψ n = Real.exp (b ^ (d * n ^ 2))` has `logb d ψ = Real.log b` and Hausdorff dimension
`ENNReal.ofReal (1 / (1 + b))`. -/
theorem dimH_geomMeanSet_witness_superExp {d : ℕ} (hd : 1 ≤ d) (t : ℕ) {b : ℝ} (hb : 1 < b) :
    logb d (fun n : ℕ ↦ Real.exp (b ^ (d * n ^ 2))) = (Real.log b : EReal) ∧
      dimH (geomMeanSet d t (fun n : ℕ ↦ Real.exp (b ^ (d * n ^ 2)))) =
        ENNReal.ofReal (1 / (1 + b)) := by
  have hlogb : logb d (fun n : ℕ ↦ Real.exp (b ^ (d * n ^ 2))) = (Real.log b : EReal) := by
    rw [logb_def]
    have htend : Tendsto (fun n : ℕ ↦
        if 1 < Real.exp (b ^ (d * n ^ 2)) then
          ((Real.log (Real.log (Real.exp (b ^ (d * n ^ 2)))) /
            ((d : ℝ) * (n : ℝ) ^ 2) : ℝ) : EReal)
        else ⊥) atTop (𝓝 (Real.log b : EReal)) := by
      refine Tendsto.congr' ?_ tendsto_const_nhds
      filter_upwards [eventually_ge_atTop 1] with n hn
      have hbp : 0 < b ^ (d * n ^ 2) := pow_pos (zero_lt_one.trans hb) _
      have hdn2 : (d : ℝ) * (n : ℝ) ^ 2 ≠ 0 := by positivity
      rw [ite_eq_left_iff.mpr fun h ↦ absurd (Real.one_lt_exp_iff.mpr hbp) h,
        Real.log_exp, Real.log_pow, Nat.cast_mul, Nat.cast_pow, mul_div_cancel_left₀ _ hdn2]
    exact htend.liminf_eq
  refine ⟨hlogb, ?_⟩
  exact dimH_geomMeanSet_of_logb_gt_one hd t
    (Eventually.of_forall fun _ ↦ Real.exp_pos _) hb hlogb

/-- Witness for the ultra-fast regime `b = ∞`: `ψ n = Real.exp (Real.exp (d * n ^ 3))` has
`logb d ψ = ⊤` and Hausdorff dimension `0`. -/
theorem dimH_geomMeanSet_witness_ultraFast {d : ℕ} (hd : 1 ≤ d) (t : ℕ) :
    logb d (fun n : ℕ ↦ Real.exp (Real.exp ((d : ℝ) * (n : ℝ) ^ 3))) = ⊤ ∧
      dimH (geomMeanSet d t (fun n : ℕ ↦ Real.exp (Real.exp ((d : ℝ) * (n : ℝ) ^ 3)))) = 0 := by
  have hlogb : logb d (fun n : ℕ ↦ Real.exp (Real.exp ((d : ℝ) * (n : ℝ) ^ 3))) = ⊤ := by
    rw [logb_def]
    have htend : Tendsto (fun n : ℕ ↦
        if 1 < Real.exp (Real.exp ((d : ℝ) * (n : ℝ) ^ 3)) then
          ((Real.log (Real.log (Real.exp (Real.exp ((d : ℝ) * (n : ℝ) ^ 3)))) /
            ((d : ℝ) * (n : ℝ) ^ 2) : ℝ) : EReal)
        else ⊥) atTop (𝓝 ⊤) := by
      refine Tendsto.congr' ?_ tendsto_natCast_ereal_top
      filter_upwards [eventually_ge_atTop 1] with n hn
      have hd0 : (d : ℝ) ≠ 0 := by positivity
      have hn0 : (n : ℝ) ≠ 0 := by positivity
      rw [ite_eq_left_iff.mpr fun h ↦ absurd (Real.one_lt_exp_iff.mpr (Real.exp_pos _)) h,
        Real.log_exp, Real.log_exp]
      congr 1
      field_simp [hd0, hn0]
    exact htend.liminf_eq
  exact ⟨hlogb, dimH_geomMeanSet_of_logb_top hd t hlogb⟩

end Papers.arxiv_2309_00353
