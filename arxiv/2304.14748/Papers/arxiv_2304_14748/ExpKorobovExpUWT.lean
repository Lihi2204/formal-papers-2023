module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiaxin Geng, Heping Wang, "On the power of
   standard information for tractability for $L_\infty$ approximation of periodic functions in
   the worst case setting", arXiv:2304.14748, https://arxiv.org/abs/2304.14748. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2304_14748.Defs
public import Papers.arxiv_2304_14748.TractabilityDefs
public import Papers.arxiv_2304_14748.PeriodicApprox
public import Papers.arxiv_2304_14748.ExpKorobovSpaces
public import Papers.arxiv_2304_14748.ExpKorobovBounds
public import Papers.arxiv_2304_14748.ExpKorobovExpBounds

import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Exponential `EXP-UWT` and Universal `EXP-(s, t)-WT` Bounds for `ExpKorobovSpace`

Proves the `EXP-UWT` characterization (`expKorobov_expUWT_iff`) and universal `EXP-(s, t)-WT` for
`s > 0`, `t > 1` (`expKorobov_expSTWT_gt_one`) for `ExpKorobovSpace d ω₀ a b` under both `abs`
and `nor`.

## Main declarations

* `Papers.arxiv_2304_14748.expKorobov_expUWT_iff`: `EXP-UWT` characterization (Theorem 5.5
  Part 2 / Theorem 5.7 Part 1).
* `Papers.arxiv_2304_14748.expKorobov_expSTWT_gt_one`: universal `EXP-(s, t)-WT` for `s > 0`,
  `t > 1` (Theorem 5.5 Part 3 / Theorem 5.7 Part 2).

## Source correspondence

From `main.tex` (`arXiv:2304.14748`, Section 5, Subsection 5.2):
* Theorem 5.5 Part 2 and Theorem 5.7 Part 1 (`main.tex:1804-1807`):
  `expKorobov_expUWT_iff`.
* Theorem 5.5 Part 3 and Theorem 5.7 Part 2 (`main.tex:1809-1810`):
  `expKorobov_expSTWT_gt_one`.
-/

public section

open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal BigOperators

namespace Papers.arxiv_2304_14748

/-! ### 5. Part 2: `EXP-UWT` Characterization -/

section ExpUWT

private lemma expUWT_nor_implies_tendsto {ω₀ : ℝ} {a b : ℕ → ℝ}
    (hp : IsExpKorobovParams ω₀ a b)
    (huwt :
      let nNor : ℕ → ℝ → ℕ := fun d ε ↦
        let _ := factExpKorobovPos hp d
        let _ := factExpKorobovSum hp d
        expKorobovWorstAll ω₀ a b ErrorCriterion.nor d ε
      IsExpUWT nNor) :
    Tendsto (fun j : ℕ ↦ Real.log (a j) / Real.log (j : ℝ)) atTop atTop := by
  rw [Filter.tendsto_atTop]
  intro K₀
  let K : ℝ := max 1 K₀
  have hK1 : 1 ≤ K := le_max_left _ _
  have hK_pos : 0 < K := lt_of_lt_of_le zero_lt_one hK1
  let α : ℝ := 1 / (2 * (K + 1))
  let β : ℝ := 1 / 2
  have hα : 0 < α := by positivity
  have hβ : 0 < β := by norm_num
  have hα_lt1 : α < 1 := by
    dsimp [α]
    rw [div_lt_one (by linarith)]
    linarith
  obtain ⟨C₀, C₁, _, hC₁, hcube⟩ := expKorobov_nWorstAll_nor_gt_half_card_of_cube hp
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let δ : ℝ := (Real.log 2 / 4) / (C₁ ^ α + 1)
  have hδ : 0 < δ := by positivity
  obtain ⟨M, hM⟩ := huwt α β hα hβ δ hδ
  have h_main : ∀ᶠ d : ℕ in atTop, ((d : ℝ) ^ K < a (d - 1)) := by
    filter_upwards [Filter.eventually_ge_atTop (max 2 (Nat.ceil M))] with d hd
    have hd2 : 2 ≤ d := le_trans (le_max_left _ _) hd
    have hd1 : 1 ≤ d := by omega
    have hd_M : M ≤ (d : ℝ) :=
      (Nat.le_ceil M).trans (Nat.cast_le.mpr (le_trans (le_max_right _ _) hd))
    have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
    have hd2_real : (2 : ℝ) ≤ (d : ℝ) := Nat.cast_le.mpr hd2
    let _ := factExpKorobovPos hp d
    let _ := factExpKorobovSum hp d
    obtain ⟨hε_pos, hε_lt1, h2d, hlogε⟩ := hcube d hd1
    let ε : ℝ := (1 / 4 : ℝ) * Real.exp (-((1 + C₀) * (d : ℝ))) *
      ω₀ ^ ((d : ℝ) * a (d - 1) / 2)
    have hlarge : M ≤ ε⁻¹ + (d : ℝ) := by linarith [inv_pos.mpr hε_pos]
    have hstwt := hM d ε hd1 hε_pos hε_lt1 hlarge
    have hn_ge2 : (2 : ℝ) < (expKorobovWorstAll ω₀ a b ErrorCriterion.nor d ε : ℝ) := by
      have hpow2 : (4 : ℝ) ≤ (2 : ℝ) ^ d := by
        calc (4 : ℝ) = (2 : ℝ) ^ 2 := by norm_num
          _ ≤ (2 : ℝ) ^ d := pow_le_pow_right₀ (by norm_num) hd2
      linarith
    have hlogn_ge : (d : ℝ) * (Real.log 2 / 2) <
        Real.log (expKorobovWorstAll ω₀ a b ErrorCriterion.nor d ε : ℝ) := by
      have h2m1 : (2 : ℝ) ^ (d - 1) < (expKorobovWorstAll ω₀ a b ErrorCriterion.nor d ε : ℝ) := by
        have hpow_split : (2 : ℝ) ^ d = 2 * (2 : ℝ) ^ (d - 1) := by
          have : d = d - 1 + 1 := by omega
          conv_lhs => rw [this, pow_succ']
        linarith
      have hlog_step : ((d - 1 : ℕ) : ℝ) * Real.log 2 <
          Real.log (expKorobovWorstAll ω₀ a b ErrorCriterion.nor d ε : ℝ) := by
        have := Real.log_lt_log (by positivity) h2m1
        simpa using this
      have hhalf : (d : ℝ) / 2 ≤ ((d - 1 : ℕ) : ℝ) := by
        have hcast : ((d - 1 : ℕ) : ℝ) = (d : ℝ) - 1 := by
          rw [Nat.cast_sub hd1, Nat.cast_one]
        linarith
      calc (d : ℝ) * (Real.log 2 / 2)
          = ((d : ℝ) / 2) * Real.log 2 := by ring
        _ ≤ ((d - 1 : ℕ) : ℝ) * Real.log 2 := mul_le_mul_of_nonneg_right hhalf hlog2.le
        _ < Real.log (expKorobovWorstAll ω₀ a b ErrorCriterion.nor d ε : ℝ) := hlog_step
    have hdenom_pos : 0 < (1 + Real.log ε⁻¹) ^ α + (d : ℝ) ^ β := by
      have hlog_nn : 0 ≤ 1 + Real.log ε⁻¹ := by
        linarith [Real.log_nonneg ((one_le_inv₀ hε_pos).mpr hε_lt1.le)]
      positivity
    have hlogn_lt : Real.log (expKorobovWorstAll ω₀ a b ErrorCriterion.nor d ε : ℝ) <
        δ * ((1 + Real.log ε⁻¹) ^ α + (d : ℝ) ^ β) := by
      have hdiv : Real.log (expKorobovWorstAll ω₀ a b ErrorCriterion.nor d ε : ℝ) /
          ((1 + Real.log ε⁻¹) ^ α + (d : ℝ) ^ β) < δ :=
        (abs_lt.mp hstwt).2
      exact (div_lt_iff₀ hdenom_pos).mp hdiv
    have ha_nn : 0 ≤ 1 + a (d - 1) := by linarith [hp.a_pos (d - 1)]
    have h1 : (1 + Real.log ε⁻¹) ^ α ≤ C₁ ^ α * (d : ℝ) ^ α * (1 + a (d - 1)) ^ α := by
      have hlog_nn : 0 ≤ 1 + Real.log ε⁻¹ := by
        linarith [Real.log_nonneg ((one_le_inv₀ hε_pos).mpr hε_lt1.le)]
      calc (1 + Real.log ε⁻¹) ^ α
          ≤ (C₁ * (d : ℝ) * (1 + a (d - 1))) ^ α :=
            Real.rpow_le_rpow hlog_nn hlogε hα.le
        _ = C₁ ^ α * (d : ℝ) ^ α * (1 + a (d - 1)) ^ α := by
            rw [Real.mul_rpow (by positivity) ha_nn, Real.mul_rpow hC₁.le hd_pos.le]
    have hd_sqrt_le : (d : ℝ) ^ β ≤ (d : ℝ) := by
      calc (d : ℝ) ^ β
          ≤ (d : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num [β])
        _ = (d : ℝ) := Real.rpow_one _
    have hδ_le : δ ≤ Real.log 2 / 4 := by
      dsimp [δ]
      refine div_le_self (by positivity) ?_
      linarith [Real.rpow_pos_of_pos hC₁ α]
    have hδC_lt : δ * C₁ ^ α < Real.log 2 / 4 := by
      dsimp [δ]
      rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
      have hC1a_pos : 0 < C₁ ^ α := Real.rpow_pos_of_pos hC₁ α
      nlinarith
    have hmid :
        (Real.log 2 / 4) * (d : ℝ) < (Real.log 2 / 4) * ((d : ℝ) ^ α * (1 + a (d - 1)) ^ α) := by
      have h2 : (d : ℝ) * (Real.log 2 / 2) <
          δ * (C₁ ^ α * (d : ℝ) ^ α * (1 + a (d - 1)) ^ α) + δ * (d : ℝ) ^ β := by
        calc (d : ℝ) * (Real.log 2 / 2)
            < Real.log (expKorobovWorstAll ω₀ a b ErrorCriterion.nor d ε : ℝ) := hlogn_ge
          _ < δ * ((1 + Real.log ε⁻¹) ^ α + (d : ℝ) ^ β) := hlogn_lt
          _ ≤ δ * (C₁ ^ α * (d : ℝ) ^ α * (1 + a (d - 1)) ^ α + (d : ℝ) ^ β) := by gcongr
          _ = δ * (C₁ ^ α * (d : ℝ) ^ α * (1 + a (d - 1)) ^ α) + δ * (d : ℝ) ^ β := by ring
      have h3 : δ * (d : ℝ) ^ β ≤ (Real.log 2 / 4) * (d : ℝ) := by
        calc δ * (d : ℝ) ^ β
            ≤ (Real.log 2 / 4) * (d : ℝ) ^ β := mul_le_mul_of_nonneg_right hδ_le (by positivity)
          _ ≤ (Real.log 2 / 4) * (d : ℝ) := mul_le_mul_of_nonneg_left hd_sqrt_le (by positivity)
      have h4 : δ * (C₁ ^ α * (d : ℝ) ^ α * (1 + a (d - 1)) ^ α) ≤
          (Real.log 2 / 4) * ((d : ℝ) ^ α * (1 + a (d - 1)) ^ α) := by
        calc δ * (C₁ ^ α * (d : ℝ) ^ α * (1 + a (d - 1)) ^ α)
            = (δ * C₁ ^ α) * ((d : ℝ) ^ α * (1 + a (d - 1)) ^ α) := by ring
          _ ≤ (Real.log 2 / 4) * ((d : ℝ) ^ α * (1 + a (d - 1)) ^ α) :=
              mul_le_mul_of_nonneg_right hδC_lt.le (by positivity)
      linarith
    have hlt_pow : (d : ℝ) ^ (1 - α) < (1 + a (d - 1)) ^ α := by
      have hcancel : (d : ℝ) < (d : ℝ) ^ α * (1 + a (d - 1)) ^ α :=
        lt_of_mul_lt_mul_left hmid (by positivity)
      have hdα_pos : 0 < (d : ℝ) ^ α := Real.rpow_pos_of_pos hd_pos α
      rw [Real.rpow_sub hd_pos, Real.rpow_one, div_lt_iff₀ hdα_pos]
      simpa [mul_comm ((d : ℝ) ^ α)] using hcancel
    have hpow_inv : (d : ℝ) ^ (2 * K + 1) < 1 + a (d - 1) := by
      have h1 : ((d : ℝ) ^ (1 - α)) ^ α⁻¹ < ((1 + a (d - 1)) ^ α) ^ α⁻¹ :=
        Real.rpow_lt_rpow (Real.rpow_pos_of_pos hd_pos _).le hlt_pow (inv_pos.mpr hα)
      rw [← Real.rpow_mul hd_pos.le, ← Real.rpow_mul ha_nn, mul_inv_cancel₀ hα.ne',
        Real.rpow_one] at h1
      have hexp_eq : (1 - α) * α⁻¹ = 2 * K + 1 := by
        dsimp [α]
        field_simp
        ring
      rwa [hexp_eq] at h1
    have hpow_ge : 1 + (d : ℝ) ^ K ≤ (d : ℝ) ^ (2 * K + 1) := by
      have hdK_ge2 : 2 ≤ (d : ℝ) ^ K := by
        calc (2 : ℝ) = (2 : ℝ) ^ (1 : ℝ) := (Real.rpow_one 2).symm
          _ ≤ (d : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow (by norm_num) hd2_real zero_le_one
          _ ≤ (d : ℝ) ^ K := Real.rpow_le_rpow_of_exponent_le (by linarith) hK1
      have h4_le : 4 * (d : ℝ) ^ K ≤ (d : ℝ) ^ (2 * K + 1) := by
        have h1 : 4 ≤ (d : ℝ) ^ (K + 1) := by
          calc (4 : ℝ) = 2 * 2 := by norm_num
            _ ≤ (d : ℝ) ^ K * (d : ℝ) ^ (1 : ℝ) := by
                gcongr
                simpa using hd2_real
            _ = (d : ℝ) ^ (K + 1) := (Real.rpow_add hd_pos K 1).symm
        calc 4 * (d : ℝ) ^ K
            ≤ (d : ℝ) ^ (K + 1) * (d : ℝ) ^ K :=
              mul_le_mul_of_nonneg_right h1 (Real.rpow_pos_of_pos hd_pos K).le
          _ = (d : ℝ) ^ (2 * K + 1) := by
              rw [← Real.rpow_add hd_pos]
              congr 1
              ring
      linarith
    linarith
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp h_main
  refine Filter.eventually_atTop.mpr ⟨max 2 N, fun j hj ↦ ?_⟩
  have hj2 : 2 ≤ j := le_trans (le_max_left _ _) hj
  have hj_N : N ≤ j + 1 := le_trans (le_max_right _ _) (Nat.le_trans hj (Nat.le_succ j))
  have hstep := hN (j + 1) hj_N
  simp only [Nat.add_sub_cancel] at hstep
  have hj_pos : (0 : ℝ) < (j : ℝ) := Nat.cast_pos.mpr (by omega)
  have hj_le : (j : ℝ) ^ K ≤ ((j + 1 : ℕ) : ℝ) ^ K :=
    Real.rpow_le_rpow hj_pos.le (by push_cast; linarith) hK_pos.le
  have hjk : (j : ℝ) ^ K < a j := hj_le.trans_lt hstep
  have hlogj : 0 < Real.log (j : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < j))
  have hlog_lt : K * Real.log (j : ℝ) < Real.log (a j) := by
    rw [← Real.log_rpow hj_pos K]
    exact Real.log_lt_log (Real.rpow_pos_of_pos hj_pos K) hjk
  have hK_le : K ≤ Real.log (a j) / Real.log (j : ℝ) := (le_div_iff₀ hlogj).mpr hlog_lt.le
  exact le_trans (le_max_right 1 K₀) hK_le

private lemma expUWT_abs_log_bound {ω₀ : ℝ} {a b : ℕ → ℝ}
    (hp : IsExpKorobovParams ω₀ a b)
    (htend : Tendsto (fun j : ℕ ↦ Real.log (a j) / Real.log (j : ℝ)) atTop atTop)
    {α : ℝ} (hα : 0 < α) :
    ∃ C_5 : ℝ, 0 < C_5 ∧
      ∀ (d : ℕ) (ε : ℝ), 1 ≤ d → 0 < ε → ε < 1 →
        let _ := factExpKorobovPos hp d
        let _ := factExpKorobovSum hp d
        Real.log (expKorobovWorstAll ω₀ a b ErrorCriterion.abs d ε : ℝ) ≤
          C_5 * (1 + Real.log ε⁻¹) ^ (α / 2) := by
  obtain ⟨b_star, hb_star, hbi⟩ := hp.b_pos_inf
  let K : ℝ := max 3 (4 / α)
  have hK3 : 3 ≤ K := le_max_left _ _
  have hK1 : 1 ≤ K := by linarith
  have hK_pos : 0 < K := by linarith
  have hKinv_pos : 0 < K⁻¹ := inv_pos.mpr hK_pos
  have hKinv_le_1 : K⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hK1
  have hKinv_le_α4 : K⁻¹ ≤ α / 4 := by
    have h4α : 4 / α ≤ K := le_max_right _ _
    calc K⁻¹
        ≤ (4 / α)⁻¹ := inv_anti₀ (by positivity) h4α
      _ = α / 4 := by field_simp
  obtain ⟨j₀, hj₀⟩ := Filter.eventually_atTop.mp (htend (Filter.eventually_ge_atTop K))
  let j₁ : ℕ := max 2 j₀
  have hj₁_pow : ∀ j : ℕ, j₁ ≤ j → (j : ℝ) ^ K ≤ a j := by
    intro j hj
    have hj2 : 2 ≤ j := le_trans (le_max_left _ _) hj
    have hj0 : j₀ ≤ j := le_trans (le_max_right _ _) hj
    have hdiv := hj₀ j hj0
    have hlogj : 0 < Real.log (j : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < j))
    have hlog_le : K * Real.log (j : ℝ) ≤ Real.log (a j) := (le_div_iff₀ hlogj).mp hdiv
    have hj_pos : (0 : ℝ) < (j : ℝ) := Nat.cast_pos.mpr (by omega)
    rw [← Real.log_rpow hj_pos K] at hlog_le
    exact (Real.log_le_log_iff (Real.rpow_pos_of_pos hj_pos K) (hp.a_pos j)).mp hlog_le
  have ha_sum : Summable fun j : ℕ ↦ ω₀ ^ (a j) := by
    have hgeom : Summable fun j : ℕ ↦ ω₀ ^ j :=
      summable_geometric_of_lt_one hp.ω₀_pos.le hp.ω₀_lt_one
    rw [← summable_nat_add_iff j₁]
    refine ((summable_nat_add_iff j₁).mpr hgeom).of_nonneg_of_le
      (fun _ ↦ (Real.rpow_pos_of_pos hp.ω₀_pos _).le) fun n ↦ ?_
    have hn_ge1 : (1 : ℝ) ≤ ((n + j₁ : ℕ) : ℝ) := by
      have : 1 ≤ n + j₁ := le_trans (by omega : 1 ≤ j₁) (Nat.le_add_left j₁ n)
      exact_mod_cast this
    have hpow_ge : ((n + j₁ : ℕ) : ℝ) ≤ a (n + j₁) := by
      calc ((n + j₁ : ℕ) : ℝ)
          = ((n + j₁ : ℕ) : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
        _ ≤ ((n + j₁ : ℕ) : ℝ) ^ K := Real.rpow_le_rpow_of_exponent_le hn_ge1 hK1
        _ ≤ a (n + j₁) := hj₁_pow (n + j₁) (Nat.le_add_left j₁ n)
    calc ω₀ ^ (a (n + j₁))
        ≤ ω₀ ^ ((n + j₁ : ℕ) : ℝ) :=
          rpow_le_rpow_of_le_one_of_le hp.ω₀_pos hp.ω₀_lt_one.le hpow_ge
      _ = ω₀ ^ (n + j₁) := Real.rpow_natCast ω₀ (n + j₁)
  let C₀ := tailGeomConst ω₀ (a 0) b_star
  let C' := tailGeomConst ω₀ (a 0 / 2) b_star
  let S_a : ℝ := ∑' j : ℕ, ω₀ ^ (a j)
  have hS_a_nn : 0 ≤ S_a := tsum_nonneg fun j ↦ (Real.rpow_pos_of_pos hp.ω₀_pos _).le
  obtain ⟨M_Z, hMZ_ge1, hMZ_def⟩ :
      ∃ M_Z : ℝ, 1 ≤ M_Z ∧ M_Z = Real.exp (2 * (1 + C₀) * S_a) :=
    ⟨Real.exp (2 * (1 + C₀) * S_a),
      Real.one_le_exp
        (mul_nonneg
          (mul_nonneg zero_le_two (by linarith [tailGeomConst_nonneg hp.ω₀_pos (a 0) b_star]))
          hS_a_nn),
      rfl⟩
  have hC'_nn : 0 ≤ C' := tailGeomConst_nonneg hp.ω₀_pos _ _
  let q₀ : ℝ := ω₀ ^ (1 / 4 : ℝ)
  have hq₀_pos : 0 < q₀ := Real.rpow_pos_of_pos hp.ω₀_pos _
  have hq₀_lt1 : q₀ < 1 := Real.rpow_lt_one hp.ω₀_pos.le hp.ω₀_lt_one (by norm_num)
  have hlogω : 0 < Real.log ω₀⁻¹ := Real.log_pos ((one_lt_inv₀ hp.ω₀_pos).mpr hp.ω₀_lt_one)
  let D₁ : ℝ := max 1 (4 * (1 + C') * M_Z * (1 - q₀)⁻¹)
  have hD₁_ge1 : 1 ≤ D₁ := le_max_left _ _
  let A₁ : ℝ := max 1 (4 * (2 + Real.log D₁) / Real.log ω₀⁻¹)
  have hA₁_ge1 : 1 ≤ A₁ := le_max_left _ _
  let C_J : ℝ := (j₁ : ℝ) + A₁ ^ K⁻¹ + 1
  have hC_J_pos : 0 < C_J := by positivity
  let D₂ : ℝ := max 1 (4 * (1 + C') * M_Z * C_J)
  have hD₂_ge1 : 1 ≤ D₂ := le_max_left _ _
  let C_R : ℝ := 2 * (2 + Real.log D₂ + 1) / Real.log ω₀⁻¹
  have hC_R_pos : 0 < C_R := by
    have hlogD₂ : 0 ≤ Real.log D₂ := Real.log_nonneg hD₂_ge1
    positivity
  let C_3 : ℝ := max 0 (Real.log (3 * (max 1 (C_R / a 0)) ^ b_star⁻¹))
  have hC_3_nn : 0 ≤ C_3 := le_max_left _ _
  let C_5 : ℝ := C_J * (C_3 + b_star⁻¹ * (4 / α))
  have hC_5_pos : 0 < C_5 := by positivity
  refine ⟨C_5, hC_5_pos, fun d ε hd hε hε1 ↦ ?_⟩
  let _ := factExpKorobovPos hp d
  let _ := factExpKorobovSum hp d
  let nVal : ℕ := expKorobovWorstAll ω₀ a b ErrorCriterion.abs d ε
  by_cases hn0 : nVal = 0
  · simp only [nVal] at hn0 ⊢
    simp only [hn0, Nat.cast_zero, Real.log_zero]
    have hlogε_nn : 0 ≤ Real.log ε⁻¹ := Real.log_nonneg ((one_le_inv₀ hε).mpr hε1.le)
    exact mul_nonneg hC_5_pos.le (Real.rpow_nonneg (add_nonneg zero_le_one hlogε_nn) _)
  · have hn1 : (1 : ℝ) ≤ (nVal : ℝ) :=
      Nat.one_le_cast.mpr (Nat.one_le_iff_ne_zero.mpr hn0)
    let L : ℝ := 1 + Real.log ε⁻¹
    have hL_ge1 : 1 ≤ L := by
      have h1 : 1 ≤ ε⁻¹ := (one_le_inv₀ hε).mpr hε1.le
      linarith [Real.log_nonneg h1]
    have hL_pos : 0 < L := lt_of_lt_of_le zero_lt_one hL_ge1
    let J : ℕ := max j₁ (Nat.ceil ((A₁ * L) ^ K⁻¹))
    have hJ_ge_j1 : j₁ ≤ J := le_max_left _ _
    have hJ_le_pow : (J : ℝ) ≤ C_J * L ^ K⁻¹ := by
      have h1_le_LK : 1 ≤ L ^ K⁻¹ := Real.one_le_rpow hL_ge1 hKinv_pos.le
      have hceil_lt : (Nat.ceil ((A₁ * L) ^ K⁻¹) : ℝ) < (A₁ * L) ^ K⁻¹ + 1 :=
        Nat.ceil_lt_add_one (Real.rpow_nonneg (mul_nonneg (by linarith) hL_pos.le) _)
      rcases max_choice j₁ (Nat.ceil ((A₁ * L) ^ K⁻¹)) with hJ1 | hJ2
      · dsimp [J]
        rw [hJ1]
        have h1 : (j₁ : ℝ) ≤ (j₁ : ℝ) * L ^ K⁻¹ :=
          le_mul_of_one_le_right (Nat.cast_nonneg j₁) h1_le_LK
        have h2 : (0 : ℝ) ≤ (A₁ ^ K⁻¹ + 1) * L ^ K⁻¹ := by positivity
        calc (j₁ : ℝ)
            ≤ (j₁ : ℝ) * L ^ K⁻¹ + (A₁ ^ K⁻¹ + 1) * L ^ K⁻¹ :=
              le_add_of_le_of_nonneg h1 h2
          _ = C_J * L ^ K⁻¹ := by dsimp [C_J]; ring
      · dsimp [J]
        rw [hJ2]
        have hmul : (A₁ * L) ^ K⁻¹ = A₁ ^ K⁻¹ * L ^ K⁻¹ :=
          Real.mul_rpow (by linarith) hL_pos.le
        have hj1_le : (0 : ℝ) ≤ (j₁ : ℝ) * L ^ K⁻¹ := by positivity
        calc (Nat.ceil ((A₁ * L) ^ K⁻¹) : ℝ)
            ≤ A₁ ^ K⁻¹ * L ^ K⁻¹ + 1 := by rw [← hmul]; exact hceil_lt.le
          _ ≤ A₁ ^ K⁻¹ * L ^ K⁻¹ + 1 * L ^ K⁻¹ :=
              add_le_add le_rfl (by simpa only [one_mul] using h1_le_LK)
          _ ≤ (j₁ : ℝ) * L ^ K⁻¹ + (A₁ ^ K⁻¹ * L ^ K⁻¹ + 1 * L ^ K⁻¹) :=
              le_add_of_nonneg_left hj1_le
          _ = C_J * L ^ K⁻¹ := by dsimp [C_J]; ring
    have hJ_lin : (J : ℝ) ≤ C_J * L := by
      calc (J : ℝ)
          ≤ C_J * L ^ K⁻¹ := hJ_le_pow
        _ ≤ C_J * L ^ (1 : ℝ) :=
            mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow_of_exponent_le hL_ge1 hKinv_le_1) hC_J_pos.le
        _ = C_J * L := by rw [Real.rpow_one]
    let R₀ : ℝ := C_R * L
    have hR₀_pos : 0 < R₀ := mul_pos hC_R_pos hL_pos
    have htrace : ∏ k : Fin d, ∑' m : ℤ, ω₀ ^ (a k.1 * |(m : ℝ)| ^ (b k.1)) ≤ M_Z := by
      rw [hMZ_def]
      refine (prod_univ_trace_le_exp_sum hp hb_star hbi d).trans (Real.exp_le_exp.mpr ?_)
      refine mul_le_mul_of_nonneg_left ?_
        (by linarith [tailGeomConst_nonneg hp.ω₀_pos (a 0) b_star])
      rw [Fin.sum_univ_eq_sum_range (fun j ↦ ω₀ ^ a j) d]
      exact ha_sum.sum_le_tsum (Finset.range d) fun j _ ↦ (Real.rpow_pos_of_pos hp.ω₀_pos _).le
    have hhead : M_Z * (2 * (1 + C') * (J : ℝ) * ω₀ ^ (R₀ / 2)) ≤ ε ^ 2 / 2 := by
      have hD2_le : 4 * (1 + C') * M_Z * (J : ℝ) ≤ D₂ * L := by
        calc 4 * (1 + C') * M_Z * (J : ℝ)
            ≤ 4 * (1 + C') * M_Z * (C_J * L) :=
              mul_le_mul_of_nonneg_left hJ_lin (by positivity)
          _ = (4 * (1 + C') * M_Z * C_J) * L := by ring
          _ ≤ D₂ * L := mul_le_mul_of_nonneg_right (le_max_right _ _) hL_pos.le
      have hlog_D2L : Real.log (D₂ * L) ≤ (Real.log D₂ + 1) * L := by
        rw [Real.log_mul (lt_of_lt_of_le zero_lt_one hD₂_ge1).ne' hL_pos.ne']
        have hlogL : Real.log L ≤ L := (Real.log_le_sub_one_of_pos hL_pos).trans (by linarith)
        have hlogD2 : 0 ≤ Real.log D₂ := Real.log_nonneg hD₂_ge1
        calc Real.log D₂ + Real.log L
            ≤ Real.log D₂ * L + L := add_le_add (le_mul_of_one_le_right hlogD2 hL_ge1) hlogL
          _ = (Real.log D₂ + 1) * L := by ring
      have hexp_ge : 2 * Real.log ε⁻¹ + Real.log (D₂ * L) ≤ (R₀ / 2) * Real.log ω₀⁻¹ := by
        have hR0_eq : (R₀ / 2) * Real.log ω₀⁻¹ = (2 + Real.log D₂ + 1) * L := by
          dsimp [R₀, C_R]
          calc (2 * (2 + Real.log D₂ + 1) / Real.log ω₀⁻¹ * L / 2) * Real.log ω₀⁻¹
              = ((2 + Real.log D₂ + 1) * L) * (Real.log ω₀⁻¹ / Real.log ω₀⁻¹) := by ring
            _ = (2 + Real.log D₂ + 1) * L := by rw [div_self hlogω.ne', mul_one]
        have hlogε_nn : 0 ≤ Real.log ε⁻¹ := Real.log_nonneg ((one_le_inv₀ hε).mpr hε1.le)
        calc 2 * Real.log ε⁻¹ + Real.log (D₂ * L)
            ≤ 2 * L + (Real.log D₂ + 1) * L :=
              add_le_add (by dsimp [L]; linarith) hlog_D2L
          _ = (2 + Real.log D₂ + 1) * L := by ring
          _ = (R₀ / 2) * Real.log ω₀⁻¹ := hR0_eq.symm
      have hω_le : ω₀ ^ (R₀ / 2) ≤ ε ^ 2 / (D₂ * L) := by
        have h1 : ω₀ ^ (R₀ / 2) = Real.exp (-((R₀ / 2) * Real.log ω₀⁻¹)) := by
          rw [Real.rpow_def_of_pos hp.ω₀_pos, Real.log_inv]
          ring_nf
        have h2 : ε ^ 2 / (D₂ * L) = Real.exp (-(2 * Real.log ε⁻¹ + Real.log (D₂ * L))) := by
          have hε2 : ε ^ 2 = Real.exp (-(2 * Real.log ε⁻¹)) := by
            rw [Real.log_inv ε, mul_neg, neg_neg,
              show (2 : ℝ) * Real.log ε = ((2 : ℕ) : ℝ) * Real.log ε by norm_num,
              Real.exp_nat_mul, Real.exp_log hε]
          rw [hε2, div_eq_mul_inv, neg_add, Real.exp_add]
          congr 1
          rw [Real.exp_neg, Real.exp_log (mul_pos (lt_of_lt_of_le zero_lt_one hD₂_ge1) hL_pos)]
        rw [h1, h2]
        exact Real.exp_le_exp.mpr (neg_le_neg hexp_ge)
      have hω_le2 : 4 * (1 + C') * M_Z * (J : ℝ) * ω₀ ^ (R₀ / 2) ≤ ε ^ 2 := by
        have hD2L_pos : 0 < D₂ * L := mul_pos (lt_of_lt_of_le zero_lt_one hD₂_ge1) hL_pos
        calc 4 * (1 + C') * M_Z * (J : ℝ) * ω₀ ^ (R₀ / 2)
            ≤ (D₂ * L) * (ε ^ 2 / (D₂ * L)) :=
              mul_le_mul hD2_le hω_le (Real.rpow_pos_of_pos hp.ω₀_pos _).le hD2L_pos.le
          _ = ε ^ 2 := by field_simp [hD2L_pos.ne']
      linarith
    have htail_J : M_Z * (2 * (1 + C') *
        ∑ j ∈ Finset.univ.filter (fun j : Fin d ↦ J ≤ j.1), ω₀ ^ (a j.1 / 2)) ≤ ε ^ 2 / 2 := by
      have hsum_tail_le :
          ∑ j ∈ Finset.univ.filter (fun j : Fin d ↦ J ≤ j.1), ω₀ ^ (a j.1 / 2) ≤
            ω₀ ^ ((1 / 4 : ℝ) * (J : ℝ) ^ K) * (1 - q₀)⁻¹ := by
        have hbij :
            ∑ j ∈ Finset.univ.filter (fun j : Fin d ↦ J ≤ j.1), ω₀ ^ (a j.1 / 2) ≤
              ∑ n ∈ Finset.range (d - J), ω₀ ^ (a (J + n) / 2) := by
          let s := (Finset.univ.filter (fun j : Fin d ↦ J ≤ j.1)).image (fun j : Fin d ↦ j.1 - J)
          have hs_sub : s ⊆ Finset.range (d - J) := by
            intro n hn
            rcases Finset.mem_image.mp hn with ⟨j, hj, rfl⟩
            exact Finset.mem_range.mpr (Nat.sub_lt_sub_right (Finset.mem_filter.mp hj).2 j.2)
          have h_eq2 : ∑ j ∈ Finset.univ.filter (fun j : Fin d ↦ J ≤ j.1), ω₀ ^ (a j.1 / 2) =
              ∑ n ∈ s, ω₀ ^ (a (J + n) / 2) := by
            dsimp [s]
            rw [Finset.sum_image (f := fun n ↦ ω₀ ^ (a (J + n) / 2))]
            · refine Finset.sum_congr rfl fun j hj ↦ ?_
              have hjJ := (Finset.mem_filter.mp hj).2
              rw [Nat.add_sub_of_le hjJ]
            · intro x hx y hy hxy
              have hxJ : J ≤ x.1 := (Finset.mem_filter.mp (Finset.mem_coe.mp hx)).2
              have hyJ : J ≤ y.1 := (Finset.mem_filter.mp (Finset.mem_coe.mp hy)).2
              exact Fin.ext (by dsimp only at hxy; omega)
          rw [h_eq2]
          exact Finset.sum_le_sum_of_subset_of_nonneg hs_sub fun n _ _ ↦
            (Real.rpow_pos_of_pos hp.ω₀_pos _).le
        have hterm_le : ∀ n : ℕ, ω₀ ^ (a (J + n) / 2) ≤
            ω₀ ^ ((1 / 4 : ℝ) * (J : ℝ) ^ K) * q₀ ^ n := fun n ↦ by
          have hJ_le_Jn : (J : ℝ) ^ K ≤ ((J + n : ℕ) : ℝ) ^ K :=
            Real.rpow_le_rpow (Nat.cast_nonneg J) (by push_cast; linarith) hK_pos.le
          have hn_le_Jn : (n : ℝ) ≤ ((J + n : ℕ) : ℝ) ^ K := by
            rcases Nat.eq_zero_or_pos n with rfl | hn_pos
            · simp [Real.rpow_nonneg (Nat.cast_nonneg J) K]
            · have hn1 : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn_pos
              calc (n : ℝ)
                  = (n : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
                _ ≤ (n : ℝ) ^ K := Real.rpow_le_rpow_of_exponent_le hn1 hK1
                _ ≤ ((J + n : ℕ) : ℝ) ^ K :=
                    Real.rpow_le_rpow (Nat.cast_nonneg n) (by push_cast; linarith) hK_pos.le
          have ha_ge : (1 / 2 : ℝ) * (J : ℝ) ^ K + (1 / 2 : ℝ) * (n : ℝ) ≤ a (J + n) := by
            have ha_Jn := hj₁_pow (J + n) (le_trans hJ_ge_j1 (Nat.le_add_right J n))
            linarith
          have hdiv : (1 / 4 : ℝ) * (J : ℝ) ^ K + (1 / 4 : ℝ) * (n : ℝ) ≤ a (J + n) / 2 := by
            linarith
          calc ω₀ ^ (a (J + n) / 2)
              ≤ ω₀ ^ ((1 / 4 : ℝ) * (J : ℝ) ^ K + (1 / 4 : ℝ) * (n : ℝ)) :=
                rpow_le_rpow_of_le_one_of_le hp.ω₀_pos hp.ω₀_lt_one.le hdiv
            _ = ω₀ ^ ((1 / 4 : ℝ) * (J : ℝ) ^ K) * ω₀ ^ ((1 / 4 : ℝ) * (n : ℝ)) :=
                Real.rpow_add hp.ω₀_pos _ _
            _ = ω₀ ^ ((1 / 4 : ℝ) * (J : ℝ) ^ K) * q₀ ^ n := by
                congr 1
                dsimp [q₀]
                rw [← Real.rpow_natCast (ω₀ ^ (1 / 4 : ℝ)), ← Real.rpow_mul hp.ω₀_pos.le]
        have hgeom_sum : ∑ n ∈ Finset.range (d - J), q₀ ^ n ≤ (1 - q₀)⁻¹ := by
          have hs := summable_geometric_of_lt_one hq₀_pos.le hq₀_lt1
          calc ∑ n ∈ Finset.range (d - J), q₀ ^ n
              ≤ ∑' n : ℕ, q₀ ^ n := hs.sum_le_tsum _ fun n _ ↦ pow_nonneg hq₀_pos.le n
            _ = (1 - q₀)⁻¹ := tsum_geometric_of_lt_one hq₀_pos.le hq₀_lt1
        calc ∑ j ∈ Finset.univ.filter (fun j : Fin d ↦ J ≤ j.1), ω₀ ^ (a j.1 / 2)
            ≤ ∑ n ∈ Finset.range (d - J), ω₀ ^ (a (J + n) / 2) := hbij
          _ ≤ ∑ n ∈ Finset.range (d - J), ω₀ ^ ((1 / 4 : ℝ) * (J : ℝ) ^ K) * q₀ ^ n :=
              Finset.sum_le_sum fun n _ ↦ hterm_le n
          _ = ω₀ ^ ((1 / 4 : ℝ) * (J : ℝ) ^ K) * ∑ n ∈ Finset.range (d - J), q₀ ^ n := by
              rw [← Finset.mul_sum]
          _ ≤ ω₀ ^ ((1 / 4 : ℝ) * (J : ℝ) ^ K) * (1 - q₀)⁻¹ :=
              mul_le_mul_of_nonneg_left hgeom_sum (Real.rpow_pos_of_pos hp.ω₀_pos _).le
      have hJK_ge : A₁ * L ≤ (J : ℝ) ^ K := by
        have hJ_ge_ceil : (A₁ * L) ^ K⁻¹ ≤ (J : ℝ) := by
          have h1 : (A₁ * L) ^ K⁻¹ ≤ (Nat.ceil ((A₁ * L) ^ K⁻¹) : ℝ) := Nat.le_ceil _
          have h2 : (Nat.ceil ((A₁ * L) ^ K⁻¹) : ℝ) ≤ (J : ℝ) := by
            exact_mod_cast le_max_right j₁ _
          exact h1.trans h2
        calc A₁ * L
            = ((A₁ * L) ^ K⁻¹) ^ K :=
              (Real.rpow_inv_rpow (mul_nonneg (by linarith) hL_pos.le) hK_pos.ne').symm
          _ ≤ (J : ℝ) ^ K :=
              Real.rpow_le_rpow (Real.rpow_nonneg (mul_nonneg (by linarith) hL_pos.le) _)
                hJ_ge_ceil hK_pos.le
      have hlog_ge : 2 * Real.log ε⁻¹ + Real.log D₁ ≤
          ((1 / 4 : ℝ) * (J : ℝ) ^ K) * Real.log ω₀⁻¹ := by
        have h1 : 2 * Real.log ε⁻¹ + Real.log D₁ ≤ (2 + Real.log D₁) * L := by
          have hlogε_nn : 0 ≤ Real.log ε⁻¹ := Real.log_nonneg ((one_le_inv₀ hε).mpr hε1.le)
          have hlogD1 : 0 ≤ Real.log D₁ := Real.log_nonneg hD₁_ge1
          calc 2 * Real.log ε⁻¹ + Real.log D₁
              ≤ 2 * L + Real.log D₁ * L :=
                add_le_add (by dsimp [L]; linarith) (le_mul_of_one_le_right hlogD1 hL_ge1)
            _ = (2 + Real.log D₁) * L := by ring
        have h2 : 2 + Real.log D₁ ≤ (A₁ / 4) * Real.log ω₀⁻¹ := by
          have hA1 : 4 * (2 + Real.log D₁) / Real.log ω₀⁻¹ ≤ A₁ := le_max_right _ _
          calc 2 + Real.log D₁
              = (2 + Real.log D₁) * (Real.log ω₀⁻¹ / Real.log ω₀⁻¹) := by
                rw [div_self hlogω.ne', mul_one]
            _ = ((4 * (2 + Real.log D₁) / Real.log ω₀⁻¹) / 4) * Real.log ω₀⁻¹ := by ring
            _ ≤ (A₁ / 4) * Real.log ω₀⁻¹ :=
                mul_le_mul_of_nonneg_right
                  (div_le_div_of_nonneg_right hA1 (by norm_num)) hlogω.le
        calc 2 * Real.log ε⁻¹ + Real.log D₁
            ≤ (2 + Real.log D₁) * L := h1
          _ ≤ ((A₁ / 4) * Real.log ω₀⁻¹) * L := mul_le_mul_of_nonneg_right h2 hL_pos.le
          _ = ((1 / 4 : ℝ) * (A₁ * L)) * Real.log ω₀⁻¹ := by ring
          _ ≤ ((1 / 4 : ℝ) * (J : ℝ) ^ K) * Real.log ω₀⁻¹ :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hJK_ge (by norm_num)) hlogω.le
      have hω_J_le : ω₀ ^ ((1 / 4 : ℝ) * (J : ℝ) ^ K) ≤ ε ^ 2 / D₁ := by
        have h1 : ω₀ ^ ((1 / 4 : ℝ) * (J : ℝ) ^ K) =
            Real.exp (-(((1 / 4 : ℝ) * (J : ℝ) ^ K) * Real.log ω₀⁻¹)) := by
          rw [Real.rpow_def_of_pos hp.ω₀_pos, Real.log_inv]
          ring_nf
        have h2 : ε ^ 2 / D₁ = Real.exp (-(2 * Real.log ε⁻¹ + Real.log D₁)) := by
          have hε2 : ε ^ 2 = Real.exp (-(2 * Real.log ε⁻¹)) := by
            rw [Real.log_inv ε, mul_neg, neg_neg,
              show (2 : ℝ) * Real.log ε = ((2 : ℕ) : ℝ) * Real.log ε by norm_num,
              Real.exp_nat_mul, Real.exp_log hε]
          rw [hε2, div_eq_mul_inv, neg_add, Real.exp_add]
          congr 1
          rw [Real.exp_neg, Real.exp_log (lt_of_lt_of_le zero_lt_one hD₁_ge1)]
        rw [h1, h2]
        exact Real.exp_le_exp.mpr (neg_le_neg hlog_ge)
      have hD1_bound : 4 * (1 + C') * M_Z * (1 - q₀)⁻¹ ≤ D₁ := le_max_right _ _
      have hfinal : 4 * (1 + C') * M_Z *
          ∑ j ∈ Finset.univ.filter (fun j : Fin d ↦ J ≤ j.1), ω₀ ^ (a j.1 / 2) ≤ ε ^ 2 := by
        calc 4 * (1 + C') * M_Z *
              ∑ j ∈ Finset.univ.filter (fun j : Fin d ↦ J ≤ j.1), ω₀ ^ (a j.1 / 2)
            ≤ 4 * (1 + C') * M_Z * (ω₀ ^ ((1 / 4 : ℝ) * (J : ℝ) ^ K) * (1 - q₀)⁻¹) :=
              mul_le_mul_of_nonneg_left hsum_tail_le (by positivity)
          _ = (4 * (1 + C') * M_Z * (1 - q₀)⁻¹) * ω₀ ^ ((1 / 4 : ℝ) * (J : ℝ) ^ K) := by ring
          _ ≤ D₁ * (ε ^ 2 / D₁) :=
              mul_le_mul hD1_bound hω_J_le (Real.rpow_pos_of_pos hp.ω₀_pos _).le
                (zero_le_one.trans hD₁_ge1)
          _ = ε ^ 2 := by field_simp [(lt_of_lt_of_le zero_lt_one hD₁_ge1).ne']
      linarith
    have hcut := expKorobov_cutoff_box_le hp hb_star hbi d hd hε (zero_le_one.trans hMZ_ge1)
      hR₀_pos J htrace hhead htail_J
    have hU1 : 1 ≤ max 1 (R₀ / a 0) := le_max_left _ _
    have hU_le : max 1 (R₀ / a 0) ≤ max 1 (C_R / a 0) * L := by
      refine max_le (one_le_mul_of_one_le_of_one_le (le_max_left _ _) hL_ge1) ?_
      calc R₀ / a 0
          = (C_R / a 0) * L := by dsimp [R₀]; ring
        _ ≤ max 1 (C_R / a 0) * L := mul_le_mul_of_nonneg_right (le_max_right _ _) hL_pos.le
    have hprod_le : (nVal : ℝ) ≤
        (3 * (max 1 (C_R / a 0)) ^ b_star⁻¹ * L ^ b_star⁻¹) ^ J := by
      have hterm : ∀ k ∈ Finset.univ.filter (fun k : Fin d ↦ k.1 < J),
          (max 1 (R₀ / a 0)) ^ (b k.1)⁻¹ ≤ (max 1 (C_R / a 0) * L) ^ b_star⁻¹ := fun k _ ↦ by
        have hb_inv : (b k.1)⁻¹ ≤ b_star⁻¹ := inv_anti₀ hb_star (hbi k.1)
        calc (max 1 (R₀ / a 0)) ^ (b k.1)⁻¹
            ≤ (max 1 (R₀ / a 0)) ^ b_star⁻¹ := Real.rpow_le_rpow_of_exponent_le hU1 hb_inv
          _ ≤ (max 1 (C_R / a 0) * L) ^ b_star⁻¹ :=
              Real.rpow_le_rpow (zero_le_one.trans hU1) hU_le (inv_nonneg.mpr hb_star.le)
      have hprod_U : ∏ k ∈ Finset.univ.filter (fun k : Fin d ↦ k.1 < J),
          (max 1 (R₀ / a 0)) ^ (b k.1)⁻¹ ≤ ((max 1 (C_R / a 0) * L) ^ b_star⁻¹) ^ J := by
        calc ∏ k ∈ Finset.univ.filter (fun k : Fin d ↦ k.1 < J),
                (max 1 (R₀ / a 0)) ^ (b k.1)⁻¹
            ≤ ∏ _k ∈ Finset.univ.filter (fun k : Fin d ↦ k.1 < J),
                (max 1 (C_R / a 0) * L) ^ b_star⁻¹ :=
              prod_finset_le_prod_finset_of_nonneg _
                (fun _ _ ↦ Real.rpow_nonneg (zero_le_one.trans hU1) _) hterm
          _ = ((max 1 (C_R / a 0) * L) ^ b_star⁻¹) ^
                (Finset.univ.filter (fun k : Fin d ↦ k.1 < J)).card := by simp
          _ ≤ ((max 1 (C_R / a 0) * L) ^ b_star⁻¹) ^ J := by
              refine pow_le_pow_right₀ ?_ ?_
              · exact Real.one_le_rpow
                  (one_le_mul_of_one_le_of_one_le (le_max_left _ _) hL_ge1)
                  (inv_nonneg.mpr hb_star.le)
              · calc (Finset.univ.filter (fun k : Fin d ↦ k.1 < J)).card
                    ≤ (Finset.range J).card :=
                      Finset.card_le_card_of_injOn Fin.val
                        (fun k hk ↦ Finset.mem_range.mpr (Finset.mem_filter.mp hk).2)
                        (fun _ _ _ _ h ↦ Fin.ext h)
                  _ = J := Finset.card_range J
      calc (nVal : ℝ)
          ≤ (3 : ℝ) ^ J * ∏ k ∈ Finset.univ.filter (fun k : Fin d ↦ k.1 < J),
              (max 1 (R₀ / a 0)) ^ (b k.1)⁻¹ := hcut
        _ ≤ (3 : ℝ) ^ J * ((max 1 (C_R / a 0) * L) ^ b_star⁻¹) ^ J :=
            mul_le_mul_of_nonneg_left hprod_U (by positivity)
        _ = (3 * (max 1 (C_R / a 0) * L) ^ b_star⁻¹) ^ J := by rw [← mul_pow]
        _ = (3 * (max 1 (C_R / a 0)) ^ b_star⁻¹ * L ^ b_star⁻¹) ^ J := by
            rw [Real.mul_rpow (zero_le_one.trans (le_max_left 1 (C_R / a 0))) hL_pos.le,
              ← mul_assoc]
    have hlog_n : Real.log (nVal : ℝ) ≤ (J : ℝ) * (C_3 + b_star⁻¹ * Real.log L) := by
      have hmax_pos : 0 < max 1 (C_R / a 0) := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
      have h1_pos : 0 < 3 * (max 1 (C_R / a 0)) ^ b_star⁻¹ :=
        mul_pos (by norm_num) (Real.rpow_pos_of_pos hmax_pos _)
      have h2_pos : 0 < L ^ b_star⁻¹ := Real.rpow_pos_of_pos hL_pos _
      have h1 : Real.log (nVal : ℝ) ≤
          (J : ℝ) * Real.log (3 * (max 1 (C_R / a 0)) ^ b_star⁻¹ * L ^ b_star⁻¹) := by
        have := Real.log_le_log (lt_of_lt_of_le zero_lt_one hn1) hprod_le
        rwa [Real.log_pow] at this
      have h2 : Real.log (3 * (max 1 (C_R / a 0)) ^ b_star⁻¹ * L ^ b_star⁻¹) =
          Real.log (3 * (max 1 (C_R / a 0)) ^ b_star⁻¹) + b_star⁻¹ * Real.log L := by
        rw [Real.log_mul h1_pos.ne' h2_pos.ne', Real.log_rpow hL_pos]
      have h3 : Real.log (3 * (max 1 (C_R / a 0)) ^ b_star⁻¹) ≤ C_3 := le_max_right _ _
      calc Real.log (nVal : ℝ)
          ≤ (J : ℝ) * (Real.log (3 * (max 1 (C_R / a 0)) ^ b_star⁻¹) + b_star⁻¹ * Real.log L) :=
            h2 ▸ h1
        _ ≤ (J : ℝ) * (C_3 + b_star⁻¹ * Real.log L) :=
            mul_le_mul_of_nonneg_left (add_le_add h3 le_rfl) (Nat.cast_nonneg J)
    have hα4 : 0 < α / 4 := div_pos hα (by norm_num)
    have hlogL_rpow : Real.log L ≤ (4 / α) * L ^ (α / 4) := by
      have h1 := expKorobov_log_le_inv_mul_rpow hL_pos hα4
      rwa [inv_div] at h1
    have hJ_rpow : (J : ℝ) ≤ C_J * L ^ (α / 4) := by
      calc (J : ℝ)
          ≤ C_J * L ^ K⁻¹ := hJ_le_pow
        _ ≤ C_J * L ^ (α / 4) :=
            mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow_of_exponent_le hL_ge1 hKinv_le_α4) hC_J_pos.le
    have hC3_rpow : C_3 + b_star⁻¹ * Real.log L ≤ (C_3 + b_star⁻¹ * (4 / α)) * L ^ (α / 4) := by
      have h1_le_Lα : 1 ≤ L ^ (α / 4) := Real.one_le_rpow hL_ge1 hα4.le
      calc C_3 + b_star⁻¹ * Real.log L
          ≤ C_3 * L ^ (α / 4) + b_star⁻¹ * ((4 / α) * L ^ (α / 4)) :=
            add_le_add (le_mul_of_one_le_right hC_3_nn h1_le_Lα)
              (mul_le_mul_of_nonneg_left hlogL_rpow (inv_nonneg.mpr hb_star.le))
        _ = (C_3 + b_star⁻¹ * (4 / α)) * L ^ (α / 4) := by ring
    calc Real.log (nVal : ℝ)
        ≤ (J : ℝ) * (C_3 + b_star⁻¹ * Real.log L) := hlog_n
      _ ≤ (C_J * L ^ (α / 4)) * ((C_3 + b_star⁻¹ * (4 / α)) * L ^ (α / 4)) :=
          mul_le_mul hJ_rpow hC3_rpow
            (add_nonneg hC_3_nn (mul_nonneg (inv_nonneg.mpr hb_star.le) (Real.log_nonneg hL_ge1)))
            (mul_nonneg hC_J_pos.le (Real.rpow_nonneg hL_pos.le _))
      _ = C_5 * (L ^ (α / 4) * L ^ (α / 4)) := by dsimp [C_5]; ring
      _ = C_5 * L ^ (α / 2) := by
          rw [← Real.rpow_add hL_pos, show α / 4 + α / 4 = α / 2 by ring]

private lemma expUWT_abs_of_tendsto {ω₀ : ℝ} {a b : ℕ → ℝ}
    (hp : IsExpKorobovParams ω₀ a b)
    (htend : Tendsto (fun j : ℕ ↦ Real.log (a j) / Real.log (j : ℝ)) atTop atTop) :
    let nAbs : ℕ → ℝ → ℕ := fun d ε ↦
      let _ := factExpKorobovPos hp d
      let _ := factExpKorobovSum hp d
      expKorobovWorstAll ω₀ a b ErrorCriterion.abs d ε
    IsExpUWT nAbs := by
  intro nAbs α β hα hβ δ hδ
  obtain ⟨C_5, hC_5_pos, hlog_bound_all⟩ := expUWT_abs_log_bound hp htend hα
  let L₀ : ℝ := max 1 ((2 * C_5 / δ) ^ (2 / α))
  have hL₀_ge1 : 1 ≤ L₀ := le_max_left _ _
  have hL₀_pos : 0 < L₀ := lt_of_lt_of_le zero_lt_one hL₀_ge1
  let M : ℝ := max (2 * Real.exp L₀) (2 * ((2 * C_5 * L₀ ^ (α / 2) / δ) ^ β⁻¹))
  refine ⟨M, fun d ε hd hε hε1 hlarge ↦ ?_⟩
  let L : ℝ := 1 + Real.log ε⁻¹
  have hL_ge1 : 1 ≤ L := by linarith [Real.log_nonneg ((one_le_inv₀ hε).mpr hε1.le)]
  have hL_pos : 0 < L := lt_of_lt_of_le zero_lt_one hL_ge1
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le zero_lt_one hd)
  let denom : ℝ := L ^ α + (d : ℝ) ^ β
  have hD_pos : 0 < denom := by positivity
  by_cases hn0 : nAbs d ε = 0
  · simp [hn0, hδ]
  · have hn1 : (1 : ℝ) ≤ (nAbs d ε : ℝ) :=
      Nat.one_le_cast.mpr (Nat.one_le_iff_ne_zero.mpr hn0)
    rw [abs_of_nonneg (div_nonneg (Real.log_nonneg hn1) hD_pos.le)]
    have hlog_le := hlog_bound_all d ε hd hε hε1
    by_cases hcase : L₀ ≤ L
    · have hLα_ge : (2 * C_5 / δ) ≤ L ^ (α / 2) := by
        have h1 : (2 * C_5 / δ) ^ (2 / α) ≤ L := (le_max_right _ _).trans hcase
        calc 2 * C_5 / δ
            = ((2 * C_5 / δ) ^ (2 / α)) ^ (α / 2) := by
              rw [← Real.rpow_mul (by positivity)]
              have hexp : (2 / α) * (α / 2) = 1 := by field_simp [hα.ne']
              rw [hexp, Real.rpow_one]
          _ ≤ L ^ (α / 2) := Real.rpow_le_rpow (by positivity) h1 (by positivity)
      have hdiv_le : C_5 * L ^ (α / 2) / denom ≤ δ / 2 := by
        have hdenom_ge : L ^ α ≤ denom := by
          dsimp [denom]
          linarith [Real.rpow_nonneg (Nat.cast_nonneg d) β]
        have hL_eq : L ^ α = L ^ (α / 2) * L ^ (α / 2) := by
          rw [← Real.rpow_add hL_pos, show α / 2 + α / 2 = α by ring]
        calc C_5 * L ^ (α / 2) / denom
            ≤ C_5 * L ^ (α / 2) / L ^ α :=
              div_le_div_of_nonneg_left (by positivity) (Real.rpow_pos_of_pos hL_pos α) hdenom_ge
          _ = C_5 / L ^ (α / 2) := by
              rw [hL_eq]
              field_simp [(Real.rpow_pos_of_pos hL_pos (α / 2)).ne']
          _ ≤ C_5 / (2 * C_5 / δ) :=
              div_le_div_of_nonneg_left hC_5_pos.le (by positivity) hLα_ge
          _ = δ / 2 := by field_simp [hC_5_pos.ne', hδ.ne']
      calc Real.log (nAbs d ε : ℝ) / denom
          ≤ C_5 * L ^ (α / 2) / denom := div_le_div_of_nonneg_right hlog_le hD_pos.le
        _ ≤ δ / 2 := hdiv_le
        _ < δ := half_lt_self hδ
    · push Not at hcase
      have hε_inv_lt : ε⁻¹ < Real.exp L₀ := by
        have hlog_lt : Real.log ε⁻¹ < L₀ := by linarith
        rw [← Real.exp_log (inv_pos.mpr hε)]
        exact Real.exp_lt_exp.mpr hlog_lt
      have h2exp_le_M : 2 * Real.exp L₀ ≤ M := le_max_left _ _
      have hd_large : ((2 * C_5 * L₀ ^ (α / 2) / δ) ^ β⁻¹) < (d : ℝ) := by
        have hM_right : 2 * ((2 * C_5 * L₀ ^ (α / 2) / δ) ^ β⁻¹) ≤ M := le_max_right _ _
        linarith
      have hdβ_gt : 2 * C_5 * L₀ ^ (α / 2) / δ < (d : ℝ) ^ β := by
        calc 2 * C_5 * L₀ ^ (α / 2) / δ
            = ((2 * C_5 * L₀ ^ (α / 2) / δ) ^ β⁻¹) ^ β :=
              (Real.rpow_inv_rpow (by positivity) hβ.ne').symm
          _ < (d : ℝ) ^ β := Real.rpow_lt_rpow (by positivity) hd_large hβ
      have hLα_lt : L ^ (α / 2) ≤ L₀ ^ (α / 2) :=
        Real.rpow_le_rpow hL_pos.le hcase.le (by positivity)
      have hdenom_gt : (d : ℝ) ^ β ≤ denom := by
        dsimp [denom]
        linarith [Real.rpow_pos_of_pos hL_pos α]
      calc Real.log (nAbs d ε : ℝ) / denom
          ≤ C_5 * L ^ (α / 2) / denom := div_le_div_of_nonneg_right hlog_le hD_pos.le
        _ ≤ C_5 * L₀ ^ (α / 2) / denom := by gcongr
        _ ≤ C_5 * L₀ ^ (α / 2) / (d : ℝ) ^ β :=
            div_le_div_of_nonneg_left (by positivity) (Real.rpow_pos_of_pos hd_pos β) hdenom_gt
        _ < C_5 * L₀ ^ (α / 2) / (2 * C_5 * L₀ ^ (α / 2) / δ) :=
            div_lt_div_of_pos_left (by positivity) (by positivity) hdβ_gt
        _ = δ / 2 := by
            field_simp [hC_5_pos.ne', (Real.rpow_pos_of_pos hL₀_pos (α / 2)).ne', hδ.ne']
        _ < δ := half_lt_self hδ

/-- **Theorem 5.5 (Part 2) / Theorem 5.7 (Part 1)**: for `ExpKorobovSpace d ω₀ a b` under either
`ABS` or `NOR`, `EXP-UWT` holds iff `(ln a_j) / (ln j) → ∞` as `j → ∞`. -/
theorem expKorobov_expUWT_iff {ω₀ : ℝ} {a b : ℕ → ℝ}
    (hp : IsExpKorobovParams ω₀ a b) :
    let nAbs : ℕ → ℝ → ℕ := fun d ε ↦
      let _ := factExpKorobovPos hp d
      let _ := factExpKorobovSum hp d
      expKorobovWorstAll ω₀ a b ErrorCriterion.abs d ε
    let nNor : ℕ → ℝ → ℕ := fun d ε ↦
      let _ := factExpKorobovPos hp d
      let _ := factExpKorobovSum hp d
      expKorobovWorstAll ω₀ a b ErrorCriterion.nor d ε
    let P : Prop := Tendsto (fun j : ℕ ↦ Real.log (a j) / Real.log (j : ℝ)) atTop atTop
    (IsExpUWT nAbs ↔ P) ∧ (IsExpUWT nNor ↔ P) := by
  intro nAbs nNor P
  have hP_to_abs : P → IsExpUWT nAbs := expUWT_abs_of_tendsto hp
  have habs_to_nor : IsExpUWT nAbs → IsExpUWT nNor :=
    fun h α β hα hβ ↦ expKorobov_expSTWT_nor_of_abs hp (h α β hα hβ)
  have hnor_to_P : IsExpUWT nNor → P := expUWT_nor_implies_tendsto hp
  exact ⟨⟨fun h ↦ hnor_to_P (habs_to_nor h), hP_to_abs⟩,
    ⟨hnor_to_P, fun h ↦ habs_to_nor (hP_to_abs h)⟩⟩

end ExpUWT

/-! ### 6. Part 3: Universal `EXP-(s, t)-WT` for `s > 0`, `t > 1` -/

section ExpSTWTGtOne

/-- **Theorem 5.5 (Part 3) / Theorem 5.7 (Part 2)**: for `ExpKorobovSpace d ω₀ a b` under either
`ABS` or `NOR`, `EXP-(s, t)-WT` holds for every `s > 0` and `t > 1`. -/
theorem expKorobov_expSTWT_gt_one {ω₀ : ℝ} {a b : ℕ → ℝ}
    (hp : IsExpKorobovParams ω₀ a b) (star : ErrorCriterion)
    {s t : ℝ} (hs : 0 < s) (ht : 1 < t) :
    let nAll : ℕ → ℝ → ℕ := fun d ε ↦
      let _ := factExpKorobovPos hp d
      let _ := factExpKorobovSum hp d
      expKorobovWorstAll ω₀ a b star d ε
    IsExpSTWT nAll s t := by
  suffices h_abs :
      let nAbs : ℕ → ℝ → ℕ := fun d ε ↦
        let _ := factExpKorobovPos hp d
        let _ := factExpKorobovSum hp d
        expKorobovWorstAll ω₀ a b ErrorCriterion.abs d ε
      IsExpSTWT nAbs s t by
    cases star with
    | abs => exact h_abs
    | nor => exact expKorobov_expSTWT_nor_of_abs hp h_abs
  intro nAbs
  obtain ⟨b_star, hb_star, hbi⟩ := hp.b_pos_inf
  let C₀ := tailGeomConst ω₀ (a 0) b_star
  let C' := tailGeomConst ω₀ (a 0 / 2) b_star
  have hC₀_nn : 0 ≤ C₀ := tailGeomConst_nonneg hp.ω₀_pos _ _
  have hC'_nn : 0 ≤ C' := tailGeomConst_nonneg hp.ω₀_pos _ _
  have hlogω : 0 < Real.log ω₀⁻¹ := Real.log_pos ((one_lt_inv₀ hp.ω₀_pos).mpr hp.ω₀_lt_one)
  let A₀ : ℝ := 2 * (1 + C₀)
  let K₁ : ℝ := max 2 (A₀ + 1 + Real.log (2 * (1 + C')))
  have hK₁_ge2 : 2 ≤ K₁ := le_max_left _ _
  let K_R : ℝ := 2 * K₁ / Real.log ω₀⁻¹
  have hK_R_pos : 0 < K_R := by positivity
  let C_2 : ℝ := max 1 (K_R / a 0)
  have hC_2_ge1 : 1 ≤ C_2 := le_max_left _ _
  let C_3 : ℝ := max 0 (Real.log (3 * C_2 ^ b_star⁻¹)) + b_star⁻¹ * Real.log 2
  have hC_3_nn : 0 ≤ C_3 := by
    have hlog2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
    positivity
  let γ : ℝ := max (1 / s) (1 / t)
  have hγ_pos : 0 < γ := lt_of_lt_of_le (one_div_pos.mpr hs) (le_max_left _ _)
  let η : ℝ := 1 - 1 / t
  have hη_pos : 0 < η := by
    have h1t : 1 / t < 1 := (div_lt_one (by linarith)).mpr ht
    linarith
  have hlog_bound : ∀ (d : ℕ) (ε : ℝ), 1 ≤ d → 0 < ε → ε < 1 →
      let U : ℝ := (1 + Real.log ε⁻¹) ^ s + (d : ℝ) ^ t
      Real.log (nAbs d ε : ℝ) ≤
        U ^ (1 / t) * (C_3 + b_star⁻¹ * γ * Real.log U) := by
    intro d ε hd hε hε1 U
    let _ := factExpKorobovPos hp d
    let _ := factExpKorobovSum hp d
    by_cases hn0 : nAbs d ε = 0
    · simp only [hn0, Nat.cast_zero, Real.log_zero]
      have hL : 0 < 1 + Real.log ε⁻¹ := by
        linarith [Real.log_nonneg ((one_le_inv₀ hε).mpr hε1.le)]
      have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le zero_lt_one hd)
      have hU_ge1 : 1 ≤ U := by
        have hd_ge1 : (1 : ℝ) ≤ (d : ℝ) := Nat.one_le_cast.mpr hd
        have hdt_ge1 : 1 ≤ (d : ℝ) ^ t := Real.one_le_rpow hd_ge1 (by linarith)
        dsimp [U]
        linarith [Real.rpow_nonneg hL.le s]
      have hlogU : 0 ≤ Real.log U := Real.log_nonneg hU_ge1
      exact mul_nonneg (Real.rpow_nonneg (zero_le_one.trans hU_ge1) _)
        (add_nonneg hC_3_nn
          (mul_nonneg (mul_nonneg (inv_nonneg.mpr hb_star.le) hγ_pos.le) hlogU))
    · have hn1 : (1 : ℝ) ≤ (nAbs d ε : ℝ) :=
        Nat.one_le_cast.mpr (Nat.one_le_iff_ne_zero.mpr hn0)
      have hL_ge1 : 1 ≤ 1 + Real.log ε⁻¹ := by
        linarith [Real.log_nonneg ((one_le_inv₀ hε).mpr hε1.le)]
      have hd_ge1 : (1 : ℝ) ≤ (d : ℝ) := Nat.one_le_cast.mpr hd
      have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le zero_lt_one hd)
      let W : ℝ := 1 + Real.log ε⁻¹ + (d : ℝ)
      have hW_ge2 : 2 ≤ W := by dsimp [W]; linarith
      let R : ℝ := K_R * W
      have hR_pos : 0 < R := mul_pos hK_R_pos (by linarith)
      let M : Fin d → ℕ := fun k ↦ Nat.floor ((R / a k.1) ^ (b k.1)⁻¹)
      have htrace_le : ∏ k : Fin d, ∑' m : ℤ, ω₀ ^ (a k.1 * |(m : ℝ)| ^ (b k.1)) ≤
          Real.exp (A₀ * (d : ℝ)) := by
        refine (prod_univ_trace_le_exp_sum hp hb_star hbi d).trans (Real.exp_le_exp.mpr ?_)
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        have hsum_le : ∑ k : Fin d, ω₀ ^ (a k.1) ≤ ∑ _k : Fin d, (1 : ℝ) :=
          Finset.sum_le_sum fun k _ ↦
            Real.rpow_le_one hp.ω₀_pos.le hp.ω₀_lt_one.le (hp.a_pos k.1).le
        simpa using hsum_le
      have htail_sum :
          (∑ j : Fin d, 2 * (1 + C') * ω₀ ^ ((a j.1 / 2) * (M j + 1 : ℝ) ^ (b j.1))) ≤
            2 * (1 + C') * (d : ℝ) * ω₀ ^ (R / 2) := by
        have hterm : ∀ j : Fin d,
            2 * (1 + C') * ω₀ ^ ((a j.1 / 2) * (M j + 1 : ℝ) ^ (b j.1)) ≤
              2 * (1 + C') * ω₀ ^ (R / 2) := fun j ↦ by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          have ha_j : 0 < a j.1 := hp.a_pos j.1
          have hb_j : 0 < b j.1 := hp.b_pos j.1
          have hlt : (R / a j.1) ^ (b j.1)⁻¹ < (M j : ℝ) + 1 := Nat.lt_floor_add_one _
          have hpow_ge : R / a j.1 ≤ (M j + 1 : ℝ) ^ (b j.1) := by
            calc R / a j.1
                = ((R / a j.1) ^ (b j.1)⁻¹) ^ (b j.1) :=
                  (Real.rpow_inv_rpow (div_nonneg hR_pos.le ha_j.le) hb_j.ne').symm
              _ ≤ (M j + 1 : ℝ) ^ (b j.1) :=
                  Real.rpow_le_rpow (Real.rpow_nonneg (div_nonneg hR_pos.le ha_j.le) _)
                    hlt.le hb_j.le
          have hexp_ge : R / 2 ≤ (a j.1 / 2) * (M j + 1 : ℝ) ^ (b j.1) := by
            calc R / 2
                = (a j.1 / 2) * (R / a j.1) := by field_simp [ha_j.ne']
              _ ≤ (a j.1 / 2) * (M j + 1 : ℝ) ^ (b j.1) :=
                  mul_le_mul_of_nonneg_left hpow_ge (half_pos ha_j).le
          exact rpow_le_rpow_of_le_one_of_le hp.ω₀_pos hp.ω₀_lt_one.le hexp_ge
        calc ∑ j : Fin d, 2 * (1 + C') * ω₀ ^ ((a j.1 / 2) * (M j + 1 : ℝ) ^ (b j.1))
            ≤ ∑ _j : Fin d, 2 * (1 + C') * ω₀ ^ (R / 2) := Finset.sum_le_sum fun j _ ↦ hterm j
          _ = 2 * (1 + C') * (d : ℝ) * ω₀ ^ (R / 2) := by simp [mul_assoc, mul_left_comm]
      have hbox_tail :
          (∏ k : Fin d, ∑' m : ℤ, ω₀ ^ (a k.1 * |(m : ℝ)| ^ (b k.1))) *
            (∑ j : Fin d, 2 * (1 + C') * ω₀ ^ ((a j.1 / 2) * (M j + 1 : ℝ) ^ (b j.1))) ≤
          (ε * criVal ErrorCriterion.abs
            (initialErr ℂ (periodicEmbeddingInfty d (expKorobovWeight d ω₀ a b)))) ^ 2 := by
        rw [criVal_abs, mul_one]
        have hlogd : Real.log (d : ℝ) ≤ (d : ℝ) :=
          (Real.log_le_sub_one_of_pos hd_pos).trans (by linarith)
        have hlogC' : Real.log (2 * (1 + C')) ≤ Real.log (2 * (1 + C')) * (d : ℝ) :=
          le_mul_of_one_le_right (Real.log_nonneg (by linarith)) hd_ge1
        have hexp_ge : 2 * Real.log ε⁻¹ + A₀ * (d : ℝ) + Real.log (2 * (1 + C')) +
            Real.log (d : ℝ) ≤ (R / 2) * Real.log ω₀⁻¹ := by
          have hR_eq : (R / 2) * Real.log ω₀⁻¹ = K₁ * W := by
            dsimp [R, K_R]
            calc (2 * K₁ / Real.log ω₀⁻¹ * W / 2) * Real.log ω₀⁻¹
                = (K₁ * W) * (Real.log ω₀⁻¹ / Real.log ω₀⁻¹) := by ring
              _ = K₁ * W := by rw [div_self hlogω.ne', mul_one]
          have h1 : 2 * Real.log ε⁻¹ ≤ K₁ * (1 + Real.log ε⁻¹) := by
            have hlogε_nn : 0 ≤ Real.log ε⁻¹ := Real.log_nonneg ((one_le_inv₀ hε).mpr hε1.le)
            nlinarith
          have h2 : (A₀ + 1 + Real.log (2 * (1 + C'))) * (d : ℝ) ≤ K₁ * (d : ℝ) :=
            mul_le_mul_of_nonneg_right (le_max_right _ _) hd_pos.le
          rw [hR_eq]
          dsimp [W]
          nlinarith
        have h_prod_eq : Real.exp (A₀ * (d : ℝ)) * (2 * (1 + C') * (d : ℝ)) * ω₀ ^ (R / 2) =
            Real.exp (A₀ * (d : ℝ) + Real.log (2 * (1 + C')) + Real.log (d : ℝ) -
              (R / 2) * Real.log ω₀⁻¹) := by
          have h1 :
              2 * (1 + C') * (d : ℝ) = Real.exp (Real.log (2 * (1 + C')) + Real.log (d : ℝ)) := by
            rw [Real.exp_add, Real.exp_log (by positivity), Real.exp_log hd_pos]
          have h2 : ω₀ ^ (R / 2) = Real.exp (-((R / 2) * Real.log ω₀⁻¹)) := by
            rw [Real.rpow_def_of_pos hp.ω₀_pos, Real.log_inv]
            ring_nf
          rw [h1, h2, ← Real.exp_add, ← Real.exp_add]
          congr 1
          ring
        have hε_eq : ε ^ 2 = Real.exp (-(2 * Real.log ε⁻¹)) := by
          rw [Real.log_inv ε, mul_neg, neg_neg,
            show (2 : ℝ) * Real.log ε = ((2 : ℕ) : ℝ) * Real.log ε by norm_num,
            Real.exp_nat_mul, Real.exp_log hε]
        have hbound_exp : Real.exp (A₀ * (d : ℝ)) * (2 * (1 + C') * (d : ℝ)) * ω₀ ^ (R / 2) ≤
            ε ^ 2 := by
          rw [h_prod_eq, hε_eq]
          exact Real.exp_le_exp.mpr (by linarith)
        have hsum_nn : 0 ≤ ∑ j : Fin d, 2 * (1 + C') *
            ω₀ ^ ((a j.1 / 2) * (M j + 1 : ℝ) ^ (b j.1)) :=
          Finset.sum_nonneg fun j _ ↦
            mul_nonneg (by linarith) (Real.rpow_pos_of_pos hp.ω₀_pos _).le
        calc (∏ k : Fin d, ∑' m : ℤ, ω₀ ^ (a k.1 * |(m : ℝ)| ^ (b k.1))) *
              (∑ j : Fin d, 2 * (1 + C') * ω₀ ^ ((a j.1 / 2) * (M j + 1 : ℝ) ^ (b j.1)))
            ≤ Real.exp (A₀ * (d : ℝ)) * (2 * (1 + C') * (d : ℝ) * ω₀ ^ (R / 2)) :=
              mul_le_mul htrace_le htail_sum hsum_nn (Real.exp_pos _).le
          _ = Real.exp (A₀ * (d : ℝ)) * (2 * (1 + C') * (d : ℝ)) * ω₀ ^ (R / 2) := by ring
          _ ≤ ε ^ 2 := hbound_exp
      have hbox := expKorobov_box_upper_bound hp hb_star hbi d hd ErrorCriterion.abs hε M hbox_tail
      have hbox_real : (nAbs d ε : ℝ) ≤ ∏ k : Fin d, (2 * (M k : ℝ) + 1) := by
        exact_mod_cast hbox
      have hW_ge1 : 1 ≤ W := by linarith
      have hR_le_C2W : max 1 (R / a 0) ≤ C_2 * W := by
        refine max_le (one_le_mul_of_one_le_of_one_le hC_2_ge1 hW_ge1) ?_
        calc R / a 0
            = (K_R / a 0) * W := by dsimp [R]; ring
          _ ≤ C_2 * W := mul_le_mul_of_nonneg_right (le_max_right _ _) (by linarith)
      have hterm_prod : ∀ k : Fin d, (2 * (M k : ℝ) + 1) ≤ 3 * (C_2 * W) ^ b_star⁻¹ := fun k ↦ by
        have ha_k : 0 < a k.1 := hp.a_pos k.1
        have hle1 : R / a k.1 ≤ C_2 * W := by
          calc R / a k.1
              ≤ R / a 0 :=
                div_le_div_of_nonneg_left hR_pos.le hp.a_zero_pos (hp.a_mono (Nat.zero_le _))
            _ ≤ max 1 (R / a 0) := le_max_right _ _
            _ ≤ C_2 * W := hR_le_C2W
        have h1 : (2 * (M k : ℝ) + 1) ≤ 3 * (C_2 * W) ^ (b k.1)⁻¹ :=
          two_mul_floor_add_one_le (div_nonneg hR_pos.le ha_k.le) (hp.b_pos k.1)
            (one_le_mul_of_one_le_of_one_le hC_2_ge1 hW_ge1) hle1
        have h2 : (C_2 * W) ^ (b k.1)⁻¹ ≤ (C_2 * W) ^ b_star⁻¹ :=
          Real.rpow_le_rpow_of_exponent_le (one_le_mul_of_one_le_of_one_le hC_2_ge1 hW_ge1)
            (inv_anti₀ hb_star (hbi k.1))
        linarith
      have hn_pow : (nAbs d ε : ℝ) ≤ (3 * C_2 ^ b_star⁻¹ * W ^ b_star⁻¹) ^ d := by
        calc (nAbs d ε : ℝ)
            ≤ ∏ k : Fin d, (2 * (M k : ℝ) + 1) := hbox_real
          _ ≤ ∏ _k : Fin d, (3 * (C_2 * W) ^ b_star⁻¹) :=
              prod_finset_le_prod_finset_of_nonneg Finset.univ (fun _ _ ↦ by positivity)
                (fun k _ ↦ hterm_prod k)
          _ = (3 * (C_2 * W) ^ b_star⁻¹) ^ d := by simp
          _ = (3 * C_2 ^ b_star⁻¹ * W ^ b_star⁻¹) ^ d := by
              rw [Real.mul_rpow (by linarith) (by linarith)]
              ring_nf
      have hlog_W : Real.log (nAbs d ε : ℝ) ≤
          (d : ℝ) * (max 0 (Real.log (3 * C_2 ^ b_star⁻¹)) + b_star⁻¹ * Real.log W) := by
        have h1 : Real.log (nAbs d ε : ℝ) ≤
            (d : ℝ) * Real.log (3 * C_2 ^ b_star⁻¹ * W ^ b_star⁻¹) := by
          have := Real.log_le_log (lt_of_lt_of_le zero_lt_one hn1) hn_pow
          rwa [Real.log_pow] at this
        have h2 : Real.log (3 * C_2 ^ b_star⁻¹ * W ^ b_star⁻¹) =
            Real.log (3 * C_2 ^ b_star⁻¹) + b_star⁻¹ * Real.log W := by
          rw [Real.log_mul (by positivity) (by positivity), Real.log_rpow (by linarith)]
        have h3 : Real.log (3 * C_2 ^ b_star⁻¹) ≤ max 0 (Real.log (3 * C_2 ^ b_star⁻¹)) :=
          le_max_right _ _
        calc Real.log (nAbs d ε : ℝ)
            ≤ (d : ℝ) * (Real.log (3 * C_2 ^ b_star⁻¹) + b_star⁻¹ * Real.log W) := h2 ▸ h1
          _ ≤ (d : ℝ) * (max 0 (Real.log (3 * C_2 ^ b_star⁻¹)) + b_star⁻¹ * Real.log W) :=
              mul_le_mul_of_nonneg_left (by linarith) hd_pos.le
      have hU_ge1 : 1 ≤ U := by
        have hdt_ge1 : 1 ≤ (d : ℝ) ^ t := Real.one_le_rpow hd_ge1 (by linarith)
        dsimp [U]
        linarith [Real.rpow_nonneg (by linarith : 0 ≤ 1 + Real.log ε⁻¹) s]
      have hd_le_Ut : (d : ℝ) ≤ U ^ (1 / t) := by
        have hdt_le : (d : ℝ) ^ t ≤ U := by
          dsimp [U]
          linarith [Real.rpow_nonneg (by linarith : 0 ≤ 1 + Real.log ε⁻¹) s]
        calc (d : ℝ)
            = ((d : ℝ) ^ t) ^ (1 / t) := by
              rw [← Real.rpow_mul hd_pos.le]
              have hexp : t * (1 / t) = 1 := by field_simp [(by linarith : t ≠ 0)]
              rw [hexp, Real.rpow_one]
          _ ≤ U ^ (1 / t) := Real.rpow_le_rpow (Real.rpow_pos_of_pos hd_pos t).le hdt_le
                (one_div_pos.mpr (by linarith)).le
      have hL_le_Us : 1 + Real.log ε⁻¹ ≤ U ^ (1 / s) := by
        have hLs_le : (1 + Real.log ε⁻¹) ^ s ≤ U := by
          dsimp [U]
          linarith [Real.rpow_nonneg hd_pos.le t]
        calc 1 + Real.log ε⁻¹
            = ((1 + Real.log ε⁻¹) ^ s) ^ (1 / s) := by
              rw [← Real.rpow_mul (by linarith)]
              have hexp : s * (1 / s) = 1 := by field_simp [hs.ne']
              rw [hexp, Real.rpow_one]
          _ ≤ U ^ (1 / s) := Real.rpow_le_rpow (by positivity) hLs_le (one_div_pos.mpr hs).le
      have hW_le_U : W ≤ 2 * U ^ γ := by
        have h1 : 1 + Real.log ε⁻¹ ≤ U ^ γ :=
          hL_le_Us.trans (Real.rpow_le_rpow_of_exponent_le hU_ge1 (le_max_left _ _))
        have h2 : (d : ℝ) ≤ U ^ γ :=
          hd_le_Ut.trans (Real.rpow_le_rpow_of_exponent_le hU_ge1 (le_max_right _ _))
        dsimp [W]
        linarith
      have hlogW_le : Real.log W ≤ Real.log 2 + γ * Real.log U := by
        have h1 : Real.log W ≤ Real.log (2 * U ^ γ) :=
          Real.log_le_log (by linarith) hW_le_U
        have h2 : Real.log (2 * U ^ γ) = Real.log 2 + γ * Real.log U := by
          rw [Real.log_mul (by norm_num) (by positivity), Real.log_rpow (by linarith)]
        exact h2 ▸ h1
      calc Real.log (nAbs d ε : ℝ)
          ≤ (d : ℝ) * (max 0 (Real.log (3 * C_2 ^ b_star⁻¹)) + b_star⁻¹ * Real.log W) := hlog_W
        _ ≤ (d : ℝ) * (max 0 (Real.log (3 * C_2 ^ b_star⁻¹)) +
              b_star⁻¹ * (Real.log 2 + γ * Real.log U)) := by
            gcongr
        _ = (d : ℝ) * (C_3 + b_star⁻¹ * γ * Real.log U) := by dsimp [C_3]; ring
        _ ≤ U ^ (1 / t) * (C_3 + b_star⁻¹ * γ * Real.log U) := by
            refine mul_le_mul_of_nonneg_right hd_le_Ut ?_
            have hlogU : 0 ≤ Real.log U := Real.log_nonneg hU_ge1
            exact add_nonneg hC_3_nn
              (mul_nonneg (mul_nonneg (inv_nonneg.mpr hb_star.le) hγ_pos.le) hlogU)
  intro δ hδ
  let C_4 : ℝ := C_3 + b_star⁻¹ * γ * (2 / η)
  have hC_4_pos : 0 < C_4 := by
    have h1 : 0 < b_star⁻¹ * γ * (2 / η) := by positivity
    linarith
  let U₀ : ℝ := max 1 ((2 * C_4 / δ) ^ (2 / η))
  have hU₀_ge1 : 1 ≤ U₀ := le_max_left _ _
  let M : ℝ := max (2 * Real.exp (U₀ ^ (1 / s))) (2 * U₀ ^ (1 / t))
  refine ⟨M, fun d ε hd hε hε1 hlarge ↦ ?_⟩
  let _ := factExpKorobovPos hp d
  let _ := factExpKorobovSum hp d
  let U : ℝ := (1 + Real.log ε⁻¹) ^ s + (d : ℝ) ^ t
  have hL_ge1 : 1 ≤ 1 + Real.log ε⁻¹ := by
    linarith [Real.log_nonneg ((one_le_inv₀ hε).mpr hε1.le)]
  have hd_ge1 : (1 : ℝ) ≤ (d : ℝ) := Nat.one_le_cast.mpr hd
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le zero_lt_one hd)
  have hU_ge1 : 1 ≤ U := by
    have hdt : 1 ≤ (d : ℝ) ^ t := Real.one_le_rpow hd_ge1 (by linarith)
    dsimp [U]
    linarith [Real.rpow_nonneg (by linarith : 0 ≤ 1 + Real.log ε⁻¹) s]
  have hU_pos : 0 < U := lt_of_lt_of_le zero_lt_one hU_ge1
  have hU_large : U₀ ≤ U := by
    by_cases hcase : Real.exp (U₀ ^ (1 / s)) ≤ ε⁻¹
    · have hlog_ge : U₀ ^ (1 / s) ≤ Real.log ε⁻¹ := by
        have h1 := Real.log_le_log (Real.exp_pos _) hcase
        rwa [Real.log_exp] at h1
      have hLs : U₀ ≤ (1 + Real.log ε⁻¹) ^ s := by
        calc U₀
            = (U₀ ^ (1 / s)) ^ s := by
              rw [← Real.rpow_mul (by linarith)]
              have hexp : (1 / s) * s = 1 := by field_simp [hs.ne']
              rw [hexp, Real.rpow_one]
          _ ≤ (1 + Real.log ε⁻¹) ^ s := Real.rpow_le_rpow (by positivity) (by linarith) hs.le
      dsimp [U]
      linarith [Real.rpow_nonneg hd_pos.le t]
    · push Not at hcase
      have hM_left : 2 * Real.exp (U₀ ^ (1 / s)) ≤ M := le_max_left _ _
      have hM_right : 2 * U₀ ^ (1 / t) ≤ M := le_max_right _ _
      have hd_ge : U₀ ^ (1 / t) ≤ (d : ℝ) := by linarith
      have hdt : U₀ ≤ (d : ℝ) ^ t := by
        calc U₀
            = (U₀ ^ (1 / t)) ^ t := by
              rw [← Real.rpow_mul (by linarith)]
              have hexp : (1 / t) * t = 1 := by field_simp [(by linarith : t ≠ 0)]
              rw [hexp, Real.rpow_one]
          _ ≤ (d : ℝ) ^ t := Real.rpow_le_rpow (by positivity) hd_ge (by linarith)
      dsimp [U]
      linarith [Real.rpow_nonneg (by linarith : 0 ≤ 1 + Real.log ε⁻¹) s]
  by_cases hn0 : nAbs d ε = 0
  · simp [hn0, hδ]
  · have hn1 : (1 : ℝ) ≤ (nAbs d ε : ℝ) :=
      Nat.one_le_cast.mpr (Nat.one_le_iff_ne_zero.mpr hn0)
    rw [abs_of_nonneg (div_nonneg (Real.log_nonneg hn1) hU_pos.le)]
    have hlogU_rpow : Real.log U ≤ (2 / η) * U ^ (η / 2) := by
      have h1 := expKorobov_log_le_inv_mul_rpow hU_pos (show 0 < η / 2 by positivity)
      rwa [inv_div] at h1
    have hUη_ge1 : 1 ≤ U ^ (η / 2) := Real.one_le_rpow hU_ge1 (by positivity)
    have hC3_le : C_3 ≤ C_3 * U ^ (η / 2) := le_mul_of_one_le_right hC_3_nn hUη_ge1
    have hbr_le : C_3 + b_star⁻¹ * γ * Real.log U ≤ C_4 * U ^ (η / 2) := by
      calc C_3 + b_star⁻¹ * γ * Real.log U
          ≤ C_3 * U ^ (η / 2) + b_star⁻¹ * γ * ((2 / η) * U ^ (η / 2)) := by gcongr
        _ = C_4 * U ^ (η / 2) := by dsimp [C_4]; ring
    have hnum_le : Real.log (nAbs d ε : ℝ) ≤ C_4 * U ^ (1 / t + η / 2) := by
      calc Real.log (nAbs d ε : ℝ)
          ≤ U ^ (1 / t) * (C_3 + b_star⁻¹ * γ * Real.log U) := hlog_bound d ε hd hε hε1
        _ ≤ U ^ (1 / t) * (C_4 * U ^ (η / 2)) :=
            mul_le_mul_of_nonneg_left hbr_le (Real.rpow_pos_of_pos hU_pos _).le
        _ = C_4 * (U ^ (1 / t) * U ^ (η / 2)) := by ring
        _ = C_4 * U ^ (1 / t + η / 2) := by rw [← Real.rpow_add hU_pos]
    have hU_pow : U ^ (η / 2) ≥ 2 * C_4 / δ := by
      have h1 : (2 * C_4 / δ) ^ (2 / η) ≤ U := (le_max_right _ _).trans hU_large
      calc 2 * C_4 / δ
          = ((2 * C_4 / δ) ^ (2 / η)) ^ (η / 2) := by
            rw [← Real.rpow_mul (by positivity)]
            have hexp : (2 / η) * (η / 2) = 1 := by field_simp [hη_pos.ne']
            rw [hexp, Real.rpow_one]
        _ ≤ U ^ (η / 2) := Real.rpow_le_rpow (by positivity) h1 (by positivity)
    have hU_eq : U = U ^ (1 / t + η / 2) * U ^ (η / 2) := by
      rw [← Real.rpow_add hU_pos]
      have hexp : 1 / t + η / 2 + η / 2 = 1 := by dsimp [η]; ring
      rw [hexp, Real.rpow_one]
    calc Real.log (nAbs d ε : ℝ) / U
        ≤ (C_4 * U ^ (1 / t + η / 2)) / U := div_le_div_of_nonneg_right hnum_le hU_pos.le
      _ = C_4 / U ^ (η / 2) := by
          have hpow_ne : U ^ (1 / t + η / 2) ≠ 0 := (Real.rpow_pos_of_pos hU_pos _).ne'
          calc (C_4 * U ^ (1 / t + η / 2)) / U
              = (C_4 * U ^ (1 / t + η / 2)) / (U ^ (1 / t + η / 2) * U ^ (η / 2)) := by
                conv_lhs => rhs; rw [hU_eq]
            _ = (C_4 / U ^ (η / 2)) * (U ^ (1 / t + η / 2) / U ^ (1 / t + η / 2)) := by ring
            _ = C_4 / U ^ (η / 2) := by rw [div_self hpow_ne, mul_one]
      _ ≤ C_4 / (2 * C_4 / δ) := div_le_div_of_nonneg_left hC_4_pos.le (by positivity) hU_pow
      _ = δ / 2 := by field_simp [hC_4_pos.ne', hδ.ne']
      _ < δ := half_lt_self hδ

end ExpSTWTGtOne

end Papers.arxiv_2304_14748
