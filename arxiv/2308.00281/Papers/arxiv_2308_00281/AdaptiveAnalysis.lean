module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xilin Zhang, Wang Chi Cheung, "Online
   Stochastic Allocation of Reusable Resources", arXiv:2308.00281,
   https://arxiv.org/abs/2308.00281. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2308_00281.AdaptiveCarryover

import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Multi-Stage Online Adaptive Algorithm Guarantee (Lemma 3.5 & Theorem 1)

Formalizes Lemma 3.5 (`\label{olem:3.5}`, lines 335–342 & 834), Theorem 1 (`\label{othm:main}`,
lines 203–208), and the bounded-support remark (lines 191 & 209) of Zhang and Cheung
(`arXiv:2308.00281`) for the capacity-guarded online adaptive weighing algorithm
`adaptiveSafePolicy`.

## Main declarations

- `adaptive_total_reward_bound`: Lemma 3.5, establishing certainty `(IP-C)`
  resource capacity feasibility and high-probability (`\ge 1 - \epsilon (1 + \epsilon)^\delta`)
  total reward at least `T \tilde{\lambda}^* (1 - 36 \epsilon) - \bar{d}(\delta) w_{\max} l` for
  every reward type `i \in \mathcal{I}_r`.
- `adaptive_near_optimal_reward`: Theorem 1, combining Lemma 3.2
  (`lpssOptVal_bounds`) and Lemma 3.5 (`adaptive_total_reward_bound`) to guarantee total reward
  at least `(1 - \delta / \gamma) T \lambda^* (1 - 36 \epsilon) - \bar{d}(\delta) w_{\max}
  (1 + l)` for every `i \in \mathcal{I}_r` with probability at least
  `1 - \epsilon (1 + \epsilon)^\delta`, without knowing the arrival distribution `p`.
- `adaptive_near_optimal_reward_bounded_support`: bounded-support specialization (`\delta = 0`,
  `\bar{d}(0) = d_{\mathrm{UB}}`) achieving `T \lambda^* (1 - 36 \epsilon) - d_{\mathrm{UB}}
  w_{\max} (1 + l)` with probability at least `1 - \epsilon`.

## Source correspondence

- `ieee_revision.tex`:
  - Section 3 (`\label{othm:main}`, lines 203–209): `adaptive_near_optimal_reward`,
    `adaptive_near_optimal_reward_bounded_support`.
  - Section 3 & Appendix C (`\label{olem:3.5}`, lines 335–342 & 834):
    `adaptive_total_reward_bound`.
-/

public section

namespace Papers.arxiv_2308_00281

open MeasureTheory ProbabilityTheory TauCeti.Probability

section AdaptiveMultiStageAnalysis

variable {Ir Ic J K : Type*} [Fintype Ir] [Fintype Ic] [Fintype J] [Fintype K]

/-! ### Concentration Radii Bounds & Stage Failure Probability -/

private lemma adaptive_schedule_facts [Nonempty Ir] [Nonempty Ic]
    (M : ReusableResourceModel Ir Ic J K) (S : StageSchedule M.T) :
    let NI := ((Fintype.card Ir + Fintype.card Ic : ℕ) : ℝ)
    (0 : ℝ) < (M.T : ℝ) ∧ (0 : ℝ) < (S.l : ℝ) ∧ (1 : ℝ) ≤ (S.l : ℝ) ∧
    (S.l : ℝ) ≤ (M.T : ℝ) ∧ (2 : ℝ) ≤ NI ∧ 0 < NI ∧
    0 < Real.log (8 * NI * (M.T : ℝ) / S.eps) := by
  intro NI
  have hT_pos : (0 : ℝ) < (M.T : ℝ) := by exact_mod_cast M.hT
  have hl_pos : (0 : ℝ) < (S.l : ℝ) := by
    exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one S.hl
  have hl1 : (1 : ℝ) ≤ (S.l : ℝ) := by exact_mod_cast S.hl
  have hl_le_T : (S.l : ℝ) ≤ (M.T : ℝ) := by
    have hlt : S.l ≤ 2 ^ S.l := Nat.lt_two_pow_self.le
    have hle : S.l ≤ M.T := by
      have := S.htBase; have := S.hT_eq
      calc S.l ≤ 2 ^ S.l := hlt
        _ ≤ S.tBase * 2 ^ S.l := Nat.le_mul_of_pos_left _ (by omega)
        _ = M.T := S.hT_eq.symm
    exact_mod_cast hle
  have hNI_ge : (2 : ℝ) ≤ NI := by
    have : 2 ≤ Fintype.card Ir + Fintype.card Ic := Nat.add_le_add Fintype.card_pos Fintype.card_pos
    dsimp only [NI]; exact_mod_cast this
  have hNI_pos : 0 < NI := by linarith
  have hL_pos : 0 < Real.log (8 * NI * (M.T : ℝ) / S.eps) := by
    refine Real.log_pos ((one_lt_div S.eps_pos).mpr ?_)
    have hT1 : (1 : ℝ) ≤ (M.T : ℝ) := by exact_mod_cast M.hT
    nlinarith [S.eps_le_half]
  exact ⟨hT_pos, hl_pos, hl1, hl_le_T, hNI_ge, hNI_pos, hL_pos⟩

private lemma adaptive_gamma_scale_facts [Nonempty Ir] [Nonempty Ic]
    (M : ReusableResourceModel Ir Ic J K) (S : StageSchedule M.T) {γ : ℝ}
    (hγ_scale : 1280 *
        Real.log (8 * ((Fintype.card Ir + Fintype.card Ic : ℕ) : ℝ) * (M.T : ℝ) / S.eps) /
        S.eps ^ 2 ≤ γ) :
    let NI := ((Fintype.card Ir + Fintype.card Ic : ℕ) : ℝ)
    0 < γ ∧ 1280 * Real.log (8 * NI * (M.T : ℝ) / S.eps) ≤ S.eps ^ 2 * γ := by
  intro NI
  obtain ⟨_, _, _, _, _, _, hL_pos⟩ := adaptive_schedule_facts M S
  let L := Real.log (8 * NI * (M.T : ℝ) / S.eps)
  have hγ_pos : 0 < γ := by
    have h1 : 0 < 1280 * L / S.eps ^ 2 :=
      div_pos (mul_pos (by norm_num) hL_pos) (sq_pos_of_pos S.eps_pos)
    linarith
  have h1280L : 1280 * L ≤ S.eps ^ 2 * γ := by
    have hmul := mul_le_mul_of_nonneg_right hγ_scale (sq_nonneg S.eps)
    have hcancel : (1280 * L / S.eps ^ 2) * S.eps ^ 2 = 1280 * L := by
      field_simp [S.eps_pos.ne']
    linarith
  exact ⟨hγ_pos, h1280L⟩

private lemma adaptive_epsX_bounds [Nonempty Ir] [Nonempty Ic]
    (M : ReusableResourceModel Ir Ic J K) (S : StageSchedule M.T)
    (hγ_scale : 1280 *
        Real.log (8 * ((Fintype.card Ir + Fintype.card Ic : ℕ) : ℝ) * (M.T : ℝ) / S.eps) /
        S.eps ^ 2 ≤ gammaParam M) :
    let NI := ((Fintype.card Ir + Fintype.card Ic : ℕ) : ℝ)
    let η := (S.eps / (8 * NI * (S.l : ℝ))) ^ 4
    (∀ r : ℕ, epsX M S η r ≤ (1 / 4 : ℝ) * Real.sqrt (S.eps / (2 ^ r : ℝ))) ∧
    (∀ r : ℕ, epsX M S η r ≤ 1 / 6) := by
  intro NI η
  let γ := gammaParam M
  let L := Real.log (8 * NI * (M.T : ℝ) / S.eps)
  obtain ⟨hT_pos, hl_pos, _, hl_le_T, _, hNI_pos, _⟩ := adaptive_schedule_facts M S
  obtain ⟨hγ_pos, h1280L⟩ := adaptive_gamma_scale_facts M S hγ_scale
  have hη0 : 0 < η := by
    dsimp only [η]
    exact pow_pos (div_pos S.eps_pos (mul_pos (mul_pos (by norm_num) hNI_pos) hl_pos)) 4
  have hlog2NI : Real.log (2 * NI / η) ≤ 5 * L := by
    have harg1 : 2 * NI / η ≤ 2 * NI * (S.l : ℝ) / η := by
      have hl1 : (1 : ℝ) ≤ (S.l : ℝ) := by exact_mod_cast S.hl
      exact div_le_div_of_nonneg_right (le_mul_of_one_le_right (by linarith) hl1) hη0.le
    have harg2 : 2 * NI * (S.l : ℝ) / η ≤ (8 * NI * (M.T : ℝ) / S.eps) ^ 5 := by
      dsimp only [η]
      have h1 : 2 * NI * (S.l : ℝ) / (S.eps / (8 * NI * (S.l : ℝ))) ^ 4 =
          (2 * NI * (S.l : ℝ)) * (8 * NI * (S.l : ℝ) / S.eps) ^ 4 := by
        field_simp [S.eps_pos.ne', hNI_pos.ne', hl_pos.ne']
      have hden_pos : 0 < (S.eps : ℝ) := S.eps_pos
      have hnum1 : 0 ≤ 8 * NI * (S.l : ℝ) / S.eps :=
        div_nonneg (mul_nonneg (mul_nonneg (by norm_num) hNI_pos.le) hl_pos.le) hden_pos.le
      have hsub : 8 * NI * (S.l : ℝ) / S.eps ≤ 8 * NI * (M.T : ℝ) / S.eps :=
        div_le_div_of_nonneg_right (by gcongr) hden_pos.le
      rw [h1, pow_succ' _ 4]
      refine mul_le_mul ?_ (pow_le_pow_left₀ hnum1 hsub 4)
        (pow_nonneg hnum1 4) (div_nonneg (mul_nonneg (mul_nonneg (by norm_num) hNI_pos.le)
          hT_pos.le) hden_pos.le)
      rw [le_div_iff₀ S.eps_pos]
      calc (2 * NI * (S.l : ℝ)) * S.eps
          ≤ (2 * NI * (M.T : ℝ)) * (1 / 2) :=
            mul_le_mul (by gcongr) S.eps_le_half S.eps_pos.le (by positivity)
        _ = NI * (M.T : ℝ) := by ring
        _ ≤ 8 * NI * (M.T : ℝ) := by nlinarith [mul_nonneg hNI_pos.le hT_pos.le]
    have h2NI_pos : 0 < 2 * NI / η := div_pos (mul_pos (by norm_num) hNI_pos) hη0
    calc Real.log (2 * NI / η) ≤ Real.log ((8 * NI * (M.T : ℝ) / S.eps) ^ 5) :=
          Real.log_le_log h2NI_pos (harg1.trans harg2)
      _ = 5 * L := by rw [Real.log_pow]; norm_cast
  have hinside : ∀ r : ℕ, 4 * (M.T : ℝ) * Real.log (2 * NI / η) / ((S.prevLen r : ℝ) * γ) ≤
      (1 / 32 : ℝ) * (S.eps / (2 ^ r : ℝ)) := by
    intro r
    have hlen_ge : S.eps * (M.T : ℝ) * (2 ^ r : ℝ) / 2 ≤ (S.prevLen r : ℝ) := by
      have h2r : (S.stageLen r : ℝ) ≤ 2 * (S.prevLen r : ℝ) := by
        exact_mod_cast S.stageLen_le_two_mul_prevLen r
      linarith [S.stageLen_eq_eps_mul r]
    have hprev_pos : (0 : ℝ) < (S.prevLen r : ℝ) := by exact_mod_cast S.prevLen_pos r
    rw [show (1 / 32 : ℝ) * (S.eps / (2 ^ r : ℝ)) = S.eps / (32 * (2 ^ r : ℝ)) by ring,
      div_le_div_iff₀ (mul_pos hprev_pos hγ_pos) (by positivity)]
    calc 4 * (M.T : ℝ) * Real.log (2 * NI / η) * (32 * (2 ^ r : ℝ))
        ≤ 4 * (M.T : ℝ) * (5 * L) * (32 * (2 ^ r : ℝ)) := by gcongr
      _ = (M.T : ℝ) * (2 ^ r : ℝ) * (640 * L) := by ring
      _ ≤ (M.T : ℝ) * (2 ^ r : ℝ) * (S.eps ^ 2 * γ / 2) := by
          have : 640 * L ≤ S.eps ^ 2 * γ / 2 := by dsimp only [γ]; linarith [h1280L]
          gcongr
      _ = S.eps * ((S.eps * (M.T : ℝ) * (2 ^ r : ℝ) / 2) * γ) := by ring
      _ ≤ S.eps * ((S.prevLen r : ℝ) * γ) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hlen_ge hγ_pos.le) S.eps_pos.le
  refine ⟨fun r ↦ ?_, fun r ↦ ?_⟩
  · rw [epsX_def]
    change Real.sqrt (4 * (M.T : ℝ) * Real.log (2 * NI / η) / ((S.prevLen r : ℝ) * γ)) ≤ _
    calc Real.sqrt (4 * (M.T : ℝ) * Real.log (2 * NI / η) / ((S.prevLen r : ℝ) * γ))
        ≤ Real.sqrt ((1 / 32 : ℝ) * (S.eps / (2 ^ r : ℝ))) := Real.sqrt_le_sqrt (hinside r)
      _ ≤ Real.sqrt ((1 / 4 : ℝ) ^ 2 * (S.eps / (2 ^ r : ℝ))) := by
          refine Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right (by norm_num) ?_)
          exact div_nonneg S.eps_pos.le (by positivity)
      _ = (1 / 4 : ℝ) * Real.sqrt (S.eps / (2 ^ r : ℝ)) := by
          rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
  · rw [epsX_def]
    change Real.sqrt (4 * (M.T : ℝ) * Real.log (2 * NI / η) / ((S.prevLen r : ℝ) * γ)) ≤ _
    have hbd : S.eps / (2 ^ r : ℝ) ≤ 1 / 2 :=
      (div_le_self S.eps_pos.le (one_le_pow₀ (by norm_num))).trans S.eps_le_half
    have h64 :
        4 * (M.T : ℝ) * Real.log (2 * NI / η) / ((S.prevLen r : ℝ) * γ) ≤ (1 / 8 : ℝ) ^ 2 := by
      have h1 : (1 / 32 : ℝ) * (S.eps / (2 ^ r : ℝ)) ≤ (1 / 32 : ℝ) * (1 / 2) := by gcongr
      linarith [hinside r]
    calc Real.sqrt (4 * (M.T : ℝ) * Real.log (2 * NI / η) / ((S.prevLen r : ℝ) * γ))
        ≤ Real.sqrt ((1 / 8 : ℝ) ^ 2) := Real.sqrt_le_sqrt h64
      _ = 1 / 8 := Real.sqrt_sq (by norm_num)
      _ ≤ 1 / 6 := by norm_num

private lemma adaptive_epsZ_bounds [Nonempty Ir] [Nonempty Ic]
    (M : ReusableResourceModel Ir Ic J K) (S : StageSchedule M.T)
    (hγ_scale : 1280 *
        Real.log (8 * ((Fintype.card Ir + Fintype.card Ic : ℕ) : ℝ) * (M.T : ℝ) / S.eps) /
        S.eps ^ 2 ≤ gammaParam M)
    (hγ_lam : gammaParam M ≤ (M.T : ℝ) * lpssOptVal M / M.wMax) (hlpss_pos : 0 < lpssOptVal M) :
    let NI := ((Fintype.card Ir + Fintype.card Ic : ℕ) : ℝ)
    let η := (S.eps / (8 * NI * (S.l : ℝ))) ^ 4
    ∀ (r : ℕ) {lam : ℝ},
      lpssOptVal M / 2 ≤ lam →
      epsZ M S η r lam ≤ (1 / 2 : ℝ) * Real.sqrt (S.eps / (2 ^ r : ℝ)) ∧
      epsZ M S η r lam ≤ 1 / 2 := by
  intro NI η r lam hlam_ge
  let γ := gammaParam M
  let L := Real.log (8 * NI * (M.T : ℝ) / S.eps)
  obtain ⟨hT_pos, hl_pos, hl1, hl_le_T, hNI_ge, hNI_pos, _⟩ := adaptive_schedule_facts M S
  obtain ⟨hγ_pos, h1280L⟩ := adaptive_gamma_scale_facts M S hγ_scale
  have hη0 : 0 < η := by
    dsimp only [η]
    exact pow_pos (div_pos S.eps_pos (mul_pos (mul_pos (by norm_num) hNI_pos) hl_pos)) 4
  have hη1 : η ≤ 1 := by
    dsimp only [η]
    refine pow_le_one₀ (div_nonneg S.eps_pos.le (mul_nonneg (mul_nonneg (by norm_num) hNI_pos.le)
      hl_pos.le)) ?_
    rw [div_le_one (mul_pos (mul_pos (by norm_num) hNI_pos) hl_pos)]
    nlinarith [S.eps_le_half]
  have hlog5L : Real.log (2 * NI * (S.l : ℝ) / η) ≤ 5 * L := by
    dsimp only [η]
    have h1 : 2 * NI * (S.l : ℝ) / (S.eps / (8 * NI * (S.l : ℝ))) ^ 4 =
        (2 * NI * (S.l : ℝ)) * (8 * NI * (S.l : ℝ) / S.eps) ^ 4 := by
      field_simp [S.eps_pos.ne', hNI_pos.ne', hl_pos.ne']
    have hnum1 : 0 ≤ 8 * NI * (S.l : ℝ) / S.eps :=
      div_nonneg (mul_nonneg (mul_nonneg (by norm_num) hNI_pos.le) hl_pos.le) S.eps_pos.le
    have hsub : 8 * NI * (S.l : ℝ) / S.eps ≤ 8 * NI * (M.T : ℝ) / S.eps :=
      div_le_div_of_nonneg_right (by gcongr) S.eps_pos.le
    have harg : 2 * NI * (S.l : ℝ) / (S.eps / (8 * NI * (S.l : ℝ))) ^ 4 ≤
        (8 * NI * (M.T : ℝ) / S.eps) ^ 5 := by
      rw [h1, pow_succ' _ 4]
      refine mul_le_mul ?_ (pow_le_pow_left₀ hnum1 hsub 4) (pow_nonneg hnum1 4)
        (div_nonneg (mul_nonneg (mul_nonneg (by norm_num) hNI_pos.le) hT_pos.le) S.eps_pos.le)
      rw [le_div_iff₀ S.eps_pos]
      calc (2 * NI * (S.l : ℝ)) * S.eps
          ≤ (2 * NI * (M.T : ℝ)) * (1 / 2) :=
            mul_le_mul (by gcongr) S.eps_le_half S.eps_pos.le (by positivity)
        _ = NI * (M.T : ℝ) := by ring
        _ ≤ 8 * NI * (M.T : ℝ) := by nlinarith [mul_nonneg hNI_pos.le hT_pos.le]
    have hpos_lhs : 0 < 2 * NI * (S.l : ℝ) / (S.eps / (8 * NI * (S.l : ℝ))) ^ 4 := by
      exact div_pos (mul_pos (mul_pos (by norm_num) hNI_pos) hl_pos)
        (pow_pos (div_pos S.eps_pos (mul_pos (mul_pos (by norm_num) hNI_pos) hl_pos)) 4)
    calc Real.log (2 * NI * (S.l : ℝ) / (S.eps / (8 * NI * (S.l : ℝ))) ^ 4)
        ≤ Real.log ((8 * NI * (M.T : ℝ) / S.eps) ^ 5) := Real.log_le_log hpos_lhs harg
      _ = 5 * L := by rw [Real.log_pow]; norm_cast
  have hlam_pos : 0 < lam := lt_of_lt_of_le (by linarith) hlam_ge
  have hlen_eq := S.stageLen_eq_eps_mul r
  have hden_pos : 0 < (S.stageLen r : ℝ) * lam := by
    rw [hlen_eq]; exact mul_pos (mul_pos (mul_pos S.eps_pos hT_pos) (by positivity)) hlam_pos
  have hwγ : M.wMax * γ ≤ (M.T : ℝ) * lpssOptVal M := by
    have h1 := (le_div_iff₀ M.hwMax).mp hγ_lam
    dsimp only [γ]; linarith
  have hw0 : 0 ≤ M.wMax := M.hwMax.le
  have hnum : 8 * M.wMax * (1 + S.eps) * Real.log (2 * NI * (S.l : ℝ) / η) ≤
      S.eps ^ 2 * (M.T : ℝ) * lam := by
    have h13 : 1 + S.eps ≤ 3 / 2 := by linarith [S.eps_le_half]
    have hlog_nn : 0 ≤ Real.log (2 * NI * (S.l : ℝ) / η) := by
      refine Real.log_nonneg ((one_le_div hη0).mpr ?_)
      nlinarith [hl1, hNI_ge]
    calc 8 * M.wMax * (1 + S.eps) * Real.log (2 * NI * (S.l : ℝ) / η)
        ≤ 8 * M.wMax * (3 / 2 : ℝ) * (5 * L) := by gcongr
      _ = M.wMax * (60 * L) := by ring
      _ ≤ M.wMax * (S.eps ^ 2 * γ / 2) := by
          have : 60 * L ≤ S.eps ^ 2 * γ / 2 := by dsimp only [γ]; linarith [h1280L]
          gcongr
      _ = S.eps ^ 2 * (M.wMax * γ / 2) := by ring
      _ ≤ S.eps ^ 2 * ((M.T : ℝ) * lpssOptVal M / 2) := by gcongr
      _ = S.eps ^ 2 * (M.T : ℝ) * (lpssOptVal M / 2) := by ring
      _ ≤ S.eps ^ 2 * (M.T : ℝ) * lam := by gcongr
  have hinside : 2 * M.wMax * (1 + S.eps) * Real.log (2 * NI * (S.l : ℝ) / η) /
      ((S.stageLen r : ℝ) * lam) ≤ (1 / 4 : ℝ) * (S.eps / (2 ^ r : ℝ)) := by
    rw [show (1 / 4 : ℝ) * (S.eps / (2 ^ r : ℝ)) = S.eps / (4 * (2 ^ r : ℝ)) by ring,
      div_le_div_iff₀ hden_pos (by positivity), hlen_eq]
    calc 2 * M.wMax * (1 + S.eps) * Real.log (2 * NI * (S.l : ℝ) / η) * (4 * (2 ^ r : ℝ))
        = (8 * M.wMax * (1 + S.eps) * Real.log (2 * NI * (S.l : ℝ) / η)) * (2 ^ r : ℝ) := by ring
      _ ≤ (S.eps ^ 2 * (M.T : ℝ) * lam) * (2 ^ r : ℝ) :=
          mul_le_mul_of_nonneg_right hnum (by positivity)
      _ = S.eps * (S.eps * (M.T : ℝ) * (2 ^ r : ℝ) * lam) := by ring
  have hez_rad : epsZ M S η r lam ≤ (1 / 2 : ℝ) * Real.sqrt (S.eps / (2 ^ r : ℝ)) := by
    rw [epsZ_def, ite_eq_left_iff.mpr fun h ↦ absurd hlam_pos h]
    calc Real.sqrt (2 * M.wMax * (1 + S.eps) * Real.log (2 * NI * (S.l : ℝ) / η) /
          ((S.stageLen r : ℝ) * lam))
        ≤ Real.sqrt ((1 / 4 : ℝ) * (S.eps / (2 ^ r : ℝ))) := Real.sqrt_le_sqrt hinside
      _ = Real.sqrt ((1 / 2 : ℝ) ^ 2 * (S.eps / (2 ^ r : ℝ))) := by norm_num
      _ = (1 / 2 : ℝ) * Real.sqrt (S.eps / (2 ^ r : ℝ)) := by
          rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
  refine ⟨hez_rad, ?_⟩
  have hbd : S.eps / (2 ^ r : ℝ) ≤ 1 / 2 :=
    (div_le_self S.eps_pos.le (one_le_pow₀ (by norm_num))).trans S.eps_le_half
  have hsq : Real.sqrt (S.eps / (2 ^ r : ℝ)) ≤ 1 := by
    rw [Real.sqrt_le_iff]; constructor <;> linarith
  calc epsZ M S η r lam ≤ (1 / 2 : ℝ) * Real.sqrt (S.eps / (2 ^ r : ℝ)) := hez_rad
    _ ≤ (1 / 2 : ℝ) * 1 := by gcongr
    _ = 1 / 2 := mul_one _

private lemma adaptive_potEnd_ge_one_of_bad [Nonempty Ic]
    {M : ReusableResourceModel Ir Ic J K} {Ω : Type*} [MeasurableSpace Ω]
    [MeasurableSpace J] [MeasurableSingletonClass J] {P : Measure Ω}
    (inst : StochasticInstance M Ω P) (S : StageSchedule M.T)
    {δ η : ℝ} {dBar : ℕ} (hδ0 : 0 ≤ δ) (hγ_pos : 0 < gammaParam M)
    (hγ_cap : ∀ i : Ic, gammaParam M ≤ M.c i / M.aMax)
    {r : ℕ} (hr : r < S.l) (actA : Fin (S.stageLen r) → K) {lam : ℝ}
    (hlam0 : 0 ≤ lam) (hlam_wMax : lam ≤ M.wMax) (hez_le : epsZ M S η r lam ≤ 1 / 2)
    (ω : Ω)
    (hbad :
      (∃ (t₀ : Fin (S.stageLen r)) (i : Ic),
        t₀.val + dBar < S.stageLen r ∧
        (1 - S.eps / (10 * (1 + S.eps))) * M.c i <
          (∑ τ ∈ Finset.univ.filter (fun τ : Fin (S.stageLen r) ↦ τ.val < t₀.val),
            stageY inst S hr actA i τ t₀ ω) + M.aMax) ∨
      (∃ i : Ir,
        ∑ τ : Fin (S.stageLen r), stageZ inst S hr actA i τ ω <
        ((S.stageLen r - dBar : ℕ) : ℝ) * lam * (1 - epsZ M S η r lam) / (1 + S.eps))) :
    let θ := S.eps / (10 * (1 + S.eps))
    let δ' := δ + 1 + θ * gammaParam M
    1 ≤ (∑ t₀ : Fin (S.stageLen r), ∑ i : Ic,
          resPotentialTerm inst S δ' (gammaParam M) hr actA (S.stageLen r) i t₀ ω) +
        (∑ i : Ir, rewPotentialTerm inst S η dBar hr actA (S.stageLen r) lam i ω) := by
  intro θ δ'
  let γ := gammaParam M
  have h1eps : 0 < 1 + S.eps := by linarith [S.eps_pos]
  have hres_nn : ∀ (t₀ : Fin (S.stageLen r)) (i : Ic),
      0 ≤ resPotentialTerm inst S δ' γ hr actA (S.stageLen r) i t₀ ω := fun t₀ i ↦
    (resPotentialTerm_bound inst S δ' γ hγ_pos.le hr actA (S.stageLen r) i t₀ ω).1
  have hrew_nn : ∀ i : Ir,
      0 ≤ rewPotentialTerm inst S η dBar hr actA (S.stageLen r) lam i ω := fun i ↦
    (rewPotentialTerm_bound inst S η dBar hr actA (S.stageLen r) hlam0 hlam_wMax i ω).1
  rcases hbad with ⟨t₀, i, _, hcap_viol⟩ | ⟨i, hrew_viol⟩
  · have hterm_ge : (1 + S.eps) ^ δ ≤
        resPotentialTerm inst S δ' γ hr actA (S.stageLen r) i t₀ ω := by
      rw [resPotentialTerm_def]
      have hico : Finset.Ico (S.stageLen r) (t₀.val + 1) = ∅ := by
        ext u; simp only [Finset.mem_Ico, Finset.notMem_empty, iff_false]; omega
      rw [hico, Finset.prod_empty, mul_one]
      have hsum_ge : (1 - θ) * M.c i - M.aMax ≤
          ∑ τ ∈ Finset.univ.filter
            (fun τ : Fin (S.stageLen r) ↦ τ.val < S.stageLen r ∧ τ.val ≤ t₀.val),
            stageY inst S hr actA i τ t₀ ω := by
        have hsub_f : Finset.univ.filter (fun τ : Fin (S.stageLen r) ↦ τ.val < t₀.val) ⊆
            Finset.univ.filter
              (fun τ : Fin (S.stageLen r) ↦ τ.val < S.stageLen r ∧ τ.val ≤ t₀.val) := by
          intro τ hτ
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hτ ⊢
          exact ⟨τ.2, hτ.le⟩
        have h1 : ∑ τ ∈ Finset.univ.filter (fun τ : Fin (S.stageLen r) ↦ τ.val < t₀.val),
              stageY inst S hr actA i τ t₀ ω ≤
            ∑ τ ∈ Finset.univ.filter
              (fun τ : Fin (S.stageLen r) ↦ τ.val < S.stageLen r ∧ τ.val ≤ t₀.val),
              stageY inst S hr actA i τ t₀ ω := by
          refine Finset.sum_le_sum_of_subset_of_nonneg hsub_f ?_
          intro τ _ _
          rw [stageY_def]
          split_ifs
          · exact (inst.usage_bounds _ i _ _ ω).1
          · exact le_rfl
        linarith
      have hγ_aMax : (γ / M.c i) * M.aMax ≤ 1 := by
        have hci : 0 < M.c i := M.hc_pos i
        calc (γ / M.c i) * M.aMax ≤ (M.c i / M.aMax / M.c i) * M.aMax :=
              mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (hγ_cap i) hci.le) M.haMax.le
          _ = 1 := by field_simp [hci.ne', M.haMax.ne']
      have hexp_ge : (1 - θ) * γ - 1 ≤ (γ / M.c i) *
          ∑ τ ∈ Finset.univ.filter
            (fun τ : Fin (S.stageLen r) ↦ τ.val < S.stageLen r ∧ τ.val ≤ t₀.val),
            stageY inst S hr actA i τ t₀ ω := by
        have hci : 0 < M.c i := M.hc_pos i
        calc (1 - θ) * γ - 1 ≤ (γ / M.c i) * ((1 - θ) * M.c i) - (γ / M.c i) * M.aMax := by
              have : (γ / M.c i) * ((1 - θ) * M.c i) = (1 - θ) * γ := by field_simp [hci.ne']
              linarith
          _ = (γ / M.c i) * ((1 - θ) * M.c i - M.aMax) := by ring
          _ ≤ (γ / M.c i) *
                ∑ τ ∈ Finset.univ.filter
                  (fun τ : Fin (S.stageLen r) ↦ τ.val < S.stageLen r ∧ τ.val ≤ t₀.val),
                  stageY inst S hr actA i τ t₀ ω :=
              mul_le_mul_of_nonneg_left hsum_ge (div_nonneg hγ_pos.le hci.le)
      have hδ_split : δ = (δ' - γ) + ((1 - θ) * γ - 1) := by dsimp only [δ', γ]; ring
      calc (1 + S.eps) ^ δ = (1 + S.eps) ^ ((δ' - γ) + ((1 - θ) * γ - 1)) := by rw [← hδ_split]
        _ = (1 + S.eps) ^ (δ' - γ) * (1 + S.eps) ^ ((1 - θ) * γ - 1) :=
            Real.rpow_add h1eps _ _
        _ ≤ (1 + S.eps) ^ (δ' - γ) *
              (1 + S.eps) ^ ((γ / M.c i) *
                ∑ τ ∈ Finset.univ.filter
                  (fun τ : Fin (S.stageLen r) ↦ τ.val < S.stageLen r ∧ τ.val ≤ t₀.val),
                  stageY inst S hr actA i τ t₀ ω) :=
            mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow_of_exponent_le (by linarith [S.eps_pos]) hexp_ge)
              (Real.rpow_nonneg h1eps.le _)
    have h1_le_delta : (1 : ℝ) ≤ (1 + S.eps) ^ δ :=
      Real.one_le_rpow (by linarith [S.eps_pos]) hδ0
    have h1 := Finset.single_le_sum (fun i' _ ↦ hres_nn t₀ i') (Finset.mem_univ i)
    have h2 : (∑ i' : Ic, resPotentialTerm inst S δ' γ hr actA (S.stageLen r) i' t₀ ω) ≤
        ∑ t₀' : Fin (S.stageLen r), ∑ i' : Ic,
          resPotentialTerm inst S δ' γ hr actA (S.stageLen r) i' t₀' ω :=
      Finset.single_le_sum (fun t₀' _ ↦ Finset.sum_nonneg fun i' _ ↦ hres_nn t₀' i')
        (Finset.mem_univ t₀)
    have h3 : 0 ≤ ∑ i' : Ir, rewPotentialTerm inst S η dBar hr actA (S.stageLen r) lam i' ω :=
      Finset.sum_nonneg fun i' _ ↦ hrew_nn i'
    linarith
  · have hterm_ge : 1 ≤ rewPotentialTerm inst S η dBar hr actA (S.stageLen r) lam i ω := by
      rw [rewPotentialTerm_def]; dsimp only
      set ez := epsZEff M S η r lam
      have hez_eq : ez = epsZ M S η r lam := by
        dsimp only [ez]; rw [epsZEff_def, min_eq_right hez_le]
      have hez0 : 0 ≤ ez := epsZEff_nonneg M S η r lam
      have hez1 : ez ≤ 1 / 2 := epsZEff_le_half M S η r lam
      have h1ez : 0 < 1 - ez := by linarith
      have h1ez_le1 : 1 - ez ≤ 1 := by linarith
      have hico : Finset.Ico (S.stageLen r) (S.stageLen r - dBar) = ∅ := by
        ext u; simp only [Finset.mem_Ico, Finset.notMem_empty, iff_false]; omega
      rw [hico, Finset.prod_empty, mul_one]
      have hfilt_univ : Finset.univ.filter
          (fun τ : Fin (S.stageLen r) ↦ τ.val < S.stageLen r) = Finset.univ := by
        ext τ; simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]; exact τ.2
      have hexp_le : (1 / M.wMax) *
            ∑ τ ∈ Finset.univ.filter (fun τ : Fin (S.stageLen r) ↦ τ.val < S.stageLen r),
              stageZ inst S hr actA i τ ω ≤
          (1 - ez) * ((S.stageLen r - dBar : ℕ) : ℝ) * lam / (M.wMax * (1 + S.eps)) := by
        rw [hfilt_univ, hez_eq]
        calc (1 / M.wMax) * ∑ τ : Fin (S.stageLen r), stageZ inst S hr actA i τ ω
            ≤ (1 / M.wMax) * (((S.stageLen r - dBar : ℕ) : ℝ) * lam *
                (1 - epsZ M S η r lam) / (1 + S.eps)) :=
              mul_le_mul_of_nonneg_left hrew_viol.le (div_nonneg zero_le_one M.hwMax.le)
          _ = (1 - epsZ M S η r lam) * ((S.stageLen r - dBar : ℕ) : ℝ) * lam /
                (M.wMax * (1 + S.eps)) := by
              field_simp [M.hwMax.ne', h1eps.ne']
      have hrpow_ge : (1 - ez) ^ ((1 - ez) * ((S.stageLen r - dBar : ℕ) : ℝ) * lam /
            (M.wMax * (1 + S.eps))) ≤
          (1 - ez) ^ ((1 / M.wMax) *
            ∑ τ ∈ Finset.univ.filter (fun τ : Fin (S.stageLen r) ↦ τ.val < S.stageLen r),
              stageZ inst S hr actA i τ ω) :=
        Real.rpow_le_rpow_of_exponent_ge h1ez h1ez_le1 hexp_le
      have hpos_pre : 0 < (1 - ez) ^ ((1 - ez) * ((S.stageLen r - dBar : ℕ) : ℝ) * lam /
          (M.wMax * (1 + S.eps))) := Real.rpow_pos_of_pos h1ez _
      calc (1 : ℝ) = (1 - ez) ^ (-((1 - ez) * ((S.stageLen r - dBar : ℕ) : ℝ) * lam /
              (M.wMax * (1 + S.eps)))) *
            (1 - ez) ^ ((1 - ez) * ((S.stageLen r - dBar : ℕ) : ℝ) * lam /
              (M.wMax * (1 + S.eps))) := by
            rw [Real.rpow_neg h1ez.le, inv_mul_cancel₀ hpos_pre.ne']
        _ ≤ (1 - ez) ^ (-((1 - ez) * ((S.stageLen r - dBar : ℕ) : ℝ) * lam /
              (M.wMax * (1 + S.eps)))) *
            (1 - ez) ^ ((1 / M.wMax) *
              ∑ τ ∈ Finset.univ.filter (fun τ : Fin (S.stageLen r) ↦ τ.val < S.stageLen r),
                stageZ inst S hr actA i τ ω) :=
            mul_le_mul_of_nonneg_left hrpow_ge (Real.rpow_nonneg h1ez.le _)
    have h1 : 0 ≤ ∑ t₀' : Fin (S.stageLen r), ∑ i' : Ic,
        resPotentialTerm inst S δ' γ hr actA (S.stageLen r) i' t₀' ω :=
      Finset.sum_nonneg fun t₀' _ ↦ Finset.sum_nonneg fun i' _ ↦ hres_nn t₀' i'
    have h2 := Finset.single_le_sum (fun i' _ ↦ hrew_nn i') (Finset.mem_univ i)
    linarith

private lemma adaptive_stage_bad_prob_le [Nonempty Ir] [Nonempty Ic]
    [DecidableEq J]
    {M : ReusableResourceModel Ir Ic J K} {Ω : Type*} [MeasurableSpace Ω]
    [MeasurableSpace J] [MeasurableSingletonClass J] {P : Measure Ω}
    (inst : StochasticInstance M Ω P) (pIndep : ProcessIndependence inst)
    (S : StageSchedule M.T) {δ : ℝ} {dBar : ℕ}
    (htail : HasTailBound M δ dBar) (hdBar_le : 2 * dBar ≤ S.tBase)
    (hγ_scale : 1280 *
        Real.log (8 * ((Fintype.card Ir + Fintype.card Ic : ℕ) : ℝ) * (M.T : ℝ) / S.eps) /
        S.eps ^ 2 ≤ gammaParam M)
    {xStar : J → K → ℝ} (hx_feas : IsLPSSFeasible M xStar (lpssOptVal M))
    {r : ℕ} (hr : r < S.l) :
    let NI := ((Fintype.card Ir + Fintype.card Ic : ℕ) : ℝ)
    let η := (S.eps / (8 * NI * (S.l : ℝ))) ^ 4
    let θ := S.eps / (10 * (1 + S.eps))
    let δ' := δ + 1 + θ * gammaParam M
    let lamLow := lpssOptVal M * (1 - 3 * epsX M S η r)
    let GoodLP : Set Ω :=
      {ω | lamLow ≤ stageLambda M S η r (stageEmpiricalProb inst S hr ω) ∧
        stageLambda M S η r (stageEmpiricalProb inst S hr ω) ≤ lpssOptVal M}
    let BadResGuard : Set Ω :=
      {ω | ∃ (t₀ : Fin (S.stageLen r)) (i : Ic),
        t₀.val + dBar < S.stageLen r ∧
        (1 - θ) * M.c i <
          (∑ τ ∈ Finset.univ.filter (fun τ : Fin (S.stageLen r) ↦ τ.val < t₀.val),
            stageY inst S hr (adaptiveStageActions inst S δ' (gammaParam M) η dBar hr ω)
              i τ t₀ ω) + M.aMax}
    let BadRew : Set Ω :=
      {ω | ∃ i : Ir,
        ∑ τ : Fin (S.stageLen r),
          stageZ inst S hr (adaptiveStageActions inst S δ' (gammaParam M) η dBar hr ω) i τ ω <
        ((S.stageLen r - dBar : ℕ) : ℝ) *
          stageLambda M S η r (stageEmpiricalProb inst S hr ω) *
          (1 - epsZ M S η r (stageLambda M S η r (stageEmpiricalProb inst S hr ω))) /
          (1 + S.eps)}
    P.real (GoodLPᶜ ∪ BadResGuard ∪ BadRew) ≤
      2 * η + ((S.stageLen r : ℝ) / (8 * (M.T : ℝ))) * S.eps * (1 + S.eps) ^ (δ + 1) +
      (Fintype.card Ir : ℝ) * (η / (2 * NI * (S.l : ℝ))) ^ ((1 / 4 : ℝ)) := by
  classical
  intro NI η θ δ' lamLow GoodLP BadResGuard BadRew
  have _ : IsProbabilityMeasure P := inst.hP
  rw [hasTailBound_def] at htail
  let γ := gammaParam M
  let L := Real.log (8 * NI * (M.T : ℝ) / S.eps)
  have h1eps : 0 < 1 + S.eps := by linarith [S.eps_pos]
  obtain ⟨hT_pos, hl_pos, _, hl_le_T, _, hNI_pos, hL_pos⟩ := adaptive_schedule_facts M S
  obtain ⟨hγ_pos, h1280L⟩ := adaptive_gamma_scale_facts M S hγ_scale
  have hγ_cap : ∀ i : Ic, γ ≤ M.c i / M.aMax := gammaParam_le_div_aMax M
  have hγ_lam : γ ≤ (M.T : ℝ) * lpssOptVal M / M.wMax := gammaParam_le_mul_lpssOptVal M
  have hlamStar_pos : 0 < lpssOptVal M := by
    have h1 : 0 < γ * M.wMax := mul_pos hγ_pos M.hwMax
    have h2 : γ * M.wMax ≤ (M.T : ℝ) * lpssOptVal M := (le_div_iff₀ M.hwMax).mp hγ_lam
    nlinarith
  have hlamStar_le : lpssOptVal M ≤ M.wMax := lpssOptVal_le_wMax M
  have hη0 : 0 < η := by
    dsimp only [η]
    exact pow_pos (div_pos S.eps_pos (mul_pos (mul_pos (by norm_num) hNI_pos) hl_pos)) 4
  have hη1 : η < 1 := by
    dsimp only [η]
    refine pow_lt_one₀ (div_nonneg S.eps_pos.le (mul_nonneg (mul_nonneg (by norm_num) hNI_pos.le)
      hl_pos.le)) ?_ (by omega)
    rw [div_lt_one (mul_pos (mul_pos (by norm_num) hNI_pos) hl_pos)]
    nlinarith [S.eps_le_half, hl_pos]
  obtain ⟨_, hepsX_sixth⟩ := adaptive_epsX_bounds M S hγ_scale
  have hlamLow_pos : lpssOptVal M / 2 ≤ lamLow := by
    dsimp only [lamLow]; nlinarith [hepsX_sixth r]
  have hGoodLP_meas : MeasurableSet[blockSigma (atomBlock inst pIndep.coin)
      (strictPastBlockSet M.T (S.stageTime hr ⟨0, S.stageLen_pos r⟩))] GoodLP := by
    have hlam_m := measurable_stageLambda_strictPast inst pIndep S η hr
      (S.stageTime hr ⟨0, S.stageLen_pos r⟩) le_rfl
    exact (measurableSet_Ici.preimage hlam_m).inter (measurableSet_Iic.preimage hlam_m)
  have hGoodLP_amb : MeasurableSet GoodLP :=
    blockSigma_atom_le inst pIndep.coin pIndep.coin_meas _ _ hGoodLP_meas
  have hbadLP_le : P.real GoodLPᶜ ≤ 2 * η := by
    have hdBar_1 : dBar ≤ S.tBase := by omega
    have hγ_conc_lp : 3 * Real.log (1 / η) / S.eps ≤ gammaParam M := by
      have harg : 1 / η ≤ (8 * NI * (M.T : ℝ) / S.eps) ^ 4 := by
        dsimp only [η]
        rw [one_div, ← inv_pow, inv_div]
        have hnn : 0 ≤ 8 * NI * (S.l : ℝ) / S.eps :=
          div_nonneg (mul_nonneg (mul_nonneg (by norm_num) hNI_pos.le) hl_pos.le) S.eps_pos.le
        exact pow_le_pow_left₀ hnn (div_le_div_of_nonneg_right (by gcongr) S.eps_pos.le) 4
      have hlog_η : Real.log (1 / η) ≤ 4 * L := by
        calc Real.log (1 / η) ≤ Real.log ((8 * NI * (M.T : ℝ) / S.eps) ^ 4) :=
              Real.log_le_log (div_pos one_pos hη0) harg
          _ = 4 * L := by rw [Real.log_pow]; norm_cast
      rw [div_le_iff₀ S.eps_pos]
      have h12 : 3 * Real.log (1 / η) ≤ 12 * L := by linarith
      have hgam : 12 * L ≤ γ * S.eps := by
        rw [← div_le_iff₀ S.eps_pos]
        have hstep1 : 12 * L / S.eps ≤ 1280 * L / S.eps ^ 2 := by
          rw [div_le_div_iff₀ S.eps_pos (sq_pos_of_pos S.eps_pos)]
          have hsq : S.eps ^ 2 ≤ S.eps := by nlinarith [S.eps_pos, S.eps_le_half]
          have hmul : (12 * L) * S.eps ^ 2 ≤ (1280 * L) * S.eps :=
            mul_le_mul (by linarith) hsq (sq_nonneg S.eps) (by linarith)
          linarith
        have h1280_gam : 1280 * L / S.eps ^ 2 ≤ γ :=
          (div_le_iff₀ (sq_pos_of_pos S.eps_pos)).mpr (by
            dsimp only [γ]; rw [mul_comm γ (S.eps ^ 2)]; exact h1280L)
        exact hstep1.trans h1280_gam
      exact h12.trans hgam
    have hconc := stageLambda_concentration inst S hη0 hη1 hr
      (mean_duration_le_T_of_tailBound S (hasTailBound_iff.mpr htail) hdBar_1) hγ_conc_lp
    calc P.real GoodLPᶜ = 1 - P.real GoodLP := by
          rw [measureReal_compl hGoodLP_amb, probReal_univ]
      _ ≤ 2 * η := by linarith
  let actA := adaptiveStageActions inst S δ' γ η dBar hr
  let lamFn : Ω → ℝ := fun ω ↦ stageLambda M S η r (stageEmpiricalProb inst S hr ω)
  let potEnd : Ω → ℝ := fun ω ↦
    (∑ t₀ : Fin (S.stageLen r), ∑ i : Ic,
      resPotentialTerm inst S δ' γ hr (actA ω) (S.stageLen r) i t₀ ω) +
    (∑ i : Ir, rewPotentialTerm inst S η dBar hr (actA ω) (S.stageLen r) (lamFn ω) i ω)
  have hact_amb : ∀ (τ : Fin (S.stageLen r)) (k : K),
      Measurable (fun ω ↦ if actA ω τ = k then (1 : ℝ) else 0) := fun τ k ↦
    ((measurable_adaptiveStageActions_noDur inst pIndep S δ' γ η dBar hr τ.val τ.2 k).mono
      (blockSigma_mono (noDurHistBlockSet_subset_histBlockSet _ _)) le_rfl).mono
      (blockSigma_atom_le inst pIndep.coin pIndep.coin_meas _) le_rfl
  have hlam_amb : Measurable lamFn :=
    (measurable_stageLambda_strictPast inst pIndep S η hr
      (S.stageTime hr ⟨0, S.stageLen_pos r⟩) le_rfl).mono
      (blockSigma_atom_le inst pIndep.coin pIndep.coin_meas _) le_rfl
  have hpot_int_end : Integrable (GoodLP.indicator potEnd) P :=
    integrable_restrictedHybridPotential inst S hγ_pos.le dBar hr hGoodLP_amb hact_amb hlam_amb
      (fun ω hω ↦ ⟨(by positivity : 0 ≤ lpssOptVal M / 2).trans (hlamLow_pos.trans hω.1),
        hω.2.trans hlamStar_le⟩)
      (S.stageLen r)
  have hpot_int_zero : Integrable (GoodLP.indicator (fun ω ↦
      (∑ t₀ : Fin (S.stageLen r), ∑ i : Ic,
        resPotentialTerm inst S δ' γ hr (actA ω) 0 i t₀ ω) +
      (∑ i : Ir, rewPotentialTerm inst S η dBar hr (actA ω) 0 (lamFn ω) i ω))) P :=
    integrable_restrictedHybridPotential inst S hγ_pos.le dBar hr hGoodLP_amb hact_amb hlam_amb
      (fun ω hω ↦ ⟨(by positivity : 0 ≤ lpssOptVal M / 2).trans (hlamLow_pos.trans hω.1),
        hω.2.trans hlamStar_le⟩)
      0
  have hpot_ge_one : ∀ ω ∈ GoodLP ∩ (BadResGuard ∪ BadRew), 1 ≤ potEnd ω := by
    intro ω ⟨hgood, hbad⟩
    have hlam0 : 0 ≤ lamFn ω := (by positivity : 0 ≤ lpssOptVal M / 2).trans
      (hlamLow_pos.trans hgood.1)
    have hlam_wMax : lamFn ω ≤ M.wMax := hgood.2.trans hlamStar_le
    have hez_le : epsZ M S η r (lamFn ω) ≤ 1 / 2 :=
      (adaptive_epsZ_bounds M S hγ_scale hγ_lam hlamStar_pos r (hlamLow_pos.trans hgood.1)).2
    exact adaptive_potEnd_ge_one_of_bad inst S htail.1 hγ_pos hγ_cap hr (actA ω) hlam0 hlam_wMax
      hez_le ω hbad
  have hmarkov : P.real (GoodLP ∩ (BadResGuard ∪ BadRew)) ≤
      restrictedHybridPotential inst S δ' γ η dBar hr GoodLP actA lamFn (S.stageLen r) := by
    have hsub : GoodLP ∩ (BadResGuard ∪ BadRew) ⊆
        {ω | (1 : ℝ) ≤ GoodLP.indicator potEnd ω} := fun ω hω ↦ by
      simp only [Set.mem_ofPred_eq]; rw [Set.indicator_of_mem hω.1]; exact hpot_ge_one ω hω
    have hnonneg : 0 ≤ᵐ[P] GoodLP.indicator potEnd := by
      filter_upwards with ω
      by_cases hω : ω ∈ GoodLP
      · rw [Set.indicator_of_mem hω]
        have hlam0 : 0 ≤ lamFn ω := (by positivity : 0 ≤ lpssOptVal M / 2).trans
          (hlamLow_pos.trans hω.1)
        have hlam_wMax : lamFn ω ≤ M.wMax := hω.2.trans hlamStar_le
        exact add_nonneg
          (Finset.sum_nonneg fun t₀ _ ↦ Finset.sum_nonneg fun i _ ↦
            (resPotentialTerm_bound inst S δ' γ hγ_pos.le hr (actA ω) (S.stageLen r) i t₀ ω).1)
          (Finset.sum_nonneg fun i _ ↦
            (rewPotentialTerm_bound inst S η dBar hr (actA ω) (S.stageLen r) hlam0 hlam_wMax i ω).1)
      · rw [Set.indicator_of_notMem hω]; rfl
    have hm1 := mul_meas_ge_le_integral_of_nonneg hnonneg hpot_int_end 1
    rw [one_mul] at hm1
    rw [restrictedHybridPotential_def]
    exact (measureReal_mono hsub).trans hm1
  have hpot_zero_bd : restrictedHybridPotential inst S δ' γ η dBar hr GoodLP actA lamFn 0 ≤
      ((S.stageLen r : ℝ) / (8 * (M.T : ℝ))) * S.eps * (1 + S.eps) ^ (δ + 1) +
      (Fintype.card Ir : ℝ) * (η / (2 * NI * (S.l : ℝ))) ^ ((1 / 4 : ℝ)) := by
    let B := ((S.stageLen r : ℝ) / (8 * (M.T : ℝ))) * S.eps * (1 + S.eps) ^ (δ + 1) +
      (Fintype.card Ir : ℝ) * (η / (2 * NI * (S.l : ℝ))) ^ ((1 / 4 : ℝ))
    have hB_nn : 0 ≤ B := by
      have h1 : 0 ≤ ((S.stageLen r : ℝ) / (8 * (M.T : ℝ))) * S.eps * (1 + S.eps) ^ (δ + 1) :=
        mul_nonneg (mul_nonneg (div_nonneg (Nat.cast_nonneg _)
          (mul_nonneg (by norm_num) hT_pos.le)) S.eps_pos.le) (Real.rpow_nonneg h1eps.le _)
      have h2 : 0 ≤ (Fintype.card Ir : ℝ) * (η / (2 * NI * (S.l : ℝ))) ^ ((1 / 4 : ℝ)) :=
        mul_nonneg (Nat.cast_nonneg _) (Real.rpow_nonneg
          (div_nonneg hη0.le (mul_nonneg (mul_nonneg (by norm_num) hNI_pos.le) hl_pos.le)) _)
      exact add_nonneg h1 h2
    have hpt : ∀ ω, GoodLP.indicator (fun ω ↦
        (∑ t₀ : Fin (S.stageLen r), ∑ i : Ic,
          resPotentialTerm inst S δ' γ hr (actA ω) 0 i t₀ ω) +
        (∑ i : Ir, rewPotentialTerm inst S η dBar hr (actA ω) 0 (lamFn ω) i ω)) ω ≤ B := by
      intro ω
      by_cases hω : ω ∈ GoodLP
      · rw [Set.indicator_of_mem hω]
        have hlam0 : 0 < lamFn ω := lt_of_lt_of_le (by positivity) (hlamLow_pos.trans hω.1)
        have hlam_wMax : lamFn ω ≤ M.wMax := hω.2.trans hlamStar_le
        have hez_le : epsZ M S η r (lamFn ω) ≤ 1 / 2 :=
          (adaptive_epsZ_bounds M S hγ_scale hγ_lam hlamStar_pos r (hlamLow_pos.trans hω.1)).2
        exact add_le_add
          (adaptive_resPotential_zero_sum_le inst S δ hγ_scale hr (actA ω) ω)
          (rewPotential_zero_sum_le inst S hη0 hη1 hdBar_le hr hlam0 hlam_wMax hez_le (actA ω) ω)
      · rw [Set.indicator_of_notMem hω]; exact hB_nn
    rw [restrictedHybridPotential_def]
    calc ∫ ω, GoodLP.indicator (fun ω ↦
          (∑ t₀ : Fin (S.stageLen r), ∑ i : Ic,
            resPotentialTerm inst S δ' γ hr (actA ω) 0 i t₀ ω) +
          (∑ i : Ir, rewPotentialTerm inst S η dBar hr (actA ω) 0 (lamFn ω) i ω)) ω ∂P
        ≤ ∫ _ω, B ∂P := integral_mono hpot_int_zero (integrable_const B) hpt
      _ = B := by simp [integral_const, probReal_univ]
  have hpot_mono := restrictedHybridPotential_end_le_zero inst pIndep S (δ := δ') (dBar := dBar)
    hγ_pos.le hγ_cap hx_feas hr hGoodLP_meas (fun ω hω ↦
      ⟨(by positivity : 0 ≤ lpssOptVal M / 2).trans (hlamLow_pos.trans hω.1), hω.2,
        hω.2.trans hlamStar_le⟩)
  have hunion_split : GoodLPᶜ ∪ BadResGuard ∪ BadRew ⊆
      GoodLPᶜ ∪ (GoodLP ∩ (BadResGuard ∪ BadRew)) := by
    intro ω hω
    by_cases hgood : ω ∈ GoodLP
    · right
      rcases hω with (hlp | hres) | hrew
      · exact absurd hgood hlp
      · exact ⟨hgood, Or.inl hres⟩
      · exact ⟨hgood, Or.inr hrew⟩
    · exact Or.inl hgood
  calc P.real (GoodLPᶜ ∪ BadResGuard ∪ BadRew)
      ≤ P.real (GoodLPᶜ ∪ (GoodLP ∩ (BadResGuard ∪ BadRew))) := measureReal_mono hunion_split
    _ ≤ P.real GoodLPᶜ + P.real (GoodLP ∩ (BadResGuard ∪ BadRew)) := measureReal_union_le _ _
    _ ≤ 2 * η + restrictedHybridPotential inst S δ' γ η dBar hr GoodLP actA lamFn 0 := by
        linarith [hbadLP_le, hmarkov, hpot_mono]
    _ ≤ 2 * η + (((S.stageLen r : ℝ) / (8 * (M.T : ℝ))) * S.eps * (1 + S.eps) ^ (δ + 1) +
          (Fintype.card Ir : ℝ) * (η / (2 * NI * (S.l : ℝ))) ^ ((1 / 4 : ℝ))) :=
        add_le_add le_rfl hpot_zero_bd
    _ = 2 * η + ((S.stageLen r : ℝ) / (8 * (M.T : ℝ))) * S.eps * (1 + S.eps) ^ (δ + 1) +
          (Fintype.card Ir : ℝ) * (η / (2 * NI * (S.l : ℝ))) ^ ((1 / 4 : ℝ)) := by ring

private lemma adaptive_allBad_sum_le [Nonempty Ir] [Nonempty Ic]
    (M : ReusableResourceModel Ir Ic J K) (S : StageSchedule M.T)
    {δ : ℝ} (hδ0 : 0 ≤ δ) :
    let NI := ((Fintype.card Ir + Fintype.card Ic : ℕ) : ℝ)
    let η := (S.eps / (8 * NI * (S.l : ℝ))) ^ 4
    S.eps / 4 + ∑ r ∈ Finset.range S.l,
      (2 * η + ((S.stageLen r : ℝ) / (8 * (M.T : ℝ))) * S.eps * (1 + S.eps) ^ (δ + 1) +
        (Fintype.card Ir : ℝ) * (η / (2 * NI * (S.l : ℝ))) ^ ((1 / 4 : ℝ))) ≤
    S.eps * (1 + S.eps) ^ δ := by
  intro NI η
  have h1eps : 0 < 1 + S.eps := by linarith [S.eps_pos]
  obtain ⟨hT_pos, hl_pos, hl1, _, hNI_ge, hNI_pos, _⟩ := adaptive_schedule_facts M S
  have hsum1 : ∑ _r ∈ Finset.range S.l, (2 * η) ≤ S.eps / 8 := by
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    have hη_le : η ≤ S.eps / (16 * (S.l : ℝ)) := by
      dsimp only [η]
      have hq_nn : 0 ≤ S.eps / (8 * NI * (S.l : ℝ)) :=
        div_nonneg S.eps_pos.le (mul_nonneg (mul_nonneg (by norm_num) hNI_pos.le) hl_pos.le)
      have hq_le1 : S.eps / (8 * NI * (S.l : ℝ)) ≤ 1 := by
        rw [div_le_one (mul_pos (mul_pos (by norm_num) hNI_pos) hl_pos)]
        nlinarith [S.eps_le_half, hl1, hNI_ge]
      calc (S.eps / (8 * NI * (S.l : ℝ))) ^ 4 ≤ S.eps / (8 * NI * (S.l : ℝ)) :=
            pow_le_of_le_one hq_nn hq_le1 (by omega)
        _ ≤ S.eps / (16 * (S.l : ℝ)) :=
            div_le_div_of_nonneg_left S.eps_pos.le (mul_pos (by norm_num) hl_pos) (by nlinarith)
    calc (S.l : ℝ) * (2 * η) ≤ (S.l : ℝ) * (2 * (S.eps / (16 * (S.l : ℝ)))) := by gcongr
      _ = S.eps / 8 := by field_simp [hl_pos.ne']; ring
  have hsum2 : ∑ r ∈ Finset.range S.l,
      ((S.stageLen r : ℝ) / (8 * (M.T : ℝ))) * S.eps * (1 + S.eps) ^ (δ + 1) ≤
      (S.eps / 8) * (1 + S.eps) ^ δ := by
    have hrpow_succ : (1 + S.eps) ^ (δ + 1) = (1 + S.eps) ^ δ * (1 + S.eps) := by
      rw [Real.rpow_add h1eps, Real.rpow_one]
    calc ∑ r ∈ Finset.range S.l,
            ((S.stageLen r : ℝ) / (8 * (M.T : ℝ))) * S.eps * (1 + S.eps) ^ (δ + 1)
        = (∑ r ∈ Finset.range S.l, (S.stageLen r : ℝ)) *
            (S.eps * (1 + S.eps) ^ (δ + 1) / (8 * (M.T : ℝ))) := by
          rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun _ _ ↦ by ring
      _ = ((M.T : ℝ) * (1 - S.eps)) *
            (S.eps * ((1 + S.eps) ^ δ * (1 + S.eps)) / (8 * (M.T : ℝ))) := by
          rw [stageLen_sum_eq S, hrpow_succ]
      _ = (1 - S.eps ^ 2) * ((S.eps / 8) * (1 + S.eps) ^ δ) := by
          field_simp [hT_pos.ne']; ring
      _ ≤ 1 * ((S.eps / 8) * (1 + S.eps) ^ δ) :=
          mul_le_mul_of_nonneg_right (by nlinarith [sq_nonneg S.eps])
            (mul_nonneg (div_nonneg S.eps_pos.le (by norm_num)) (Real.rpow_nonneg h1eps.le _))
      _ = (S.eps / 8) * (1 + S.eps) ^ δ := one_mul _
  have hsum3 : ∑ _r ∈ Finset.range S.l,
      (Fintype.card Ir : ℝ) * (η / (2 * NI * (S.l : ℝ))) ^ ((1 / 4 : ℝ)) ≤ S.eps / 8 := by
    have hterm_le : (Fintype.card Ir : ℝ) *
        (η / (2 * NI * (S.l : ℝ))) ^ ((1 / 4 : ℝ)) ≤ S.eps / (8 * (S.l : ℝ)) := by
      have hq_nn : 0 ≤ S.eps / (8 * NI * (S.l : ℝ)) :=
        div_nonneg S.eps_pos.le (mul_nonneg (mul_nonneg (by norm_num) hNI_pos.le) hl_pos.le)
      have hsub_le : η / (2 * NI * (S.l : ℝ)) ≤ (S.eps / (8 * NI * (S.l : ℝ))) ^ 4 := by
        dsimp only [η]
        exact div_le_self (pow_nonneg hq_nn 4) (by nlinarith [hl1, hNI_ge])
      have hbase_nn : 0 ≤ η / (2 * NI * (S.l : ℝ)) :=
        div_nonneg (by dsimp only [η]; positivity)
          (mul_nonneg (mul_nonneg (by norm_num) hNI_pos.le) hl_pos.le)
      have hrpow_le : (η / (2 * NI * (S.l : ℝ))) ^ ((1 / 4 : ℝ)) ≤
          S.eps / (8 * NI * (S.l : ℝ)) := by
        calc (η / (2 * NI * (S.l : ℝ))) ^ ((1 / 4 : ℝ))
            ≤ ((S.eps / (8 * NI * (S.l : ℝ))) ^ 4) ^ ((1 / 4 : ℝ)) :=
              Real.rpow_le_rpow hbase_nn hsub_le (by norm_num)
          _ = ((S.eps / (8 * NI * (S.l : ℝ))) ^ (4 : ℝ)) ^ ((1 / 4 : ℝ)) := by norm_cast
          _ = (S.eps / (8 * NI * (S.l : ℝ))) ^ ((4 : ℝ) * (1 / 4 : ℝ)) := by
              rw [← Real.rpow_mul hq_nn]
          _ = S.eps / (8 * NI * (S.l : ℝ)) := by norm_num
      have hcard_le : (Fintype.card Ir : ℝ) ≤ NI := by
        dsimp only [NI]; exact_mod_cast Nat.le_add_right (Fintype.card Ir) (Fintype.card Ic)
      calc (Fintype.card Ir : ℝ) * (η / (2 * NI * (S.l : ℝ))) ^ ((1 / 4 : ℝ))
          ≤ NI * (S.eps / (8 * NI * (S.l : ℝ))) :=
            mul_le_mul hcard_le hrpow_le (Real.rpow_nonneg hbase_nn _) hNI_pos.le
        _ = S.eps / (8 * (S.l : ℝ)) := by
            rw [show NI * (S.eps / (8 * NI * (S.l : ℝ))) =
                (NI / NI) * (S.eps / (8 * (S.l : ℝ))) by ring, div_self hNI_pos.ne', one_mul]
    calc ∑ _r ∈ Finset.range S.l,
            (Fintype.card Ir : ℝ) * (η / (2 * NI * (S.l : ℝ))) ^ ((1 / 4 : ℝ))
        ≤ ∑ _r ∈ Finset.range S.l, (S.eps / (8 * (S.l : ℝ))) :=
          Finset.sum_le_sum fun _ _ ↦ hterm_le
      _ = S.eps / 8 := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; field_simp [hl_pos.ne']
  have hrpow_ge1 : (1 : ℝ) ≤ (1 + S.eps) ^ δ := Real.one_le_rpow (by linarith [S.eps_pos]) hδ0
  calc S.eps / 4 + ∑ r ∈ Finset.range S.l,
          (2 * η + ((S.stageLen r : ℝ) / (8 * (M.T : ℝ))) * S.eps * (1 + S.eps) ^ (δ + 1) +
            (Fintype.card Ir : ℝ) * (η / (2 * NI * (S.l : ℝ))) ^ ((1 / 4 : ℝ)))
      = S.eps / 4 + ((∑ _r ∈ Finset.range S.l, (2 * η)) +
          (∑ r ∈ Finset.range S.l,
            ((S.stageLen r : ℝ) / (8 * (M.T : ℝ))) * S.eps * (1 + S.eps) ^ (δ + 1)) +
          (∑ _r ∈ Finset.range S.l,
            (Fintype.card Ir : ℝ) * (η / (2 * NI * (S.l : ℝ))) ^ ((1 / 4 : ℝ)))) := by
          simp only [Finset.sum_add_distrib]
    _ ≤ S.eps / 4 + (S.eps / 8 + (S.eps / 8) * (1 + S.eps) ^ δ + S.eps / 8) := by linarith
    _ = (S.eps / 2) * 1 + (S.eps / 8) * (1 + S.eps) ^ δ := by ring
    _ ≤ (S.eps / 2) * (1 + S.eps) ^ δ + (S.eps / 8) * (1 + S.eps) ^ δ := by
        have hmul0 : 0 ≤ S.eps / 2 := div_nonneg S.eps_pos.le (by norm_num)
        exact add_le_add (mul_le_mul_of_nonneg_left hrpow_ge1 hmul0) le_rfl
    _ ≤ S.eps * (1 + S.eps) ^ δ := by
        have hr_nn : 0 ≤ S.eps * (1 + S.eps) ^ δ :=
          mul_nonneg S.eps_pos.le (Real.rpow_nonneg h1eps.le _)
        linarith

private lemma adaptive_good_reward_lb [Nonempty Ic]
    (M : ReusableResourceModel Ir Ic J K) (S : StageSchedule M.T)
    {η : ℝ} {dBar : ℕ} (hdBar_le : dBar ≤ S.tBase)
    (hlpss_pos : 0 < lpssOptVal M) (hlpss_le : lpssOptVal M ≤ M.wMax)
    (hepsX_bd : ∀ r : ℕ, epsX M S η r ≤ (1 / 4 : ℝ) * Real.sqrt (S.eps / (2 ^ r : ℝ)))
    (hepsZ_bd : ∀ (r : ℕ) {lam : ℝ},
      lpssOptVal M * (1 - 3 * epsX M S η r) ≤ lam →
      epsZ M S η r lam ≤ (1 / 2 : ℝ) * Real.sqrt (S.eps / (2 ^ r : ℝ)) ∧
      epsZ M S η r lam ≤ 1 / 2)
    (lamFn : ℕ → ℝ) (rewStage : ℕ → ℝ)
    (hlp : ∀ r < S.l, lpssOptVal M * (1 - 3 * epsX M S η r) ≤ lamFn r)
    (hrew : ∀ r < S.l,
      ((S.stageLen r - dBar : ℕ) : ℝ) * lamFn r * (1 - epsZ M S η r (lamFn r)) / (1 + S.eps) ≤
        rewStage r) :
    (M.T : ℝ) * lpssOptVal M * (1 - 36 * S.eps) - (dBar : ℝ) * M.wMax * (S.l : ℝ) ≤
      ∑ r ∈ Finset.range S.l, if r < S.l then rewStage r else 0 := by
  have hT_pos : (0 : ℝ) < (M.T : ℝ) := by exact_mod_cast M.hT
  have hstage_rew : ∀ r ∈ Finset.range S.l,
      (S.stageLen r : ℝ) * lpssOptVal M *
          (1 - (5 / 4 : ℝ) * Real.sqrt (S.eps / (2 ^ r : ℝ)) - S.eps) -
        (dBar : ℝ) * M.wMax ≤
      if r < S.l then rewStage r else 0 := by
    intro r hr_mem
    have hr : r < S.l := Finset.mem_range.mp hr_mem
    simp only [hr, ↓reduceIte]
    have ht : dBar ≤ S.stageLen r := by
      have : S.tBase ≤ S.stageLen r := by
        simp only [StageSchedule.stageLen_def]
        exact Nat.le_mul_of_pos_right _ (Nat.pow_pos (by omega))
      omega
    have hdBar_sub : ((S.stageLen r - dBar : ℕ) : ℝ) = (S.stageLen r : ℝ) - (dBar : ℝ) :=
      Nat.cast_sub ht
    have hlam_ge := hlp r hr
    have hez := hepsZ_bd r hlam_ge
    have hineq := stage_rew_ineq (by exact_mod_cast ht : (dBar : ℝ) ≤ (S.stageLen r : ℝ))
      hlpss_pos.le hlpss_le S.eps_pos (epsX_nonneg M S η r) (hepsX_bd r)
      (epsZ_nonneg M S η r (lamFn r)) hez.1 hez.2 (Nat.cast_nonneg dBar)
    rw [← hdBar_sub] at hineq
    have hlow_le : ((S.stageLen r - dBar : ℕ) : ℝ) * (lpssOptVal M * (1 - 3 * epsX M S η r)) *
          (1 - epsZ M S η r (lamFn r)) / (1 + S.eps) ≤
        ((S.stageLen r - dBar : ℕ) : ℝ) * lamFn r *
          (1 - epsZ M S η r (lamFn r)) / (1 + S.eps) := by
      have hez_nn : 0 ≤ 1 - epsZ M S η r (lamFn r) := by linarith [hez.2]
      have h1eps : 0 < 1 + S.eps := by linarith [S.eps_pos]
      gcongr
    exact hineq.trans (hlow_le.trans (hrew r hr))
  have hsqrt_sum : ∑ r ∈ Finset.range S.l,
      (S.stageLen r : ℝ) * Real.sqrt (S.eps / (2 ^ r : ℝ)) ≤ 4 * S.eps * (M.T : ℝ) := by
    have hterm_eq : ∀ r : ℕ,
        (S.stageLen r : ℝ) * Real.sqrt (S.eps / (2 ^ r : ℝ)) =
        S.eps * (M.T : ℝ) * Real.sqrt S.eps * Real.sqrt 2 ^ r := by
      intro r
      rw [S.stageLen_eq_eps_mul r, Real.sqrt_div S.eps_pos.le, sqrt_two_pow_eq r]
      have h2 : (2 ^ r : ℝ) = (Real.sqrt 2 ^ r) ^ 2 := by
        rw [← pow_mul, mul_comm r 2, pow_mul, Real.sq_sqrt (by norm_num)]
      have hpos : 0 < Real.sqrt 2 ^ r := pow_pos (Real.sqrt_pos.mpr (by norm_num)) r
      rw [h2]; field_simp [hpos.ne']
    have hsq_prod : Real.sqrt S.eps * Real.sqrt 2 ^ S.l = 1 := by
      rw [← sqrt_two_pow_eq S.l, ← Real.sqrt_mul S.eps_pos.le, S.eps_mul_pow, Real.sqrt_one]
    calc ∑ r ∈ Finset.range S.l, (S.stageLen r : ℝ) * Real.sqrt (S.eps / (2 ^ r : ℝ))
        = S.eps * (M.T : ℝ) * Real.sqrt S.eps * ∑ r ∈ Finset.range S.l, Real.sqrt 2 ^ r := by
          simp_rw [hterm_eq, ← Finset.mul_sum]
      _ ≤ S.eps * (M.T : ℝ) * Real.sqrt S.eps * (4 * Real.sqrt 2 ^ S.l) :=
          mul_le_mul_of_nonneg_left (geom_sqrt_two_sum_le S.l)
            (mul_nonneg (mul_nonneg S.eps_pos.le hT_pos.le) (Real.sqrt_nonneg _))
      _ = 4 * S.eps * (M.T : ℝ) * (Real.sqrt S.eps * Real.sqrt 2 ^ S.l) := by ring
      _ = 4 * S.eps * (M.T : ℝ) := by rw [hsq_prod, mul_one]
  have hsum_decomp : ∑ r ∈ Finset.range S.l,
      ((S.stageLen r : ℝ) * lpssOptVal M *
          (1 - (5 / 4 : ℝ) * Real.sqrt (S.eps / (2 ^ r : ℝ)) - S.eps) -
        (dBar : ℝ) * M.wMax) =
      (∑ r ∈ Finset.range S.l, (S.stageLen r : ℝ)) * lpssOptVal M * (1 - S.eps) -
      (5 / 4 : ℝ) * lpssOptVal M *
        (∑ r ∈ Finset.range S.l, (S.stageLen r : ℝ) * Real.sqrt (S.eps / (2 ^ r : ℝ))) -
      (dBar : ℝ) * M.wMax * (S.l : ℝ) := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    have h1 : ∑ r ∈ Finset.range S.l, (S.stageLen r : ℝ) * lpssOptVal M *
          (1 - (5 / 4 : ℝ) * Real.sqrt (S.eps / (2 ^ r : ℝ)) - S.eps) =
        (∑ r ∈ Finset.range S.l, (S.stageLen r : ℝ)) * lpssOptVal M * (1 - S.eps) -
        (5 / 4 : ℝ) * lpssOptVal M *
          (∑ r ∈ Finset.range S.l, (S.stageLen r : ℝ) * Real.sqrt (S.eps / (2 ^ r : ℝ))) := by
      rw [Finset.sum_mul, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [h1]; ring
  have htot_lb : (M.T : ℝ) * lpssOptVal M * (1 - 36 * S.eps) -
        (dBar : ℝ) * M.wMax * (S.l : ℝ) ≤
      ∑ r ∈ Finset.range S.l,
        ((S.stageLen r : ℝ) * lpssOptVal M *
            (1 - (5 / 4 : ℝ) * Real.sqrt (S.eps / (2 ^ r : ℝ)) - S.eps) -
          (dBar : ℝ) * M.wMax) := by
    rw [hsum_decomp, stageLen_sum_eq S]
    have h54 : (5 / 4 : ℝ) * lpssOptVal M *
        (∑ r ∈ Finset.range S.l, (S.stageLen r : ℝ) * Real.sqrt (S.eps / (2 ^ r : ℝ))) ≤
        (5 / 4 : ℝ) * lpssOptVal M * (4 * S.eps * (M.T : ℝ)) :=
      mul_le_mul_of_nonneg_left hsqrt_sum (by positivity)
    have hcoef1 : 1 - 36 * S.eps ≤ (1 - S.eps) * (1 - S.eps) - 5 * S.eps := by
      nlinarith [S.eps_pos]
    have hcoef : (M.T : ℝ) * lpssOptVal M * (1 - 36 * S.eps) ≤
        (M.T : ℝ) * (1 - S.eps) * lpssOptVal M * (1 - S.eps) -
        (5 / 4 : ℝ) * lpssOptVal M * (4 * S.eps * (M.T : ℝ)) := by
      have hmul := mul_le_mul_of_nonneg_left hcoef1 (mul_nonneg hT_pos.le hlpss_pos.le)
      linarith
    linarith
  exact htot_lb.trans (Finset.sum_le_sum hstage_rew)

/-! ### Lemma 3.5 & Theorem 1 -/

/-- **Lemma 3.5** (`\label{olem:3.5}`, lines 335–342 & 834): across all active stages
`r \in \{0, \dots, l - 1\}`, the capacity-guarded online adaptive algorithm `adaptiveSafePolicy`
satisfies all `(IP-C)` resource capacity constraints with certainty and achieves total reward at
least `T \tilde{\lambda}^* (1 - 36 \epsilon) - \bar{d}(\delta) w_{\max} l` for every reward type
`i \in \mathcal{I}_r` with probability at least `1 - \epsilon (1 + \epsilon)^\delta`. -/
theorem adaptive_total_reward_bound [Nonempty Ir] [Nonempty Ic]
    [DecidableEq J] [DecidableEq K]
    {M : ReusableResourceModel Ir Ic J K} {Ω : Type*} [MeasurableSpace Ω]
    [MeasurableSpace J] [MeasurableSingletonClass J] {P : Measure Ω}
    (inst : StochasticInstance M Ω P) (pIndep : ProcessIndependence inst)
    (S : StageSchedule M.T) {δ : ℝ} {dBar : ℕ}
    (htail : HasTailBound M δ dBar) (hdBar_le : 2 * dBar ≤ S.tBase)
    (hγ_scale : 1280 *
        Real.log (8 * ((Fintype.card Ir + Fintype.card Ic : ℕ) : ℝ) * (M.T : ℝ) / S.eps) /
        S.eps ^ 2 ≤ gammaParam M) :
    let NI := ((Fintype.card Ir + Fintype.card Ic : ℕ) : ℝ)
    let η := (S.eps / (8 * NI * (S.l : ℝ))) ^ 4
    let θ := S.eps / (10 * (1 + S.eps))
    let πA := adaptiveSafePolicy inst pIndep S (δ + 1 + θ * gammaParam M) (gammaParam M) η dBar
    IsIPCFeasible inst πA ∧
    1 - S.eps * (1 + S.eps) ^ δ ≤
      P.real {ω | ∀ i : Ir,
        (M.T : ℝ) * lpssOptVal M * (1 - 36 * S.eps) - (dBar : ℝ) * M.wMax * (S.l : ℝ) ≤
          ∑ t : Fin M.T, ∑ k : K, inst.reward t i (inst.arrival t ω) k ω * πA.X t ω k} := by
  intro NI η θ πA
  let δ' := δ + 1 + θ * gammaParam M
  refine ⟨adaptiveSafePolicy_isIPCFeasible inst pIndep S δ' (gammaParam M) η dBar, ?_⟩
  have _ : IsProbabilityMeasure P := inst.hP
  rw [hasTailBound_def] at htail
  obtain ⟨xStar, hx_feas⟩ := exists_lpssOptimal M
  let γ := gammaParam M
  obtain ⟨hT_pos, _, _, _, _, hNI_pos, _⟩ := adaptive_schedule_facts M S
  obtain ⟨hγ_pos, _⟩ := adaptive_gamma_scale_facts M S hγ_scale
  have hγ_lam : γ ≤ (M.T : ℝ) * lpssOptVal M / M.wMax := gammaParam_le_mul_lpssOptVal M
  have hlamStar_pos : 0 < lpssOptVal M := by
    have h1 : 0 < γ * M.wMax := mul_pos hγ_pos M.hwMax
    have h2 : γ * M.wMax ≤ (M.T : ℝ) * lpssOptVal M := (le_div_iff₀ M.hwMax).mp hγ_lam
    nlinarith
  have hlamStar_le : lpssOptVal M ≤ M.wMax := lpssOptVal_le_wMax M
  obtain ⟨hepsX_bd, hepsX_sixth⟩ := adaptive_epsX_bounds M S hγ_scale
  have hepsZ_bd : ∀ (r : ℕ) {lam : ℝ},
      lpssOptVal M * (1 - 3 * epsX M S η r) ≤ lam →
      epsZ M S η r lam ≤ (1 / 2 : ℝ) * Real.sqrt (S.eps / (2 ^ r : ℝ)) ∧
      epsZ M S η r lam ≤ 1 / 2 := fun r lam hlam ↦
    adaptive_epsZ_bounds M S hγ_scale hγ_lam hlamStar_pos r
      (le_trans (by nlinarith [hepsX_sixth r]) hlam)
  let lamLow : ℕ → ℝ := fun r ↦ lpssOptVal M * (1 - 3 * epsX M S η r)
  let GoodLP : ∀ (r : ℕ), r < S.l → Set Ω := fun r hr ↦
    {ω | lamLow r ≤ stageLambda M S η r (stageEmpiricalProb inst S hr ω) ∧
      stageLambda M S η r (stageEmpiricalProb inst S hr ω) ≤ lpssOptVal M}
  let BadResGuard : ∀ (r : ℕ), r < S.l → Set Ω := fun r hr ↦
    {ω | ∃ (t₀ : Fin (S.stageLen r)) (i : Ic),
      t₀.val + dBar < S.stageLen r ∧
      (1 - θ) * M.c i <
        (∑ τ ∈ Finset.univ.filter (fun τ : Fin (S.stageLen r) ↦ τ.val < t₀.val),
          stageY inst S hr (adaptiveStageActions inst S δ' γ η dBar hr ω) i τ t₀ ω) + M.aMax}
  let BadRew : ∀ (r : ℕ), r < S.l → Set Ω := fun r hr ↦
    {ω | ∃ i : Ir,
      ∑ τ : Fin (S.stageLen r),
        stageZ inst S hr (adaptiveStageActions inst S δ' γ η dBar hr ω) i τ ω <
      ((S.stageLen r - dBar : ℕ) : ℝ) *
        stageLambda M S η r (stageEmpiricalProb inst S hr ω) *
        (1 - epsZ M S η r (stageLambda M S η r (stageEmpiricalProb inst S hr ω))) / (1 + S.eps)}
  let BadCarryStage : ∀ (r : ℕ), r < S.l → Set Ω := fun r hr ↦
    ⋃ t₀ ∈ (Finset.univ : Finset (Fin (S.stageLen r))), ⋃ i ∈ (Finset.univ : Finset Ic),
      {ω | θ * M.c i < stageCarryYhat inst pIndep S δ' γ η dBar hr t₀ i ω}
  let BadStage : ℕ → Set Ω := fun r ↦
    if hr : r < S.l then (GoodLP r hr)ᶜ ∪ BadResGuard r hr ∪ BadRew r hr else ∅
  let AllBadCarry : Set Ω := ⋃ r ∈ Finset.range S.l,
    if hr : r < S.l then BadCarryStage r hr else ∅
  let AllBad : Set Ω := AllBadCarry ∪ ⋃ r ∈ Finset.range S.l, BadStage r
  have hAllBadCarry_le : P.real AllBadCarry ≤ S.eps / 4 := by
    have hstage_carry : ∀ r ∈ Finset.range S.l,
        P.real (if hr : r < S.l then BadCarryStage r hr else ∅) ≤
          (S.stageLen r : ℝ) * (Fintype.card Ic : ℝ) * (S.eps / (4 * NI * (M.T : ℝ))) := by
      intro r hr_mem
      have hr : r < S.l := Finset.mem_range.mp hr_mem
      simp only [hr, ↓reduceDIte]
      calc P.real (BadCarryStage r hr)
          ≤ ∑ t₀ : Fin (S.stageLen r), P.real (⋃ i ∈ (Finset.univ : Finset Ic),
              {ω | θ * M.c i < stageCarryYhat inst pIndep S δ' γ η dBar hr t₀ i ω}) :=
            finset_measureReal_biUnion_le _ _
        _ ≤ ∑ t₀ : Fin (S.stageLen r), ∑ i : Ic,
              P.real {ω | θ * M.c i < stageCarryYhat inst pIndep S δ' γ η dBar hr t₀ i ω} :=
            Finset.sum_le_sum fun _ _ ↦ finset_measureReal_biUnion_le _ _
        _ ≤ ∑ _t₀ : Fin (S.stageLen r), ∑ _i : Ic, S.eps / (4 * NI * (M.T : ℝ)) :=
            Finset.sum_le_sum fun t₀ _ ↦ Finset.sum_le_sum fun i _ ↦
              adaptive_carryover_prob_le inst pIndep S (hasTailBound_iff.mpr htail) hγ_scale δ' η
                hr t₀ i
        _ = (S.stageLen r : ℝ) * (Fintype.card Ic : ℝ) * (S.eps / (4 * NI * (M.T : ℝ))) := by
            simp [Finset.sum_const, nsmul_eq_mul]; ring
    have hlen_le_T : ∑ r ∈ Finset.range S.l, (S.stageLen r : ℝ) ≤ (M.T : ℝ) := by
      rw [stageLen_sum_eq S]; nlinarith [S.eps_pos, hT_pos]
    have hcard_le : (Fintype.card Ic : ℝ) ≤ NI := by
      dsimp only [NI]; exact_mod_cast Nat.le_add_left (Fintype.card Ic) (Fintype.card Ir)
    have hfrac_nn : 0 ≤ S.eps / (4 * NI * (M.T : ℝ)) :=
      div_nonneg S.eps_pos.le (mul_nonneg (mul_nonneg (by norm_num) hNI_pos.le) hT_pos.le)
    calc P.real AllBadCarry
        ≤ ∑ r ∈ Finset.range S.l, P.real (if hr : r < S.l then BadCarryStage r hr else ∅) :=
          finset_measureReal_biUnion_le _ _
      _ ≤ ∑ r ∈ Finset.range S.l,
            (S.stageLen r : ℝ) * (Fintype.card Ic : ℝ) * (S.eps / (4 * NI * (M.T : ℝ))) :=
          Finset.sum_le_sum hstage_carry
      _ = (∑ r ∈ Finset.range S.l, (S.stageLen r : ℝ)) *
            ((Fintype.card Ic : ℝ) * (S.eps / (4 * NI * (M.T : ℝ)))) := by
          rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun _ _ ↦ by ring
      _ ≤ (M.T : ℝ) * (NI * (S.eps / (4 * NI * (M.T : ℝ)))) :=
          mul_le_mul hlen_le_T (mul_le_mul_of_nonneg_right hcard_le hfrac_nn)
            (mul_nonneg (Nat.cast_nonneg _) hfrac_nn) hT_pos.le
      _ = S.eps / 4 := by
          rw [show (M.T : ℝ) * (NI * (S.eps / (4 * NI * (M.T : ℝ)))) =
              (NI * (M.T : ℝ)) / (NI * (M.T : ℝ)) * (S.eps / 4) by ring,
            div_self (mul_ne_zero hNI_pos.ne' hT_pos.ne'), one_mul]
  have hAllBad_le : P.real AllBad ≤ S.eps * (1 + S.eps) ^ δ := by
    have hstage_le : ∀ r ∈ Finset.range S.l, P.real (BadStage r) ≤
        2 * η + ((S.stageLen r : ℝ) / (8 * (M.T : ℝ))) * S.eps * (1 + S.eps) ^ (δ + 1) +
        (Fintype.card Ir : ℝ) * (η / (2 * NI * (S.l : ℝ))) ^ ((1 / 4 : ℝ)) := fun r hr_mem ↦ by
      have hr : r < S.l := Finset.mem_range.mp hr_mem
      dsimp only [BadStage]
      simp only [hr, ↓reduceDIte]
      exact adaptive_stage_bad_prob_le inst pIndep S (hasTailBound_iff.mpr htail) hdBar_le
        hγ_scale hx_feas hr
    calc P.real AllBad
        ≤ P.real AllBadCarry + P.real (⋃ r ∈ Finset.range S.l, BadStage r) :=
          measureReal_union_le _ _
      _ ≤ S.eps / 4 + ∑ r ∈ Finset.range S.l, P.real (BadStage r) :=
          add_le_add hAllBadCarry_le (finset_measureReal_biUnion_le _ _)
      _ ≤ S.eps / 4 + ∑ r ∈ Finset.range S.l,
            (2 * η + ((S.stageLen r : ℝ) / (8 * (M.T : ℝ))) * S.eps * (1 + S.eps) ^ (δ + 1) +
              (Fintype.card Ir : ℝ) * (η / (2 * NI * (S.l : ℝ))) ^ ((1 / 4 : ℝ))) :=
          add_le_add le_rfl (Finset.sum_le_sum hstage_le)
      _ ≤ S.eps * (1 + S.eps) ^ δ := adaptive_allBad_sum_le M S htail.1
  have hAllBad_meas : MeasurableSet AllBad := by
    refine MeasurableSet.union ?_ ?_
    · refine Finset.measurableSet_biUnion _ fun r _ ↦ ?_
      by_cases hr : r < S.l
      · simp only [hr, ↓reduceDIte]
        refine Finset.measurableSet_biUnion _ fun t₀ _ ↦ Finset.measurableSet_biUnion _ fun i _ ↦ ?_
        exact measurableSet_lt measurable_const
          (measurable_stageCarryYhat inst pIndep S δ' γ η dBar hr t₀ i)
      · simp only [hr, ↓reduceDIte, MeasurableSet.empty]
    · refine Finset.measurableSet_biUnion _ fun r _ ↦ ?_
      dsimp only [BadStage]
      by_cases hr : r < S.l
      · simp only [hr, ↓reduceDIte]
        have hlam_m := (measurable_stageLambda_strictPast inst pIndep S η hr
          (S.stageTime hr ⟨0, S.stageLen_pos r⟩) le_rfl).mono
          (blockSigma_atom_le inst pIndep.coin pIndep.coin_meas _) le_rfl
        have hact_m : ∀ (τ : Fin (S.stageLen r)) (k : K),
            Measurable (fun ω ↦ if adaptiveStageActions inst S δ' γ η dBar hr ω τ = k
              then (1 : ℝ) else 0) := fun τ k ↦
          ((measurable_adaptiveStageActions_noDur inst pIndep S δ' γ η dBar hr τ.val τ.2 k).mono
            (blockSigma_mono (noDurHistBlockSet_subset_histBlockSet _ _)) le_rfl).mono
            (blockSigma_atom_le inst pIndep.coin pIndep.coin_meas _) le_rfl
        have hGoodLP_m : MeasurableSet (GoodLP r hr) :=
          (measurableSet_Ici.preimage hlam_m).inter (measurableSet_Iic.preimage hlam_m)
        refine (hGoodLP_m.compl.union ?_).union ?_
        · have hres_eq : BadResGuard r hr = ⋃ (t₀ : Fin (S.stageLen r)) (i : Ic),
              {ω | t₀.val + dBar < S.stageLen r ∧ (1 - θ) * M.c i <
                (∑ τ ∈ Finset.univ.filter (fun τ : Fin (S.stageLen r) ↦ τ.val < t₀.val),
                  stageY inst S hr (adaptiveStageActions inst S δ' γ η dBar hr ω)
                    i τ t₀ ω) + M.aMax} := by
            ext ω; simp [BadResGuard]
          rw [hres_eq]
          refine MeasurableSet.iUnion fun t₀ ↦ MeasurableSet.iUnion fun i ↦ ?_
          by_cases hbuf : t₀.val + dBar < S.stageLen r
          · simp only [hbuf, true_and]
            refine measurableSet_lt measurable_const (Measurable.add_const ?_ _)
            exact Finset.measurable_sum _ fun τ _ ↦ measurable_stageY inst S hr i τ t₀ (hact_m τ)
          · simp only [hbuf, false_and, Set.ofPred_false, MeasurableSet.empty]
        · have hrew_eq : BadRew r hr = ⋃ i : Ir,
              {ω | ∑ τ : Fin (S.stageLen r),
                stageZ inst S hr (adaptiveStageActions inst S δ' γ η dBar hr ω) i τ ω <
                ((S.stageLen r - dBar : ℕ) : ℝ) *
                  stageLambda M S η r (stageEmpiricalProb inst S hr ω) *
                  (1 - epsZ M S η r (stageLambda M S η r (stageEmpiricalProb inst S hr ω))) /
                  (1 + S.eps)} := by
            ext ω; simp [BadRew]
          rw [hrew_eq]
          refine MeasurableSet.iUnion fun i ↦ ?_
          have hez_m : Measurable (fun ω ↦ epsZ M S η r
              (stageLambda M S η r (stageEmpiricalProb inst S hr ω))) := by
            simp only [epsZ_def]
            exact Measurable.ite (measurableSet_Ioi.preimage hlam_m)
              (measurable_const.div (measurable_const.mul hlam_m)).sqrt measurable_const
          exact measurableSet_lt (Finset.measurable_sum _ fun τ _ ↦
              measurable_stageZ inst S hr i τ (hact_m τ))
            (((measurable_const.mul hlam_m).mul (measurable_const.sub hez_m)).div_const _)
      · simp only [hr, ↓reduceDIte, MeasurableSet.empty]
  have hgood_sub : AllBadᶜ ⊆ {ω | ∀ i : Ir,
      (M.T : ℝ) * lpssOptVal M * (1 - 36 * S.eps) - (dBar : ℝ) * M.wMax * (S.l : ℝ) ≤
        ∑ t : Fin M.T, ∑ k : K, inst.reward t i (inst.arrival t ω) k ω * πA.X t ω k} := by
    intro ω hω
    simp only [AllBad, AllBadCarry, Set.mem_compl_iff, Set.mem_union, Set.mem_iUnion,
      Finset.mem_range, exists_prop, not_or, not_exists, not_and] at hω
    obtain ⟨hcarry_not, hstage_not⟩ := hω
    have hcarry_ok : ∀ (r : ℕ) (hr : r < S.l) (t₀ : Fin (S.stageLen r)) (i : Ic),
        stageCarryYhat inst pIndep S δ' γ η dBar hr t₀ i ω ≤ θ * M.c i := by
      intro r hr t₀ i
      have h1 := hcarry_not r hr
      simp only [hr, ↓reduceDIte, BadCarryStage, Set.mem_iUnion, Finset.mem_univ,
        Set.mem_ofPred_eq, not_exists, not_lt] at h1
      exact h1 t₀ trivial i trivial
    have hcap_in : ∀ (r : ℕ) (hr : r < S.l) (t₀ : Fin (S.stageLen r)),
        t₀.val + dBar < S.stageLen r → ∀ i : Ic,
        (∑ τ ∈ Finset.univ.filter (fun τ : Fin (S.stageLen r) ↦ τ.val < t₀.val),
          stageY inst S hr (adaptiveStageActions inst S δ' γ η dBar hr ω) i τ t₀ ω) +
          M.aMax ≤ (1 - θ) * M.c i := by
      intro r hr t₀ hbuf i
      have hnot := hstage_not r hr
      dsimp only [BadStage] at hnot
      simp only [hr, ↓reduceDIte, Set.mem_union, not_or] at hnot
      have hres := hnot.1.2
      simp only [BadResGuard, Set.mem_ofPred_eq, not_exists, not_and, not_lt] at hres
      exact hres t₀ i hbuf
    have hsafe := adaptiveSafePolicy_eq_of_split_overflow inst pIndep S δ' γ η θ dBar ω
      hcarry_ok hcap_in
    intro i
    have hdBar_1 : dBar ≤ S.tBase := by omega
    have hlp_ω : ∀ r (hr : r < S.l), lamLow r ≤
        if hr' : r < S.l then stageLambda M S η r (stageEmpiricalProb inst S hr' ω) else 0 := by
      intro r hr
      have hnot := hstage_not r hr
      dsimp only [BadStage] at hnot
      simp only [hr, ↓reduceDIte, Set.mem_union, not_or] at hnot
      have hlp : ω ∈ GoodLP r hr := by simpa using hnot.1.1
      simpa only [hr, ↓reduceDIte] using hlp.1
    have hrew_ω : ∀ r (hr : r < S.l),
        ((S.stageLen r - dBar : ℕ) : ℝ) *
          (if hr' : r < S.l then stageLambda M S η r (stageEmpiricalProb inst S hr' ω) else 0) *
          (1 - epsZ M S η r (if hr' : r < S.l then
            stageLambda M S η r (stageEmpiricalProb inst S hr' ω) else 0)) / (1 + S.eps) ≤
        if hr' : r < S.l then
          ∑ τ : Fin (S.stageLen r),
            stageZ inst S hr' (adaptiveStageActions inst S δ' γ η dBar hr' ω) i τ ω
        else 0 := by
      intro r hr
      have hnot := hstage_not r hr
      dsimp only [BadStage] at hnot
      simp only [hr, ↓reduceDIte, Set.mem_union, not_or] at hnot
      have hrew := hnot.2
      simp only [BadRew, Set.mem_ofPred_eq, not_exists, not_lt] at hrew
      simpa only [hr, ↓reduceDIte] using hrew i
    have htot := adaptive_good_reward_lb M S hdBar_1 hlamStar_pos hlamStar_le hepsX_bd hepsZ_bd
      (fun r ↦ if hr : r < S.l then stageLambda M S η r (stageEmpiricalProb inst S hr ω) else 0)
      (fun r ↦ if hr : r < S.l then
        ∑ τ : Fin (S.stageLen r),
          stageZ inst S hr (adaptiveStageActions inst S δ' γ η dBar hr ω) i τ ω
        else 0)
      (fun r hr ↦ hlp_ω r hr) (fun r hr ↦ hrew_ω r hr)
    have hsum_eq :
        (∑ r ∈ Finset.range S.l, if r < S.l then
          if hr : r < S.l then
            ∑ τ : Fin (S.stageLen r),
              stageZ inst S hr (adaptiveStageActions inst S δ' γ η dBar hr ω) i τ ω
          else 0 else 0) =
        ∑ r ∈ Finset.range S.l, if hr : r < S.l then
          ∑ τ : Fin (S.stageLen r),
            stageZ inst S hr (adaptiveStageActions inst S δ' γ η dBar hr ω) i τ ω
        else 0 := by
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      by_cases hr : r < S.l <;> simp [hr]
    rw [hsum_eq] at htot
    exact htot.trans (stage_sum_reward_le_total inst pIndep S δ' γ η dBar ω hsafe i)
  calc 1 - S.eps * (1 + S.eps) ^ δ
      ≤ 1 - P.real AllBad := by linarith
    _ = P.real AllBadᶜ := by rw [measureReal_compl hAllBad_meas, probReal_univ]
    _ ≤ P.real {ω | ∀ i : Ir,
          (M.T : ℝ) * lpssOptVal M * (1 - 36 * S.eps) - (dBar : ℝ) * M.wMax * (S.l : ℝ) ≤
            ∑ t : Fin M.T, ∑ k : K, inst.reward t i (inst.arrival t ω) k ω * πA.X t ω k} :=
        measureReal_mono hgood_sub

/-- **Theorem 1** (`\label{othm:main}`, lines 203–208): without knowing the customer arrival
distribution `p`, the capacity-guarded online adaptive algorithm `adaptiveSafePolicy` satisfies
all `(IP-C)` resource capacity constraints with certainty and achieves total reward at least
`(1 - \delta / \gamma) T \lambda^* (1 - 36 \epsilon) - \bar{d}(\delta) w_{\max} (1 + l)`
for every reward type `i \in \mathcal{I}_r` with probability at least
`1 - \epsilon (1 + \epsilon)^\delta`. -/
theorem adaptive_near_optimal_reward [Nonempty Ir] [Nonempty Ic]
    [DecidableEq J] [DecidableEq K]
    {M : ReusableResourceModel Ir Ic J K} {Ω : Type*} [MeasurableSpace Ω]
    [MeasurableSpace J] [MeasurableSingletonClass J] {P : Measure Ω}
    (inst : StochasticInstance M Ω P) (pIndep : ProcessIndependence inst)
    (S : StageSchedule M.T) {δ : ℝ} {dBar : ℕ}
    (htail : HasTailBound M δ dBar) (hdBar_le : 2 * dBar ≤ S.tBase)
    (hγ_scale : 1280 *
        Real.log (8 * ((Fintype.card Ir + Fintype.card Ic : ℕ) : ℝ) * (M.T : ℝ) / S.eps) /
        S.eps ^ 2 ≤ gammaParam M) :
    let NI := ((Fintype.card Ir + Fintype.card Ic : ℕ) : ℝ)
    let η := (S.eps / (8 * NI * (S.l : ℝ))) ^ 4
    let θ := S.eps / (10 * (1 + S.eps))
    let πA := adaptiveSafePolicy inst pIndep S (δ + 1 + θ * gammaParam M) (gammaParam M) η dBar
    IsIPCFeasible inst πA ∧
    1 - S.eps * (1 + S.eps) ^ δ ≤
      P.real {ω | ∀ i : Ir,
        (1 - δ / gammaParam M) * (M.T : ℝ) * lpeOptVal M * (1 - 36 * S.eps) -
          (dBar : ℝ) * M.wMax * (1 + (S.l : ℝ)) ≤
          ∑ t : Fin M.T, ∑ k : K, inst.reward t i (inst.arrival t ω) k ω * πA.X t ω k} := by
  intro NI η θ πA
  have _ : IsProbabilityMeasure P := inst.hP
  obtain ⟨hfeas, hprob⟩ := adaptive_total_reward_bound inst pIndep S htail hdBar_le hγ_scale
  refine ⟨hfeas, ?_⟩
  rw [hasTailBound_def] at htail
  have hT_pos : (0 : ℝ) < (M.T : ℝ) := by exact_mod_cast M.hT
  have hNI_ge : (2 : ℝ) ≤ NI := by
    have : 2 ≤ Fintype.card Ir + Fintype.card Ic := Nat.add_le_add Fintype.card_pos Fintype.card_pos
    dsimp only [NI]; exact_mod_cast this
  have hNI_pos : 0 < NI := by linarith
  have hγ_ge1 : 1 ≤ gammaParam M := by
    have hL_ge : 1 ≤ Real.log (8 * NI * (M.T : ℝ) / S.eps) := by
      have harg_pos : 0 < 8 * NI * (M.T : ℝ) / S.eps :=
        div_pos (mul_pos (mul_pos (by norm_num) hNI_pos) hT_pos) S.eps_pos
      refine (Real.le_log_iff_exp_le harg_pos).mpr ?_
      have he1 : Real.exp 1 ≤ 3 := (lt_trans Real.exp_one_lt_d9 (by norm_num)).le
      have hT1 : (1 : ℝ) ≤ (M.T : ℝ) := by exact_mod_cast M.hT
      have harg : 16 ≤ 8 * NI * (M.T : ℝ) / S.eps := by
        rw [le_div_iff₀ S.eps_pos]; nlinarith [S.eps_le_half]
      linarith
    have h1 : 1 ≤ 1280 * Real.log (8 * NI * (M.T : ℝ) / S.eps) / S.eps ^ 2 := by
      rw [le_div_iff₀ (sq_pos_of_pos S.eps_pos)]
      have hsq : S.eps ^ 2 ≤ 1 / 4 := by nlinarith [S.eps_pos, S.eps_le_half]
      nlinarith
    exact h1.trans hγ_scale
  have hδγ : δ ≤ gammaParam M := htail.2.1.le.trans hγ_ge1
  by_cases h36 : 0 ≤ 1 - 36 * S.eps
  · refine hprob.trans (measureReal_mono fun ω hω i ↦ ?_)
    have hbounds := (lpssOptVal_bounds M (hasTailBound_iff.mpr htail) hδγ).1
    have hmul := mul_le_mul_of_nonneg_right hbounds h36
    have h1m_nn : 0 ≤ 1 - δ / gammaParam M :=
      sub_nonneg.mpr ((div_le_one (by linarith)).mpr hδγ)
    have h1m_le1 : 1 - δ / gammaParam M ≤ 1 :=
      sub_le_self 1 (div_nonneg htail.1 (by linarith))
    have hprod_le1 : (1 - δ / gammaParam M) * (1 - 36 * S.eps) ≤ 1 := by nlinarith [S.eps_pos]
    have hwd : (1 - δ / gammaParam M) * (1 - 36 * S.eps) * ((dBar : ℝ) * M.wMax) ≤
        (dBar : ℝ) * M.wMax :=
      mul_le_of_le_one_left (mul_nonneg (Nat.cast_nonneg _) M.hwMax.le) hprod_le1
    linarith [hω i]
  · push Not at h36
    have huniv : {ω | ∀ i : Ir,
        (1 - δ / gammaParam M) * (M.T : ℝ) * lpeOptVal M * (1 - 36 * S.eps) -
          (dBar : ℝ) * M.wMax * (1 + (S.l : ℝ)) ≤
          ∑ t : Fin M.T, ∑ k : K, inst.reward t i (inst.arrival t ω) k ω * πA.X t ω k} =
        Set.univ := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
      intro i
      have h1m_nn : 0 ≤ 1 - δ / gammaParam M :=
        sub_nonneg.mpr ((div_le_one (by linarith)).mpr hδγ)
      have hlpe_nn : 0 ≤ lpeOptVal M := lpeOptVal_nonneg M
      have hlhs_np : (1 - δ / gammaParam M) * (M.T : ℝ) * lpeOptVal M * (1 - 36 * S.eps) -
          (dBar : ℝ) * M.wMax * (1 + (S.l : ℝ)) ≤ 0 := by
        have h1 : (1 - δ / gammaParam M) * (M.T : ℝ) * lpeOptVal M * (1 - 36 * S.eps) ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos
            (mul_nonneg (mul_nonneg h1m_nn hT_pos.le) hlpe_nn) h36.le
        have h2 : 0 ≤ (dBar : ℝ) * M.wMax * (1 + (S.l : ℝ)) :=
          mul_nonneg (mul_nonneg (Nat.cast_nonneg _) M.hwMax.le) (by positivity)
        linarith
      have hrhs_nn : 0 ≤ ∑ t : Fin M.T, ∑ k : K,
          inst.reward t i (inst.arrival t ω) k ω * πA.X t ω k :=
        Finset.sum_nonneg fun t _ ↦ Finset.sum_nonneg fun k _ ↦
          mul_nonneg (inst.reward_bounds t i _ k ω).1 (policy_X_nonneg πA t ω k)
      exact hlhs_np.trans hrhs_nn
    rw [huniv, probReal_univ]
    have h1eps : 0 < 1 + S.eps := by linarith [S.eps_pos]
    have hnn : 0 ≤ S.eps * (1 + S.eps) ^ δ := mul_nonneg S.eps_pos.le (Real.rpow_nonneg h1eps.le _)
    linarith

/-- **Bounded-Support Corollary** (Remark at lines 191 & 209): when usage durations are
supported on `[0, d_{\mathrm{UB}}]` almost surely, taking `\delta = 0` and `\bar{d}(0) =
d_{\mathrm{UB}}` gives total reward at least
`T \lambda^* (1 - 36 \epsilon) - d_{\mathrm{UB}} w_{\max} (1 + l)` with probability at least
`1 - \epsilon`. -/
theorem adaptive_near_optimal_reward_bounded_support [Nonempty Ir] [Nonempty Ic]
    [DecidableEq J] [DecidableEq K]
    {M : ReusableResourceModel Ir Ic J K} {Ω : Type*} [MeasurableSpace Ω]
    [MeasurableSpace J] [MeasurableSingletonClass J] {P : Measure Ω}
    (inst : StochasticInstance M Ω P) (pIndep : ProcessIndependence inst)
    (S : StageSchedule M.T) {dUB : ℕ}
    (hdUB_bound : ∀ (t : Fin M.T) (i : Ic) (ω : Ω), inst.duration t i ω ≤ dUB)
    (hdUB_le : 2 * dUB ≤ S.tBase)
    (hγ_scale : 1280 *
        Real.log (8 * ((Fintype.card Ir + Fintype.card Ic : ℕ) : ℝ) * (M.T : ℝ) / S.eps) /
        S.eps ^ 2 ≤ gammaParam M) :
    let NI := ((Fintype.card Ir + Fintype.card Ic : ℕ) : ℝ)
    let η := (S.eps / (8 * NI * (S.l : ℝ))) ^ 4
    let θ := S.eps / (10 * (1 + S.eps))
    let πA := adaptiveSafePolicy inst pIndep S (1 + θ * gammaParam M) (gammaParam M) η dUB
    IsIPCFeasible inst πA ∧
    1 - S.eps ≤
      P.real {ω | ∀ i : Ir,
        (M.T : ℝ) * lpeOptVal M * (1 - 36 * S.eps) -
          (dUB : ℝ) * M.wMax * (1 + (S.l : ℝ)) ≤
          ∑ t : Fin M.T, ∑ k : K, inst.reward t i (inst.arrival t ω) k ω * πA.X t ω k} := by
  have _ : IsProbabilityMeasure P := inst.hP
  have hdUB_T : dUB ≤ M.T := by
    have h2 : 2 ≤ 2 ^ S.l := by
      have : 2 ^ 1 ≤ 2 ^ S.l := Nat.pow_le_pow_right (by omega) S.hl
      simpa using this
    have : S.tBase * 2 ≤ S.tBase * 2 ^ S.l := Nat.mul_le_mul_left _ h2
    have := S.htBase; have := S.hT_eq
    omega
  have htail : HasTailBound M 0 dUB := by
    rw [hasTailBound_iff]
    refine ⟨le_rfl, zero_lt_one, hdUB_T, fun i ↦ Finset.sum_nonpos fun s hs ↦ ?_⟩
    have hs_ge : dUB + 1 ≤ s := (Finset.mem_Icc.mp hs).1
    rw [← inst.duration_tail ⟨0, M.hT⟩ i s, measureReal_def]
    have hemp : {ω | s ≤ inst.duration ⟨0, M.hT⟩ i ω} = ∅ := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_le]
      have := hdUB_bound ⟨0, M.hT⟩ i ω
      omega
    rw [hemp, measure_empty, ENNReal.toReal_zero]
  have hmain := adaptive_near_optimal_reward inst pIndep S htail hdUB_le hγ_scale
  dsimp only at hmain ⊢
  rw [zero_add, zero_div, sub_zero, one_mul, Real.rpow_zero, mul_one] at hmain
  exact hmain

end AdaptiveMultiStageAnalysis

end Papers.arxiv_2308_00281
