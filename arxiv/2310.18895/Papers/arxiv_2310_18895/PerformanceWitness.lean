module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jingzhou Sun, Lehan Wang, Zhaojun Nan,
   Yuxuan Sun, Sheng Zhou, Zhisheng Niu, "Optimizing Task-Specific Timeliness With Edge-Assisted
   Scheduling for Status Update", arXiv:2310.18895 (v1), https://arxiv.org/abs/2310.18895.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2310_18895.Defs
public import Papers.arxiv_2310_18895.MaxWeight
public import Papers.arxiv_2310_18895.PowerConjugate
public import Papers.arxiv_2310_18895.PerformanceBound
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability

/-! # Counterexamples and Non-Vacuity Witness for Proposition 1

Formalizes explicit counterexamples for the literal hypotheses and intermediate steps in
`Appendix.tex` and `3-Policy.tex`, together with a joint non-vacuity trajectory witness for
`proposition_prop_2`, `proposition_prop_2_paperB`, and `remark_linear_performance_ratio`.

All results are proved under standard Lean axioms (`0 sorry`, `0 axiom`).

## Main declarations

* `Papers.«arxiv-2310.18895».appendix_drift_literal_counterexample`
* `Papers.«arxiv-2310.18895».appendix_diff_literal_counterexample`
* `Papers.«arxiv-2310.18895».prop2_literal_counterexample`
* `Papers.«arxiv-2310.18895».exists_nondegenerate_prop2_witness`
-/

namespace Papers.arxiv_2310_18895

open MeasureTheory Filter Set
open scoped BigOperators Topology

public section
noncomputable section

/-! ### 1. Counterexamples for Literal Hypotheses (`Appendix.tex` & `3-Policy.tex`) -/

/-- Explicit counterexample to `Appendix.tex:206`: when `E_bar > (1/2) * max E_l E_t` (here
`E_bar = 99/100`, `E_l = E_t = 1`, `V = 100`), an idle slot `u_l = u_t = 0` exceeds the
paper's `driftConstantPaper`, while `driftConstant` still bounds it. -/
theorem appendix_drift_literal_counterexample :
    let E_l : Fin 1 → ℝ := fun _ ↦ 1
    let E_t : Fin 1 → ℝ := fun _ ↦ 1
    let E_bar : Fin 1 → ℝ := fun _ ↦ 99 / 100
    let V : ℝ := 100
    (∀ n, 0 < E_l n ∧ 0 < E_t n ∧ E_bar n ≤ min (E_l n) (E_t n)) ∧
    (V / 2) * (slotEnergy (E_l 0) (E_t 0) 0 0 - E_bar 0) ^ 2 >
      driftConstantPaper V E_l E_t E_bar ∧
    (V / 2) * (slotEnergy (E_l 0) (E_t 0) 0 0 - E_bar 0) ^ 2 ≤
      driftConstant V E_l E_t E_bar := by
  intro E_l E_t E_bar V
  refine ⟨fun _ ↦ by dsimp [E_l, E_t, E_bar]; norm_num, ?_, ?_⟩
  · dsimp [E_l, E_t, E_bar, V]
    rw [driftConstantPaper_def, slotEnergy_def, Fin.sum_univ_one]
    norm_num
  · dsimp [E_l, E_t, E_bar, V]
    rw [driftConstant_def, slotEnergy_def, Fin.sum_univ_one]
    norm_num

/-- Explicit counterexample to the intermediate step in `Appendix.tex:314,325`: for `α = 1`,
`p = 1/4`, `h = 1`, the loose slot bound `h * (f h - f (h - 1)) = 1` strictly exceeds
`p * f h = 1/4`, and for unit peak age `ĥ = 1` the denominator `(ĥ - 1 : ℝ)` vanishes.
(Proposition 1 itself still holds for all `0 < p` by bounding the exact age-potential increment
`W_n(h) - W_n(h - 1) ≤ p * f_n(h)` directly via `priorityUnit_power_step_sub_le`.) -/
theorem appendix_diff_literal_counterexample :
    let α : ℝ := 1
    let p : ℝ := 1 / 4
    let f : ℕ → ℝ := fun x ↦ α * (x : ℝ) ^ p
    0 < α ∧ 0 < p ∧
    (1 : ℝ) * (f 1 - f (1 - 1)) > p * f 1 ∧
    ((1 : ℕ) - 1 : ℝ) = 0 := by
  intro α p f
  refine ⟨one_pos, by norm_num, ?_, by norm_num⟩
  simp [α, p, f]
  norm_num

/-- Explicit counterexample refuting the literal statement of Proposition 1 (`\label{prop-2}`,
`3-Policy.tex:183-193`) when `E_bar > min E_l E_t`: for `Fin 1`, `M = 1`, `α = 1`, `p = 1`,
`E_l = E_t = 1`, `E_bar = 10`, `V = 1/1000`, the actual `maxWeightSchedule` trajectory yields
`J_MW = 1`, `J* = 1/20`, `B_paper = 81/2000`, and `(J_MW / 2)^2 = 1/4 > 2081/40000 = J*(B + J_MW)`.
-/
theorem prop2_literal_counterexample :
    let E_l : Fin 1 → ℝ := fun _ ↦ 1
    let E_t : Fin 1 → ℝ := fun _ ↦ 1
    let E_bar : Fin 1 → ℝ := fun _ ↦ 10
    let α : Fin 1 → ℝ := fun _ ↦ 1
    let p : ℝ := 1
    let V : ℝ := 1 / 1000
    let f : Fin 1 → ℕ → ℝ := fun n x ↦ α n * (x : ℝ) ^ p
    let f_tilde : Fin 1 → ℝ → ℝ := fun n ↦ powerExtPenalty (α n) p
    let h : Fin 1 → ℕ → ℕ := fun _ _ ↦ 1
    let Q : Fin 1 → ℕ → ℝ := fun _ _ ↦ 0
    let w_l : ℕ → Fin 1 → ℝ := fun k n ↦ priorityUnit (f_tilde n) (h n k) - V * E_l n * Q n k
    let w_t : ℕ → Fin 1 → ℝ := fun k n ↦ priorityUnit (f_tilde n) (h n k) - V * E_t n * Q n k
    let J_MW : ℝ := limsup (fun K : ℕ ↦
      (1 / (K : ℝ)) * ∑ k ∈ Finset.Icc 1 K, ∑ n : Fin 1, f n (h n k)) atTop
    let J_star : ℝ := p4UnitPowerInf 1 E_l E_t E_bar α p
    let B_paper : ℝ := driftConstantPaper V E_l E_t E_bar
    (∀ k n, h n (k + 1) = aoiStep (h n k) 1
      (decide ((maxWeightSchedule Finset.univ (w_l k) (w_t k) 1).1 n +
        (maxWeightSchedule Finset.univ (w_l k) (w_t k) 1).2 n = 1))) ∧
    (∀ k n, Q n (k + 1) = virtualQueueNext (Q n k) (E_bar n)
      (slotEnergy (E_l n) (E_t n)
        ((maxWeightSchedule Finset.univ (w_l k) (w_t k) 1).1 n)
        ((maxWeightSchedule Finset.univ (w_l k) (w_t k) 1).2 n))) ∧
    (∀ n, limsup (fun K : ℕ ↦ (1 / (K : ℝ)) * ∑ k ∈ Finset.Icc 1 K,
      slotEnergy (E_l n) (E_t n)
        ((maxWeightSchedule Finset.univ (w_l k) (w_t k) 1).1 n)
        ((maxWeightSchedule Finset.univ (w_l k) (w_t k) 1).2 n)) atTop ≤ E_bar n) ∧
    J_MW = 1 ∧ J_star = 1 / 20 ∧ B_paper = 81 / 2000 ∧
    J_star * (B_paper / p + J_MW) ^ p < (J_MW / (p + 1)) ^ (p + 1) := by
  intro E_l E_t E_bar α p V f f_tilde h Q w_l w_t J_MW J_star B_paper
  have hpu_one : priorityUnit (f_tilde 0) 1 = 1 / 2 := by
    rw [priorityUnit_powerExtPenalty one_pos zero_le_one]
    norm_num [f_tilde, α, p]
  have hu_step : ∀ k, (maxWeightSchedule Finset.univ (w_l k) (w_t k) 1).1 0 +
      (maxWeightSchedule Finset.univ (w_l k) (w_t k) 1).2 0 = 1 := by
    intro k
    let u := maxWeightSchedule Finset.univ (w_l k) (w_t k) 1
    have hw_val : w_l k 0 = 1 / 2 ∧ w_t k 0 = 1 / 2 := by
      dsimp only [w_l, w_t, h, Q]
      rw [Nat.cast_one, hpu_one]
      norm_num
    have hmw := theorem_thm_MW_univ Finset.univ (w_l k) (w_t k) 1
      (fun _ ↦ 0) (fun _ ↦ 1) (fun _ ↦ by norm_num)
      (fun n hn ↦ absurd (Finset.mem_univ n) hn) (by simp)
    rw [Fin.sum_univ_one, Fin.sum_univ_one] at hmw
    simp only [hw_val.1, hw_val.2, Nat.cast_zero, Nat.cast_one, mul_zero, mul_one, zero_add] at hmw
    have hbin := (maxWeightSchedule_binary Finset.univ (w_l k) (w_t k) 1 0).2.2
    have hge : 1 ≤ u.1 0 + u.2 0 := by
      by_contra hlt
      have h0 : u.1 0 + u.2 0 = 0 := by omega
      have hu1 : u.1 0 = 0 := by omega
      have hu2 : u.2 0 = 0 := by omega
      change _ ≤ 1 / 2 * (u.1 0 : ℝ) + 1 / 2 * (u.2 0 : ℝ) at hmw
      rw [hu1, hu2] at hmw
      norm_num at hmw
    dsimp only [u] at hge
    omega
  have hstep_h : ∀ k n, h n (k + 1) = aoiStep (h n k) 1
      (decide ((maxWeightSchedule Finset.univ (w_l k) (w_t k) 1).1 n +
        (maxWeightSchedule Finset.univ (w_l k) (w_t k) 1).2 n = 1)) := by
    intro k n
    rw [Subsingleton.elim n 0]
    dsimp only [h]
    rw [hu_step k]
    simp
  have hstep_Q : ∀ k n, Q n (k + 1) = virtualQueueNext (Q n k) (E_bar n)
      (slotEnergy (E_l n) (E_t n)
        ((maxWeightSchedule Finset.univ (w_l k) (w_t k) 1).1 n)
        ((maxWeightSchedule Finset.univ (w_l k) (w_t k) 1).2 n)) := by
    intro k n
    rw [Subsingleton.elim n 0]
    have hbin := (maxWeightSchedule_binary Finset.univ (w_l k) (w_t k) 1 0).2.2
    have he_le : slotEnergy (E_l 0) (E_t 0)
        ((maxWeightSchedule Finset.univ (w_l k) (w_t k) 1).1 0)
        ((maxWeightSchedule Finset.univ (w_l k) (w_t k) 1).2 0) ≤ 1 := by
      have := slotEnergy_le_max (E_l 0) (E_t 0) (by norm_num [E_l]) hbin
      simpa [E_l, E_t] using this
    dsimp only [Q]
    rw [virtualQueueNext_def]
    exact (max_eq_right (by dsimp [E_bar]; linarith)).symm
  have henergy_avg : ∀ n, limsup (fun K : ℕ ↦ (1 / (K : ℝ)) * ∑ k ∈ Finset.Icc 1 K,
      slotEnergy (E_l n) (E_t n)
        ((maxWeightSchedule Finset.univ (w_l k) (w_t k) 1).1 n)
        ((maxWeightSchedule Finset.univ (w_l k) (w_t k) 1).2 n)) atTop ≤ E_bar n := by
    intro n
    rw [Subsingleton.elim n 0]
    refine limsup_le_of_le ?_ ?_
    · refine isCoboundedUnder_le_of_eventually_le atTop (x := 0) (Eventually.of_forall fun K ↦ ?_)
      exact mul_nonneg (by positivity) (Finset.sum_nonneg fun k _ ↦
        slotEnergy_nonneg (by norm_num [E_l]) (by norm_num [E_t]) _ _)
    · refine eventually_atTop.2 ⟨1, fun K hK ↦ ?_⟩
      have hKpos : (0 : ℝ) < K := Nat.cast_pos.2 hK
      have hsum_le : ∑ k ∈ Finset.Icc 1 K, slotEnergy (E_l 0) (E_t 0)
          ((maxWeightSchedule Finset.univ (w_l k) (w_t k) 1).1 0)
          ((maxWeightSchedule Finset.univ (w_l k) (w_t k) 1).2 0) ≤ (K : ℝ) := by
        calc ∑ k ∈ Finset.Icc 1 K, _ ≤ ∑ _k ∈ Finset.Icc 1 K, (1 : ℝ) := by
              refine Finset.sum_le_sum fun k _ ↦ ?_
              have hbin := (maxWeightSchedule_binary Finset.univ (w_l k) (w_t k) 1 0).2.2
              simpa [E_l, E_t] using slotEnergy_le_max (E_l 0) (E_t 0) (by norm_num [E_l]) hbin
          _ = (K : ℝ) := by simp [Nat.card_Icc]
      calc (1 / (K : ℝ)) * ∑ k ∈ Finset.Icc 1 K, _ ≤ (1 / (K : ℝ)) * (K : ℝ) :=
            mul_le_mul_of_nonneg_left hsum_le (by positivity)
        _ = 1 := by field_simp [hKpos.ne']
        _ ≤ E_bar 0 := by norm_num [E_bar]
  have hJ_MW : J_MW = 1 := by
    have hsum1 : ∀ k : ℕ, ∑ n : Fin 1, f n (h n k) = 1 := fun k ↦ by
      rw [Fin.sum_univ_one]
      simp [f, h, α, p]
    have hev : ∀ᶠ K : ℕ in atTop,
        (1 / (K : ℝ)) * ∑ k ∈ Finset.Icc 1 K, ∑ n : Fin 1, f n (h n k) = 1 := by
      refine eventually_atTop.2 ⟨1, fun K hK ↦ ?_⟩
      have hKpos : (0 : ℝ) < K := Nat.cast_pos.2 hK
      simp only [hsum1, Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul,
        mul_one]
      field_simp [hKpos.ne']
    exact (tendsto_const_nhds.congr' (hev.mono fun _ h ↦ h.symm)).limsup_eq
  have hobj_eq : ∀ ρ ∈ p4ActiveFeasible 1 E_t E_bar,
      p4Obj E_l E_t E_bar (fun _ ↦ 1) (fun _ ↦ 1) (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 0)
        f_tilde ρ.1 ρ.2 = 1 / (20 * (ρ.1 0 + ρ.2 0)) := by
    intro ρ hρ
    rw [p4Obj_unit_power_eq one_pos (fun _ ↦ one_pos) (fun _ ↦ one_pos)
      (fun _ ↦ by norm_num [E_bar]) hρ, Fin.sum_univ_one]
    dsimp only [α, p, E_l, E_t, E_bar]
    have hact := (mem_p4ActiveFeasible_iff.1 hρ).2 0
    norm_num
    field_simp [hact.ne']
    ring
  have hfeas1 : ((fun _ : Fin 1 ↦ (1 : ℝ)), (fun _ : Fin 1 ↦ (0 : ℝ))) ∈
      p4ActiveFeasible 1 E_t E_bar := by
    rw [mem_p4ActiveFeasible_iff, mem_p4Feasible_iff]
    refine ⟨⟨?_, fun _ ↦ by norm_num, fun _ ↦ by norm_num, fun _ ↦ by norm_num⟩,
      fun _ ↦ by norm_num⟩
    simp [E_t, E_bar]
  have hJ_star : J_star = 1 / 20 := by
    dsimp only [J_star]
    rw [p4UnitPowerInf_def]
    refine le_antisymm ?_ ?_
    · refine csInf_le ⟨0, ?_⟩ ⟨(fun _ ↦ 1, fun _ ↦ 0), hfeas1, ?_⟩
      · rintro y ⟨ρ, hρ, rfl⟩
        dsimp only
        change 0 ≤ p4Obj E_l E_t E_bar (fun _ ↦ 1) (fun _ ↦ 1) (fun _ ↦ 0) (fun _ ↦ 0)
          (fun _ ↦ 0) f_tilde ρ.1 ρ.2
        rw [hobj_eq ρ hρ]
        have := (mem_p4ActiveFeasible_iff.1 hρ).2 0
        positivity
      · dsimp only
        change p4Obj E_l E_t E_bar (fun _ ↦ 1) (fun _ ↦ 1) (fun _ ↦ 0) (fun _ ↦ 0)
          (fun _ ↦ 0) f_tilde (fun _ ↦ 1) (fun _ ↦ 0) = 1 / 20
        rw [hobj_eq _ hfeas1]
        norm_num
    · refine le_csInf ⟨_, ⟨_, hfeas1, rfl⟩⟩ ?_
      rintro y ⟨ρ, hρ, rfl⟩
      dsimp only
      change 1 / 20 ≤ p4Obj E_l E_t E_bar (fun _ ↦ 1) (fun _ ↦ 1) (fun _ ↦ 0) (fun _ ↦ 0)
        (fun _ ↦ 0) f_tilde ρ.1 ρ.2
      rw [hobj_eq ρ hρ]
      have hmem := mem_p4ActiveFeasible_iff.1 hρ
      have hact := hmem.2 0
      have hsum := (mem_p4Feasible_iff.1 hmem.1).2.1 0
      rw [le_div_iff₀ (by linarith)]
      linarith
  have hB : B_paper = 81 / 2000 := by
    dsimp only [B_paper]
    rw [driftConstantPaper_def, Fin.sum_univ_one]
    dsimp only [V, E_l, E_t, E_bar]
    norm_num
  refine ⟨hstep_h, hstep_Q, henergy_avg, hJ_MW, hJ_star, hB, ?_⟩
  rw [hJ_MW, hJ_star, hB]
  dsimp only [p]
  norm_num

/-! ### 2. Joint Non-Vacuity Witness for Repaired Proposition 1 and Remark 2 -/

/-- Joint non-vacuity witness for `proposition_prop_2`, `proposition_prop_2_paperB`, and
`remark_linear_performance_ratio`: a two-device (`Fin 2`), single-channel (`M = 1`), linear
(`p = 1`) system driven by `maxWeightSchedule` satisfying all hypotheses simultaneously. -/
theorem exists_nondegenerate_prop2_witness :
    let E_l : Fin 2 → ℝ := fun _ ↦ 2
    let E_t : Fin 2 → ℝ := fun _ ↦ 2
    let E_bar : Fin 2 → ℝ := fun _ ↦ 1
    let α : Fin 2 → ℝ := fun n ↦ if n = 0 then 1 else 2
    let p : ℝ := 1
    let V : ℝ := 1
    let f : Fin 2 → ℕ → ℝ := fun n x ↦ α n * (x : ℝ) ^ p
    let f_tilde : Fin 2 → ℝ → ℝ := fun n ↦ powerExtPenalty (α n) p
    let h : Fin 2 → ℕ → Unit → ℕ := fun _ k _ ↦ if k % 2 = 1 then 2 else 1
    let Q : Fin 2 → ℕ → Unit → ℝ := fun _ k _ ↦ if k % 2 = 1 then 0 else 1
    (∀ ω k, 1 ≤ k → ∀ n,
      let w_l := fun m ↦ priorityUnit (f_tilde m) (h m k ω) - V * E_l m * Q m k ω
      let w_t := fun m ↦ priorityUnit (f_tilde m) (h m k ω) - V * E_t m * Q m k ω
      h n (k + 1) ω = aoiStep (h n k ω) 1
        (decide ((maxWeightSchedule Finset.univ w_l w_t 1).1 n +
          (maxWeightSchedule Finset.univ w_l w_t 1).2 n = 1))) ∧
    (∀ ω k, 1 ≤ k → ∀ n,
      let w_l := fun m ↦ priorityUnit (f_tilde m) (h m k ω) - V * E_l m * Q m k ω
      let w_t := fun m ↦ priorityUnit (f_tilde m) (h m k ω) - V * E_t m * Q m k ω
      Q n (k + 1) ω = virtualQueueNext (Q n k ω) (E_bar n)
        (slotEnergy (E_l n) (E_t n)
          ((maxWeightSchedule Finset.univ w_l w_t 1).1 n)
          ((maxWeightSchedule Finset.univ w_l w_t 1).2 n))) ∧
    (∀ n, E_bar n ≤ min (E_l n) (E_t n)) ∧
    (∀ n, E_bar n ≤ (1 / 2 : ℝ) * max (E_l n) (E_t n)) ∧
    let J_MW : ℝ := limsup (fun K : ℕ ↦ (1 / (K : ℝ)) *
      ∫ ω, ∑ k ∈ Finset.Icc 1 K, ∑ n : Fin 2, f n (h n k ω) ∂(Measure.dirac ())) atTop
    let J_star : ℝ := p4UnitPowerInf 1 E_l E_t E_bar α p
    let B : ℝ := driftConstantPaper V E_l E_t E_bar
    0 < J_star ∧ (J_MW / (p + 1)) ^ (p + 1) ≤ J_star * (B / p + J_MW) ^ p ∧
      J_MW / J_star ≤ 2 + 2 * Real.sqrt (B / J_star + 1) := by
  intro E_l E_t E_bar α p V f f_tilde h Q
  have hpu1 : ∀ n : Fin 2, priorityUnit (f_tilde n) 1 = α n / 2 := fun n ↦ by
    rw [priorityUnit_powerExtPenalty one_pos zero_le_one]
    norm_num [p]
  have hpu2 : ∀ n : Fin 2, priorityUnit (f_tilde n) 2 = 2 * α n := fun n ↦ by
    rw [priorityUnit_powerExtPenalty one_pos (by norm_num)]
    norm_num [p]
    ring
  have hact_odd : ∀ ω k, k % 2 = 1 → ∀ n : Fin 2,
      let w_l := fun m ↦ priorityUnit (f_tilde m) (h m k ω) - V * E_l m * Q m k ω
      let w_t := fun m ↦ priorityUnit (f_tilde m) (h m k ω) - V * E_t m * Q m k ω
      (maxWeightSchedule Finset.univ w_l w_t 1).1 n +
        (maxWeightSchedule Finset.univ w_l w_t 1).2 n = 1 := by
    intro ω k hk n
    let w_l := fun m ↦ priorityUnit (f_tilde m) (h m k ω) - V * E_l m * Q m k ω
    let w_t := fun m ↦ priorityUnit (f_tilde m) (h m k ω) - V * E_t m * Q m k ω
    let u := maxWeightSchedule Finset.univ w_l w_t 1
    have hw : w_l 0 = 2 ∧ w_t 0 = 2 ∧ w_l 1 = 4 ∧ w_t 1 = 4 := by
      simp [w_l, w_t, h, Q, hk, hpu2, α, V, E_l, E_t]
      norm_num
    have hmw := theorem_thm_MW_univ Finset.univ w_l w_t 1 (fun _ ↦ 1) (fun _ ↦ 0)
      (fun _ ↦ by norm_num) (fun m hm ↦ absurd (Finset.mem_univ m) hm) (by simp)
    rw [Fin.sum_univ_two, Fin.sum_univ_two] at hmw
    simp only [hw.1, hw.2.1, hw.2.2.1, hw.2.2.2, Nat.cast_one, Nat.cast_zero,
      mul_one, mul_zero, add_zero] at hmw
    have hbin0 := (maxWeightSchedule_binary Finset.univ w_l w_t 1 0).2.2
    have hbin1 := (maxWeightSchedule_binary Finset.univ w_l w_t 1 1).2.2
    have hle0 : (u.1 0 : ℝ) + (u.2 0 : ℝ) ≤ 1 := by exact_mod_cast hbin0
    have hle1 : (u.1 1 : ℝ) + (u.2 1 : ℝ) ≤ 1 := by exact_mod_cast hbin1
    have hmw' : (6 : ℝ) ≤ 2 * (u.1 0 : ℝ) + 2 * (u.2 0 : ℝ) +
        (4 * (u.1 1 : ℝ) + 4 * (u.2 1 : ℝ)) := by
      dsimp only [u]
      linarith
    have heq0 : (u.1 0 : ℝ) + (u.2 0 : ℝ) = 1 := by linarith
    have heq1 : (u.1 1 : ℝ) + (u.2 1 : ℝ) = 1 := by linarith
    fin_cases n
    · exact_mod_cast heq0
    · exact_mod_cast heq1
  have hact_even : ∀ ω k, k % 2 = 0 → ∀ n : Fin 2,
      let w_l := fun m ↦ priorityUnit (f_tilde m) (h m k ω) - V * E_l m * Q m k ω
      let w_t := fun m ↦ priorityUnit (f_tilde m) (h m k ω) - V * E_t m * Q m k ω
      (maxWeightSchedule Finset.univ w_l w_t 1).1 n = 0 ∧
        (maxWeightSchedule Finset.univ w_l w_t 1).2 n = 0 := by
    intro ω k hk n
    let w_l := fun m ↦ priorityUnit (f_tilde m) (h m k ω) - V * E_l m * Q m k ω
    let w_t := fun m ↦ priorityUnit (f_tilde m) (h m k ω) - V * E_t m * Q m k ω
    have hw_neg : ∀ m : Fin 2, w_l m < 0 ∧ w_t m < 0 := fun m ↦ by
      fin_cases m <;> simp [w_l, w_t, h, Q, hk, hpu1, α, V, E_l, E_t]; norm_num
    have hl0 : (maxWeightSchedule Finset.univ w_l w_t 1).1 n = 0 := by
      by_contra hne
      have h1 : (maxWeightSchedule Finset.univ w_l w_t 1).1 n = 1 := by
        have := (maxWeightSchedule_binary Finset.univ w_l w_t 1 n).1
        omega
      have hel := (mem_eligibleLocal_iff.1
        (maxWeightSchedule_local_eligible Finset.univ w_l w_t 1 h1)).2
      linarith [(hw_neg n).1]
    have ht0 : (maxWeightSchedule Finset.univ w_l w_t 1).2 n = 0 := by
      by_contra hne
      have h1 : (maxWeightSchedule Finset.univ w_l w_t 1).2 n = 1 := by
        have := (maxWeightSchedule_binary Finset.univ w_l w_t 1 n).2.1
        omega
      have hel := (mem_eligibleEdge_iff.1
        (maxWeightSchedule_edge_eligible Finset.univ w_l w_t 1 h1)).2
      linarith [(hw_neg n).2]
    exact ⟨hl0, ht0⟩
  have hstep_h : ∀ ω k, 1 ≤ k → ∀ n,
      let w_l := fun m ↦ priorityUnit (f_tilde m) (h m k ω) - V * E_l m * Q m k ω
      let w_t := fun m ↦ priorityUnit (f_tilde m) (h m k ω) - V * E_t m * Q m k ω
      h n (k + 1) ω = aoiStep (h n k ω) 1
        (decide ((maxWeightSchedule Finset.univ w_l w_t 1).1 n +
          (maxWeightSchedule Finset.univ w_l w_t 1).2 n = 1)) := by
    intro ω k _ n
    dsimp only
    rcases Nat.mod_two_eq_zero_or_one k with hk | hk
    · have ha := hact_even ω k hk n
      dsimp only at ha
      have hk1 : (k + 1) % 2 = 1 := by omega
      have hne : k % 2 ≠ 1 := by omega
      rw [ha.1, ha.2, aoiStep_def]
      dsimp only [h]
      rw [ite_eq_left hk1, ite_eq_right hne]
      simp
    · have ha := hact_odd ω k hk n
      dsimp only at ha
      have hk1 : (k + 1) % 2 ≠ 1 := by omega
      rw [ha, aoiStep_def]
      dsimp only [h]
      rw [ite_eq_right hk1, ite_eq_left hk]
      simp
  have hstep_Q : ∀ ω k, 1 ≤ k → ∀ n,
      let w_l := fun m ↦ priorityUnit (f_tilde m) (h m k ω) - V * E_l m * Q m k ω
      let w_t := fun m ↦ priorityUnit (f_tilde m) (h m k ω) - V * E_t m * Q m k ω
      Q n (k + 1) ω = virtualQueueNext (Q n k ω) (E_bar n)
        (slotEnergy (E_l n) (E_t n)
          ((maxWeightSchedule Finset.univ w_l w_t 1).1 n)
          ((maxWeightSchedule Finset.univ w_l w_t 1).2 n)) := by
    intro ω k _ n
    dsimp only
    rcases Nat.mod_two_eq_zero_or_one k with hk | hk
    · have ha := hact_even ω k hk n
      dsimp only at ha
      have hk1 : (k + 1) % 2 = 1 := by omega
      have hne : k % 2 ≠ 1 := by omega
      rw [ha.1, ha.2, virtualQueueNext_def, slotEnergy_def]
      dsimp only [Q, E_bar]
      rw [ite_eq_left hk1, ite_eq_right hne]
      simp
    · have ha := hact_odd ω k hk n
      let u := maxWeightSchedule Finset.univ
        (fun m ↦ priorityUnit (f_tilde m) (h m k ω) - V * E_l m * Q m k ω)
        (fun m ↦ priorityUnit (f_tilde m) (h m k ω) - V * E_t m * Q m k ω) 1
      have hse : slotEnergy (E_l n) (E_t n) (u.1 n) (u.2 n) = 2 := by
        rw [slotEnergy_def]
        have hu12 : (u.1 n : ℝ) + (u.2 n : ℝ) = 1 := by exact_mod_cast ha
        dsimp only [E_l, E_t]
        linarith
      dsimp only [u] at hse
      have hk1 : (k + 1) % 2 ≠ 1 := by omega
      rw [hse, virtualQueueNext_def]
      dsimp only [Q, E_bar]
      rw [ite_eq_right hk1, ite_eq_left hk]
      norm_num
  have hEbar_le : ∀ n, E_bar n ≤ min (E_l n) (E_t n) := fun _ ↦ by
    dsimp [E_bar, E_l, E_t]; norm_num
  have hEbar_half : ∀ n, E_bar n ≤ (1 / 2 : ℝ) * max (E_l n) (E_t n) := fun _ ↦ by
    dsimp [E_bar, E_l, E_t]; norm_num
  have hEl_pos : ∀ n, 0 < E_l n := fun _ ↦ by norm_num [E_l]
  have hEt_pos : ∀ n, 0 < E_t n := fun _ ↦ by norm_num [E_t]
  have hEbar_pos : ∀ n, 0 < E_bar n := fun _ ↦ by norm_num [E_bar]
  have hα_pos : ∀ n, 0 < α n := fun n ↦ by fin_cases n <;> norm_num [α]
  have hmeas_dirac {β : Type} [MeasurableSpace β] (g : Unit → β) : Measurable g := by
    have heq : g = fun _ ↦ g () := by ext ⟨⟩; rfl
    rw [heq]; exact measurable_const
  have hint_dirac (g : Unit → ℝ) : Integrable g (Measure.dirac ()) := by
    have heq : g = fun _ ↦ g () := by ext ⟨⟩; rfl
    rw [heq]; exact integrable_const _
  have hprop := proposition_prop_2_paperB (P := Measure.dirac ()) 1 zero_le_one (p := 1) one_pos
    hEl_pos hEt_pos hEbar_pos hEbar_le hEbar_half hα_pos
    (fun _ _ ↦ hmeas_dirac _) (fun _ _ ↦ hmeas_dirac _)
    (fun _ _ ↦ by simp [h]) (fun _ _ ↦ by simp [Q])
    (fun _ ↦ hint_dirac _) (fun _ ↦ hint_dirac _) hstep_h hstep_Q
  have hpos := p4_unit_delay_inf_pos (ι := Fin 2) 1 one_pos hEl_pos hEt_pos hEbar_pos hα_pos
  have hrem := (remark_linear_performance_ratio_paperB (P := Measure.dirac ()) 1 zero_le_one
    hEl_pos hEt_pos hEbar_pos hEbar_le hEbar_half hα_pos
    (fun _ _ ↦ hmeas_dirac _) (fun _ _ ↦ hmeas_dirac _)
    (fun _ _ ↦ by simp [h]) (fun _ _ ↦ by simp [Q])
    (fun _ ↦ hint_dirac _) (fun _ ↦ hint_dirac _) hstep_h hstep_Q).2
  exact ⟨hstep_h, hstep_Q, hEbar_le, hEbar_half, hpos, hprop.2.2, hrem⟩

end
end

end Papers.arxiv_2310_18895
