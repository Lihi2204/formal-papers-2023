module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sven Jäger, Philipp Warode, "Simple
   Approximation Algorithms for Minimizing the Total Weighted Completion Time of
   Precedence-Constrained Jobs", arXiv:2309.12031, https://arxiv.org/abs/2309.12031. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2309_12031.Alg3Counterexample
public import Papers.arxiv_2309_12031.ClairvoyantParallel
public import Papers.arxiv_2309_12031.ClairvoyantSingle
public import Papers.arxiv_2309_12031.ParallelMachines
public import Papers.arxiv_2309_12031.SingleMachine
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Worked Examples (Examples 2 and 4) and Joint Non-Vacuity Witnesses

This module completes the worked examples from Jäger–Warode (`arXiv:2309.12031`) and provides
unconditional, non-degenerate joint-hypothesis non-vacuity witnesses for every headline theorem:

1. **Example 2 complete schedule** (`exa:non-clairvoyant`, `main.tex:285–350`, Figure 3):
   - `example2Alg2Rule` and `example2Alg2Rule_isAlg2`: concrete valid Algorithm 2 rate rule on
     `example2Instance` (`m = 3`) realizing Figure 2's flow `example2Flow` at `t = 0`.
   - `example2_virtual_completion_times`: proves the exact completion times
     `(C_1, C_2, C_3, C_4, C_5, C_6) = (9, 12, 18, 12, 21, 21)` under any tie-breaking of
     `nextEvent`.
2. **Example 4** (`exa:clairvoyant-parallel`, `main.tex:542–567`, Figure 5):
   - `example4Intervals`, `example4Order`: the four virtual intervals `[0, 9]`, `[9, 12]`,
     `[12, 18]`, `[18, 21]` and virtual completion order `(0, 1, 3, 2, 4, 5)`.
   - `example4_mcnaughton_segments`: proves `alg4WrapLoop` produces the exact 12 machine segments
     depicted in Figure 5, with every segment stopping by each job's virtual completion time.
3. **Joint non-vacuity witnesses**:
   - `example2IntegralInstance`: integral 6-job, 3-machine DAG instance matching Example 2.
   - Non-degenerate positive-objective witnesses inhabiting every headline theorem
     (`alg1_two_competitive`, `alg2_three_competitive`, `alg3_two_approx`, `alg4_three_approx`,
     `alg4_segments_le`, `alg4_time_bound`, `alg4_encoding_length_poly`, and
     `staticDfsAlg3_not_two_approx`).
-/

namespace Papers.arxiv_2309_12031

public section

open Cslib.Algorithms.Lean

/-! ### Example 2 complete virtual schedule (`main.tex:331–350`, Figure 3) -/

section Example2Full

private theorem example2_w_pos (j : Fin 6) : 0 < example2Instance.w j := by
  rw [example2Instance_w]
  fin_cases j <;> norm_num

private theorem example2_posAvailable_eq_available (U : Finset (Fin 6)) :
    example2Instance.posAvailable U = example2Instance.available U :=
  example2Instance.posAvailable_eq_available_of_pos fun j _ => example2_w_pos j

private theorem example2_available_univ :
    example2Instance.available Finset.univ = {0, 1, 2, 3} := by
  ext x
  fin_cases x <;>
    simp [SchedulingInstance.mem_available, example2Instance_prec, Fin.forall_fin_succ]

/-- Explicit rate function of `example2Alg2Rule`. -/
private noncomputable def example2RateFn (U : Finset (Fin 6)) (i : Fin 6) : ℝ := by
  classical
  exact if U = Finset.univ then
    if i ∈ example2Instance.available Finset.univ then example2Flow (.midB, .job i) else 0
  else if (example2Instance.posAvailable U).card ≤ 3 then
    if i ∈ example2Instance.available U then 1 else 0
  else (exists_alg2Rule example2Instance (by decide : 0 < 3)).choose.rate U i

/-- Concrete Algorithm 2 rate rule on `example2Instance` (`m = 3`) using Figure 2's maximum flow
`example2Flow` on `U = Finset.univ`, unit rates on `available U` whenever `|posAvailable U| ≤ 3`,
and a valid Algorithm 2 fallback otherwise. -/
noncomputable def example2Alg2Rule : RateRule example2Instance 3 where
  rate := example2RateFn
  rate_nonneg U hU i := by
    classical
    unfold example2RateFn
    split_ifs
    · rw [example2Flow_midB_job]; fin_cases i <;> norm_num
    · exact le_rfl
    · exact zero_le_one
    · exact le_rfl
    · exact (exists_alg2Rule example2Instance (by decide : 0 < 3)).choose.rate_nonneg U hU i
  rate_le_one U hU i := by
    classical
    unfold example2RateFn
    split_ifs
    · rw [example2Flow_midB_job]; fin_cases i <;> norm_num
    · exact zero_le_one
    · exact le_rfl
    · exact zero_le_one
    · exact (exists_alg2Rule example2Instance (by decide : 0 < 3)).choose.rate_le_one U hU i
  rate_zero_of_not_available U hU i hi := by
    classical
    unfold example2RateFn
    by_cases hUuniv : U = Finset.univ
    · rw [ite_eq_left hUuniv, ite_eq_right (hUuniv ▸ hi)]
    · rw [ite_eq_right hUuniv]
      by_cases hcard : (example2Instance.posAvailable U).card ≤ 3
      · rw [ite_eq_left hcard, ite_eq_right hi]
      · rw [ite_eq_right hcard]
        exact (exists_alg2Rule example2Instance
          (by decide : 0 < 3)).choose.rate_zero_of_not_available U hU i hi
  sum_rate_le U hU := by
    classical
    by_cases hUuniv : U = Finset.univ
    · subst hUuniv
      have hfun : ∀ i, example2RateFn Finset.univ i =
          if i ∈ example2Instance.available Finset.univ then example2Flow (.midB, .job i) else 0 :=
        fun i => by unfold example2RateFn; rw [ite_eq_left rfl]
      simp_rw [hfun]
      rw [example2_available_univ, Fin.sum_univ_six]
      simp_rw [example2Flow_midB_job]
      norm_num
    · by_cases hcard : (example2Instance.posAvailable U).card ≤ 3
      · have hfun : ∀ i, example2RateFn U i =
            if i ∈ example2Instance.available U then (1 : ℝ) else 0 := fun i => by
          unfold example2RateFn; rw [ite_eq_right hUuniv, ite_eq_left hcard]
        simp_rw [hfun]
        have hle : (example2Instance.available U).card ≤ 3 := by
          rwa [← example2_posAvailable_eq_available U]
        have hsum : (∑ i : Fin 6, if i ∈ example2Instance.available U then (1 : ℝ) else 0) =
            ((example2Instance.available U).card : ℝ) := by
          simp
        rw [hsum]
        exact_mod_cast hle
      · have hfun : ∀ i, example2RateFn U i =
            (exists_alg2Rule example2Instance (by decide : 0 < 3)).choose.rate U i := fun i => by
          unfold example2RateFn; rw [ite_eq_right hUuniv, ite_eq_right hcard]
        simp_rw [hfun]
        exact (exists_alg2Rule example2Instance (by decide : 0 < 3)).choose.sum_rate_le U hU
  exists_pos_rate U hU hne := by
    classical
    by_cases hUuniv : U = Finset.univ
    · subst hUuniv
      refine ⟨0, by rw [example2_available_univ]; simp, ?_⟩
      unfold example2RateFn
      rw [ite_eq_left rfl, ite_eq_left (by rw [example2_available_univ]; simp),
        example2Flow_midB_job]
      norm_num
    · by_cases hcard : (example2Instance.posAvailable U).card ≤ 3
      · obtain ⟨i, hi⟩ := example2Instance.available_nonempty hne
        refine ⟨i, hi, ?_⟩
        unfold example2RateFn
        rw [ite_eq_right hUuniv, ite_eq_left hcard, ite_eq_left hi]
        norm_num
      · obtain ⟨i, hi, hpos⟩ :=
          (exists_alg2Rule example2Instance (by decide : 0 < 3)).choose.exists_pos_rate U hU hne
        refine ⟨i, hi, ?_⟩
        unfold example2RateFn
        rw [ite_eq_right hUuniv, ite_eq_right hcard]
        exact hpos

private theorem example2Alg2Rule_rate_univ (i : Fin 6) :
    example2Alg2Rule.rate Finset.univ i =
      if i ∈ example2Instance.available Finset.univ then example2Flow (.midB, .job i) else 0 := by
  classical
  change example2RateFn Finset.univ i = _
  unfold example2RateFn
  rw [ite_eq_left rfl]

private theorem example2Alg2Rule_rate_of_card_le {U : Finset (Fin 6)} (hne : U ≠ Finset.univ)
    (hcard : (example2Instance.posAvailable U).card ≤ 3) (i : Fin 6) :
    example2Alg2Rule.rate U i = if i ∈ example2Instance.available U then 1 else 0 := by
  classical
  change example2RateFn U i = _
  unfold example2RateFn
  rw [ite_eq_right hne, ite_eq_left hcard]

/-- `example2Alg2Rule` is a valid Algorithm 2 rate rule for `example2Instance` (`m = 3`). -/
theorem example2Alg2Rule_isAlg2 :
    IsAlg2Rule example2Instance (by decide : 0 < 3) example2Alg2Rule := by
  classical
  intro U hU
  by_cases hUuniv : U = Finset.univ
  · subst hUuniv
    have hcard : ¬ (example2Instance.posAvailable Finset.univ).card ≤ 3 := by
      rw [example2_posAvailable_eq_available, example2_available_univ]
      decide
    rw [ite_eq_right hcard]
    obtain ⟨hpi, hfeas, hval⟩ := example2_piStar_and_flow
    refine ⟨example2Flow, hpi.symm ▸ hfeas, hval, fun i hi => ?_⟩
    rw [example2Alg2Rule_rate_univ, ite_eq_left hi]
  · by_cases hcard : (example2Instance.posAvailable U).card ≤ 3
    · rw [ite_eq_left hcard]
      intro i hi
      have hiF : i ∈ example2Instance.available U :=
        example2Instance.posAvailable_subset_available U hi
      rw [example2Alg2Rule_rate_of_card_le hUuniv hcard, ite_eq_left hiF]
    · rw [ite_eq_right hcard]
      have hbase := (exists_alg2Rule example2Instance (by decide : 0 < 3)).choose_spec U hU
      rw [ite_eq_right hcard] at hbase
      obtain ⟨x, hx, hval, hrate⟩ := hbase
      refine ⟨x, hx, hval, fun i hi => ?_⟩
      change example2RateFn U i = _
      unfold example2RateFn
      rw [ite_eq_right hUuniv, ite_eq_right hcard]
      exact hrate i hi

private theorem example2_from_U3
    (hU3c : example2Instance.IsUpwardClosed ({2, 4, 5} : Finset (Fin 6)))
    (rem3 : Fin 6 → ℝ) (hrem3_2 : rem3 2 = 6) (hrem3_4 : rem3 4 = 9) (hrem3_5 : rem3 5 = 3) :
    let res := simulateFrom example2Instance example2Alg2Rule {2, 4, 5} hU3c 12 rem3
    res.completion 2 = 18 ∧ res.completion 4 = 21 ∧ res.completion 5 = 21 := by
  classical
  set I := example2Instance
  set rule := example2Alg2Rule
  let U3 : Finset (Fin 6) := {2, 4, 5}
  have hF3 : I.available U3 = {2, 4} := by
    ext x; fin_cases x <;>
      simp [U3, SchedulingInstance.mem_available, I, example2Instance_prec]
  have hr3 : ∀ i, rule.rate U3 i = if i ∈ ({2, 4} : Finset (Fin 6)) then 1 else 0 := fun i => by
    have hneU : U3 ≠ Finset.univ := by decide
    have hcard : (I.posAvailable U3).card ≤ 3 := by
      rw [example2_posAvailable_eq_available, hF3]; decide
    rw [example2Alg2Rule_rate_of_card_le hneU hcard, hF3]
  have hrem3_nn : ∀ i ∈ U3, 0 ≤ rem3 i := by
    intro i hi
    simp only [U3, Finset.mem_insert, Finset.mem_singleton] at hi
    rcases hi with rfl | rfl | rfl <;> linarith
  have hne3 : U3.Nonempty := ⟨2, by simp [U3]⟩
  have hs3 := simulateFrom_nonempty I rule hU3c hne3 12 hrem3_nn
  set ev3 := nextEvent I U3 rem3 (rule.rate U3) (rule.exists_pos_rate U3 hU3c hne3)
  have hsp3 :=
    nextEvent_spec (rule.exists_pos_rate U3 hU3c hne3) hrem3_nn (rule.rate_nonneg U3 hU3c)
  have hev3 : ev3 = (2, 6) := by
    have hm : ev3.1 ∈ ({2, 4} : Finset (Fin 6)) := hF3 ▸ hsp3.1
    have hle2 := hsp3.2.2.1 2 (by rw [hF3]; simp)
    have hle4 := hsp3.2.2.1 4 (by rw [hF3]; simp)
    have heq := hsp3.2.2.2.1
    rw [hr3 2, ite_eq_left (by simp), one_mul, hrem3_2] at hle2
    rw [hr3 4, ite_eq_left (by simp), one_mul, hrem3_4] at hle4
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm
    rcases hm with h2 | h4
    · rw [h2, hr3 2, ite_eq_left (by simp), one_mul, hrem3_2] at heq
      exact Prod.ext h2 heq
    · rw [h4, hr3 4, ite_eq_left (by simp), one_mul, hrem3_4] at heq
      linarith
  let U4 : Finset (Fin 6) := {4, 5}
  have hU3er : U3.erase 2 = U4 := by decide
  have hU4c : I.IsUpwardClosed U4 := hU3er ▸ I.isUpwardClosed_erase hU3c (by rw [hF3]; simp)
  let rem4 : Fin 6 → ℝ :=
    fun i => if i ∈ I.available U3 then rem3 i - rule.rate U3 i * 6 else rem3 i
  have hrem4_4 : rem4 4 = 3 := by
    simp only [rem4, hF3, Finset.mem_insert, Finset.mem_singleton, or_true, ↓reduceIte, hr3 4,
      one_mul, hrem3_4]
    norm_num
  have hrem4_5 : rem4 5 = 3 := by
    simp only [rem4, hF3, Finset.mem_insert, Finset.mem_singleton]
    have h5 : ¬((5 : Fin 6) = 2 ∨ (5 : Fin 6) = 4) := by decide
    rw [ite_eq_right h5, hrem3_5]
  have hF4 : I.available U4 = {4, 5} := by
    ext x; fin_cases x <;>
      simp [U4, SchedulingInstance.mem_available, I, example2Instance_prec]
  have hr4 : ∀ i, rule.rate U4 i = if i ∈ ({4, 5} : Finset (Fin 6)) then 1 else 0 := fun i => by
    have hneU : U4 ≠ Finset.univ := by decide
    have hcard : (I.posAvailable U4).card ≤ 3 := by
      rw [example2_posAvailable_eq_available, hF4]; decide
    rw [example2Alg2Rule_rate_of_card_le hneU hcard, hF4]
  have hrem4_nn : ∀ i ∈ U4, 0 ≤ rem4 i := by
    intro i hi
    simp only [U4, Finset.mem_insert, Finset.mem_singleton] at hi
    rcases hi with rfl | rfl <;> linarith
  have hne4 : U4.Nonempty := ⟨4, by simp [U4]⟩
  have hs4 := simulateFrom_nonempty I rule hU4c hne4 18 hrem4_nn
  set ev4 := nextEvent I U4 rem4 (rule.rate U4) (rule.exists_pos_rate U4 hU4c hne4)
  have hsp4 :=
    nextEvent_spec (rule.exists_pos_rate U4 hU4c hne4) hrem4_nn (rule.rate_nonneg U4 hU4c)
  have hΔ4 : ev4.2 = 3 ∧ (ev4.1 = 4 ∨ ev4.1 = 5) := by
    have hm : ev4.1 ∈ ({4, 5} : Finset (Fin 6)) := hF4 ▸ hsp4.1
    have hle4 := hsp4.2.2.1 4 (by rw [hF4]; simp)
    have hle5 := hsp4.2.2.1 5 (by rw [hF4]; simp)
    have heq := hsp4.2.2.2.1
    rw [hr4 4, ite_eq_left (by simp), one_mul, hrem4_4] at hle4
    rw [hr4 5, ite_eq_left (by simp), one_mul, hrem4_5] at hle5
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm
    rcases hm with h4 | h5
    · rw [h4, hr4 4, ite_eq_left (by simp), one_mul, hrem4_4] at heq
      exact ⟨heq, Or.inl h4⟩
    · rw [h5, hr4 5, ite_eq_left (by simp), one_mul, hrem4_5] at heq
      exact ⟨heq, Or.inr h5⟩
  have hc4_vals : (simulateFrom I rule U4 hU4c 18 rem4).completion 4 = 21 ∧
      (simulateFrom I rule U4 hU4c 18 rem4).completion 5 = 21 := by
    rcases hΔ4.2 with he4 | he5
    · have hev4 : ev4 = (4, 3) := Prod.ext he4 hΔ4.1
      let U5 : Finset (Fin 6) := {5}
      have hU4er : U4.erase 4 = U5 := by decide
      have hU5c : I.IsUpwardClosed U5 := hU4er ▸ I.isUpwardClosed_erase hU4c (by rw [hF4]; simp)
      let rem5 : Fin 6 → ℝ :=
        fun i => if i ∈ I.available U4 then rem4 i - rule.rate U4 i * 3 else rem4 i
      have hrem5_5 : rem5 5 = 0 := by
        simp only [rem5, hF4, Finset.mem_insert, Finset.mem_singleton, or_true, ↓reduceIte, hr4 5,
          one_mul, hrem4_5]; norm_num
      have hF5 : I.available U5 = {5} := by
        ext x; fin_cases x <;>
          simp [U5, SchedulingInstance.mem_available, I, example2Instance_prec]
      have hr5_5 : rule.rate U5 5 = 1 := by
        have hneU : U5 ≠ Finset.univ := by decide
        have hcard : (I.posAvailable U5).card ≤ 3 := by
          rw [example2_posAvailable_eq_available, hF5]; decide
        rw [example2Alg2Rule_rate_of_card_le hneU hcard, hF5, ite_eq_left (by simp)]
      have hrem5_nn : ∀ i ∈ U5, 0 ≤ rem5 i := fun i hi => by
        rw [Finset.mem_singleton.mp hi, hrem5_5]
      have hne5 : U5.Nonempty := ⟨5, by simp [U5]⟩
      have hs5 := simulateFrom_nonempty I rule hU5c hne5 21 hrem5_nn
      set ev5 := nextEvent I U5 rem5 (rule.rate U5) (rule.exists_pos_rate U5 hU5c hne5)
      have hsp5 :=
        nextEvent_spec (rule.exists_pos_rate U5 hU5c hne5) hrem5_nn (rule.rate_nonneg U5 hU5c)
      have hev5 : ev5 = (5, 0) := by
        have hm : ev5.1 = 5 := Finset.mem_singleton.mp (hF5 ▸ hsp5.1)
        have heq := hsp5.2.2.2.1
        rw [hm, hr5_5, one_mul, hrem5_5] at heq
        exact Prod.ext hm heq
      have hstep4_eq : (simulateFrom I rule U4 hU4c 18 rem4).completion =
          fun k => if k = 4 then 21 else (simulateFrom I rule U5 hU5c 21 rem5).completion k := by
        rw [hs4.2.1]
        have hev4' : nextEvent I U4 rem4 (rule.rate U4) (rule.exists_pos_rate U4 hU4c hne4) =
            (4, 3) := hev4
        simp only [hev4', show (18 : ℝ) + 3 = 21 by norm_num]
        ext k
        simp only [hU4er, rem5]
      have hc5 : (simulateFrom I rule U5 hU5c 21 rem5).completion 5 = 21 := by
        rw [hs5.2.1]
        have hev5' : nextEvent I U5 rem5 (rule.rate U5) (rule.exists_pos_rate U5 hU5c hne5) =
            (5, 0) := hev5
        simp [hev5']
      simp [hstep4_eq, hc5]
    · have hev4 : ev4 = (5, 3) := Prod.ext he5 hΔ4.1
      let U5 : Finset (Fin 6) := {4}
      have hU4er : U4.erase 5 = U5 := by decide
      have hU5c : I.IsUpwardClosed U5 := hU4er ▸ I.isUpwardClosed_erase hU4c (by rw [hF4]; simp)
      let rem5 : Fin 6 → ℝ :=
        fun i => if i ∈ I.available U4 then rem4 i - rule.rate U4 i * 3 else rem4 i
      have hrem5_4 : rem5 4 = 0 := by
        simp only [rem5, hF4, Finset.mem_insert, Finset.mem_singleton, true_or, ↓reduceIte, hr4 4,
          one_mul, hrem4_4]; norm_num
      have hF5 : I.available U5 = {4} := by
        ext x; fin_cases x <;>
          simp [U5, SchedulingInstance.mem_available, I, example2Instance_prec]
      have hr5_4 : rule.rate U5 4 = 1 := by
        have hneU : U5 ≠ Finset.univ := by decide
        have hcard : (I.posAvailable U5).card ≤ 3 := by
          rw [example2_posAvailable_eq_available, hF5]; decide
        rw [example2Alg2Rule_rate_of_card_le hneU hcard, hF5, ite_eq_left (by simp)]
      have hrem5_nn : ∀ i ∈ U5, 0 ≤ rem5 i := fun i hi => by
        rw [Finset.mem_singleton.mp hi, hrem5_4]
      have hne5 : U5.Nonempty := ⟨4, by simp [U5]⟩
      have hs5 := simulateFrom_nonempty I rule hU5c hne5 21 hrem5_nn
      set ev5 := nextEvent I U5 rem5 (rule.rate U5) (rule.exists_pos_rate U5 hU5c hne5)
      have hsp5 :=
        nextEvent_spec (rule.exists_pos_rate U5 hU5c hne5) hrem5_nn (rule.rate_nonneg U5 hU5c)
      have hev5 : ev5 = (4, 0) := by
        have hm : ev5.1 = 4 := Finset.mem_singleton.mp (hF5 ▸ hsp5.1)
        have heq := hsp5.2.2.2.1
        rw [hm, hr5_4, one_mul, hrem5_4] at heq
        exact Prod.ext hm heq
      have hstep4_eq : (simulateFrom I rule U4 hU4c 18 rem4).completion =
          fun k => if k = 5 then 21 else (simulateFrom I rule U5 hU5c 21 rem5).completion k := by
        rw [hs4.2.1]
        have hev4' : nextEvent I U4 rem4 (rule.rate U4) (rule.exists_pos_rate U4 hU4c hne4) =
            (5, 3) := hev4
        simp only [hev4', show (18 : ℝ) + 3 = 21 by norm_num]
        ext k
        simp only [hU4er, rem5]
      have hc4 : (simulateFrom I rule U5 hU5c 21 rem5).completion 4 = 21 := by
        rw [hs5.2.1]
        have hev5' : nextEvent I U5 rem5 (rule.rate U5) (rule.exists_pos_rate U5 hU5c hne5) =
            (4, 0) := hev5
        simp [hev5']
      simp [hstep4_eq, hc4]
  have hstep3_eq : (simulateFrom I rule U3 hU3c 12 rem3).completion =
      fun k => if k = 2 then 18 else (simulateFrom I rule U4 hU4c 18 rem4).completion k := by
    rw [hs3.2.1]
    have hev3' : nextEvent I U3 rem3 (rule.rate U3) (rule.exists_pos_rate U3 hU3c hne3) = (2, 6) :=
      hev3
    dsimp only [U3] at hev3' ⊢
    simp only [hev3', show (12 : ℝ) + 6 = 18 by norm_num]
    have hU3er' : ({2, 4, 5} : Finset (Fin 6)).erase 2 = U4 := hU3er
    ext k
    simp only [hU3er', rem4, U3]
  dsimp only
  change (simulateFrom I rule U3 hU3c 12 rem3).completion 2 = 18 ∧
    (simulateFrom I rule U3 hU3c 12 rem3).completion 4 = 21 ∧
    (simulateFrom I rule U3 hU3c 12 rem3).completion 5 = 21
  simp [hstep3_eq, hc4_vals.1, hc4_vals.2]

/-- **Example 2 complete schedule** (`exa:non-clairvoyant`, `arXiv:2309.12031`, Figure 3,
line 349): simulating `example2Alg2Rule` on `example2Instance` (`m = 3`) produces completion times
`C_1 = 9`, `C_2 = C_4 = 12`, `C_3 = 18`, and `C_5 = C_6 = 21` (in 0-indexed `Fin 6`:
`(9, 12, 18, 12, 21, 21)`). -/
theorem example2_virtual_completion_times :
    (simulate example2Instance example2Alg2Rule).completion 0 = 9 ∧
    (simulate example2Instance example2Alg2Rule).completion 1 = 12 ∧
    (simulate example2Instance example2Alg2Rule).completion 2 = 18 ∧
    (simulate example2Instance example2Alg2Rule).completion 3 = 12 ∧
    (simulate example2Instance example2Alg2Rule).completion 4 = 21 ∧
    (simulate example2Instance example2Alg2Rule).completion 5 = 21 := by
  classical
  set I := example2Instance
  set rule := example2Alg2Rule
  -- Phase 0 (`U0 = univ`, `r0 = (1, 2/3, 1/3, 1, 0, 0)`, `ev0 = (0, 9)`).
  have hF0 : I.available Finset.univ = {0, 1, 2, 3} := example2_available_univ
  have hr0 : rule.rate Finset.univ 0 = 1 ∧ rule.rate Finset.univ 1 = 2 / 3 ∧
      rule.rate Finset.univ 2 = 1 / 3 ∧ rule.rate Finset.univ 3 = 1 := by
    refine ⟨?_, ?_, ?_, ?_⟩ <;>
      (rw [example2Alg2Rule_rate_univ, hF0, ite_eq_left (by decide), example2Flow_midB_job];
        norm_num)
  have hne0 : (Finset.univ : Finset (Fin 6)).Nonempty := ⟨0, Finset.mem_univ 0⟩
  have hrem0_nn : ∀ i ∈ (Finset.univ : Finset (Fin 6)), 0 ≤ I.p i := fun i _ => I.p_nonneg i
  have hs0 := simulateFrom_nonempty I rule I.isUpwardClosed_univ hne0 0 hrem0_nn
  set ev0 := nextEvent I Finset.univ I.p (rule.rate Finset.univ)
    (rule.exists_pos_rate Finset.univ I.isUpwardClosed_univ hne0)
  have hsp0 := nextEvent_spec (rule.exists_pos_rate Finset.univ I.isUpwardClosed_univ hne0)
    hrem0_nn (rule.rate_nonneg Finset.univ I.isUpwardClosed_univ)
  have hev0 : ev0 = (0, 9) := by
    have hm : ev0.1 ∈ ({0, 1, 2, 3} : Finset (Fin 6)) := hF0 ▸ hsp0.1
    have hle0 := hsp0.2.2.1 0 (by rw [hF0]; simp)
    have heq := hsp0.2.2.2.1
    rw [hr0.1, one_mul] at hle0
    have hp0 : I.p 0 = 9 := by dsimp only [I]; rw [example2Instance_p]; rfl
    have hp1 : I.p 1 = 9 := by dsimp only [I]; rw [example2Instance_p]; rfl
    have hp2 : I.p 2 = 12 := by dsimp only [I]; rw [example2Instance_p]; rfl
    have hp3 : I.p 3 = 12 := by dsimp only [I]; rw [example2Instance_p]; rfl
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm
    rcases hm with h0 | h1 | h2 | h3
    · rw [h0, hr0.1, one_mul, hp0] at heq; exact Prod.ext h0 heq
    · rw [h1, hr0.2.1, hp1] at heq; linarith
    · rw [h2, hr0.2.2.1, hp2] at heq; linarith
    · rw [h3, hr0.2.2.2, hp3] at heq; linarith
  -- Phase 1 (`U1 = {1, 2, 3, 4, 5}`, `F1 = {1, 2, 3}`, rates `1`, tie `ev1 = (1, 3)` or `(3, 3)`).
  let U1 : Finset (Fin 6) := {1, 2, 3, 4, 5}
  have hU0er : (Finset.univ : Finset (Fin 6)).erase 0 = U1 := by decide
  have hU1c : I.IsUpwardClosed U1 :=
    hU0er ▸ I.isUpwardClosed_erase I.isUpwardClosed_univ (by rw [hF0]; simp)
  let rem1 : Fin 6 → ℝ :=
    fun i => if i ∈ I.available Finset.univ then I.p i - rule.rate Finset.univ i * 9 else I.p i
  have hrem1_vals : rem1 1 = 3 ∧ rem1 2 = 9 ∧ rem1 3 = 3 ∧ rem1 4 = 9 ∧ rem1 5 = 3 := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · simp only [rem1, hF0, Finset.mem_insert, Finset.mem_singleton, true_or, or_true, ↓reduceIte,
        hr0.2.1, I, example2Instance_p]; norm_num
    · simp only [rem1, hF0, Finset.mem_insert, Finset.mem_singleton, true_or, or_true, ↓reduceIte,
        hr0.2.2.1, I, example2Instance_p]; norm_num
    · simp only [rem1, hF0, Finset.mem_insert, Finset.mem_singleton, or_true, ↓reduceIte,
        hr0.2.2.2, I, example2Instance_p]; norm_num
    · simp only [rem1, hF0, show (4 : Fin 6) ∉ ({0, 1, 2, 3} : Finset (Fin 6)) by decide,
        ↓reduceIte, I, example2Instance_p]; norm_num
    · simp only [rem1, hF0, show (5 : Fin 6) ∉ ({0, 1, 2, 3} : Finset (Fin 6)) by decide,
        ↓reduceIte, I, example2Instance_p]; norm_num
  have hF1 : I.available U1 = {1, 2, 3} := by
    ext x; fin_cases x <;>
      simp [U1, SchedulingInstance.mem_available, I, example2Instance_prec]
  have hr1 : ∀ i, rule.rate U1 i = if i ∈ ({1, 2, 3} : Finset (Fin 6)) then 1 else 0 := fun i => by
    have hneU : U1 ≠ Finset.univ := by decide
    have hcard : (I.posAvailable U1).card ≤ 3 := by
      rw [example2_posAvailable_eq_available, hF1]; decide
    rw [example2Alg2Rule_rate_of_card_le hneU hcard, hF1]
  have hrem1_nn : ∀ i ∈ U1, 0 ≤ rem1 i := by
    intro i hi
    simp only [U1, Finset.mem_insert, Finset.mem_singleton] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl <;> linarith [hrem1_vals]
  have hne1 : U1.Nonempty := ⟨1, by simp [U1]⟩
  have hs1 := simulateFrom_nonempty I rule hU1c hne1 9 hrem1_nn
  set ev1 := nextEvent I U1 rem1 (rule.rate U1) (rule.exists_pos_rate U1 hU1c hne1)
  have hsp1 :=
    nextEvent_spec (rule.exists_pos_rate U1 hU1c hne1) hrem1_nn (rule.rate_nonneg U1 hU1c)
  have hΔ1 : ev1.2 = 3 ∧ (ev1.1 = 1 ∨ ev1.1 = 3) := by
    have hm : ev1.1 ∈ ({1, 2, 3} : Finset (Fin 6)) := hF1 ▸ hsp1.1
    have hle1 := hsp1.2.2.1 1 (by rw [hF1]; simp)
    have hle3 := hsp1.2.2.1 3 (by rw [hF1]; simp)
    have heq := hsp1.2.2.2.1
    rw [hr1 1, ite_eq_left (by simp), one_mul, hrem1_vals.1] at hle1
    rw [hr1 3, ite_eq_left (by simp), one_mul, hrem1_vals.2.2.1] at hle3
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm
    rcases hm with h1 | h2 | h3
    · rw [h1, hr1 1, ite_eq_left (by simp), one_mul, hrem1_vals.1] at heq
      exact ⟨heq, Or.inl h1⟩
    · rw [h2, hr1 2, ite_eq_left (by simp), one_mul, hrem1_vals.2.1] at heq; linarith
    · rw [h3, hr1 3, ite_eq_left (by simp), one_mul, hrem1_vals.2.2.1] at heq
      exact ⟨heq, Or.inr h3⟩
  have hstep0_eq : (simulate I rule).completion =
      fun k => if k = 0 then 9 else (simulateFrom I rule U1 hU1c 9 rem1).completion k := by
    rw [simulate_eq_simulateFrom, hs0.2.1]
    have hev0' : nextEvent I Finset.univ I.p (rule.rate Finset.univ)
        (rule.exists_pos_rate Finset.univ I.isUpwardClosed_univ hne0) = (0, 9) := hev0
    simp only [hev0', zero_add]
    ext k
    simp only [hU0er, rem1]
  -- Handle both tie-breaking branches of `ev1`, each landing in `U3 = {2, 4, 5}` at `t = 12`.
  have hc1_vals :
      (simulateFrom I rule U1 hU1c 9 rem1).completion 1 = 12 ∧
      (simulateFrom I rule U1 hU1c 9 rem1).completion 2 = 18 ∧
      (simulateFrom I rule U1 hU1c 9 rem1).completion 3 = 12 ∧
      (simulateFrom I rule U1 hU1c 9 rem1).completion 4 = 21 ∧
      (simulateFrom I rule U1 hU1c 9 rem1).completion 5 = 21 := by
    rcases hΔ1.2 with he1 | he3
    · have hev1 : ev1 = (1, 3) := Prod.ext he1 hΔ1.1
      let U2 : Finset (Fin 6) := {2, 3, 4, 5}
      have hU1er : U1.erase 1 = U2 := by decide
      have hU2c : I.IsUpwardClosed U2 := hU1er ▸ I.isUpwardClosed_erase hU1c (by rw [hF1]; simp)
      let rem2 : Fin 6 → ℝ :=
        fun i => if i ∈ I.available U1 then rem1 i - rule.rate U1 i * 3 else rem1 i
      have hrem2_vals : rem2 2 = 6 ∧ rem2 3 = 0 ∧ rem2 4 = 9 ∧ rem2 5 = 3 := by
        refine ⟨?_, ?_, ?_, ?_⟩
        · simp only [rem2, hF1, Finset.mem_insert, Finset.mem_singleton, true_or, or_true,
            ↓reduceIte, hr1 2, one_mul, hrem1_vals.2.1]; norm_num
        · simp only [rem2, hF1, Finset.mem_insert, Finset.mem_singleton, or_true,
            ↓reduceIte, hr1 3, one_mul, hrem1_vals.2.2.1]; norm_num
        · simp only [rem2, hF1, show (4 : Fin 6) ∉ ({1, 2, 3} : Finset (Fin 6)) by decide,
            ↓reduceIte, hrem1_vals.2.2.2.1]
        · simp only [rem2, hF1, show (5 : Fin 6) ∉ ({1, 2, 3} : Finset (Fin 6)) by decide,
            ↓reduceIte, hrem1_vals.2.2.2.2]
      have hF2 : I.available U2 = {2, 3, 4} := by
        ext x; fin_cases x <;>
          simp [U2, SchedulingInstance.mem_available, I, example2Instance_prec]
      have hr2 : ∀ i, rule.rate U2 i = if i ∈ ({2, 3, 4} : Finset (Fin 6)) then 1 else 0 :=
        fun i => by
          have hneU : U2 ≠ Finset.univ := by decide
          have hcard : (I.posAvailable U2).card ≤ 3 := by
            rw [example2_posAvailable_eq_available, hF2]; decide
          rw [example2Alg2Rule_rate_of_card_le hneU hcard, hF2]
      have hrem2_nn : ∀ i ∈ U2, 0 ≤ rem2 i := by
        intro i hi
        simp only [U2, Finset.mem_insert, Finset.mem_singleton] at hi
        rcases hi with rfl | rfl | rfl | rfl <;> linarith [hrem2_vals]
      have hne2 : U2.Nonempty := ⟨3, by simp [U2]⟩
      have hs2 := simulateFrom_nonempty I rule hU2c hne2 12 hrem2_nn
      set ev2 := nextEvent I U2 rem2 (rule.rate U2) (rule.exists_pos_rate U2 hU2c hne2)
      have hsp2 :=
        nextEvent_spec (rule.exists_pos_rate U2 hU2c hne2) hrem2_nn (rule.rate_nonneg U2 hU2c)
      have hev2 : ev2 = (3, 0) := by
        have hm : ev2.1 ∈ ({2, 3, 4} : Finset (Fin 6)) := hF2 ▸ hsp2.1
        have hle3 := hsp2.2.2.1 3 (by rw [hF2]; simp)
        have heq := hsp2.2.2.2.1
        rw [hr2 3, ite_eq_left (by simp), one_mul, hrem2_vals.2.1] at hle3
        simp only [Finset.mem_insert, Finset.mem_singleton] at hm
        rcases hm with h2 | h3 | h4
        · rw [h2, hr2 2, ite_eq_left (by simp), one_mul, hrem2_vals.1] at heq; linarith
        · rw [h3, hr2 3, ite_eq_left (by simp), one_mul, hrem2_vals.2.1] at heq
          exact Prod.ext h3 heq
        · rw [h4, hr2 4, ite_eq_left (by simp), one_mul, hrem2_vals.2.2.1] at heq; linarith
      let U3 : Finset (Fin 6) := {2, 4, 5}
      have hU2er : U2.erase 3 = U3 := by decide
      have hU3c : I.IsUpwardClosed U3 := hU2er ▸ I.isUpwardClosed_erase hU2c (by rw [hF2]; simp)
      let rem3 : Fin 6 → ℝ :=
        fun i => if i ∈ I.available U2 then rem2 i - rule.rate U2 i * 0 else rem2 i
      have hrem3_eq : rem3 2 = 6 ∧ rem3 4 = 9 ∧ rem3 5 = 3 := by
        refine ⟨by simp [rem3, hrem2_vals.1], by simp [rem3, hrem2_vals.2.2.1],
          by simp [rem3, hrem2_vals.2.2.2]⟩
      have hfrom3 := example2_from_U3 hU3c rem3 hrem3_eq.1 hrem3_eq.2.1 hrem3_eq.2.2
      dsimp only at hfrom3
      have hfrom3' : (simulateFrom I rule U3 hU3c 12 rem3).completion 2 = 18 ∧
          (simulateFrom I rule U3 hU3c 12 rem3).completion 4 = 21 ∧
          (simulateFrom I rule U3 hU3c 12 rem3).completion 5 = 21 := hfrom3
      have hstep1_eq : (simulateFrom I rule U1 hU1c 9 rem1).completion =
          fun k => if k = 1 then 12 else (simulateFrom I rule U2 hU2c 12 rem2).completion k := by
        rw [hs1.2.1]
        have hev1' : nextEvent I U1 rem1 (rule.rate U1) (rule.exists_pos_rate U1 hU1c hne1) =
            (1, 3) := hev1
        simp only [hev1', show (9 : ℝ) + 3 = 12 by norm_num]
        ext k; simp only [hU1er, rem2]
      have hstep2_eq : (simulateFrom I rule U2 hU2c 12 rem2).completion =
          fun k => if k = 3 then 12 else (simulateFrom I rule U3 hU3c 12 rem3).completion k := by
        rw [hs2.2.1]
        have hev2' : nextEvent I U2 rem2 (rule.rate U2) (rule.exists_pos_rate U2 hU2c hne2) =
            (3, 0) := hev2
        simp only [hev2', add_zero]
        ext k; simp only [hU2er, rem3]
      simp [hstep1_eq, hstep2_eq, hfrom3'.1, hfrom3'.2.1, hfrom3'.2.2]
    · have hev1 : ev1 = (3, 3) := Prod.ext he3 hΔ1.1
      let U2 : Finset (Fin 6) := {1, 2, 4, 5}
      have hU1er : U1.erase 3 = U2 := by decide
      have hU2c : I.IsUpwardClosed U2 := hU1er ▸ I.isUpwardClosed_erase hU1c (by rw [hF1]; simp)
      let rem2 : Fin 6 → ℝ :=
        fun i => if i ∈ I.available U1 then rem1 i - rule.rate U1 i * 3 else rem1 i
      have hrem2_vals : rem2 1 = 0 ∧ rem2 2 = 6 ∧ rem2 4 = 9 ∧ rem2 5 = 3 := by
        refine ⟨?_, ?_, ?_, ?_⟩
        · simp only [rem2, hF1, Finset.mem_insert, Finset.mem_singleton, true_or,
            ↓reduceIte, hr1 1, one_mul, hrem1_vals.1]; norm_num
        · simp only [rem2, hF1, Finset.mem_insert, Finset.mem_singleton, true_or, or_true,
            ↓reduceIte, hr1 2, one_mul, hrem1_vals.2.1]; norm_num
        · simp only [rem2, hF1, show (4 : Fin 6) ∉ ({1, 2, 3} : Finset (Fin 6)) by decide,
            ↓reduceIte, hrem1_vals.2.2.2.1]
        · simp only [rem2, hF1, show (5 : Fin 6) ∉ ({1, 2, 3} : Finset (Fin 6)) by decide,
            ↓reduceIte, hrem1_vals.2.2.2.2]
      have hF2 : I.available U2 = {1, 2} := by
        ext x; fin_cases x <;>
          simp [U2, SchedulingInstance.mem_available, I, example2Instance_prec]
      have hr2 : ∀ i, rule.rate U2 i = if i ∈ ({1, 2} : Finset (Fin 6)) then 1 else 0 :=
        fun i => by
          have hneU : U2 ≠ Finset.univ := by decide
          have hcard : (I.posAvailable U2).card ≤ 3 := by
            rw [example2_posAvailable_eq_available, hF2]; decide
          rw [example2Alg2Rule_rate_of_card_le hneU hcard, hF2]
      have hrem2_nn : ∀ i ∈ U2, 0 ≤ rem2 i := by
        intro i hi
        simp only [U2, Finset.mem_insert, Finset.mem_singleton] at hi
        rcases hi with rfl | rfl | rfl | rfl <;> linarith [hrem2_vals]
      have hne2 : U2.Nonempty := ⟨1, by simp [U2]⟩
      have hs2 := simulateFrom_nonempty I rule hU2c hne2 12 hrem2_nn
      set ev2 := nextEvent I U2 rem2 (rule.rate U2) (rule.exists_pos_rate U2 hU2c hne2)
      have hsp2 :=
        nextEvent_spec (rule.exists_pos_rate U2 hU2c hne2) hrem2_nn (rule.rate_nonneg U2 hU2c)
      have hev2 : ev2 = (1, 0) := by
        have hm : ev2.1 ∈ ({1, 2} : Finset (Fin 6)) := hF2 ▸ hsp2.1
        have hle1 := hsp2.2.2.1 1 (by rw [hF2]; simp)
        have heq := hsp2.2.2.2.1
        rw [hr2 1, ite_eq_left (by simp), one_mul, hrem2_vals.1] at hle1
        simp only [Finset.mem_insert, Finset.mem_singleton] at hm
        rcases hm with h1 | h2
        · rw [h1, hr2 1, ite_eq_left (by simp), one_mul, hrem2_vals.1] at heq
          exact Prod.ext h1 heq
        · rw [h2, hr2 2, ite_eq_left (by simp), one_mul, hrem2_vals.2.1] at heq; linarith
      let U3 : Finset (Fin 6) := {2, 4, 5}
      have hU2er : U2.erase 1 = U3 := by decide
      have hU3c : I.IsUpwardClosed U3 := hU2er ▸ I.isUpwardClosed_erase hU2c (by rw [hF2]; simp)
      let rem3 : Fin 6 → ℝ :=
        fun i => if i ∈ I.available U2 then rem2 i - rule.rate U2 i * 0 else rem2 i
      have hrem3_eq : rem3 2 = 6 ∧ rem3 4 = 9 ∧ rem3 5 = 3 := by
        refine ⟨by simp [rem3, hrem2_vals.2.1], by simp [rem3, hrem2_vals.2.2.1],
          by simp [rem3, hrem2_vals.2.2.2]⟩
      have hfrom3 := example2_from_U3 hU3c rem3 hrem3_eq.1 hrem3_eq.2.1 hrem3_eq.2.2
      dsimp only at hfrom3
      have hfrom3' : (simulateFrom I rule U3 hU3c 12 rem3).completion 2 = 18 ∧
          (simulateFrom I rule U3 hU3c 12 rem3).completion 4 = 21 ∧
          (simulateFrom I rule U3 hU3c 12 rem3).completion 5 = 21 := hfrom3
      have hstep1_eq : (simulateFrom I rule U1 hU1c 9 rem1).completion =
          fun k => if k = 3 then 12 else (simulateFrom I rule U2 hU2c 12 rem2).completion k := by
        rw [hs1.2.1]
        have hev1' : nextEvent I U1 rem1 (rule.rate U1) (rule.exists_pos_rate U1 hU1c hne1) =
            (3, 3) := hev1
        simp only [hev1', show (9 : ℝ) + 3 = 12 by norm_num]
        ext k; simp only [hU1er, rem2]
      have hstep2_eq : (simulateFrom I rule U2 hU2c 12 rem2).completion =
          fun k => if k = 1 then 12 else (simulateFrom I rule U3 hU3c 12 rem3).completion k := by
        rw [hs2.2.1]
        have hev2' : nextEvent I U2 rem2 (rule.rate U2) (rule.exists_pos_rate U2 hU2c hne2) =
            (1, 0) := hev2
        simp only [hev2', add_zero]
        ext k; simp only [hU2er, rem3]
      simp [hstep1_eq, hstep2_eq, hfrom3'.1, hfrom3'.2.1, hfrom3'.2.2]
  change (simulate I rule).completion 0 = 9 ∧ (simulate I rule).completion 1 = 12 ∧
    (simulate I rule).completion 2 = 18 ∧ (simulate I rule).completion 3 = 12 ∧
    (simulate I rule).completion 4 = 21 ∧ (simulate I rule).completion 5 = 21
  simp [hstep0_eq, hc1_vals.1, hc1_vals.2.1, hc1_vals.2.2.1, hc1_vals.2.2.2.1, hc1_vals.2.2.2.2]

end Example2Full

/-! ### Example 4 (`exa:clairvoyant-parallel`, `main.tex:542–567`, Figure 5) -/

section Example4

/-- Virtual completion order `(1, 2, 4, 3, 5, 6)` (0-indexed `[0, 1, 3, 2, 4, 5]`) of Example 2
used by Algorithm 4's McNaughton wrap-around phase (`main.tex:566`). -/
@[expose] def example4Order : List (Fin 6) := [0, 1, 3, 2, 4, 5]

/-- Virtual completion times `C' = (9, 12, 18, 12, 21, 21)` from Example 2 / Example 4. -/
@[expose] def example4VirtComp : Fin 6 → ℚ := ![9, 12, 18, 12, 21, 21]

/-- The four non-empty virtual intervals `[0, 9]`, `[9, 12]`, `[12, 18]`, `[18, 21]` of Example 2
passed to McNaughton's wrap-around rule in Example 4 (`main.tex:542–567`). -/
@[expose] def example4Intervals : List (Alg4VirtInterval 6) :=
  [ ⟨0, 9, ![9, 6, 3, 9, 0, 0], Finset.univ⟩,
    ⟨9, 12, ![0, 3, 3, 3, 0, 0], {1, 2, 3, 4, 5}⟩,
    ⟨12, 18, ![0, 0, 6, 0, 6, 0], {2, 4, 5}⟩,
    ⟨18, 21, ![0, 0, 0, 0, 3, 3], {4, 5}⟩ ]

/-- Exact 12 machine segments illustrated in Figure 5 of `arXiv:2309.12031` (`main.tex:549–560`),
with 0-indexed jobs `0..5` and machines `0..2`. -/
@[expose] def example4ExpectedSegments : List (MachineSegment 6) :=
  [ ⟨0, 0, 0, 9⟩, ⟨1, 1, 0, 6⟩, ⟨3, 1, 6, 9⟩, ⟨3, 2, 0, 6⟩, ⟨2, 2, 6, 9⟩,
    ⟨1, 0, 9, 12⟩, ⟨3, 1, 9, 12⟩, ⟨2, 2, 9, 12⟩,
    ⟨2, 0, 12, 18⟩, ⟨4, 1, 12, 18⟩,
    ⟨4, 0, 18, 21⟩, ⟨5, 1, 18, 21⟩ ]

/-- **Example 4** (`exa:clairvoyant-parallel`, `arXiv:2309.12031`, lines 542–567, Figure 5):
Applying McNaughton's wrap-around rule (`alg4WrapLoop`) in order `(1, 2, 4, 3, 5, 6)` across the
virtual intervals of Example 2 produces the exact 12 machine segments depicted in Figure 5,
and every segment for job `j` completes by `C'_j`. -/
theorem example4_mcnaughton_segments :
    (alg4WrapLoop example4Order example4Intervals).ret.flatten = example4ExpectedSegments ∧
    ∀ s ∈ (alg4WrapLoop example4Order example4Intervals).ret.flatten,
      s.stop ≤ example4VirtComp s.job := by
  have h1 : (mcnaughtonInterval 0 9 ![9, 6, 3, 9, 0, 0] example4Order).ret =
      [⟨0, 0, 0, 9⟩, ⟨1, 1, 0, 6⟩, ⟨3, 1, 6, 9⟩, ⟨3, 2, 0, 6⟩, ⟨2, 2, 6, 9⟩] := by
    rw [mcnaughtonInterval_eq]
    dsimp only [example4Order]
    rw [mcnaughtonIntervalAux_cons_eq_ret (by norm_num) (by norm_num) (by norm_num),
      mcnaughtonIntervalAux_cons_lt_ret (by norm_num) (by norm_num),
      mcnaughtonIntervalAux_cons_gt_ret (by norm_num) (by norm_num) (by norm_num),
      mcnaughtonIntervalAux_cons_eq_ret (by norm_num) (by norm_num) (by norm_num),
      mcnaughtonIntervalAux_cons_le_ret (by norm_num),
      mcnaughtonIntervalAux_cons_le_ret (by norm_num),
      mcnaughtonIntervalAux_nil_ret]
    norm_num
  have h2 : (mcnaughtonInterval 9 12 ![0, 3, 3, 3, 0, 0] example4Order).ret =
      [⟨1, 0, 9, 12⟩, ⟨3, 1, 9, 12⟩, ⟨2, 2, 9, 12⟩] := by
    rw [mcnaughtonInterval_eq]
    dsimp only [example4Order]
    rw [mcnaughtonIntervalAux_cons_le_ret (by norm_num),
      mcnaughtonIntervalAux_cons_eq_ret (by norm_num) (by norm_num) (by norm_num),
      mcnaughtonIntervalAux_cons_eq_ret (by norm_num) (by norm_num) (by norm_num),
      mcnaughtonIntervalAux_cons_eq_ret (by norm_num) (by norm_num) (by norm_num),
      mcnaughtonIntervalAux_cons_le_ret (by norm_num),
      mcnaughtonIntervalAux_cons_le_ret (by norm_num),
      mcnaughtonIntervalAux_nil_ret]
  have h3 : (mcnaughtonInterval 12 18 ![0, 0, 6, 0, 6, 0] example4Order).ret =
      [⟨2, 0, 12, 18⟩, ⟨4, 1, 12, 18⟩] := by
    rw [mcnaughtonInterval_eq]
    dsimp only [example4Order]
    rw [mcnaughtonIntervalAux_cons_le_ret (by norm_num),
      mcnaughtonIntervalAux_cons_le_ret (by norm_num),
      mcnaughtonIntervalAux_cons_le_ret (by norm_num),
      mcnaughtonIntervalAux_cons_eq_ret (by norm_num) (by norm_num) (by norm_num),
      mcnaughtonIntervalAux_cons_eq_ret (by norm_num) (by norm_num) (by norm_num),
      mcnaughtonIntervalAux_cons_le_ret (by norm_num),
      mcnaughtonIntervalAux_nil_ret]
  have h4 : (mcnaughtonInterval 18 21 ![0, 0, 0, 0, 3, 3] example4Order).ret =
      [⟨4, 0, 18, 21⟩, ⟨5, 1, 18, 21⟩] := by
    rw [mcnaughtonInterval_eq]
    dsimp only [example4Order]
    rw [mcnaughtonIntervalAux_cons_le_ret (by norm_num),
      mcnaughtonIntervalAux_cons_le_ret (by norm_num),
      mcnaughtonIntervalAux_cons_le_ret (by norm_num),
      mcnaughtonIntervalAux_cons_le_ret (by norm_num),
      mcnaughtonIntervalAux_cons_eq_ret (by norm_num) (by norm_num) (by norm_num),
      mcnaughtonIntervalAux_cons_eq_ret (by norm_num) (by norm_num) (by norm_num),
      mcnaughtonIntervalAux_nil_ret]
  have hflat :
      (alg4WrapLoop example4Order example4Intervals).ret.flatten = example4ExpectedSegments := by
    dsimp only [example4Intervals]
    simp only [alg4WrapLoop_cons, alg4WrapLoop_nil, TimeM.ret_bind, TimeM.ret_pure,
      h1, h2, h3, h4, List.flatten_cons, List.flatten_nil, List.append_nil, List.cons_append,
      List.nil_append, example4ExpectedSegments]
  refine ⟨hflat, ?_⟩
  rw [hflat]
  intro s hs
  simp only [example4ExpectedSegments, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    norm_num [example4VirtComp]

end Example4

/-! ### Unconditional Non-Degenerate Joint-Hypothesis Non-Vacuity Witnesses -/

section NonVacuityWitnesses

/-- Integral 6-job, 3-machine DAG instance matching Example 2 (`p = (9, 9, 12, 12, 9, 3)`,
`w = (1, 1, 1, 6, 5, 1)`, 5 precedence arcs `{(0,4), (1,4), (1,5), (2,5), (3,5)}`). -/
@[expose] def example2IntegralInstance : IntegralInstance 6 where
  p := ![9, 9, 12, 12, 9, 3]
  w := ![1, 1, 1, 6, 5, 1]
  prec i j := (i = 0 ∧ j = 4) ∨ (i = 1 ∧ j = 4) ∨ (i = 1 ∧ j = 5) ∨
    (i = 2 ∧ j = 5) ∨ (i = 3 ∧ j = 5)
  acyclic j h := example2Instance.acyclic j h

/-- Decidability of the precedence relation of `example2IntegralInstance`. -/
instance instDecidableRelExample2IntegralPrec : DecidableRel example2IntegralInstance.prec :=
  fun i j =>
    inferInstanceAs (Decidable ((i = 0 ∧ j = 4) ∨ (i = 1 ∧ j = 4) ∨ (i = 1 ∧ j = 5) ∨
      (i = 2 ∧ j = 5) ∨ (i = 3 ∧ j = 5)))

/-- Non-degenerate joint-hypothesis witness for **Theorem 3.1** (`alg1_two_competitive`) and
**Corollary 5.1** (`alg3_two_approx`, `alg3_time_bound`) on the 4-job DAG `example1Instance`. -/
theorem witness_single_machine_theorems :
    ∃ (order : Finset (Fin 4) → List (Fin 4))
      (hnd : ∀ U, (order U).Nodup)
      (hmem : ∀ U i, i ∈ order U ↔ i ∈ example1Instance.available U)
      (S : SingleMachineSchedule example1Instance),
      0 < S.objective ∧
      (simulateSingleSchedule example1Instance
        (alg1Rule example1Instance order hnd hmem)).objective ≤ 2 * S.objective ∧
      (alg3Schedule example1Instance).objective ≤ 2 * S.objective ∧
      (alg3 example1Instance).time ≤ 10 * (4 + 1) ^ 2 := by
  classical
  let order : Finset (Fin 4) → List (Fin 4) := fun U => (example1Instance.available U).toList
  have hnd : ∀ U, (order U).Nodup := fun U => Finset.nodup_toList _
  have hmem : ∀ U i, i ∈ order U ↔ i ∈ example1Instance.available U := fun U i =>
    Finset.mem_toList
  obtain ⟨_, _, S, hS56⟩ := example3_alg3
  refine ⟨order, hnd, hmem, S, by linarith,
    alg1_two_competitive example1Instance order hnd hmem S,
    alg3_two_approx example1Instance S, alg3_time_bound example1Instance⟩

/-- Non-degenerate joint-hypothesis witness for **Theorem 4.1** (`alg2_three_competitive`) on the
6-job, 3-machine DAG `example2Instance` with `example2Alg2Rule`. -/
theorem witness_alg2_three_competitive :
    ∃ (rule : RateRule example2Instance 3) (S : ParallelMachineSchedule example2Instance 3),
      IsAlg2Rule example2Instance (by decide : 0 < 3) rule ∧
      0 < S.objective ∧
      (simulateSchedule example2Instance rule).objective ≤ 3 * S.objective := by
  let S : ParallelMachineSchedule example2Instance 3 :=
    simulateSchedule example2Instance example2Alg2Rule
  have hcomp := example2_virtual_completion_times
  have hSpos : 0 < S.objective := by
    rw [FeasibleSchedule.objective_eq_sum]
    simp_rw [S, simulateSchedule_completion]
    rw [Fin.sum_univ_six, hcomp.1, hcomp.2.1, hcomp.2.2.1, hcomp.2.2.2.1, hcomp.2.2.2.2.1,
      hcomp.2.2.2.2.2, example2Instance_w]
    norm_num
  exact ⟨example2Alg2Rule, S, example2Alg2Rule_isAlg2, hSpos,
    alg2_three_competitive example2Instance (by decide) example2Alg2Rule example2Alg2Rule_isAlg2 S⟩

/-- Non-degenerate joint-hypothesis witness for **Corollary 5.2** (`alg4_three_approx`,
`alg4_segments_le`, `alg4_time_bound`) and **Lemma A.1** (`alg4_encoding_length_poly`) on the
6-job, 3-machine integral DAG `example2IntegralInstance`. -/
theorem witness_alg4_theorems :
    ∃ S : ParallelMachineSchedule example2IntegralInstance.toSchedulingInstance 3,
      0 < S.objective ∧
      (alg4Schedule example2IntegralInstance (by decide : 0 < 3)).objective ≤ 3 * S.objective ∧
      (alg4 example2IntegralInstance 3).ret.segments.length ≤ 2 * 6 ^ 2 ∧
      (alg4 example2IntegralInstance 3).time ≤ 30 * (6 + 4) ^ 4 ∧
      ∀ q ∈ (alg4 example2IntegralInstance 3).ret.allRats,
        ratBitLength q ≤ 20 * (inputBitLength example2IntegralInstance 3 + 1) ^ 2 := by
  let S : ParallelMachineSchedule example2IntegralInstance.toSchedulingInstance 3 :=
    alg4Schedule example2IntegralInstance (by decide : 0 < 3)
  have hSpos : 0 < S.objective := by
    have hcomp0 : (9 : ℝ) ≤ S.completion 0 := by
      have h1 := S.chain_sum_le_completion (c := [0]) (List.isChain_singleton (0 : Fin 6)) rfl
      rw [List.map_singleton, List.sum_singleton,
        example2IntegralInstance.toSchedulingInstance_p] at h1
      simpa [example2IntegralInstance] using h1
    rw [FeasibleSchedule.objective_eq_sum]
    have hterm : example2IntegralInstance.toSchedulingInstance.w 0 * S.completion 0 ≤
        ∑ j : Fin 6, example2IntegralInstance.toSchedulingInstance.w j * S.completion j :=
      Finset.single_le_sum
        (fun j _ => mul_nonneg (example2IntegralInstance.toSchedulingInstance.w_nonneg j)
          (S.completion_nonneg j)) (Finset.mem_univ 0)
    have hw0 : example2IntegralInstance.toSchedulingInstance.w 0 = 1 := by
      rw [example2IntegralInstance.toSchedulingInstance_w]
      norm_num [example2IntegralInstance]
    rw [hw0, one_mul] at hterm
    linarith
  exact ⟨S, hSpos,
    alg4_three_approx example2IntegralInstance (by decide) S,
    alg4_segments_le example2IntegralInstance (by decide),
    alg4_time_bound example2IntegralInstance (by decide),
    alg4_encoding_length_poly example2IntegralInstance (by decide)⟩

/-- Non-degenerate witness confirming `staticDfsAlg3_not_two_approx` is inhabited on a concrete
spanning forest and static-DFS run of `alg3CounterexampleInstance`. -/
theorem witness_staticDfsAlg3_counterexample :
    ∃ (par : Fin 4 → Option (Fin 4)) (ord : Fin 4 ≃ Fin 4)
      (S : SingleMachineSchedule alg3CounterexampleInstance),
      IsStaticDfsRun alg3CounterexampleInstance par ord ∧
      2 * S.objective <
        alg3CounterexampleInstance.weightedCompletionTime
          (alg3CounterexampleInstance.topoCompletion 1
            ((Fin.castOrderIso (Fintype.card_fin 4)).toEquiv.trans ord)) := by
  obtain ⟨par, ord, hrun⟩ := alg3Counterexample_exists_staticDfsRun
  obtain ⟨S, hgt⟩ := staticDfsAlg3_not_two_approx par ord hrun
  exact ⟨par, ord, S, hrun, hgt⟩

end NonVacuityWitnesses

end

end Papers.arxiv_2309_12031
