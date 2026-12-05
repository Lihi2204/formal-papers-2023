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

public import Papers.arxiv_2309_12031.Alg4Core
public import Papers.arxiv_2309_12031.ParallelMachines
import Papers.arxiv_2309_12031.PathDecomp
import Papers.arxiv_2309_12031.SingleMachine
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Clairvoyant Parallel-Machine Approximation Algorithm (Algorithm 4, Corollary 5.2, Lemma A.1)

This module completes the formalization of Section 5 (parallel-machine clairvoyant scheduling) and
Appendix A of Jäger–Warode (`arXiv:2309.12031`):

1. **Core specification of Algorithm 4** (`alg4WrapLoop_spec`, `alg4_core_spec`), yielding:
   - **Corollary 5.2 (preemption / segment bound)** (`alg4_segments_le`): Algorithm 4 produces at
     most `2 * n²` machine segments.
   - **Corollary 5.2 (running-time bound)** (`alg4_time_bound`): Algorithm 4 terminates in
     `O(n⁴)` arithmetic/graph operations (`≤ 30 * (n + 4)^4`).
   - **Lemma A.1 (polynomial encoding length)** (`alg4_encoding_length_poly`): every rational
     number appearing during Algorithm 4 (including GGT89 parametric max-flow intermediates, virtual
     rates, event times, clock times, virtual work values, and McNaughton wrap-around segment
     endpoints) has binary encoding length `≤ 20 * (inputBitLength I m + 1)^2`.
2. **Actual preemptive parallel-machine schedule** (`alg4PiecewiseSchedule`, `alg4Schedule`):
   compiles the McNaughton wrap-around segments of `(alg4 I m).ret` into a genuine
   `ParallelMachineSchedule I.toSchedulingInstance m` with `{0, 1}`-valued piecewise-constant rates
   and completion times `C_j = C'_j`, with every execution segment of job `j` stopping by `C'_j`
   (`alg4_segments_stop_le_virtual`).
3. **Corollary 5.2 (3-approximation guarantee)** (`alg4_virtual_three_competitive`,
   `alg4_three_approx`): for every feasible parallel-machine schedule `S`,
   `(alg4Schedule I hm).objective ≤ 3 * S.objective`.
-/

namespace Papers.arxiv_2309_12031

public section

open Cslib.Algorithms.Lean

/-! ### Wrap-around specification, preemption bound, running time, and Lemma A.1 -/

section Alg4Summary

/-- Specification of Algorithm 4's McNaughton wrap-around loop (`alg4WrapLoop`). -/
theorem alg4WrapLoop_spec {n : ℕ} {m Q : ℕ} {P : ℚ}
    {order : List (Fin n)} (hnd : order.Nodup) (hall : ∀ k : Fin n, k ∈ order)
    (ivs : List (Alg4VirtInterval n))
    (hivs : ∀ iv ∈ ivs,
      iv.tStart ≤ iv.tEnd ∧
      (∀ k, 0 ≤ iv.delta k ∧ iv.delta k ≤ iv.tEnd - iv.tStart) ∧
      (∑ k : Fin n, iv.delta k ≤ (m : ℚ) * (iv.tEnd - iv.tStart)) ∧
      RatDvdBound Q P iv.tStart ∧ RatDvdBound Q P iv.tEnd ∧
      ∀ k, RatDvdBound Q P (iv.delta k)) :
    let out := alg4WrapLoop order ivs
    out.ret.length = ivs.length ∧
    out.ret.flatten.length ≤ 2 * ivs.length * order.length ∧
    out.time ≤ 4 * ivs.length * order.length ∧
    (∀ k (hk : k < ivs.length) (hk' : k < out.ret.length),
      ValidIntervalSegments ivs[k].tStart ivs[k].tEnd m ivs[k].delta out.ret[k]) ∧
    (∀ s ∈ out.ret.flatten, RatDvdBound Q (4 * P) s.start ∧ RatDvdBound Q (4 * P) s.stop) := by
  induction ivs with
  | nil =>
    refine ⟨rfl, by simp [alg4WrapLoop_nil], by simp [alg4WrapLoop_nil],
      fun _ hk _ => by simp at hk, fun _ hs => by simp [alg4WrapLoop_nil] at hs⟩
  | cons iv rest ih =>
    have hiv := hivs iv List.mem_cons_self
    have hrest := ih fun x hx => hivs x (List.mem_cons_of_mem iv hx)
    have hsum_ord : (order.map iv.delta).sum = ∑ k : Fin n, iv.delta k := by
      rw [← List.sum_toFinset _ hnd]
      congr 1
      ext k; simp [hall k]
    have hmc := mcnaughtonInterval_spec hiv.1 hnd (fun k => (hiv.2.1 k).1)
      (fun k hk => absurd (hall k) hk) (fun k _ => (hiv.2.1 k).2)
      (hsum_ord.symm ▸ hiv.2.2.1) hiv.2.2.2.1 hiv.2.2.2.2.1 (fun k _ => hiv.2.2.2.2.2 k)
    rw [alg4WrapLoop_cons]
    simp only [TimeM.time_bind, TimeM.ret_bind, TimeM.time_pure, TimeM.ret_pure, add_zero,
      List.length_cons, List.flatten_cons, List.length_append]
    have hlen_rec := hrest.1
    have hflat_rec := hrest.2.1
    have htime_rec := hrest.2.2.1
    have hlen_mc := hmc.2.1
    have htime_mc := hmc.2.2.1
    refine ⟨by omega, ?_, ?_, ?_, ?_⟩
    · have : 2 * (rest.length + 1) * order.length =
          2 * order.length + 2 * rest.length * order.length := by ring
      omega
    · have : 4 * (rest.length + 1) * order.length =
          4 * order.length + 4 * rest.length * order.length := by ring
      omega
    · intro k hk hk'
      cases k with
      | zero => exact hmc.1
      | succ k' =>
        simp only [List.getElem_cons_succ]
        exact hrest.2.2.2.1 k' (by omega) (by omega)
    · intro s hs
      rcases List.mem_append.mp hs with h1 | h2
      · exact hmc.2.2.2 s h1
      · exact hrest.2.2.2.2 s h2

/-- Complete structural, complexity, preemption, and encoding-length specification of
Algorithm 4 (`alg4`). -/
theorem alg4_core_spec {n : ℕ} (I : IntegralInstance n) [DecidableRel I.prec]
    {m : ℕ} (hm : 0 < m) :
    let res := alg4 I m
    let out := res.ret
    let stF := (alg4VirtLoop I m n (alg4InitState n)).ret
    Alg4VirtInv I m stF ∧
    stF.U = ∅ ∧
    out.order.Nodup ∧
    out.order.length = n ∧
    (∀ k : Fin n, k ∈ out.order) ∧
    out.intervals.length = n ∧
    out.intervalSegments.length = n ∧
    (∀ k (hk1 : k < out.intervals.length) (hk2 : k < out.intervalSegments.length),
      ValidIntervalSegments out.intervals[k].tStart out.intervals[k].tEnd m
        out.intervals[k].delta out.intervalSegments[k]) ∧
    out.segments.length ≤ 2 * n ^ 2 ∧
    res.time ≤ 30 * (n + 4) ^ 4 ∧
    ∀ q ∈ out.allRats, ratBitLength q ≤ 20 * (inputBitLength I m + 1) ^ 2 := by
  have hloop := alg4VirtLoop_spec I hm n (alg4InitState n) (alg4InitState_inv I m)
    (by rw [alg4InitState_U]; simp)
  set lOut := alg4VirtLoop I m n (alg4InitState n)
  set stF := lOut.ret
  have hinvF : Alg4VirtInv I m stF := hloop.1
  have hUF : stF.U = ∅ := hloop.2.1
  have hord_nd : stF.revOrder.reverse.Nodup := List.nodup_reverse.mpr hinvF.revOrder_nodup
  have hord_all : ∀ k : Fin n, k ∈ stF.revOrder.reverse := fun k =>
    List.mem_reverse.mpr ((hinvF.revOrder_mem k).mpr (by simp [hUF]))
  have hord_len : stF.revOrder.reverse.length = n := by
    have h1 : stF.revOrder.reverse.toFinset = Finset.univ := by
      ext k
      simp only [List.mem_toFinset, Finset.mem_univ, iff_true]
      exact hord_all k
    rw [← List.toFinset_card_of_nodup hord_nd, h1, Finset.card_univ, Fintype.card_fin]
  have hivs_len : stF.revIntervals.reverse.length = n := by
    rw [List.length_reverse, hinvF.intervals_len, hUF, Finset.card_empty, Nat.sub_zero]
  obtain ⟨Q, hQ_pos, hQ_le, _, _, hivQ⟩ := hinvF.denom_inv
  rw [hUF, Finset.card_empty, Nat.sub_zero] at hQ_le
  have hwrap := alg4WrapLoop_spec (m := m) (Q := Q) (P := (I.totalProc : ℚ))
    hord_nd hord_all stF.revIntervals.reverse (fun iv hiv => by
      have hiv' : iv ∈ stF.revIntervals := List.mem_reverse.mp hiv
      have hv := hinvF.intervals_valid iv hiv'
      have hq := hivQ iv hiv'
      exact ⟨hv.2.1, hv.2.2.2.1, hv.2.2.2.2.1, hq.1, hq.2.1, hq.2.2⟩)
  have halg := alg4_ret_and_time I m
  dsimp only at halg ⊢
  rw [halg.1, halg.2]
  have hseg_len : (alg4WrapLoop stF.revOrder.reverse stF.revIntervals.reverse).ret.flatten.length ≤
      2 * n ^ 2 := by
    have h1 := hwrap.2.1
    rw [hivs_len, hord_len] at h1
    have : 2 * n * n = 2 * n ^ 2 := by ring
    omega
  have htime_all : lOut.time +
      (alg4WrapLoop stF.revOrder.reverse stF.revIntervals.reverse).time ≤ 30 * (n + 4) ^ 4 := by
    have h1 : lOut.time ≤ n * (24 * (n + 4) ^ 3) := hloop.2.2
    have h2 : (alg4WrapLoop stF.revOrder.reverse stF.revIntervals.reverse).time ≤ 4 * n * n := by
      have := hwrap.2.2.1; rwa [hivs_len, hord_len] at this
    have h3 : n * (24 * (n + 4) ^ 3) ≤ 24 * (n + 4) ^ 4 := by
      calc n * (24 * (n + 4) ^ 3) = 24 * (n * (n + 4) ^ 3) := by ring
        _ ≤ 24 * ((n + 4) * (n + 4) ^ 3) := Nat.mul_le_mul_left 24
            (Nat.mul_le_mul_right _ (by omega))
        _ = 24 * (n + 4) ^ 4 := by ring
    have h4 : 4 * n * n ≤ 6 * (n + 4) ^ 4 := by
      have hexp : 6 * (n + 4) ^ 4 =
          6 * n ^ 4 + 96 * n ^ 3 + 576 * n ^ 2 + 1536 * n + 1536 := by ring
      have hsq : 4 * n * n = 4 * n ^ 2 := by ring
      omega
    omega
  refine ⟨hinvF, hUF, hord_nd, hord_len, hord_all, hivs_len,
    by rw [hwrap.1, hivs_len],
    fun k hk1 hk2 => hwrap.2.2.2.1 k hk1 hk2,
    hseg_len, htime_all, fun q hq => ?_⟩
  apply ratBitLength_le_of_alg4PolyRatBound
  rcases List.mem_append.mp hq with hseg | hold
  · obtain ⟨s, hs, hqs⟩ := List.mem_flatMap.mp hseg
    have hsb := hwrap.2.2.2.2 s hs
    have h4P_le : 4 * I.totalProc ≤ (n + 5) * ((m + 1) * (I.totalWeight + 1) +
        4 * I.totalProc + I.totalProc * (I.totalWeight + 1) + 1) :=
      (show 4 * I.totalProc ≤ (m + 1) * (I.totalWeight + 1) + 4 * I.totalProc +
        I.totalProc * (I.totalWeight + 1) + 1 by omega).trans (Nat.le_mul_of_pos_left _ (by omega))
    have hcast4 : ((4 * I.totalProc : ℕ) : ℚ) = 4 * (I.totalProc : ℚ) := by push_cast; ring
    refine ⟨Q, 4 * I.totalProc, hQ_pos, hQ_le.trans (le_max_right m _), h4P_le, ?_⟩
    rw [hcast4]
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hqs
    rcases hqs with rfl | rfl
    · exact hsb.1
    · exact hsb.2
  · exact hinvF.rats_bound q hold

/-- **Corollary 5.2 (Preemption / segment bound)** (`cor:clrv-parallel`, `arXiv:2309.12031`,
Section 5): Algorithm 4 outputs at most `2 * n²` machine segments (hence introduces at most
`O(n²)` preemptions). -/
theorem alg4_segments_le {n : ℕ} (I : IntegralInstance n) [DecidableRel I.prec]
    {m : ℕ} (hm : 0 < m) :
    (alg4 I m).ret.segments.length ≤ 2 * n ^ 2 :=
  (alg4_core_spec I hm).2.2.2.2.2.2.2.2.1

/-- **Corollary 5.2 (Running-time bound)** (`cor:clrv-parallel`, `arXiv:2309.12031`, Section 5):
Algorithm 4 terminates in `O(n⁴)` arithmetic/graph operations (`≤ 30 * (n + 4) ^ 4`). -/
theorem alg4_time_bound {n : ℕ} (I : IntegralInstance n) [DecidableRel I.prec]
    {m : ℕ} (hm : 0 < m) :
    (alg4 I m).time ≤ 30 * (n + 4) ^ 4 :=
  (alg4_core_spec I hm).2.2.2.2.2.2.2.2.2.1

/-- **Lemma A.1 (Polynomial encoding length)** (`lem:encoding-length`, `arXiv:2309.12031`,
Appendix A, lines 596–609):
Every rational number occurring during Algorithm 4 (including all intermediate rationals of
the parametric max-flow solver, virtual rates `R_i`, event times `τ_i`, clock times `t_j`,
virtual work `Y_k`, virtual completion times `C'_j`, interval increments `Δ_k`, and McNaughton
wrap-around segment endpoints) has binary encoding length `ratBitLength q ≤ 20 * (L + 1)²`,
where `L = inputBitLength I m` is the binary encoding length of the integral input. -/
theorem alg4_encoding_length_poly {n : ℕ} (I : IntegralInstance n) [DecidableRel I.prec]
    {m : ℕ} (hm : 0 < m) :
    ∀ q ∈ (alg4 I m).ret.allRats,
      ratBitLength q ≤ 20 * (inputBitLength I m + 1) ^ 2 :=
  (alg4_core_spec I hm).2.2.2.2.2.2.2.2.2.2

/-- Every execution segment emitted by Algorithm 4 for job `j` completes by the virtual completion
time `C'_j` (`C_j^{alg} ≤ C'_j`, `main.tex:573`). -/
theorem alg4_segments_stop_le_virtual {n : ℕ} (I : IntegralInstance n) [DecidableRel I.prec]
    {m : ℕ} (hm : 0 < m) :
    ∀ s ∈ (alg4 I m).ret.segments, s.stop ≤ (alg4 I m).ret.virtualCompletion s.job := by
  have hspec := alg4_core_spec I hm
  set stF := (alg4VirtLoop I m n (alg4InitState n)).ret
  have hinvF : Alg4VirtInv I m stF := hspec.1
  have hUF : stF.U = ∅ := hspec.2.1
  have hiv_len : (alg4 I m).ret.intervals.length = n := hspec.2.2.2.2.2.1
  have hseg_len : (alg4 I m).ret.intervalSegments.length = n := hspec.2.2.2.2.2.2.1
  have hvalid_k := hspec.2.2.2.2.2.2.2.1
  intro s hs
  have hseg_eq : (alg4 I m).ret.segments = (alg4 I m).ret.intervalSegments.flatten := by
    rw [(alg4_ret_and_time I m).1]
  rw [hseg_eq, List.mem_flatten] at hs
  obtain ⟨segs, hsegs_mem, hs_segs⟩ := hs
  obtain ⟨k, hk_seg, hsegs_eq⟩ := List.getElem_of_mem hsegs_mem
  have hk1 : k < (alg4 I m).ret.intervals.length := by omega
  have hvk := hvalid_k k hk1 hk_seg
  subst hsegs_eq
  set iv := (alg4 I m).ret.intervals[k]'hk1
  have hiv_mem : iv ∈ stF.revIntervals := by
    have h1 : iv ∈ (alg4 I m).ret.intervals := List.getElem_mem hk1
    have h2 : (alg4 I m).ret.intervals = stF.revIntervals.reverse := by
      rw [(alg4_ret_and_time I m).1]
    exact List.mem_reverse.mp (h2 ▸ h1)
  have hiv_val := hinvF.intervals_valid iv hiv_mem
  have hs_bd := hvk.bounds s hs_segs
  have hpos_d : 0 < iv.delta s.job := by
    have hwork := hvk.work_eq s.job
    have hnn := (hiv_val.2.2.2.1 s.job).1
    rw [max_eq_right hnn] at hwork
    have hterm_pos : 0 < s.stop - s.start := sub_pos.mpr hs_bd.2.1
    have hle_sum : s.stop - s.start ≤
        ((alg4 I m).ret.intervalSegments[k].map fun s' =>
          if s'.job = s.job then s'.stop - s'.start else (0 : ℚ)).sum := by
      have hnonneg : ∀ x ∈ (alg4 I m).ret.intervalSegments[k].map (fun s' =>
          if s'.job = s.job then s'.stop - s'.start else (0 : ℚ)), (0 : ℚ) ≤ x := by
        intro x hx
        obtain ⟨s', hs', rfl⟩ := List.mem_map.mp hx
        split_ifs
        · exact sub_nonneg.mpr (hvk.bounds s' hs').2.1.le
        · exact le_rfl
      have hmem_map : s.stop - s.start ∈
          (alg4 I m).ret.intervalSegments[k].map fun s' =>
            if s'.job = s.job then s'.stop - s'.start else (0 : ℚ) :=
        List.mem_map.mpr ⟨s, hs_segs, by simp⟩
      exact List.single_le_sum hnonneg _ hmem_map
    linarith
  have hjF : s.job ∈ I.toSchedulingInstance.available iv.unfinished :=
    hiv_val.2.2.2.2.2.1 s.job hpos_d
  have hjU : s.job ∈ iv.unfinished := I.toSchedulingInstance.available_subset _ hjF
  have hj_done : s.job ∉ stF.U := by simp [hUF]
  have hvc_eq : (alg4 I m).ret.virtualCompletion = stF.virtComp := by
    rw [(alg4_ret_and_time I m).1]
  rw [hvc_eq]
  exact hs_bd.2.2.1.trans (hiv_val.2.2.2.2.2.2.2 s.job hjU hj_done)

end Alg4Summary

/-! ### Actual preemptive parallel-machine schedule (`alg4Schedule`) -/

section Alg4Schedule

/-- Concatenate the elementary `{0, 1}`-rate McNaughton phases across all virtual intervals. -/
noncomputable def concatIntervalPhases {n : ℕ} :
    List (Alg4VirtInterval n) → List (List (MachineSegment n)) → List (SchedulePhase (Fin n))
  | [], _ => []
  | _, [] => []
  | iv :: ivs, segs :: segss =>
      intervalSegmentsToPhases iv.tStart iv.tEnd segs ++ concatIntervalPhases ivs segss

private theorem concatIntervalPhases_spec {n : ℕ} {m : ℕ} :
    ∀ (ivs : List (Alg4VirtInterval n)) (segss : List (List (MachineSegment n))) (t₀ : ℚ),
      ivs.length = segss.length →
      (∀ k (hk : k < ivs.length),
        ivs[k].tStart = t₀ + ((ivs.take k).map fun iv => iv.tEnd - iv.tStart).sum) →
      (∀ k (hk : k < ivs.length) (hk' : k < segss.length),
        ivs[k].tStart ≤ ivs[k].tEnd ∧
        (∀ j, 0 ≤ ivs[k].delta j) ∧
        ValidIntervalSegments ivs[k].tStart ivs[k].tEnd m ivs[k].delta segss[k]) →
      let phs := concatIntervalPhases ivs segss
      (phs.map SchedulePhase.duration).sum =
        (ivs.map fun iv => (iv.tEnd : ℝ) - (iv.tStart : ℝ)).sum ∧
      (∀ idx (hidx : idx < phs.length),
        phs[idx].startTime = (t₀ : ℝ) + ((phs.take idx).map SchedulePhase.duration).sum) ∧
      (∀ ph ∈ phs, ∃ (k : ℕ) (hk : k < ivs.length),
        (ivs[k].tStart : ℝ) ≤ ph.startTime ∧
        ph.startTime + ph.duration ≤ (ivs[k].tEnd : ℝ) ∧
        (∀ j, 0 ≤ ph.rate j ∧ ph.rate j ≤ 1) ∧
        (∑ j : Fin n, ph.rate j ≤ (m : ℝ)) ∧
        (∀ j, 0 < ph.rate j → 0 < ivs[k].delta j)) ∧
      (∀ j : Fin n, ∀ T : ℝ,
        (∀ k (hk : k < ivs.length), 0 < ivs[k].delta j → (ivs[k].tEnd : ℝ) ≤ T) →
        (phs.map fun ph => ph.workBefore j T).sum =
          (ivs.map fun iv => (iv.delta j : ℝ)).sum) := by
  intro ivs
  induction ivs with
  | nil =>
    intro segss t₀ hlen _ _
    cases segss with
    | nil =>
      refine ⟨by simp [concatIntervalPhases], fun _ h => by simp [concatIntervalPhases] at h,
        fun _ h => by simp [concatIntervalPhases] at h, fun _ _ _ => by simp [concatIntervalPhases]⟩
    | cons _ _ => simp at hlen
  | cons iv rest ih =>
    intro segss t₀ hlen hcontig hvalid
    cases segss with
    | nil => simp at hlen
    | cons segs restSegs =>
      have hlen' : rest.length = restSegs.length := by simp at hlen; omega
      have hiv0_t : iv.tStart = t₀ := by
        have h0 := hcontig 0 (by simp)
        simp only [List.getElem_cons_zero, List.take_zero, List.map_nil, List.sum_nil,
          add_zero] at h0
        exact h0
      have hv0 := hvalid 0 (by simp) (by simp)
      dsimp only [List.getElem_cons_zero] at hv0
      have hcontig' : ∀ k (hk : k < rest.length),
          rest[k].tStart = iv.tEnd + ((rest.take k).map fun x => x.tEnd - x.tStart).sum := by
        intro k hk
        have h1 := hcontig (k + 1) (by simp; omega)
        simp only [List.getElem_cons_succ, List.take_succ_cons, List.map_cons, List.sum_cons] at h1
        rw [hiv0_t] at h1
        linarith
      have hvalid' : ∀ k (hk : k < rest.length) (hk' : k < restSegs.length),
          rest[k].tStart ≤ rest[k].tEnd ∧
          (∀ j, 0 ≤ rest[k].delta j) ∧
          ValidIntervalSegments rest[k].tStart rest[k].tEnd m rest[k].delta restSegs[k] := by
        intro k hk hk'
        have h1 := hvalid (k + 1) (by simp; omega) (by simp; omega)
        simpa only [List.getElem_cons_succ] using h1
      have hrec := ih restSegs iv.tEnd hlen' hcontig' hvalid'
      have hmc_spec := intervalSegmentsToPhases_spec hv0.1 hv0.2.1 hv0.2.2
      have hmc_cont := intervalSegmentsToPhases_contiguous hv0.1 hv0.2.2
      set phs0 := intervalSegmentsToPhases iv.tStart iv.tEnd segs
      set phs1 := concatIntervalPhases rest restSegs
      dsimp only [concatIntervalPhases]
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [List.map_append, List.sum_append, List.map_cons, List.sum_cons, hmc_cont.1, hrec.1]
      · intro idx hidx
        rw [List.length_append] at hidx
        by_cases hlt : idx < phs0.length
        · rw [List.getElem_append_left hlt, List.take_append_of_le_length hlt.le,
            hmc_cont.2 idx hlt, hiv0_t]
        · have hge : phs0.length ≤ idx := not_lt.mp hlt
          have hsub_lt : idx - phs0.length < phs1.length := by
            dsimp only [phs0, phs1] at *; omega
          rw [List.getElem_append_right hge, List.take_append, List.take_of_length_le hge,
            List.map_append, List.sum_append, hmc_cont.1,
            hrec.2.1 (idx - phs0.length) hsub_lt, hiv0_t]
          dsimp only [phs0, phs1]
          rw [hiv0_t]
          ring
      · intro ph hph
        rcases List.mem_append.mp hph with h0 | h1
        · exact ⟨0, by simp, hmc_spec.1 ph h0⟩
        · obtain ⟨k, hk, hrest⟩ := hrec.2.2.1 ph h1
          exact ⟨k + 1, by simp; omega, hrest⟩
      · intro j T hT
        rw [List.map_append, List.sum_append, List.map_cons, List.sum_cons]
        have htail := hrec.2.2.2 j T fun k hk hpos => hT (k + 1) (by simp; omega) hpos
        rw [htail]
        congr 1
        by_cases hpos : 0 < iv.delta j
        · have hiv_le_T : (iv.tEnd : ℝ) ≤ T := hT 0 (by simp) hpos
          have hmap_eq : (phs0.map fun ph => ph.workBefore j T) =
              phs0.map fun ph => ph.rate j * ph.duration := by
            refine List.map_congr_left fun ph hph => ?_
            exact ph.workBefore_of_le j ((hmc_spec.1 ph hph).2.1.trans hiv_le_T)
          rw [hmap_eq, hmc_spec.2 j]
        · have hd0 : iv.delta j = 0 := le_antisymm (not_lt.mp hpos) (hv0.2.1 j)
          rw [hd0, Rat.cast_zero]
          apply List.sum_eq_zero
          intro x hx
          obtain ⟨ph, hph, rfl⟩ := List.mem_map.mp hx
          have hr_nn := ((hmc_spec.1 ph hph).2.2.1 j).1
          have hr0 : ph.rate j = 0 := by
            by_contra hne
            have hrpos : 0 < ph.rate j := lt_of_le_of_ne hr_nn (Ne.symm hne)
            have := (hmc_spec.1 ph hph).2.2.2.2 j hrpos
            linarith
          rw [SchedulePhase.workBefore_eq, hr0, zero_mul]

/-- The `PiecewiseSchedule` realized by Algorithm 4 (`alg4`) via McNaughton's wrap-around rule on
all `n` virtual intervals. -/
noncomputable def alg4PiecewiseSchedule {n : ℕ} (I : IntegralInstance n) [DecidableRel I.prec]
    {m : ℕ} (hm : 0 < m) : PiecewiseSchedule I.toSchedulingInstance (m : ℝ) 1 := by
  have hspec := alg4_core_spec I hm
  set out := (alg4 I m).ret
  set stF := (alg4VirtLoop I m n (alg4InitState n)).ret
  have hinvF : Alg4VirtInv I m stF := hspec.1
  have hUF : stF.U = ∅ := hspec.2.1
  have hivs_eq : out.intervals = stF.revIntervals.reverse := by
    dsimp only [out]; rw [(alg4_ret_and_time I m).1]
  have hvc_eq : out.virtualCompletion = stF.virtComp := by
    dsimp only [out]; rw [(alg4_ret_and_time I m).1]
  have hlen : out.intervals.length = out.intervalSegments.length := by
    have h1 : out.intervals.length = n := hspec.2.2.2.2.2.1
    have h2 : out.intervalSegments.length = n := hspec.2.2.2.2.2.2.1
    omega
  have hcontig : ∀ k (hk : k < out.intervals.length),
      out.intervals[k].tStart =
        0 + ((out.intervals.take k).map fun iv => iv.tEnd - iv.tStart).sum := by
    intro k hk
    rw [zero_add]
    have h1 := hinvF.intervals_contig.1 k (by rwa [← hivs_eq])
    simpa only [hivs_eq] using h1
  have hvalid : ∀ k (hk : k < out.intervals.length) (hk' : k < out.intervalSegments.length),
      out.intervals[k].tStart ≤ out.intervals[k].tEnd ∧
      (∀ j, 0 ≤ out.intervals[k].delta j) ∧
      ValidIntervalSegments out.intervals[k].tStart out.intervals[k].tEnd m
        out.intervals[k].delta out.intervalSegments[k] := by
    intro k hk hk'
    have hmem : out.intervals[k] ∈ stF.revIntervals :=
      List.mem_reverse.mp (hivs_eq ▸ List.getElem_mem hk)
    have hv := hinvF.intervals_valid _ hmem
    exact ⟨hv.2.1, fun j => (hv.2.2.2.1 j).1, hspec.2.2.2.2.2.2.2.1 k hk hk'⟩
  have hph := concatIntervalPhases_spec out.intervals out.intervalSegments 0 hlen hcontig hvalid
  refine
    { phases := concatIntervalPhases out.intervals out.intervalSegments
      completion := fun j => (out.virtualCompletion j : ℝ)
      contiguous := fun k hk => by
        have h1 := hph.2.1 k hk
        simpa using h1
      rate_nonneg := fun ph hph_mem j => by
        obtain ⟨_, _, _, _, hr, _, _⟩ := hph.2.2.1 ph hph_mem
        exact (hr j).1
      rate_le_cap := fun ph hph_mem j => by
        obtain ⟨_, _, _, _, hr, _, _⟩ := hph.2.2.1 ph hph_mem
        exact (hr j).2
      sum_rate_le := fun ph hph_mem => by
        obtain ⟨_, _, _, _, _, hsum, _⟩ := hph.2.2.1 ph hph_mem
        exact hsum
      completion_nonneg := fun j => by
        rw [hvc_eq]
        exact_mod_cast (hinvF.virtComp_le_t j (by simp [hUF])).1
      prec_completion := fun k j hkj => by
        rw [hvc_eq]
        exact_mod_cast hinvF.virtComp_prec k j (by simp [hUF]) (by simp [hUF]) hkj
      prec_phase := fun ph hph_mem k j hkj hlt => by
        obtain ⟨idx, hidx, hstart, _, hr, _, hpos_d⟩ := hph.2.2.1 ph hph_mem
        by_contra hne
        have hrpos : 0 < ph.rate j := lt_of_le_of_ne (hr j).1 (Ne.symm hne)
        have hdpos : 0 < out.intervals[idx].delta j := hpos_d j hrpos
        have hiv_mem : out.intervals[idx] ∈ stF.revIntervals :=
          List.mem_reverse.mp (hivs_eq ▸ List.getElem_mem hidx)
        have hv := hinvF.intervals_valid _ hiv_mem
        have hjF : j ∈ I.toSchedulingInstance.available out.intervals[idx].unfinished :=
          hv.2.2.2.2.2.1 j hdpos
        have hk_not : k ∉ out.intervals[idx].unfinished := fun hkU =>
          (I.toSchedulingInstance.mem_available.mp hjF).2 k hkU hkj
        have hvc_le : stF.virtComp k ≤ out.intervals[idx].tStart :=
          (hv.2.2.2.2.2.2.1 k hk_not).2
        have hvc_le_r : (stF.virtComp k : ℝ) ≤ (out.intervals[idx].tStart : ℝ) := by
          exact_mod_cast hvc_le
        rw [hvc_eq] at hlt
        linarith
      completed := fun j => by
        have hT : ∀ k (hk : k < out.intervals.length),
            0 < out.intervals[k].delta j →
              (out.intervals[k].tEnd : ℝ) ≤ (out.virtualCompletion j : ℝ) := by
          intro k hk hdpos
          have hiv_mem : out.intervals[k] ∈ stF.revIntervals :=
            List.mem_reverse.mp (hivs_eq ▸ List.getElem_mem hk)
          have hv := hinvF.intervals_valid _ hiv_mem
          have hjF := hv.2.2.2.2.2.1 j hdpos
          have hjU := I.toSchedulingInstance.available_subset _ hjF
          have hle := hv.2.2.2.2.2.2.2 j hjU (by simp [hUF])
          rw [hvc_eq]
          exact_mod_cast hle
        rw [hph.2.2.2 j (out.virtualCompletion j : ℝ) hT, hivs_eq, List.map_reverse,
          List.sum_reverse]
        have hwork_q : (stF.revIntervals.map fun iv => iv.delta j).sum = (I.p j : ℚ) := by
          rw [hinvF.intervals_work j, hinvF.Y_done j (by simp [hUF])]
        have hwork_r : (stF.revIntervals.map fun iv => (iv.delta j : ℝ)).sum = (I.p j : ℝ) := by
          have hcast :
              (((stF.revIntervals.map fun iv => iv.delta j).sum : ℚ) : ℝ) = ((I.p j : ℚ) : ℝ) := by
            exact_mod_cast hwork_q
          rw [Rat.cast_list_sum, List.map_map] at hcast
          exact hcast
        rw [hwork_r]
        exact le_rfl }

/-- The genuine `ParallelMachineSchedule` (with interval-integrable `{0, 1}`-valued rate
functions) output by Algorithm 4 (`alg4`). -/
noncomputable def alg4Schedule {n : ℕ} (I : IntegralInstance n) [DecidableRel I.prec]
    {m : ℕ} (hm : 0 < m) : ParallelMachineSchedule I.toSchedulingInstance m :=
  (alg4PiecewiseSchedule I hm).toFeasibleSchedule zero_le_one (Nat.cast_nonneg m)

theorem alg4Schedule_completion {n : ℕ} (I : IntegralInstance n) [DecidableRel I.prec]
    {m : ℕ} (hm : 0 < m) (j : Fin n) :
    (alg4Schedule I hm).completion j = ((alg4 I m).ret.virtualCompletion j : ℝ) := by
  unfold alg4Schedule
  rw [PiecewiseSchedule.toFeasibleSchedule_completion]
  unfold alg4PiecewiseSchedule
  rfl

end Alg4Schedule

/-! ### 3-Approximation Proof for Algorithm 4 (Corollary 5.2) -/

section Alg4Approx

private theorem alg4VirtLoop_virtComp_of_not_mem {n : ℕ} (I : IntegralInstance n)
    [DecidableRel I.prec] {m : ℕ} (hm : 0 < m) (k : ℕ) :
    ∀ (st : Alg4VirtState n), Alg4VirtInv I m st → st.U.card = k →
      ∀ j, j ∉ st.U → (alg4VirtLoop I m k st).ret.virtComp j = st.virtComp j := by
  induction k with
  | zero => intro _ _ _ _ _; simp [alg4VirtLoop_zero]
  | succ k ih =>
    intro st hinv hcard j hjU
    have hne : st.U.Nonempty := Finset.card_pos.mp (by omega)
    have hstep := alg4VirtStep_spec I hm hinv hne
    obtain ⟨hinv', _, _, j₀, _, _, hj₀F, _, _, _, _, hU', _, _, hvc'⟩ := hstep
    have hj₀U : j₀ ∈ st.U := I.toSchedulingInstance.available_subset st.U hj₀F
    have hne_j : j ≠ j₀ := fun h => hjU (h ▸ hj₀U)
    have hcard' : (alg4VirtStep I m st).ret.U.card = k := by
      rw [hU', Finset.card_erase_of_mem hj₀U, hcard]; omega
    have hjU' : j ∉ (alg4VirtStep I m st).ret.U := fun h =>
      hjU (Finset.mem_of_mem_erase (hU' ▸ h))
    rw [alg4VirtLoop_succ, TimeM.ret_bind]
    rw [ih (alg4VirtStep I m st).ret hinv' hcard' j hjU', hvc', Function.update_of_ne hne_j]

/-- Joint inductive potential bound for Algorithm 4's virtual schedule: simultaneously bounds the
inactive-time contribution by `maxChainRem` and the active-time contribution by `2 * topoSum / m`,
mirroring Theorem 4.1 (`alg2_three_competitive`) directly along `alg4VirtLoop`. -/
private theorem alg4VirtLoop_weighted_bound {n : ℕ} (I : IntegralInstance n) [DecidableRel I.prec]
    {m : ℕ} (hm : 0 < m) (ord : Fin n → ℕ)
    (hinj : Function.Injective ord) (hord : ∀ x y, I.prec x y → ord x < ord y) (k : ℕ) :
    ∀ (st : Alg4VirtState n), Alg4VirtInv I m st → st.U.card = k →
      let stF := (alg4VirtLoop I m k st).ret
      let rem : Fin n → ℝ := fun j => (I.p j : ℝ) - (st.Y j : ℝ)
      ∑ j ∈ st.U, (I.w j : ℝ) * ((stF.virtComp j : ℝ) - (st.t : ℝ)) ≤
        (∑ j ∈ st.U, (I.w j : ℝ) * maxChainRem I.toSchedulingInstance st.U rem j) +
        2 * ∑ j ∈ st.U, (I.w j : ℝ) * ((∑ x ∈ st.U with ord x ≤ ord j, rem x) / (m : ℝ)) := by
  classical
  have hmpos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  induction k with
  | zero =>
    intro st _ hcard
    have hU0 : st.U = ∅ := Finset.card_eq_zero.mp hcard
    simp [hU0]
  | succ k ih =>
    intro st hinv hcard
    have hne : st.U.Nonempty := Finset.card_pos.mp (by omega)
    have hstep := alg4VirtStep_spec I hm hinv hne
    obtain ⟨hinv', _, rr, j₀, Δ, hrr_eq, hj₀F, _, hΔ_nn, hmul_le, hmul_eq,
      hU', ht', hY', hvc'⟩ := hstep
    have hrate := alg4Rate_spec I hinv.upward hne hm
    dsimp only at hrate
    rw [← hrr_eq] at hrate
    set st' := (alg4VirtStep I m st).ret
    set stF := (alg4VirtLoop I m (k + 1) st).ret
    have hstF_eq : stF = (alg4VirtLoop I m k st').ret := by
      dsimp only [stF, st']; rw [alg4VirtLoop_succ, TimeM.ret_bind]
    have hj₀U : j₀ ∈ st.U := I.toSchedulingInstance.available_subset st.U hj₀F
    have hcard' : st'.U.card = k := by
      rw [hU', Finset.card_erase_of_mem hj₀U, hcard]; omega
    set U := st.U
    set U' := U.erase j₀
    set F := I.toSchedulingInstance.available U
    set r : Fin n → ℝ := fun i => (rr.upsilon i : ℝ) / (rr.alpha : ℝ)
    set Δr : ℝ := (Δ : ℝ)
    set rem : Fin n → ℝ := fun j => (I.p j : ℝ) - (st.Y j : ℝ)
    set rem' : Fin n → ℝ := fun j => if j ∈ F then rem j - r j * Δr else rem j
    have hΔr_nn : 0 ≤ Δr := by dsimp only [Δr]; exact_mod_cast hΔ_nn
    have hα_rpos : (0 : ℝ) < (rr.alpha : ℝ) := by exact_mod_cast hrate.1
    have hr_nn : ∀ i, 0 ≤ r i := fun i => by dsimp only [r]; positivity
    have hr_le : ∀ i, r i ≤ 1 := fun i =>
      (div_le_one hα_rpos).mpr (by exact_mod_cast hrate.2.2.2.2.1 i)
    have hr_zero : ∀ i, i ∉ F → r i = 0 := fun i hi => by
      dsimp only [r]; rw [hrate.2.2.2.2.2.1 i hi, Nat.cast_zero, zero_div]
    have hrem_nn : ∀ i, 0 ≤ rem i := fun i => by
      have : (st.Y i : ℝ) ≤ (I.p i : ℝ) := by exact_mod_cast (hinv.Y_bounds i).2
      dsimp only [rem]; linarith
    have hrem_j₀ : r j₀ * Δr = rem j₀ := by
      have h1 : (((rr.upsilon j₀ : ℚ) / (rr.alpha : ℚ)) * Δ : ℚ) = (I.p j₀ : ℚ) - st.Y j₀ :=
        hmul_eq
      have h2 : ((((rr.upsilon j₀ : ℚ) / (rr.alpha : ℚ)) * Δ : ℚ) : ℝ) =
          (((I.p j₀ : ℚ) - st.Y j₀ : ℚ) : ℝ) := by exact_mod_cast h1
      simpa [r, Δr, rem] using h2
    have hmul_le_r : ∀ i ∈ F, r i * Δr ≤ rem i := fun i hi => by
      have h1 : ((((rr.upsilon i : ℚ) / (rr.alpha : ℚ)) * Δ : ℚ) : ℝ) ≤
          (((I.p i : ℚ) - st.Y i : ℚ) : ℝ) := by exact_mod_cast hmul_le i hi
      simpa [r, Δr, rem] using h1
    have hrem'_eq : (fun j => (I.p j : ℝ) - (st'.Y j : ℝ)) = rem' := by
      funext j
      rw [hY']
      dsimp only [rem', rem, r, Δr]
      split_ifs with hjF
      · push_cast; ring
      · rfl
    -- Step 1: Split LHS using `stF.virtComp j₀ = st.t + Δ` and `st'.t = st.t + Δ`.
    have hvc_j₀ : stF.virtComp j₀ = st.t + Δ := by
      rw [hstF_eq, alg4VirtLoop_virtComp_of_not_mem I hm k st' hinv' hcard' j₀
        (by rw [hU']; exact Finset.notMem_erase j₀ U), hvc', Function.update_self]
    have hLHS_split :
        ∑ j ∈ U, (I.w j : ℝ) * ((stF.virtComp j : ℝ) - (st.t : ℝ)) =
        (∑ j ∈ U, (I.w j : ℝ)) * Δr +
        ∑ j ∈ U', (I.w j : ℝ) * ((stF.virtComp j : ℝ) - (st'.t : ℝ)) := by
      rw [← Finset.add_sum_erase U _ hj₀U, hvc_j₀, Finset.sum_mul,
        ← Finset.add_sum_erase U (fun j => (I.w j : ℝ) * Δr) hj₀U]
      have h1 : (I.w j₀ : ℝ) * (((st.t + Δ : ℚ) : ℝ) - (st.t : ℝ)) = (I.w j₀ : ℝ) * Δr := by
        push_cast [Δr]; ring
      rw [h1, add_assoc]
      congr 1
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [ht']
      push_cast [Δr]
      ring
    -- Apply IH to `st'`.
    have hIH := ih st' hinv' hcard'
    rw [hU', ← hstF_eq, hrem'_eq] at hIH
    -- Split `U` into active set `A0` and inactive set `U \ A0`.
    set A0 := activeSet I.toSchedulingInstance U r
    have hA0_sub : A0 ⊆ U := fun j hj => (mem_activeSet.mp hj).1
    have hU_weight_split :
        (∑ j ∈ U, (I.w j : ℝ)) * Δr =
        I.toSchedulingInstance.subsetWeight A0 * Δr +
        ∑ j ∈ U \ A0, (I.w j : ℝ) * Δr := by
      rw [← Finset.sum_sdiff hA0_sub, add_mul, add_comm,
        I.toSchedulingInstance.subsetWeight_eq_sum]
      congr 1
      exact Finset.sum_mul _ _ _
    -- Step 2: Inactive-part potential decrease via `maxChainRem_step_inactive`.
    have hinact_step :
        (∑ j ∈ U \ A0, (I.w j : ℝ) * Δr) +
        (∑ j ∈ U', (I.w j : ℝ) * maxChainRem I.toSchedulingInstance U' rem' j) ≤
        ∑ j ∈ U, (I.w j : ℝ) * maxChainRem I.toSchedulingInstance U rem j := by
      have hU'_sub : U' ⊆ U := Finset.erase_subset j₀ U
      have hrem'_le : ∀ i ∈ U', rem' i ≤ rem i := fun i _ => by
        dsimp only [rem']
        split_ifs
        · linarith [mul_nonneg (hr_nn i) hΔr_nn]
        · exact le_rfl
      have hsum_sdiff_eq : ∑ j ∈ U \ A0, (I.w j : ℝ) * Δr =
          ∑ j ∈ U, if j ∉ A0 then (I.w j : ℝ) * Δr else 0 := by
        rw [← Finset.sum_filter]
        congr 1
        ext j; simp
      rw [hsum_sdiff_eq, ← Finset.add_sum_erase U (fun j => if j ∉ A0 then (I.w j : ℝ) * Δr else 0)
        hj₀U, ← Finset.add_sum_erase U
        (fun j => (I.w j : ℝ) * maxChainRem I.toSchedulingInstance U rem j) hj₀U]
      have hj₀_bound : (if j₀ ∉ A0 then (I.w j₀ : ℝ) * Δr else 0) ≤
          (I.w j₀ : ℝ) * maxChainRem I.toSchedulingInstance U rem j₀ := by
        have hmc_j₀ : maxChainRem I.toSchedulingInstance U rem j₀ = rem j₀ :=
          maxChainRem_of_available hj₀F
        rw [hmc_j₀]
        by_cases hj₀A : j₀ ∈ A0
        · rw [ite_eq_right (not_not.mpr hj₀A)]
          exact mul_nonneg (Nat.cast_nonneg _) (hrem_nn j₀)
        · rw [ite_eq_left hj₀A]
          have hrj₀ : r j₀ = 1 := by
            have hnotlt : ¬ r j₀ < 1 := fun hlt =>
              hj₀A (mem_activeSet.mpr
                ⟨hj₀U, j₀, hj₀F, I.toSchedulingInstance.reachable_refl j₀, hlt⟩)
            exact le_antisymm (hr_le j₀) (not_lt.mp hnotlt)
          have hrem_eq_Δ : rem j₀ = Δr := by rw [← hrem_j₀, hrj₀, one_mul]
          rw [hrem_eq_Δ]
      have hU'_bound :
          (∑ j ∈ U', if j ∉ A0 then (I.w j : ℝ) * Δr else 0) +
          (∑ j ∈ U', (I.w j : ℝ) * maxChainRem I.toSchedulingInstance U' rem' j) ≤
          ∑ j ∈ U', (I.w j : ℝ) * maxChainRem I.toSchedulingInstance U rem j := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_le_sum fun j hjU' => ?_
        have hjU : j ∈ U := hU'_sub hjU'
        by_cases hjA : j ∈ A0
        · rw [ite_eq_right (not_not.mpr hjA), zero_add]
          exact mul_le_mul_of_nonneg_left
            (maxChainRem_mono hU'_sub hrem'_le (fun i _ => hrem_nn i) hjU') (Nat.cast_nonneg _)
        · rw [ite_eq_left hjA]
          have hstep_mc := maxChainRem_step_inactive hj₀F hrem_j₀ hr_le hjU hjA j hjU'
            (I.toSchedulingInstance.reachable_refl j)
          have hw_nn : (0 : ℝ) ≤ (I.w j : ℝ) := Nat.cast_nonneg _
          nlinarith
      linarith
    -- Step 3: Shortening split for topological fast-machine sum (as in `ParallelMachines.lean`).
    have hshorten_U' : ∀ j ∈ U',
        (∑ x ∈ U with ord x ≤ ord j, rem x) - (∑ x ∈ U' with ord x ≤ ord j, rem' x) =
          ∑ x ∈ F with ord x ≤ ord j, r x * Δr := by
      intro j _
      have hdiff_x : ∀ x ∈ U,
          rem x - (if x = j₀ then 0 else rem' x) =
            if x ∈ F then r x * Δr else 0 := by
        intro x _
        by_cases hxj₀ : x = j₀
        · subst hxj₀; simp [hj₀F, hrem_j₀]
        · simp only [hxj₀, ↓reduceIte, rem']; split_ifs <;> ring
      have hU'_eq : ∑ x ∈ U' with ord x ≤ ord j, rem' x =
          ∑ x ∈ U with ord x ≤ ord j, (if x = j₀ then 0 else rem' x) := by
        rw [Finset.sum_filter, Finset.sum_filter, ← Finset.add_sum_erase _ _ hj₀U]
        simp only [↓reduceIte, ite_self, zero_add]
        refine Finset.sum_congr rfl fun x hx => by simp [(Finset.mem_erase.mp hx).1]
      rw [hU'_eq, ← Finset.sum_sub_distrib]
      calc ∑ x ∈ U with ord x ≤ ord j, (rem x - if x = j₀ then 0 else rem' x)
          = ∑ x ∈ U with ord x ≤ ord j, (if x ∈ F then r x * Δr else 0) :=
            Finset.sum_congr rfl fun x hx => hdiff_x x (Finset.mem_filter.mp hx).1
        _ = ∑ x ∈ F with ord x ≤ ord j, r x * Δr := by
            rw [Finset.sum_filter, Finset.sum_filter]
            rw [← Finset.sum_subset (I.toSchedulingInstance.available_subset U)
              (fun x _ hxF => by
                have hxF' : x ∉ F := hxF
                simp [hxF'])]
            exact Finset.sum_congr rfl fun x hxF => by
              have hxF' : x ∈ F := hxF
              simp [hxF']
    have hshorten_j₀ :
        ∑ x ∈ F with ord x ≤ ord j₀, r x * Δr ≤
          ∑ x ∈ U with ord x ≤ ord j₀, rem x := by
      calc ∑ x ∈ F with ord x ≤ ord j₀, r x * Δr
          ≤ ∑ x ∈ F with ord x ≤ ord j₀, rem x :=
            Finset.sum_le_sum fun x hx => hmul_le_r x (Finset.mem_filter.mp hx).1
        _ ≤ ∑ x ∈ U with ord x ≤ ord j₀, rem x :=
            Finset.sum_le_sum_of_subset_of_nonneg
              (Finset.filter_subset_filter _ (I.toSchedulingInstance.available_subset U))
              fun x _ _ => hrem_nn x
    have hRHS_split :
        ∑ j ∈ U', (I.w j : ℝ) * ((∑ x ∈ U' with ord x ≤ ord j, rem' x) / (m : ℝ)) +
        ∑ j ∈ U, (I.w j : ℝ) * ((∑ x ∈ F with ord x ≤ ord j, r x * Δr) / (m : ℝ)) ≤
        ∑ j ∈ U, (I.w j : ℝ) * ((∑ x ∈ U with ord x ≤ ord j, rem x) / (m : ℝ)) := by
      rw [← Finset.add_sum_erase U
        (fun j => (I.w j : ℝ) * ((∑ x ∈ U with ord x ≤ ord j, rem x) / (m : ℝ))) hj₀U]
      rw [← Finset.add_sum_erase U
        (fun j => (I.w j : ℝ) * ((∑ x ∈ F with ord x ≤ ord j, r x * Δr) / (m : ℝ))) hj₀U]
      have hsum_eq :
          ∑ j ∈ U', (I.w j : ℝ) * ((∑ x ∈ U' with ord x ≤ ord j, rem' x) / (m : ℝ)) +
          ∑ j ∈ U', (I.w j : ℝ) * ((∑ x ∈ F with ord x ≤ ord j, r x * Δr) / (m : ℝ)) =
          ∑ j ∈ U', (I.w j : ℝ) * ((∑ x ∈ U with ord x ≤ ord j, rem x) / (m : ℝ)) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j hj => ?_
        have hdiff := hshorten_U' j hj
        have hadd : (∑ x ∈ U' with ord x ≤ ord j, rem' x) / (m : ℝ) +
            (∑ x ∈ F with ord x ≤ ord j, r x * Δr) / (m : ℝ) =
            (∑ x ∈ U with ord x ≤ ord j, rem x) / (m : ℝ) := by
          rw [← add_div]; congr 1; linarith
        rw [← mul_add, hadd]
      have hj₀_term : (I.w j₀ : ℝ) * ((∑ x ∈ F with ord x ≤ ord j₀, r x * Δr) / (m : ℝ)) ≤
          (I.w j₀ : ℝ) * ((∑ x ∈ U with ord x ≤ ord j₀, rem x) / (m : ℝ)) :=
        mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hshorten_j₀ hmpos.le)
          (Nat.cast_nonneg _)
      linarith
    -- Step 4: Active-part lower bound via Algorithm 2's parametric max-flow characterization.
    have hact_lb :
        (1 / 2 : ℝ) * I.toSchedulingInstance.subsetWeight A0 * Δr ≤
          ∑ j ∈ U, (I.w j : ℝ) * ((∑ x ∈ F with ord x ≤ ord j, r x * Δr) / (m : ℝ)) := by
      have halg2 := hrate.2.2.2.2.2.2.2.2.2.2.2
      by_cases hgt : m < (I.toSchedulingInstance.posAvailable U).card
      · simp only [hgt, ↓reduceIte] at halg2
        obtain ⟨x, hx, hval, hrate_x⟩ := halg2
        have hFpos : m ≤ (I.toSchedulingInstance.posAvailable U).card := hgt.le
        set π := piStar I.toSchedulingInstance U m hm
        have hπpos : 0 < π := piStar_pos I.toSchedulingInstance hinv.upward hm hFpos
        have hprops := maxFlow_at_piStar_properties I.toSchedulingInstance hinv.upward hm hFpos
          hx hval
        have hr_eq_Rx : r = fun i => if i ∈ F then x (.midB, .job i) else 0 := by
          ext i
          by_cases hiF : i ∈ F
          · simp [r, hiF, hrate_x i hiF]
          · simp [hiF, hr_zero i hiF]
        have hsum_r : ∑ i ∈ F, r i = (m : ℝ) := by
          have := hprops.2.1; rw [← hr_eq_Rx] at this; exact this
        have hA_bound : I.toSchedulingInstance.subsetWeight A0 ≤ π * (m : ℝ) := by
          have := hprops.2.2.2.2.2; rw [← hr_eq_Rx] at this; exact this
        obtain ⟨c, hc_nn, hc_reach, hc_B, hc_Z⟩ := flow_routing_decomp I.toSchedulingInstance U m hx
        have hord_reach : ∀ a b, I.toSchedulingInstance.Reachable a b → ord a ≤ ord b := by
          intro a b hab
          have hrel := I.toSchedulingInstance.reachable_iff.mp hab
          clear hab
          induction hrel with
          | refl => exact le_rfl
          | @tail p q _ hpq ih' => exact ih'.trans (hord p q hpq).le
        let wtilde : Fin n → ℝ := fun i => π * r i
        have hstep1 :
            π * ∑ j ∈ U, x (.job j, .sinkZ) *
              ((∑ x' ∈ F with ord x' ≤ ord j, r x' * Δr) / (m : ℝ)) ≤
            ∑ j ∈ U, (I.w j : ℝ) * ((∑ x' ∈ F with ord x' ≤ ord j, r x' * Δr) / (m : ℝ)) := by
          rw [Finset.mul_sum]
          refine Finset.sum_le_sum fun j hjU => ?_
          have hxj : π * x (.job j, .sinkZ) ≤ (I.w j : ℝ) :=
            (le_div_iff₀' hπpos).mp (hprops.2.2.2.1 j hjU)
          have hnn_inner : 0 ≤ (∑ x' ∈ F with ord x' ≤ ord j, r x' * Δr) / (m : ℝ) :=
            div_nonneg (Finset.sum_nonneg fun x' _ => mul_nonneg (hr_nn x') hΔr_nn) hmpos.le
          rw [← mul_assoc]
          exact mul_le_mul_of_nonneg_right hxj hnn_inner
        have hstep2 :
            π * ∑ i ∈ F, x (.midB, .job i) *
              ((∑ x' ∈ F with ord x' ≤ ord i, r x' * Δr) / (m : ℝ)) ≤
            π * ∑ j ∈ U, x (.job j, .sinkZ) *
              ((∑ x' ∈ F with ord x' ≤ ord j, r x' * Δr) / (m : ℝ)) := by
          refine mul_le_mul_of_nonneg_left ?_ hπpos.le
          have hLrew : ∑ i ∈ F, x (.midB, .job i) *
              ((∑ x' ∈ F with ord x' ≤ ord i, r x' * Δr) / (m : ℝ)) =
              ∑ i ∈ F, ∑ j ∈ U, c i j *
                ((∑ x' ∈ F with ord x' ≤ ord i, r x' * Δr) / (m : ℝ)) :=
            Finset.sum_congr rfl fun i hiF => by rw [hc_B i hiF, Finset.sum_mul]
          have hRrew : ∑ j ∈ U, x (.job j, .sinkZ) *
              ((∑ x' ∈ F with ord x' ≤ ord j, r x' * Δr) / (m : ℝ)) =
              ∑ i ∈ F, ∑ j ∈ U, c i j *
                ((∑ x' ∈ F with ord x' ≤ ord j, r x' * Δr) / (m : ℝ)) := by
            rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun j hjU => by rw [hc_Z j hjU, Finset.sum_mul]
          rw [hLrew, hRrew]
          refine Finset.sum_le_sum fun i hiF => Finset.sum_le_sum fun j hjU => ?_
          by_cases hcpos : 0 < c i j
          · refine mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right ?_ hmpos.le) hcpos.le
            refine Finset.sum_le_sum_of_subset_of_nonneg ?_
              fun x' _ _ => mul_nonneg (hr_nn x') hΔr_nn
            intro x' hx'
            simp only [Finset.mem_filter] at hx' ⊢
            exact ⟨hx'.1, hx'.2.trans (hord_reach i j (hc_reach i hiF j hjU hcpos))⟩
          · have hc0 : c i j = 0 := le_antisymm (not_lt.mp hcpos) (hc_nn i hiF j hjU)
            simp [hc0]
        have hstep3 :
            π * ∑ i ∈ F, x (.midB, .job i) *
              ((∑ x' ∈ F with ord x' ≤ ord i, r x' * Δr) / (m : ℝ)) =
            (Δr / (π * (m : ℝ))) *
              ∑ i ∈ F, wtilde i * (∑ x' ∈ F with ord x' ≤ ord i, wtilde x') := by
          rw [Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i hiF => ?_
          rw [hrate_x i hiF]
          have hinner : (∑ x' ∈ F with ord x' ≤ ord i, r x' * Δr) / (m : ℝ) =
              (Δr / (π * (m : ℝ))) * ∑ x' ∈ F with ord x' ≤ ord i, wtilde x' := by
            rw [Finset.mul_sum, Finset.sum_div]
            refine Finset.sum_congr rfl fun x' _ => ?_
            dsimp only [wtilde]
            field_simp [hπpos.ne', hmpos.ne']
          rw [hinner]
          dsimp only [wtilde, r]
          ring
        have hquad := half_sq_sum_le_triangular_sum F wtilde ord (fun a _ b _ h => hinj h)
        have hsum_wtilde : ∑ i ∈ F, wtilde i = π * (m : ℝ) := by
          dsimp only [wtilde]; rw [← Finset.mul_sum, hsum_r]
        rw [hsum_wtilde] at hquad
        have hfac : 0 ≤ Δr / (π * (m : ℝ)) := div_nonneg hΔr_nn (mul_pos hπpos hmpos).le
        have hstep4 : (1 / 2 : ℝ) * (π * (m : ℝ)) * Δr ≤
            (Δr / (π * (m : ℝ))) *
              ∑ i ∈ F, wtilde i * (∑ x' ∈ F with ord x' ≤ ord i, wtilde x') := by
          have hmul := mul_le_mul_of_nonneg_left hquad hfac
          have hsimp : (Δr / (π * (m : ℝ))) * ((1 / 2 : ℝ) * (π * (m : ℝ)) ^ 2) =
              (1 / 2 : ℝ) * (π * (m : ℝ)) * Δr := by
            field_simp [hπpos.ne', hmpos.ne']
          linarith
        have hstep5 : (1 / 2 : ℝ) * I.toSchedulingInstance.subsetWeight A0 * Δr ≤
            (1 / 2 : ℝ) * (π * (m : ℝ)) * Δr := by
          have := mul_le_mul_of_nonneg_right hA_bound hΔr_nn
          linarith
        linarith
      · simp only [hgt, ↓reduceIte] at halg2
        have hwA0 : I.toSchedulingInstance.subsetWeight A0 = 0 := by
          rw [I.toSchedulingInstance.subsetWeight_eq_sum]
          refine Finset.sum_eq_zero fun j hjA => ?_
          obtain ⟨hjU, i, hiF, hij, hrlt⟩ := mem_activeSet.mp hjA
          by_contra hwnz
          have hwj : 0 < I.toSchedulingInstance.w j :=
            lt_of_le_of_ne (I.toSchedulingInstance.w_nonneg j) (Ne.symm hwnz)
          have hiPos : i ∈ I.toSchedulingInstance.posAvailable U :=
            I.toSchedulingInstance.mem_posAvailable.mpr ⟨hiF, j, hjU, hij, hwj⟩
          have hri1 : r i = 1 := by
            dsimp only [r]; rw [halg2 i hiPos, div_self hα_rpos.ne']
          linarith
        rw [hwA0, mul_zero, zero_mul]
        exact Finset.sum_nonneg fun j _ =>
          mul_nonneg (Nat.cast_nonneg _)
            (div_nonneg (Finset.sum_nonneg fun x' _ => mul_nonneg (hr_nn x') hΔr_nn) hmpos.le)
    -- Combine all steps.
    linarith

/-- The virtual schedule computed by the first loop of Algorithm 4 is `3`-competitive against
every feasible parallel-machine schedule `S` (`main.tex:573`). -/
theorem alg4_virtual_three_competitive {n : ℕ} (I : IntegralInstance n) [DecidableRel I.prec]
    {m : ℕ} (hm : 0 < m) (S : ParallelMachineSchedule I.toSchedulingInstance m) :
    ∑ j : Fin n, (I.w j : ℝ) * ((alg4 I m).ret.virtualCompletion j : ℝ) ≤ 3 * S.objective := by
  obtain ⟨σ, htopo, hopt⟩ := I.toSchedulingInstance.exists_topoOrder_eq_optFastSingle (m : ℝ)
  have hord : ∀ x y : Fin n, I.prec x y → (σ.symm x).val < (σ.symm y).val := fun x y hxy =>
    SchedulingInstance.IsTopoOrder.prec_lt I.toSchedulingInstance htopo hxy
  have hbound := alg4VirtLoop_weighted_bound I hm (fun j => (σ.symm j).val)
    (fun x y h => σ.symm.injective (Fin.ext h)) hord n (alg4InitState n)
    (alg4InitState_inv I m) (by rw [alg4InitState_U]; simp)
  have hvc_eq : (alg4 I m).ret.virtualCompletion =
      (alg4VirtLoop I m n (alg4InitState n)).ret.virtComp := by
    rw [(alg4_ret_and_time I m).1]
  have hrem0 : (fun j : Fin n => (I.p j : ℝ) - ((alg4InitState n).Y j : ℝ)) =
      I.toSchedulingInstance.p := by
    funext j; simp [alg4InitState_Y, I.toSchedulingInstance_p]
  have hLHS : ∑ j : Fin n, (I.w j : ℝ) * ((alg4 I m).ret.virtualCompletion j : ℝ) =
      ∑ j ∈ (alg4InitState n).U,
        (I.w j : ℝ) * (((alg4VirtLoop I m n (alg4InitState n)).ret.virtComp j : ℝ) -
          ((alg4InitState n).t : ℝ)) := by
    rw [hvc_eq, alg4InitState_U, alg4InitState_t]
    simp
  have hchain : ∑ j : Fin n,
      (I.w j : ℝ) * maxChainRem I.toSchedulingInstance Finset.univ I.toSchedulingInstance.p j ≤
      S.objective := by
    rw [FeasibleSchedule.objective_eq_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
    obtain ⟨c, hc_chain, hc_last, _, hc_sum⟩ :=
      exists_chain_sum_eq_maxChainRem I.toSchedulingInstance Finset.univ I.toSchedulingInstance.p
        (Finset.mem_univ j)
    rw [← hc_sum]
    exact S.chain_sum_le_completion hc_chain hc_last
  have htopo_eq : ∀ j : Fin n,
      (∑ x ∈ Finset.univ with (σ.symm x).val ≤ (σ.symm j).val, I.toSchedulingInstance.p x) /
        (m : ℝ) = I.toSchedulingInstance.topoCompletion (m : ℝ) σ j := by
    intro j
    rw [I.toSchedulingInstance.topoCompletion_eq_div]
    congr 1
    refine Finset.sum_bij (fun k _ => σ.symm k) ?_ ?_ ?_ ?_
    · intro k hk
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
      exact Fin.le_iff_val_le_val.mpr hk
    · intro k₁ _ k₂ _ h; exact σ.symm.injective h
    · intro a ha
      refine ⟨σ a, ?_, σ.symm_apply_apply a⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢
      simpa using Fin.le_iff_val_le_val.mp ha
    · intro k _; simp
  have hfast : ∑ j : Fin n, (I.w j : ℝ) *
      ((∑ x ∈ Finset.univ with (σ.symm x).val ≤ (σ.symm j).val, I.toSchedulingInstance.p x) /
        (m : ℝ)) ≤ S.objective := by
    have hsum_opt : ∑ j : Fin n, (I.w j : ℝ) *
        ((∑ x ∈ Finset.univ with (σ.symm x).val ≤ (σ.symm j).val, I.toSchedulingInstance.p x) /
          (m : ℝ)) = I.toSchedulingInstance.optFastSingle (m : ℝ) := by
      rw [← hopt, I.toSchedulingInstance.weightedCompletionTime_eq_sum]
      exact Finset.sum_congr rfl fun j _ => by
        rw [htopo_eq j]; rfl
    rw [hsum_opt]
    exact I.toSchedulingInstance.optFastSingle_le_objective (by exact_mod_cast hm) S
  rw [hLHS]
  dsimp only at hbound
  rw [hrem0] at hbound
  have hbound' :
      ∑ j ∈ (alg4InitState n).U,
        (I.w j : ℝ) * (((alg4VirtLoop I m n (alg4InitState n)).ret.virtComp j : ℝ) -
          ((alg4InitState n).t : ℝ)) ≤
      (∑ j : Fin n,
        (I.w j : ℝ) * maxChainRem I.toSchedulingInstance Finset.univ I.toSchedulingInstance.p j) +
      2 * ∑ j : Fin n, (I.w j : ℝ) *
        ((∑ x ∈ Finset.univ with (σ.symm x).val ≤ (σ.symm j).val, I.toSchedulingInstance.p x) /
          (m : ℝ)) := by
    rw [alg4InitState_U] at hbound ⊢
    exact hbound
  linarith

/-- **Corollary 5.2 (3-approximation ratio)** (`cor:clrv-parallel`, `arXiv:2309.12031`, Section 5,
lines 569–576):
Algorithm 4 produces a feasible preemptive parallel-machine schedule (`alg4Schedule I hm`) whose
total weighted completion time is at most `3` times the optimum, with at most `2 * n²` segments
(`alg4_segments_le`), running in `O(n⁴)` operations (`alg4_time_bound`) with polynomially bounded
encoding length (`alg4_encoding_length_poly`). -/
theorem alg4_three_approx {n : ℕ} (I : IntegralInstance n) [DecidableRel I.prec]
    {m : ℕ} (hm : 0 < m) (S : ParallelMachineSchedule I.toSchedulingInstance m) :
    (alg4Schedule I hm).objective ≤ 3 * S.objective := by
  rw [FeasibleSchedule.objective_eq_sum]
  have hrew : ∑ j : Fin n, I.toSchedulingInstance.w j * (alg4Schedule I hm).completion j =
      ∑ j : Fin n, (I.w j : ℝ) * ((alg4 I m).ret.virtualCompletion j : ℝ) :=
    Finset.sum_congr rfl fun j _ => by
      rw [alg4Schedule_completion I hm j]; rfl
  rw [hrew]
  exact alg4_virtual_three_competitive I hm S

end Alg4Approx

end

end Papers.arxiv_2309_12031
