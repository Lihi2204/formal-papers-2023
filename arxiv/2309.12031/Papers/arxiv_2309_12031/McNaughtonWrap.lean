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

public import Cslib.Algorithms.Lean.TimeM
public import Papers.arxiv_2309_12031.Defs
public import Papers.arxiv_2309_12031.ParametricFlowPrimitives
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Data.Rat.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# McNaughton's Wrap-Around Rule and `{0, 1}` Schedule Realization (Section 5)

Formalization of McNaughton's (1959) wrap-around rule used in the second half of Algorithm 4
(`arXiv:2309.12031`, Section 5, lines 519–538 & 569–576):

* `MachineSegment`: an explicit non-empty processing block `(job, machine, start, stop)` on a
  single machine with rational endpoints.
* `mcnaughtonIntervalAux`, `mcnaughtonInterval`: `O(n)` `TimeM ℕ` wrap-around packing of a single
  virtual phase `[t, t']` onto `m` identical machines.
* `mcnaughtonInterval_spec`: proves every combinatorial invariant of McNaughton's rule:
  - valid time window `t ≤ start < stop ≤ t'` and machine index `machine < m`,
  - pairwise disjointness of segments on the same machine (no machine conflict),
  - pairwise disjointness of segments of the same job (no self-overlap across machines),
  - exact processing volume `∑_{seg.job = k} (seg.stop - seg.start) = Δ k`,
  - segment count `≤ 2 * jobs.length` (hence `≤ 2 * n²` across `n` intervals),
  - common-denominator / magnitude preservation `RatDvdBound` for Lemma A.1.
* `intervalSegmentsToPhases`, `intervalSegmentsToPhases_spec`: compiles any valid McNaughton
  segment list on `[t, t']` into elementary `{0, 1}`-rate `SchedulePhase` blocks whose total
  work for each job `k` equals `(Δ k : ℝ)`.
-/

public section

namespace Papers.arxiv_2309_12031

open Finset Cslib.Algorithms.Lean

section McNaughton

/-- A single contiguous processing segment of a job on one machine during `[start, stop]`. -/
@[ext]
structure MachineSegment (n : ℕ) where
  /-- Job processed in this segment. -/
  job : Fin n
  /-- Zero-based machine index (`0 ≤ machine < m`). -/
  machine : ℕ
  /-- Rational start time of the segment. -/
  start : ℚ
  /-- Rational completion time of the segment (`start < stop`). -/
  stop : ℚ
  deriving DecidableEq

/-- Two half-open rational intervals `[a₁, b₁)` and `[a₂, b₂)` are disjoint
(`b₁ ≤ a₂ ∨ b₂ ≤ a₁`). -/
@[expose] def SegDisjoint {n : ℕ} (s₁ s₂ : MachineSegment n) : Prop :=
  s₁.stop ≤ s₂.start ∨ s₂.stop ≤ s₁.start

/-- McNaughton wrap-around inner loop (`main.tex:523–536`) packing jobs from `jobs` onto machines
starting at machine `i` and clock `u ∈ [t, t')`, returning the list of non-empty machine segments
in `TimeM ℕ`. -/
@[expose] def mcnaughtonIntervalAux {n : ℕ} (t t' : ℚ) (Δ : Fin n → ℚ) :
    List (Fin n) → ℕ → ℚ → TimeM ℕ (List (MachineSegment n))
  | [], _, _ => pure []
  | k :: ks, i, u => do
    TimeM.tick 2
    if Δ k ≤ 0 then
      mcnaughtonIntervalAux t t' Δ ks i u
    else if u + Δ k < t' then
      let rest ← mcnaughtonIntervalAux t t' Δ ks i (u + Δ k)
      pure (⟨k, i, u, u + Δ k⟩ :: rest)
    else if u + Δ k = t' then
      let rest ← mcnaughtonIntervalAux t t' Δ ks (i + 1) t
      pure (⟨k, i, u, t'⟩ :: rest)
    else
      TimeM.tick 2
      let rem := u + Δ k - t'
      let rest ← mcnaughtonIntervalAux t t' Δ ks (i + 1) (t + rem)
      pure (⟨k, i, u, t'⟩ :: ⟨k, i + 1, t, t + rem⟩ :: rest)

/-- McNaughton's wrap-around rule on a single interval `[t, t']` for a job list `jobs`. -/
@[expose] def mcnaughtonInterval {n : ℕ} (t t' : ℚ) (Δ : Fin n → ℚ) (jobs : List (Fin n)) :
    TimeM ℕ (List (MachineSegment n)) :=
  mcnaughtonIntervalAux t t' Δ jobs 0 t

theorem mcnaughtonInterval_eq {n : ℕ} (t t' : ℚ) (Δ : Fin n → ℚ) (jobs : List (Fin n)) :
    mcnaughtonInterval t t' Δ jobs = mcnaughtonIntervalAux t t' Δ jobs 0 t := rfl

theorem mcnaughtonIntervalAux_nil_ret {n : ℕ} (t t' : ℚ) (Δ : Fin n → ℚ) (i : ℕ) (u : ℚ) :
    (mcnaughtonIntervalAux t t' Δ [] i u).ret = [] := by
  simp [mcnaughtonIntervalAux]

theorem mcnaughtonIntervalAux_cons_le_ret {n : ℕ} {t t' : ℚ} {Δ : Fin n → ℚ}
    {k : Fin n} {ks : List (Fin n)} {i : ℕ} {u : ℚ} (h : Δ k ≤ 0) :
    (mcnaughtonIntervalAux t t' Δ (k :: ks) i u).ret =
      (mcnaughtonIntervalAux t t' Δ ks i u).ret := by
  dsimp only [mcnaughtonIntervalAux]
  rw [TimeM.ret_bind, ite_eq_left h]

theorem mcnaughtonIntervalAux_cons_lt_ret {n : ℕ} {t t' : ℚ} {Δ : Fin n → ℚ}
    {k : Fin n} {ks : List (Fin n)} {i : ℕ} {u : ℚ}
    (h1 : ¬ Δ k ≤ 0) (h2 : u + Δ k < t') :
    (mcnaughtonIntervalAux t t' Δ (k :: ks) i u).ret =
      ⟨k, i, u, u + Δ k⟩ :: (mcnaughtonIntervalAux t t' Δ ks i (u + Δ k)).ret := by
  dsimp only [mcnaughtonIntervalAux]
  rw [TimeM.ret_bind, ite_eq_right h1, ite_eq_left h2, TimeM.ret_bind, TimeM.ret_pure]

theorem mcnaughtonIntervalAux_cons_eq_ret {n : ℕ} {t t' : ℚ} {Δ : Fin n → ℚ}
    {k : Fin n} {ks : List (Fin n)} {i : ℕ} {u : ℚ}
    (h1 : ¬ Δ k ≤ 0) (h2 : ¬ u + Δ k < t') (h3 : u + Δ k = t') :
    (mcnaughtonIntervalAux t t' Δ (k :: ks) i u).ret =
      ⟨k, i, u, t'⟩ :: (mcnaughtonIntervalAux t t' Δ ks (i + 1) t).ret := by
  dsimp only [mcnaughtonIntervalAux]
  rw [TimeM.ret_bind, ite_eq_right h1, ite_eq_right h2, ite_eq_left h3, TimeM.ret_bind,
    TimeM.ret_pure]

theorem mcnaughtonIntervalAux_cons_gt_ret {n : ℕ} {t t' : ℚ} {Δ : Fin n → ℚ}
    {k : Fin n} {ks : List (Fin n)} {i : ℕ} {u : ℚ}
    (h1 : ¬ Δ k ≤ 0) (h2 : ¬ u + Δ k < t') (h3 : u + Δ k ≠ t') :
    (mcnaughtonIntervalAux t t' Δ (k :: ks) i u).ret =
      ⟨k, i, u, t'⟩ :: ⟨k, i + 1, t, t + (u + Δ k - t')⟩ ::
        (mcnaughtonIntervalAux t t' Δ ks (i + 1) (t + (u + Δ k - t'))).ret := by
  dsimp only [mcnaughtonIntervalAux]
  rw [TimeM.ret_bind, ite_eq_right h1, ite_eq_right h2, ite_eq_right h3, TimeM.ret_bind,
    TimeM.ret_bind, TimeM.ret_pure]

/-- Linear cursor position `(i : ℚ) * (t' - t) + (u - t)` of machine `i` at time `u ∈ [t, t']`. -/
@[expose] def cursorPos (t t' : ℚ) (i : ℕ) (u : ℚ) : ℚ :=
  (i : ℚ) * (t' - t) + (u - t)

/-- Structural validity bundle for a list of machine segments inside interval `[t, t']` on `m`
machines. -/
structure ValidIntervalSegments {n : ℕ} (t t' : ℚ) (m : ℕ) (Δ : Fin n → ℚ)
    (segs : List (MachineSegment n)) : Prop where
  /-- Every segment lies in `[t, t']`, has positive length, and uses a machine `< m`. -/
  bounds : ∀ s ∈ segs, t ≤ s.start ∧ s.start < s.stop ∧ s.stop ≤ t' ∧ s.machine < m
  /-- Every segment belongs to a job with strictly positive demand `Δ s.job > 0`. -/
  pos_demand : ∀ s ∈ segs, 0 < Δ s.job
  /-- Segments on the same machine occupy pairwise disjoint half-open intervals. -/
  machine_disjoint : segs.Pairwise fun s₁ s₂ => s₁.machine = s₂.machine → SegDisjoint s₁ s₂
  /-- Segments of the same job occupy pairwise disjoint half-open intervals. -/
  job_disjoint : segs.Pairwise fun s₁ s₂ => s₁.job = s₂.job → SegDisjoint s₁ s₂
  /-- Total length of segments for each job `k` equals `max 0 (Δ k)` (`Δ k` when `Δ k ≥ 0`). -/
  work_eq : ∀ k : Fin n,
    (segs.map fun s => if s.job = k then s.stop - s.start else 0).sum = max 0 (Δ k)

theorem mcnaughtonIntervalAux_spec {n : ℕ} {t t' : ℚ} (_htle : t ≤ t') {m : ℕ} {Δ : Fin n → ℚ}
    {jobs : List (Fin n)} (hnd : jobs.Nodup)
    (hΔ_nn : ∀ k ∈ jobs, 0 ≤ Δ k)
    (hΔ_le : ∀ k ∈ jobs, Δ k ≤ t' - t)
    {i : ℕ} {u : ℚ} (hu_ge : t ≤ u) (hu_lt : t < t' → u < t')
    (hu_eq : t = t' → u = t)
    (hsum : cursorPos t t' i u + (jobs.map Δ).sum ≤ (m : ℚ) * (t' - t))
    {D : ℕ} {B : ℚ} (htB : RatDvdBound D B t) (ht'B : RatDvdBound D B t')
    (hΔB : ∀ k ∈ jobs, RatDvdBound D B (Δ k)) (huB : RatDvdBound D B u) :
    let out := mcnaughtonIntervalAux t t' Δ jobs i u
    let segs := out.ret
    segs.length ≤ 2 * jobs.length ∧
    out.time ≤ 4 * jobs.length ∧
    (∀ s ∈ segs, t ≤ s.start ∧ s.start < s.stop ∧ s.stop ≤ t' ∧ s.machine < m ∧
      s.job ∈ jobs ∧ 0 < Δ s.job ∧
      (s.machine > i ∨ (s.machine = i ∧ u ≤ s.start))) ∧
    segs.Pairwise (fun s₁ s₂ => s₁.machine = s₂.machine → SegDisjoint s₁ s₂) ∧
    segs.Pairwise (fun s₁ s₂ => s₁.job = s₂.job → SegDisjoint s₁ s₂) ∧
    (∀ k : Fin n,
      (segs.map fun s => if s.job = k then s.stop - s.start else 0).sum =
        if k ∈ jobs then Δ k else 0) ∧
    (∀ s ∈ segs, RatDvdBound D (4 * B) s.start ∧ RatDvdBound D (4 * B) s.stop) := by
  have hB0 : 0 ≤ B := (abs_nonneg t).trans htB.2
  have h14 : B ≤ 4 * B := by linarith
  have htB4 : RatDvdBound D (4 * B) t := ratDvdBound_mono dvd_rfl h14 htB
  have ht'B4 : RatDvdBound D (4 * B) t' := ratDvdBound_mono dvd_rfl h14 ht'B
  induction jobs generalizing i u with
  | nil =>
    refine ⟨by simp [mcnaughtonIntervalAux], by simp [mcnaughtonIntervalAux],
      fun _ hs => by simp [mcnaughtonIntervalAux] at hs,
      List.Pairwise.nil, List.Pairwise.nil,
      fun _ => by simp [mcnaughtonIntervalAux],
      fun _ hs => by simp [mcnaughtonIntervalAux] at hs⟩
  | cons k ks ih =>
    have hnd_ks : ks.Nodup := (List.nodup_cons.mp hnd).2
    have hk_not_ks : k ∉ ks := (List.nodup_cons.mp hnd).1
    have hΔk_nn : 0 ≤ Δ k := hΔ_nn k List.mem_cons_self
    have hΔk_le : Δ k ≤ t' - t := hΔ_le k List.mem_cons_self
    have hks_nn : ∀ x ∈ ks, 0 ≤ Δ x := fun x hx => hΔ_nn x (List.mem_cons_of_mem k hx)
    have hks_le : ∀ x ∈ ks, Δ x ≤ t' - t := fun x hx => hΔ_le x (List.mem_cons_of_mem k hx)
    have hks_B : ∀ x ∈ ks, RatDvdBound D B (Δ x) := fun x hx => hΔB x (List.mem_cons_of_mem k hx)
    have hks_sum_nn : 0 ≤ (ks.map Δ).sum := List.sum_nonneg fun y hy => by
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy; exact hks_nn x hx
    dsimp only [mcnaughtonIntervalAux]
    simp only [TimeM.time_bind, TimeM.ret_bind, TimeM.time_tick, List.length_cons]
    by_cases h0 : Δ k ≤ 0
    · simp only [h0, ↓reduceIte]
      have hΔk0 : Δ k = 0 := le_antisymm h0 hΔk_nn
      have hsum_ks : cursorPos t t' i u + (ks.map Δ).sum ≤ (m : ℚ) * (t' - t) := by
        simp only [List.map_cons, List.sum_cons, hΔk0, zero_add] at hsum; exact hsum
      have hrec := ih hnd_ks hks_nn hks_le hu_ge hu_lt hu_eq hsum_ks hks_B huB
      refine ⟨by omega, by omega,
        fun s hs => by
          have h1 := hrec.2.2.1 s hs
          exact ⟨h1.1, h1.2.1, h1.2.2.1, h1.2.2.2.1, List.mem_cons_of_mem k h1.2.2.2.2.1,
            h1.2.2.2.2.2.1, h1.2.2.2.2.2.2⟩,
        hrec.2.2.2.1, hrec.2.2.2.2.1, fun x => ?_, hrec.2.2.2.2.2.2⟩
      rw [hrec.2.2.2.2.2.1 x]
      by_cases hxk : x = k
      · subst hxk; simp [hk_not_ks, hΔk0]
      · simp [hxk]
    · simp only [h0, ↓reduceIte]
      have hΔk_pos : 0 < Δ k := lt_of_not_ge h0
      have ht_lt : t < t' := by linarith
      have hu_lt' : u < t' := hu_lt ht_lt
      have hL_pos : 0 < t' - t := by linarith
      have hi_lt_m : i < m := by
        have hpos_lt : (i : ℚ) * (t' - t) < (m : ℚ) * (t' - t) := by
          dsimp only [cursorPos] at hsum
          simp only [List.map_cons, List.sum_cons] at hsum
          linarith
        have h1 : (i : ℚ) < (m : ℚ) := lt_of_mul_lt_mul_right hpos_lt hL_pos.le
        exact_mod_cast h1
      have hBound_in : ∀ x : ℚ, t ≤ x → x ≤ t' → |x| ≤ B := by
        intro x hx1 hx2
        have h1 := htB.2; have h2 := ht'B.2
        rw [abs_le] at h1 h2 ⊢
        exact ⟨by linarith, by linarith⟩
      by_cases hlt1 : u + Δ k < t'
      · simp only [hlt1, ↓reduceIte, TimeM.time_bind, TimeM.ret_bind, TimeM.time_pure,
          TimeM.ret_pure, add_zero, List.length_cons]
        have hu'_B : RatDvdBound D B (u + Δ k) :=
          ⟨(ratDvdBound_add huB (hΔB k List.mem_cons_self)).1,
            hBound_in (u + Δ k) (by linarith) hlt1.le⟩
        have hsum' : cursorPos t t' i (u + Δ k) + (ks.map Δ).sum ≤ (m : ℚ) * (t' - t) := by
          dsimp only [cursorPos] at hsum ⊢
          simp only [List.map_cons, List.sum_cons] at hsum
          linarith
        have hrec := ih hnd_ks hks_nn hks_le (by linarith) (fun _ => hlt1)
          (fun h => absurd h ht_lt.ne) hsum' hks_B hu'_B
        let seg : MachineSegment n := ⟨k, i, u, u + Δ k⟩
        refine ⟨by omega, by omega, ?_, ?_, ?_, ?_, ?_⟩
        · intro s hs
          rcases List.mem_cons.mp hs with rfl | hs'
          · exact ⟨hu_ge, by linarith, hlt1.le, hi_lt_m, List.mem_cons_self, hΔk_pos,
              Or.inr ⟨rfl, le_rfl⟩⟩
          · have h1 := hrec.2.2.1 s hs'
            refine ⟨h1.1, h1.2.1, h1.2.2.1, h1.2.2.2.1, List.mem_cons_of_mem k h1.2.2.2.2.1,
              h1.2.2.2.2.2.1, ?_⟩
            rcases h1.2.2.2.2.2.2 with hgt | ⟨heq, hge⟩
            · exact Or.inl hgt
            · exact Or.inr ⟨heq, by linarith⟩
        · refine List.pairwise_cons.mpr ⟨fun s hs hmeq => ?_, hrec.2.2.2.1⟩
          have h1 := hrec.2.2.1 s hs
          rcases h1.2.2.2.2.2.2 with hgt | ⟨_, hge⟩
          · exact absurd hmeq.symm (Nat.ne_of_gt hgt)
          · exact Or.inl hge
        · refine List.pairwise_cons.mpr ⟨fun s hs hjeq => ?_, hrec.2.2.2.2.1⟩
          have h1 := hrec.2.2.1 s hs
          dsimp only at hjeq
          exact absurd (hjeq ▸ h1.2.2.2.2.1) hk_not_ks
        · intro x
          simp only [List.map_cons, List.sum_cons, hrec.2.2.2.2.2.1 x]
          by_cases hxk : x = k
          · subst hxk; simp [hk_not_ks]
          · simp [hxk, Ne.symm hxk]
        · intro s hs
          rcases List.mem_cons.mp hs with rfl | hs'
          · exact ⟨ratDvdBound_mono dvd_rfl h14 huB, ratDvdBound_mono dvd_rfl h14 hu'_B⟩
          · exact hrec.2.2.2.2.2.2 s hs'
      · simp only [hlt1, ↓reduceIte]
        by_cases heq1 : u + Δ k = t'
        · simp only [heq1, ↓reduceIte, TimeM.time_bind, TimeM.ret_bind, TimeM.time_pure,
            TimeM.ret_pure, add_zero, List.length_cons]
          have hsum' : cursorPos t t' (i + 1) t + (ks.map Δ).sum ≤ (m : ℚ) * (t' - t) := by
            dsimp only [cursorPos] at hsum ⊢
            simp only [List.map_cons, List.sum_cons] at hsum
            push_cast; linarith
          have hrec := ih hnd_ks hks_nn hks_le le_rfl (fun h => h) (fun _ => rfl) hsum' hks_B htB
          refine ⟨by omega, by omega, ?_, ?_, ?_, ?_, ?_⟩
          · intro s hs
            rcases List.mem_cons.mp hs with rfl | hs'
            · exact ⟨hu_ge, by linarith, le_rfl, hi_lt_m, List.mem_cons_self, hΔk_pos,
                Or.inr ⟨rfl, le_rfl⟩⟩
            · have h1 := hrec.2.2.1 s hs'
              refine ⟨h1.1, h1.2.1, h1.2.2.1, h1.2.2.2.1, List.mem_cons_of_mem k h1.2.2.2.2.1,
                h1.2.2.2.2.2.1, ?_⟩
              rcases h1.2.2.2.2.2.2 with hgt | ⟨heq, _⟩
              · exact Or.inl (by omega)
              · exact Or.inl (by omega)
          · refine List.pairwise_cons.mpr ⟨fun s hs hmeq => ?_, hrec.2.2.2.1⟩
            have h1 := hrec.2.2.1 s hs
            dsimp only at hmeq
            rcases h1.2.2.2.2.2.2 with hgt | ⟨heq, _⟩ <;> omega
          · refine List.pairwise_cons.mpr ⟨fun s hs hjeq => ?_, hrec.2.2.2.2.1⟩
            have h1 := hrec.2.2.1 s hs
            dsimp only at hjeq
            exact absurd (hjeq ▸ h1.2.2.2.2.1) hk_not_ks
          · intro x
            simp only [List.map_cons, List.sum_cons, hrec.2.2.2.2.2.1 x]
            by_cases hxk : x = k
            · subst hxk; simp [hk_not_ks]; linarith
            · simp [hxk, Ne.symm hxk]
          · intro s hs
            rcases List.mem_cons.mp hs with rfl | hs'
            · exact ⟨ratDvdBound_mono dvd_rfl h14 huB, ht'B4⟩
            · exact hrec.2.2.2.2.2.2 s hs'
        · -- Wrap-around case: `t' < u + Δ k`, emit `[u, t']` on `i` and `[t, t + rem]` on `i + 1`.
          simp only [heq1, ↓reduceIte, TimeM.time_bind, TimeM.ret_bind, TimeM.time_tick,
            TimeM.time_pure, TimeM.ret_pure, add_zero, List.length_cons]
          have hgt1 : t' < u + Δ k := lt_of_le_of_ne (not_lt.mp hlt1) (Ne.symm heq1)
          set rem := u + Δ k - t'
          have hrem_pos : 0 < rem := by dsimp only [rem]; linarith
          have hrem_le_u : t + rem ≤ u := by dsimp only [rem]; linarith
          have hrem_lt_t' : t + rem < t' := hrem_le_u.trans_lt hu_lt'
          have hi1_lt_m : i + 1 < m := by
            have hpos_lt : ((i + 1 : ℕ) : ℚ) * (t' - t) < (m : ℚ) * (t' - t) := by
              dsimp only [cursorPos] at hsum
              simp only [List.map_cons, List.sum_cons] at hsum
              push_cast; linarith
            have h1 : ((i + 1 : ℕ) : ℚ) < (m : ℚ) := lt_of_mul_lt_mul_right hpos_lt hL_pos.le
            exact_mod_cast h1
          have hsum' : cursorPos t t' (i + 1) (t + rem) + (ks.map Δ).sum ≤ (m : ℚ) * (t' - t) := by
            dsimp only [cursorPos, rem] at hsum ⊢
            simp only [List.map_cons, List.sum_cons] at hsum
            push_cast; linarith
          have hu'_B : RatDvdBound D B (t + rem) := by
            refine ⟨?_, hBound_in (t + rem) (by linarith) hrem_lt_t'.le⟩
            have h1 := ratDvdBound_add htB (ratDvdBound_sub
              (ratDvdBound_add huB (hΔB k List.mem_cons_self)) ht'B)
            exact h1.1
          have hrec := ih hnd_ks hks_nn hks_le (by linarith) (fun _ => hrem_lt_t')
            (fun h => absurd h ht_lt.ne) hsum' hks_B hu'_B
          have hlen_rec := hrec.1
          have htime_rec := hrec.2.1
          refine ⟨by omega, by omega, ?_, ?_, ?_, ?_, ?_⟩
          · intro s hs
            rcases List.mem_cons.mp hs with rfl | hs1
            · exact ⟨hu_ge, hu_lt', le_rfl, hi_lt_m, List.mem_cons_self, hΔk_pos,
                Or.inr ⟨rfl, le_rfl⟩⟩
            · rcases List.mem_cons.mp hs1 with rfl | hs2
              · exact ⟨le_rfl, by linarith, hrem_lt_t'.le, hi1_lt_m, List.mem_cons_self, hΔk_pos,
                  Or.inl (Nat.lt_succ_self i)⟩
              · have h1 := hrec.2.2.1 s hs2
                refine ⟨h1.1, h1.2.1, h1.2.2.1, h1.2.2.2.1, List.mem_cons_of_mem k h1.2.2.2.2.1,
                  h1.2.2.2.2.2.1, ?_⟩
                rcases h1.2.2.2.2.2.2 with hgt | ⟨heq, _⟩ <;> exact Or.inl (by omega)
          · refine List.pairwise_cons.mpr ⟨fun s hs hmeq => ?_,
              List.pairwise_cons.mpr ⟨fun s hs hmeq => ?_, hrec.2.2.2.1⟩⟩
            · rcases List.mem_cons.mp hs with rfl | hs'
              · dsimp only at hmeq; exact absurd hmeq (Nat.ne_of_lt (Nat.lt_succ_self i))
              · have h1 := hrec.2.2.1 s hs'
                dsimp only at hmeq
                rcases h1.2.2.2.2.2.2 with hgt | ⟨heq, _⟩ <;> omega
            · have h1 := hrec.2.2.1 s hs
              dsimp only at hmeq
              rcases h1.2.2.2.2.2.2 with hgt | ⟨_, hge⟩
              · exact absurd hmeq.symm (Nat.ne_of_gt hgt)
              · exact Or.inl hge
          · refine List.pairwise_cons.mpr ⟨fun s hs hjeq => ?_,
              List.pairwise_cons.mpr ⟨fun s hs hjeq => ?_, hrec.2.2.2.2.1⟩⟩
            · rcases List.mem_cons.mp hs with rfl | hs'
              · exact Or.inr hrem_le_u
              · have h1 := hrec.2.2.1 s hs'
                dsimp only at hjeq
                exact absurd (hjeq ▸ h1.2.2.2.2.1) hk_not_ks
            · have h1 := hrec.2.2.1 s hs
              dsimp only at hjeq
              exact absurd (hjeq ▸ h1.2.2.2.2.1) hk_not_ks
          · intro x
            simp only [List.map_cons, List.sum_cons, hrec.2.2.2.2.2.1 x]
            by_cases hxk : x = k
            · subst hxk; simp [hk_not_ks, rem]
            · simp [hxk, Ne.symm hxk]
          · intro s hs
            rcases List.mem_cons.mp hs with rfl | hs1
            · exact ⟨ratDvdBound_mono dvd_rfl h14 huB, ht'B4⟩
            · rcases List.mem_cons.mp hs1 with rfl | hs2
              · exact ⟨htB4, ratDvdBound_mono dvd_rfl h14 hu'_B⟩
              · exact hrec.2.2.2.2.2.2 s hs2

/-- Complete specification of `mcnaughtonInterval` on `[t, t']` (`t ≤ t'`), assuming `jobs`
contains all jobs with positive demand (`∀ k ∉ jobs, Δ k = 0`). -/
theorem mcnaughtonInterval_spec {n : ℕ} {t t' : ℚ} (htle : t ≤ t') {m : ℕ} {Δ : Fin n → ℚ}
    {jobs : List (Fin n)} (hnd : jobs.Nodup)
    (hΔ_nn : ∀ k, 0 ≤ Δ k)
    (hΔ_zero_out : ∀ k, k ∉ jobs → Δ k = 0)
    (hΔ_le : ∀ k ∈ jobs, Δ k ≤ t' - t)
    (hsum : (jobs.map Δ).sum ≤ (m : ℚ) * (t' - t))
    {D : ℕ} {B : ℚ} (htB : RatDvdBound D B t) (ht'B : RatDvdBound D B t')
    (hΔB : ∀ k ∈ jobs, RatDvdBound D B (Δ k)) :
    let out := mcnaughtonInterval t t' Δ jobs
    ValidIntervalSegments t t' m Δ out.ret ∧
    out.ret.length ≤ 2 * jobs.length ∧
    out.time ≤ 4 * jobs.length ∧
    ∀ s ∈ out.ret, RatDvdBound D (4 * B) s.start ∧ RatDvdBound D (4 * B) s.stop := by
  have haux := mcnaughtonIntervalAux_spec (i := 0) (u := t) htle hnd (fun k _ => hΔ_nn k) hΔ_le
    le_rfl (fun h => h) (fun _ => rfl) (by simpa [cursorPos] using hsum) htB ht'B hΔB htB
  refine ⟨⟨fun s hs => ⟨(haux.2.2.1 s hs).1, (haux.2.2.1 s hs).2.1, (haux.2.2.1 s hs).2.2.1,
      (haux.2.2.1 s hs).2.2.2.1⟩,
    fun s hs => (haux.2.2.1 s hs).2.2.2.2.2.1,
    haux.2.2.2.1, haux.2.2.2.2.1,
    fun k => by
      dsimp only [mcnaughtonInterval]
      rw [haux.2.2.2.2.2.1 k, max_eq_right (hΔ_nn k)]
      by_cases hk : k ∈ jobs
      · simp [hk]
      · simp [hk, hΔ_zero_out k hk]⟩,
    haux.1, haux.2.1, haux.2.2.2.2.2.2⟩

/-! ### Compiling valid McNaughton segments into `{0, 1}`-rate `SchedulePhase` blocks -/

/-- Sorted list of distinct rational breakpoints from `{t, t'}` and all segment endpoints. -/
private noncomputable def intervalBreakpoints {n : ℕ} (t t' : ℚ)
    (segs : List (MachineSegment n)) : List ℚ :=
  ({t, t'} ∪ (segs.map (·.start)).toFinset ∪ (segs.map (·.stop)).toFinset).sort (· ≤ ·)

/-- Convert consecutive breakpoints `[b₀, b₁, ..., b_K]` into `{0, 1}`-rate `SchedulePhase` blocks
where job `j` runs at rate `1` on `[b_r, b_{r+1}]` iff some segment of `j` covers `[b_r, b_{r+1}]`.
-/
private noncomputable def breakpointsToPhases {n : ℕ} (segs : List (MachineSegment n)) :
    List ℚ → List (SchedulePhase (Fin n))
  | b₁ :: b₂ :: rest =>
    let phase : SchedulePhase (Fin n) :=
      { startTime := (b₁ : ℝ)
        duration := max 0 ((b₂ : ℝ) - (b₁ : ℝ))
        duration_nonneg := le_max_left 0 _
        rate := fun j =>
          if ∃ s ∈ segs, s.job = j ∧ s.start ≤ b₁ ∧ b₂ ≤ s.stop then 1 else 0 }
    phase :: breakpointsToPhases segs (b₂ :: rest)
  | _ => []

/-- Compile a valid McNaughton segment list on `[t, t']` into elementary `{0, 1}`-rate
`SchedulePhase (Fin n)` blocks. -/
noncomputable def intervalSegmentsToPhases {n : ℕ} (t t' : ℚ)
    (segs : List (MachineSegment n)) : List (SchedulePhase (Fin n)) :=
  breakpointsToPhases segs (intervalBreakpoints t t' segs)

/-- Sum of lengths `(y - x)` over consecutive pairs `(x, y)` in `L` contained in `[a, b]`. -/
private noncomputable def segCoverLen (a b : ℚ) : List ℚ → ℝ
  | x :: y :: rest => (if a ≤ x ∧ y ≤ b then (y : ℝ) - (x : ℝ) else 0) + segCoverLen a b (y :: rest)
  | _ => 0

private theorem segCoverLen_eq_zero_of_le (a b : ℚ) (M : List ℚ) (hpw : M.Pairwise (· < ·))
    (hge : ∀ z ∈ M, b ≤ z) : segCoverLen a b M = 0 := by
  induction M with
  | nil => rfl
  | cons u us ih =>
    cases us with
    | nil => rfl
    | cons v vs =>
      have huv : u < v := (List.pairwise_cons.mp hpw).1 v List.mem_cons_self
      have hbu : b ≤ u := hge u List.mem_cons_self
      have hnot : ¬(a ≤ u ∧ v ≤ b) := fun h => by linarith
      have hrec := ih (List.pairwise_cons.mp hpw).2
        (fun z hz => hge z (List.mem_cons_of_mem u hz))
      simp only [segCoverLen, ite_eq_right hnot, zero_add, hrec]

private theorem segCoverLen_congr_left {a a' b : ℚ} (M : List ℚ) (ha : ∀ z ∈ M, a ≤ z)
    (ha' : ∀ z ∈ M, a' ≤ z) : segCoverLen a b M = segCoverLen a' b M := by
  induction M with
  | nil => rfl
  | cons u us ih =>
    cases us with
    | nil => rfl
    | cons v vs =>
      have hau : a ≤ u := ha u List.mem_cons_self
      have ha'u : a' ≤ u := ha' u List.mem_cons_self
      have hrec := ih (fun z hz => ha z (List.mem_cons_of_mem u hz))
        (fun z hz => ha' z (List.mem_cons_of_mem u hz))
      simp only [segCoverLen, hau, ha'u, true_and, hrec]

private theorem segCoverLen_eq_sub (L : List ℚ) (hpw : L.Pairwise (· < ·)) (a b : ℚ)
    (ha : a ∈ L) (hb : b ∈ L) (hab : a ≤ b) :
    segCoverLen a b L = (b : ℝ) - (a : ℝ) := by
  induction L generalizing a with
  | nil => simp at ha
  | cons x xs ih =>
    cases xs with
    | nil =>
      have hxa : x = a := (List.mem_singleton.mp ha).symm
      have hxb : x = b := (List.mem_singleton.mp hb).symm
      subst hxa; subst hxb; simp [segCoverLen]
    | cons y ys =>
      have hxy : x < y := (List.pairwise_cons.mp hpw).1 y List.mem_cons_self
      have hpw_tail : (y :: ys).Pairwise (· < ·) := (List.pairwise_cons.mp hpw).2
      have htail_gt : ∀ z ∈ y :: ys, x < z := fun z hz => (List.pairwise_cons.mp hpw).1 z hz
      rcases List.mem_cons.mp ha with rfl | ha'
      · rcases List.mem_cons.mp hb with rfl | hb'
        · have hnot : ¬(b ≤ b ∧ y ≤ b) := fun h => by linarith
          have hz := segCoverLen_eq_zero_of_le b b (y :: ys) hpw_tail fun z hz =>
            (htail_gt z hz).le
          simp only [segCoverLen, ite_eq_right hnot, zero_add, hz, sub_self]
        · have hyb : y ≤ b := by
            rcases List.mem_cons.mp hb' with rfl | hb''
            · exact le_rfl
            · exact ((List.pairwise_cons.mp hpw_tail).1 b hb'').le
          have hrec := ih hpw_tail y List.mem_cons_self hb' hyb
          have hge_y : ∀ z ∈ y :: ys, y ≤ z := fun z hz => by
            rcases List.mem_cons.mp hz with rfl | hz'
            · exact le_rfl
            · exact ((List.pairwise_cons.mp hpw_tail).1 z hz').le
          have hagree : segCoverLen a b (y :: ys) = segCoverLen y b (y :: ys) :=
            segCoverLen_congr_left (y :: ys) (fun z hz => (htail_gt z hz).le) hge_y
          have hcond : a ≤ a ∧ y ≤ b := ⟨le_rfl, hyb⟩
          rw [segCoverLen, ite_eq_left hcond, hagree, hrec]
          ring
      · have hxa : x < a := htail_gt a ha'
        have hnot : ¬(a ≤ x ∧ y ≤ b) := fun h => by linarith
        have hb' : b ∈ y :: ys := by
          rcases List.mem_cons.mp hb with rfl | hb'
          · linarith
          · exact hb'
        have hrec := ih hpw_tail a ha' hb' hab
        simp only [segCoverLen, ite_eq_right hnot, zero_add, hrec]

/-- Every elementary `{0, 1}`-rate phase produced by `intervalSegmentsToPhases` is a valid
`m`-machine block inside `[t, t']`, runs only jobs with `Δ k > 0`, and achieves exact total work
`(Δ k : ℝ)` for every job `k`. -/
theorem intervalSegmentsToPhases_spec {n : ℕ} {t t' : ℚ} (htle : t ≤ t') {m : ℕ} {Δ : Fin n → ℚ}
    (hΔ_nn : ∀ k, 0 ≤ Δ k)
    {segs : List (MachineSegment n)} (hvalid : ValidIntervalSegments t t' m Δ segs) :
    let phs := intervalSegmentsToPhases t t' segs
    (∀ ph ∈ phs,
      (t : ℝ) ≤ ph.startTime ∧ ph.startTime + ph.duration ≤ (t' : ℝ) ∧
      (∀ j, 0 ≤ ph.rate j ∧ ph.rate j ≤ 1) ∧
      (∑ j : Fin n, ph.rate j ≤ (m : ℝ)) ∧
      (∀ j, 0 < ph.rate j → 0 < Δ j)) ∧
    ∀ k : Fin n, (phs.map fun ph => ph.rate k * ph.duration).sum = (Δ k : ℝ) := by
  classical
  set Bset : Finset ℚ :=
    {t, t'} ∪ (segs.map (·.start)).toFinset ∪ (segs.map (·.stop)).toFinset
  set B : List ℚ := Bset.sort (· ≤ ·)
  have hB_mem : ∀ x, x ∈ B ↔ x ∈ Bset := fun x => Finset.mem_sort (· ≤ ·)
  have hB_strict : B.Pairwise (· < ·) := by
    have hle : B.Pairwise (· ≤ ·) := Finset.pairwise_sort Bset (· ≤ ·)
    have hnd : B.Pairwise (· ≠ ·) := Finset.sort_nodup Bset (· ≤ ·)
    exact (hle.and hnd).imp fun h => lt_of_le_of_ne h.1 h.2
  have hB_bounds : ∀ x ∈ B, t ≤ x ∧ x ≤ t' := by
    intro x hx
    rw [hB_mem] at hx
    rcases Finset.mem_union.mp hx with h1 | hstop
    · rcases Finset.mem_union.mp h1 with htt' | hstart
      · rcases Finset.mem_insert.mp htt' with rfl | ht'
        · exact ⟨le_rfl, htle⟩
        · rw [Finset.mem_singleton.mp ht']; exact ⟨htle, le_rfl⟩
      · obtain ⟨s, hs, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hstart)
        have hb := hvalid.bounds s hs
        exact ⟨hb.1, hb.2.1.le.trans hb.2.2.1⟩
    · obtain ⟨s, hs, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hstop)
      have hb := hvalid.bounds s hs
      exact ⟨hb.1.trans hb.2.1.le, hb.2.2.1⟩
  have hB_seg_mem : ∀ s ∈ segs, s.start ∈ B ∧ s.stop ∈ B := by
    intro s hs
    refine ⟨(hB_mem _).mpr ?_, (hB_mem _).mpr ?_⟩
    · exact Finset.mem_union_left _ (Finset.mem_union_right _
        (List.mem_toFinset.mpr (List.mem_map.mpr ⟨s, hs, rfl⟩)))
    · exact Finset.mem_union_right _ (List.mem_toFinset.mpr (List.mem_map.mpr ⟨s, hs, rfl⟩))
  -- Helper: check phase validity on every consecutive pair of `B`.
  have hphs_valid : ∀ (L : List ℚ), L.Pairwise (· < ·) → (∀ x ∈ L, t ≤ x ∧ x ≤ t') →
      ∀ ph ∈ breakpointsToPhases segs L,
        (t : ℝ) ≤ ph.startTime ∧ ph.startTime + ph.duration ≤ (t' : ℝ) ∧
        (∀ j, 0 ≤ ph.rate j ∧ ph.rate j ≤ 1) ∧
        (∑ j : Fin n, ph.rate j ≤ (m : ℝ)) ∧
        (∀ j, 0 < ph.rate j → 0 < Δ j) := by
    intro L
    induction L with
    | nil => intro _ _ ph hph; simp [breakpointsToPhases] at hph
    | cons b₁ rest ih =>
      intro hpw hbd ph hph
      cases rest with
      | nil => simp [breakpointsToPhases] at hph
      | cons b₂ ys =>
        have hb12 : b₁ < b₂ := (List.pairwise_cons.mp hpw).1 b₂ List.mem_cons_self
        have hb1_t : t ≤ b₁ := (hbd b₁ List.mem_cons_self).1
        have hb2_t' : b₂ ≤ t' := (hbd b₂ (List.mem_cons_of_mem b₁ List.mem_cons_self)).2
        simp only [breakpointsToPhases, List.mem_cons] at hph
        rcases hph with rfl | hph'
        · have hsub_nn : (0 : ℝ) ≤ (b₂ : ℝ) - (b₁ : ℝ) := by
            have : (b₁ : ℝ) < (b₂ : ℝ) := by exact_mod_cast hb12
            linarith
          have hmax_eq : max 0 ((b₂ : ℝ) - (b₁ : ℝ)) = (b₂ : ℝ) - (b₁ : ℝ) :=
            max_eq_right hsub_nn
          refine ⟨by dsimp only; exact_mod_cast hb1_t,
            by dsimp only; rw [hmax_eq]; have : (b₂ : ℝ) ≤ (t' : ℝ) := by exact_mod_cast hb2_t'
               linarith,
            fun j => by dsimp only; split_ifs <;> norm_num, ?_, ?_⟩
          · -- Machine disjointness gives an injection from active jobs to `Fin m`.
            let act : Finset (Fin n) :=
              Finset.univ.filter fun j => ∃ s ∈ segs, s.job = j ∧ s.start ≤ b₁ ∧ b₂ ≤ s.stop
            have hsum_act : (∑ j : Fin n,
                (if ∃ s ∈ segs, s.job = j ∧ s.start ≤ b₁ ∧ b₂ ≤ s.stop then (1 : ℝ) else 0)) =
                (act.card : ℝ) := by
              have h1 : ∀ j : Fin n,
                  (if ∃ s ∈ segs, s.job = j ∧ s.start ≤ b₁ ∧ b₂ ≤ s.stop then (1 : ℝ) else 0) =
                  if j ∈ act then 1 else 0 := fun j => by
                simp only [act, Finset.mem_filter, Finset.mem_univ, true_and]
              simp_rw [h1]
              rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul, mul_one]
            have hcard_le : act.card ≤ m := by
              let mach : (j : Fin n) → j ∈ act → Fin m := fun j hj =>
                let hex := (Finset.mem_filter.mp hj).2
                ⟨hex.choose.machine, (hvalid.bounds hex.choose hex.choose_spec.1).2.2.2⟩
              have hinj : ∀ (j₁ : Fin n) (h1 : j₁ ∈ act) (j₂ : Fin n) (h2 : j₂ ∈ act),
                  mach j₁ h1 = mach j₂ h2 → j₁ = j₂ := by
                intro j₁ h1 j₂ h2 hmeq
                let s₁ := (Finset.mem_filter.mp h1).2.choose
                have hs₁ : s₁ ∈ segs ∧ s₁.job = j₁ ∧ s₁.start ≤ b₁ ∧ b₂ ≤ s₁.stop :=
                  (Finset.mem_filter.mp h1).2.choose_spec
                let s₂ := (Finset.mem_filter.mp h2).2.choose
                have hs₂ : s₂ ∈ segs ∧ s₂.job = j₂ ∧ s₂.start ≤ b₁ ∧ b₂ ≤ s₂.stop :=
                  (Finset.mem_filter.mp h2).2.choose_spec
                have hme : s₁.machine = s₂.machine := congrArg Fin.val hmeq
                by_cases hseq : s₁ = s₂
                · rw [← hs₁.2.1, hseq, hs₂.2.1]
                · exfalso
                  have hdisj : SegDisjoint s₁ s₂ := by
                    have hpwM := List.pairwise_iff_getElem.mp hvalid.machine_disjoint
                    obtain ⟨i₁, hi₁, hi₁_eq⟩ := List.getElem_of_mem hs₁.1
                    obtain ⟨i₂, hi₂, hi₂_eq⟩ := List.getElem_of_mem hs₂.1
                    rw [← hi₁_eq, ← hi₂_eq] at hme hseq ⊢
                    rcases lt_trichotomy i₁ i₂ with hlt | heq | hgt
                    · exact hpwM i₁ i₂ hi₁ hi₂ hlt hme
                    · subst heq; exact absurd rfl hseq
                    · rcases hpwM i₂ i₁ hi₂ hi₁ hgt hme.symm with h | h
                      · exact Or.inr h
                      · exact Or.inl h
                  rcases hdisj with h | h <;> linarith [hs₁.2.2.1, hs₁.2.2.2, hs₂.2.2.1, hs₂.2.2.2]
              have hattach : act.attach.card ≤ (Finset.univ : Finset (Fin m)).card :=
                Finset.card_le_card_of_injOn (fun x => mach x.1 x.2)
                  (fun _ _ => Finset.mem_univ _)
                  (fun x _ y _ hxy => Subtype.ext (hinj x.1 x.2 y.1 y.2 hxy))
              simpa [Finset.card_attach, Fintype.card_fin] using hattach
            dsimp only
            rw [hsum_act]
            exact_mod_cast hcard_le
          · intro j hj
            dsimp only at hj
            split_ifs at hj with hex
            · obtain ⟨s, hs, rfl, _, _⟩ := hex
              exact hvalid.pos_demand s hs
            · linarith
        · exact ih (List.pairwise_cons.mp hpw).2
            (fun x hx => hbd x (List.mem_cons_of_mem b₁ hx)) ph hph'
  -- Helper: compute total work of job `k` over `breakpointsToPhases segs B`.
  have hwork : ∀ k : Fin n,
      ((breakpointsToPhases segs B).map fun ph => ph.rate k * ph.duration).sum = (Δ k : ℝ) := by
    intro k
    have hstep_ind : ∀ (L : List ℚ), L.Pairwise (· < ·) →
        ((breakpointsToPhases segs L).map fun ph => ph.rate k * ph.duration).sum =
        (segs.map fun s => if s.job = k then segCoverLen s.start s.stop L else 0).sum := by
      intro L
      induction L with
      | nil =>
        intro _
        simp only [breakpointsToPhases, List.map_nil, List.sum_nil]
        symm
        apply List.sum_eq_zero
        intro y hy
        obtain ⟨s, _, rfl⟩ := List.mem_map.mp hy
        split_ifs <;> rfl
      | cons b₁ rest ih =>
        intro hpw
        cases rest with
        | nil =>
          simp only [breakpointsToPhases, List.map_nil, List.sum_nil]
          symm
          apply List.sum_eq_zero
          intro y hy
          obtain ⟨s, _, rfl⟩ := List.mem_map.mp hy
          split_ifs <;> rfl
        | cons b₂ ys =>
          have hb12 : b₁ < b₂ := (List.pairwise_cons.mp hpw).1 b₂ List.mem_cons_self
          have hsub_nn : (0 : ℝ) ≤ (b₂ : ℝ) - (b₁ : ℝ) := by
            have : (b₁ : ℝ) < (b₂ : ℝ) := by exact_mod_cast hb12
            linarith
          have hmax_eq : max 0 ((b₂ : ℝ) - (b₁ : ℝ)) = (b₂ : ℝ) - (b₁ : ℝ) :=
            max_eq_right hsub_nn
          have hrec := ih (List.pairwise_cons.mp hpw).2
          have hrhs_split :
              (segs.map fun s =>
                if s.job = k then
                  (if s.start ≤ b₁ ∧ b₂ ≤ s.stop then (b₂ : ℝ) - (b₁ : ℝ) else 0) +
                    segCoverLen s.start s.stop (b₂ :: ys)
                else 0).sum =
              (segs.map fun s =>
                if s.job = k ∧ s.start ≤ b₁ ∧ b₂ ≤ s.stop then (b₂ : ℝ) - (b₁ : ℝ) else 0).sum +
              (segs.map fun s =>
                if s.job = k then segCoverLen s.start s.stop (b₂ :: ys) else 0).sum := by
            have hgen : ∀ ss : List (MachineSegment n),
                (ss.map fun s =>
                  if s.job = k then
                    (if s.start ≤ b₁ ∧ b₂ ≤ s.stop then (b₂ : ℝ) - (b₁ : ℝ) else 0) +
                      segCoverLen s.start s.stop (b₂ :: ys)
                  else 0).sum =
                (ss.map fun s =>
                  if s.job = k ∧ s.start ≤ b₁ ∧ b₂ ≤ s.stop then (b₂ : ℝ) - (b₁ : ℝ) else 0).sum +
                (ss.map fun s =>
                  if s.job = k then segCoverLen s.start s.stop (b₂ :: ys) else 0).sum := by
              intro ss
              induction ss with
              | nil => simp
              | cons s sr ihs =>
                simp only [List.map_cons, List.sum_cons, ihs]
                by_cases hj : s.job = k
                · by_cases hc : s.start ≤ b₁ ∧ b₂ ≤ s.stop
                  · simp [hj, hc]; ring
                  · simp [hj, hc]; ring
                · simp [hj]
            exact hgen segs
          have hfirst_eq :
              (if ∃ s ∈ segs, s.job = k ∧ s.start ≤ b₁ ∧ b₂ ≤ s.stop then (1 : ℝ) else 0) *
                ((b₂ : ℝ) - (b₁ : ℝ)) =
              (segs.map fun s =>
                if s.job = k ∧ s.start ≤ b₁ ∧ b₂ ≤ s.stop then (b₂ : ℝ) - (b₁ : ℝ) else 0).sum := by
            have haux : ∀ (ss : List (MachineSegment n)),
                ss.Pairwise (fun s₁ s₂ => s₁.job = s₂.job → SegDisjoint s₁ s₂) →
                (if ∃ s ∈ ss, s.job = k ∧ s.start ≤ b₁ ∧ b₂ ≤ s.stop then (1 : ℝ) else 0) *
                  ((b₂ : ℝ) - (b₁ : ℝ)) =
                (ss.map fun s =>
                  if s.job = k ∧ s.start ≤ b₁ ∧ b₂ ≤ s.stop then
                    (b₂ : ℝ) - (b₁ : ℝ) else 0).sum := by
              intro ss
              induction ss with
              | nil => intro _; simp
              | cons s sr ihsr =>
                intro hpwJ
                simp only [List.map_cons, List.sum_cons]
                by_cases hs : s.job = k ∧ s.start ≤ b₁ ∧ b₂ ≤ s.stop
                · have hno_rest : ∀ s' ∈ sr, ¬(s'.job = k ∧ s'.start ≤ b₁ ∧ b₂ ≤ s'.stop) := by
                    intro s' hs' hcov
                    have hdisj := (List.pairwise_cons.mp hpwJ).1 s' hs' (hs.1.trans hcov.1.symm)
                    rcases hdisj with h | h <;> linarith [hs.2.1, hs.2.2, hcov.2.1, hcov.2.2]
                  have hex1 : ∃ s' ∈ s :: sr, s'.job = k ∧ s'.start ≤ b₁ ∧ b₂ ≤ s'.stop :=
                    ⟨s, List.mem_cons_self, hs⟩
                  have hrest0 :
                      (sr.map fun s' =>
                        if s'.job = k ∧ s'.start ≤ b₁ ∧ b₂ ≤ s'.stop then (b₂ : ℝ) - (b₁ : ℝ)
                        else 0).sum = 0 := by
                    apply List.sum_eq_zero
                    intro y hy
                    obtain ⟨s', hs', rfl⟩ := List.mem_map.mp hy
                    rw [ite_eq_right (hno_rest s' hs')]
                  rw [ite_eq_left hex1, ite_eq_left hs, hrest0, one_mul, add_zero]
                · have hiff : (∃ s' ∈ s :: sr, s'.job = k ∧ s'.start ≤ b₁ ∧ b₂ ≤ s'.stop) ↔
                      ∃ s' ∈ sr, s'.job = k ∧ s'.start ≤ b₁ ∧ b₂ ≤ s'.stop := by
                    constructor
                    · rintro ⟨s', hs', hcov⟩
                      rcases List.mem_cons.mp hs' with rfl | hs''
                      · exact absurd hcov hs
                      · exact ⟨s', hs'', hcov⟩
                    · rintro ⟨s', hs', hcov⟩
                      exact ⟨s', List.mem_cons_of_mem s hs', hcov⟩
                  rw [ite_eq_right hs, zero_add, ← ihsr (List.pairwise_cons.mp hpwJ).2]
                  simp only [hiff]
            exact haux segs hvalid.job_disjoint
          simp only [breakpointsToPhases, List.map_cons, List.sum_cons, hmax_eq]
          rw [hrec, hfirst_eq]
          simp only [segCoverLen]
          rw [hrhs_split]
    rw [hstep_ind B hB_strict]
    have hmap_eq :
        (segs.map fun s => if s.job = k then segCoverLen s.start s.stop B else 0) =
        segs.map fun s => if s.job = k then ((s.stop - s.start : ℚ) : ℝ) else 0 := by
      refine List.map_congr_left fun s hs => ?_
      split_ifs
      · have hbm := hB_seg_mem s hs
        have hlt := (hvalid.bounds s hs).2.1
        rw [segCoverLen_eq_sub B hB_strict s.start s.stop hbm.1 hbm.2 hlt.le, Rat.cast_sub]
      · rfl
    rw [hmap_eq]
    have hwork_q := hvalid.work_eq k
    rw [max_eq_right (hΔ_nn k)] at hwork_q
    have hcast :
        (((segs.map fun s => if s.job = k then s.stop - s.start else (0 : ℚ)).sum : ℚ) : ℝ) =
          (Δ k : ℝ) := by
      exact_mod_cast hwork_q
    rw [← hcast, Rat.cast_list_sum, List.map_map]
    congr 1
    refine List.map_congr_left fun s _ => ?_
    dsimp only [Function.comp_apply]
    split_ifs <;> simp
  exact ⟨hphs_valid B hB_strict hB_bounds, hwork⟩

private theorem breakpointsToPhases_contiguous_aux {n : ℕ} (segs : List (MachineSegment n)) :
    ∀ (L : List ℚ) (b₀ b₁ : ℚ), L.Pairwise (· < ·) →
      L.head? = some b₀ → L.getLast? = some b₁ →
      let phs := breakpointsToPhases segs L
      (phs.map SchedulePhase.duration).sum = (b₁ : ℝ) - (b₀ : ℝ) ∧
      ∀ (k : ℕ) (hk : k < phs.length),
        phs[k].startTime = (b₀ : ℝ) + ((phs.take k).map SchedulePhase.duration).sum := by
  intro L
  induction L with
  | nil => intro _ _ _ h; simp at h
  | cons x xs ih =>
    intro b₀ b₁ hpw hhead hlast
    have hxb₀ : x = b₀ := by simpa using hhead
    subst hxb₀
    cases xs with
    | nil =>
      have hxb₁ : x = b₁ := by simpa using hlast
      subst hxb₁
      refine ⟨by simp [breakpointsToPhases], fun k hk => by simp [breakpointsToPhases] at hk⟩
    | cons y ys =>
      have hxy : x < y := (List.pairwise_cons.mp hpw).1 y List.mem_cons_self
      have hsub_nn : (0 : ℝ) ≤ (y : ℝ) - (x : ℝ) := by
        have : (x : ℝ) < (y : ℝ) := by exact_mod_cast hxy
        linarith
      have hmax : max 0 ((y : ℝ) - (x : ℝ)) = (y : ℝ) - (x : ℝ) := max_eq_right hsub_nn
      have hlast' : (y :: ys).getLast? = some b₁ := by
        simpa [List.getLast?_cons_cons] using hlast
      have hrec := ih y b₁ (List.pairwise_cons.mp hpw).2 rfl hlast'
      refine ⟨?_, ?_⟩
      · simp only [breakpointsToPhases, List.map_cons, List.sum_cons, hmax]
        linarith [hrec.1]
      · intro k hk
        cases k with
        | zero => simp [breakpointsToPhases]
        | succ k' =>
          simp only [breakpointsToPhases, List.length_cons] at hk
          simp only [breakpointsToPhases, List.getElem_cons_succ, List.take_succ_cons,
            List.map_cons, List.sum_cons, hmax]
          have h1 := hrec.2 k' (by omega)
          linarith

/-- Contiguity of the elementary `{0, 1}`-rate phases produced by `intervalSegmentsToPhases`:
their durations sum to `(t' : ℝ) - (t : ℝ)` and the `k`-th phase starts at
`(t : ℝ) + ∑_{r < k} duration_r`. -/
theorem intervalSegmentsToPhases_contiguous {n : ℕ} {t t' : ℚ} (htle : t ≤ t') {m : ℕ}
    {Δ : Fin n → ℚ} {segs : List (MachineSegment n)}
    (hvalid : ValidIntervalSegments t t' m Δ segs) :
    let phs := intervalSegmentsToPhases t t' segs
    (phs.map SchedulePhase.duration).sum = (t' : ℝ) - (t : ℝ) ∧
    ∀ (k : ℕ) (hk : k < phs.length),
      phs[k].startTime = (t : ℝ) + ((phs.take k).map SchedulePhase.duration).sum := by
  classical
  set Bset : Finset ℚ :=
    {t, t'} ∪ (segs.map (·.start)).toFinset ∪ (segs.map (·.stop)).toFinset
  set B : List ℚ := Bset.sort (· ≤ ·)
  have hB_mem : ∀ x, x ∈ B ↔ x ∈ Bset := fun x => Finset.mem_sort (· ≤ ·)
  have hB_strict : B.Pairwise (· < ·) := by
    have hle : B.Pairwise (· ≤ ·) := Finset.pairwise_sort Bset (· ≤ ·)
    have hnd : B.Pairwise (· ≠ ·) := Finset.sort_nodup Bset (· ≤ ·)
    exact (hle.and hnd).imp fun h => lt_of_le_of_ne h.1 h.2
  have hB_bounds : ∀ x ∈ B, t ≤ x ∧ x ≤ t' := by
    intro x hx
    rw [hB_mem] at hx
    rcases Finset.mem_union.mp hx with h1 | hstop
    · rcases Finset.mem_union.mp h1 with htt' | hstart
      · rcases Finset.mem_insert.mp htt' with rfl | ht'
        · exact ⟨le_rfl, htle⟩
        · rw [Finset.mem_singleton.mp ht']; exact ⟨htle, le_rfl⟩
      · obtain ⟨s, hs, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hstart)
        have hb := hvalid.bounds s hs
        exact ⟨hb.1, hb.2.1.le.trans hb.2.2.1⟩
    · obtain ⟨s, hs, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hstop)
      have hb := hvalid.bounds s hs
      exact ⟨hb.1.trans hb.2.1.le, hb.2.2.1⟩
  have htB : t ∈ B :=
    (hB_mem t).mpr (Finset.mem_union_left _ (Finset.mem_union_left _ (by simp)))
  have ht'B : t' ∈ B :=
    (hB_mem t').mpr (Finset.mem_union_left _ (Finset.mem_union_left _ (by simp)))
  have hBne : B ≠ [] := fun h => by simp [h] at htB
  have hhead : B.head? = some t := by
    cases hB : B with
    | nil => exact absurd hB hBne
    | cons x xs =>
      simp only [List.head?_cons, Option.some.injEq]
      have hx_ge : t ≤ x := (hB_bounds x (by rw [hB]; exact List.mem_cons_self)).1
      rw [hB] at htB hB_strict
      rcases List.mem_cons.mp htB with h | h
      · exact h.symm
      · have hlt : x < t := (List.pairwise_cons.mp hB_strict).1 t h
        linarith
  have hlast : B.getLast? = some t' := by
    have hlast_mem : B.getLast hBne ∈ B := List.getLast_mem hBne
    rw [List.getLast?_eq_some_getLast hBne, Option.some.injEq]
    have hle_t' : B.getLast hBne ≤ t' := (hB_bounds _ hlast_mem).2
    have hge_t' : t' ≤ B.getLast hBne := by
      have hpw_le : B.Pairwise (· ≤ ·) := hB_strict.imp fun h => h.le
      obtain ⟨i, hi, hit'⟩ := List.getElem_of_mem ht'B
      rw [List.getLast_eq_getElem]
      rcases lt_or_eq_of_le (Nat.le_pred_of_lt hi) with hlt | heq
      · exact hit' ▸ List.pairwise_iff_getElem.mp hpw_le i (B.length - 1) hi (by omega) hlt
      · exact le_of_eq (by rw [← hit']; congr 1)
    exact le_antisymm hle_t' hge_t'
  exact breakpointsToPhases_contiguous_aux segs B t t' hB_strict hhead hlast

end McNaughton

end Papers.arxiv_2309_12031
