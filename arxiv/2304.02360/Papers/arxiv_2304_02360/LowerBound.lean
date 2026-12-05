module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pierre Fraigniaud, Maël Luce, Ioan Todinca,
   "On the Power of Threshold-Based Algorithms for Detecting Cycles in the CONGEST Model",
   arXiv:2304.02360, https://arxiv.org/abs/2304.02360. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2304_02360.LowerBoundCongestion
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.ZMod.Basic
import CslibFrontier.Probability.PMF.Event
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Data.Nat.Prime.Infinite
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Order.Filter.AtTopBot.Archimedean
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Limits of Threshold-Based Algorithms: Lemmas 2–3, Kővári–Sós–Turán, and Theorem 1

This module completes Section 3, Appendix A, and Appendix B of Fraigniaud, Luce, and Todinca
(`arXiv:2304.02360`):
* the generic lower-bound graph family `graphGk k hk N` (`k ≥ 7`, `N ≥ 1`), **Lemma 2**
  (`lem_Cstar_unique`), and **Lemma 3** (`lem_lowsuccessfork7`);
* the affine-plane incidence construction `affineIncidenceGraph d` for every prime `d`, proving
  the **Kővári–Sós–Turán lemma** (`kovari_sos_turan_bipartite`: `d`-regular, bipartite with
  parts of size `d²`, `|E| = d³`, and `C_4`-free) and the `k = 6` lower-bound graph family
  `graphG6 d` (`lem_G6_unique_heavy`, `lem_lowsuccessfork6`);
* the concrete threshold-based **Algorithm 1 (`algoAStar`)** and **Theorem 1**
  (`theo_does_not_extend`) showing that for every `k ≥ 6`, there is an infinite family of
  graphs containing a unique (heavy) `2k`-cycle `C*` on which `algoAStar` fails to detect `C*`
  whenever the threshold schedule satisfies `T(n) = o(n^{1/6} / log n)`.

## Main definitions

* `Papers.arxiv_2304_02360.graphGk`: generic lower-bound graph `G_k(N)` for `k ≥ 7`.
* `Papers.arxiv_2304_02360.affineIncidenceGraph`: `C_4`-free `d`-regular bipartite graph on
  `2 d²` vertices (`d` prime).
* `Papers.arxiv_2304_02360.graphG6`: specific lower-bound graph `G_6(d)` for `k = 6`.
* `Papers.arxiv_2304_02360.algoAStar`: concrete threshold-based CONGEST Algorithm 1.

## Main results

* `Papers.arxiv_2304_02360.lem_Cstar_unique`: **Lemma 2** (`k ≥ 7`, unique heavy `2k`-cycle).
* `Papers.arxiv_2304_02360.lem_lowsuccessfork7`: **Lemma 3** (`k ≥ 7`, `exp(-Θ(n^{1/3}))`
  detection bound for `T ∈ o(n^{1/3} / log n)`).
* `Papers.arxiv_2304_02360.kovari_sos_turan_bipartite`: **Appendix B Kővári–Sós–Turán lemma**.
* `Papers.arxiv_2304_02360.theo_does_not_extend`: **Theorem 1** (impossibility of extending
  threshold-based algorithms to `C_{2k}` for every `k ≥ 6`).
-/

namespace Papers.arxiv_2304_02360

open Cslib.Probability

public section

/-! ### Elementary real-analysis helpers for exponential tail bounds -/

section RealHelpers

private lemma one_sub_pow_ge_one_sub_mul {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (R : ℕ) :
    1 - (R : ℝ) * p ≤ (1 - p) ^ R := by
  induction R with
  | zero => simp
  | succ R ih =>
    have h1p : 0 ≤ 1 - p := by linarith
    have hstep : (1 - (R : ℝ) * p) * (1 - p) ≤ (1 - p) ^ R * (1 - p) :=
      mul_le_mul_of_nonneg_right ih h1p
    have hquad : 1 - ((R + 1 : ℕ) : ℝ) * p ≤ (1 - (R : ℝ) * p) * (1 - p) := by
      push_cast
      have hnn : 0 ≤ (R : ℝ) * (p * p) := by positivity
      linarith
    calc 1 - ((R + 1 : ℕ) : ℝ) * p ≤ (1 - (R : ℝ) * p) * (1 - p) := hquad
      _ ≤ (1 - p) ^ R * (1 - p) := hstep
      _ = (1 - p) ^ (R + 1) := (pow_succ (1 - p) R).symm

private lemma exp_tail_bound {r : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1 / 2)
    {D T n : ℕ} (hD3 : 3 ≤ D) (hDn : D ≤ n)
    (hTlog : (T : ℝ) * Real.log (n : ℝ) ≤ (r / 4) * (D : ℝ))
    (hDlarge : 1 ≤ (r / 4) * (D : ℝ)) :
    2 * ((T + 1 : ℝ) * (D : ℝ) ^ T * (1 - r) ^ D) ≤ Real.exp (-(r / 4) * (D : ℝ)) := by
  have hD_pos : (0 : ℝ) < (D : ℝ) := by positivity
  have hlog3 : (1 : ℝ) ≤ Real.log 3 := by
    have hlt : Real.exp 1 < (3 : ℝ) := lt_trans Real.exp_one_lt_d9 (by norm_num)
    have hle := Real.log_le_log (Real.exp_pos 1) hlt.le
    rwa [Real.log_exp] at hle
  have hlogD : (1 : ℝ) ≤ Real.log (D : ℝ) :=
    hlog3.trans (Real.log_le_log (by norm_num) (by exact_mod_cast hD3))
  have hlogDn : Real.log (D : ℝ) ≤ Real.log (n : ℝ) :=
    Real.log_le_log hD_pos (by exact_mod_cast hDn)
  have h1r : (1 - r) ^ D ≤ Real.exp (-r * (D : ℝ)) := by
    have hstep : 1 - r ≤ Real.exp (-r) := by linarith [Real.add_one_le_exp (-r)]
    calc (1 - r) ^ D ≤ (Real.exp (-r)) ^ D := pow_le_pow_left₀ (by linarith) hstep D
      _ = Real.exp ((D : ℝ) * (-r)) := (Real.exp_nat_mul (-r) D).symm
      _ = Real.exp (-r * (D : ℝ)) := by ring_nf
  have h2T : 2 * ((T + 1 : ℝ)) ≤ Real.exp (1 + (T : ℝ)) := by
    have h2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    have hT : (T : ℝ) + 1 ≤ Real.exp (T : ℝ) := Real.add_one_le_exp (T : ℝ)
    calc 2 * ((T + 1 : ℝ)) ≤ Real.exp 1 * Real.exp (T : ℝ) :=
          mul_le_mul h2 hT (by positivity) (by positivity)
      _ = Real.exp (1 + (T : ℝ)) := (Real.exp_add 1 (T : ℝ)).symm
  have hDT : (D : ℝ) ^ T = Real.exp ((T : ℝ) * Real.log (D : ℝ)) := by
    rw [Real.exp_nat_mul, Real.exp_log hD_pos]
  have hT_le_Tlog : (T : ℝ) ≤ (T : ℝ) * Real.log (n : ℝ) := by
    have : (T : ℝ) * 1 ≤ (T : ℝ) * Real.log (n : ℝ) :=
      mul_le_mul_of_nonneg_left (hlogD.trans hlogDn) (Nat.cast_nonneg T)
    simpa using this
  have hTlogD : (T : ℝ) * Real.log (D : ℝ) ≤ (T : ℝ) * Real.log (n : ℝ) :=
    mul_le_mul_of_nonneg_left hlogDn (Nat.cast_nonneg T)
  have hexp_arg : 1 + (T : ℝ) + (T : ℝ) * Real.log (D : ℝ) + (-r * (D : ℝ)) ≤
      -(r / 4) * (D : ℝ) := by linarith
  calc 2 * ((T + 1 : ℝ) * (D : ℝ) ^ T * (1 - r) ^ D)
      = (2 * (T + 1 : ℝ)) * (D : ℝ) ^ T * (1 - r) ^ D := by ring
    _ ≤ Real.exp (1 + (T : ℝ)) * Real.exp ((T : ℝ) * Real.log (D : ℝ)) *
          Real.exp (-r * (D : ℝ)) := by
        rw [hDT]
        refine mul_le_mul (mul_le_mul h2T le_rfl (by positivity) (by positivity)) h1r
          (pow_nonneg (by linarith) D) (by positivity)
    _ = Real.exp (1 + (T : ℝ) + (T : ℝ) * Real.log (D : ℝ) + (-r * (D : ℝ))) := by
        rw [← Real.exp_add, ← Real.exp_add]
    _ ≤ Real.exp (-(r / 4) * (D : ℝ)) := Real.exp_le_exp.mpr hexp_arg

private lemma rpow_inv_lt_of_lt_pow {n k M : ℕ} (hk : 1 ≤ k) (h : n < M ^ k) :
    (n : ℝ) ^ (1 / (k : ℝ)) < (M : ℝ) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hM_pos : (0 : ℝ) < (M : ℝ) := by
    have : 0 < M ^ k := Nat.lt_of_le_of_lt (Nat.zero_le n) h
    have hM0 : 0 < M := by
      by_contra h0; push Not at h0
      have hM : M = 0 := by omega
      rw [hM, zero_pow (by omega)] at this; omega
    exact_mod_cast hM0
  have hreal : (n : ℝ) < (M : ℝ) ^ (k : ℝ) := by
    rw [Real.rpow_natCast]
    exact_mod_cast h
  have hlt := Real.rpow_lt_rpow (Nat.cast_nonneg n) hreal (one_div_pos.mpr hk_pos)
  rw [← Real.rpow_mul hM_pos.le, mul_one_div_cancel hk_pos.ne', Real.rpow_one] at hlt
  exact hlt

end RealHelpers

/-! ### Section 3 & Appendix A: The generic graph family `G_k(N)` (`k ≥ 7`) -/

section GenericGk

/-- Vertex type of the generic lower-bound graph `G_k(N)` (`k ≥ 7`, Section 3). -/
abbrev GraphGkV (k N : ℕ) : Type := LowerV k (Fin N) (fun _ _ ↦ True) N

/-- The generic lower-bound graph `G_k(N)` for `k ≥ 7` and `N : ℕ` (Section 3, Fig. 1). -/
abbrev graphGk (k : ℕ) (hk : 7 ≤ k) (N : ℕ) : SimpleGraph (GraphGkV k N) :=
  baseLowerGraph k (by omega) (Fin N) (fun _ _ ↦ True) N

/-- The unique planted `2k`-cycle `C* = (u_0, …, u_{2k - 1})` in `G_k(N)`. -/
abbrev graphGkCycle (k : ℕ) (hk : 7 ≤ k) (N : ℕ) :
    SimpleGraph.Copy (SimpleGraph.cycleGraph (2 * k)) (graphGk k hk N) :=
  baseLowerCycle k (by omega) (Fin N) (fun _ _ ↦ True) N

lemma card_graphGkV (k N : ℕ) :
    Fintype.card (GraphGkV k N) = 2 * k + 2 * N + N * N * (k - 4 + 2 * N) := by
  have hcard := card_lowerV k (Fin N) (fun _ _ ↦ True) N
  have hE : Fintype.card {pq : Fin N × Fin N // True} = N * N := by
    rw [Fintype.card_congr (Equiv.subtypeUnivEquiv fun _ ↦ trivial)]
    simp [Fintype.card_fin]
  simpa [GraphGkV, hE, Fintype.card_fin] using hcard

private lemma card_graphGkV_lt_pow {k N : ℕ} (hk : 7 ≤ k) (hN : 1 ≤ N) :
    Fintype.card (GraphGkV k N) < (N + 2) ^ k := by
  rw [card_graphGkV]
  suffices ∀ m : ℕ, 7 ≤ m → 2 * m + 2 * N + N * N * (m - 4 + 2 * N) < (N + 2) ^ m from this k hk
  intro m hm
  induction m, hm using Nat.le_induction with
  | base =>
    have hpow : (N + 2) ^ 7 =
        N ^ 7 + 14 * N ^ 6 + 84 * N ^ 5 + 280 * N ^ 4 + 560 * N ^ 3 +
          672 * N ^ 2 + 448 * N + 128 := by ring
    have hN2 : N * N = N ^ 2 := by ring
    have hN3 : N * N * N = N ^ 3 := by ring
    nlinarith [sq_nonneg N, pow_nonneg (Nat.zero_le N) 3, pow_nonneg (Nat.zero_le N) 4,
      pow_nonneg (Nat.zero_le N) 5, pow_nonneg (Nat.zero_le N) 6, pow_nonneg (Nat.zero_le N) 7]
  | succ m hm ih =>
    have hstep :
        2 * (m + 1) + 2 * N + N * N * (m + 1 - 4 + 2 * N) =
          (2 * m + 2 * N + N * N * (m - 4 + 2 * N)) + (2 + N * N) := by
      have : m + 1 - 4 = (m - 4) + 1 := by omega
      rw [this]; ring
    have hadd_le : 2 + N * N ≤ 2 * m + 2 * N + N * N * (m - 4 + 2 * N) := by
      have h1 : 2 ≤ 2 * m := by omega
      have h2 : N * N ≤ N * N * (m - 4 + 2 * N) :=
        Nat.le_mul_of_pos_right _ (by omega)
      omega
    have hpow_succ : (N + 2) ^ (m + 1) = (N + 2) ^ m * (N + 2) := pow_succ (N + 2) m
    have hmul3 : 3 * (N + 2) ^ m ≤ (N + 2) ^ m * (N + 2) := by
      rw [mul_comm]; exact Nat.mul_le_mul_left _ (by omega)
    omega

lemma card_graphGkV_bounds {k N : ℕ} (hk : 7 ≤ k) (hN : k ≤ N) :
    2 * N ^ 3 ≤ Fintype.card (GraphGkV k N) ∧ Fintype.card (GraphGkV k N) ≤ 4 * N ^ 3 := by
  rw [card_graphGkV]
  have h1 : 2 * N ^ 3 = N * N * (2 * N) := by ring
  have h2 : N * N * (k - 4) ≤ N ^ 3 := by
    calc N * N * (k - 4) ≤ N * N * N := Nat.mul_le_mul_left _ (by omega)
      _ = N ^ 3 := by ring
  have h3 : 2 * k + 2 * N ≤ N ^ 3 := by
    have h4N : 4 * N ≤ N ^ 3 := by
      have : 4 ≤ N * N := by nlinarith
      calc 4 * N ≤ (N * N) * N := Nat.mul_le_mul_right N this
        _ = N ^ 3 := by ring
    omega
  constructor
  · rw [mul_add]; omega
  · rw [mul_add]; omega

/-- **Lemma 2 (`lem:C*unique`, `main.tex:272`, Appendix A)**:
For every `k ≥ 7` and `N ≥ 1`, `C* = graphGkCycle k hk N` is the unique `2k`-cycle in `G_k(N)`,
is a heavy cycle (under degree threshold `n^{1/k}`), and `G_k(N)` contains no light `2k`-cycle. -/
theorem lem_Cstar_unique {k N : ℕ} (hk : 7 ≤ k) (hN : 1 ≤ N)
    [DecidableRel (graphGk k hk N).Adj] :
    (∀ f : SimpleGraph.Copy (SimpleGraph.cycleGraph (2 * k)) (graphGk k hk N),
      Set.range f = Set.range (graphGkCycle k hk N)) ∧
    IsHeavyCycle (graphGk k hk N) ((Fintype.card (GraphGkV k N) : ℝ) ^ (1 / (k : ℝ)))
      (graphGkCycle k hk N) ∧
    (∀ f : SimpleGraph.Copy (SimpleGraph.cycleGraph (2 * k)) (graphGk k hk N),
      ¬ IsLightCycle (graphGk k hk N) ((Fintype.card (GraphGkV k N) : ℝ) ^ (1 / (k : ℝ))) f) := by
  have huniq : ∀ f : SimpleGraph.Copy (SimpleGraph.cycleGraph (2 * k)) (graphGk k hk N),
      Set.range f = Set.range (graphGkCycle k hk N) := fun f ↦
    baseLowerGraph_unique_cycle (k := k) (hk := by omega) (fun h6 ↦ by omega) f
  have hthresh : (Fintype.card (GraphGkV k N) : ℝ) ^ (1 / (k : ℝ)) < (N + 2 : ℝ) := by
    have hlt := rpow_inv_lt_of_lt_pow (by omega : 1 ≤ k) (card_graphGkV_lt_pow hk hN)
    simpa [Nat.cast_add, Nat.cast_ofNat] using hlt
  have hu0_heavy : IsHeavy (graphGk k hk N) ((Fintype.card (GraphGkV k N) : ℝ) ^ (1 / (k : ℝ)))
      (.u ⟨0, by omega⟩) := by
    rw [isHeavy_iff, baseLowerGraph_deg_u0, Fintype.card_fin]
    simpa [Nat.cast_add, Nat.cast_ofNat] using hthresh
  have hheavy : IsHeavyCycle (graphGk k hk N)
      ((Fintype.card (GraphGkV k N) : ℝ) ^ (1 / (k : ℝ))) (graphGkCycle k hk N) := by
    rw [isHeavyCycle_iff]
    refine ⟨⟨0, by omega⟩, ?_⟩
    simpa [baseLowerCycle_apply] using hu0_heavy
  refine ⟨huniq, hheavy, fun f hf ↦ ?_⟩
  have hu0_range : LowerV.u ⟨0, by omega⟩ ∈ Set.range f := by
    rw [huniq f]
    exact ⟨⟨0, by omega⟩, baseLowerCycle_apply ⟨0, by omega⟩⟩
  obtain ⟨j, hj⟩ := hu0_range
  have hlight := (isLightCycle_iff).mp hf j
  rw [hj] at hlight
  rw [isLight_iff] at hlight
  rw [isHeavy_iff] at hu0_heavy
  linarith

/-- **Lemma 3 (`lem:lowsuccessfork7`, `main.tex:278`)**:
In `G_k(N)` (`k ≥ 7`):
1. (Exact congestion tail bound) For every `N ≥ 1`, every threshold schedule `T : ℕ → ℕ`, and
   every `p, q : Fin N`, the probability under uniform `2k`-coloring that `color-BFS` launched
   from the heavy neighbors of `s^p ∈ S` (or symmetrically `w_{k-4}^q ∈ W`) detects a `2k`-cycle
   is at most `2 * (T (k - 3) + 1) * N ^ (T (k - 3)) * (1 - (2k)^{-(k - 3)}) ^ N`.
2. (Asymptotic `exp(-Θ(n^{1/3}))` law) For every `T : ℕ → ℕ` with `T(n) ∈ o(n^{1/3} / log n)`,
   there exist constants `c₁, c₂ > 0` and `N₀` such that for all `N ≥ N₀`, letting
   `n = |V(G_k(N))|` and `X` be the Binomial`(N, (2k)^{-(k - 3)})` path-hit count from `s^p`:
   `exp(-c₂ * n^{1/3}) ≤ Pr[X ≤ T(n)] ≤ exp(-c₁ * n^{1/3})`, and the detection probability from
   both `s^p ∈ S` and `w_{k-4}^q ∈ W` with threshold `T(n)` is at most `exp(-c₁ * n^{1/3})`. -/
theorem lem_lowsuccessfork7 {k : ℕ} (hk : 7 ≤ k) [NeZero (2 * k)] :
    (∀ (N : ℕ) (_hN : 1 ≤ N) [DecidableRel (graphGk k hk N).Adj] (T : ℕ → ℕ)
      (p q : Fin N),
      let thresh : ℝ := (Fintype.card (GraphGkV k N) : ℝ) ^ (1 / (k : ℝ))
      let bound : ℝ :=
        2 * ((T (k - 3) + 1 : ℝ) * (N : ℝ) ^ (T (k - 3)) *
          (1 - ((2 * k : ℝ)⁻¹) ^ (k - 3)) ^ N)
      ((PMF.uniformOfFintype (GraphGkV k N → Fin (2 * k))).toOuterMeasure
          {col | colorBFSDetects (graphGk k hk N) k
            (heavyNeighbors (graphGk k hk N) thresh (.s p)) (liftColor col) T}).toReal ≤ bound ∧
      ((PMF.uniformOfFintype (GraphGkV k N → Fin (2 * k))).toOuterMeasure
          {col | colorBFSDetects (graphGk k hk N) k
            (heavyNeighbors (graphGk k hk N) thresh (.wLast q)) (liftColor col) T}).toReal ≤
        bound) ∧
    (∀ T : ℕ → ℕ,
      Filter.Tendsto (fun n : ℕ ↦ (T n : ℝ) * Real.log (n : ℝ) / (n : ℝ) ^ (1 / 3 : ℝ))
        Filter.atTop (nhds 0) →
      ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧ ∃ N₀ : ℕ, ∀ (N : ℕ), N₀ ≤ N →
        ∀ [DecidableRel (graphGk k hk N).Adj] (p q : Fin N),
          let n := Fintype.card (GraphGkV k N)
          let thresh : ℝ := (n : ℝ) ^ (1 / (k : ℝ))
          let P : Fin N → Finset (GraphGkV k N) := fun a ↦
            insert (.wLast a)
              (Finset.univ.image fun j : Fin (k - 4) ↦ LowerV.wMid ⟨(p, a), trivial⟩ j)
          let target : GraphGkV k N → Fin (2 * k) := fun v ↦
            match v with
            | .wMid _ j => ⟨j.val, by omega⟩
            | .wLast _ => ⟨k - 4, by omega⟩
            | _ => ⟨0, by omega⟩
          Real.exp (-c₂ * (n : ℝ) ^ (1 / 3 : ℝ)) ≤
            ((PMF.uniformOfFintype (GraphGkV k N → Fin (2 * k))).toOuterMeasure
              {col | hitCount P target col ≤ T n}).toReal ∧
          ((PMF.uniformOfFintype (GraphGkV k N → Fin (2 * k))).toOuterMeasure
            {col | hitCount P target col ≤ T n}).toReal ≤
            Real.exp (-c₁ * (n : ℝ) ^ (1 / 3 : ℝ)) ∧
          ((PMF.uniformOfFintype (GraphGkV k N → Fin (2 * k))).toOuterMeasure
            {col | colorBFSDetects (graphGk k hk N) k
              (heavyNeighbors (graphGk k hk N) thresh (.s p))
              (liftColor col) (fun _ ↦ T n)}).toReal ≤
            Real.exp (-c₁ * (n : ℝ) ^ (1 / 3 : ℝ)) ∧
          ((PMF.uniformOfFintype (GraphGkV k N → Fin (2 * k))).toOuterMeasure
            {col | colorBFSDetects (graphGk k hk N) k
              (heavyNeighbors (graphGk k hk N) thresh (.wLast q))
              (liftColor col) (fun _ ↦ T n)}).toReal ≤
            Real.exp (-c₁ * (n : ℝ) ^ (1 / 3 : ℝ))) := by
  have hpart1 :
      ∀ (N : ℕ) (_hN : 1 ≤ N) [DecidableRel (graphGk k hk N).Adj] (T : ℕ → ℕ) (p q : Fin N),
        let thresh : ℝ := (Fintype.card (GraphGkV k N) : ℝ) ^ (1 / (k : ℝ))
        let bound : ℝ :=
          2 * ((T (k - 3) + 1 : ℝ) * (N : ℝ) ^ (T (k - 3)) *
            (1 - ((2 * k : ℝ)⁻¹) ^ (k - 3)) ^ N)
        ((PMF.uniformOfFintype (GraphGkV k N → Fin (2 * k))).toOuterMeasure
            {col | colorBFSDetects (graphGk k hk N) k
              (heavyNeighbors (graphGk k hk N) thresh (.s p)) (liftColor col) T}).toReal ≤ bound ∧
        ((PMF.uniformOfFintype (GraphGkV k N → Fin (2 * k))).toOuterMeasure
            {col | colorBFSDetects (graphGk k hk N) k
              (heavyNeighbors (graphGk k hk N) thresh (.wLast q)) (liftColor col) T}).toReal ≤
          bound := by
    intro N hN _ T p q
    have hthresh : (Fintype.card (GraphGkV k N) : ℝ) ^ (1 / (k : ℝ)) < (N + 2 : ℝ) := by
      have hlt := rpow_inv_lt_of_lt_pow (by omega : 1 ≤ k) (card_graphGkV_lt_pow hk hN)
      simpa [Nat.cast_add, Nat.cast_ofNat] using hlt
    have hdeg : (Finset.univ.filter fun _ : Fin N ↦ True).card = N := by simp
    refine ⟨?_, ?_⟩
    · exact baseLowerGraph_detect_prob_le_s (k := k)
        (fun h6 ↦ by omega) hN hdeg hthresh T
    · exact baseLowerGraph_detect_prob_le_wLast (k := k)
        (Equiv.refl (Fin N)) (fun _ ↦ rfl) (fun _ _ ↦ Iff.rfl) (fun h6 ↦ by omega)
        hN hdeg hthresh T
  refine ⟨hpart1, ?_⟩
  intro T hT
  let r : ℝ := ((2 * k : ℝ)⁻¹) ^ (k - 3)
  have hr_pos : 0 < r := by positivity
  have hr_le_half : r ≤ 1 / 2 := by
    have hinv : (2 * k : ℝ)⁻¹ ≤ 1 / 2 := by
      rw [inv_eq_one_div]
      have hkR : (7 : ℝ) ≤ k := by exact_mod_cast hk
      exact one_div_le_one_div_of_le (by norm_num) (by linarith)
    calc r = ((2 * k : ℝ)⁻¹) ^ (k - 3) := rfl
      _ ≤ (1 / 2 : ℝ) ^ (k - 3) := pow_le_pow_left₀ (by positivity) hinv _
      _ ≤ (1 / 2 : ℝ) ^ 1 := pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
      _ = 1 / 2 := pow_one _
  let c₁ : ℝ := r / 8
  let c₂ : ℝ := -Real.log (1 - r)
  have hc1_pos : 0 < c₁ := by positivity
  have hc2_pos : 0 < c₂ := by
    dsimp only [c₂]
    have h1r_pos : 0 < 1 - r := by linarith
    have h1r_lt : 1 - r < 1 := by linarith
    have hlog_neg : Real.log (1 - r) < 0 := Real.log_neg h1r_pos h1r_lt
    linarith
  have hev : ∀ᶠ n : ℕ in Filter.atTop,
      (T n : ℝ) * Real.log (n : ℝ) / (n : ℝ) ^ (1 / 3 : ℝ) < r / 8 := by
    have hnhds : Set.Iio (r / 8) ∈ nhds (0 : ℝ) := Iio_mem_nhds (by positivity)
    exact hT.eventually hnhds
  obtain ⟨M₁, hM₁⟩ := Filter.eventually_atTop.mp hev
  obtain ⟨M₂, hM₂⟩ := exists_nat_gt (4 / r)
  let N₀ : ℕ := max (max k 3) (max M₁ M₂)
  refine ⟨c₁, c₂, hc1_pos, hc2_pos, N₀, fun N hN _ p q ↦ ?_⟩
  have hNk : k ≤ N := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hN
  have hN3 : 3 ≤ N := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hN
  have hNM1 : M₁ ≤ N := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hN
  have hNM2 : M₂ ≤ N := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hN
  obtain ⟨hn_lo, hn_hi⟩ := card_graphGkV_bounds hk hNk
  set n := Fintype.card (GraphGkV k N)
  have hNn : N ≤ n := by
    have : N ≤ N ^ 3 := le_self_pow₀ (by omega) (by omega)
    omega
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hncbrt_le : (n : ℝ) ^ (1 / 3 : ℝ) ≤ 2 * (N : ℝ) := by
    have h1 : (n : ℝ) ≤ ((2 * (N : ℝ)) ^ (3 : ℕ)) := by
      have : n ≤ 8 * N ^ 3 := by omega
      have hcast : (n : ℝ) ≤ (8 * N ^ 3 : ℝ) := by exact_mod_cast this
      linarith [show (2 * (N : ℝ)) ^ (3 : ℕ) = 8 * (N : ℝ) ^ 3 by ring]
    rw [← Real.rpow_natCast] at h1
    have hle := Real.rpow_le_rpow (Nat.cast_nonneg n) h1 (by norm_num : (0 : ℝ) ≤ 1 / 3)
    rw [← Real.rpow_mul (by positivity)] at hle
    norm_num at hle
    exact hle
  have hN_le_ncbrt : (N : ℝ) ≤ (n : ℝ) ^ (1 / 3 : ℝ) := by
    have h1 : (N : ℝ) ^ (3 : ℕ) ≤ (n : ℝ) := by exact_mod_cast (by omega : N ^ 3 ≤ n)
    rw [← Real.rpow_natCast] at h1
    have hle := Real.rpow_le_rpow (by positivity) h1 (by norm_num : (0 : ℝ) ≤ 1 / 3)
    rw [← Real.rpow_mul (by positivity)] at hle
    norm_num at hle
    exact hle
  have hTlog : (T n : ℝ) * Real.log (n : ℝ) ≤ (r / 4) * (N : ℝ) := by
    have hlt := hM₁ n (hNM1.trans hNn)
    have hpos3 : (0 : ℝ) < (n : ℝ) ^ (1 / 3 : ℝ) := Real.rpow_pos_of_pos hn_pos _
    have h1 : (T n : ℝ) * Real.log (n : ℝ) < (r / 8) * (n : ℝ) ^ (1 / 3 : ℝ) :=
      (div_lt_iff₀ hpos3).mp hlt
    have h2 : (r / 8) * (n : ℝ) ^ (1 / 3 : ℝ) ≤ (r / 8) * (2 * (N : ℝ)) :=
      mul_le_mul_of_nonneg_left hncbrt_le (by positivity)
    linarith
  have hDlarge : 1 ≤ (r / 4) * (N : ℝ) := by
    have hlt : 4 / r < (N : ℝ) := hM₂.trans_le (by exact_mod_cast hNM2)
    have hmul := mul_lt_mul_of_pos_left hlt (by positivity : (0 : ℝ) < r / 4)
    have hsimp : r / 4 * (4 / r) = 1 := by field_simp
    linarith
  have hexp_le :
      2 * ((T n + 1 : ℝ) * (N : ℝ) ^ (T n) * (1 - r) ^ N) ≤
        Real.exp (-c₁ * (n : ℝ) ^ (1 / 3 : ℝ)) := by
    have h1 := exp_tail_bound hr_pos hr_le_half hN3 hNn hTlog hDlarge
    have h2 : -(r / 4) * (N : ℝ) ≤ -c₁ * (n : ℝ) ^ (1 / 3 : ℝ) := by
      have hm := mul_le_mul_of_nonneg_left hncbrt_le (by positivity : (0 : ℝ) ≤ r / 8)
      dsimp only [c₁]; linarith
    exact h1.trans (Real.exp_le_exp.mpr h2)
  let P : Fin N → Finset (GraphGkV k N) := fun a ↦
    insert (.wLast a) (Finset.univ.image fun j : Fin (k - 4) ↦ LowerV.wMid ⟨(p, a), trivial⟩ j)
  let target : GraphGkV k N → Fin (2 * k) := fun v ↦
    match v with
    | .wMid _ j => ⟨j.val, by omega⟩
    | .wLast _ => ⟨k - 4, by omega⟩
    | _ => ⟨0, by omega⟩
  have hP_disj : Pairwise fun a b ↦ Disjoint (P a) (P b) := by
    intro a b hab
    rw [Finset.disjoint_left]
    intro x hxa hxb
    simp only [P, Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and] at hxa hxb
    rcases hxa with rfl | ⟨j₁, rfl⟩ <;> rcases hxb with h | ⟨j₂, h⟩
    · injection h with h'; exact hab h'
    · cases h
    · cases h
    · injection h with he _
      have := congrArg (fun e : {pq : Fin N × Fin N // True} ↦ e.1.2) he
      exact hab this.symm
  have hP_card : ∀ a : Fin N, (P a).card = k - 3 := fun a ↦ by
    dsimp only [P]
    rw [Finset.card_insert_of_notMem (by simp),
      Finset.card_image_of_injective _ (fun _ _ h ↦ by injection h),
      Finset.card_univ, Fintype.card_fin]
    omega
  have hzero_le :
      ((PMF.uniformOfFintype (GraphGkV k N → Fin (2 * k))).toOuterMeasure
        {col | hitCount P target col = 0}).toReal ≤
      ((PMF.uniformOfFintype (GraphGkV k N → Fin (2 * k))).toOuterMeasure
        {col | hitCount P target col ≤ T n}).toReal := by
    simp only [PMF.toOuterMeasure_apply_toReal]
    refine Finset.sum_le_sum fun col _ ↦ ?_
    simp only [Set.mem_ofPred_eq]
    by_cases h0 : hitCount P target col = 0
    · simp only [h0, Nat.zero_le, ↓reduceIte, le_rfl]
    · simp only [h0, ↓reduceIte]
      split_ifs
      · exact ENNReal.toReal_nonneg
      · exact le_rfl
  have hlo : Real.exp (-c₂ * (n : ℝ) ^ (1 / 3 : ℝ)) ≤
      ((PMF.uniformOfFintype (GraphGkV k N → Fin (2 * k))).toOuterMeasure
        {col | hitCount P target col ≤ T n}).toReal := by
    have h0eq := uniform_binomial_zero_eq (V := GraphGkV k N) (q := 2 * k) (D := N) (L := k - 3)
      (by omega) P hP_disj hP_card target
    have hcast : ((2 * k : ℕ) : ℝ) = (2 * k : ℝ) := by push_cast; rfl
    rw [hcast] at h0eq
    have hexp_eq : (1 - r) ^ N = Real.exp (-c₂ * (N : ℝ)) := by
      have h1r_pos : 0 < 1 - r := by linarith
      dsimp only [c₂]
      rw [neg_neg, mul_comm, Real.exp_nat_mul, Real.exp_log h1r_pos]
    have hmon : Real.exp (-c₂ * (n : ℝ) ^ (1 / 3 : ℝ)) ≤ Real.exp (-c₂ * (N : ℝ)) := by
      refine Real.exp_le_exp.mpr ?_
      have := mul_le_mul_of_nonneg_left hN_le_ncbrt hc2_pos.le
      linarith
    calc Real.exp (-c₂ * (n : ℝ) ^ (1 / 3 : ℝ)) ≤ (1 - r) ^ N := by rwa [hexp_eq]
      _ = ((PMF.uniformOfFintype (GraphGkV k N → Fin (2 * k))).toOuterMeasure
            {col | hitCount P target col = 0}).toReal := h0eq.symm
      _ ≤ _ := hzero_le
  have hhi_X : ((PMF.uniformOfFintype (GraphGkV k N → Fin (2 * k))).toOuterMeasure
      {col | hitCount P target col ≤ T n}).toReal ≤ Real.exp (-c₁ * (n : ℝ) ^ (1 / 3 : ℝ)) := by
    have htail := uniform_binomial_tail_le (V := GraphGkV k N) (q := 2 * k) (D := N) (L := k - 3)
      (by omega) (by omega) (by omega) P hP_disj hP_card target (T n)
    have hcast : ((2 * k : ℕ) : ℝ) = (2 * k : ℝ) := by push_cast; rfl
    rw [hcast] at htail
    have hnn : 0 ≤ (T n + 1 : ℝ) * (N : ℝ) ^ (T n) * (1 - r) ^ N := by
      have h1r : 0 ≤ 1 - r := by linarith
      positivity
    exact htail.trans (by linarith)
  obtain ⟨hS, hW⟩ := hpart1 N (by omega) (fun _ ↦ T n) p q
  exact ⟨hlo, hhi_X, hS.trans hexp_le, hW.trans hexp_le⟩

end GenericGk

/-! ### Appendix B: Kővári–Sós–Turán affine-plane graph and `G_6(d)` (`k = 6`) -/

section SpecificG6

/-- Incidence relation of the affine plane over `ℤ / dℤ`: point `(x, y)` is incident to line
`(a, b)` iff `y = a * x + b`. -/
def affineAdj (d : ℕ) (p q : ZMod d × ZMod d) : Prop :=
  p.2 = q.1 * p.1 + q.2

instance instDecidableRelAffineAdj (d : ℕ) : DecidableRel (affineAdj d) :=
  fun p q ↦ inferInstanceAs (Decidable (p.2 = q.1 * p.1 + q.2))

lemma affineAdj_iff (d : ℕ) (p q : ZMod d × ZMod d) :
    affineAdj d p q ↔ p.2 = q.1 * p.1 + q.2 :=
  Iff.rfl

/-- Involutive anti-automorphism `(x, y) ↦ (x, -y)` of `affineAdj d`. -/
def affineSwap (d : ℕ) : (ZMod d × ZMod d) ≃ (ZMod d × ZMod d) where
  toFun p := (p.1, -p.2)
  invFun p := (p.1, -p.2)
  left_inv p := by ext <;> simp
  right_inv p := by ext <;> simp

lemma affineSwap_involutive (d : ℕ) : Function.Involutive (affineSwap d) := fun p ↦ by
  ext <;> simp [affineSwap]

lemma affineAdj_swap_iff (d : ℕ) (p q : ZMod d × ZMod d) :
    affineAdj d p q ↔ affineAdj d (affineSwap d q) (affineSwap d p) := by
  simp only [affineAdj, affineSwap, Equiv.coe_fn_mk]
  constructor <;> intro h
  · rw [h]; ring
  · have h' := congrArg Neg.neg h
    simp only [neg_neg] at h'
    rw [h']; ring

lemma affineAdj_card_right {d : ℕ} [NeZero d] (p : ZMod d × ZMod d) :
    (Finset.univ.filter fun q : ZMod d × ZMod d ↦ affineAdj d p q).card = d := by
  have heq : (Finset.univ.filter fun q : ZMod d × ZMod d ↦ affineAdj d p q) =
      Finset.univ.image fun a : ZMod d ↦ (a, p.2 - a * p.1) := by
    ext ⟨a, b⟩
    rw [Finset.mem_filter, Finset.mem_image]
    simp only [Finset.mem_univ, true_and, affineAdj, Prod.mk.injEq]
    constructor
    · intro h; refine ⟨a, rfl, ?_⟩; rw [h]; ring
    · rintro ⟨a', rfl, rfl⟩; ring
  rw [heq, Finset.card_image_of_injective _ (fun _ _ h ↦ (Prod.mk.inj h).1),
    Finset.card_univ, ZMod.card d]

lemma affineAdj_card_left {d : ℕ} [NeZero d] (q : ZMod d × ZMod d) :
    (Finset.univ.filter fun p : ZMod d × ZMod d ↦ affineAdj d p q).card = d := by
  have heq : (Finset.univ.filter fun p : ZMod d × ZMod d ↦ affineAdj d p q) =
      Finset.univ.image fun x : ZMod d ↦ (x, q.1 * x + q.2) := by
    ext ⟨x, y⟩
    rw [Finset.mem_filter, Finset.mem_image]
    simp only [Finset.mem_univ, true_and, affineAdj, Prod.mk.injEq]
    constructor
    · intro h; exact ⟨x, rfl, h.symm⟩
    · rintro ⟨x', rfl, rfl⟩; rfl
  rw [heq, Finset.card_image_of_injective _ (fun _ _ h ↦ (Prod.mk.inj h).1),
    Finset.card_univ, ZMod.card d]

lemma affineAdj_card_edges {d : ℕ} [NeZero d] :
    Fintype.card {pq : (ZMod d × ZMod d) × (ZMod d × ZMod d) // affineAdj d pq.1 pq.2} = d ^ 3 := by
  let e : {pq : (ZMod d × ZMod d) × (ZMod d × ZMod d) // affineAdj d pq.1 pq.2} ≃
      (ZMod d × ZMod d × ZMod d) :=
    { toFun := fun ⟨⟨⟨x, _⟩, ⟨a, b⟩⟩, _⟩ ↦ (x, a, b)
      invFun := fun ⟨x, a, b⟩ ↦ ⟨((x, a * x + b), (a, b)), rfl⟩
      left_inv := fun ⟨⟨⟨x, y⟩, ⟨a, b⟩⟩, h⟩ ↦ by
        apply Subtype.ext
        exact Prod.ext (Prod.ext rfl h.symm) rfl
      right_inv := fun ⟨x, a, b⟩ ↦ rfl }
  rw [Fintype.card_congr e]
  simp only [Fintype.card_prod, ZMod.card]
  ring

lemma affineAdj_no_c4 {d : ℕ} (hp : Nat.Prime d)
    (p₁ p₂ q₁ q₂ : ZMod d × ZMod d) (hpne : p₁ ≠ p₂) (hqne : q₁ ≠ q₂)
    (h11 : affineAdj d p₁ q₁) (h12 : affineAdj d p₁ q₂)
    (h21 : affineAdj d p₂ q₁) (h22 : affineAdj d p₂ q₂) : False := by
  have : Fact d.Prime := ⟨hp⟩
  rcases p₁ with ⟨x₁, y₁⟩; rcases p₂ with ⟨x₂, y₂⟩
  rcases q₁ with ⟨a₁, b₁⟩; rcases q₂ with ⟨a₂, b₂⟩
  simp only [affineAdj] at h11 h12 h21 h22
  have hprod : (a₁ - a₂) * (x₁ - x₂) = 0 := by
    calc (a₁ - a₂) * (x₁ - x₂)
        = (a₁ * x₁ + b₁ - (a₂ * x₁ + b₂)) - (a₁ * x₂ + b₁ - (a₂ * x₂ + b₂)) := by ring
      _ = (y₁ - y₁) - (y₂ - y₂) := by rw [← h11, ← h12, ← h21, ← h22]
      _ = 0 := by ring
  rcases mul_eq_zero.mp hprod with ha | hx
  · have haeq : a₁ = a₂ := sub_eq_zero.mp ha
    have hbeq : b₁ = b₂ := by
      have : a₁ * x₁ + b₁ = a₂ * x₁ + b₂ := h11.symm.trans h12
      rw [haeq] at this
      exact add_left_cancel this
    exact hqne (Prod.ext haeq hbeq)
  · have hxeq : x₁ = x₂ := sub_eq_zero.mp hx
    have hyeq : y₁ = y₂ := by rw [h11, h21, hxeq]
    exact hpne (Prod.ext hxeq hyeq)

/-- The `d`-regular `C_4`-free bipartite affine-plane incidence graph on `2 d²` vertices
(Appendix B, Kővári–Sós–Turán lemma). -/
def affineIncidenceGraph (d : ℕ) : SimpleGraph ((ZMod d × ZMod d) ⊕ (ZMod d × ZMod d)) where
  Adj
    | .inl p, .inr q => affineAdj d p q
    | .inr q, .inl p => affineAdj d p q
    | _, _ => False
  symm := ⟨fun x y h ↦ by cases x <;> cases y <;> exact h⟩
  loopless := ⟨fun x h ↦ by cases x <;> exact h⟩

lemma affineIncidenceGraph_adj_iff (d : ℕ)
    (x y : (ZMod d × ZMod d) ⊕ (ZMod d × ZMod d)) :
    (affineIncidenceGraph d).Adj x y ↔
      match x, y with
      | .inl p, .inr q => affineAdj d p q
      | .inr q, .inl p => affineAdj d p q
      | _, _ => False :=
  Iff.rfl

instance instDecidableRelAffineIncidenceGraph (d : ℕ) :
    DecidableRel (affineIncidenceGraph d).Adj := fun x y ↦ by
  cases x <;> cases y <;> exact decidable_of_iff' _ (affineIncidenceGraph_adj_iff d _ _)

/-- **Appendix B Kővári–Sós–Turán Lemma (`main.tex:589`, citing Kővári–Sós–Turán 1954)**:
For every prime `d`, `affineIncidenceGraph d` is a `C_4`-free `d`-regular bipartite graph with
both parts of size `d²` and exact edge count `d³`. -/
theorem kovari_sos_turan_bipartite {d : ℕ} [NeZero d] (hp : Nat.Prime d) :
    Fintype.card (ZMod d × ZMod d) = d ^ 2 ∧
    (∀ v, (affineIncidenceGraph d).degree v = d) ∧
    (affineIncidenceGraph d).edgeFinset.card = d ^ 3 ∧
    CycleFree (affineIncidenceGraph d) 4 := by
  have hpart : Fintype.card (ZMod d × ZMod d) = d ^ 2 := by
    simp [Fintype.card_prod, ZMod.card, sq]
  have hdeg : ∀ v, (affineIncidenceGraph d).degree v = d := by
    intro v
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    cases v with
    | inl p =>
      have heq : (affineIncidenceGraph d).neighborFinset (.inl p) =
          (Finset.univ.filter fun q : ZMod d × ZMod d ↦ affineAdj d p q).image Sum.inr := by
        ext x
        rw [SimpleGraph.mem_neighborFinset, Finset.mem_image]
        cases x with
        | inl _ => simp [affineIncidenceGraph_adj_iff]
        | inr q => simp [affineIncidenceGraph_adj_iff]
      rw [heq, Finset.card_image_of_injective _ Sum.inr_injective, affineAdj_card_right]
    | inr q =>
      have heq : (affineIncidenceGraph d).neighborFinset (.inr q) =
          (Finset.univ.filter fun p : ZMod d × ZMod d ↦ affineAdj d p q).image Sum.inl := by
        ext x
        rw [SimpleGraph.mem_neighborFinset, Finset.mem_image]
        cases x with
        | inl p => simp [affineIncidenceGraph_adj_iff]
        | inr _ => simp [affineIncidenceGraph_adj_iff]
      rw [heq, Finset.card_image_of_injective _ Sum.inl_injective, affineAdj_card_left]
  have hedges : (affineIncidenceGraph d).edgeFinset.card = d ^ 3 := by
    have hhs := SimpleGraph.sum_degrees_eq_twice_card_edges (affineIncidenceGraph d)
    simp only [hdeg, Finset.sum_const, Finset.card_univ, Fintype.card_sum, hpart,
      smul_eq_mul] at hhs
    have h2 : 2 * d ^ 3 = 2 * (affineIncidenceGraph d).edgeFinset.card := by
      calc 2 * d ^ 3 = (d ^ 2 + d ^ 2) * d := by ring
        _ = 2 * (affineIncidenceGraph d).edgeFinset.card := hhs
    omega
  have hc4 : CycleFree (affineIncidenceGraph d) 4 := by
    rw [cycleFree_iff_not_hasCycle, hasCycle_iff]
    rintro ⟨f⟩
    have h01 : (affineIncidenceGraph d).Adj (f 0) (f 1) :=
      f.toHom.map_rel (cycleGraph_adj_succ (m := 4) (j := 0) (by omega) (by omega))
    have h12 : (affineIncidenceGraph d).Adj (f 1) (f 2) :=
      f.toHom.map_rel (cycleGraph_adj_succ (m := 4) (j := 1) (by omega) (by omega))
    have h23 : (affineIncidenceGraph d).Adj (f 2) (f 3) :=
      f.toHom.map_rel (cycleGraph_adj_succ (m := 4) (j := 2) (by omega) (by omega))
    have h03 : (affineIncidenceGraph d).Adj (f 0) (f 3) :=
      f.toHom.map_rel (cycleGraph_adj_zero_last (m := 4) (by omega))
    have h02ne : f 0 ≠ f 2 := fun h ↦ absurd (f.injective h) (by decide)
    have h13ne : f 1 ≠ f 3 := fun h ↦ absurd (f.injective h) (by decide)
    cases h0 : f 0 <;> cases h1 : f 1 <;> cases h2 : f 2 <;> cases h3 : f 3 <;>
      simp only [h0, h1, h2, h3, affineIncidenceGraph_adj_iff] at h01 h12 h23 h03
    · exact affineAdj_no_c4 hp _ _ _ _
        (fun h ↦ h02ne (by rw [h0, h2, h])) (fun h ↦ h13ne (by rw [h1, h3, h]))
        h01 h03 h12 h23
    · exact affineAdj_no_c4 hp _ _ _ _
        (fun h ↦ h13ne (by rw [h1, h3, h])) (fun h ↦ h02ne (by rw [h0, h2, h]))
        h01 h12 h03 h23
  exact ⟨hpart, hdeg, hedges, hc4⟩

/-- Vertex type of the specific `k = 6` lower-bound graph `G_6(d)` (Appendix B). -/
abbrev GraphG6V (d : ℕ) : Type := LowerV 6 (ZMod d × ZMod d) (affineAdj d) (d * d)

/-- The specific `k = 6` lower-bound graph `G_6(d)` built from `affineIncidenceGraph d`. -/
abbrev graphG6 (d : ℕ) : SimpleGraph (GraphG6V d) :=
  baseLowerGraph 6 le_rfl (ZMod d × ZMod d) (affineAdj d) (d * d)

/-- The unique planted `12`-cycle `C*` in `G_6(d)`. -/
abbrev graphG6Cycle (d : ℕ) :
    SimpleGraph.Copy (SimpleGraph.cycleGraph 12) (graphG6 d) :=
  baseLowerCycle 6 le_rfl (ZMod d × ZMod d) (affineAdj d) (d * d)

lemma card_graphG6V {d : ℕ} [NeZero d] :
    Fintype.card (GraphG6V d) = 12 + 2 * d ^ 2 + 2 * d ^ 3 + 2 * d ^ 5 := by
  have hcard := card_lowerV 6 (ZMod d × ZMod d) (affineAdj d) (d * d)
  have hIdx : Fintype.card (ZMod d × ZMod d) = d ^ 2 := by simp [Fintype.card_prod, ZMod.card, sq]
  rw [hIdx, affineAdj_card_edges] at hcard
  calc Fintype.card (GraphG6V d) = 2 * 6 + 2 * d ^ 2 + d ^ 3 * (6 - 4 + 2 * (d * d)) := hcard
    _ = 12 + 2 * d ^ 2 + 2 * d ^ 3 + 2 * d ^ 5 := by ring

lemma card_graphG6V_bounds {d : ℕ} [NeZero d] (hd : 2 ≤ d) :
    2 * d ^ 5 ≤ Fintype.card (GraphG6V d) ∧ Fintype.card (GraphG6V d) ≤ 4 * d ^ 5 := by
  rw [card_graphG6V]
  have hd2 : 4 ≤ d ^ 2 := by nlinarith
  have hd3 : 8 ≤ d ^ 3 := by
    calc 8 = 4 * 2 := by norm_num
      _ ≤ d ^ 2 * d := Nat.mul_le_mul hd2 hd
      _ = d ^ 3 := by ring
  have h12 : 12 + 2 * d ^ 2 + 2 * d ^ 3 ≤ 2 * d ^ 5 := by
    have h25 : 8 * d ^ 2 ≤ d ^ 5 := by
      calc 8 * d ^ 2 ≤ d ^ 3 * d ^ 2 := Nat.mul_le_mul_right _ hd3
        _ = d ^ 5 := by ring
    have h35 : 4 * d ^ 3 ≤ d ^ 5 := by
      calc 4 * d ^ 3 ≤ d ^ 2 * d ^ 3 := Nat.mul_le_mul_right _ hd2
        _ = d ^ 5 := by ring
    have h12_5 : 12 ≤ d ^ 5 := by
      have : 32 ≤ d ^ 5 := by
        calc 32 = 4 * 8 := by norm_num
          _ ≤ d ^ 2 * d ^ 3 := Nat.mul_le_mul hd2 hd3
          _ = d ^ 5 := by ring
      omega
    omega
  omega

private lemma card_graphG6V_lt_pow {d : ℕ} [NeZero d] (hd : 2 ≤ d) :
    Fintype.card (GraphG6V d) < (d * d + 2) ^ 6 := by
  rw [card_graphG6V]
  have hpow : (d * d + 2) ^ 6 =
      d ^ 12 + 12 * d ^ 10 + 60 * d ^ 8 + 160 * d ^ 6 + 240 * d ^ 4 + 192 * d ^ 2 + 64 := by
    ring
  have h56 : 2 * d ^ 5 ≤ d ^ 6 := by
    calc 2 * d ^ 5 ≤ d * d ^ 5 := Nat.mul_le_mul_right _ hd
      _ = d ^ 6 := by ring
  have h34 : 2 * d ^ 3 ≤ d ^ 4 := by
    calc 2 * d ^ 3 ≤ d * d ^ 3 := Nat.mul_le_mul_right _ hd
      _ = d ^ 4 := by ring
  omega

/-- Uniqueness and strict heaviness of `C*` in `G_6(d)` for every prime `d` (Appendix B). -/
theorem lem_G6_unique_heavy {d : ℕ} [NeZero d] (hp : Nat.Prime d) [DecidableRel (graphG6 d).Adj] :
    (∀ f : SimpleGraph.Copy (SimpleGraph.cycleGraph 12) (graphG6 d),
      Set.range f = Set.range (graphG6Cycle d)) ∧
    IsHeavyCycle (graphG6 d) ((Fintype.card (GraphG6V d) : ℝ) ^ (1 / (6 : ℝ)))
      (graphG6Cycle d) ∧
    (∀ f : SimpleGraph.Copy (SimpleGraph.cycleGraph 12) (graphG6 d),
      ¬ IsLightCycle (graphG6 d) ((Fintype.card (GraphG6V d) : ℝ) ^ (1 / (6 : ℝ))) f) := by
  have huniq : ∀ f : SimpleGraph.Copy (SimpleGraph.cycleGraph 12) (graphG6 d),
      Set.range f = Set.range (graphG6Cycle d) := fun f ↦
    baseLowerGraph_unique_cycle (k := 6) (hk := le_rfl)
      (fun _ p₁ p₂ q₁ q₂ hpne hqne h11 h12 h21 h22 ↦
        affineAdj_no_c4 hp p₁ p₂ q₁ q₂ hpne hqne h11 h12 h21 h22) f
  have hthresh : (Fintype.card (GraphG6V d) : ℝ) ^ (1 / (6 : ℝ)) < ((d * d + 2 : ℕ) : ℝ) :=
    rpow_inv_lt_of_lt_pow (by omega : 1 ≤ 6) (card_graphG6V_lt_pow hp.two_le)
  have hu0_heavy : IsHeavy (graphG6 d)
      ((Fintype.card (GraphG6V d) : ℝ) ^ (1 / (6 : ℝ))) (.u ⟨0, by omega⟩) := by
    rw [isHeavy_iff, baseLowerGraph_deg_u0]
    have hIdx : Fintype.card (ZMod d × ZMod d) = d * d := by
      simp [Fintype.card_prod, ZMod.card]
    rw [hIdx]
    exact hthresh
  have hheavy : IsHeavyCycle (graphG6 d)
      ((Fintype.card (GraphG6V d) : ℝ) ^ (1 / (6 : ℝ))) (graphG6Cycle d) := by
    rw [isHeavyCycle_iff]
    refine ⟨⟨0, by omega⟩, ?_⟩
    change IsHeavy (graphG6 d) _ (baseLowerCycle 6 le_rfl _ _ _ ⟨0, by omega⟩)
    rw [baseLowerCycle_apply]
    exact hu0_heavy
  refine ⟨huniq, hheavy, fun f hf ↦ ?_⟩
  have hu0_range : LowerV.u ⟨0, by omega⟩ ∈ Set.range f := by
    rw [huniq f]
    exact ⟨⟨0, by omega⟩, baseLowerCycle_apply ⟨0, by omega⟩⟩
  obtain ⟨j, hj⟩ := hu0_range
  have hlight := (isLightCycle_iff).mp hf j
  rw [hj] at hlight
  rw [isLight_iff] at hlight
  rw [isHeavy_iff] at hu0_heavy
  linarith

/-- Concrete Binomial`(d, 12^{-3})` detection bound in `G_6(d)` for every prime `d`
(Appendix B, `main.tex:593-597`). -/
theorem lem_lowsuccessfork6 {d : ℕ} [NeZero d] (hp : Nat.Prime d) [DecidableRel (graphG6 d).Adj]
    (T : ℕ → ℕ) (p q : ZMod d × ZMod d) :
    let thresh : ℝ := (Fintype.card (GraphG6V d) : ℝ) ^ (1 / (6 : ℝ))
    let bound : ℝ :=
      2 * ((T 3 + 1 : ℝ) * (d : ℝ) ^ (T 3) * (1 - ((12 : ℝ)⁻¹) ^ 3) ^ d)
    ((PMF.uniformOfFintype (GraphG6V d → Fin 12)).toOuterMeasure
        {col | colorBFSDetects (graphG6 d) 6
          (heavyNeighbors (graphG6 d) thresh (.s p)) (liftColor col) T}).toReal ≤ bound ∧
    ((PMF.uniformOfFintype (GraphG6V d → Fin 12)).toOuterMeasure
        {col | colorBFSDetects (graphG6 d) 6
          (heavyNeighbors (graphG6 d) thresh (.wLast q)) (liftColor col) T}).toReal ≤ bound := by
  have hthresh : (Fintype.card (GraphG6V d) : ℝ) ^ (1 / (6 : ℝ)) < ((d * d : ℕ) + 2 : ℝ) := by
    have hlt := rpow_inv_lt_of_lt_pow (by omega : 1 ≤ 6) (card_graphG6V_lt_pow hp.two_le)
    simpa [Nat.cast_add, Nat.cast_ofNat] using hlt
  have hC4 : (6 : ℕ) = 6 → ∀ p₁ p₂ q₁ q₂ : ZMod d × ZMod d, p₁ ≠ p₂ → q₁ ≠ q₂ →
      affineAdj d p₁ q₁ → affineAdj d p₁ q₂ → affineAdj d p₂ q₁ → ¬ affineAdj d p₂ q₂ :=
    fun _ p₁ p₂ q₁ q₂ hpne hqne h11 h12 h21 h22 ↦
      affineAdj_no_c4 hp p₁ p₂ q₁ q₂ hpne hqne h11 h12 h21 h22
  have h12 : (2 * 6 : ℝ) = (12 : ℝ) := by norm_num
  refine ⟨?_, ?_⟩
  · have h := baseLowerGraph_detect_prob_le_s (k := 6) (hk := le_rfl)
      hC4 hp.one_le (affineAdj_card_right p) hthresh T
    simpa [h12] using h
  · have h := baseLowerGraph_detect_prob_le_wLast (k := 6) (hk := le_rfl)
      (affineSwap d) (affineSwap_involutive d) (affineAdj_swap_iff d)
      hC4 hp.one_le (affineAdj_card_right (affineSwap d q)) hthresh T
    simpa [h12] using h

end SpecificG6

/-! ### Algorithm 1 (`mathcal{A}^*`) and Unified Theorem 1 (`k ≥ 6`) -/

section Theorem1

/-- One trial of Algorithm 1 (`algo`, Line 1): light `2k`-cycle search `color-BFS(k, U)` in
the subgraph induced by light vertices `U`. -/
noncomputable def algoAStarLightTrial {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) [NeZero (2 * k)] (thresh : ℝ) :
    PMF (V → Bool) := by
  classical
  exact (PMF.uniformOfFintype (V → Fin (2 * k))).map fun col ↦
    bfsLocalOutput (lightSubgraph G thresh) k (lightVertices G thresh) (liftColor col)
      (unboundedThresh (lightVertices G thresh).card (max 2 (Nat.floor (max 0 thresh))))

/-- One trial of Algorithm 1 (`algo`, Line 4): single-source `color-BFS(k, {s})`. -/
noncomputable def algoAStarSourceTrial {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) [NeZero (2 * k)] (s : V) :
    PMF (V → Bool) :=
  (PMF.uniformOfFintype (V → Fin (2 * k))).map fun col ↦
    bfsLocalOutput G k {s} (liftColor col) (unboundedThresh 1 (Fintype.card V))

/-- One trial of Algorithm 1 (`algo`, Line 5): thresholded `color-BFS(k, W)` from heavy
neighbors `W = heavyNeighbors G thresh s` with threshold schedule `T`. -/
noncomputable def algoAStarHeavyTrial {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) [NeZero (2 * k)] (thresh : ℝ)
    (T : ℕ → ℕ) (s : V) : PMF (V → Bool) :=
  (PMF.uniformOfFintype (V → Fin (2 * k))).map fun col ↦
    bfsLocalOutput G k (heavyNeighbors G thresh s) (liftColor col) T

/-- **Algorithm 1 (`mathcal{A}^*`)** (`main.tex:220-231`): threshold-based CONGEST algorithm for
deciding `C_{2k}`-freeness with light/heavy degree threshold `n^{1/k}`, threshold schedule `T`,
`R` random-source iterations, and `C_col` color-coding repetitions per `color-BFS` call. -/
noncomputable def algoAStar {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) [NeZero (2 * k)]
    (T : ℕ → ℕ) (R C_col : ℕ) : PMF (V → Bool) :=
  let thresh : ℝ := (Fintype.card V : ℝ) ^ (1 / (k : ℝ))
  seqLocalAlg
    (repeatLocalAlg C_col (algoAStarLightTrial G k thresh))
    (repeatLocalAlg R
      ((PMF.uniformOfFintype V).bind fun s ↦
        seqLocalAlg
          (repeatLocalAlg C_col (algoAStarSourceTrial G k s))
          (repeatLocalAlg C_col (algoAStarHeavyTrial G k thresh T s))))

private lemma repeatLocalAlg_someReject_le_mul {V : Type*} [Finite V]
    (R : ℕ) (trial : PMF (V → Bool)) :
    ((repeatLocalAlg R trial).toOuterMeasure {out | ∃ v, out v = false}).toReal ≤
      (R : ℝ) * (trial.toOuterMeasure {out | ∃ v, out v = false}).toReal := by
  rw [pmf_someReject_eq_one_sub, pmf_someReject_eq_one_sub, repeatLocalAlg_apply_allTrue,
    ENNReal.toReal_pow]
  set p : ℝ := 1 - (trial (fun _ ↦ true)).toReal
  have hp0 : 0 ≤ p := by
    have hle : (trial (fun _ ↦ true)).toReal ≤ 1 := by
      have : trial (fun _ ↦ true) ≤ 1 := PMF.coe_le_one trial _
      exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using this)
    linarith
  have hp1 : p ≤ 1 := by
    have : 0 ≤ (trial (fun _ ↦ true)).toReal := ENNReal.toReal_nonneg
    linarith
  have h1p : (trial (fun _ ↦ true)).toReal = 1 - p := by dsimp only [p]; ring
  rw [h1p]
  linarith [one_sub_pow_ge_one_sub_mul hp0 hp1 R]

private lemma seqLocalAlg_someReject_le_add {V : Type*} [Finite V]
    (a₁ a₂ : PMF (V → Bool)) :
    ((seqLocalAlg a₁ a₂).toOuterMeasure {out | ∃ v, out v = false}).toReal ≤
      (a₁.toOuterMeasure {out | ∃ v, out v = false}).toReal +
      (a₂.toOuterMeasure {out | ∃ v, out v = false}).toReal := by
  rw [pmf_someReject_eq_one_sub, pmf_someReject_eq_one_sub, pmf_someReject_eq_one_sub,
    seqLocalAlg_apply_allTrue, ENNReal.toReal_mul]
  have h1 : (a₁ (fun _ ↦ true)).toReal ≤ 1 :=
    ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using PMF.coe_le_one a₁ _)
  have h2 : (a₂ (fun _ ↦ true)).toReal ≤ 1 :=
    ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using PMF.coe_le_one a₂ _)
  have hnn : 0 ≤ (1 - (a₁ (fun _ ↦ true)).toReal) * (1 - (a₂ (fun _ ↦ true)).toReal) :=
    mul_nonneg (by linarith) (by linarith)
  nlinarith

private lemma bfsMap_someReject_eq_detect {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) [NeZero (2 * k)]
    (W : Finset V) (T : ℕ → ℕ) :
    (((PMF.uniformOfFintype (V → Fin (2 * k))).map fun col ↦
        bfsLocalOutput G k W (liftColor col) T).toOuterMeasure
        {out | ∃ v, out v = false}).toReal =
      ((PMF.uniformOfFintype (V → Fin (2 * k))).toOuterMeasure
        {col | colorBFSDetects G k W (liftColor col) T}).toReal := by
  rw [PMF.toOuterMeasure_map_apply]
  refine congrArg ENNReal.toReal (congrArg _ ?_)
  ext col
  simp only [Set.mem_preimage, Set.mem_ofPred_eq]
  constructor
  · intro ⟨v, hv⟩
    by_contra hnot
    have hall := (bfsLocalOutput_eq_allTrue_iff G k W (liftColor col) T).mpr hnot
    have : bfsLocalOutput G k W (liftColor col) T v = true := congrFun hall v
    rw [this] at hv; cases hv
  · intro hdet
    by_contra hnone
    push Not at hnone
    have hall : bfsLocalOutput G k W (liftColor col) T = fun _ ↦ true := by
      funext v
      cases hv : bfsLocalOutput G k W (liftColor col) T v
      · exact absurd hv (hnone v)
      · rfl
    exact (bfsLocalOutput_eq_allTrue_iff G k W (liftColor col) T).mp hall hdet

private lemma not_colorBFSDetects_of_no_inCycle {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {k : ℕ} (hk : 2 ≤ k) {W : Finset V}
    (hno : ∀ w ∈ W, ¬ InCycle G (2 * k) w) (col : V → Option (Fin (2 * k))) (T : ℕ → ℕ) :
    ¬ colorBFSDetects G k W col T := by
  rintro ⟨v, w, hmem⟩
  obtain ⟨w', f, hw'W, hf0, _⟩ := colorBFSRejectsAt_implies_exists_cycle hk ⟨w, hmem⟩
  exact hno w' hw'W ((inCycle_iff _ _ _).mpr ⟨f, ⟨⟨0, by omega⟩, hf0⟩⟩)

/-- Upper bound on the rejection probability of `algoAStar` on any `baseLowerGraph` satisfying
unique heavy `2k`-cycle, `D`-regularity of `E`, and involutive symmetry `σ`. -/
theorem algoAStar_detect_prob_le_baseLowerGraph {k : ℕ} {hk : 6 ≤ k} [NeZero (2 * k)]
    {Idx : Type} [Fintype Idx] [DecidableEq Idx]
    {E : Idx → Idx → Prop} [DecidableRel E] {L : ℕ}
    (σ : Idx ≃ Idx) [DecidableRel (baseLowerGraph k hk Idx E L).Adj]
    (hσ_inv : Function.Involutive σ)
    (hσ_E : ∀ p q : Idx, E p q ↔ E (σ q) (σ p))
    (hC4 : k = 6 → ∀ p₁ p₂ q₁ q₂ : Idx, p₁ ≠ p₂ → q₁ ≠ q₂ →
      E p₁ q₁ → E p₁ q₂ → E p₂ q₁ → ¬ E p₂ q₂)
    {D : ℕ} (hD : 1 ≤ D)
    (hdeg : ∀ p : Idx, (Finset.univ.filter fun q : Idx ↦ E p q).card = D)
    (hthresh_L : (Fintype.card (LowerV k Idx E L) : ℝ) ^ (1 / (k : ℝ)) < (L + 2 : ℝ))
    (hthresh_u0 : (Fintype.card (LowerV k Idx E L) : ℝ) ^ (1 / (k : ℝ)) <
      (Fintype.card Idx + 2 : ℝ))
    (T : ℕ → ℕ) (R C_col : ℕ) :
    ((algoAStar (baseLowerGraph k hk Idx E L) k T R C_col).toOuterMeasure
        {out | ∃ v, out v = false}).toReal ≤
      (R : ℝ) * (((2 * k : ℝ) / (Fintype.card (LowerV k Idx E L) : ℝ)) +
        (C_col : ℝ) * (2 * ((T (k - 3) + 1 : ℝ) * (D : ℝ) ^ (T (k - 3)) *
          (1 - ((2 * k : ℝ)⁻¹) ^ (k - 3)) ^ D))) := by
  classical
  let G := baseLowerGraph k hk Idx E L
  let n := Fintype.card (LowerV k Idx E L)
  let thresh : ℝ := (n : ℝ) ^ (1 / (k : ℝ))
  let q_heavy : ℝ :=
    2 * ((T (k - 3) + 1 : ℝ) * (D : ℝ) ^ (T (k - 3)) * (1 - ((2 * k : ℝ)⁻¹) ^ (k - 3)) ^ D)
  have hq_nn : 0 ≤ q_heavy := by
    have h1 : ((2 * k : ℝ)⁻¹) ^ (k - 3) ≤ 1 := by
      have hinv : (2 * k : ℝ)⁻¹ ≤ 1 :=
        inv_le_one_of_one_le₀ (by exact_mod_cast (by omega : 1 ≤ 2 * k))
      exact pow_le_one₀ (by positivity) hinv
    have : 0 ≤ 1 - ((2 * k : ℝ)⁻¹) ^ (k - 3) := by linarith
    dsimp only [q_heavy]; positivity
  -- Phase 1 (light cycles): zero rejection probability because `u_0` is heavy and `C*` is unique.
  have hlight_zero :
      ((repeatLocalAlg C_col (algoAStarLightTrial G k thresh)).toOuterMeasure
        {out | ∃ v, out v = false}).toReal = 0 := by
    have hfreeL : CycleFree (lightSubgraph G thresh) (2 * k) := by
      rw [cycleFree_iff_not_hasCycle, hasCycle_iff]
      rintro ⟨fL⟩
      let fG : SimpleGraph.Copy (SimpleGraph.cycleGraph (2 * k)) G :=
        { toHom :=
            { toFun := fL
              map_rel' := fun h ↦ ((lightSubgraph_adj_iff).mp (fL.toHom.map_rel h)).1 }
          injective' := fL.injective }
      have hrange := baseLowerGraph_unique_cycle hC4 fG
      have hu0_mem : LowerV.u ⟨0, by omega⟩ ∈ Set.range fG := by
        rw [hrange]; exact ⟨⟨0, by omega⟩, by simp [baseLowerCycle_apply]⟩
      obtain ⟨j, hj⟩ := hu0_mem
      have hadj : (lightSubgraph G thresh).Adj (fL j) (fL (j + 1)) :=
        fL.toHom.map_rel (by
          rw [SimpleGraph.cycleGraph_adj']; right
          rw [add_sub_cancel_left, Fin.val_one', Nat.mod_eq_of_lt (by omega)])
      have hlight_u0 : IsLight G thresh (.u ⟨0, by omega⟩) := by
        have := ((lightSubgraph_adj_iff).mp hadj).2.1
        change fL j = .u ⟨0, by omega⟩ at hj
        rwa [hj] at this
      rw [isLight_iff, baseLowerGraph_deg_u0] at hlight_u0
      linarith [show ((Fintype.card Idx + 2 : ℕ) : ℝ) = (Fintype.card Idx : ℝ) + 2 by
        push_cast; rfl]
    have htrial0 :
        ((algoAStarLightTrial G k thresh).toOuterMeasure
          {out | ∃ v, out v = false}).toReal = 0 := by
      rw [algoAStarLightTrial, bfsMap_someReject_eq_detect, PMF.toOuterMeasure_apply_toReal]
      refine Finset.sum_eq_zero fun col _ ↦ ?_
      simp only [Set.mem_ofPred_eq, not_colorBFSDetects_of_cycleFree (by omega) hfreeL, ↓reduceIte]
    have hle := repeatLocalAlg_someReject_le_mul C_col (algoAStarLightTrial G k thresh)
    rw [htrial0, mul_zero] at hle
    exact le_antisymm hle ENNReal.toReal_nonneg
  -- Phase 2: per-source rejection probability bound.
  let oneIter : PMF (LowerV k Idx E L → Bool) :=
    (PMF.uniformOfFintype (LowerV k Idx E L)).bind fun s ↦
      seqLocalAlg
        (repeatLocalAlg C_col (algoAStarSourceTrial G k s))
        (repeatLocalAlg C_col (algoAStarHeavyTrial G k thresh T s))
  have hper_s : ∀ s : LowerV k Idx E L,
      ((seqLocalAlg
          (repeatLocalAlg C_col (algoAStarSourceTrial G k s))
          (repeatLocalAlg C_col (algoAStarHeavyTrial G k thresh T s))).toOuterMeasure
        {out | ∃ v, out v = false}).toReal ≤
        (if ∃ j : Fin (2 * k), s = .u j then 1 else (C_col : ℝ) * q_heavy) := by
    intro s
    by_cases hu : ∃ j : Fin (2 * k), s = .u j
    · simp only [hu, ↓reduceIte]
      rw [pmf_someReject_eq_one_sub]
      exact sub_le_self 1 ENNReal.toReal_nonneg
    · simp only [hu, ↓reduceIte]
      have hnot_u : ∀ j : Fin (2 * k), s ≠ .u j := fun j hj ↦ hu ⟨j, hj⟩
      have hnot_cyc : ¬ InCycle G (2 * k) s := baseLowerGraph_not_inCycle_of_not_u hC4 hnot_u
      have hsrc0 : ((algoAStarSourceTrial G k s).toOuterMeasure
          {out | ∃ v, out v = false}).toReal = 0 := by
        rw [algoAStarSourceTrial, bfsMap_someReject_eq_detect, PMF.toOuterMeasure_apply_toReal]
        refine Finset.sum_eq_zero fun col _ ↦ ?_
        have hno : ¬ colorBFSDetects G k {s} (liftColor col)
            (unboundedThresh 1 (Fintype.card (LowerV k Idx E L))) :=
          not_colorBFSDetects_of_no_inCycle (by omega)
            (fun w hw ↦ by rw [Finset.mem_singleton.mp hw]; exact hnot_cyc)
            (liftColor col) (unboundedThresh 1 (Fintype.card (LowerV k Idx E L)))
        simp only [Set.mem_ofPred_eq, hno, ↓reduceIte]
      have hsrc_rep0 : ((repeatLocalAlg C_col (algoAStarSourceTrial G k s)).toOuterMeasure
          {out | ∃ v, out v = false}).toReal = 0 := by
        have hle := repeatLocalAlg_someReject_le_mul C_col (algoAStarSourceTrial G k s)
        rw [hsrc0, mul_zero] at hle
        exact le_antisymm hle ENNReal.toReal_nonneg
      have hheavy_le : ((algoAStarHeavyTrial G k thresh T s).toOuterMeasure
          {out | ∃ v, out v = false}).toReal ≤ q_heavy := by
        rw [algoAStarHeavyTrial, bfsMap_someReject_eq_detect]
        have hzero_of_no_u : (∀ j' : Fin (2 * k), ¬ G.Adj s (.u j')) →
            ((PMF.uniformOfFintype (LowerV k Idx E L → Fin (2 * k))).toOuterMeasure
              {col | colorBFSDetects G k (heavyNeighbors G thresh s) (liftColor col) T}).toReal ≤
            q_heavy := by
          intro hnou
          have hno : ∀ col, ¬ colorBFSDetects G k (heavyNeighbors G thresh s) (liftColor col) T :=
            fun col ↦ not_colorBFSDetects_of_no_inCycle (by omega) (fun w hw ↦ by
              apply baseLowerGraph_not_inCycle_of_not_u hC4
              intro j' hj'
              have hadj := ((mem_heavyNeighbors_iff).mp hw).1
              rw [hj'] at hadj
              exact hnou j' hadj) _ _
          rw [PMF.toOuterMeasure_apply_toReal, Finset.sum_eq_zero (fun col _ ↦ by
            simp only [Set.mem_ofPred_eq, hno col, ↓reduceIte])]
          exact hq_nn
        cases s with
        | u j => exact absurd ⟨j, rfl⟩ hu
        | s p =>
          exact baseLowerGraph_detect_prob_le_s hC4 hD (hdeg p) hthresh_L T
        | wLast q =>
          exact baseLowerGraph_detect_prob_le_wLast σ hσ_inv hσ_E hC4 hD (hdeg (σ q)) hthresh_L T
        | wMid e j =>
          exact hzero_of_no_u fun j' hadj ↦ by
            rcases (baseLowerGraph_adj_iff).mp hadj with h | h <;> exact h.elim
        | v0 e r =>
          exact hzero_of_no_u fun j' hadj ↦ by
            rcases (baseLowerGraph_adj_iff).mp hadj with h | h <;> exact h.elim
        | vLast e r =>
          exact hzero_of_no_u fun j' hadj ↦ by
            rcases (baseLowerGraph_adj_iff).mp hadj with h | h <;> exact h.elim
      calc ((seqLocalAlg _ _).toOuterMeasure {out | ∃ v, out v = false}).toReal
          ≤ 0 + (C_col : ℝ) * q_heavy := by
            have h1 := seqLocalAlg_someReject_le_add
              (repeatLocalAlg C_col (algoAStarSourceTrial G k s))
              (repeatLocalAlg C_col (algoAStarHeavyTrial G k thresh T s))
            have h2 := repeatLocalAlg_someReject_le_mul C_col (algoAStarHeavyTrial G k thresh T s)
            have h3 : (C_col : ℝ) * ((algoAStarHeavyTrial G k thresh T s).toOuterMeasure
                {out | ∃ v, out v = false}).toReal ≤ (C_col : ℝ) * q_heavy :=
              mul_le_mul_of_nonneg_left hheavy_le (Nat.cast_nonneg C_col)
            linarith
        _ = (C_col : ℝ) * q_heavy := zero_add _
  have honeIter_le :
      (oneIter.toOuterMeasure {out | ∃ v, out v = false}).toReal ≤
        ((2 * k : ℝ) / (n : ℝ)) + (C_col : ℝ) * q_heavy := by
    rw [pmf_someReject_eq_one_sub]
    have hbind : (oneIter (fun _ ↦ true)).toReal =
        ∑ s : LowerV k Idx E L,
          ((n : ℝ)⁻¹ * ((seqLocalAlg
            (repeatLocalAlg C_col (algoAStarSourceTrial G k s))
            (repeatLocalAlg C_col (algoAStarHeavyTrial G k thresh T s)))
              (fun _ ↦ true)).toReal) := by
      dsimp only [oneIter]
      rw [PMF.bind_apply, tsum_fintype, ENNReal.toReal_sum]
      · refine Finset.sum_congr rfl fun s _ ↦ ?_
        rw [ENNReal.toReal_mul, PMF.uniformOfFintype_apply, ENNReal.toReal_inv,
          ENNReal.toReal_natCast]
      · intro s _
        exact ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)
    have hn_pos : (0 : ℝ) < (n : ℝ) := by
      have : 0 < n := Fintype.card_pos
      exact_mod_cast this
    have hsum1 : (∑ _s : LowerV k Idx E L, (n : ℝ)⁻¹) = 1 := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_inv_cancel₀ hn_pos.ne']
    have hrew : 1 - (oneIter (fun _ ↦ true)).toReal =
        ∑ s : LowerV k Idx E L,
          (n : ℝ)⁻¹ * ((seqLocalAlg
            (repeatLocalAlg C_col (algoAStarSourceTrial G k s))
            (repeatLocalAlg C_col (algoAStarHeavyTrial G k thresh T s))).toOuterMeasure
            {out | ∃ v, out v = false}).toReal := by
      rw [← hsum1, hbind, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      rw [pmf_someReject_eq_one_sub]; ring
    rw [hrew]
    have hle_sum :
        (∑ s : LowerV k Idx E L,
          (n : ℝ)⁻¹ * ((seqLocalAlg
            (repeatLocalAlg C_col (algoAStarSourceTrial G k s))
            (repeatLocalAlg C_col (algoAStarHeavyTrial G k thresh T s))).toOuterMeasure
            {out | ∃ v, out v = false}).toReal) ≤
        ∑ s : LowerV k Idx E L,
          (n : ℝ)⁻¹ * (if ∃ j : Fin (2 * k), s = .u j then 1 else (C_col : ℝ) * q_heavy) := by
      refine Finset.sum_le_sum fun s _ ↦
        mul_le_mul_of_nonneg_left (hper_s s) (by positivity)
    have hsplit_sum :
        (∑ s : LowerV k Idx E L,
          (n : ℝ)⁻¹ * (if ∃ j : Fin (2 * k), s = .u j then 1 else (C_col : ℝ) * q_heavy)) ≤
        ((2 * k : ℝ) / (n : ℝ)) + (C_col : ℝ) * q_heavy := by
      have hterm : ∀ s : LowerV k Idx E L,
          (n : ℝ)⁻¹ * (if ∃ j : Fin (2 * k), s = .u j then 1 else (C_col : ℝ) * q_heavy) ≤
          (n : ℝ)⁻¹ * (if ∃ j : Fin (2 * k), s = .u j then (1 : ℝ) else 0) +
            (n : ℝ)⁻¹ * ((C_col : ℝ) * q_heavy) := fun s ↦ by
        split_ifs
        · have : 0 ≤ (n : ℝ)⁻¹ * ((C_col : ℝ) * q_heavy) := by positivity
          linarith
        · linarith
      calc _ ≤ ∑ s : LowerV k Idx E L,
            ((n : ℝ)⁻¹ * (if ∃ j : Fin (2 * k), s = .u j then (1 : ℝ) else 0) +
              (n : ℝ)⁻¹ * ((C_col : ℝ) * q_heavy)) := Finset.sum_le_sum fun s _ ↦ hterm s
        _ = (n : ℝ)⁻¹ * (∑ s : LowerV k Idx E L,
              if ∃ j : Fin (2 * k), s = .u j then (1 : ℝ) else 0) +
            (∑ _s : LowerV k Idx E L, (n : ℝ)⁻¹) * ((C_col : ℝ) * q_heavy) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
        _ = ((2 * k : ℝ) / (n : ℝ)) + (C_col : ℝ) * q_heavy := by
          have hcardU : (Finset.univ.filter fun s : LowerV k Idx E L ↦
              ∃ j : Fin (2 * k), s = .u j).card = 2 * k := by
            have heq : (Finset.univ.filter fun s : LowerV k Idx E L ↦
                ∃ j : Fin (2 * k), s = .u j) = Finset.univ.image LowerV.u := by
              ext x
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
              exact ⟨fun ⟨j, h⟩ ↦ ⟨j, h.symm⟩, fun ⟨j, h⟩ ↦ ⟨j, h.symm⟩⟩
            rw [heq, Finset.card_image_of_injective _ (fun _ _ h ↦ by injection h),
              Finset.card_univ, Fintype.card_fin]
          have hsumU : (∑ s : LowerV k Idx E L,
              if ∃ j : Fin (2 * k), s = .u j then (1 : ℝ) else 0) = (2 * k : ℝ) := by
            rw [Finset.sum_boole]
            exact_mod_cast hcardU
          rw [hsumU, hsum1, one_mul, div_eq_inv_mul]
    exact hle_sum.trans hsplit_sum
  calc ((algoAStar G k T R C_col).toOuterMeasure {out | ∃ v, out v = false}).toReal
      ≤ ((repeatLocalAlg C_col (algoAStarLightTrial G k thresh)).toOuterMeasure
          {out | ∃ v, out v = false}).toReal +
        ((repeatLocalAlg R oneIter).toOuterMeasure {out | ∃ v, out v = false}).toReal :=
        seqLocalAlg_someReject_le_add _ _
    _ ≤ 0 + (R : ℝ) * (oneIter.toOuterMeasure {out | ∃ v, out v = false}).toReal := by
        rw [hlight_zero]
        linarith [repeatLocalAlg_someReject_le_mul R oneIter]
    _ ≤ (R : ℝ) * (((2 * k : ℝ) / (n : ℝ)) + (C_col : ℝ) * q_heavy) := by
        rw [zero_add]
        exact mul_le_mul_of_nonneg_left honeIter_le (Nat.cast_nonneg R)

/-- Auxiliary asymptotic step: if `D ≥ n^{1/6}`, `D ≤ n`, `T(n) * log n / n^{1/6} → 0`,
and `R(n) ≤ C_R * n^{1 - 1/k}`, then the detection probability upper bound from
`algoAStar_detect_prob_le_baseLowerGraph` tends to `0`, hence falls below any `ε > 0`
(in particular `< 2 / 3`) for all sufficiently large `n`. -/
private lemma asymp_detect_bound_lt {k : ℕ} (hk : 6 ≤ k) {T R : ℕ → ℕ}
    (hT : Filter.Tendsto (fun n : ℕ ↦ (T n : ℝ) * Real.log (n : ℝ) / (n : ℝ) ^ (1 / 6 : ℝ))
      Filter.atTop (nhds 0))
    {C_R : ℝ} (hCR : 0 < C_R) (hR : ∀ n, (R n : ℝ) ≤ C_R * (n : ℝ) ^ (1 - 1 / (k : ℝ)))
    (C_col : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ n₀ : ℕ, ∀ n D : ℕ, n₀ ≤ n → 3 ≤ D → D ≤ n → (n : ℝ) ^ (1 / 6 : ℝ) ≤ (D : ℝ) →
      (R n : ℝ) * (((2 * k : ℝ) / (n : ℝ)) +
        (C_col : ℝ) * (2 * ((T n + 1 : ℝ) * (D : ℝ) ^ (T n) *
          (1 - ((2 * k : ℝ)⁻¹) ^ (k - 3)) ^ D))) < ε := by
  let r : ℝ := ((2 * k : ℝ)⁻¹) ^ (k - 3)
  have hr_pos : 0 < r := by positivity
  have hr_le_half : r ≤ 1 / 2 := by
    have hinv : (2 * k : ℝ)⁻¹ ≤ 1 / 2 := by
      rw [inv_eq_one_div]
      have hkR : (6 : ℝ) ≤ k := by exact_mod_cast hk
      exact one_div_le_one_div_of_le (by norm_num) (by linarith)
    calc r = ((2 * k : ℝ)⁻¹) ^ (k - 3) := rfl
      _ ≤ (1 / 2 : ℝ) ^ (k - 3) := pow_le_pow_left₀ (by positivity) hinv _
      _ ≤ (1 / 2 : ℝ) ^ 1 := pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
      _ = 1 / 2 := pow_one _
  -- 1. `T(n) * log n / n^{1/6} < r / 4` eventually.
  have hevT : ∀ᶠ n : ℕ in Filter.atTop,
      (T n : ℝ) * Real.log (n : ℝ) / (n : ℝ) ^ (1 / 6 : ℝ) < r / 4 :=
    hT.eventually (Iio_mem_nhds (by positivity))
  -- 2. `log n ≤ (r / 8) * n^{1/6}` eventually (from `isLittleO_log_rpow_atTop`).
  have hevLog : ∀ᶠ x : ℝ in Filter.atTop, Real.log x ≤ (r / 8) * x ^ (1 / 6 : ℝ) := by
    have ho := (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 6)).bound
      (by positivity : 0 < r / 8)
    filter_upwards [ho, Filter.eventually_ge_atTop (1 : ℝ)] with x hx hx1
    have h1 : Real.log x ≤ ‖Real.log x‖ := le_abs_self _
    have h2 : ‖x ^ (1 / 6 : ℝ)‖ = x ^ (1 / 6 : ℝ) :=
      Real.norm_of_nonneg (Real.rpow_nonneg (by linarith) _)
    rw [h2] at hx
    linarith
  have hevLogN : ∀ᶠ n : ℕ in Filter.atTop,
      Real.log (n : ℝ) ≤ (r / 8) * (n : ℝ) ^ (1 / 6 : ℝ) :=
    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually hevLog
  -- 3. `n^{1/k} > (4 * C_R * k) / ε` eventually, and `n^{1/6} ≥ max (4 / r) (8 / r * log(...))`.
  have h1k_pos : (0 : ℝ) < 1 / (k : ℝ) := by positivity
  have htend_1k : Filter.Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (1 / (k : ℝ))) Filter.atTop Filter.atTop :=
    (tendsto_rpow_atTop h1k_pos).comp tendsto_natCast_atTop_atTop
  have htend_16 : Filter.Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (1 / 6 : ℝ)) Filter.atTop Filter.atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 6)).comp tendsto_natCast_atTop_atTop
  have hev1 : ∀ᶠ n : ℕ in Filter.atTop, (4 * C_R * (k : ℝ)) / ε < (n : ℝ) ^ (1 / (k : ℝ)) :=
    htend_1k.eventually (Filter.eventually_gt_atTop _)
  let K2 : ℝ := C_R * ((C_col : ℝ) + 1)
  have hK2_pos : 0 < K2 := by positivity
  have hev2 : ∀ᶠ n : ℕ in Filter.atTop,
      max (4 / r) ((8 / r) * (Real.log (2 * K2 / ε) + 1)) < (n : ℝ) ^ (1 / 6 : ℝ) :=
    htend_16.eventually (Filter.eventually_gt_atTop _)
  have hevAll := (hevT.and hevLogN).and ((hev1.and hev2).and (Filter.eventually_ge_atTop 2))
  obtain ⟨n₀, hn₀⟩ := Filter.eventually_atTop.mp hevAll
  refine ⟨n₀, fun n D hn hD3 hDn hD6 ↦ ?_⟩
  obtain ⟨⟨hTn, hLogn⟩, ⟨h1k, h16⟩, hn2⟩ := hn₀ n hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hn16_pos : (0 : ℝ) < (n : ℝ) ^ (1 / 6 : ℝ) := Real.rpow_pos_of_pos hn_pos _
  -- First term: `R n * (2 * k / n) < ε / 2`.
  have hterm1 : (R n : ℝ) * ((2 * k : ℝ) / (n : ℝ)) < ε / 2 := by
    have hR_le := hR n
    have hpow_eq : (n : ℝ) ^ (1 - 1 / (k : ℝ)) / (n : ℝ) = ((n : ℝ) ^ (1 / (k : ℝ)))⁻¹ := by
      rw [Real.rpow_sub hn_pos, Real.rpow_one, div_div, mul_comm, ← div_div,
        div_self hn_pos.ne', one_div]
    have hstep1 : (R n : ℝ) * ((2 * k : ℝ) / (n : ℝ)) ≤
        (2 * C_R * (k : ℝ)) / (n : ℝ) ^ (1 / (k : ℝ)) := by
      calc (R n : ℝ) * ((2 * k : ℝ) / (n : ℝ))
          ≤ (C_R * (n : ℝ) ^ (1 - 1 / (k : ℝ))) * ((2 * k : ℝ) / (n : ℝ)) :=
            mul_le_mul_of_nonneg_right hR_le (by positivity)
        _ = (2 * C_R * (k : ℝ)) * ((n : ℝ) ^ (1 - 1 / (k : ℝ)) / (n : ℝ)) := by ring
        _ = (2 * C_R * (k : ℝ)) / (n : ℝ) ^ (1 / (k : ℝ)) := by rw [hpow_eq, ← div_eq_mul_inv]
    have hnk_pos : (0 : ℝ) < (n : ℝ) ^ (1 / (k : ℝ)) := Real.rpow_pos_of_pos hn_pos _
    have hstep2 : (2 * C_R * (k : ℝ)) / (n : ℝ) ^ (1 / (k : ℝ)) < ε / 2 := by
      rw [div_lt_iff₀ hnk_pos]
      have hmul := mul_lt_mul_of_pos_left h1k (by positivity : (0 : ℝ) < ε / 2)
      have hsimp : ε / 2 * (4 * C_R * (k : ℝ) / ε) = 2 * C_R * (k : ℝ) := by field_simp; ring
      linarith
    exact lt_of_le_of_lt hstep1 hstep2
  -- Second term: `R n * C_col * q_heavy < ε / 2`.
  have hTlogD : (T n : ℝ) * Real.log (n : ℝ) ≤ (r / 4) * (D : ℝ) := by
    have hlt := (div_lt_iff₀ hn16_pos).mp hTn
    have hle : (r / 4) * (n : ℝ) ^ (1 / 6 : ℝ) ≤ (r / 4) * (D : ℝ) :=
      mul_le_mul_of_nonneg_left hD6 (by positivity)
    linarith
  have hDlarge : 1 ≤ (r / 4) * (D : ℝ) := by
    have h1 : 4 / r < (D : ℝ) := lt_of_lt_of_le (lt_of_le_of_lt (le_max_left _ _) h16) hD6
    have hmul := mul_lt_mul_of_pos_left h1 (by positivity : (0 : ℝ) < r / 4)
    have hsimp : r / 4 * (4 / r) = 1 := by field_simp
    linarith
  have hexp_q : 2 * ((T n + 1 : ℝ) * (D : ℝ) ^ (T n) * (1 - r) ^ D) ≤
      Real.exp (-(r / 4) * (n : ℝ) ^ (1 / 6 : ℝ)) := by
    have h1 := exp_tail_bound hr_pos hr_le_half hD3 hDn hTlogD hDlarge
    have h2 : -(r / 4) * (D : ℝ) ≤ -(r / 4) * (n : ℝ) ^ (1 / 6 : ℝ) := by
      have := mul_le_mul_of_nonneg_left hD6 (by positivity : (0 : ℝ) ≤ r / 4)
      linarith
    exact h1.trans (Real.exp_le_exp.mpr h2)
  have hR_le_n : (R n : ℝ) ≤ C_R * (n : ℝ) := by
    have hpow_le : (n : ℝ) ^ (1 - 1 / (k : ℝ)) ≤ (n : ℝ) ^ (1 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ n))
        (sub_le_self 1 (by positivity))
    rw [Real.rpow_one] at hpow_le
    exact (hR n).trans (mul_le_mul_of_nonneg_left hpow_le hCR.le)
  have hterm2 : (R n : ℝ) * ((C_col : ℝ) * (2 * ((T n + 1 : ℝ) * (D : ℝ) ^ (T n) *
      (1 - r) ^ D))) < ε / 2 := by
    have h1 : (R n : ℝ) * ((C_col : ℝ) * (2 * ((T n + 1 : ℝ) * (D : ℝ) ^ (T n) *
        (1 - r) ^ D))) ≤
        K2 * ((n : ℝ) * Real.exp (-(r / 4) * (n : ℝ) ^ (1 / 6 : ℝ))) := by
      have hC : (C_col : ℝ) ≤ (C_col : ℝ) + 1 := by linarith
      have hnn : 0 ≤ 2 * ((T n + 1 : ℝ) * (D : ℝ) ^ (T n) * (1 - r) ^ D) := by
        have h1r : 0 ≤ 1 - r := by linarith
        positivity
      calc _ ≤ (C_R * (n : ℝ)) * (((C_col : ℝ) + 1) *
            Real.exp (-(r / 4) * (n : ℝ) ^ (1 / 6 : ℝ))) :=
            mul_le_mul hR_le_n (mul_le_mul hC hexp_q hnn (by positivity))
              (by positivity) (by positivity)
        _ = K2 * ((n : ℝ) * Real.exp (-(r / 4) * (n : ℝ) ^ (1 / 6 : ℝ))) := by
            dsimp only [K2]; ring
    have h2 : (n : ℝ) * Real.exp (-(r / 4) * (n : ℝ) ^ (1 / 6 : ℝ)) ≤
        Real.exp (-(r / 8) * (n : ℝ) ^ (1 / 6 : ℝ)) := by
      conv_lhs => arg 1; rw [← Real.exp_log hn_pos]
      rw [← Real.exp_add]
      exact Real.exp_le_exp.mpr (by linarith)
    have h3 : Real.exp (-(r / 8) * (n : ℝ) ^ (1 / 6 : ℝ)) < ε / (2 * K2) := by
      have hgt : (8 / r) * (Real.log (2 * K2 / ε) + 1) < (n : ℝ) ^ (1 / 6 : ℝ) :=
        lt_of_le_of_lt (le_max_right _ _) h16
      have hmul := mul_lt_mul_of_pos_left hgt (by positivity : (0 : ℝ) < r / 8)
      have hsimp : r / 8 * (8 / r * (Real.log (2 * K2 / ε) + 1)) =
          Real.log (2 * K2 / ε) + 1 := by field_simp
      have harg : -(r / 8) * (n : ℝ) ^ (1 / 6 : ℝ) < Real.log (ε / (2 * K2)) := by
        have hlog_inv : Real.log (ε / (2 * K2)) = -Real.log (2 * K2 / ε) := by
          rw [Real.log_div (by positivity) (by positivity),
            Real.log_div (by positivity) (by positivity)]
          ring
        linarith
      calc Real.exp (-(r / 8) * (n : ℝ) ^ (1 / 6 : ℝ))
          < Real.exp (Real.log (ε / (2 * K2))) := Real.exp_lt_exp.mpr harg
        _ = ε / (2 * K2) := Real.exp_log (by positivity)
    have h4 : K2 * Real.exp (-(r / 8) * (n : ℝ) ^ (1 / 6 : ℝ)) < ε / 2 := by
      have hmul := mul_lt_mul_of_pos_left h3 hK2_pos
      have hsimp : K2 * (ε / (2 * K2)) = ε / 2 := by field_simp
      linarith
    exact lt_of_le_of_lt (h1.trans (mul_le_mul_of_nonneg_left h2 hK2_pos.le)) h4
  calc (R n : ℝ) * (((2 * k : ℝ) / (n : ℝ)) +
        (C_col : ℝ) * (2 * ((T n + 1 : ℝ) * (D : ℝ) ^ (T n) * (1 - r) ^ D)))
      = (R n : ℝ) * ((2 * k : ℝ) / (n : ℝ)) +
        (R n : ℝ) * ((C_col : ℝ) * (2 * ((T n + 1 : ℝ) * (D : ℝ) ^ (T n) * (1 - r) ^ D))) := by
        ring
    _ < ε / 2 + ε / 2 := add_lt_add hterm1 hterm2
    _ = ε := add_halves ε

/-- **Theorem 1 (`theo:does-not-extend`, `main.tex:97`)**:
For every `k ≥ 6`, there exists an infinite family of finite graphs `(V_m, G_m, C_m)` (`m : ℕ`)
of unbounded order (`|V_m| → ∞`) such that:
1. Every graph `G_m` contains `C_m` as its **unique** `2k`-cycle, `C_m` is heavy (under degree
   threshold `|V_m|^{1/k}`), and `G_m` contains no light `2k`-cycle.
2. For every threshold function `T : ℕ → ℕ` with `T(n) = o(n^{1/6} / log n)`, every iteration
   schedule `R : ℕ → ℕ` with `R(n) = O(n^{1 - 1/k})`, every color-coding repetition count `C_col`,
   and every target probability `ε > 0` (in particular `ε = 2 / 3`), for all sufficiently large
   `m` (and hence in infinitely many graphs of the family), the threshold-based algorithm
   `algoAStar` fails to detect `C_m` (its rejection probability is `< ε`, hence `< 2 / 3`). -/
theorem theo_does_not_extend {k : ℕ} (hk : 6 ≤ k) [NeZero (2 * k)] :
    ∃ (V : ℕ → Type) (_ : ∀ m, Fintype (V m)) (_ : ∀ m, DecidableEq (V m))
      (_ : ∀ m, Nonempty (V m))
      (G : ∀ m, SimpleGraph (V m)) (_ : ∀ m, DecidableRel (G m).Adj)
      (C : ∀ m, SimpleGraph.Copy (SimpleGraph.cycleGraph (2 * k)) (G m)),
      (∀ M : ℕ, ∃ m : ℕ, M ≤ Fintype.card (V m)) ∧
      (∀ m,
        (∀ f : SimpleGraph.Copy (SimpleGraph.cycleGraph (2 * k)) (G m),
          Set.range f = Set.range (C m)) ∧
        IsHeavyCycle (G m) ((Fintype.card (V m) : ℝ) ^ (1 / (k : ℝ))) (C m) ∧
        (∀ f : SimpleGraph.Copy (SimpleGraph.cycleGraph (2 * k)) (G m),
          ¬ IsLightCycle (G m) ((Fintype.card (V m) : ℝ) ^ (1 / (k : ℝ))) f)) ∧
      (∀ (T R : ℕ → ℕ),
        Filter.Tendsto (fun n : ℕ ↦ (T n : ℝ) * Real.log (n : ℝ) / (n : ℝ) ^ (1 / 6 : ℝ))
          Filter.atTop (nhds 0) →
        (∃ C_R : ℝ, 0 < C_R ∧ ∀ n, (R n : ℝ) ≤ C_R * (n : ℝ) ^ (1 - 1 / (k : ℝ))) →
        ∀ (C_col : ℕ) {ε : ℝ}, 0 < ε →
        ∃ m₀ : ℕ, ∀ m ≥ m₀,
          ((algoAStar (G m) k (fun _ ↦ T (Fintype.card (V m)))
            (R (Fintype.card (V m))) C_col).toOuterMeasure
              {out | ∃ v, out v = false}).toReal < ε) := by
  classical
  by_cases hk6 : k = 6
  · subst hk6
    -- `k = 6`: index by primes `p_m ≥ m + 5` via `Nat.exists_infinite_primes`.
    let pSeq : ℕ → ℕ := fun m ↦ Classical.choose (Nat.exists_infinite_primes (m + 5))
    have hpSeq_ge : ∀ m, m + 5 ≤ pSeq m := fun m ↦
      (Classical.choose_spec (Nat.exists_infinite_primes (m + 5))).1
    have hpSeq_prime : ∀ m, Nat.Prime (pSeq m) := fun m ↦
      (Classical.choose_spec (Nat.exists_infinite_primes (m + 5))).2
    refine ⟨fun m ↦ GraphG6V (pSeq m),
      fun m ↦ have : NeZero (pSeq m) := ⟨(hpSeq_prime m).ne_zero⟩; inferInstance,
      fun m ↦ inferInstance, fun m ↦ inferInstance,
      fun m ↦ graphG6 (pSeq m), fun m ↦ inferInstance,
      fun m ↦ graphG6Cycle (pSeq m), ?_, ?_, ?_⟩
    · intro M
      refine ⟨M, ?_⟩
      dsimp only
      have : NeZero (pSeq M) := ⟨(hpSeq_prime M).ne_zero⟩
      obtain ⟨hlo, _⟩ := card_graphG6V_bounds (hpSeq_prime M).two_le
      have hge : M ≤ pSeq M := by have := hpSeq_ge M; omega
      have hpow : pSeq M ≤ (pSeq M) ^ 5 := le_self_pow₀ (by have := hpSeq_ge M; omega) (by omega)
      omega
    · intro m
      have : NeZero (pSeq m) := ⟨(hpSeq_prime m).ne_zero⟩
      exact lem_G6_unique_heavy (hpSeq_prime m)
    · intro T R hT ⟨C_R, hCR, hR⟩ C_col ε hε
      obtain ⟨n₀, hn₀⟩ := asymp_detect_bound_lt (k := 6) le_rfl hT hCR hR C_col hε
      refine ⟨n₀, fun m hm ↦ ?_⟩
      let d := pSeq m
      have hd_ge5 : 5 ≤ d := by have := hpSeq_ge m; omega
      have hd_prime : Nat.Prime d := hpSeq_prime m
      have : NeZero d := ⟨hd_prime.ne_zero⟩
      obtain ⟨hn_lo, hn_hi⟩ := card_graphG6V_bounds hd_prime.two_le
      set n := Fintype.card (GraphG6V d)
      have hn_ge : n₀ ≤ n := by
        have hm_le_d : m ≤ d := by have := hpSeq_ge m; omega
        have hd_pow : d ≤ d ^ 5 := le_self_pow₀ (by omega) (by omega)
        omega
      have hd_le_n : d ≤ n := by
        have hd_pow : d ≤ d ^ 5 := le_self_pow₀ (by omega) (by omega)
        omega
      have hn16_le_d : (n : ℝ) ^ (1 / 6 : ℝ) ≤ (d : ℝ) := by
        have h1 : (n : ℝ) ≤ (d : ℝ) ^ (6 : ℕ) := by
          have : n ≤ d ^ 6 := by
            calc n ≤ 4 * d ^ 5 := hn_hi
              _ ≤ d * d ^ 5 := Nat.mul_le_mul_right _ (by omega)
              _ = d ^ 6 := by ring
          exact_mod_cast this
        rw [← Real.rpow_natCast] at h1
        have hle := Real.rpow_le_rpow (Nat.cast_nonneg n) h1 (by norm_num : (0 : ℝ) ≤ 1 / 6)
        rw [← Real.rpow_mul (by positivity)] at hle
        norm_num at hle
        exact hle
      have hC4 : (6 : ℕ) = 6 → ∀ p₁ p₂ q₁ q₂ : ZMod d × ZMod d, p₁ ≠ p₂ → q₁ ≠ q₂ →
          affineAdj d p₁ q₁ → affineAdj d p₁ q₂ → affineAdj d p₂ q₁ → ¬ affineAdj d p₂ q₂ :=
        fun _ p₁ p₂ q₁ q₂ hpne hqne h11 h12 h21 h22 ↦
          affineAdj_no_c4 hd_prime p₁ p₂ q₁ q₂ hpne hqne h11 h12 h21 h22
      have hthresh : (n : ℝ) ^ (1 / (6 : ℝ)) < ((d * d : ℕ) + 2 : ℝ) := by
        have hlt := rpow_inv_lt_of_lt_pow (by omega : 1 ≤ 6) (card_graphG6V_lt_pow hd_prime.two_le)
        simpa [n, Nat.cast_add, Nat.cast_ofNat] using hlt
      have hthresh_u0 : (n : ℝ) ^ (1 / (6 : ℝ)) < (Fintype.card (ZMod d × ZMod d) + 2 : ℝ) := by
        have hIdx : Fintype.card (ZMod d × ZMod d) = d * d := by
          simp [Fintype.card_prod, ZMod.card]
        simpa [hIdx] using hthresh
      have hprob := algoAStar_detect_prob_le_baseLowerGraph (k := 6) (hk := le_rfl)
        (affineSwap d) (affineSwap_involutive d) (affineAdj_swap_iff d)
        hC4 hd_prime.one_le (fun p ↦ affineAdj_card_right p) hthresh hthresh_u0
        (fun _ ↦ T n) (R n) C_col
      exact lt_of_le_of_lt hprob (hn₀ n d hn_ge (by omega) hd_le_n hn16_le_d)
  · -- `k ≥ 7`: use `G_k(m + k)`.
    have hk7 : 7 ≤ k := by omega
    refine ⟨fun m ↦ GraphGkV k (m + k), fun m ↦ inferInstance, fun m ↦ inferInstance,
      fun m ↦ inferInstance, fun m ↦ graphGk k hk7 (m + k), fun m ↦ inferInstance,
      fun m ↦ graphGkCycle k hk7 (m + k), ?_, ?_, ?_⟩
    · intro M
      refine ⟨M, ?_⟩
      dsimp only
      obtain ⟨hlo, _⟩ := card_graphGkV_bounds hk7 (by omega : k ≤ M + k)
      have hpow : M + k ≤ (M + k) ^ 3 := le_self_pow₀ (by omega) (by omega)
      omega
    · intro m
      exact lem_Cstar_unique hk7 (by omega)
    · intro T R hT ⟨C_R, hCR, hR⟩ C_col ε hε
      obtain ⟨n₀, hn₀⟩ := asymp_detect_bound_lt hk hT hCR hR C_col hε
      refine ⟨n₀, fun m hm ↦ ?_⟩
      set N := m + k
      obtain ⟨hn_lo, hn_hi⟩ := card_graphGkV_bounds hk7 (by omega : k ≤ N)
      set n := Fintype.card (GraphGkV k N)
      have hn_ge : n₀ ≤ n := by
        have hpow : N ≤ N ^ 3 := le_self_pow₀ (by omega) (by omega)
        omega
      have hN_le_n : N ≤ n := by
        have hpow : N ≤ N ^ 3 := le_self_pow₀ (by omega) (by omega)
        omega
      have hn16_le_N : (n : ℝ) ^ (1 / 6 : ℝ) ≤ (N : ℝ) := by
        have h1 : (n : ℝ) ≤ (N : ℝ) ^ (6 : ℕ) := by
          have hN3_le : 4 ≤ N ^ 3 := by
            have : 7 ^ 3 ≤ N ^ 3 := Nat.pow_le_pow_left (by omega) 3
            omega
          have : n ≤ N ^ 6 := by
            calc n ≤ 4 * N ^ 3 := hn_hi
              _ ≤ N ^ 3 * N ^ 3 := Nat.mul_le_mul_right _ hN3_le
              _ = N ^ 6 := by ring
          exact_mod_cast this
        rw [← Real.rpow_natCast] at h1
        have hle := Real.rpow_le_rpow (Nat.cast_nonneg n) h1 (by norm_num : (0 : ℝ) ≤ 1 / 6)
        rw [← Real.rpow_mul (by positivity)] at hle
        norm_num at hle
        exact hle
      have hthresh : (n : ℝ) ^ (1 / (k : ℝ)) < (N + 2 : ℝ) := by
        have hlt := rpow_inv_lt_of_lt_pow (by omega : 1 ≤ k)
          (card_graphGkV_lt_pow (N := N) hk7 (by omega))
        simpa [n, Nat.cast_add, Nat.cast_ofNat] using hlt
      have hthresh_u0 : (n : ℝ) ^ (1 / (k : ℝ)) < (Fintype.card (Fin N) + 2 : ℝ) := by
        simpa [Fintype.card_fin] using hthresh
      have hprob := algoAStar_detect_prob_le_baseLowerGraph (k := k) (hk := hk)
        (Equiv.refl (Fin N)) (fun _ ↦ rfl) (fun _ _ ↦ Iff.rfl) (fun h6 ↦ by omega)
        (by omega : 1 ≤ N) (fun _ ↦ by simp) hthresh hthresh_u0
        (fun _ ↦ T n) (R n) C_col
      exact lt_of_le_of_lt hprob (hn₀ n N hn_ge (by omega) hN_le_n hn16_le_N)

end Theorem1

end

end Papers.arxiv_2304_02360
