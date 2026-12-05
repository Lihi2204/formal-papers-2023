module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Davide Bilò, Keerti Choudhary, Sarel Cohen,
   Tobias Friedrich, Simon Krogmann, Martin Schirneck, "Compact Distance Oracles with Large
   Sensitivity and Low Stretch", arXiv:2304.14184, https://arxiv.org/abs/2304.14184. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Nat.Log
public import Papers.arxiv_2304_14184.RTZSpanner

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Deterministic Spanner-Compatible Distance Oracle with $O(\log k)$ Query Time

Binary-search $O(\log k)$-step query algorithm and capped-$k'$ $O(\log \log n)$-step distance
oracle built on top of the deterministic Roditty–Thorup–Zwick hierarchy and cluster-tree spanner
in `RTZSpanner.lean`.

## Main definitions

* `Papers.arxiv_2304_14184.rtzJumpIdx`: precomputed convex-slope jump table of size $O(kn)$.
* `Papers.arxiv_2304_14184.rtzQueryTimed`, `rtzQuery`: step-counted $O(\log k)$-step
  $(2k - 1)$-approximate distance oracle compatible with `rtzSpanner`.
* `Papers.arxiv_2304_14184.rtzSpace`, `rtzPreprocCost`: exact storage and preprocessing
  operation counts.
* `Papers.arxiv_2304_14184.kCap`, `cappedSpanner`, `cappedQueryTimed`, `cappedQuery`,
  `cappedSpace`, `cappedPreprocCost`: capped-$k'$ variant with $O(\log \log n)$ query steps.

## Main results

* `Papers.arxiv_2304_14184.rtz_compatible`: `IsCompatibleSpannerOracle G w (2k - 1) S D`.
* `Papers.arxiv_2304_14184.rtzQueryTimed_steps_le`: at most $4(\lceil \log_2 k\rceil + 1)$
  lookup steps.
* `Papers.arxiv_2304_14184.capped_compatible`, `cappedSpanner_edgeCard_le`, `cappedSpace_le`,
  `cappedQueryTimed_steps_le`, `cappedPreprocCost_le`: finite-$n$ guarantees used by Theorems 1–2
  and Corollary 1.
-/

public section

open scoped NNReal ENNReal

namespace Papers.arxiv_2304_14184

universe u

variable {V : Type u} [Fintype V]

/-! ### Two-level probe and precomputed jump table -/

private noncomputable def rtzProbe (G : SimpleGraph V) (w : V → V → ℝ≥0) (k : ℕ)
    (u v : V) (j : ℕ) : Option ℝ≥0∞ := by
  classical
  exact if j < k ∧ rtzDist G w k j u < ⊤ ∧ rtzWitness G w k j u ∈ rtzBunch G w k v then
    some (rtzDist G w k j u + wdist G w v (rtzWitness G w k j u))
  else if j + 1 < k ∧ rtzDist G w k (j + 1) v < ⊤ ∧
      rtzWitness G w k (j + 1) v ∈ rtzBunch G w k u then
    some (rtzDist G w k (j + 1) v + wdist G w u (rtzWitness G w k (j + 1) v))
  else none

private theorem wdist_rtzSpanner_le_of_probe_some {G : SimpleGraph V} {w : V → V → ℝ≥0}
    (hw : IsPosWeight G w) {k : ℕ} (hk : 1 ≤ k) {u v : V} {j : ℕ} {ans : ℝ≥0∞}
    (hprobe : rtzProbe G w k u v j = some ans) :
    wdist (rtzSpanner G w k) w u v ≤ ans := by
  classical
  unfold rtzProbe at hprobe
  split_ifs at hprobe with h1 h2
  · cases hprobe
    obtain ⟨_, hdist, hbu⟩ := rtzWitness_spec hk h1.1 h1.2.1
    rw [← hdist]
    exact wdist_rtzSpanner_le_of_common_bunch hw hbu h1.2.2
  · cases hprobe
    obtain ⟨_, hdist, hbv⟩ := rtzWitness_spec hk h2.1 h2.2.1
    rw [← hdist, add_comm]
    exact wdist_rtzSpanner_le_of_common_bunch hw h2.2.2 hbv

private theorem rtzDist_succ_le_of_not_mem_bunch {G : SimpleGraph V} {w : V → V → ℝ≥0}
    (hw : IsPosWeight G w) {k i : ℕ} (hk : 1 ≤ k) (hi : i < k) (u v : V)
    (hnot : ¬ (rtzDist G w k i u < ⊤ ∧ rtzWitness G w k i u ∈ rtzBunch G w k v)) :
    rtzDist G w k (i + 1) v ≤ rtzDist G w k i u + wdist G w u v := by
  by_cases hfin : rtzDist G w k i u < ⊤
  · have hnotB : rtzWitness G w k i u ∉ rtzBunch G w k v := fun h ↦ hnot ⟨hfin, h⟩
    obtain ⟨hmemA, hdist, _⟩ := rtzWitness_spec hk hi hfin
    have hnotBi : ¬ (wdist G w v (rtzWitness G w k i u) < rtzDist G w k (i + 1) v) :=
      fun hlt ↦ hnotB (mem_rtzBunch_iff.mpr ⟨i, hi, hmemA, hlt⟩)
    push Not at hnotBi
    calc rtzDist G w k (i + 1) v
        ≤ wdist G w v (rtzWitness G w k i u) := hnotBi
      _ ≤ wdist G w v u + wdist G w u (rtzWitness G w k i u) := wdist_triangle G w _ _ _
      _ = rtzDist G w k i u + wdist G w u v := by rw [hdist, wdist_comm hw.symm v u, add_comm]
  · have htop : rtzDist G w k i u = ⊤ := top_le_iff.mp (le_of_not_gt hfin)
    rw [htop, top_add]; exact le_top

private theorem rtzProbe_some_le {G : SimpleGraph V} {w : V → V → ℝ≥0}
    (hw : IsPosWeight G w) {k : ℕ} (hk : 1 ≤ k) {u v : V} {j : ℕ} {ans : ℝ≥0∞}
    (hprobe : rtzProbe G w k u v j = some ans)
    (hrj : rtzDist G w k j u ≤ (j : ℝ≥0∞) * wdist G w u v) :
    ans ≤ ((2 * k - 1 : ℕ) : ℝ≥0∞) * wdist G w u v := by
  classical
  set Δ := wdist G w u v
  unfold rtzProbe at hprobe
  split_ifs at hprobe with h1 h2
  · cases hprobe
    obtain ⟨_, hdist, _⟩ := rtzWitness_spec hk h1.1 h1.2.1
    have htri : wdist G w v (rtzWitness G w k j u) ≤ Δ + rtzDist G w k j u := by
      calc wdist G w v (rtzWitness G w k j u)
          ≤ wdist G w v u + wdist G w u (rtzWitness G w k j u) := wdist_triangle G w _ _ _
        _ = Δ + rtzDist G w k j u := by rw [wdist_comm hw.symm v u, hdist]
    have hcoeff : ((2 * j + 1 : ℕ) : ℝ≥0∞) ≤ ((2 * k - 1 : ℕ) : ℝ≥0∞) := by
      exact_mod_cast (by omega : 2 * j + 1 ≤ 2 * k - 1)
    calc rtzDist G w k j u + wdist G w v (rtzWitness G w k j u)
        ≤ rtzDist G w k j u + (Δ + rtzDist G w k j u) := add_le_add_right htri _
      _ ≤ (j : ℝ≥0∞) * Δ + (Δ + (j : ℝ≥0∞) * Δ) := add_le_add hrj (add_le_add_right hrj Δ)
      _ = ((2 * j + 1 : ℕ) : ℝ≥0∞) * Δ := by push_cast; ring
      _ ≤ ((2 * k - 1 : ℕ) : ℝ≥0∞) * Δ := mul_le_mul_left hcoeff Δ
  · cases hprobe
    obtain ⟨_, hdist, _⟩ := rtzWitness_spec hk h2.1 h2.2.1
    have hnot1 : ¬ (rtzDist G w k j u < ⊤ ∧ rtzWitness G w k j u ∈ rtzBunch G w k v) :=
      fun h ↦ h1 ⟨by omega, h⟩
    have hrj1 : rtzDist G w k (j + 1) v ≤ ((j + 1 : ℕ) : ℝ≥0∞) * Δ := by
      calc rtzDist G w k (j + 1) v
          ≤ rtzDist G w k j u + Δ :=
            rtzDist_succ_le_of_not_mem_bunch hw hk (by omega) u v hnot1
        _ ≤ (j : ℝ≥0∞) * Δ + Δ := add_le_add_left hrj Δ
        _ = ((j + 1 : ℕ) : ℝ≥0∞) * Δ := by push_cast; ring
    have htri : wdist G w u (rtzWitness G w k (j + 1) v) ≤ Δ + rtzDist G w k (j + 1) v := by
      calc wdist G w u (rtzWitness G w k (j + 1) v)
          ≤ Δ + wdist G w v (rtzWitness G w k (j + 1) v) := wdist_triangle G w _ _ _
        _ = Δ + rtzDist G w k (j + 1) v := by rw [hdist]
    have hcoeff : ((2 * j + 3 : ℕ) : ℝ≥0∞) ≤ ((2 * k - 1 : ℕ) : ℝ≥0∞) := by
      exact_mod_cast (by omega : 2 * j + 3 ≤ 2 * k - 1)
    calc rtzDist G w k (j + 1) v + wdist G w u (rtzWitness G w k (j + 1) v)
        ≤ rtzDist G w k (j + 1) v + (Δ + rtzDist G w k (j + 1) v) := add_le_add_right htri _
      _ ≤ ((j + 1 : ℕ) : ℝ≥0∞) * Δ + (Δ + ((j + 1 : ℕ) : ℝ≥0∞) * Δ) :=
          add_le_add hrj1 (add_le_add_right hrj1 Δ)
      _ = ((2 * j + 3 : ℕ) : ℝ≥0∞) * Δ := by push_cast; ring
      _ ≤ ((2 * k - 1 : ℕ) : ℝ≥0∞) * Δ := mul_le_mul_left hcoeff Δ

private theorem rtzProbe_none_bounds {G : SimpleGraph V} {w : V → V → ℝ≥0}
    (hw : IsPosWeight G w) {k : ℕ} (hk : 1 ≤ k) {u v : V} {j : ℕ} (hj : j < k)
    (hprobe : rtzProbe G w k u v j = none) :
    rtzDist G w k (j + 2) u ≤ rtzDist G w k j u + 2 * wdist G w u v ∧
      (rtzDist G w k j u < ⊤ → wdist G w u v < ⊤ → j + 2 < k) := by
  classical
  set Δ := wdist G w u v
  unfold rtzProbe at hprobe
  have hnot1 : ¬ (j < k ∧ rtzDist G w k j u < ⊤ ∧ rtzWitness G w k j u ∈ rtzBunch G w k v) := by
    intro h; simp only [h] at hprobe; cases hprobe
  have hnot2 : ¬ (j + 1 < k ∧ rtzDist G w k (j + 1) v < ⊤ ∧
      rtzWitness G w k (j + 1) v ∈ rtzBunch G w k u) := by
    intro h; simp only [hnot1, h, ↓reduceIte] at hprobe; cases hprobe
  have hrj1 : rtzDist G w k (j + 1) v ≤ rtzDist G w k j u + Δ :=
    rtzDist_succ_le_of_not_mem_bunch hw hk hj u v (fun h ↦ hnot1 ⟨hj, h⟩)
  by_cases hj1 : j + 1 < k
  · have hrj2 : rtzDist G w k (j + 2) u ≤ rtzDist G w k (j + 1) v + Δ := by
      have h' := rtzDist_succ_le_of_not_mem_bunch hw hk hj1 v u (fun h ↦ hnot2 ⟨hj1, h⟩)
      rwa [wdist_comm hw.symm v u] at h'
    have hstep : rtzDist G w k (j + 2) u ≤ rtzDist G w k j u + 2 * Δ := by
      calc rtzDist G w k (j + 2) u
          ≤ rtzDist G w k (j + 1) v + Δ := hrj2
        _ ≤ (rtzDist G w k j u + Δ) + Δ := add_le_add_left hrj1 Δ
        _ = rtzDist G w k j u + 2 * Δ := by rw [two_mul, add_assoc]
    refine ⟨hstep, fun hfin hΔ ↦ ?_⟩
    by_contra hge
    have htop : rtzDist G w k (j + 2) u = ⊤ := rtzDist_eq_top_of_ge hk (by omega) u
    rw [htop] at hstep
    have hfin_rhs : rtzDist G w k j u + 2 * Δ < ⊤ :=
      ENNReal.add_lt_top.mpr ⟨hfin, ENNReal.mul_lt_top ENNReal.ofNat_lt_top hΔ⟩
    exact (ne_of_lt hfin_rhs) (top_le_iff.mp hstep)
  · have hfin_contra : rtzDist G w k j u < ⊤ → Δ < ⊤ → False := by
      intro hfin hΔ
      have htop_v : rtzDist G w k (j + 1) v = ⊤ := rtzDist_eq_top_of_ge hk (by omega) v
      obtain ⟨hmemA, hdist, _⟩ := rtzWitness_spec hk hj hfin
      have hlt_v : wdist G w v (rtzWitness G w k j u) < rtzDist G w k (j + 1) v := by
        rw [htop_v]
        calc wdist G w v (rtzWitness G w k j u)
            ≤ wdist G w v u + wdist G w u (rtzWitness G w k j u) := wdist_triangle G w _ _ _
          _ = Δ + rtzDist G w k j u := by rw [wdist_comm hw.symm v u, hdist]
          _ < ⊤ := ENNReal.add_lt_top.mpr ⟨hΔ, hfin⟩
      exact hnot1 ⟨hj, hfin, mem_rtzBunch_iff.mpr ⟨j, hj, hmemA, hlt_v⟩⟩
    refine ⟨?_, fun hfin hΔ ↦ (hfin_contra hfin hΔ).elim⟩
    by_cases hfin : rtzDist G w k j u < ⊤
    · by_cases hΔ : Δ < ⊤
      · exact (hfin_contra hfin hΔ).elim
      · have htop : Δ = ⊤ := top_le_iff.mp (le_of_not_gt hΔ)
        rw [htop, ENNReal.mul_top (by norm_num), add_top]; exact le_top
    · have htop : rtzDist G w k j u = ⊤ := top_le_iff.mp (le_of_not_gt hfin)
      rw [htop, top_add]; exact le_top

/-- Precomputed jump index `rtzJumpIdx u q` for `1 ≤ q`, `2 * q < k`: the smallest `t ≥ q` with
`2 * t < k` where either `2 * t + 2 ≥ k` or the discrete slope exceeds `r_{2q}(u) / q`. -/
noncomputable def rtzJumpIdx (G : SimpleGraph V) (w : V → V → ℝ≥0) (k : ℕ)
    (u : V) (q : ℕ) : ℕ := by
  classical
  exact if h : 2 * q < k then
    let P : ℕ → Prop := fun t ↦
      q ≤ t ∧ 2 * t < k ∧
        (k ≤ 2 * t + 2 ∨
          ((2 * q : ℕ) : ℝ≥0∞) * rtzDist G w k (2 * t) u + 2 * rtzDist G w k (2 * q) u <
            ((2 * q : ℕ) : ℝ≥0∞) * rtzDist G w k (2 * t + 2) u)
    have hex : ∃ t, P t := ⟨(k - 1) / 2, by omega, by omega, Or.inl (by omega)⟩
    Nat.find hex
  else q

private theorem rtzJumpIdx_spec (G : SimpleGraph V) (w : V → V → ℝ≥0) {k : ℕ}
    (u : V) {q : ℕ} (hqk : 2 * q < k) :
    let t := rtzJumpIdx G w k u q
    q ≤ t ∧ 2 * t < k ∧
      (k ≤ 2 * t + 2 ∨
        ((2 * q : ℕ) : ℝ≥0∞) * rtzDist G w k (2 * t) u + 2 * rtzDist G w k (2 * q) u <
          ((2 * q : ℕ) : ℝ≥0∞) * rtzDist G w k (2 * t + 2) u) ∧
      ((2 * q : ℕ) : ℝ≥0∞) * rtzDist G w k (2 * t) u ≤
        ((2 * t : ℕ) : ℝ≥0∞) * rtzDist G w k (2 * q) u := by
  classical
  let P : ℕ → Prop := fun t ↦
    q ≤ t ∧ 2 * t < k ∧
      (k ≤ 2 * t + 2 ∨
        ((2 * q : ℕ) : ℝ≥0∞) * rtzDist G w k (2 * t) u + 2 * rtzDist G w k (2 * q) u <
          ((2 * q : ℕ) : ℝ≥0∞) * rtzDist G w k (2 * t + 2) u)
  have hex : ∃ t, P t := ⟨(k - 1) / 2, by omega, by omega, Or.inl (by omega)⟩
  have hdef : rtzJumpIdx G w k u q = Nat.find hex := by
    unfold rtzJumpIdx; simp only [hqk, ↓reduceDIte]
  set t := Nat.find hex
  have hPt : P t := Nat.find_spec hex
  rw [hdef]
  refine ⟨hPt.1, hPt.2.1, hPt.2.2, ?_⟩
  have htele : ∀ r : ℕ, q + r ≤ t →
      ((2 * q : ℕ) : ℝ≥0∞) * rtzDist G w k (2 * (q + r)) u ≤
        ((2 * (q + r) : ℕ) : ℝ≥0∞) * rtzDist G w k (2 * q) u := by
    intro r
    induction r with
    | zero => intro _; simp
    | succ r ih =>
      intro hle
      have hlt_t : q + r < t := by omega
      have hnotP : ¬ P (q + r) := Nat.find_min hex hlt_t
      have hqr_lt : 2 * (q + r) < k := by have := hPt.2.1; omega
      have hstep_le : ((2 * q : ℕ) : ℝ≥0∞) * rtzDist G w k (2 * (q + r) + 2) u ≤
          ((2 * q : ℕ) : ℝ≥0∞) * rtzDist G w k (2 * (q + r)) u + 2 * rtzDist G w k (2 * q) u := by
        by_contra hgt
        push Not at hgt
        exact hnotP ⟨by omega, hqr_lt, Or.inr hgt⟩
      have hprev := ih (by omega)
      have heq_idx : 2 * (q + (r + 1)) = 2 * (q + r) + 2 := by omega
      rw [heq_idx]
      calc ((2 * q : ℕ) : ℝ≥0∞) * rtzDist G w k (2 * (q + r) + 2) u
          ≤ ((2 * q : ℕ) : ℝ≥0∞) * rtzDist G w k (2 * (q + r)) u + 2 * rtzDist G w k (2 * q) u :=
            hstep_le
        _ ≤ ((2 * (q + r) : ℕ) : ℝ≥0∞) * rtzDist G w k (2 * q) u + 2 * rtzDist G w k (2 * q) u :=
            add_le_add_left hprev _
        _ = ((2 * (q + r) + 2 : ℕ) : ℝ≥0∞) * rtzDist G w k (2 * q) u := by push_cast; ring
  have hfinal := htele (t - q) (by omega)
  have ht_eq : q + (t - q) = t := by omega
  simpa [ht_eq] using hfinal

/-! ### Binary-search $O(\log k)$-step query -/

private noncomputable def rtzBinSearch (G : SimpleGraph V) (w : V → V → ℝ≥0) (k : ℕ)
    (u v : V) : ℕ → ℕ → ℕ → ℝ≥0∞ → ℕ → ℝ≥0∞ × ℕ
  | 0, lo, _, best, steps =>
    match rtzProbe G w k u v (2 * lo) with
    | some ans => (min best ans, steps + 2)
    | none => (best, steps + 2)
  | fuel + 1, lo, hi, best, steps =>
    if hi ≤ lo + 1 then
      match rtzProbe G w k u v (2 * lo) with
      | some ans => (min best ans, steps + 2)
      | none => (best, steps + 2)
    else if rtzDist G w k (2 * ((lo + hi) / 2)) u = ⊤ then
      rtzBinSearch G w k u v fuel lo ((lo + hi) / 2) best (steps + 1)
    else
      match rtzProbe G w k u v (2 * rtzJumpIdx G w k u ((lo + hi) / 2)) with
      | some ans =>
        rtzBinSearch G w k u v fuel lo ((lo + hi) / 2) (min best ans) (steps + 3)
      | none =>
        rtzBinSearch G w k u v fuel ((lo + hi) / 2) hi best (steps + 3)

private theorem rtzBinSearch_steps_le (G : SimpleGraph V) (w : V → V → ℝ≥0) (k : ℕ)
    (u v : V) (fuel lo hi : ℕ) (best : ℝ≥0∞) (steps : ℕ) :
    (rtzBinSearch G w k u v fuel lo hi best steps).2 ≤ steps + 3 * fuel + 2 := by
  induction fuel generalizing lo hi best steps with
  | zero =>
    unfold rtzBinSearch
    cases rtzProbe G w k u v (2 * lo) <;> simp
  | succ fuel ih =>
    unfold rtzBinSearch
    split_ifs
    · cases rtzProbe G w k u v (2 * lo) <;> simp
    · exact (ih lo ((lo + hi) / 2) best (steps + 1)).trans (by omega)
    · cases rtzProbe G w k u v (2 * rtzJumpIdx G w k u ((lo + hi) / 2)) with
      | some ans => exact (ih lo ((lo + hi) / 2) (min best ans) (steps + 3)).trans (by omega)
      | none => exact (ih ((lo + hi) / 2) hi best (steps + 3)).trans (by omega)

private theorem rtzBinSearch_lower {G : SimpleGraph V} {w : V → V → ℝ≥0}
    (hw : IsPosWeight G w) {k : ℕ} (hk : 1 ≤ k) (u v : V)
    (fuel lo hi : ℕ) (best : ℝ≥0∞) (steps : ℕ)
    (hbest : wdist (rtzSpanner G w k) w u v ≤ best) :
    wdist (rtzSpanner G w k) w u v ≤ (rtzBinSearch G w k u v fuel lo hi best steps).1 := by
  induction fuel generalizing lo hi best steps with
  | zero =>
    unfold rtzBinSearch
    cases h : rtzProbe G w k u v (2 * lo) with
    | none => exact hbest
    | some ans => exact le_min hbest (wdist_rtzSpanner_le_of_probe_some hw hk h)
  | succ fuel ih =>
    unfold rtzBinSearch
    split_ifs
    · cases h : rtzProbe G w k u v (2 * lo) with
      | none => exact hbest
      | some ans => exact le_min hbest (wdist_rtzSpanner_le_of_probe_some hw hk h)
    · exact ih lo ((lo + hi) / 2) best (steps + 1) hbest
    · cases h : rtzProbe G w k u v (2 * rtzJumpIdx G w k u ((lo + hi) / 2)) with
      | none => exact ih ((lo + hi) / 2) hi best (steps + 3) hbest
      | some ans =>
        exact ih lo ((lo + hi) / 2) (min best ans) (steps + 3)
          (le_min hbest (wdist_rtzSpanner_le_of_probe_some hw hk h))

private theorem rtzBinSearch_upper {G : SimpleGraph V} {w : V → V → ℝ≥0}
    (hw : IsPosWeight G w) {k : ℕ} (hk : 1 ≤ k) (u v : V)
    (hΔ : wdist G w u v < ⊤)
    (fuel lo hi : ℕ) (best : ℝ≥0∞) (steps : ℕ)
    (hlo_lt : lo < hi) (hhi_le : hi ≤ (k + 1) / 2)
    (hspan : hi - lo ≤ 2 ^ fuel)
    (hinv_lo : rtzDist G w k (2 * lo) u ≤ ((2 * lo : ℕ) : ℝ≥0∞) * wdist G w u v)
    (hinv_hi : best ≤ ((2 * k - 1 : ℕ) : ℝ≥0∞) * wdist G w u v ∨
      ((2 * hi : ℕ) : ℝ≥0∞) * wdist G w u v < rtzDist G w k (2 * hi) u) :
    (rtzBinSearch G w k u v fuel lo hi best steps).1 ≤
      ((2 * k - 1 : ℕ) : ℝ≥0∞) * wdist G w u v := by
  set Δ := wdist G w u v
  have hbase : ∀ (lo' hi' steps' : ℕ) (best' : ℝ≥0∞),
      lo' < hi' → hi' ≤ (k + 1) / 2 → hi' ≤ lo' + 1 →
      rtzDist G w k (2 * lo') u ≤ ((2 * lo' : ℕ) : ℝ≥0∞) * Δ →
      (best' ≤ ((2 * k - 1 : ℕ) : ℝ≥0∞) * Δ ∨
        ((2 * hi' : ℕ) : ℝ≥0∞) * Δ < rtzDist G w k (2 * hi') u) →
      (match rtzProbe G w k u v (2 * lo') with
        | some ans => (min best' ans, steps' + 2)
        | none => (best', steps' + 2)).1 ≤ ((2 * k - 1 : ℕ) : ℝ≥0∞) * Δ := by
    intro lo' hi' steps' best' h1 h2 h3 hlo' hhi'
    rcases hhi' with hbest_ok | hhi_gt
    · cases rtzProbe G w k u v (2 * lo') with
      | none => exact hbest_ok
      | some ans => exact (min_le_left _ _).trans hbest_ok
    · cases hpr : rtzProbe G w k u v (2 * lo') with
      | some ans => exact (min_le_right _ _).trans (rtzProbe_some_le hw hk hpr hlo')
      | none =>
        exfalso
        have hlo2_lt : 2 * lo' < k := by omega
        have hhi_eq : 2 * hi' = 2 * lo' + 2 := by omega
        have hstep := (rtzProbe_none_bounds hw hk hlo2_lt hpr).1
        rw [hhi_eq] at hhi_gt
        have hle : rtzDist G w k (2 * lo' + 2) u ≤ ((2 * lo' + 2 : ℕ) : ℝ≥0∞) * Δ := by
          calc rtzDist G w k (2 * lo' + 2) u
              ≤ rtzDist G w k (2 * lo') u + 2 * Δ := hstep
            _ ≤ ((2 * lo' : ℕ) : ℝ≥0∞) * Δ + 2 * Δ := add_le_add_left hlo' _
            _ = ((2 * lo' + 2 : ℕ) : ℝ≥0∞) * Δ := by push_cast; ring
        exact not_lt_of_ge hle hhi_gt
  induction fuel generalizing lo hi best steps with
  | zero =>
    have hhi1 : hi ≤ lo + 1 := by simp at hspan; omega
    unfold rtzBinSearch
    exact hbase lo hi steps best hlo_lt hhi_le hhi1 hinv_lo hinv_hi
  | succ fuel ih =>
    unfold rtzBinSearch
    split_ifs with hdone htop
    · exact hbase lo hi steps best hlo_lt hhi_le hdone hinv_lo hinv_hi
    · set mid := (lo + hi) / 2
      have hlo_mid : lo < mid := by omega
      have hmid_hi : mid < hi := by omega
      have hspan_l : mid - lo ≤ 2 ^ fuel := by
        have hpow : 2 ^ (fuel + 1) = 2 * 2 ^ fuel := by ring
        omega
      have hgt : ((2 * mid : ℕ) : ℝ≥0∞) * Δ < rtzDist G w k (2 * mid) u := by
        rw [htop]
        exact ENNReal.mul_lt_top (ENNReal.natCast_lt_top _) hΔ
      exact ih lo mid best (steps + 1) hlo_mid (by omega) hspan_l hinv_lo (Or.inr hgt)
    · set mid := (lo + hi) / 2
      have hlo_mid : lo < mid := by omega
      have hmid_hi : mid < hi := by omega
      have hmidk : 2 * mid < k := by omega
      have hspan_l : mid - lo ≤ 2 ^ fuel := by
        have hpow : 2 ^ (fuel + 1) = 2 * 2 ^ fuel := by ring
        omega
      have hspan_r : hi - mid ≤ 2 ^ fuel := by
        have hpow : 2 ^ (fuel + 1) = 2 * 2 ^ fuel := by ring
        omega
      have hfin_m : rtzDist G w k (2 * mid) u < ⊤ := lt_top_iff_ne_top.mpr htop
      set t := rtzJumpIdx G w k u mid
      obtain ⟨hqt, htk, hstop, hslope⟩ := rtzJumpIdx_spec G w u hmidk
      cases hpr : rtzProbe G w k u v (2 * t) with
      | some ans =>
        refine ih lo mid (min best ans) (steps + 3) hlo_mid (by omega) hspan_l hinv_lo ?_
        by_cases hmid_gt : ((2 * mid : ℕ) : ℝ≥0∞) * Δ < rtzDist G w k (2 * mid) u
        · exact Or.inr hmid_gt
        · left
          push Not at hmid_gt
          have h2m_pos : (0 : ℝ≥0∞) < ((2 * mid : ℕ) : ℝ≥0∞) := by
            exact_mod_cast (by omega : 0 < 2 * mid)
          have h2m_ne_top : ((2 * mid : ℕ) : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
          have hrt_le : rtzDist G w k (2 * t) u ≤ ((2 * t : ℕ) : ℝ≥0∞) * Δ := by
            have hmul : ((2 * mid : ℕ) : ℝ≥0∞) * rtzDist G w k (2 * t) u ≤
                ((2 * mid : ℕ) : ℝ≥0∞) * (((2 * t : ℕ) : ℝ≥0∞) * Δ) := by
              calc ((2 * mid : ℕ) : ℝ≥0∞) * rtzDist G w k (2 * t) u
                  ≤ ((2 * t : ℕ) : ℝ≥0∞) * rtzDist G w k (2 * mid) u := hslope
                _ ≤ ((2 * t : ℕ) : ℝ≥0∞) * (((2 * mid : ℕ) : ℝ≥0∞) * Δ) :=
                    mul_le_mul_right hmid_gt _
                _ = ((2 * mid : ℕ) : ℝ≥0∞) * (((2 * t : ℕ) : ℝ≥0∞) * Δ) := by ring
            exact (ENNReal.mul_le_mul_iff_right (ne_of_gt h2m_pos) h2m_ne_top).mp hmul
          exact (min_le_right _ _).trans (rtzProbe_some_le hw hk hpr hrt_le)
      | none =>
        have h2m_pos : (0 : ℝ≥0∞) < ((2 * mid : ℕ) : ℝ≥0∞) := by
          exact_mod_cast (by omega : 0 < 2 * mid)
        have hfin_rt_mul : ((2 * mid : ℕ) : ℝ≥0∞) * rtzDist G w k (2 * t) u < ⊤ :=
          lt_of_le_of_lt hslope (ENNReal.mul_lt_top (ENNReal.natCast_lt_top _) hfin_m)
        have hfin_rt : rtzDist G w k (2 * t) u < ⊤ := by
          by_contra hnot
          have htop_rt : rtzDist G w k (2 * t) u = ⊤ := top_le_iff.mp (le_of_not_gt hnot)
          rw [htop_rt, ENNReal.mul_top (ne_of_gt h2m_pos)] at hfin_rt_mul
          exact lt_irrefl _ hfin_rt_mul
        obtain ⟨hstep_t, h2t2_lt⟩ := rtzProbe_none_bounds hw hk htk hpr
        have h2t2 : 2 * t + 2 < k := h2t2_lt hfin_rt hΔ
        have hjump_gt : ((2 * mid : ℕ) : ℝ≥0∞) * rtzDist G w k (2 * t) u +
            2 * rtzDist G w k (2 * mid) u <
            ((2 * mid : ℕ) : ℝ≥0∞) * rtzDist G w k (2 * t + 2) u := by
          rcases hstop with hge | hgt
          · omega
          · exact hgt
        have hmul_step : ((2 * mid : ℕ) : ℝ≥0∞) * rtzDist G w k (2 * t + 2) u ≤
            ((2 * mid : ℕ) : ℝ≥0∞) * rtzDist G w k (2 * t) u +
              2 * (((2 * mid : ℕ) : ℝ≥0∞) * Δ) := by
          calc ((2 * mid : ℕ) : ℝ≥0∞) * rtzDist G w k (2 * t + 2) u
              ≤ ((2 * mid : ℕ) : ℝ≥0∞) * (rtzDist G w k (2 * t) u + 2 * Δ) :=
                mul_le_mul_right hstep_t _
            _ = ((2 * mid : ℕ) : ℝ≥0∞) * rtzDist G w k (2 * t) u +
                  2 * (((2 * mid : ℕ) : ℝ≥0∞) * Δ) := by ring
        have hlt_2rm : 2 * rtzDist G w k (2 * mid) u < 2 * (((2 * mid : ℕ) : ℝ≥0∞) * Δ) :=
          (ENNReal.add_lt_add_iff_left (ne_of_lt hfin_rt_mul)).mp
            (lt_of_lt_of_le hjump_gt hmul_step)
        have hrm_le : rtzDist G w k (2 * mid) u ≤ ((2 * mid : ℕ) : ℝ≥0∞) * Δ := by
          have h2_ne0 : (2 : ℝ≥0∞) ≠ 0 := by norm_num
          have h2_nt : (2 : ℝ≥0∞) ≠ ⊤ := ENNReal.ofNat_ne_top
          exact le_of_lt ((ENNReal.mul_lt_mul_iff_right h2_ne0 h2_nt).mp hlt_2rm)
        exact ih mid hi best (steps + 3) hmid_hi hhi_le hspan_r hrm_le hinv_hi

/-- Step-counted $O(\log k)$-time deterministic $(2k - 1)$-approximate distance oracle query
returning `(distance_estimate, step_count)`. -/
noncomputable def rtzQueryTimed (G : SimpleGraph V) (w : V → V → ℝ≥0) (k : ℕ)
    (u v : V) : ℝ≥0∞ × ℕ := by
  classical
  exact if u = v then (0, 1)
  else rtzBinSearch G w k u v (Nat.clog 2 ((k + 1) / 2)) 0 ((k + 1) / 2) ⊤ 0

/-- Distance estimate returned by `rtzQueryTimed`. -/
noncomputable def rtzQuery (G : SimpleGraph V) (w : V → V → ℝ≥0) (k : ℕ)
    (u v : V) : ℝ≥0∞ :=
  (rtzQueryTimed G w k u v).1

/-- Main compatibility theorem: `(rtzSpanner G w k, rtzQuery G w k)` is a compatible
`(2k - 1)`-spanner-oracle pair for `(G, w)`. -/
theorem rtz_compatible {G : SimpleGraph V} {w : V → V → ℝ≥0}
    (hw : IsPosWeight G w) {k : ℕ} (hk : 1 ≤ k) :
    IsCompatibleSpannerOracle G w ((2 * k - 1 : ℕ) : ℝ≥0∞)
      (rtzSpanner G w k) (rtzQuery G w k) := by
  classical
  rw [isCompatibleSpannerOracle_iff]
  refine ⟨rtzSpanner_le hw k, fun u v ↦ ?_⟩
  unfold rtzQuery rtzQueryTimed
  split_ifs with huv
  · subst huv; simp
  · refine ⟨rtzBinSearch_lower hw hk u v _ 0 ((k + 1) / 2) ⊤ 0 le_top, ?_⟩
    by_cases hΔ : wdist G w u v < ⊤
    · have hhi_pos : 0 < (k + 1) / 2 := by omega
      have hspan : (k + 1) / 2 - 0 ≤ 2 ^ Nat.clog 2 ((k + 1) / 2) := by
        simpa using Nat.le_pow_clog (by norm_num : 1 < 2) ((k + 1) / 2)
      have hinv0 : rtzDist G w k (2 * 0) u ≤ ((2 * 0 : ℕ) : ℝ≥0∞) * wdist G w u v := by
        simp [rtzDist_zero]
      have hhi_gt : ((2 * ((k + 1) / 2) : ℕ) : ℝ≥0∞) * wdist G w u v <
          rtzDist G w k (2 * ((k + 1) / 2)) u := by
        rw [rtzDist_eq_top_of_ge hk (by omega) u]
        exact ENNReal.mul_lt_top (ENNReal.natCast_lt_top _) hΔ
      exact rtzBinSearch_upper hw hk u v hΔ _ 0 ((k + 1) / 2) ⊤ 0 hhi_pos le_rfl hspan
        hinv0 (Or.inr hhi_gt)
    · have htop : wdist G w u v = ⊤ := top_le_iff.mp (le_of_not_gt hΔ)
      have hcoeff : ((2 * k - 1 : ℕ) : ℝ≥0∞) ≠ 0 := by
        exact_mod_cast (by omega : 2 * k - 1 ≠ 0)
      rw [htop, ENNReal.mul_top hcoeff]
      exact le_top

/-- Query step-count bound: `rtzQueryTimed` takes at most `4 * (Nat.clog 2 k + 1)` lookups. -/
theorem rtzQueryTimed_steps_le (G : SimpleGraph V) (w : V → V → ℝ≥0) (k : ℕ) (u v : V) :
    (rtzQueryTimed G w k u v).2 ≤ 4 * (Nat.clog 2 k + 1) := by
  classical
  unfold rtzQueryTimed
  split_ifs
  · simp; omega
  · have hsteps := rtzBinSearch_steps_le G w k u v (Nat.clog 2 ((k + 1) / 2)) 0 ((k + 1) / 2) ⊤ 0
    have hclog : Nat.clog 2 ((k + 1) / 2) ≤ Nat.clog 2 k := by
      cases k with
      | zero => simp
      | succ k' => exact Nat.clog_mono_right 2 (by omega)
    omega

/-! ### Space and preprocessing cost accounting -/

/-- Exact storage size (in words/entries) of the deterministic RTZ oracle: all bunch entries
`∑ v, |B(v)|` plus the witness, distance, and jump tables (`3 * k * n`). -/
noncomputable def rtzSpace (G : SimpleGraph V) (w : V → V → ℝ≥0) (k : ℕ) : ℕ :=
  (∑ v : V, (rtzBunch G w k v).card) + 3 * k * Fintype.card V

/-- Worst-case space bound `rtzSpace ≤ 4 * k * n * bunchCap n k`. -/
theorem rtzSpace_le (G : SimpleGraph V) (w : V → V → ℝ≥0) {k : ℕ} (hk : 1 ≤ k)
    (hn : 1 ≤ Fintype.card V) :
    rtzSpace G w k ≤ 4 * k * Fintype.card V * bunchCap (Fintype.card V) k := by
  set n := Fintype.card V
  set s := bunchCap n k
  unfold rtzSpace
  have hsum : ∑ v : V, (rtzBunch G w k v).card ≤ k * n * s := by
    calc ∑ v : V, (rtzBunch G w k v).card
        ≤ ∑ _v : V, k * s := Finset.sum_le_sum fun v _ ↦ card_rtzBunch_le G w hk hn v
      _ = k * n * s := by simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul, n]; ring
  have hs : 1 ≤ s := one_le_bunchCap n k
  have h3 : 3 * k * n ≤ 3 * k * n * s := Nat.le_mul_of_pos_right _ hs
  calc (∑ v : V, (rtzBunch G w k v).card) + 3 * k * n
      ≤ k * n * s + 3 * k * n * s := Nat.add_le_add hsum h3
    _ = 4 * k * n * s := by ring

/-- Exact preprocessing operation count for building the deterministic RTZ hierarchy, cluster
shortest-path trees (truncated Dijkstra), and jump table. -/
noncomputable def rtzPreprocCost (G : SimpleGraph V) (w : V → V → ℝ≥0) (k : ℕ) : ℕ :=
  let n := Fintype.card V
  let m := edgeCard G
  let s := bunchCap n k
  let logN := Nat.clog 2 (n + 2) + 1
  let hierCost := k * (s * (2 * m + n * logN) + n * s)
  let clusterCost :=
    (∑ x : V, ((∑ v ∈ rtzCluster G w k x, vertDeg G v) + (rtzCluster G w k x).card)) * logN
  let jumpCost := k * k * n
  hierCost + clusterCost + jumpCost

/-- Preprocessing operation bound in terms of `k`, `m`, `n`, `bunchCap n k`, and `log n`. -/
theorem rtzPreprocCost_le (G : SimpleGraph V) (w : V → V → ℝ≥0) {k : ℕ} (hk : 1 ≤ k)
    (hn : 1 ≤ Fintype.card V) :
    rtzPreprocCost G w k ≤
      4 * k * (edgeCard G + Fintype.card V) * bunchCap (Fintype.card V) k *
        (Nat.clog 2 (Fintype.card V + 2) + 1) + k * k * Fintype.card V := by
  set n := Fintype.card V
  set m := edgeCard G
  set s := bunchCap n k
  set logN := Nat.clog 2 (n + 2) + 1
  have hlog_pos : 1 ≤ logN := Nat.succ_le_succ (Nat.zero_le _)
  have hB : ∀ v : V, (rtzBunch G w k v).card ≤ k * s := fun v ↦ card_rtzBunch_le G w hk hn v
  have hdeg : ∑ x : V, ∑ v ∈ rtzCluster G w k x, vertDeg G v ≤ k * s * (2 * m) := by
    rw [sum_rtzCluster_deg]
    calc ∑ v : V, (rtzBunch G w k v).card * vertDeg G v
        ≤ ∑ v : V, (k * s) * vertDeg G v :=
          Finset.sum_le_sum fun v _ ↦ Nat.mul_le_mul_right _ (hB v)
      _ = k * s * ∑ v : V, vertDeg G v := (Finset.mul_sum _ _ _).symm
      _ = k * s * (2 * m) := by rw [sum_vertDeg_eq_two_mul_edgeCard]
  have hcard : ∑ x : V, (rtzCluster G w k x).card ≤ k * s * n := by
    rw [sum_card_rtzCluster]
    calc ∑ v : V, (rtzBunch G w k v).card
        ≤ ∑ _v : V, k * s := Finset.sum_le_sum fun v _ ↦ hB v
      _ = k * s * n := by simp [n, mul_comm]
  have hclust_sum :
      ∑ x : V, ((∑ v ∈ rtzCluster G w k x, vertDeg G v) + (rtzCluster G w k x).card) ≤
        k * s * (2 * m + n) := by
    rw [Finset.sum_add_distrib]
    calc (∑ x : V, ∑ v ∈ rtzCluster G w k x, vertDeg G v) +
            ∑ x : V, (rtzCluster G w k x).card
        ≤ k * s * (2 * m) + k * s * n := Nat.add_le_add hdeg hcard
      _ = k * s * (2 * m + n) := by ring
  have hclust : (∑ x : V, ((∑ v ∈ rtzCluster G w k x, vertDeg G v) +
      (rtzCluster G w k x).card)) * logN ≤ 2 * k * (m + n) * s * logN := by
    calc _ ≤ k * s * (2 * m + n) * logN := Nat.mul_le_mul_right logN hclust_sum
      _ ≤ k * s * (2 * (m + n)) * logN := by
          refine Nat.mul_le_mul_right logN (Nat.mul_le_mul_left (k * s) (by omega))
      _ = 2 * k * (m + n) * s * logN := by ring
  have hhier : k * (s * (2 * m + n * logN) + n * s) ≤ 2 * k * (m + n) * s * logN := by
    have h1 : 2 * m ≤ 2 * m * logN := Nat.le_mul_of_pos_right _ hlog_pos
    have h2 : n ≤ n * logN := Nat.le_mul_of_pos_right _ hlog_pos
    calc k * (s * (2 * m + n * logN) + n * s)
        = k * s * (2 * m + n * logN + n) := by ring
      _ ≤ k * s * (2 * m * logN + n * logN + n * logN) :=
          Nat.mul_le_mul_left (k * s) (by omega)
      _ = 2 * k * (m + n) * s * logN := by ring
  unfold rtzPreprocCost
  dsimp only
  calc k * (s * (2 * m + n * logN) + n * s) +
          (∑ x : V, (∑ v ∈ rtzCluster G w k x, vertDeg G v + (rtzCluster G w k x).card)) * logN +
          k * k * n
      ≤ 2 * k * (m + n) * s * logN + 2 * k * (m + n) * s * logN + k * k * n :=
        Nat.add_le_add_right (Nat.add_le_add hhier hclust) _
    _ = 4 * k * (m + n) * s * logN + k * k * n := by ring

/-! ### Capped-stretch variant (`k' = min k (max 1 ⌈log₂(n + 1)⌉)`) -/

/-- Effective stretch parameter `k' = min k (max 1 ⌈log₂(n + 1)⌉)`. -/
def kCap (n k : ℕ) : ℕ :=
  min k (max 1 (Nat.clog 2 (n + 1)))

/-- `1 ≤ kCap n k` whenever `1 ≤ k`. -/
theorem one_le_kCap {n k : ℕ} (hk : 1 ≤ k) : 1 ≤ kCap n k :=
  le_min hk (le_max_left _ _)

/-- `kCap n k ≤ k`. -/
theorem kCap_le_k (n k : ℕ) : kCap n k ≤ k :=
  min_le_left _ _

/-- `kCap n k ≤ max 1 (Nat.clog 2 (n + 1))`. -/
theorem kCap_le_clog (n k : ℕ) : kCap n k ≤ max 1 (Nat.clog 2 (n + 1)) :=
  min_le_right _ _

/-- Power comparison: `n ^ (1 / kCap n k) ≤ 2 * n ^ (1 / k)` for all `1 ≤ n, 1 ≤ k`. -/
theorem rpow_inv_kCap_le {n k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k) :
    (n : ℝ) ^ ((1 : ℝ) / (kCap n k : ℝ)) ≤ 2 * (n : ℝ) ^ ((1 : ℝ) / (k : ℝ)) := by
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hpow_ge1 : (1 : ℝ) ≤ (n : ℝ) ^ ((1 : ℝ) / (k : ℝ)) :=
    Real.one_le_rpow hn1 (by positivity)
  unfold kCap
  by_cases hle : k ≤ max 1 (Nat.clog 2 (n + 1))
  · rw [min_eq_left hle]; linarith
  · push Not at hle
    rw [min_eq_right (le_of_lt hle)]
    set c := max 1 (Nat.clog 2 (n + 1))
    have hc_pos : (0 : ℝ) < (c : ℝ) := by exact_mod_cast (le_max_left 1 (Nat.clog 2 (n + 1)))
    have hn_le_pow : (n : ℝ) ≤ (2 : ℝ) ^ (c : ℝ) := by
      have h1 : n + 1 ≤ 2 ^ Nat.clog 2 (n + 1) := Nat.le_pow_clog (by norm_num : 1 < 2) (n + 1)
      have h2 : 2 ^ Nat.clog 2 (n + 1) ≤ 2 ^ c :=
        Nat.pow_le_pow_right (by norm_num) (le_max_right 1 _)
      have h3 : n ≤ 2 ^ c := by omega
      have h3' : (n : ℝ) ≤ ((2 ^ c : ℕ) : ℝ) := by exact_mod_cast h3
      simpa [Real.rpow_natCast] using h3'
    have hcap2 : (n : ℝ) ^ ((1 : ℝ) / (c : ℝ)) ≤ 2 := by
      calc (n : ℝ) ^ ((1 : ℝ) / (c : ℝ))
          ≤ ((2 : ℝ) ^ (c : ℝ)) ^ ((1 : ℝ) / (c : ℝ)) :=
            Real.rpow_le_rpow (Nat.cast_nonneg n) hn_le_pow (by positivity)
        _ = (2 : ℝ) ^ ((c : ℝ) * ((1 : ℝ) / (c : ℝ))) :=
            (Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2) _ _).symm
        _ = (2 : ℝ) ^ (1 : ℝ) := by congr 1; field_simp
        _ = 2 := Real.rpow_one 2
    linarith

/-- Capped compatible spanner `cappedSpanner G w k = rtzSpanner G w (kCap n k)`. -/
noncomputable def cappedSpanner (G : SimpleGraph V) (w : V → V → ℝ≥0) (k : ℕ) : SimpleGraph V :=
  rtzSpanner G w (kCap (Fintype.card V) k)

/-- Capped step-counted distance oracle query with $O(\log \log n)$ lookup steps. -/
noncomputable def cappedQueryTimed (G : SimpleGraph V) (w : V → V → ℝ≥0) (k : ℕ)
    (u v : V) : ℝ≥0∞ × ℕ :=
  rtzQueryTimed G w (kCap (Fintype.card V) k) u v

/-- Capped distance estimate. -/
noncomputable def cappedQuery (G : SimpleGraph V) (w : V → V → ℝ≥0) (k : ℕ)
    (u v : V) : ℝ≥0∞ :=
  (cappedQueryTimed G w k u v).1

/-- Storage size of the capped distance oracle. -/
noncomputable def cappedSpace (G : SimpleGraph V) (w : V → V → ℝ≥0) (k : ℕ) : ℕ :=
  rtzSpace G w (kCap (Fintype.card V) k)

/-- Preprocessing operation count of the capped distance oracle. -/
noncomputable def cappedPreprocCost (G : SimpleGraph V) (w : V → V → ℝ≥0) (k : ℕ) : ℕ :=
  rtzPreprocCost G w (kCap (Fintype.card V) k)

/-- The capped spanner and oracle remain a compatible `(2k - 1)`-spanner-oracle pair. -/
theorem capped_compatible {G : SimpleGraph V} {w : V → V → ℝ≥0}
    (hw : IsPosWeight G w) {k : ℕ} (hk : 1 ≤ k) :
    IsCompatibleSpannerOracle G w ((2 * k - 1 : ℕ) : ℝ≥0∞)
      (cappedSpanner G w k) (cappedQuery G w k) := by
  have hk' : 1 ≤ kCap (Fintype.card V) k := one_le_kCap hk
  have hcomp := isCompatibleSpannerOracle_iff.mp (rtz_compatible (G := G) hw hk')
  rw [isCompatibleSpannerOracle_iff]
  refine ⟨hcomp.1, fun u v ↦ ⟨(hcomp.2 u v).1, ?_⟩⟩
  have hmono : ((2 * kCap (Fintype.card V) k - 1 : ℕ) : ℝ≥0∞) ≤ ((2 * k - 1 : ℕ) : ℝ≥0∞) := by
    have := kCap_le_k (Fintype.card V) k
    exact_mod_cast (by omega : 2 * kCap (Fintype.card V) k - 1 ≤ 2 * k - 1)
  exact (hcomp.2 u v).2.trans (mul_le_mul_left hmono _)

/-- Spanner edge-count bound for `cappedSpanner`:
`|E(S)| ≤ 4 * k * n * n ^ (1 / k) * (1 + log n)`. -/
theorem cappedSpanner_edgeCard_le (G : SimpleGraph V) (w : V → V → ℝ≥0) {k : ℕ} (hk : 1 ≤ k)
    (hn : 1 ≤ Fintype.card V) :
    (edgeCard (cappedSpanner G w k) : ℝ) ≤
      4 * (k : ℝ) * (Fintype.card V : ℝ) * (Fintype.card V : ℝ) ^ ((1 : ℝ) / (k : ℝ)) *
        (1 + Real.log (Fintype.card V)) := by
  set n := Fintype.card V
  set k' := kCap n k
  have hk' : 1 ≤ k' := one_le_kCap hk
  have h1 : (edgeCard (cappedSpanner G w k) : ℝ) ≤ (k' : ℝ) * (n : ℝ) * (bunchCap n k' : ℝ) := by
    exact_mod_cast rtzSpanner_edgeCard_le G w hk' hn
  have hk'_le : (k' : ℝ) ≤ (k : ℝ) := by exact_mod_cast kCap_le_k n k
  have hb : (bunchCap n k' : ℝ) ≤ 2 * (n : ℝ) ^ ((1 : ℝ) / (k' : ℝ)) * (1 + Real.log n) :=
    bunchCap_le_two_mul hn k'
  have hr : (n : ℝ) ^ ((1 : ℝ) / (k' : ℝ)) ≤ 2 * (n : ℝ) ^ ((1 : ℝ) / (k : ℝ)) :=
    rpow_inv_kCap_le hn hk
  have hlog : 0 ≤ 1 + Real.log n := by
    have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith [Real.log_nonneg this]
  have hb' : (bunchCap n k' : ℝ) ≤ 4 * (n : ℝ) ^ ((1 : ℝ) / (k : ℝ)) * (1 + Real.log n) := by
    have := mul_le_mul_of_nonneg_left hr (by norm_num : (0 : ℝ) ≤ 2)
    have := mul_le_mul_of_nonneg_right this hlog
    linarith
  have hkn : (k' : ℝ) * (n : ℝ) ≤ (k : ℝ) * (n : ℝ) :=
    mul_le_mul_of_nonneg_right hk'_le (Nat.cast_nonneg n)
  calc (edgeCard (cappedSpanner G w k) : ℝ)
      ≤ (k' : ℝ) * (n : ℝ) * (bunchCap n k' : ℝ) := h1
    _ ≤ (k : ℝ) * (n : ℝ) * (4 * (n : ℝ) ^ ((1 : ℝ) / (k : ℝ)) * (1 + Real.log n)) :=
        mul_le_mul hkn hb' (Nat.cast_nonneg _) (by positivity)
    _ = 4 * (k : ℝ) * (n : ℝ) * (n : ℝ) ^ ((1 : ℝ) / (k : ℝ)) * (1 + Real.log n) := by ring

/-- Space bound for `cappedSpace`:
`cappedSpace ≤ 16 * k * n * n ^ (1 / k) * (1 + log n)`. -/
theorem cappedSpace_le (G : SimpleGraph V) (w : V → V → ℝ≥0) {k : ℕ} (hk : 1 ≤ k)
    (hn : 1 ≤ Fintype.card V) :
    (cappedSpace G w k : ℝ) ≤
      16 * (k : ℝ) * (Fintype.card V : ℝ) * (Fintype.card V : ℝ) ^ ((1 : ℝ) / (k : ℝ)) *
        (1 + Real.log (Fintype.card V)) := by
  set n := Fintype.card V
  set k' := kCap n k
  have hk' : 1 ≤ k' := one_le_kCap hk
  have h1 : (cappedSpace G w k : ℝ) ≤ 4 * (k' : ℝ) * (n : ℝ) * (bunchCap n k' : ℝ) := by
    exact_mod_cast rtzSpace_le G w hk' hn
  have hk'_le : (k' : ℝ) ≤ (k : ℝ) := by exact_mod_cast kCap_le_k n k
  have hb : (bunchCap n k' : ℝ) ≤ 2 * (n : ℝ) ^ ((1 : ℝ) / (k' : ℝ)) * (1 + Real.log n) :=
    bunchCap_le_two_mul hn k'
  have hr : (n : ℝ) ^ ((1 : ℝ) / (k' : ℝ)) ≤ 2 * (n : ℝ) ^ ((1 : ℝ) / (k : ℝ)) :=
    rpow_inv_kCap_le hn hk
  have hlog : 0 ≤ 1 + Real.log n := by
    have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith [Real.log_nonneg this]
  have hb' : (bunchCap n k' : ℝ) ≤ 4 * (n : ℝ) ^ ((1 : ℝ) / (k : ℝ)) * (1 + Real.log n) := by
    have := mul_le_mul_of_nonneg_left hr (by norm_num : (0 : ℝ) ≤ 2)
    have := mul_le_mul_of_nonneg_right this hlog
    linarith
  have hkn : 4 * (k' : ℝ) * (n : ℝ) ≤ 4 * (k : ℝ) * (n : ℝ) := by nlinarith
  calc (cappedSpace G w k : ℝ)
      ≤ 4 * (k' : ℝ) * (n : ℝ) * (bunchCap n k' : ℝ) := h1
    _ ≤ 4 * (k : ℝ) * (n : ℝ) * (4 * (n : ℝ) ^ ((1 : ℝ) / (k : ℝ)) * (1 + Real.log n)) :=
        mul_le_mul hkn hb' (Nat.cast_nonneg _) (by positivity)
    _ = 16 * (k : ℝ) * (n : ℝ) * (n : ℝ) ^ ((1 : ℝ) / (k : ℝ)) * (1 + Real.log n) := by ring

/-- $O(\log \log n)$ query step bound for `cappedQueryTimed`. -/
theorem cappedQueryTimed_steps_le (G : SimpleGraph V) (w : V → V → ℝ≥0) (k : ℕ) (u v : V) :
    (cappedQueryTimed G w k u v).2 ≤
      4 * (Nat.clog 2 (max 1 (Nat.clog 2 (Fintype.card V + 1))) + 1) := by
  unfold cappedQueryTimed
  have h1 := rtzQueryTimed_steps_le G w (kCap (Fintype.card V) k) u v
  have h2 : Nat.clog 2 (kCap (Fintype.card V) k) ≤
      Nat.clog 2 (max 1 (Nat.clog 2 (Fintype.card V + 1))) :=
    Nat.clog_mono_right 2 (kCap_le_clog (Fintype.card V) k)
  omega

/-- Preprocessing operation bound for `cappedPreprocCost`:
`cappedPreprocCost ≤ 17 * k * (m + n) * n ^ (1 / k) * (1 + log n) * (Nat.clog 2 (n + 2) + 1)`. -/
theorem cappedPreprocCost_le (G : SimpleGraph V) (w : V → V → ℝ≥0) {k : ℕ} (hk : 1 ≤ k)
    (hn : 1 ≤ Fintype.card V) :
    (cappedPreprocCost G w k : ℝ) ≤
      17 * (k : ℝ) * ((edgeCard G + Fintype.card V : ℕ) : ℝ) *
        (Fintype.card V : ℝ) ^ ((1 : ℝ) / (k : ℝ)) *
        (1 + Real.log (Fintype.card V)) * ((Nat.clog 2 (Fintype.card V + 2) + 1 : ℕ) : ℝ) := by
  set n := Fintype.card V
  set m := edgeCard G
  set k' := kCap n k
  have hk' : 1 ≤ k' := one_le_kCap hk
  have h1 : (cappedPreprocCost G w k : ℝ) ≤
      4 * (k' : ℝ) * ((m + n : ℕ) : ℝ) * (bunchCap n k' : ℝ) *
        ((Nat.clog 2 (n + 2) + 1 : ℕ) : ℝ) + (k' : ℝ) * (k' : ℝ) * (n : ℝ) := by
    exact_mod_cast rtzPreprocCost_le G w hk' hn
  have hk'_le : (k' : ℝ) ≤ (k : ℝ) := by exact_mod_cast kCap_le_k n k
  have hk'_log : (k' : ℝ) ≤ ((Nat.clog 2 (n + 2) + 1 : ℕ) : ℝ) := by
    have hcl : Nat.clog 2 (n + 1) ≤ Nat.clog 2 (n + 2) := Nat.clog_mono_right 2 (by omega)
    have hle : k' ≤ Nat.clog 2 (n + 2) + 1 := (kCap_le_clog n k).trans (by omega)
    exact_mod_cast hle
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hpow1 : (1 : ℝ) ≤ (n : ℝ) ^ ((1 : ℝ) / (k : ℝ)) := Real.one_le_rpow hn1 (by positivity)
  have hlog1 : (1 : ℝ) ≤ 1 + Real.log n := by linarith [Real.log_nonneg hn1]
  have hclog_pos : (0 : ℝ) ≤ ((Nat.clog 2 (n + 2) + 1 : ℕ) : ℝ) := Nat.cast_nonneg _
  have hb' : (bunchCap n k' : ℝ) ≤ 4 * (n : ℝ) ^ ((1 : ℝ) / (k : ℝ)) * (1 + Real.log n) := by
    have hb := bunchCap_le_two_mul hn k'
    have hr := rpow_inv_kCap_le hn hk
    have := mul_le_mul_of_nonneg_left hr (by norm_num : (0 : ℝ) ≤ 2)
    have := mul_le_mul_of_nonneg_right this (by linarith : 0 ≤ 1 + Real.log n)
    linarith
  have hterm1 : 4 * (k' : ℝ) * ((m + n : ℕ) : ℝ) * (bunchCap n k' : ℝ) *
      ((Nat.clog 2 (n + 2) + 1 : ℕ) : ℝ) ≤
      16 * (k : ℝ) * ((m + n : ℕ) : ℝ) * (n : ℝ) ^ ((1 : ℝ) / (k : ℝ)) * (1 + Real.log n) *
        ((Nat.clog 2 (n + 2) + 1 : ℕ) : ℝ) := by
    have hpre : 4 * (k' : ℝ) * ((m + n : ℕ) : ℝ) ≤ 4 * (k : ℝ) * ((m + n : ℕ) : ℝ) := by
      nlinarith
    have hmid := mul_le_mul hpre hb' (Nat.cast_nonneg _) (by positivity)
    have hfin := mul_le_mul_of_nonneg_right hmid hclog_pos
    linarith
  have hterm2 : (k' : ℝ) * (k' : ℝ) * (n : ℝ) ≤
      (k : ℝ) * ((m + n : ℕ) : ℝ) * (n : ℝ) ^ ((1 : ℝ) / (k : ℝ)) * (1 + Real.log n) *
        ((Nat.clog 2 (n + 2) + 1 : ℕ) : ℝ) := by
    have hn_le_mn : (n : ℝ) ≤ ((m + n : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_left n m
    have hprod1 : (1 : ℝ) ≤ (n : ℝ) ^ ((1 : ℝ) / (k : ℝ)) * (1 + Real.log n) := by nlinarith
    have hkk : (k' : ℝ) * (k' : ℝ) ≤ (k : ℝ) * ((Nat.clog 2 (n + 2) + 1 : ℕ) : ℝ) :=
      mul_le_mul hk'_le hk'_log (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    calc (k' : ℝ) * (k' : ℝ) * (n : ℝ)
        ≤ (k : ℝ) * ((Nat.clog 2 (n + 2) + 1 : ℕ) : ℝ) * ((m + n : ℕ) : ℝ) :=
          mul_le_mul hkk hn_le_mn (Nat.cast_nonneg _) (by positivity)
      _ = (k : ℝ) * ((m + n : ℕ) : ℝ) * ((Nat.clog 2 (n + 2) + 1 : ℕ) : ℝ) * 1 := by ring
      _ ≤ (k : ℝ) * ((m + n : ℕ) : ℝ) * ((Nat.clog 2 (n + 2) + 1 : ℕ) : ℝ) *
            ((n : ℝ) ^ ((1 : ℝ) / (k : ℝ)) * (1 + Real.log n)) :=
          mul_le_mul_of_nonneg_left hprod1 (by positivity)
      _ = (k : ℝ) * ((m + n : ℕ) : ℝ) * (n : ℝ) ^ ((1 : ℝ) / (k : ℝ)) * (1 + Real.log n) *
            ((Nat.clog 2 (n + 2) + 1 : ℕ) : ℝ) := by ring
  linarith

end Papers.arxiv_2304_14184
