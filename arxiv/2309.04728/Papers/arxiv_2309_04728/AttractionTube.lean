module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peter Ashwin, Andrea Ceni, "Transitions in
   echo index and dependence on input repetitions", arXiv:2309.04728,
   https://arxiv.org/abs/2309.04728v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2309_04728.SkewProduct
public import Papers.arxiv_2309_04728.HyperbolicAttractor
public import Papers.arxiv_2309_04728.RunLengthSubshift
public import Papers.arxiv_2309_04728.EchoIndex

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Topology.MetricSpace.Bounded
import Mathlib.Topology.Order.IntermediateValue

/-!
# Uniform Attraction Tubes and Checkpoint Sequences

This module constructs uniform attraction neighborhoods, transition scales, and valid checkpoint
sequences for uniformly asymptotically stable piecewise smooth (UASPS) systems under Assumption 2.1
of Peter Ashwin and Andrea Ceni, *"Transitions in echo index and dependence on input repetitions"*,
`arXiv:2309.04728`, supporting the proof of Lemma 2.2 and Theorem 2.3 in
`Papers/arxiv_2309_04728/MinimumEcho.lean`.

## Main declarations

* `TubeParams`: uniform Lipschitz, basin, contraction, and transition scales across all modes and
  attractors of an `AssumptionUASPS` system.
* `exists_tube_params`: existence of uniform `TubeParams` from compactness of $X$, finiteness of
  $U$ and attractor sets, and uniform hyperbolicity.
* `TubeParams.tubeSet`: the $\varepsilon$-tube around the active attractor $x_{v[t]}^{A[t]}$.
* `stepCheckpoint`, `firstCheckpoint`, `checkpointSeq`, `nestedTubeImage`: backward checkpoint
  sequences and nested pullback tube images used to construct entire solutions via Cantor
  intersection.

## Source correspondence

* `Transitions-in-echo-index.tex` (`arXiv:2309.04728`):
  - Section 2.2 (Proof of Lemma 2.2, , lines 348–359): uniform attraction
    balls $B_\varepsilon(x_i^j)$, transition times, and tube nesting.
-/

public section

noncomputable section

open Filter Set Topology MeasureTheory
open scoped NNReal

namespace Papers.arxiv_2309_04728

open SymbolicDynamics.FullShift

/-! ### Uniform Lipschitz and tube parameters under Assumption 2.1 -/

section UniformParameters

private lemma exists_common_lipschitz_on_domain {E U : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
    [Fintype U] [Nonempty U] {X : Set E} {F : U → E → E} (h : AssumptionUASPS μ X F) :
    ∃ L : ℝ, 1 ≤ L ∧ ∀ (i : U), ∀ x ∈ X, ∀ y ∈ X, ‖F i x - F i y‖ ≤ L * ‖x - y‖ := by
  obtain ⟨R, hR⟩ := h.isCompact_domain.isBounded.subset_closedBall (0 : E)
  have hsingle : ∀ i : U, ∃ Li : ℝ, 0 ≤ Li ∧
      ∀ x ∈ X, ∀ y ∈ X, ‖F i x - F i y‖ ≤ Li * ‖x - y‖ := by
    intro i
    have hcont : ContinuousOn (fun z : E ↦ ‖fderiv ℝ (F i) z‖) (Metric.closedBall (0 : E) R) :=
      ((h.contDiff i).continuous_fderiv one_ne_zero).norm.continuousOn
    obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : E) R).exists_bound_of_continuousOn hcont
    let Li : ℝ := max C 0
    refine ⟨Li, le_max_right C 0, fun x hx y hy ↦ ?_⟩
    have hlip := (convex_closedBall (0 : E) R).norm_image_sub_le_of_norm_fderiv_le
      (fun z _ ↦ (h.contDiff i).differentiable one_ne_zero z)
      (fun z hz ↦ le_trans (by simpa using hC z hz) (le_max_left C 0))
      (hR hy) (hR hx)
    simpa [dist_eq_norm] using hlip
  choose L_of _ hL_spec using hsingle
  exact ⟨max 1 (Finset.univ.sup' Finset.univ_nonempty L_of), le_max_left _ _,
    fun i x hx y hy ↦ le_trans (hL_spec i x hx y hy)
      (mul_le_mul_of_nonneg_right
        (le_trans (Finset.le_sup' L_of (Finset.mem_univ i)) (le_max_right _ _))
        (norm_nonneg _))⟩

private lemma exists_pow_half_mul_le {A B : ℝ} (hA : 0 ≤ A) (hB : 0 < B) :
    ∃ Q : ℕ, 1 ≤ Q ∧ (1 / 2 : ℝ) ^ Q * A ≤ B := by
  have htend : Tendsto (fun n : ℕ ↦ (1 / 2 : ℝ) ^ n * A) atTop (nhds 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num)
      (by norm_num : (1 / 2 : ℝ) < 1)).mul_const A
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp htend B hB
  refine ⟨max N 1, le_max_right N 1, ?_⟩
  have h := hN (max N 1) (le_max_left N 1)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg (by positivity) hA)] at h
  exact h.le

/-- Uniform Lipschitz, contraction, basin, and transition parameters across all modes and
hyperbolic attractors of an `AssumptionUASPS` system. -/
structure TubeParams {E U : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
    [Fintype U] {X : Set E} {F : U → E → E} (h : AssumptionUASPS μ X F) where
  /-- Uniform contraction ball radius across all attractors. -/
  r_min : ℝ
  /-- Positivity of `r_min`. -/
  hr_min : 0 < r_min
  /-- Pre-iteration safety radius staying inside `r_min / 2` for up to `n_max` steps. -/
  ε₁ : ℝ
  /-- Positivity of `ε₁`. -/
  hε₁ : 0 < ε₁
  /-- Bound `ε₁ < r_min / 2`. -/
  hε₁_lt : ε₁ < r_min / 2
  /-- Tube radius around each attractor. -/
  ε : ℝ
  /-- Positivity of `ε`. -/
  hε : 0 < ε
  /-- Bound `ε ≤ ε₁ / 2`. -/
  hε_le : ε ≤ ε₁ / 2
  /-- Common Lipschitz constant across all maps `F i` on `X`. -/
  L_lip : ℝ
  /-- Lower bound `1 ≤ L_lip`. -/
  hL_lip : 1 ≤ L_lip
  /-- Uniform transition step bound into `ball _ (ε₁ / 2)`. -/
  N_max : ℕ
  /-- Positivity `1 ≤ N_max`. -/
  hnN : 1 ≤ N_max
  /-- Uniform block length at which every attractor ball contracts by `1 / 2`. -/
  n_max : ℕ
  /-- Positivity `1 ≤ n_max`. -/
  hn_max : 1 ≤ n_max
  /-- Number of contraction blocks ensuring return to `ε`-tube and `1 / 2` contraction. -/
  Q : ℕ
  /-- Positivity `1 ≤ Q`. -/
  hQ : 1 ≤ Q
  /-- Lipschitz bound for each mode map on `X`. -/
  lip : ∀ (i : U), ∀ x ∈ X, ∀ y ∈ X, ‖F i x - F i y‖ ≤ L_lip * ‖x - y‖
  /-- Inclusion of `closedBall _ (r_min / 2)` into the attractor basin. -/
  basin_sub : ∀ (i : U) (j : Fin (h.numAttractors i)),
    Metric.closedBall (h.attractor i j) (r_min / 2) ⊆ attractorBasin (F i) (h.attractor i j)
  /-- Forward invariance of `ball _ r_min` for `k ≥ n_max` iterates. -/
  ball_mapsTo : ∀ (i : U) (j : Fin (h.numAttractors i)) (k : ℕ), n_max ≤ k →
    MapsTo ((F i)^[k]) (Metric.ball (h.attractor i j) r_min) (Metric.ball (h.attractor i j) r_min)
  /-- Contraction by `1 / 2` on `ball _ r_min` for `k ≥ n_max` iterates. -/
  ball_contract : ∀ (i : U) (j : Fin (h.numAttractors i)) (k : ℕ), n_max ≤ k →
    ∀ x ∈ Metric.ball (h.attractor i j) r_min, ∀ y ∈ Metric.ball (h.attractor i j) r_min,
      ‖(F i)^[k] x - (F i)^[k] y‖ ≤ (1 / 2 : ℝ) * ‖x - y‖
  /-- Short iterates `r < n_max` map `ball _ ε₁` into `ball _ (r_min / 2)`. -/
  short_iterate_maps : ∀ (i : U) (j : Fin (h.numAttractors i)) (r : ℕ), r < n_max →
    MapsTo ((F i)^[r]) (Metric.ball (h.attractor i j) ε₁)
      (Metric.ball (h.attractor i j) (r_min / 2))
  /-- Uniform transition capture from `closedBall (attractor i j) (2 * L_lip * ε)`. -/
  trans_entry : ∀ (i k : U) (j : Fin (h.numAttractors i)),
    ∃ N ≤ N_max, MapsTo ((F k)^[N]) (Metric.closedBall (h.attractor i j) (2 * L_lip * ε))
      (Metric.ball (h.attractor k (h.transitionIdx i k j)) (ε₁ / 2))
  /-- Contraction of `r_min / 2` into `ε` after `Q` blocks. -/
  Q_ball : (1 / 2 : ℝ) ^ Q * (r_min / 2) ≤ ε
  /-- Net contraction `≤ 1 / 2` after `Q` blocks overcoming `N_max + n_max + 1` Lipschitz steps. -/
  Q_contr : (1 / 2 : ℝ) ^ Q * L_lip ^ (N_max + n_max + 1) ≤ 1 / 2

/-- Number of inner steps within a run after a transition step: `N_max + Q * n_max`. -/
def TubeParams.innerSteps {E U : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
    [Fintype U] {X : Set E} {F : U → E → E} {h : AssumptionUASPS μ X F}
    (P : TubeParams h) : ℕ :=
  P.N_max + P.Q * P.n_max

/-- Definitional expansion of `TubeParams.innerSteps`. -/
lemma TubeParams.innerSteps_def {E U : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
    [Fintype U] {X : Set E} {F : U → E → E} {h : AssumptionUASPS μ X F}
    (P : TubeParams h) :
    P.innerSteps = P.N_max + P.Q * P.n_max := by
  rw [TubeParams.innerSteps]

/-- Uniform minimum repetition threshold $m_{\min} = 1 + N_{\max} + Q n_{\max}$. -/
def TubeParams.mMin {E U : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
    [Fintype U] {X : Set E} {F : U → E → E} {h : AssumptionUASPS μ X F}
    (P : TubeParams h) : ℕ :=
  1 + P.innerSteps

/-- Definitional expansion of `TubeParams.mMin`. -/
lemma TubeParams.mMin_def {E U : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
    [Fintype U] {X : Set E} {F : U → E → E} {h : AssumptionUASPS μ X F}
    (P : TubeParams h) :
    P.mMin = 1 + P.innerSteps := by
  rw [TubeParams.mMin]

/-- Contraction block count bound `P.Q * P.n_max ≤ P.mMin`. -/
lemma TubeParams.Q_mul_nMax_le_mMin {E U : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
    [Fintype U] {X : Set E} {F : U → E → E} {h : AssumptionUASPS μ X F}
    (P : TubeParams h) :
    P.Q * P.n_max ≤ P.mMin := by
  dsimp [TubeParams.mMin, TubeParams.innerSteps]
  omega

/-- The threshold `P.mMin` is at least `2`. -/
lemma TubeParams.two_le_mMin {E U : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
    [Fintype U] {X : Set E} {F : U → E → E} {h : AssumptionUASPS μ X F}
    (P : TubeParams h) : 2 ≤ P.mMin := by
  dsimp [TubeParams.mMin, TubeParams.innerSteps]
  have h1 : 1 ≤ P.Q * P.n_max := Nat.mul_pos P.hQ P.hn_max
  have h2 := P.hnN
  omega

/-- Existence of uniform tube parameters under Assumption 2.1. -/
lemma exists_tube_params {E U : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
    [Fintype U] [Nonempty U] {X : Set E} {F : U → E → E} (h : AssumptionUASPS μ X F) :
    Nonempty (TubeParams h) := by
  obtain ⟨L_lip, hL_lip, hlip⟩ := exists_common_lipschitz_on_domain h
  let Pair := Σ i : U, Fin (h.numAttractors i)
  have hPair_ne : (Finset.univ : Finset Pair).Nonempty := by
    obtain ⟨i₀⟩ := (inferInstance : Nonempty U)
    exact ⟨⟨i₀, ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_one (h.one_le_numAttractors i₀)⟩⟩,
      Finset.mem_univ _⟩
  have hpair_data : ∀ p : Pair, ∃ (r δ : ℝ) (n₀ : ℕ), 0 < r ∧ 0 < δ ∧ 1 ≤ n₀ ∧
      Metric.closedBall (h.attractor p.1 p.2) δ ⊆ attractorBasin (F p.1) (h.attractor p.1 p.2) ∧
      ∀ k : ℕ, n₀ ≤ k →
        MapsTo ((F p.1)^[k]) (Metric.ball (h.attractor p.1 p.2) r)
          (Metric.ball (h.attractor p.1 p.2) r) ∧
        ∀ x ∈ Metric.ball (h.attractor p.1 p.2) r,
          ∀ y ∈ Metric.ball (h.attractor p.1 p.2) r,
            ‖(F p.1)^[k] x - (F p.1)^[k] y‖ ≤ (1 / 2 : ℝ) * ‖x - y‖ := by
    intro p
    obtain ⟨r, n₀, hr0, hn₀1, hcont⟩ :=
      exists_ball_iterate_contracting (h.hyperbolic p.1 p.2)
        (ρ := 1 / 2) (by norm_num) (by norm_num)
    obtain ⟨δ, hδ0, hbas⟩ := exists_closedBall_subset_attractorBasin (h.hyperbolic p.1 p.2)
    exact ⟨r, δ, n₀, hr0, hδ0, hn₀1, hbas,
      fun k hk ↦ ⟨(hcont k hk).1, (hcont k hk).2.2.1⟩⟩
  choose r_of δ_of n_of hr0 hδ0 hn0 hbas_of hcont_of using hpair_data
  let r_raw : ℝ := Finset.univ.inf' hPair_ne r_of
  let δ_raw : ℝ := Finset.univ.inf' hPair_ne δ_of
  let r_min : ℝ := min r_raw (2 * δ_raw)
  have hr_raw0 : 0 < r_raw := (Finset.lt_inf'_iff hPair_ne).mpr fun p _ ↦ hr0 p
  have hδ_raw0 : 0 < δ_raw := (Finset.lt_inf'_iff hPair_ne).mpr fun p _ ↦ hδ0 p
  have hr_min : 0 < r_min := lt_min hr_raw0 (by linarith)
  let n_max : ℕ := Finset.univ.sup' hPair_ne n_of
  have hn_max : 1 ≤ n_max := by
    obtain ⟨p₀, hp₀⟩ := hPair_ne
    exact le_trans (hn0 p₀) (Finset.le_sup' n_of hp₀)
  let Triple := Pair × Fin n_max
  have hTriple_ne : (Finset.univ : Finset Triple).Nonempty := by
    obtain ⟨p₀, hp₀⟩ := hPair_ne
    exact ⟨(p₀, ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_one hn_max⟩), Finset.mem_univ _⟩
  have hshort_data : ∀ tr : Triple, ∃ η > 0,
      MapsTo ((F tr.1.1)^[tr.2.1]) (Metric.ball (h.attractor tr.1.1 tr.1.2) η)
        (Metric.ball (h.attractor tr.1.1 tr.1.2) (r_min / 2)) := by
    rintro ⟨p, r⟩
    have hfix : (F p.1)^[r.1] (h.attractor p.1 p.2) = h.attractor p.1 p.2 :=
      Function.iterate_fixed (h.hyperbolic p.1 p.2).1 r.1
    have hcont : ContinuousAt ((F p.1)^[r.1]) (h.attractor p.1 p.2) :=
      ((h.contDiff p.1).continuous.iterate r.1).continuousAt
    have hev : ∀ᶠ x in nhds (h.attractor p.1 p.2),
        dist ((F p.1)^[r.1] x) (h.attractor p.1 p.2) < r_min / 2 := by
      simpa only [hfix] using Metric.tendsto_nhds.mp hcont (r_min / 2) (half_pos hr_min)
    obtain ⟨η, hη0, hη_spec⟩ := Metric.eventually_nhds_iff.mp hev
    exact ⟨η, hη0, fun x hx ↦ Metric.mem_ball.mpr (hη_spec (Metric.mem_ball.mp hx))⟩
  choose η_short hη_short0 hη_short_spec using hshort_data
  let ε₁ : ℝ := min (r_min / 4) (Finset.univ.inf' hTriple_ne η_short)
  have hε₁ : 0 < ε₁ := lt_min (by linarith)
    ((Finset.lt_inf'_iff hTriple_ne).mpr fun tr _ ↦ hη_short0 tr)
  have hε₁_lt : ε₁ < r_min / 2 :=
    lt_of_le_of_lt (min_le_left _ _) (by linarith)
  let Trans := Pair × U
  have hTrans_ne : (Finset.univ : Finset Trans).Nonempty := by
    obtain ⟨p₀, hp₀⟩ := hPair_ne
    obtain ⟨k₀, hk₀⟩ := (Finset.univ_nonempty : (Finset.univ : Finset U).Nonempty)
    exact ⟨(p₀, k₀), Finset.mem_univ _⟩
  have htrans_data : ∀ tr : Trans, ∃ (N : ℕ) (η : ℝ), 1 ≤ N ∧ 0 < η ∧
      MapsTo ((F tr.2)^[N]) (Metric.closedBall (h.attractor tr.1.1 tr.1.2) η)
        (Metric.ball (h.attractor tr.2 (h.transitionIdx tr.1.1 tr.2 tr.1.2)) (ε₁ / 2)) := by
    rintro ⟨p, k⟩
    have hatt := h.attractor_mem_basin p.1 k p.2
    rw [mem_attractorBasin_iff, Metric.tendsto_atTop] at hatt
    obtain ⟨N₀, hN₀⟩ := hatt (ε₁ / 4) (by linarith)
    let N : ℕ := max N₀ 1
    have hN_dist : dist ((F k)^[N] (h.attractor p.1 p.2))
        (h.attractor k (h.transitionIdx p.1 k p.2)) < ε₁ / 4 :=
      hN₀ N (le_max_left N₀ 1)
    have hcont : ContinuousAt ((F k)^[N]) (h.attractor p.1 p.2) :=
      ((h.contDiff k).continuous.iterate N).continuousAt
    obtain ⟨η₀, hη₀, hη_spec⟩ := Metric.eventually_nhds_iff.mp
      (Metric.tendsto_nhds.mp hcont (ε₁ / 4) (by linarith))
    refine ⟨N, η₀ / 2, le_max_right N₀ 1, half_pos hη₀, fun x hx ↦ ?_⟩
    have hx_ball : dist x (h.attractor p.1 p.2) < η₀ :=
      lt_of_le_of_lt (Metric.mem_closedBall.mp hx) (half_lt_self hη₀)
    rw [Metric.mem_ball]
    calc
      dist ((F k)^[N] x) (h.attractor k (h.transitionIdx p.1 k p.2))
          ≤ dist ((F k)^[N] x) ((F k)^[N] (h.attractor p.1 p.2)) +
            dist ((F k)^[N] (h.attractor p.1 p.2))
              (h.attractor k (h.transitionIdx p.1 k p.2)) := dist_triangle _ _ _
      _ < ε₁ / 4 + ε₁ / 4 := add_lt_add (hη_spec hx_ball) hN_dist
      _ = ε₁ / 2 := by ring
  choose N_tr η_tr hN_tr1 hη_tr0 htrans_spec using htrans_data
  let N_max : ℕ := Finset.univ.sup' hTrans_ne N_tr
  have hnN : 1 ≤ N_max := by
    obtain ⟨tr₀, htr₀⟩ := hTrans_ne
    exact le_trans (hN_tr1 tr₀) (Finset.le_sup' N_tr htr₀)
  let ε : ℝ := min (ε₁ / 2) ((Finset.univ.inf' hTrans_ne η_tr) / (2 * L_lip))
  have hη_tr_inf0 : 0 < Finset.univ.inf' hTrans_ne η_tr :=
    (Finset.lt_inf'_iff hTrans_ne).mpr fun tr _ ↦ hη_tr0 tr
  have hε : 0 < ε := lt_min (half_pos hε₁) (div_pos hη_tr_inf0 (by linarith))
  have hε_le : ε ≤ ε₁ / 2 := min_le_left _ _
  obtain ⟨Q₁, hQ₁, hQ₁_spec⟩ := exists_pow_half_mul_le (half_pos hr_min).le hε
  obtain ⟨Q₂, hQ₂, hQ₂_spec⟩ :=
    exists_pow_half_mul_le (pow_nonneg (by positivity) (N_max + n_max + 1))
      (by norm_num : (0 : ℝ) < 1 / 2)
  let Q : ℕ := max Q₁ Q₂
  have hQ : 1 ≤ Q := le_trans hQ₁ (le_max_left Q₁ Q₂)
  have hpow_mono : (1 / 2 : ℝ) ^ Q ≤ (1 / 2 : ℝ) ^ Q₁ :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) (le_max_left Q₁ Q₂)
  have hpow_mono2 : (1 / 2 : ℝ) ^ Q ≤ (1 / 2 : ℝ) ^ Q₂ :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) (le_max_right Q₁ Q₂)
  refine ⟨{
    r_min := r_min
    hr_min := hr_min
    ε₁ := ε₁
    hε₁ := hε₁
    hε₁_lt := hε₁_lt
    ε := ε
    hε := hε
    hε_le := hε_le
    L_lip := L_lip
    hL_lip := hL_lip
    N_max := N_max
    hnN := hnN
    n_max := n_max
    hn_max := hn_max
    Q := Q
    hQ := hQ
    lip := hlip
    basin_sub := fun i j ↦ ?_
    ball_mapsTo := fun i j k hk ↦ ?_
    ball_contract := fun i j k hk x hx y hy ↦ ?_
    short_iterate_maps := fun i j r hr ↦ ?_
    trans_entry := fun i k j ↦ ?_
    Q_ball := le_trans (mul_le_mul_of_nonneg_right hpow_mono (half_pos hr_min).le) hQ₁_spec
    Q_contr := le_trans (mul_le_mul_of_nonneg_right hpow_mono2 (by positivity)) hQ₂_spec
  }⟩
  · have hr_le : r_min / 2 ≤ δ_of ⟨i, j⟩ := by
      have h1 : r_min ≤ 2 * δ_raw := min_le_right _ _
      have h2 : δ_raw ≤ δ_of ⟨i, j⟩ := Finset.inf'_le δ_of (Finset.mem_univ ⟨i, j⟩)
      linarith
    exact (Metric.closedBall_subset_closedBall hr_le).trans (hbas_of ⟨i, j⟩)
  · have hr_le : r_min ≤ r_of ⟨i, j⟩ :=
      le_trans (min_le_left _ _) (Finset.inf'_le r_of (Finset.mem_univ ⟨i, j⟩))
    have hn_ge : n_of ⟨i, j⟩ ≤ k :=
      le_trans (Finset.le_sup' n_of (Finset.mem_univ ⟨i, j⟩)) hk
    intro x hx
    have hx_ro : x ∈ Metric.ball (h.attractor i j) (r_of ⟨i, j⟩) :=
      Metric.ball_subset_ball hr_le hx
    have hlip_x := (hcont_of ⟨i, j⟩ k hn_ge).2 x hx_ro (h.attractor i j)
      (Metric.mem_ball_self (hr0 ⟨i, j⟩))
    have hfix : (F i)^[k] (h.attractor i j) = h.attractor i j :=
      Function.iterate_fixed (h.hyperbolic i j).1 k
    rw [Metric.mem_ball, dist_eq_norm] at hx ⊢
    calc
      ‖(F i)^[k] x - h.attractor i j‖
          = ‖(F i)^[k] x - (F i)^[k] (h.attractor i j)‖ := by rw [hfix]
      _ ≤ (1 / 2 : ℝ) * ‖x - h.attractor i j‖ := hlip_x
      _ ≤ 1 * ‖x - h.attractor i j‖ := by linarith [norm_nonneg (x - h.attractor i j)]
      _ < r_min := by simpa using hx
  · have hr_le : r_min ≤ r_of ⟨i, j⟩ :=
      le_trans (min_le_left _ _) (Finset.inf'_le r_of (Finset.mem_univ ⟨i, j⟩))
    have hn_ge : n_of ⟨i, j⟩ ≤ k :=
      le_trans (Finset.le_sup' n_of (Finset.mem_univ ⟨i, j⟩)) hk
    exact (hcont_of ⟨i, j⟩ k hn_ge).2 x (Metric.ball_subset_ball hr_le hx)
      y (Metric.ball_subset_ball hr_le hy)
  · let tr : Triple := (⟨i, j⟩, ⟨r, hr⟩)
    have hε₁_le : ε₁ ≤ η_short tr :=
      le_trans (min_le_right _ _) (Finset.inf'_le η_short (Finset.mem_univ tr))
    exact fun x hx ↦ hη_short_spec tr (Metric.ball_subset_ball hε₁_le hx)
  · let tr : Trans := (⟨i, j⟩, k)
    refine ⟨N_tr tr, Finset.le_sup' N_tr (Finset.mem_univ tr), fun x hx ↦ ?_⟩
    have h2ε : 2 * L_lip * ε ≤ η_tr tr := by
      have h1 : ε ≤ (Finset.univ.inf' hTrans_ne η_tr) / (2 * L_lip) := min_le_right _ _
      have h2 : Finset.univ.inf' hTrans_ne η_tr ≤ η_tr tr :=
        Finset.inf'_le η_tr (Finset.mem_univ tr)
      have h3 : ε * (2 * L_lip) ≤ Finset.univ.inf' hTrans_ne η_tr :=
        (le_div_iff₀ (by linarith)).mp h1
      linarith
    exact htrans_spec tr (Metric.closedBall_subset_closedBall h2ε hx)

/-- Lipschitz bound for `m` iterates of `F i` on `X`. -/
lemma TubeParams.iterate_lip {E U : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
    [Fintype U] {X : Set E} {F : U → E → E} {h : AssumptionUASPS μ X F}
    (P : TubeParams h) (i : U) (m : ℕ) {x y : E} (hx : x ∈ X) (hy : y ∈ X) :
    ‖(F i)^[m] x - (F i)^[m] y‖ ≤ P.L_lip ^ m * ‖x - y‖ := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', pow_succ']
    have hxm : (F i)^[m] x ∈ X := (h.mapsTo_domain i).iterate m hx
    have hym : (F i)^[m] y ∈ X := (h.mapsTo_domain i).iterate m hy
    calc
      ‖F i ((F i)^[m] x) - F i ((F i)^[m] y)‖
          ≤ P.L_lip * ‖(F i)^[m] x - (F i)^[m] y‖ := P.lip i _ hxm _ hym
      _ ≤ P.L_lip * (P.L_lip ^ m * ‖x - y‖) :=
            mul_le_mul_of_nonneg_left ih (by linarith [P.hL_lip])
      _ = P.L_lip * P.L_lip ^ m * ‖x - y‖ := by ring

/-- Iterated `q * P.n_max` contraction by `(1 / 2)^q` on `ball (attractor i j) r_min`. -/
lemma TubeParams.pow_nMax_ball_contract {E U : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
    [Fintype U] {X : Set E} {F : U → E → E} {h : AssumptionUASPS μ X F}
    (P : TubeParams h) (i : U) (j : Fin (h.numAttractors i)) (q : ℕ) :
    MapsTo ((F i)^[q * P.n_max]) (Metric.ball (h.attractor i j) P.r_min)
      (Metric.ball (h.attractor i j) P.r_min) ∧
    ∀ x ∈ Metric.ball (h.attractor i j) P.r_min,
      ∀ y ∈ Metric.ball (h.attractor i j) P.r_min,
        ‖(F i)^[q * P.n_max] x - (F i)^[q * P.n_max] y‖ ≤ (1 / 2 : ℝ) ^ q * ‖x - y‖ := by
  induction q with
  | zero =>
    refine ⟨by simpa using mapsTo_id _, fun x _ y _ ↦ by simp⟩
  | succ q ih =>
    have hsucc : (q + 1) * P.n_max = P.n_max + q * P.n_max := by ring
    refine ⟨fun x hx ↦ ?_, fun x hx y hy ↦ ?_⟩
    · rw [hsucc, Function.iterate_add_apply]
      exact P.ball_mapsTo i j P.n_max le_rfl (ih.1 hx)
    · rw [hsucc, Function.iterate_add_apply, Function.iterate_add_apply, pow_succ']
      calc
        ‖(F i)^[P.n_max] ((F i)^[q * P.n_max] x) - (F i)^[P.n_max] ((F i)^[q * P.n_max] y)‖
            ≤ (1 / 2 : ℝ) * ‖(F i)^[q * P.n_max] x - (F i)^[q * P.n_max] y‖ :=
              P.ball_contract i j P.n_max le_rfl _ (ih.1 hx) _ (ih.1 hy)
        _ ≤ (1 / 2 : ℝ) * ((1 / 2 : ℝ) ^ q * ‖x - y‖) :=
              mul_le_mul_of_nonneg_left (ih.2 x hx y hy) (by norm_num)
        _ = (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ q * ‖x - y‖ := by ring

/-- Arbitrary-length iterate contraction on `closedBall (attractor i j) P.ε`. -/
lemma TubeParams.any_iterate_ball_contract {E U : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
    [Fintype U] {X : Set E} {F : U → E → E} {h : AssumptionUASPS μ X F}
    (P : TubeParams h) (i : U) (j : Fin (h.numAttractors i)) (m : ℕ)
    {y₁ y₂ : E} (hy₁X : y₁ ∈ X) (hy₂X : y₂ ∈ X)
    (hy₁ : y₁ ∈ Metric.closedBall (h.attractor i j) P.ε)
    (hy₂ : y₂ ∈ Metric.closedBall (h.attractor i j) P.ε) :
    ‖(F i)^[m] y₁ - (F i)^[m] y₂‖ ≤
      ((1 / 2 : ℝ) ^ (m / P.n_max) * P.L_lip ^ P.n_max) * ‖y₁ - y₂‖ := by
  let q : ℕ := m / P.n_max
  let r : ℕ := m % P.n_max
  have hr : r < P.n_max := Nat.mod_lt m P.hn_max
  have hmeq : m = q * P.n_max + r := by
    have hdiv : P.n_max * q + r = m := Nat.div_add_mod m P.n_max
    rw [mul_comm] at hdiv
    exact hdiv.symm
  have hr_ball : ∀ y ∈ Metric.closedBall (h.attractor i j) P.ε,
      (F i)^[r] y ∈ Metric.ball (h.attractor i j) P.r_min := by
    intro y hy
    have hy' : y ∈ Metric.ball (h.attractor i j) P.ε₁ :=
      Metric.closedBall_subset_ball (by linarith [P.hε, P.hε_le]) hy
    exact Metric.ball_subset_ball (by linarith [P.hr_min]) (P.short_iterate_maps i j r hr hy')
  have hL_pow : P.L_lip ^ r ≤ P.L_lip ^ P.n_max :=
    pow_le_pow_right₀ P.hL_lip hr.le
  conv_lhs => rw [hmeq, Function.iterate_add_apply, Function.iterate_add_apply]
  calc
    ‖(F i)^[q * P.n_max] ((F i)^[r] y₁) - (F i)^[q * P.n_max] ((F i)^[r] y₂)‖
        ≤ (1 / 2 : ℝ) ^ q * ‖(F i)^[r] y₁ - (F i)^[r] y₂‖ :=
          (P.pow_nMax_ball_contract i j q).2 _ (hr_ball y₁ hy₁) _ (hr_ball y₂ hy₂)
    _ ≤ (1 / 2 : ℝ) ^ q * (P.L_lip ^ r * ‖y₁ - y₂‖) :=
          mul_le_mul_of_nonneg_left (P.iterate_lip i r hy₁X hy₂X) (by positivity)
    _ ≤ ((1 / 2 : ℝ) ^ q * P.L_lip ^ P.n_max) * ‖y₁ - y₂‖ := by
          rw [← mul_assoc]
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hL_pow (by positivity)) (norm_nonneg _)

/-- Strong transition capture and exponential contraction for `m ≥ P.innerSteps` iterates of `F k`.
-/
lemma TubeParams.trans_inner_mapsTo_and_contract_strong {E U : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
    [Fintype U] {X : Set E} {F : U → E → E} {h : AssumptionUASPS μ X F}
    (P : TubeParams h) (i k : U) (j : Fin (h.numAttractors i)) {m : ℕ}
    (hm : P.innerSteps ≤ m) :
    (∀ y ∈ X, y ∈ Metric.closedBall (h.attractor i j) (2 * P.L_lip * P.ε) →
      (F k)^[m] y ∈ Metric.closedBall (h.attractor k (h.transitionIdx i k j)) P.ε) ∧
    (∀ y₁ ∈ X, ∀ y₂ ∈ X,
      y₁ ∈ Metric.closedBall (h.attractor i j) (2 * P.L_lip * P.ε) →
      y₂ ∈ Metric.closedBall (h.attractor i j) (2 * P.L_lip * P.ε) →
        ‖(F k)^[m] y₁ - (F k)^[m] y₂‖ ≤
          ((1 / 2 : ℝ) ^ ((m - P.N_max) / P.n_max) * P.L_lip ^ (P.N_max + P.n_max)) *
            ‖y₁ - y₂‖) := by
  obtain ⟨N, hN_le, hN_map⟩ := P.trans_entry i k j
  let j' := h.transitionIdx i k j
  have hm_ge : N + P.Q * P.n_max ≤ m := le_trans (Nat.add_le_add_right hN_le _) hm
  let q : ℕ := (m - N) / P.n_max
  let r : ℕ := (m - N) % P.n_max
  have hq : P.Q ≤ q := (Nat.le_div_iff_mul_le P.hn_max).mpr (by omega)
  have hq_sub : (m - P.N_max) / P.n_max ≤ q := Nat.div_le_div_right (by omega)
  have hr : r < P.n_max := Nat.mod_lt (m - N) P.hn_max
  have hmeq : m = q * P.n_max + (r + N) := by
    have hdiv : P.n_max * q + r = m - N := Nat.div_add_mod (m - N) P.n_max
    rw [mul_comm] at hdiv
    omega
  have hNr_ball : ∀ y ∈ Metric.closedBall (h.attractor i j) (2 * P.L_lip * P.ε),
      (F k)^[r + N] y ∈ Metric.ball (h.attractor k j') (P.r_min / 2) := by
    intro y hy
    rw [Function.iterate_add_apply]
    exact P.short_iterate_maps k j' r hr
      (Metric.ball_subset_ball (by linarith [P.hε₁]) (hN_map hy))
  have hball_sub : Metric.ball (h.attractor k j') (P.r_min / 2) ⊆
      Metric.ball (h.attractor k j') P.r_min :=
    Metric.ball_subset_ball (by linarith [P.hr_min])
  have hfix : (F k)^[q * P.n_max] (h.attractor k j') = h.attractor k j' :=
    Function.iterate_fixed (h.hyperbolic k j').1 (q * P.n_max)
  have hpow_q : (1 / 2 : ℝ) ^ q ≤ (1 / 2 : ℝ) ^ P.Q :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) hq
  have hpow_q_sub : (1 / 2 : ℝ) ^ q ≤ (1 / 2 : ℝ) ^ ((m - P.N_max) / P.n_max) :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) hq_sub
  refine ⟨fun y _ hy ↦ ?_, fun y₁ hy₁X y₂ hy₂X hy₁ hy₂ ↦ ?_⟩
  · have hz := hNr_ball y hy
    have hz' : dist ((F k)^[r + N] y) (h.attractor k j') < P.r_min / 2 := Metric.mem_ball.mp hz
    rw [dist_eq_norm] at hz'
    rw [hmeq, Function.iterate_add_apply, Metric.mem_closedBall, dist_eq_norm]
    calc
      ‖(F k)^[q * P.n_max] ((F k)^[r + N] y) - h.attractor k j'‖
          = ‖(F k)^[q * P.n_max] ((F k)^[r + N] y) - (F k)^[q * P.n_max] (h.attractor k j')‖ := by
            rw [hfix]
      _ ≤ (1 / 2 : ℝ) ^ q * ‖(F k)^[r + N] y - h.attractor k j'‖ :=
            (P.pow_nMax_ball_contract k j' q).2 _ (hball_sub hz) _
              (Metric.mem_ball_self P.hr_min)
      _ ≤ (1 / 2 : ℝ) ^ P.Q * (P.r_min / 2) :=
            mul_le_mul hpow_q hz'.le (norm_nonneg _) (by positivity)
      _ ≤ P.ε := P.Q_ball
  · have hL_pow : P.L_lip ^ (r + N) ≤ P.L_lip ^ (P.N_max + P.n_max) :=
      pow_le_pow_right₀ P.hL_lip (by omega)
    calc
      ‖(F k)^[m] y₁ - (F k)^[m] y₂‖
          = ‖(F k)^[q * P.n_max] ((F k)^[r + N] y₁) -
              (F k)^[q * P.n_max] ((F k)^[r + N] y₂)‖ := by
            rw [hmeq, Function.iterate_add_apply (F k) (q * P.n_max) (r + N) y₁,
              Function.iterate_add_apply (F k) (q * P.n_max) (r + N) y₂]
      _ ≤ (1 / 2 : ℝ) ^ q * ‖(F k)^[r + N] y₁ - (F k)^[r + N] y₂‖ :=
            (P.pow_nMax_ball_contract k j' q).2 _ (hball_sub (hNr_ball y₁ hy₁)) _
              (hball_sub (hNr_ball y₂ hy₂))
      _ ≤ (1 / 2 : ℝ) ^ ((m - P.N_max) / P.n_max) * (P.L_lip ^ (r + N) * ‖y₁ - y₂‖) :=
            mul_le_mul hpow_q_sub (P.iterate_lip k (r + N) hy₁X hy₂X)
              (norm_nonneg _) (by positivity)
      _ ≤ ((1 / 2 : ℝ) ^ ((m - P.N_max) / P.n_max) * P.L_lip ^ (P.N_max + P.n_max)) *
            ‖y₁ - y₂‖ := by
            rw [← mul_assoc]
            exact mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hL_pow (by positivity)) (norm_nonneg _)

/-- Transition capture and `1 / 2` contraction for `m ≥ P.innerSteps` iterates of `F k`. -/
lemma TubeParams.trans_inner_mapsTo_and_contract {E U : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
    [Fintype U] {X : Set E} {F : U → E → E} {h : AssumptionUASPS μ X F}
    (P : TubeParams h) (i k : U) (j : Fin (h.numAttractors i)) {m : ℕ}
    (hm : P.innerSteps ≤ m) :
    (∀ y ∈ X, y ∈ Metric.closedBall (h.attractor i j) (2 * P.L_lip * P.ε) →
      (F k)^[m] y ∈ Metric.closedBall (h.attractor k (h.transitionIdx i k j)) P.ε) ∧
    (∀ y₁ ∈ X, ∀ y₂ ∈ X,
      y₁ ∈ Metric.closedBall (h.attractor i j) (2 * P.L_lip * P.ε) →
      y₂ ∈ Metric.closedBall (h.attractor i j) (2 * P.L_lip * P.ε) →
        ‖(F k)^[m] y₁ - (F k)^[m] y₂‖ ≤
          ((1 / 2 : ℝ) ^ P.Q * P.L_lip ^ (P.N_max + P.n_max)) * ‖y₁ - y₂‖) := by
  obtain ⟨hmap, hlip⟩ := P.trans_inner_mapsTo_and_contract_strong i k j hm
  have hq : P.Q ≤ (m - P.N_max) / P.n_max :=
    (Nat.le_div_iff_mul_le P.hn_max).mpr (by dsimp [TubeParams.innerSteps] at hm; omega)
  have hpow : (1 / 2 : ℝ) ^ ((m - P.N_max) / P.n_max) ≤ (1 / 2 : ℝ) ^ P.Q :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) hq
  refine ⟨hmap, fun y₁ hy₁X y₂ hy₂X hy₁ hy₂ ↦ le_trans (hlip y₁ hy₁X y₂ hy₂X hy₁ hy₂) ?_⟩
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hpow (pow_nonneg (by linarith [P.hL_lip]) _)) (norm_nonneg _)

/-- Self-block invariance and `1 / 2` contraction on `closedBall (attractor i j) P.ε` for
`m ≥ P.Q * P.n_max` iterates of `F i`. -/
lemma TubeParams.self_block_mapsTo_and_contract {E U : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
    [Fintype U] {X : Set E} {F : U → E → E} {h : AssumptionUASPS μ X F}
    (P : TubeParams h) (i : U) (j : Fin (h.numAttractors i)) {m : ℕ}
    (hm : P.Q * P.n_max ≤ m) :
    (∀ y ∈ X, y ∈ Metric.closedBall (h.attractor i j) P.ε →
      (F i)^[m] y ∈ Metric.closedBall (h.attractor i j) P.ε) ∧
    (∀ y₁ ∈ X, ∀ y₂ ∈ X,
      y₁ ∈ Metric.closedBall (h.attractor i j) P.ε →
      y₂ ∈ Metric.closedBall (h.attractor i j) P.ε →
        ‖(F i)^[m] y₁ - (F i)^[m] y₂‖ ≤ (1 / 2 : ℝ) * ‖y₁ - y₂‖) := by
  let q : ℕ := m / P.n_max
  let r : ℕ := m % P.n_max
  have hq : P.Q ≤ q := (Nat.le_div_iff_mul_le P.hn_max).mpr hm
  have hr : r < P.n_max := Nat.mod_lt m P.hn_max
  have hmeq : m = q * P.n_max + r := by
    have hdiv : P.n_max * q + r = m := Nat.div_add_mod m P.n_max
    rw [mul_comm] at hdiv
    omega
  have hr_ball : ∀ y ∈ Metric.closedBall (h.attractor i j) P.ε,
      (F i)^[r] y ∈ Metric.ball (h.attractor i j) (P.r_min / 2) := by
    intro y hy
    have hy' : y ∈ Metric.ball (h.attractor i j) P.ε₁ :=
      Metric.closedBall_subset_ball (by linarith [P.hε, P.hε_le]) hy
    exact P.short_iterate_maps i j r hr hy'
  have hball_sub : Metric.ball (h.attractor i j) (P.r_min / 2) ⊆
      Metric.ball (h.attractor i j) P.r_min :=
    Metric.ball_subset_ball (by linarith [P.hr_min])
  have hfix : (F i)^[q * P.n_max] (h.attractor i j) = h.attractor i j :=
    Function.iterate_fixed (h.hyperbolic i j).1 (q * P.n_max)
  have hpow_q : (1 / 2 : ℝ) ^ q ≤ (1 / 2 : ℝ) ^ P.Q :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) hq
  refine ⟨fun y _ hy ↦ ?_, fun y₁ hy₁X y₂ hy₂X hy₁ hy₂ ↦ ?_⟩
  · have hz := hr_ball y hy
    have hz' : dist ((F i)^[r] y) (h.attractor i j) < P.r_min / 2 := Metric.mem_ball.mp hz
    rw [dist_eq_norm] at hz'
    rw [hmeq, Function.iterate_add_apply, Metric.mem_closedBall, dist_eq_norm]
    calc
      ‖(F i)^[q * P.n_max] ((F i)^[r] y) - h.attractor i j‖
          = ‖(F i)^[q * P.n_max] ((F i)^[r] y) - (F i)^[q * P.n_max] (h.attractor i j)‖ := by
            rw [hfix]
      _ ≤ (1 / 2 : ℝ) ^ q * ‖(F i)^[r] y - h.attractor i j‖ :=
            (P.pow_nMax_ball_contract i j q).2 _ (hball_sub hz) _
              (Metric.mem_ball_self P.hr_min)
      _ ≤ (1 / 2 : ℝ) ^ P.Q * (P.r_min / 2) :=
            mul_le_mul hpow_q hz'.le (norm_nonneg _) (by positivity)
      _ ≤ P.ε := P.Q_ball
  · conv_lhs => rw [hmeq, Function.iterate_add_apply, Function.iterate_add_apply]
    have hL_pow : P.L_lip ^ r ≤ P.L_lip ^ (P.N_max + P.n_max + 1) :=
      pow_le_pow_right₀ P.hL_lip (by omega)
    calc
      ‖(F i)^[q * P.n_max] ((F i)^[r] y₁) - (F i)^[q * P.n_max] ((F i)^[r] y₂)‖
          ≤ (1 / 2 : ℝ) ^ q * ‖(F i)^[r] y₁ - (F i)^[r] y₂‖ :=
            (P.pow_nMax_ball_contract i j q).2 _ (hball_sub (hr_ball y₁ hy₁)) _
              (hball_sub (hr_ball y₂ hy₂))
      _ ≤ (1 / 2 : ℝ) ^ P.Q * (P.L_lip ^ r * ‖y₁ - y₂‖) :=
            mul_le_mul hpow_q (P.iterate_lip i r hy₁X hy₂X) (norm_nonneg _) (by positivity)
      _ ≤ ((1 / 2 : ℝ) ^ P.Q * P.L_lip ^ (P.N_max + P.n_max + 1)) * ‖y₁ - y₂‖ := by
            rw [← mul_assoc]
            exact mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hL_pow (by positivity)) (norm_nonneg _)
      _ ≤ (1 / 2 : ℝ) * ‖y₁ - y₂‖ :=
            mul_le_mul_of_nonneg_right P.Q_contr (norm_nonneg _)

end UniformParameters

/-! ### Attraction tubes and backward checkpoint sequences -/

section Checkpoints

/-- The $\varepsilon$-attraction tube inside $X$ around the active attractor $x_{v[t]}^{A[t]}$. -/
def TubeParams.tubeSet {E U : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
    [Fintype U] {X : Set E} {F : U → E → E} {h : AssumptionUASPS μ X F}
    (P : TubeParams h) (v : ℤ → U)
    (A : ∀ t : ℤ, Fin (h.numAttractors (v t))) (t : ℤ) : Set X :=
  {x : X | (x : E) ∈ Metric.closedBall (h.attractor (v t) (A t)) P.ε}

/-- Membership characterization for `TubeParams.tubeSet`. -/
@[simp, grind =]
lemma TubeParams.mem_tubeSet_iff {E U : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
    [Fintype U] {X : Set E} {F : U → E → E} {h : AssumptionUASPS μ X F}
    (P : TubeParams h) {v : ℤ → U}
    {A : ∀ t : ℤ, Fin (h.numAttractors (v t))} {t : ℤ} {x : X} :
    x ∈ P.tubeSet v A t ↔ (x : E) ∈ Metric.closedBall (h.attractor (v t) (A t)) P.ε := Iff.rfl

/-- Each attraction tube `P.tubeSet v A t` is nonempty, containing the active attractor. -/
lemma TubeParams.nonempty_tubeSet {E U : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
    [Fintype U] {X : Set E} {F : U → E → E} {h : AssumptionUASPS μ X F}
    (P : TubeParams h) (v : ℤ → U)
    (A : ∀ t : ℤ, Fin (h.numAttractors (v t))) (t : ℤ) :
    (P.tubeSet v A t).Nonempty :=
  ⟨⟨h.attractor (v t) (A t), h.attractor_mem (v t) (A t)⟩,
    Metric.mem_closedBall_self P.hε.le⟩

/-- Each attraction tube `P.tubeSet v A t` is compact in $X$. -/
lemma TubeParams.isCompact_tubeSet {E U : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
    [Fintype U] {X : Set E} {F : U → E → E} {h : AssumptionUASPS μ X F}
    (P : TubeParams h) (v : ℤ → U)
    (A : ∀ t : ℤ, Fin (h.numAttractors (v t))) (t : ℤ) :
    IsCompact (P.tubeSet v A t) := by
  have : CompactSpace X := h.compactSpace_subtype
  exact (Metric.isClosed_closedBall.preimage continuous_subtype_val).isCompact

/-- Two points in `P.tubeSet v A t` are at distance at most `2 * P.ε`. -/
lemma TubeParams.dist_le_two_mul_eps_of_mem_tubeSet {E U : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
    [Fintype U] {X : Set E} {F : U → E → E} {h : AssumptionUASPS μ X F}
    (P : TubeParams h) {v : ℤ → U}
    {A : ∀ t : ℤ, Fin (h.numAttractors (v t))} {t : ℤ}
    {x y : X} (hx : x ∈ P.tubeSet v A t) (hy : y ∈ P.tubeSet v A t) :
    dist x y ≤ 2 * P.ε := by
  rw [Subtype.dist_eq]
  calc
    dist (x : E) (y : E)
        ≤ dist (x : E) (h.attractor (v t) (A t)) +
          dist (h.attractor (v t) (A t)) (y : E) := dist_triangle _ _ _
    _ ≤ P.ε + P.ε := add_le_add (Metric.mem_closedBall.mp hx)
        (by rw [dist_comm]; exact Metric.mem_closedBall.mp hy)
    _ = 2 * P.ε := by ring

/-- Congruence for `h.attractor` across equal mode symbols and equal attractor index values. -/
lemma AssumptionUASPS.attractor_congr {E U : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
    [Fintype U] {X : Set E} {F : U → E → E} (h : AssumptionUASPS μ X F)
    {i₁ i₂ : U} (hi : i₁ = i₂)
    (j₁ : Fin (h.numAttractors i₁)) (j₂ : Fin (h.numAttractors i₂))
    (hj : j₁.1 = j₂.1) :
    h.attractor i₁ j₁ = h.attractor i₂ j₂ := by
  subst hi
  rw [Fin.ext hj]

/-- Congruence for `(h.transitionIdx i k j).1` across equal target mode symbols. -/
lemma AssumptionUASPS.transitionIdx_val_congr {E U : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
    [Fintype U] {X : Set E} {F : U → E → E} (h : AssumptionUASPS μ X F)
    (i : U) {k₁ k₂ : U} (hk : k₁ = k₂) (j : Fin (h.numAttractors i)) :
    (h.transitionIdx i k₁ j).1 = (h.transitionIdx i k₂ j).1 := by
  subst hk
  rfl

/-- On a constant block `v (t₀ + d) = i` for `d < m`, the cocycle reduces to `(F i)^[m]`. -/
lemma coe_cocycle_domainMap_of_constant {E U : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
    [Fintype U] {X : Set E} {F : U → E → E} (h : AssumptionUASPS μ X F)
    {v : ℤ → U} {t₀ : ℤ} {i : U} {m : ℕ}
    (hconst : ∀ d : ℕ, d < m → v (t₀ + (d : ℤ)) = i) (x : X) :
    (cocycle h.domainMap m (SymbolicDynamics.FullShift.shift t₀ v) x).1 =
      (F i)^[m] x.1 := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [cocycle_succ, Function.iterate_succ_apply', AssumptionUASPS.coe_domainMap]
    have hm : v (t₀ + (m : ℤ)) = i := hconst m (Nat.lt_succ_self m)
    simp only [shift_apply, hm]
    rw [ih fun d hd ↦ hconst d (Nat.lt_succ_of_lt hd)]

/-- Uniform Lipschitz bound `P.L_lip ^ m` for `m` cocycle steps on `X`. -/
lemma cocycle_domainMap_lip {E U : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
    [Fintype U] {X : Set E} {F : U → E → E} {h : AssumptionUASPS μ X F}
    (P : TubeParams h) (v : ℤ → U) (t₀ : ℤ) (m : ℕ) (x y : X) :
    dist (cocycle h.domainMap m (SymbolicDynamics.FullShift.shift t₀ v) x)
      (cocycle h.domainMap m (SymbolicDynamics.FullShift.shift t₀ v) y) ≤
      P.L_lip ^ m * dist x y := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [cocycle_succ, cocycle_succ, pow_succ', Subtype.dist_eq, AssumptionUASPS.coe_domainMap,
      AssumptionUASPS.coe_domainMap, dist_eq_norm]
    simp only [shift_apply]
    calc
      ‖F (v (t₀ + m)) (cocycle h.domainMap m (SymbolicDynamics.FullShift.shift t₀ v) x).1 -
          F (v (t₀ + m)) (cocycle h.domainMap m (SymbolicDynamics.FullShift.shift t₀ v) y).1‖
          ≤ P.L_lip *
              ‖(cocycle h.domainMap m (SymbolicDynamics.FullShift.shift t₀ v) x).1 -
                (cocycle h.domainMap m (SymbolicDynamics.FullShift.shift t₀ v) y).1‖ :=
            P.lip _ _ (Subtype.prop _) _ (Subtype.prop _)
      _ ≤ P.L_lip * (P.L_lip ^ m * dist x y) := by
            rw [← dist_eq_norm, ← Subtype.dist_eq]
            exact mul_le_mul_of_nonneg_left ih (by linarith [P.hL_lip])
      _ = P.L_lip * P.L_lip ^ m * dist x y := by ring

/-- When `v t = v (t + 1)`, an entire attractor sequence keeps the same attractor index across the
step `t → t + 1`. -/
lemma entireAttractorSeq_eq_of_constant {E U : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
    [Fintype U] {X : Set E} {F : U → E → E} (h : AssumptionUASPS μ X F)
    {v : ℤ → U} {A : ∀ t : ℤ, Fin (h.numAttractors (v t))}
    (hA : h.IsEntireAttractorSeq v A) {t : ℤ} (hvt : v t = v (t + 1)) :
    (A t).1 = (A (t + 1)).1 := by
  have hmem1 : h.attractor (v t) (A t) ∈
      attractorBasin (F (v (t + 1))) (h.attractor (v (t + 1)) (A (t + 1))) := by
    rw [hA t]
    exact h.attractor_mem_basin (v t) (v (t + 1)) (A t)
  let j' : Fin (h.numAttractors (v (t + 1))) := ⟨(A t).1, by rw [← hvt]; exact (A t).2⟩
  have hmem2 : h.attractor (v t) (A t) ∈
      attractorBasin (F (v (t + 1))) (h.attractor (v (t + 1)) j') := by
    have hfix : F (v (t + 1)) (h.attractor (v t) (A t)) = h.attractor (v t) (A t) := by
      rw [← hvt]
      exact (h.hyperbolic (v t) (A t)).1
    have heq : h.attractor (v (t + 1)) j' = h.attractor (v t) (A t) :=
      h.attractor_congr hvt.symm j' (A t) rfl
    rw [heq]
    exact self_mem_attractorBasin_of_fixedPt hfix
  by_contra hne
  have hattr_ne : h.attractor (v (t + 1)) (A (t + 1)) ≠ h.attractor (v (t + 1)) j' :=
    fun heq ↦ hne (congrArg Fin.val (h.attractor_inj (v (t + 1)) heq)).symm
  exact Set.disjoint_left.mp
    (attractorBasin_disjoint_of_ne (F (v (t + 1))) hattr_ne) hmem1 hmem2

/-- If `v` is not constant on `(-∞, t]`, there exists a largest switch `e < t` with
`v e ≠ v (e + 1)` and `v` constant on `(e, t]`. -/
lemma exists_prev_switch {U : Type*} (v : ℤ → U) (t : ℤ)
    (hnot : ¬ ∀ s : ℤ, s ≤ t → v s = v t) :
    ∃ e : ℤ, e < t ∧ v e ≠ v (e + 1) ∧ ∀ r : ℤ, e < r → r ≤ t → v r = v t := by
  push Not at hnot
  obtain ⟨s₀, hs₀_le, hs₀_ne⟩ := hnot
  have hs₀_lt : s₀ < t := lt_of_le_of_ne hs₀_le fun h ↦ hs₀_ne (congrArg v h)
  have hex : ∃ e : ℤ, s₀ ≤ e ∧ e < t ∧ v e ≠ v (e + 1) := by
    suffices h : ∀ d : ℕ, ∀ s : ℤ, t - s = (d : ℤ) → v s ≠ v t →
        ∃ e : ℤ, s ≤ e ∧ e < t ∧ v e ≠ v (e + 1) from
      h (t - s₀).toNat s₀ (by omega) hs₀_ne
    intro d
    induction d with
    | zero =>
      intro s hs hne
      exfalso
      have hst : s = t := by
        simp only [Nat.cast_zero] at hs
        omega
      exact hne (congrArg v hst)
    | succ d ih =>
      intro s hs hne
      by_cases hstep : v s ≠ v (s + 1)
      · exact ⟨s, le_rfl, by omega, hstep⟩
      · push Not at hstep
        obtain ⟨e, he1, he2, he3⟩ :=
          ih (s + 1) (by push_cast at hs ⊢; omega) (by rw [← hstep]; exact hne)
        exact ⟨e, by omega, he2, he3⟩
  let S : Set ℤ := {e : ℤ | e < t ∧ v e ≠ v (e + 1)}
  obtain ⟨e₀, _, he₀1, he₀2⟩ := hex
  have hSne : S.Nonempty := ⟨e₀, he₀1, he₀2⟩
  have hSbdd : BddAbove S := ⟨t, fun _ h ↦ h.1.le⟩
  let e := sSup S
  have he_mem : e ∈ S := Int.csSup_mem hSne hSbdd
  refine ⟨e, he_mem.1, he_mem.2, fun r hr1 hr2 ↦ ?_⟩
  suffices h : ∀ d : ℕ, ∀ r : ℤ, t - r = (d : ℤ) → e < r → v r = v t from
    h (t - r).toNat r (by omega) hr1
  intro d
  induction d with
  | zero =>
    intro r hr _
    have hrt : r = t := by
      simp only [Nat.cast_zero] at hr
      omega
    subst hrt
    rfl
  | succ d ih =>
    intro r hr hre
    have hlt : r < t := by omega
    have hnotS : r ∉ S := fun hmem ↦ not_lt.mpr (le_csSup hSbdd hmem) hre
    have heq1 : v r = v (r + 1) := by
      by_contra hne
      exact hnotS ⟨hlt, hne⟩
    rw [heq1]
    exact ih (r + 1) (by push_cast at hr ⊢; omega) (by omega)

/-- One backward step in the checkpoint sequence: either step back by `P.mMin` on a constant past
tail, or jump to the last symbol switch strictly before `t`. -/
def stepCheckpoint {E U : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
    [Fintype U] {X : Set E} {F : U → E → E} {h : AssumptionUASPS μ X F}
    (P : TubeParams h) (v : ℤ → U) (t : ℤ) : ℤ := by
  classical
  exact if ∀ s : ℤ, s ≤ t → v s = v t then t - (P.mMin : ℤ)
    else sSup {e : ℤ | e < t ∧ v e ≠ v (e + 1)}

/-- Value of `stepCheckpoint` on a constant past tail. -/
lemma stepCheckpoint_of_const {E U : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
    [Fintype U] {X : Set E} {F : U → E → E} {h : AssumptionUASPS μ X F}
    (P : TubeParams h) {v : ℤ → U} {t : ℤ} (hconst : ∀ s : ℤ, s ≤ t → v s = v t) :
    stepCheckpoint P v t = t - (P.mMin : ℤ) := by
  classical
  simp only [stepCheckpoint, ite_eq_left_iff]
  exact fun h ↦ absurd hconst h

/-- Value of `stepCheckpoint` when `v` is not constant on `(-∞, t]`. -/
lemma stepCheckpoint_of_not_const {E U : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
    [Fintype U] {X : Set E} {F : U → E → E} {h : AssumptionUASPS μ X F}
    (P : TubeParams h) {v : ℤ → U} {t : ℤ} (hnot : ¬ ∀ s : ℤ, s ≤ t → v s = v t) :
    stepCheckpoint P v t = sSup {e : ℤ | e < t ∧ v e ≠ v (e + 1)} := by
  classical
  simp [stepCheckpoint, hnot]

/-- First valid checkpoint at or before time `k`. -/
def firstCheckpoint {E U : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
    [Fintype U] {X : Set E} {F : U → E → E} {h : AssumptionUASPS μ X F}
    (P : TubeParams h) (v : ℤ → U) (k : ℤ) : ℤ := by
  classical
  exact if v k = v (k + 1) then stepCheckpoint P v k else k

/-- Value of `firstCheckpoint` when `v k = v (k + 1)`. -/
lemma firstCheckpoint_of_eq {E U : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
    [Fintype U] {X : Set E} {F : U → E → E} {h : AssumptionUASPS μ X F}
    (P : TubeParams h) {v : ℤ → U} {k : ℤ} (heq : v k = v (k + 1)) :
    firstCheckpoint P v k = stepCheckpoint P v k := by
  classical
  simp [firstCheckpoint, heq]

/-- Value of `firstCheckpoint` when `v k ≠ v (k + 1)`. -/
lemma firstCheckpoint_of_ne {E U : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
    [Fintype U] {X : Set E} {F : U → E → E} {h : AssumptionUASPS μ X F}
    (P : TubeParams h) {v : ℤ → U} {k : ℤ} (hne : v k ≠ v (k + 1)) :
    firstCheckpoint P v k = k := by
  classical
  simp [firstCheckpoint, hne]

/-- A time `t` is a valid checkpoint for `v` if either `v` is constant on `(-∞, t]` or a symbol
transition occurs at `t` (`v t ≠ v (t + 1)`). -/
def IsValidCheckpoint {U : Type*} (v : ℤ → U) (t : ℤ) : Prop :=
  (∀ s : ℤ, s ≤ t → v s = v t) ∨ v t ≠ v (t + 1)

/-- Characterization of `IsValidCheckpoint`. -/
@[simp, grind =]
lemma isValidCheckpoint_iff {U : Type*} {v : ℤ → U} {t : ℤ} :
    IsValidCheckpoint v t ↔ (∀ s : ℤ, s ≤ t → v s = v t) ∨ v t ≠ v (t + 1) := Iff.rfl

/-- `firstCheckpoint P v k` lies at or before `k` and is a valid checkpoint. -/
lemma firstCheckpoint_le_and_valid {E U : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
    [Fintype U] {X : Set E} {F : U → E → E} {h : AssumptionUASPS μ X F}
    (P : TubeParams h) (v : ℤ → U) (k : ℤ) :
    firstCheckpoint P v k ≤ k ∧ IsValidCheckpoint v (firstCheckpoint P v k) := by
  classical
  by_cases hvk : v k = v (k + 1)
  · rw [firstCheckpoint_of_eq P hvk]
    by_cases hconst : ∀ s : ℤ, s ≤ k → v s = v k
    · rw [stepCheckpoint_of_const P hconst]
      have hm := P.two_le_mMin
      refine ⟨by omega, isValidCheckpoint_iff.mpr (Or.inl fun s hs ↦ ?_)⟩
      exact (hconst s (by omega)).trans (hconst (k - (P.mMin : ℤ)) (by omega)).symm
    · rw [stepCheckpoint_of_not_const P hconst]
      obtain ⟨e, he1, he2, _⟩ := exists_prev_switch v k hconst
      have hSne : ({e : ℤ | e < k ∧ v e ≠ v (e + 1)} : Set ℤ).Nonempty := ⟨e, he1, he2⟩
      have hSbdd : BddAbove {e : ℤ | e < k ∧ v e ≠ v (e + 1)} := ⟨k, fun _ h ↦ h.1.le⟩
      have hmem := Int.csSup_mem hSne hSbdd
      exact ⟨hmem.1.le, isValidCheckpoint_iff.mpr (Or.inr hmem.2)⟩
  · rw [firstCheckpoint_of_ne P hvk]
    exact ⟨le_rfl, isValidCheckpoint_iff.mpr (Or.inr hvk)⟩

/-- Tube invariance across any segment of length `≥ Q * n_max` on a constant past tail. -/
lemma tubeSet_mapsTo_of_constant_tail {E U : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
    [Fintype U] {X : Set E} {F : U → E → E} {h : AssumptionUASPS μ X F}
    (P : TubeParams h) {v : ℤ → U}
    {A : ∀ t : ℤ, Fin (h.numAttractors (v t))} (hA : h.IsEntireAttractorSeq v A)
    {s t : ℤ} (hconst : ∀ r : ℤ, r ≤ t → v r = v t)
    (hlen : (P.Q * P.n_max : ℤ) ≤ t - s) :
    MapsTo (cocycle h.domainMap (t - s).toNat (SymbolicDynamics.FullShift.shift s v))
      (P.tubeSet v A s) (P.tubeSet v A t) := by
  have hst_nonneg : 0 ≤ t - s := le_trans (by positivity) hlen
  have hconst_seg : ∀ d : ℕ, d < (t - s).toNat → v (s + (d : ℤ)) = v t := fun d hd ↦
    hconst (s + (d : ℤ)) (by omega)
  have hAs_eq : (A s).1 = (A t).1 := by
    have hstep_A : ∀ d : ℕ, d ≤ (t - s).toNat → (A s).1 = (A (s + (d : ℤ))).1 := by
      intro d hd
      induction d with
      | zero => rw [Nat.cast_zero, add_zero]
      | succ d ih =>
        have h1 : s + ((d + 1 : ℕ) : ℤ) = (s + (d : ℤ)) + 1 := by push_cast; ring
        have hv_eq : v (s + (d : ℤ)) = v ((s + (d : ℤ)) + 1) :=
          (hconst (s + (d : ℤ)) (by omega)).trans
            (hconst ((s + (d : ℤ)) + 1) (by omega)).symm
        rw [h1, ← entireAttractorSeq_eq_of_constant h hA hv_eq]
        exact ih (Nat.le_of_succ_le hd)
    have h := hstep_A (t - s).toNat le_rfl
    have hidx : s + ((t - s).toNat : ℤ) = t := by omega
    rwa [hidx] at h
  have hvs_eq : v s = v t := hconst s (by omega)
  have hattr_eq : h.attractor (v s) (A s) = h.attractor (v t) (A t) :=
    h.attractor_congr hvs_eq (A s) (A t) hAs_eq
  have hm_ge : P.Q * P.n_max ≤ (t - s).toNat := by
    have hqn : ((P.Q * P.n_max : ℕ) : ℤ) = (P.Q * P.n_max : ℤ) := by push_cast; rfl
    omega
  obtain ⟨hself_map, _⟩ := P.self_block_mapsTo_and_contract (v t) (A t) hm_ge
  intro x hx
  change (cocycle h.domainMap (t - s).toNat (shift s v) x).1 ∈
    Metric.closedBall (h.attractor (v t) (A t)) P.ε
  rw [coe_cocycle_domainMap_of_constant h hconst_seg x]
  have hx' : x.1 ∈ Metric.closedBall (h.attractor (v t) (A t)) P.ε := by
    rwa [← hattr_eq]
  exact hself_map x.1 x.2 hx'

end Checkpoints

end Papers.arxiv_2309_04728

end
