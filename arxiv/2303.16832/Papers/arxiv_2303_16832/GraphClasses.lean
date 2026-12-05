module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peter Davies, "Uniting General-Graph and
   Geometric-Based Radio Networks via Independence Number Parametrization", arXiv:2303.16832,
   https://arxiv.org/abs/2303.16832. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Combinatorics.SimpleGraph.Diam
public import Mathlib.Combinatorics.SimpleGraph.Metric

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Nat.Log
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Growth-Bounded and Geometric Graph Classes

This module formalizes Section 1.3 (`sec:classes`, `main.tex:130-148`) of Peter Davies,
*Uniting General-Graph and Geometric-Based Radio Networks via Independence Number
Parametrization* (`arXiv:2303.16832`).

## Main definitions

* `Papers.arxiv_2303_16832.IsGrowthBounded`: polynomially growth-bounded graphs (every
  independent set in every `d`-hop neighborhood has size at most `C * (d + 1) ^ k`).
* `Papers.arxiv_2303_16832.IsUnitDiskGraph`: unit disk graphs in `ℝ²`.
* `Papers.arxiv_2303_16832.IsQuasiUnitDiskGraph`: quasi unit disk graphs in `ℝ²` with
  parameters `0 < r ≤ R`.
* `Papers.arxiv_2303_16832.IsDoublingMetricSpace`: doubling metric spaces with doubling
  constant `b`.
* `Papers.arxiv_2303_16832.IsUnitBallGraph` and `IsQuasiUnitBallGraph`: (quasi) unit ball
  graphs in a metric space.
* `Papers.arxiv_2303_16832.IsUndirectedGeometricRadioNetwork`: undirected geometric radio
  networks with bounded range ratio `rMax / rMin`.

## Main results

* `Papers.arxiv_2303_16832.indepNum_le_of_isGrowthBounded`: connected growth-bounded graphs
  satisfy `α ≤ C * (D + 1) ^ k` (`α = poly(D)`).
* `Papers.arxiv_2303_16832.isGrowthBounded_of_isQuasiUnitDiskGraph`,
  `isGrowthBounded_of_isUnitDiskGraph`, `isGrowthBounded_of_isUndirectedGeometricRadioNetwork`,
  `isGrowthBounded_of_isQuasiUnitBallGraph`, `isGrowthBounded_of_isUnitBallGraph`: all four
  geometric graph classes in Section 1.3 are polynomially growth-bounded.
-/

public section

namespace Papers.arxiv_2303_16832

open Finset Metric MeasureTheory
open scoped ENNReal

/-- A graph `G` is polynomially growth-bounded with constant `C` and degree `k` if for every
vertex `v` and radius `d : ℕ`, every finite independent set contained in the `d`-hop
neighborhood `{u | G.edist v u ≤ d}` has cardinality at most `C * (d + 1) ^ k`
(`main.tex:133`). -/
@[expose] def IsGrowthBounded {V : Type*} (G : SimpleGraph V) (C : ℝ) (k : ℕ) : Prop :=
  ∀ (v : V) (d : ℕ) (S : Finset V),
    (∀ u ∈ S, G.edist v u ≤ d) → G.IsIndepSet (S : Set V) →
      (S.card : ℝ) ≤ C * ((d : ℝ) + 1) ^ k

/-- Existence form of polynomial growth-boundedness (`main.tex:133`). -/
@[expose] def IsPolyGrowthBounded {V : Type*} (G : SimpleGraph V) : Prop :=
  ∃ (C : ℝ) (k : ℕ), 1 ≤ C ∧ IsGrowthBounded G C k

/-- In any connected finite graph of diameter `D`, polynomial growth-boundedness implies
`α ≤ C * (D + 1) ^ k` (`α = poly(D)`, `main.tex:133`). -/
theorem indepNum_le_of_isGrowthBounded {V : Type*} [Finite V] [Nonempty V]
    {G : SimpleGraph V} (hconn : G.Connected) {C : ℝ} {k : ℕ}
    (hgb : IsGrowthBounded G C k) :
    (G.indepNum : ℝ) ≤ C * ((G.diam : ℝ) + 1) ^ k := by
  obtain ⟨S, hS⟩ := G.exists_isNIndepSet_indepNum
  obtain ⟨v⟩ := ‹Nonempty V›
  have hediam : G.ediam ≠ ⊤ := (SimpleGraph.connected_iff_ediam_ne_top).mp hconn
  have hdist : ∀ u ∈ S, G.edist v u ≤ G.diam := by
    intro u _
    calc G.edist v u ≤ G.ediam := G.edist_le_ediam
      _ = (G.diam : ℕ∞) := (SimpleGraph.natCast_diam_eq_ediam_iff.mpr hediam).symm
  have hcard := hgb v G.diam S hdist hS.isIndepSet
  rw [hS.card_eq] at hcard
  exact hcard

/-- In any connected finite graph of diameter `D ≥ 2` satisfying `IsGrowthBounded G C k` with
`1 ≤ C`, the ratio `log α / log D` is bounded by a constant depending only on `C` and `k`. -/
theorem log_indepNum_div_log_diam_le_of_isGrowthBounded {V : Type*} [Finite V] [Nonempty V]
    {G : SimpleGraph V} (hconn : G.Connected) (hD : 2 ≤ G.diam) {C : ℝ} {k : ℕ}
    (hC : 1 ≤ C) (hgb : IsGrowthBounded G C k) :
    Real.log (G.indepNum : ℝ) / Real.log (G.diam : ℝ) ≤
      Real.log C / Real.log 2 + 2 * (k : ℝ) := by
  have hD_pos : (0 : ℝ) < (G.diam : ℝ) := by exact_mod_cast (by omega : 0 < G.diam)
  have hlogD_pos : 0 < Real.log (G.diam : ℝ) :=
    Real.log_pos (by exact_mod_cast (by omega : 1 < G.diam))
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog2_le : Real.log 2 ≤ Real.log (G.diam : ℝ) :=
    Real.log_le_log (by norm_num) (by exact_mod_cast hD)
  by_cases ha0 : G.indepNum = 0
  · rw [ha0, Nat.cast_zero, Real.log_zero, zero_div]
    have hlogC : 0 ≤ Real.log C := Real.log_nonneg hC
    positivity
  · have ha_pos : (0 : ℝ) < (G.indepNum : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero ha0
    have hbound := indepNum_le_of_isGrowthBounded hconn hgb
    have hD1 : (G.diam : ℝ) + 1 ≤ (G.diam : ℝ) ^ (2 : ℕ) := by
      have hD2 : (2 : ℝ) ≤ (G.diam : ℝ) := by exact_mod_cast hD
      nlinarith
    have hbound2 : (G.indepNum : ℝ) ≤ C * ((G.diam : ℝ) ^ (2 * k)) := by
      calc (G.indepNum : ℝ) ≤ C * ((G.diam : ℝ) + 1) ^ k := hbound
        _ ≤ C * ((G.diam : ℝ) ^ (2 : ℕ)) ^ k := by
            gcongr
        _ = C * (G.diam : ℝ) ^ (2 * k) := by rw [← pow_mul]
    have hlog_le :
        Real.log (G.indepNum : ℝ) ≤ Real.log C + 2 * (k : ℝ) * Real.log (G.diam : ℝ) := by
      calc Real.log (G.indepNum : ℝ)
          ≤ Real.log (C * (G.diam : ℝ) ^ (2 * k)) := Real.log_le_log ha_pos hbound2
        _ = Real.log C + Real.log ((G.diam : ℝ) ^ (2 * k)) :=
            Real.log_mul (by linarith) (by positivity)
        _ = Real.log C + ((2 * k : ℕ) : ℝ) * Real.log (G.diam : ℝ) := by rw [Real.log_pow]
        _ = Real.log C + 2 * (k : ℝ) * Real.log (G.diam : ℝ) := by push_cast; ring
    rw [div_le_iff₀ hlogD_pos]
    have hCdiv : Real.log C ≤ (Real.log C / Real.log 2) * Real.log (G.diam : ℝ) := by
      have hlogC : 0 ≤ Real.log C := Real.log_nonneg hC
      calc Real.log C = (Real.log C / Real.log 2) * Real.log 2 := by
            field_simp [ne_of_gt hlog2_pos]
        _ ≤ (Real.log C / Real.log 2) * Real.log (G.diam : ℝ) :=
            mul_le_mul_of_nonneg_left hlog2_le (div_nonneg hlogC (le_of_lt hlog2_pos))
    nlinarith

/-- Any walk of length `l` in a graph whose edges span metric distance at most `R` maps its
endpoints to metric distance at most `l * R`. -/
private theorem dist_pos_le_walk_length_mul {V X : Type*} [PseudoMetricSpace X]
    {G : SimpleGraph V} {pos : V → X} {R : ℝ}
    (hedge : ∀ u v, G.Adj u v → dist (pos u) (pos v) ≤ R)
    {u v : V} (p : G.Walk u v) :
    dist (pos u) (pos v) ≤ (p.length : ℝ) * R := by
  induction p with
  | nil => simp
  | @cons a b c hab p ih =>
    simp only [SimpleGraph.Walk.length_cons, Nat.cast_add, Nat.cast_one]
    calc dist (pos a) (pos c)
        ≤ dist (pos a) (pos b) + dist (pos b) (pos c) := dist_triangle _ _ _
      _ ≤ R + (p.length : ℝ) * R := add_le_add (hedge a b hab) ih
      _ = ((p.length : ℝ) + 1) * R := by ring

private theorem dist_pos_le_edist_mul {V X : Type*} [PseudoMetricSpace X]
    {G : SimpleGraph V} {pos : V → X} {R : ℝ} (hR : 0 ≤ R)
    (hedge : ∀ u v, G.Adj u v → dist (pos u) (pos v) ≤ R)
    {u v : V} {d : ℕ} (hd : G.edist u v ≤ d) :
    dist (pos u) (pos v) ≤ (d : ℝ) * R := by
  have hne : G.edist u v ≠ ⊤ := ne_top_of_le_ne_top (ENat.natCast_ne_top d) hd
  have hreach : G.Reachable u v := G.reachable_of_edist_ne_top hne
  obtain ⟨p, hp⟩ := hreach.exists_walk_length_eq_edist
  have hlen : p.length ≤ d := by
    have : (p.length : ℕ∞) ≤ (d : ℕ∞) := hp.symm ▸ hd
    exact_mod_cast this
  calc dist (pos u) (pos v)
      ≤ (p.length : ℝ) * R := dist_pos_le_walk_length_mul hedge p
    _ ≤ (d : ℝ) * R := mul_le_mul_of_nonneg_right (by exact_mod_cast hlen) hR

/-- A quasi unit disk graph in `ℝ²` (`EuclideanSpace ℝ (Fin 2)`) with parameters `0 < r ≤ R`
(`main.tex:141`): pairs at Euclidean distance `< r` must be adjacent, and adjacent pairs have
Euclidean distance `≤ R`. -/
@[expose] def IsQuasiUnitDiskGraph {V : Type*} (G : SimpleGraph V)
    (pos : V → EuclideanSpace ℝ (Fin 2)) (r R : ℝ) : Prop :=
  0 < r ∧ r ≤ R ∧
    (∀ u v, u ≠ v → dist (pos u) (pos v) < r → G.Adj u v) ∧
    (∀ u v, G.Adj u v → dist (pos u) (pos v) ≤ R)

/-- A unit disk graph in `ℝ²` (`main.tex:139`): two distinct nodes are adjacent iff their
Euclidean distance is at most `1`. -/
@[expose] def IsUnitDiskGraph {V : Type*} (G : SimpleGraph V)
    (pos : V → EuclideanSpace ℝ (Fin 2)) : Prop :=
  ∀ u v, G.Adj u v ↔ u ≠ v ∧ dist (pos u) (pos v) ≤ 1

/-- An undirected geometric radio network in `ℝ²` with transmission ranges in `[rMin, rMax]`
(`main.tex:146`): two distinct nodes are adjacent iff their Euclidean distance is at most both
of their ranges. -/
@[expose] def IsUndirectedGeometricRadioNetwork {V : Type*} (G : SimpleGraph V)
    (pos : V → EuclideanSpace ℝ (Fin 2)) (range : V → ℝ) (rMin rMax : ℝ) : Prop :=
  0 < rMin ∧ rMin ≤ rMax ∧
    (∀ v, rMin ≤ range v ∧ range v ≤ rMax) ∧
    (∀ u v, G.Adj u v ↔
      u ≠ v ∧ dist (pos u) (pos v) ≤ range u ∧ dist (pos u) (pos v) ≤ range v)

/-- Every quasi unit disk graph with parameters `0 < r ≤ R` is polynomially growth-bounded with
`O((d R / r)^2)` independent-set packing bound (`main.tex:141`). -/
theorem isGrowthBounded_of_isQuasiUnitDiskGraph {V : Type*} {G : SimpleGraph V}
    {pos : V → EuclideanSpace ℝ (Fin 2)} {r R : ℝ}
    (hq : IsQuasiUnitDiskGraph G pos r R) :
    IsGrowthBounded G ((2 * R / r) ^ 2) 2 := by
  rcases hq with ⟨hr, hrR, hnear, hfar⟩
  have hR : 0 ≤ R := le_trans (le_of_lt hr) hrR
  intro v d S hdist hIndep
  have hsep : ∀ u₁ ∈ S, ∀ u₂ ∈ S, u₁ ≠ u₂ → r ≤ dist (pos u₁) (pos u₂) := by
    intro u₁ hu₁ u₂ hu₂ hne
    by_contra hlt
    push Not at hlt
    exact hIndep hu₁ hu₂ hne (hnear u₁ u₂ hne hlt)
  have hdisj : (S : Set V).PairwiseDisjoint (fun u ↦ Metric.ball (pos u) (r / 2)) := by
    intro u₁ hu₁ u₂ hu₂ hne
    rw [Function.onFun, Set.disjoint_left]
    intro z hz₁ hz₂
    have h1 : dist z (pos u₁) < r / 2 := by simpa [Metric.mem_ball] using hz₁
    have h2 : dist z (pos u₂) < r / 2 := by simpa [Metric.mem_ball] using hz₂
    have htri : dist (pos u₁) (pos u₂) ≤ dist (pos u₁) z + dist z (pos u₂) :=
      dist_triangle _ _ _
    rw [dist_comm (pos u₁) z] at htri
    linarith [hsep u₁ hu₁ u₂ hu₂ hne]
  have hsub : (⋃ u ∈ S, Metric.ball (pos u) (r / 2)) ⊆
      Metric.ball (pos v) ((d : ℝ) * R + r / 2) := by
    intro z hz
    simp only [Set.mem_iUnion, Metric.mem_ball] at hz ⊢
    rcases hz with ⟨u, hu, hzu⟩
    have hvu : dist (pos v) (pos u) ≤ (d : ℝ) * R :=
      dist_pos_le_edist_mul hR hfar (hdist u hu)
    calc dist z (pos v)
        ≤ dist z (pos u) + dist (pos u) (pos v) := dist_triangle _ _ _
      _ < r / 2 + (d : ℝ) * R := by rw [dist_comm (pos u) (pos v)]; linarith
      _ = (d : ℝ) * R + r / 2 := by ring
  have hmeas : ∑ u ∈ S, volume (Metric.ball (pos u) (r / 2)) ≤
      volume (Metric.ball (pos v) ((d : ℝ) * R + r / 2)) := by
    rw [← MeasureTheory.measure_biUnion_finset hdisj (fun _ _ ↦ Metric.isOpen_ball.measurableSet)]
    exact MeasureTheory.measure_mono hsub
  simp_rw [EuclideanSpace.volume_ball_fin_two] at hmeas
  rw [Finset.sum_const, nsmul_eq_mul] at hmeas
  have hpi_pos : (0 : ℝ) < Real.pi := Real.pi_pos
  have hpi_ne : ENNReal.ofReal Real.pi ≠ 0 := by
    simpa [ENNReal.ofReal_eq_zero] using hpi_pos
  have hpi_top : ENNReal.ofReal Real.pi ≠ ⊤ := ENNReal.ofReal_ne_top
  have hr2_nonneg : 0 ≤ r / 2 := by linarith
  have hbig_nonneg : 0 ≤ (d : ℝ) * R + r / 2 := by positivity
  have hreal : (S.card : ℝ) * (r / 2) ^ 2 * Real.pi ≤ ((d : ℝ) * R + r / 2) ^ 2 * Real.pi := by
    have hconv :
        ENNReal.ofReal ((S.card : ℝ) * (r / 2) ^ 2 * Real.pi) ≤
          ENNReal.ofReal (((d : ℝ) * R + r / 2) ^ 2 * Real.pi) := by
      have hlhs : ENNReal.ofReal ((S.card : ℝ) * (r / 2) ^ 2 * Real.pi) =
          (S.card : ℝ≥0∞) * (ENNReal.ofReal (r / 2) ^ 2 * ENNReal.ofReal Real.pi) := by
        rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (Nat.cast_nonneg _),
          ENNReal.ofReal_pow hr2_nonneg, ENNReal.ofReal_natCast, mul_assoc]
      have hrhs : ENNReal.ofReal (((d : ℝ) * R + r / 2) ^ 2 * Real.pi) =
          ENNReal.ofReal ((d : ℝ) * R + r / 2) ^ 2 * ENNReal.ofReal Real.pi := by
        rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow hbig_nonneg]
      rw [hlhs, hrhs]
      exact hmeas
    exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hconv
  have hdiv : (S.card : ℝ) * (r / 2) ^ 2 ≤ ((d : ℝ) * R + r / 2) ^ 2 :=
    le_of_mul_le_mul_right hreal hpi_pos
  have hr2_sq_pos : 0 < (r / 2) ^ 2 := by positivity
  have hcard_le : (S.card : ℝ) ≤ (((d : ℝ) * R + r / 2) / (r / 2)) ^ 2 := by
    rw [div_pow, le_div_iff₀ hr2_sq_pos]
    exact hdiv
  have hratio : ((d : ℝ) * R + r / 2) / (r / 2) ≤ (2 * R / r) * ((d : ℝ) + 1) := by
    have h1 : ((d : ℝ) * R + r / 2) / (r / 2) = (2 * R / r) * (d : ℝ) + 1 := by
      field_simp [ne_of_gt hr]
    have h2 : (1 : ℝ) ≤ 2 * R / r := by
      rw [le_div_iff₀ hr]
      linarith
    rw [h1]
    nlinarith
  calc (S.card : ℝ)
      ≤ (((d : ℝ) * R + r / 2) / (r / 2)) ^ 2 := hcard_le
    _ ≤ ((2 * R / r) * ((d : ℝ) + 1)) ^ 2 := by
        exact pow_le_pow_left₀ (by positivity) hratio 2
    _ = (2 * R / r) ^ 2 * ((d : ℝ) + 1) ^ 2 := by ring

/-- Every unit disk graph in `ℝ²` is polynomially growth-bounded with `O(d^2)` independent-set
bound (`main.tex:139`). -/
theorem isGrowthBounded_of_isUnitDiskGraph {V : Type*} {G : SimpleGraph V}
    {pos : V → EuclideanSpace ℝ (Fin 2)} (hudg : IsUnitDiskGraph G pos) :
    IsGrowthBounded G 4 2 := by
  have hq : IsQuasiUnitDiskGraph G pos 1 1 :=
    ⟨zero_lt_one, le_rfl,
      fun u v hne hlt ↦ (hudg u v).mpr ⟨hne, le_of_lt hlt⟩,
      fun u v hadj ↦ ((hudg u v).mp hadj).2⟩
  have h1 := isGrowthBounded_of_isQuasiUnitDiskGraph hq
  have h4 : (2 * (1 : ℝ) / 1) ^ 2 = 4 := by norm_num
  rwa [h4] at h1

/-- Every undirected geometric radio network with bounded range ratio `rMax / rMin` is
polynomially growth-bounded (`main.tex:146`). -/
theorem isGrowthBounded_of_isUndirectedGeometricRadioNetwork {V : Type*} {G : SimpleGraph V}
    {pos : V → EuclideanSpace ℝ (Fin 2)} {range : V → ℝ} {rMin rMax : ℝ}
    (hgrn : IsUndirectedGeometricRadioNetwork G pos range rMin rMax) :
    IsGrowthBounded G ((2 * rMax / rMin) ^ 2) 2 := by
  rcases hgrn with ⟨hrMin, hrMinMax, hrange, hadj⟩
  have hq : IsQuasiUnitDiskGraph G pos rMin rMax := by
    refine ⟨hrMin, hrMinMax, fun u v hne hlt ↦ ?_, fun u v h ↦ ?_⟩
    · exact (hadj u v).mpr ⟨hne, le_trans (le_of_lt hlt) (hrange u).1,
        le_trans (le_of_lt hlt) (hrange v).1⟩
    · exact le_trans ((hadj u v).mp h).2.1 (hrange u).2
  exact isGrowthBounded_of_isQuasiUnitDiskGraph hq

/-- A metric space `X` is doubling with doubling constant `b : ℕ` if every open ball of radius
`r > 0` can be covered by at most `b` open balls of radius `r / 2` (`main.tex:143`). -/
@[expose] def IsDoublingMetricSpace (X : Type*) [PseudoMetricSpace X] (b : ℕ) : Prop :=
  ∀ (x : X) (r : ℝ), 0 < r →
    ∃ F : Finset X, F.card ≤ b ∧ Metric.ball x r ⊆ ⋃ y ∈ F, Metric.ball y (r / 2)

/-- Iterated doubling cover: any ball of radius `r > 0` in a `b`-doubling metric space is covered
by at most `b ^ m` balls of radius `r / 2 ^ m`. -/
theorem isDoublingMetricSpace_iter {X : Type*} [PseudoMetricSpace X] {b : ℕ}
    (hd : IsDoublingMetricSpace X b) (m : ℕ) (x : X) (r : ℝ) (hr : 0 < r) :
    ∃ F : Finset X, F.card ≤ b ^ m ∧ Metric.ball x r ⊆ ⋃ y ∈ F, Metric.ball y (r / 2 ^ m) := by
  classical
  induction m with
  | zero =>
    refine ⟨{x}, by simp, ?_⟩
    simp
  | succ m ih =>
    obtain ⟨F, hFcard, hFcov⟩ := ih
    have hrm : 0 < r / 2 ^ m := by positivity
    choose G hGcard hGcov using fun y : X ↦ hd y (r / 2 ^ m) hrm
    refine ⟨F.biUnion G, ?_, ?_⟩
    · calc (F.biUnion G).card
          ≤ ∑ y ∈ F, (G y).card := Finset.card_biUnion_le
        _ ≤ ∑ _y ∈ F, b := Finset.sum_le_sum fun y _ ↦ hGcard y
        _ = F.card * b := by simp
        _ ≤ b ^ m * b := Nat.mul_le_mul_right b hFcard
        _ = b ^ (m + 1) := by rw [pow_succ]
    · intro z hz
      have hz1 := hFcov hz
      simp only [Set.mem_iUnion] at hz1 ⊢
      rcases hz1 with ⟨y, hyF, hzy⟩
      have hz2 := hGcov y hzy
      simp only [Set.mem_iUnion] at hz2
      rcases hz2 with ⟨w, hwG, hzw⟩
      refine ⟨w, Finset.mem_biUnion.mpr ⟨y, hyF, hwG⟩, ?_⟩
      have hrad : r / 2 ^ m / 2 = r / 2 ^ (m + 1) := by
        rw [div_div, pow_succ]
      simpa [hrad] using hzw

/-- A quasi unit ball graph in a general metric space `X` with parameters `0 < r ≤ R`
(`main.tex:143`). -/
@[expose] def IsQuasiUnitBallGraph {V X : Type*} [PseudoMetricSpace X] (G : SimpleGraph V)
    (pos : V → X) (r R : ℝ) : Prop :=
  0 < r ∧ r ≤ R ∧
    (∀ u v, u ≠ v → dist (pos u) (pos v) < r → G.Adj u v) ∧
    (∀ u v, G.Adj u v → dist (pos u) (pos v) ≤ R)

/-- A unit ball graph in a general metric space `X` (`main.tex:143`). -/
@[expose] def IsUnitBallGraph {V X : Type*} [PseudoMetricSpace X] (G : SimpleGraph V)
    (pos : V → X) : Prop :=
  ∀ u v, G.Adj u v ↔ u ≠ v ∧ dist (pos u) (pos v) ≤ 1

/-- Every quasi unit ball graph in a `b`-doubling metric space (`1 ≤ b`) is polynomially
growth-bounded with degree `Nat.clog 2 b` (in particular `d ^ O(b)`, `main.tex:143`). -/
theorem isGrowthBounded_of_isQuasiUnitBallGraph {V X : Type*} [PseudoMetricSpace X]
    {G : SimpleGraph V} {pos : V → X} {r R : ℝ} {b : ℕ}
    (hb : 1 ≤ b) (hd : IsDoublingMetricSpace X b)
    (hq : IsQuasiUnitBallGraph G pos r R) :
    IsGrowthBounded G ((4 * R / r) ^ (Nat.clog 2 b) * (b : ℝ)) (Nat.clog 2 b) := by
  classical
  rcases hq with ⟨hr, hrR, hnear, hfar⟩
  have hR_pos : 0 < R := lt_of_lt_of_le hr hrR
  have hR : 0 ≤ R := le_of_lt hR_pos
  intro v d S hdist hIndep
  let bigR : ℝ := ((d : ℝ) + 1) * R
  have hbigR_pos : 0 < bigR := by positivity
  let ratio : ℕ := Nat.ceil (2 * bigR / r)
  let m : ℕ := Nat.clog 2 ratio
  have hratio_pos : 1 ≤ ratio := by
    have h1 : (1 : ℝ) ≤ 2 * bigR / r := by
      rw [le_div_iff₀ hr]
      have hd1 : (1 : ℝ) ≤ (d : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) d]
      nlinarith
    exact_mod_cast le_trans h1 (Nat.le_ceil _)
  have hpow_ge : (2 * bigR / r : ℝ) ≤ (2 : ℝ) ^ m := by
    have h1 : (ratio : ℝ) ≤ (2 : ℝ) ^ m := by
      exact_mod_cast Nat.le_pow_clog (by norm_num : 1 < 2) ratio
    exact le_trans (Nat.le_ceil _) h1
  have hrad_le : bigR / 2 ^ m ≤ r / 2 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    have h2 := (div_le_iff₀ hr).mp hpow_ge
    linarith
  obtain ⟨F, hFcard, hFcov⟩ := isDoublingMetricSpace_iter hd m (pos v) bigR hbigR_pos
  -- Each vertex `u ∈ S` falls in some ball `Metric.ball y (bigR / 2^m)` with `y ∈ F`.
  have hin : ∀ u ∈ S, ∃ y ∈ F, pos u ∈ Metric.ball y (bigR / 2 ^ m) := by
    intro u hu
    have hvu : dist (pos v) (pos u) ≤ (d : ℝ) * R :=
      dist_pos_le_edist_mul hR hfar (hdist u hu)
    have hmem : pos u ∈ Metric.ball (pos v) bigR := by
      rw [Metric.mem_ball, dist_comm]
      dsimp [bigR]
      linarith
    have hcov := hFcov hmem
    simp only [Set.mem_iUnion, exists_prop] at hcov
    exact hcov
  -- By the triangle inequality, no ball of radius `≤ r / 2` can contain two distinct nodes of `S`.
  have hinj : ∀ u₁ ∈ S, ∀ u₂ ∈ S, ∀ y : X,
      pos u₁ ∈ Metric.ball y (bigR / 2 ^ m) →
      pos u₂ ∈ Metric.ball y (bigR / 2 ^ m) → u₁ = u₂ := by
    intro u₁ hu₁ u₂ hu₂ y h₁ h₂
    by_contra hne
    rw [Metric.mem_ball] at h₁ h₂
    have htri : dist (pos u₁) (pos u₂) < r := by
      calc dist (pos u₁) (pos u₂)
          ≤ dist (pos u₁) y + dist y (pos u₂) := dist_triangle _ _ _
        _ < bigR / 2 ^ m + bigR / 2 ^ m := by rw [dist_comm y (pos u₂)]; linarith
        _ ≤ r / 2 + r / 2 := by linarith
        _ = r := by ring
    exact hIndep hu₁ hu₂ hne (hnear u₁ u₂ hne htri)
  -- Construct an injection from `S` into `F`.
  let f : V → X := fun u ↦ if h : u ∈ S then Classical.choose (hin u h) else pos v
  have hf_mem : ∀ u ∈ S, f u ∈ F := fun u hu ↦ by
    simp only [f, hu, ↓reduceDIte]
    exact (Classical.choose_spec (hin u hu)).1
  have hf_inj : Set.InjOn f (S : Set V) := by
    intro u₁ hu₁ u₂ hu₂ heq
    have hu₁' : u₁ ∈ S := Finset.mem_coe.mp hu₁
    have hu₂' : u₂ ∈ S := Finset.mem_coe.mp hu₂
    have h1 : pos u₁ ∈ Metric.ball (f u₁) (bigR / 2 ^ m) := by
      simp only [f, hu₁', ↓reduceDIte]
      exact (Classical.choose_spec (hin u₁ hu₁')).2
    have h2 : pos u₂ ∈ Metric.ball (f u₂) (bigR / 2 ^ m) := by
      simp only [f, hu₂', ↓reduceDIte]
      exact (Classical.choose_spec (hin u₂ hu₂')).2
    rw [heq] at h1
    exact hinj u₁ hu₁' u₂ hu₂' (f u₂) h1 h2
  have hScard : S.card ≤ b ^ m := by
    calc S.card = (S.image f).card := (Finset.card_image_of_injOn hf_inj).symm
      _ ≤ F.card := Finset.card_le_card (Finset.image_subset_iff.mpr hf_mem)
      _ ≤ b ^ m := hFcard
  -- Bound `b ^ m` in terms of `((4 * R / r) * (d + 1)) ^ (Nat.clog 2 b) * b`.
  have hb_pow : b ≤ 2 ^ (Nat.clog 2 b) := Nat.le_pow_clog (by norm_num : 1 < 2) b
  have hm_bound : (2 : ℝ) ^ m ≤ 4 * bigR / r := by
    by_cases hm0 : m = 0
    · rw [hm0, pow_zero]
      have hd1 : (1 : ℝ) ≤ (d : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) d]
      rw [le_div_iff₀ hr]
      dsimp [bigR]
      nlinarith
    · have hratio_gt1 : 1 < ratio := by
        by_contra h1
        have hr1 : ratio = 1 := by omega
        have : m = 0 := by simp [m, hr1]
        exact hm0 this
      have hgt : 2 ^ (m - 1) < ratio :=
        Nat.pow_pred_clog_lt_self (b := 2) hratio_gt1
      have hceil_lt : (ratio : ℝ) < 2 * bigR / r + 1 := Nat.ceil_lt_add_one (by positivity)
      have hpow_m : (2 : ℝ) ^ m = 2 * (2 : ℝ) ^ (m - 1) := by
        rw [← pow_succ', show m - 1 + 1 = m by omega]
      have hgtR : ((2 : ℝ) ^ (m - 1)) ≤ (ratio : ℝ) - 1 := by
        have : 2 ^ (m - 1) + 1 ≤ ratio := hgt
        have hcast : ((2 ^ (m - 1) + 1 : ℕ) : ℝ) ≤ (ratio : ℝ) := by exact_mod_cast this
        push_cast at hcast
        linarith
      rw [hpow_m]
      have h4 : 2 * (2 * bigR / r) = 4 * bigR / r := by ring
      linarith
  have hbm_le : (b : ℝ) ^ m ≤ ((4 * bigR / r) ^ (Nat.clog 2 b)) * (b : ℝ) := by
    have hb_le : (b : ℝ) ≤ (2 : ℝ) ^ (Nat.clog 2 b) := by exact_mod_cast hb_pow
    have hbm1 : (b : ℝ) ^ m ≤ ((2 : ℝ) ^ m) ^ (Nat.clog 2 b) := by
      calc (b : ℝ) ^ m ≤ ((2 : ℝ) ^ (Nat.clog 2 b)) ^ m :=
            pow_le_pow_left₀ (Nat.cast_nonneg b) hb_le m
        _ = (2 : ℝ) ^ (Nat.clog 2 b * m) := by rw [← pow_mul]
        _ = (2 : ℝ) ^ (m * Nat.clog 2 b) := by rw [mul_comm]
        _ = ((2 : ℝ) ^ m) ^ (Nat.clog 2 b) := by rw [pow_mul]
    have h1_le_b : (1 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb
    calc (b : ℝ) ^ m ≤ ((2 : ℝ) ^ m) ^ (Nat.clog 2 b) := hbm1
      _ ≤ (4 * bigR / r) ^ (Nat.clog 2 b) :=
          pow_le_pow_left₀ (by positivity) hm_bound _
      _ ≤ (4 * bigR / r) ^ (Nat.clog 2 b) * (b : ℝ) :=
          le_mul_of_one_le_right (by positivity) h1_le_b
  calc (S.card : ℝ)
      ≤ (b : ℝ) ^ m := by exact_mod_cast hScard
    _ ≤ (4 * bigR / r) ^ (Nat.clog 2 b) * (b : ℝ) := hbm_le
    _ = ((4 * R / r) * ((d : ℝ) + 1)) ^ (Nat.clog 2 b) * (b : ℝ) := by
        congr 2; dsimp [bigR]; ring
    _ = (4 * R / r) ^ (Nat.clog 2 b) * (b : ℝ) * ((d : ℝ) + 1) ^ (Nat.clog 2 b) := by
        rw [mul_pow]; ring

/-- Every unit ball graph in a `b`-doubling metric space (`1 ≤ b`) is polynomially
growth-bounded (`main.tex:143`). -/
theorem isGrowthBounded_of_isUnitBallGraph {V X : Type*} [PseudoMetricSpace X]
    {G : SimpleGraph V} {pos : V → X} {b : ℕ}
    (hb : 1 ≤ b) (hd : IsDoublingMetricSpace X b)
    (hubg : IsUnitBallGraph G pos) :
    IsGrowthBounded G ((4 : ℝ) ^ (Nat.clog 2 b) * (b : ℝ)) (Nat.clog 2 b) := by
  have hq : IsQuasiUnitBallGraph G pos 1 1 :=
    ⟨zero_lt_one, le_rfl,
      fun u v hne hlt ↦ (hubg u v).mpr ⟨hne, le_of_lt hlt⟩,
      fun u v hadj ↦ ((hubg u v).mp hadj).2⟩
  simpa using isGrowthBounded_of_isQuasiUnitBallGraph hb hd hq

end Papers.arxiv_2303_16832
