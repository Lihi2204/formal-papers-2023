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

public import Papers.arxiv_2303_16832.GraphClasses
public import Papers.arxiv_2303_16832.RadioModel
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Combinatorics.SimpleGraph.Diam
public import Mathlib.Probability.Distributions.Exponential

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Probability.Distributions.Exponential.Basic

/-!
# Independence-Number-Parametrized Exponential Clustering (`Partition(β, MIS)`)

Formalizes Sections 2–3 (`main.tex:230-395`) of Peter Davies (`arXiv:2303.16832`):
* Graph metric & MIS ball-growth quantities (`misCount`, `clusterT`, `clusterB`, `clusterS`,
  `misBallCount`, `indepNum_ge_half_diam_add_one`).
* Continuous `Partition(β, M)` & Lemma `lem:edist` (`expShiftMeasure`, `clusterMaxDist`,
  `prob_clusterWinner_exp_le`, `expected_clusterDist_exp_le`).
* Lemma `lem:cl:goodj` (`clusterS_le_of_goodj`), Lemma `cl:goodj-cond` (`badScale_card_lt`), and
  Theorem `thm:cprop` (`thm_cprop_exp`) + `CD21` Theorem 2.2 (`thm_oldcprop_exp`).
-/

public section

namespace Papers.arxiv_2303_16832

open Finset MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology

section MetricAndQuantities

/-- Number `m_i` of vertices in `M` at graph distance exactly `i` from `v` (`main.tex:274`). -/
noncomputable def misCount {V : Type*} (G : SimpleGraph V) (M : Finset V) (v : V) (i : ℕ) : ℕ := by
  classical
  exact (M.filter (fun u ↦ G.dist v u = i)).card

/-- Cumulative count `s_j = ∑_{i=0}^{2^{j+1}} m_i` of vertices in `M` within distance `2^{j+1}`
from `v` (`main.tex:285`). -/
noncomputable def misBallCount {V : Type*} (G : SimpleGraph V) (M : Finset V) (v : V) (j : ℕ) : ℕ :=
  ∑ i ∈ Finset.range (2 ^ (j + 1) + 1), misCount G M v i

/-- Exponentially weighted distance numerator `T_β = ∑_{i=0}^D i m_i e^{-i β}`
(`main.tex:274`). -/
noncomputable def clusterT {V : Type*} (G : SimpleGraph V) (M : Finset V)
    (β : ℝ) (v : V) : ℝ :=
  ∑ i ∈ Finset.range (G.diam + 1),
    (i : ℝ) * (misCount G M v i : ℝ) * Real.exp (-(i : ℝ) * β)

/-- Exponentially weighted mass denominator `B_β = ∑_{i=0}^D m_i e^{-i β}` (`main.tex:274`). -/
noncomputable def clusterB {V : Type*} (G : SimpleGraph V) (M : Finset V)
    (β : ℝ) (v : V) : ℝ :=
  ∑ i ∈ Finset.range (G.diam + 1), (misCount G M v i : ℝ) * Real.exp (-(i : ℝ) * β)

/-- Ratio `S_β = T_β / B_β` governing expected distance to cluster center (`main.tex:274`). -/
noncomputable def clusterS {V : Type*} (G : SimpleGraph V) (M : Finset V)
    (β : ℝ) (v : V) : ℝ :=
  clusterT G M β v / clusterB G M β v

theorem dist_le_diam_of_connected {V : Type*} [Finite V] {G : SimpleGraph V}
    (hconn : G.Connected) (u v : V) : G.dist u v ≤ G.diam := by
  have : Nonempty V := hconn.nonempty
  have hne : G.ediam ≠ ⊤ := G.connected_iff_ediam_ne_top.mp hconn
  exact G.dist_le_diam hne

theorem clusterT_eq_sum {V : Type*} [Finite V] {G : SimpleGraph V} (hconn : G.Connected)
    (M : Finset V) (β : ℝ) (v : V) :
    clusterT G M β v = ∑ u ∈ M, (G.dist v u : ℝ) * Real.exp (-(G.dist v u : ℝ) * β) := by
  classical
  unfold clusterT misCount
  have hmaps : ∀ u ∈ M, G.dist v u ∈ Finset.range (G.diam + 1) := fun u _ ↦
    Finset.mem_range.mpr (Nat.lt_succ_of_le (dist_le_diam_of_connected hconn v u))
  rw [← Finset.sum_fiberwise_of_maps_to (g := fun u ↦ G.dist v u) hmaps]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hcongr : ∑ u ∈ M.filter (fun u ↦ G.dist v u = i),
      (G.dist v u : ℝ) * Real.exp (-(G.dist v u : ℝ) * β) =
      ∑ _u ∈ M.filter (fun u ↦ G.dist v u = i), (i : ℝ) * Real.exp (-(i : ℝ) * β) :=
    Finset.sum_congr rfl fun u hu ↦ by rw [(Finset.mem_filter.mp hu).2]
  rw [hcongr, Finset.sum_const, nsmul_eq_mul]; ring

theorem clusterB_eq_sum {V : Type*} [Finite V] {G : SimpleGraph V} (hconn : G.Connected)
    (M : Finset V) (β : ℝ) (v : V) :
    clusterB G M β v = ∑ u ∈ M, Real.exp (-(G.dist v u : ℝ) * β) := by
  classical
  unfold clusterB misCount
  have hmaps : ∀ u ∈ M, G.dist v u ∈ Finset.range (G.diam + 1) := fun u _ ↦
    Finset.mem_range.mpr (Nat.lt_succ_of_le (dist_le_diam_of_connected hconn v u))
  rw [← Finset.sum_fiberwise_of_maps_to (g := fun u ↦ G.dist v u) hmaps]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hcongr : ∑ u ∈ M.filter (fun u ↦ G.dist v u = i), Real.exp (-(G.dist v u : ℝ) * β) =
      ∑ _u ∈ M.filter (fun u ↦ G.dist v u = i), Real.exp (-(i : ℝ) * β) :=
    Finset.sum_congr rfl fun u hu ↦ by rw [(Finset.mem_filter.mp hu).2]
  rw [hcongr, Finset.sum_const, nsmul_eq_mul]

theorem clusterB_pos {V : Type*} [Finite V] {G : SimpleGraph V} (hconn : G.Connected)
    {M : Finset V} (hM : M.Nonempty) (β : ℝ) (v : V) : 0 < clusterB G M β v := by
  rw [clusterB_eq_sum hconn]; exact Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) hM

theorem clusterT_nonneg {V : Type*} (G : SimpleGraph V) (M : Finset V) (β : ℝ) (v : V) :
    0 ≤ clusterT G M β v := by unfold clusterT; exact Finset.sum_nonneg fun _ _ ↦ by positivity

theorem clusterS_eq_div {V : Type*} (G : SimpleGraph V) (M : Finset V) (β : ℝ) (v : V) :
    clusterS G M β v = clusterT G M β v / clusterB G M β v := by unfold clusterS; rfl

theorem clusterS_nonneg {V : Type*} [Finite V] {G : SimpleGraph V} (hconn : G.Connected)
    {M : Finset V} (hM : M.Nonempty) (β : ℝ) (v : V) : 0 ≤ clusterS G M β v := by
  rw [clusterS_eq_div]
  exact div_nonneg (clusterT_nonneg G M β v) (le_of_lt (clusterB_pos hconn hM β v))

theorem misBallCount_eq_card {V : Type*} (G : SimpleGraph V) (M : Finset V) (v : V) (j : ℕ) :
    misBallCount G M v j = (M.filter (fun u ↦ G.dist v u ≤ 2 ^ (j + 1))).card := by
  classical
  unfold misBallCount misCount
  have hmaps : ∀ u ∈ M.filter (fun u ↦ G.dist v u ≤ 2 ^ (j + 1)),
      G.dist v u ∈ Finset.range (2 ^ (j + 1) + 1) := fun u hu ↦
    Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_filter.mp hu).2)
  rw [Finset.card_eq_sum_card_fiberwise (f := fun u ↦ G.dist v u) hmaps]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hi_le : i ≤ 2 ^ (j + 1) := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  congr 1; ext u; simp only [Finset.mem_filter]
  exact ⟨fun ⟨hu, hEq⟩ ↦ ⟨⟨hu, hEq ▸ hi_le⟩, hEq⟩, fun ⟨⟨hu, _⟩, hEq⟩ ↦ ⟨hu, hEq⟩⟩

theorem misBallCount_mono {V : Type*} (G : SimpleGraph V) (M : Finset V) (v : V)
    {j₁ j₂ : ℕ} (h : j₁ ≤ j₂) : misBallCount G M v j₁ ≤ misBallCount G M v j₂ := by
  classical
  rw [misBallCount_eq_card, misBallCount_eq_card]
  refine Finset.card_le_card fun u hu ↦ ?_
  rcases Finset.mem_filter.mp hu with ⟨huM, hd⟩
  exact Finset.mem_filter.mpr ⟨huM, hd.trans (Nat.pow_le_pow_right (by norm_num) (by omega))⟩

theorem misBallCount_le_card {V : Type*} (G : SimpleGraph V) (M : Finset V) (v : V) (j : ℕ) :
    misBallCount G M v j ≤ M.card := by
  classical
  rw [misBallCount_eq_card]; exact Finset.card_le_card (Finset.filter_subset _ _)

theorem misBallCount_zero_pos_of_maximal_isIndepSet {V : Type*} {G : SimpleGraph V}
    {M : Finset V} (hM : Maximal G.IsIndepSet (M : Set V)) (v : V) :
    1 ≤ misBallCount G M v 0 := by
  classical
  rw [misBallCount_eq_card]
  have hex : ∃ u ∈ M, G.dist v u ≤ 2 ^ (0 + 1) := by
    by_cases hv : v ∈ M
    · exact ⟨v, hv, by simp⟩
    · have hnot : ¬ G.IsIndepSet (insert v (M : Set V)) := fun hind ↦
        hv (hM.2 hind (Set.subset_insert v _) (Set.mem_insert v _))
      have hex_adj : ∃ u ∈ M, G.Adj v u := by
        by_contra hno
        push Not at hno
        apply hnot
        intro x hx y hy hxy
        rcases Set.mem_insert_iff.mp hx with rfl | hxM <;>
        rcases Set.mem_insert_iff.mp hy with rfl | hyM
        · exact (hxy rfl).elim
        · exact hno y hyM
        · exact fun hadj ↦ hno x hxM hadj.symm
        · exact hM.1 hxM hyM hxy
      rcases hex_adj with ⟨u, huM, hvu⟩
      exact ⟨u, huM, by rw [G.dist_eq_one_iff_adj.mpr hvu]; norm_num⟩
  rcases hex with ⟨u, huM, hd⟩
  exact Finset.card_pos.mpr ⟨u, Finset.mem_filter.mpr ⟨huM, hd⟩⟩

theorem nonempty_of_maximal_isIndepSet {V : Type*} [Nonempty V] {G : SimpleGraph V}
    {M : Finset V} (hM : Maximal G.IsIndepSet (M : Set V)) : M.Nonempty := by
  obtain ⟨v⟩ := ‹Nonempty V›
  have h1 := misBallCount_zero_pos_of_maximal_isIndepSet hM v
  have h2 := misBallCount_le_card G M v 0
  exact Finset.card_pos.mp (by omega)

/-- Every connected finite graph `G` satisfies `α(G) ≥ ⌊D / 2⌋ + 1` (taking every second vertex
along a diametral shortest path). -/
theorem indepNum_ge_half_diam_add_one {V : Type*} [Finite V] {G : SimpleGraph V}
    (hconn : G.Connected) : G.diam / 2 + 1 ≤ G.indepNum := by
  classical
  have : Nonempty V := hconn.nonempty
  obtain ⟨x, y, hxy⟩ := G.exists_dist_eq_diam
  obtain ⟨p, hp⟩ := hconn.exists_walk_length_eq_dist x y
  have hplen : p.length = G.diam := hp.trans hxy
  have hdist_getVert : ∀ k ≤ p.length, G.dist x (p.getVert k) = k := by
    intro k hk
    have h1 : G.dist x (p.getVert k) ≤ k := by
      have hgen : ∀ {a b : V} (w : G.Walk a b) (m : ℕ), m ≤ w.length →
          G.dist a (w.getVert m) ≤ m := by
        intro a b w; induction w with
        | nil =>
          intro m hm; simp only [SimpleGraph.Walk.length_nil] at hm
          obtain rfl : m = 0 := by omega
          simp
        | cons hadj w' ih =>
          rename_i u' v' _; intro m hm
          cases m with
          | zero => simp
          | succ m =>
            simp only [SimpleGraph.Walk.getVert_cons_succ]
            have hstep : G.dist u' (w'.getVert m) ≤ G.dist u' v' + G.dist v' (w'.getVert m) :=
              hconn.dist_triangle
            have h1' : G.dist u' v' = 1 := G.dist_eq_one_iff_adj.mpr hadj
            have hih := ih m (by simp only [SimpleGraph.Walk.length_cons] at hm; omega)
            omega
      exact hgen p k hk
    have h2 : G.dist (p.getVert k) y ≤ p.length - k := by
      have hgen : ∀ {a b : V} (w : G.Walk a b) (m : ℕ), m ≤ w.length →
          G.dist (w.getVert m) b ≤ w.length - m := by
        intro a b w; induction w with
        | nil => intro m _; simp
        | cons hadj w' ih =>
          intro m hm
          cases m with
          | zero => simpa using G.dist_le (SimpleGraph.Walk.cons hadj w')
          | succ m =>
            simp only [SimpleGraph.Walk.getVert_cons_succ, SimpleGraph.Walk.length_cons,
              Nat.add_sub_add_right]
            exact ih m (by simp only [SimpleGraph.Walk.length_cons] at hm; omega)
      exact hgen p k hk
    have htri : G.dist x y ≤ G.dist x (p.getVert k) + G.dist (p.getVert k) y := hconn.dist_triangle
    omega
  let S : Finset V := (Finset.range (G.diam / 2 + 1)).image (fun k ↦ p.getVert (2 * k))
  have hS_card : S.card = G.diam / 2 + 1 := by
    rw [Finset.card_image_of_injOn, Finset.card_range]
    intro k₁ hk₁ k₂ hk₂ hEq
    dsimp only at hEq
    have hd1 := hdist_getVert (2 * k₁) (by have := Finset.mem_range.mp hk₁; omega)
    have hd2 := hdist_getVert (2 * k₂) (by have := Finset.mem_range.mp hk₂; omega)
    rw [hEq] at hd1; omega
  have hS_indep : G.IsIndepSet (S : Set V) := by
    intro u hu v hv huv hadj
    rcases Finset.mem_image.mp hu with ⟨k₁, hk₁, rfl⟩
    rcases Finset.mem_image.mp hv with ⟨k₂, hk₂, rfl⟩
    have hne : k₁ ≠ k₂ := fun h ↦ huv (by rw [h])
    have hd1 := hdist_getVert (2 * k₁) (by have := Finset.mem_range.mp hk₁; omega)
    have hd2 := hdist_getVert (2 * k₂) (by have := Finset.mem_range.mp hk₂; omega)
    have hdiff := hadj.diff_dist_adj (u := x); omega
  exact hS_card ▸ hS_indep.card_le_indepNum

/-- Consequently, on any connected finite graph with `D = G.diam ≥ 2`, `4 * log_D α > 2`
(`main.tex:285`). -/
theorem two_lt_four_mul_logb_indepNum {V : Type*} [Finite V] {G : SimpleGraph V}
    (hconn : G.Connected) (hD : 2 ≤ G.diam) :
    (2 : ℝ) < 4 * Real.logb (G.diam : ℝ) (G.indepNum : ℝ) := by
  have hα := indepNum_ge_half_diam_add_one hconn
  have hD_pos : (0 : ℝ) < (G.diam : ℝ) := by exact_mod_cast (by omega : 0 < G.diam)
  have hD_gt1 : (1 : ℝ) < (G.diam : ℝ) := by exact_mod_cast (by omega : 1 < G.diam)
  have hlogD_pos : 0 < Real.log (G.diam : ℝ) := Real.log_pos hD_gt1
  have hsq : (G.diam : ℝ) < ((G.indepNum : ℝ)) ^ 2 := by
    have hnat : G.diam < (G.diam / 2 + 1) ^ 2 := by
      have : 2 * (G.diam / 2 + 1) ≥ G.diam + 1 := by omega
      nlinarith
    exact_mod_cast lt_of_lt_of_le hnat (Nat.pow_le_pow_left hα 2)
  have hlog : Real.log (G.diam : ℝ) < 2 * Real.log (G.indepNum : ℝ) := by
    simpa [Real.log_pow] using Real.log_lt_log hD_pos hsq
  rw [Real.logb, mul_div_assoc', lt_div_iff₀ hlogD_pos]; linarith

end MetricAndQuantities

section ContinuousPartitionAndEdist

/-- Continuous exponential shift distribution of `Partition(β, M)` (`main.tex:239-242`):
independent `expMeasure β` shifts for all centers `u ∈ M`. -/
noncomputable def expShiftMeasure {V : Type*} (M : Finset V) (β : ℝ) : Measure (M → ℝ) :=
  Measure.pi fun _ : M ↦ ProbabilityTheory.expMeasure β

theorem isProbabilityMeasure_expShiftMeasure {V : Type*} (M : Finset V) {β : ℝ} (hβ : 0 < β) :
    IsProbabilityMeasure (expShiftMeasure M β) := by
  have : IsProbabilityMeasure (ProbabilityTheory.expMeasure β) :=
    ProbabilityTheory.isProbabilityMeasure_expMeasure hβ
  unfold expShiftMeasure
  infer_instance

/-- Center `u ∈ M` wins vertex `v` under shift vector `δ : M → ℝ` if `u` minimizes
`dist(v, u) - δ u` over `M` (`main.tex:241`). -/
def IsClusterWinner {V : Type*} (G : SimpleGraph V) (M : Finset V) (v : V) (δ : M → ℝ)
    (u : M) : Prop :=
  ∀ w : M, (G.dist v u.1 : ℝ) - δ u ≤ (G.dist v w.1 : ℝ) - δ w

theorem isClusterWinner_iff {V : Type*} (G : SimpleGraph V) (M : Finset V) (v : V) (δ : M → ℝ)
    (u : M) :
    IsClusterWinner G M v δ u ↔ ∀ w : M, (G.dist v u.1 : ℝ) - δ u ≤ (G.dist v w.1 : ℝ) - δ w := by
  unfold IsClusterWinner; rfl

/-- Maximum distance from `v` to any winning cluster center under `Partition(β, M)` (ties have
probability `0` under `expShiftMeasure`, and this upper-bounds every tie-breaking rule). -/
noncomputable def clusterMaxDist {V : Type*} (G : SimpleGraph V) (M : Finset V)
    (v : V) (δ : M → ℝ) : ℝ := by
  classical
  exact (((Finset.univ : Finset M).sup fun u ↦
    if IsClusterWinner G M v δ u then G.dist v u.1 else 0 : ℕ) : ℝ)

theorem clusterMaxDist_nonneg {V : Type*} (G : SimpleGraph V) (M : Finset V) (v : V) (δ : M → ℝ) :
    0 ≤ clusterMaxDist G M v δ := by
  unfold clusterMaxDist; positivity

theorem dist_le_clusterMaxDist_of_isClusterWinner {V : Type*} (G : SimpleGraph V) (M : Finset V)
    (v : V) (δ : M → ℝ) {u : M} (hu : IsClusterWinner G M v δ u) :
    (G.dist v u.1 : ℝ) ≤ clusterMaxDist G M v δ := by
  classical
  unfold clusterMaxDist
  have h1 : G.dist v u.1 ≤ (Finset.univ : Finset M).sup
      fun w ↦ if IsClusterWinner G M v δ w then G.dist v w.1 else 0 := by
    simpa [hu] using Finset.le_sup (f := fun w : M ↦
      if IsClusterWinner G M v δ w then G.dist v w.1 else 0) (Finset.mem_univ u)
  exact_mod_cast h1

theorem clusterMaxDist_le_sum_ite {V : Type*} (G : SimpleGraph V) (M : Finset V) (v : V)
    (δ : M → ℝ) :
    clusterMaxDist G M v δ ≤
      ∑ u : M, by classical exact if IsClusterWinner G M v δ u then (G.dist v u.1 : ℝ) else 0 := by
  classical
  unfold clusterMaxDist
  have hnat : ((Finset.univ : Finset M).sup fun u ↦
      if IsClusterWinner G M v δ u then G.dist v u.1 else 0) ≤
      ∑ u : M, if IsClusterWinner G M v δ u then G.dist v u.1 else 0 :=
    Finset.sup_le fun u _ ↦ Finset.single_le_sum (f := fun w : M ↦
      if IsClusterWinner G M v δ w then G.dist v w.1 else 0)
      (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ u)
  simpa [Nat.cast_sum, apply_ite Nat.cast] using (Nat.cast_le (α := ℝ)).mpr hnat

private theorem measurableSet_isClusterWinner {V : Type*} (G : SimpleGraph V) (M : Finset V)
    (v : V) (u : M) :
    MeasurableSet {δ : M → ℝ | IsClusterWinner G M v δ u} := by
  have hEq : {δ : M → ℝ | IsClusterWinner G M v δ u} =
      ⋂ w : M, {δ : M → ℝ | (G.dist v u.1 : ℝ) - δ u ≤ (G.dist v w.1 : ℝ) - δ w} := by
    ext δ; simp [IsClusterWinner]
  rw [hEq]
  refine MeasurableSet.iInter fun w ↦ ?_
  exact measurableSet_le (measurable_const.sub (measurable_pi_apply u))
    (measurable_const.sub (measurable_pi_apply w))

private theorem measurable_clusterMaxDist {V : Type*} (G : SimpleGraph V) (M : Finset V) (v : V) :
    Measurable (clusterMaxDist G M v) := by
  classical
  unfold clusterMaxDist
  have hnat : Measurable (fun δ : M → ℝ ↦ (Finset.univ : Finset M).sup fun u ↦
      if IsClusterWinner G M v δ u then G.dist v u.1 else 0) := by
    have : ∀ s : Finset M, Measurable (fun δ : M → ℝ ↦ s.sup fun u ↦
        if IsClusterWinner G M v δ u then G.dist v u.1 else 0) := fun s ↦ by
      induction s using Finset.induction with
      | empty => simp [measurable_const]
      | insert a t ha ih =>
        have hEq : (fun δ : M → ℝ ↦ (insert a t).sup fun u ↦
            if IsClusterWinner G M v δ u then G.dist v u.1 else 0) =
          (fun δ : M → ℝ ↦ (if IsClusterWinner G M v δ a then G.dist v a.1 else 0) ⊔
            (t.sup fun u ↦ if IsClusterWinner G M v δ u then G.dist v u.1 else 0)) := by
          funext δ; exact Finset.sup_insert
        rw [hEq]
        refine Measurable.sup ?_ ih
        exact Measurable.ite (measurableSet_isClusterWinner G M v a)
          measurable_const measurable_const
    exact this Finset.univ
  exact (measurable_from_top.comp hnat)

private theorem measure_Iic_expMeasure {β : ℝ} (hβ : 0 < β) (x : ℝ) :
    ProbabilityTheory.expMeasure β (Set.Iic x) =
      ENNReal.ofReal (if 0 ≤ x then 1 - Real.exp (-(β * x)) else 0) := by
  have : IsProbabilityMeasure (ProbabilityTheory.expMeasure β) :=
    ProbabilityTheory.isProbabilityMeasure_expMeasure hβ
  have hcompl : Set.Iic x = (Set.Ioi x)ᶜ := by ext y; simp
  rw [hcompl, measure_compl measurableSet_Ioi (measure_ne_top _ _), measure_univ,
    TauCeti.Probability.measure_Ioi_expMeasure hβ x]
  by_cases hx : 0 ≤ x
  · rw [ite_eq_left hx, ite_eq_left hx, ← ENNReal.ofReal_one,
      ← ENNReal.ofReal_sub _ (by positivity)]
  · rw [ite_eq_right hx, ite_eq_right hx, ENNReal.ofReal_one, tsub_self, ENNReal.ofReal_zero]

/-- Elementary improper-integral bound: for `β > 0`, `a ≥ 0`, `μ ≥ 0`,
`∫ x in Ioi a, β * exp (-β * x) * exp (-μ * exp (-β * (x - a))) ≤ exp (-β * a) * min 1 (1 / μ)`. -/
private theorem lintegral_exp_tail_le {β a μ : ℝ} (hβ : 0 < β) (hμ : 0 ≤ μ) :
    ∫⁻ x in Set.Ioi a,
      ENNReal.ofReal (β * Real.exp (-(β * x)) *
        Real.exp (-(μ * Real.exp (-(β * (x - a)))))) ≤
      ENNReal.ofReal (if μ ≤ 1 then Real.exp (-(β * a)) else Real.exp (-(β * a)) / μ) := by
  have hint_base : IntegrableOn (fun x : ℝ ↦ β * Real.exp (-(β * x))) (Set.Ioi a) volume := by
    have h1 : IntegrableOn (fun x : ℝ ↦ Real.exp (-(β * x))) (Set.Ioi a) volume := by
      simpa [neg_mul] using integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hβ) a
    exact h1.const_mul β
  have hval_base : ∫ x in Set.Ioi a, β * Real.exp (-(β * x)) = Real.exp (-(β * a)) := by
    have hderiv : ∀ x ∈ Set.Ici a,
        HasDerivAt (fun t : ℝ ↦ -Real.exp (-(β * t))) (β * Real.exp (-(β * x))) x := fun x _ ↦ by
      have h1 : HasDerivAt (fun t : ℝ ↦ -(β * t)) (-β) x := by
        convert (hasDerivAt_id x).const_mul (-β) using 1
        · funext t; simp [neg_mul]
        · ring
      have h2 := ((Real.hasDerivAt_exp (-(β * x))).comp x h1).neg
      convert h2 using 1
      · funext t; rfl
      · ring
    have htend : Tendsto (fun t : ℝ ↦ -Real.exp (-(β * t))) atTop (𝓝 0) := by
      have h1 : Tendsto (fun t : ℝ ↦ Real.exp (-(β * t))) atTop (𝓝 0) :=
        Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop hβ)
      simpa using h1.neg
    have h := MeasureTheory.integral_Ioi_of_hasDerivAt_of_tendsto' hderiv hint_base htend
    linarith
  by_cases hμ1 : μ ≤ 1
  · rw [ite_eq_left hμ1]
    have hle : ∀ x : ℝ,
        ENNReal.ofReal (β * Real.exp (-(β * x)) *
          Real.exp (-(μ * Real.exp (-(β * (x - a)))))) ≤
        ENNReal.ofReal (β * Real.exp (-(β * x))) := fun x ↦ by
      apply ENNReal.ofReal_le_ofReal
      have hexp1 : Real.exp (-(μ * Real.exp (-(β * (x - a))))) ≤ 1 :=
        Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))
      nlinarith [show 0 ≤ β * Real.exp (-(β * x)) by positivity]
    calc ∫⁻ x in Set.Ioi a, _
        ≤ ∫⁻ x in Set.Ioi a, ENNReal.ofReal (β * Real.exp (-(β * x))) := lintegral_mono hle
      _ = ENNReal.ofReal (∫ x in Set.Ioi a, β * Real.exp (-(β * x))) :=
          (MeasureTheory.ofReal_integral_eq_lintegral_ofReal hint_base
            (ae_of_all _ fun _ ↦ by positivity)).symm
      _ = ENNReal.ofReal (Real.exp (-(β * a))) := by rw [hval_base]
  · rw [ite_eq_right hμ1]
    have hμ_pos : 0 < μ := by linarith
    let g : ℝ → ℝ := fun x ↦
      β * Real.exp (-(β * x)) * Real.exp (-(μ * Real.exp (-(β * (x - a)))))
    have hint_g : IntegrableOn g (Set.Ioi a) volume := by
      refine hint_base.mono' ?_ (ae_of_all _ fun x ↦ ?_)
      · exact ((continuous_const.mul (Real.continuous_exp.comp
          ((continuous_const.mul continuous_id).neg))).mul
          (Real.continuous_exp.comp ((continuous_const.mul
            (Real.continuous_exp.comp ((continuous_const.mul
              (continuous_id.sub continuous_const)).neg))).neg))).aestronglyMeasurable
      · rw [Real.norm_of_nonneg (by dsimp [g]; positivity)]
        have hexp1 : Real.exp (-(μ * Real.exp (-(β * (x - a))))) ≤ 1 :=
          Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))
        dsimp [g]; nlinarith [show 0 ≤ β * Real.exp (-(β * x)) by positivity]
    let F : ℝ → ℝ := fun x ↦
      (Real.exp (-(β * a)) / μ) * Real.exp (-(μ * Real.exp (-(β * (x - a)))))
    have hderiv : ∀ x ∈ Set.Ici a, HasDerivAt F (g x) x := fun x _ ↦ by
      have h1 : HasDerivAt (fun t : ℝ ↦ -(β * (t - a))) (-β) x := by
        convert ((hasDerivAt_id x).sub_const a).const_mul (-β) using 1
        · funext t; simp only [id_eq]; ring
        · ring
      have h2 := (Real.hasDerivAt_exp (-(β * (x - a)))).comp x h1
      have h3 : HasDerivAt (fun t : ℝ ↦ -(μ * Real.exp (-(β * (t - a)))))
          (-(μ * (Real.exp (-(β * (x - a))) * -β))) x := by
        convert (h2.const_mul (-μ)) using 1
        · funext t; simp only [Function.comp_apply]; ring
        · ring
      have h4 := ((Real.hasDerivAt_exp (-(μ * Real.exp (-(β * (x - a)))))).comp x h3).const_mul
        (Real.exp (-(β * a)) / μ)
      convert h4 using 1
      · funext t; rfl
      · dsimp only [g]
        have hexp_split :
            Real.exp (-(β * x)) = Real.exp (-(β * a)) * Real.exp (-(β * (x - a))) := by
          rw [← Real.exp_add]; congr 1; ring
        rw [hexp_split]; field_simp [ne_of_gt hμ_pos]
    have htend : Tendsto F atTop (𝓝 (Real.exp (-(β * a)) / μ)) := by
      have h1 : Tendsto (fun t : ℝ ↦ β * (t - a)) atTop atTop :=
        (tendsto_id.atTop_add (tendsto_const_nhds (x := -a))).const_mul_atTop hβ
      have h2 : Tendsto (fun t : ℝ ↦ -(μ * Real.exp (-(β * (t - a))))) atTop (𝓝 0) := by
        have := ((Real.tendsto_exp_neg_atTop_nhds_zero.comp h1).const_mul μ).neg
        simpa using this
      simpa [F] using ((Real.continuous_exp.tendsto 0).comp h2).const_mul (Real.exp (-(β * a)) / μ)
    have hval := MeasureTheory.integral_Ioi_of_hasDerivAt_of_tendsto' hderiv hint_g htend
    have hFa_nn : 0 ≤ F a := by dsimp [F]; positivity
    calc ∫⁻ x in Set.Ioi a, ENNReal.ofReal (g x)
        = ENNReal.ofReal (∫ x in Set.Ioi a, g x) :=
          (MeasureTheory.ofReal_integral_eq_lintegral_ofReal hint_g
            (ae_of_all _ fun _ ↦ by dsimp [g]; positivity)).symm
      _ ≤ ENNReal.ofReal (Real.exp (-(β * a)) / μ) := ENNReal.ofReal_le_ofReal (by linarith)

/-- Exact single-center winning probability upper bound for continuous `Partition(β, M)`:
for any `u ∈ M` and ANY `β > 0`,
`ℙ(u wins v) ≤ 2 * exp (-β * dist(v, u)) / B_β`. -/
theorem prob_clusterWinner_exp_le {V : Type*} [Finite V] {G : SimpleGraph V}
    (hconn : G.Connected) {M : Finset V} (hM : M.Nonempty) {β : ℝ} (hβ : 0 < β)
    (v : V) (u : M) :
    (expShiftMeasure M β).real {δ | IsClusterWinner G M v δ u} ≤
      2 * Real.exp (-(G.dist v u.1 : ℝ) * β) / clusterB G M β v := by
  classical
  have : IsProbabilityMeasure (ProbabilityTheory.expMeasure β) :=
    ProbabilityTheory.isProbabilityMeasure_expMeasure hβ
  let p : M → Prop := fun w ↦ w = u
  let e1 := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : M ↦ ℝ) p
  have hmp1 := MeasureTheory.measurePreserving_piEquivPiSubtypeProd
    (fun _ : M ↦ ProbabilityTheory.expMeasure β) p
  let _instU : Unique {w : M // p w} := ⟨⟨⟨u, rfl⟩⟩, fun ⟨w, hw⟩ ↦ Subtype.ext hw⟩
  let e2 := (MeasurableEquiv.funUnique {w : M // p w} ℝ).prodCongr
    (MeasurableEquiv.refl ({w : M // ¬ p w} → ℝ))
  let Φ := e1.trans e2
  have hmp_u : MeasurePreserving (MeasurableEquiv.funUnique {w : M // p w} ℝ)
      (Measure.pi fun _ : {w : M // p w} ↦ ProbabilityTheory.expMeasure β)
      (ProbabilityTheory.expMeasure β) := by
    convert MeasureTheory.measurePreserving_eval
      (fun _ : {w : M // p w} ↦ ProbabilityTheory.expMeasure β) default
    funext f; rfl
  have hmp : MeasurePreserving Φ (expShiftMeasure M β)
      ((ProbabilityTheory.expMeasure β).prod
       (Measure.pi fun _ : {w : M // ¬ p w} ↦ ProbabilityTheory.expMeasure β)) := by
    refine (hmp_u.prod (MeasurePreserving.id _)).comp ?_
    unfold expShiftMeasure
    convert hmp1 using 2
    congr 1; exact Subsingleton.elim _ _
  let S : Set (ℝ × ({w : M // ¬ p w} → ℝ)) :=
    {z | ∀ w : {w : M // ¬ p w}, z.2 w ≤ z.1 - (G.dist v u.1 : ℝ) + (G.dist v w.1.1 : ℝ)}
  have hS_meas : MeasurableSet S := by
    have hEq : S = ⋂ w : {w : M // ¬ p w},
        {z : ℝ × ({w : M // ¬ p w} → ℝ) |
          z.2 w ≤ z.1 - (G.dist v u.1 : ℝ) + (G.dist v w.1.1 : ℝ)} := by ext z; simp [S]
    rw [hEq]
    exact MeasurableSet.iInter fun w ↦
      measurableSet_le ((measurable_pi_apply w).comp measurable_snd)
        ((measurable_fst.sub measurable_const).add measurable_const)
  have hΦ_apply : ∀ δ : M → ℝ, Φ δ = (δ u, fun w : {w : M // ¬ p w} ↦ δ w.1) := fun _ ↦ rfl
  have hpre : Φ ⁻¹' S = {δ | IsClusterWinner G M v δ u} := by
    ext δ
    simp only [Set.mem_preimage, hΦ_apply, S, Set.mem_ofPred_eq, IsClusterWinner]
    constructor
    · intro h w
      by_cases hwu : w = u
      · subst hwu; exact le_rfl
      · linarith [h ⟨w, hwu⟩]
    · intro h ⟨w, hwu⟩; linarith [h w]
  have hmeas_eq :
      expShiftMeasure M β {δ | IsClusterWinner G M v δ u} =
      ∫⁻ x, (∏ w : {w : M // ¬ p w},
        ProbabilityTheory.expMeasure β
          (Set.Iic (x - (G.dist v u.1 : ℝ) + (G.dist v w.1.1 : ℝ))))
        ∂(ProbabilityTheory.expMeasure β) := by
    rw [← hpre, hmp.measure_preimage hS_meas.nullMeasurableSet, Measure.prod_apply hS_meas]
    refine lintegral_congr fun x ↦ ?_
    have hslice : Prod.mk x ⁻¹' S =
        Set.univ.pi (fun w : {w : M // ¬ p w} ↦
          Set.Iic (x - (G.dist v u.1 : ℝ) + (G.dist v w.1.1 : ℝ))) := by
      ext r; simp [S, Pi.le_def]
    rw [hslice, Measure.pi_pi]
  obtain ⟨u₀_val, hu₀M, hu₀_min⟩ := M.exists_min_image (fun w ↦ G.dist v w) hM
  let m : ℕ := G.dist v u₀_val
  let u₀ : M := ⟨u₀_val, hu₀M⟩
  have hm_le : ∀ w : M, m ≤ G.dist v w.1 := fun w ↦ hu₀_min w.1 w.2
  have hm_le_real : ∀ w : M, (m : ℝ) ≤ (G.dist v w.1 : ℝ) := fun w ↦ by exact_mod_cast hm_le w
  let a : ℝ := (G.dist v u.1 : ℝ) - (m : ℝ)
  have ha0 : 0 ≤ a := by dsimp [a]; linarith [hm_le_real u]
  let μ_rest : ℝ := ∑ w : {w : M // ¬ p w}, Real.exp (-(β * ((G.dist v w.1.1 : ℝ) - (m : ℝ))))
  have hμ_nn : 0 ≤ μ_rest := Finset.sum_nonneg fun _ _ ↦ by positivity
  have hpdf_meas : Measurable (ProbabilityTheory.exponentialPDF β) := by
    have hEq : ProbabilityTheory.exponentialPDF β = fun x : ℝ ↦
        ENNReal.ofReal (if 0 ≤ x then β * Real.exp (-(β * x)) else 0) := by
      funext x; exact ProbabilityTheory.exponentialPDF_eq β x
    rw [hEq]
    exact ENNReal.measurable_ofReal.comp
      (Measurable.ite (measurableSet_le measurable_const measurable_id)
        (measurable_const.mul (Real.measurable_exp.comp
          ((measurable_const.mul measurable_id).neg))) measurable_const)
  have hlint_le :
      expShiftMeasure M β {δ | IsClusterWinner G M v δ u} ≤
      ENNReal.ofReal (if μ_rest ≤
        1 then Real.exp (-(β * a)) else Real.exp (-(β * a)) / μ_rest) := by
    rw [hmeas_eq, TauCeti.Probability.expMeasure_eq_withDensity,
      lintegral_withDensity_eq_lintegral_mul _ hpdf_meas]
    · have hzero_le :
          ∫⁻ x, exponentialPDF β x * ∏ w : {w : M // ¬ p w},
            ProbabilityTheory.expMeasure β (Set.Iic (x - (G.dist v u.1 : ℝ) + (G.dist v w.1.1 : ℝ)))
          ≤ ∫⁻ x in Set.Ioi a,
            ENNReal.ofReal (β * Real.exp (-(β * x)) *
              Real.exp (-(μ_rest * Real.exp (-(β * (x - a)))))) := by
        rw [← lintegral_indicator measurableSet_Ioi]
        refine lintegral_mono_ae ?_
        have hne_a : ∀ᵐ x : ℝ ∂volume, x ≠ a := by
          rw [ae_iff]; simp
        filter_upwards [hne_a] with x hxa
        by_cases hxa' : a < x
        · rw [Set.indicator_of_mem hxa']
          have hx_pos : 0 < x := lt_of_le_of_lt ha0 hxa'
          have hpdf : exponentialPDF β x = ENNReal.ofReal (β * Real.exp (-(β * x))) := by
            rw [exponentialPDF_eq, ite_eq_left (le_of_lt hx_pos)]
          rw [hpdf]
          have hprod :
              (∏ w : {w : M // ¬ p w},
                ProbabilityTheory.expMeasure β
                  (Set.Iic (x - (G.dist v u.1 : ℝ) + (G.dist v w.1.1 : ℝ)))) ≤
              ENNReal.ofReal (Real.exp (-(μ_rest * Real.exp (-(β * (x - a)))))) := by
            have hfac : ∀ w : {w : M // ¬ p w},
                ProbabilityTheory.expMeasure β
                  (Set.Iic (x - (G.dist v u.1 : ℝ) + (G.dist v w.1.1 : ℝ))) =
                ENNReal.ofReal (1 - Real.exp (-(β * ((G.dist v w.1.1 : ℝ) - (m : ℝ)))) *
                  Real.exp (-(β * (x - a)))) := fun w ↦ by
              have hnn : 0 ≤ x - (G.dist v u.1 : ℝ) + (G.dist v w.1.1 : ℝ) := by
                dsimp [a] at hxa'; linarith [hm_le_real w.1]
              rw [measure_Iic_expMeasure hβ, ite_eq_left hnn]
              congr 1
              rw [← Real.exp_add]
              congr 2; dsimp [a]; ring
            have hfac_nn : ∀ w : {w : M // ¬ p w},
                0 ≤ 1 - Real.exp (-(β * ((G.dist v w.1.1 : ℝ) - (m : ℝ)))) *
                  Real.exp (-(β * (x - a))) := fun w ↦ by
              have h1 : Real.exp (-(β * ((G.dist v w.1.1 : ℝ) - (m : ℝ)))) ≤ 1 :=
                Real.exp_le_one_iff.mpr (neg_nonpos.mpr
                  (mul_nonneg (le_of_lt hβ) (by linarith [hm_le_real w.1])))
              have h2 : Real.exp (-(β * (x - a))) ≤ 1 :=
                Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg (le_of_lt hβ) (by linarith)))
              nlinarith [Real.exp_pos (-(β * ((G.dist v w.1.1 : ℝ) - (m : ℝ)))),
                Real.exp_pos (-(β * (x - a)))]
            simp_rw [hfac]
            rw [← ENNReal.ofReal_prod_of_nonneg (fun w _ ↦ hfac_nn w)]
            apply ENNReal.ofReal_le_ofReal
            have hle := prod_one_sub_le_exp_neg_sum (Finset.univ : Finset {w : M // ¬ p w})
              (fun w ↦ Real.exp (-(β * ((G.dist v w.1.1 : ℝ) - (m : ℝ)))) *
                Real.exp (-(β * (x - a)))) (fun w _ ↦ by linarith [hfac_nn w])
            rwa [← Finset.sum_mul] at hle
          calc ENNReal.ofReal (β * Real.exp (-(β * x))) * _
              ≤ ENNReal.ofReal (β * Real.exp (-(β * x))) *
                  ENNReal.ofReal (Real.exp (-(μ_rest * Real.exp (-(β * (x - a)))))) :=
                mul_le_mul_of_nonneg_left hprod zero_le
            _ = ENNReal.ofReal (β * Real.exp (-(β * x)) *
                  Real.exp (-(μ_rest * Real.exp (-(β * (x - a)))))) :=
                (ENNReal.ofReal_mul (by positivity)).symm
        · have hx_lt : x < a := lt_of_le_of_ne (not_lt.mp hxa') hxa
          by_cases hu0 : u = u₀
          · have ha_eq0 : a = 0 := by subst hu0; simp [a, m, u₀]
            have hpdf0 : exponentialPDF β x = 0 :=
              ProbabilityTheory.exponentialPDF_of_neg (by linarith)
            simp [hpdf0]
          · have hu0_ne : ¬ p u₀ := fun h ↦ hu0 h.symm
            have hfac0 : ProbabilityTheory.expMeasure β
                (Set.Iic (x - (G.dist v u.1 : ℝ) + (G.dist v u₀.1 : ℝ))) = 0 := by
              have hneg : ¬ (0 ≤ x - (G.dist v u.1 : ℝ) + (G.dist v u₀.1 : ℝ)) := by
                dsimp [a, m, u₀] at hx_lt ⊢; linarith
              rw [measure_Iic_expMeasure hβ, ite_eq_right hneg, ENNReal.ofReal_zero]
            have hprod0 : (∏ w : {w : M // ¬ p w},
                ProbabilityTheory.expMeasure β
                  (Set.Iic (x - (G.dist v u.1 : ℝ) + (G.dist v w.1.1 : ℝ)))) = 0 :=
              Finset.prod_eq_zero_iff.mpr ⟨⟨u₀, hu0_ne⟩, Finset.mem_univ _, hfac0⟩
            simp [hprod0]
      exact hzero_le.trans (lintegral_exp_tail_le hβ hμ_nn)
    · refine Finset.measurable_prod _ fun w _ ↦ ?_
      have hEq : (fun x : ℝ ↦ (volume.withDensity (exponentialPDF β))
          (Set.Iic (x - (G.dist v u.1 : ℝ) + (G.dist v w.1.1 : ℝ)))) =
        (fun x : ℝ ↦ ENNReal.ofReal (if 0 ≤ x - (G.dist v u.1 : ℝ) + (G.dist v w.1.1 : ℝ)
          then 1 - Real.exp (-(β * (x - (G.dist v u.1 : ℝ) + (G.dist v w.1.1 : ℝ)))) else 0)) := by
        funext x; rw [← TauCeti.Probability.expMeasure_eq_withDensity]
        exact measure_Iic_expMeasure hβ _
      rw [hEq]
      refine ENNReal.measurable_ofReal.comp (Measurable.ite ?_ ?_ measurable_const)
      · exact measurableSet_le measurable_const
          ((measurable_id.sub measurable_const).add measurable_const)
      · exact measurable_const.sub (Real.measurable_exp.comp
          ((measurable_const.mul ((measurable_id.sub measurable_const).add measurable_const)).neg))
  -- Convert `ENNReal` bound to `ℝ` and compare `min 1 (1 / μ_rest)` with `2 / B'`.
  let B' : ℝ := Real.exp (β * (m : ℝ)) * clusterB G M β v
  have hB'_eq : B' = Real.exp (-(β * a)) + μ_rest := by
    dsimp [B', μ_rest, a]
    rw [clusterB_eq_sum hconn, Finset.mul_sum]
    have hsumM : ∑ w ∈ M, Real.exp (β * (m : ℝ)) * Real.exp (-(G.dist v w : ℝ) * β) =
        ∑ w : M, Real.exp (-(β * ((G.dist v w.1 : ℝ) - (m : ℝ)))) := by
      rw [← Finset.sum_attach M]
      refine Finset.sum_congr rfl fun w _ ↦ ?_
      rw [← Real.exp_add]; congr 1; ring
    rw [hsumM, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ u)]
    congr 1
    refine Finset.sum_bij (fun w hw ↦ ⟨w, (Finset.mem_erase.mp hw).1⟩)
      (fun _ _ ↦ Finset.mem_univ _)
      (fun _ _ _ _ h ↦ congrArg Subtype.val h)
      (fun w _ ↦ ⟨w.1, Finset.mem_erase.mpr ⟨w.2, Finset.mem_univ _⟩, rfl⟩)
      (fun _ _ ↦ rfl)
  have hB'_pos : 0 < B' := mul_pos (Real.exp_pos _) (clusterB_pos hconn hM β v)
  have hexp_a_le1 : Real.exp (-(β * a)) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by have : 0 ≤ β * a := mul_nonneg (le_of_lt hβ) ha0; linarith)
  have hbound_B' :
      (if μ_rest ≤ 1 then Real.exp (-(β * a)) else Real.exp (-(β * a)) / μ_rest) ≤
      2 * Real.exp (-(β * a)) / B' := by
    by_cases hμ1 : μ_rest ≤ 1
    · rw [ite_eq_left hμ1, le_div_iff₀ hB'_pos]
      have hB'2 : B' ≤ 2 := by linarith
      nlinarith [Real.exp_pos (-(β * a))]
    · rw [ite_eq_right hμ1]
      have hμ_pos : 0 < μ_rest := by linarith
      rw [div_le_div_iff₀ hμ_pos hB'_pos]
      have hB'2 : B' ≤ 2 * μ_rest := by linarith
      nlinarith [Real.exp_pos (-(β * a))]
  have hratio_eq :
      2 * Real.exp (-(β * a)) / B' = 2 * Real.exp (-(G.dist v u.1 : ℝ) * β) / clusterB G M β v := by
    dsimp [B', a]
    have h1 : Real.exp (-(β * ((G.dist v u.1 : ℝ) - (m : ℝ)))) =
        Real.exp (β * (m : ℝ)) * Real.exp (-(G.dist v u.1 : ℝ) * β) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [h1]
    have hexp_ne : Real.exp (β * (m : ℝ)) ≠ 0 := ne_of_gt (Real.exp_pos _)
    have hB_ne : clusterB G M β v ≠ 0 := ne_of_gt (clusterB_pos hconn hM β v)
    field_simp [hexp_ne, hB_ne]
  have hreal :
      (expShiftMeasure M β).real {δ | IsClusterWinner G M v δ u} ≤
      (if μ_rest ≤ 1 then Real.exp (-(β * a)) else Real.exp (-(β * a)) / μ_rest) := by
    rw [measureReal_def]
    have hnn : 0 ≤ if μ_rest ≤ 1 then Real.exp (-(β * a)) else Real.exp (-(β * a)) / μ_rest := by
      split_ifs with h
      · positivity
      · have : 0 < μ_rest := by linarith
        positivity
    exact (ENNReal.toReal_le_of_le_ofReal hnn hlint_le)
  exact hreal.trans (hbound_B'.trans (le_of_eq hratio_eq))

/-- **Lemma `lem:edist` (`main.tex:278-281`, `CD21` Lemma 6.1)**: for any connected graph `G`,
nonempty center set `M`, fixed node `v`, and ANY `β > 0`, the expected distance from `v` to its
cluster center under continuous exponential `Partition(β, M)` is at most `2 * S_β ≤ 5 * S_β`. -/
theorem expected_clusterDist_exp_le {V : Type*} [Finite V] {G : SimpleGraph V}
    (hconn : G.Connected) {M : Finset V} (hM : M.Nonempty) {β : ℝ} (hβ : 0 < β) (v : V) :
    ∫ δ, clusterMaxDist G M v δ ∂(expShiftMeasure M β) ≤ 2 * clusterS G M β v := by
  classical
  have : IsProbabilityMeasure (expShiftMeasure M β) := isProbabilityMeasure_expShiftMeasure M hβ
  have hpt : ∀ δ : M → ℝ, clusterMaxDist G M v δ ≤
      ∑ u : M, ({δ | IsClusterWinner G M v δ u} : Set (M → ℝ)).indicator
        (fun _ ↦ (G.dist v u.1 : ℝ)) δ := fun δ ↦ by
    refine (clusterMaxDist_le_sum_ite G M v δ).trans (le_of_eq (Finset.sum_congr rfl fun u _ ↦ ?_))
    by_cases hw : IsClusterWinner G M v δ u <;> simp [hw]
  have hint_lhs : Integrable (clusterMaxDist G M v) (expShiftMeasure M β) := by
    refine Integrable.of_bound (measurable_clusterMaxDist G M v).aestronglyMeasurable
      (G.diam : ℝ) (ae_of_all _ fun δ ↦ ?_)
    rw [Real.norm_of_nonneg (by unfold clusterMaxDist; positivity)]
    unfold clusterMaxDist
    exact_mod_cast (Finset.sup_le fun u _ ↦ by
      split_ifs
      · exact dist_le_diam_of_connected hconn v u.1
      · exact Nat.zero_le _)
  have hint_term : ∀ u : M, Integrable
      (({δ | IsClusterWinner G M v δ u} : Set (M → ℝ)).indicator (fun _ ↦ (G.dist v u.1 : ℝ)))
      (expShiftMeasure M β) := fun u ↦
    (integrable_const (G.dist v u.1 : ℝ)).indicator (measurableSet_isClusterWinner G M v u)
  calc ∫ δ, clusterMaxDist G M v δ ∂(expShiftMeasure M β)
      ≤ ∫ δ, (∑ u : M, ({δ | IsClusterWinner G M v δ u} : Set (M → ℝ)).indicator
          (fun _ ↦ (G.dist v u.1 : ℝ)) δ) ∂(expShiftMeasure M β) :=
        integral_mono hint_lhs (integrable_finsetSum Finset.univ fun u _ ↦ hint_term u) hpt
    _ = ∑ u : M, ∫ δ, ({δ | IsClusterWinner G M v δ u} : Set (M → ℝ)).indicator
          (fun _ ↦ (G.dist v u.1 : ℝ)) δ ∂(expShiftMeasure M β) :=
        integral_finsetSum Finset.univ fun u _ ↦ hint_term u
    _ = ∑ u : M, (expShiftMeasure M β).real {δ | IsClusterWinner G M v δ u} *
          (G.dist v u.1 : ℝ) := by
        refine Finset.sum_congr rfl fun u _ ↦ ?_
        rw [integral_indicator_const _ (measurableSet_isClusterWinner G M v u), smul_eq_mul]
    _ ≤ ∑ u : M, (2 * Real.exp (-(G.dist v u.1 : ℝ) * β) / clusterB G M β v) *
          (G.dist v u.1 : ℝ) :=
        Finset.sum_le_sum fun u _ ↦
          mul_le_mul_of_nonneg_right (prob_clusterWinner_exp_le hconn hM hβ v u) (by positivity)
    _ = 2 * (∑ u ∈ M, (G.dist v u : ℝ) * Real.exp (-(G.dist v u : ℝ) * β)) /
          clusterB G M β v := by
        rw [← Finset.sum_attach M, Finset.mul_sum, Finset.sum_div]
        refine Finset.sum_congr rfl fun u _ ↦ by ring
    _ = 2 * clusterS G M β v := by rw [← clusterT_eq_sum hconn, clusterS]; ring

theorem expected_clusterDist_exp_le_five {V : Type*} [Finite V] {G : SimpleGraph V}
    (hconn : G.Connected) {M : Finset V} (hM : M.Nonempty) {β : ℝ} (hβ : 0 < β) (v : V) :
    ∫ δ, clusterMaxDist G M v δ ∂(expShiftMeasure M β) ≤ 5 * clusterS G M β v := by
  linarith [expected_clusterDist_exp_le hconn hM hβ v, clusterS_nonneg hconn hM β v]

end ContinuousPartitionAndEdist

section GoodScaleAndCprop

/-- Helper analytic bound for Lemma `lem:cl:goodj`: for `b ≥ 1` and `r ≥ 8`,
`(b : ℝ) * 2 ^ r * exp (2 * b - b * 2 ^ r) * 2 ^ (b * 2 ^ (r - 1)) ≤ (1 / 2) ^ r`. -/
private theorem goodj_tail_term_le {b r : ℕ} (hb : 1 ≤ b) (hr : 8 ≤ r) :
    (b : ℝ) * (2 : ℝ) ^ r * Real.exp (2 * (b : ℝ) - (b : ℝ) * (2 : ℝ) ^ r) *
      (2 : ℝ) ^ (b * 2 ^ (r - 1)) ≤ (1 / 2 : ℝ) ^ r := by
  have he_gt : (2.7 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have he_lt : Real.exp 1 < 3 := by linarith [Real.exp_one_lt_d9]
  -- `2 / e^2 < 1 / 3` since `e > 2.7 ⇒ e^2 > 7.29 > 6`.
  have h2e2 : (2 : ℝ) / (Real.exp 1) ^ 2 ≤ 1 / 3 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  have hpow2 : (2 : ℝ) ^ r = 2 * (2 : ℝ) ^ (r - 1) := by
    rw [← pow_succ', show r - 1 + 1 = r by omega]
  have hexp_split :
      Real.exp (2 * (b : ℝ) - (b : ℝ) * (2 : ℝ) ^ r) * (2 : ℝ) ^ (b * 2 ^ (r - 1)) =
      (Real.exp 1) ^ (2 * b) * ((2 : ℝ) / (Real.exp 1) ^ 2) ^ (b * 2 ^ (r - 1)) := by
    rw [div_pow, ← pow_mul, ← Real.exp_nat_mul, ← Real.exp_nat_mul, div_eq_mul_inv,
      ← Real.exp_neg]
    have hmul : Real.exp (↑(2 * b) * 1) * ((2 : ℝ) ^ (b * 2 ^ (r - 1)) *
        Real.exp (-(↑(2 * (b * 2 ^ (r - 1))) * 1))) =
        (Real.exp (↑(2 * b) * 1) * Real.exp (-(↑(2 * (b * 2 ^ (r - 1))) * 1))) *
          (2 : ℝ) ^ (b * 2 ^ (r - 1)) := by ring
    rw [hmul, ← Real.exp_add]
    congr 2; rw [hpow2]; push_cast; ring
  rw [mul_assoc ((b : ℝ) * (2 : ℝ) ^ r), hexp_split]
  have he2b : (Real.exp 1) ^ (2 * b) ≤ (3 : ℝ) ^ (2 * b) :=
    pow_le_pow_left₀ (le_of_lt (Real.exp_pos 1)) (le_of_lt he_lt) (2 * b)
  have h3pow : ((2 : ℝ) / (Real.exp 1) ^ 2) ^ (b * 2 ^ (r - 1)) ≤
      (1 / 3 : ℝ) ^ (b * 2 ^ (r - 1)) :=
    pow_le_pow_left₀ (by positivity) h2e2 _
  have h2r_ge : 2 * r + 68 ≤ 2 ^ (r - 1) := by
    have haux : ∀ k : ℕ, 2 * (k + 8) + 68 ≤ 2 ^ (k + 7) := fun k ↦ by
      induction k with
      | zero => norm_num
      | succ k ih => rw [show k + 1 + 7 = (k + 7) + 1 by omega, pow_succ]; omega
    have := haux (r - 8)
    rwa [show r - 8 + 8 = r by omega, show r - 8 + 7 = r - 1 by omega] at this
  have hexp_ge : 2 * b + b + 2 * r ≤ b * 2 ^ (r - 1) := by nlinarith
  have hprod_le :
      (3 : ℝ) ^ (2 * b) * (1 / 3 : ℝ) ^ (b * 2 ^ (r - 1)) ≤
      (1 / 3 : ℝ) ^ b * (1 / 3 : ℝ) ^ (2 * r) := by
    have hsplit : (1 / 3 : ℝ) ^ (b * 2 ^ (r - 1)) ≤
        (1 / 3 : ℝ) ^ (2 * b + b + 2 * r) :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) hexp_ge
    have h31 : (3 : ℝ) ^ (2 * b) * (1 / 3 : ℝ) ^ (2 * b) = 1 := by
      rw [← mul_pow]; norm_num
    have hcalc : (3 : ℝ) ^ (2 * b) * (1 / 3 : ℝ) ^ (2 * b + b + 2 * r) =
        (1 / 3 : ℝ) ^ b * (1 / 3 : ℝ) ^ (2 * r) := by
      rw [pow_add, pow_add, ← mul_assoc, ← mul_assoc, h31, one_mul]
    nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 3) (2 * b)]
  have hb3 : (b : ℝ) * (1 / 3 : ℝ) ^ b ≤ 1 := by
    have hnat : ∀ n : ℕ, n ≤ 3 ^ n := fun n ↦ by
      induction n with
      | zero => simp
      | succ k ih =>
        rw [pow_succ]
        have : 1 ≤ 3 ^ k := Nat.one_le_pow _ _ (by norm_num)
        linarith
    have hreal : (b : ℝ) ≤ (3 : ℝ) ^ b := by exact_mod_cast hnat b
    have h3inv : (1 / 3 : ℝ) ^ b = ((3 : ℝ) ^ b)⁻¹ := by rw [one_div, inv_pow]
    rw [h3inv, ← div_eq_mul_inv, div_le_one (by positivity)]
    exact hreal
  have h23 : (2 : ℝ) ^ r * (1 / 3 : ℝ) ^ (2 * r) ≤ (1 / 2 : ℝ) ^ r := by
    rw [pow_mul, ← mul_pow]
    exact pow_le_pow_left₀ (by norm_num) (by norm_num) r
  calc (b : ℝ) * (2 : ℝ) ^ r * ((Real.exp 1) ^ (2 * b) *
          ((2 : ℝ) / (Real.exp 1) ^ 2) ^ (b * 2 ^ (r - 1)))
      ≤ (b : ℝ) * (2 : ℝ) ^ r * ((3 : ℝ) ^ (2 * b) * (1 / 3 : ℝ) ^ (b * 2 ^ (r - 1))) := by
        gcongr
    _ ≤ (b : ℝ) * (2 : ℝ) ^ r * ((1 / 3 : ℝ) ^ b * (1 / 3 : ℝ) ^ (2 * r)) := by
        gcongr
    _ = ((b : ℝ) * (1 / 3 : ℝ) ^ b) * ((2 : ℝ) ^ r * (1 / 3 : ℝ) ^ (2 * r)) := by ring
    _ ≤ 1 * (1 / 2 : ℝ) ^ r := mul_le_mul hb3 h23 (by positivity) zero_le_one
    _ = (1 / 2 : ℝ) ^ r := one_mul _

/-- **Lemma `lem:cl:goodj` (`main.tex:291-362`)**: let `b = 2 ^ k_b` (`b ≥ 1`). If for a scale
`j : ℕ` and all `r ≥ 8`, `s_{j + k_b + r} ≤ 2 ^ (b * 2 ^ (r - 1)) * s_{j + k_b}`, then at
`β = 2 ^ (-j)`, `S_β ≤ (256 * b + 2) * 2 ^ j = O(b / β)`. -/
theorem clusterS_le_of_goodj {V : Type*} [Finite V] {G : SimpleGraph V}
    (hconn : G.Connected) {M : Finset V} (hM : M.Nonempty) (v : V) (k_b j : ℕ)
    (hgood : ∀ r ≥ 8,
      (misBallCount G M v (j + k_b + r) : ℝ) ≤
        (2 : ℝ) ^ (2 ^ k_b * 2 ^ (r - 1)) * (misBallCount G M v (j + k_b) : ℝ)) :
    clusterS G M ((2 : ℝ) ^ (-(j : ℝ))) v ≤ ((256 * (2 ^ k_b : ℕ) + 2 : ℕ) : ℝ) * (2 : ℝ) ^ j := by
  let β : ℝ := (2 : ℝ) ^ (-(j : ℝ))
  let b : ℕ := 2 ^ k_b
  have hb1 : 1 ≤ b := Nat.one_le_pow k_b 2 (by norm_num)
  have hβ_eq : β = ((2 : ℝ) ^ j)⁻¹ := by
    dsimp [β]; rw [Real.rpow_neg (by norm_num), Real.rpow_natCast]
  have hB_pos : 0 < clusterB G M β v := clusterB_pos hconn hM β v
  -- Bound `s_{j + k_b} ≤ exp (2 * b) * B_β`.
  have hs_le : (misBallCount G M v (j + k_b) : ℝ) ≤ Real.exp (2 * (b : ℝ)) * clusterB G M β v := by
    classical
    rw [misBallCount_eq_card, clusterB_eq_sum hconn, Finset.mul_sum]
    have hsub : M.filter (fun u ↦ G.dist v u ≤ 2 ^ (j + k_b + 1)) ⊆ M := Finset.filter_subset _ _
    calc ((M.filter (fun u ↦ G.dist v u ≤ 2 ^ (j + k_b + 1))).card : ℝ)
        = ∑ _u ∈ M.filter (fun u ↦ G.dist v u ≤ 2 ^ (j + k_b + 1)), (1 : ℝ) := by simp
      _ ≤ ∑ u ∈ M.filter (fun u ↦ G.dist v u ≤ 2 ^ (j + k_b + 1)),
            Real.exp (2 * (b : ℝ)) * Real.exp (-(G.dist v u : ℝ) * β) := by
          refine Finset.sum_le_sum fun u hu ↦ ?_
          have hd : G.dist v u ≤ 2 ^ (j + k_b + 1) := (Finset.mem_filter.mp hu).2
          have hd_real : (G.dist v u : ℝ) * β ≤ 2 * (b : ℝ) := by
            have h1 : (G.dist v u : ℝ) ≤ (2 : ℝ) ^ (j + k_b + 1) := by exact_mod_cast hd
            have h2 : (2 : ℝ) ^ (j + k_b + 1) = 2 * (b : ℝ) * (2 : ℝ) ^ j := by
              dsimp [b]; push_cast; rw [pow_succ, pow_add]; ring
            rw [hβ_eq, ← div_eq_mul_inv, div_le_iff₀ (by positivity)]
            linarith
          rw [← Real.exp_add]
          exact Real.one_le_exp (by linarith)
      _ ≤ ∑ u ∈ M, Real.exp (2 * (b : ℝ)) * Real.exp (-(G.dist v u : ℝ) * β) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by positivity
  -- Split `T_β` at cutoff `C = 2 ^ (j + k_b + 8) = 256 * b * 2 ^ j`.
  let C : ℕ := 2 ^ (j + k_b + 8)
  have hT_split :
      clusterT G M β v =
        (∑ i ∈ (Finset.range (G.diam + 1)).filter (· ≤ C),
          (i : ℝ) * (misCount G M v i : ℝ) * Real.exp (-(i : ℝ) * β)) +
        (∑ i ∈ (Finset.range (G.diam + 1)).filter (fun i ↦ ¬ i ≤ C),
          (i : ℝ) * (misCount G M v i : ℝ) * Real.exp (-(i : ℝ) * β)) := by
    unfold clusterT
    exact (Finset.sum_filter_add_sum_filter_not _ (· ≤ C) _).symm
  have hpart1 :
      (∑ i ∈ (Finset.range (G.diam + 1)).filter (· ≤ C),
        (i : ℝ) * (misCount G M v i : ℝ) * Real.exp (-(i : ℝ) * β)) ≤
      (256 * (b : ℝ)) * (2 : ℝ) ^ j * clusterB G M β v := by
    have hC_eq : (C : ℝ) = 256 * (b : ℝ) * (2 : ℝ) ^ j := by
      dsimp [C, b]; push_cast; rw [pow_add, pow_add]; norm_num; ring
    rw [← hC_eq, clusterB, Finset.mul_sum]
    calc ∑ i ∈ (Finset.range (G.diam + 1)).filter (· ≤ C),
            (i : ℝ) * (misCount G M v i : ℝ) * Real.exp (-(i : ℝ) * β)
        ≤ ∑ i ∈ (Finset.range (G.diam + 1)).filter (· ≤ C),
            (C : ℝ) * ((misCount G M v i : ℝ) * Real.exp (-(i : ℝ) * β)) := by
          refine Finset.sum_le_sum fun i hi ↦ ?_
          have hiC : (i : ℝ) ≤ (C : ℝ) := by exact_mod_cast (Finset.mem_filter.mp hi).2
          have hnn : 0 ≤ (misCount G M v i : ℝ) * Real.exp (-(i : ℝ) * β) := by positivity
          nlinarith
      _ ≤ ∑ i ∈ Finset.range (G.diam + 1),
            (C : ℝ) * ((misCount G M v i : ℝ) * Real.exp (-(i : ℝ) * β)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ ↦ by positivity
  -- Cover `i ∈ (C, G.diam]` by finitely many dyadic blocks `r = 8 .. R`.
  let R : ℕ := G.diam + 8
  have hpart2 :
      (∑ i ∈ (Finset.range (G.diam + 1)).filter (fun i ↦ ¬ i ≤ C),
        (i : ℝ) * (misCount G M v i : ℝ) * Real.exp (-(i : ℝ) * β)) ≤
      2 * (2 : ℝ) ^ j * clusterB G M β v := by
    let blk (r : ℕ) : Finset ℕ :=
      (Finset.range (G.diam + 1)).filter
        (fun i ↦ 2 ^ (j + k_b + r) < i ∧ i ≤ 2 ^ (j + k_b + r + 1))
    have hcov : (Finset.range (G.diam + 1)).filter (fun i ↦ ¬ i ≤ C) ⊆
        (Finset.Icc 8 R).biUnion blk := by
      intro i hi
      rcases Finset.mem_filter.mp hi with ⟨hiR, hiGt⟩
      have hi_leD : i ≤ G.diam := Nat.lt_succ_iff.mp (Finset.mem_range.mp hiR)
      have hi_gtC : 2 ^ (j + k_b + 8) < i := Nat.lt_of_not_ge hiGt
      let q : ℕ := Nat.clog 2 i - 1
      have hq_lo : 2 ^ q < i := by
        have hi1 : 1 < i := by
          have : 1 ≤ 2 ^ (j + k_b + 8) := Nat.one_le_pow _ _ (by norm_num)
          omega
        exact Nat.pow_pred_clog_lt_self (b := 2) (x := i) hi1
      have hq_hi : i ≤ 2 ^ (q + 1) := by
        have hclog_pos : 0 < Nat.clog 2 i := Nat.clog_pos (by norm_num) (by
          have : 1 ≤ 2 ^ (j + k_b + 8) := Nat.one_le_pow _ _ (by norm_num)
          omega)
        have : q + 1 = Nat.clog 2 i := by omega
        rw [this]
        exact Nat.le_pow_clog (by norm_num) i
      have hq_ge : j + k_b + 8 ≤ q := by
        by_contra hlt
        have h1 : q + 1 ≤ j + k_b + 8 := by omega
        have h2 : 2 ^ (q + 1) ≤ 2 ^ (j + k_b + 8) := Nat.pow_le_pow_right (by norm_num) h1
        omega
      let r : ℕ := q - (j + k_b)
      have hr8 : 8 ≤ r := by omega
      have hr_eq : j + k_b + r = q := by omega
      have hr_leR : r ≤ R := by
        have hlt_pow : q < 2 ^ q := Nat.lt_two_pow_self
        omega
      exact Finset.mem_biUnion.mpr ⟨r, Finset.mem_Icc.mpr ⟨hr8, hr_leR⟩,
        Finset.mem_filter.mpr ⟨hiR, by rwa [hr_eq], by rwa [hr_eq]⟩⟩
    have hblk_le : ∀ r ∈ Finset.Icc 8 R,
        (∑ i ∈ blk r, (i : ℝ) * (misCount G M v i : ℝ) * Real.exp (-(i : ℝ) * β)) ≤
        2 * (2 : ℝ) ^ j * clusterB G M β v * (1 / 2 : ℝ) ^ r := by
      intro r hr
      have hr8 : 8 ≤ r := (Finset.mem_Icc.mp hr).1
      have hblk_sum :
          (∑ i ∈ blk r, (i : ℝ) * (misCount G M v i : ℝ) * Real.exp (-(i : ℝ) * β)) ≤
          ((2 : ℝ) ^ (j + k_b + r + 1)) * Real.exp (-((b : ℝ) * (2 : ℝ) ^ r)) *
            (misBallCount G M v (j + k_b + r) : ℝ) := by
        have hterm : ∀ i ∈ blk r,
            (i : ℝ) * (misCount G M v i : ℝ) * Real.exp (-(i : ℝ) * β) ≤
            (2 : ℝ) ^ (j + k_b + r + 1) * Real.exp (-((b : ℝ) * (2 : ℝ) ^ r)) *
              (misCount G M v i : ℝ) := fun i hi ↦ by
          rcases (Finset.mem_filter.mp hi).2 with ⟨hlo, hhi⟩
          have hi_hi : (i : ℝ) ≤ (2 : ℝ) ^ (j + k_b + r + 1) := by exact_mod_cast hhi
          have hi_lo : (b : ℝ) * (2 : ℝ) ^ r ≤ (i : ℝ) * β := by
            have h1 : (2 : ℝ) ^ (j + k_b + r) ≤ (i : ℝ) := by exact_mod_cast le_of_lt hlo
            have h2 : (2 : ℝ) ^ (j + k_b + r) = (b : ℝ) * (2 : ℝ) ^ r * (2 : ℝ) ^ j := by
              dsimp [b]; push_cast; rw [pow_add, pow_add]; ring
            rw [hβ_eq, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
            linarith
          have hexp : Real.exp (-(i : ℝ) * β) ≤ Real.exp (-((b : ℝ) * (2 : ℝ) ^ r)) :=
            Real.exp_le_exp.mpr (by linarith)
          have h1 : (i : ℝ) * Real.exp (-(i : ℝ) * β) ≤
              (2 : ℝ) ^ (j + k_b + r + 1) * Real.exp (-((b : ℝ) * (2 : ℝ) ^ r)) :=
            mul_le_mul hi_hi hexp (by positivity) (by positivity)
          have hmc : 0 ≤ (misCount G M v i : ℝ) := by positivity
          nlinarith
        have hsub_rng : blk r ⊆ Finset.range (2 ^ (j + k_b + r + 1) + 1) := fun i hi ↦
          Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_filter.mp hi).2.2)
        calc ∑ i ∈ blk r, (i : ℝ) * (misCount G M v i : ℝ) * Real.exp (-(i : ℝ) * β)
            ≤ ∑ i ∈ blk r, (2 : ℝ) ^ (j + k_b + r + 1) * Real.exp (-((b : ℝ) * (2 : ℝ) ^ r)) *
                (misCount G M v i : ℝ) := Finset.sum_le_sum hterm
          _ = (2 : ℝ) ^ (j + k_b + r + 1) * Real.exp (-((b : ℝ) * (2 : ℝ) ^ r)) *
                ∑ i ∈ blk r, (misCount G M v i : ℝ) := (Finset.mul_sum ..).symm
          _ ≤ (2 : ℝ) ^ (j + k_b + r + 1) * Real.exp (-((b : ℝ) * (2 : ℝ) ^ r)) *
                ∑ i ∈ Finset.range (2 ^ (j + k_b + r + 1) + 1), (misCount G M v i : ℝ) :=
              mul_le_mul_of_nonneg_left
                (Finset.sum_le_sum_of_subset_of_nonneg hsub_rng fun _ _ _ ↦ by positivity)
                (by positivity)
          _ = (2 : ℝ) ^ (j + k_b + r + 1) * Real.exp (-((b : ℝ) * (2 : ℝ) ^ r)) *
                (misBallCount G M v (j + k_b + r) : ℝ) := by
              unfold misBallCount; push_cast; rfl
      have hpow_fac : (2 : ℝ) ^ (j + k_b + r + 1) =
          2 * (2 : ℝ) ^ j * ((b : ℝ) * (2 : ℝ) ^ r) := by
        dsimp [b]; push_cast; rw [pow_succ, pow_add, pow_add]; ring
      have hstep1 :
          (2 : ℝ) ^ (j + k_b + r + 1) * Real.exp (-((b : ℝ) * (2 : ℝ) ^ r)) *
            (misBallCount G M v (j + k_b + r) : ℝ) ≤
          2 * (2 : ℝ) ^ j * clusterB G M β v *
            ((b : ℝ) * (2 : ℝ) ^ r * Real.exp (2 * (b : ℝ) - (b : ℝ) * (2 : ℝ) ^ r) *
              (2 : ℝ) ^ (b * 2 ^ (r - 1))) := by
        have hgr := hgood r hr8
        have hexp_eq : Real.exp (2 * (b : ℝ) - (b : ℝ) * (2 : ℝ) ^ r) =
            Real.exp (-((b : ℝ) * (2 : ℝ) ^ r)) * Real.exp (2 * (b : ℝ)) := by
          rw [← Real.exp_add]; congr 1; ring
        have hcomb : (misBallCount G M v (j + k_b + r) : ℝ) ≤
            (2 : ℝ) ^ (b * 2 ^ (r - 1)) * (Real.exp (2 * (b : ℝ)) * clusterB G M β v) :=
          hgr.trans (mul_le_mul_of_nonneg_left hs_le (by positivity))
        calc (2 : ℝ) ^ (j + k_b + r + 1) * Real.exp (-((b : ℝ) * (2 : ℝ) ^ r)) *
                (misBallCount G M v (j + k_b + r) : ℝ)
            ≤ (2 : ℝ) ^ (j + k_b + r + 1) * Real.exp (-((b : ℝ) * (2 : ℝ) ^ r)) *
                ((2 : ℝ) ^ (b * 2 ^ (r - 1)) * (Real.exp (2 * (b : ℝ)) * clusterB G M β v)) :=
              mul_le_mul_of_nonneg_left hcomb (by positivity)
          _ = 2 * (2 : ℝ) ^ j * clusterB G M β v *
                ((b : ℝ) * (2 : ℝ) ^ r * Real.exp (2 * (b : ℝ) - (b : ℝ) * (2 : ℝ) ^ r) *
                  (2 : ℝ) ^ (b * 2 ^ (r - 1))) := by
              rw [hpow_fac, hexp_eq]; ring
      have htail := goodj_tail_term_le hb1 hr8
      exact hblk_sum.trans (hstep1.trans
        (mul_le_mul_of_nonneg_left htail (by positivity)))
    have hgeom : ∑ r ∈ Finset.Icc 8 R, (1 / 2 : ℝ) ^ r ≤ 1 := by
      have hshift : ∑ r ∈ Finset.Icc 8 R, (1 / 2 : ℝ) ^ r =
          (1 / 2 : ℝ) ^ 8 * ∑ k ∈ Finset.range (R - 7), (1 / 2 : ℝ) ^ k := by
        rw [Finset.mul_sum]
        refine Finset.sum_bij (fun r _ ↦ r - 8)
          (fun r hr ↦ Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hr; omega))
          (fun r₁ hr₁ r₂ hr₂ h ↦ by
            have := Finset.mem_Icc.mp hr₁; have := Finset.mem_Icc.mp hr₂; omega)
          (fun k hk ↦ ⟨k + 8,
            Finset.mem_Icc.mpr (by have := Finset.mem_range.mp hk; omega), by omega⟩)
          (fun r hr ↦ by rw [← pow_add]; congr 1; have := (Finset.mem_Icc.mp hr).1; omega)
      rw [hshift, geom_sum_eq (by norm_num : (1 / 2 : ℝ) ≠ 1)]
      have hnn : 0 ≤ (1 / 2 : ℝ) ^ (R - 7) := by positivity
      have hsimp : (1 / 2 : ℝ) ^ 8 * (((1 / 2 : ℝ) ^ (R - 7) - 1) / (1 / 2 - 1)) =
          (1 / 128 : ℝ) * (1 - (1 / 2 : ℝ) ^ (R - 7)) := by ring
      rw [hsimp]; linarith
    have hdisj : (Finset.Icc 8 R : Set ℕ).PairwiseDisjoint blk := by
      intro r₁ _ r₂ _ hne
      rw [Function.onFun, Finset.disjoint_left]
      intro i hi₁ hi₂
      rcases (Finset.mem_filter.mp hi₁).2 with ⟨h1l, h1r⟩
      rcases (Finset.mem_filter.mp hi₂).2 with ⟨h2l, h2r⟩
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hle : 2 ^ (j + k_b + r₁ + 1) ≤ 2 ^ (j + k_b + r₂) :=
          Nat.pow_le_pow_right (by norm_num) (by omega)
        omega
      · have hle : 2 ^ (j + k_b + r₂ + 1) ≤ 2 ^ (j + k_b + r₁) :=
          Nat.pow_le_pow_right (by norm_num) (by omega)
        omega
    calc ∑ i ∈ (Finset.range (G.diam + 1)).filter (fun i ↦ ¬ i ≤ C),
            (i : ℝ) * (misCount G M v i : ℝ) * Real.exp (-(i : ℝ) * β)
        ≤ ∑ i ∈ (Finset.Icc 8 R).biUnion blk,
            (i : ℝ) * (misCount G M v i : ℝ) * Real.exp (-(i : ℝ) * β) :=
          Finset.sum_le_sum_of_subset_of_nonneg hcov fun _ _ _ ↦ by positivity
      _ = ∑ r ∈ Finset.Icc 8 R, ∑ i ∈ blk r,
            (i : ℝ) * (misCount G M v i : ℝ) * Real.exp (-(i : ℝ) * β) :=
          Finset.sum_biUnion hdisj
      _ ≤ ∑ r ∈ Finset.Icc 8 R, 2 * (2 : ℝ) ^ j * clusterB G M β v * (1 / 2 : ℝ) ^ r :=
          Finset.sum_le_sum hblk_le
      _ = 2 * (2 : ℝ) ^ j * clusterB G M β v * ∑ r ∈ Finset.Icc 8 R, (1 / 2 : ℝ) ^ r :=
          (Finset.mul_sum ..).symm
      _ ≤ 2 * (2 : ℝ) ^ j * clusterB G M β v * 1 :=
          mul_le_mul_of_nonneg_left hgeom (by positivity)
      _ = 2 * (2 : ℝ) ^ j * clusterB G M β v := mul_one _
  unfold clusterS
  rw [div_le_iff₀ hB_pos]
  push_cast
  dsimp [β, b] at hT_split hpart1 hpart2 ⊢
  push_cast at hpart1
  linarith

/-- Predicate asserting that scale index `j : ℕ` violates the controlled-growth condition of
Lemma `lem:cl:goodj` (`main.tex:368`). -/
def IsBadScale {V : Type*} (G : SimpleGraph V) (M : Finset V) (v : V)
    (k_b j : ℕ) : Prop :=
  ∃ r ≥ 8,
    (2 : ℝ) ^ (2 ^ k_b * 2 ^ (r - 1)) * (misBallCount G M v (j + k_b) : ℝ) <
      (misBallCount G M v (j + k_b + r) : ℝ)

/-- Finite set of candidate scale indices `j ∈ [0.01 * log_2 D, 0.1 * log_2 D]`
(`main.tex:268, 368`). -/
noncomputable def scaleRange (D : ℕ) : Finset ℕ := by
  classical
  exact (Finset.range (D + 1)).filter fun j ↦
    (0.01 : ℝ) * Real.logb 2 (D : ℝ) ≤ (j : ℝ) ∧ (j : ℝ) ≤ (0.1 : ℝ) * Real.logb 2 (D : ℝ)

theorem mem_scaleRange_iff {D j : ℕ} :
    j ∈ scaleRange D ↔ j < D + 1 ∧
      (0.01 : ℝ) * Real.logb 2 (D : ℝ) ≤ (j : ℝ) ∧ (j : ℝ) ≤ (0.1 : ℝ) * Real.logb 2 (D : ℝ) := by
  unfold scaleRange; simp [Finset.mem_filter, Finset.mem_range]

/-- Greedy interval-covering bound underlying Lemma `cl:goodj-cond` (`main.tex:371-385`):
for any interval `[lo, hi)` of scale indices, if `q` is the number of bad indices in `[lo, hi)`,
then `q > 0 → 2 ^ (16 * 2 ^ k_b * q) < M.card`. -/
theorem badScale_greedy_bound {V : Type*} (G : SimpleGraph V) (M : Finset V)
    (v : V) (k_b : ℕ) (hs0 : 1 ≤ misBallCount G M v 0) (lo hi : ℕ)
    (hpos : 0 < (by classical
      exact (Finset.Ico lo hi).filter (IsBadScale G M v k_b) : Finset ℕ).card) :
    (2 : ℝ) ^ (16 * 2 ^ k_b * (by classical
      exact (Finset.Ico lo hi).filter (IsBadScale G M v k_b) : Finset ℕ).card) <
      (M.card : ℝ) := by
  classical
  have haux : ∀ d lo hi : ℕ, hi - lo ≤ d →
      let q := ((Finset.Ico lo hi).filter (IsBadScale G M v k_b)).card
      (2 : ℝ) ^ (16 * 2 ^ k_b * q) * (misBallCount G M v (lo + k_b) : ℝ) ≤ (M.card : ℝ) ∧
      (0 < q → (2 : ℝ) ^ (16 * 2 ^ k_b * q) * (misBallCount G M v (lo + k_b) : ℝ) <
        (M.card : ℝ)) := by
    intro d
    induction d with
    | zero =>
      intro lo hi hd
      have hemp : Finset.Ico lo hi = ∅ := Finset.Ico_eq_empty (by omega)
      refine ⟨?_, by simp [hemp]⟩
      simp only [hemp, Finset.filter_empty, Finset.card_empty, mul_zero, pow_zero, one_mul]
      exact_mod_cast misBallCount_le_card G M v (lo + k_b)
    | succ d ih =>
      intro lo hi hd
      by_cases hlt : lo < hi
      · by_cases hbad : IsBadScale G M v k_b lo
        · rcases hbad with ⟨r, hr8, hr_gt⟩
          have h16r : 16 * r ≤ 2 ^ (r - 1) := by
            have hstep : ∀ k : ℕ, 16 * (k + 8) ≤ 2 ^ (k + 7) := fun k ↦ by
              induction k with
              | zero => norm_num
              | succ k ihk => rw [show k + 1 + 7 = (k + 7) + 1 by omega, pow_succ]; omega
            have := hstep (r - 8)
            rwa [show r - 8 + 8 = r by omega, show r - 8 + 7 = r - 1 by omega] at this
          have hr_gt16 :
              (2 : ℝ) ^ (16 * 2 ^ k_b * r) * (misBallCount G M v (lo + k_b) : ℝ) <
              (misBallCount G M v (lo + k_b + r) : ℝ) := by
            have hpow : (2 : ℝ) ^ (16 * 2 ^ k_b * r) ≤ (2 : ℝ) ^ (2 ^ k_b * 2 ^ (r - 1)) := by
              refine pow_le_pow_right₀ (by norm_num) ?_
              rw [show 16 * 2 ^ k_b * r = 2 ^ k_b * (16 * r) by ring]
              exact Nat.mul_le_mul_left _ h16r
            have hs_pos : (0 : ℝ) < (misBallCount G M v (lo + k_b) : ℝ) := by
              have : 1 ≤ misBallCount G M v (lo + k_b) :=
                hs0.trans (misBallCount_mono G M v (Nat.zero_le _))
              exact_mod_cast (by omega : 0 < misBallCount G M v (lo + k_b))
            nlinarith
          have hq_split :
              ((Finset.Ico lo hi).filter (IsBadScale G M v k_b)).card ≤
              r + ((Finset.Ico (lo + r) hi).filter (IsBadScale G M v k_b)).card := by
            have hsub : (Finset.Ico lo hi).filter (IsBadScale G M v k_b) ⊆
                Finset.Ico lo (lo + r) ∪
                  (Finset.Ico (lo + r) hi).filter (IsBadScale G M v k_b) := by
              intro j hj
              rcases Finset.mem_filter.mp hj with ⟨hjI, hjB⟩
              rcases Finset.mem_Ico.mp hjI with ⟨hlo, hhi⟩
              by_cases hjr : j < lo + r
              · exact Finset.mem_union_left _ (Finset.mem_Ico.mpr ⟨hlo, hjr⟩)
              · exact Finset.mem_union_right _
                  (Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨by omega, hhi⟩, hjB⟩)
            have h1 := Finset.card_le_card hsub
            have h2 := Finset.card_union_le (Finset.Ico lo (lo + r))
              ((Finset.Ico (lo + r) hi).filter (IsBadScale G M v k_b))
            have h3 : (Finset.Ico lo (lo + r)).card = r := by simp
            omega
          rcases ih (lo + r) hi (by omega) with ⟨hle_rest, _⟩
          let q₁ := ((Finset.Ico lo hi).filter (IsBadScale G M v k_b)).card
          let q₂ := ((Finset.Ico (lo + r) hi).filter (IsBadScale G M v k_b)).card
          have hcomb : (2 : ℝ) ^ (16 * 2 ^ k_b * q₁) *
              (misBallCount G M v (lo + k_b) : ℝ) < (M.card : ℝ) := by
            have hpow_q : (2 : ℝ) ^ (16 * 2 ^ k_b * q₁) ≤
                (2 : ℝ) ^ (16 * 2 ^ k_b * r) * (2 : ℝ) ^ (16 * 2 ^ k_b * q₂) := by
              rw [← pow_add, ← mul_add]
              exact pow_le_pow_right₀ (by norm_num) (Nat.mul_le_mul_left _ hq_split)
            rw [show lo + r + k_b = lo + k_b + r by omega] at hle_rest
            calc (2 : ℝ) ^ (16 * 2 ^ k_b * q₁) * (misBallCount G M v (lo + k_b) : ℝ)
                ≤ (2 : ℝ) ^ (16 * 2 ^ k_b * r) * (2 : ℝ) ^ (16 * 2 ^ k_b * q₂) *
                    (misBallCount G M v (lo + k_b) : ℝ) :=
                  mul_le_mul_of_nonneg_right hpow_q (by positivity)
              _ = (2 : ℝ) ^ (16 * 2 ^ k_b * q₂) *
                    ((2 : ℝ) ^ (16 * 2 ^ k_b * r) * (misBallCount G M v (lo + k_b) : ℝ)) := by ring
              _ < (2 : ℝ) ^ (16 * 2 ^ k_b * q₂) * (misBallCount G M v (lo + k_b + r) : ℝ) :=
                  mul_lt_mul_of_pos_left hr_gt16 (by positivity)
              _ ≤ (M.card : ℝ) := hle_rest
          exact ⟨le_of_lt hcomb, fun _ ↦ hcomb⟩
        · rcases ih (lo + 1) hi (by omega) with ⟨hle_rest, hlt_rest⟩
          have hq_eq :
              ((Finset.Ico lo hi).filter (IsBadScale G M v k_b)).card =
              ((Finset.Ico (lo + 1) hi).filter (IsBadScale G M v k_b)).card := by
            congr 1; ext j; simp only [Finset.mem_filter, Finset.mem_Ico]
            constructor
            · rintro ⟨⟨h1, h2⟩, hb⟩
              have hne : j ≠ lo := fun h ↦ hbad (h ▸ hb)
              exact ⟨⟨by omega, h2⟩, hb⟩
            · rintro ⟨⟨h1, h2⟩, hb⟩; exact ⟨⟨by omega, h2⟩, hb⟩
          have hs_mono : (misBallCount G M v (lo + k_b) : ℝ) ≤
              (misBallCount G M v (lo + 1 + k_b) : ℝ) := by
            exact_mod_cast misBallCount_mono G M v (by omega)
          refine ⟨?_, ?_⟩
          · rw [hq_eq]
            exact (mul_le_mul_of_nonneg_left hs_mono (by positivity)).trans hle_rest
          · intro hp
            rw [hq_eq] at hp ⊢
            exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left hs_mono (by positivity)) (hlt_rest hp)
      · have hemp : Finset.Ico lo hi = ∅ := Finset.Ico_eq_empty (by omega)
        refine ⟨?_, by simp [hemp]⟩
        simp only [hemp, Finset.filter_empty, Finset.card_empty, mul_zero, pow_zero, one_mul]
        exact_mod_cast misBallCount_le_card G M v (lo + k_b)
  rcases haux (hi - lo) lo hi le_rfl with ⟨_, hlt⟩
  have h1 := hlt hpos
  have hs_ge1 : (1 : ℝ) ≤ (misBallCount G M v (lo + k_b) : ℝ) := by
    exact_mod_cast (hs0.trans (misBallCount_mono G M v (Nat.zero_le _)))
  have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ (16 * 2 ^ k_b *
      ((Finset.Ico lo hi).filter (IsBadScale G M v k_b)).card) := by positivity
  nlinarith

/-- **Lemma `cl:goodj-cond` (`main.tex:366-385`)**, generalized for any center set `M` with
`1 ≤ s_0`, `M.card ≤ U`, and `4 * log_D U ≤ 2 ^ k_b`. -/
theorem badScale_card_lt_div64 {V : Type*} (G : SimpleGraph V) (M : Finset V)
    (v : V) (D U k_b : ℕ) (hD : 2 ≤ D) (hs0 : 1 ≤ misBallCount G M v 0)
    (hMU : M.card ≤ U) (hkb : 4 * Real.logb (D : ℝ) (U : ℝ) ≤ (2 ^ k_b : ℕ)) :
    ((by classical exact (scaleRange D).filter (IsBadScale G M v k_b) : Finset ℕ).card : ℝ) <
      Real.logb 2 (D : ℝ) / 64 := by
  classical
  have hD_gt1 : (1 : ℝ) < (D : ℝ) := by exact_mod_cast (by omega : 1 < D)
  have hlogD_pos : 0 < Real.log (D : ℝ) := Real.log_pos hD_gt1
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog2D_pos : 0 < Real.logb 2 (D : ℝ) := Real.logb_pos (by norm_num) hD_gt1
  let q := ((scaleRange D).filter (IsBadScale G M v k_b)).card
  by_cases hq0 : q = 0
  · change (q : ℝ) < Real.logb 2 (D : ℝ) / 64
    rw [hq0, Nat.cast_zero]; positivity
  · have hq_pos : 0 < q := Nat.pos_of_ne_zero hq0
    have hsub : (scaleRange D).filter (IsBadScale G M v k_b) ⊆
        (Finset.Ico 0 (D + 1)).filter (IsBadScale G M v k_b) := by
      intro j hj
      rcases Finset.mem_filter.mp hj with ⟨hjS, hjb⟩
      have hjR : j ∈ Finset.range (D + 1) := by
        unfold scaleRange at hjS; exact (Finset.mem_filter.mp hjS).1
      exact Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨Nat.zero_le _, Finset.mem_range.mp hjR⟩, hjb⟩
    have hq_le : q ≤ ((Finset.Ico 0 (D + 1)).filter (IsBadScale G M v k_b)).card :=
      Finset.card_le_card hsub
    have hpow := badScale_greedy_bound G M v k_b hs0 0 (D + 1) (lt_of_lt_of_le hq_pos hq_le)
    have hpow_q : (2 : ℝ) ^ (16 * 2 ^ k_b * q) < (U : ℝ) := by
      have h1 : (2 : ℝ) ^ (16 * 2 ^ k_b * q) ≤
          (2 : ℝ) ^ (16 * 2 ^ k_b * ((Finset.Ico 0 (D + 1)).filter (IsBadScale G M v k_b)).card) :=
        pow_le_pow_right₀ (by norm_num) (Nat.mul_le_mul_left _ hq_le)
      have h2 : (M.card : ℝ) ≤ (U : ℝ) := by exact_mod_cast hMU
      linarith
    have hlog_lt : (16 * (2 ^ k_b : ℕ) * q : ℝ) * Real.log 2 < Real.log (U : ℝ) := by
      have h := Real.log_lt_log (by positivity) hpow_q
      rw [Real.log_pow] at h
      simpa [Nat.cast_mul] using h
    have hlog2U : (16 * (2 ^ k_b : ℕ) * (q : ℝ)) < Real.logb 2 (U : ℝ) := by
      rw [Real.logb, lt_div_iff₀ hlog2_pos]; exact hlog_lt
    have hchange : Real.logb 2 (U : ℝ) = Real.logb (D : ℝ) (U : ℝ) * Real.logb 2 (D : ℝ) := by
      rw [Real.logb, Real.logb, Real.logb]
      field_simp [ne_of_gt hlog2_pos, ne_of_gt hlogD_pos]
    have hlogDU_pos : 0 < Real.logb (D : ℝ) (U : ℝ) := by
      have hU_gt1 : (1 : ℝ) < (U : ℝ) := by
        have hexp : 1 ≤ 16 * 2 ^ k_b * q := by
          have : 1 ≤ 2 ^ k_b := Nat.one_le_pow k_b 2 (by norm_num); nlinarith
        have h1 : (2 : ℝ) ≤ (2 : ℝ) ^ (16 * 2 ^ k_b * q) :=
          le_trans (by norm_num) (pow_le_pow_right₀ (by norm_num) hexp)
        linarith
      exact Real.logb_pos hD_gt1 hU_gt1
    have h64 : 64 * Real.logb (D : ℝ) (U : ℝ) * (q : ℝ) <
        Real.logb (D : ℝ) (U : ℝ) * Real.logb 2 (D : ℝ) := by
      have hq_nn : (0 : ℝ) ≤ (q : ℝ) := by positivity
      have hmul :
          64 * Real.logb (D : ℝ) (U : ℝ) * (q : ℝ) ≤ 16 * ((2 ^ k_b : ℕ) : ℝ) * (q : ℝ) := by
        nlinarith
      linarith
    have h64' : 64 * (q : ℝ) < Real.logb 2 (D : ℝ) := by nlinarith
    change (q : ℝ) < Real.logb 2 (D : ℝ) / 64; linarith

/-- Exact `0.02 * log_2 D` form of **Lemma `cl:goodj-cond` (`main.tex:366-369`)** for any maximal
independent set `M` of a connected graph `G` with `D = G.diam ≥ 2`. -/
theorem badScale_card_lt {V : Type*} [Finite V] {G : SimpleGraph V}
    (hD : 2 ≤ G.diam) {M : Finset V} (hM : Maximal G.IsIndepSet (M : Set V)) (v : V)
    (k_b : ℕ) (hkb : 4 * Real.logb (G.diam : ℝ) (G.indepNum : ℝ) ≤ (2 ^ k_b : ℕ)) :
    ((by classical exact (scaleRange G.diam).filter (IsBadScale G M v k_b) : Finset ℕ).card : ℝ) <
      (0.02 : ℝ) * Real.logb 2 (G.diam : ℝ) := by
  classical
  have hD_gt1 : (1 : ℝ) < (G.diam : ℝ) := by exact_mod_cast (by omega : 1 < G.diam)
  have hlog2D_pos : 0 < Real.logb 2 (G.diam : ℝ) := Real.logb_pos (by norm_num) hD_gt1
  have h64 := badScale_card_lt_div64 G M v G.diam G.indepNum k_b hD
    (misBallCount_zero_pos_of_maximal_isIndepSet hM v) hM.1.card_le_indepNum hkb
  linarith

/-- Lower bound on `(scaleRange D).card` for `D ≥ 1024`: `scaleRange D` is nonempty and has
cardinality at least `0.09 * log_2 D - 1`. -/
theorem scaleRange_card_ge {D : ℕ} (hD : 1024 ≤ D) :
    (0.09 : ℝ) * Real.logb 2 (D : ℝ) - 1 ≤ ((scaleRange D).card : ℝ) ∧
    (scaleRange D).Nonempty := by
  classical
  have hlog10 : (10 : ℝ) ≤ Real.logb 2 (D : ℝ) := by
    have h1 : (2 : ℝ) ^ (10 : ℕ) ≤ (D : ℝ) := by norm_num; exact_mod_cast hD
    have h2 := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by positivity) h1
    rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num)] at h2
    push_cast at h2; linarith
  have hlog_le_D : Real.logb 2 (D : ℝ) ≤ (D : ℝ) := by
    have hD_pos : (0 : ℝ) < (D : ℝ) := by exact_mod_cast (by omega : 0 < D)
    have h1 : (D : ℝ) ≤ (2 : ℝ) ^ D := by exact_mod_cast le_of_lt Nat.lt_two_pow_self
    have h2 := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) hD_pos h1
    rwa [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one] at h2
  let a : ℕ := Nat.ceil ((0.01 : ℝ) * Real.logb 2 (D : ℝ))
  let b : ℕ := Nat.floor ((0.1 : ℝ) * Real.logb 2 (D : ℝ))
  have ha_ge : (0.01 : ℝ) * Real.logb 2 (D : ℝ) ≤ (a : ℝ) := Nat.le_ceil _
  have ha_lt : (a : ℝ) < (0.01 : ℝ) * Real.logb 2 (D : ℝ) + 1 := Nat.ceil_lt_add_one (by positivity)
  have hb_le : (b : ℝ) ≤ (0.1 : ℝ) * Real.logb 2 (D : ℝ) := Nat.floor_le (by positivity)
  have hb_gt : (0.1 : ℝ) * Real.logb 2 (D : ℝ) - 1 < (b : ℝ) := by
    have hfl : (0.1 : ℝ) * Real.logb 2 (D : ℝ) < (b : ℝ) + 1 := Nat.lt_floor_add_one _
    linarith
  have hIcc_eq : scaleRange D = Finset.Icc a b := by
    ext j; rw [mem_scaleRange_iff, Finset.mem_Icc]
    constructor
    · rintro ⟨_, h1, h2⟩; exact ⟨Nat.ceil_le.mpr h1, Nat.le_floor h2⟩
    · rintro ⟨h1, h2⟩
      have hj1 : (0.01 : ℝ) * Real.logb 2 (D : ℝ) ≤ (j : ℝ) := ha_ge.trans (by exact_mod_cast h1)
      have hj2 : (j : ℝ) ≤ (0.1 : ℝ) * Real.logb 2 (D : ℝ) :=
        (by exact_mod_cast h2 : (j : ℝ) ≤ (b : ℝ)).trans hb_le
      have hjD : j < D + 1 := by
        have : j ≤ D := by exact_mod_cast (by linarith : (j : ℝ) ≤ (D : ℝ))
        omega
      exact ⟨hjD, hj1, hj2⟩
  have hab : a ≤ b := by
    by_cases h100 : Real.logb 2 (D : ℝ) ≤ 100
    · have ha1 : a ≤ 1 := Nat.ceil_le.mpr (by linarith)
      have hb1 : 1 ≤ b := Nat.le_floor (by linarith)
      omega
    · exact_mod_cast le_of_lt (by linarith : (a : ℝ) < (b : ℝ))
  rw [hIcc_eq]
  refine ⟨?_, Finset.nonempty_Icc.mpr hab⟩
  rw [Nat.card_Icc]
  have hreal : ((b + 1 - a : ℕ) : ℝ) = (b : ℝ) + 1 - (a : ℝ) := by
    rw [Nat.cast_sub (by omega)]; push_cast; ring
  rw [hreal]; linarith

/-- Generalized good-scale fraction theorem underlying Theorem `thm:cprop` and `CD21` Theorem 2.2:
for any center set `M` with `1 ≤ s_0`, `M.card ≤ U`, and `2 < 4 * log_D U`, at least a `0.77`
fraction of scales `j ∈ scaleRange G.diam` satisfy
`clusterS G M (2 ^ (-j)) v ≤ 3076 * (log_D U) / 2 ^ (-j)`. -/
theorem good_scale_clusterS_fraction {V : Type*} [Finite V] {G : SimpleGraph V}
    (hconn : G.Connected) (hD : 1024 ≤ G.diam) {M : Finset V} (hM : M.Nonempty) (v : V)
    (U : ℕ) (hs0 : 1 ≤ misBallCount G M v 0) (hMU : M.card ≤ U)
    (h4U : (2 : ℝ) < 4 * Real.logb (G.diam : ℝ) (U : ℝ)) :
    (0.77 : ℝ) ≤
      ((by classical
        exact (scaleRange G.diam).filter fun j : ℕ ↦
          clusterS G M ((2 : ℝ) ^ (-(j : ℝ))) v ≤
            3076 * Real.logb (G.diam : ℝ) (U : ℝ) / ((2 : ℝ) ^ (-(j : ℝ))) : Finset ℕ).card : ℝ) /
        ((scaleRange G.diam).card : ℝ) := by
  classical
  let k_b : ℕ := Nat.clog 2 (Nat.ceil (4 * Real.logb (G.diam : ℝ) (U : ℝ)))
  have hkb_lo : 4 * Real.logb (G.diam : ℝ) (U : ℝ) ≤ (2 ^ k_b : ℕ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast Nat.le_pow_clog (by norm_num) _)
  have hkb_hi : ((2 ^ k_b : ℕ) : ℝ) ≤ 8 * Real.logb (G.diam : ℝ) (U : ℝ) + 2 := by
    by_cases hk0 : k_b = 0
    · simp only [hk0, pow_zero, Nat.cast_one]; linarith
    · have hgt1 : 1 < Nat.ceil (4 * Real.logb (G.diam : ℝ) (U : ℝ)) := by
        have hlt2 : (2 : ℝ) < (Nat.ceil (4 * Real.logb (G.diam : ℝ) (U : ℝ)) : ℝ) :=
          lt_of_lt_of_le h4U (Nat.le_ceil _)
        have : 2 < Nat.ceil (4 * Real.logb (G.diam : ℝ) (U : ℝ)) := by exact_mod_cast hlt2
        omega
      have hpred : 2 ^ (k_b - 1) < Nat.ceil (4 * Real.logb (G.diam : ℝ) (U : ℝ)) :=
        Nat.pow_pred_clog_lt_self (b := 2) hgt1
      have hceil_lt : (Nat.ceil (4 * Real.logb (G.diam : ℝ) (U : ℝ)) : ℝ) <
          4 * Real.logb (G.diam : ℝ) (U : ℝ) + 1 := Nat.ceil_lt_add_one (by linarith)
      have h2k : (2 ^ k_b : ℕ) = 2 * 2 ^ (k_b - 1) := by
        rw [← pow_succ', show k_b - 1 + 1 = k_b by omega]
      rw [h2k, Nat.cast_mul, Nat.cast_ofNat]
      have hpred_real : ((2 ^ (k_b - 1) : ℕ) : ℝ) <
          4 * Real.logb (G.diam : ℝ) (U : ℝ) + 1 :=
        lt_trans (by exact_mod_cast hpred) hceil_lt
      linarith
  have hgood_sub :
      (scaleRange G.diam).filter (fun j ↦ ¬ IsBadScale G M v k_b j) ⊆
      (scaleRange G.diam).filter fun j : ℕ ↦
        clusterS G M ((2 : ℝ) ^ (-(j : ℝ))) v ≤
          3076 * Real.logb (G.diam : ℝ) (U : ℝ) / ((2 : ℝ) ^ (-(j : ℝ))) := by
    intro j hj
    rcases Finset.mem_filter.mp hj with ⟨hjS, hnotbad⟩
    refine Finset.mem_filter.mpr ⟨hjS, ?_⟩
    have hcond : ∀ r ≥ 8,
        (misBallCount G M v (j + k_b + r) : ℝ) ≤
          (2 : ℝ) ^ (2 ^ k_b * 2 ^ (r - 1)) * (misBallCount G M v (j + k_b) : ℝ) :=
      fun r hr ↦ by by_contra hlt; exact hnotbad ⟨r, hr, not_le.mp hlt⟩
    have hS := clusterS_le_of_goodj hconn hM v k_b j hcond
    have hdiv_eq : (1 : ℝ) / ((2 : ℝ) ^ (-(j : ℝ))) = (2 : ℝ) ^ j := by
      rw [Real.rpow_neg (by norm_num), Real.rpow_natCast, one_div, inv_inv]
    have hcoeff : ((256 * (2 ^ k_b : ℕ) + 2 : ℕ) : ℝ) ≤
        3076 * Real.logb (G.diam : ℝ) (U : ℝ) := by
      have hcast : ((256 * (2 ^ k_b : ℕ) + 2 : ℕ) : ℝ) = 256 * ((2 ^ k_b : ℕ) : ℝ) + 2 := by
        push_cast; ring
      rw [hcast]; linarith
    calc clusterS G M ((2 : ℝ) ^ (-(j : ℝ))) v
        ≤ ((256 * (2 ^ k_b : ℕ) + 2 : ℕ) : ℝ) * (2 : ℝ) ^ j := hS
      _ ≤ (3076 * Real.logb (G.diam : ℝ) (U : ℝ)) * (2 : ℝ) ^ j :=
          mul_le_mul_of_nonneg_right hcoeff (by positivity)
      _ = 3076 * Real.logb (G.diam : ℝ) (U : ℝ) / ((2 : ℝ) ^ (-(j : ℝ))) := by
          rw [div_eq_mul_one_div, hdiv_eq]
  rcases scaleRange_card_ge hD with ⟨hJ_ge, hJ_ne⟩
  have hJ_pos : (0 : ℝ) < ((scaleRange G.diam).card : ℝ) := by
    exact_mod_cast Finset.card_pos.mpr hJ_ne
  have hq_lt := badScale_card_lt_div64 G M v G.diam U k_b (by omega) hs0 hMU hkb_lo
  let q := ((scaleRange G.diam).filter (IsBadScale G M v k_b)).card
  have hgood_card :
      ((scaleRange G.diam).card : ℝ) - (q : ℝ) ≤
      (((scaleRange G.diam).filter fun j : ℕ ↦
        clusterS G M ((2 : ℝ) ^ (-(j : ℝ))) v ≤
          3076 * Real.logb (G.diam : ℝ) (U : ℝ) / ((2 : ℝ) ^ (-(j : ℝ)))).card : ℝ) := by
    have hpart := Finset.card_filter_add_card_filter_not (s := scaleRange G.diam)
      (fun j ↦ IsBadScale G M v k_b j)
    have hpart_r : (q : ℝ) +
        (((scaleRange G.diam).filter (fun j ↦ ¬ IsBadScale G M v k_b j)).card : ℝ) =
        ((scaleRange G.diam).card : ℝ) := by exact_mod_cast hpart
    have hsub_r : (((scaleRange G.diam).filter (fun j ↦ ¬ IsBadScale G M v k_b j)).card : ℝ) ≤
        (((scaleRange G.diam).filter fun j : ℕ ↦
          clusterS G M ((2 : ℝ) ^ (-(j : ℝ))) v ≤
            3076 * Real.logb (G.diam : ℝ) (U : ℝ) / ((2 : ℝ) ^ (-(j : ℝ)))).card : ℝ) := by
      exact_mod_cast Finset.card_le_card hgood_sub
    linarith
  rw [le_div_iff₀ hJ_pos]
  by_cases hq0 : q = 0
  · rw [hq0, Nat.cast_zero, sub_zero] at hgood_card; linarith
  · have hq1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast (Nat.pos_of_ne_zero hq0)
    change (q : ℝ) < Real.logb 2 (G.diam : ℝ) / 64 at hq_lt
    have hlog64 : (64 : ℝ) < Real.logb 2 (G.diam : ℝ) := by linarith
    nlinarith

private theorem thm_cprop_exp_of_bound {V : Type*} [Finite V] {G : SimpleGraph V}
    (hconn : G.Connected) (hD : 1024 ≤ G.diam) {M : Finset V} (hM : M.Nonempty) (v : V) (U : ℕ)
    (hs0 : 1 ≤ misBallCount G M v 0) (hMU : M.card ≤ U)
    (h4U : (2 : ℝ) < 4 * Real.logb (G.diam : ℝ) (U : ℝ)) :
    (0.77 : ℝ) ≤
      ((by classical
        exact (scaleRange G.diam).filter fun j : ℕ ↦
          ∫ δ, clusterMaxDist G M v δ ∂(expShiftMeasure M ((2 : ℝ) ^ (-(j : ℝ)))) ≤
            6152 * Real.logb (G.diam : ℝ) (U : ℝ) / ((2 : ℝ) ^ (-(j : ℝ))) : Finset ℕ).card : ℝ) /
        ((scaleRange G.diam).card : ℝ) := by
  classical
  have hbase := good_scale_clusterS_fraction hconn hD hM v U hs0 hMU h4U
  have hsub :
      (scaleRange G.diam).filter (fun j : ℕ ↦ clusterS G M ((2 : ℝ) ^ (-(j : ℝ))) v ≤
        3076 * Real.logb (G.diam : ℝ) (U : ℝ) / ((2 : ℝ) ^ (-(j : ℝ)))) ⊆
      (scaleRange G.diam).filter fun j : ℕ ↦
        ∫ δ, clusterMaxDist G M v δ ∂(expShiftMeasure M ((2 : ℝ) ^ (-(j : ℝ)))) ≤
          6152 * Real.logb (G.diam : ℝ) (U : ℝ) / ((2 : ℝ) ^ (-(j : ℝ))) := by
    intro j hj
    rcases Finset.mem_filter.mp hj with ⟨hjS, hS⟩
    refine Finset.mem_filter.mpr ⟨hjS, ?_⟩
    have hE := expected_clusterDist_exp_le hconn hM (by positivity : 0 < (2 : ℝ) ^ (-(j : ℝ))) v
    linarith [show 2 * (3076 * Real.logb (G.diam : ℝ) (U : ℝ) / ((2 : ℝ) ^ (-(j : ℝ)))) =
        6152 * Real.logb (G.diam : ℝ) (U : ℝ) / ((2 : ℝ) ^ (-(j : ℝ))) by ring]
  exact hbase.trans (div_le_div_of_nonneg_right (by exact_mod_cast Finset.card_le_card hsub)
    (Nat.cast_nonneg _))

/-- **Theorem `thm:cprop` (`main.tex:266-269`)**: let `G` be a connected finite graph with
diameter `D ≥ 1024`, `M` be any maximal independent set of `G`, and `v` be any vertex. When an
integer scale `j` is chosen uniformly from `scaleRange D = [0.01 log_2 D, 0.1 log_2 D] ∩ ℕ` and
`β = 2^{-j}`, with probability at least `0.77` over `j`, the expected distance from `v` to its
cluster center under continuous exponential `Partition(β, M)` is at most
`6152 * (log_D α) / β = O((log_D α) / β)`. -/
theorem thm_cprop_exp {V : Type*} [Finite V] {G : SimpleGraph V} (hconn : G.Connected)
    (hD : 1024 ≤ G.diam) {M : Finset V} (hM : Maximal G.IsIndepSet (M : Set V)) (v : V) :
    (0.77 : ℝ) ≤
      ((by classical
        exact (scaleRange G.diam).filter fun j : ℕ ↦
          ∫ δ, clusterMaxDist G M v δ ∂(expShiftMeasure M ((2 : ℝ) ^ (-(j : ℝ)))) ≤
            6152 * Real.logb (G.diam : ℝ) (G.indepNum : ℝ) /
              ((2 : ℝ) ^ (-(j : ℝ))) : Finset ℕ).card : ℝ) /
        ((scaleRange G.diam).card : ℝ) := by
  have : Nonempty V := hconn.nonempty
  exact thm_cprop_exp_of_bound hconn hD (nonempty_of_maximal_isIndepSet hM) v G.indepNum
    (misBallCount_zero_pos_of_maximal_isIndepSet hM v) hM.1.card_le_indepNum
    (two_lt_four_mul_logb_indepNum hconn (by omega))

/-- **`CD21` Theorem 2.2 (`main.tex:264, 394`)**: the full-vertex version `Partition(β, V)`
yields expected distance `O((log_D n) / β)` with probability at least `0.77 ≥ 0.55` over
`j ∈ [0.01 log_2 D, 0.1 log_2 D]`. -/
theorem thm_oldcprop_exp {V : Type*} [Fintype V] {G : SimpleGraph V} (hconn : G.Connected)
    (hD : 1024 ≤ G.diam) (v : V) :
    (0.77 : ℝ) ≤
      ((by classical
        exact (scaleRange G.diam).filter fun j : ℕ ↦
          ∫ δ, clusterMaxDist G Finset.univ v δ
              ∂(expShiftMeasure Finset.univ ((2 : ℝ) ^ (-(j : ℝ)))) ≤
            6152 * Real.logb (G.diam : ℝ) (Fintype.card V : ℝ) /
              ((2 : ℝ) ^ (-(j : ℝ))) : Finset ℕ).card : ℝ) /
        ((scaleRange G.diam).card : ℝ) := by
  have : Nonempty V := hconn.nonempty
  have hα_le_n : G.indepNum ≤ Fintype.card V := by
    rcases G.exists_isNIndepSet_indepNum with ⟨s, _, hs⟩; exact hs ▸ Finset.card_le_univ s
  have hD_gt1 : (1 : ℝ) < (G.diam : ℝ) := by exact_mod_cast (by omega : 1 < G.diam)
  have hα_pos : (0 : ℝ) < (G.indepNum : ℝ) := by
    have := indepNum_ge_half_diam_add_one hconn; exact_mod_cast (by omega : 0 < G.indepNum)
  have h4n : (2 : ℝ) < 4 * Real.logb (G.diam : ℝ) (Fintype.card V : ℝ) := by
    have h1 := two_lt_four_mul_logb_indepNum hconn (by omega)
    have hαnR : (G.indepNum : ℝ) ≤ (Fintype.card V : ℝ) := by exact_mod_cast hα_le_n
    linarith [Real.logb_le_logb_of_le hD_gt1 hα_pos hαnR]
  have hs0 : 1 ≤ misBallCount G Finset.univ v 0 := by
    rw [misBallCount_eq_card]
    exact Finset.card_pos.mpr ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ v, by simp⟩⟩
  exact thm_cprop_exp_of_bound hconn hD Finset.univ_nonempty v (Fintype.card V) hs0 (by simp) h4n

end GoodScaleAndCprop

end Papers.arxiv_2303_16832
