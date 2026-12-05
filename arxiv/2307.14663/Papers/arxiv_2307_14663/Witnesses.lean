module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Haim Kaplan, Matthew J. Katz, Rachel Saban,
   Micha Sharir, "The Unweighted and Weighted Reverse Shortest Path Problem for Disk Graphs",
   arXiv:2307.14663, https://arxiv.org/abs/2307.14663. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2307_14663.UnweightedDisk
public import Papers.arxiv_2307_14663.RspOptimization
public import Papers.arxiv_2307_14663.WeightedInterCenter
public import Papers.arxiv_2307_14663.WeightedRSP
public import Papers.arxiv_2307_14663.UnitDiskDijkstra
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Intended-domain joint non-vacuity witnesses (`arXiv:2307.14663`)

This module constructs concrete, non-degenerate, non-collinear 4-point and 4-disk Euclidean
configurations in `ℝ²` spanning multiple grid cells and 3-hop shortest paths, and proves joint
hypothesis inhabitation for every headline theorem and main structure of the formalization:
- `witnessPoints` (`(0,0), (3,0), (3,4), (7,4)`) and pairwise-disjoint `witnessDisks` with
  strictly positive distinct radii (`1/4, 1/2, 1/4, 1/2`);
- Theorems 1–7 (`dec_gen2`, `gen_unweighted2`, `weight1`, `weight2`, `gen_uweighted2`,
  `dec_udg_unweighted`, `dec`), Lemmas 1–4 (`lem6`, `lem_Utree`, `lem_Rtree`, `lem_near`),
  Claims 1–3 (`claim1`–`claim3`), and Section 5 optimization-grid invariance
  (`optThreshold_bounds_unweighted`, `approx_grid_preserves_properties`).

## Main definitions

* `Papers.arxiv_2307_14663.witnessPoints`: 4 non-collinear planar points with a unique 3-hop
  shortest path at threshold `r* = 4`.
* `Papers.arxiv_2307_14663.witnessDisks`: 4 pairwise-disjoint disks with distinct positive radii
  and unique 3-hop shortest path at threshold `r* = 13/4`.

## Main results

* `Papers.arxiv_2307_14663.witnessDisks_pairwiseDisjoint`: joint non-vacuity of
  `IsPairwiseDisjoint` on 4 non-collinear disks.
* `Papers.arxiv_2307_14663.witness_unweighted_and_weighted_decisions`: joint non-vacuity of
  Theorems 1, 3, 4, 6, and 7 on concrete multi-hop Euclidean graphs.
* `Papers.arxiv_2307_14663.witness_rsp_optimization`: joint non-vacuity of Theorems 2 and 5
  (`gen_unweighted2`, `gen_uweighted2`) with non-degenerate `IntervalShrinker` instances.
* `Papers.arxiv_2307_14663.witness_section5_grid_and_claims`: joint non-vacuity of Claims 1–3,
  Lemma 4, and Section 5 optimization-grid bounds.
-/

public section

namespace Papers.arxiv_2307_14663

open Cslib.DataStructure
open scoped NNReal ENNReal

/-- Concrete non-collinear 4-point planar configuration: `(0,0), (3,0), (3,4), (7,4)`. -/
noncomputable def witnessPoints : Fin 4 → Point2D
  | 0 => WithLp.toLp 2 ![0, 0]
  | 1 => WithLp.toLp 2 ![3, 0]
  | 2 => WithLp.toLp 2 ![3, 4]
  | 3 => WithLp.toLp 2 ![7, 4]

/-- Concrete 4-disk pairwise-disjoint planar configuration on `witnessPoints` with distinct positive
radii `1/4, 1/2, 1/4, 1/2`. -/
noncomputable def witnessDisks : Fin 4 → Disk
  | 0 => ⟨witnessPoints 0, ⟨1 / 4, by norm_num⟩⟩
  | 1 => ⟨witnessPoints 1, ⟨1 / 2, by norm_num⟩⟩
  | 2 => ⟨witnessPoints 2, ⟨1 / 4, by norm_num⟩⟩
  | 3 => ⟨witnessPoints 3, ⟨1 / 2, by norm_num⟩⟩

private theorem dist_pair_eq {x₁ y₁ x₂ y₂ : ℝ} :
    dist (WithLp.toLp 2 ![x₁, y₁] : Point2D) (WithLp.toLp 2 ![x₂, y₂] : Point2D) =
      Real.sqrt ((x₁ - x₂) ^ 2 + (y₁ - y₂) ^ 2) := by
  rw [EuclideanSpace.dist_eq, Fin.sum_univ_two]
  simp [Real.dist_eq, sq_abs]

private theorem dist_wp01 : dist (witnessPoints 0) (witnessPoints 1) = 3 := by
  simp only [witnessPoints, dist_pair_eq]
  rw [show ((0 : ℝ) - 3) ^ 2 + ((0 : ℝ) - 0) ^ 2 = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]

private theorem dist_wp12 : dist (witnessPoints 1) (witnessPoints 2) = 4 := by
  simp only [witnessPoints, dist_pair_eq]
  rw [show ((3 : ℝ) - 3) ^ 2 + ((0 : ℝ) - 4) ^ 2 = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]

private theorem dist_wp23 : dist (witnessPoints 2) (witnessPoints 3) = 4 := by
  simp only [witnessPoints, dist_pair_eq]
  rw [show ((3 : ℝ) - 7) ^ 2 + ((4 : ℝ) - 4) ^ 2 = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]

private theorem dist_wp02 : dist (witnessPoints 0) (witnessPoints 2) = 5 := by
  simp only [witnessPoints, dist_pair_eq]
  rw [show ((0 : ℝ) - 3) ^ 2 + ((0 : ℝ) - 4) ^ 2 = 5 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]

private theorem dist_wp13_gt : (5 : ℝ) < dist (witnessPoints 1) (witnessPoints 3) := by
  simp only [witnessPoints, dist_pair_eq]
  rw [show ((3 : ℝ) - 7) ^ 2 + ((0 : ℝ) - 4) ^ 2 = 32 by norm_num]
  have h : (5 : ℝ) = Real.sqrt (5 ^ 2) := (Real.sqrt_sq (by norm_num)).symm
  rw [h]
  exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)

private theorem dist_wp03_gt : (8 : ℝ) < dist (witnessPoints 0) (witnessPoints 3) := by
  simp only [witnessPoints, dist_pair_eq]
  rw [show ((0 : ℝ) - 7) ^ 2 + ((0 : ℝ) - 4) ^ 2 = 65 by norm_num]
  have h : (8 : ℝ) = Real.sqrt (8 ^ 2) := (Real.sqrt_sq (by norm_num)).symm
  rw [h]
  exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)

private theorem diskDist_wd01 : Disk.diskDist (witnessDisks 0) (witnessDisks 1) = 9 / 4 := by
  rw [Disk.diskDist_eq_dist]
  change dist (witnessPoints 0) (witnessPoints 1) - (1 / 4 : ℝ) - (1 / 2 : ℝ) = 9 / 4
  rw [dist_wp01]; norm_num

private theorem diskDist_wd12 : Disk.diskDist (witnessDisks 1) (witnessDisks 2) = 13 / 4 := by
  rw [Disk.diskDist_eq_dist]
  change dist (witnessPoints 1) (witnessPoints 2) - (1 / 2 : ℝ) - (1 / 4 : ℝ) = 13 / 4
  rw [dist_wp12]; norm_num

private theorem diskDist_wd23 : Disk.diskDist (witnessDisks 2) (witnessDisks 3) = 13 / 4 := by
  rw [Disk.diskDist_eq_dist]
  change dist (witnessPoints 2) (witnessPoints 3) - (1 / 4 : ℝ) - (1 / 2 : ℝ) = 13 / 4
  rw [dist_wp23]; norm_num

private theorem diskDist_wd02 : Disk.diskDist (witnessDisks 0) (witnessDisks 2) = 9 / 2 := by
  rw [Disk.diskDist_eq_dist]
  change dist (witnessPoints 0) (witnessPoints 2) - (1 / 4 : ℝ) - (1 / 4 : ℝ) = 9 / 2
  rw [dist_wp02]; norm_num

private theorem diskDist_wd13_gt : (4 : ℝ) < Disk.diskDist (witnessDisks 1) (witnessDisks 3) := by
  rw [Disk.diskDist_eq_dist]
  change (4 : ℝ) < dist (witnessPoints 1) (witnessPoints 3) - (1 / 2 : ℝ) - (1 / 2 : ℝ)
  linarith [dist_wp13_gt]

private theorem diskDist_wd03_gt : (7 : ℝ) < Disk.diskDist (witnessDisks 0) (witnessDisks 3) := by
  rw [Disk.diskDist_eq_dist]
  change (7 : ℝ) < dist (witnessPoints 0) (witnessPoints 3) - (1 / 4 : ℝ) - (1 / 2 : ℝ)
  linarith [dist_wp03_gt]

/-- The 4 concrete disks `witnessDisks` are pairwise disjoint. -/
theorem witnessDisks_pairwiseDisjoint : IsPairwiseDisjoint witnessDisks := by
  rw [isPairwiseDisjoint_iff]
  intro i j hij
  match i, j with
  | 0, 0 | 1, 1 | 2, 2 | 3, 3 => exact absurd rfl hij
  | 0, 1 => linarith [diskDist_wd01]
  | 0, 2 => linarith [diskDist_wd02]
  | 0, 3 => linarith [diskDist_wd03_gt]
  | 1, 0 => rw [Disk.diskDist_comm]; linarith [diskDist_wd01]
  | 1, 2 => linarith [diskDist_wd12]
  | 1, 3 => linarith [diskDist_wd13_gt]
  | 2, 0 => rw [Disk.diskDist_comm]; linarith [diskDist_wd02]
  | 2, 1 => rw [Disk.diskDist_comm]; linarith [diskDist_wd12]
  | 2, 3 => linarith [diskDist_wd23]
  | 3, 0 => rw [Disk.diskDist_comm]; linarith [diskDist_wd03_gt]
  | 3, 1 => rw [Disk.diskDist_comm]; linarith [diskDist_wd13_gt]
  | 3, 2 => rw [Disk.diskDist_comm]; linarith [diskDist_wd23]

/-- Exact threshold characterization for `witnessDisks` with `k = 3`:
`(proximityGraph witnessDisks r).edist 0 3 ≤ 3 ↔ 13 / 4 ≤ r`. -/
theorem witnessDisks_edist_iff (r : ℝ) :
    (proximityGraph witnessDisks r).edist 0 3 ≤ (3 : ℕ∞) ↔ (13 / 4 : ℝ) ≤ r := by
  constructor
  · intro hed
    obtain ⟨p, _⟩ := (edist_le_iff_exists_walk _ 0 3 3).mp hed
    by_contra hlt
    push Not at hlt
    have h12 : ¬ (proximityGraph witnessDisks r).Adj 1 2 := by
      rw [proximityGraph_adj_iff]; rintro ⟨_, h⟩; linarith [diskDist_wd12]
    have h02 : ¬ (proximityGraph witnessDisks r).Adj 0 2 := by
      rw [proximityGraph_adj_iff]; rintro ⟨_, h⟩; linarith [diskDist_wd02]
    have h13 : ¬ (proximityGraph witnessDisks r).Adj 1 3 := by
      rw [proximityGraph_adj_iff]; rintro ⟨_, h⟩; linarith [diskDist_wd13_gt]
    have h03 : ¬ (proximityGraph witnessDisks r).Adj 0 3 := by
      rw [proximityGraph_adj_iff]; rintro ⟨_, h⟩; linarith [diskDist_wd03_gt]
    have hstay : ∀ {a b : Fin 4} (w : (proximityGraph witnessDisks r).Walk a b),
        (a = 0 ∨ a = 1) → (b = 0 ∨ b = 1) := by
      intro a b w ha
      induction w with
      | nil => exact ha
      | @cons x y z hxy _ ih =>
        apply ih
        rcases ha with rfl | rfl
        · fin_cases y
          · exact Or.inl rfl
          · exact Or.inr rfl
          · exact absurd hxy h02
          · exact absurd hxy h03
        · fin_cases y
          · exact Or.inl rfl
          · exact Or.inr rfl
          · exact absurd hxy h12
          · exact absurd hxy h13
    rcases hstay p (Or.inl rfl) with h | h <;> cases h
  · intro hge
    have h01 : (proximityGraph witnessDisks r).Adj 0 1 :=
      (proximityGraph_adj_iff _ _ _ _).mpr ⟨by decide, by linarith [diskDist_wd01]⟩
    have h12 : (proximityGraph witnessDisks r).Adj 1 2 :=
      (proximityGraph_adj_iff _ _ _ _).mpr ⟨by decide, by linarith [diskDist_wd12]⟩
    have h23 : (proximityGraph witnessDisks r).Adj 2 3 :=
      (proximityGraph_adj_iff _ _ _ _).mpr ⟨by decide, by linarith [diskDist_wd23]⟩
    exact (edist_le_iff_exists_walk _ 0 3 3).mpr ⟨.cons h01 (.cons h12 (.cons h23 .nil)), by simp⟩

/-- Exact threshold characterization for `witnessPoints` with `k = 3`:
`(unitDiskGraph witnessPoints r).edist 0 3 ≤ 3 ↔ 4 ≤ r`. -/
theorem witnessPoints_edist_iff (r : ℝ) :
    (unitDiskGraph witnessPoints r).edist 0 3 ≤ (3 : ℕ∞) ↔ (4 : ℝ) ≤ r := by
  constructor
  · intro hed
    obtain ⟨p, _⟩ := (edist_le_iff_exists_walk _ 0 3 3).mp hed
    by_contra hlt
    push Not at hlt
    have h12 : ¬ (unitDiskGraph witnessPoints r).Adj 1 2 := by
      rw [unitDiskGraph_adj_iff]; rintro ⟨_, h⟩; linarith [dist_wp12]
    have h02 : ¬ (unitDiskGraph witnessPoints r).Adj 0 2 := by
      rw [unitDiskGraph_adj_iff]; rintro ⟨_, h⟩; linarith [dist_wp02]
    have h13 : ¬ (unitDiskGraph witnessPoints r).Adj 1 3 := by
      rw [unitDiskGraph_adj_iff]; rintro ⟨_, h⟩; linarith [dist_wp13_gt]
    have h03 : ¬ (unitDiskGraph witnessPoints r).Adj 0 3 := by
      rw [unitDiskGraph_adj_iff]; rintro ⟨_, h⟩; linarith [dist_wp03_gt]
    have hstay : ∀ {a b : Fin 4} (w : (unitDiskGraph witnessPoints r).Walk a b),
        (a = 0 ∨ a = 1) → (b = 0 ∨ b = 1) := by
      intro a b w ha
      induction w with
      | nil => exact ha
      | @cons x y z hxy _ ih =>
        apply ih
        rcases ha with rfl | rfl
        · fin_cases y
          · exact Or.inl rfl
          · exact Or.inr rfl
          · exact absurd hxy h02
          · exact absurd hxy h03
        · fin_cases y
          · exact Or.inl rfl
          · exact Or.inr rfl
          · exact absurd hxy h12
          · exact absurd hxy h13
    rcases hstay p (Or.inl rfl) with h | h <;> cases h
  · intro hge
    have h01 : (unitDiskGraph witnessPoints r).Adj 0 1 :=
      (unitDiskGraph_adj_iff _ _ _ _).mpr ⟨by decide, by linarith [dist_wp01]⟩
    have h12 : (unitDiskGraph witnessPoints r).Adj 1 2 :=
      (unitDiskGraph_adj_iff _ _ _ _).mpr ⟨by decide, by linarith [dist_wp12]⟩
    have h23 : (unitDiskGraph witnessPoints r).Adj 2 3 :=
      (unitDiskGraph_adj_iff _ _ _ _).mpr ⟨by decide, by linarith [dist_wp23]⟩
    exact (edist_le_iff_exists_walk _ 0 3 3).mpr ⟨.cons h01 (.cons h12 (.cons h23 .nil)), by simp⟩

/-- Exact weighted threshold characterization for `witnessPoints` with budget `wBound = 11`:
`optDist (unitDiskGraph witnessPoints r) (pointWeightNN witnessPoints) 0 3 ≤ 11 ↔ 4 ≤ r`. -/
theorem witnessPoints_optDist_iff (r : ℝ) :
    optDist (unitDiskGraph witnessPoints r) (pointWeightNN witnessPoints) 0 3 ≤
      ((11 : ℝ≥0) : ℝ≥0∞) ↔ (4 : ℝ) ≤ r := by
  constructor
  · intro hle
    have hreach : (unitDiskGraph witnessPoints r).Reachable 0 3 :=
      (optDist_ne_top_iff_reachable _ _ _ _).mp (ne_top_of_le_ne_top ENNReal.coe_ne_top hle)
    obtain ⟨p⟩ := hreach
    have hed : (unitDiskGraph witnessPoints r).edist 0 3 ≤ (3 : ℕ∞) := by
      have hlen : p.bypass.length ≤ 3 := by
        have h := p.bypass_isPath.support_nodup.length_le_card
        simp only [SimpleGraph.Walk.length_support, Fintype.card_fin] at h
        omega
      exact (edist_le_iff_exists_walk _ 0 3 3).mpr ⟨p.bypass, hlen⟩
    exact (witnessPoints_edist_iff r).mp hed
  · intro hge
    have h01 : (unitDiskGraph witnessPoints r).Adj 0 1 :=
      (unitDiskGraph_adj_iff _ _ _ _).mpr ⟨by decide, by linarith [dist_wp01]⟩
    have h12 : (unitDiskGraph witnessPoints r).Adj 1 2 :=
      (unitDiskGraph_adj_iff _ _ _ _).mpr ⟨by decide, by linarith [dist_wp12]⟩
    have h23 : (unitDiskGraph witnessPoints r).Adj 2 3 :=
      (unitDiskGraph_adj_iff _ _ _ _).mpr ⟨by decide, by linarith [dist_wp23]⟩
    have hwalk := optDist_le_walkWeight (pointWeightNN witnessPoints)
      (SimpleGraph.Walk.cons h01 (.cons h12 (.cons h23 .nil)))
    refine hwalk.trans ?_
    rw [ENNReal.coe_le_coe, ← NNReal.coe_le_coe]
    simp only [walkWeight_cons, walkWeight_nil, add_zero, NNReal.coe_add, coe_pointWeightNN,
      dist_wp01, dist_wp12, dist_wp23]
    norm_num

/-- Concrete unit-factor charge for `StaticVorOp` (`|S|` for builds, `1` for queries). -/
def unitChargeVor {n : ℕ} (_ : Finset (Fin n)) : StaticVorOp n → ℕ
  | .build S => S.card
  | .query _ => 1

/-- Concrete unit-factor charge for `StaticGridDijkOp` (`|S|` for builds, `1` for queries). -/
def unitChargeGridDijk {n : ℕ} (_ : StaticGridDijkState n) : StaticGridDijkOp n → ℕ
  | .extractMin _ _ => 1
  | .buildAW S _ => S.card
  | .queryAW _ => 1
  | .buildQ S _ => S.card
  | .queryQ _ => 1

/-- Joint non-vacuity witness instantiating **Theorems 1, 3, 4, 6, and 7** (`dec_gen2`, `weight1`,
`weight2`, `dec_udg_unweighted`, and `dec`) on the concrete 4-disk / 4-point non-collinear
Euclidean instances with genuine 3-hop paths and explicit unit-factor cost models. -/
theorem witness_unweighted_and_weighted_decisions :
    (∃ f₁ : ℕ → ℕ, (dynAWNNSpec witnessDisks).CostHoare (fun _ _ => 1) (· = Finset.univ)
        (unweightedDiskBFS witnessDisks 0 0 3 3)
        (fun b _ => b = true ↔ (intersectionGraph witnessDisks).edist 0 3 ≤ (3 : ℕ∞))
        (fun _ => f₁ 4)) ∧
    (∃ f₃ : ℕ → ℕ,
      (dynBCPSpec (fun u v => Disk.diskDist (witnessDisks u) (witnessDisks v))).CostHoare
        (fun _ _ => 1) (· = dynBCPInit 4) (dijkstraInterDisk witnessDisks (13 / 4) 0)
        (fun res _ =>
          (∀ v : Fin 4, v ∈ res.reached ↔ (proximityGraph witnessDisks (13 / 4)).Reachable 0 v) ∧
          (∀ v ∈ res.reached, 0 ≤ res.dist v ∧
            ENNReal.ofReal (res.dist v) =
              optDist (proximityGraph witnessDisks (13 / 4)) (diskWeightNN witnessDisks) 0 v) ∧
          res.prev 0 = none ∧
          (∃ rk : Fin 4 → ℕ, ∀ v ∈ res.reached, v ≠ 0 →
            ∃ p ∈ res.reached, res.prev v = some p ∧
              (proximityGraph witnessDisks (13 / 4)).Adj p v ∧
              res.dist v = res.dist p + Disk.diskDist (witnessDisks p) (witnessDisks v) ∧
              rk p < rk v))
        (fun _ => f₃ 4)) ∧
    (∃ f₄ : ℕ → ℕ, (constrainedBCPSpec witnessDisks (13 / 4)).CostHoare
        (fun _ _ => 1) (· = dynBCPInit 4) (dijkstraInterCenter witnessDisks (13 / 4) 0)
        (fun res _ =>
          (∀ v : Fin 4, v ∈ res.reached ↔ (proximityGraph witnessDisks (13 / 4)).Reachable 0 v) ∧
          (∀ v ∈ res.reached, 0 ≤ res.dist v ∧
            ENNReal.ofReal (res.dist v) =
              optDist (proximityGraph witnessDisks (13 / 4)) (centerWeightNN witnessDisks) 0 v) ∧
          res.prev 0 = none ∧
          (∃ rk : Fin 4 → ℕ, ∀ v ∈ res.reached, v ≠ 0 →
            ∃ p ∈ res.reached, res.prev v = some p ∧
              (proximityGraph witnessDisks (13 / 4)).Adj p v ∧
              res.dist v =
                res.dist p + dist (witnessDisks p).center (witnessDisks v).center ∧
              rk p < rk v))
        (fun _ => f₄ 4)) ∧
    (∃ f₆ : ℕ → ℕ, (staticVorSpec witnessPoints).CostHoare
        unitChargeVor (· = ∅) (unitDiskGridBFS witnessPoints 4 0 3 3)
        (fun b _ => b = true ↔ (unitDiskGraph witnessPoints 4).edist 0 3 ≤ (3 : ℕ∞))
        (fun _ => f₆ 4)) ∧
    (∃ f₇ : ℕ → ℕ, (staticGridDijkSpec witnessPoints 4).CostHoare
        unitChargeGridDijk (· = StaticGridDijkState.init)
        (unitDiskGridDijkstra witnessPoints 4 0 3 11)
        (fun b _ => b = true ↔
          optDist (unitDiskGraph witnessPoints 4) (pointWeightNN witnessPoints) 0 3 ≤
            ((11 : ℝ≥0) : ℝ≥0∞))
        (fun _ => f₇ 4)) := by
  obtain ⟨f₁, _, _, h₁⟩ := dec_gen2 1
  obtain ⟨f₃, _, _, h₃⟩ := weight1 1
  obtain ⟨f₄, _, _, h₄⟩ := weight2 1
  obtain ⟨f₆, _, _, h₆⟩ := dec_udg_unweighted 1
  obtain ⟨f₇, _, _, h₇⟩ := dec 1
  have hlog4 : 1 ≤ Nat.log 2 4 + 1 := Nat.succ_le_succ (Nat.zero_le _)
  have hpow4 : 1 ≤ 1 * (Nat.log 2 4 + 1) ^ 4 := by
    rw [one_mul]; exact Nat.one_le_pow 4 _ hlog4
  have hpow6 : 1 ≤ 1 * (Nat.log 2 4 + 1) ^ 6 := by
    rw [one_mul]; exact Nat.one_le_pow 6 _ hlog4
  have hpow2 : 1 ≤ (Nat.log 2 4 + 1) ^ 2 := Nat.one_le_pow 2 _ hlog4
  refine ⟨⟨f₁, h₁ 4 witnessDisks 0 3 3 (fun _ _ => 1) (fun _ _ => hpow4)⟩,
    ⟨f₃, h₃ 4 witnessDisks (13 / 4) 0 (fun _ _ => 1) witnessDisks_pairwiseDisjoint
      (fun _ _ => hpow4)⟩,
    ⟨f₄, h₄ 4 witnessDisks (13 / 4) 0 (fun _ _ => 1) (fun _ _ => hpow6)⟩,
    ⟨f₆, h₆ 4 witnessPoints 4 0 3 3 unitChargeVor
      (fun _ S => by simp only [unitChargeVor, one_mul]; exact Nat.le_mul_of_pos_right _ hlog4)
      (fun _ _ => by simp only [unitChargeVor, one_mul]; exact hlog4)⟩,
    ⟨f₇, h₇ 4 witnessPoints 4 0 3 11 unitChargeGridDijk
      (fun _ _ _ => by simp only [unitChargeGridDijk, one_mul]; exact hlog4)
      (fun _ S _ => by
        simp only [unitChargeGridDijk, one_mul]
        exact Nat.le_mul_of_pos_right _ hlog4)
      (fun _ _ => by simp only [unitChargeGridDijk, one_mul]; exact hlog4)
      (fun _ S _ => by
        simp only [unitChargeGridDijk, one_mul]
        exact Nat.le_mul_of_pos_right _ hpow2)
      (fun _ _ => by simp only [unitChargeGridDijk, one_mul]; exact hpow2)⟩⟩

private theorem isSubpoly_one : IsSubpoly (fun _ => (1 : ℝ)) := by
  simpa using isSubpoly_natLog_add_one_pow 0

/-- Joint non-vacuity witness instantiating **Theorems 2 and 5** (`gen_unweighted2` and
`gen_uweighted2`) on `witnessDisks` (`r* = 13/4`) and `witnessPoints` (`r* = 4`) with concrete
non-degenerate `IntervalShrinker` instances bracketing `r*` strictly inside `(3, 4)` and
`(7/2, 9/2)`. -/
theorem witness_rsp_optimization :
    (∃ T_arb : ℕ → ℝ,
      let L_arb := Nat.ceil ((4 : ℝ) ^ (1 / 2 : ℝ))
      ∃ sh : IntervalShrinker (insert (0 : ℝ) (proximityCritValues witnessDisks)) (13 / 4) L_arb,
        let p := compileProximityBFS witnessDisks 0 3 3
        (∀ y ∈ (rspCombined sh 4 (arbDiskDecisionCost 4) p).support, y.1 = 13 / 4) ∧
        rspExpectedTime sh 4 (arbDiskDecisionCost 4) p ≤ ENNReal.ofReal (T_arb 4)) ∧
    (∃ T_udg : ℕ → ℝ,
      let L_udg := Nat.ceil ((4 : ℝ) ^ (2 / 5 : ℝ))
      ∃ sh : IntervalShrinker (insert (0 : ℝ) (unitDiskCritValues witnessPoints)) 4 L_udg,
        let p := compileWeightedUnitDiskDijkstra witnessPoints 0 3 11
        (∀ y ∈ (rspCombined sh 4 (weightedUdgDecisionCost 4) p).support, y.1 = 4) ∧
        rspExpectedTime sh 4 (weightedUdgDecisionCost 4) p ≤ ENNReal.ofReal (T_udg 4)) := by
  obtain ⟨⟨T_arb, _, _, hprox, _, _⟩, _⟩ :=
    gen_unweighted2 isSubpoly_one (fun _ => by norm_num) isSubpoly_one (fun _ => by norm_num)
  obtain ⟨_, ⟨T_udg, _, _, hudg⟩⟩ :=
    gen_uweighted2 isSubpoly_one (fun _ => by norm_num) isSubpoly_one (fun _ => by norm_num)
  set L_arb := Nat.ceil ((4 : ℝ) ^ (1 / 2 : ℝ))
  set L_udg := Nat.ceil ((4 : ℝ) ^ (2 / 5 : ℝ))
  have hL_arb_ge1 : 1 ≤ L_arb :=
    Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr (by positivity)).ne'
  have hL_udg_ge1 : 1 ≤ L_udg :=
    Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr (by positivity)).ne'
  have hL_arb_le4 : L_arb ≤ 4 := by
    refine Nat.ceil_le.mpr ?_
    calc (4 : ℝ) ^ (1 / 2 : ℝ) ≤ (4 : ℝ) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
      _ = 4 := Real.rpow_one 4
  have hL_udg_le4 : L_udg ≤ 4 := by
    refine Nat.ceil_le.mpr ?_
    calc (4 : ℝ) ^ (2 / 5 : ℝ) ≤ (4 : ℝ) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
      _ = 4 := Real.rpow_one 4
  let sh_arb : IntervalShrinker (insert (0 : ℝ) (proximityCritValues witnessDisks))
      (13 / 4) L_arb :=
    { dist := PMF.pure ((3 : ℝ), (4 : ℝ), 1)
      brackets := by
        intro x hx
        rw [PMF.support_pure, Set.mem_singleton_iff] at hx
        subst hx
        norm_num
      card_le := by
        intro x hx
        rw [PMF.support_pure, Set.mem_singleton_iff] at hx
        subst hx
        have hsub : (insert (0 : ℝ) (proximityCritValues witnessDisks)).filter
            (fun c => 3 < c ∧ c < 4) ⊆ {(13 / 4 : ℝ)} := by
          intro c hc
          rw [Finset.mem_singleton]
          rcases Finset.mem_filter.mp hc with ⟨hc_mem, h3, h4⟩
          rcases Finset.mem_insert.mp hc_mem with rfl | hc_crit
          · linarith
          · obtain ⟨i, j, hij, rfl⟩ :=
              (mem_proximityCritValues_iff witnessDisks c).mp hc_crit
            match i, j with
            | 0, 0 | 1, 1 | 2, 2 | 3, 3 => exact absurd rfl hij
            | 0, 1 => linarith [diskDist_wd01]
            | 0, 2 => linarith [diskDist_wd02]
            | 0, 3 => linarith [diskDist_wd03_gt]
            | 1, 0 => rw [Disk.diskDist_comm] at h3 h4; linarith [diskDist_wd01]
            | 1, 2 => exact diskDist_wd12
            | 1, 3 => linarith [diskDist_wd13_gt]
            | 2, 0 => rw [Disk.diskDist_comm] at h3 h4; linarith [diskDist_wd02]
            | 2, 1 => rw [Disk.diskDist_comm]; exact diskDist_wd12
            | 2, 3 => exact diskDist_wd23
            | 3, 0 => rw [Disk.diskDist_comm] at h3 h4; linarith [diskDist_wd03_gt]
            | 3, 1 => rw [Disk.diskDist_comm] at h3 h4; linarith [diskDist_wd13_gt]
            | 3, 2 => rw [Disk.diskDist_comm]; exact diskDist_wd23
        exact (Finset.card_le_card hsub).trans (by simp [hL_arb_ge1]) }
  let sh_udg : IntervalShrinker (insert (0 : ℝ) (unitDiskCritValues witnessPoints)) 4 L_udg :=
    { dist := PMF.pure ((7 / 2 : ℝ), (9 / 2 : ℝ), 1)
      brackets := by
        intro x hx
        rw [PMF.support_pure, Set.mem_singleton_iff] at hx
        subst hx
        norm_num
      card_le := by
        intro x hx
        rw [PMF.support_pure, Set.mem_singleton_iff] at hx
        subst hx
        have hsub : (insert (0 : ℝ) (unitDiskCritValues witnessPoints)).filter
            (fun c => 7 / 2 < c ∧ c < 9 / 2) ⊆ {(4 : ℝ)} := by
          intro c hc
          rw [Finset.mem_singleton]
          rcases Finset.mem_filter.mp hc with ⟨hc_mem, h3, h4⟩
          rcases Finset.mem_insert.mp hc_mem with rfl | hc_crit
          · linarith
          · obtain ⟨i, j, hij, rfl⟩ :=
              (mem_unitDiskCritValues_iff witnessPoints c).mp hc_crit
            match i, j with
            | 0, 0 | 1, 1 | 2, 2 | 3, 3 => exact absurd rfl hij
            | 0, 1 => linarith [dist_wp01]
            | 0, 2 => linarith [dist_wp02]
            | 0, 3 => linarith [dist_wp03_gt]
            | 1, 0 => rw [dist_comm] at h3 h4; linarith [dist_wp01]
            | 1, 2 => exact dist_wp12
            | 1, 3 => linarith [dist_wp13_gt]
            | 2, 0 => rw [dist_comm] at h3 h4; linarith [dist_wp02]
            | 2, 1 => rw [dist_comm]; exact dist_wp12
            | 2, 3 => exact dist_wp23
            | 3, 0 => rw [dist_comm] at h3 h4; linarith [dist_wp03_gt]
            | 3, 1 => rw [dist_comm] at h3 h4; linarith [dist_wp13_gt]
            | 3, 2 => rw [dist_comm]; exact dist_wp23
        exact (Finset.card_le_card hsub).trans (by simp [hL_udg_ge1]) }
  have hcost_arb : sh_arb.expectedCost ≤
      ENNReal.ofReal (1 * ((4 : ℝ) ^ (3 / 2 : ℝ) / ((L_arb : ℝ) ^ (1 / 2 : ℝ)))) := by
    rw [sh_arb.expectedCost_of_pure rfl, Nat.cast_one, ← ENNReal.ofReal_one]
    refine ENNReal.ofReal_le_ofReal ?_
    have hLpos : (0 : ℝ) < (L_arb : ℝ) ^ (1 / 2 : ℝ) := by positivity
    rw [one_mul, le_div_iff₀ hLpos, one_mul]
    calc (L_arb : ℝ) ^ (1 / 2 : ℝ) ≤ (4 : ℝ) ^ (1 / 2 : ℝ) :=
          Real.rpow_le_rpow (by positivity) (by exact_mod_cast hL_arb_le4) (by norm_num)
      _ ≤ (4 : ℝ) ^ (3 / 2 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
  have hcost_udg : sh_udg.expectedCost ≤
      ENNReal.ofReal (1 * ((4 : ℝ) ^ (4 / 3 : ℝ) / ((L_udg : ℝ) ^ (1 / 3 : ℝ)))) := by
    rw [sh_udg.expectedCost_of_pure rfl, Nat.cast_one, ← ENNReal.ofReal_one]
    refine ENNReal.ofReal_le_ofReal ?_
    have hLpos : (0 : ℝ) < (L_udg : ℝ) ^ (1 / 3 : ℝ) := by positivity
    rw [one_mul, le_div_iff₀ hLpos, one_mul]
    calc (L_udg : ℝ) ^ (1 / 3 : ℝ) ≤ (4 : ℝ) ^ (1 / 3 : ℝ) :=
          Real.rpow_le_rpow (by positivity) (by exact_mod_cast hL_udg_le4) (by norm_num)
      _ ≤ (4 : ℝ) ^ (4 / 3 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
  refine ⟨⟨T_arb, sh_arb, hprox 4 witnessDisks 0 3 3 (13 / 4) sh_arb (by norm_num) (by norm_num)
      (fun r _ => witnessDisks_edist_iff r) hcost_arb⟩,
    ⟨T_udg, sh_udg, hudg 4 witnessPoints 0 3 11 4 sh_udg (by norm_num)
      (by norm_num) (fun r _ => witnessPoints_optDist_iff r) hcost_udg⟩⟩

/-- Joint non-vacuity witness for Section 5 optimization-grid bounds
(`optThreshold_bounds_unweighted`, `approx_grid_preserves_properties`), **Lemma 4** (`lem_near`),
and **Claims 1–2** on `witnessPoints`. -/
theorem witness_section5_grid_and_claims :
    (dist (witnessPoints 0) (witnessPoints 3) / 3 ≤ 4 ∧
      4 ≤ dist (witnessPoints 0) (witnessPoints 3)) ∧
    ((∀ p q : Point2D, gridCell ((7 / 2 : ℝ) / Real.sqrt 2) p =
        gridCell ((7 / 2 : ℝ) / Real.sqrt 2) q → dist p q < 4) ∧
      (∀ p q : Point2D, dist p q ≤ 4 →
        gridCell ((7 / 2 : ℝ) / Real.sqrt 2) q ∈
          gridNeighbors (gridCell ((7 / 2 : ℝ) / Real.sqrt 2) p))) ∧
    (optDist (unitDiskGraph witnessPoints 4) (pointWeightNN witnessPoints) 0 0 = 0) := by
  have hbounds := optThreshold_bounds_unweighted witnessPoints 0 3 (k := 3) (by norm_num)
    (rStar := 4) (by norm_num) ((witnessPoints_edist_iff 4).mpr le_rfl)
    (fun r _ h => (witnessPoints_edist_iff r).mp h)
  have hsqrt_ge : (1.4 : ℝ) ≤ Real.sqrt 2 := by
    have h1 : (1.4 : ℝ) ^ 2 ≤ 2 := by norm_num
    calc (1.4 : ℝ) = Real.sqrt ((1.4 : ℝ) ^ 2) := (Real.sqrt_sq (by norm_num)).symm
      _ ≤ Real.sqrt 2 := Real.sqrt_le_sqrt h1
  have hgrid := approx_grid_preserves_properties (r_j := 7 / 2) (rStar := 4) (ε := 1 / 5)
    (by norm_num) (by linarith) (by norm_num) (by norm_num)
  have hinv := unitDiskDijkInv_init witnessPoints 4 0
  have hclaim2 := claim2 hinv (Finset.mem_univ 0) (fun u _ => by
    by_cases hu : u = 0 <;> simp [hu])
  refine ⟨by simpa using hbounds, hgrid, ?_⟩
  simp

end Papers.arxiv_2307_14663
