module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mikkel Abrahamsen, Sarita de Berg, Lucas
   Meijer, André Nusser, Leonidas Theocharous, "Clustering with Few Disks to Minimize the Sum of
   Radii", arXiv:2312.08803, https://arxiv.org/abs/2312.08803. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2312_08803.Complexity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Unconditional Non-Degenerate Intended-Domain Witnesses

This module instantiates every headline theorem of the formalization on concrete, non-degenerate
Euclidean point sets in `ℝ²` and `ℝ³` (with strictly positive optimal cost strictly below the
single-ball radius, `0 < optimalCost P k < mebRadius P`), together with concrete native executions
of `nativeMinSumRadiusImpl` via `StateTransitionSpec.CostHoare.exists_executes`.

## Main definitions

* `witnessPlane4`: non-degenerate 4-point planar instance `{(0,0), (1,0), (10,0), (11,0)}` with
  `mebRadius = 11 / 2` and `0 < optimalCost witnessPlane4 2 ≤ 1 < 11 / 2`.
* `witness3D5`: genuinely 3-dimensional (non-coplanar) 5-point instance in `ℝ³` with
  `mebRadius = 5` and `0 < optimalCost witness3D5 2 ≤ 3 / 2 < 5`.

## Main results

* `optimalCost_pos_of_card_gt`: pigeonhole lower bound `0 < optimalCost P k` whenever `0 < k < |P|`.
* `witness_plane4_joint`: joint instantiation of Lemma 1, Lemma 2, Lemma 3, Algorithm 1, Theorem 1,
  and native `CostHoare.exists_executes` realization on `witnessPlane4`.
* `witness_counterexampleP_joint`: joint instantiation of Repaired Lemma 5, Repaired Algorithm 2,
  Theorem 3, native `CostHoare.exists_executes` realization, and the literal Lemma 5 / Algorithm 2
  disproofs on the 9-point instance `counterexampleP`.
* `witness_3D5_joint`: joint instantiation of Lemma 4, Algorithm 1 in `ℝ³`, Theorem 2, and native
  `CostHoare.exists_executes` realization on `witness3D5`.
-/

public section

namespace Papers.arxiv_2312_08803

open Cslib Cslib.DataStructure
open scoped RealInnerProductSpace

section Helpers

/-- Any finite point set containing two distinct points has strictly positive MEB radius. -/
theorem mebRadius_pos_of_two_mem {d : ℕ} {S : Finset (Point d)} {a b : Point d}
    (ha : a ∈ S) (hb : b ∈ S) (hab : a ≠ b) : 0 < mebRadius S := by
  have hdist : 0 < dist a b := dist_pos.mpr hab
  have hle : dist a b ≤ 2 * mebRadius S := dist_le_two_mul_mebRadius ha hb
  linarith

/-- Pigeonhole lower bound: for `0 < k < P.card`, the optimal `k`-MinSumRadius cost is strictly
positive. -/
theorem optimalCost_pos_of_card_gt {d : ℕ} {P : Finset (Point d)} {k : ℕ}
    (hk : 0 < k) (hlt : k < P.card) : 0 < optimalCost P k := by
  rcases exists_optimalClustering P hk with ⟨C, hC_opt⟩
  rw [← hC_opt.cost_eq_optimalCost]
  have hbig : ∃ i : Fin k, 1 < (C i).card := by
    by_contra hnot
    push Not at hnot
    have hsum : ∑ i : Fin k, (C i).card ≤ k := by
      calc ∑ i : Fin k, (C i).card
          ≤ ∑ _ : Fin k, 1 := Finset.sum_le_sum fun i _ ↦ hnot i
        _ = k := by simp
    have hcard : P.card ≤ ∑ i : Fin k, (C i).card := by
      rw [← hC_opt.isClustering.biUnion_eq]
      exact Finset.card_biUnion_le
    omega
  rcases hbig with ⟨i, hi⟩
  rcases Finset.one_lt_card.mp hi with ⟨a, ha, b, hb, hab⟩
  have hpos : 0 < mebRadius (C i) := mebRadius_pos_of_two_mem ha hb hab
  have hle : mebRadius (C i) ≤ clusteringCost C := by
    rw [clusteringCost_eq_sum]
    exact Finset.single_le_sum (fun j _ ↦ mebRadius_nonneg (C j)) (Finset.mem_univ i)
  exact lt_of_lt_of_le hpos hle

private theorem dist_pt2_eq (x₁ y₁ x₂ y₂ : ℝ) :
    dist (!₂[x₁, y₁] : Point 2) !₂[x₂, y₂] = √((x₁ - x₂) ^ 2 + (y₁ - y₂) ^ 2) := by
  rw [EuclideanSpace.dist_eq, Fin.sum_univ_two]
  simp [Real.dist_eq]

private theorem dist_pt3_eq (x₁ y₁ z₁ x₂ y₂ z₂ : ℝ) :
    dist (!₂[x₁, y₁, z₁] : Point 3) !₂[x₂, y₂, z₂] =
      √((x₁ - x₂) ^ 2 + (y₁ - y₂) ^ 2 + (z₁ - z₂) ^ 2) := by
  rw [EuclideanSpace.dist_eq, Fin.sum_univ_three]
  simp [Real.dist_eq, add_assoc]

end Helpers

section PlanarWitness

/-- The four points `(0, 0), (1, 0), (10, 0), (11, 0)` of `witnessPlane4`. -/
noncomputable def w2Pt : Fin 4 → Point 2
  | 0 => !₂[0, 0]
  | 1 => !₂[1, 0]
  | 2 => !₂[10, 0]
  | 3 => !₂[11, 0]

/-- `w2Pt` is injective. -/
theorem w2Pt_injective : Function.Injective w2Pt := by
  intro i j hij
  have h0 : w2Pt i 0 = w2Pt j 0 := congrArg (fun p : Point 2 ↦ p 0) hij
  fin_cases i <;> fin_cases j <;> simp [w2Pt] at h0 <;> rfl

/-- Concrete non-degenerate 4-point planar witness `{(0,0), (1,0), (10,0), (11,0)}`. -/
noncomputable def witnessPlane4 : Finset (Point 2) :=
  Finset.univ.image w2Pt

/-- `witnessPlane4` has cardinality `4`. -/
theorem witnessPlane4_card : witnessPlane4.card = 4 := by
  rw [witnessPlane4, Finset.card_image_of_injective _ w2Pt_injective]
  simp

/-- `witnessPlane4` is nonempty. -/
theorem witnessPlane4_nonempty : witnessPlane4.Nonempty :=
  ⟨w2Pt 0, Finset.mem_image_of_mem w2Pt (Finset.mem_univ 0)⟩

/-- `MEB(witnessPlane4)` is the disk centered at `(11 / 2, 0)` of radius `11 / 2`. -/
theorem isMinEnclosingBall_witnessPlane4 :
    IsMinEnclosingBall (witnessPlane4 : Set (Point 2)) !₂[11 / 2, 0] (11 / 2) := by
  rw [isMinEnclosingBall_finset_iff witnessPlane4_nonempty]
  refine ⟨by norm_num, ?_, ?_⟩
  · intro p hp
    simp only [Finset.mem_coe, witnessPlane4, Finset.mem_image, Finset.mem_univ, true_and] at hp
    rcases hp with ⟨i, rfl⟩
    rw [Metric.mem_closedBall]
    fin_cases i <;> simp only [w2Pt, dist_pt2_eq]
    · rw [show ((0 : ℝ) - 11 / 2) ^ 2 + (0 - 0) ^ 2 = (11 / 2) ^ 2 by ring,
        Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 11 / 2)]
    · rw [show ((1 : ℝ) - 11 / 2) ^ 2 + (0 - 0) ^ 2 = (9 / 2) ^ 2 by ring,
        Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 9 / 2)]
      norm_num
    · rw [show ((10 : ℝ) - 11 / 2) ^ 2 + (0 - 0) ^ 2 = (9 / 2) ^ 2 by ring,
        Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 9 / 2)]
      norm_num
    · rw [show ((11 : ℝ) - 11 / 2) ^ 2 + (0 - 0) ^ 2 = (11 / 2) ^ 2 by ring,
        Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 11 / 2)]
  · have h0 : w2Pt 0 ∈ (witnessPlane4 : Set (Point 2)) ∩ Metric.sphere !₂[11 / 2, 0] (11 / 2) := by
      refine ⟨Finset.mem_coe.mpr (Finset.mem_image_of_mem w2Pt (Finset.mem_univ 0)), ?_⟩
      rw [Metric.mem_sphere, w2Pt, dist_pt2_eq,
        show ((0 : ℝ) - 11 / 2) ^ 2 + (0 - 0) ^ 2 = (11 / 2) ^ 2 by ring,
        Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 11 / 2)]
    have h3 : w2Pt 3 ∈ (witnessPlane4 : Set (Point 2)) ∩ Metric.sphere !₂[11 / 2, 0] (11 / 2) := by
      refine ⟨Finset.mem_coe.mpr (Finset.mem_image_of_mem w2Pt (Finset.mem_univ 3)), ?_⟩
      rw [Metric.mem_sphere, w2Pt, dist_pt2_eq,
        show ((11 : ℝ) - 11 / 2) ^ 2 + (0 - 0) ^ 2 = (11 / 2) ^ 2 by ring,
        Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 11 / 2)]
    have hmid : (!₂[11 / 2, 0] : Point 2) = (1 / 2 : ℝ) • w2Pt 0 + (1 / 2 : ℝ) • w2Pt 3 := by
      ext k; fin_cases k <;> simp [w2Pt]; norm_num
    have hmem := convex_convexHull ℝ _ (subset_convexHull ℝ _ h0) (subset_convexHull ℝ _ h3)
      (a := (1 / 2 : ℝ)) (b := (1 / 2 : ℝ)) (by norm_num) (by norm_num) (by norm_num)
    rwa [← hmid] at hmem

/-- `mebRadius witnessPlane4 = 11 / 2`. -/
theorem witnessPlane4_mebRadius : mebRadius witnessPlane4 = 11 / 2 :=
  (eq_mebRadius_of_isMinEnclosingBall witnessPlane4_nonempty isMinEnclosingBall_witnessPlane4).symm

/-- The pair `{w2Pt 0, w2Pt 3}` (with repeated point `{w2Pt 0, w2Pt 3, w2Pt 3}`) defines
`MED(witnessPlane4)`. -/
theorem witnessPlane4_defining :
    med ({w2Pt 0, w2Pt 3, w2Pt 3} : Finset (Point 2)) = med witnessPlane4 := by
  have hQne : ({w2Pt 0, w2Pt 3, w2Pt 3} : Finset (Point 2)).Nonempty := ⟨w2Pt 0, by simp⟩
  have hQ : IsMinEnclosingBall (({w2Pt 0, w2Pt 3, w2Pt 3} : Finset (Point 2)) : Set (Point 2))
      !₂[11 / 2, 0] (11 / 2) := by
    rw [isMinEnclosingBall_finset_iff hQne]
    refine ⟨by norm_num, ?_, ?_⟩
    · intro p hp
      simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] at hp
      rw [Metric.mem_closedBall]
      rcases hp with rfl | rfl | rfl
      · simp only [w2Pt, dist_pt2_eq]
        rw [show ((0 : ℝ) - 11 / 2) ^ 2 + (0 - 0) ^ 2 = (11 / 2) ^ 2 by ring,
          Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 11 / 2)]
      · simp only [w2Pt, dist_pt2_eq]
        rw [show ((11 : ℝ) - 11 / 2) ^ 2 + (0 - 0) ^ 2 = (11 / 2) ^ 2 by ring,
          Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 11 / 2)]
      · simp only [w2Pt, dist_pt2_eq]
        rw [show ((11 : ℝ) - 11 / 2) ^ 2 + (0 - 0) ^ 2 = (11 / 2) ^ 2 by ring,
          Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 11 / 2)]
    · have h0 : w2Pt 0 ∈ (({w2Pt 0, w2Pt 3, w2Pt 3} : Finset (Point 2)) : Set (Point 2)) ∩
          Metric.sphere !₂[11 / 2, 0] (11 / 2) := by
        refine ⟨by simp, ?_⟩
        rw [Metric.mem_sphere, w2Pt, dist_pt2_eq,
          show ((0 : ℝ) - 11 / 2) ^ 2 + (0 - 0) ^ 2 = (11 / 2) ^ 2 by ring,
          Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 11 / 2)]
      have h3 : w2Pt 3 ∈ (({w2Pt 0, w2Pt 3, w2Pt 3} : Finset (Point 2)) : Set (Point 2)) ∩
          Metric.sphere !₂[11 / 2, 0] (11 / 2) := by
        refine ⟨by simp, ?_⟩
        rw [Metric.mem_sphere, w2Pt, dist_pt2_eq,
          show ((11 : ℝ) - 11 / 2) ^ 2 + (0 - 0) ^ 2 = (11 / 2) ^ 2 by ring,
          Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 11 / 2)]
      have hmid : (!₂[11 / 2, 0] : Point 2) = (1 / 2 : ℝ) • w2Pt 0 + (1 / 2 : ℝ) • w2Pt 3 := by
        ext k; fin_cases k <;> simp [w2Pt]; norm_num
      have hmem := convex_convexHull ℝ _ (subset_convexHull ℝ _ h0) (subset_convexHull ℝ _ h3)
        (a := (1 / 2 : ℝ)) (b := (1 / 2 : ℝ)) (by norm_num) (by norm_num) (by norm_num)
      rwa [← hmid] at hmem
  change meb ({w2Pt 0, w2Pt 3, w2Pt 3} : Finset (Point 2)) = meb witnessPlane4
  rw [meb_of_nonempty hQne, meb_of_nonempty witnessPlane4_nonempty,
    ← eq_mebCenter_of_isMinEnclosingBall hQne hQ,
    ← eq_mebRadius_of_isMinEnclosingBall hQne hQ,
    ← eq_mebCenter_of_isMinEnclosingBall witnessPlane4_nonempty isMinEnclosingBall_witnessPlane4,
    ← eq_mebRadius_of_isMinEnclosingBall witnessPlane4_nonempty isMinEnclosingBall_witnessPlane4]

/-- `witnessPlane4` is strictly non-degenerate: `0 < optimalCost witnessPlane4 2 ≤ 1 < 11 / 2`. -/
theorem witnessPlane4_optimalCost_bounds :
    0 < optimalCost witnessPlane4 2 ∧
    optimalCost witnessPlane4 2 ≤ 1 ∧
    optimalCost witnessPlane4 2 < mebRadius witnessPlane4 := by
  have hpos : 0 < optimalCost witnessPlane4 2 :=
    optimalCost_pos_of_card_gt (by norm_num) (by rw [witnessPlane4_card]; norm_num)
  have hcl : IsClustering witnessPlane4
      (pairClustering {w2Pt 0, w2Pt 1} {w2Pt 2, w2Pt 3}) := by
    refine isClustering_pairClustering_iff.mpr ⟨?_, ?_⟩
    · ext x
      simp only [witnessPlane4, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
        Finset.mem_image, Finset.mem_univ, true_and]
      constructor
      · rintro ((rfl | rfl) | (rfl | rfl))
        · exact ⟨0, rfl⟩
        · exact ⟨1, rfl⟩
        · exact ⟨2, rfl⟩
        · exact ⟨3, rfl⟩
      · rintro ⟨i, rfl⟩
        fin_cases i <;> simp
    · rw [Finset.disjoint_left]
      intro x hx1 hx2
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx1 hx2
      rcases hx1 with rfl | rfl <;> rcases hx2 with h | h
      · exact absurd (w2Pt_injective h) (by decide)
      · exact absurd (w2Pt_injective h) (by decide)
      · exact absurd (w2Pt_injective h) (by decide)
      · exact absurd (w2Pt_injective h) (by decide)
  have hr1 : mebRadius ({w2Pt 0, w2Pt 1} : Finset (Point 2)) ≤ 1 / 2 := by
    refine mebRadius_le_of_subset_closedBall (c := !₂[1 / 2, 0]) (by norm_num) ?_
    intro p hp
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hp
    rw [Metric.mem_closedBall]
    rcases hp with rfl | rfl <;> simp only [w2Pt, dist_pt2_eq]
    · rw [show ((0 : ℝ) - 1 / 2) ^ 2 + (0 - 0) ^ 2 = (1 / 2) ^ 2 by ring,
        Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    · rw [show ((1 : ℝ) - 1 / 2) ^ 2 + (0 - 0) ^ 2 = (1 / 2) ^ 2 by ring,
        Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  have hr2 : mebRadius ({w2Pt 2, w2Pt 3} : Finset (Point 2)) ≤ 1 / 2 := by
    refine mebRadius_le_of_subset_closedBall (c := !₂[21 / 2, 0]) (by norm_num) ?_
    intro p hp
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hp
    rw [Metric.mem_closedBall]
    rcases hp with rfl | rfl <;> simp only [w2Pt, dist_pt2_eq]
    · rw [show ((10 : ℝ) - 21 / 2) ^ 2 + (0 - 0) ^ 2 = (1 / 2) ^ 2 by ring,
        Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    · rw [show ((11 : ℝ) - 21 / 2) ^ 2 + (0 - 0) ^ 2 = (1 / 2) ^ 2 by ring,
        Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  have hle : optimalCost witnessPlane4 2 ≤ 1 := by
    have h1 := optimalCost_le_clusteringCost hcl
    rw [clusteringCost_pairClustering] at h1
    linarith
  refine ⟨hpos, hle, ?_⟩
  rw [witnessPlane4_mebRadius]
  linarith

/-- **Joint intended-domain witness (Planar 2-MinSumRadius)**: instantiates Lemma 1, Lemma 2,
Lemma 3, Algorithm 1, Theorem 1, and a concrete native `CostHoare.exists_executes` execution on
`nativeMinSumRadiusImpl 2` for the non-degenerate 4-point set `witnessPlane4`. -/
theorem witness_plane4_joint :
    (∃ C : Fin 2 → Finset (Point 2), IsOptimalClustering witnessPlane4 C ∧
      Pairwise fun i j ↦ Disjoint (meb (C i)) (meb (C j))) ∧
    (∃ C : Fin 2 → Finset (Point 2), IsOptimalClustering witnessPlane4 C ∧
      ∃ q ∈ ({w2Pt 0, w2Pt 3, w2Pt 3} : Finset (Point 2)), ∃ H : Hyperplane 2,
        H.OrthogonalToDiameter (mebCenter witnessPlane4 witnessPlane4_nonempty) q ∧
        H.Separates (C 0 : Set (Point 2)) (C 1 : Set (Point 2))) ∧
    (∃ f : ℕ → ℕ, Monotone f ∧
      ∃ sol c' traces,
        Executes (nativeMinSumRadiusExec 2) (twoMinSumRadiusClient witnessPlane4)
          (∅, ∅) sol c' traces ∧
        IsOptimalClustering witnessPlane4 sol ∧
        total (fun _ : Unit ↦ 1) traces ≤ f witnessPlane4.card) := by
  refine ⟨exists_optimalClustering_disjoint_meb witnessPlane4 (by norm_num), ?_, ?_⟩
  · exact exists_optimal_twoClustering_separated_plane
      (Finset.mem_image_of_mem w2Pt (Finset.mem_univ 0))
      (Finset.mem_image_of_mem w2Pt (Finset.mem_univ 3))
      (Finset.mem_image_of_mem w2Pt (Finset.mem_univ 3))
      witnessPlane4_defining
  · rcases thm_k2_expected 1 with ⟨f, hf_mono, _, hf_hoare⟩
    have hcharge : ChargeBoundedBy witnessPlane4 (fun _ _ ↦ 1)
        (1 * (witnessPlane4.card + 1)) (eppsteinExpectedCharge 1 witnessPlane4.card) 1 :=
      chargeBoundedBy_const witnessPlane4 (by omega) (le_eppsteinExpectedCharge 1 _) le_rfl
    have hCH := hf_hoare witnessPlane4 (fun _ _ ↦ 1) hcharge
    have hB : Bound (nativeMinSumRadiusImpl 2) (fun _ : Unit ↦ 1) (fun _ _ ↦ 1) :=
      fun _ _ _ ↦ le_rfl
    rcases hCH.exists_executes hB rfl (nativeMinSumRadiusImpl_rep_refl 2 (∅, ∅)) with
      ⟨sol, c', traces, hexec, ⟨_, _, hopt⟩, htot⟩
    exact ⟨f, hf_mono, sol, c', traces, hexec, hopt, htot⟩

end PlanarWitness

section ThreeClusterWitness

/-- `counterexampleP` has at least `9` points. -/
private theorem nine_le_counterexampleP_card : 9 ≤ counterexampleP.card := by
  have hsub : Finset.univ.image cePt ⊆ counterexampleP := by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨i, _, rfl⟩
    exact cePt_mem_counterexampleP i
  calc 9 = (Finset.univ.image cePt).card := by
        rw [Finset.card_image_of_injective _ cePt_injective]; simp
    _ ≤ counterexampleP.card := Finset.card_le_card hsub

/-- `counterexampleP` has strictly positive optimal 3-MinSumRadius cost strictly below `1`. -/
theorem counterexampleP_optimalCost_strict_bounds :
    0 < optimalCost counterexampleP 3 ∧
    optimalCost counterexampleP 3 ≤ 1517 / 1700 ∧
    optimalCost counterexampleP 3 < mebRadius counterexampleP := by
  have hcard : 9 ≤ counterexampleP.card := nine_le_counterexampleP_card
  have hpos : 0 < optimalCost counterexampleP 3 :=
    optimalCost_pos_of_card_gt (by norm_num) (by omega)
  have hle : optimalCost counterexampleP 3 ≤ 1517 / 1700 := counterexampleP_optimalCost_le
  refine ⟨hpos, hle, ?_⟩
  rw [mebRadius_counterexampleP]
  linarith

/-- **Joint intended-domain witness (Planar 3-MinSumRadius & Literal Disproofs)**:
instantiates Repaired Lemma 5, Repaired Algorithm 2, Theorem 3, native `CostHoare.exists_executes`
realization on `nativeMinSumRadiusImpl 2`, and both literal disproofs (`not_k3_separator_literal`
and `literalAlgK3_candidate_not_optimal`) on the 9-point instance `counterexampleP`. -/
theorem witness_counterexampleP_joint :
    (∃ C : Fin 3 → Finset (Point 2), IsOptimalClustering counterexampleP C ∧
      ∃ q ∈ ({ceP1, ceP2, ceP3} : Finset (Point 2)), ∃ H : Hyperplane 2,
        H.OrthogonalToDiameter (mebCenter counterexampleP counterexampleP_nonempty) q ∧
        ∃ i : Fin 3, H.Separates (C i : Set (Point 2))
          (((Finset.univ.erase i).biUnion C : Finset (Point 2)) : Set (Point 2))) ∧
    (¬ ∃ C : Fin 3 → Finset (Point 2), IsOptimalClustering counterexampleP C ∧
      ∃ q ∈ ({ceP1, ceP2, ceP3} : Finset (Point 2)), ∃ H : Hyperplane 2,
        H.OrthogonalToDiameter (mebCenter counterexampleP counterexampleP_nonempty) q ∧
        ∃ i : Fin 3, q ∈ C i ∧ H.Separates (C i : Set (Point 2))
          (((Finset.univ.erase i).biUnion C : Finset (Point 2)) : Set (Point 2))) ∧
    (∃ f : ℕ → ℕ, Monotone f ∧
      ∃ sol c' traces,
        Executes (nativeMinSumRadiusExec 2) (threeMinSumRadiusClient counterexampleP)
          (∅, ∅) sol c' traces ∧
        IsOptimalClustering counterexampleP sol ∧
        total (fun _ : Unit ↦ 1) traces ≤ f counterexampleP.card) := by
  refine ⟨exists_optimal_threeClustering_separated_plane
      (cePt_mem_counterexampleP 0) (cePt_mem_counterexampleP 1) (cePt_mem_counterexampleP 2)
      counterexampleP_defining, not_k3_separator_literal, ?_⟩
  rcases thm_k3_expected 1 with ⟨f, hf_mono, _, hf_hoare⟩
  have hcharge : ChargeBoundedBy counterexampleP (fun _ _ ↦ 1)
      (1 * (counterexampleP.card + 1)) (eppsteinExpectedCharge 1 counterexampleP.card) 1 :=
    chargeBoundedBy_const counterexampleP (by omega) (le_eppsteinExpectedCharge 1 _) le_rfl
  have hCH := hf_hoare counterexampleP (fun _ _ ↦ 1) hcharge
  have hB : Bound (nativeMinSumRadiusImpl 2) (fun _ : Unit ↦ 1) (fun _ _ ↦ 1) :=
    fun _ _ _ ↦ le_rfl
  rcases hCH.exists_executes hB rfl (nativeMinSumRadiusImpl_rep_refl 2 (∅, ∅)) with
    ⟨sol, c', traces, hexec, ⟨_, _, hopt⟩, htot⟩
  exact ⟨f, hf_mono, sol, c', traces, hexec, hopt, htot⟩

end ThreeClusterWitness

section ThreeDimWitness

/-- Five genuinely 3-dimensional (non-coplanar) points in `ℝ³`:
`(-5,0,0), (-4,0,0), (5,0,0), (4,1,0), (4,0,1)`. -/
noncomputable def w3Pt : Fin 5 → Point 3
  | 0 => !₂[-5, 0, 0]
  | 1 => !₂[-4, 0, 0]
  | 2 => !₂[5, 0, 0]
  | 3 => !₂[4, 1, 0]
  | 4 => !₂[4, 0, 1]

/-- `w3Pt` is injective. -/
theorem w3Pt_injective : Function.Injective w3Pt := by
  intro i j hij
  have h0 : w3Pt i 0 = w3Pt j 0 := congrArg (fun p : Point 3 ↦ p 0) hij
  have h1 : w3Pt i 1 = w3Pt j 1 := congrArg (fun p : Point 3 ↦ p 1) hij
  have h2 : w3Pt i 2 = w3Pt j 2 := congrArg (fun p : Point 3 ↦ p 2) hij
  fin_cases i <;> fin_cases j <;> simp [w3Pt] at h0 h1 h2 <;> try rfl
  all_goals linarith

/-- Concrete non-coplanar 5-point witness in `ℝ³`. -/
noncomputable def witness3D5 : Finset (Point 3) :=
  Finset.univ.image w3Pt

/-- `witness3D5` has cardinality `5`. -/
theorem witness3D5_card : witness3D5.card = 5 := by
  rw [witness3D5, Finset.card_image_of_injective _ w3Pt_injective]
  simp

/-- `witness3D5` is nonempty. -/
theorem witness3D5_nonempty : witness3D5.Nonempty :=
  ⟨w3Pt 0, Finset.mem_image_of_mem w3Pt (Finset.mem_univ 0)⟩

/-- `MEB(witness3D5)` is the closed ball of radius `5` centered at the origin in `ℝ³`. -/
theorem isMinEnclosingBall_witness3D5 :
    IsMinEnclosingBall (witness3D5 : Set (Point 3)) !₂[0, 0, 0] 5 := by
  rw [isMinEnclosingBall_finset_iff witness3D5_nonempty]
  refine ⟨by norm_num, ?_, ?_⟩
  · intro p hp
    simp only [Finset.mem_coe, witness3D5, Finset.mem_image, Finset.mem_univ, true_and] at hp
    rcases hp with ⟨i, rfl⟩
    rw [Metric.mem_closedBall]
    fin_cases i <;> simp only [w3Pt, dist_pt3_eq]
    · rw [show ((-5 : ℝ) - 0) ^ 2 + (0 - 0) ^ 2 + (0 - 0) ^ 2 = 5 ^ 2 by ring,
        Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 5)]
    · rw [show ((-4 : ℝ) - 0) ^ 2 + (0 - 0) ^ 2 + (0 - 0) ^ 2 = 4 ^ 2 by ring,
        Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 4)]
      norm_num
    · rw [show ((5 : ℝ) - 0) ^ 2 + (0 - 0) ^ 2 + (0 - 0) ^ 2 = 5 ^ 2 by ring,
        Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 5)]
    · refine Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
    · refine Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
  · have h0 : w3Pt 0 ∈ (witness3D5 : Set (Point 3)) ∩ Metric.sphere !₂[0, 0, 0] 5 := by
      refine ⟨Finset.mem_coe.mpr (Finset.mem_image_of_mem w3Pt (Finset.mem_univ 0)), ?_⟩
      rw [Metric.mem_sphere, w3Pt, dist_pt3_eq,
        show ((-5 : ℝ) - 0) ^ 2 + (0 - 0) ^ 2 + (0 - 0) ^ 2 = 5 ^ 2 by ring,
        Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 5)]
    have h2 : w3Pt 2 ∈ (witness3D5 : Set (Point 3)) ∩ Metric.sphere !₂[0, 0, 0] 5 := by
      refine ⟨Finset.mem_coe.mpr (Finset.mem_image_of_mem w3Pt (Finset.mem_univ 2)), ?_⟩
      rw [Metric.mem_sphere, w3Pt, dist_pt3_eq,
        show ((5 : ℝ) - 0) ^ 2 + (0 - 0) ^ 2 + (0 - 0) ^ 2 = 5 ^ 2 by ring,
        Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 5)]
    have hmid : (!₂[0, 0, 0] : Point 3) = (1 / 2 : ℝ) • w3Pt 0 + (1 / 2 : ℝ) • w3Pt 2 := by
      ext k; fin_cases k <;> simp [w3Pt]
    have hmem := convex_convexHull ℝ _ (subset_convexHull ℝ _ h0) (subset_convexHull ℝ _ h2)
      (a := (1 / 2 : ℝ)) (b := (1 / 2 : ℝ)) (by norm_num) (by norm_num) (by norm_num)
    rwa [← hmid] at hmem

/-- `mebRadius witness3D5 = 5`. -/
theorem witness3D5_mebRadius : mebRadius witness3D5 = 5 :=
  (eq_mebRadius_of_isMinEnclosingBall witness3D5_nonempty isMinEnclosingBall_witness3D5).symm

/-- `{w3Pt 0, w3Pt 2}` defines `MEB(witness3D5)`. -/
theorem witness3D5_defining : DefinesMEB ({w3Pt 0, w3Pt 2} : Finset (Point 3)) witness3D5 := by
  have hQne : ({w3Pt 0, w3Pt 2} : Finset (Point 3)).Nonempty := ⟨w3Pt 0, by simp⟩
  have hQ : IsMinEnclosingBall (({w3Pt 0, w3Pt 2} : Finset (Point 3)) : Set (Point 3))
      !₂[0, 0, 0] 5 := by
    rw [isMinEnclosingBall_finset_iff hQne]
    refine ⟨by norm_num, ?_, ?_⟩
    · intro p hp
      simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] at hp
      rw [Metric.mem_closedBall]
      rcases hp with rfl | rfl <;> simp only [w3Pt, dist_pt3_eq]
      · rw [show ((-5 : ℝ) - 0) ^ 2 + (0 - 0) ^ 2 + (0 - 0) ^ 2 = 5 ^ 2 by ring,
          Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 5)]
      · rw [show ((5 : ℝ) - 0) ^ 2 + (0 - 0) ^ 2 + (0 - 0) ^ 2 = 5 ^ 2 by ring,
          Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 5)]
    · have h0 : w3Pt 0 ∈ (({w3Pt 0, w3Pt 2} : Finset (Point 3)) : Set (Point 3)) ∩
          Metric.sphere !₂[0, 0, 0] 5 := by
        refine ⟨by simp, ?_⟩
        rw [Metric.mem_sphere, w3Pt, dist_pt3_eq,
          show ((-5 : ℝ) - 0) ^ 2 + (0 - 0) ^ 2 + (0 - 0) ^ 2 = 5 ^ 2 by ring,
          Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 5)]
      have h2 : w3Pt 2 ∈ (({w3Pt 0, w3Pt 2} : Finset (Point 3)) : Set (Point 3)) ∩
          Metric.sphere !₂[0, 0, 0] 5 := by
        refine ⟨by simp, ?_⟩
        rw [Metric.mem_sphere, w3Pt, dist_pt3_eq,
          show ((5 : ℝ) - 0) ^ 2 + (0 - 0) ^ 2 + (0 - 0) ^ 2 = 5 ^ 2 by ring,
          Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 5)]
      have hmid : (!₂[0, 0, 0] : Point 3) = (1 / 2 : ℝ) • w3Pt 0 + (1 / 2 : ℝ) • w3Pt 2 := by
        ext k; fin_cases k <;> simp [w3Pt]
      have hmem := convex_convexHull ℝ _ (subset_convexHull ℝ _ h0) (subset_convexHull ℝ _ h2)
        (a := (1 / 2 : ℝ)) (b := (1 / 2 : ℝ)) (by norm_num) (by norm_num) (by norm_num)
      rwa [← hmid] at hmem
  refine definesMEB_iff.mpr ⟨?_, ?_⟩
  · intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact Finset.mem_image_of_mem w3Pt (Finset.mem_univ 0)
    · exact Finset.mem_image_of_mem w3Pt (Finset.mem_univ 2)
  · rw [meb_of_nonempty hQne, meb_of_nonempty witness3D5_nonempty,
      ← eq_mebCenter_of_isMinEnclosingBall hQne hQ,
      ← eq_mebRadius_of_isMinEnclosingBall hQne hQ,
      ← eq_mebCenter_of_isMinEnclosingBall witness3D5_nonempty isMinEnclosingBall_witness3D5,
      ← eq_mebRadius_of_isMinEnclosingBall witness3D5_nonempty isMinEnclosingBall_witness3D5]

/-- `witness3D5` is strictly non-degenerate: `0 < optimalCost witness3D5 2 ≤ 3 / 2 < 5`. -/
theorem witness3D5_optimalCost_bounds :
    0 < optimalCost witness3D5 2 ∧
    optimalCost witness3D5 2 ≤ 3 / 2 ∧
    optimalCost witness3D5 2 < mebRadius witness3D5 := by
  have hpos : 0 < optimalCost witness3D5 2 :=
    optimalCost_pos_of_card_gt (by norm_num) (by rw [witness3D5_card]; norm_num)
  have hcl : IsClustering witness3D5
      (pairClustering {w3Pt 0, w3Pt 1} {w3Pt 2, w3Pt 3, w3Pt 4}) := by
    refine isClustering_pairClustering_iff.mpr ⟨?_, ?_⟩
    · ext x
      simp only [witness3D5, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
        Finset.mem_image, Finset.mem_univ, true_and]
      constructor
      · rintro ((rfl | rfl) | (rfl | rfl | rfl))
        · exact ⟨0, rfl⟩
        · exact ⟨1, rfl⟩
        · exact ⟨2, rfl⟩
        · exact ⟨3, rfl⟩
        · exact ⟨4, rfl⟩
      · rintro ⟨i, rfl⟩
        fin_cases i <;> simp
    · rw [Finset.disjoint_left]
      intro x hx1 hx2
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx1 hx2
      rcases hx1 with rfl | rfl <;> rcases hx2 with h | h | h
      all_goals exact absurd (w3Pt_injective h) (by decide)
  have hr1 : mebRadius ({w3Pt 0, w3Pt 1} : Finset (Point 3)) ≤ 1 / 2 := by
    refine mebRadius_le_of_subset_closedBall (c := !₂[-9 / 2, 0, 0]) (by norm_num) ?_
    intro p hp
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hp
    rw [Metric.mem_closedBall]
    rcases hp with rfl | rfl <;> simp only [w3Pt, dist_pt3_eq]
    · rw [show ((-5 : ℝ) - (-9 / 2)) ^ 2 + (0 - 0) ^ 2 + (0 - 0) ^ 2 = (1 / 2) ^ 2 by ring,
        Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    · rw [show ((-4 : ℝ) - (-9 / 2)) ^ 2 + (0 - 0) ^ 2 + (0 - 0) ^ 2 = (1 / 2) ^ 2 by ring,
        Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  have hr2 : mebRadius ({w3Pt 2, w3Pt 3, w3Pt 4} : Finset (Point 3)) ≤ 1 := by
    refine mebRadius_le_of_subset_closedBall (c := !₂[4, 0, 0]) (by norm_num) ?_
    intro p hp
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hp
    rw [Metric.mem_closedBall]
    rcases hp with rfl | rfl | rfl <;> simp only [w3Pt, dist_pt3_eq]
    · rw [show ((5 : ℝ) - 4) ^ 2 + (0 - 0) ^ 2 + (0 - 0) ^ 2 = 1 ^ 2 by ring,
        Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1)]
    · rw [show ((4 : ℝ) - 4) ^ 2 + (1 - 0) ^ 2 + (0 - 0) ^ 2 = 1 ^ 2 by ring,
        Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1)]
    · rw [show ((4 : ℝ) - 4) ^ 2 + (0 - 0) ^ 2 + (1 - 0) ^ 2 = 1 ^ 2 by ring,
        Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1)]
  have hle : optimalCost witness3D5 2 ≤ 3 / 2 := by
    have h1 := optimalCost_le_clusteringCost hcl
    rw [clusteringCost_pairClustering] at h1
    linarith
  refine ⟨hpos, hle, ?_⟩
  rw [witness3D5_mebRadius]
  linarith

/-- **Joint intended-domain witness (`ℝ³` 2-MinSumRadius)**: instantiates Lemma 4, Algorithm 1 in
`ℝ³`, Theorem 2 (`d = 3`, `ε = 1 / 4`, `C = 1`), and native `CostHoare.exists_executes` execution
on `nativeMinSumRadiusImpl 3` for the non-coplanar 5-point set `witness3D5`. -/
theorem witness_3D5_joint :
    (∃ C : Fin 2 → Finset (Point 3), IsOptimalClustering witness3D5 C ∧
      ∃ q ∈ ({w3Pt 0, w3Pt 2} : Finset (Point 3)), ∃ H : Hyperplane 3,
        H.OrthogonalToDiameter (mebCenter witness3D5 witness3D5_nonempty) q ∧
        H.Separates (C 0 : Set (Point 3)) (C 1 : Set (Point 3))) ∧
    (∃ f : ℕ → ℕ, Monotone f ∧
      ∃ sol c' traces,
        Executes (nativeMinSumRadiusExec 3) (twoMinSumRadiusClient witness3D5)
          (∅, ∅) sol c' traces ∧
        IsOptimalClustering witness3D5 sol ∧
        total (fun _ : Unit ↦ 1) traces ≤ f witness3D5.card) := by
  refine ⟨?_, ?_⟩
  · exact exists_optimal_twoClustering_separated_Rd witness3D5_nonempty witness3D5_defining
  · rcases thm_k2_Rd 3 (1 / 4) (by norm_num) 1 with ⟨f, hf_mono, _, hf_hoare⟩
    have hcharge : ChargeBoundedBy witness3D5 (fun _ _ ↦ 1)
        (1 * (witness3D5.card + 1)) (agarwalMatousekCharge 3 (1 / 4) 1 witness3D5.card) 1 :=
      chargeBoundedBy_const witness3D5 (by omega)
        (le_agarwalMatousekCharge 3 (by norm_num) 1 _) le_rfl
    have hCH := hf_hoare witness3D5 (fun _ _ ↦ 1) hcharge
    have hB : Bound (nativeMinSumRadiusImpl 3) (fun _ : Unit ↦ 1) (fun _ _ ↦ 1) :=
      fun _ _ _ ↦ le_rfl
    rcases hCH.exists_executes hB rfl (nativeMinSumRadiusImpl_rep_refl 3 (∅, ∅)) with
      ⟨sol, c', traces, hexec, ⟨_, _, hopt⟩, htot⟩
    exact ⟨f, hf_mono, sol, c', traces, hexec, hopt, htot⟩

end ThreeDimWitness

end Papers.arxiv_2312_08803
