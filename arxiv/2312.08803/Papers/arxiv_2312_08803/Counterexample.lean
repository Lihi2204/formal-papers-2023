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

public import Papers.arxiv_2312_08803.ThreeClustering
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Counterexample to the Literal Statement of Lemma 5

This module constructs an explicit 9-point rational point set `counterexampleP ⊂ ℝ²` with unique
boundary defining triple `{ceP1, ceP2, ceP3}` of `MED(counterexampleP) = closedBall 0 1`
satisfying all hypotheses of Lemma 5 (`main.tex` L425–431), and
proves under standard Lean axioms (`not_k3_separator_literal`) that NO optimal 3-MinSumRadius
clustering `C` of `counterexampleP` admits a point `q ∈ {ceP1, ceP2, ceP3}` and a line `H`
orthogonal to `d(q)` separating **the cluster containing `q`** from the other two clusters.

## Main definitions

* `cePt`, `ceP1`, `ceP2`, `ceP3`, `counterexampleP`: the 9-point rational planar instance.
* `ceUpperClustering`: explicit 3-clustering of `counterexampleP` with cost at most `1517 / 1700`.

## Main results

* `counterexampleP_meb_eq_unitDisk`, `counterexampleP_defining`: `MED(counterexampleP)` is the
  unit disk centered at the origin, uniquely defined by `{ceP1, ceP2, ceP3}`.
* `counterexampleP_optimalCost_le`: `optimalCost counterexampleP 3 ≤ 1517 / 1700`.
* `counterexampleP_cut_cost_gt`: any 3-clustering of `counterexampleP` where a line orthogonal to
  `d(q)` (`q ∈ {ceP1, ceP2, ceP3}`) separates the cluster containing `q` from the other two has
  strictly larger cost (`> 1517 / 1700`).
* `not_k3_separator_literal`: formal disproof of the literal statement of Lemma 5
  (`main.tex:429–430`), motivating the repaired statement formalized in
  `exists_optimal_threeClustering_separated_plane`.
-/

public section

namespace Papers.arxiv_2312_08803

open scoped RealInnerProductSpace

section CounterexampleData

/-- Exact integer coordinates (scaled by `3400 = lcm(17, 200)`) of the 9-point planar
counterexample `counterexampleP`. -/
private def ceCoordInt : Fin 9 → ℤ × ℤ
  | 0 => (3000, 1600)     -- (15/17, 8/17)
  | 1 => (-3000, 1600)    -- (-15/17, 8/17)
  | 2 => (0, -3400)       -- (0, -1)
  | 3 => (0, 3230)        -- (0, 19/20)
  | 4 => (-2400, -200)    -- (-12/17, -1/17)
  | 5 => (2400, -200)     -- (12/17, -1/17)
  | 6 => (0, -1400)       -- (0, -7/17)
  | 7 => (0, -3332)       -- (0, -49/50)
  | 8 => (544, -3349)     -- (4/25, -197/200)

/-- The `i`-th point of the 9-point planar counterexample in `ℝ²`. -/
noncomputable def cePt (i : Fin 9) : Point 2 :=
  !₂[((ceCoordInt i).1 : ℝ) / 3400, ((ceCoordInt i).2 : ℝ) / 3400]

/-- First defining boundary point `(15 / 17, 8 / 17)` of `counterexampleP`. -/
noncomputable abbrev ceP1 : Point 2 := cePt 0

/-- Second defining boundary point `(-15 / 17, 8 / 17)` of `counterexampleP`. -/
noncomputable abbrev ceP2 : Point 2 := cePt 1

/-- Third defining boundary point `(0, -1)` of `counterexampleP`. -/
noncomputable abbrev ceP3 : Point 2 := cePt 2

/-- The 9-point rational counterexample set `counterexampleP ⊂ ℝ²`. -/
noncomputable def counterexampleP : Finset (Point 2) :=
  Finset.univ.image cePt

/-- `counterexampleP` is nonempty (`ceP1 ∈ counterexampleP`). -/
theorem counterexampleP_nonempty : counterexampleP.Nonempty :=
  ⟨ceP1, Finset.mem_image_of_mem cePt (Finset.mem_univ 0)⟩

/-- Every `cePt i` belongs to `counterexampleP`. -/
theorem cePt_mem_counterexampleP (i : Fin 9) : cePt i ∈ counterexampleP :=
  Finset.mem_image_of_mem cePt (Finset.mem_univ i)

private theorem cePt_zero_coord (i : Fin 9) : cePt i 0 = ((ceCoordInt i).1 : ℝ) / 3400 := by
  simp [cePt]

private theorem cePt_one_coord (i : Fin 9) : cePt i 1 = ((ceCoordInt i).2 : ℝ) / 3400 := by
  simp [cePt]

/-- Scaled integer dot product `3400^2 * ⟪cePt i, cePt j⟫`. -/
private def ceDotInt (i j : Fin 9) : ℤ :=
  (ceCoordInt i).1 * (ceCoordInt j).1 + (ceCoordInt i).2 * (ceCoordInt j).2

/-- Scaled integer squared Euclidean distance `3400^2 * dist (cePt i) (cePt j)^2`. -/
private def ceDistSqInt (i j : Fin 9) : ℤ :=
  ((ceCoordInt i).1 - (ceCoordInt j).1) ^ 2 + ((ceCoordInt i).2 - (ceCoordInt j).2) ^ 2

private theorem inner_cePt_eq (i j : Fin 9) :
    ⟪cePt i, cePt j⟫ = (ceDotInt i j : ℝ) / 3400 ^ 2 := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]
  simp only [RCLike.inner_apply, conj_trivial, cePt_zero_coord, cePt_one_coord, ceDotInt]
  push_cast
  ring

private theorem dist_sq_cePt_eq (i j : Fin 9) :
    dist (cePt i) (cePt j) ^ 2 = (ceDistSqInt i j : ℝ) / 3400 ^ 2 := by
  rw [dist_eq_norm, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  simp only [PiLp.sub_apply, Real.norm_eq_abs, sq_abs, cePt_zero_coord, cePt_one_coord, ceDistSqInt]
  push_cast
  ring

private theorem norm_sq_cePt_eq (i : Fin 9) :
    ‖cePt i‖ ^ 2 = (ceDotInt i i : ℝ) / 3400 ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_cePt_eq]

private theorem ceCoordInt_injective : Function.Injective ceCoordInt := by
  decide

/-- The 9 counterexample points are pairwise distinct. -/
theorem cePt_injective : Function.Injective cePt := by
  intro i j h
  have h0 : ((ceCoordInt i).1 : ℝ) / 3400 = ((ceCoordInt j).1 : ℝ) / 3400 := by
    simpa [cePt_zero_coord] using congrArg (fun x : Point 2 ↦ x 0) h
  have h1 : ((ceCoordInt i).2 : ℝ) / 3400 = ((ceCoordInt j).2 : ℝ) / 3400 := by
    simpa [cePt_one_coord] using congrArg (fun x : Point 2 ↦ x 1) h
  have h0' : (ceCoordInt i).1 = (ceCoordInt j).1 := by
    have : ((ceCoordInt i).1 : ℝ) = ((ceCoordInt j).1 : ℝ) := by linarith
    exact_mod_cast this
  have h1' : (ceCoordInt i).2 = (ceCoordInt j).2 := by
    have : ((ceCoordInt i).2 : ℝ) = ((ceCoordInt j).2 : ℝ) := by linarith
    exact_mod_cast this
  exact ceCoordInt_injective (Prod.ext h0' h1')

private theorem ceDotInt_diag_le : ∀ i : Fin 9, ceDotInt i i ≤ 3400 ^ 2 := by
  decide

private theorem cePt_mem_unitBall (i : Fin 9) : cePt i ∈ Metric.closedBall (0 : Point 2) 1 := by
  rw [Metric.mem_closedBall, dist_zero_right]
  have hsq : ‖cePt i‖ ^ 2 ≤ 1 := by
    rw [norm_sq_cePt_eq]
    have hle : (ceDotInt i i : ℝ) ≤ 3400 ^ 2 := by exact_mod_cast ceDotInt_diag_le i
    linarith
  nlinarith [norm_nonneg (cePt i)]

private theorem cePt_on_unitSphere_012 (i : Fin 9) (hi : i = 0 ∨ i = 1 ∨ i = 2) :
    cePt i ∈ Metric.sphere (0 : Point 2) 1 := by
  rw [Metric.mem_sphere, dist_zero_right]
  have hsq : ‖cePt i‖ ^ 2 = 1 := by
    rw [norm_sq_cePt_eq]
    rcases hi with rfl | rfl | rfl <;> norm_num [ceDotInt, ceCoordInt]
  nlinarith [norm_nonneg (cePt i)]

private theorem zero_mem_convexHull_ceTriple :
    (0 : Point 2) ∈ convexHull ℝ ({ceP1, ceP2, ceP3} : Set (Point 2)) := by
  have hcomb : (17 / 50 : ℝ) • ceP1 + (17 / 50 : ℝ) • ceP2 + (8 / 25 : ℝ) • ceP3 = 0 := by
    ext k
    fin_cases k <;> simp [ceP1, ceP2, ceP3, cePt, ceCoordInt] <;> norm_num
  have h1 : ceP1 ∈ convexHull ℝ ({ceP1, ceP2, ceP3} : Set (Point 2)) :=
    subset_convexHull ℝ _ (by simp)
  have h2 : ceP2 ∈ convexHull ℝ ({ceP1, ceP2, ceP3} : Set (Point 2)) :=
    subset_convexHull ℝ _ (by simp)
  have h3 : ceP3 ∈ convexHull ℝ ({ceP1, ceP2, ceP3} : Set (Point 2)) :=
    subset_convexHull ℝ _ (by simp)
  have hconv := convex_convexHull ℝ ({ceP1, ceP2, ceP3} : Set (Point 2))
  have h12 : (1 / 2 : ℝ) • ceP1 + (1 / 2 : ℝ) • ceP2 ∈
      convexHull ℝ ({ceP1, ceP2, ceP3} : Set (Point 2)) :=
    hconv h1 h2 (by norm_num) (by norm_num) (by norm_num)
  have h123 : (34 / 50 : ℝ) • ((1 / 2 : ℝ) • ceP1 + (1 / 2 : ℝ) • ceP2) +
      (16 / 50 : ℝ) • ceP3 ∈ convexHull ℝ ({ceP1, ceP2, ceP3} : Set (Point 2)) :=
    hconv h12 h3 (by norm_num) (by norm_num) (by norm_num)
  have heq : (34 / 50 : ℝ) • ((1 / 2 : ℝ) • ceP1 + (1 / 2 : ℝ) • ceP2) + (16 / 50 : ℝ) • ceP3 =
      0 := by
    rw [smul_add, smul_smul, smul_smul]
    norm_num
    exact hcomb
  rwa [heq] at h123

/-- `Metric.closedBall 0 1` is the minimum enclosing disk of `counterexampleP`. -/
theorem isMinEnclosingBall_counterexampleP :
    IsMinEnclosingBall (counterexampleP : Set (Point 2)) (0 : Point 2) 1 := by
  rw [isMinEnclosingBall_finset_iff counterexampleP_nonempty]
  refine ⟨by norm_num, ?_, ?_⟩
  · intro x hx
    rw [Finset.mem_coe, counterexampleP, Finset.mem_image] at hx
    rcases hx with ⟨i, _, rfl⟩
    exact cePt_mem_unitBall i
  · refine convexHull_mono ?_ zero_mem_convexHull_ceTriple
    intro x hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl | rfl
    · exact ⟨cePt_mem_counterexampleP 0, cePt_on_unitSphere_012 0 (Or.inl rfl)⟩
    · exact ⟨cePt_mem_counterexampleP 1, cePt_on_unitSphere_012 1 (Or.inr (Or.inl rfl))⟩
    · exact ⟨cePt_mem_counterexampleP 2, cePt_on_unitSphere_012 2 (Or.inr (Or.inr rfl))⟩

/-- The center of `MED(counterexampleP)` is the origin `0`. -/
theorem mebCenter_counterexampleP :
    mebCenter counterexampleP counterexampleP_nonempty = 0 :=
  (eq_mebCenter_of_isMinEnclosingBall counterexampleP_nonempty
    isMinEnclosingBall_counterexampleP).symm

/-- The radius of `MED(counterexampleP)` is `1`. -/
theorem mebRadius_counterexampleP : mebRadius counterexampleP = 1 :=
  (eq_mebRadius_of_isMinEnclosingBall counterexampleP_nonempty
    isMinEnclosingBall_counterexampleP).symm

/-- `MED(counterexampleP)` is the closed unit disk centered at `0`. -/
theorem counterexampleP_meb_eq_unitDisk :
    med counterexampleP = Metric.closedBall (0 : Point 2) 1 := by
  change meb counterexampleP = Metric.closedBall (0 : Point 2) 1
  rw [meb_of_nonempty counterexampleP_nonempty, mebCenter_counterexampleP,
    mebRadius_counterexampleP]

/-- `{ceP1, ceP2, ceP3}` defines `MED(counterexampleP)`. -/
theorem counterexampleP_defining :
    med ({ceP1, ceP2, ceP3} : Finset (Point 2)) = med counterexampleP := by
  have hne : ({ceP1, ceP2, ceP3} : Finset (Point 2)).Nonempty := ⟨ceP1, by simp⟩
  have hB : IsMinEnclosingBall (({ceP1, ceP2, ceP3} : Finset (Point 2)) : Set (Point 2))
      (0 : Point 2) 1 := by
    rw [isMinEnclosingBall_finset_iff hne]
    refine ⟨by norm_num, ?_, ?_⟩
    · intro x hx
      simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] at hx
      rcases hx with rfl | rfl | rfl
      · exact cePt_mem_unitBall 0
      · exact cePt_mem_unitBall 1
      · exact cePt_mem_unitBall 2
    · refine convexHull_mono ?_ zero_mem_convexHull_ceTriple
      intro x hx
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
      rcases hx with rfl | rfl | rfl
      · exact ⟨by simp, cePt_on_unitSphere_012 0 (Or.inl rfl)⟩
      · exact ⟨by simp, cePt_on_unitSphere_012 1 (Or.inr (Or.inl rfl))⟩
      · exact ⟨by simp, cePt_on_unitSphere_012 2 (Or.inr (Or.inr rfl))⟩
  rw [counterexampleP_meb_eq_unitDisk]
  change meb ({ceP1, ceP2, ceP3} : Finset (Point 2)) = Metric.closedBall (0 : Point 2) 1
  rw [meb_of_nonempty hne,
    ← eq_mebCenter_of_isMinEnclosingBall hne hB,
    ← eq_mebRadius_of_isMinEnclosingBall hne hB]

/-! ### Explicit Upper-Bound 3-Clustering of Cost `≤ 1517 / 1700` -/

/-- The 6-point cluster `{p1, p2, a0, a1, a2, a3}` of `counterexampleP`. -/
noncomputable def ceCluster0 : Finset (Point 2) :=
  ({0, 1, 3, 4, 5, 6} : Finset (Fin 9)).image cePt

/-- The 2-point cluster `{p3, q2}` of `counterexampleP`. -/
noncomputable def ceCluster1 : Finset (Point 2) :=
  ({2, 7} : Finset (Fin 9)).image cePt

/-- The 1-point cluster `{s3}` of `counterexampleP`. -/
noncomputable def ceCluster2 : Finset (Point 2) :=
  ({8} : Finset (Fin 9)).image cePt

/-- Explicit 3-clustering of `counterexampleP` with cost at most `1517 / 1700`. -/
noncomputable def ceUpperClustering : Fin 3 → Finset (Point 2) :=
  tripleClustering ceCluster0 ceCluster1 ceCluster2

/-- `ceUpperClustering` is a valid 3-clustering of `counterexampleP`. -/
theorem isClustering_ceUpperClustering : IsClustering counterexampleP ceUpperClustering := by
  rw [ceUpperClustering, isClustering_tripleClustering_iff]
  have hun : ({0, 1, 3, 4, 5, 6} : Finset (Fin 9)) ∪ {2, 7} ∪ {8} = Finset.univ := by decide
  have hd01 : Disjoint ({0, 1, 3, 4, 5, 6} : Finset (Fin 9)) {2, 7} := by decide
  have hd02 : Disjoint ({0, 1, 3, 4, 5, 6} : Finset (Fin 9)) {8} := by decide
  have hd12 : Disjoint ({2, 7} : Finset (Fin 9)) {8} := by decide
  have hdisj : ∀ {s t : Finset (Fin 9)}, Disjoint s t → Disjoint (s.image cePt) (t.image cePt) := by
    intro s t hst
    rw [Finset.disjoint_left]
    intro x hxs hxt
    rcases Finset.mem_image.mp hxs with ⟨i, hi, rfl⟩
    rcases Finset.mem_image.mp hxt with ⟨j, hj, hji⟩
    exact Finset.disjoint_left.mp hst hi (cePt_injective hji ▸ hj)
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [ceCluster0, ceCluster1, ceCluster2, counterexampleP, ← Finset.image_union, hun]
  · exact hdisj hd01
  · exact hdisj hd02
  · exact hdisj hd12

/-- `ceUpperClustering` has cost at most `1517 / 1700`. -/
theorem clusteringCost_ceUpperClustering_le :
    clusteringCost ceUpperClustering ≤ 1517 / 1700 := by
  rw [ceUpperClustering, clusteringCost_tripleClustering]
  have hr0 : mebRadius ceCluster0 ≤ 15 / 17 := by
    refine mebRadius_le_of_subset_closedBall (c := !₂[(0 : ℝ), 8 / 17]) (by norm_num) ?_
    intro x hx
    rw [Finset.mem_coe, ceCluster0, Finset.mem_image] at hx
    rcases hx with ⟨i, hi, rfl⟩
    rw [Metric.mem_closedBall, dist_eq_norm]
    have hsq : ‖cePt i - !₂[(0 : ℝ), 8 / 17]‖ ^ 2 ≤ (15 / 17 : ℝ) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp only [PiLp.sub_apply, Real.norm_eq_abs, sq_abs, cePt_zero_coord, cePt_one_coord,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      fin_cases i <;> simp at hi <;> norm_num [ceCoordInt]
    nlinarith [norm_nonneg (cePt i - !₂[(0 : ℝ), 8 / 17])]
  have hr1 : mebRadius ceCluster1 ≤ 1 / 100 := by
    refine mebRadius_le_of_subset_closedBall (c := !₂[(0 : ℝ), -99 / 100]) (by norm_num) ?_
    intro x hx
    rw [Finset.mem_coe, ceCluster1, Finset.mem_image] at hx
    rcases hx with ⟨i, hi, rfl⟩
    rw [Metric.mem_closedBall, dist_eq_norm]
    have hsq : ‖cePt i - !₂[(0 : ℝ), -99 / 100]‖ ^ 2 ≤ (1 / 100 : ℝ) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp only [PiLp.sub_apply, Real.norm_eq_abs, sq_abs, cePt_zero_coord, cePt_one_coord,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      fin_cases i <;> simp at hi <;> norm_num [ceCoordInt]
    nlinarith [norm_nonneg (cePt i - !₂[(0 : ℝ), -99 / 100])]
  have hr2 : mebRadius ceCluster2 = 0 := by
    have hsing : ceCluster2 = {cePt 8} := by simp [ceCluster2]
    rw [hsing, mebRadius_singleton]
  linarith

/-- The optimal 3-MinSumRadius cost of `counterexampleP` is at most `1517 / 1700`. -/
theorem counterexampleP_optimalCost_le : optimalCost counterexampleP 3 ≤ 1517 / 1700 :=
  (optimalCost_le_clusteringCost isClustering_ceUpperClustering).trans
    clusteringCost_ceUpperClustering_le

/-! ### Certified Lower Bounds for All Cuts Separating the Cluster Containing `q` -/

/-- Row `i` of pairwise radius lower bounds in thousandths (`pairLB i j / 1000 ≤ dist / 2`). -/
private def pairRow (i : Fin 9) : List ℕ :=
  match i.1 with
  | 0 => [0, 882, 857, 502, 837, 279, 623, 848, 812]
  | 1 => [882, 0, 857, 502, 279, 837, 623, 848, 895]
  | 2 => [857, 857, 0, 975, 588, 588, 294, 10, 80]
  | 3 => [502, 502, 975, 0, 615, 615, 680, 965, 970]
  | 4 => [837, 279, 588, 615, 0, 705, 394, 580, 633]
  | 5 => [279, 837, 588, 615, 705, 0, 394, 580, 537]
  | 6 => [623, 623, 294, 680, 394, 394, 0, 284, 297]
  | 7 => [848, 848, 10, 965, 580, 580, 284, 0, 80]
  | _ => [812, 895, 80, 970, 633, 537, 297, 80, 0]

/-- Pairwise radius lower bounds in thousandths (`pairLB i j / 1000 ≤ dist / 2`). -/
private def pairLB (i j : Fin 9) : ℕ :=
  (pairRow i).getD j.1 0

private theorem pairLB_sound_int :
    ∀ p : Fin 9 × Fin 9,
      4 * (pairLB p.1 p.2 : ℤ) ^ 2 * 3400 ^ 2 ≤ 1000 ^ 2 * ceDistSqInt p.1 p.2 := by
  decide

private theorem pairLB_le_mebRadius {S : Finset (Point 2)} {i j : Fin 9}
    (hi : cePt i ∈ S) (hj : cePt j ∈ S) :
    (pairLB i j : ℝ) / 1000 ≤ mebRadius S := by
  have h1 : dist (cePt i) (cePt j) ≤ 2 * mebRadius S := dist_le_two_mul_mebRadius hi hj
  have h2 : 4 * ((pairLB i j : ℝ) / 1000) ^ 2 ≤ dist (cePt i) (cePt j) ^ 2 := by
    rw [dist_sq_cePt_eq]
    have hint : (4 : ℝ) * (pairLB i j : ℝ) ^ 2 * 3400 ^ 2 ≤
        1000 ^ 2 * (ceDistSqInt i j : ℝ) := by
      exact_mod_cast pairLB_sound_int (i, j)
    linarith
  have h3 : dist (cePt i) (cePt j) ^ 2 ≤ 4 * mebRadius S ^ 2 := by
    nlinarith [dist_nonneg (x := cePt i) (y := cePt j), mebRadius_nonneg S]
  have hnn : 0 ≤ (pairLB i j : ℝ) / 1000 := by positivity
  nlinarith [mebRadius_nonneg S]

/-- Acute-triangle lower bound: any cluster containing `cePt 0, cePt 4, cePt 2` has MEB radius
at least `903 / 1000` (its circumradius is `√(125 / 153) ≈ 0.90388`). -/
private theorem tri042_le_mebRadius {S : Finset (Point 2)}
    (h0 : cePt 0 ∈ S) (h4 : cePt 4 ∈ S) (h2 : cePt 2 ∈ S) :
    (903 : ℝ) / 1000 ≤ mebRadius S := by
  have hS : S.Nonempty := ⟨cePt 0, h0⟩
  set c := mebCenter S hS
  set R := mebRadius S
  have hd0 : ‖cePt 0 - c‖ ^ 2 ≤ R ^ 2 := by
    have h := dist_le_mebRadius hS h0
    rw [dist_eq_norm] at h
    exact sq_le_sq' (by linarith [norm_nonneg (cePt 0 - c)]) h
  have hd4 : ‖cePt 4 - c‖ ^ 2 ≤ R ^ 2 := by
    have h := dist_le_mebRadius hS h4
    rw [dist_eq_norm] at h
    exact sq_le_sq' (by linarith [norm_nonneg (cePt 4 - c)]) h
  have hd2 : ‖cePt 2 - c‖ ^ 2 ≤ R ^ 2 := by
    have h := dist_le_mebRadius hS h2
    rw [dist_eq_norm] at h
    exact sq_le_sq' (by linarith [norm_nonneg (cePt 2 - c)]) h
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two] at hd0 hd4 hd2
  simp only [PiLp.sub_apply, Real.norm_eq_abs, sq_abs, cePt_zero_coord, cePt_one_coord,
    ceCoordInt] at hd0 hd4 hd2
  norm_num at hd0 hd4 hd2
  set x : ℝ := c 0
  set y : ℝ := c 1
  have hweighted : (35 / 81 : ℝ) * (((15 / 17 : ℝ) - x) ^ 2 + ((8 / 17 : ℝ) - y) ^ 2) +
      (85 / 324 : ℝ) * (((-12 / 17 : ℝ) - x) ^ 2 + ((-1 / 17 : ℝ) - y) ^ 2) +
      (11 / 36 : ℝ) * (((0 : ℝ) - x) ^ 2 + ((-1 : ℝ) - y) ^ 2) =
      (x - 10 / 51) ^ 2 + (y + 2 / 17) ^ 2 + 125 / 153 := by ring
  have hRsq : (903 / 1000 : ℝ) ^ 2 ≤ R ^ 2 := by
    nlinarith [sq_nonneg (x - 10 / 51), sq_nonneg (y + 2 / 17)]
  nlinarith [mebRadius_nonneg S]

/-- Decidable lower bound (in thousandths) on `mebRadius` of any set containing `cePt '' L`. -/
private def radLB (L : List (Fin 9)) : ℕ :=
  let pairMax := L.foldl (fun acc i ↦ L.foldl (fun acc' j ↦ max acc' (pairLB i j)) acc) 0
  if (0 : Fin 9) ∈ L ∧ (4 : Fin 9) ∈ L ∧ (2 : Fin 9) ∈ L then max pairMax 903 else pairMax

private theorem radLB_le_mebRadius {L : List (Fin 9)} {S : Finset (Point 2)}
    (hsub : ∀ i ∈ L, cePt i ∈ S) :
    (radLB L : ℝ) / 1000 ≤ mebRadius S := by
  have hmax_div : ∀ a b : ℝ, max a b / 1000 = max (a / 1000) (b / 1000) := fun a b ↦ by
    rcases le_total a b with h | h
    · rw [max_eq_right h, max_eq_right (by linarith)]
    · rw [max_eq_left h, max_eq_left (by linarith)]
  have hpair_real :
      ((L.foldl (fun acc i ↦ L.foldl (fun acc' j ↦ max acc' (pairLB i j)) acc) 0 : ℕ) : ℝ) /
        1000 ≤ mebRadius S := by
    have hle_R : ∀ L₁ : List (Fin 9), (∀ i ∈ L₁, cePt i ∈ S) →
        ∀ init : ℕ, (init : ℝ) / 1000 ≤ mebRadius S →
          ((L₁.foldl (fun acc i ↦ L.foldl (fun acc' j ↦ max acc' (pairLB i j)) acc) init : ℕ) : ℝ) /
            1000 ≤ mebRadius S := by
      intro L₁
      induction L₁ with
      | nil => intro _ init hi; exact hi
      | cons a t ih =>
        intro h1 init hi
        simp only [List.foldl_cons]
        have hinner : ∀ L₂ : List (Fin 9), (∀ j ∈ L₂, cePt j ∈ S) →
            ∀ init' : ℕ, (init' : ℝ) / 1000 ≤ mebRadius S →
              ((L₂.foldl (fun acc' j ↦ max acc' (pairLB a j)) init' : ℕ) : ℝ) / 1000 ≤
                mebRadius S := by
          intro L₂
          induction L₂ with
          | nil => intro _ init' hi'; exact hi'
          | cons b t2 ih2 =>
            intro h2 init' hi'
            simp only [List.foldl_cons]
            refine ih2 (fun j hj ↦ h2 j (List.mem_cons_of_mem b hj)) (max init' (pairLB a b)) ?_
            rw [Nat.cast_max, hmax_div]
            exact max_le hi'
              (pairLB_le_mebRadius (h1 a List.mem_cons_self) (h2 b List.mem_cons_self))
        exact ih (fun i hi' ↦ h1 i (List.mem_cons_of_mem a hi')) _
          (hinner L hsub init hi)
    exact hle_R L hsub 0 (by simpa using mebRadius_nonneg S)
  simp only [radLB]
  split_ifs with htri
  · rw [Nat.cast_max, hmax_div]
    exact max_le hpair_real
      (tri042_le_mebRadius (hsub 0 htri.1) (hsub 4 htri.2.1) (hsub 2 htri.2.2))
  · exact hpair_real

/-- Small (size 2 or 3) subset of the upward-closed cut along `dirIdx d0` at `k` witnessing
`cutLB d0 k`. -/
private def cutWit : Fin 3 → Fin 9 → List (Fin 9)
  | 0, 0 => [0, 0]   | 0, 1 => [3, 2] | 0, 2 => [3, 2]
  | 0, 3 => [5, 3]   | 0, 4 => [3, 2] | 0, 5 => [5, 0]
  | 0, 6 => [6, 3]   | 0, 7 => [8, 3] | 0, 8 => [8, 3]
  | 1, 0 => [3, 2]   | 1, 1 => [1, 1] | 1, 2 => [3, 2]
  | 1, 3 => [4, 3]   | 1, 4 => [4, 1] | 1, 5 => [3, 2]
  | 1, 6 => [6, 3]   | 1, 7 => [7, 3] | 1, 8 => [3, 2]
  | 2, 0 => [0, 4, 2] | 2, 1 => [0, 4, 2] | 2, 2 => [2, 2]
  | 2, 3 => [3, 2]   | 2, 4 => [5, 4] | 2, 5 => [5, 4]
  | 2, 6 => [8, 6]   | 2, 7 => [8, 7] | 2, 8 => [8, 2]

/-- Minimal core subset of `univ \ cutOf q k` (size `≤ 5`) certifying `radLB ≥ 893`. -/
private def coreOf : Fin 3 → Fin 9 → List (Fin 9)
  | 0, 0 => [5, 3, 8, 7, 1]
  | 0, 5 => [3, 8, 4]
  | 0, 3 => [6, 8, 1]
  | 0, 6 => [8, 1, 4]
  | 0, _ => []
  | 1, 1 => [4, 3, 2, 0, 8]
  | 1, 4 => [3, 6, 7, 0]
  | 1, 3 => [6, 7, 0]
  | 1, 6 => [7, 0, 5]
  | 1, _ => []
  | 2, 2 => [8, 7, 5, 1, 3]
  | 2, 8 => [7, 0, 1]
  | 2, 7 => [6, 4, 5, 0, 1]
  | 2, 6 => [4, 5, 3]
  | 2, 4 => [0, 1, 3]
  | 2, 5 => [0, 1, 3]
  | 2, _ => []

/-- Lift `Fin 3` to `Fin 9` (`0, 1, 2` correspond to `ceP1, ceP2, ceP3`). -/
private def dirIdx (d0 : Fin 3) : Fin 9 := ⟨d0.1, by omega⟩

/-- Check that every element of `coreOf d0 k` lies strictly below `k` in direction `dirIdx d0`. -/
private theorem coreOf_lt :
    ∀ p : Fin 3 × Fin 9,
      (coreOf p.1 p.2).all
        (fun x ↦ decide (ceDotInt x (dirIdx p.1) < ceDotInt p.2 (dirIdx p.1))) = true := by
  decide

/-- Recursively check every 2-partition of `rem` (starting from `(c1, c2)`) against `893`. -/
private def checkCoreRec (rA : ℕ) (c1 c2 : List (Fin 9)) : List (Fin 9) → Bool
  | [] => decide (893 ≤ rA + radLB c1 + radLB c2)
  | x :: xs => checkCoreRec rA (x :: c1) c2 xs && checkCoreRec rA c1 (x :: c2) xs

private theorem checkCoreRec_sound {rA : ℕ} {c1 c2 rem : List (Fin 9)}
    (h : checkCoreRec rA c1 c2 rem = true) {S1 S2 : Finset (Point 2)}
    (h1 : ∀ x ∈ c1, cePt x ∈ S1) (h2 : ∀ x ∈ c2, cePt x ∈ S2)
    (hrem : ∀ x ∈ rem, cePt x ∈ S1 ∨ cePt x ∈ S2) :
    ∃ d1 d2 : List (Fin 9), (∀ x ∈ d1, cePt x ∈ S1) ∧ (∀ x ∈ d2, cePt x ∈ S2) ∧
      893 ≤ rA + radLB d1 + radLB d2 := by
  induction rem generalizing c1 c2 with
  | nil => exact ⟨c1, c2, h1, h2, of_decide_eq_true h⟩
  | cons x xs ih =>
    simp only [checkCoreRec, Bool.and_eq_true] at h
    rcases hrem x List.mem_cons_self with hx1 | hx2
    · exact ih h.1
        (fun y hy ↦ by rcases List.mem_cons.mp hy with rfl | hy'; exacts [hx1, h1 y hy'])
        h2 (fun y hy ↦ hrem y (List.mem_cons_of_mem x hy))
    · exact ih h.2 h1
        (fun y hy ↦ by rcases List.mem_cons.mp hy with rfl | hy'; exacts [hx2, h2 y hy'])
        (fun y hy ↦ hrem y (List.mem_cons_of_mem x hy))

/-- Precomputed lower bound `cutLB d0 k ≤ radLB (cutOf (dirIdx d0) k)` in thousandths. -/
private def cutLB (d0 : Fin 3) (k : Fin 9) : ℕ :=
  let row : List ℕ :=
    match d0.1 with
    | 0 => [0, 975, 975, 615, 975, 279, 680, 970, 970]
    | 1 => [975, 0, 975, 615, 279, 975, 680, 965, 975]
    | _ => [903, 903, 0, 975, 705, 705, 297, 80, 80]
  row.getD k.1 0

private theorem cutWit_ge :
    ∀ p : Fin 3 × Fin 9,
      (cutWit p.1 p.2).all
        (fun x ↦ decide (ceDotInt p.2 (dirIdx p.1) ≤ ceDotInt x (dirIdx p.1))) = true := by
  decide

private theorem cutLB_le_radLB_wit :
    ∀ p : Fin 3 × Fin 9, cutLB p.1 p.2 ≤ radLB (cutWit p.1 p.2) := by
  decide

private theorem checkCore_dir0 (k : Fin 9) :
    checkCoreRec (cutLB 0 k) [] [] (coreOf 0 k) = true := by
  fin_cases k <;> decide

private theorem checkCore_dir1 (k : Fin 9) :
    checkCoreRec (cutLB 1 k) [] [] (coreOf 1 k) = true := by
  fin_cases k <;> decide

private theorem checkCore_dir2 (k : Fin 9) :
    checkCoreRec (cutLB 2 k) [] [] (coreOf 2 k) = true := by
  fin_cases k <;> decide

private theorem checkCore_all (d0 : Fin 3) (k : Fin 9) :
    checkCoreRec (cutLB d0 k) [] [] (coreOf d0 k) = true := by
  fin_cases d0
  · exact checkCore_dir0 k
  · exact checkCore_dir1 k
  · exact checkCore_dir2 k

/-- Any 3-clustering `C` of `counterexampleP` in which some line `H` orthogonal to `d(q)`
(`q ∈ {ceP1, ceP2, ceP3}`) separates the cluster containing `q` from the other two clusters has
strictly suboptimal cost (`1517 / 1700 < clusteringCost C`). -/
theorem counterexampleP_cut_cost_gt {C : Fin 3 → Finset (Point 2)}
    (hC : IsClustering counterexampleP C)
    {q : Point 2} (hq : q ∈ ({ceP1, ceP2, ceP3} : Finset (Point 2)))
    {H : Hyperplane 2}
    (horth : H.OrthogonalToDiameter (mebCenter counterexampleP counterexampleP_nonempty) q)
    {i : Fin 3} (hqi : q ∈ C i)
    (hsep : H.Separates (C i : Set (Point 2))
      (((Finset.univ.erase i).biUnion C : Finset (Point 2)) : Set (Point 2))) :
    1517 / 1700 < clusteringCost C := by
  classical
  by_contra hle
  push Not at hle
  -- Identify `q = cePt (dirIdx d0)` for some `d0 : Fin 3`
  have hd0_ex : ∃ d0 : Fin 3, q = cePt (dirIdx d0) := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq
    rcases hq with rfl | rfl | rfl
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩
    · exact ⟨2, rfl⟩
  rcases hd0_ex with ⟨d0, rfl⟩
  -- Since `mebCenter = 0` and `cePt (dirIdx d0) ≠ 0`, `H.normal` is a nonzero multiple of it
  rw [mebCenter_counterexampleP, Hyperplane.orthogonalToDiameter_iff] at horth
  rcases horth with ⟨α, hα⟩
  have hα_ne : α ≠ 0 := by
    intro h0
    rw [h0, zero_smul, zero_sub, neg_eq_zero] at hα
    have h1 : ‖cePt (dirIdx d0)‖ = 1 := by
      have hsp := cePt_on_unitSphere_012 (dirIdx d0) (by fin_cases d0 <;> simp [dirIdx])
      simpa [Metric.mem_sphere, dist_zero_right] using hsp
    rw [hα, norm_zero] at h1
    norm_num at h1
  set A : Finset (Point 2) := C i
  set B : Finset (Point 2) := (Finset.univ.erase i).biUnion C
  have hB_other : ∃ j₁ j₂ : Fin 3, j₁ ≠ j₂ ∧ j₁ ≠ i ∧ j₂ ≠ i ∧ B = C j₁ ∪ C j₂ ∧
      clusteringCost C = mebRadius A + mebRadius (C j₁) + mebRadius (C j₂) := by
    fin_cases i
    · refine ⟨1, 2, by decide, by decide, by decide, ?_, ?_⟩
      · simp [B, show Finset.univ.erase (0 : Fin 3) = {1, 2} by decide]
      · simp [clusteringCost_eq_sum, Fin.sum_univ_three, A]
    · refine ⟨0, 2, by decide, by decide, by decide, ?_, ?_⟩
      · simp [B, show Finset.univ.erase (1 : Fin 3) = {0, 2} by decide]
      · simp [clusteringCost_eq_sum, Fin.sum_univ_three, A]; ring
    · refine ⟨0, 1, by decide, by decide, by decide, ?_, ?_⟩
      · simp [B, show Finset.univ.erase (2 : Fin 3) = {0, 1} by decide]
      · simp [clusteringCost_eq_sum, Fin.sum_univ_three, A]; ring
  rcases hB_other with ⟨j₁, j₂, _, _, _, hB_eq, hcost_eq⟩
  have hAB_cover : A ∪ B = counterexampleP := by
    rw [← hC.biUnion_eq]
    ext x
    simp only [A, B, Finset.mem_union, Finset.mem_biUnion, Finset.mem_erase, Finset.mem_univ,
      and_true, true_and]
    constructor
    · rintro (h | ⟨j, _, hj⟩)
      · exact ⟨i, h⟩
      · exact ⟨j, hj⟩
    · rintro ⟨j, hj⟩
      by_cases hji : j = i
      · exact Or.inl (hji ▸ hj)
      · exact Or.inr ⟨j, hji, hj⟩
  have hAB_disj : Disjoint A B := by
    rw [Finset.disjoint_left]
    intro x hxA hxB
    rcases Finset.mem_biUnion.mp hxB with ⟨j, hj, hxj⟩
    have hji : j ≠ i := (Finset.mem_erase.mp hj).1
    exact Finset.disjoint_left.mp (hC.pairwise_disjoint hji.symm) hxA hxj
  -- Inner products along `cePt (dirIdx d0)` strictly separate `A` and `B`
  have hstrict_q : (∀ a ∈ A, ∀ b ∈ B, ⟪a, cePt (dirIdx d0)⟫ < ⟪b, cePt (dirIdx d0)⟫) ∨
      (∀ a ∈ A, ∀ b ∈ B, ⟪b, cePt (dirIdx d0)⟫ < ⟪a, cePt (dirIdx d0)⟫) := by
    have hnorm_eq : cePt (dirIdx d0) = (-α) • H.normal := by
      have : -cePt (dirIdx d0) = α • H.normal := by simpa using hα
      rw [neg_smul, ← this, neg_neg]
    rcases H.forall_lt_or_gt_of_separates hsep with hlt | hgt
    · rcases lt_or_gt_of_ne hα_ne with hα_neg | hα_pos
      · left
        intro a ha b hb
        rw [hnorm_eq, real_inner_smul_right, real_inner_smul_right]
        exact mul_lt_mul_of_pos_left (hlt a ha b hb) (by linarith)
      · right
        intro a ha b hb
        rw [hnorm_eq, real_inner_smul_right, real_inner_smul_right]
        exact mul_lt_mul_of_neg_left (hlt a ha b hb) (by linarith)
    · rcases lt_or_gt_of_ne hα_ne with hα_neg | hα_pos
      · right
        intro a ha b hb
        rw [hnorm_eq, real_inner_smul_right, real_inner_smul_right]
        exact mul_lt_mul_of_pos_left (hgt a ha b hb) (by linarith)
      · left
        intro a ha b hb
        rw [hnorm_eq, real_inner_smul_right, real_inner_smul_right]
        exact mul_lt_mul_of_neg_left (hgt a ha b hb) (by linarith)
  -- The first direction (`A < B`) forces `B = ∅`, contradicting `mebRadius A ≤ 1517 / 1700 < 1`
  have hB_lt_A : ∀ a ∈ A, ∀ b ∈ B, ⟪b, cePt (dirIdx d0)⟫ < ⟪a, cePt (dirIdx d0)⟫ := by
    rcases hstrict_q with hAB_lt | hBA_lt
    · exfalso
      by_cases hB_ne : B.Nonempty
      · rcases hB_ne with ⟨b, hb⟩
        have hbP : b ∈ counterexampleP := hAB_cover ▸ Finset.mem_union_right A hb
        rcases Finset.mem_image.mp hbP with ⟨idx, _, rfl⟩
        have hlt := hAB_lt (cePt (dirIdx d0)) hqi (cePt idx) hb
        rw [inner_cePt_eq, inner_cePt_eq] at hlt
        have hq_le : ceDotInt idx (dirIdx d0) ≤ ceDotInt (dirIdx d0) (dirIdx d0) := by
          have h1 : ∀ p : Fin 3 × Fin 9,
              ceDotInt p.2 (dirIdx p.1) ≤ ceDotInt (dirIdx p.1) (dirIdx p.1) := by
            decide
          exact h1 (d0, idx)
        have hlt_int : ceDotInt (dirIdx d0) (dirIdx d0) < ceDotInt idx (dirIdx d0) := by
          have : (ceDotInt (dirIdx d0) (dirIdx d0) : ℝ) < (ceDotInt idx (dirIdx d0) : ℝ) := by
            linarith
          exact_mod_cast this
        exact not_lt_of_ge hq_le hlt_int
      · have hBe : B = ∅ := Finset.not_nonempty_iff_eq_empty.mp hB_ne
        have hA_eq : A = counterexampleP := by simpa [hBe] using hAB_cover
        have h1 : mebRadius A = 1 := by rw [hA_eq, mebRadius_counterexampleP]
        have hnn1 : 0 ≤ mebRadius (C j₁) := mebRadius_nonneg _
        have hnn2 : 0 ≤ mebRadius (C j₂) := mebRadius_nonneg _
        linarith
    · exact hBA_lt
  -- Find `k ∈ SA` minimizing `ceDotInt · (dirIdx d0)` on `SA = {x | cePt x ∈ A}`
  let SA : Finset (Fin 9) := Finset.univ.filter fun x ↦ cePt x ∈ A
  have hSA_ne : SA.Nonempty := ⟨dirIdx d0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hqi⟩⟩
  rcases SA.exists_min_image (fun x ↦ ceDotInt x (dirIdx d0)) hSA_ne with ⟨k, hk_SA, hk_min⟩
  have hk_A : cePt k ∈ A := (Finset.mem_filter.mp hk_SA).2
  have hcut_sub_A : ∀ x ∈ cutWit d0 k, cePt x ∈ A := by
    intro x hx
    have hge := List.all_eq_true.mp (cutWit_ge (d0, k)) x hx
    simp only [decide_eq_true_eq] at hge
    by_contra hx_notA
    have hxP : cePt x ∈ counterexampleP := cePt_mem_counterexampleP x
    have hxB : cePt x ∈ B := by
      rw [← hAB_cover, Finset.mem_union] at hxP
      exact hxP.resolve_left hx_notA
    have hlt := hB_lt_A (cePt k) hk_A (cePt x) hxB
    rw [inner_cePt_eq, inner_cePt_eq] at hlt
    have hlt_int : ceDotInt x (dirIdx d0) < ceDotInt k (dirIdx d0) := by
      have : (ceDotInt x (dirIdx d0) : ℝ) < (ceDotInt k (dirIdx d0) : ℝ) := by linarith
      exact_mod_cast this
    exact not_lt_of_ge hge hlt_int
  have hcore_sub_B : ∀ x ∈ coreOf d0 k, cePt x ∈ B := by
    intro x hx
    have hlt_all := List.all_eq_true.mp (coreOf_lt (d0, k)) x hx
    simp only [decide_eq_true_eq] at hlt_all
    have hx_notA : cePt x ∉ A := by
      intro hxA
      have hge := hk_min x (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxA⟩)
      exact not_lt_of_ge hge hlt_all
    have hxP : cePt x ∈ counterexampleP := cePt_mem_counterexampleP x
    rw [← hAB_cover, Finset.mem_union] at hxP
    exact hxP.resolve_left hx_notA
  -- Partition `coreOf d0 k` according to membership in `C j₁` vs `C j₂`
  rcases checkCoreRec_sound (checkCore_all d0 k) (S1 := C j₁) (S2 := C j₂)
      (fun _ h ↦ absurd h (List.not_mem_nil)) (fun _ h ↦ absurd h (List.not_mem_nil))
      (fun x hx ↦ by
        have hxB : cePt x ∈ B := hcore_sub_B x hx
        rwa [hB_eq, Finset.mem_union] at hxB) with
    ⟨c1, c2, hc1_mem, hc2_mem, hcheck⟩
  have hlbA : (radLB (cutWit d0 k) : ℝ) / 1000 ≤ mebRadius A :=
    radLB_le_mebRadius hcut_sub_A
  have hlb1 : (radLB c1 : ℝ) / 1000 ≤ mebRadius (C j₁) := radLB_le_mebRadius hc1_mem
  have hlb2 : (radLB c2 : ℝ) / 1000 ≤ mebRadius (C j₂) := radLB_le_mebRadius hc2_mem
  have hsum_nat : (893 : ℝ) ≤
      (radLB (cutWit d0 k) : ℝ) + (radLB c1 : ℝ) + (radLB c2 : ℝ) := by
    have hle_cut : cutLB d0 k ≤ radLB (cutWit d0 k) := cutLB_le_radLB_wit (d0, k)
    have hcomb_nat : 893 ≤ radLB (cutWit d0 k) + radLB c1 + radLB c2 := by omega
    exact_mod_cast hcomb_nat
  linarith

/-- **Disproof of literal Lemma 5 (, `main.tex:429–430`)**:
For `counterexampleP ⊂ ℝ²` and its defining triple `ceP1, ceP2, ceP3`, there is NO optimal
3-MinSumRadius clustering `C` admitting a point `q ∈ {ceP1, ceP2, ceP3}` and a line `H`
orthogonal to `d(q)` that separates **the cluster containing `q`** from the other two clusters. -/
theorem not_k3_separator_literal :
    ¬ ∃ C : Fin 3 → Finset (Point 2), IsOptimalClustering counterexampleP C ∧
      ∃ q ∈ ({ceP1, ceP2, ceP3} : Finset (Point 2)), ∃ H : Hyperplane 2,
        H.OrthogonalToDiameter (mebCenter counterexampleP counterexampleP_nonempty) q ∧
        ∃ i : Fin 3, q ∈ C i ∧ H.Separates (C i : Set (Point 2))
          (((Finset.univ.erase i).biUnion C : Finset (Point 2)) : Set (Point 2)) := by
  rintro ⟨C, hC_opt, q, hq, H, horth, i, hqi, hsep⟩
  have hgt : 1517 / 1700 < clusteringCost C :=
    counterexampleP_cut_cost_gt hC_opt.isClustering hq horth hqi hsep
  have hle : clusteringCost C ≤ 1517 / 1700 :=
    (hC_opt.le_of_isClustering isClustering_ceUpperClustering).trans
      clusteringCost_ceUpperClustering_le
  linarith

/-- Positive confirmation of the repaired Lemma 5 on `counterexampleP`: the horizontal line
`y = -1 / 2` (orthogonal to `d(ceP3)`) separates `ceCluster0` (which does NOT contain `ceP3`) from
`ceCluster1 ∪ ceCluster2`. -/
theorem counterexampleP_repaired_separator_witness :
    ∃ H : Hyperplane 2,
      H.OrthogonalToDiameter (mebCenter counterexampleP counterexampleP_nonempty) ceP3 ∧
      H.Separates (ceCluster0 : Set (Point 2))
        (((ceCluster1 ∪ ceCluster2 : Finset (Point 2)) : Set (Point 2))) := by
  let v : Point 2 := !₂[(0 : ℝ), 1]
  have hv : v ≠ 0 := by
    intro h0
    have := congrArg (fun x : Point 2 ↦ x 1) h0
    simp [v] at this
  let H : Hyperplane 2 := ⟨v, hv, -1 / 2⟩
  refine ⟨H, ?_, ?_⟩
  · rw [mebCenter_counterexampleP, Hyperplane.orthogonalToDiameter_iff]
    refine ⟨1, ?_⟩
    ext k
    fin_cases k <;> simp [H, v, ceP3, cePt, ceCoordInt]
  · refine Hyperplane.separates_symm (Hyperplane.separates_of_lt_of_le ?_ ?_)
    · intro x hx
      rw [Finset.mem_coe, Finset.mem_union] at hx
      change ⟪x, v⟫ < -1 / 2
      have hdot : ∀ i : Fin 9, ⟪cePt i, v⟫ = ((ceCoordInt i).2 : ℝ) / 3400 := fun i ↦ by
        rw [PiLp.inner_apply, Fin.sum_univ_two]
        simp [v, cePt_zero_coord, cePt_one_coord]
      rcases hx with hx1 | hx2
      · rcases Finset.mem_image.mp hx1 with ⟨i, hi, rfl⟩
        rw [hdot]
        fin_cases i <;> simp at hi <;> norm_num [ceCoordInt]
      · rcases Finset.mem_image.mp hx2 with ⟨i, hi, rfl⟩
        rw [hdot]
        have hi8 : i = 8 := by simpa using hi
        subst hi8
        norm_num [ceCoordInt]
    · intro x hx
      rw [Finset.mem_coe, ceCluster0, Finset.mem_image] at hx
      rcases hx with ⟨i, hi, rfl⟩
      change -1 / 2 ≤ ⟪cePt i, v⟫
      have hdot : ⟪cePt i, v⟫ = ((ceCoordInt i).2 : ℝ) / 3400 := by
        rw [PiLp.inner_apply, Fin.sum_univ_two]
        simp [v, cePt_zero_coord, cePt_one_coord]
      rw [hdot]
      fin_cases i <;> simp at hi <;> norm_num [ceCoordInt]

end CounterexampleData

end Papers.arxiv_2312_08803
