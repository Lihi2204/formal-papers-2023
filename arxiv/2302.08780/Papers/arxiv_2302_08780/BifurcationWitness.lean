module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Julian Suk, Christoph Brune, Jelmer M.
   Wolterink, "SE(3) symmetry lets graph neural networks learn arterial velocity estimation from
   small datasets", arXiv:2302.08780 (v3), https://arxiv.org/abs/2302.08780, DOI:
   https://doi.org/10.1007/978-3-031-35302-4_46. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2302_08780.Defs
public import Papers.arxiv_2302_08780.SymmetryAndFeatures
public import Papers.arxiv_2302_08780.EvaluationMetrics
public import Papers.arxiv_2302_08780.SteerableGNN
public import Papers.arxiv_2302_08780.Architecture
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Non-Degeneracy Witness for the Multi-Scale Bifurcation SEGNN

Formalizes non-degeneracy witnesses for `sampleBifurcationHierarchy` and
`sampleBifurcationSEGNN` on `sampleBifurcationMesh` (`arXiv:2302.08780v3`) under standard Lean
axioms.
-/

public section

namespace Papers.arxiv_2302_08780

open scoped RealInnerProductSpace BigOperators _root_.Papers.arxiv_2302_08780

/-! ### Coordinate, Distance, and FPS Hierarchy Computations -/

private lemma bPos_coord (i : Fin 4) (c : Fin 3) :
    sampleBifurcationPos i c =
      (![![0, 0, 0], ![0, 1, 0], ![1, 2, 0], ![-1, 2, 0]] : Fin 4 → Fin 3 → ℝ) i c := by
  fin_cases i <;> fin_cases c <;> rfl

private lemma bMesh_pos : sampleBifurcationMesh.pos = sampleBifurcationPos := rfl
private lemma bMesh_inlet : sampleBifurcationMesh.inlet = {0} := rfl
private lemma bMesh_wall : sampleBifurcationMesh.wall = {1} := rfl
private lemma bMesh_outlets : sampleBifurcationMesh.outlets = {2, 3} := rfl
private lemma bPos_sub_coord (i j : Fin 4) (c : Fin 3) :
    (sampleBifurcationPos j - sampleBifurcationPos i) c =
      sampleBifurcationPos j c - sampleBifurcationPos i c := rfl

private lemma bPos_dist_sq (i j : Fin 4) :
    dist (sampleBifurcationPos i) (sampleBifurcationPos j) ^ 2 =
      (![![0, 1, 5, 5], ![1, 0, 2, 2], ![5, 2, 0, 4], ![5, 2, 4, 0]] :
        Fin 4 → Fin 4 → ℝ) i j := by
  rw [dist_eq_norm, EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
  simp only [PiLp.sub_apply, Real.norm_eq_abs, sq_abs]
  rw [bPos_coord i 0, bPos_coord i 1, bPos_coord i 2, bPos_coord j 0, bPos_coord j 1,
    bPos_coord j 2]
  fin_cases i <;> fin_cases j <;> norm_num

private lemma dist_le_of_sq_le {x y u v : Vec3} (h : dist x y ^ 2 ≤ dist u v ^ 2) :
    dist x y ≤ dist u v := (sq_le_sq₀ dist_nonneg dist_nonneg).mp h

private lemma bPos_dist_le_three (i j : Fin 4) :
    dist (sampleBifurcationPos i) (sampleBifurcationPos j) ≤ 3 :=
  (sq_le_sq₀ dist_nonneg (by norm_num)).mp <| by
    rw [bPos_dist_sq]; fin_cases i <;> fin_cases j <;> norm_num

private lemma bPos_sub_abs_le_two (i j : Fin 4) (c : Fin 3) :
    |(sampleBifurcationPos j - sampleBifurcationPos i) c| ≤ 2 := by
  rw [bPos_sub_coord, bPos_coord i c, bPos_coord j c]
  fin_cases i <;> fin_cases j <;> fin_cases c <;> norm_num

private lemma bPos_fps1 : EuclideanGeometry.fpsSubset sampleBifurcationPos 0 1 = {0} := by
  rw [EuclideanGeometry.fpsSubset_succ, EuclideanGeometry.fpsSubset_zero]
  have hrem : (Finset.univ \ (∅ : Finset (Fin 4))).Nonempty := ⟨0, by simp⟩
  rw [ite_eq_left_iff.mpr fun h ↦ absurd hrem h, EuclideanGeometry.fpsNextIndex_def]; simp

private lemma bPos_fps2 : EuclideanGeometry.fpsSubset sampleBifurcationPos 0 2 = {0, 2} := by
  rw [EuclideanGeometry.fpsSubset_succ, bPos_fps1]
  have hrem : (Finset.univ \ ({0} : Finset (Fin 4))).Nonempty := ⟨1, by decide⟩
  have hne : ({0} : Finset (Fin 4)).Nonempty := ⟨0, by decide⟩
  rw [ite_eq_left_iff.mpr fun h ↦ absurd hrem h]
  have hnext : EuclideanGeometry.fpsNextIndex sampleBifurcationPos {0} 0 = 2 := by
    rw [EuclideanGeometry.fpsNextIndex_def]; split_ifs
    set S := (Finset.univ \ ({0} : Finset (Fin 4))).filter
      (fun i ↦ ∀ j ∈ Finset.univ \ ({0} : Finset (Fin 4)),
        EuclideanGeometry.pointSubsetDist sampleBifurcationPos {0} j ≤
          EuclideanGeometry.pointSubsetDist sampleBifurcationPos {0} i)
    have hpt : ∀ k : Fin 4, EuclideanGeometry.pointSubsetDist sampleBifurcationPos {0} k =
        dist (sampleBifurcationPos k) (sampleBifurcationPos 0) := fun k ↦ by
      rw [EuclideanGeometry.pointSubsetDist_def, Finset.coe_singleton, Set.image_singleton,
        Metric.infDist_singleton]
    have h2mem : (2 : Fin 4) ∈ S := Finset.mem_filter.mpr ⟨by decide, fun j _ ↦ by
      rw [hpt, hpt]; apply dist_le_of_sq_le; rw [bPos_dist_sq, bPos_dist_sq]
      fin_cases j <;> norm_num⟩
    refine le_antisymm (Finset.min'_le _ _ h2mem) (Finset.le_min' _ _ _ fun i hi ↦ ?_)
    have hi' := Finset.mem_filter.mp hi
    have hsq := pow_le_pow_left₀ dist_nonneg (by simpa [hpt] using hi'.2 2 (by decide)) 2
    rw [bPos_dist_sq, bPos_dist_sq] at hsq
    fin_cases i
    · exact absurd hi'.1 (by decide)
    · norm_num at hsq
    · decide
    · decide
  rw [hnext]; decide

private lemma bPos_fps3 : EuclideanGeometry.fpsSubset sampleBifurcationPos 0 3 = {0, 2, 3} := by
  rw [EuclideanGeometry.fpsSubset_succ, bPos_fps2]
  have hrem : (Finset.univ \ ({0, 2} : Finset (Fin 4))).Nonempty := ⟨3, by decide⟩
  have hne0 : ({0, 2} : Finset (Fin 4)).Nonempty := ⟨0, by decide⟩
  rw [ite_eq_left_iff.mpr fun h ↦ absurd hrem h]
  have hnext : EuclideanGeometry.fpsNextIndex sampleBifurcationPos {0, 2} 0 = 3 := by
    rw [EuclideanGeometry.fpsNextIndex_def]; split_ifs
    set S := (Finset.univ \ ({0, 2} : Finset (Fin 4))).filter
      (fun i ↦ ∀ j ∈ Finset.univ \ ({0, 2} : Finset (Fin 4)),
        EuclideanGeometry.pointSubsetDist sampleBifurcationPos {0, 2} j ≤
          EuclideanGeometry.pointSubsetDist sampleBifurcationPos {0, 2} i)
    have h0mem : sampleBifurcationPos 0 ∈
        sampleBifurcationPos '' (({0, 2} : Finset (Fin 4)) : Set (Fin 4)) := ⟨0, by decide, rfl⟩
    have h3ge : (2 : ℝ) ≤ EuclideanGeometry.pointSubsetDist sampleBifurcationPos {0, 2} 3 := by
      rw [EuclideanGeometry.pointSubsetDist_def, Metric.le_infDist ⟨sampleBifurcationPos 0, h0mem⟩]
      rintro _ ⟨k, hk, rfl⟩
      exact (sq_le_sq₀ (by norm_num) dist_nonneg).mp <| by
        rw [bPos_dist_sq]; fin_cases k <;> simp_all <;> norm_num
    have h1le : EuclideanGeometry.pointSubsetDist sampleBifurcationPos {0, 2} 1 ≤ 1 := by
      rw [EuclideanGeometry.pointSubsetDist_def]
      refine (Metric.infDist_le_dist_of_mem h0mem).trans ?_
      exact (sq_le_sq₀ dist_nonneg (by norm_num)).mp <| by rw [bPos_dist_sq]; norm_num
    have h3mem : (3 : Fin 4) ∈ S := Finset.mem_filter.mpr ⟨by decide, fun j hj ↦ by
      rcases (by fin_cases j <;> simp_all : j = 1 ∨ j = 3) with rfl | rfl <;> linarith⟩
    refine le_antisymm (Finset.min'_le _ _ h3mem) (Finset.le_min' _ _ _ fun i hi ↦ ?_)
    have hi' := Finset.mem_filter.mp hi
    rcases (by have h := hi'.1; fin_cases i <;> simp_all : i = 1 ∨ i = 3) with rfl | rfl
    · linarith [hi'.2 3 (by decide)]
    · exact le_rfl
  rw [hnext]; decide

private lemma bH_V0 : sampleBifurcationHierarchy.V0 sampleBifurcationPos = Finset.univ :=
  sampleBifurcationHierarchy_V0 _
private lemma bH_V1 : sampleBifurcationHierarchy.V1 sampleBifurcationPos = {0, 2, 3} := by
  rw [sampleBifurcationHierarchy_V1, bPos_fps3]
private lemma bH_V2 : sampleBifurcationHierarchy.V2 sampleBifurcationPos = {0, 2} := by
  rw [sampleBifurcationHierarchy_V2, bPos_fps2]

/-- Vertex `0` belongs to the coarsest FPS scale $\mathcal{V}^2$ of
`sampleBifurcationHierarchy`. -/
theorem zero_mem_sampleBifurcationHierarchy_V2 :
    0 ∈ sampleBifurcationHierarchy.V2 sampleBifurcationPos := by rw [bH_V2]; decide

/-- The ball neighborhood of vertex `0` within $\mathcal{V}^2$ at radius $3$ is nonempty. -/
theorem sampleBifurcation_V2_ballNeighbors_nonempty :
    (scaleBallNeighbors sampleBifurcationHierarchy.V2 3 sampleBifurcationPos 0).Nonempty := by
  refine ⟨2, mem_scaleBallNeighbors_iff.mpr ⟨?_, by decide, bPos_dist_le_three 2 0⟩⟩
  rw [bH_V2]; decide

/-! ### Pooling Targets, Clusters, and Input Features -/

private lemma poolingTargetIdx_congr_set (p : Fin 4 → Vec3) {C₁ C₂ : Finset (Fin 4)}
    (hc : C₁ = C₂) (h1 : C₁.Nonempty) (h2 : C₂.Nonempty) (i : Fin 4) :
    poolingTargetIdx p C₁ h1 i = poolingTargetIdx p C₂ h2 i := by subst hc; rfl
private lemma poolingCluster_congr_sets (p : Fin 4 → Vec3) {S₁ S₂ C₁ C₂ : Finset (Fin 4)}
    (hs : S₁ = S₂) (hc : C₁ = C₂) (h1 : C₁.Nonempty) (h2 : C₂.Nonempty) (q : Fin 4) :
    poolingCluster p S₁ C₁ h1 q = poolingCluster p S₂ C₂ h2 q := by subst hs; subst hc; rfl
private lemma bPos_injOn (S : Finset (Fin 4)) : Set.InjOn sampleBifurcationPos (S : Set (Fin 4)) :=
  sampleBifurcationMesh_pos_injective.injOn
private lemma bPos_target_self {C : Finset (Fin 4)} (hC : C.Nonempty) {q : Fin 4} (hq : q ∈ C) :
    poolingTargetIdx sampleBifurcationPos C hC q = q :=
  poolingTargetIdx_self_of_injOn hC (bPos_injOn C) hq

private lemma bPos_target_eq_of_mem {C : Finset (Fin 4)} (hC : C.Nonempty) (i k₀ : Fin 4)
    (hk₀ : k₀ ∈ C)
    (hmin : ∀ k ∈ C, dist (sampleBifurcationPos i) (sampleBifurcationPos k) ^ 2 ≤
      dist (sampleBifurcationPos i) (sampleBifurcationPos k₀) ^ 2 → k = k₀) :
    poolingTargetIdx sampleBifurcationPos C hC i = k₀ := by
  have hmem := poolingTargetIdx_mem sampleBifurcationPos C hC i
  have hdist := EuclideanGeometry.nearestIndexVal_dist_le sampleBifurcationPos C hC
    (sampleBifurcationPos i) hk₀
  rw [← poolingTargetIdx_def] at hdist
  exact hmin _ hmem (pow_le_pow_left₀ dist_nonneg hdist 2)

private lemma bPos_target1_1 : poolingTargetIdx sampleBifurcationPos {0, 2, 3} (by decide) 1 = 0 :=
  bPos_target_eq_of_mem (by decide) 1 0 (by decide) fun k hk hsq ↦ by
    rw [bPos_dist_sq, bPos_dist_sq] at hsq; fin_cases k <;> simp_all
private lemma bPos_target2_1 : poolingTargetIdx sampleBifurcationPos {0, 2} (by decide) 1 = 0 :=
  bPos_target_eq_of_mem (by decide) 1 0 (by decide) fun k hk hsq ↦ by
    rw [bPos_dist_sq, bPos_dist_sq] at hsq; fin_cases k <;> simp_all
private lemma bPos_target2_3 : poolingTargetIdx sampleBifurcationPos {0, 2} (by decide) 3 = 2 :=
  bPos_target_eq_of_mem (by decide) 3 2 (by decide) fun k hk hsq ↦ by
    rw [bPos_dist_sq, bPos_dist_sq] at hsq; fin_cases k <;> simp_all; norm_num at hsq

private lemma bPos_cluster01_0 :
    poolingCluster sampleBifurcationPos Finset.univ {0, 2, 3} (by decide) 0 = {0, 1} := by
  ext i; rw [mem_poolingCluster_iff]
  fin_cases i <;> simp [bPos_target_self (C := {0, 2, 3}) (by decide), bPos_target1_1]
private lemma bPos_cluster12_0 :
    poolingCluster sampleBifurcationPos {0, 2, 3} {0, 2} (by decide) 0 = {0} := by
  ext i; rw [mem_poolingCluster_iff]
  fin_cases i <;> simp [bPos_target_self (C := {0, 2}) (by decide), bPos_target2_1, bPos_target2_3]

private lemma vertexFeatureTriple_eq {n : ℕ} (M : ArteryMesh n) (i : Fin n) :
    vertexFeatureTriple M i =
      (EuclideanGeometry.nearestPointVal M.pos M.inlet M.inlet_nonempty (M.pos i) - M.pos i,
       EuclideanGeometry.nearestPointVal M.pos M.wall M.wall_nonempty (M.pos i) - M.pos i,
       EuclideanGeometry.nearestPointVal M.pos M.outlets M.outlets_nonempty (M.pos i) - M.pos i) :=
  rfl

private lemma nearestPointVal_congr_set {n : ℕ} (p : Fin n → Vec3) {P Q : Finset (Fin n)}
    (hPQ : P = Q) (hP : P.Nonempty) (hQ : Q.Nonempty) (x : Vec3) :
    EuclideanGeometry.nearestPointVal p P hP x =
      EuclideanGeometry.nearestPointVal p Q hQ x := by subst hPQ; rfl

private lemma bMesh_init_at_le_one (wc : ℝ) (i : Fin 4) (hi : i = 0 ∨ i = 1) :
    ((sampleBifurcationSEGNN wc).initFeatures sampleBifurcationMesh i).1 = 100 ∧
      ((sampleBifurcationSEGNN wc).initFeatures sampleBifurcationMesh i).2 1 =
        if i = 0 then 3 else 0 := by
  rw [MultiScaleSEGNN.initFeatures_apply, sampleBifurcationSEGNN_inTensorProd,
    normMixedTripleTensorProd_apply, vertexFeatureTriple_eq,
    nearestPointVal_congr_set _ bMesh_inlet _ (Finset.singleton_nonempty 0),
    nearestPointVal_congr_set _ bMesh_wall _ (Finset.singleton_nonempty 1),
    nearestPointVal_congr_set _ bMesh_outlets _ (Finset.insert_nonempty 2 {3}), bMesh_pos]
  have ho_eq : EuclideanGeometry.nearestIndexVal sampleBifurcationPos {2, 3}
      (Finset.insert_nonempty 2 {3}) (sampleBifurcationPos i) = 2 := by
    have hdist : dist (sampleBifurcationPos i) (sampleBifurcationPos 2) ≤
        dist (sampleBifurcationPos i) (sampleBifurcationPos 3) := by
      apply dist_le_of_sq_le; rw [bPos_dist_sq, bPos_dist_sq]; rcases hi with rfl | rfl <;> norm_num
    have hmin : (2 : Fin 4) ∈ EuclideanGeometry.nearestIndexFinset sampleBifurcationPos {2, 3}
        (sampleBifurcationPos i) :=
      EuclideanGeometry.mem_nearestIndexFinset_iff.mpr ⟨by decide, fun k hk ↦ by
        rcases (by fin_cases k <;> simp_all : k = 2 ∨ k = 3) with rfl | rfl <;>
          first | exact le_rfl | exact hdist⟩
    rw [EuclideanGeometry.nearestIndexVal_def]
    refine le_antisymm (Finset.min'_le _ _ hmin) (Finset.le_min' _ _ _ fun k hk ↦ ?_)
    have hkS := (EuclideanGeometry.mem_nearestIndexFinset_iff.mp hk).1; fin_cases k <;> simp_all
  rw [EuclideanGeometry.nearestPointVal_def, EuclideanGeometry.nearestPointVal_def,
    EuclideanGeometry.nearestPointVal_def,
    Finset.mem_singleton.mp (EuclideanGeometry.nearestIndexVal_mem _ {0} _ _),
    Finset.mem_singleton.mp (EuclideanGeometry.nearestIndexVal_mem _ {1} _ _), ho_eq]
  dsimp only; simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul, one_mul,
    ← dist_eq_norm]
  rcases hi with rfl | rfl <;>
    simp [bPos_dist_sq, bPos_coord 0 1, bPos_coord 1 1, bPos_coord 2 1] <;> norm_num

private lemma abs_add3_le {a b c A B C : ℝ} (ha : |a| ≤ A) (hb : |b| ≤ B) (hc : |c| ≤ C) :
    |a + b + c| ≤ A + B + C := by linarith [abs_add_le (a + b) c, abs_add_le a b]

private lemma bMesh_init_bounds (wc : ℝ) :
    (∀ i, |((sampleBifurcationSEGNN wc).initFeatures sampleBifurcationMesh i).1| ≤ 1000) ∧
      (∀ i c, |((sampleBifurcationSEGNN wc).initFeatures sampleBifurcationMesh i).2 c| ≤ 6) := by
  have hnorm_le : ∀ k i : Fin 4, ‖sampleBifurcationPos k - sampleBifurcationPos i‖ ^ 2 ≤ 5 :=
    fun k i ↦ by rw [← dist_eq_norm, bPos_dist_sq]; fin_cases k <;> fin_cases i <;> norm_num
  refine ⟨fun i ↦ ?_, fun i c ↦ ?_⟩ <;>
  · rw [MultiScaleSEGNN.initFeatures_apply, sampleBifurcationSEGNN_inTensorProd,
      normMixedTripleTensorProd_apply, vertexFeatureTriple_eq, bMesh_pos]
    dsimp only; simp only [EuclideanGeometry.nearestPointVal_def]
    set k1 := EuclideanGeometry.nearestIndexVal sampleBifurcationPos sampleBifurcationMesh.inlet
      sampleBifurcationMesh.inlet_nonempty (sampleBifurcationPos i)
    set k2 := EuclideanGeometry.nearestIndexVal sampleBifurcationPos sampleBifurcationMesh.wall
      sampleBifurcationMesh.wall_nonempty (sampleBifurcationPos i)
    set k3 := EuclideanGeometry.nearestIndexVal sampleBifurcationPos sampleBifurcationMesh.outlets
      sampleBifurcationMesh.outlets_nonempty (sampleBifurcationPos i)
    first
    | (rw [abs_of_nonneg (by positivity)]; linarith [hnorm_le k1 i, hnorm_le k2 i])
    | (simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, one_mul]
       exact (abs_add3_le (bPos_sub_abs_le_two i k1 c) (bPos_sub_abs_le_two i k2 c)
         (bPos_sub_abs_le_two i k3 c)).trans (by norm_num))

/-! ### Generic Layer & Pooling Bounds -/

private lemma mpnn_forward_eq {F : Type*} [AddCommGroup F] [Module ℝ F] {ρF : Representation ℝ O3 F}
    (L : NeuralNetwork.SteerableMPNNLayer 3 4 ρF scalarVecO3Rep vecO3Rep vecO3Rep scalarVecO3Rep)
    (p : Fin 4 → Vec3) (f : Fin 4 → F) (i : Fin 4) :
    L.forward p f i = L.phiF (f i) (L.aggregate p f i) := rfl
private lemma mpnn_aggregate_eq {F : Type*} [AddCommGroup F] [Module ℝ F]
    {ρF : Representation ℝ O3 F}
    (L : NeuralNetwork.SteerableMPNNLayer 3 4 ρF scalarVecO3Rep vecO3Rep vecO3Rep scalarVecO3Rep)
    (p : Fin 4 → Vec3) (f : Fin 4 → F) (i : Fin 4) : L.aggregate p f i =
      ∑ j ∈ L.neighbors p i, L.attrProd (L.message p f i j ⊗ₜ[ℝ] L.vertAttr p i) := rfl
private lemma mpnn_message_eq {F : Type*} [AddCommGroup F] [Module ℝ F] {ρF : Representation ℝ O3 F}
    (L : NeuralNetwork.SteerableMPNNLayer 3 4 ρF scalarVecO3Rep vecO3Rep vecO3Rep scalarVecO3Rep)
    (p : Fin 4 → Vec3) (f : Fin 4 → F) (i j : Fin 4) :
    L.message p f i j = L.phiM (f i) (f j) (‖p j - p i‖ ^ 2) (L.edgeAttr p i j) := rfl

private lemma vec3_abs_inner_le (u v : Vec3) {U V : ℝ}
    (hu : ∀ c, |u c| ≤ U) (hv : ∀ c, |v c| ≤ V) : |⟪u, v⟫| ≤ 3 * U * V := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_three]
  simp only [star_trivial]
  have hm : ∀ c : Fin 3, |v c * u c| ≤ U * V := fun c ↦ by
    rw [abs_mul, mul_comm]
    exact mul_le_mul (hu c) (hv c) (abs_nonneg _) (le_trans (abs_nonneg _) (hu c))
  exact (abs_add3_le (hm 0) (hm 1) (hm 2)).trans (by linarith)

private lemma vec3_sum_coord {ι : Type*} (s : Finset ι) (v : ι → Vec3) (c : Fin 3) :
    (∑ j ∈ s, v j) c = ∑ j ∈ s, v j c := by
  induction s using Finset.cons_induction <;> simp [Finset.sum_cons, PiLp.add_apply, *]

private lemma card_inv_mul_sum_abs_le (s : Finset (Fin 4)) (g : Fin 4 → ℝ) {B : ℝ} (hB : 0 ≤ B)
    (hg : ∀ i, |g i| ≤ B) : (s.card : ℝ)⁻¹ * |∑ i ∈ s, g i| ≤ B := by
  by_cases hs : s.card = 0
  · simp [hs, hB]
  · have hp : (0 : ℝ) < s.card := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hs)
    calc (s.card : ℝ)⁻¹ * |∑ i ∈ s, g i|
        ≤ (s.card : ℝ)⁻¹ * ∑ i ∈ s, |g i| :=
          mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (inv_nonneg.mpr hp.le)
      _ ≤ (s.card : ℝ)⁻¹ * (s.card • B) := mul_le_mul_of_nonneg_left
          (Finset.sum_le_card_nsmul _ _ B fun i _ ↦ hg i) (inv_nonneg.mpr hp.le)
      _ = B := by rw [nsmul_eq_mul, ← mul_assoc, inv_mul_cancel₀ hp.ne', one_mul]

private lemma bPos_mpnn_agg_bound {F : Type*} [AddCommGroup F] [Module ℝ F]
    {ρF : Representation ℝ O3 F}
    (L : NeuralNetwork.SteerableMPNNLayer 3 4 ρF scalarVecO3Rep vecO3Rep vecO3Rep scalarVecO3Rep)
    (nbrs : (Fin 4 → Vec3) → Fin 4 → Finset (Fin 4))
    (hvert : L.vertAttr = scaleMeanDispAttr nbrs)
    (hattr : L.attrProd = mixedScalarVecAttrProd (1 / 10000) (1 / 100000))
    (f : Fin 4 → F) (i : Fin 4) {Ms Mv : ℝ} (hMs : 0 ≤ Ms) (hMv : 0 ≤ Mv)
    (hm1 : ∀ j, |(L.message sampleBifurcationPos f i j).1| ≤ Ms)
    (hm2 : ∀ j c, |(L.message sampleBifurcationPos f i j).2 c| ≤ Mv) :
    |(L.aggregate sampleBifurcationPos f i).1| ≤ (24 * Mv) / 10000 ∧
      ∀ c, |(L.aggregate sampleBifurcationPos f i).2 c| ≤ (8 * Ms) / 100000 := by
  set N := L.neighbors sampleBifurcationPos i; set a := L.vertAttr sampleBifurcationPos i
  set m := fun j ↦ L.message sampleBifurcationPos f i j
  have ha : ∀ c, |a c| ≤ 2 := fun c ↦ by
    change |(L.vertAttr sampleBifurcationPos i) c| ≤ 2
    rw [hvert, scaleMeanDispAttr_def, PiLp.smul_apply, smul_eq_mul, vec3_sum_coord, abs_mul,
      abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))]
    exact card_inv_mul_sum_abs_le _ _ (by norm_num) fun j ↦ bPos_sub_abs_le_two i j c
  have hcard : (N.card : ℝ) ≤ 4 := by exact_mod_cast (Finset.card_le_univ N).trans (by simp)
  rw [mpnn_aggregate_eq, hattr]; refine ⟨?_, fun c ↦ ?_⟩
  · have hs : (∑ j ∈ N, mixedScalarVecAttrProd (1 / 10000) (1 / 100000) (m j ⊗ₜ[ℝ] a)).1 =
        ∑ j ∈ N, (1 / 10000 : ℝ) * ⟪(m j).2, a⟫ := by
      rw [Prod.fst_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
      change (mixedScalarVecAttrProd (1 / 10000) (1 / 100000) (((m j).1, (m j).2) ⊗ₜ[ℝ] a)).1 = _
      rw [mixedScalarVecAttrProd_apply]
    have hle : |∑ j ∈ N, (1 / 10000 : ℝ) * ⟪(m j).2, a⟫| ≤ N.card • ((6 * Mv) / 10000) :=
      (Finset.abs_sum_le_sum_abs _ _).trans <| Finset.sum_le_card_nsmul _ _ _ fun j _ ↦ by
        rw [abs_mul, abs_of_nonneg (by norm_num)]; linarith [vec3_abs_inner_le (m j).2 a (hm2 j) ha]
    rw [hs]; rw [nsmul_eq_mul] at hle; nlinarith [show (0 : ℝ) ≤ (6 * Mv) / 10000 by positivity]
  · have hs : (∑ j ∈ N, mixedScalarVecAttrProd (1 / 10000) (1 / 100000) (m j ⊗ₜ[ℝ] a)).2 c =
        ∑ j ∈ N, ((1 / 100000 : ℝ) * (m j).1) * a c := by
      rw [Prod.snd_sum, vec3_sum_coord]; refine Finset.sum_congr rfl fun j _ ↦ ?_
      change ((mixedScalarVecAttrProd (1 / 10000) (1 / 100000) (((m j).1, (m j).2) ⊗ₜ[ℝ] a)).2) c
        = _; rw [mixedScalarVecAttrProd_apply, PiLp.smul_apply, smul_eq_mul]
    have hle : |∑ j ∈ N, ((1 / 100000 : ℝ) * (m j).1) * a c| ≤ N.card • ((2 * Ms) / 100000) :=
      (Finset.abs_sum_le_sum_abs _ _).trans <| Finset.sum_le_card_nsmul _ _ _ fun j _ ↦ by
        rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num)]
        have h1 : (1 / 100000 : ℝ) * |(m j).1| ≤ (1 / 100000 : ℝ) * Ms := by linarith [hm1 j]
        linarith [mul_le_mul h1 (ha c) (abs_nonneg _) (by positivity)]
    rw [hs]; rw [nsmul_eq_mul] at hle; nlinarith [show (0 : ℝ) ≤ (2 * Ms) / 100000 by positivity]

private lemma abs_exp_dist_mul_le (i j : Fin 4) {x B : ℝ} (hx : |x| ≤ B) :
    |Real.exp (-‖sampleBifurcationPos j - sampleBifurcationPos i‖ ^ 2) * x| ≤ B := by
  have he : |Real.exp (-‖sampleBifurcationPos j - sampleBifurcationPos i‖ ^ 2)| ≤ 1 := by
    rw [abs_of_pos (Real.exp_pos _)]; exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (sq_nonneg _))
  rw [abs_mul]; exact (mul_le_mul he hx (abs_nonneg _) zero_le_one).trans_eq (one_mul B)

private lemma abs_le_of_sub_le {a b d B C : ℝ}
    (hsub : |a - b| ≤ d) (hb : |b| ≤ B) (hBC : B + d ≤ C) : |a| ≤ C := by
  have h := abs_sub_abs_le_abs_sub a b; linarith

private lemma bPos_resnet_step_bound (S : (Fin 4 → Vec3) → Finset (Fin 4))
    (hS : ∀ (g : E3) (p : Fin 4 → Vec3), S (fun k ↦ g (p k)) = S p)
    (f g : Fin 4 → ℝ × Vec3)
    (hg : ∀ i, g i = (mixedResNetSEGNNLayer S hS 3 1 1 1 (1 / 10000) (1 / 100000)).forward
      sampleBifurcationPos f i)
    (Bs Bv Bs' Bv' ev : ℝ)
    (hcond : 0 ≤ Bs ∧ 0 ≤ Bv ∧ (48 * Bv + 48) / 10000 ≤ 1 ∧
      (16 * Bs + 48 * Bv) / 100000 ≤ ev ∧ Bs + 1 ≤ Bs' ∧ Bv + ev ≤ Bv')
    (hf_s : ∀ i, |(f i).1| ≤ Bs) (hf_v : ∀ i c, |(f i).2 c| ≤ Bv) :
    (∀ i, |(g i).1 - (f i).1| ≤ 1 ∧ ∀ c, |(g i).2 c - (f i).2 c| ≤ ev) ∧
      ((∀ i, |(g i).1| ≤ Bs') ∧ ∀ i c, |(g i).2 c| ≤ Bv') := by
  set L := mixedResNetSEGNNLayer S hS 3 1 1 1 (1 / 10000) (1 / 100000)
  have hstep : ∀ i, |(g i).1 - (f i).1| ≤ 1 ∧ ∀ c, |(g i).2 c - (f i).2 c| ≤ ev := fun i ↦ by
    have hm1 : ∀ j, |(L.message sampleBifurcationPos f i j).1| ≤ 2 * Bs + 6 * Bv := fun j ↦ by
      rw [mpnn_message_eq, mixedResNetSEGNNLayer_phiM, mixedResNetSEGNNLayer_edgeAttr,
        relEdgeAttr_def]
      refine abs_exp_dist_mul_le i j ?_; simp only [one_mul]
      exact (abs_add3_le (hf_s i) (hf_s j) (vec3_abs_inner_le (f i).2 _ (hf_v i)
        (bPos_sub_abs_le_two i j))).trans (by linarith)
    have hm2 : ∀ j c, |(L.message sampleBifurcationPos f i j).2 c| ≤ 2 * Bv + 2 := fun j c ↦ by
      rw [mpnn_message_eq, mixedResNetSEGNNLayer_phiM, mixedResNetSEGNNLayer_edgeAttr,
        relEdgeAttr_def, PiLp.smul_apply, smul_eq_mul]
      refine abs_exp_dist_mul_le i j ?_
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, one_mul]
      exact (abs_add3_le (hf_v i c) (hf_v j c) (bPos_sub_abs_le_two i j c)).trans (by linarith)
    have hagg := bPos_mpnn_agg_bound L (scaleBallNeighbors S 3)
      (mixedResNetSEGNNLayer_vertAttr S hS 3 1 1 1 (1 / 10000) (1 / 100000))
      (mixedResNetSEGNNLayer_attrProd S hS 3 1 1 1 (1 / 10000) (1 / 100000))
      f i (by linarith) (by linarith) hm1 hm2
    rw [hg i, mpnn_forward_eq, mixedResNetSEGNNLayer_phiF]
    refine ⟨?_, fun c ↦ ?_⟩
    · simp only [Prod.fst_add, add_sub_cancel_left]; linarith [hagg.1]
    · simp only [Prod.snd_add, PiLp.add_apply, add_sub_cancel_left]; linarith [hagg.2 c]
  exact ⟨hstep, ⟨fun i ↦ abs_le_of_sub_le (hstep i).1 (hf_s i) hcond.2.2.2.2.1,
    fun i c ↦ abs_le_of_sub_le ((hstep i).2 c) (hf_v i c) hcond.2.2.2.2.2⟩⟩

private lemma bPos_skip_step_bound (S : (Fin 4 → Vec3) → Finset (Fin 4))
    (hS : ∀ (g : E3) (p : Fin 4 → Vec3), S (fun k ↦ g (p k)) = S p)
    (wc : ℝ) (hwc : |wc| ≤ 1) (f : Fin 4 → (ℝ × Vec3) × (ℝ × Vec3)) (g : Fin 4 → ℝ × Vec3)
    (hg : ∀ i, g i = (mixedSkipSEGNNLayer S hS 3 1 wc 1 1 (1 / 10000) (1 / 100000)).forward
      sampleBifurcationPos f i)
    (Bs1 Bs2 Bv1 Bv2 Bs' Bv' ev : ℝ)
    (hcond : 0 ≤ Bs1 ∧ 0 ≤ Bs2 ∧ 0 ≤ Bv1 ∧ (24 * Bv1 + 48) / 10000 ≤ 1 ∧
      (8 * Bs1 + 8 * Bs2 + 48 * Bv1) / 100000 ≤ ev ∧
      Bs1 + Bs2 + 1 ≤ Bs' ∧ Bv1 + Bv2 + ev ≤ Bv')
    (hf1_s : ∀ i, |((f i).1).1| ≤ Bs1) (hf2_s : ∀ i, |((f i).2).1| ≤ Bs2)
    (hf1_v : ∀ i c, |((f i).1).2 c| ≤ Bv1) (hf2_v : ∀ i c, |((f i).2).2 c| ≤ Bv2) :
    (∀ i, |(g i).1 - (((f i).1).1 + wc * ((f i).2).1)| ≤ 1 ∧
      ∀ c, |(g i).2 c - (((f i).1).2 c + wc * ((f i).2).2 c)| ≤ ev) ∧
      ((∀ i, |(g i).1| ≤ Bs') ∧ ∀ i c, |(g i).2 c| ≤ Bv') := by
  set L := mixedSkipSEGNNLayer S hS 3 1 wc 1 1 (1 / 10000) (1 / 100000)
  have hstep : ∀ i, |(g i).1 - (((f i).1).1 + wc * ((f i).2).1)| ≤ 1 ∧
      ∀ c, |(g i).2 c - (((f i).1).2 c + wc * ((f i).2).2 c)| ≤ ev := fun i ↦ by
    have hm1 : ∀ j, |(L.message sampleBifurcationPos f i j).1| ≤ Bs1 + Bs2 + 6 * Bv1 := fun j ↦ by
      rw [mpnn_message_eq, mixedSkipSEGNNLayer_phiM, mixedSkipSEGNNLayer_edgeAttr, relEdgeAttr_def]
      refine abs_exp_dist_mul_le i j ?_; simp only [one_mul]
      exact (abs_add3_le (hf1_s i) (hf2_s j) (vec3_abs_inner_le ((f i).1).2 _ (hf1_v i)
        (bPos_sub_abs_le_two i j))).trans (by linarith)
    have hm2 : ∀ j c, |(L.message sampleBifurcationPos f i j).2 c| ≤ Bv1 + 2 := fun j c ↦ by
      rw [mpnn_message_eq, mixedSkipSEGNNLayer_phiM, mixedSkipSEGNNLayer_edgeAttr, relEdgeAttr_def,
        PiLp.smul_apply, smul_eq_mul]
      refine abs_exp_dist_mul_le i j ?_
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, one_mul]
      exact (abs_add_le (((f i).1).2 c) _).trans
        (add_le_add (hf1_v i c) (bPos_sub_abs_le_two i j c))
    have hagg := bPos_mpnn_agg_bound L (scaleBallNeighbors S 3)
      (mixedSkipSEGNNLayer_vertAttr S hS 3 1 wc 1 1 (1 / 10000) (1 / 100000))
      (mixedSkipSEGNNLayer_attrProd S hS 3 1 wc 1 1 (1 / 10000) (1 / 100000))
      f i (by linarith) (by linarith) hm1 hm2
    rw [hg i, mpnn_forward_eq, mixedSkipSEGNNLayer_phiF]
    refine ⟨?_, fun c ↦ ?_⟩
    · simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul, one_mul, add_sub_cancel_left]
      linarith [hagg.1]
    · simp only [Prod.snd_add, Prod.smul_snd, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, one_mul,
        add_sub_cancel_left]; linarith [hagg.2 c]
  refine ⟨hstep, ⟨fun i ↦ abs_le_of_sub_le (hstep i).1 ?_ hcond.2.2.2.2.2.1,
    fun i c ↦ abs_le_of_sub_le ((hstep i).2 c) ?_ hcond.2.2.2.2.2.2⟩⟩
  · have hm : |wc * ((f i).2).1| ≤ Bs2 := (abs_mul wc _).trans_le <|
      (mul_le_mul hwc (hf2_s i) (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
    linarith [abs_add_le (((f i).1).1) (wc * ((f i).2).1), hf1_s i]
  · have hm : |wc * (((f i).2).2 c)| ≤ Bv2 := (abs_mul wc _).trans_le <|
      (mul_le_mul hwc (hf2_v i c) (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
    linarith [abs_add_le (((f i).1).2 c) (wc * (((f i).2).2 c)), hf1_v i c]

private lemma bMesh_pool_stage (p : Fin 4 → Vec3) (S C : Finset (Fin 4)) (hC : C.Nonempty)
    (f g : Fin 4 → ℝ × Vec3) (hg : ∀ q, g q = meanPool p S C hC f q) {Bs Bv : ℝ}
    (hcond : 0 ≤ Bs ∧ 0 ≤ Bv) (hs : ∀ i, |(f i).1| ≤ Bs) (hv : ∀ i c, |(f i).2 c| ≤ Bv) :
    (∀ q, |(g q).1| ≤ Bs) ∧ ∀ q c, |(g q).2 c| ≤ Bv := by
  refine ⟨fun q ↦ ?_, fun q c ↦ ?_⟩ <;> rw [hg q, meanPool_eq_sum]
  · rw [Prod.smul_fst, Prod.fst_sum, smul_eq_mul, abs_mul,
      abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))]
    exact card_inv_mul_sum_abs_le _ _ hcond.1 hs
  · rw [Prod.smul_snd, Prod.snd_sum, PiLp.smul_apply, smul_eq_mul, vec3_sum_coord, abs_mul,
      abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))]
    exact card_inv_mul_sum_abs_le _ _ hcond.2 fun i ↦ hv i c

private lemma bMesh_up_stage (p : Fin 4 → Vec3) (C : Finset (Fin 4)) (hC : C.Nonempty)
    (fs fc : Fin 4 → ℝ × Vec3) (g : Fin 4 → (ℝ × Vec3) × (ℝ × Vec3))
    (hg : ∀ i, g i = copyAndCat p C hC fs fc i) {Bs1 Bs2 Bv1 Bv2 : ℝ}
    (h1s : ∀ i, |(fs i).1| ≤ Bs1) (h2s : ∀ i, |(fc i).1| ≤ Bs2)
    (h1v : ∀ i c, |(fs i).2 c| ≤ Bv1) (h2v : ∀ i c, |(fc i).2 c| ≤ Bv2) :
    (∀ i, |((g i).1).1| ≤ Bs1) ∧ (∀ i, |((g i).2).1| ≤ Bs2) ∧
      (∀ i c, |((g i).1).2 c| ≤ Bv1) ∧ (∀ i c, |((g i).2).2 c| ≤ Bv2) :=
  ⟨fun i ↦ by rw [hg i, copyAndCat_apply]; exact h1s i,
   fun i ↦ by rw [hg i, copyAndCat_apply]; exact h2s _,
   fun i c ↦ by rw [hg i, copyAndCat_apply]; exact h1v i c,
   fun i c ↦ by rw [hg i, copyAndCat_apply]; exact h2v _ c⟩

/-! ### Stage-by-Stage Witness Evaluation on `sampleBifurcationSEGNN wc` -/

private lemma bPos_predict_coord_eq (wc : ℝ) (M : ArteryMesh 4) (i : Fin 4) (c : Fin 3) :
    (sampleBifurcationSEGNN wc).predict M i c =
      (1 + ((sampleBifurcationSEGNN wc).dec0bFeatures M i).1) ^ 2 *
        ((sampleBifurcationSEGNN wc).dec0bFeatures M i).2 c := by
  rw [MultiScaleSEGNN.predict_apply, sampleBifurcationSEGNN_outTensorProd2, mixedOutLayer2_apply,
    MultiScaleSEGNN.out1Features_apply, sampleBifurcationSEGNN_outTensorProd1, mixedOutLayer1_apply]
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring

private lemma bMesh_dec0b_bounds (wc : ℝ) (hwc : wc = 0 ∨ wc = 1) :
    let G := sampleBifurcationSEGNN wc; let M := sampleBifurcationMesh
    let s := (G.dec0bFeatures M 0).1; let v1 := (G.dec0bFeatures M 0).2 1
    (wc = 1 → 289 ≤ s ∧ s ≤ 311 ∧ (33 / 10 : ℝ) ≤ v1 ∧ v1 ≤ 87 / 10) ∧
      (wc = 0 → 194 ≤ s ∧ s ≤ 206 ∧ (28 / 10 : ℝ) ≤ v1 ∧ v1 ≤ 62 / 10) := by
  intro G M s v1
  have hinit := bMesh_init_bounds wc
  have hi0 := bMesh_init_at_le_one wc 0 (Or.inl rfl)
  have hi1 := bMesh_init_at_le_one wc 1 (Or.inr rfl)
  have henc0 := bPos_resnet_step_bound _ _ (G.initFeatures M) (G.enc0Features M)
    (fun i ↦ by rw [G.enc0Features_apply, sampleBifurcationSEGNN_encLayer0, bMesh_pos])
    1000 6 1001 7 (1 / 5) (by norm_num) hinit.1 hinit.2
  have h0s := abs_le.mp (henc0.1 0).1; have h0v := abs_le.mp ((henc0.1 0).2 1)
  have h1s := abs_le.mp (henc0.1 1).1; have h1v := abs_le.mp ((henc0.1 1).2 1)
  rw [hi0.1] at h0s; rw [hi0.2, ite_eq_left_iff.mpr fun h ↦ absurd rfl h] at h0v
  rw [hi1.1] at h1s; rw [hi1.2, ite_eq_right_iff.mpr fun h ↦ absurd h (by decide)] at h1v
  have hpool1_bd := bMesh_pool_stage M.pos (G.hierarchy.V0 M.pos) (G.hierarchy.V1 M.pos)
    (G.hierarchy.V1_nonempty M.pos) (G.enc0Features M) (G.pool1Features M)
    (G.pool1Features_apply M) (Bs := 1001) (Bv := 7) (by norm_num) henc0.2.1 henc0.2.2
  have hp1 : G.pool1Features M 0 = ((2 : ℝ)⁻¹) • (G.enc0Features M 0 + G.enc0Features M 1) := by
    rw [G.pool1Features_apply, bMesh_pos,
      meanPool_congr_sets sampleBifurcationPos (by rw [sampleBifurcationSEGNN_hierarchy, bH_V0])
        (by rw [sampleBifurcationSEGNN_hierarchy, bH_V1]) _ (by decide) _ 0, meanPool_eq_sum,
      poolingCluster_congr_sets sampleBifurcationPos rfl rfl (by decide) (by decide) 0,
      bPos_cluster01_0, show ({0, 1} : Finset (Fin 4)).card = 2 by decide,
      Finset.sum_pair (by decide)]; norm_num
  have henc1 := bPos_resnet_step_bound _ _ (G.pool1Features M) (G.enc1Features M)
    (fun i ↦ by rw [G.enc1Features_apply, sampleBifurcationSEGNN_encLayer1, bMesh_pos])
    1001 7 1002 8 (1 / 5) (by norm_num) hpool1_bd.1 hpool1_bd.2
  have he1s := abs_le.mp (henc1.1 0).1; have he1v := abs_le.mp ((henc1.1 0).2 1)
  have hpool2_bd := bMesh_pool_stage M.pos (G.hierarchy.V1 M.pos) (G.hierarchy.V2 M.pos)
    (G.hierarchy.V2_nonempty M.pos) (G.enc1Features M) (G.pool2Features M)
    (G.pool2Features_apply M) (Bs := 1002) (Bv := 8) (by norm_num) henc1.2.1 henc1.2.2
  have hpool2_0 : G.pool2Features M 0 = G.enc1Features M 0 := by
    rw [G.pool2Features_apply, bMesh_pos,
      meanPool_congr_sets sampleBifurcationPos (by rw [sampleBifurcationSEGNN_hierarchy, bH_V1])
        (by rw [sampleBifurcationSEGNN_hierarchy, bH_V2]) _ (by decide) _ 0, meanPool_eq_sum,
      poolingCluster_congr_sets sampleBifurcationPos rfl rfl (by decide) (by decide) 0,
      bPos_cluster12_0, Finset.card_singleton, Nat.cast_one, inv_one, one_smul,
      Finset.sum_singleton]
  have hbot1 := bPos_resnet_step_bound _ _ (G.pool2Features M) (G.bot1Features M)
    (fun i ↦ by rw [G.bot1Features_apply, sampleBifurcationSEGNN_botLayer1, bMesh_pos])
    1002 8 1003 9 (1 / 5) (by norm_num) hpool2_bd.1 hpool2_bd.2
  have hbot2 := bPos_resnet_step_bound _ _ (G.bot1Features M) (G.bot2Features M)
    (fun i ↦ by rw [G.bot2Features_apply, sampleBifurcationSEGNN_botLayer2, bMesh_pos])
    1003 9 1004 10 (1 / 5) (by norm_num) hbot1.2.1 hbot1.2.2
  have hbot := bPos_resnet_step_bound _ _ (G.bot2Features M) (G.botFeatures M)
    (fun i ↦ by rw [G.botFeatures_apply, sampleBifurcationSEGNN_botLayer3, bMesh_pos])
    1004 10 1005 11 (1 / 5) (by norm_num) hbot2.2.1 hbot2.2.2
  have hs1 := abs_le.mp (hbot1.1 0).1; have hs2 := abs_le.mp (hbot2.1 0).1
  have hs3 := abs_le.mp (hbot.1 0).1; have hv1 := abs_le.mp ((hbot1.1 0).2 1)
  have hv2 := abs_le.mp ((hbot2.1 0).2 1); have hv3 := abs_le.mp ((hbot.1 0).2 1)
  rw [hpool2_0] at hs1 hv1
  have hup1_0 : G.up1Features M 0 = (G.enc1Features M 0, G.botFeatures M 0) := by
    rw [G.up1Features_apply, bMesh_pos, copyAndCat_congr_set sampleBifurcationPos
        (by rw [sampleBifurcationSEGNN_hierarchy, bH_V2]) _ (by decide), copyAndCat_apply,
      poolingTargetIdx_self_of_injOn (by decide) (bPos_injOn _) (by decide)]
  have hup1_bd := bMesh_up_stage M.pos (G.hierarchy.V2 M.pos) (G.hierarchy.V2_nonempty M.pos)
    (G.enc1Features M) (G.botFeatures M) (G.up1Features M) (G.up1Features_apply M)
    henc1.2.1 hbot.2.1 henc1.2.2 hbot.2.2
  have hwc_abs : |wc| ≤ 1 := by rcases hwc with rfl | rfl <;> norm_num
  have hdec1 := bPos_skip_step_bound _ _ wc hwc_abs (G.up1Features M) (G.dec1Features M)
    (fun i ↦ by rw [G.dec1Features_apply, sampleBifurcationSEGNN_decLayer1, bMesh_pos])
    1002 1005 8 11 2008 20 (1 / 5) (by norm_num) hup1_bd.1 hup1_bd.2.1 hup1_bd.2.2.1 hup1_bd.2.2.2
  have hup0_0 : G.up0Features M 0 = (G.enc0Features M 0, G.dec1Features M 0) := by
    rw [G.up0Features_apply, bMesh_pos, copyAndCat_congr_set sampleBifurcationPos
        (by rw [sampleBifurcationSEGNN_hierarchy, bH_V1]) _ (by decide), copyAndCat_apply,
      poolingTargetIdx_self_of_injOn (by decide) (bPos_injOn _) (by decide)]
  have hup0_bd := bMesh_up_stage M.pos (G.hierarchy.V1 M.pos) (G.hierarchy.V1_nonempty M.pos)
    (G.enc0Features M) (G.dec1Features M) (G.up0Features M) (G.up0Features_apply M)
    henc0.2.1 hdec1.2.1 henc0.2.2 hdec1.2.2
  have hdec0a := bPos_skip_step_bound _ _ 1 (by norm_num) (G.up0Features M) (G.dec0aFeatures M)
    (fun i ↦ by rw [G.dec0aFeatures_apply, sampleBifurcationSEGNN_decLayer0a, bMesh_pos])
    1001 2008 7 20 3010 28 (2 / 5) (by norm_num) hup0_bd.1 hup0_bd.2.1 hup0_bd.2.2.1 hup0_bd.2.2.2
  have hdec0b := bPos_resnet_step_bound _ _ (G.dec0aFeatures M) (G.dec0bFeatures M)
    (fun i ↦ by rw [G.dec0bFeatures_apply, sampleBifurcationSEGNN_decLayer0b, bMesh_pos])
    3010 28 3011 29 (1 / 2) (by norm_num) hdec0a.2.1 hdec0a.2.2
  have hd1s := abs_le.mp (hdec1.1 0).1; have hd1v := abs_le.mp ((hdec1.1 0).2 1)
  have h0as := abs_le.mp (hdec0a.1 0).1; have h0av := abs_le.mp ((hdec0a.1 0).2 1)
  have h0bs := abs_le.mp (hdec0b.1 0).1; have h0bv := abs_le.mp ((hdec0b.1 0).2 1)
  rw [hup1_0] at hd1s hd1v; rw [hup0_0] at h0as h0av; rw [hp1] at he1s he1v
  simp only [Prod.smul_fst, Prod.fst_add, Prod.smul_snd, Prod.snd_add, PiLp.smul_apply,
    PiLp.add_apply, smul_eq_mul] at he1s he1v
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩ <;> subst h <;>
    exact ⟨by linarith, by linarith, by linarith, by linarith⟩

/-- At vertex `0`, `sampleBifurcationSEGNN 1` produces a strictly nonzero predicted velocity
vector on `sampleBifurcationMesh`. -/
theorem sampleBifurcationSEGNN_predict_ne_zero :
    (sampleBifurcationSEGNN 1).predict sampleBifurcationMesh 0 ≠ 0 := by
  have hbd := (bMesh_dec0b_bounds 1 (Or.inr rfl)).1 rfl
  intro hz; have hc1 := congrFun (congrArg WithLp.ofLp hz) 1
  change (sampleBifurcationSEGNN 1).predict sampleBifurcationMesh 0 1 = 0 at hc1
  rw [bPos_predict_coord_eq] at hc1; nlinarith [hbd.1, hbd.2.2.1]

/-- Varying the coarse skip weight `wc` from `0` to `1` strictly changes the predicted velocity at
vertex `0`, confirming the bottleneck and skip branches are genuinely active. -/
theorem sampleBifurcationSEGNN_coarse_branch_active :
    (sampleBifurcationSEGNN 1).predict sampleBifurcationMesh 0 ≠
      (sampleBifurcationSEGNN 0).predict sampleBifurcationMesh 0 := by
  have h1 := (bMesh_dec0b_bounds 1 (Or.inr rfl)).1 rfl
  have h0 := (bMesh_dec0b_bounds 0 (Or.inl rfl)).2 rfl
  intro heq; have hc1 := congrFun (congrArg WithLp.ofLp heq) 1
  change (sampleBifurcationSEGNN 1).predict sampleBifurcationMesh 0 1 =
    (sampleBifurcationSEGNN 0).predict sampleBifurcationMesh 0 1 at hc1
  rw [bPos_predict_coord_eq, bPos_predict_coord_eq] at hc1
  have hs1 : (290 : ℝ) ^ 2 ≤
      (1 + ((sampleBifurcationSEGNN 1).dec0bFeatures sampleBifurcationMesh 0).1) ^ 2 := by
    nlinarith [h1.1]
  have hs0 : (1 + ((sampleBifurcationSEGNN 0).dec0bFeatures sampleBifurcationMesh 0).1) ^ 2 ≤
      (207 : ℝ) ^ 2 := by nlinarith [h0.1, h0.2.1]
  nlinarith [h1.2.2.1, h0.2.2.1, h0.2.2.2]

end Papers.arxiv_2302_08780
