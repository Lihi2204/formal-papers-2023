module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Henry-Louis de Kergorlay and Desmond John Higham, "Connectivity of Random Geometric Hypergraphs",
arXiv:2309.09305 (v1), https://arxiv.org/abs/2309.09305. Original paper copyright (c) 2023 the
authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original authors
is implied. See README.md. -/

public import Papers.arxiv_2309_09305.HypergraphModel
public import Papers.arxiv_2309_09305.LipschitzCubeCover

/-!
# Counterexamples for Statement Discrepancies in `arXiv:2309.09305v1`

This module formalizes a general convex-domain Lipschitz regularity criterion and three families
of concrete Euclidean counterexamples witnessing statement discrepancies in Section 3 of
de Kergorlay and Higham, *Connectivity of Random Geometric Hypergraphs* (`arXiv:2309.09305v1`).

## Main declarations

- **Convex bounded open Lipschitz regularity**:
  - `MeasureTheory.hasLipschitzBoundary_of_convex_ball`,
    `MeasureTheory.hasLipschitzBoundary_of_convex`,
    `MeasureTheory.isBoundedLipschitzDomain_of_convex`.
- **Erratum 1 (interior cells $Q_{i,n}$ empty deep inside $D$)**:
  - `MeasureTheory.ballUniformDensity`, `MeasureTheory.ballUniformDensity_def`,
    `MeasureTheory.ballUniformDensity_apply`,
    `MeasureTheory.continuous_ballUniformDensity`, `MeasureTheory.ballUniformDensity_pos`,
    `MeasureTheory.ballUniformDensity_bounded`, `MeasureTheory.setIntegral_ballUniformDensity`,
    `MeasureTheory.instIsProbabilityMeasureDensityMeasureBallUniform`,
    `MeasureTheory.isProbabilityMeasure_densityMeasure_ballUniformDensity`.
  - `MeasureTheory.zero_mem_interiorCubeFinset_unitBall`,
    `MeasureTheory.gridAdj_zero_mem_interiorCubeIndices_unitBall`,
    `MeasureTheory.paperCell_unitBall_zero_eq_empty`,
    `MeasureTheory.densityMeasure_paperCell_unitBall_zero`,
    `MeasureTheory.densityMeasure_real_gridCube_unitBall_zero`,
    `MeasureTheory.densityMeasure_paperCell_lt_gridCube_unitBall_zero`.
  - `ProbabilityTheory.erratum1_coverageEvent_eq_empty`,
    `ProbabilityTheory.erratum1_poisson_coverage_prob_eventually_zero`,
    `ProbabilityTheory.erratum1_eventual_coverage_eq_empty`,
    `ProbabilityTheory.erratum1_explicit_sequence_counterexample`.
- **Erratum 2a (boundary wedge corners missed even with $C_{i,n}$ restored)**:
  - `MeasureTheory.wedgeDomain`, `MeasureTheory.wedgeDomain_def`,
    `MeasureTheory.mem_wedgeDomain`, `MeasureTheory.isOpen_wedgeDomain`,
    `MeasureTheory.wedgeDomain_nonempty`, `MeasureTheory.isBounded_wedgeDomain`,
    `MeasureTheory.convex_wedgeDomain`, `MeasureTheory.isConnected_wedgeDomain`,
    `MeasureTheory.isBoundedLipschitzDomain_wedgeDomain`.
  - `MeasureTheory.nat_le_second_of_mem_interiorCubeIndices_wedgeDomain`,
    `MeasureTheory.le_second_of_mem_paperCellWithCenter_wedgeDomain`,
    `MeasureTheory.erratum2a_wedge4_uncovered`,
    `MeasureTheory.erratum2a_wedge10_ball_cover_counterexample`.
- **Erratum 2b (grid-adjacency disconnectedness of $S_n$)**:
  - `MeasureTheory.obliqueTriangle`, `MeasureTheory.obliqueTriangle_def`,
    `MeasureTheory.mem_obliqueTriangle`, `MeasureTheory.isOpen_obliqueTriangle`,
    `MeasureTheory.obliqueTriangle_nonempty`, `MeasureTheory.isBounded_obliqueTriangle`,
    `MeasureTheory.convex_obliqueTriangle`, `MeasureTheory.isConnected_obliqueTriangle`,
    `MeasureTheory.isBoundedLipschitzDomain_obliqueTriangle`.
  - `SimpleGraph.gridAdjGraph`, `SimpleGraph.gridAdjGraph_def`,
    `SimpleGraph.gridAdjGraph_adj`,
    `MeasureTheory.i1_mem_interiorCubeFinset_obliqueTriangle`,
    `MeasureTheory.i2_mem_interiorCubeFinset_obliqueTriangle`,
    `MeasureTheory.not_gridAdj_i1_of_mem_interiorCubeFinset_obliqueTriangle`,
    `MeasureTheory.not_connected_gridAdjGraph_obliqueTriangle`,
    `MeasureTheory.exists_not_connected_gridAdjGraph_obliqueTriangle`.

## Source correspondence

- `RandomGeomHypergraph.tex` (`arXiv:2309.09305v1`, Section 3):
  - Lines 372–375, 387, `\label{lemma: existence weak version}`,
    `\label{lemma: existence strong version}`: Erratum 1 counterexamples on `ball 0 1`.
  - Line 423: Erratum 2a counterexamples on `wedgeDomain 4` and `wedgeDomain 10`.
  - Line 473: Erratum 2b counterexamples on `obliqueTriangle` and `SimpleGraph.gridAdjGraph`.

-/

@[expose] public section

noncomputable section

open Metric Set Filter MeasureTheory
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2309_09305

namespace MeasureTheory

/-! ### 1. Convex Bounded Open Domains Have Uniformly Lipschitz Boundaries -/

section ConvexLipschitz

private lemma euclideanSplitJoin_zero_zero (d : ℕ) :
    @euclideanSplitJoin d 0 0 = 0 := by
  ext i; rw [euclideanSplitJoin_apply, PiLp.zero_apply]; split_ifs <;> rfl

private lemma smul_euclideanSplitJoin {d : ℕ} (c : ℝ)
    (u : EuclideanSpace ℝ (Fin (d - 1))) (s : ℝ) :
    c • @euclideanSplitJoin d u s = @euclideanSplitJoin d (c • u) (c * s) := by
  ext i; simp only [PiLp.smul_apply, smul_eq_mul, euclideanSplitJoin_apply]; split_ifs <;> rfl

private lemma smul_euclideanSplitJoin_add_smul {d : ℕ} (a b : ℝ)
    (u v : EuclideanSpace ℝ (Fin (d - 1))) (s t : ℝ) :
    a • @euclideanSplitJoin d u s + b • @euclideanSplitJoin d v t =
      @euclideanSplitJoin d (a • u + b • v) (a * s + b * t) := by
  ext i; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, euclideanSplitJoin_apply]
  split_ifs <;> ring

private lemma euclideanSplitJoin_sub_euclideanSplitJoin {d : ℕ}
    (u v : EuclideanSpace ℝ (Fin (d - 1))) (s t : ℝ) :
    @euclideanSplitJoin d u s - @euclideanSplitJoin d v t =
      @euclideanSplitJoin d (u - v) (s - t) := by
  ext i; simp only [PiLp.sub_apply, euclideanSplitJoin_apply]; split_ifs <;> simp

private lemma convex_cylinder_ball_mem {d : ℕ} (hd : 0 < d) {L ρ r₀ : ℝ}
    (hr₀ : r₀ < ρ / 4) (hρ : 0 < ρ) {y' : EuclideanSpace ℝ (Fin (d - 1))}
    (hy' : y' ∈ closedBall (0 : EuclideanSpace ℝ (Fin (d - 1))) r₀) :
    @euclideanSplitJoin d y' L ∈ ball (@euclideanSplitJoin d 0 L) ρ := by
  rw [mem_ball, dist_eq_norm, show @euclideanSplitJoin d y' L - @euclideanSplitJoin d 0 L =
      @euclideanSplitJoin d y' 0 from by
    rw [euclideanSplitJoin_sub_euclideanSplitJoin, sub_zero, sub_self],
    ← sq_lt_sq₀ (norm_nonneg _) hρ.le, norm_sq_euclideanSplitJoin hd, zero_pow two_ne_zero,
    add_zero, sq_lt_sq₀ (norm_nonneg _) hρ.le]
  linarith [mem_closedBall_zero_iff.mp hy', hr₀, hρ]

private lemma convex_cylinder_bddBelow {d : ℕ} (hd : 0 < d)
    {D' : Set (EuclideanSpace ℝ (Fin d))} {L R : ℝ} (hR_nn : 0 ≤ R)
    (hD'_closedBall : D' ⊆ closedBall (@euclideanSplitJoin d 0 L) R)
    (y' : EuclideanSpace ℝ (Fin (d - 1))) :
    BddBelow {t : ℝ | @euclideanSplitJoin d y' t ∈ D'} := by
  refine ⟨L - R, fun t ht ↦ ?_⟩
  have hdiff : @euclideanSplitJoin d y' t - @euclideanSplitJoin d 0 L =
      @euclideanSplitJoin d y' (t - L) := by
    rw [euclideanSplitJoin_sub_euclideanSplitJoin, sub_zero]
  have hsq : |t - L| ^ 2 ≤ R ^ 2 := by
    calc |t - L| ^ 2 = (t - L) ^ 2 := sq_abs _
      _ ≤ ‖y'‖ ^ 2 + (t - L) ^ 2 := le_add_of_nonneg_left (sq_nonneg _)
      _ = dist (@euclideanSplitJoin d y' t) (@euclideanSplitJoin d 0 L) ^ 2 := by
        rw [dist_eq_norm, hdiff, norm_sq_euclideanSplitJoin hd]
      _ ≤ R ^ 2 := (sq_le_sq₀ dist_nonneg hR_nn).mpr (mem_closedBall.mp (hD'_closedBall ht))
  linarith [(abs_le.mp ((sq_le_sq₀ (abs_nonneg _) hR_nn).mp hsq)).1]

private lemma convex_cylinder_profile_zero {d : ℕ} (hd : 0 < d)
    {D' : Set (EuclideanSpace ℝ (Fin d))} {L ρ r₀ : ℝ}
    (hL_pos : 0 < L) (hρ : 0 < ρ) (hr₀_pos : 0 < r₀) (hr₀_qtr : r₀ < ρ / 4)
    (hD'_conv : Convex ℝ D') (h0_fr : (0 : EuclideanSpace ℝ (Fin d)) ∈ frontier D')
    (h0_not : (0 : EuclideanSpace ℝ (Fin d)) ∉ D')
    (hball_D' : ball (@euclideanSplitJoin d 0 L) ρ ⊆ D')
    (hball_int : ball (@euclideanSplitJoin d 0 L) ρ ⊆ interior D')
    (hS_bdd : BddBelow {t : ℝ | @euclideanSplitJoin d 0 t ∈ D'}) :
    sInf {t : ℝ | @euclideanSplitJoin d 0 t ∈ D'} = 0 := by
  let q : EuclideanSpace ℝ (Fin d) := @euclideanSplitJoin d 0 L
  have hS0_ne : {t : ℝ | @euclideanSplitJoin d 0 t ∈ D'}.Nonempty :=
    ⟨L, hball_D' (convex_cylinder_ball_mem hd hr₀_qtr hρ (mem_closedBall_self hr₀_pos.le))⟩
  have hlo : 0 ≤ sInf {t : ℝ | @euclideanSplitJoin d 0 t ∈ D'} :=
    le_csInf hS0_ne fun t ht ↦ by
      by_contra! ht_neg
      have hne : L - t ≠ 0 := by linarith
      have h0_seg : (0 : EuclideanSpace ℝ (Fin d)) =
          (L / (L - t)) • @euclideanSplitJoin d 0 t + ((-t) / (L - t)) • q := by
        dsimp only [q]
        rw [smul_euclideanSplitJoin_add_smul, smul_zero, smul_zero, add_zero,
          show L / (L - t) * t + (-t) / (L - t) * L = 0 by field_simp; ring,
          euclideanSplitJoin_zero_zero]
      exact h0_not (interior_subset (h0_seg ▸ hD'_conv.combo_self_interior_mem_interior ht
        (hball_int (mem_ball_self hρ)) (div_pos hL_pos (by linarith)).le
        (div_pos (by linarith) (by linarith)) (by field_simp; ring)))
  have hhi : sInf {t : ℝ | @euclideanSplitJoin d 0 t ∈ D'} ≤ 0 :=
    le_of_forall_pos_le_add fun ε hε ↦ by
      let α : ℝ := min (1 / 2) (ε / (2 * L))
      have hα_pos : 0 < α := lt_min (by norm_num) (div_pos hε (by positivity))
      have hα_mem : @euclideanSplitJoin d 0 (α * L) ∈ D' := interior_subset
        ((show @euclideanSplitJoin d 0 (α * L) =
            (1 - α) • (0 : EuclideanSpace ℝ (Fin d)) + α • q from by
          dsimp only [q]; rw [smul_zero, zero_add, smul_euclideanSplitJoin, smul_zero]) ▸
          hD'_conv.combo_closure_interior_mem_interior h0_fr.1 (hball_int (mem_ball_self hρ))
            (by linarith [min_le_left (1 / 2) (ε / (2 * L))]) hα_pos (by ring))
      have hαL : α * L ≤ ε / 2 :=
        (mul_le_mul_of_nonneg_right (min_le_right _ _) hL_pos.le).trans_eq (by field_simp)
      linarith [csInf_le hS_bdd hα_mem]
  exact le_antisymm hhi hlo

private lemma convex_cylinder_profile_lipschitz {d : ℕ} (hd : 0 < d)
    {D' : Set (EuclideanSpace ℝ (Fin d))} {L ρ R r₀ M : ℝ}
    (hρ : 0 < ρ) (hR_nn : 0 ≤ R) (hr₀_qtr : r₀ < ρ / 4) (hM_pos : 0 < M)
    (hM_eq : M = 4 * R / ρ + 1) (hD'_conv : Convex ℝ D')
    (hball_D' : ball (@euclideanSplitJoin d 0 L) ρ ⊆ D')
    (hD'_closedBall : D' ⊆ closedBall (@euclideanSplitJoin d 0 L) R)
    (hS_ne : ∀ y' ∈ closedBall (0 : EuclideanSpace ℝ (Fin (d - 1))) r₀,
      {t : ℝ | @euclideanSplitJoin d y' t ∈ D'}.Nonempty)
    (hS_bdd : ∀ y' : EuclideanSpace ℝ (Fin (d - 1)),
      BddBelow {t : ℝ | @euclideanSplitJoin d y' t ∈ D'}) :
    LipschitzOnWith M.toNNReal
      (fun y' ↦ sInf {t : ℝ | @euclideanSplitJoin d y' t ∈ D'}) (closedBall 0 r₀) := by
  let S : EuclideanSpace ℝ (Fin (d - 1)) → Set ℝ := fun y' ↦
    {t : ℝ | @euclideanSplitJoin d y' t ∈ D'}
  let ψ_raw : EuclideanSpace ℝ (Fin (d - 1)) → ℝ := fun y' ↦ sInf (S y')
  let q : EuclideanSpace ℝ (Fin d) := @euclideanSplitJoin d 0 L
  refine LipschitzOnWith.of_dist_le_mul fun a ha b hb ↦ ?_
  rw [Real.dist_eq, dist_eq_norm, Real.coe_toNNReal M hM_pos.le]
  have hone_side : ∀ u ∈ closedBall (0 : EuclideanSpace ℝ (Fin (d - 1))) r₀,
      ∀ v ∈ closedBall (0 : EuclideanSpace ℝ (Fin (d - 1))) r₀,
        ψ_raw v ≤ ψ_raw u + M * ‖u - v‖ := by
    intro u hu v hv
    by_cases huv : u = v
    · subst huv; simp
    set δ : ℝ := ‖u - v‖
    have hδ_pos : 0 < δ := norm_pos_iff.mpr (sub_ne_zero.mpr huv)
    have hδ_le : δ ≤ 2 * r₀ := by
      rw [mem_closedBall_zero_iff] at hu hv; linarith [norm_sub_le u v]
    let lam : ℝ := 2 * δ / ρ
    have hlam_pos : 0 < lam := div_pos (by positivity) hρ
    have hlam_lt_one : lam < 1 := by
      dsimp only [lam]; rw [div_lt_one hρ]; linarith [hr₀_qtr]
    let w' : EuclideanSpace ℝ (Fin (d - 1)) := u + lam⁻¹ • (v - u)
    have hw'_norm : ‖w'‖ < ρ := by
      have h1 : ‖lam⁻¹ • (v - u)‖ = ρ / 2 := by
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hlam_pos.le), norm_sub_rev]
        dsimp only [lam]; change (2 * δ / ρ)⁻¹ * δ = ρ / 2; field_simp
      linarith [norm_add_le u (lam⁻¹ • (v - u)), mem_closedBall_zero_iff.mp hu, hr₀_qtr]
    let w : EuclideanSpace ℝ (Fin d) := @euclideanSplitJoin d w' L
    have hw_D' : w ∈ D' := hball_D' (by
      rw [mem_ball, dist_eq_norm, show w - q = @euclideanSplitJoin d w' 0 from by
        dsimp only [w, q]; rw [euclideanSplitJoin_sub_euclideanSplitJoin, sub_zero, sub_self],
        ← sq_lt_sq₀ (norm_nonneg _) hρ.le, norm_sq_euclideanSplitJoin hd, zero_pow two_ne_zero,
        add_zero, sq_lt_sq₀ (norm_nonneg _) hρ.le]
      exact hw'_norm)
    have hle_t : ∀ t ∈ S u, ψ_raw v ≤ t + M * δ := fun t ht ↦ by
      have hcombo_D' : (1 - lam) • @euclideanSplitJoin d u t + lam • w ∈ D' :=
        hD'_conv ht hw_D' (by linarith) hlam_pos.le (by ring)
      have htan_eq : (1 - lam) • u + lam • w' = v := by
        dsimp only [w']; rw [smul_add, smul_smul, mul_inv_cancel₀ hlam_pos.ne', one_smul]; module
      have hsplit_eq : (1 - lam) • @euclideanSplitJoin d u t + lam • w =
          @euclideanSplitJoin d v ((1 - lam) * t + lam * L) := by
        dsimp only [w]; rw [smul_euclideanSplitJoin_add_smul, htan_eq]
      rw [hsplit_eq] at hcombo_D'
      have hLt_le : L - t ≤ R := by
        have hdiff : @euclideanSplitJoin d u t - q = @euclideanSplitJoin d u (t - L) := by
          dsimp only [q]; rw [euclideanSplitJoin_sub_euclideanSplitJoin, sub_zero]
        have hsq : |L - t| ^ 2 ≤ R ^ 2 := by
          calc |L - t| ^ 2 = (L - t) ^ 2 := sq_abs _
            _ = (t - L) ^ 2 := by ring
            _ ≤ ‖u‖ ^ 2 + (t - L) ^ 2 := le_add_of_nonneg_left (sq_nonneg _)
            _ = dist (@euclideanSplitJoin d u t) q ^ 2 := by
              rw [dist_eq_norm, hdiff, norm_sq_euclideanSplitJoin hd]
            _ ≤ R ^ 2 := (sq_le_sq₀ dist_nonneg hR_nn).mpr (mem_closedBall.mp (hD'_closedBall ht))
        exact (le_abs_self _).trans ((sq_le_sq₀ (abs_nonneg _) hR_nn).mp hsq)
      have hlam_bd : lam * (L - t) ≤ M * δ := by
        calc lam * (L - t) ≤ lam * R := mul_le_mul_of_nonneg_left hLt_le hlam_pos.le
          _ = (2 * (R / ρ)) * δ := by dsimp only [lam]; ring
          _ ≤ (4 * (R / ρ) + 1) * δ :=
            mul_le_mul_of_nonneg_right (by linarith [div_nonneg hR_nn hρ.le]) hδ_pos.le
          _ = M * δ := by rw [hM_eq]; ring
      linarith [csInf_le (hS_bdd v) hcombo_D']
    have hcs : ψ_raw v - M * δ ≤ ψ_raw u :=
      le_csInf (hS_ne u hu) fun t ht ↦ by linarith [hle_t t ht]
    linarith
  exact abs_le.mpr ⟨by have h := hone_side a ha b hb; linarith,
    by have h := hone_side b hb a ha; rw [norm_sub_rev] at h; linarith⟩

private lemma convex_cylinder_in_iff {d : ℕ} (hd : 0 < d)
    {D' : Set (EuclideanSpace ℝ (Fin d))} {L ρ r₀ M : ℝ}
    (hρ : 0 < ρ) (hρ_le_L : ρ ≤ L) (hr₀_qtr : r₀ < ρ / 4) (hcyl_vert : (2 * M + 2) * r₀ = ρ / 4)
    (hD'_open : IsOpen D') (hD'_conv : Convex ℝ D')
    (hball_int : ball (@euclideanSplitJoin d 0 L) ρ ⊆ interior D')
    (hS_ne : ∀ y' ∈ closedBall (0 : EuclideanSpace ℝ (Fin (d - 1))) r₀,
      {t : ℝ | @euclideanSplitJoin d y' t ∈ D'}.Nonempty)
    (hS_bdd : ∀ y' : EuclideanSpace ℝ (Fin (d - 1)),
      BddBelow {t : ℝ | @euclideanSplitJoin d y' t ∈ D'})
    {ψ : EuclideanSpace ℝ (Fin (d - 1)) → ℝ}
    (hψ_eq : ∀ y' ∈ closedBall (0 : EuclideanSpace ℝ (Fin (d - 1))) r₀,
      sInf {t : ℝ | @euclideanSplitJoin d y' t ∈ D'} = ψ y')
    {y : EuclideanSpace ℝ (Fin d)} (hy : y ∈ boundaryCylinder d r₀ M) :
    y ∈ D' ↔ ψ (tangentialCoord y) < verticalCoord y := by
  rcases mem_boundaryCylinder.mp hy with ⟨hy_tan, hy_vert⟩
  let y' := tangentialCoord y; let t := verticalCoord y
  have hy_split : y = @euclideanSplitJoin d y' t :=
    (euclideanSplitJoin_tangentialCoord_verticalCoord y).symm
  have hy'_mem : y' ∈ closedBall (0 : EuclideanSpace ℝ (Fin (d - 1))) r₀ :=
    mem_closedBall_zero_iff.mpr hy_tan.le
  have hψ_y' : ψ y' = sInf {s : ℝ | @euclideanSplitJoin d y' s ∈ D'} := (hψ_eq y' hy'_mem).symm
  have ht_lt_L : t < L := by linarith [(abs_lt.mp (by rwa [hcyl_vert] at hy_vert)).2, hρ_le_L]
  refine ⟨fun hyD' ↦ ?_, fun hlt ↦ ?_⟩
  · obtain ⟨ε, hε, hball_y⟩ := Metric.isOpen_iff.mp hD'_open y hyD'
    have hy_eps : @euclideanSplitJoin d y' (t - ε / 2) ∈ ball y ε := by
      rw [mem_ball, dist_eq_norm, hy_split, euclideanSplitJoin_sub_euclideanSplitJoin, sub_self,
        show t - ε / 2 - t = -(ε / 2) by ring, ← sq_lt_sq₀ (norm_nonneg _) hε.le,
        norm_sq_euclideanSplitJoin hd, norm_zero, zero_pow two_ne_zero, zero_add, neg_sq,
        ← sq_abs (ε / 2), sq_lt_sq₀ (abs_nonneg _) hε.le, abs_of_pos (half_pos hε)]
      linarith
    change ψ y' < t; rw [hψ_y']; linarith [csInf_le (hS_bdd y') (hball_y hy_eps)]
  · change ψ y' < t at hlt; rw [hψ_y'] at hlt
    obtain ⟨t₀, ht₀_mem, ht₀_lt⟩ := (csInf_lt_iff (hS_bdd y') (hS_ne y' hy'_mem)).mp hlt
    have hne : L - t₀ ≠ 0 := by linarith
    exact interior_subset (hD'_conv.openSegment_self_interior_subset_interior ht₀_mem
      (hball_int (convex_cylinder_ball_mem hd hr₀_qtr hρ hy'_mem))
      ⟨(L - t) / (L - t₀), (t - t₀) / (L - t₀), div_pos (by linarith) (by linarith),
        div_pos (by linarith) (by linarith), by field_simp; ring, by
        rw [smul_euclideanSplitJoin_add_smul, ← add_smul,
          show (L - t) / (L - t₀) + (t - t₀) / (L - t₀) = 1 by field_simp; ring, one_smul,
          show (L - t) / (L - t₀) * t₀ + (t - t₀) / (L - t₀) * L = t by field_simp; ring,
          ← hy_split]⟩)

private lemma convex_cylinder_frontier_iff {d : ℕ} (hd : 0 < d)
    {D' : Set (EuclideanSpace ℝ (Fin d))} {L ρ r₀ M : ℝ}
    (hρ : 0 < ρ) (hρ_le_L : ρ ≤ L) (hr₀_qtr : r₀ < ρ / 4) (hcyl_vert : (2 * M + 2) * r₀ = ρ / 4)
    (hD'_open : IsOpen D') (hD'_conv : Convex ℝ D')
    (hball_int : ball (@euclideanSplitJoin d 0 L) ρ ⊆ interior D')
    (hS_ne : ∀ y' ∈ closedBall (0 : EuclideanSpace ℝ (Fin (d - 1))) r₀,
      {t : ℝ | @euclideanSplitJoin d y' t ∈ D'}.Nonempty)
    (hS_bdd : ∀ y' : EuclideanSpace ℝ (Fin (d - 1)),
      BddBelow {t : ℝ | @euclideanSplitJoin d y' t ∈ D'})
    {ψ : EuclideanSpace ℝ (Fin (d - 1)) → ℝ}
    (hψ_eq : ∀ y' ∈ closedBall (0 : EuclideanSpace ℝ (Fin (d - 1))) r₀,
      sInf {t : ℝ | @euclideanSplitJoin d y' t ∈ D'} = ψ y')
    (hin : ∀ y ∈ boundaryCylinder d r₀ M, y ∈ D' ↔ ψ (tangentialCoord y) < verticalCoord y)
    {y : EuclideanSpace ℝ (Fin d)} (hy : y ∈ boundaryCylinder d r₀ M) :
    y ∈ frontier D' ↔ verticalCoord y = ψ (tangentialCoord y) := by
  rcases mem_boundaryCylinder.mp hy with ⟨hy_tan, hy_vert⟩
  let y' := tangentialCoord y; let t := verticalCoord y
  have hy_split : y = @euclideanSplitJoin d y' t :=
    (euclideanSplitJoin_tangentialCoord_verticalCoord y).symm
  have hy'_mem : y' ∈ closedBall (0 : EuclideanSpace ℝ (Fin (d - 1))) r₀ :=
    mem_closedBall_zero_iff.mpr hy_tan.le
  have hψ_y' : ψ y' = sInf {s : ℝ | @euclideanSplitJoin d y' s ∈ D'} := (hψ_eq y' hy'_mem).symm
  have ht_lt_L : t < L := by linarith [(abs_lt.mp (by rwa [hcyl_vert] at hy_vert)).2, hρ_le_L]
  refine ⟨fun hy_fr ↦ ?_, fun heq ↦ ?_⟩
  · have hle_t : ψ y' ≤ t := le_of_forall_pos_le_add fun ε hε ↦ by
      let α : ℝ := min (1 / 2) (ε / (L - t))
      have hα_pos : 0 < α := lt_min (by norm_num) (div_pos hε (by linarith))
      have hcomb : (1 - α) • y + α • @euclideanSplitJoin d y' L ∈ interior D' :=
        hD'_conv.combo_closure_interior_mem_interior hy_fr.1
          (hball_int (convex_cylinder_ball_mem hd hr₀_qtr hρ hy'_mem))
          (by linarith [min_le_left (1 / 2) (ε / (L - t))]) hα_pos (by ring)
      have hsplit : (1 - α) • y + α • @euclideanSplitJoin d y' L =
          @euclideanSplitJoin d y' ((1 - α) * t + α * L) := by
        conv_lhs => rw [hy_split]
        rw [smul_euclideanSplitJoin_add_smul, ← add_smul, sub_add_cancel, one_smul]
      have hα_bd : α * (L - t) ≤ ε :=
        (mul_le_mul_of_nonneg_right (min_le_right _ _) (by linarith)).trans_eq (by field_simp)
      change ψ y' ≤ t + ε; rw [hψ_y']
      linarith [csInf_le (hS_bdd y') (hsplit ▸ interior_subset hcomb)]
    have ht_le : t ≤ ψ y' := by
      by_contra! hlt; exact hy_fr.2 (hD'_open.interior_eq.symm ▸ (hin y hy).mpr hlt)
    exact le_antisymm ht_le hle_t
  · have hy_not_int : y ∉ interior D' := by
      rw [hD'_open.interior_eq, hin y hy]; change ¬ ψ y' < t; linarith
    have hy_cl : y ∈ closure D' := by
      rw [Metric.mem_closure_iff]; intro ε hε
      have h2 : t = sInf {s : ℝ | @euclideanSplitJoin d y' s ∈ D'} := by
        change t = ψ y' at heq; rwa [← hψ_y']
      obtain ⟨t₁, ht₁_mem, ht₁_lt⟩ := (csInf_lt_iff (hS_bdd y') (hS_ne y' hy'_mem)).mp
        (by linarith : sInf {s : ℝ | @euclideanSplitJoin d y' s ∈ D'} < t + ε)
      have ht_le_t₁ : t ≤ t₁ := h2.symm ▸ csInf_le (hS_bdd y') ht₁_mem
      refine ⟨@euclideanSplitJoin d y' t₁, ht₁_mem, ?_⟩
      rw [dist_eq_norm, hy_split, euclideanSplitJoin_sub_euclideanSplitJoin, sub_self,
        ← sq_lt_sq₀ (norm_nonneg _) hε.le, norm_sq_euclideanSplitJoin hd, norm_zero,
        zero_pow two_ne_zero, zero_add, ← sq_abs (t - t₁), sq_lt_sq₀ (abs_nonneg _) hε.le,
        abs_of_nonpos (by linarith)]
      linarith
    exact ⟨hy_cl, hy_not_int⟩

/-- Any open convex subset `D ⊆ EuclideanSpace ℝ (Fin d)` (`0 < d`) sandwiched between
`ball c ρ` and `closedBall c R` (`0 < ρ`) has uniformly Lipschitz boundary with explicit
parameters `M := 4 * R / ρ + 1` and `r₀ := ρ / (4 * (2 * M + 2))`. -/
theorem hasLipschitzBoundary_of_convex_ball {d : ℕ} (hd : 0 < d)
    {D : Set (EuclideanSpace ℝ (Fin d))} {c : EuclideanSpace ℝ (Fin d)} {ρ R : ℝ}
    (hρ : 0 < ρ) (hball : ball c ρ ⊆ D) (hsub : D ⊆ closedBall c R)
    (hDopen : IsOpen D) (hDconv : Convex ℝ D) :
    HasLipschitzBoundary (ρ / (4 * (2 * (4 * R / ρ + 1) + 2))) (4 * R / ρ + 1) D := by
  have hR_nn : 0 ≤ R := by
    have hc := hsub (hball (mem_ball_self hρ)); rwa [mem_closedBall, dist_self] at hc
  let M : ℝ := 4 * R / ρ + 1; let r₀ : ℝ := ρ / (4 * (2 * M + 2))
  have hM_pos : 0 < M := by dsimp only [M]; positivity
  have hr₀_pos : 0 < r₀ := by dsimp only [r₀]; positivity
  have hr₀_lt_quarter : r₀ < ρ / 4 := by
    dsimp only [r₀]; rw [div_lt_div_iff₀ (by positivity) (by positivity)]; nlinarith [hρ, hM_pos]
  have hcyl_vert : (2 * M + 2) * r₀ = ρ / 4 := by
    dsimp only [r₀]; have hne : (2 * M + 2 : ℝ) ≠ 0 := by positivity
    field_simp
  let e : EuclideanSpace ℝ (Fin d) := @euclideanSplitJoin d 0 1
  have he_norm : ‖e‖ = 1 := by
    rw [← sq_eq_sq₀ (norm_nonneg e) zero_le_one, norm_sq_euclideanSplitJoin hd]; simp
  refine hasLipschitzBoundary_iff.mpr ⟨hd, hr₀_pos, hM_pos, hDopen, fun z hz ↦ ?_⟩
  have hz_not : z ∉ D := fun hzD ↦ hz.2 (by rw [hDopen.interior_eq]; exact hzD)
  let L : ℝ := ‖c - z‖
  have hL_le_R : L ≤ R := by
    simpa [L, mem_closedBall, dist_eq_norm, norm_sub_rev] using
      closure_minimal hsub isClosed_closedBall hz.1
  have hρ_le_L : ρ ≤ L := by
    by_contra! hlt
    exact hz_not (hball (by simpa [L, mem_ball, dist_eq_norm, norm_sub_rev] using hlt))
  have hL_pos : 0 < L := hρ.trans_le hρ_le_L
  let u : EuclideanSpace ℝ (Fin d) := L⁻¹ • (c - z)
  have hu_norm : ‖u‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hL_pos.le), inv_mul_cancel₀ hL_pos.ne']
  let Q : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d) := (ℝ ∙ (u - e))ᗮ.reflection
  let q : EuclideanSpace ℝ (Fin d) := @euclideanSplitJoin d 0 L
  have hQcz : Q (c - z) = q := by
    rw [show c - z = L • u by simp [u, smul_smul, mul_inv_cancel₀ hL_pos.ne'], map_smul,
      Submodule.reflection_sub (hu_norm.trans he_norm.symm)]
    dsimp only [e, q]; rw [smul_euclideanSplitJoin, smul_zero, mul_one]
  let hHomeo : EuclideanSpace ℝ (Fin d) ≃ₜ EuclideanSpace ℝ (Fin d) :=
    { toFun := fun x ↦ Q (x - z), invFun := fun y ↦ z + Q.symm y,
      left_inv := fun x ↦ by simp, right_inv := fun y ↦ by simp,
      continuous_toFun := Q.continuous.comp (continuous_id.sub continuous_const),
      continuous_invFun := continuous_const.add Q.symm.continuous }
  let D' : Set (EuclideanSpace ℝ (Fin d)) := hHomeo '' D
  have hD'_open : IsOpen D' := hHomeo.isOpenMap D hDopen
  have hD'_conv : Convex ℝ D' := hDconv.affine_image
    { toFun := fun x ↦ Q (x - z), linear := Q.toLinearMap,
      map_vadd' := fun v p ↦ by
        simp only [vadd_eq_add]; rw [show p + v - z = p + (v - z) by abel, map_add]; rfl }
  have hdist_homeo : ∀ y : EuclideanSpace ℝ (Fin d), dist (hHomeo.symm y) c = dist y q := fun y ↦ by
    have hdiff : hHomeo.symm y - c = Q.symm (y - q) := by
      change z + Q.symm y - c = Q.symm (y - q)
      rw [show z + Q.symm y - c = Q.symm y - (c - z) by abel, map_sub,
        Q.symm_apply_eq.mpr hQcz.symm]
    rw [dist_eq_norm, dist_eq_norm, hdiff, Q.symm.norm_map]
  have hball_D' : ball q ρ ⊆ D' := fun y hy ↦ ⟨hHomeo.symm y,
    hball (by rw [mem_ball, hdist_homeo]; exact mem_ball.mp hy), hHomeo.apply_symm_apply y⟩
  have hball_int : ball q ρ ⊆ interior D' := hD'_open.interior_eq.symm ▸ hball_D'
  have hD'_closedBall : D' ⊆ closedBall q R := fun y hy ↦ by
    rcases hy with ⟨x, hxD, rfl⟩
    rw [mem_closedBall, ← hdist_homeo, hHomeo.symm_apply_apply]; exact hsub hxD
  have h0_fr : (0 : EuclideanSpace ℝ (Fin d)) ∈ frontier D' := by
    have h0_eq : hHomeo z = 0 := by change Q (z - z) = 0; simp
    rw [← h0_eq, ← hHomeo.image_frontier D]; exact ⟨z, hz, rfl⟩
  have h0_not : (0 : EuclideanSpace ℝ (Fin d)) ∉ D' := fun h0 ↦
    h0_fr.2 (by rw [hD'_open.interior_eq]; exact h0)
  have hS_ne : ∀ y' ∈ closedBall (0 : EuclideanSpace ℝ (Fin (d - 1))) r₀,
      {t : ℝ | @euclideanSplitJoin d y' t ∈ D'}.Nonempty :=
    fun y' hy' ↦ ⟨L, hball_D' (convex_cylinder_ball_mem hd hr₀_lt_quarter hρ hy')⟩
  have hS_bdd : ∀ y' : EuclideanSpace ℝ (Fin (d - 1)),
      BddBelow {t : ℝ | @euclideanSplitJoin d y' t ∈ D'} :=
    convex_cylinder_bddBelow hd hR_nn hD'_closedBall
  have hψ0 : sInf {t : ℝ | @euclideanSplitJoin d 0 t ∈ D'} = 0 :=
    convex_cylinder_profile_zero hd hL_pos hρ hr₀_pos hr₀_lt_quarter hD'_conv h0_fr h0_not
      hball_D' hball_int (hS_bdd 0)
  have hψ_lip_on : LipschitzOnWith M.toNNReal
      (fun y' ↦ sInf {t : ℝ | @euclideanSplitJoin d y' t ∈ D'}) (closedBall 0 r₀) :=
    convex_cylinder_profile_lipschitz hd hρ hR_nn hr₀_lt_quarter hM_pos rfl hD'_conv hball_D'
      hD'_closedBall hS_ne hS_bdd
  obtain ⟨ψ, hψ_lip, hψ_eq⟩ := hψ_lip_on.extend_real
  have hψ_at_0 : ψ 0 = 0 := by rw [← hψ_eq (mem_closedBall_self hr₀_pos.le)]; exact hψ0
  have hψ_lip_bd : ∀ a b : EuclideanSpace ℝ (Fin (d - 1)), |ψ a - ψ b| ≤ M * ‖a - b‖ := fun a b ↦ by
    have hd_le := hψ_lip.dist_le_mul a b
    rwa [Real.dist_eq, dist_eq_norm, Real.coe_toNNReal M hM_pos.le] at hd_le
  let C : BoundaryGraphChart d := { center := z, rotation := Q, profile := ψ }
  refine ⟨C, rfl, hψ_at_0, hψ_lip_bd, ?_⟩
  have hC_to : ∀ x, C.toCoord x = hHomeo x := fun x ↦ by rw [BoundaryGraphChart.toCoord_apply]; rfl
  have hC_img_D : C.toCoord '' D = D' := Set.ext fun y ↦
    ⟨fun ⟨x, hx, he⟩ ↦ ⟨x, hx, hC_to x ▸ he⟩, fun ⟨x, hx, he⟩ ↦ ⟨x, hx, (hC_to x).symm ▸ he⟩⟩
  have hC_img_fr : C.toCoord '' frontier D = frontier D' := by
    rw [← hHomeo.image_frontier D]
    exact Set.ext fun y ↦ ⟨fun ⟨x, hx, he⟩ ↦ ⟨x, hx, hC_to x ▸ he⟩,
      fun ⟨x, hx, he⟩ ↦ ⟨x, hx, (hC_to x).symm ▸ he⟩⟩
  have hcyl_in_D' : ∀ y ∈ boundaryCylinder d r₀ M,
      (y ∈ D' ↔ ψ (tangentialCoord y) < verticalCoord y) :=
    fun y hy ↦ convex_cylinder_in_iff hd hρ hρ_le_L hr₀_lt_quarter hcyl_vert hD'_open hD'_conv
      hball_int hS_ne hS_bdd hψ_eq hy
  have hcyl_fr_D' : ∀ y ∈ boundaryCylinder d r₀ M,
      (y ∈ frontier D' ↔ verticalCoord y = ψ (tangentialCoord y)) :=
    fun y hy ↦ convex_cylinder_frontier_iff hd hρ hρ_le_L hr₀_lt_quarter hcyl_vert hD'_open
      hD'_conv hball_int hS_ne hS_bdd hψ_eq hcyl_in_D' hy
  rw [BoundaryGraphChart.matchesCylinder_iff, hC_img_D, hC_img_fr]
  refine ⟨ext fun y ↦ ?_, ext fun y ↦ ?_⟩ <;> simp only [mem_inter_iff, mem_ofPred_eq]
  · exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h2, (hcyl_in_D' y h2).mp h1⟩,
      fun ⟨h2, h1⟩ ↦ ⟨(hcyl_in_D' y h2).mpr h1, h2⟩⟩
  · exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h2, (hcyl_fr_D' y h2).mp h1⟩,
      fun ⟨h2, h1⟩ ↦ ⟨(hcyl_fr_D' y h2).mpr h1, h2⟩⟩

/-- Every nonempty, bounded, open, convex subset `D ⊆ EuclideanSpace ℝ (Fin d)` (`0 < d`) has
uniformly Lipschitz boundary for explicit positive cylinder radius and Lipschitz constant. -/
theorem hasLipschitzBoundary_of_convex {d : ℕ} (hd : 0 < d)
    {D : Set (EuclideanSpace ℝ (Fin d))} (hDne : D.Nonempty) (hDbdd : Bornology.IsBounded D)
    (hDopen : IsOpen D) (hDconv : Convex ℝ D) :
    ∃ r₀ M : ℝ, 0 < r₀ ∧ 0 < M ∧ HasLipschitzBoundary r₀ M D := by
  obtain ⟨c, hc⟩ := hDne
  obtain ⟨ρ, hρ, hball⟩ := Metric.isOpen_iff.mp hDopen c hc
  obtain ⟨R, hsub⟩ := hDbdd.subset_closedBall c
  have hL := hasLipschitzBoundary_of_convex_ball hd hρ hball hsub hDopen hDconv
  have hparams := (hasLipschitzBoundary_iff.mp hL).2
  exact ⟨_, _, hparams.1, hparams.2.1, hL⟩

/-- Every nonempty, bounded, open, convex subset `D ⊆ EuclideanSpace ℝ (Fin d)` (`0 < d`) is a
bounded Lipschitz domain. -/
theorem isBoundedLipschitzDomain_of_convex {d : ℕ} (hd : 0 < d)
    {D : Set (EuclideanSpace ℝ (Fin d))} (hDne : D.Nonempty) (hDbdd : Bornology.IsBounded D)
    (hDopen : IsOpen D) (hDconv : Convex ℝ D) :
    IsBoundedLipschitzDomain D := by
  obtain ⟨r₀, M, _, _, hL⟩ := hasLipschitzBoundary_of_convex hd hDne hDbdd hDopen hDconv
  exact isBoundedLipschitzDomain_iff.mpr ⟨hDbdd, r₀, M, hL⟩

end ConvexLipschitz

/-! ### 2. Erratum 1 Counterexample on the Open Unit Disk `B(0, 1) ⊆ ℝ²` -/

section Erratum1UnitBall

/-- Constant probability density `(volume.real (ball 0 1))⁻¹` on the open unit disk in `ℝ²`. -/
def ballUniformDensity : EuclideanSpace ℝ (Fin 2) → ℝ :=
  fun _ ↦ (volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1))⁻¹

/-- Unfolding of `ballUniformDensity`. -/
theorem ballUniformDensity_def :
    ballUniformDensity =
      fun _ ↦ (volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1))⁻¹ := rfl

/-- Pointwise evaluation of `ballUniformDensity`. -/
@[simp, grind =] theorem ballUniformDensity_apply (x : EuclideanSpace ℝ (Fin 2)) :
    ballUniformDensity x = (volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1))⁻¹ := rfl

private lemma volume_real_unitBall2_pos :
    0 < volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1) :=
  ENNReal.toReal_pos (Metric.measure_ball_pos volume 0 zero_lt_one).ne'
    (measure_ball_lt_top (x := (0 : EuclideanSpace ℝ (Fin 2))) (r := 1)).ne

/-- `ballUniformDensity` is continuous on `EuclideanSpace ℝ (Fin 2)`. -/
theorem continuous_ballUniformDensity : Continuous ballUniformDensity := by
  rw [ballUniformDensity_def]; exact continuous_const

/-- `ballUniformDensity` is strictly positive everywhere. -/
theorem ballUniformDensity_pos (x : EuclideanSpace ℝ (Fin 2)) : 0 < ballUniformDensity x := by
  rw [ballUniformDensity_apply]; exact inv_pos.mpr volume_real_unitBall2_pos

/-- `ballUniformDensity` is globally bounded. -/
theorem ballUniformDensity_bounded : ∃ B : ℝ, ∀ x, |ballUniformDensity x| ≤ B :=
  ⟨ballUniformDensity 0, fun x ↦ by
    rw [ballUniformDensity_apply, ballUniformDensity_apply,
      abs_of_pos (inv_pos.mpr volume_real_unitBall2_pos)]⟩

/-- `ballUniformDensity` integrates to `1` over the open unit disk in `ℝ²`. -/
theorem setIntegral_ballUniformDensity :
    ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1, ballUniformDensity x = 1 := by
  rw [ballUniformDensity_def, setIntegral_const, smul_eq_mul,
    mul_inv_cancel₀ volume_real_unitBall2_pos.ne']

/-- `densityMeasure (ball 0 1) ballUniformDensity` is a probability measure. -/
instance instIsProbabilityMeasureDensityMeasureBallUniform :
    IsProbabilityMeasure
      (densityMeasure (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1) ballUniformDensity) := by
  refine isProbabilityMeasure_densityMeasure_of_integral measurableSet_ball
    (fun x _ ↦ (ballUniformDensity_pos x).le) ?_ setIntegral_ballUniformDensity
  rw [ballUniformDensity_def]
  exact integrableOn_const (measure_ball_lt_top (x := (0 : EuclideanSpace ℝ (Fin 2))) (r := 1)).ne

/-- Named theorem confirming `IsProbabilityMeasure (densityMeasure (ball 0 1) ballUniformDensity)`.
-/
theorem isProbabilityMeasure_densityMeasure_ballUniformDensity :
    IsProbabilityMeasure
      (densityMeasure (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1) ballUniformDensity) :=
  inferInstance

/-- For `0 < h ≤ 1 / 3`, the origin cube index `0 : Fin 2 → ℤ` belongs to
`interiorCubeFinset (ball 0 1) h`. -/
theorem zero_mem_interiorCubeFinset_unitBall {h : ℝ} (hh₀ : 0 < h) (hh₁ : h ≤ 1 / 3) :
    (0 : Fin 2 → ℤ) ∈
      interiorCubeFinset (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1) h := by
  rw [mem_interiorCubeFinset isBounded_ball hh₀, mem_interiorCubeIndices]
  intro x hx; rw [mem_gridCube] at hx
  rw [mem_ball_zero_iff, ← sq_lt_sq₀ (norm_nonneg x) zero_le_one, EuclideanSpace.norm_sq_eq,
    Fin.sum_univ_two]
  have hx0 := hx 0; have hx1 := hx 1
  simp only [Pi.zero_apply, Int.cast_zero, zero_mul, zero_add, one_mul] at hx0 hx1
  have hsq0 : ‖x 0‖ ^ 2 ≤ h ^ 2 := by rw [Real.norm_eq_abs, sq_abs]; nlinarith [hx0.1, hx0.2]
  have hsq1 : ‖x 1‖ ^ 2 ≤ h ^ 2 := by rw [Real.norm_eq_abs, sq_abs]; nlinarith [hx1.1, hx1.2]
  nlinarith [sq_nonneg h]

/-- For `0 < h ≤ 1 / 3`, every grid neighbor `j` of `0` also lies inside the open unit disk
`ball 0 1`, so `j ∈ interiorCubeIndices (ball 0 1) h`. -/
theorem gridAdj_zero_mem_interiorCubeIndices_unitBall {h : ℝ} (hh₀ : 0 < h) (hh₁ : h ≤ 1 / 3)
    {j : Fin 2 → ℤ} (hadj : gridAdj 0 j) :
    j ∈ interiorCubeIndices (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1) h := by
  rw [gridAdj_iff] at hadj; rw [mem_interiorCubeIndices]; intro x hx; rw [mem_gridCube] at hx
  rw [mem_ball_zero_iff, ← sq_lt_sq₀ (norm_nonneg x) zero_le_one, EuclideanSpace.norm_sq_eq,
    Fin.sum_univ_two]
  have hcoord_sq : ∀ k : Fin 2, ‖x k‖ ^ 2 ≤ (2 * h) ^ 2 := fun k ↦ by
    have hk_bd : |(j k : ℝ)| ≤ 1 := by
      have hk := hadj.2 k; simp only [Pi.zero_apply, zero_sub, abs_neg] at hk; exact_mod_cast hk
    have hk_pair := abs_le.mp hk_bd; have hxk := hx k
    have hlo : -(2 * h) ≤ x k := by nlinarith [hk_pair.1, hh₀]
    have hhi : x k ≤ 2 * h := by nlinarith [hk_pair.2, hh₀]
    rw [Real.norm_eq_abs, sq_abs]; nlinarith [hlo, hhi]
  nlinarith [hcoord_sq 0, hcoord_sq 1, sq_nonneg h]

/-- For `0 < h ≤ 1 / 3`, the boundary-adjacent cell `paperCell (ball 0 1) h 0` is empty. -/
theorem paperCell_unitBall_zero_eq_empty {h : ℝ} (hh₀ : 0 < h) (hh₁ : h ≤ 1 / 3) :
    paperCell (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1) h 0 = ∅ := by
  rw [eq_empty_iff_forall_notMem]; intro x hx; rw [mem_paperCell] at hx
  rcases hx with ⟨j, hj_not, hadj, _, _⟩
  exact hj_not (gridAdj_zero_mem_interiorCubeIndices_unitBall hh₀ hh₁ hadj)

/-- For `0 < h ≤ 1 / 3`, `densityMeasure (ball 0 1) ballUniformDensity` assigns measure `0` to
`paperCell (ball 0 1) h 0`. -/
theorem densityMeasure_paperCell_unitBall_zero {h : ℝ} (hh₀ : 0 < h) (hh₁ : h ≤ 1 / 3) :
    densityMeasure (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1) ballUniformDensity
      (paperCell (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1) h 0) = 0 := by
  rw [paperCell_unitBall_zero_eq_empty hh₀ hh₁, measure_empty]

/-- For `0 < h ≤ 1 / 3`, the interior cube `gridCube 2 h 0` has strictly positive `ν`-measure
`ballUniformDensity 0 * h ^ 2`. -/
theorem densityMeasure_real_gridCube_unitBall_zero {h : ℝ} (hh₀ : 0 < h) (hh₁ : h ≤ 1 / 3) :
    (densityMeasure (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1) ballUniformDensity).real
        (gridCube 2 h 0) = ballUniformDensity 0 * h ^ 2 ∧
      0 < (densityMeasure (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1) ballUniformDensity).real
        (gridCube 2 h 0) := by
  let D : Set (EuclideanSpace ℝ (Fin 2)) := Metric.ball 0 1
  have hsub : gridCube 2 h 0 ⊆ D := by
    have h0 := zero_mem_interiorCubeFinset_unitBall hh₀ hh₁
    rwa [mem_interiorCubeFinset isBounded_ball hh₀, mem_interiorCubeIndices] at h0
  have hconst : (fun x ↦ ENNReal.ofReal (ballUniformDensity x)) =
      fun _ ↦ ENNReal.ofReal (ballUniformDensity 0) :=
    funext fun x ↦ by simp [ballUniformDensity_apply]
  have hν_eq : densityMeasure D ballUniformDensity (gridCube 2 h 0) =
      ENNReal.ofReal (ballUniformDensity 0) * volume (gridCube 2 h 0) := by
    rw [densityMeasure_apply_of_measurableSet D ballUniformDensity measurableSet_gridCube,
      Set.inter_eq_left.mpr hsub, hconst, setLIntegral_const]
  have hreal : (densityMeasure D ballUniformDensity).real (gridCube 2 h 0) =
      ballUniformDensity 0 * h ^ 2 := by
    rw [Measure.real_def, hν_eq, volume_gridCube hh₀.le 0, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (ballUniformDensity_pos 0).le, ENNReal.toReal_ofReal (sq_nonneg h)]
  exact ⟨hreal, hreal ▸ mul_pos (ballUniformDensity_pos 0) (sq_pos_of_pos hh₀)⟩

/-- Direct counterexample to the inequality `ν(Q_{i,n}) ≥ ν(C_{i,n})`: on the open unit disk
with `ballUniformDensity` and `0 < h ≤ 1 / 3`, `ν(paperCell D h 0) < ν(gridCube 2 h 0)`. -/
theorem densityMeasure_paperCell_lt_gridCube_unitBall_zero {h : ℝ} (hh₀ : 0 < h) (hh₁ : h ≤ 1 / 3) :
    densityMeasure (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1) ballUniformDensity
        (paperCell (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1) h 0) <
      densityMeasure (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1) ballUniformDensity
        (gridCube 2 h 0) := by
  have hpos := (densityMeasure_real_gridCube_unitBall_zero hh₀ hh₁).2
  rw [densityMeasure_paperCell_unitBall_zero hh₀ hh₁, pos_iff_ne_zero]
  intro hzero; rw [Measure.real_def, hzero, ENNReal.toReal_zero] at hpos; exact lt_irrefl 0 hpos

end Erratum1UnitBall

end MeasureTheory

namespace ProbabilityTheory

open _root_.ProbabilityTheory
open MeasureTheory

section Erratum1Probability

/-- For `0 < h ≤ 1 / 3`, the event that a point configuration hits `paperCell (ball 0 1) h i`
for all `i ∈ interiorCubeFinset (ball 0 1) h` is empty. -/
theorem erratum1_coverageEvent_eq_empty {h : ℝ} (hh₀ : 0 < h) (hh₁ : h ≤ 1 / 3) :
    {ω : PointConfig (EuclideanSpace ℝ (Fin 2)) |
      ∀ i ∈ interiorCubeFinset (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1) h,
        (ω.pts ∩ paperCell (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1) h i).Nonempty} = ∅ := by
  rw [Set.eq_empty_iff_forall_notMem]; intro ω hω
  have h0 := hω 0 (zero_mem_interiorCubeFinset_unitBall hh₀ hh₁)
  rw [paperCell_unitBall_zero_eq_empty hh₀ hh₁, Set.inter_empty] at h0
  exact Set.not_nonempty_empty h0

/-- For any scaling sequence `r n → 0` (`∀ᶠ n, 0 < r n`), any `γ > 0`, and any intensities `m n`,
the Poisson probability of hitting all `paperCell (ball 0 1) (γ * r n) i` is eventually `0` and
hence cannot tend to `1`. -/
theorem erratum1_poisson_coverage_prob_eventually_zero {r : ℕ → ℝ}
    (hr_pos : ∀ᶠ n in Filter.atTop, 0 < r n) (hr_lim : Filter.Tendsto r Filter.atTop (nhds 0))
    {γ : ℝ} (hγ : 0 < γ) (m : ℕ → ℝ≥0) :
    (∀ᶠ n in Filter.atTop,
      poissonConfigMeasure (m n)
        (densityMeasure (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1) ballUniformDensity)
        {ω : PointConfig (EuclideanSpace ℝ (Fin 2)) |
          ∀ i ∈ interiorCubeFinset (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1) (γ * r n),
            (ω.pts ∩ paperCell (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1)
              (γ * r n) i).Nonempty} = 0) ∧
    ¬ Filter.Tendsto (fun n ↦
      poissonConfigMeasure (m n)
        (densityMeasure (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1) ballUniformDensity)
        {ω : PointConfig (EuclideanSpace ℝ (Fin 2)) |
          ∀ i ∈ interiorCubeFinset (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1) (γ * r n),
            (ω.pts ∩ paperCell (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1)
              (γ * r n) i).Nonempty})
      Filter.atTop (nhds 1) := by
  let D : Set (EuclideanSpace ℝ (Fin 2)) := Metric.ball 0 1
  have hγr_le : ∀ᶠ n in Filter.atTop, γ * r n ≤ 1 / 3 :=
    (by simpa [mul_zero] using hr_lim.const_mul γ :
      Filter.Tendsto (fun n ↦ γ * r n) Filter.atTop (nhds 0)).eventually
        (Iic_mem_nhds (by norm_num))
  have hev : ∀ᶠ n in Filter.atTop, poissonConfigMeasure (m n)
        (densityMeasure D ballUniformDensity)
        {ω : PointConfig (EuclideanSpace ℝ (Fin 2)) |
          ∀ i ∈ interiorCubeFinset D (γ * r n),
            (ω.pts ∩ paperCell D (γ * r n) i).Nonempty} = 0 := by
    filter_upwards [hr_pos, hγr_le] with n hrn_pos hrn_le
    rw [erratum1_coverageEvent_eq_empty (mul_pos hγ hrn_pos) hrn_le, measure_empty]
  exact ⟨hev, fun htend ↦ zero_ne_one (tendsto_nhds_unique
    (tendsto_const_nhds.congr' (hev.mono fun _ h ↦ h.symm)) htend)⟩

/-- Eventual all-cell coverage of `paperCell (ball 0 1) (γ * r n)` fails for every sample point
and every sequence of point-process realizations `X n` whenever `r n → 0` (`∀ᶠ n, 0 < r n`). -/
theorem erratum1_eventual_coverage_eq_empty {Ω : Type*}
    (X : ℕ → Ω → PointConfig (EuclideanSpace ℝ (Fin 2)))
    {r : ℕ → ℝ} (hr_pos : ∀ᶠ n in Filter.atTop, 0 < r n)
    (hr_lim : Filter.Tendsto r Filter.atTop (nhds 0)) {γ : ℝ} (hγ : 0 < γ) :
    {a : Ω | ∃ N : ℕ, ∀ n ≥ N,
      ∀ i ∈ interiorCubeFinset (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1) (γ * r n),
        ((X n a).pts ∩ paperCell (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1)
          (γ * r n) i).Nonempty} = ∅ := by
  have hγr_le : ∀ᶠ n in Filter.atTop, γ * r n ≤ 1 / 3 :=
    (by simpa [mul_zero] using hr_lim.const_mul γ :
      Filter.Tendsto (fun n ↦ γ * r n) Filter.atTop (nhds 0)).eventually
        (Iic_mem_nhds (by norm_num))
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp (hr_pos.and hγr_le)
  rw [Set.eq_empty_iff_forall_notMem]; intro a ⟨N, hN⟩
  have hrn := hN₀ (max N N₀) (le_max_right _ _)
  have h0 := hN (max N N₀) (le_max_left _ _) 0
    (zero_mem_interiorCubeFinset_unitBall (mul_pos hγ hrn.1) hrn.2)
  rw [paperCell_unitBall_zero_eq_empty (mul_pos hγ hrn.1) hrn.2, Set.inter_empty] at h0
  exact Set.not_nonempty_empty h0

/-- Explicit counterexample sequence `r n := ((Real.log n ^ 2 + 1) / n) ^ (1 / 2 : ℝ)` on the
open unit disk `B(0, 1) ⊆ ℝ²` with `ballUniformDensity`: satisfies all domain, density, and
both asymptotic (`log n - log log n + log n`) and non-asymptotic (`2 * log n + ε * log log n`)
radius lower-bound hypotheses, yet fails both convergence to `1` in probability and almost-sure
eventual coverage for `paperCell`. -/
theorem erratum1_explicit_sequence_counterexample (C K ε γ : ℝ)
    (hC : 0 < C) (hK : 0 < K) (hε : 0 < ε) (hγ : 0 < γ) (m : ℕ → ℝ≥0) :
    let D : Set (EuclideanSpace ℝ (Fin 2)) := Metric.ball 0 1
    let r : ℕ → ℝ := fun n ↦ ((Real.log (n : ℝ) ^ 2 + 1) / (n : ℝ)) ^ (1 / 2 : ℝ)
    IsBoundedLipschitzDomain D ∧ IsConnected D ∧
    Continuous ballUniformDensity ∧ (∀ x, 0 < ballUniformDensity x) ∧
    IsProbabilityMeasure (densityMeasure D ballUniformDensity) ∧
    (∀ n : ℕ, 1 ≤ n → 0 < r n) ∧ Filter.Tendsto r Filter.atTop (nhds 0) ∧
    (∀ᶠ n : ℕ in Filter.atTop,
      Real.log (n : ℝ) - Real.log (Real.log (n : ℝ)) + Real.log (n : ℝ) ≤
        (n : ℝ) * (ballUniformDensity 0 / (K * C ^ 2)) * r n ^ 2) ∧
    (∀ᶠ n : ℕ in Filter.atTop,
      2 * Real.log (n : ℝ) + ε * Real.log (Real.log (n : ℝ)) ≤
        (n : ℝ) * (ballUniformDensity 0 / (K * C ^ 2)) * r n ^ 2) ∧
    (∀ᶠ n : ℕ in Filter.atTop,
      poissonConfigMeasure (m n) (densityMeasure D ballUniformDensity)
        {ω : PointConfig (EuclideanSpace ℝ (Fin 2)) |
          ∀ i ∈ interiorCubeFinset D (γ * r n),
            (ω.pts ∩ paperCell D (γ * r n) i).Nonempty} = 0) ∧
    ¬ Filter.Tendsto (fun n ↦
      poissonConfigMeasure (m n) (densityMeasure D ballUniformDensity)
        {ω : PointConfig (EuclideanSpace ℝ (Fin 2)) |
          ∀ i ∈ interiorCubeFinset D (γ * r n),
            (ω.pts ∩ paperCell D (γ * r n) i).Nonempty}) Filter.atTop (nhds 1) ∧
    (∀ (Ω : Type*) (X : ℕ → Ω → PointConfig (EuclideanSpace ℝ (Fin 2))),
      {a : Ω | ∃ N : ℕ, ∀ n ≥ N,
        ∀ i ∈ interiorCubeFinset D (γ * r n),
          ((X n a).pts ∩ paperCell D (γ * r n) i).Nonempty} = ∅) := by
  intro D r
  have hr_pos_all : ∀ n : ℕ, 1 ≤ n → 0 < r n := fun n hn ↦ by
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    exact Real.rpow_pos_of_pos (div_pos (by positivity) hn_pos) _
  have hr_pos_ev : ∀ᶠ n : ℕ in Filter.atTop, 0 < r n :=
    Filter.eventually_atTop.mpr ⟨1, hr_pos_all⟩
  have hsq_tend : Filter.Tendsto (fun n : ℕ ↦ (Real.log (n : ℝ) ^ 2 + 1) / (n : ℝ))
      Filter.atTop (nhds 0) := by
    have hlog : Filter.Tendsto (fun x : ℝ ↦ Real.log x ^ 2 / x) Filter.atTop (nhds 0) := by
      simpa [one_mul, add_zero] using Real.tendsto_pow_log_div_mul_add_atTop 1 0 2 one_ne_zero
    have hinv : Filter.Tendsto (fun x : ℝ ↦ (1 : ℝ) / x) Filter.atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop tendsto_id
    have hsum : Filter.Tendsto (fun x : ℝ ↦ Real.log x ^ 2 / x + 1 / x)
        Filter.atTop (nhds (0 + 0)) := hlog.add hinv
    rw [zero_add] at hsum
    exact (hsum.comp tendsto_natCast_atTop_atTop).congr fun n ↦ by dsimp; ring
  have hr_lim : Filter.Tendsto r Filter.atTop (nhds 0) :=
    (by simpa [Real.sqrt_zero] using hsq_tend.sqrt : Filter.Tendsto
      (fun n : ℕ ↦ Real.sqrt ((Real.log (n : ℝ) ^ 2 + 1) / (n : ℝ)))
      Filter.atTop (nhds 0)).congr fun n ↦ Real.sqrt_eq_rpow _
  let A : ℝ := ballUniformDensity 0 / (K * C ^ 2)
  have hcoeff_pos : 0 < A := div_pos (ballUniformDensity_pos 0) (mul_pos hK (sq_pos_of_pos hC))
  have hr_sq_eval : ∀ᶠ n : ℕ in Filter.atTop,
      (n : ℝ) * A * r n ^ 2 = A * (Real.log (n : ℝ) ^ 2 + 1) :=
    Filter.eventually_atTop.mpr ⟨1, fun n hn ↦ by
      have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
      have hsq : r n ^ 2 = (Real.log (n : ℝ) ^ 2 + 1) / (n : ℝ) := by
        dsimp only [r]; rw [← Real.sqrt_eq_rpow, Real.sq_sqrt (by positivity)]
      rw [hsq]; field_simp [hn_pos.ne']⟩
  have hlog_ge_max : ∀ᶠ n : ℕ in Filter.atTop,
      max (max 2 (2 / A)) ((2 + ε) / A) ≤ Real.log (n : ℝ) :=
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop _
  have h_eq3 : ∀ᶠ n : ℕ in Filter.atTop,
      Real.log (n : ℝ) - Real.log (Real.log (n : ℝ)) + Real.log (n : ℝ) ≤
        (n : ℝ) * A * r n ^ 2 := by
    filter_upwards [hr_sq_eval, hlog_ge_max] with n hval hln
    have hln_ge2 : 2 ≤ Real.log (n : ℝ) := (le_max_left _ _).trans ((le_max_left _ _).trans hln)
    have hln_pos : 0 < Real.log (n : ℝ) := by linarith
    have hloglog_nn : 0 ≤ Real.log (Real.log (n : ℝ)) := Real.log_nonneg (by linarith)
    have h2A : 2 ≤ Real.log (n : ℝ) * A := (div_le_iff₀ hcoeff_pos).mp
      ((le_max_right _ _).trans ((le_max_left _ _).trans hln))
    rw [hval]; nlinarith [hcoeff_pos.le]
  have h_eq4 : ∀ᶠ n : ℕ in Filter.atTop,
      2 * Real.log (n : ℝ) + ε * Real.log (Real.log (n : ℝ)) ≤ (n : ℝ) * A * r n ^ 2 := by
    filter_upwards [hr_sq_eval, hlog_ge_max] with n hval hln
    have hln_ge2 : 2 ≤ Real.log (n : ℝ) := (le_max_left _ _).trans ((le_max_left _ _).trans hln)
    have hln_pos : 0 < Real.log (n : ℝ) := by linarith
    have hloglog_le : Real.log (Real.log (n : ℝ)) ≤ Real.log (n : ℝ) :=
      (Real.log_le_sub_one_of_pos hln_pos).trans (by linarith)
    have h2B : 2 + ε ≤ Real.log (n : ℝ) * A :=
      (div_le_iff₀ hcoeff_pos).mp ((le_max_right _ _).trans hln)
    rw [hval]; nlinarith [hcoeff_pos.le, mul_le_mul_of_nonneg_left hloglog_le hε.le]
  have hprob := erratum1_poisson_coverage_prob_eventually_zero hr_pos_ev hr_lim hγ m
  exact ⟨isBoundedLipschitzDomain_ball (by omega) 0 zero_lt_one,
    isConnected_ball (by omega) 0 zero_lt_one, continuous_ballUniformDensity,
    ballUniformDensity_pos, isProbabilityMeasure_densityMeasure_ballUniformDensity,
    hr_pos_all, hr_lim, h_eq3, h_eq4, hprob.1, hprob.2, fun Ω X ↦
      erratum1_eventual_coverage_eq_empty X hr_pos_ev hr_lim hγ⟩

end Erratum1Probability

end ProbabilityTheory

namespace MeasureTheory

/-! ### 3. Erratum 2a Counterexamples on Open Bounded Convex Wedges -/

section Erratum2aWedge

/-- Open Euclidean wedge `{x : EuclideanSpace ℝ (Fin 2) | s * |x 0| < x 1 ∧ x 1 < 1}` with slope
`s`. -/
def wedgeDomain (s : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {x | s * |x 0| < x 1 ∧ x 1 < 1}

/-- Unfolding of `wedgeDomain`. -/
theorem wedgeDomain_def (s : ℝ) :
    wedgeDomain s = {x : EuclideanSpace ℝ (Fin 2) | s * |x 0| < x 1 ∧ x 1 < 1} := rfl

/-- Membership characterization for `wedgeDomain`. -/
@[simp, grind =] theorem mem_wedgeDomain {s : ℝ} {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ wedgeDomain s ↔ s * |x 0| < x 1 ∧ x 1 < 1 := Iff.rfl

/-- `wedgeDomain s` is open for every `s : ℝ`. -/
theorem isOpen_wedgeDomain (s : ℝ) : IsOpen (wedgeDomain s) := by
  rw [wedgeDomain_def]
  have h0 : Continuous fun x : EuclideanSpace ℝ (Fin 2) ↦ s * |x 0| :=
    continuous_const.mul (EuclideanSpace.proj 0).continuous.abs
  have h1 : Continuous fun x : EuclideanSpace ℝ (Fin 2) ↦ x 1 := (EuclideanSpace.proj 1).continuous
  exact (isOpen_lt h0 h1).inter (isOpen_lt h1 continuous_const)

/-- `wedgeDomain s` is nonempty for every `s : ℝ`, witnessed by `(0, 1 / 2)`. -/
theorem wedgeDomain_nonempty (s : ℝ) : (wedgeDomain s).Nonempty :=
  ⟨WithLp.toLp 2 ![0, 1 / 2], by rw [mem_wedgeDomain]; simp; norm_num⟩

/-- `wedgeDomain s` is bounded whenever `0 < s`. -/
theorem isBounded_wedgeDomain {s : ℝ} (hs : 0 < s) : Bornology.IsBounded (wedgeDomain s) := by
  refine Metric.isBounded_closedBall.subset
    (fun x hx ↦ ?_ : wedgeDomain s ⊆ closedBall 0 (1 / s + 1))
  rw [mem_wedgeDomain] at hx
  have hx1_pos : 0 < x 1 := lt_of_le_of_lt (mul_nonneg hs.le (abs_nonneg _)) hx.1
  have habs0 : |x 0| < 1 / s := by rw [lt_div_iff₀ hs, mul_comm]; linarith
  have hsq : ‖x‖ ^ 2 < (1 / s + 1) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Real.norm_eq_abs, Real.norm_eq_abs,
      sq_abs, sq_abs]
    have h0 : x 0 ^ 2 ≤ (1 / s) ^ 2 := by
      rw [← sq_abs]; exact (sq_le_sq₀ (abs_nonneg _) (by positivity)).mpr habs0.le
    have h1 : x 1 ^ 2 ≤ 1 := by nlinarith
    have hinv_nn : 0 ≤ 1 / s := by positivity
    nlinarith
  exact mem_closedBall_zero_iff.mpr ((sq_le_sq₀ (norm_nonneg x) (by positivity)).mp hsq.le)

/-- `wedgeDomain s` is convex whenever `0 ≤ s`. -/
theorem convex_wedgeDomain {s : ℝ} (hs : 0 ≤ s) : Convex ℝ (wedgeDomain s) := by
  intro x hx y hy a b ha hb hab; rw [mem_wedgeDomain] at hx hy ⊢
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  have hlt1 : a * x 1 + b * y 1 < 1 := by
    rcases eq_or_lt_of_le ha with rfl | ha_pos
    · have hb1 : b = 1 := by linarith
      subst hb1; simpa using hy.2
    · linarith [mul_lt_mul_of_pos_left hx.2 ha_pos, mul_le_mul_of_nonneg_left hy.2.le hb]
  have htri : |a * x 0 + b * y 0| ≤ a * |x 0| + b * |y 0| :=
    (abs_add_le _ _).trans_eq (by rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb])
  have hstrict : a * (s * |x 0|) + b * (s * |y 0|) < a * x 1 + b * y 1 := by
    rcases eq_or_lt_of_le ha with rfl | ha_pos
    · have hb1 : b = 1 := by linarith
      subst hb1; simpa using hy.1
    · linarith [mul_lt_mul_of_pos_left hx.1 ha_pos, mul_le_mul_of_nonneg_left hy.1.le hb]
  exact ⟨by linarith [mul_le_mul_of_nonneg_left htri hs], hlt1⟩

/-- `wedgeDomain s` is connected for `0 ≤ s`. -/
theorem isConnected_wedgeDomain {s : ℝ} (hs : 0 ≤ s) : IsConnected (wedgeDomain s) :=
  (convex_wedgeDomain hs).isConnected (wedgeDomain_nonempty s)

/-- `wedgeDomain s` is a bounded Lipschitz domain for `0 < s`. -/
theorem isBoundedLipschitzDomain_wedgeDomain {s : ℝ} (hs : 0 < s) :
    IsBoundedLipschitzDomain (wedgeDomain s) :=
  isBoundedLipschitzDomain_of_convex (by omega) (wedgeDomain_nonempty s)
    (isBounded_wedgeDomain hs) (isOpen_wedgeDomain s) (convex_wedgeDomain hs.le)

/-- For any positive integer slope `N` and `h > 0`, every interior cube index
`i ∈ interiorCubeIndices (wedgeDomain N) h` has second coordinate `(N : ℤ) ≤ i 1`. -/
theorem nat_le_second_of_mem_interiorCubeIndices_wedgeDomain {N : ℕ} (hN : 0 < N) {h : ℝ}
    (hh : 0 < h) {i : Fin 2 → ℤ} (hi : i ∈ interiorCubeIndices (wedgeDomain (N : ℝ)) h) :
    (N : ℤ) ≤ i 1 := by
  rw [mem_interiorCubeIndices] at hi
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  by_cases hi0 : 0 ≤ i 0
  · let ε : ℝ := 1 / (2 * (N : ℝ))
    have hε_pos : 0 < ε := by dsimp only [ε]; positivity
    have hε_le : ε ≤ 1 / 2 := by
      dsimp only [ε]; have h1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
      rw [div_le_div_iff₀ (by positivity) zero_lt_two]; linarith
    let x : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![((i 0 : ℝ) + 1 - ε) * h, (i 1 : ℝ) * h]
    have hx0 : x 0 = ((i 0 : ℝ) + 1 - ε) * h := rfl; have hx1 : x 1 = (i 1 : ℝ) * h := rfl
    have hx_mem := mem_wedgeDomain.mp (hi (by
      rw [mem_gridCube, Fin.forall_fin_two, hx0, hx1]
      exact ⟨⟨by nlinarith, by nlinarith⟩, ⟨le_rfl, by linarith⟩⟩))
    have hi0r : (0 : ℝ) ≤ (i 0 : ℝ) := by exact_mod_cast hi0
    have hx0_ge : (1 - ε) * h ≤ |x 0| := by rw [hx0, abs_of_nonneg (by nlinarith)]; nlinarith
    have hmul_lt : (N : ℝ) * (1 - ε) * h < (i 1 : ℝ) * h := by
      rw [hx1] at hx_mem; linarith [mul_le_mul_of_nonneg_left hx0_ge hN_pos.le, hx_mem.1]
    have hNε : (N : ℝ) * (1 - ε) = (N : ℝ) - 1 / 2 := by dsimp only [ε]; field_simp
    have hdiv : (N : ℝ) - 1 / 2 < (i 1 : ℝ) := by
      linarith [(mul_lt_mul_iff_left₀ hh).mp hmul_lt]
    by_contra! hlt_int
    have hle_real : (i 1 : ℝ) + 1 ≤ (N : ℝ) := by exact_mod_cast Int.add_one_le_iff.mpr hlt_int
    linarith
  · have hi0r : (i 0 : ℝ) ≤ -1 := by exact_mod_cast (by omega : i 0 ≤ -1)
    let x : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![(i 0 : ℝ) * h, (i 1 : ℝ) * h]
    have hx0 : x 0 = (i 0 : ℝ) * h := rfl; have hx1 : x 1 = (i 1 : ℝ) * h := rfl
    have hx_mem := mem_wedgeDomain.mp (hi (by
      rw [mem_gridCube, Fin.forall_fin_two, hx0, hx1]
      exact ⟨⟨le_rfl, by linarith⟩, ⟨le_rfl, by linarith⟩⟩))
    have hx0_ge : h ≤ |x 0| := by rw [hx0, abs_of_nonpos (by nlinarith)]; nlinarith
    have hlt_real : (N : ℝ) * h < (i 1 : ℝ) * h := by
      rw [hx1] at hx_mem; linarith [mul_le_mul_of_nonneg_left hx0_ge hN_pos.le, hx_mem.1]
    exact ((by exact_mod_cast (mul_lt_mul_iff_left₀ hh).mp hlt_real : (N : ℤ) < i 1)).le

/-- Any point `x` in `paperCellWithCenter (wedgeDomain N) h i` (`N ≥ 1`, `h > 0`,
`i ∈ interiorCubeFinset (wedgeDomain N) h`) satisfies `((N : ℝ) - 1) * h ≤ x 1`. -/
theorem le_second_of_mem_paperCellWithCenter_wedgeDomain {N : ℕ} (hN : 0 < N) {h : ℝ}
    (hh : 0 < h) {i : Fin 2 → ℤ}
    (hi : i ∈ interiorCubeFinset (wedgeDomain (N : ℝ)) h)
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ paperCellWithCenter (wedgeDomain (N : ℝ)) h i) :
    ((N : ℝ) - 1) * h ≤ x 1 := by
  have hi1 : (N : ℤ) ≤ i 1 := nat_le_second_of_mem_interiorCubeIndices_wedgeDomain hN hh
    ((mem_interiorCubeFinset (isBounded_wedgeDomain (by exact_mod_cast hN)) hh).mp hi)
  rw [mem_paperCellWithCenter] at hx
  rcases hx with hx_cube | hx_cell
  · have hi1r : (N : ℝ) - 1 ≤ (i 1 : ℝ) := by
      have hNi : (N : ℝ) ≤ (i 1 : ℝ) := by exact_mod_cast hi1
      linarith
    nlinarith [((mem_gridCube.mp hx_cube) 1).1]
  · rw [mem_paperCell] at hx_cell
    rcases hx_cell with ⟨j, _, hadj, hxj, _⟩
    have hij : i 1 - 1 ≤ j 1 := by have hk := (abs_le.mp ((gridAdj_iff.mp hadj).2 1)).2; omega
    have hj1r : (N : ℝ) - 1 ≤ (j 1 : ℝ) := by exact_mod_cast (Int.sub_le_sub_right hi1 1).trans hij
    nlinarith [((mem_gridCube.mp hxj) 1).1]

/-- On `wedgeDomain 4`, every `paperCellWithCenter` of width `h > 0` lies in `{x | 3 * h ≤ x 1}`,
leaving `WithLp.toLp 2 ![0, h / 2] ∈ wedgeDomain 4` uncovered whenever `0 < h < 1`. -/
theorem erratum2a_wedge4_uncovered {h : ℝ} (hh₀ : 0 < h) (hh₁ : h < 1) :
    IsBoundedLipschitzDomain (wedgeDomain 4) ∧ IsConnected (wedgeDomain 4) ∧
    (∀ x ∈ ⋃ i ∈ interiorCubeFinset (wedgeDomain 4) h,
      paperCellWithCenter (wedgeDomain 4) h i, 3 * h ≤ x 1) ∧
    WithLp.toLp 2 ![0, h / 2] ∈ wedgeDomain 4 ∧
    WithLp.toLp 2 ![0, h / 2] ∉ ⋃ i ∈ interiorCubeFinset (wedgeDomain 4) h,
      paperCellWithCenter (wedgeDomain 4) h i := by
  have hcov_bd : ∀ x ∈ ⋃ i ∈ interiorCubeFinset (wedgeDomain 4) h,
      paperCellWithCenter (wedgeDomain 4) h i, 3 * h ≤ x 1 := fun x hx ↦ by
    rcases mem_iUnion₂.mp hx with ⟨i, hi, hxi⟩
    have hN := le_second_of_mem_paperCellWithCenter_wedgeDomain (N := 4) (by omega) hh₀ hi hxi
    norm_num at hN; exact hN
  have hp_mem : WithLp.toLp 2 ![0, h / 2] ∈ wedgeDomain 4 := by
    rw [mem_wedgeDomain]
    have h0 : (WithLp.toLp 2 ![0, h / 2] : EuclideanSpace ℝ (Fin 2)) 0 = 0 := rfl
    have h1 : (WithLp.toLp 2 ![0, h / 2] : EuclideanSpace ℝ (Fin 2)) 1 = h / 2 := rfl
    rw [h0, h1, abs_zero, mul_zero]; exact ⟨half_pos hh₀, by linarith⟩
  have hp_not : WithLp.toLp 2 ![0, h / 2] ∉ ⋃ i ∈ interiorCubeFinset (wedgeDomain 4) h,
      paperCellWithCenter (wedgeDomain 4) h i := fun hmem ↦ by
    have h3 := hcov_bd _ hmem; simp at h3; linarith
  exact ⟨isBoundedLipschitzDomain_wedgeDomain (by norm_num),
    isConnected_wedgeDomain (by norm_num), hcov_bd, hp_mem, hp_not⟩

/-- Counterexample to the ball-cover implication for `paperCellWithCenter`: on `wedgeDomain 10` at
grid width `h = r / 5` (`0 < r < 10`), every `paperCellWithCenter` has diameter `< r`,
`P = gridCubeCenter 2 (r / 5) '' ↑S` hits every `paperCellWithCenter` (`i ∈ S`), yet
`WithLp.toLp 2 ![0, r / 10] ∈ wedgeDomain 10` lies outside `⋃ x ∈ P, ball x r`. -/
theorem erratum2a_wedge10_ball_cover_counterexample {r : ℝ} (hr₀ : 0 < r) (hr₁ : r < 10) :
    let h := r / 5
    let S := interiorCubeFinset (wedgeDomain 10) h
    let P := gridCubeCenter 2 h '' (S : Set (Fin 2 → ℤ))
    IsBoundedLipschitzDomain (wedgeDomain 10) ∧ IsConnected (wedgeDomain 10) ∧
    (∀ i : Fin 2 → ℤ, ∀ x ∈ paperCellWithCenter (wedgeDomain 10) h i,
      ∀ y ∈ paperCellWithCenter (wedgeDomain 10) h i, dist x y < r) ∧
    (r ≤ 5 / 11 → S.Nonempty) ∧
    P ⊆ wedgeDomain 10 ∧ P.Finite ∧
    (∀ i ∈ S, (P ∩ paperCellWithCenter (wedgeDomain 10) h i).Nonempty) ∧
    (∀ x ∈ ⋃ i ∈ S, paperCellWithCenter (wedgeDomain 10) h i, (9 / 5 : ℝ) * r ≤ x 1) ∧
    WithLp.toLp 2 ![0, r / 10] ∈ wedgeDomain 10 ∧
    WithLp.toLp 2 ![0, r / 10] ∉ ⋃ x ∈ P, ball x r := by
  intro h S P
  have hh_pos : 0 < h := by dsimp only [h]; positivity
  have h10_pos : (0 : ℝ) < 10 := by norm_num
  have hdiam : ∀ i : Fin 2 → ℤ, ∀ x ∈ paperCellWithCenter (wedgeDomain 10) h i,
      ∀ y ∈ paperCellWithCenter (wedgeDomain 10) h i, dist x y < r := by
    have hnb : ∀ i x, x ∈ paperCellWithCenter (wedgeDomain 10) h i →
        ∀ k : Fin 2, ((i k : ℝ) - 1) * h ≤ x k ∧ x k < ((i k : ℝ) + 2) * h := fun i x hx k ↦ by
      rw [mem_paperCellWithCenter] at hx
      rcases hx with hxc | hxp
      · have hxk := mem_gridCube.mp hxc k; exact ⟨by nlinarith, by nlinarith⟩
      · rw [mem_paperCell] at hxp; rcases hxp with ⟨j, _, hadj, hxj, _⟩
        have hjk := abs_le.mp ((gridAdj_iff.mp hadj).2 k)
        have hjk1 : (i k : ℝ) - 1 ≤ (j k : ℝ) := by exact_mod_cast (by omega : i k - 1 ≤ j k)
        have hjk2 : (j k : ℝ) ≤ (i k : ℝ) + 1 := by exact_mod_cast (by omega : j k ≤ i k + 1)
        have hxk := mem_gridCube.mp hxj k; exact ⟨by nlinarith, by nlinarith⟩
    intro i x hx y hy
    rw [← sq_lt_sq₀ dist_nonneg hr₀.le, dist_eq_norm, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    have hx0 := hnb i x hx 0; have hx1 := hnb i x hx 1
    have hy0 := hnb i y hy 0; have hy1 := hnb i y hy 1
    have hdx0 : ‖(x - y) 0‖ ^ 2 < (3 * h) ^ 2 := by
      rw [PiLp.sub_apply, Real.norm_eq_abs, sq_abs]; nlinarith [hx0.1, hx0.2, hy0.1, hy0.2]
    have hdx1 : ‖(x - y) 1‖ ^ 2 < (3 * h) ^ 2 := by
      rw [PiLp.sub_apply, Real.norm_eq_abs, sq_abs]; nlinarith [hx1.1, hx1.2, hy1.1, hy1.2]
    dsimp only [h] at hdx0 hdx1; nlinarith [sq_pos_of_pos hr₀]
  have hS_ne : r ≤ 5 / 11 → S.Nonempty := fun hr_small ↦
    ⟨![0, 10], (mem_interiorCubeFinset (isBounded_wedgeDomain h10_pos) hh_pos).mpr
      (mem_interiorCubeIndices.mpr fun x hx ↦ by
        rw [mem_gridCube, Fin.forall_fin_two] at hx
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Int.cast_zero, zero_mul, zero_add,
          one_mul, Int.cast_ofNat] at hx
        rw [mem_wedgeDomain]
        have habs : |x 0| < h := by rw [abs_of_nonneg hx.1.1]; exact hx.1.2
        have h11 : (11 : ℝ) * h ≤ 1 := by dsimp only [h]; linarith
        exact ⟨by linarith, by linarith⟩)⟩
  have hP_sub : P ⊆ wedgeDomain 10 := by
    rintro _ ⟨i, hiS, rfl⟩
    exact (mem_interiorCubeIndices.mp
      ((mem_interiorCubeFinset (isBounded_wedgeDomain h10_pos) hh_pos).mp hiS))
      (gridCubeCenter_mem_gridCube hh_pos i)
  have hP_hit : ∀ i ∈ S, (P ∩ paperCellWithCenter (wedgeDomain 10) h i).Nonempty := fun i hiS ↦
    ⟨gridCubeCenter 2 h i, ⟨i, hiS, rfl⟩,
      mem_paperCellWithCenter.mpr (Or.inl (gridCubeCenter_mem_gridCube hh_pos i))⟩
  have hcell_bd : ∀ x ∈ ⋃ i ∈ S, paperCellWithCenter (wedgeDomain 10) h i,
      (9 / 5 : ℝ) * r ≤ x 1 := fun x hx ↦ by
    rcases mem_iUnion₂.mp hx with ⟨i, hiS, hxi⟩
    have hN := le_second_of_mem_paperCellWithCenter_wedgeDomain (N := 10) (by omega) hh_pos hiS hxi
    dsimp only [h] at hN; linarith
  have hp_mem : WithLp.toLp 2 ![0, r / 10] ∈ wedgeDomain 10 := by
    rw [mem_wedgeDomain]
    have h0 : (WithLp.toLp 2 ![0, r / 10] : EuclideanSpace ℝ (Fin 2)) 0 = 0 := rfl
    have h1 : (WithLp.toLp 2 ![0, r / 10] : EuclideanSpace ℝ (Fin 2)) 1 = r / 10 := rfl
    rw [h0, h1, abs_zero, mul_zero]; exact ⟨by positivity, by linarith⟩
  have hp_not : WithLp.toLp 2 ![0, r / 10] ∉ ⋃ x ∈ P, ball x r := fun hmem ↦ by
    rcases mem_iUnion₂.mp hmem with ⟨x, ⟨i, hiS, rfl⟩, hball⟩
    have hx1 := hcell_bd _ (mem_iUnion₂.mpr ⟨i, hiS,
      mem_paperCellWithCenter.mpr (Or.inl (gridCubeCenter_mem_gridCube hh_pos i))⟩)
    have hcoord : |r / 10 - (gridCubeCenter 2 h i) 1| ≤
        dist (WithLp.toLp 2 ![0, r / 10]) (gridCubeCenter 2 h i) := by
      simpa [dist_eq_norm, Real.norm_eq_abs] using
        PiLp.norm_apply_le (WithLp.toLp 2 ![0, r / 10] - gridCubeCenter 2 h i) 1
    rw [abs_sub_comm] at hcoord; linarith [(le_abs_self _).trans hcoord, mem_ball.mp hball]
  exact ⟨isBoundedLipschitzDomain_wedgeDomain h10_pos, isConnected_wedgeDomain h10_pos.le,
    hdiam, hS_ne, hP_sub, (Finset.finite_toSet S).image (gridCubeCenter 2 h), hP_hit, hcell_bd,
    hp_mem, hp_not⟩

end Erratum2aWedge

end MeasureTheory

/-! ### 4. Erratum 2b Counterexample on an Oblique Convex Triangle -/

namespace SimpleGraph

/-- Grid-adjacency `SimpleGraph` on a finite set `S : Finset (Fin d → ℤ)` of cube indices,
joining distinct `i, j : S` iff `MeasureTheory.gridAdj i.1 j.1`. -/
def gridAdjGraph {d : ℕ} (S : Finset (Fin d → ℤ)) : _root_.SimpleGraph S where
  Adj i j := MeasureTheory.gridAdj i.1 j.1
  symm := ⟨fun i j h ↦ by
    rw [MeasureTheory.gridAdj_iff] at h ⊢
    exact ⟨fun heq ↦ h.1 heq.symm, fun k ↦ by rw [abs_sub_comm]; exact h.2 k⟩⟩
  loopless := ⟨fun i h ↦ (MeasureTheory.gridAdj_iff.mp h).1 rfl⟩

/-- Unfolding of `SimpleGraph.gridAdjGraph`. -/
theorem gridAdjGraph_def {d : ℕ} (S : Finset (Fin d → ℤ)) :
    (gridAdjGraph S).Adj = fun i j ↦ MeasureTheory.gridAdj i.1 j.1 := rfl

/-- Adjacency characterization for `SimpleGraph.gridAdjGraph`. -/
@[simp, grind =] theorem gridAdjGraph_adj {d : ℕ} {S : Finset (Fin d → ℤ)} {i j : S} :
    (gridAdjGraph S).Adj i j ↔ MeasureTheory.gridAdj i.1 j.1 := Iff.rfl

end SimpleGraph

namespace MeasureTheory

section Erratum2bObliqueTriangle

/-- Narrow oblique open triangle `{x : EuclideanSpace ℝ (Fin 2) | |x 0 - 1/2 - 2 * x 1| <
(1 / 100) * (2 * (x 0 - 1 / 2) + x 1) ∧ 0 < 2 * (x 0 - 1 / 2) + x 1 ∧
2 * (x 0 - 1 / 2) + x 1 < 100}`. -/
def obliqueTriangle : Set (EuclideanSpace ℝ (Fin 2)) :=
  {x | |x 0 - 1 / 2 - 2 * x 1| < (1 / 100 : ℝ) * (2 * (x 0 - 1 / 2) + x 1) ∧
    0 < 2 * (x 0 - 1 / 2) + x 1 ∧ 2 * (x 0 - 1 / 2) + x 1 < 100}

/-- Unfolding of `obliqueTriangle`. -/
theorem obliqueTriangle_def :
    obliqueTriangle =
      {x : EuclideanSpace ℝ (Fin 2) |
        |x 0 - 1 / 2 - 2 * x 1| < (1 / 100 : ℝ) * (2 * (x 0 - 1 / 2) + x 1) ∧
        0 < 2 * (x 0 - 1 / 2) + x 1 ∧ 2 * (x 0 - 1 / 2) + x 1 < 100} := rfl

/-- Membership characterization for `obliqueTriangle`. -/
@[simp, grind =] theorem mem_obliqueTriangle {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ obliqueTriangle ↔
      |x 0 - 1 / 2 - 2 * x 1| < (1 / 100 : ℝ) * (2 * (x 0 - 1 / 2) + x 1) ∧
      0 < 2 * (x 0 - 1 / 2) + x 1 ∧ 2 * (x 0 - 1 / 2) + x 1 < 100 := Iff.rfl

/-- `obliqueTriangle` is open in `EuclideanSpace ℝ (Fin 2)`. -/
theorem isOpen_obliqueTriangle : IsOpen obliqueTriangle := by
  rw [obliqueTriangle_def]
  have hL1 : Continuous fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0 - 1 / 2 - 2 * x 1 :=
    ((EuclideanSpace.proj 0).continuous.sub continuous_const).sub
      (continuous_const.mul (EuclideanSpace.proj 1).continuous)
  have hL2 : Continuous fun x : EuclideanSpace ℝ (Fin 2) ↦ 2 * (x 0 - 1 / 2) + x 1 :=
    (continuous_const.mul ((EuclideanSpace.proj 0).continuous.sub continuous_const)).add
      (EuclideanSpace.proj 1).continuous
  exact (isOpen_lt hL1.abs (continuous_const.mul hL2)).inter
    ((isOpen_lt continuous_const hL2).inter (isOpen_lt hL2 continuous_const))

/-- `obliqueTriangle` is nonempty, witnessed by `(5 / 2, 1)`. -/
theorem obliqueTriangle_nonempty : obliqueTriangle.Nonempty :=
  ⟨WithLp.toLp 2 ![5 / 2, 1], by rw [mem_obliqueTriangle]; simp; norm_num⟩

/-- `obliqueTriangle` is bounded in `EuclideanSpace ℝ (Fin 2)`. -/
theorem isBounded_obliqueTriangle : Bornology.IsBounded obliqueTriangle := by
  refine Metric.isBounded_closedBall.subset (fun x hx ↦ ?_ : obliqueTriangle ⊆ closedBall 0 100)
  rw [mem_obliqueTriangle] at hx
  set u : ℝ := x 0 - 1 / 2 - 2 * x 1
  set v : ℝ := 2 * (x 0 - 1 / 2) + x 1
  have hu_bd := abs_lt.mp (hx.1.trans (by linarith [hx.2.2]) : |u| < 1)
  have hx0_id : 5 * (x 0 - 1 / 2) = u + 2 * v := by dsimp only [u, v]; ring
  have hx1_id : 5 * x 1 = v - 2 * u := by dsimp only [u, v]; ring
  have hx0_bd : |x 0| < 50 := abs_lt.mpr ⟨by linarith, by linarith⟩
  have hx1_bd : |x 1| < 50 := abs_lt.mpr ⟨by linarith, by linarith⟩
  rw [mem_closedBall_zero_iff, ← sq_le_sq₀ (norm_nonneg x) (by norm_num),
    EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Real.norm_eq_abs, Real.norm_eq_abs]
  linarith [(sq_lt_sq₀ (abs_nonneg (x 0)) (by norm_num)).mpr hx0_bd,
    (sq_lt_sq₀ (abs_nonneg (x 1)) (by norm_num)).mpr hx1_bd]

/-- `obliqueTriangle` is convex. -/
theorem convex_obliqueTriangle : Convex ℝ obliqueTriangle := by
  intro x hx y hy a b ha hb hab
  rw [mem_obliqueTriangle] at hx hy ⊢
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  let u := fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0 - 1 / 2 - 2 * z 1
  let v := fun z : EuclideanSpace ℝ (Fin 2) ↦ 2 * (z 0 - 1 / 2) + z 1
  have hu_lin : a * x 0 + b * y 0 - 1 / 2 - 2 * (a * x 1 + b * y 1) = a * u x + b * u y := by
    dsimp only [u]
    calc a * x 0 + b * y 0 - 1 / 2 - 2 * (a * x 1 + b * y 1)
        = a * x 0 + b * y 0 - (a + b) * (1 / 2) - 2 * (a * x 1 + b * y 1) := by rw [hab, one_mul]
      _ = a * (x 0 - 1 / 2 - 2 * x 1) + b * (y 0 - 1 / 2 - 2 * y 1) := by ring
  have hv_lin : 2 * (a * x 0 + b * y 0 - 1 / 2) + (a * x 1 + b * y 1) = a * v x + b * v y := by
    dsimp only [v]
    calc 2 * (a * x 0 + b * y 0 - 1 / 2) + (a * x 1 + b * y 1)
        = 2 * (a * x 0 + b * y 0 - (a + b) * (1 / 2)) + (a * x 1 + b * y 1) := by
          rw [hab, one_mul]
      _ = a * (2 * (x 0 - 1 / 2) + x 1) + b * (2 * (y 0 - 1 / 2) + y 1) := by ring
  rw [hu_lin, hv_lin]
  have htri : |a * u x + b * u y| ≤ a * |u x| + b * |u y| :=
    (abs_add_le _ _).trans_eq (by rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb])
  rcases eq_or_lt_of_le ha with rfl | ha_pos
  · have hb1 : b = 1 := by linarith
    subst hb1; simpa [u, v] using hy
  · exact ⟨lt_of_le_of_lt htri (by
        linarith [mul_lt_mul_of_pos_left hx.1 ha_pos, mul_le_mul_of_nonneg_left hy.1.le hb]),
      by linarith [mul_pos ha_pos hx.2.1, mul_nonneg hb hy.2.1.le],
      by linarith [mul_lt_mul_of_pos_left hx.2.2 ha_pos, mul_le_mul_of_nonneg_left hy.2.2.le hb]⟩

/-- `obliqueTriangle` is connected. -/
theorem isConnected_obliqueTriangle : IsConnected obliqueTriangle :=
  convex_obliqueTriangle.isConnected obliqueTriangle_nonempty

/-- `obliqueTriangle` is a bounded Lipschitz domain. -/
theorem isBoundedLipschitzDomain_obliqueTriangle : IsBoundedLipschitzDomain obliqueTriangle :=
  isBoundedLipschitzDomain_of_convex (by omega) obliqueTriangle_nonempty
    isBounded_obliqueTriangle isOpen_obliqueTriangle convex_obliqueTriangle

private lemma oblique_h_id {k : ℕ} (hk : 5 ≤ k) :
    0 < (1 : ℝ) / (2 * (k : ℝ) + 1) ∧
    (1 : ℝ) / (2 * (k : ℝ) + 1) ≤ 1 / 11 ∧
    (k : ℝ) * ((1 : ℝ) / (2 * (k : ℝ) + 1)) + ((1 : ℝ) / (2 * (k : ℝ) + 1)) / 2 = 1 / 2 := by
  have hk_r : (5 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  refine ⟨by positivity, (div_le_div_iff₀ (by positivity) (by norm_num)).mpr (by linarith), ?_⟩
  · have hne : 2 * (k : ℝ) + 1 ≠ 0 := by positivity
    field_simp

private lemma oblique_cube_mem {k : ℕ} (hk : 5 ≤ k) {a b : ℕ}
    (ha_b : (a : ℝ) - 2 * (b : ℝ) = 1) (hlo : 207 ≤ 2 * a + b) (hhi : 2 * a + b ≤ 460) :
    ![(a : ℤ) + (k : ℤ), (b : ℤ)] ∈
      interiorCubeFinset obliqueTriangle ((1 : ℝ) / (2 * (k : ℝ) + 1)) := by
  set h : ℝ := 1 / (2 * (k : ℝ) + 1)
  obtain ⟨hh_pos, hh_le, hk_id⟩ := oblique_h_id hk
  rw [mem_interiorCubeFinset isBounded_obliqueTriangle hh_pos, mem_interiorCubeIndices]
  intro x hx; rw [mem_gridCube, Fin.forall_fin_two] at hx
  have h0_0 : (![(a : ℤ) + (k : ℤ), (b : ℤ)] 0 : ℝ) = (a : ℝ) + (k : ℝ) := by simp
  have h0_1 : (![(a : ℤ) + (k : ℤ), (b : ℤ)] 1 : ℝ) = (b : ℝ) := by simp
  rw [h0_0, h0_1] at hx
  have hsub_h : (a : ℝ) * h - 2 * (b : ℝ) * h = h := by nlinarith [ha_b, hh_pos]
  have hlo_r : (207 : ℝ) ≤ 2 * (a : ℝ) + (b : ℝ) := by exact_mod_cast hlo
  have hhi_r : 2 * (a : ℝ) + (b : ℝ) ≤ 460 := by exact_mod_cast hhi
  have hlo_h : 207 * h ≤ 2 * (a : ℝ) * h + (b : ℝ) * h := by nlinarith [hh_pos]
  have hhi_h : 2 * (a : ℝ) * h + (b : ℝ) * h ≤ 460 * h := by nlinarith [hh_pos]
  have ht_abs : |x 0 - 1 / 2 - 2 * x 1| < (3 / 2 : ℝ) * h :=
    abs_lt.mpr ⟨by linarith [hx.1.1, hx.2.2], by linarith [hx.1.2, hx.2.1]⟩
  rw [mem_obliqueTriangle]
  exact ⟨by linarith [hx.1.1, hx.2.1], by linarith [hx.1.1, hx.2.1], by nlinarith [hx.1.2, hx.2.2]⟩

/-- For every `k ≥ 5` with `h = 1 / (2 * k + 1)`, the grid cube `![83 + k, 41]` lies inside
`obliqueTriangle`. -/
theorem i1_mem_interiorCubeFinset_obliqueTriangle {k : ℕ} (hk : 5 ≤ k) :
    ![83 + (k : ℤ), 41] ∈
      interiorCubeFinset obliqueTriangle ((1 : ℝ) / (2 * (k : ℝ) + 1)) :=
  oblique_cube_mem hk (a := 83) (b := 41) (by norm_num) (by omega) (by omega)

/-- For every `k ≥ 5` with `h = 1 / (2 * k + 1)`, the grid cube `![183 + k, 91]` lies inside
`obliqueTriangle`. -/
theorem i2_mem_interiorCubeFinset_obliqueTriangle {k : ℕ} (hk : 5 ≤ k) :
    ![183 + (k : ℤ), 91] ∈
      interiorCubeFinset obliqueTriangle ((1 : ℝ) / (2 * (k : ℝ) + 1)) :=
  oblique_cube_mem hk (a := 183) (b := 91) (by norm_num) (by omega) (by omega)

/-- For every `k ≥ 5` with `h = 1 / (2 * k + 1)`, none of the 8 grid-adjacent neighbors of
`i₁ = ![83 + k, 41]` lies inside `obliqueTriangle`. -/
theorem not_gridAdj_i1_of_mem_interiorCubeFinset_obliqueTriangle {k : ℕ} (hk : 5 ≤ k)
    {j : Fin 2 → ℤ}
    (hj : j ∈ interiorCubeFinset obliqueTriangle ((1 : ℝ) / (2 * (k : ℝ) + 1))) :
    ¬ gridAdj ![83 + (k : ℤ), 41] j := by
  set h : ℝ := 1 / (2 * (k : ℝ) + 1)
  obtain ⟨hh_pos, _, hk_id⟩ := oblique_h_id hk
  intro hadj; rw [gridAdj_iff] at hadj
  have hj_sub : gridCube 2 h j ⊆ obliqueTriangle := by
    rwa [mem_interiorCubeFinset isBounded_obliqueTriangle hh_pos, mem_interiorCubeIndices] at hj
  have hbound0 := abs_le.mp (hadj.2 0); have hbound1 := abs_le.mp (hadj.2 1)
  have hi1_0 : (![83 + (k : ℤ), 41] 0 : ℤ) = 83 + (k : ℤ) := rfl
  have hi1_1 : (![83 + (k : ℤ), 41] 1 : ℤ) = 41 := rfl
  rw [hi1_0] at hbound0; rw [hi1_1] at hbound1
  let δ₀ : ℤ := j 0 - (83 + (k : ℤ)); let δ₁ : ℤ := j 1 - 41
  have hδ0_eq : δ₀ = j 0 - (83 + (k : ℤ)) := rfl; have hδ1_eq : δ₁ = j 1 - 41 := rfl
  have hne : δ₀ ≠ 0 ∨ δ₁ ≠ 0 := by
    by_contra! hall; apply hadj.1; ext m; fin_cases m
    · change (83 + (k : ℤ)) = j 0; omega
    · change (41 : ℤ) = j 1; omega
  have hlin_ne : δ₀ - 2 * δ₁ ≠ 0 := by omega
  have hj0_eq : (j 0 : ℝ) = 83 + (k : ℝ) + (δ₀ : ℝ) := by
    exact_mod_cast (by omega : j 0 = 83 + (k : ℤ) + δ₀)
  have hj1_eq : (j 1 : ℝ) = 41 + (δ₁ : ℝ) := by exact_mod_cast (by omega : j 1 = 41 + δ₁)
  have hδ0_r : (δ₀ : ℝ) ≤ 1 := by exact_mod_cast (by omega : δ₀ ≤ 1)
  have hδ1_r : (δ₁ : ℝ) ≤ 1 := by exact_mod_cast (by omega : δ₁ ≤ 1)
  rcases lt_or_gt_of_ne hlin_ne with hneg | hpos
  · have hle_r : (δ₀ : ℝ) - 2 * (δ₁ : ℝ) ≤ -1 := by exact_mod_cast (by omega : δ₀ - 2 * δ₁ ≤ -1)
    let x : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![(j 0 : ℝ) * h, ((j 1 : ℝ) + 99 / 100) * h]
    have hx0 : x 0 = (j 0 : ℝ) * h := rfl; have hx1 : x 1 = ((j 1 : ℝ) + 99 / 100) * h := rfl
    have hx_tri := mem_obliqueTriangle.mp (hj_sub (by
      rw [mem_gridCube, Fin.forall_fin_two, hx0, hx1]
      exact ⟨⟨le_rfl, by linarith⟩, ⟨by nlinarith, by nlinarith⟩⟩))
    have hx0_sub : x 0 - 1 / 2 = (82 + 1 / 2 + (δ₀ : ℝ)) * h := by rw [hx0, hj0_eq]; linarith
    have hx1_eq : x 1 = (41 + (δ₁ : ℝ) + 99 / 100) * h := by rw [hx1, hj1_eq]
    have ht_le : x 0 - 1 / 2 - 2 * x 1 ≤ -(248 / 100 : ℝ) * h := by
      rw [hx0_sub, hx1_eq]; nlinarith [hle_r, hh_pos]
    have ht_abs : (248 / 100 : ℝ) * h ≤ |x 0 - 1 / 2 - 2 * x 1| := by
      rw [abs_of_nonpos (by linarith)]; linarith
    have hs_le : 2 * (x 0 - 1 / 2) + x 1 ≤ (209 + 99 / 100 : ℝ) * h := by
      rw [hx0_sub, hx1_eq]; nlinarith [hδ0_r, hδ1_r, hh_pos]
    linarith [hx_tri.1]
  · have hge_r : 1 ≤ (δ₀ : ℝ) - 2 * (δ₁ : ℝ) := by exact_mod_cast (by omega : 1 ≤ δ₀ - 2 * δ₁)
    let x : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![((j 0 : ℝ) + 99 / 100) * h, (j 1 : ℝ) * h]
    have hx0 : x 0 = ((j 0 : ℝ) + 99 / 100) * h := rfl; have hx1 : x 1 = (j 1 : ℝ) * h := rfl
    have hx_tri := mem_obliqueTriangle.mp (hj_sub (by
      rw [mem_gridCube, Fin.forall_fin_two, hx0, hx1]
      exact ⟨⟨by nlinarith, by nlinarith⟩, ⟨le_rfl, by linarith⟩⟩))
    have hx0_sub : x 0 - 1 / 2 = (82 + 1 / 2 + (δ₀ : ℝ) + 99 / 100) * h := by
      rw [hx0, hj0_eq]; linarith
    have hx1_eq : x 1 = (41 + (δ₁ : ℝ)) * h := by rw [hx1, hj1_eq]
    have ht_ge : (249 / 100 : ℝ) * h ≤ x 0 - 1 / 2 - 2 * x 1 := by
      rw [hx0_sub, hx1_eq]; nlinarith [hge_r, hh_pos]
    have ht_abs : (249 / 100 : ℝ) * h ≤ |x 0 - 1 / 2 - 2 * x 1| := ht_ge.trans (le_abs_self _)
    have hs_le : 2 * (x 0 - 1 / 2) + x 1 ≤ (210 + 98 / 100 : ℝ) * h := by
      rw [hx0_sub, hx1_eq]; nlinarith [hδ0_r, hδ1_r, hh_pos]
    linarith [hx_tri.1]

private lemma not_reachable_of_isolated {V : Type*} (G : _root_.SimpleGraph V) {u v : V}
    (hne : u ≠ v) (hiso : ∀ z : V, ¬ G.Adj u z) : ¬ G.Reachable u v := by
  rintro ⟨w⟩; cases w with | nil => exact hne rfl | cons hadj _ => exact hiso _ hadj

/-- For every `k ≥ 5` with `h = 1 / (2 * k + 1)`, the grid-adjacency graph
`SimpleGraph.gridAdjGraph (interiorCubeFinset obliqueTriangle h)` is disconnected. -/
theorem not_connected_gridAdjGraph_obliqueTriangle {k : ℕ} (hk : 5 ≤ k) :
    ¬ (SimpleGraph.gridAdjGraph
      (interiorCubeFinset obliqueTriangle ((1 : ℝ) / (2 * (k : ℝ) + 1)))).Connected := by
  let S := interiorCubeFinset obliqueTriangle ((1 : ℝ) / (2 * (k : ℝ) + 1))
  have hi1 : ![83 + (k : ℤ), 41] ∈ S := i1_mem_interiorCubeFinset_obliqueTriangle hk
  have hi2 : ![183 + (k : ℤ), 91] ∈ S := i2_mem_interiorCubeFinset_obliqueTriangle hk
  have hne : (⟨![83 + (k : ℤ), 41], hi1⟩ : S) ≠ ⟨![183 + (k : ℤ), 91], hi2⟩ := fun heq ↦ by
    have h1 := congrArg (fun p : S ↦ p.1 1) heq; simp at h1
  intro hconn
  exact not_reachable_of_isolated (SimpleGraph.gridAdjGraph S) hne
    (fun z hadj ↦ not_gridAdj_i1_of_mem_interiorCubeFinset_obliqueTriangle hk z.2
      (SimpleGraph.gridAdjGraph_adj.mp hadj))
    (hconn ⟨![83 + (k : ℤ), 41], hi1⟩ ⟨![183 + (k : ℤ), 91], hi2⟩)

/-- There exist arbitrarily small grid widths `h > 0` for which
`interiorCubeFinset obliqueTriangle h` has at least two cubes yet its grid-adjacency graph is
disconnected. -/
theorem exists_not_connected_gridAdjGraph_obliqueTriangle {δ : ℝ} (hδ : 0 < δ) :
    ∃ h : ℝ, 0 < h ∧ h < δ ∧ 2 ≤ (interiorCubeFinset obliqueTriangle h).card ∧
      ¬ (SimpleGraph.gridAdjGraph (interiorCubeFinset obliqueTriangle h)).Connected := by
  obtain ⟨n, hn⟩ := exists_nat_gt (1 / δ)
  let k : ℕ := max 5 n; have hk5 : 5 ≤ k := le_max_left 5 n
  let h : ℝ := 1 / (2 * (k : ℝ) + 1)
  have hh_lt : h < δ := by
    have hk_r : (n : ℝ) ≤ (k : ℝ) := by exact_mod_cast le_max_right 5 n
    have h2 := (div_lt_iff₀ hδ).mp (by linarith : 1 / δ < 2 * (k : ℝ) + 1)
    dsimp only [h]; rw [div_lt_iff₀ (by positivity)]; linarith
  have hi1 := i1_mem_interiorCubeFinset_obliqueTriangle hk5
  have hi2 := i2_mem_interiorCubeFinset_obliqueTriangle hk5
  have hne : ![83 + (k : ℤ), 41] ≠ ![183 + (k : ℤ), 91] := fun heq ↦ by
    have h1 := congrArg (fun f : Fin 2 → ℤ ↦ f 1) heq; simp at h1
  have hcard : 2 ≤ (interiorCubeFinset obliqueTriangle h).card :=
    calc 2 = ({![83 + (k : ℤ), 41], ![183 + (k : ℤ), 91]} : Finset (Fin 2 → ℤ)).card :=
        (Finset.card_pair hne).symm
      _ ≤ (interiorCubeFinset obliqueTriangle h).card := Finset.card_le_card fun x hx ↦ by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl <;> assumption
  exact ⟨h, by dsimp only [h]; positivity, hh_lt, hcard,
    not_connected_gridAdjGraph_obliqueTriangle hk5⟩

end Erratum2bObliqueTriangle

end MeasureTheory

end Papers.arxiv_2309_09305

end
