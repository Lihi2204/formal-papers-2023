module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiachen Jiang, Jinxin Zhou, Peng Wang, Qing
   Qu, Dustin Mixon, Chong You, Zhihui Zhu, "Generalized Neural Collapse for a Large Number of
   Classes", arXiv:2310.05351 (v3), https://arxiv.org/abs/2310.05351v3. Original paper copyright
   (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2310_05351.Setup
public import Mathlib.Analysis.InnerProductSpace.Projection.Minimal

/-!
# Optimal Features for Fixed Classifier (`arXiv:2310.05351v3`, Appendix C.2)

Characterization of the optimal unit-norm feature vector for a fixed classifier `W : OB d K` and
class `k : Fin K` when `w_k ∉ conv({w_j}_{j ≠ k})` (`arXiv:2310.05351v3`, Appendix C.2):

1. **Orthogonal projection onto `otherWeightsHull W k`**: existence, minimum-distance attainment,
   variational inner-product characterization, uniqueness `projOtherWeights`, and the normalized
   optimal feature vector `optimalFeatureFor` on `Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1`.
2. **Closed-ball relaxation equivalence**: extending the inner-product minimax problem from the
   unit sphere to the closed unit ball preserves the infimum `-oneVsRestDist W k` and forces any
   ball minimizer to have unit norm and coincide with `optimalFeatureFor`.
3. **Lagrangian strong duality**: zero duality gap between the primal minimax problem on the closed
   unit ball and the dual simplex maximization `max_{v ∈ Δ_{-k}} -‖w_k - ∑ j, v_j w_j‖`, together
   with the explicit primal-dual recovery formula.
4. **Sphere minimax characterization and non-injective lower bound**: exact minimax value
   `-oneVsRestDist W k` and unique attainment by `optimalFeatureFor` on `sphere 0 1`, plus the
   nonnegativity bound `0 ≤ hardMaxLoss W H` when `W` has repeated columns.

## Main declarations

* `Papers.arxiv_2310_05351.projOtherWeights`,
  `Papers.arxiv_2310_05351.projOtherWeights_mem`,
  `Papers.arxiv_2310_05351.norm_sub_projOtherWeights`,
  `Papers.arxiv_2310_05351.inner_sub_projOtherWeights_nonpos`,
  `Papers.arxiv_2310_05351.eq_projOtherWeights_of_mem_of_norm_eq`,
  `Papers.arxiv_2310_05351.optimalFeatureFor`.
* `Papers.arxiv_2310_05351.sampleHardMaxBall`,
  `Papers.arxiv_2310_05351.sampleHardMaxBall_le_iff`,
  `Papers.arxiv_2310_05351.neg_oneVsRestDist_le_max_inner_of_norm_le_one`,
  `Papers.arxiv_2310_05351.norm_eq_one_of_ball_hardMax_minimizer`,
  `Papers.arxiv_2310_05351.argmin_closedBall_hardMax_eq_sphere`.
* `Papers.arxiv_2310_05351.dualSimplex`,
  `Papers.arxiv_2310_05351.dualHardMaxObj`,
  `Papers.arxiv_2310_05351.optimize_h_strong_duality`,
  `Papers.arxiv_2310_05351.exists_dual_optimal_of_primal_optimal`,
  `Papers.arxiv_2310_05351.optimize_h_duality`.
* `Papers.arxiv_2310_05351.neg_oneVsRestDist_le_sampleHardMax`,
  `Papers.arxiv_2310_05351.sampleHardMax_optimalFeatureFor`,
  `Papers.arxiv_2310_05351.sInf_sampleHardMax_eq`,
  `Papers.arxiv_2310_05351.eq_optimalFeatureFor_of_sampleHardMax_le`,
  `Papers.arxiv_2310_05351.zero_le_hardMaxLoss_of_not_injective`.

## Source correspondence

* Appendix C.2: `projOtherWeights`,
  `optimalFeatureFor`, `neg_oneVsRestDist_le_sampleHardMax`, `sampleHardMax_optimalFeatureFor`,
  `sInf_sampleHardMax_eq`, `eq_optimalFeatureFor_of_sampleHardMax_le`.
* Appendix C.2: `sampleHardMaxBall`,
  `neg_oneVsRestDist_le_max_inner_of_norm_le_one`, `norm_eq_one_of_ball_hardMax_minimizer`,
  `argmin_closedBall_hardMax_eq_sphere`.
* Appendix C.2: `dualSimplex`, `dualHardMaxObj`,
  `optimize_h_strong_duality`, `exists_dual_optimal_of_primal_optimal`, `optimize_h_duality`.
* Appendix C.3 (, non-injective case):
  `zero_le_hardMaxLoss_of_not_injective`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Finset Metric Set Topology
open scoped RealInnerProductSpace

namespace Papers.arxiv_2310_05351

/-! ### 1. Orthogonal Projection onto `otherWeightsHull W k` and Optimal Feature -/

/-- Unique closest point in `otherWeightsHull W k` to `W k` (`2 ≤ K`). -/
noncomputable def projOtherWeights {d K : ℕ} (hK : 2 ≤ K) (W : OB d K) (k : Fin K) :
    EuclideanSpace ℝ (Fin d) :=
  Classical.choose
    (exists_norm_eq_iInf_of_complete_convex (nonempty_otherWeightsHull hK W k)
      (isCompact_otherWeightsHull W k).isComplete (convex_otherWeightsHull W k)
      (W k : EuclideanSpace ℝ (Fin d)))

/-- The projection `projOtherWeights hK W k` belongs to `otherWeightsHull W k`. -/
theorem projOtherWeights_mem {d K : ℕ} (hK : 2 ≤ K) (W : OB d K) (k : Fin K) :
    projOtherWeights hK W k ∈ otherWeightsHull W k :=
  (Classical.choose_spec
    (exists_norm_eq_iInf_of_complete_convex (nonempty_otherWeightsHull hK W k)
      (isCompact_otherWeightsHull W k).isComplete (convex_otherWeightsHull W k)
      (W k : EuclideanSpace ℝ (Fin d)))).1

/-- The distance from `W k` to `projOtherWeights hK W k` equals `oneVsRestDist W k`. -/
theorem norm_sub_projOtherWeights {d K : ℕ} (hK : 2 ≤ K) (W : OB d K) (k : Fin K) :
    ‖(W k : EuclideanSpace ℝ (Fin d)) - projOtherWeights hK W k‖ = oneVsRestDist W k := by
  have hmin :
      ‖(W k : EuclideanSpace ℝ (Fin d)) - projOtherWeights hK W k‖ =
        ⨅ y : otherWeightsHull W k,
          ‖(W k : EuclideanSpace ℝ (Fin d)) - (y : EuclideanSpace ℝ (Fin d))‖ :=
    (Classical.choose_spec
      (exists_norm_eq_iInf_of_complete_convex (nonempty_otherWeightsHull hK W k)
        (isCompact_otherWeightsHull W k).isComplete (convex_otherWeightsHull W k)
        (W k : EuclideanSpace ℝ (Fin d)))).2
  refine le_antisymm ?_ (oneVsRestDist_le_norm_sub (projOtherWeights_mem hK W k))
  rw [oneVsRestDist_def, le_infDist (nonempty_otherWeightsHull hK W k)]
  intro y hy
  rw [dist_eq_norm, hmin]
  have hbdd : BddBelow (Set.range fun z : otherWeightsHull W k ↦
      ‖(W k : EuclideanSpace ℝ (Fin d)) - (z : EuclideanSpace ℝ (Fin d))‖) :=
    ⟨0, Set.forall_mem_range.2 fun _ ↦ norm_nonneg _⟩
  exact ciInf_le hbdd ⟨y, hy⟩

/-- Variational characterization of `projOtherWeights hK W k`: for all `y ∈ otherWeightsHull W k`,
`⟪w_k - projOtherWeights hK W k, y - projOtherWeights hK W k⟫ ≤ 0`. -/
theorem inner_sub_projOtherWeights_nonpos {d K : ℕ} (hK : 2 ≤ K) (W : OB d K) (k : Fin K) :
    ∀ y ∈ otherWeightsHull W k,
      ⟪(W k : EuclideanSpace ℝ (Fin d)) - projOtherWeights hK W k,
        y - projOtherWeights hK W k⟫ ≤ 0 := by
  have hmin :
      ‖(W k : EuclideanSpace ℝ (Fin d)) - projOtherWeights hK W k‖ =
        ⨅ y : otherWeightsHull W k,
          ‖(W k : EuclideanSpace ℝ (Fin d)) - (y : EuclideanSpace ℝ (Fin d))‖ :=
    (Classical.choose_spec
      (exists_norm_eq_iInf_of_complete_convex (nonempty_otherWeightsHull hK W k)
        (isCompact_otherWeightsHull W k).isComplete (convex_otherWeightsHull W k)
        (W k : EuclideanSpace ℝ (Fin d)))).2
  exact (norm_eq_iInf_iff_real_inner_le_zero (convex_otherWeightsHull W k)
    (projOtherWeights_mem hK W k)).1 hmin

/-- Any point in `otherWeightsHull W k` whose distance to `W k` is at most `oneVsRestDist W k`
equals `projOtherWeights hK W k`. -/
theorem eq_projOtherWeights_of_mem_of_norm_le {d K : ℕ} (hK : 2 ≤ K) (W : OB d K) (k : Fin K)
    {y : EuclideanSpace ℝ (Fin d)} (hy : y ∈ otherWeightsHull W k)
    (hnorm : ‖(W k : EuclideanSpace ℝ (Fin d)) - y‖ ≤ oneVsRestDist W k) :
    y = projOtherWeights hK W k := by
  set w := (W k : EuclideanSpace ℝ (Fin d))
  set p := projOtherWeights hK W k
  have hinner : ⟪w - p, y - p⟫ ≤ 0 := inner_sub_projOtherWeights_nonpos hK W k y hy
  have hdist : ‖w - y‖ ≤ ‖w - p‖ := hnorm.trans_eq (norm_sub_projOtherWeights hK W k).symm
  have hsq : ‖w - y‖ ^ 2 ≤ ‖w - p‖ ^ 2 :=
    sq_le_sq' (by linarith [norm_nonneg (w - y), norm_nonneg (w - p)]) hdist
  have hsub : w - y = (w - p) - (y - p) := by abel
  rw [hsub, norm_sub_sq_real] at hsq
  have hnorm_sq : ‖y - p‖ ^ 2 = 0 := by nlinarith [sq_nonneg ‖y - p‖]
  exact sub_eq_zero.1 (norm_eq_zero.1 (sq_eq_zero_iff.1 hnorm_sq))

/-- Uniqueness of the closest point in `otherWeightsHull W k` to `W k`. -/
theorem eq_projOtherWeights_of_mem_of_norm_eq {d K : ℕ} (hK : 2 ≤ K) (W : OB d K) (k : Fin K)
    {y : EuclideanSpace ℝ (Fin d)} (hy : y ∈ otherWeightsHull W k)
    (hnorm : ‖(W k : EuclideanSpace ℝ (Fin d)) - y‖ = oneVsRestDist W k) :
    y = projOtherWeights hK W k :=
  eq_projOtherWeights_of_mem_of_norm_le hK W k hy hnorm.le

/-- Unit-norm optimal feature `(w_k - projOtherWeights hK W k) / ‖w_k - projOtherWeights hK W k‖`
for class `k` when `w_k ∉ otherWeightsHull W k`. -/
noncomputable def optimalFeatureFor {d K : ℕ} (hK : 2 ≤ K) (W : OB d K) (k : Fin K)
    (hk : (W k : EuclideanSpace ℝ (Fin d)) ∉ otherWeightsHull W k) :
    sphere (0 : EuclideanSpace ℝ (Fin d)) 1 :=
  let u : EuclideanSpace ℝ (Fin d) :=
    (W k : EuclideanSpace ℝ (Fin d)) - projOtherWeights hK W k
  ⟨(‖u‖⁻¹) • u, by
    have hpos : 0 < ‖u‖ := by
      rw [norm_sub_projOtherWeights]
      exact (oneVsRestDist_pos_iff_notMem hK W k).2 hk
    rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hpos.le),
      inv_mul_cancel₀ hpos.ne']⟩

/-- Definitional unfolding of `(optimalFeatureFor hK W k hk : EuclideanSpace ℝ (Fin d))`. -/
@[simp, grind =]
theorem optimalFeatureFor_coe {d K : ℕ} (hK : 2 ≤ K) (W : OB d K) (k : Fin K)
    (hk : (W k : EuclideanSpace ℝ (Fin d)) ∉ otherWeightsHull W k) :
    (optimalFeatureFor hK W k hk : EuclideanSpace ℝ (Fin d)) =
      (‖(W k : EuclideanSpace ℝ (Fin d)) - projOtherWeights hK W k‖⁻¹) •
        ((W k : EuclideanSpace ℝ (Fin d)) - projOtherWeights hK W k) :=
  rfl

/-- Expression for `optimalFeatureFor` normalized by `(oneVsRestDist W k)⁻¹`. -/
theorem optimalFeatureFor_coe_eq_inv_dist {d K : ℕ} (hK : 2 ≤ K) (W : OB d K) (k : Fin K)
    (hk : (W k : EuclideanSpace ℝ (Fin d)) ∉ otherWeightsHull W k) :
    (optimalFeatureFor hK W k hk : EuclideanSpace ℝ (Fin d)) =
      (oneVsRestDist W k)⁻¹ •
        ((W k : EuclideanSpace ℝ (Fin d)) - projOtherWeights hK W k) := by
  rw [optimalFeatureFor_coe, norm_sub_projOtherWeights]

/-! ### 2. Closed-Ball Relaxation and Equivalence of Optimal Solutions -/

/-- Unconstrained per-sample HardMax objective `max_{k' ≠ k} ⟪w_{k'} - w_k, h⟫` for
`h : EuclideanSpace ℝ (Fin d)`. -/
noncomputable def sampleHardMaxBall {d K : ℕ} (W : OB d K)
    (h : EuclideanSpace ℝ (Fin d)) (k : Fin K) : ℝ :=
  sSup ((fun k' : Fin K ↦
    ⟪(W k' : EuclideanSpace ℝ (Fin d)) - (W k : EuclideanSpace ℝ (Fin d)), h⟫) ''
      ↑(Finset.univ.erase k))

/-- Definitional unfolding of `sampleHardMaxBall`. -/
theorem sampleHardMaxBall_def {d K : ℕ} (W : OB d K)
    (h : EuclideanSpace ℝ (Fin d)) (k : Fin K) :
    sampleHardMaxBall W h k =
      sSup ((fun k' : Fin K ↦
        ⟪(W k' : EuclideanSpace ℝ (Fin d)) - (W k : EuclideanSpace ℝ (Fin d)), h⟫) ''
          ↑(Finset.univ.erase k)) :=
  rfl

/-- On unit sphere elements `h : sphere 0 1`, `sampleHardMaxBall` agrees with `sampleHardMax`. -/
@[simp, grind =]
theorem sampleHardMaxBall_coe_sphere {d K : ℕ} (W : OB d K)
    (h : sphere (0 : EuclideanSpace ℝ (Fin d)) 1) (k : Fin K) :
    sampleHardMaxBall W (h : EuclideanSpace ℝ (Fin d)) k = sampleHardMax W h k :=
  rfl

/-- `Finset.sup'` representation of `sampleHardMaxBall W h k` for `2 ≤ K`. -/
theorem sampleHardMaxBall_eq_sup' {d K : ℕ} (hK : 2 ≤ K) (W : OB d K)
    (h : EuclideanSpace ℝ (Fin d)) (k : Fin K) :
    sampleHardMaxBall W h k =
      (Finset.univ.erase k).sup' (erase_fin_nonempty hK k)
        (fun k' ↦ ⟪(W k' : EuclideanSpace ℝ (Fin d)) - (W k : EuclideanSpace ℝ (Fin d)), h⟫) := by
  simpa only [sampleHardMaxBall_def, Finset.coe_image] using
    ((Finset.univ.erase k).sup'_eq_csSup_image (erase_fin_nonempty hK k)
      (fun k' ↦
        ⟪(W k' : EuclideanSpace ℝ (Fin d)) - (W k : EuclideanSpace ℝ (Fin d)), h⟫)).symm

/-- Characterization of `sampleHardMaxBall W h k ≤ c` for `2 ≤ K`. -/
theorem sampleHardMaxBall_le_iff {d K : ℕ} (hK : 2 ≤ K) (W : OB d K)
    (h : EuclideanSpace ℝ (Fin d)) (k : Fin K) {c : ℝ} :
    sampleHardMaxBall W h k ≤ c ↔
      ∀ k' : Fin K, k' ≠ k →
        ⟪(W k' : EuclideanSpace ℝ (Fin d)) - (W k : EuclideanSpace ℝ (Fin d)), h⟫ ≤ c := by
  rw [sampleHardMaxBall_eq_sup' hK]
  refine ⟨fun hsup k' hk' ↦ ?_, fun hk' ↦ ?_⟩
  · exact le_trans (Finset.le_sup' (f := fun j ↦
      ⟪(W j : EuclideanSpace ℝ (Fin d)) - (W k : EuclideanSpace ℝ (Fin d)), h⟫)
      (Finset.mem_erase.2 ⟨hk', Finset.mem_univ k'⟩)) hsup
  · exact Finset.sup'_le (erase_fin_nonempty hK k) _ fun k' hmem ↦
      hk' k' (Finset.mem_erase.1 hmem).1

private lemma inner_sub_le_sampleHardMaxBall_of_mem {d K : ℕ} (hK : 2 ≤ K) (W : OB d K)
    (k : Fin K) {y : EuclideanSpace ℝ (Fin d)} (hy : y ∈ otherWeightsHull W k)
    (h : EuclideanSpace ℝ (Fin d)) :
    ⟪y - (W k : EuclideanSpace ℝ (Fin d)), h⟫ ≤ sampleHardMaxBall W h k := by
  obtain ⟨v, hv_nonneg, hvk, hv_sum, rfl⟩ := (mem_otherWeightsHull_iff W k).1 hy
  have hsum_erase : ∑ j ∈ Finset.univ.erase k, v j = 1 := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k), hvk, zero_add] at hv_sum
    exact hv_sum
  have hvec_erase : ∑ j : Fin K, v j • (W j : EuclideanSpace ℝ (Fin d)) =
      ∑ j ∈ Finset.univ.erase k, v j • (W j : EuclideanSpace ℝ (Fin d)) := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k), hvk, zero_smul, zero_add]
  have hdiff :
      (∑ j : Fin K, v j • (W j : EuclideanSpace ℝ (Fin d))) - (W k : EuclideanSpace ℝ (Fin d)) =
        ∑ j ∈ Finset.univ.erase k,
          v j • ((W j : EuclideanSpace ℝ (Fin d)) - (W k : EuclideanSpace ℝ (Fin d))) := by
    have hwk_eq : (W k : EuclideanSpace ℝ (Fin d)) =
        ∑ j ∈ Finset.univ.erase k, v j • (W k : EuclideanSpace ℝ (Fin d)) := by
      rw [← Finset.sum_smul, hsum_erase, one_smul]
    rw [hvec_erase]
    conv_lhs =>
      rhs
      rw [hwk_eq]
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [smul_sub]
  rw [hdiff, sum_inner]
  calc ∑ j ∈ Finset.univ.erase k,
        ⟪v j • ((W j : EuclideanSpace ℝ (Fin d)) - (W k : EuclideanSpace ℝ (Fin d))), h⟫
      = ∑ j ∈ Finset.univ.erase k,
          v j * ⟪(W j : EuclideanSpace ℝ (Fin d)) - (W k : EuclideanSpace ℝ (Fin d)), h⟫ := by
        refine Finset.sum_congr rfl fun j _ ↦ real_inner_smul_left _ _ _
    _ ≤ ∑ j ∈ Finset.univ.erase k, v j * sampleHardMaxBall W h k := by
        refine Finset.sum_le_sum fun j hj ↦ ?_
        have hle : ⟪(W j : EuclideanSpace ℝ (Fin d)) - (W k : EuclideanSpace ℝ (Fin d)), h⟫ ≤
            sampleHardMaxBall W h k :=
          (sampleHardMaxBall_le_iff hK W h k).1 le_rfl j (Finset.mem_erase.1 hj).1
        exact mul_le_mul_of_nonneg_left hle (hv_nonneg j)
    _ = sampleHardMaxBall W h k := by rw [← Finset.sum_mul, hsum_erase, one_mul]

private lemma neg_sampleHardMaxBall_le_inner_proj {d K : ℕ} (hK : 2 ≤ K) (W : OB d K)
    (k : Fin K) (h : EuclideanSpace ℝ (Fin d)) :
    -sampleHardMaxBall W h k ≤
      ⟪(W k : EuclideanSpace ℝ (Fin d)) - projOtherWeights hK W k, h⟫ := by
  have hbound := inner_sub_le_sampleHardMaxBall_of_mem hK W k (projOtherWeights_mem hK W k) h
  have hsub : projOtherWeights hK W k - (W k : EuclideanSpace ℝ (Fin d)) =
      -((W k : EuclideanSpace ℝ (Fin d)) - projOtherWeights hK W k) := by abel
  rw [hsub, inner_neg_left] at hbound
  linarith

/-- Lower bound on `sampleHardMaxBall W h k` over the closed unit ball `‖h‖ ≤ 1`. -/
theorem neg_oneVsRestDist_le_sampleHardMaxBall_of_norm_le_one {d K : ℕ} (hK : 2 ≤ K)
    (W : OB d K) (k : Fin K) {h : EuclideanSpace ℝ (Fin d)} (hh : ‖h‖ ≤ 1) :
    -oneVsRestDist W k ≤ sampleHardMaxBall W h k := by
  have hneg := neg_sampleHardMaxBall_le_inner_proj hK W k h
  have hcs :
      ⟪(W k : EuclideanSpace ℝ (Fin d)) - projOtherWeights hK W k, h⟫ ≤
        oneVsRestDist W k := by
    calc ⟪(W k : EuclideanSpace ℝ (Fin d)) - projOtherWeights hK W k, h⟫
        ≤ ‖(W k : EuclideanSpace ℝ (Fin d)) - projOtherWeights hK W k‖ * ‖h‖ :=
          real_inner_le_norm _ _
      _ = oneVsRestDist W k * ‖h‖ := by rw [norm_sub_projOtherWeights]
      _ ≤ oneVsRestDist W k * 1 :=
          mul_le_mul_of_nonneg_left hh (oneVsRestDist_nonneg W k)
      _ = oneVsRestDist W k := mul_one _
  linarith

/-- Lower bound on `max_{k' ≠ k} ⟪w_{k'} - w_k, h⟫` for every `h` with `‖h‖ ≤ 1`. -/
theorem neg_oneVsRestDist_le_max_inner_of_norm_le_one {d K : ℕ} (hK : 2 ≤ K)
    (W : OB d K) (k : Fin K) {h : EuclideanSpace ℝ (Fin d)} (hh : ‖h‖ ≤ 1) :
    -oneVsRestDist W k ≤
      (Finset.univ.erase k).sup' (erase_fin_nonempty hK k)
        (fun k' ↦ ⟪(W k' : EuclideanSpace ℝ (Fin d)) - (W k : EuclideanSpace ℝ (Fin d)), h⟫) := by
  rw [← sampleHardMaxBall_eq_sup' hK]
  exact neg_oneVsRestDist_le_sampleHardMaxBall_of_norm_le_one hK W k hh

/-- Any vector in the closed unit ball achieving `sampleHardMaxBall W h k ≤ -oneVsRestDist W k`
coincides with `(optimalFeatureFor hK W k hk : EuclideanSpace ℝ (Fin d))`. -/
theorem eq_optimalFeatureFor_of_sampleHardMaxBall_le {d K : ℕ} (hK : 2 ≤ K) (W : OB d K)
    (k : Fin K) (hk : (W k : EuclideanSpace ℝ (Fin d)) ∉ otherWeightsHull W k)
    {h : EuclideanSpace ℝ (Fin d)} (hh : ‖h‖ ≤ 1)
    (hle : sampleHardMaxBall W h k ≤ -oneVsRestDist W k) :
    h = (optimalFeatureFor hK W k hk : EuclideanSpace ℝ (Fin d)) := by
  let u := (W k : EuclideanSpace ℝ (Fin d)) - projOtherWeights hK W k
  let r := oneVsRestDist W k
  have hr_pos : 0 < r := (oneVsRestDist_pos_iff_notMem hK W k).2 hk
  have hnorm_u : ‖u‖ = r := norm_sub_projOtherWeights hK W k
  have hneg : -sampleHardMaxBall W h k ≤ ⟪u, h⟫ :=
    neg_sampleHardMaxBall_le_inner_proj hK W k h
  have hr_le_inner : r ≤ ⟪u, h⟫ := by linarith
  have hinner_le_mul : ⟪u, h⟫ ≤ r * ‖h‖ := by
    simpa only [hnorm_u] using real_inner_le_norm u h
  have hmul_le_r : r * ‖h‖ ≤ r := by
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hh hr_pos.le
  have hnorm_h : ‖h‖ = 1 := by
    refine le_antisymm hh ?_
    have h1 : r * 1 ≤ r * ‖h‖ := by linarith
    exact le_of_mul_le_mul_left h1 hr_pos
  have hinner_eq : ⟪u, h⟫ = r := by linarith
  have hhstar_norm : ‖(optimalFeatureFor hK W k hk : EuclideanSpace ℝ (Fin d))‖ = 1 :=
    mem_sphere_zero_iff_norm.1 (optimalFeatureFor hK W k hk).2
  have hinner_star : ⟪h, (optimalFeatureFor hK W k hk : EuclideanSpace ℝ (Fin d))⟫ = 1 := by
    rw [real_inner_comm, optimalFeatureFor_coe_eq_inv_dist, real_inner_smul_left]
    change r⁻¹ * ⟪u, h⟫ = 1
    rw [hinner_eq, inv_mul_cancel₀ hr_pos.ne']
  have hdiff_sq : ‖h - (optimalFeatureFor hK W k hk : EuclideanSpace ℝ (Fin d))‖ ^ 2 = 0 := by
    rw [norm_sub_sq_real, hnorm_h, hhstar_norm, hinner_star]
    norm_num
  exact sub_eq_zero.1 (norm_eq_zero.1 (sq_eq_zero_iff.1 hdiff_sq))

/-- Any vector in the closed unit ball achieving `sampleHardMaxBall W h k ≤ -oneVsRestDist W k`
has Euclidean norm `1`. -/
theorem norm_eq_one_of_ball_hardMax_minimizer {d K : ℕ} (hK : 2 ≤ K) (W : OB d K) (k : Fin K)
    (hk : (W k : EuclideanSpace ℝ (Fin d)) ∉ otherWeightsHull W k)
    {h : EuclideanSpace ℝ (Fin d)} (hh : ‖h‖ ≤ 1)
    (hle : sampleHardMaxBall W h k ≤ -oneVsRestDist W k) :
    ‖h‖ = 1 := by
  rw [eq_optimalFeatureFor_of_sampleHardMaxBall_le hK W k hk hh hle]
  exact mem_sphere_zero_iff_norm.1 (optimalFeatureFor hK W k hk).2

/-! ### 3. Sphere Minimax Theorem and Uniqueness -/

/-- Lower bound on `sampleHardMax W h k` over the unit sphere `sphere 0 1`. -/
theorem neg_oneVsRestDist_le_sampleHardMax {d K : ℕ} (hK : 2 ≤ K) (W : OB d K) (k : Fin K)
    (h : sphere (0 : EuclideanSpace ℝ (Fin d)) 1) :
    -oneVsRestDist W k ≤ sampleHardMax W h k :=
  neg_oneVsRestDist_le_sampleHardMaxBall_of_norm_le_one hK W k
    (mem_sphere_zero_iff_norm.1 h.2).le

/-- The unit vector `optimalFeatureFor hK W k hk` achieves `sampleHardMax` value
`-oneVsRestDist W k`. -/
theorem sampleHardMax_optimalFeatureFor {d K : ℕ} (hK : 2 ≤ K) (W : OB d K) (k : Fin K)
    (hk : (W k : EuclideanSpace ℝ (Fin d)) ∉ otherWeightsHull W k) :
    sampleHardMax W (optimalFeatureFor hK W k hk) k = -oneVsRestDist W k := by
  refine le_antisymm ?_
    (neg_oneVsRestDist_le_sampleHardMax hK W k (optimalFeatureFor hK W k hk))
  rw [sampleHardMax_le_iff hK]
  intro k' hk'
  let r := oneVsRestDist W k
  have hr_pos : 0 < r := (oneVsRestDist_pos_iff_notMem hK W k).2 hk
  have hmem : (W k' : EuclideanSpace ℝ (Fin d)) ∈ otherWeightsHull W k :=
    subset_convexHull ℝ _ ⟨k', Finset.mem_erase.2 ⟨hk', Finset.mem_univ k'⟩, rfl⟩
  have hinner :
      ⟪(W k' : EuclideanSpace ℝ (Fin d)) - projOtherWeights hK W k,
        (W k : EuclideanSpace ℝ (Fin d)) - projOtherWeights hK W k⟫ ≤ 0 := by
    simpa only [real_inner_comm] using inner_sub_projOtherWeights_nonpos hK W k (W k') hmem
  have hsub : (W k' : EuclideanSpace ℝ (Fin d)) - (W k : EuclideanSpace ℝ (Fin d)) =
      ((W k' : EuclideanSpace ℝ (Fin d)) - projOtherWeights hK W k) -
        ((W k : EuclideanSpace ℝ (Fin d)) - projOtherWeights hK W k) := by abel
  rw [optimalFeatureFor_coe_eq_inv_dist, real_inner_smul_right, hsub, inner_sub_left,
    real_inner_self_eq_norm_sq, norm_sub_projOtherWeights]
  change r⁻¹ * (⟪(W k' : EuclideanSpace ℝ (Fin d)) - projOtherWeights hK W k,
      (W k : EuclideanSpace ℝ (Fin d)) - projOtherWeights hK W k⟫ - r ^ 2) ≤ -r
  calc r⁻¹ * (⟪(W k' : EuclideanSpace ℝ (Fin d)) - projOtherWeights hK W k,
          (W k : EuclideanSpace ℝ (Fin d)) - projOtherWeights hK W k⟫ - r ^ 2)
      ≤ r⁻¹ * (0 - r ^ 2) :=
        mul_le_mul_of_nonneg_left (sub_le_sub_right hinner _) (inv_nonneg.2 hr_pos.le)
    _ = -r := by
        rw [zero_sub, mul_neg, sq, ← mul_assoc, inv_mul_cancel₀ hr_pos.ne', one_mul]

/-- The infimum of `sampleHardMax W h k` over `h ∈ sphere 0 1` equals `-oneVsRestDist W k`. -/
theorem sInf_sampleHardMax_eq {d K : ℕ} (hK : 2 ≤ K) (W : OB d K) (k : Fin K)
    (hk : (W k : EuclideanSpace ℝ (Fin d)) ∉ otherWeightsHull W k) :
    sInf (Set.range (fun h : sphere (0 : EuclideanSpace ℝ (Fin d)) 1 ↦
      sampleHardMax W h k)) = -oneVsRestDist W k := by
  refine le_antisymm ?_ ?_
  · refine csInf_le ⟨-oneVsRestDist W k,
      Set.forall_mem_range.2 (neg_oneVsRestDist_le_sampleHardMax hK W k)⟩ ?_
    exact ⟨optimalFeatureFor hK W k hk, sampleHardMax_optimalFeatureFor hK W k hk⟩
  · exact le_csInf ⟨_, ⟨optimalFeatureFor hK W k hk, rfl⟩⟩
      (Set.forall_mem_range.2 (neg_oneVsRestDist_le_sampleHardMax hK W k))

/-- Uniqueness on the unit sphere: if `sampleHardMax W h k ≤ -oneVsRestDist W k`, then
`h = optimalFeatureFor hK W k hk`. -/
theorem eq_optimalFeatureFor_of_sampleHardMax_le {d K : ℕ} (hK : 2 ≤ K) (W : OB d K) (k : Fin K)
    (hk : (W k : EuclideanSpace ℝ (Fin d)) ∉ otherWeightsHull W k)
    {h : sphere (0 : EuclideanSpace ℝ (Fin d)) 1}
    (hle : sampleHardMax W h k ≤ -oneVsRestDist W k) :
    h = optimalFeatureFor hK W k hk :=
  Subtype.ext (eq_optimalFeatureFor_of_sampleHardMaxBall_le hK W k hk
    (mem_sphere_zero_iff_norm.1 h.2).le hle)

/-- Equality case on the unit sphere: if `sampleHardMax W h k = -oneVsRestDist W k`, then
`h = optimalFeatureFor hK W k hk`. -/
theorem eq_optimalFeatureFor_of_sampleHardMax_eq {d K : ℕ} (hK : 2 ≤ K) (W : OB d K) (k : Fin K)
    (hk : (W k : EuclideanSpace ℝ (Fin d)) ∉ otherWeightsHull W k)
    {h : sphere (0 : EuclideanSpace ℝ (Fin d)) 1}
    (heq : sampleHardMax W h k = -oneVsRestDist W k) :
    h = optimalFeatureFor hK W k hk :=
  eq_optimalFeatureFor_of_sampleHardMax_le hK W k hk heq.le

/-- Characterization of minimizers of `sampleHardMaxBall W · k` on `closedBall 0 1`. -/
theorem isMinOn_closedBall_sampleHardMaxBall_iff {d K : ℕ} (hK : 2 ≤ K) (W : OB d K)
    (k : Fin K) (hk : (W k : EuclideanSpace ℝ (Fin d)) ∉ otherWeightsHull W k)
    {h : EuclideanSpace ℝ (Fin d)} :
    IsMinOn (fun x ↦ sampleHardMaxBall W x k)
      (closedBall (0 : EuclideanSpace ℝ (Fin d)) 1) h ↔
      sampleHardMaxBall W h k ≤ -oneVsRestDist W k := by
  refine ⟨fun hmin ↦ ?_, fun hle x hx ↦ ?_⟩
  · have hmem : (optimalFeatureFor hK W k hk : EuclideanSpace ℝ (Fin d)) ∈
        closedBall (0 : EuclideanSpace ℝ (Fin d)) 1 :=
      mem_closedBall_zero_iff.2
        (mem_sphere_zero_iff_norm.1 (optimalFeatureFor hK W k hk).2).le
    have hval : sampleHardMaxBall W (optimalFeatureFor hK W k hk : EuclideanSpace ℝ (Fin d)) k =
        -oneVsRestDist W k :=
      sampleHardMax_optimalFeatureFor hK W k hk
    exact (hmin hmem).trans_eq hval
  · exact hle.trans (neg_oneVsRestDist_le_sampleHardMaxBall_of_norm_le_one hK W k
      (mem_closedBall_zero_iff.1 hx))

/-- Characterization of minimizers of `sampleHardMaxBall W · k` on `sphere 0 1`. -/
theorem isMinOn_sphere_sampleHardMaxBall_iff {d K : ℕ} (hK : 2 ≤ K) (W : OB d K)
    (k : Fin K) (hk : (W k : EuclideanSpace ℝ (Fin d)) ∉ otherWeightsHull W k)
    {h : EuclideanSpace ℝ (Fin d)} :
    IsMinOn (fun x ↦ sampleHardMaxBall W x k)
      (sphere (0 : EuclideanSpace ℝ (Fin d)) 1) h ↔
      sampleHardMaxBall W h k ≤ -oneVsRestDist W k := by
  refine ⟨fun hmin ↦ ?_, fun hle x hx ↦ ?_⟩
  · have hmem : (optimalFeatureFor hK W k hk : EuclideanSpace ℝ (Fin d)) ∈
        sphere (0 : EuclideanSpace ℝ (Fin d)) 1 :=
      (optimalFeatureFor hK W k hk).2
    have hval : sampleHardMaxBall W (optimalFeatureFor hK W k hk : EuclideanSpace ℝ (Fin d)) k =
        -oneVsRestDist W k :=
      sampleHardMax_optimalFeatureFor hK W k hk
    exact (hmin hmem).trans_eq hval
  · exact hle.trans (neg_oneVsRestDist_le_sampleHardMaxBall_of_norm_le_one hK W k
      (mem_sphere_zero_iff_norm.1 hx).le)

/-- Equivalence of the `argmin` sets of `sampleHardMaxBall W · k` on `closedBall 0 1` and
`sphere 0 1` when `w_k ∉ otherWeightsHull W k`. -/
theorem argmin_closedBall_hardMax_eq_sphere {d K : ℕ} (hK : 2 ≤ K) (W : OB d K) (k : Fin K)
    (hk : (W k : EuclideanSpace ℝ (Fin d)) ∉ otherWeightsHull W k) :
    {h : EuclideanSpace ℝ (Fin d) |
      h ∈ closedBall (0 : EuclideanSpace ℝ (Fin d)) 1 ∧
      IsMinOn (fun x ↦ sampleHardMaxBall W x k)
        (closedBall (0 : EuclideanSpace ℝ (Fin d)) 1) h} =
    {h : EuclideanSpace ℝ (Fin d) |
      h ∈ sphere (0 : EuclideanSpace ℝ (Fin d)) 1 ∧
      IsMinOn (fun x ↦ sampleHardMaxBall W x k)
        (sphere (0 : EuclideanSpace ℝ (Fin d)) 1) h} := by
  ext h
  simp only [Set.mem_ofPred_eq, isMinOn_closedBall_sampleHardMaxBall_iff hK W k hk,
    isMinOn_sphere_sampleHardMaxBall_iff hK W k hk]
  refine ⟨fun ⟨hh_ball, hle⟩ ↦ ?_, fun ⟨hh_sph, hle⟩ ↦ ⟨sphere_subset_closedBall hh_sph, hle⟩⟩
  refine ⟨mem_sphere_zero_iff_norm.2 ?_, hle⟩
  exact norm_eq_one_of_ball_hardMax_minimizer hK W k hk (mem_closedBall_zero_iff.1 hh_ball) hle

/-- The infimum of `sampleHardMaxBall W h k` over `h ∈ closedBall 0 1` equals
`-oneVsRestDist W k`. -/
theorem sInf_sampleHardMaxBall_eq {d K : ℕ} (hK : 2 ≤ K) (W : OB d K) (k : Fin K)
    (hk : (W k : EuclideanSpace ℝ (Fin d)) ∉ otherWeightsHull W k) :
    sInf ((fun h : EuclideanSpace ℝ (Fin d) ↦ sampleHardMaxBall W h k) ''
      closedBall (0 : EuclideanSpace ℝ (Fin d)) 1) = -oneVsRestDist W k := by
  refine le_antisymm ?_ ?_
  · refine csInf_le ⟨-oneVsRestDist W k, ?_⟩ ?_
    · rintro y ⟨h, hh, rfl⟩
      exact neg_oneVsRestDist_le_sampleHardMaxBall_of_norm_le_one hK W k
        (mem_closedBall_zero_iff.1 hh)
    · refine ⟨(optimalFeatureFor hK W k hk : EuclideanSpace ℝ (Fin d)),
        mem_closedBall_zero_iff.2
          (mem_sphere_zero_iff_norm.1 (optimalFeatureFor hK W k hk).2).le, ?_⟩
      exact sampleHardMax_optimalFeatureFor hK W k hk
  · refine le_csInf ?_ ?_
    · exact ⟨_, ⟨(optimalFeatureFor hK W k hk : EuclideanSpace ℝ (Fin d)),
        mem_closedBall_zero_iff.2
          (mem_sphere_zero_iff_norm.1 (optimalFeatureFor hK W k hk).2).le, rfl⟩⟩
    · rintro y ⟨h, hh, rfl⟩
      exact neg_oneVsRestDist_le_sampleHardMaxBall_of_norm_le_one hK W k
        (mem_closedBall_zero_iff.1 hh)

/-! ### 4. Lagrangian Strong Duality -/

/-- Dual simplex `{v : Fin K → ℝ | (∀ j, 0 ≤ v j) ∧ v k = 0 ∧ ∑ j, v j = 1}` supported on
indices `j ≠ k`. -/
def dualSimplex (K : ℕ) (k : Fin K) : Set (Fin K → ℝ) :=
  {v : Fin K → ℝ | (∀ j, 0 ≤ v j) ∧ v k = 0 ∧ ∑ j : Fin K, v j = 1}

/-- Definitional unfolding of `dualSimplex`. -/
theorem dualSimplex_def (K : ℕ) (k : Fin K) :
    dualSimplex K k = {v : Fin K → ℝ | (∀ j, 0 ≤ v j) ∧ v k = 0 ∧ ∑ j : Fin K, v j = 1} :=
  rfl

/-- Membership characterization for `dualSimplex K k`. -/
@[simp, grind =]
theorem mem_dualSimplex_iff {K : ℕ} {k : Fin K} {v : Fin K → ℝ} :
    v ∈ dualSimplex K k ↔ (∀ j, 0 ≤ v j) ∧ v k = 0 ∧ ∑ j : Fin K, v j = 1 :=
  Iff.rfl

/-- Nonemptiness of `dualSimplex K k` whenever `2 ≤ K`. -/
theorem nonempty_dualSimplex {K : ℕ} (hK : 2 ≤ K) (k : Fin K) :
    (dualSimplex K k).Nonempty := by
  classical
  obtain ⟨j₀, hj₀⟩ := erase_fin_nonempty hK k
  have hkj : k ≠ j₀ := (Finset.mem_erase.1 hj₀).1.symm
  refine ⟨fun j ↦ if j = j₀ then 1 else 0, fun j ↦ ?_, ?_, ?_⟩
  · dsimp only
    split_ifs <;> norm_num
  · simp [hkj]
  · simp

/-- Dual objective function `-‖w_k - ∑ j, v j • w_j‖`. -/
noncomputable def dualHardMaxObj {d K : ℕ} (W : OB d K) (k : Fin K) (v : Fin K → ℝ) : ℝ :=
  -‖(W k : EuclideanSpace ℝ (Fin d)) - ∑ j : Fin K, v j • (W j : EuclideanSpace ℝ (Fin d))‖

/-- Definitional unfolding of `dualHardMaxObj`. -/
theorem dualHardMaxObj_def {d K : ℕ} (W : OB d K) (k : Fin K) (v : Fin K → ℝ) :
    dualHardMaxObj W k v =
      -‖(W k : EuclideanSpace ℝ (Fin d)) - ∑ j : Fin K, v j • (W j : EuclideanSpace ℝ (Fin d))‖ :=
  rfl

/-- Weak dual upper bound: for every `v ∈ dualSimplex K k`,
`dualHardMaxObj W k v ≤ -oneVsRestDist W k`. -/
theorem dualHardMaxObj_le_neg_oneVsRestDist {d K : ℕ} (W : OB d K) (k : Fin K)
    {v : Fin K → ℝ} (hv : v ∈ dualSimplex K k) :
    dualHardMaxObj W k v ≤ -oneVsRestDist W k := by
  have hy : (∑ j : Fin K, v j • (W j : EuclideanSpace ℝ (Fin d))) ∈ otherWeightsHull W k :=
    (mem_otherWeightsHull_iff W k).2 ⟨v, hv.1, hv.2.1, hv.2.2, rfl⟩
  rw [dualHardMaxObj_def]
  exact neg_le_neg (oneVsRestDist_le_norm_sub hy)

/-- Weak duality between primal and dual objectives: for all `‖h‖ ≤ 1` and `v ∈ dualSimplex K k`,
`dualHardMaxObj W k v ≤ sampleHardMaxBall W h k`. -/
theorem dualHardMaxObj_le_sampleHardMaxBall {d K : ℕ} (hK : 2 ≤ K) (W : OB d K) (k : Fin K)
    {h : EuclideanSpace ℝ (Fin d)} (hh : ‖h‖ ≤ 1)
    {v : Fin K → ℝ} (hv : v ∈ dualSimplex K k) :
    dualHardMaxObj W k v ≤ sampleHardMaxBall W h k :=
  (dualHardMaxObj_le_neg_oneVsRestDist W k hv).trans
    (neg_oneVsRestDist_le_sampleHardMaxBall_of_norm_le_one hK W k hh)

private lemma exists_dualSimplex_eq_proj {d K : ℕ} (hK : 2 ≤ K) (W : OB d K) (k : Fin K) :
    ∃ v ∈ dualSimplex K k,
      projOtherWeights hK W k = ∑ j : Fin K, v j • (W j : EuclideanSpace ℝ (Fin d)) := by
  obtain ⟨v, hv1, hv2, hv3, hveq⟩ :=
    (mem_otherWeightsHull_iff W k).1 (projOtherWeights_mem hK W k)
  exact ⟨v, ⟨hv1, hv2, hv3⟩, hveq⟩

/-- Attainment of the dual supremum `-oneVsRestDist W k` on `dualSimplex K k`. -/
theorem exists_dual_eq_neg_oneVsRestDist {d K : ℕ} (hK : 2 ≤ K) (W : OB d K) (k : Fin K) :
    ∃ v ∈ dualSimplex K k, dualHardMaxObj W k v = -oneVsRestDist W k := by
  obtain ⟨v, hv, hveq⟩ := exists_dualSimplex_eq_proj hK W k
  refine ⟨v, hv, ?_⟩
  rw [dualHardMaxObj_def, ← hveq, norm_sub_projOtherWeights]

/-- The dual supremum over `dualSimplex K k` equals `-oneVsRestDist W k`. -/
theorem sSup_dualHardMaxObj_eq {d K : ℕ} (hK : 2 ≤ K) (W : OB d K) (k : Fin K) :
    sSup (dualHardMaxObj W k '' dualSimplex K k) = -oneVsRestDist W k := by
  refine le_antisymm ?_ ?_
  · obtain ⟨v₀, hv₀⟩ := nonempty_dualSimplex hK k
    refine csSup_le ⟨dualHardMaxObj W k v₀, v₀, hv₀, rfl⟩ ?_
    rintro y ⟨v, hv, rfl⟩
    exact dualHardMaxObj_le_neg_oneVsRestDist W k hv
  · refine le_csSup ⟨-oneVsRestDist W k, ?_⟩ ?_
    · rintro y ⟨v, hv, rfl⟩
      exact dualHardMaxObj_le_neg_oneVsRestDist W k hv
    · obtain ⟨v, hv, hveq⟩ := exists_dual_eq_neg_oneVsRestDist hK W k
      exact ⟨v, hv, hveq⟩

/-- Zero duality gap between the primal minimax problem over `‖h‖ ≤ 1` and the dual maximization
over `dualSimplex K k`. -/
theorem optimize_h_strong_duality {d K : ℕ} (hK : 2 ≤ K) (W : OB d K) (k : Fin K)
    (hk : (W k : EuclideanSpace ℝ (Fin d)) ∉ otherWeightsHull W k) :
    sInf ((fun h : EuclideanSpace ℝ (Fin d) ↦ sampleHardMaxBall W h k) ''
        closedBall (0 : EuclideanSpace ℝ (Fin d)) 1) =
      sSup (dualHardMaxObj W k '' dualSimplex K k) := by
  rw [sInf_sampleHardMaxBall_eq hK W k hk, sSup_dualHardMaxObj_eq hK W k]

/-- For every primal optimal vector `h*` in the closed unit ball, there exists a dual optimal
`v* ∈ dualSimplex K k` such that `h* = (w_k - ∑ j, v* j • w_j) / ‖w_k - ∑ j, v* j • w_j‖`. -/
theorem exists_dual_optimal_of_isMinOn {d K : ℕ} (hK : 2 ≤ K) (W : OB d K) (k : Fin K)
    (hk : (W k : EuclideanSpace ℝ (Fin d)) ∉ otherWeightsHull W k)
    {h : EuclideanSpace ℝ (Fin d)}
    (hh_mem : h ∈ closedBall (0 : EuclideanSpace ℝ (Fin d)) 1)
    (hh_min : IsMinOn (fun x ↦ sampleHardMaxBall W x k)
      (closedBall (0 : EuclideanSpace ℝ (Fin d)) 1) h) :
    ∃ v : Fin K → ℝ, v ∈ dualSimplex K k ∧
      IsMaxOn (dualHardMaxObj W k) (dualSimplex K k) v ∧
      h = (‖(W k : EuclideanSpace ℝ (Fin d)) -
        ∑ j : Fin K, v j • (W j : EuclideanSpace ℝ (Fin d))‖⁻¹) •
        ((W k : EuclideanSpace ℝ (Fin d)) -
          ∑ j : Fin K, v j • (W j : EuclideanSpace ℝ (Fin d))) := by
  have hle : sampleHardMaxBall W h k ≤ -oneVsRestDist W k :=
    (isMinOn_closedBall_sampleHardMaxBall_iff hK W k hk).1 hh_min
  have hh_eq := eq_optimalFeatureFor_of_sampleHardMaxBall_le hK W k hk
    (mem_closedBall_zero_iff.1 hh_mem) hle
  obtain ⟨v, hv, hveq⟩ := exists_dualSimplex_eq_proj hK W k
  refine ⟨v, hv, fun v' hv' ↦ ?_, ?_⟩
  · have hv_obj : dualHardMaxObj W k v = -oneVsRestDist W k := by
      rw [dualHardMaxObj_def, ← hveq, norm_sub_projOtherWeights]
    rw [hv_obj]
    exact dualHardMaxObj_le_neg_oneVsRestDist W k hv'
  · rw [hh_eq, optimalFeatureFor_coe, ← hveq]

/-- Explicit inequality form of primal-to-dual optimal recovery for the HardMax subproblem. -/
theorem exists_dual_optimal_of_primal_optimal {d K : ℕ} (hK : 2 ≤ K) (W : OB d K) (k : Fin K)
    (hk : (W k : EuclideanSpace ℝ (Fin d)) ∉ otherWeightsHull W k)
    {h : EuclideanSpace ℝ (Fin d)} (hh_norm : ‖h‖ ≤ 1)
    (hh_opt : ∀ h' : EuclideanSpace ℝ (Fin d), ‖h'‖ ≤ 1 →
      sampleHardMaxBall W h k ≤ sampleHardMaxBall W h' k) :
    ∃ v : Fin K → ℝ,
      (∀ j, 0 ≤ v j) ∧ v k = 0 ∧ (∑ j : Fin K, v j = 1) ∧
      (∀ v' : Fin K → ℝ, (∀ j, 0 ≤ v' j) → v' k = 0 → (∑ j : Fin K, v' j = 1) →
        dualHardMaxObj W k v' ≤ dualHardMaxObj W k v) ∧
      h = (‖(W k : EuclideanSpace ℝ (Fin d)) -
        ∑ j : Fin K, v j • (W j : EuclideanSpace ℝ (Fin d))‖⁻¹) •
        ((W k : EuclideanSpace ℝ (Fin d)) -
          ∑ j : Fin K, v j • (W j : EuclideanSpace ℝ (Fin d))) := by
  have hh_min : IsMinOn (fun x ↦ sampleHardMaxBall W x k)
      (closedBall (0 : EuclideanSpace ℝ (Fin d)) 1) h :=
    fun h' hh' ↦ hh_opt h' (mem_closedBall_zero_iff.1 hh')
  obtain ⟨v, hv, hv_max, hh_rec⟩ :=
    exists_dual_optimal_of_isMinOn hK W k hk (mem_closedBall_zero_iff.2 hh_norm) hh_min
  exact ⟨v, hv.1, hv.2.1, hv.2.2, fun v' hv1 hv2 hv3 ↦ hv_max ⟨hv1, hv2, hv3⟩, hh_rec⟩

/-- Converse dual-to-primal optimal recovery: any dual maximizer `v* ∈ dualSimplex K k` induces
the projection `projOtherWeights hK W k` and recovers `(optimalFeatureFor hK W k hk : ℝ^d)`. -/
theorem primal_optimal_of_dual_optimal {d K : ℕ} (hK : 2 ≤ K) (W : OB d K) (k : Fin K)
    (hk : (W k : EuclideanSpace ℝ (Fin d)) ∉ otherWeightsHull W k)
    {v : Fin K → ℝ} (hv : v ∈ dualSimplex K k)
    (hv_max : IsMaxOn (dualHardMaxObj W k) (dualSimplex K k) v) :
    (∑ j : Fin K, v j • (W j : EuclideanSpace ℝ (Fin d)) = projOtherWeights hK W k) ∧
      ((‖(W k : EuclideanSpace ℝ (Fin d)) -
        ∑ j : Fin K, v j • (W j : EuclideanSpace ℝ (Fin d))‖⁻¹) •
        ((W k : EuclideanSpace ℝ (Fin d)) -
          ∑ j : Fin K, v j • (W j : EuclideanSpace ℝ (Fin d))) =
        (optimalFeatureFor hK W k hk : EuclideanSpace ℝ (Fin d))) := by
  obtain ⟨v₀, hv₀, hv₀_eq⟩ := exists_dual_eq_neg_oneVsRestDist hK W k
  have hge : -oneVsRestDist W k ≤ dualHardMaxObj W k v := hv₀_eq ▸ hv_max hv₀
  rw [dualHardMaxObj_def] at hge
  have hnorm_le :
      ‖(W k : EuclideanSpace ℝ (Fin d)) -
        ∑ j : Fin K, v j • (W j : EuclideanSpace ℝ (Fin d))‖ ≤ oneVsRestDist W k := by
    linarith
  have hy_mem : (∑ j : Fin K, v j • (W j : EuclideanSpace ℝ (Fin d))) ∈ otherWeightsHull W k :=
    (mem_otherWeightsHull_iff W k).2 ⟨v, hv.1, hv.2.1, hv.2.2, rfl⟩
  have hproj : ∑ j : Fin K, v j • (W j : EuclideanSpace ℝ (Fin d)) = projOtherWeights hK W k :=
    eq_projOtherWeights_of_mem_of_norm_le hK W k hy_mem hnorm_le
  refine ⟨hproj, ?_⟩
  rw [hproj, optimalFeatureFor_coe]

/-- Complete Lagrangian duality summary for the fixed-classifier HardMax subproblem:
zero duality gap at `-oneVsRestDist W k` and primal-to-dual optimal recovery. -/
theorem optimize_h_duality {d K : ℕ} (hK : 2 ≤ K) (W : OB d K) (k : Fin K)
    (hk : (W k : EuclideanSpace ℝ (Fin d)) ∉ otherWeightsHull W k) :
    (sInf ((fun h : EuclideanSpace ℝ (Fin d) ↦ sampleHardMaxBall W h k) ''
        closedBall (0 : EuclideanSpace ℝ (Fin d)) 1) = -oneVsRestDist W k) ∧
    (sSup (dualHardMaxObj W k '' dualSimplex K k) = -oneVsRestDist W k) ∧
    (∀ h ∈ closedBall (0 : EuclideanSpace ℝ (Fin d)) 1,
      IsMinOn (fun x ↦ sampleHardMaxBall W x k)
        (closedBall (0 : EuclideanSpace ℝ (Fin d)) 1) h →
      ∃ v ∈ dualSimplex K k,
        IsMaxOn (dualHardMaxObj W k) (dualSimplex K k) v ∧
        h = (‖(W k : EuclideanSpace ℝ (Fin d)) -
          ∑ j : Fin K, v j • (W j : EuclideanSpace ℝ (Fin d))‖⁻¹) •
          ((W k : EuclideanSpace ℝ (Fin d)) -
            ∑ j : Fin K, v j • (W j : EuclideanSpace ℝ (Fin d)))) :=
  ⟨sInf_sampleHardMaxBall_eq hK W k hk, sSup_dualHardMaxObj_eq hK W k,
    fun _ hh hh_min ↦ exists_dual_optimal_of_isMinOn hK W k hk hh hh_min⟩

/-! ### 5. Non-Injective Classifier Lower Bound on `hardMaxLoss` -/

/-- If `W : OB d K` is not injective (`2 ≤ K`, `1 ≤ n`), then `0 ≤ hardMaxLoss W H` for every
feature configuration `H : FeatureOB d K n`. -/
theorem zero_le_hardMaxLoss_of_not_injective {d K n : ℕ} (hn : 1 ≤ n) (hK : 2 ≤ K)
    (W : OB d K) (H : FeatureOB d K n) (hinj : ¬ Function.Injective W) :
    0 ≤ hardMaxLoss W H := by
  simp only [Function.Injective, not_forall] at hinj
  obtain ⟨k₁, k₂, hweq, hne⟩ := hinj
  let i : Fin n := ⟨0, hn⟩
  have hle := (hardMaxLoss_le_iff hn hK W H).1 le_rfl k₁ i k₂ (Ne.symm hne)
  have hzero : ⟪(W k₂ : EuclideanSpace ℝ (Fin d)) - (W k₁ : EuclideanSpace ℝ (Fin d)),
      (H k₁ i : EuclideanSpace ℝ (Fin d))⟫ = 0 := by
    rw [hweq, sub_self, inner_zero_left]
  linarith

/-- Global lower bound `-rhoOneVsRest W ≤ hardMaxLoss W H` for all `W` and `H` (`1 ≤ n`, `2 ≤ K`).
-/
theorem neg_rhoOneVsRest_le_hardMaxLoss {d K n : ℕ} (hn : 1 ≤ n) (hK : 2 ≤ K)
    (W : OB d K) (H : FeatureOB d K n) :
    -rhoOneVsRest W ≤ hardMaxLoss W H := by
  have hle : -hardMaxLoss W H ≤ rhoOneVsRest W := by
    rw [le_rhoOneVsRest_iff hK]
    intro k
    let i : Fin n := ⟨0, hn⟩
    have h1 : -oneVsRestDist W k ≤ sampleHardMax W (H k i) k :=
      neg_oneVsRestDist_le_sampleHardMax hK W k (H k i)
    have h2 : sampleHardMax W (H k i) k ≤ hardMaxLoss W H :=
      sampleHardMax_le_hardMaxLoss hn hK W H k i
    linarith
  exact neg_le.1 hle

/-- Any injective classifier `W : OB d K` (`2 ≤ K`) has strictly positive `rhoOneVsRest W`. -/
theorem rhoOneVsRest_pos_of_injective {d K : ℕ} (hK : 2 ≤ K) (W : OB d K)
    (hinj : Function.Injective W) :
    0 < rhoOneVsRest W := by
  rw [rhoOneVsRest_eq_inf' hK]
  exact (Finset.lt_inf'_iff _).2 fun k _ ↦
    (oneVsRestDist_pos_iff_notMem hK W k).2 (notMem_otherWeightsHull_of_injective W hinj k)

end Papers.arxiv_2310_05351
