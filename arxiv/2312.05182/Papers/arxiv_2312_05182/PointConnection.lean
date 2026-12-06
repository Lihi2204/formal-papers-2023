module

/- Source paper attribution (adapted work):
   Adapted from: Lukas Schoug, "Scaling properties of a random Yule tree embedded in R^D",
   arXiv:2312.05182, https://arxiv.org/abs/2312.05182. Copyright (c) 2023 Lukas Schoug,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties
   (Section 5). Modifications: AI-generated Lean 4 formalization adapted from the preprint;
   no endorsement by the original author is implied.
-/

public import Papers.arxiv_2312_05182.Radius

import Mathlib.Topology.MetricSpace.HausdorffDistance
import Papers.arxiv_2312_05182.Asymptotics
import Papers.arxiv_2312_05182.RadiusGrowth

/-!
# Pointwise High-Intensity Connection Probability (Proposition 4.8)

This module formalizes the geometric norm-realization, Householder rotation, uniform ball-hitting,
and pointwise high-intensity connection probability estimates of Section 4.2.1 (lines 497–542) of
Lukas Schoug, *Scaling properties of a random Yule tree embedded in $\mathbb{R}^{\mathfrak{D}}$*
(`arXiv:2312.05182`).

## Main declarations

- `Papers.arxiv_2312_05182.exists_mem_yuleTreeSet_norm_eq`:
  intermediate-value existence of a point in $\mathcal{T}(t)$ of any prescribed Euclidean norm
  $r \in [0, \mathcal{R}(t))$.
- `Papers.arxiv_2312_05182.exists_lambda_prob_infDist_yuleTreeSet_le_sub`:
  Proposition 4.8, showing that if
  $\mathbb{P}(\mathcal{R}_\lambda(1) \ge d) \ge p > 0$ for all large $\lambda$, then for every
  $x \in B(0, d)$ and $r > 0$ with $\|x\| + r < d$, the connection probability
  $p_r^\lambda(1, x) = \mathbb{P}(\mathrm{dist}(\mathcal{T}_\lambda(1), x) \le r)$ satisfies
  $p_r^\lambda(1, x) \ge 1 - (1 + \alpha) e^{-(1 - a)\lambda \epsilon / 4}$ for all large
  $\lambda$.

## Source correspondence

- `random_tree_mprf_revised.tex` (`arXiv:2312.05182`):
  Section 4.2.1 (lines 497–542), Proposition 4.8.
-/

public section

noncomputable section

open Filter Function MeasureTheory Metric ProbabilityTheory Set TopologicalSpace
open scoped ENNReal InnerProductSpace NNReal Pointwise Topology

namespace Papers.arxiv_2312_05182

/-! ### 1. Intermediate-value norm realization, Householder reflection, and measurability -/

section GeometricHelpers

/-- Every radius $r \in [0, \mathcal{R}(t))$ is attained as the Euclidean norm of some point in
$\mathcal{T}(t)$. -/
theorem exists_mem_yuleTreeSet_norm_eq {D : ℕ} {t r : ℝ} (hr0 : 0 ≤ r)
    {ω : YuleSampleSpace D} (hr : r < yuleTreeRadius t ω) :
    ∃ w ∈ yuleTreeSet 0 t ω, ‖w‖ = r := by
  rcases eq_or_lt_of_le hr0 with rfl | hr_pos
  · exact ⟨0, mem_yuleTreeSet_self 0 t ω, norm_zero⟩
  have hne : (norm '' yuleTreeSet 0 t ω).Nonempty :=
    ⟨0, 0, mem_yuleTreeSet_self 0 t ω, norm_zero⟩
  have hbdd : BddAbove (norm '' yuleTreeSet 0 t ω) := by
    refine ⟨max t 0, ?_⟩; rintro _ ⟨y, hy, rfl⟩
    simpa using mem_closedBall.mp (yuleTreeSet_subset_closedBall 0 t ω hy)
  obtain ⟨_, ⟨z, hz, rfl⟩, hz_gt⟩ := (lt_csSup_iff hbdd hne).mp hr
  obtain ⟨γ, hγ⟩ := (isPathConnected_yuleTreeSet 0 t ω).joinedIn 0
    (mem_yuleTreeSet_self 0 t ω) z hz
  have hcont : Continuous (fun s : ℝ ↦ ‖γ.extend s‖) := continuous_norm.comp γ.continuous_extend
  have h0 : ‖γ.extend 0‖ ≤ r := by simp [γ.extend_zero, hr0]
  have h1 : r ≤ ‖γ.extend 1‖ := by simp [γ.extend_one, hz_gt.le]
  obtain ⟨s, hs, hs_eq⟩ :=
    intermediate_value_Icc zero_le_one hcont.continuousOn ⟨h0, h1⟩
  refine ⟨γ ⟨s, hs⟩, hγ ⟨s, hs⟩, ?_⟩
  have hext : γ.extend s = γ ⟨s, hs⟩ := Path.extend_apply γ hs
  rwa [← hext]

private def householderEquiv {D : ℕ} (a b : EuclideanSpace ℝ (Fin D)) (_hab_norm : ‖a‖ = ‖b‖) :
    EuclideanSpace ℝ (Fin D) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin D) :=
  if hab : a = b then
    LinearIsometryEquiv.refl ℝ (EuclideanSpace ℝ (Fin D))
  else
    let u := a - b
    have hu : u ≠ 0 := sub_ne_zero.mpr hab
    have hu_norm : ‖u‖ ≠ 0 := norm_ne_zero_iff.mpr hu
    let T : EuclideanSpace ℝ (Fin D) →ₗ[ℝ] EuclideanSpace ℝ (Fin D) :=
      { toFun := fun x ↦ x - ((2 * ⟪x, u⟫_ℝ) / ‖u‖ ^ 2) • u
        map_add' := fun x y ↦ by rw [inner_add_left]; ring_nf; module
        map_smul' := fun c x ↦ by
          simp only [RingHom.id_apply, real_inner_smul_left, smul_sub, smul_smul]
          congr 1; congr 1; ring }
    have hnorm : ∀ x, ‖T x‖ = ‖x‖ := fun x ↦ by
      have hsq : ‖T x‖ ^ 2 = ‖x‖ ^ 2 := by
        dsimp [T]
        rw [norm_sub_sq_real, norm_smul, Real.norm_eq_abs, real_inner_smul_right,
          mul_pow, sq_abs]
        field_simp [hu_norm]; ring
      exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq
    have hinv : Function.Involutive T := fun x ↦ by
      have hcoeff :
          (2 * ⟪x - ((2 * ⟪x, u⟫_ℝ) / ‖u‖ ^ 2) • u, u⟫_ℝ) / ‖u‖ ^ 2 =
            -((2 * ⟪x, u⟫_ℝ) / ‖u‖ ^ 2) := by
        rw [inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq]
        field_simp [hu_norm]; ring
      dsimp [T]; rw [hcoeff]; module
    { LinearEquiv.ofBijective T ⟨hinv.injective, hinv.surjective⟩ with norm_map' := hnorm }

private lemma householderEquiv_apply_left {D : ℕ} {a b : EuclideanSpace ℝ (Fin D)}
    (hab_norm : ‖a‖ = ‖b‖) : householderEquiv a b hab_norm a = b := by
  unfold householderEquiv; split_ifs with hab
  · exact hab
  · change a - ((2 * ⟪a, a - b⟫_ℝ) / ‖a - b‖ ^ 2) • (a - b) = b
    have hu_norm : ‖a - b‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hab)
    have hsq_u : ‖a - b‖ ^ 2 = 2 * (‖a‖ ^ 2 - ⟪a, b⟫_ℝ) := by
      rw [norm_sub_sq_real, ← hab_norm]; ring
    have hinner : ⟪a, a - b⟫_ℝ = ‖a‖ ^ 2 - ⟪a, b⟫_ℝ := by
      rw [inner_sub_right, real_inner_self_eq_norm_sq]
    have hcoeff : (2 * ⟪a, a - b⟫_ℝ) / ‖a - b‖ ^ 2 = 1 := by
      rw [hinner, ← hsq_u, div_self (pow_ne_zero 2 hu_norm)]
    rw [hcoeff, one_smul]; abel

private def compactInfDist {D : ℕ} (y : EuclideanSpace ℝ (Fin D))
    (K : NonemptyCompacts (EuclideanSpace ℝ (Fin D))) : ℝ :=
  Metric.infDist y (K : Set (EuclideanSpace ℝ (Fin D)))

private lemma lipschitzWith_compactInfDist {D : ℕ} (y : EuclideanSpace ℝ (Fin D)) :
    LipschitzWith 1 (compactInfDist y) := by
  rw [lipschitzWith_iff_dist_le_mul]; intro K₁ K₂
  rw [NNReal.coe_one, one_mul, Real.dist_eq, abs_sub_le_iff]
  suffices h : ∀ A B : NonemptyCompacts (EuclideanSpace ℝ (Fin D)),
      compactInfDist y A ≤ compactInfDist y B + dist A B from
    ⟨by linarith [h K₁ K₂], by rw [dist_comm] at *; linarith [h K₂ K₁]⟩
  intro A B
  have hfin : hausdorffEDist (B : Set (EuclideanSpace ℝ (Fin D))) (A : Set _) ≠ ⊤ :=
    Metric.hausdorffEDist_ne_top_of_nonempty_of_bounded B.nonempty A.nonempty
      B.isCompact.isBounded A.isCompact.isBounded
  obtain ⟨zB, hzB, hdistB⟩ := B.isCompact.exists_infDist_eq_dist B.nonempty y
  obtain ⟨zA, hzA, hdistA⟩ := A.isCompact.exists_infDist_eq_dist A.nonempty zB
  have hBA : dist zB zA ≤ dist A B := by
    rw [← hdistA, dist_comm A B, TopologicalSpace.NonemptyCompacts.dist_eq]
    exact infDist_le_hausdorffDist_of_mem hzB hfin
  have htri : Metric.infDist y (A : Set (EuclideanSpace ℝ (Fin D))) ≤ dist y zB + dist zB zA :=
    (Metric.infDist_le_dist_of_mem hzA).trans (dist_triangle y zB zA)
  dsimp [compactInfDist]; linarith

private lemma continuous_compactInfDist {D : ℕ} (y : EuclideanSpace ℝ (Fin D)) :
    Continuous (compactInfDist y) :=
  (lipschitzWith_compactInfDist y).continuous

@[fun_prop] lemma measurable_infDist_yuleTreeSet_origin (D : ℕ)
    (y : EuclideanSpace ℝ (Fin D)) (t : ℝ) :
    Measurable (fun ω : YuleSampleSpace D ↦ Metric.infDist y (yuleTreeSet 0 t ω)) := by
  have heq : (fun ω : YuleSampleSpace D ↦ Metric.infDist y (yuleTreeSet 0 t ω)) =
      compactInfDist y ∘ yuleTreeCompact 0 t := by
    ext ω
    change Metric.infDist y (yuleTreeSet 0 t ω) =
      Metric.infDist y ((yuleTreeCompact 0 t ω : NonemptyCompacts _) : Set _)
    rw [coe_yuleTreeCompact]
    exact (Metric.infDist_closure).symm
  rw [heq]; exact (continuous_compactInfDist y).measurable.comp (measurable_yuleTreeCompact 0 t)

private lemma infDist_vadd_eq_sub {E : Type*} [SeminormedAddCommGroup E] (z x : E) (S : Set E) :
    Metric.infDist x (z +ᵥ S) = Metric.infDist (x - z) S := by
  change (Metric.infEDist x (z +ᵥ S)).toReal = (Metric.infEDist (x - z) S).toReal
  congr 1; simp only [Metric.infEDist]; apply le_antisymm
  · refine le_iInf fun s ↦ le_iInf fun hs ↦
      iInf_le_of_le (z +ᵥ s) (iInf_le_of_le ⟨s, hs, rfl⟩ ?_)
    rw [eDist_eq_eNorm_sub, eDist_eq_eNorm_sub, vadd_eq_add]; abel_nf; exact le_rfl
  · refine le_iInf fun y ↦ le_iInf fun ⟨s, hs, hy⟩ ↦ iInf_le_of_le s (iInf_le_of_le hs ?_)
    dsimp at hy; rw [← hy, eDist_eq_eNorm_sub, eDist_eq_eNorm_sub]; abel_nf; exact le_rfl

private lemma le_one_of_prob_radius_ge {D : ℕ} {d p lam₀ : ℝ}
    (hp : 0 < p) (hprob : ∀ lam ≥ lam₀, p ≤ (yuleMeasure D lam).real {ω | d ≤ yuleTreeRadius 1 ω}) :
    d ≤ 1 := by
  have hpos : 0 < (yuleMeasure D lam₀).real {ω | d ≤ yuleTreeRadius 1 ω} :=
    hp.trans_le (hprob lam₀ le_rfl)
  have hne : {ω : YuleSampleSpace D | d ≤ yuleTreeRadius 1 ω}.Nonempty := by
    by_contra hempty; rw [Set.not_nonempty_iff_eq_empty] at hempty; simp [hempty] at hpos
  obtain ⟨ω₀, hω₀⟩ := hne
  exact hω₀.trans ((yuleTreeRadius_le_max 1 ω₀).trans_eq (max_eq_left zero_le_one))

private lemma continuous_infDist_prod_nonemptyCompacts (D : ℕ) :
    Continuous (fun q : EuclideanSpace ℝ (Fin D) ×
      NonemptyCompacts (EuclideanSpace ℝ (Fin D)) ↦
      Metric.infDist q.1 (q.2 : Set (EuclideanSpace ℝ (Fin D)))) := by
  have hlip : LipschitzWith 2 (fun q : EuclideanSpace ℝ (Fin D) ×
      NonemptyCompacts (EuclideanSpace ℝ (Fin D)) ↦
      Metric.infDist q.1 (q.2 : Set (EuclideanSpace ℝ (Fin D)))) := by
    rw [lipschitzWith_iff_dist_le_mul]; intro q₁ q₂
    rw [NNReal.coe_ofNat, Real.dist_eq, abs_sub_le_iff]
    suffices h : ∀ u v : EuclideanSpace ℝ (Fin D) ×
        NonemptyCompacts (EuclideanSpace ℝ (Fin D)),
        Metric.infDist u.1 (u.2 : Set _) ≤ Metric.infDist v.1 (v.2 : Set _) + 2 * dist u v from
      ⟨by linarith [h q₁ q₂], by rw [dist_comm] at *; linarith [h q₂ q₁]⟩
    intro u v
    have h1 : Metric.infDist u.1 (u.2 : Set _) ≤
        Metric.infDist v.1 (u.2 : Set _) + dist u.1 v.1 :=
      Metric.infDist_le_infDist_add_dist
    have h2 : Metric.infDist v.1 (u.2 : Set _) ≤
        Metric.infDist v.1 (v.2 : Set _) + dist u.2 v.2 := by
      have hlip := (lipschitzWith_compactInfDist v.1).dist_le_mul u.2 v.2
      rw [NNReal.coe_one, one_mul, Real.dist_eq, abs_sub_le_iff] at hlip
      dsimp [compactInfDist] at hlip
      linarith [hlip.1]
    have hdu : dist u.1 v.1 ≤ dist u v := le_max_left _ _
    have hdv : dist u.2 v.2 ≤ dist u v := le_max_right _ _
    linarith
  exact hlip.continuous

end GeometricHelpers

/-! ### 2. Uniform ball hitting probability and Proposition 4.8 -/

section ConnectionProbabilityInfinity

private lemma exists_uniform_ball_hit_prob (D : ℕ) [NeZero D] {d p lam₀ ε r : ℝ}
    (hd : 0 < d) (hp : 0 < p) (hlam₀ : 0 < lam₀)
    (hprob : ∀ lam ≥ lam₀, p ≤ (yuleMeasure D lam).real {ω | d ≤ yuleTreeRadius 1 ω})
    (hε0 : 0 < ε) (hε2 : ε ≤ 2) (hr : 0 < r) :
    ∃ c₀ > 0, ∃ lamDag > 0,
      ∀ y ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin D)) (d - 5 * ε / 8),
        ∀ lam ≥ lamDag,
          c₀ ≤ (yuleMeasure D lam).real
            {ω | Metric.infDist y (yuleTreeSet 0 (1 - ε / 4) ω) ≤ r} := by
  classical
  have hd1 : d ≤ 1 := le_one_of_prob_radius_ge hp hprob
  have ht₂_pos : 0 < 1 - ε / 4 := by linarith
  have hrad_lt1 : d - ε / 2 < 1 := by linarith
  obtain ⟨F, hF_cov⟩ := (isCompact_sphere (0 : EuclideanSpace ℝ (Fin D)) 1).elim_nhds_subcover
    (fun v ↦ Metric.ball v r) (fun _ _ ↦ Metric.ball_mem_nhds _ hr)
  obtain ⟨lamStar, hlamStar_pos, hlamStar⟩ := exists_lambda_prob_yuleTreeRadius_le_sub D
    ⟨hd.le, hd1⟩ hp hlam₀ hprob zero_lt_one
    ⟨(by norm_num : (0 : ℝ) < 1 / 2), (by norm_num : (1 / 2 : ℝ) < 1)⟩
    (by positivity : 0 < ε / 4)
  let N_cov : ℕ := max 1 F.card
  let c₀ : ℝ := 1 / (2 * (N_cov : ℝ))
  have hc₀_pos : 0 < c₀ := by dsimp [c₀, N_cov]; positivity
  let lamDag : ℝ := max (lamStar / (1 - ε / 4)) (Real.log 4 / (ε / 32))
  have hlamDag_pos : 0 < lamDag := by dsimp [lamDag]; positivity
  refine ⟨c₀, hc₀_pos, lamDag, hlamDag_pos, fun y hy lam hlam ↦ ?_⟩
  have hlam_pos : 0 < lam := lt_of_lt_of_le hlamDag_pos hlam
  have hy_norm : ‖y‖ ≤ d - 5 * ε / 8 := by simpa using mem_closedBall.mp hy
  have hy_lt : ‖y‖ < d - ε / 2 := by linarith
  by_cases hyr : ‖y‖ ≤ r
  · have huniv : {ω : YuleSampleSpace D | Metric.infDist y (yuleTreeSet 0 (1 - ε / 4) ω) ≤ r} =
        Set.univ := by
      ext ω; simp only [Set.mem_ofPred_eq, mem_univ, iff_true]
      exact (Metric.infDist_le_dist_of_mem (mem_yuleTreeSet_self 0 (1 - ε / 4) ω)).trans
        (by simpa [dist_zero_right] using hyr)
    rw [huniv, probReal_univ]; dsimp [c₀, N_cov]
    have h1 : (1 : ℝ) ≤ (max 1 F.card : ℕ) := by exact_mod_cast le_max_left 1 F.card
    rw [div_le_one (by positivity)]; linarith
  push Not at hyr
  let s := ‖y‖
  have hs_pos : 0 < s := hr.trans hyr
  have hs_lt1 : s < 1 := hy_lt.trans hrad_lt1
  let g_v (v : EuclideanSpace ℝ (Fin D)) :
      EuclideanSpace ℝ (Fin D) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin D) :=
    if hv : v ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin D)) 1 then
      householderEquiv (s • v) y (by
        rw [norm_smul, Real.norm_of_nonneg hs_pos.le, norm_eq_of_mem_sphere ⟨v, hv⟩, mul_one])
    else
      LinearIsometryEquiv.refl ℝ (EuclideanSpace ℝ (Fin D))
  have hsub_union : {ω : YuleSampleSpace D | d - ε / 2 ≤ yuleTreeRadius (1 - ε / 4) ω} ⊆
      ⋃ v ∈ F, (mapYuleIsometry (g_v v)) ⁻¹'
        {ω | Metric.infDist y (yuleTreeSet 0 (1 - ε / 4) ω) ≤ r} := by
    intro ω hrad
    obtain ⟨w, hw_mem, hw_norm⟩ := exists_mem_yuleTreeSet_norm_eq hs_pos.le (hy_lt.trans_le hrad)
    let wHat : Metric.sphere (0 : EuclideanSpace ℝ (Fin D)) 1 :=
      ⟨s⁻¹ • w, by
        rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hs_pos.le),
          hw_norm, inv_mul_cancel₀ hs_pos.ne']⟩
    obtain ⟨v, hvF, hvw⟩ := mem_iUnion₂.mp (hF_cov.2 wHat.2)
    have hv_sph : v ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin D)) 1 := hF_cov.1 v hvF
    refine mem_iUnion₂.mpr ⟨v, hvF, ?_⟩
    simp only [mem_preimage, Set.mem_ofPred_eq]
    have hg0 : (g_v v) 0 = 0 := map_zero (g_v v)
    have hgw_mem : g_v v w ∈ yuleTreeSet 0 (1 - ε / 4) (mapYuleIsometry (g_v v) ω) := by
      rw [← hg0, yuleTreeSet_mapYuleIsometry]
      exact ⟨w, hw_mem, rfl⟩
    refine (Metric.infDist_le_dist_of_mem hgw_mem).trans ?_
    have hgy : g_v v (s • v) = y := by
      simp only [g_v, hv_sph, ↓reduceDIte]; exact householderEquiv_apply_left _
    have hdist_eq : dist y (g_v v w) = s * dist wHat.1 v := by
      rw [← hgy, dist_comm, dist_eq_norm, dist_eq_norm, ← map_sub, (g_v v).norm_map]
      have hw_eq : w = s • wHat.1 := by
        dsimp [wHat]; rw [smul_smul, mul_inv_cancel₀ hs_pos.ne', one_smul]
      rw [hw_eq, ← smul_sub, norm_smul, Real.norm_of_nonneg hs_pos.le]
    rw [hdist_eq]
    have hvw_lt : dist wHat.1 v < r := by simpa [Metric.mem_ball] using hvw
    nlinarith [hs_lt1.le]
  have hmeasure_union :
      (yuleMeasure D lam).real {ω | d - ε / 2 ≤ yuleTreeRadius (1 - ε / 4) ω} ≤
        (F.card : ℝ) *
          (yuleMeasure D lam).real {ω | Metric.infDist y (yuleTreeSet 0 (1 - ε / 4) ω) ≤ r} := by
    have hmeas_hit : MeasurableSet
        {ω : YuleSampleSpace D | Metric.infDist y (yuleTreeSet 0 (1 - ε / 4) ω) ≤ r} :=
      measurableSet_le (measurable_infDist_yuleTreeSet_origin D y (1 - ε / 4)) measurable_const
    calc (yuleMeasure D lam).real {ω | d - ε / 2 ≤ yuleTreeRadius (1 - ε / 4) ω}
        ≤ (yuleMeasure D lam).real (⋃ v ∈ F, (mapYuleIsometry (g_v v)) ⁻¹'
            {ω | Metric.infDist y (yuleTreeSet 0 (1 - ε / 4) ω) ≤ r}) :=
          measureReal_mono hsub_union (measure_ne_top _ _)
      _ ≤ ∑ v ∈ F, (yuleMeasure D lam).real ((mapYuleIsometry (g_v v)) ⁻¹'
            {ω | Metric.infDist y (yuleTreeSet 0 (1 - ε / 4) ω) ≤ r}) :=
          measureReal_biUnion_finset_le F _
      _ = ∑ _v ∈ F,
            (yuleMeasure D lam).real {ω | Metric.infDist y (yuleTreeSet 0 (1 - ε / 4) ω) ≤ r} := by
          refine Finset.sum_congr rfl fun v _ ↦ ?_
          rw [← map_measureReal_apply (measurable_mapYuleIsometry (g_v v)) hmeas_hit,
            (measurePreserving_mapYuleIsometry D lam (g_v v)).map_eq]
      _ = (F.card : ℝ) *
            (yuleMeasure D lam).real {ω | Metric.infDist y (yuleTreeSet 0 (1 - ε / 4) ω) ≤ r} := by
          rw [Finset.sum_const, nsmul_eq_mul]
  have hhalf_le : (1 / 2 : ℝ) ≤
      (yuleMeasure D lam).real {ω | d - ε / 2 ≤ yuleTreeRadius (1 - ε / 4) ω} := by
    have hmap := yuleMeasure_map_yuleTreeRadius_div D hlam_pos.le ht₂_pos (1 - ε / 4)
    rw [div_self ht₂_pos.ne'] at hmap
    let r_scaled := (d - ε / 2) / (1 - ε / 4)
    have hev := congrArg (fun ν : Measure ℝ ↦ ν.real (Ici r_scaled)) hmap
    rw [map_measureReal_apply ((measurable_yuleTreeRadius D (1 - ε / 4)).div_const (1 - ε / 4))
        measurableSet_Ici,
      map_measureReal_apply (measurable_yuleTreeRadius D 1) measurableSet_Ici] at hev
    have hpre : (fun ω : YuleSampleSpace D ↦ yuleTreeRadius (1 - ε / 4) ω / (1 - ε / 4)) ⁻¹'
        Ici r_scaled =
        {ω | d - ε / 2 ≤ yuleTreeRadius (1 - ε / 4) ω} := by
      ext ω; dsimp [r_scaled]; simp [div_le_div_iff_of_pos_right ht₂_pos]
    rw [hpre] at hev
    have hlam_t₂ : lamStar ≤ lam * (1 - ε / 4) := by
      have h1 := (div_le_iff₀ ht₂_pos).mp ((le_max_left _ _).trans hlam)
      linarith [mul_comm lam (1 - ε / 4)]
    have hupper := hlamStar (lam * (1 - ε / 4)) hlam_t₂
    have h2_eq : (1 + 1 : ℝ) = 2 := by norm_num
    rw [h2_eq] at hupper
    have hlog : Real.log 4 ≤ (ε / 16) * (lam * (1 - ε / 4)) := by
      have h1 : Real.log 4 ≤ lam * (ε / 32) := by
        have h1' := (div_le_iff₀ (by positivity : 0 < ε / 32)).mp ((le_max_right _ _).trans hlam)
        linarith [mul_comm lam (ε / 32)]
      have h2 : (1 / 2 : ℝ) ≤ 1 - ε / 4 := by linarith
      calc Real.log 4 ≤ lam * (ε / 32) := h1
        _ = (ε / 16) * (lam * (1 / 2)) := by ring
        _ ≤ (ε / 16) * (lam * (1 - ε / 4)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h2 hlam_pos.le) (by positivity)
    have hexp_le : 2 * Real.exp (-(ε / 4) * (1 / 2) * (lam * (1 - ε / 4)) / 2) ≤ 1 / 2 := by
      have h1 : Real.exp (-(ε / 4) * (1 / 2) * (lam * (1 - ε / 4)) / 2) ≤ 1 / 4 := by
        rw [show -(ε / 4) * (1 / 2) * (lam * (1 - ε / 4)) / 2 =
            -((ε / 16) * (lam * (1 - ε / 4))) by ring,
          Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by norm_num),
          show (1 / 4 : ℝ)⁻¹ = 4 by norm_num]
        calc (4 : ℝ) = Real.exp (Real.log 4) := (Real.exp_log (by norm_num)).symm
          _ ≤ Real.exp ((ε / 16) * (lam * (1 - ε / 4))) := Real.exp_le_exp.mpr hlog
      linarith
    have huniv1 : (yuleMeasure D (lam * (1 - ε / 4))).real
        ({ω | yuleTreeRadius 1 ω ≤ d - ε / 4} ∪ {ω | d - ε / 4 ≤ yuleTreeRadius 1 ω}) = 1 := by
      have heq : {ω : YuleSampleSpace D | yuleTreeRadius 1 ω ≤ d - ε / 4} ∪
          {ω | d - ε / 4 ≤ yuleTreeRadius 1 ω} = Set.univ := by
        ext ω; simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_univ, iff_true]
        exact le_total _ _
      rw [heq, probReal_univ]
    have hu1 := measureReal_union_le (μ := yuleMeasure D (lam * (1 - ε / 4)))
      {ω | yuleTreeRadius 1 ω ≤ d - ε / 4} {ω | d - ε / 4 ≤ yuleTreeRadius 1 ω}
    have hge_1 : (1 / 2 : ℝ) ≤ (yuleMeasure D (lam * (1 - ε / 4))).real
        {ω | d - ε / 4 ≤ yuleTreeRadius 1 ω} := by
      have hle_1 : (yuleMeasure D (lam * (1 - ε / 4))).real
          {ω | yuleTreeRadius 1 ω ≤ d - ε / 4} ≤ 1 / 2 := hupper.trans hexp_le
      linarith
    have hsub_1 : {ω : YuleSampleSpace D | d - ε / 4 ≤ yuleTreeRadius 1 ω} ⊆
        {ω | r_scaled ≤ yuleTreeRadius 1 ω} := fun ω h ↦ by
      have h1 : d - ε / 4 ≤ yuleTreeRadius 1 ω := h
      change r_scaled ≤ yuleTreeRadius 1 ω
      dsimp [r_scaled]; rw [div_le_iff₀ ht₂_pos]; nlinarith [hd1, hε0]
    exact hge_1.trans ((measureReal_mono hsub_1 (measure_ne_top _ _)).trans hev.symm.le)
  have hF_le : (F.card : ℝ) ≤ (N_cov : ℝ) := by
    exact_mod_cast le_max_right 1 F.card
  have hbound : (1 / 2 : ℝ) ≤ (N_cov : ℝ) *
      (yuleMeasure D lam).real {ω | Metric.infDist y (yuleTreeSet 0 (1 - ε / 4) ω) ≤ r} :=
    hhalf_le.trans (hmeasure_union.trans (mul_le_mul_of_nonneg_right hF_le measureReal_nonneg))
  dsimp [c₀]
  rw [div_le_iff₀ (by positivity)]
  linarith

private lemma exists_root_split_uniform_hit_prob (D : ℕ) [NeZero D] {d p lam₀ ε r : ℝ}
    (hd : 0 < d) (hp : 0 < p) (hlam₀ : 0 < lam₀)
    (hprob : ∀ lam ≥ lam₀, p ≤ (yuleMeasure D lam).real {ω | d ≤ yuleTreeRadius 1 ω})
    {x : EuclideanSpace ℝ (Fin D)} (hε0 : 0 < ε) (hεx : ε ≤ d - ‖x‖) (hε1 : ε ≤ 1)
    (hr : 0 < r) :
    ∃ c₁ > 0, ∃ lamDag' > 0,
      ∀ (s : ℝ) (b : EuclideanSpace ℝ (Fin D)),
        0 ≤ s → ‖b‖ + s ≤ ε / 4 → ∀ lam ≥ lamDag',
          c₁ ≤ (yuleMeasure D lam).real
            {ω'' | Metric.infDist (x - (b + s • ((ω'' []).2 : EuclideanSpace ℝ (Fin D))))
              (yuleTreeSet 0 (1 - ε / 4) ω'') ≤ r} := by
  let ε' := 17 * ε / 16
  have hε'_pos : 0 < ε' := by dsimp [ε']; positivity
  have hε'_2 : ε' ≤ 2 := by dsimp [ε']; linarith
  obtain ⟨c₀, hc₀_pos, lamDag, hlamDag_pos, hhit⟩ :=
    exists_uniform_ball_hit_prob D hd hp hlam₀ hprob hε'_pos hε'_2 hr
  refine ⟨c₀ / 2, half_pos hc₀_pos, max lamDag (Real.log 2 / (ε / 64)), by positivity,
    fun s b hs hbs lam hlam ↦ ?_⟩
  have hlam_pos : 0 < lam := lt_of_lt_of_le (by positivity) hlam
  let P := yuleMeasure D lam
  have _ : IsProbabilityMeasure P := inferInstance
  let Root := ℝ≥0∞ × Metric.sphere (0 : EuclideanSpace ℝ (Fin D)) 1
  let Φ : YuleSampleSpace D → Root × YuleSampleSpace D :=
    fun ω'' ↦ (ω'' [], yuleShift [false] ω'')
  have hΦ_meas : Measurable Φ :=
    (measurable_pi_apply []).prodMk (measurable_yuleShift [false])
  have hΦ_law : P.map Φ = ((expWaitingMeasure lam).prod
      (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin D)))).prod P := by
    have hpf2 : ∀ u ∈ ({[false]} : Set (List Bool)), ∀ v ∈ ({[false]} : Set (List Bool)),
        u <+: v → u = v := fun u hu v hv _ ↦ by
      rw [mem_singleton_iff.mp hu, mem_singleton_iff.mp hv]
    let S2 : Set (List Bool) := {w : List Bool | ∀ u ∈ ({[false]} : Set (List Bool)), ¬ u <+: w}
    have hdom2 : Measure.map (fun ω : YuleSampleSpace D ↦
        (S2.domRestrict ω, fun u : ({[false]} : Set (List Bool)) ↦ yuleShift u.1 ω)) P =
        (P.map S2.domRestrict).prod
          (Measure.infinitePi fun _ : ({[false]} : Set (List Bool)) ↦ P) :=
      yuleMeasure_map_domRestrict_prod_antichain D lam (A := ({[false]} : Set (List Bool))) hpf2
    have hnil_S2 : [] ∈ S2 := fun u hu hpre ↦ by
      rw [mem_singleton_iff.mp hu] at hpre; simp at hpre
    let rootIdx : S2 := ⟨[], hnil_S2⟩
    let childIdx : ({[false]} : Set (List Bool)) := ⟨[false], mem_singleton [false]⟩
    let ψ : (S2 → ℝ≥0∞ × Metric.sphere (0 : EuclideanSpace ℝ (Fin D)) 1) ×
        (({[false]} : Set (List Bool)) → YuleSampleSpace D) →
        Root × YuleSampleSpace D :=
      fun q ↦ (q.1 rootIdx, q.2 childIdx)
    have hψ_meas : Measurable ψ :=
      ((measurable_pi_apply rootIdx).comp measurable_fst).prodMk
        ((measurable_pi_apply childIdx).comp measurable_snd)
    have hS2_meas : Measurable (S2.domRestrict :
        YuleSampleSpace D → S2 → ℝ≥0∞ × Metric.sphere (0 : EuclideanSpace ℝ (Fin D)) 1) :=
      measurable_pi_iff.mpr fun w ↦ measurable_pi_apply w.1
    have hΦ_eq : Φ = ψ ∘ fun ω'' : YuleSampleSpace D ↦
        (S2.domRestrict ω'', fun u : ({[false]} : Set (List Bool)) ↦ yuleShift u.1 ω'') := rfl
    rw [hΦ_eq, ← Measure.map_map hψ_meas
      (hS2_meas.prodMk (measurable_pi_iff.mpr fun u ↦ measurable_yuleShift u.1)), hdom2]
    have hmap1 : (P.map S2.domRestrict).map (fun f ↦ f rootIdx) =
        (expWaitingMeasure lam).prod
          (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin D))) := by
      rw [Measure.map_map (measurable_pi_apply rootIdx) hS2_meas]
      exact (measurePreserving_eval_yuleMeasure D lam []).map_eq
    have hmap2 : (Measure.infinitePi fun _ : ({[false]} : Set (List Bool)) ↦ P).map
        (fun g ↦ g childIdx) = P :=
      Measure.infinitePi_map_eval _ childIdx
    have hψ_prod : ψ = Prod.map (fun f ↦ f rootIdx) (fun g ↦ g childIdx) := rfl
    rw [hψ_prod, ← Measure.map_prod_map _ _
      (measurable_pi_apply rootIdx)
      (measurable_pi_apply childIdx), hmap1, hmap2]
  let E_good : Set (Root × YuleSampleSpace D) :=
    {q | q.1.1 ≤ ENNReal.ofReal (ε / 64) ∧
      Metric.infDist (x - b - (s + q.1.1.toReal) • (q.1.2 : EuclideanSpace ℝ (Fin D)))
        (yuleTreeSet 0 (1 - ε' / 4) q.2) ≤ r}
  have hE_meas : MeasurableSet E_good := by
    let ψ_y : Root × YuleSampleSpace D →
        EuclideanSpace ℝ (Fin D) × NonemptyCompacts (EuclideanSpace ℝ (Fin D)) :=
      fun q ↦ (x - b - (s + q.1.1.toReal) • (q.1.2 : EuclideanSpace ℝ (Fin D)),
        yuleTreeCompact 0 (1 - ε' / 4) q.2)
    have hψ_y_meas : Measurable ψ_y :=
      (measurable_const.sub ((measurable_const.add (ENNReal.measurable_toReal.comp
        (measurable_fst.comp measurable_fst))).smul
          (measurable_subtype_coe.comp (measurable_snd.comp measurable_fst)))).prodMk
        ((measurable_yuleTreeCompact 0 (1 - ε' / 4)).comp measurable_snd)
    have heq_E : E_good =
        ((fun q : Root × YuleSampleSpace D ↦ q.1.1) ⁻¹' Iic (ENNReal.ofReal (ε / 64))) ∩
        (((fun u : EuclideanSpace ℝ (Fin D) × NonemptyCompacts (EuclideanSpace ℝ (Fin D)) ↦
          Metric.infDist u.1 (u.2 : Set _)) ∘ ψ_y) ⁻¹' Iic r) := by
      ext q; simp only [E_good, ψ_y, Set.mem_ofPred_eq, mem_inter_iff, mem_preimage, mem_Iic,
        Function.comp_apply]
      have hcl : Metric.infDist (x - b - (s + q.1.1.toReal) • (q.1.2 : EuclideanSpace ℝ (Fin D)))
          ((yuleTreeCompact 0 (1 - ε' / 4) q.2 : NonemptyCompacts _) : Set _) =
          Metric.infDist (x - b - (s + q.1.1.toReal) • (q.1.2 : EuclideanSpace ℝ (Fin D)))
            (yuleTreeSet 0 (1 - ε' / 4) q.2) :=
        Metric.infDist_closure
      rw [hcl]
    rw [heq_E]
    exact ((measurable_fst.comp measurable_fst) measurableSet_Iic).inter
      (((continuous_infDist_prod_nonemptyCompacts D).measurable.comp hψ_y_meas) measurableSet_Iic)
  have hsub_hit : Φ ⁻¹' E_good ⊆
      {ω'' : YuleSampleSpace D |
        Metric.infDist (x - (b + s • ((ω'' []).2 : EuclideanSpace ℝ (Fin D))))
          (yuleTreeSet 0 (1 - ε / 4) ω'') ≤ r} := by
    intro ω'' ⟨hτ, hinf⟩
    simp only [Φ, Set.mem_ofPred_eq] at hτ hinf ⊢
    have hτ_real : ((ω'' []).1).toReal ≤ ε / 64 :=
      (ENNReal.toReal_mono ENNReal.ofReal_ne_top hτ).trans_eq
        (ENNReal.toReal_ofReal (by positivity))
    have ht₂_sub : 1 - ε' / 4 ≤ (1 - ε / 4) - ((ω'' []).1).toReal := by
      dsimp [ε']; linarith
    have htree_sub :
        ((ω'' []).1).toReal • ((ω'' []).2 : EuclideanSpace ℝ (Fin D)) +ᵥ
          yuleTreeSet 0 (1 - ε' / 4) (yuleShift [false] ω'') ⊆
        yuleTreeSet 0 (1 - ε / 4) ω'' := by
      rintro y ⟨w, hw, rfl⟩
      have hw' : w ∈ yuleTreeSet 0 ((1 - ε / 4) - ((ω'' []).1).toReal) (yuleShift [false] ω'') :=
        yuleTreeSet_mono 0 ht₂_sub (yuleShift [false] ω'') hw
      have hroot_le : (ω'' []).1 ≤ ENNReal.ofReal (1 - ε / 4) :=
        hτ.trans (ENNReal.ofReal_le_ofReal (by linarith))
      have hdecomp := yuleTreeSet_of_root_wait_le (0 : EuclideanSpace ℝ (Fin D))
        (by linarith : 0 ≤ 1 - ε / 4) hroot_le
      rw [zero_add] at hdecomp
      have hsub_branch :
          yuleTreeSet (((ω'' []).1).toReal • ((ω'' []).2 : EuclideanSpace ℝ (Fin D)))
            ((1 - ε / 4) - ((ω'' []).1).toReal) (yuleShift [false] ω'') ⊆
          yuleTreeSet 0 (1 - ε / 4) ω'' := by
        rw [hdecomp]; exact subset_union_right.trans subset_union_left
      rw [yuleTreeSet_eq_translate] at hsub_branch
      exact hsub_branch ⟨w, hw', rfl⟩
    have hne_shift : (yuleTreeSet 0 (1 - ε' / 4) (yuleShift [false] ω'')).Nonempty :=
      ⟨0, mem_yuleTreeSet_self 0 (1 - ε' / 4) (yuleShift [false] ω'')⟩
    have hinf_mono :
        Metric.infDist (x - (b + s • ((ω'' []).2 : EuclideanSpace ℝ (Fin D))))
          (yuleTreeSet 0 (1 - ε / 4) ω'') ≤
        Metric.infDist (x - (b + s • ((ω'' []).2 : EuclideanSpace ℝ (Fin D))))
          (((ω'' []).1).toReal • ((ω'' []).2 : EuclideanSpace ℝ (Fin D)) +ᵥ
            yuleTreeSet 0 (1 - ε' / 4) (yuleShift [false] ω'')) :=
      Metric.infDist_le_infDist_of_subset htree_sub hne_shift.vadd_set
    rw [infDist_vadd_eq_sub] at hinf_mono
    have hpt_eq :
        (x - (b + s • ((ω'' []).2 : EuclideanSpace ℝ (Fin D)))) -
          ((ω'' []).1).toReal • ((ω'' []).2 : EuclideanSpace ℝ (Fin D)) =
        x - b - (s + ((ω'' []).1).toReal) • ((ω'' []).2 : EuclideanSpace ℝ (Fin D)) := by
      rw [add_smul]; abel
    rw [hpt_eq] at hinf_mono
    exact hinf_mono.trans hinf
  let μ_root := (expWaitingMeasure lam).prod
    (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin D)))
  have hE_measure : ENNReal.ofReal (c₀ / 2) ≤ (P.map Φ) E_good := by
    rw [hΦ_law, Measure.prod_apply hE_meas]
    have hsec_bound : ∀ q₁ : Root,
        (Iic (ENNReal.ofReal (ε / 64))).indicator (fun _ ↦ ENNReal.ofReal c₀) q₁.1 ≤
          P (Prod.mk q₁ ⁻¹' E_good) := by
      intro q₁; by_cases hq₁ : q₁.1 ≤ ENNReal.ofReal (ε / 64)
      · rw [indicator_of_mem (mem_Iic.mpr hq₁)]
        have hτ_real : q₁.1.toReal ≤ ε / 64 :=
          (ENNReal.toReal_mono ENNReal.ofReal_ne_top hq₁).trans_eq
            (ENNReal.toReal_ofReal (by positivity))
        have hy_norm :
            ‖x - b - (s + q₁.1.toReal) • (q₁.2 : EuclideanSpace ℝ (Fin D))‖ ≤
              d - 5 * ε' / 8 := by
          have htri1 :
              ‖x - b - (s + q₁.1.toReal) • (q₁.2 : EuclideanSpace ℝ (Fin D))‖ ≤
                ‖x‖ + ‖b + (s + q₁.1.toReal) • (q₁.2 : EuclideanSpace ℝ (Fin D))‖ := by
            rw [show x - b - (s + q₁.1.toReal) • (q₁.2 : EuclideanSpace ℝ (Fin D)) =
              x - (b + (s + q₁.1.toReal) • (q₁.2 : EuclideanSpace ℝ (Fin D))) by abel]
            exact norm_sub_le _ _
          have htri2 :
              ‖b + (s + q₁.1.toReal) • (q₁.2 : EuclideanSpace ℝ (Fin D))‖ ≤
                ‖b‖ + (s + q₁.1.toReal) := by
            calc ‖b + (s + q₁.1.toReal) • (q₁.2 : EuclideanSpace ℝ (Fin D))‖
                ≤ ‖b‖ + ‖(s + q₁.1.toReal) • (q₁.2 : EuclideanSpace ℝ (Fin D))‖ := norm_add_le _ _
              _ = ‖b‖ + (s + q₁.1.toReal) := by
                  rw [norm_smul, Real.norm_of_nonneg (add_nonneg hs ENNReal.toReal_nonneg),
                    norm_eq_of_mem_sphere q₁.2, mul_one]
          dsimp [ε']; linarith
        have hhit_q := hhit (x - b - (s + q₁.1.toReal) • (q₁.2 : EuclideanSpace ℝ (Fin D)))
          (mem_closedBall.mpr (by simpa [dist_zero_right] using hy_norm)) lam
          ((le_max_left _ _).trans hlam)
        rw [measureReal_def] at hhit_q
        have hhit_q' := (ENNReal.ofReal_le_iff_le_toReal (measure_ne_top P _)).mpr hhit_q
        have hpre_eq : Prod.mk q₁ ⁻¹' E_good =
            {ω_L : YuleSampleSpace D |
              Metric.infDist (x - b - (s + q₁.1.toReal) • (q₁.2 : EuclideanSpace ℝ (Fin D)))
                (yuleTreeSet 0 (1 - ε' / 4) ω_L) ≤ r} := by
          ext ω_L; simp [E_good, hq₁]
        rwa [hpre_eq]
      · rw [indicator_of_notMem (mt mem_Iic.mp hq₁)]; exact bot_le
    calc ENNReal.ofReal (c₀ / 2)
        ≤ μ_root (Iic (ENNReal.ofReal (ε / 64)) ×ˢ univ) * ENNReal.ofReal c₀ := by
          rw [Measure.prod_prod, measure_univ, mul_one,
            expWaitingMeasure_Iic_ofReal hlam_pos.le (by positivity)]
          have hlog2 : Real.log 2 ≤ lam * (ε / 64) := by
            have h1 := (div_le_iff₀ (by positivity : 0 < ε / 64)).mp ((le_max_right _ _).trans hlam)
            linarith [mul_comm lam (ε / 64)]
          have hexp_le : Real.exp (-lam * (ε / 64)) ≤ 1 / 2 := by
            rw [show -lam * (ε / 64) = -(lam * (ε / 64)) by ring, Real.exp_neg,
              inv_le_comm₀ (Real.exp_pos _) (by norm_num), show (1 / 2 : ℝ)⁻¹ = 2 by norm_num]
            calc (2 : ℝ) = Real.exp (Real.log 2) := (Real.exp_log (by norm_num)).symm
              _ ≤ Real.exp (lam * (ε / 64)) := Real.exp_le_exp.mpr hlog2
          have hhalf : ENNReal.ofReal (1 / 2) ≤ ENNReal.ofReal (1 - Real.exp (-lam * (ε / 64))) :=
            ENNReal.ofReal_le_ofReal (by linarith)
          calc ENNReal.ofReal (c₀ / 2) = ENNReal.ofReal (1 / 2) * ENNReal.ofReal c₀ := by
                rw [← ENNReal.ofReal_mul (by norm_num)]; congr 1; ring
            _ ≤ ENNReal.ofReal (1 - Real.exp (-lam * (ε / 64))) * ENNReal.ofReal c₀ :=
                mul_le_mul_of_nonneg_right hhalf bot_le
      _ = ∫⁻ q₁ : Root, (Iic (ENNReal.ofReal (ε / 64))).indicator
            (fun _ ↦ ENNReal.ofReal c₀) q₁.1 ∂μ_root := by
          have hpre_prod : Iic (ENNReal.ofReal (ε / 64)) ×ˢ
              (univ : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin D)) 1)) =
              Prod.fst ⁻¹' Iic (ENNReal.ofReal (ε / 64)) := by ext q; simp
          rw [hpre_prod]; symm
          calc ∫⁻ q₁ : Root, (Iic (ENNReal.ofReal (ε / 64))).indicator
                (fun _ ↦ ENNReal.ofReal c₀) q₁.1 ∂μ_root
              = ∫⁻ q₁ : Root, (Prod.fst ⁻¹' Iic (ENNReal.ofReal (ε / 64))).indicator
                  (fun _ ↦ ENNReal.ofReal c₀) q₁ ∂μ_root := by
                  congr 1 with q
            _ = ENNReal.ofReal c₀ * μ_root (Prod.fst ⁻¹' Iic (ENNReal.ofReal (ε / 64))) :=
                  lintegral_indicator_const (measurable_fst measurableSet_Iic) _
            _ = _ := mul_comm _ _
      _ ≤ ∫⁻ q₁ : Root, P (Prod.mk q₁ ⁻¹' E_good) ∂μ_root := lintegral_mono hsec_bound
  have hreal_bound : c₀ / 2 ≤ P.real (Φ ⁻¹' E_good) := by
    rw [measureReal_def, ← Measure.map_apply hΦ_meas hE_meas]
    exact (ENNReal.ofReal_le_iff_le_toReal (measure_ne_top _ _)).mp hE_measure
  exact hreal_bound.trans (measureReal_mono hsub_hit)

private def highLeafFailCond {D : ℕ} (x : EuclideanSpace ℝ (Fin D)) (r t₁ t₂ s : ℝ)
    (b : EuclideanSpace ℝ (Fin D)) (ω' : YuleSampleSpace D) : Prop :=
  ‖b‖ + s ≤ t₁ ∧
    r < Metric.infDist (x - (b + s • ((ω' []).2 : EuclideanSpace ℝ (Fin D))))
      (yuleTreeSet 0 t₂ (remShift s ω'))

private lemma measurableSet_highLeafFail (D : ℕ) (x : EuclideanSpace ℝ (Fin D))
    (r t₁ t₂ : ℝ) :
    MeasurableSet {p : (ℝ × EuclideanSpace ℝ (Fin D)) × YuleSampleSpace D |
      highLeafFailCond x r t₁ t₂ p.1.1 p.1.2 p.2} := by
  let ψ : (ℝ × EuclideanSpace ℝ (Fin D)) × YuleSampleSpace D →
      EuclideanSpace ℝ (Fin D) × NonemptyCompacts (EuclideanSpace ℝ (Fin D)) :=
    fun p ↦ (x - (p.1.2 + p.1.1 • (((p.2 []).2 : EuclideanSpace ℝ (Fin D)))),
      yuleTreeCompact 0 t₂ (remShift p.1.1 p.2))
  have hψ_meas : Measurable ψ :=
    (measurable_const.sub ((measurable_snd.comp measurable_fst).add
      ((measurable_fst.comp measurable_fst).smul
        (measurable_subtype_coe.comp (measurable_snd.comp
          ((measurable_pi_apply []).comp measurable_snd)))))).prodMk
      ((measurable_yuleTreeCompact 0 t₂).comp ((measurable_remShift_uncurry D).comp
        ((measurable_fst.comp measurable_fst).prodMk measurable_snd)))
  have heq_set : {p : (ℝ × EuclideanSpace ℝ (Fin D)) × YuleSampleSpace D |
      highLeafFailCond x r t₁ t₂ p.1.1 p.1.2 p.2} =
      {p : (ℝ × EuclideanSpace ℝ (Fin D)) × YuleSampleSpace D | ‖p.1.2‖ + p.1.1 ≤ t₁} ∩
      (((fun q : EuclideanSpace ℝ (Fin D) × NonemptyCompacts (EuclideanSpace ℝ (Fin D)) ↦
        Metric.infDist q.1 (q.2 : Set _)) ∘ ψ) ⁻¹' Ioi r) := by
    ext p; simp only [highLeafFailCond, ψ, Set.mem_ofPred_eq, mem_inter_iff, mem_preimage,
      Function.comp_apply, mem_Ioi]
    have hcl : Metric.infDist (x - (p.1.2 + p.1.1 • (((p.2 []).2 : EuclideanSpace ℝ (Fin D)))))
        ((yuleTreeCompact 0 t₂ (remShift p.1.1 p.2) : NonemptyCompacts _) : Set _) =
        Metric.infDist (x - (p.1.2 + p.1.1 • (((p.2 []).2 : EuclideanSpace ℝ (Fin D)))))
          (yuleTreeSet 0 t₂ (remShift p.1.1 p.2)) :=
      Metric.infDist_closure
    rw [hcl]
  rw [heq_set]
  exact (measurableSet_le ((measurable_snd.comp measurable_fst).norm.add
    (measurable_fst.comp measurable_fst)) measurable_const).inter
    (((continuous_infDist_prod_nonemptyCompacts D).measurable.comp hψ_meas) measurableSet_Ioi)

private lemma prob_rootWait_gt_and_fail_le (D : ℕ) [NeZero D] {lam t₁ t₂ r c₁ : ℝ} (hlam : 0 < lam)
    {x : EuclideanSpace ℝ (Fin D)}
    (hhit : ∀ (s : ℝ) (b : EuclideanSpace ℝ (Fin D)), 0 ≤ s → ‖b‖ + s ≤ t₁ →
      c₁ ≤ (yuleMeasure D lam).real
        {ω'' | Metric.infDist (x - (b + s • ((ω'' []).2 : EuclideanSpace ℝ (Fin D))))
          (yuleTreeSet 0 t₂ ω'') ≤ r})
    (s : ℝ) (b : EuclideanSpace ℝ (Fin D)) (hs : s ∈ Icc 0 t₁) :
    (yuleMeasure D lam).real
        {ω' | ENNReal.ofReal s < (ω' []).1 ∧ highLeafFailCond x r t₁ t₂ s b ω'} ≤
      Real.exp (-lam * s) * (1 - c₁) := by
  by_cases hbs : ‖b‖ + s ≤ t₁
  · have hdir_meas : Measurable (fun ω'' : YuleSampleSpace D ↦
        x - (b + s • ((ω'' []).2 : EuclideanSpace ℝ (Fin D)))) :=
      measurable_const.sub (measurable_const.add ((measurable_const (a := s)).smul
        (measurable_subtype_coe.comp (measurable_snd.comp (measurable_pi_apply [])))))
    have htree_meas : Measurable (yuleTreeCompact (0 : EuclideanSpace ℝ (Fin D)) t₂) :=
      measurable_yuleTreeCompact (0 : EuclideanSpace ℝ (Fin D)) t₂
    let ψ_ev : YuleSampleSpace D →
        EuclideanSpace ℝ (Fin D) × NonemptyCompacts (EuclideanSpace ℝ (Fin D)) :=
      fun ω'' ↦ (x - (b + s • ((ω'' []).2 : EuclideanSpace ℝ (Fin D))),
        yuleTreeCompact 0 t₂ ω'')
    have hψ_ev_meas : Measurable ψ_ev := hdir_meas.prodMk htree_meas
    let B_ev : Set (YuleSampleSpace D) :=
      ((fun q : EuclideanSpace ℝ (Fin D) × NonemptyCompacts (EuclideanSpace ℝ (Fin D)) ↦
        Metric.infDist q.1 (q.2 : Set _)) ∘ ψ_ev) ⁻¹' Ioi r
    have hB_meas : MeasurableSet B_ev :=
      ((continuous_infDist_prod_nonemptyCompacts D).measurable.comp hψ_ev_meas) measurableSet_Ioi
    have hB_mem : ∀ ω'' : YuleSampleSpace D, ω'' ∈ B_ev ↔
        r < Metric.infDist (x - (b + s • ((ω'' []).2 : EuclideanSpace ℝ (Fin D))))
          (yuleTreeSet 0 t₂ ω'') := fun ω'' ↦ by
      simp only [B_ev, ψ_ev, mem_preimage, Function.comp_apply, mem_Ioi]
      have hcl : Metric.infDist (x - (b + s • ((ω'' []).2 : EuclideanSpace ℝ (Fin D))))
          ((yuleTreeCompact (0 : EuclideanSpace ℝ (Fin D)) t₂ ω'' : NonemptyCompacts _) : Set _) =
          Metric.infDist (x - (b + s • ((ω'' []).2 : EuclideanSpace ℝ (Fin D))))
            (yuleTreeSet 0 t₂ ω'') := Metric.infDist_closure
      rw [hcl]
    have hpre_eq : {ω' : YuleSampleSpace D | ENNReal.ofReal s < (ω' []).1 ∧
        highLeafFailCond x r t₁ t₂ s b ω'} =
        {ω' | ENNReal.ofReal s < (ω' []).1} ∩ remShift s ⁻¹' B_ev := by
      ext ω'
      rw [mem_ofPred_eq, mem_inter_iff, mem_ofPred_eq, mem_preimage, hB_mem]
      exact ⟨fun ⟨h1, _, h3⟩ ↦ ⟨h1, h3⟩, fun ⟨h1, h3⟩ ↦ ⟨h1, hbs, h3⟩⟩
    rw [measureReal_def, hpre_eq,
      yuleMeasure_restrict_remShift_apply D hlam hs.1 hB_meas,
      ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.exp_nonneg _), ← measureReal_def]
    refine mul_le_mul_of_nonneg_left ?_ (Real.exp_nonneg _)
    have hcompl_prob : (yuleMeasure D lam).real B_ev + (yuleMeasure D lam).real B_evᶜ = 1 :=
      probReal_add_probReal_compl hB_meas
    have hcompl_eq : B_evᶜ =
        {ω'' | Metric.infDist (x - (b + s • ((ω'' []).2 : EuclideanSpace ℝ (Fin D))))
          (yuleTreeSet 0 t₂ ω'') ≤ r} := by
      ext ω''; simp [hB_mem]
    have hhit_sb := hhit s b hs.1 hbs
    rw [← hcompl_eq] at hhit_sb
    linarith
  · have hempty : {ω' : YuleSampleSpace D | ENNReal.ofReal s < (ω' []).1 ∧
        highLeafFailCond x r t₁ t₂ s b ω'} = ∅ := by
      ext ω'; simp [highLeafFailCond, hbs]
    rw [hempty, measureReal_empty]
    have hc₁_le1 : c₁ ≤ 1 :=
      (hhit 0 0 le_rfl (by simp [hs.1.trans hs.2])).trans measureReal_le_one
    exact mul_nonneg (Real.exp_nonneg _) (sub_nonneg.mpr hc₁_le1)

private lemma highLeaf_infDist_gt_subset_forall_leaves {D : ℕ}
    {x : EuclideanSpace ℝ (Fin D)} {r t₁ t₂ M : ℝ}
    (ht₁ : 0 < t₁) (ht₂ : 0 < t₂) (ht₁₂ : t₁ + t₂ = 1) :
    {ω : YuleSampleSpace D |
      M < (yuleLeafCount D t₁ ω : ℝ) ∧ r < Metric.infDist x (yuleTreeSet 0 1 ω)} ⊆
    {ω | M < (yuleLeafCount D t₁ ω : ℝ) ∧
      ∀ u : List Bool, isYuleLeafAt t₁ u ω →
        highLeafFailCond x r t₁ t₂ (t₁ - (yuleBirthTime u ω).toReal)
          (yuleBirthPos 0 u ω) (yuleShift u ω)} := by
  rintro ω ⟨hM_lt, hdist_gt⟩
  refine ⟨hM_lt, fun u hleaf ↦ ?_⟩
  have hleaf' := hleaf; rw [isYuleLeafAt_def, max_eq_left ht₁.le] at hleaf'
  have hfin_u : yuleBirthTime u ω ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hleaf'.1
  have hbt_le : (yuleBirthTime u ω).toReal ≤ t₁ :=
    (ENNReal.toReal_mono ENNReal.ofReal_ne_top hleaf'.1).trans_eq
      (ENNReal.toReal_ofReal ht₁.le)
  have hbp_norm : ‖yuleBirthPos 0 u ω‖ ≤ (yuleBirthTime u ω).toReal := by
    have hbp_in_bt : yuleBirthPos 0 u ω ∈ yuleTreeSet 0 (yuleBirthTime u ω).toReal ω := by
      refine subset_yuleTreeSet_yuleNodeSeg 0 (yuleBirthTime u ω).toReal u ω ?_
      rw [yuleNodeSeg_def, max_eq_left ENNReal.toReal_nonneg]
      split_ifs with h_le
      · exact ⟨0, ⟨le_rfl, yuleSegLen_nonneg _ u ω⟩, by simp⟩
      · exact absurd (ENNReal.ofReal_toReal hfin_u).ge h_le
    exact (norm_le_yuleTreeRadius hbp_in_bt).trans
      ((yuleTreeRadius_le_max _ ω).trans_eq (max_eq_left ENNReal.toReal_nonneg))
  refine ⟨by linarith, ?_⟩
  let s_u := t₁ - (yuleBirthTime u ω).toReal
  let z_u := yuleBirthPos 0 u ω + s_u • ((ω u).2 : EuclideanSpace ℝ (Fin D))
  let ω'_u := remShift s_u (yuleShift u ω)
  have hinc := yuleTreeSet_remShift_yuleShift_subset ht₁.le ht₂.le hleaf
  rw [ht₁₂, yuleTreeSet_eq_translate z_u t₂ ω'_u] at hinc
  have hne_u : (yuleTreeSet 0 t₂ ω'_u).Nonempty := ⟨0, mem_yuleTreeSet_self 0 t₂ ω'_u⟩
  have hinf_le : Metric.infDist x (yuleTreeSet 0 1 ω) ≤
      Metric.infDist x (z_u +ᵥ yuleTreeSet 0 t₂ ω'_u) :=
    Metric.infDist_le_infDist_of_subset hinc hne_u.vadd_set
  rw [infDist_vadd_eq_sub] at hinf_le
  have hzu_eq : yuleBirthPos 0 u ω + s_u • ((yuleShift u ω []).2 : EuclideanSpace ℝ (Fin D)) =
      z_u := by simp [z_u, yuleShift_apply]
  rw [hzu_eq]
  exact lt_of_lt_of_le hdist_gt hinf_le

/-- Generalized pointwise high-intensity connection probability bound: if
$\mathbb{P}(\mathcal{R}_\lambda(1) \ge d) \ge p > 0$ for all $\lambda \ge \lambda_0$, then for
every $x \in B(0, d)$, $r > 0$, $\epsilon \in (0, d - \|x\|]$,
$a \in (0, 1)$, and $\alpha > 0$, there exists $\lambda_\diamond > 0$ such that
$p_r^\lambda(1, x) = \mathbb{P}(\mathrm{dist}(\mathcal{T}_\lambda(1), x) \le r) \ge
1 - (1 + \alpha) e^{-(1 - a)\lambda \epsilon / 4}$ for all $\lambda \ge \lambda_\diamond$. -/
theorem exists_lambda_prob_infDist_yuleTreeSet_le_sub_of_le (D : ℕ) [NeZero D]
    {d p lam₀ r a α ε : ℝ} (hd : 0 < d) (hp : 0 < p) (hlam₀ : 0 < lam₀)
    (hprob : ∀ lam ≥ lam₀, p ≤ (yuleMeasure D lam).real {ω | d ≤ yuleTreeRadius 1 ω})
    {x : EuclideanSpace ℝ (Fin D)} (hr : 0 < r)
    (hε_pos : 0 < ε) (hεx : ε ≤ d - ‖x‖)
    (ha : a ∈ Set.Ioo (0 : ℝ) 1) (hα : 0 < α) :
    ∃ lamDiam > 0, ∀ lam ≥ lamDiam,
      1 - (1 + α) * Real.exp (-(1 - a) * lam * ε / 4) ≤
        (yuleMeasure D lam).real {ω | Metric.infDist x (yuleTreeSet 0 1 ω) ≤ r} := by
  have hd1 : d ≤ 1 := le_one_of_prob_radius_ge hp hprob
  have hε1 : ε ≤ 1 := by linarith [norm_nonneg x]
  let t₁ : ℝ := ε / 4; let t₂ : ℝ := 1 - ε / 4
  have ht₁_pos : 0 < t₁ := by dsimp [t₁]; positivity
  have ht₂_pos : 0 < t₂ := by dsimp [t₂]; linarith
  have ht₁_add_t₂ : t₁ + t₂ = 1 := by dsimp [t₁, t₂]; ring
  obtain ⟨c₁, hc₁_pos, lamDag', hlamDag'_pos, hhit⟩ :=
    exists_root_split_uniform_hit_prob D hd hp hlam₀ hprob hε_pos hεx hε1 hr
  let q : ℝ := 1 - c₁
  have hq_lt1 : q < 1 := by dsimp [q]; linarith
  have hq_nonneg : 0 ≤ q := by
    have hc₁_le1 : c₁ ≤ 1 :=
      (hhit 0 0 le_rfl (by simp; linarith) lamDag' le_rfl).trans measureReal_le_one
    dsimp [q]; linarith
  let S_tail : ℝ → ℝ := fun lam ↦
    ∑' n : ℕ, Real.exp (-(n + 1 : ℝ) * t₁ * lam) / ((n + 2 : ℕ) : ℝ)
  let B_term : ℝ → ℝ := fun lam ↦
    Real.exp ((1 - a) * lam * ε / 4 - c₁ * Real.exp (a * lam * ε / 4))
  have hB_tend : Tendsto B_term atTop (𝓝 0) := by
    let c1 : ℝ := (1 - a) * ε / 4; let c2 : ℝ := a * ε / 4
    have hc2_pos : 0 < c2 := by dsimp [c2]; have := ha.1; positivity
    have hdiv : Tendsto (fun lam : ℝ ↦ Real.exp (c2 * lam) *
        (c1 / c2 * ((c2 * lam) * Real.exp (-(c2 * lam))) - c₁)) atTop atBot := by
      refine Tendsto.atTop_mul_neg (by linarith : -c₁ < 0)
        (Real.tendsto_exp_atTop.comp (tendsto_id.const_mul_atTop hc2_pos)) ?_
      have hq := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp
        (tendsto_id.const_mul_atTop hc2_pos)
      simp only [pow_one] at hq
      simpa using (tendsto_const_nhds.mul hq).sub tendsto_const_nhds
    refine Real.tendsto_exp_atBot.comp (hdiv.congr fun lam ↦ ?_)
    have hmul : Real.exp (c2 * lam) * (c1 / c2 * (c2 * lam * Real.exp (-(c2 * lam)))) =
        (c1 / c2 * c2) * lam * (Real.exp (c2 * lam) * Real.exp (-(c2 * lam))) := by ring
    have hcancel : c1 / c2 * c2 = c1 := div_mul_cancel₀ c1 hc2_pos.ne'
    have hc2_ne : a * ε / 4 ≠ 0 := hc2_pos.ne'
    rw [mul_sub, hmul, hcancel, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
    dsimp [c1, c2]; field_simp [hc2_ne]
  have hsum_tend : Tendsto (fun lam ↦ S_tail lam + B_term lam) atTop (𝓝 0) := by
    simpa only [add_zero] using (firstSuccess_tail_series_tendsto_zero ht₁_pos).add hB_tend
  obtain ⟨L1, hL1⟩ := eventually_atTop.mp (hsum_tend.eventually (Iio_mem_nhds hα))
  refine ⟨max (max L1 1) lamDag', by positivity, fun lam hlam ↦ ?_⟩
  have hlam_pos : 0 < lam := lt_of_lt_of_le zero_lt_one
    ((le_max_right L1 1).trans ((le_max_left _ _).trans hlam))
  let P := yuleMeasure D lam
  have _ : IsProbabilityMeasure P := inferInstance
  let M : ℝ := Real.exp (a * lam * ε / 4)
  have hlow_N : P.real {ω | (yuleLeafCount D t₁ ω : ℝ) ≤ M} ≤
      Real.exp (-(1 - a) * lam * ε / 4) * (1 + S_tail lam) := by
    have hb := prob_yuleLeafCount_le_exp_bound D hlam_pos ht₁_pos ha.1 ha.2
    have h1 : a * t₁ * lam = a * lam * ε / 4 := by dsimp [t₁]; ring
    have h2 : -(1 - a) * t₁ * lam = -(1 - a) * lam * ε / 4 := by dsimp [t₁]; ring
    rw [h1, h2] at hb; exact hb
  have hhigh_bound :
      P.real {ω | M < (yuleLeafCount D t₁ ω : ℝ) ∧ r < Metric.infDist x (yuleTreeSet 0 1 ω)} ≤
        Real.exp (-(1 - a) * lam * ε / 4) * B_term lam := by
    have hcond := (measureReal_mono
        (highLeaf_infDist_gt_subset_forall_leaves (M := M) ht₁_pos ht₂_pos ht₁_add_t₂)).trans
      (yuleMeasure_real_yuleLeafCount_gt_and_forall_le D hlam_pos ht₁_pos (Real.exp_pos _)
        ⟨hq_nonneg, hq_lt1.le⟩ (measurableSet_highLeafFail D x r t₁ t₂)
        (prob_rootWait_gt_and_fail_le D hlam_pos
          (fun s b hs hbs ↦ hhit s b hs hbs lam ((le_max_right _ _).trans hlam))))
    have hq_exp : q ≤ Real.exp (-c₁) := by
      simpa [q, sub_eq_add_neg, add_comm] using Real.add_one_le_exp (-c₁)
    have hpow_exp : q ^ ⌈M⌉₊ ≤ Real.exp (-c₁ * M) := by
      calc q ^ ⌈M⌉₊ ≤ (Real.exp (-c₁)) ^ ⌈M⌉₊ := pow_le_pow_left₀ hq_nonneg hq_exp _
        _ = Real.exp ((⌈M⌉₊ : ℝ) * (-c₁)) := by rw [← Real.exp_nat_mul]
        _ ≤ Real.exp (-c₁ * M) := by
            refine Real.exp_le_exp.mpr ?_; have hceil : M ≤ (⌈M⌉₊ : ℝ) := Nat.le_ceil M; nlinarith
    refine hcond.trans (hpow_exp.trans_eq ?_)
    dsimp [B_term, M]; rw [← Real.exp_add]; congr 1; ring
  have hcov : {ω : YuleSampleSpace D | r < Metric.infDist x (yuleTreeSet 0 1 ω)} ⊆
      {ω | (yuleLeafCount D t₁ ω : ℝ) ≤ M} ∪
        {ω | M < (yuleLeafCount D t₁ ω : ℝ) ∧ r < Metric.infDist x (yuleTreeSet 0 1 ω)} :=
    fun ω hgt ↦ by
      by_cases hM_le : (yuleLeafCount D t₁ ω : ℝ) ≤ M
      exacts [Or.inl hM_le, Or.inr ⟨not_le.mp hM_le, hgt⟩]
  have hα_lt : S_tail lam + B_term lam < α := by
    have := hL1 lam ((le_max_left L1 1).trans ((le_max_left _ _).trans hlam)); simpa using this
  have hfail_bound : P.real {ω | r < Metric.infDist x (yuleTreeSet 0 1 ω)} ≤
      (1 + α) * Real.exp (-(1 - a) * lam * ε / 4) := by
    calc P.real {ω | r < Metric.infDist x (yuleTreeSet 0 1 ω)}
        ≤ P.real ({ω | (yuleLeafCount D t₁ ω : ℝ) ≤ M} ∪
            {ω | M < (yuleLeafCount D t₁ ω : ℝ) ∧ r < Metric.infDist x (yuleTreeSet 0 1 ω)}) :=
          measureReal_mono hcov
      _ ≤ P.real {ω | (yuleLeafCount D t₁ ω : ℝ) ≤ M} +
            P.real {ω | M < (yuleLeafCount D t₁ ω : ℝ) ∧
              r < Metric.infDist x (yuleTreeSet 0 1 ω)} :=
          measureReal_union_le _ _
      _ ≤ Real.exp (-(1 - a) * lam * ε / 4) * (1 + S_tail lam) +
            Real.exp (-(1 - a) * lam * ε / 4) * B_term lam := add_le_add hlow_N hhigh_bound
      _ = (1 + (S_tail lam + B_term lam)) * Real.exp (-(1 - a) * lam * ε / 4) := by ring
      _ ≤ (1 + α) * Real.exp (-(1 - a) * lam * ε / 4) :=
          mul_le_mul_of_nonneg_right (by linarith) (Real.exp_nonneg _)
  have huniv_hit : P.real ({ω | Metric.infDist x (yuleTreeSet 0 1 ω) ≤ r} ∪
      {ω | r < Metric.infDist x (yuleTreeSet 0 1 ω)}) = 1 := by
    have heq : {ω : YuleSampleSpace D | Metric.infDist x (yuleTreeSet 0 1 ω) ≤ r} ∪
        {ω | r < Metric.infDist x (yuleTreeSet 0 1 ω)} = Set.univ := by
      ext ω; simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_univ, iff_true]
      exact le_or_gt _ _
    rw [heq, probReal_univ]
  have hu_hit := measureReal_union_le (μ := P)
    {ω | Metric.infDist x (yuleTreeSet 0 1 ω) ≤ r}
    {ω | r < Metric.infDist x (yuleTreeSet 0 1 ω)}
  change 1 - (1 + α) * Real.exp (-(1 - a) * lam * ε / 4) ≤
    P.real {ω | Metric.infDist x (yuleTreeSet 0 1 ω) ≤ r}
  linarith

/-- **Proposition 4.8**: if
$\mathbb{P}(\mathcal{R}_\lambda(1) \ge d) \ge p > 0$ for all $\lambda \ge \lambda_0$, then for
every $x \in B(0, d)$, $r > 0$ with $\|x\| + r < d$, $\epsilon = \min(d - \|x\|, 1/100)$,
$a \in (0, 1)$, and $\alpha > 0$, there exists $\lambda_\diamond > 0$ such that
$p_r^\lambda(1, x) = \mathbb{P}(\mathrm{dist}(\mathcal{T}_\lambda(1), x) \le r) \ge
1 - (1 + \alpha) e^{-(1 - a)\lambda \epsilon / 4}$ for all $\lambda \ge \lambda_\diamond$. -/
theorem exists_lambda_prob_infDist_yuleTreeSet_le_sub (D : ℕ) [NeZero D]
    {d p lam₀ r a α : ℝ} (hd : 0 < d) (hp : 0 < p) (hlam₀ : 0 < lam₀)
    (hprob : ∀ lam ≥ lam₀, p ≤ (yuleMeasure D lam).real {ω | d ≤ yuleTreeRadius 1 ω})
    {x : EuclideanSpace ℝ (Fin D)} (hr : 0 < r) (hxr : ‖x‖ + r < d)
    (ha : a ∈ Set.Ioo (0 : ℝ) 1) (hα : 0 < α) :
    ∃ lamDiam > 0, ∀ lam ≥ lamDiam,
      1 - (1 + α) * Real.exp (-(1 - a) * lam * min (d - ‖x‖) (1 / 100) / 4) ≤
        (yuleMeasure D lam).real {ω | Metric.infDist x (yuleTreeSet 0 1 ω) ≤ r} :=
  exists_lambda_prob_infDist_yuleTreeSet_le_sub_of_le D (ε := min (d - ‖x‖) (1 / 100))
    hd hp hlam₀ hprob hr (lt_min (by linarith) (by norm_num)) (min_le_left _ _) ha hα

end ConnectionProbabilityInfinity

end Papers.arxiv_2312_05182
