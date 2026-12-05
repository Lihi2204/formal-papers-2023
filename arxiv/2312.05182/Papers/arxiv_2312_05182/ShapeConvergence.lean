module

/- Source paper attribution (adapted work):
   Adapted from: Lukas Schoug, "Scaling properties of a random Yule tree embedded in R^D",
   arXiv:2312.05182, https://arxiv.org/abs/2312.05182. Copyright (c) 2023 Lukas Schoug,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties
   (Section 5). Modifications: AI-generated Lean 4 formalization adapted from the preprint;
   no endorsement by the original author is implied.
-/

public import Papers.arxiv_2312_05182.PointConnection

import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Hausdorff Shape Convergence, Hole Decay, and Theorem 1.2

This module formalizes Proposition 4.10, Lemma 4.11, and Theorem 1.2
(`\label{thm:main_result_1}`, lines 152–158)
of Lukas Schoug, *Scaling properties of a random Yule tree embedded in $\mathbb{R}^{\mathfrak{D}}$*
(`arXiv:2312.05182`).

## Main declarations

- `Papers.arxiv_2312_05182.tendsto_prob_hausdorffDist_yuleTreeSet_inter_ball`:
  Proposition 4.10, proving convergence in probability
  $\mathcal{T}_\lambda(1) \cap B(0, d) \to B(0, d)$ as $\lambda \to \infty$ in the Hausdorff
  metric.
- `Papers.arxiv_2312_05182.exists_time_prob_exists_ball_infDist_gt`:
  Lemma 4.11, bounding the large-time probability that
  $B(0, t d)$ contains a point at distance $> \delta t$ from $\mathcal{T}_\lambda(t)$ for
  $\delta > 0$.
- `Papers.arxiv_2312_05182.thm_main_result_1`:
  Theorem 1.2, specializing Proposition 4.10 and Lemma 4.11 to
  $B(0, 1/2)$ and $B(0, t/2)$ via Proposition 4.4.

## Source correspondence

- `random_tree_mprf_revised.tex` (`arXiv:2312.05182`):
  Theorem 1.2 (`\label{thm:main_result_1}`, lines 152–158) and Section 4.2.1
  (`\label{sec:connection_infinity}`, lines 543–588).
-/

@[expose] public section

noncomputable section

open Filter Function MeasureTheory Metric ProbabilityTheory Set TopologicalSpace
open scoped ENNReal InnerProductSpace NNReal Pointwise Topology

namespace Papers.arxiv_2312_05182

/-! ### 1. Greedy finite net, Proposition 4.10, Lemma 4.11, and Theorem 1.2 -/

section ShapeConvergence

private lemma exists_closedBall_finset_net (D : ℕ) [NeZero D] {d δ : ℝ}
    (hd : 0 < d) (hδ0 : 0 < δ) (hδd : δ < d) :
    ∃ X : Finset (EuclideanSpace ℝ (Fin D)),
      (∀ x ∈ X, x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin D)) (d - δ / 4)) ∧
      (∀ z ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin D)) d,
        ∃ x ∈ X, dist z x ≤ (3 / 4 : ℝ) * δ) := by
  classical
  let ρ := δ / 2
  let r_b := δ / 4
  have hρ_pos : 0 < ρ := half_pos hδ0
  have hr_pos : 0 < r_b := by dsimp [r_b]; positivity
  let B_tgt := Metric.closedBall (0 : EuclideanSpace ℝ (Fin D)) (d - δ / 4)
  let step : Finset (EuclideanSpace ℝ (Fin D)) → Finset (EuclideanSpace ℝ (Fin D)) := fun S ↦
    if h : ∃ x ∈ B_tgt, ∀ y ∈ S, ρ ≤ dist x y then insert (Classical.choose h) S else S
  let S_seq : ℕ → Finset (EuclideanSpace ℝ (Fin D)) := Nat.rec ∅ (fun _ S ↦ step S)
  have hS_inv : ∀ n : ℕ,
      (∀ x ∈ S_seq n, x ∈ B_tgt) ∧
      (∀ x ∈ S_seq n, ∀ y ∈ S_seq n, x ≠ y → ρ ≤ dist x y) := by
    intro n; induction n with
    | zero => simp [S_seq]
    | succ n ih =>
      dsimp [S_seq, step]; split_ifs with h
      · obtain ⟨hx_mem, hx_sep⟩ := Classical.choose_spec h
        refine ⟨?_, ?_⟩
        · intro u hu; rcases Finset.mem_insert.mp hu with rfl | hu'
          exacts [hx_mem, ih.1 u hu']
        · intro u hu v hv huv
          rcases Finset.mem_insert.mp hu with rfl | hu' <;>
            rcases Finset.mem_insert.mp hv with rfl | hv'
          · exact absurd rfl huv
          · exact hx_sep v hv'
          · rw [dist_comm]; exact hx_sep u hu'
          · exact ih.2 u hu' v hv' huv
      · exact ih
  let M : ℕ := ⌊(4 * d / δ) ^ D⌋₊ + 1
  have hvol_bound : ∀ n : ℕ, ((S_seq n).card : ℝ) ≤ (4 * d / δ) ^ D := by
    intro n
    have hdisj : Set.PairwiseDisjoint {x : EuclideanSpace ℝ (Fin D) | x ∈ S_seq n}
        (fun x ↦ Metric.ball x r_b) := by
      intro x hx y hy hxy
      change Disjoint (Metric.ball x r_b) (Metric.ball y r_b)
      rw [Set.disjoint_left]; intro z hzx hzy
      have hsep := (hS_inv n).2 x hx y hy hxy
      have htri : dist x y ≤ dist x z + dist z y := dist_triangle x z y
      have hzx' : dist x z < r_b := by simpa [Metric.mem_ball, dist_comm] using hzx
      have hzy' : dist z y < r_b := by simpa [Metric.mem_ball] using hzy
      dsimp [ρ, r_b] at hsep hzx' hzy'; linarith
    have hsub : (⋃ x ∈ S_seq n, Metric.ball x r_b) ⊆
        Metric.ball (0 : EuclideanSpace ℝ (Fin D)) d := by
      intro z hz; rcases mem_iUnion₂.mp hz with ⟨x, hx, hzx⟩
      have hx_norm : ‖x‖ ≤ d - δ / 4 := by
        simpa [B_tgt, mem_closedBall] using (hS_inv n).1 x hx
      have hzx_norm : ‖z - x‖ < r_b := by simpa [Metric.mem_ball, dist_eq_norm] using hzx
      rw [Metric.mem_ball, dist_zero_right]
      have htri : ‖z‖ ≤ ‖x‖ + ‖z - x‖ := by
        conv_lhs => rw [show z = x + (z - x) by abel]
        exact norm_add_le x (z - x)
      dsimp [r_b] at hzx_norm; linarith
    have hmeas_union : (∑ x ∈ S_seq n, volume (Metric.ball x r_b)) ≤
        volume (Metric.ball (0 : EuclideanSpace ℝ (Fin D)) d) := by
      rw [← measure_biUnion_finset (fun x hx y hy hxy ↦ hdisj hx hy hxy)
        (fun _ _ ↦ measurableSet_ball)]
      exact measure_mono hsub
    have hball_eq : ∀ x : EuclideanSpace ℝ (Fin D),
        volume (Metric.ball x r_b) = ENNReal.ofReal r_b ^ D *
          volume (Metric.ball (0 : EuclideanSpace ℝ (Fin D)) 1) := fun x ↦ by
      rw [Measure.addHaar_ball volume x hr_pos.le, finrank_euclideanSpace_fin,
        ENNReal.ofReal_pow hr_pos.le]
    have hball_d : volume (Metric.ball (0 : EuclideanSpace ℝ (Fin D)) d) =
        ENNReal.ofReal d ^ D * volume (Metric.ball (0 : EuclideanSpace ℝ (Fin D)) 1) := by
      rw [Measure.addHaar_ball volume 0 hd.le, finrank_euclideanSpace_fin,
        ENNReal.ofReal_pow hd.le]
    simp_rw [hball_eq, Finset.sum_const, nsmul_eq_mul, hball_d] at hmeas_union
    rw [← mul_assoc] at hmeas_union
    have hv_pos : 0 < volume (Metric.ball (0 : EuclideanSpace ℝ (Fin D)) 1) :=
      Metric.measure_ball_pos volume 0 zero_lt_one
    have hv_ne_top : volume (Metric.ball (0 : EuclideanSpace ℝ (Fin D)) 1) ≠ ⊤ :=
      Metric.isBounded_ball.measure_lt_top.ne
    have hmul_le : ((S_seq n).card : ℝ≥0∞) * ENNReal.ofReal r_b ^ D ≤ ENNReal.ofReal d ^ D :=
      (ENNReal.mul_le_mul_iff_left hv_pos.ne' hv_ne_top).mp hmeas_union
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_pow hr_pos.le, ← ENNReal.ofReal_pow hd.le,
      ← ENNReal.ofReal_mul (Nat.cast_nonneg _),
      ENNReal.ofReal_le_ofReal_iff (pow_nonneg hd.le _)] at hmul_le
    rw [div_pow, le_div_iff₀ (pow_pos hδ0 _)]
    calc ((S_seq n).card : ℝ) * δ ^ D
        = ((S_seq n).card : ℝ) * r_b ^ D * (4 : ℝ) ^ D := by
            dsimp [r_b]
            rw [div_pow, mul_assoc _ (δ ^ D / 4 ^ D), div_mul_cancel₀ _ (by positivity)]
      _ ≤ d ^ D * (4 : ℝ) ^ D := mul_le_mul_of_nonneg_right hmul_le (by positivity)
      _ = (4 * d) ^ D := by ring
  have hterm : ¬ ∃ x ∈ B_tgt, ∀ y ∈ S_seq M, ρ ≤ dist x y := by
    intro h_ex
    have hcard_eq : ∀ k ≤ M, (S_seq k).card = k := by
      intro k hk; induction k with
      | zero => simp [S_seq]
      | succ k ih =>
        have hk_step : ∃ x ∈ B_tgt, ∀ y ∈ S_seq k, ρ ≤ dist x y := by
          obtain ⟨x, hxB, hx_sep⟩ := h_ex
          refine ⟨x, hxB, fun y hy ↦ hx_sep y ?_⟩
          have hmono : ∀ a b : ℕ, a ≤ b → S_seq a ⊆ S_seq b := fun a b hab ↦ by
            induction hab with
            | refl => exact Subset.rfl
            | step _ ih_m =>
              intro u hu; dsimp [S_seq, step]; split_ifs
              · exact Finset.mem_insert_of_mem (ih_m hu)
              · exact ih_m hu
          exact hmono k M (Nat.le_of_succ_le hk) hy
        dsimp [S_seq, step]; split_ifs with h_eq
        · have hnot_mem : Classical.choose h_eq ∉ S_seq k := fun hmem ↦ by
            have := (Classical.choose_spec h_eq).2 _ hmem; simp at this; linarith
          rw [Finset.card_insert_of_notMem hnot_mem, ih (Nat.le_of_succ_le hk)]
        · exact absurd hk_step h_eq
    have hM_le := hvol_bound M
    rw [hcard_eq M le_rfl] at hM_le
    have hM_gt : (4 * d / δ) ^ D < (M : ℝ) := by
      dsimp [M]; push_cast; exact Nat.lt_floor_add_one _
    linarith
  refine ⟨S_seq M, (hS_inv M).1, fun z hz ↦ ?_⟩
  have hz_norm : ‖z‖ < d := by simpa [Metric.mem_ball] using hz
  by_cases hz_in : ‖z‖ ≤ d - δ / 4
  · have hnot_all : ¬ ∀ y ∈ S_seq M, ρ ≤ dist z y := fun hall ↦
      hterm ⟨z, mem_closedBall.mpr (by simpa [dist_zero_right] using hz_in), hall⟩
    push Not at hnot_all; obtain ⟨x, hx, hzx⟩ := hnot_all
    exact ⟨x, hx, by dsimp [ρ] at hzx; linarith⟩
  · push Not at hz_in
    have hz_pos : 0 < ‖z‖ := by linarith
    let z' : EuclideanSpace ℝ (Fin D) := ((d - δ / 4) / ‖z‖) • z
    have hz'_norm : ‖z'‖ = d - δ / 4 := by
      dsimp [z']; rw [norm_smul, Real.norm_of_nonneg (div_nonneg (by linarith) hz_pos.le),
        div_mul_cancel₀ _ hz_pos.ne']
    have hnot_all : ¬ ∀ y ∈ S_seq M, ρ ≤ dist z' y := fun hall ↦
      hterm ⟨z', mem_closedBall.mpr (by simpa [dist_zero_right] using hz'_norm.le), hall⟩
    push Not at hnot_all; obtain ⟨x, hx, hz'x⟩ := hnot_all
    have hzz' : dist z z' ≤ δ / 4 := by
      rw [dist_eq_norm]
      have hsub : z - z' = (1 - (d - δ / 4) / ‖z‖) • z := by dsimp [z']; module
      rw [hsub, norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr ((div_le_one hz_pos).mpr hz_in.le)),
        sub_mul, one_mul, div_mul_cancel₀ _ hz_pos.ne']
      linarith
    refine ⟨x, hx, ?_⟩
    have htri : dist z x ≤ dist z z' + dist z' x := dist_triangle z z' x
    dsimp [ρ] at hz'x; linarith

/-- **Proposition 4.10**: if
$\mathbb{P}(\mathcal{R}_\lambda(1) \ge d) \ge p > 0$ for all $\lambda \ge \lambda_0$, then
$\mathcal{T}_\lambda(1) \cap B(0, d) \to B(0, d)$ in probability as $\lambda \to \infty$ with
respect to the Hausdorff distance. -/
theorem tendsto_prob_hausdorffDist_yuleTreeSet_inter_ball (D : ℕ) [NeZero D]
    {d p lam₀ : ℝ} (hd : 0 < d) (hp : 0 < p) (hlam₀ : 0 < lam₀)
    (hprob : ∀ lam ≥ lam₀, p ≤ (yuleMeasure D lam).real {ω | d ≤ yuleTreeRadius 1 ω}) :
    ∀ δ : ℝ, 0 < δ →
      Tendsto (fun lam : ℝ ↦ (yuleMeasure D lam).real
        {ω | δ < Metric.hausdorffDist
          (yuleTreeSet 0 1 ω ∩ Metric.ball (0 : EuclideanSpace ℝ (Fin D)) d)
          (Metric.ball (0 : EuclideanSpace ℝ (Fin D)) d)}) atTop (𝓝 0) := by
  intro δ hδ
  by_cases hdδ : d ≤ δ
  · have hev : ∀ᶠ lam : ℝ in atTop,
        (yuleMeasure D lam).real {ω | δ < Metric.hausdorffDist
          (yuleTreeSet 0 1 ω ∩ Metric.ball (0 : EuclideanSpace ℝ (Fin D)) d)
          (Metric.ball (0 : EuclideanSpace ℝ (Fin D)) d)} = 0 := by
      refine Eventually.of_forall fun lam ↦ ?_
      have hempty : {ω : YuleSampleSpace D | δ < Metric.hausdorffDist
          (yuleTreeSet 0 1 ω ∩ Metric.ball (0 : EuclideanSpace ℝ (Fin D)) d)
          (Metric.ball (0 : EuclideanSpace ℝ (Fin D)) d)} = ∅ := by
        ext ω; simp only [Set.mem_ofPred_eq, mem_empty_iff_false, iff_false, not_lt]
        refine (Metric.hausdorffDist_le_of_mem_dist (r := d) hd.le ?_ ?_).trans hdδ
        · intro x hx; exact ⟨x, hx.2, by simp [hd.le]⟩
        · intro z hz; refine ⟨0, ⟨mem_yuleTreeSet_self 0 1 ω, Metric.mem_ball_self hd⟩, ?_⟩
          have hz' : dist z 0 < d := by simpa using hz
          exact hz'.le
      rw [hempty, measureReal_empty]
    exact tendsto_const_nhds.congr' (hev.mono fun _ h ↦ h.symm)
  push Not at hdδ
  obtain ⟨X, hX_ball, hX_cov⟩ := exists_closedBall_finset_net D hd hδ hdδ
  have hX_diam : ∀ x : X, ∃ lamDiam > 0, ∀ lam ≥ lamDiam,
      1 - 2 * Real.exp (-(1 / 2) * lam * min (d - ‖x.1‖) (1 / 100) / 4) ≤
        (yuleMeasure D lam).real {ω | Metric.infDist x.1 (yuleTreeSet 0 1 ω) ≤ δ / 8} := by
    intro x
    have hx_norm : ‖x.1‖ ≤ d - δ / 4 := by simpa [mem_closedBall] using hX_ball x.1 x.2
    have hxr : ‖x.1‖ + δ / 8 < d := by linarith
    obtain ⟨lamDiam, hlamDiam_pos, hlamDiam⟩ :=
      exists_lambda_prob_infDist_yuleTreeSet_le_sub D hd hp hlam₀ hprob (by positivity : 0 < δ / 8)
        hxr ⟨(by norm_num : (0 : ℝ) < 1 / 2), (by norm_num : (1 / 2 : ℝ) < 1)⟩ zero_lt_one
    refine ⟨lamDiam, hlamDiam_pos, fun lam hlam ↦ ?_⟩
    have h1 := hlamDiam lam hlam
    have h2 :
        (1 + (1 : ℝ)) * Real.exp (-(1 - (1 / 2 : ℝ)) * lam * min (d - ‖x.1‖) (1 / 100) / 4) =
          2 * Real.exp (-(1 / 2) * lam * min (d - ‖x.1‖) (1 / 100) / 4) := by
      norm_num
    linarith
  choose lamX hlamX_pos hlamX using hX_diam
  let L0 : ℝ := Finset.univ.sup'
    (by
      have hne : X.Nonempty := by
        obtain ⟨x, hx, _⟩ := hX_cov 0 (Metric.mem_ball_self hd)
        exact ⟨x, hx⟩
      exact Finset.univ_nonempty_iff.mpr hne.coe_sort)
    lamX
  have hsub_bad : ∀ ω : YuleSampleSpace D,
      δ < Metric.hausdorffDist
        (yuleTreeSet 0 1 ω ∩ Metric.ball (0 : EuclideanSpace ℝ (Fin D)) d)
        (Metric.ball (0 : EuclideanSpace ℝ (Fin D)) d) →
      ∃ x ∈ X, δ / 8 < Metric.infDist x (yuleTreeSet 0 1 ω) := by
    intro ω hdist_gt; by_contra hall; push Not at hall
    have hle_δ : Metric.hausdorffDist
        (yuleTreeSet 0 1 ω ∩ Metric.ball (0 : EuclideanSpace ℝ (Fin D)) d)
        (Metric.ball (0 : EuclideanSpace ℝ (Fin D)) d) ≤ δ := by
      refine Metric.hausdorffDist_le_of_mem_dist hδ.le ?_ ?_
      · intro x hx; exact ⟨x, hx.2, by simp [hδ.le]⟩
      · intro z hz
        obtain ⟨x, hxX, hzx⟩ := hX_cov z hz
        have hinf_le : Metric.infDist x (yuleTreeSet 0 1 ω) ≤ δ / 8 := hall x hxX
        obtain ⟨w, hw_cl, hxw⟩ := (yuleTreeCompact 0 1 ω).isCompact.exists_infDist_eq_dist
          (yuleTreeCompact 0 1 ω).nonempty x
        have hxw' : dist x w ≤ δ / 8 := by
          rw [← hxw]
          have hcl : Metric.infDist x ((yuleTreeCompact 0 1 ω : NonemptyCompacts _) : Set _) =
              Metric.infDist x (yuleTreeSet 0 1 ω) := Metric.infDist_closure
          rwa [hcl]
        obtain ⟨w', hw'_tree, hww'⟩ := Metric.mem_closure_iff.mp hw_cl (δ / 8) (by positivity)
        have hxw'_lt : dist x w' < δ / 4 := by
          have := dist_triangle x w w'; linarith
        have hx_norm : ‖x‖ ≤ d - δ / 4 := by simpa [mem_closedBall] using hX_ball x hxX
        have hw'_ball : w' ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin D)) d := by
          rw [Metric.mem_ball, dist_zero_right]
          have htri : ‖w'‖ ≤ ‖x‖ + dist x w' := by
            conv_lhs => rw [show w' = x + (w' - x) by abel]
            exact (norm_add_le x (w' - x)).trans (by rw [dist_eq_norm, norm_sub_rev])
          linarith
        refine ⟨w', ⟨hw'_tree, hw'_ball⟩, ?_⟩
        have := dist_triangle z x w'; linarith
    linarith
  have hterm_tend : ∀ x : X, Tendsto (fun lam : ℝ ↦
      2 * Real.exp (-(1 / 2) * lam * min (d - ‖x.1‖) (1 / 100) / 4)) atTop (𝓝 0) := by
    intro x
    rw [show (0 : ℝ) = 2 * 0 by ring]
    refine tendsto_const_nhds.mul (Real.tendsto_exp_atBot.comp ?_)
    have hmin_pos : 0 < min (d - ‖x.1‖) (1 / 100) := by
      have hx_norm : ‖x.1‖ ≤ d - δ / 4 := by simpa [mem_closedBall] using hX_ball x.1 x.2
      exact lt_min (by linarith) (by norm_num)
    have hcoeff_pos : 0 < (1 / 2) * min (d - ‖x.1‖) (1 / 100) / 4 := by positivity
    have hlin : Tendsto (fun lam : ℝ ↦
        -((1 / 2) * min (d - ‖x.1‖) (1 / 100) / 4 * lam)) atTop atBot :=
      tendsto_neg_atTop_atBot.comp (tendsto_id.const_mul_atTop hcoeff_pos)
    exact hlin.congr fun lam ↦ by ring
  have hsum_tend : Tendsto (fun lam : ℝ ↦ ∑ x : X,
      2 * Real.exp (-(1 / 2) * lam * min (d - ‖x.1‖) (1 / 100) / 4)) atTop (𝓝 0) := by
    induction (Finset.univ : Finset X) using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      simp_rw [Finset.sum_insert ha]
      simpa only [add_zero] using (hterm_tend a).add ih
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    tendsto_const_nhds hsum_tend (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_
  filter_upwards [eventually_ge_atTop L0] with lam hlam
  let P := yuleMeasure D lam
  have _ : IsProbabilityMeasure P := inferInstance
  calc P.real {ω | δ < Metric.hausdorffDist
        (yuleTreeSet 0 1 ω ∩ Metric.ball (0 : EuclideanSpace ℝ (Fin D)) d)
        (Metric.ball (0 : EuclideanSpace ℝ (Fin D)) d)}
      ≤ P.real (⋃ x : X, {ω | δ / 8 < Metric.infDist x.1 (yuleTreeSet 0 1 ω)}) := by
        refine measureReal_mono fun ω h ↦ ?_
        obtain ⟨x, hxX, hgt⟩ := hsub_bad ω h
        exact mem_iUnion.mpr ⟨⟨x, hxX⟩, hgt⟩
    _ ≤ ∑ x : X, P.real {ω | δ / 8 < Metric.infDist x.1 (yuleTreeSet 0 1 ω)} :=
        measureReal_iUnion_fintype_le _
    _ ≤ ∑ x : X, 2 * Real.exp (-(1 / 2) * lam * min (d - ‖x.1‖) (1 / 100) / 4) := by
        refine Finset.sum_le_sum fun x _ ↦ ?_
        have hlam_x : lamX x ≤ lam := (Finset.le_sup' lamX (Finset.mem_univ x)).trans hlam
        have hhit_x := hlamX x lam hlam_x
        have hmeas_x : MeasurableSet
            {ω : YuleSampleSpace D | Metric.infDist x.1 (yuleTreeSet 0 1 ω) ≤ δ / 8} :=
          measurableSet_le (measurable_infDist_yuleTreeSet_origin D x.1 1) measurable_const
        have hcompl_x := probReal_add_probReal_compl (μ := yuleMeasure D lam) hmeas_x
        have hcompl_eq :
            {ω : YuleSampleSpace D | Metric.infDist x.1 (yuleTreeSet 0 1 ω) ≤ δ / 8}ᶜ =
            {ω | δ / 8 < Metric.infDist x.1 (yuleTreeSet 0 1 ω)} := by ext ω; simp
        rw [hcompl_eq] at hcompl_x
        dsimp [P]
        linarith

/-- **Lemma 4.11**: if
$\mathbb{P}(\mathcal{R}_\lambda(1) \ge d) \ge p > 0$ for all $\lambda \ge \lambda_0$, then for
every $\lambda > 0$, $C > 8 d^2$, $a \in (0, 1)$, and $\delta > 0$, there exists
$t_* > 0$ such that
$\mathbb{P}(\exists x \in B(0, t d) : \mathrm{dist}(\mathcal{T}_\lambda(t), x) > \delta t) \le
C \delta^{-2\mathfrak{D}} e^{-\frac{1 - a}{16} \lambda \delta t}$ for all $t \ge t_*$. -/
theorem exists_time_prob_exists_ball_infDist_gt (D : ℕ) [NeZero D]
    {d p lam₀ lam C a δ : ℝ} (hd : 0 < d) (hp : 0 < p) (hlam₀ : 0 < lam₀)
    (hprob : ∀ lam' ≥ lam₀, p ≤ (yuleMeasure D lam').real {ω | d ≤ yuleTreeRadius 1 ω})
    (hlam : 0 < lam) (hC : 8 * d ^ 2 < C) (ha : a ∈ Set.Ioo (0 : ℝ) 1)
    (hδ : 0 < δ) :
    ∃ tStar > 0, ∀ t ≥ tStar,
      (yuleMeasure D lam).real
        {ω | ∃ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin D)) (t * d),
          δ * t < Metric.infDist x (yuleTreeSet 0 t ω)} ≤
        C * δ ^ (-(2 * (D : ℝ))) * Real.exp (-((1 - a) / 16) * lam * δ * t) := by
  have hC_pos : 0 < C := lt_of_le_of_lt (by positivity) hC
  by_cases hdδ : d ≤ δ
  · refine ⟨1, zero_lt_one, fun t ht ↦ ?_⟩
    have ht_pos : 0 < t := zero_lt_one.trans_le ht
    have hempty : {ω : YuleSampleSpace D |
        ∃ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin D)) (t * d),
          δ * t < Metric.infDist x (yuleTreeSet 0 t ω)} = ∅ := by
      ext ω; simp only [Set.mem_ofPred_eq, mem_empty_iff_false, iff_false, not_exists, not_and,
        not_lt]
      intro x hx
      have hx_norm : ‖x‖ < t * d := by simpa [Metric.mem_ball] using hx
      refine (Metric.infDist_le_dist_of_mem (mem_yuleTreeSet_self 0 t ω)).trans ?_
      rw [dist_zero_right]; nlinarith
    rw [hempty, measureReal_empty]
    exact mul_nonneg (mul_nonneg hC_pos.le (Real.rpow_nonneg hδ.le _)) (Real.exp_nonneg _)
  push Not at hdδ
  obtain ⟨X, hX_ball, hX_cov⟩ := exists_closedBall_finset_net D hd hδ hdδ
  let a' : ℝ := a / 2
  have ha' : a' ∈ Set.Ioo (0 : ℝ) 1 :=
    ⟨by dsimp [a']; linarith [ha.1], by dsimp [a']; linarith [ha.2]⟩
  have hX_diam : ∀ x : X, ∃ lamDiam > 0, ∀ lam' ≥ lamDiam,
      1 - 2 * Real.exp (-(1 - a') * lam' * (δ / 4) / 4) ≤
        (yuleMeasure D lam').real {ω | Metric.infDist x.1 (yuleTreeSet 0 1 ω) ≤ δ / 8} := by
    intro x
    have hx_norm : ‖x.1‖ ≤ d - δ / 4 := by simpa [mem_closedBall] using hX_ball x.1 x.2
    obtain ⟨lamDiam, hlamDiam_pos, hlamDiam⟩ :=
      exists_lambda_prob_infDist_yuleTreeSet_le_sub_of_le D hd hp hlam₀ hprob
        (by positivity : 0 < δ / 8) (by positivity : 0 < δ / 4) (by linarith : δ / 4 ≤ d - ‖x.1‖)
        ha' zero_lt_one
    refine ⟨lamDiam, hlamDiam_pos, fun lam' hlam' ↦ ?_⟩
    have h1 := hlamDiam lam' hlam'
    linarith
  choose lamX hlamX_pos hlamX using hX_diam
  let L0 : ℝ := Finset.univ.sup'
    (by
      have hne : X.Nonempty := by
        obtain ⟨x, hx, _⟩ := hX_cov 0 (Metric.mem_ball_self hd)
        exact ⟨x, hx⟩
      exact Finset.univ_nonempty_iff.mpr hne.coe_sort)
    lamX
  let B_const : ℝ := (X.card : ℝ) * 2 / (C * δ ^ (-(2 * (D : ℝ))))
  let c_gap : ℝ := a / 32 * lam * δ
  have hc_gap_pos : 0 < c_gap := by dsimp [c_gap]; have := ha.1; positivity
  let t_absorb : ℝ := max 1 (Real.log (max 1 B_const) / c_gap)
  refine ⟨max (L0 / lam) t_absorb, by positivity, fun t ht ↦ ?_⟩
  have ht_pos : 0 < t := lt_of_lt_of_le (by positivity) ht
  have hlamt_ge : L0 ≤ lam * t :=
    ((div_le_iff₀ hlam).mp ((le_max_left _ _).trans ht)).trans_eq (mul_comm _ _)
  have hscale_ev :
      {ω : YuleSampleSpace D |
        ∃ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin D)) (t * d),
          δ * t < Metric.infDist x (yuleTreeSet 0 t ω)} ⊆
      (scaleYuleSample t) ⁻¹'
        {ω' | ∃ y ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin D)) d,
          δ < Metric.infDist y (yuleTreeSet 0 1 ω')} := by
    intro ω ⟨x, hx, hgt⟩
    simp only [mem_preimage, Set.mem_ofPred_eq]
    refine ⟨t⁻¹ • x, ?_, ?_⟩
    · rw [Metric.mem_ball, dist_zero_right, norm_smul,
        Real.norm_of_nonneg (inv_nonneg.mpr ht_pos.le)]
      have hx' : ‖x‖ < t * d := by simpa [Metric.mem_ball] using hx
      rw [inv_mul_lt_iff₀ ht_pos]; exact hx'
    · have htree_sc : yuleTreeSet 0 1 (scaleYuleSample t ω) =
          (fun z : EuclideanSpace ℝ (Fin D) ↦ t⁻¹ • z) '' yuleTreeSet 0 t ω := by
        have h1 := yuleTreeSet_scaleYuleSample (0 : EuclideanSpace ℝ (Fin D)) t ht_pos ω
        simpa [div_self ht_pos.ne'] using h1
      rw [htree_sc]
      have hinf_sc : Metric.infDist (t⁻¹ • x)
          ((fun z : EuclideanSpace ℝ (Fin D) ↦ t⁻¹ • z) '' yuleTreeSet 0 t ω) =
          t⁻¹ * Metric.infDist x (yuleTreeSet 0 t ω) := by
        change (Metric.infEDist (t⁻¹ • x)
            ((fun z : EuclideanSpace ℝ (Fin D) ↦ t⁻¹ • z) '' yuleTreeSet 0 t ω)).toReal =
          t⁻¹ * (Metric.infEDist x (yuleTreeSet 0 t ω)).toReal
        have ht_inv_eq : t⁻¹ = (ENNReal.ofReal t⁻¹).toReal :=
          (ENNReal.toReal_ofReal (inv_nonneg.mpr ht_pos.le)).symm
        conv_rhs => rw [ht_inv_eq, ← ENNReal.toReal_mul]
        congr 1; simp only [Metric.infEDist, iInf_image]; apply le_antisymm
        · rw [← ENNReal.mul_le_mul_iff_left
            (ENNReal.ofReal_pos.mpr ht_pos).ne' ENNReal.ofReal_ne_top]
          rw [mul_assoc, mul_left_comm (ENNReal.ofReal t⁻¹),
            ← ENNReal.ofReal_mul (inv_nonneg.mpr ht_pos.le),
            inv_mul_cancel₀ ht_pos.ne', ENNReal.ofReal_one, mul_one]
          apply le_iInf₂; intro z hz
          have hstep : edist (t⁻¹ • x) (t⁻¹ • z) * ENNReal.ofReal t = edist x z := by
            rw [eDist_eq_eNorm_sub, eDist_eq_eNorm_sub, ← smul_sub,
              eNorm_smul, Real.eNorm_eq_ofReal (inv_nonneg.mpr ht_pos.le),
              mul_comm (ENNReal.ofReal t⁻¹), mul_assoc,
              ← ENNReal.ofReal_mul (inv_nonneg.mpr ht_pos.le), inv_mul_cancel₀ ht_pos.ne',
              ENNReal.ofReal_one, mul_one]
          exact (mul_le_mul_of_nonneg_right (iInf₂_le z hz) zero_le).trans (le_of_eq hstep)
        · refine le_iInf₂ fun (z : EuclideanSpace ℝ (Fin D)) hz ↦ ?_
          refine (mul_le_mul_of_nonneg_left (iInf₂_le z hz) zero_le).trans (le_of_eq ?_)
          rw [eDist_eq_eNorm_sub, eDist_eq_eNorm_sub, ← smul_sub,
            eNorm_smul, Real.eNorm_eq_ofReal (inv_nonneg.mpr ht_pos.le)]
      rw [hinf_sc]
      exact (lt_inv_mul_iff₀ ht_pos).mpr (by linarith)
  have hsub_net :
      {ω' : YuleSampleSpace D |
        ∃ y ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin D)) d,
          δ < Metric.infDist y (yuleTreeSet 0 1 ω')} ⊆
      ⋃ x : X, {ω' | δ / 8 < Metric.infDist x.1 (yuleTreeSet 0 1 ω')} := by
    intro ω' ⟨y, hy, hgt⟩
    obtain ⟨x, hxX, hyx⟩ := hX_cov y hy
    have htri : Metric.infDist y (yuleTreeSet 0 1 ω') ≤
        Metric.infDist x (yuleTreeSet 0 1 ω') + dist y x :=
      Metric.infDist_le_infDist_add_dist
    refine mem_iUnion.mpr ⟨⟨x, hxX⟩, ?_⟩
    simp only [Set.mem_ofPred_eq]; linarith [hyx, htri, hδ]
  have hmeas_net : ∀ x : X, MeasurableSet
      {ω' : YuleSampleSpace D | δ / 8 < Metric.infDist x.1 (yuleTreeSet 0 1 ω')} := fun x ↦
    measurableSet_lt measurable_const (measurable_infDist_yuleTreeSet_origin D x.1 1)
  let P_t := yuleMeasure D (lam * t)
  have _ : IsProbabilityMeasure P_t := inferInstance
  have hPt_bound :
      P_t.real (⋃ x : X, {ω' | δ / 8 < Metric.infDist x.1 (yuleTreeSet 0 1 ω')}) ≤
        (X.card : ℝ) * 2 * Real.exp (-((1 - a') / 16) * lam * δ * t) := by
    calc P_t.real (⋃ x : X, {ω' | δ / 8 < Metric.infDist x.1 (yuleTreeSet 0 1 ω')})
        ≤ ∑ x : X, P_t.real {ω' | δ / 8 < Metric.infDist x.1 (yuleTreeSet 0 1 ω')} :=
          measureReal_iUnion_fintype_le _
      _ ≤ ∑ _x : X, 2 * Real.exp (-((1 - a') / 16) * lam * δ * t) := by
          refine Finset.sum_le_sum fun x _ ↦ ?_
          have hlam_x : lamX x ≤ lam * t :=
            (Finset.le_sup' lamX (Finset.mem_univ x)).trans hlamt_ge
          have hhit_x := hlamX x (lam * t) hlam_x
          have hexp_eq :
              Real.exp (-(1 - a') * (lam * t) * (δ / 4) / 4) =
                Real.exp (-((1 - a') / 16) * lam * δ * t) := by
            congr 1; ring
          rw [hexp_eq] at hhit_x
          have hmeas_x : MeasurableSet
              {ω' : YuleSampleSpace D | Metric.infDist x.1 (yuleTreeSet 0 1 ω') ≤ δ / 8} :=
            measurableSet_le (measurable_infDist_yuleTreeSet_origin D x.1 1) measurable_const
          have hcompl_x := probReal_add_probReal_compl (μ := yuleMeasure D (lam * t)) hmeas_x
          have hcompl_eq :
              {ω' : YuleSampleSpace D | Metric.infDist x.1 (yuleTreeSet 0 1 ω') ≤ δ / 8}ᶜ =
              {ω' | δ / 8 < Metric.infDist x.1 (yuleTreeSet 0 1 ω')} := by ext ω'; simp
          rw [hcompl_eq] at hcompl_x
          dsimp [P_t]
          linarith
      _ = (X.card : ℝ) * 2 * Real.exp (-((1 - a') / 16) * lam * δ * t) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul]; ring
  have habsorb :
      (X.card : ℝ) * 2 * Real.exp (-((1 - a') / 16) * lam * δ * t) ≤
        C * δ ^ (-(2 * (D : ℝ))) * Real.exp (-((1 - a) / 16) * lam * δ * t) := by
    have hsplit_exp :
        Real.exp (-((1 - a') / 16) * lam * δ * t) =
          Real.exp (-c_gap * t) * Real.exp (-((1 - a) / 16) * lam * δ * t) := by
      rw [← Real.exp_add]; congr 1; dsimp [a', c_gap]; ring
    rw [hsplit_exp, ← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ (Real.exp_nonneg _)
    have hlog_b : Real.log (max 1 B_const) ≤ c_gap * t := by
      have h1 := (div_le_iff₀ hc_gap_pos).mp
        ((le_max_right _ _).trans ((le_max_right _ _).trans ht))
      linarith [mul_comm t c_gap]
    have hexp_b : Real.exp (-c_gap * t) ≤ (max 1 B_const)⁻¹ := by
      rw [show -c_gap * t = -(c_gap * t) by ring, Real.exp_neg,
        inv_le_inv₀ (Real.exp_pos _) (by positivity),
        ← Real.exp_log (by positivity : 0 < max 1 B_const)]
      exact Real.exp_le_exp.mpr hlog_b
    have hcard_ne : (X.card : ℝ) ≠ 0 := by
      have hne : X.Nonempty := by
        obtain ⟨x, hx, _⟩ := hX_cov 0 (Metric.mem_ball_self hd); exact ⟨x, hx⟩
      exact Nat.cast_ne_zero.mpr (Finset.card_ne_zero.mpr hne)
    calc (X.card : ℝ) * 2 * Real.exp (-c_gap * t)
        ≤ (X.card : ℝ) * 2 * (max 1 B_const)⁻¹ :=
          mul_le_mul_of_nonneg_left hexp_b (by positivity)
      _ ≤ (X.card : ℝ) * 2 * B_const⁻¹ := by
          have hB_pos : 0 < B_const := by dsimp [B_const]; positivity
          exact mul_le_mul_of_nonneg_left
            (inv_anti₀ hB_pos (le_max_right 1 B_const)) (by positivity)
      _ = C * δ ^ (-(2 * (D : ℝ))) := by
          dsimp [B_const]; rw [inv_div]; field_simp [hcard_ne]
  have hmp := measurePreserving_scaleYuleSample D hlam.le ht_pos
  have hmap_eq : (yuleMeasure D lam).real
      ((scaleYuleSample t) ⁻¹' (⋃ x : X, {ω' | δ / 8 < Metric.infDist x.1 (yuleTreeSet 0 1 ω')})) =
      P_t.real (⋃ x : X, {ω' | δ / 8 < Metric.infDist x.1 (yuleTreeSet 0 1 ω')}) := by
    rw [← map_measureReal_apply (measurable_scaleYuleSample t)
      (MeasurableSet.iUnion hmeas_net), hmp.map_eq]
  exact ((measureReal_mono (hscale_ev.trans (Set.preimage_mono hsub_net))).trans hmap_eq.le).trans
    (hPt_bound.trans habsorb)

private lemma exists_radius_lower_bound_sub_half (D : ℕ) [NeZero D] {ε : ℝ}
    (hε0 : 0 < ε) (_hε_half : ε < 1 / 2) :
    ∃ lam₀ > 0, ∀ lam ≥ lam₀,
      (1 / 2 : ℝ) ≤ (yuleMeasure D lam).real {ω | 1 / 2 - ε ≤ yuleTreeRadius 1 ω} := by
  obtain ⟨lam₁, hlam₁_pos, hlam₁⟩ :=
    exists_lambda_prob_yuleTreeRadius_le_half_sub D zero_lt_one hε0
  refine ⟨max lam₁ (Real.log 4 / ε), by positivity, fun lam hlam ↦ ?_⟩
  have hupper := hlam₁ lam ((le_max_left _ _).trans hlam)
  have hlog : Real.log 4 ≤ ε * lam := by
    have h1 := (div_le_iff₀ hε0).mp ((le_max_right _ _).trans hlam)
    linarith [mul_comm lam ε]
  have hexp_le : 2 * Real.exp (-ε * lam) ≤ 1 / 2 := by
    have h1 : Real.exp (-ε * lam) ≤ 1 / 4 := by
      rw [show -ε * lam = -(ε * lam) by ring, Real.exp_neg,
        inv_le_comm₀ (Real.exp_pos _) (by norm_num), show (1 / 4 : ℝ)⁻¹ = 4 by norm_num]
      calc (4 : ℝ) = Real.exp (Real.log 4) := (Real.exp_log (by norm_num)).symm
        _ ≤ Real.exp (ε * lam) := Real.exp_le_exp.mpr hlog
    linarith
  have huniv : (yuleMeasure D lam).real
      ({ω | yuleTreeRadius 1 ω ≤ 1 / 2 - ε} ∪ {ω | 1 / 2 - ε ≤ yuleTreeRadius 1 ω}) = 1 := by
    have heq : {ω : YuleSampleSpace D | yuleTreeRadius 1 ω ≤ 1 / 2 - ε} ∪
        {ω | 1 / 2 - ε ≤ yuleTreeRadius 1 ω} = Set.univ := by
      ext ω; simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_univ, iff_true]
      exact le_total _ _
    rw [heq, probReal_univ]
  have hu := measureReal_union_le (μ := yuleMeasure D lam)
    {ω | yuleTreeRadius 1 ω ≤ 1 / 2 - ε} {ω | 1 / 2 - ε ≤ yuleTreeRadius 1 ω}
  let p1 := (yuleMeasure D lam).real {ω | yuleTreeRadius 1 ω ≤ 1 / 2 - ε}
  let p2 := (yuleMeasure D lam).real {ω | 1 / 2 - ε ≤ yuleTreeRadius 1 ω}
  have hupper' : p1 ≤ 2 * Real.exp (-ε * lam) := by
    have h2 : (1 + (1 : ℝ)) * Real.exp (-ε * lam) = 2 * Real.exp (-ε * lam) := by norm_num
    linarith [show p1 ≤ (1 + 1) * Real.exp (-ε * lam) from hupper]
  have hu_le : 1 ≤ p1 + p2 := huniv ▸ hu
  change 1 / 2 ≤ p2
  linarith

/-- **Theorem 1.2**: for `D ≥ 1`,
1. $\mathcal{T}_\lambda(1) \cap B(0, 1/2) \to B(0, 1/2)$ in probability with respect to the
   Hausdorff distance as $\lambda \to \infty$;
2. For every $\lambda > 0$, $C > 2$, $a \in (0, 1)$, and $\delta > 0$, there exists
   $t_* > 0$ such that
   $\mathbb{P}(\exists x \in B(0, t/2) : \mathrm{dist}(\mathcal{T}_\lambda(t), x) > \delta t) \le
   C \delta^{-2\mathfrak{D}} e^{-\frac{1 - a}{16} \lambda \delta t}$ for all $t \ge t_*$. -/
theorem thm_main_result_1 (D : ℕ) [NeZero D] :
    (∀ δ : ℝ, 0 < δ →
      Tendsto (fun lam : ℝ ↦ (yuleMeasure D lam).real
        {ω | δ < Metric.hausdorffDist
          (yuleTreeSet 0 1 ω ∩ Metric.ball (0 : EuclideanSpace ℝ (Fin D)) (1 / 2))
          (Metric.ball (0 : EuclideanSpace ℝ (Fin D)) (1 / 2))}) atTop (𝓝 0)) ∧
    (∀ {lam C a δ : ℝ}, 0 < lam → 2 < C → a ∈ Set.Ioo (0 : ℝ) 1 → 0 < δ →
      ∃ tStar > 0, ∀ t ≥ tStar,
        (yuleMeasure D lam).real
          {ω | ∃ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin D)) (t * (1 / 2)),
            δ * t < Metric.infDist x (yuleTreeSet 0 t ω)} ≤
          C * δ ^ (-(2 * (D : ℝ))) * Real.exp (-((1 - a) / 16) * lam * δ * t)) := by
  refine ⟨?_, ?_⟩
  · intro δ hδ
    let ε : ℝ := min (δ / 4) (1 / 8)
    let d : ℝ := 1 / 2 - ε
    have hε0 : 0 < ε := lt_min (by positivity) (by norm_num)
    have hε8 : ε ≤ 1 / 8 := min_le_right _ _
    have hεδ : ε ≤ δ / 4 := min_le_left _ _
    have hd_pos : 0 < d := by dsimp [d]; linarith
    have hd_lt : d < 1 / 2 := by dsimp [d]; linarith
    obtain ⟨lam₀, hlam₀_pos, hprob_d⟩ :=
      exists_radius_lower_bound_sub_half D hε0 (by linarith)
    have hsub_ev : ∀ lam : ℝ,
        {ω : YuleSampleSpace D | δ < Metric.hausdorffDist
          (yuleTreeSet 0 1 ω ∩ Metric.ball (0 : EuclideanSpace ℝ (Fin D)) (1 / 2))
          (Metric.ball (0 : EuclideanSpace ℝ (Fin D)) (1 / 2))} ⊆
        {ω | δ / 2 < Metric.hausdorffDist
          (yuleTreeSet 0 1 ω ∩ Metric.ball (0 : EuclideanSpace ℝ (Fin D)) d)
          (Metric.ball (0 : EuclideanSpace ℝ (Fin D)) d)} := by
      intro lam ω hgt; simp only [Set.mem_ofPred_eq] at hgt ⊢; by_contra hle; push Not at hle
      have hbad : Metric.hausdorffDist
          (yuleTreeSet 0 1 ω ∩ Metric.ball (0 : EuclideanSpace ℝ (Fin D)) (1 / 2))
          (Metric.ball (0 : EuclideanSpace ℝ (Fin D)) (1 / 2)) ≤ δ := by
        refine Metric.hausdorffDist_le_of_mem_dist hδ.le ?_ ?_
        · intro x hx; exact ⟨x, hx.2, by simp [hδ.le]⟩
        · intro z hz
          have hz_norm : ‖z‖ < 1 / 2 := by simpa [Metric.mem_ball] using hz
          let z' : EuclideanSpace ℝ (Fin D) :=
            if ‖z‖ < d then z else ((d - ε / 2) / ‖z‖) • z
          have hz'_ball : z' ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin D)) d := by
            dsimp [z']; split_ifs with hzd
            · exact Metric.mem_ball.mpr (by simpa using hzd)
            · push Not at hzd
              have hz_pos : 0 < ‖z‖ := hd_pos.trans_le hzd
              have hnum_nonneg : 0 ≤ d - ε / 2 := by dsimp [d]; linarith
              rw [Metric.mem_ball, dist_zero_right, norm_smul,
                Real.norm_of_nonneg (div_nonneg hnum_nonneg hz_pos.le),
                div_mul_cancel₀ _ hz_pos.ne']
              linarith
          have hzz' : dist z z' ≤ (3 / 2 : ℝ) * ε := by
            dsimp [z']; split_ifs with hzd
            · simp [hε0.le]
            · push Not at hzd
              have hz_pos : 0 < ‖z‖ := hd_pos.trans_le hzd
              rw [dist_eq_norm]
              have hsub : z - ((d - ε / 2) / ‖z‖) • z = (1 - (d - ε / 2) / ‖z‖) • z := by module
              rw [hsub, norm_smul,
                Real.norm_of_nonneg (sub_nonneg.mpr ((div_le_one hz_pos).mpr (by linarith))),
                sub_mul, one_mul, div_mul_cancel₀ _ hz_pos.ne']
              dsimp [d] at *; linarith
          have hA_ne : (yuleTreeSet 0 1 ω ∩
              Metric.ball (0 : EuclideanSpace ℝ (Fin D)) d).Nonempty :=
            ⟨0, mem_yuleTreeSet_self 0 1 ω, Metric.mem_ball_self hd_pos⟩
          have hB_bdd : Bornology.IsBounded (Metric.ball (0 : EuclideanSpace ℝ (Fin D)) d) :=
            Metric.isBounded_ball
          have hA_bdd : Bornology.IsBounded (yuleTreeSet 0 1 ω ∩
              Metric.ball (0 : EuclideanSpace ℝ (Fin D)) d) := hB_bdd.subset inter_subset_right
          have hfin : Metric.hausdorffEDist
              (Metric.ball (0 : EuclideanSpace ℝ (Fin D)) d)
              (yuleTreeSet 0 1 ω ∩ Metric.ball (0 : EuclideanSpace ℝ (Fin D)) d) ≠ ⊤ :=
            Metric.hausdorffEDist_ne_top_of_nonempty_of_bounded
              ⟨0, Metric.mem_ball_self hd_pos⟩ hA_ne hB_bdd hA_bdd
          have hinf_z' : Metric.infDist z'
              (yuleTreeSet 0 1 ω ∩ Metric.ball (0 : EuclideanSpace ℝ (Fin D)) d) ≤ δ / 2 :=
            (Metric.infDist_le_hausdorffDist_of_mem hz'_ball hfin).trans
              (by rwa [Metric.hausdorffDist_comm])
          have hcl_ne : (closure (yuleTreeSet 0 1 ω ∩
              Metric.ball (0 : EuclideanSpace ℝ (Fin D)) d)).Nonempty := hA_ne.closure
          obtain ⟨w, hw_cl, hzw⟩ := hA_bdd.isCompact_closure.exists_infDist_eq_dist
            hcl_ne z'
          have hzw' : dist z' w ≤ δ / 2 := by
            rw [← hzw]; rwa [Metric.infDist_closure]
          obtain ⟨w', hw'_in, hww'⟩ := Metric.mem_closure_iff.mp hw_cl (δ / 8) (by positivity)
          refine ⟨w', ⟨hw'_in.1, Metric.mem_ball.mpr
            ((Metric.mem_ball.mp hw'_in.2).trans hd_lt)⟩, ?_⟩
          have h1 := dist_triangle z z' w
          have h2 := dist_triangle z w w'
          linarith
      linarith
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le'
      tendsto_const_nhds
      (tendsto_prob_hausdorffDist_yuleTreeSet_inter_ball D hd_pos (by norm_num)
        hlam₀_pos hprob_d (δ / 2) (half_pos hδ))
      (Eventually.of_forall fun _ ↦ measureReal_nonneg)
      (Eventually.of_forall fun lam ↦ measureReal_mono (hsub_ev lam))
  · intro lam C a δ hlam hC ha hδ
    have hC_pos : 0 < C := by linarith
    by_cases hδ_half : 1 / 2 ≤ δ
    · refine ⟨1, zero_lt_one, fun t ht ↦ ?_⟩
      have ht_pos : 0 < t := zero_lt_one.trans_le ht
      have hempty : {ω : YuleSampleSpace D |
          ∃ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin D)) (t * (1 / 2)),
            δ * t < Metric.infDist x (yuleTreeSet 0 t ω)} = ∅ := by
        ext ω
        simp only [Set.mem_ofPred_eq, mem_empty_iff_false, iff_false, not_exists, not_and, not_lt]
        intro x hx
        have hx_norm : ‖x‖ < t * (1 / 2) := by simpa [Metric.mem_ball] using hx
        refine (Metric.infDist_le_dist_of_mem (mem_yuleTreeSet_self 0 t ω)).trans ?_
        rw [dist_zero_right]; nlinarith
      rw [hempty, measureReal_empty]
      exact mul_nonneg (mul_nonneg hC_pos.le (Real.rpow_nonneg hδ.le _)) (Real.exp_nonneg _)
    push Not at hδ_half
    let η : ℝ := min (a * δ / 6) (δ / 6)
    let d : ℝ := 1 / 2 - η
    let δ' : ℝ := δ - (3 / 2) * η
    let a' : ℝ := a / 2
    have hη0 : 0 < η := lt_min (by have := ha.1; positivity) (by positivity)
    have hη_a : η ≤ a * δ / 6 := min_le_left _ _
    have hη_δ : η ≤ δ / 6 := min_le_right _ _
    have hd_pos : 0 < d := by dsimp [d]; linarith
    have hd_lt : d < 1 / 2 := by dsimp [d]; linarith
    have hδ'_pos : 0 < δ' := by dsimp [δ']; linarith
    have ha' : a' ∈ Set.Ioo (0 : ℝ) 1 :=
      ⟨by dsimp [a']; linarith [ha.1], by dsimp [a']; linarith [ha.2]⟩
    have hC' : 8 * d ^ 2 < C := by nlinarith
    obtain ⟨lam₀, hlam₀_pos, hprob_d⟩ :=
      exists_radius_lower_bound_sub_half D hη0 (by linarith)
    obtain ⟨t₁, ht₁_pos, ht₁⟩ :=
      exists_time_prob_exists_ball_infDist_gt D hd_pos (by norm_num)
        hlam₀_pos hprob_d hlam hC' ha' hδ'_pos
    have hgap_δ : (a / 4) * δ ≤ (1 - a') * δ' - (1 - a) * δ := by
      dsimp [a', δ']
      nlinarith [mul_pos ha.1 hη0, hη_a]
    let c_gap : ℝ := (a / 64) * lam * δ
    have hc_gap_pos : 0 < c_gap := by dsimp [c_gap]; have := ha.1; positivity
    let B_ratio : ℝ := δ' ^ (-(2 * (D : ℝ))) / δ ^ (-(2 * (D : ℝ)))
    have hB_pos : 0 < B_ratio := by dsimp [B_ratio]; positivity
    let t_absorb : ℝ := max 1 (Real.log (max 1 B_ratio) / c_gap)
    refine ⟨max t₁ t_absorb, by positivity, fun t ht ↦ ?_⟩
    have ht_pos : 0 < t := lt_of_lt_of_le (by positivity) ht
    have ht_t₁ : t₁ ≤ t := (le_max_left _ _).trans ht
    have ht_abs : t_absorb ≤ t := (le_max_right _ _).trans ht
    have hsub :
        {ω : YuleSampleSpace D |
          ∃ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin D)) (t * (1 / 2)),
            δ * t < Metric.infDist x (yuleTreeSet 0 t ω)} ⊆
        {ω | ∃ x' ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin D)) (t * d),
          δ' * t < Metric.infDist x' (yuleTreeSet 0 t ω)} := by
      rintro ω ⟨x, hx, hgt⟩
      have hx_norm : ‖x‖ < t * (1 / 2) := by simpa [Metric.mem_ball] using hx
      let x' : EuclideanSpace ℝ (Fin D) :=
        if ‖x‖ < t * d then x else ((t * (d - η / 2)) / ‖x‖) • x
      have hx'_ball : x' ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin D)) (t * d) := by
        dsimp [x']; split_ifs with hxd
        · exact Metric.mem_ball.mpr (by simpa using hxd)
        · push Not at hxd
          have hx_pos : 0 < ‖x‖ := (mul_pos ht_pos hd_pos).trans_le hxd
          have hnum_nonneg : 0 ≤ t * (d - η / 2) :=
            mul_nonneg ht_pos.le (by dsimp [d]; linarith)
          rw [Metric.mem_ball, dist_zero_right, norm_smul,
            Real.norm_of_nonneg (div_nonneg hnum_nonneg hx_pos.le),
            div_mul_cancel₀ _ hx_pos.ne']
          nlinarith
      have hxx' : dist x x' ≤ (3 / 2 : ℝ) * η * t := by
        dsimp [x']; split_ifs with hxd
        · simp only [dist_self]; positivity
        · push Not at hxd
          have hx_pos : 0 < ‖x‖ := (mul_pos ht_pos hd_pos).trans_le hxd
          rw [dist_eq_norm]
          have hsub_x : x - ((t * (d - η / 2)) / ‖x‖) • x =
              (1 - (t * (d - η / 2)) / ‖x‖) • x := by module
          rw [hsub_x, norm_smul,
            Real.norm_of_nonneg (sub_nonneg.mpr ((div_le_one hx_pos).mpr (by nlinarith))),
            sub_mul, one_mul, div_mul_cancel₀ _ hx_pos.ne']
          dsimp [d] at *; nlinarith
      have htri : Metric.infDist x (yuleTreeSet 0 t ω) ≤
          Metric.infDist x' (yuleTreeSet 0 t ω) + dist x x' :=
        Metric.infDist_le_infDist_add_dist
      refine ⟨x', hx'_ball, ?_⟩
      dsimp [δ']; nlinarith
    have habsorb :
        C * δ' ^ (-(2 * (D : ℝ))) * Real.exp (-((1 - a') / 16) * lam * δ' * t) ≤
          C * δ ^ (-(2 * (D : ℝ))) * Real.exp (-((1 - a) / 16) * lam * δ * t) := by
      have hexp_le :
          Real.exp (-((1 - a') / 16) * lam * δ' * t) ≤
            Real.exp (-c_gap * t) * Real.exp (-((1 - a) / 16) * lam * δ * t) := by
        rw [← Real.exp_add]
        exact Real.exp_le_exp.mpr (by dsimp [c_gap]; nlinarith [hgap_δ, mul_pos hlam ht_pos])
      have hlog_b : Real.log (max 1 B_ratio) ≤ c_gap * t := by
        have h1 := (div_le_iff₀ hc_gap_pos).mp ((le_max_right _ _).trans ht_abs)
        linarith [mul_comm t c_gap]
      have hexp_b : Real.exp (-c_gap * t) ≤ B_ratio⁻¹ := by
        have h1 : Real.exp (-c_gap * t) ≤ (max 1 B_ratio)⁻¹ := by
          rw [show -c_gap * t = -(c_gap * t) by ring, Real.exp_neg,
            inv_le_inv₀ (Real.exp_pos _) (by positivity),
            ← Real.exp_log (by positivity : 0 < max 1 B_ratio)]
          exact Real.exp_le_exp.mpr hlog_b
        exact h1.trans (inv_anti₀ hB_pos (le_max_right 1 B_ratio))
      have hpow_ne : δ ^ (-(2 * (D : ℝ))) ≠ 0 := (Real.rpow_pos_of_pos hδ _).ne'
      have hpow'_ne : δ' ^ (-(2 * (D : ℝ))) ≠ 0 := (Real.rpow_pos_of_pos hδ'_pos _).ne'
      have hmul_b : δ' ^ (-(2 * (D : ℝ))) * Real.exp (-c_gap * t) ≤ δ ^ (-(2 * (D : ℝ))) := by
        calc δ' ^ (-(2 * (D : ℝ))) * Real.exp (-c_gap * t)
            ≤ δ' ^ (-(2 * (D : ℝ))) * B_ratio⁻¹ :=
              mul_le_mul_of_nonneg_left hexp_b (Real.rpow_nonneg hδ'_pos.le _)
          _ = δ ^ (-(2 * (D : ℝ))) := by
              dsimp [B_ratio]; rw [inv_div]; field_simp [hpow_ne, hpow'_ne]
      calc C * δ' ^ (-(2 * (D : ℝ))) * Real.exp (-((1 - a') / 16) * lam * δ' * t)
          ≤ C * δ' ^ (-(2 * (D : ℝ))) *
              (Real.exp (-c_gap * t) * Real.exp (-((1 - a) / 16) * lam * δ * t)) :=
            mul_le_mul_of_nonneg_left hexp_le
              (mul_nonneg hC_pos.le (Real.rpow_nonneg hδ'_pos.le _))
        _ = C * (δ' ^ (-(2 * (D : ℝ))) * Real.exp (-c_gap * t)) *
              Real.exp (-((1 - a) / 16) * lam * δ * t) := by ring
        _ ≤ C * δ ^ (-(2 * (D : ℝ))) * Real.exp (-((1 - a) / 16) * lam * δ * t) :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hmul_b hC_pos.le) (Real.exp_nonneg _)
    exact ((measureReal_mono hsub).trans (ht₁ t ht_t₁)).trans habsorb

/-- **Erratum witness for Proposition 4.10 proof (line 551)**: in dimension `D = 5` with `d = 1`
and `δ = 1 / 30` (`0 < δ < 1 / 25`), the half-grid point `z = (δ / 4, …, δ / 4)` lies inside
`Metric.ball 0 (d - δ / 4)`, yet every point `x` of the scaled integer grid `(δ / 2) ℤ⁵` has
`δ / 2 < dist z x` (in fact `dist z x ≥ √5 · δ / 4 > δ / 2`), so `(δ / 2) ℤᴰ ∩ B(0, d - δ / 4)`
is not a `(δ / 2)`-net of `B(0, d - δ / 4)` for `D ≥ 5`. -/
theorem erratum_prop_4_10_grid_not_half_delta_net :
    let d : ℝ := 1
    let δ : ℝ := 1 / 30
    let z : EuclideanSpace ℝ (Fin 5) := WithLp.toLp 2 (fun _ : Fin 5 ↦ δ / 4)
    z ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 5)) (d - δ / 4) ∧
      ∀ k : Fin 5 → ℤ,
        let x : EuclideanSpace ℝ (Fin 5) := WithLp.toLp 2 (fun i : Fin 5 ↦ (δ / 2) * (k i : ℝ))
        δ / 2 < dist z x := by
  intro d δ z
  have hδ_pos : 0 < δ := by norm_num [δ]
  refine ⟨?_, fun k ↦ ?_⟩
  · rw [Metric.mem_ball, dist_zero_right, EuclideanSpace.norm_eq]
    have hsum : ∑ i : Fin 5, ‖z i‖ ^ 2 = 5 * (δ / 4) ^ 2 := by
      simp [z, Real.norm_of_nonneg (by positivity : 0 ≤ δ / 4)]
    rw [hsum]
    have hsq : Real.sqrt (5 * (δ / 4) ^ 2) < d - δ / 4 := by
      rw [Real.sqrt_lt' (by norm_num [d, δ])]
      norm_num [d, δ]
    exact hsq
  · intro x
    have hcoord : ∀ i : Fin 5, (δ / 4) ^ 2 ≤ ‖z i - x i‖ ^ 2 := by
      intro i
      have hi : |δ / 4 - (δ / 2) * (k i : ℝ)| = (δ / 4) * |(1 : ℝ) - 2 * (k i : ℝ)| := by
        rw [show δ / 4 - (δ / 2) * (k i : ℝ) = (δ / 4) * (1 - 2 * (k i : ℝ)) by ring,
          abs_mul, abs_of_pos (by positivity : 0 < δ / 4)]
      have hint : (1 : ℝ) ≤ |(1 : ℝ) - 2 * (k i : ℝ)| := by
        rcases le_or_gt (k i) 0 with hk0 | hk1
        · have hk0' : (k i : ℝ) ≤ 0 := by exact_mod_cast hk0
          rw [abs_of_nonneg (by linarith)]
          linarith
        · have hk1' : (1 : ℝ) ≤ (k i : ℝ) := by exact_mod_cast hk1
          rw [abs_of_nonpos (by linarith)]
          linarith
      rw [Real.norm_eq_abs]
      change (δ / 4) ^ 2 ≤ |δ / 4 - (δ / 2) * (k i : ℝ)| ^ 2
      rw [hi]
      nlinarith [sq_nonneg (|(1 : ℝ) - 2 * (k i : ℝ)| - 1)]
    have hsum_ge : 5 * (δ / 4) ^ 2 ≤ ∑ i : Fin 5, ‖z i - x i‖ ^ 2 := by
      calc 5 * (δ / 4) ^ 2 = ∑ _i : Fin 5, (δ / 4) ^ 2 := by simp
        _ ≤ ∑ i : Fin 5, ‖z i - x i‖ ^ 2 := Finset.sum_le_sum fun i _ ↦ hcoord i
    rw [dist_eq_norm, EuclideanSpace.norm_eq]
    have hlt : δ / 2 < Real.sqrt (5 * (δ / 4) ^ 2) := by
      rw [Real.lt_sqrt (by positivity)]
      nlinarith [sq_pos_of_pos hδ_pos]
    exact hlt.trans_le (Real.sqrt_le_sqrt hsum_ge)

end ShapeConvergence

end Papers.arxiv_2312_05182
