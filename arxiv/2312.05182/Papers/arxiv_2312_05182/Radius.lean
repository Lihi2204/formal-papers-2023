module

/- Source paper attribution (adapted work):
   Adapted from: Lukas Schoug, "Scaling properties of a random Yule tree embedded in R^D",
   arXiv:2312.05182, https://arxiv.org/abs/2312.05182. Copyright (c) 2023 Lukas Schoug,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties
   (Section 5). Modifications: AI-generated Lean 4 formalization adapted from the preprint;
   no endorsement by the original author is implied.
-/

public import Papers.arxiv_2312_05182.Asymptotics
public import Papers.arxiv_2312_05182.LeavesScaling

import Mathlib.Probability.BorelCantelli
import TauCeti.Probability.Distributions.Exponential.Basic
import TauCeti.Probability.Independence.InfinitePi

/-!
# Radius of the Euclidean Yule Tree: Scaling, Continuity, and Limit Invariance

This module formalizes the geometric and scaling properties of the tree radius
$\mathcal{R}_\lambda(t) = \sup_{x \in \mathcal{T}_\lambda(t)} \|x\|$, continuity of its
distribution function in $\lambda \ge 0$ (Lemma 4.2), and intensity-invariance of its asymptotic
linear growth rates (Corollary 4.3) from Section 4.1 of Lukas Schoug, *Scaling properties of a
random Yule tree embedded in
$\mathbb{R}^{\mathfrak{D}}$* (`arXiv:2312.05182`). The large-intensity concentration bounds and
Theorem 1.1 are formalized in `Papers.arxiv_2312_05182.RadiusGrowth`.

## Main declarations

- `Papers.arxiv_2312_05182.yuleTreeRadius`, `Papers.arxiv_2312_05182.yuleTreeRadius_def`,
  `Papers.arxiv_2312_05182.yuleTreeRadius_nonneg`,
  `Papers.arxiv_2312_05182.yuleTreeRadius_le_max`,
  `Papers.arxiv_2312_05182.yuleTreeRadius_mono`,
  `Papers.arxiv_2312_05182.yuleTreeRadius_eq_sSup_compact`,
  `Papers.arxiv_2312_05182.measurable_yuleTreeRadius`,
  `Papers.arxiv_2312_05182.yuleTreeRadius_scaleYuleSample`,
  `Papers.arxiv_2312_05182.yuleMeasure_map_yuleTreeRadius_div`:
  definition, bounds, monotonicity, compact-hull characterization, Borel measurability, and
  space-time scaling law of $\mathcal{R}_\lambda(t)$.
- `Papers.arxiv_2312_05182.continuous_yuleMeasure_real_yuleTreeRadius_le`:
  continuity of $\lambda \mapsto \mathbb{P}(\mathcal{R}_\lambda(t) \le r)$ on $[0, \infty)$ for
  all $t, r > 0$.
- `Papers.arxiv_2312_05182.le_liminf_yuleTreeRadius_div_of_eventually_nat`,
  `Papers.arxiv_2312_05182.yuleMeasure_map_liminf_yuleTreeRadius_div`,
  `Papers.arxiv_2312_05182.yuleMeasure_map_limsup_yuleTreeRadius_div`:
  integer-grid `liminf` comparison and Corollary 4.3, giving intensity-invariance of
  $\liminf_{t \to \infty} \mathcal{R}_\lambda(t)/t$ and
  $\limsup_{t \to \infty} \mathcal{R}_\lambda(t)/t$ for $\lambda > 0$.

## Source correspondence

- `random_tree_mprf_revised.tex` (`arXiv:2312.05182`):
  Section 4.1 (`\label{sec:radius}`, lines 337–354).
-/

@[expose] public section

noncomputable section

open Filter Function MeasureTheory Metric ProbabilityTheory Set TopologicalSpace
open scoped ENNReal InnerProductSpace NNReal Pointwise Topology

namespace Papers.arxiv_2312_05182

/-! ### 1. Radius of the Euclidean Yule tree and scaling law -/

section RadiusBasic

/-- Radius $\mathcal{R}(t) = \sup_{x \in \mathcal{T}(t)} \|x\|$ of the Euclidean Yule tree
started at the origin at time `t`. -/
def yuleTreeRadius {D : ℕ} (t : ℝ) (ω : YuleSampleSpace D) : ℝ :=
  sSup (norm '' yuleTreeSet 0 t ω)

theorem yuleTreeRadius_def {D : ℕ} (t : ℝ) (ω : YuleSampleSpace D) :
    yuleTreeRadius t ω = sSup (norm '' yuleTreeSet 0 t ω) := rfl

private lemma nonempty_norm_yuleTreeSet {D : ℕ} (t : ℝ) (ω : YuleSampleSpace D) :
    (norm '' yuleTreeSet 0 t ω).Nonempty :=
  ⟨‖(0 : EuclideanSpace ℝ (Fin D))‖, 0, mem_yuleTreeSet_self 0 t ω, rfl⟩

private lemma bddAbove_norm_yuleTreeSet {D : ℕ} (t : ℝ) (ω : YuleSampleSpace D) :
    BddAbove (norm '' yuleTreeSet 0 t ω) := by
  refine ⟨max t 0, ?_⟩; rintro _ ⟨y, hy, rfl⟩
  simpa using mem_closedBall.mp (yuleTreeSet_subset_closedBall 0 t ω hy)

/-- The radius `yuleTreeRadius t ω` is always nonnegative. -/
theorem yuleTreeRadius_nonneg {D : ℕ} (t : ℝ) (ω : YuleSampleSpace D) :
    0 ≤ yuleTreeRadius t ω :=
  le_csSup (bddAbove_norm_yuleTreeSet t ω) ⟨0, mem_yuleTreeSet_self 0 t ω, norm_zero⟩

/-- Unit-speed confinement gives `yuleTreeRadius t ω ≤ max t 0`. -/
theorem yuleTreeRadius_le_max {D : ℕ} (t : ℝ) (ω : YuleSampleSpace D) :
    yuleTreeRadius t ω ≤ max t 0 := by
  refine csSup_le (nonempty_norm_yuleTreeSet t ω) ?_; rintro _ ⟨y, hy, rfl⟩
  simpa using mem_closedBall.mp (yuleTreeSet_subset_closedBall 0 t ω hy)

@[simp, grind =] theorem yuleTreeRadius_of_nonpos {D : ℕ} {t : ℝ} (ht : t ≤ 0)
    (ω : YuleSampleSpace D) : yuleTreeRadius t ω = 0 :=
  le_antisymm ((yuleTreeRadius_le_max t ω).trans_eq (max_eq_right ht)) (yuleTreeRadius_nonneg t ω)

theorem norm_le_yuleTreeRadius {D : ℕ} {t : ℝ} {ω : YuleSampleSpace D}
    {y : EuclideanSpace ℝ (Fin D)} (hy : y ∈ yuleTreeSet 0 t ω) :
    ‖y‖ ≤ yuleTreeRadius t ω :=
  le_csSup (bddAbove_norm_yuleTreeSet t ω) ⟨y, hy, rfl⟩

/-- Time monotonicity of `yuleTreeRadius t ω`. -/
theorem yuleTreeRadius_mono {D : ℕ} {t₁ t₂ : ℝ} (ht : t₁ ≤ t₂) (ω : YuleSampleSpace D) :
    yuleTreeRadius t₁ ω ≤ yuleTreeRadius t₂ ω :=
  csSup_le_csSup (bddAbove_norm_yuleTreeSet t₂ ω) (nonempty_norm_yuleTreeSet t₁ ω)
    (image_mono (yuleTreeSet_mono 0 ht ω))

/-- `yuleTreeRadius t ω` coincides with the supremum of norms over `yuleTreeCompact 0 t ω`. -/
theorem yuleTreeRadius_eq_sSup_compact {D : ℕ} (t : ℝ) (ω : YuleSampleSpace D) :
    yuleTreeRadius t ω =
      sSup (norm '' (yuleTreeCompact 0 t ω : Set (EuclideanSpace ℝ (Fin D)))) := by
  refine le_antisymm ?_ ?_
  · refine csSup_le (nonempty_norm_yuleTreeSet t ω) ?_; rintro _ ⟨y, hy, rfl⟩
    refine le_csSup ⟨max t 0, ?_⟩ ⟨y, subset_closure hy, rfl⟩; rintro _ ⟨z, hz, rfl⟩
    have hsub : (yuleTreeCompact (0 : EuclideanSpace ℝ (Fin D)) t ω :
        Set (EuclideanSpace ℝ (Fin D))) ⊆ closedBall 0 (max t 0) :=
      closure_minimal (yuleTreeSet_subset_closedBall 0 t ω) isClosed_closedBall
    simpa using mem_closedBall.mp (hsub hz)
  · refine csSup_le
      ⟨‖(0 : EuclideanSpace ℝ (Fin D))‖, 0, subset_closure (mem_yuleTreeSet_self 0 t ω), rfl⟩ ?_
    rintro _ ⟨y, hy, rfl⟩
    exact (isClosed_Iic (a := yuleTreeRadius t ω)).closure_subset_iff.mpr
      (fun _ hr ↦ le_csSup (bddAbove_norm_yuleTreeSet t ω) hr)
      (image_closure_subset_closure_image continuous_norm ⟨y, hy, rfl⟩)

private def compactRadius {D : ℕ} (K : NonemptyCompacts (EuclideanSpace ℝ (Fin D))) : ℝ :=
  sSup (norm '' (K : Set (EuclideanSpace ℝ (Fin D))))

private lemma continuous_compactRadius (D : ℕ) : Continuous (compactRadius (D := D)) := by
  refine (LipschitzWith.of_dist_le' (K := 1) fun K₁ K₂ ↦ ?_).continuous
  rw [one_mul, Real.dist_eq, abs_sub_le_iff]
  suffices h : ∀ A B : NonemptyCompacts (EuclideanSpace ℝ (Fin D)),
      compactRadius A ≤ compactRadius B + dist A B from
    ⟨by linarith [h K₁ K₂], by rw [dist_comm] at *; linarith [h K₂ K₁]⟩
  intro A B
  have hfin : hausdorffEDist (A : Set (EuclideanSpace ℝ (Fin D))) (B : Set _) ≠ ⊤ :=
    Metric.hausdorffEDist_ne_top_of_nonempty_of_bounded A.nonempty B.nonempty
      A.isCompact.isBounded B.isCompact.isBounded
  refine csSup_le (A.nonempty.image norm) ?_; rintro _ ⟨x, hxA, rfl⟩
  obtain ⟨y, hyB, hxy⟩ := B.isCompact.exists_infDist_eq_dist B.nonempty x
  have hle_dist : dist x y ≤ dist A B := by
    rw [← hxy, TopologicalSpace.NonemptyCompacts.dist_eq]
    exact infDist_le_hausdorffDist_of_mem hxA hfin
  have htri : ‖x‖ ≤ ‖y‖ + dist x y := by
    calc ‖x‖ = ‖y + (x - y)‖ := by abel_nf
      _ ≤ ‖y‖ + ‖x - y‖ := norm_add_le y (x - y)
      _ = ‖y‖ + dist x y := by rw [dist_eq_norm]
  exact htri.trans (add_le_add (le_csSup (B.isCompact.image continuous_norm).bddAbove ⟨y, hyB, rfl⟩)
    hle_dist)

/-- Borel measurability of `ω ↦ yuleTreeRadius t ω`. -/
@[fun_prop] theorem measurable_yuleTreeRadius (D : ℕ) (t : ℝ) :
    Measurable (yuleTreeRadius (D := D) t) := by
  have heq : yuleTreeRadius (D := D) t = compactRadius ∘ yuleTreeCompact 0 t :=
    funext fun ω ↦ yuleTreeRadius_eq_sSup_compact t ω
  rw [heq]; exact (continuous_compactRadius D).measurable.comp (measurable_yuleTreeCompact 0 t)

private lemma dist_yuleTreeSet_le_of_le {D : ℕ} {s₁ s₂ : ℝ} (hs₁ : 0 ≤ s₁) (hs : s₁ ≤ s₂)
    (ω : YuleSampleSpace D) :
    ∀ u : List Bool, yuleBirthTime u ω ≤ ENNReal.ofReal s₂ →
      ∀ θ ∈ Icc 0 (yuleSegLen s₂ u ω),
        ∃ z ∈ yuleTreeSet 0 s₁ ω,
          ‖(yuleBirthPos 0 u ω + θ • ((ω u).2 : EuclideanSpace ℝ (Fin D))) - z‖ ≤
            max 0 ((yuleBirthTime u ω).toReal + θ - s₁) := by
  have hseg : ∀ u, yuleBirthTime u ω ≤ ENNReal.ofReal s₁ → ∀ θ ∈ Icc 0 (yuleSegLen s₂ u ω),
      ∃ z ∈ yuleTreeSet 0 s₁ ω,
        ‖(yuleBirthPos 0 u ω + θ • ((ω u).2 : EuclideanSpace ℝ (Fin D))) - z‖ ≤
          max 0 ((yuleBirthTime u ω).toReal + θ - s₁) := by
    intro u hb₁ θ hθ; let θ₁ := min θ (yuleSegLen s₁ u ω)
    refine ⟨yuleBirthPos 0 u ω + θ₁ • ((ω u).2 : EuclideanSpace ℝ (Fin D)),
      subset_yuleTreeSet_yuleNodeSeg 0 s₁ u ω ?_, ?_⟩
    · rw [yuleNodeSeg_def, max_eq_left hs₁, ite_eq_left hb₁]
      exact ⟨θ₁, ⟨le_min hθ.1 (yuleSegLen_nonneg s₁ u ω), min_le_right _ _⟩, rfl⟩
    · have hsub : (yuleBirthPos 0 u ω + θ • ((ω u).2 : EuclideanSpace ℝ (Fin D))) -
          (yuleBirthPos 0 u ω + θ₁ • ((ω u).2 : EuclideanSpace ℝ (Fin D))) =
          (θ - θ₁) • ((ω u).2 : EuclideanSpace ℝ (Fin D)) := by module
      rw [hsub, norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr (min_le_left _ _)),
        norm_eq_of_mem_sphere (ω u).2, mul_one]
      by_cases hle : θ ≤ yuleSegLen s₁ u ω
      · simp [min_eq_left hle]
      · push Not at hle; rw [min_eq_right hle.le]
        rcases eq_or_lt_of_le hs₁ with rfl | hs₁_pos
        · simp only [yuleSegLen_of_nonpos le_rfl, sub_zero]
          exact (le_add_of_nonneg_left ENNReal.toReal_nonneg).trans (le_max_right 0 _)
        · have hlt_sp : ENNReal.ofReal s₁ < yuleSplitTime u ω := by
            by_contra hnot; push Not at hnot
            rw [yuleSegLen_of_pos (hs₁_pos.trans_le hs),
              min_eq_right (hnot.trans (ENNReal.ofReal_le_ofReal hs))] at hθ
            rw [yuleSegLen_of_pos hs₁_pos, min_eq_right hnot] at hle; linarith [hθ.2]
          rw [yuleSegLen_of_pos hs₁_pos, min_eq_left hlt_sp.le,
            ENNReal.toReal_sub_of_le hb₁ ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hs₁]
          exact (by ring : θ - (s₁ - (yuleBirthTime u ω).toReal) =
            (yuleBirthTime u ω).toReal + θ - s₁) ▸ le_max_right 0 _
  intro u; induction u using List.reverseRecOn with
  | nil => intro _ θ hθ; exact hseg [] (by simp) θ hθ
  | append_singleton v b ih =>
    intro hb θ hθ; by_cases hborn₁ : yuleBirthTime (v ++ [b]) ω ≤ ENNReal.ofReal s₁
    · exact hseg (v ++ [b]) hborn₁ θ hθ
    · push Not at hborn₁; rw [yuleBirthTime_append_singleton, yuleSplitTime_def] at hb
      have hbv : yuleBirthTime v ω ≤ ENNReal.ofReal s₂ := le_self_add.trans hb
      have hfin_v : yuleBirthTime v ω ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hbv
      have hfin_w : (ω v).1 ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top (le_add_self.trans hb)
      have hlen_v : ((ω v).1).toReal ≤ yuleSegLen s₂ v ω := by
        rcases eq_or_lt_of_le (hs₁.trans hs) with rfl | hs₂_pos
        · simp [nonpos_iff_eq_zero.mp (le_add_self.trans_eq (by simpa using hb :
            yuleBirthTime v ω + (ω v).1 = 0))]
        · rw [yuleSegLen_of_pos hs₂_pos, yuleSplitTime_def, min_eq_right hb,
            ENNReal.add_sub_cancel_left hfin_v]
      have htime_eq : (yuleBirthTime (v ++ [b]) ω).toReal =
          (yuleBirthTime v ω).toReal + ((ω v).1).toReal := by
        rw [yuleBirthTime_append_singleton, yuleSplitTime_def, ENNReal.toReal_add hfin_v hfin_w]
      obtain ⟨z, hz_mem, hz_dist⟩ := ih hbv ((ω v).1).toReal ⟨ENNReal.toReal_nonneg, hlen_v⟩
      refine ⟨z, hz_mem, ?_⟩
      have hs₁_lt_bt : s₁ < (yuleBirthTime (v ++ [b]) ω).toReal := by
        rw [← ENNReal.toReal_ofReal hs₁]
        exact (ENNReal.toReal_lt_toReal ENNReal.ofReal_ne_top (ne_top_of_le_ne_top
          ENNReal.ofReal_ne_top (by simpa [yuleBirthTime_append_singleton, yuleSplitTime_def]
            using hb))).mpr hborn₁
      have hbirth_eq : yuleBirthPos 0 (v ++ [b]) ω =
          yuleBirthPos 0 v ω + ((ω v).1).toReal • ((ω v).2 : EuclideanSpace ℝ (Fin D)) := by
        simp [yuleBirthPos_append, yuleBirthPos_cons, yuleBirthPos_nil]
      rw [← hbirth_eq, max_eq_right (by linarith [htime_eq])] at hz_dist
      have htri : ‖(yuleBirthPos 0 (v ++ [b]) ω +
            θ • ((ω (v ++ [b])).2 : EuclideanSpace ℝ (Fin D))) - z‖ ≤
          ‖yuleBirthPos 0 (v ++ [b]) ω - z‖ + θ := by
        rw [show (yuleBirthPos 0 (v ++ [b]) ω +
            θ • ((ω (v ++ [b])).2 : EuclideanSpace ℝ (Fin D))) - z =
          (yuleBirthPos 0 (v ++ [b]) ω - z) +
            θ • ((ω (v ++ [b])).2 : EuclideanSpace ℝ (Fin D)) by abel]
        have hnorm_θ : ‖θ • ((ω (v ++ [b])).2 : EuclideanSpace ℝ (Fin D))‖ = θ := by
          rw [norm_smul, Real.norm_of_nonneg hθ.1, norm_eq_of_mem_sphere _, mul_one]
        linarith [norm_add_le (yuleBirthPos 0 (v ++ [b]) ω - z)
          (θ • ((ω (v ++ [b])).2 : EuclideanSpace ℝ (Fin D)))]
      calc ‖(yuleBirthPos 0 (v ++ [b]) ω +
              θ • ((ω (v ++ [b])).2 : EuclideanSpace ℝ (Fin D))) - z‖
          ≤ ((yuleBirthTime v ω).toReal + ((ω v).1).toReal - s₁) + θ := by linarith
        _ = (yuleBirthTime (v ++ [b]) ω).toReal + θ - s₁ := by rw [htime_eq]; ring
        _ ≤ max 0 ((yuleBirthTime (v ++ [b]) ω).toReal + θ - s₁) := le_max_right _ _

/-- For every realization `ω`, `t ↦ yuleTreeRadius t ω` is `1`-Lipschitz on `ℝ`. -/
theorem lipschitzWith_yuleTreeRadius {D : ℕ} (ω : YuleSampleSpace D) :
    LipschitzWith 1 (fun t : ℝ ↦ yuleTreeRadius t ω) := by
  suffices hlip : LipschitzWith (Real.toNNReal 1) (fun t : ℝ ↦ yuleTreeRadius t ω) by
    simpa using hlip
  refine LipschitzWith.of_dist_le' fun t₁ t₂ ↦ ?_
  rw [Real.dist_eq, one_mul, abs_sub_le_iff, Real.dist_eq]
  suffices h : ∀ a b : ℝ, a ≤ b → yuleTreeRadius b ω ≤ yuleTreeRadius a ω + (b - a) by
    rcases le_total t₁ t₂ with h12 | h21
    · rw [abs_of_nonpos (sub_nonpos.mpr h12), neg_sub]
      exact ⟨by linarith [h t₁ t₂ h12, yuleTreeRadius_mono h12 ω],
        by linarith [h t₁ t₂ h12]⟩
    · rw [abs_of_nonneg (sub_nonneg.mpr h21)]
      exact ⟨by linarith [h t₂ t₁ h21],
        by linarith [h t₂ t₁ h21, yuleTreeRadius_mono h21 ω]⟩
  intro a b hab
  by_cases hb : b ≤ 0
  · rw [yuleTreeRadius_of_nonpos hb, yuleTreeRadius_of_nonpos (hab.trans hb)]; linarith
  push Not at hb
  by_cases ha : a ≤ 0
  · rw [yuleTreeRadius_of_nonpos ha]
    linarith [(yuleTreeRadius_le_max b ω).trans_eq (max_eq_left hb.le)]
  push Not at ha
  refine csSup_le (nonempty_norm_yuleTreeSet b ω) ?_; rintro _ ⟨y, (hy0 | hy), rfl⟩
  · rw [hy0, norm_zero]; linarith [yuleTreeRadius_nonneg a ω]
  rcases mem_iUnion.mp hy with ⟨u, hu⟩; rw [yuleNodeSeg_def, max_eq_left hb.le] at hu
  split_ifs at hu with hbu
  · rcases hu with ⟨θ, hθ, rfl⟩
    obtain ⟨z, hz_mem, hz_dist⟩ := dist_yuleTreeSet_le_of_le ha.le hab ω u hbu θ hθ
    have hfin_u : yuleBirthTime u ω ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hbu
    have hsum_le : (yuleBirthTime u ω).toReal + θ ≤ b := by
      rw [yuleSegLen_of_pos hb] at hθ
      have hmin_le : yuleBirthTime u ω ≤ min (ENNReal.ofReal b) (yuleSplitTime u ω) :=
        le_min hbu le_self_add
      have hmin_fin : min (ENNReal.ofReal b) (yuleSplitTime u ω) ≠ ⊤ :=
        ne_top_of_le_ne_top ENNReal.ofReal_ne_top (min_le_left _ _)
      have hdiff_fin : min (ENNReal.ofReal b) (yuleSplitTime u ω) - yuleBirthTime u ω ≠ ⊤ :=
        ne_top_of_le_ne_top hmin_fin tsub_le_self
      have hadd := ENNReal.toReal_add hfin_u hdiff_fin
      rw [add_tsub_cancel_of_le hmin_le] at hadd
      have hle_b : (min (ENNReal.ofReal b) (yuleSplitTime u ω)).toReal ≤ b :=
        (ENNReal.toReal_mono ENNReal.ofReal_ne_top (min_le_left _ _)).trans_eq
          (ENNReal.toReal_ofReal hb.le)
      linarith [hθ.2]
    calc ‖yuleBirthPos 0 u ω + θ • ((ω u).2 : EuclideanSpace ℝ (Fin D))‖
        ≤ ‖z‖ + ‖(yuleBirthPos 0 u ω + θ • ((ω u).2 : EuclideanSpace ℝ (Fin D))) - z‖ := by
          simpa using norm_add_le z
            ((yuleBirthPos 0 u ω + θ • ((ω u).2 : EuclideanSpace ℝ (Fin D))) - z)
      _ ≤ yuleTreeRadius a ω + (b - a) :=
          add_le_add (norm_le_yuleTreeRadius hz_mem)
            (hz_dist.trans (max_le (sub_nonneg.mpr hab) (by linarith)))
  · exact False.elim (Set.notMem_empty y hu)

/-- Pointwise radius scaling under `scaleYuleSample s` (`0 < s`). -/
theorem yuleTreeRadius_scaleYuleSample {D : ℕ} (t : ℝ) {s : ℝ} (hs : 0 < s)
    (ω : YuleSampleSpace D) :
    yuleTreeRadius (t / s) (scaleYuleSample s ω) = s⁻¹ * yuleTreeRadius t ω := by
  have hset := yuleTreeSet_scaleYuleSample (0 : EuclideanSpace ℝ (Fin D)) t hs ω
  rw [smul_zero] at hset; rw [yuleTreeRadius_def, hset, yuleTreeRadius_def]
  have hs_inv : 0 < s⁻¹ := inv_pos.mpr hs
  have hne := nonempty_norm_yuleTreeSet t ω; have hbdd := bddAbove_norm_yuleTreeSet t ω
  have hne_s : (norm '' (s⁻¹ • yuleTreeSet 0 t ω)).Nonempty := by
    obtain ⟨_, y, hy, rfl⟩ := hne; exact ⟨‖s⁻¹ • y‖, s⁻¹ • y, ⟨y, hy, rfl⟩, rfl⟩
  have hbdd_s : BddAbove (norm '' (s⁻¹ • yuleTreeSet 0 t ω)) := by
    obtain ⟨M, hM⟩ := hbdd; refine ⟨s⁻¹ * M, ?_⟩; rintro _ ⟨_, ⟨y, hy, rfl⟩, rfl⟩
    rw [norm_smul, Real.norm_of_nonneg hs_inv.le]
    exact mul_le_mul_of_nonneg_left (hM ⟨y, hy, rfl⟩) hs_inv.le
  refine le_antisymm ?_ ?_
  · refine csSup_le hne_s ?_; rintro _ ⟨_, ⟨y, hy, rfl⟩, rfl⟩
    rw [norm_smul, Real.norm_of_nonneg hs_inv.le]
    exact mul_le_mul_of_nonneg_left (le_csSup hbdd ⟨y, hy, rfl⟩) hs_inv.le
  · rw [← le_div_iff₀' hs_inv]; refine csSup_le hne ?_; rintro _ ⟨y, hy, rfl⟩
    rw [le_div_iff₀' hs_inv]; have hle := le_csSup hbdd_s ⟨s⁻¹ • y, ⟨y, hy, rfl⟩, rfl⟩
    rwa [norm_smul, Real.norm_of_nonneg hs_inv.le] at hle

/-- Distributional radius scaling: $\mathcal{R}_\lambda(t) / s \stackrel{d}{=}
\mathcal{R}_{\lambda s}(t / s)$ for `0 ≤ lam` and `0 < s`. -/
theorem yuleMeasure_map_yuleTreeRadius_div (D : ℕ) [NeZero D] {lam s : ℝ}
    (hlam : 0 ≤ lam) (hs : 0 < s) (t : ℝ) :
    (yuleMeasure D lam).map (fun ω ↦ yuleTreeRadius t ω / s) =
      (yuleMeasure D (lam * s)).map (yuleTreeRadius (t / s)) := by
  have hpt : (fun ω : YuleSampleSpace D ↦ yuleTreeRadius t ω / s) =
      yuleTreeRadius (t / s) ∘ scaleYuleSample s :=
    funext fun ω ↦ by
      rw [Function.comp_apply, yuleTreeRadius_scaleYuleSample t hs ω, div_eq_inv_mul]
  rw [hpt, ← Measure.map_map (measurable_yuleTreeRadius D _) (measurable_scaleYuleSample s),
    (measurePreserving_scaleYuleSample D hlam hs).map_eq]

end RadiusBasic

/-! ### 2. Continuity of the radius cumulative distribution in `lam` -/

section RadiusContinuity

private lemma list_sum_ne_top_of_forall (l : List ℝ≥0∞) (hl : ∀ a ∈ l, a ≠ ⊤) : l.sum ≠ ⊤ := by
  induction l with
  | nil => simp
  | cons a as ih =>
    exact ENNReal.add_ne_top.mpr ⟨hl a List.mem_cons_self,
      ih fun b hb ↦ hl b (List.mem_cons_of_mem a hb)⟩

private lemma toReal_list_sum_ennreal (l : List ℝ≥0∞) (hl : ∀ a ∈ l, a ≠ ⊤) :
    l.sum.toReal = (l.map ENNReal.toReal).sum := by
  induction l with
  | nil => simp
  | cons a as ih =>
    simp [ENNReal.toReal_add (hl a List.mem_cons_self)
      (list_sum_ne_top_of_forall as fun b hb ↦ hl b (List.mem_cons_of_mem a hb)),
      ih fun b hb ↦ hl b (List.mem_cons_of_mem a hb)]

private lemma measure_list_biUnion_null {Ω α : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (l : List α) (f : α → Set Ω) (hf : ∀ a ∈ l, μ (f a) = 0) :
    μ (⋃ a ∈ l, f a) = 0 := by
  induction l with
  | nil => simp
  | cons a as ih =>
    rw [show (⋃ x ∈ a :: as, f x) = f a ∪ ⋃ x ∈ as, f x by ext ω; simp]
    exact measure_union_null (hf a List.mem_cons_self)
      (ih fun b hb ↦ hf b (List.mem_cons_of_mem a hb))

private lemma norm_add_smul_eq_finite {D : ℕ} (a v : EuclideanSpace ℝ (Fin D))
    (hv : v ≠ 0) (R : ℝ) : {t : ℝ | ‖a + t • v‖ = R}.Finite := by
  let c₂ : ℝ := ‖v‖ ^ 2; let c₁ : ℝ := 2 * ⟪a, v⟫_ℝ; let c₀ : ℝ := ‖a‖ ^ 2 - R ^ 2
  have hc₂ : c₂ ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hv)
  have hquad : ∀ t : ℝ, ‖a + t • v‖ = R → c₂ * t ^ 2 + c₁ * t + c₀ = 0 := fun t ht ↦ by
    have hsq : ‖a + t • v‖ ^ 2 = R ^ 2 := by rw [ht]
    rw [norm_add_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
      real_inner_smul_right] at hsq
    dsimp [c₂, c₁, c₀]; linarith
  by_cases hne : {t : ℝ | c₂ * t ^ 2 + c₁ * t + c₀ = 0}.Nonempty
  · obtain ⟨t₁, ht₁⟩ := hne
    refine (Set.finite_singleton t₁ |>.union (Set.finite_singleton (-t₁ - c₁ / c₂))).subset ?_
    intro t ht
    have hdiff : (t - t₁) * (c₂ * (t + t₁) + c₁) = 0 := by
      have h1 := hquad t ht; have h2 : c₂ * t₁ ^ 2 + c₁ * t₁ + c₀ = 0 := ht₁
      linear_combination h1 - h2
    rcases mul_eq_zero.mp hdiff with h1 | h2
    · exact Or.inl (sub_eq_zero.mp h1)
    · right; rw [mem_singleton_iff]; field_simp [hc₂]
      linarith [hquad t ht, (show c₂ * t₁ ^ 2 + c₁ * t₁ + c₀ = 0 from ht₁)]
  · rw [Set.not_nonempty_iff_eq_empty] at hne
    exact Set.finite_empty.subset fun t ht ↦ hne ▸ hquad t ht

private abbrev SphereAndRest (D : ℕ) (w : List Bool) : Type :=
  Metric.sphere (0 : EuclideanSpace ℝ (Fin D)) 1 ×
    (({w}ᶜ : Set (List Bool)) → ℝ≥0∞ × Metric.sphere (0 : EuclideanSpace ℝ (Fin D)) 1)

private lemma yuleMeasure_one_ae_norm_add_smul_ne (D : ℕ) [NeZero D] (w : List Bool)
    {a₀ v₀ : SphereAndRest D w → EuclideanSpace ℝ (Fin D)}
    (ha₀ : Measurable a₀) (hv₀ : Measurable v₀) (hv_ne : ∀ q, v₀ q ≠ 0) (R : ℝ) :
    yuleMeasure D 1
      {ω | ‖a₀ ((ω w).2, ({w}ᶜ : Set (List Bool)).domRestrict ω) +
        ((ω w).1).toReal • v₀ ((ω w).2, ({w}ᶜ : Set (List Bool)).domRestrict ω)‖ = R} = 0 := by
  have : Nonempty (Fin D) := Fin.pos_iff_nonempty.mp (NeZero.pos D)
  have : Nontrivial (EuclideanSpace ℝ (Fin D)) := inferInstance
  have _ : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure zero_lt_one
  let P0 := (expWaitingMeasure 1).prod
    (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin D)))
  let Φ : YuleSampleSpace D → ℝ × SphereAndRest D w :=
    fun ω ↦ (((ω w).1).toReal, ((ω w).2, ({w}ᶜ : Set (List Bool)).domRestrict ω))
  have hΦ_meas : Measurable Φ :=
    (ENNReal.measurable_toReal.comp (measurable_fst.comp (measurable_pi_apply w))).prodMk
      ((measurable_snd.comp (measurable_pi_apply w)).prodMk
        (measurable_pi_iff.mpr fun z ↦ measurable_pi_apply z.1))
  have hΦ_law : (yuleMeasure D 1).map Φ =
      (expMeasure 1).prod
        ((TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin D))).prod
          (Measure.infinitePi fun _ : ({w}ᶜ : Set (List Bool)) ↦ P0)) := by
    let ψ₁ : (({w} : Set (List Bool)) → ℝ≥0∞ × Metric.sphere (0 : EuclideanSpace ℝ (Fin D)) 1) →
        ℝ × Metric.sphere (0 : EuclideanSpace ℝ (Fin D)) 1 :=
      fun z ↦ ((z ⟨w, mem_singleton w⟩).1.toReal, (z ⟨w, mem_singleton w⟩).2)
    have hψ₁ : Measurable ψ₁ :=
      (ENNReal.measurable_toReal.comp (measurable_fst.comp (measurable_pi_apply _))).prodMk
        (measurable_snd.comp (measurable_pi_apply _))
    let assoc := (MeasurableEquiv.prodAssoc (α := ℝ)
      (β := Metric.sphere (0 : EuclideanSpace ℝ (Fin D)) 1)
      (γ := ({w}ᶜ : Set (List Bool)) → ℝ≥0∞ × Metric.sphere (0 : EuclideanSpace ℝ (Fin D)) 1))
    have hdisj : Disjoint ({w} : Set (List Bool)) ({w}ᶜ : Set (List Bool)) :=
      Set.disjoint_singleton_left.mpr (Set.notMem_compl_iff.mpr rfl)
    have hpair := TauCeti.Probability.infinitePi_map_pair_domRestrict (fun _ : List Bool ↦ P0) hdisj
    have hcomp : Φ = assoc ∘ Prod.map ψ₁ id ∘
        fun ω : YuleSampleSpace D ↦ (({w} : Set (List Bool)).domRestrict ω,
          ({w}ᶜ : Set (List Bool)).domRestrict ω) := rfl
    rw [yuleMeasure_def, hcomp,
      ← Measure.map_map assoc.measurable ((hψ₁.prodMap measurable_id).comp
        ((Set.measurable_restrict _).prodMk (Set.measurable_restrict _))),
      ← Measure.map_map (hψ₁.prodMap measurable_id)
        ((Set.measurable_restrict _).prodMk (Set.measurable_restrict _)),
      hpair, ← Measure.map_prod_map _ _ hψ₁ measurable_id, Measure.map_id]
    have hψ₁_law : (Measure.infinitePi fun _ : ({w} : Set (List Bool)) ↦ P0).map ψ₁ =
        (expMeasure 1).prod
          (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin D))) := by
      have hev : ψ₁ = Prod.map ENNReal.toReal id ∘
          fun z : ({w} : Set (List Bool)) → ℝ≥0∞ × Metric.sphere (0 : EuclideanSpace ℝ (Fin D)) 1 ↦
            z ⟨w, mem_singleton w⟩ := rfl
      rw [hev, ← Measure.map_map (ENNReal.measurable_toReal.prodMap measurable_id)
          (measurable_pi_apply _), Measure.infinitePi_map_eval,
        ← Measure.map_prod_map _ _ ENNReal.measurable_toReal measurable_id, Measure.map_id,
        expWaitingMeasure_map_toReal zero_lt_one]
    rw [hψ₁_law]
    have _ : IsProbabilityMeasure
        (Measure.infinitePi fun _ : ({w}ᶜ : Set (List Bool)) ↦ P0) := inferInstance
    refine (Measure.prod_eq fun s t hs ht ↦ ?_).symm
    rw [Measure.map_apply assoc.measurable (hs.prod ht),
      Measure.prod_apply (assoc.measurable (hs.prod ht))]
    have hsec1 : ∀ p : ℝ × Metric.sphere (0 : EuclideanSpace ℝ (Fin D)) 1,
        (Measure.infinitePi fun _ : ({w}ᶜ : Set (List Bool)) ↦ P0)
          (Prod.mk p ⁻¹' ((assoc : _ → _) ⁻¹' (s ×ˢ t))) =
        s.indicator (fun _ ↦
          (Measure.infinitePi fun _ : ({w}ᶜ : Set (List Bool)) ↦ P0)
            (Prod.mk p.2 ⁻¹' t)) p.1 := by
      intro p; by_cases hp : p.1 ∈ s
      · rw [indicator_of_mem hp]; congr 1; ext z
        change (p.1 ∈ s ∧ (p.2, z) ∈ t) ↔ (p.2, z) ∈ t
        exact ⟨fun ⟨_, h2⟩ ↦ h2, fun h2 ↦ ⟨hp, h2⟩⟩
      · rw [indicator_of_notMem hp]
        have hemp : Prod.mk p ⁻¹' ((assoc : _ → _) ⁻¹' (s ×ˢ t)) = ∅ := by
          ext z; change (p.1 ∈ s ∧ (p.2, z) ∈ t) ↔ False
          exact ⟨fun ⟨h1, _⟩ ↦ hp h1, False.elim⟩
        rw [hemp, measure_empty]
    simp only [hsec1]
    have hsec2 : ∀ x : ℝ,
        ∫⁻ y : Metric.sphere (0 : EuclideanSpace ℝ (Fin D)) 1,
          s.indicator (fun _ ↦
            (Measure.infinitePi fun _ : ({w}ᶜ : Set (List Bool)) ↦ P0)
              (Prod.mk y ⁻¹' t)) x
            ∂(TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin D))) =
        s.indicator (fun _ ↦
          ((TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin D))).prod
            (Measure.infinitePi fun _ : ({w}ᶜ : Set (List Bool)) ↦ P0)) t) x := by
      intro x; by_cases hx : x ∈ s
      · simp only [indicator_of_mem hx, Measure.prod_apply ht]
      · simp only [indicator_of_notMem hx, lintegral_const, zero_mul]
    have hint_meas : AEMeasurable
        (fun p : ℝ × Metric.sphere (0 : EuclideanSpace ℝ (Fin D)) 1 ↦
          s.indicator (fun _ ↦
            (Measure.infinitePi fun _ : ({w}ᶜ : Set (List Bool)) ↦ P0)
              (Prod.mk p.2 ⁻¹' t)) p.1)
        ((ProbabilityTheory.expMeasure 1).prod
          (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin D)))) :=
      ((measurable_measure_prodMk_left ht).comp measurable_snd
        |>.indicator (measurable_fst hs)).aemeasurable
    rw [lintegral_prod _ hint_meas, lintegral_congr hsec2,
      lintegral_indicator hs, setLIntegral_const, mul_comm]
  let E : Set (ℝ × SphereAndRest D w) := {p | ‖a₀ p.2 + p.1 • v₀ p.2‖ = R}
  have hE_meas : MeasurableSet E :=
    measurableSet_eq_fun
      ((ha₀.comp measurable_snd).add (measurable_fst.smul (hv₀.comp measurable_snd))).norm
      measurable_const
  rw [show {ω | ‖a₀ ((ω w).2, ({w}ᶜ : Set (List Bool)).domRestrict ω) +
        ((ω w).1).toReal • v₀ ((ω w).2, ({w}ᶜ : Set (List Bool)).domRestrict ω)‖ = R} =
      Φ ⁻¹' E from rfl,
    ← Measure.map_apply hΦ_meas hE_meas, hΦ_law, Measure.prod_apply_symm hE_meas]
  have _ : NullSingletonClass (expMeasure 1) := TauCeti.Probability.nullSingletonClass_expMeasure 1
  have hsec : ∀ q, expMeasure 1 ((fun t : ℝ ↦ (t, q)) ⁻¹' E) = 0 := fun q ↦
    (norm_add_smul_eq_finite (a₀ q) (v₀ q) (hv_ne q) R).countable.measure_zero _
  simp [hsec]

private lemma measurable_rest_birthPos {D : ℕ} (w : List Bool) :
    Measurable (fun q : SphereAndRest D w ↦
      ((strictPrefixes w).map (fun z ↦
        if hz : z ∈ ({w}ᶜ : Set (List Bool)) then
          ((q.2 (⟨z, hz⟩ : ({w}ᶜ : Set (List Bool)))).1).toReal •
            ((q.2 (⟨z, hz⟩ : ({w}ᶜ : Set (List Bool)))).2 : EuclideanSpace ℝ (Fin D))
        else 0)).sum) := by
  induction strictPrefixes w with
  | nil => exact measurable_const
  | cons z zs ih =>
    simp only [List.map_cons, List.sum_cons]; refine Measurable.add ?_ ih
    split_ifs with hz
    · exact (ENNReal.measurable_toReal.comp (measurable_fst.comp
        ((measurable_pi_apply (⟨z, hz⟩ : ({w}ᶜ : Set (List Bool)))).comp
          measurable_snd))).smul
        (measurable_subtype_coe.comp (measurable_snd.comp
          ((measurable_pi_apply (⟨z, hz⟩ : ({w}ᶜ : Set (List Bool)))).comp
            measurable_snd)))
    · exact measurable_const

private lemma yuleMeasure_one_yuleBirthPos_norm_eq_zero (D : ℕ) [NeZero D]
    (w : List Bool) (b : Bool) (R : ℝ) :
    yuleMeasure D 1 {ω | ‖yuleBirthPos 0 (w ++ [b]) ω‖ = R} = 0 := by
  have heq : {ω : YuleSampleSpace D | ‖yuleBirthPos 0 (w ++ [b]) ω‖ = R} =
      {ω | ‖((strictPrefixes w).map (fun z ↦
        if hz : z ∈ ({w}ᶜ : Set (List Bool)) then
          ((({w}ᶜ : Set (List Bool)).domRestrict ω ⟨z, hz⟩).1).toReal •
            ((({w}ᶜ : Set (List Bool)).domRestrict ω ⟨z, hz⟩).2 : EuclideanSpace ℝ (Fin D))
        else 0)).sum + ((ω w).1).toReal • ((ω w).2 : EuclideanSpace ℝ (Fin D))‖ = R} := by
    ext ω
    have hsum : ((strictPrefixes w).map (fun z ↦
        if hz : z ∈ ({w}ᶜ : Set (List Bool)) then
          ((({w}ᶜ : Set (List Bool)).domRestrict ω ⟨z, hz⟩).1).toReal •
            ((({w}ᶜ : Set (List Bool)).domRestrict ω ⟨z, hz⟩).2 : EuclideanSpace ℝ (Fin D))
        else 0)).sum =
        ((strictPrefixes w).map (fun z ↦
          ((ω z).1).toReal • ((ω z).2 : EuclideanSpace ℝ (Fin D)))).sum :=
      congrArg List.sum (List.map_congr_left fun z hz ↦ by simp [(mem_strictPrefixes.mp hz).2])
    simp only [Set.mem_ofPred_eq, yuleBirthPos_def, zero_add, strictPrefixes_append_singleton,
      List.map_append, List.map_singleton, List.sum_append, List.sum_singleton, hsum]
  rw [heq]
  exact yuleMeasure_one_ae_norm_add_smul_ne D w (measurable_rest_birthPos w)
    (measurable_subtype_coe.comp measurable_fst)
    (fun q ↦ ne_zero_of_mem_sphere one_ne_zero q.1) R

private lemma norm_le_endpoint_of_mem_Icc {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    (p v : E) {L s : ℝ} (hL : 0 ≤ L) (hs : s ∈ Icc 0 L) :
    ‖p + s • v‖ ≤ max ‖p‖ ‖p + L • v‖ := by
  rcases eq_or_lt_of_le hL with rfl | hpos
  · simp [le_antisymm hs.2 hs.1]
  · let θ := s / L
    have hθ0 : 0 ≤ θ := div_nonneg hs.1 hpos.le; have hθ1 : θ ≤ 1 := (div_le_one hpos).mpr hs.2
    have hcomb : p + s • v = (1 - θ) • p + θ • (p + L • v) := by
      calc p + s • v = (1 - θ + θ) • p + (θ * L) • v := by simp [θ, div_mul_cancel₀ s hpos.ne']
        _ = (1 - θ) • p + θ • (p + L • v) := by module
    rw [hcomb]
    calc ‖(1 - θ) • p + θ • (p + L • v)‖
        ≤ ‖(1 - θ) • p‖ + ‖θ • (p + L • v)‖ := norm_add_le _ _
      _ = (1 - θ) * ‖p‖ + θ * ‖p + L • v‖ := by
          rw [norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr hθ1),
            norm_smul, Real.norm_of_nonneg hθ0]
      _ ≤ (1 - θ) * max ‖p‖ ‖p + L • v‖ + θ * max ‖p‖ ‖p + L • v‖ :=
          add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) (sub_nonneg.mpr hθ1))
            (mul_le_mul_of_nonneg_left (le_max_right _ _) hθ0)
      _ = max ‖p‖ ‖p + L • v‖ := by ring

/-- Under unit intensity, the tree radius at time `T > 0` has no atoms in `(0, T)`. -/
theorem yuleMeasure_one_yuleTreeRadius_eq_zero (D : ℕ) [NeZero D] {T R : ℝ}
    (hR0 : 0 < R) (hRT : R < T) :
    yuleMeasure D 1 {ω | yuleTreeRadius T ω = R} = 0 := by
  have hT : 0 < T := hR0.trans hRT; let P := yuleMeasure D 1
  have hNfin : P {ω | ¬ {u : List Bool | yuleBirthTime u ω ≤ ENNReal.ofReal T}.Finite} = 0 := by
    have hae := ae_finite_yuleBirthTime_le D zero_le_one T
    rwa [max_eq_left hT.le, ae_iff] at hae
  let B_leaf (u : List Bool) : Set (YuleSampleSpace D) :=
    {ω | u ≠ [] ∧ yuleBirthTime u ω ≤ ENNReal.ofReal T ∧
      ‖yuleBirthPos 0 u ω + (T - (yuleBirthTime u ω).toReal) •
        ((ω u).2 : EuclideanSpace ℝ (Fin D))‖ = R}
  have hB_zero : ∀ u : List Bool, P (B_leaf u) = 0 := by
    intro u; by_cases hu : u = []
    · subst hu; simp [B_leaf]
    have hdecomp : B_leaf u ⊆
        ⋃ w ∈ strictPrefixes u,
          {ω | (ω w).2 ≠ (ω u).2 ∧
            (∀ z ∈ strictPrefixes u, w <+: z → z ≠ w → (ω z).2 = (ω u).2) ∧
            yuleBirthTime u ω ≤ ENNReal.ofReal T ∧
            ‖yuleBirthPos 0 u ω + (T - (yuleBirthTime u ω).toReal) •
              ((ω u).2 : EuclideanSpace ℝ (Fin D))‖ = R} := by
      intro ω ⟨_, hbu, hnorm⟩
      by_cases hall : ∀ w ∈ strictPrefixes u, (ω w).2 = (ω u).2
      · exfalso
        have hall_fin : ∀ a ∈ (strictPrefixes u).map (fun z ↦ (ω z).1), a ≠ ⊤ := by
          rintro a ha rfl; rcases List.mem_map.mp ha with ⟨z, hz, htop⟩
          have hle_z : (ω z).1 ≤ ((strictPrefixes u).map (fun w ↦ (ω w).1)).sum :=
            List.le_sum_of_mem (List.mem_map_of_mem hz)
          rw [htop] at hle_z
          exact ENNReal.ofReal_ne_top (top_unique (hle_z.trans hbu))
        have hpos_eq : yuleBirthPos 0 u ω =
            (yuleBirthTime u ω).toReal • ((ω u).2 : EuclideanSpace ℝ (Fin D)) := by
          rw [yuleBirthPos_def, zero_add, yuleBirthTime_def, toReal_list_sum_ennreal _ hall_fin,
            List.map_map]
          have hmap : (strictPrefixes u).map
              (fun z ↦ ((ω z).1).toReal • ((ω z).2 : EuclideanSpace ℝ (Fin D))) =
              ((strictPrefixes u).map (fun z ↦ ((ω z).1).toReal)).map
                (· • ((ω u).2 : EuclideanSpace ℝ (Fin D))) := by
            rw [List.map_map]; exact List.map_congr_left fun z hz ↦ by simp [hall z hz]
          rw [hmap]; simp only [Function.comp_def]
          induction (strictPrefixes u).map (fun z ↦ ((ω z).1).toReal) with
          | nil => simp | cons r rs ih => simp [add_smul, ih]
        rw [hpos_eq, ← add_smul, add_sub_cancel, norm_smul, Real.norm_of_nonneg hT.le,
          norm_eq_of_mem_sphere (ω u).2, mul_one] at hnorm; linarith
      · push Not at hall; classical
        let bad := (strictPrefixes u).toFinset.filter (fun w ↦ (ω w).2 ≠ (ω u).2)
        have hbad_ne : bad.Nonempty := by
          obtain ⟨w, hw, hne⟩ := hall
          exact ⟨w, Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hw, hne⟩⟩
        obtain ⟨w, hw_mem, hw_max⟩ := bad.exists_max_image List.length hbad_ne
        refine mem_iUnion₂.mpr ⟨w, List.mem_toFinset.mp (Finset.mem_filter.mp hw_mem).1,
          (Finset.mem_filter.mp hw_mem).2, ?_, hbu, hnorm⟩
        intro z hz_sp hwm hzw; by_contra hzne
        have hlen_le := hw_max z (Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hz_sp, hzne⟩)
        rcases hwm with ⟨k, rfl⟩
        cases k with | nil => exact hzw (by simp) | cons c k' => simp at hlen_le
    refine measure_mono_null hdecomp (measure_list_biUnion_null P _ _ fun w hw_sp ↦ ?_)
    have hwu_pre : w <+: u := (mem_strictPrefixes.mp hw_sp).1
    have hwu_ne : w ≠ u := (mem_strictPrefixes.mp hw_sp).2
    have hu_compl : u ∈ ({w}ᶜ : Set (List Bool)) := mem_compl_singleton_iff.mpr hwu_ne.symm
    let a₀ : SphereAndRest D w → EuclideanSpace ℝ (Fin D) := fun q ↦
      ((strictPrefixes w).map (fun z ↦
        if hz : z ∈ ({w}ᶜ : Set (List Bool)) then
          ((q.2 (⟨z, hz⟩ : ({w}ᶜ : Set (List Bool)))).1).toReal •
            ((q.2 (⟨z, hz⟩ : ({w}ᶜ : Set (List Bool)))).2 : EuclideanSpace ℝ (Fin D))
        else 0)).sum +
      (T - ((strictPrefixes w).map (fun z ↦
        if hz : z ∈ ({w}ᶜ : Set (List Bool)) then
          ((q.2 (⟨z, hz⟩ : ({w}ᶜ : Set (List Bool)))).1).toReal
        else 0)).sum) • ((q.2 (⟨u, hu_compl⟩ : ({w}ᶜ : Set (List Bool)))).2 :
          EuclideanSpace ℝ (Fin D))
    let v₀ : SphereAndRest D w → EuclideanSpace ℝ (Fin D) := fun q ↦
      if (q.1 : EuclideanSpace ℝ (Fin D)) =
          (q.2 (⟨u, hu_compl⟩ : ({w}ᶜ : Set (List Bool)))).2 then
        (q.1 : EuclideanSpace ℝ (Fin D))
      else
        (q.1 : EuclideanSpace ℝ (Fin D)) -
          (q.2 (⟨u, hu_compl⟩ : ({w}ᶜ : Set (List Bool)))).2
    have heu : Measurable (fun q : SphereAndRest D w ↦
        ((q.2 (⟨u, hu_compl⟩ : ({w}ᶜ : Set (List Bool)))).2 : EuclideanSpace ℝ (Fin D))) :=
      measurable_subtype_coe.comp (measurable_snd.comp
        ((measurable_pi_apply (⟨u, hu_compl⟩ : ({w}ᶜ : Set (List Bool)))).comp measurable_snd))
    have hbt : Measurable (fun q : SphereAndRest D w ↦
        ((strictPrefixes w).map (fun z ↦
          if hz : z ∈ ({w}ᶜ : Set (List Bool)) then
            ((q.2 (⟨z, hz⟩ : ({w}ᶜ : Set (List Bool)))).1).toReal
          else 0)).sum) := by
      induction strictPrefixes w with
      | nil => exact measurable_const
      | cons z zs ih =>
        simp only [List.map_cons, List.sum_cons]; refine Measurable.add ?_ ih
        split_ifs with hz
        · exact ENNReal.measurable_toReal.comp (measurable_fst.comp
            ((measurable_pi_apply (⟨z, hz⟩ : ({w}ᶜ : Set (List Bool)))).comp measurable_snd))
        · exact measurable_const
    have hew : Measurable (fun q : SphereAndRest D w ↦ (q.1 : EuclideanSpace ℝ (Fin D))) :=
      measurable_subtype_coe.comp measurable_fst
    have hv₀_meas : Measurable v₀ :=
      Measurable.ite (measurableSet_eq_fun hew heu) hew (hew.sub heu)
    refine measure_mono_null ?_ (yuleMeasure_one_ae_norm_add_smul_ne D w
      ((measurable_rest_birthPos w).add (((measurable_const (a := T)).sub hbt).smul heu))
      hv₀_meas
      (fun q ↦ by dsimp [v₀]; split_ifs with h; exacts [ne_zero_of_mem_sphere one_ne_zero q.1,
        sub_ne_zero.mpr h]) R)
    intro ω ⟨hw_ne, hrest, hbu, hnorm⟩
    have hsp_split : ∃ mid : List (List Bool),
        strictPrefixes u = strictPrefixes w ++ (w :: mid) ∧
        ∀ z ∈ mid, z ∈ strictPrefixes u ∧ w <+: z ∧ z ≠ w := by
      rcases hwu_pre with ⟨k, rfl⟩; cases k with
      | nil => exact absurd (by simp) hwu_ne
      | cons c k' =>
        refine ⟨(strictPrefixes k').map (fun r ↦ w ++ (c :: r)), ?_, ?_⟩
        · rw [strictPrefixes_append, strictPrefixes_cons, List.map_cons, List.map_map]; simp
        · intro z hz; rcases List.mem_map.mp hz with ⟨r, hr, rfl⟩
          refine ⟨mem_strictPrefixes.mpr ⟨?_, fun h ↦ (mem_strictPrefixes.mp hr).2
            (List.cons.inj (List.append_cancel_left h)).2⟩, ⟨c :: r, rfl⟩, fun h ↦ by simp at h⟩
          rcases (mem_strictPrefixes.mp hr).1 with ⟨s, rfl⟩; exact ⟨s, by simp [List.append_assoc]⟩
    obtain ⟨mid, hsp_eq, hmid⟩ := hsp_split
    have hall_fin_u : ∀ a ∈ (strictPrefixes u).map (fun z ↦ (ω z).1), a ≠ ⊤ := by
      rintro a ha rfl; rcases List.mem_map.mp ha with ⟨z, hz, htop⟩
      have hle_z : (ω z).1 ≤ ((strictPrefixes u).map (fun w ↦ (ω w).1)).sum :=
        List.le_sum_of_mem (List.mem_map_of_mem hz)
      rw [htop] at hle_z
      exact ENNReal.ofReal_ne_top (top_unique (hle_z.trans hbu))
    have htime_u : (yuleBirthTime u ω).toReal =
        ((strictPrefixes w).map (fun z ↦ ((ω z).1).toReal)).sum +
          ((ω w).1).toReal + (mid.map (fun z ↦ ((ω z).1).toReal)).sum := by
      rw [yuleBirthTime_def, toReal_list_sum_ennreal _ hall_fin_u, hsp_eq,
        List.map_append, List.map_cons, List.map_append, List.map_cons,
        List.sum_append, List.sum_cons, List.map_map, List.map_map, add_assoc]
      simp only [Function.comp_def]
    have hpos_u : yuleBirthPos 0 u ω =
        ((strictPrefixes w).map (fun z ↦
          ((ω z).1).toReal • ((ω z).2 : EuclideanSpace ℝ (Fin D)))).sum +
        ((ω w).1).toReal • ((ω w).2 : EuclideanSpace ℝ (Fin D)) +
        (mid.map (fun z ↦ ((ω z).1).toReal)).sum • ((ω u).2 : EuclideanSpace ℝ (Fin D)) := by
      rw [yuleBirthPos_def, zero_add, hsp_eq, List.map_append, List.map_cons,
        List.sum_append, List.sum_cons, add_assoc]; congr 2
      have hmap_mid : mid.map (fun z ↦
          ((ω z).1).toReal • ((ω z).2 : EuclideanSpace ℝ (Fin D))) =
          (mid.map (fun z ↦ ((ω z).1).toReal)).map
            (· • ((ω u).2 : EuclideanSpace ℝ (Fin D))) := by
        rw [List.map_map]; refine List.map_congr_left fun z hz ↦ ?_
        have hd := congrArg Subtype.val (hrest z (hmid z hz).1 (hmid z hz).2.1 (hmid z hz).2.2)
        simp [hd]
      rw [hmap_mid]
      induction mid.map (fun z ↦ ((ω z).1).toReal) with
      | nil => simp | cons r rs ih => simp [add_smul, ih]
    have hbw_pos : ((strictPrefixes w).map (fun z ↦
        if z ∈ ({w}ᶜ : Set (List Bool)) then
          ((ω z).1).toReal • ((ω z).2 : EuclideanSpace ℝ (Fin D))
        else 0)).sum =
        ((strictPrefixes w).map (fun z ↦
          ((ω z).1).toReal • ((ω z).2 : EuclideanSpace ℝ (Fin D)))).sum :=
      congrArg List.sum (List.map_congr_left fun z hz ↦ by simp [(mem_strictPrefixes.mp hz).2])
    have hbw_time : ((strictPrefixes w).map (fun z ↦
        if z ∈ ({w}ᶜ : Set (List Bool)) then ((ω z).1).toReal else 0)).sum =
        ((strictPrefixes w).map (fun z ↦ ((ω z).1).toReal)).sum :=
      congrArg List.sum (List.map_congr_left fun z hz ↦ by simp [(mem_strictPrefixes.mp hz).2])
    have hvec_eq :
        a₀ ((ω w).2, ({w}ᶜ : Set (List Bool)).domRestrict ω) +
          ((ω w).1).toReal • v₀ ((ω w).2, ({w}ᶜ : Set (List Bool)).domRestrict ω) =
        yuleBirthPos 0 u ω + (T - (yuleBirthTime u ω).toReal) •
          ((ω u).2 : EuclideanSpace ℝ (Fin D)) := by
      have hdir_ne : ((ω w).2 : EuclideanSpace ℝ (Fin D)) ≠
          ((ω u).2 : EuclideanSpace ℝ (Fin D)) := fun h ↦ hw_ne (Subtype.ext h)
      dsimp [a₀, v₀]; simp only [hdir_ne, ↓reduceIte]
      rw [hbw_pos, hbw_time, hpos_u, htime_u, smul_sub]
      have hrearr4 (A B C E : EuclideanSpace ℝ (Fin D)) :
          (A + B) + (C - E) = A + C + (B - E) := by
        rw [sub_eq_add_neg, sub_eq_add_neg, ← add_assoc, ← add_assoc]
        congr 1
        rw [add_assoc, add_comm B, ← add_assoc]
      have hrearr :
          (((strictPrefixes w).map (fun z ↦
              ((ω z).1).toReal • ((ω z).2 : EuclideanSpace ℝ (Fin D)))).sum +
            (T - ((strictPrefixes w).map (fun z ↦ ((ω z).1).toReal)).sum) •
              ((ω u).2 : EuclideanSpace ℝ (Fin D))) +
          (((ω w).1).toReal • ((ω w).2 : EuclideanSpace ℝ (Fin D)) -
            ((ω w).1).toReal • ((ω u).2 : EuclideanSpace ℝ (Fin D))) =
          ((strictPrefixes w).map (fun z ↦
              ((ω z).1).toReal • ((ω z).2 : EuclideanSpace ℝ (Fin D)))).sum +
            ((ω w).1).toReal • ((ω w).2 : EuclideanSpace ℝ (Fin D)) +
            ((T - ((strictPrefixes w).map (fun z ↦ ((ω z).1).toReal)).sum) -
              ((ω w).1).toReal) • ((ω u).2 : EuclideanSpace ℝ (Fin D)) := by
        rw [sub_smul _ ((ω w).1).toReal]
        exact hrearr4 _ _ _ _
      rw [hrearr]
      have hmid_comb :
          ((strictPrefixes w).map (fun z ↦
              ((ω z).1).toReal • ((ω z).2 : EuclideanSpace ℝ (Fin D)))).sum +
            ((ω w).1).toReal • ((ω w).2 : EuclideanSpace ℝ (Fin D)) +
            (mid.map (fun z ↦ ((ω z).1).toReal)).sum • ((ω u).2 : EuclideanSpace ℝ (Fin D)) +
          (T - (((strictPrefixes w).map (fun z ↦ ((ω z).1).toReal)).sum +
            ((ω w).1).toReal + (mid.map (fun z ↦ ((ω z).1).toReal)).sum)) •
            ((ω u).2 : EuclideanSpace ℝ (Fin D)) =
          ((strictPrefixes w).map (fun z ↦
              ((ω z).1).toReal • ((ω z).2 : EuclideanSpace ℝ (Fin D)))).sum +
            ((ω w).1).toReal • ((ω w).2 : EuclideanSpace ℝ (Fin D)) +
            ((mid.map (fun z ↦ ((ω z).1).toReal)).sum +
              (T - (((strictPrefixes w).map (fun z ↦ ((ω z).1).toReal)).sum +
                ((ω w).1).toReal + (mid.map (fun z ↦ ((ω z).1).toReal)).sum))) •
              ((ω u).2 : EuclideanSpace ℝ (Fin D)) := by
        rw [add_smul, add_assoc]
      rw [hmid_comb]
      congr 2; ring
    change ‖a₀ ((ω w).2, ({w}ᶜ : Set (List Bool)).domRestrict ω) +
      ((ω w).1).toReal • v₀ ((ω w).2, ({w}ᶜ : Set (List Bool)).domRestrict ω)‖ = R
    rw [hvec_eq]; exact hnorm
  have hsub : {ω : YuleSampleSpace D | yuleTreeRadius T ω = R} ⊆
      {ω | ¬ {u : List Bool | yuleBirthTime u ω ≤ ENNReal.ofReal T}.Finite} ∪
        (⋃ p : List Bool × Bool, {ω | ‖yuleBirthPos 0 (p.1 ++ [p.2]) ω‖ = R}) ∪
        (⋃ u : List Bool, B_leaf u) := by
    intro ω hR
    by_cases hfin : {u : List Bool | yuleBirthTime u ω ≤ ENNReal.ofReal T}.Finite
    · simp only [mem_union]
      have hcomp_set : IsCompact (yuleTreeSet 0 T ω) :=
        isCompact_yuleTreeSet_of_finite 0 T (by rwa [max_eq_left hT.le])
      obtain ⟨y, hy_mem, hy_max⟩ :=
        hcomp_set.exists_isMaxOn ⟨0, mem_yuleTreeSet_self 0 T ω⟩ continuous_norm.continuousOn
      have hy_norm : ‖y‖ = R := by
        rw [← hR, yuleTreeRadius_def]
        exact le_antisymm (le_csSup (bddAbove_norm_yuleTreeSet T ω) ⟨y, hy_mem, rfl⟩)
          (csSup_le (nonempty_norm_yuleTreeSet T ω) fun r ⟨z, hz, hr⟩ ↦ hr ▸ hy_max hz)
      rcases hy_mem with hy0 | hy_u
      · rw [hy0, norm_zero] at hy_norm; linarith
      rcases mem_iUnion.mp hy_u with ⟨u, hu⟩; rw [yuleNodeSeg_def, max_eq_left hT.le] at hu
      split_ifs at hu with hbu
      · rcases hu with ⟨s, hs, rfl⟩; have hlen_nn := yuleSegLen_nonneg T u ω
        have hmax_end := norm_le_endpoint_of_mem_Icc (yuleBirthPos 0 u ω)
          ((ω u).2 : EuclideanSpace ℝ (Fin D)) hlen_nn hs
        rw [hy_norm] at hmax_end
        rcases le_max_iff.mp hmax_end with hleft | hright
        · have heq_left : ‖yuleBirthPos 0 u ω‖ = R :=
            le_antisymm (hR ▸ norm_le_yuleTreeRadius (subset_yuleTreeSet_yuleNodeSeg 0 T u ω (by
              rw [yuleNodeSeg_def, max_eq_left hT.le, ite_eq_left hbu]
              exact ⟨0, ⟨le_rfl, hlen_nn⟩, by simp⟩))) hleft
          induction u using List.reverseRecOn with
          | nil => simp at heq_left; linarith
          | append_singleton w c _ =>
            left; right; simp only [mem_iUnion, Set.mem_ofPred_eq]; exact ⟨(w, c), heq_left⟩
        · have heq_right : ‖yuleBirthPos 0 u ω + yuleSegLen T u ω •
              ((ω u).2 : EuclideanSpace ℝ (Fin D))‖ = R :=
            le_antisymm (hR ▸ norm_le_yuleTreeRadius (subset_yuleTreeSet_yuleNodeSeg 0 T u ω (by
              rw [yuleNodeSeg_def, max_eq_left hT.le, ite_eq_left hbu]
              exact ⟨yuleSegLen T u ω, ⟨hlen_nn, le_rfl⟩, rfl⟩))) hright
          by_cases hsp : yuleSplitTime u ω ≤ ENNReal.ofReal T
          · have hlen_eq : yuleSegLen T u ω = ((ω u).1).toReal := by
              rw [yuleSegLen_of_pos hT, min_eq_right hsp, yuleSplitTime_def,
                ENNReal.add_sub_cancel_left (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hbu)]
            rw [hlen_eq, ← show yuleBirthPos 0 (u ++ [false]) ω =
              yuleBirthPos 0 u ω + ((ω u).1).toReal • ((ω u).2 : EuclideanSpace ℝ (Fin D)) by
              simp [yuleBirthPos_append, yuleBirthPos_cons, yuleBirthPos_nil]] at heq_right
            left; right; simp only [mem_iUnion, Set.mem_ofPred_eq]; exact ⟨(u, false), heq_right⟩
          · push Not at hsp
            rw [yuleSegLen_of_pos hT, min_eq_left hsp.le,
              ENNReal.toReal_sub_of_le hbu ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hT.le]
              at heq_right
            by_cases hu_nil : u = []
            · subst hu_nil
              simp [norm_smul, Real.norm_of_nonneg hT.le, norm_eq_of_mem_sphere] at heq_right
              linarith
            · right; simp only [mem_iUnion, B_leaf, Set.mem_ofPred_eq]
              exact ⟨u, hu_nil, hbu, heq_right⟩
      · exact False.elim (Set.notMem_empty _ hu)
    · exact Or.inl (Or.inl hfin)
  exact measure_mono_null hsub (measure_union_null (measure_union_null hNfin
    (measure_iUnion_null fun p ↦ yuleMeasure_one_yuleBirthPos_norm_eq_zero D p.1 p.2 R))
    (measure_iUnion_null hB_zero))

/-- Continuity of $\lambda \mapsto \mathbb{P}(\mathcal{R}_\lambda(t) \le r)$ on $[0, \infty)$ for
every `D ≥ 1`, `0 < t`, and `0 < r`. -/
theorem continuous_yuleMeasure_real_yuleTreeRadius_le (D : ℕ) [NeZero D] {t r : ℝ}
    (ht : 0 < t) (hr : 0 < r) :
    ContinuousOn (fun lam : ℝ ↦ (yuleMeasure D lam).real {ω | yuleTreeRadius t ω ≤ r})
      (Set.Ici (0 : ℝ)) := by
  by_cases htr : t ≤ r
  · have hconst : (fun lam : ℝ ↦ (yuleMeasure D lam).real {ω | yuleTreeRadius t ω ≤ r}) =
        fun _ ↦ 1 := funext fun lam ↦ by
      rw [show {ω : YuleSampleSpace D | yuleTreeRadius t ω ≤ r} = Set.univ by
        ext ω; simp [((yuleTreeRadius_le_max t ω).trans_eq (max_eq_left ht.le)).trans htr],
        probReal_univ]
    rw [hconst]; exact continuousOn_const
  push Not at htr
  intro lam₀ hlam₀
  rcases eq_or_lt_of_le (Set.mem_Ici.mp hlam₀) with rfl | hlam₀_pos
  · have hsub_wait : ∀ ω : YuleSampleSpace D,
        yuleTreeRadius t ω ≤ r → (ω []).1 ≤ ENNReal.ofReal t := by
      intro ω hle; by_cases hwait : (ω []).1 ≤ ENNReal.ofReal t
      · exact hwait
      · exfalso; push Not at hwait
        have ht_mem : t • ((ω []).2 : EuclideanSpace ℝ (Fin D)) ∈ yuleTreeSet 0 t ω := by
          rw [yuleTreeSet_of_lt_root_wait (0 : EuclideanSpace ℝ (Fin D)) ht.le hwait]
          exact ⟨t, ⟨ht.le, le_rfl⟩, by simp⟩
        have hnorm_t : ‖t • ((ω []).2 : EuclideanSpace ℝ (Fin D))‖ = t := by
          rw [norm_smul, Real.norm_of_nonneg ht.le, norm_eq_of_mem_sphere (ω []).2, mul_one]
        linarith [(hnorm_t ▸ norm_le_yuleTreeRadius ht_mem).trans hle]
    have hf0 : (yuleMeasure D 0).real {ω | yuleTreeRadius t ω ≤ r} = 0 := by
      have hnull : yuleMeasure D 0 {ω | (ω []).1 ≤ ENNReal.ofReal t} = 0 := by
        rw [show {ω : YuleSampleSpace D | (ω []).1 ≤ ENNReal.ofReal t} =
            (fun ω ↦ (ω []).1) ⁻¹' Iic (ENNReal.ofReal t) from rfl,
          (measurePreserving_fst_eval_yuleMeasure D 0 []).measure_preimage
            measurableSet_Iic.nullMeasurableSet, expWaitingMeasure_Iic_ofReal le_rfl ht.le]
        simp
      rw [measureReal_def, measure_mono_null (fun ω h ↦ hsub_wait ω h) hnull, ENNReal.toReal_zero]
    rw [ContinuousWithinAt, hf0]
    have hlim_r : Tendsto (fun lam : ℝ ↦ 1 - Real.exp (-lam * t)) (𝓝[Set.Ici 0] 0) (𝓝 0) := by
      have hc : ContinuousWithinAt (fun lam : ℝ ↦ 1 - Real.exp (-lam * t)) (Set.Ici 0) 0 :=
        (by fun_prop : Continuous fun lam : ℝ ↦ 1 - Real.exp (-lam * t)).continuousWithinAt
      rw [ContinuousWithinAt] at hc; simpa using hc
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
      tendsto_const_nhds hlim_r (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_
    filter_upwards [self_mem_nhdsWithin] with lam (hlam : 0 ≤ lam)
    calc (yuleMeasure D lam).real {ω | yuleTreeRadius t ω ≤ r}
        ≤ (yuleMeasure D lam).real {ω | (ω []).1 ≤ ENNReal.ofReal t} := measureReal_mono hsub_wait
      _ = 1 - Real.exp (-lam * t) := by
          rw [measureReal_def,
            show {ω : YuleSampleSpace D | (ω []).1 ≤ ENNReal.ofReal t} =
              (fun ω ↦ (ω []).1) ⁻¹' Iic (ENNReal.ofReal t) from rfl,
            (measurePreserving_fst_eval_yuleMeasure D lam []).measure_preimage
              measurableSet_Iic.nullMeasurableSet,
            expWaitingMeasure_Iic_ofReal hlam ht.le,
            ENNReal.toReal_ofReal (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by nlinarith)))]
  · suffices hcontAt : ContinuousAt
        (fun lam : ℝ ↦ (yuleMeasure D lam).real {ω | yuleTreeRadius t ω ≤ r}) lam₀ from
      hcontAt.continuousWithinAt
    refine Metric.continuousAt_iff'.mpr fun ε hε ↦ ?_
    let P1 := yuleMeasure D 1
    let E_k (k : ℕ) : Set (YuleSampleSpace D) :=
      {ω | |yuleTreeRadius (lam₀ * t) ω - lam₀ * r| ≤ (t + r) / ((k + 1 : ℕ) : ℝ)}
    have hE_meas : ∀ k : ℕ, MeasurableSet (E_k k) := fun k ↦
      measurableSet_le ((measurable_yuleTreeRadius D _).sub measurable_const).norm measurable_const
    have hE_anti : Antitone E_k := fun m n hmn ω hω ↦
      hω.trans (div_le_div_of_nonneg_left (by positivity)
        (Nat.cast_pos (α := ℝ).mpr (Nat.succ_pos m))
        (by exact_mod_cast Nat.add_le_add_right hmn 1))
    have hE_inter : (⋂ k : ℕ, E_k k) = {ω | yuleTreeRadius (lam₀ * t) ω = lam₀ * r} := by
      ext ω; simp only [mem_iInter, E_k, Set.mem_ofPred_eq, Nat.cast_add_one]
      refine ⟨fun h ↦ sub_eq_zero.mp (abs_nonpos_iff.mp (ge_of_tendsto'
        (tendsto_const_nhds.div_atTop
          (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)) h)),
        fun h k ↦ by rw [h, sub_self, abs_zero]; positivity⟩
    have htend_enn : Tendsto (fun k : ℕ ↦ P1 (E_k k)) atTop
        (𝓝 (P1 {ω | yuleTreeRadius (lam₀ * t) ω = lam₀ * r})) := by
      rw [← hE_inter]
      exact tendsto_measure_iInter_atTop (fun k ↦ (hE_meas k).nullMeasurableSet) hE_anti
        ⟨(0 : ℕ), measure_ne_top P1 _⟩
    rw [yuleMeasure_one_yuleTreeRadius_eq_zero D (mul_pos hlam₀_pos hr)
      (mul_lt_mul_of_pos_left htr hlam₀_pos)] at htend_enn
    have htend_E : Tendsto (fun k : ℕ ↦ P1.real (E_k k)) atTop (𝓝 0) := by
      simp_rw [measureReal_def]
      exact (ENNReal.continuousAt_toReal (by simp)).tendsto.comp htend_enn
    obtain ⟨K, hK⟩ := (Metric.tendsto_atTop.mp htend_E) (ε / 2) (half_pos hε)
    have hK_lt : P1.real (E_k K) < ε / 2 := by
      have := hK K le_rfl; rwa [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg] at this
    let δ := min (lam₀ / 2) (1 / ((K + 1 : ℕ) : ℝ))
    rw [Metric.eventually_nhds_iff]
    refine ⟨δ, lt_min (half_pos hlam₀_pos) (by positivity), fun {lam} hlam_dist ↦ ?_⟩
    have hlam_pos : 0 < lam := by
      have h1 := (abs_lt.mp (Real.dist_eq lam lam₀ ▸ hlam_dist)).1
      have h2 : -(lam₀ / 2) < lam - lam₀ := lt_of_le_of_lt (neg_le_neg (min_le_left _ _)) h1
      linarith
    have hlam_diff_le : |lam - lam₀| ≤ 1 / ((K + 1 : ℕ) : ℝ) :=
      (Real.dist_eq lam lam₀ ▸ hlam_dist).le.trans (min_le_right _ _)
    have hscale : ∀ c : ℝ, 0 < c → (yuleMeasure D c).real {ω | yuleTreeRadius t ω ≤ r} =
        P1.real {ω | yuleTreeRadius (c * t) ω ≤ c * r} := by
      intro c hc; have hmap := yuleMeasure_map_yuleTreeRadius_div D zero_le_one hc (c * t)
      rw [one_mul, mul_div_cancel_left₀ t hc.ne'] at hmap
      have hev := congrArg (fun ν : Measure ℝ ↦ ν.real (Iic r)) hmap
      rw [map_measureReal_apply ((measurable_yuleTreeRadius D (c * t)).div_const c)
          measurableSet_Iic,
        map_measureReal_apply (measurable_yuleTreeRadius D t) measurableSet_Iic] at hev
      exact hev.symm.trans (by congr 1; ext ω; simp [div_le_iff₀ hc, mul_comm])
    rw [hscale lam hlam_pos, hscale lam₀ hlam₀_pos, Real.dist_eq, abs_sub_lt_iff]
    have hdiff_sub : ∀ (c : ℝ) (ω : YuleSampleSpace D),
        |c - lam₀| ≤ 1 / ((K + 1 : ℕ) : ℝ) →
        |(yuleTreeRadius (c * t) ω - c * r) - (yuleTreeRadius (lam₀ * t) ω - lam₀ * r)| ≤
          (t + r) / ((K + 1 : ℕ) : ℝ) := fun c ω hc_le ↦ by
      have hlip : |yuleTreeRadius (c * t) ω - yuleTreeRadius (lam₀ * t) ω| ≤
          |c - lam₀| * t := by
        have h1 := (lipschitzWith_yuleTreeRadius ω).dist_le_mul (c * t) (lam₀ * t)
        rw [NNReal.coe_one, one_mul, Real.dist_eq, Real.dist_eq,
          show c * t - lam₀ * t = (c - lam₀) * t by ring, abs_mul, abs_of_pos ht] at h1
        exact h1
      calc |(yuleTreeRadius (c * t) ω - c * r) - (yuleTreeRadius (lam₀ * t) ω - lam₀ * r)|
          = |(yuleTreeRadius (c * t) ω - yuleTreeRadius (lam₀ * t) ω) - (c - lam₀) * r| := by
            ring_nf
        _ ≤ |yuleTreeRadius (c * t) ω - yuleTreeRadius (lam₀ * t) ω| + |(c - lam₀) * r| :=
            abs_sub _ _
        _ ≤ |c - lam₀| * t + |c - lam₀| * r := by rw [abs_mul, abs_of_pos hr]; linarith
        _ ≤ (1 / ((K + 1 : ℕ) : ℝ)) * (t + r) := by
            nlinarith [mul_le_mul_of_nonneg_right hc_le (by positivity : 0 ≤ t + r)]
        _ = (t + r) / ((K + 1 : ℕ) : ℝ) := by ring
    have hsym : ∀ (a b : ℝ), |a - lam₀| ≤ 1 / ((K + 1 : ℕ) : ℝ) →
        |b - lam₀| ≤ 1 / ((K + 1 : ℕ) : ℝ) →
        P1.real {ω | yuleTreeRadius (a * t) ω ≤ a * r} ≤
          P1.real {ω | yuleTreeRadius (b * t) ω ≤ b * r} + P1.real (E_k K) := by
      intro a b ha_le hb_le
      refine (measureReal_mono fun ω h1 ↦ ?_).trans
        (measureReal_union_le {ω | yuleTreeRadius (b * t) ω ≤ b * r} (E_k K))
      by_cases h0 : ω ∈ {ω | yuleTreeRadius (b * t) ω ≤ b * r}
      · exact Or.inl h0
      · right; simp only [E_k, Set.mem_ofPred_eq, not_le] at h1 h0 ⊢
        have hda := (abs_le.mp (hdiff_sub a ω ha_le)).1
        have hdb := (abs_le.mp (hdiff_sub b ω hb_le)).2
        rw [abs_le]; constructor <;> linarith
    have hself_le : |lam₀ - lam₀| ≤ 1 / ((K + 1 : ℕ) : ℝ) := by
      simp only [sub_self, abs_zero]; positivity
    constructor <;>
      linarith [hsym lam lam₀ hlam_diff_le hself_le, hsym lam₀ lam hself_le hlam_diff_le]

end RadiusContinuity

/-! ### 3. Intensity-invariance of asymptotic linear growth rates (Corollary 4.3) -/

section LimitInvariance

private lemma map_atTop_mul_const {s : ℝ} (hs : 0 < s) :
    Filter.map (· * s) (atTop : Filter ℝ) = atTop := by
  refine le_antisymm (tendsto_id.atTop_mul_const hs) ?_
  have hdiv : Tendsto (· / s) (atTop : Filter ℝ) atTop := tendsto_id.atTop_div_const hs
  have hcomp : ((· * s) ∘ (· / s)) = (id : ℝ → ℝ) := funext fun x ↦ div_mul_cancel₀ x hs.ne'
  calc (atTop : Filter ℝ) = Filter.map id atTop := Filter.map_id.symm
    _ = Filter.map ((· * s) ∘ (· / s)) atTop := by rw [hcomp]
    _ = Filter.map (· * s) (Filter.map (· / s) atTop) := Filter.map_map
    _ ≤ Filter.map (· * s) atTop := Filter.map_mono hdiv

private lemma yuleTreeRadius_div_sandwich {D : ℕ} (ω : YuleSampleSpace D) {k : ℕ} (hk : 1 ≤ k)
    {t : ℝ} (htk : (k : ℝ) ≤ t) (htk1 : t ≤ (k : ℝ) + 1) :
    yuleTreeRadius (k : ℝ) ω / ((k : ℝ) + 1) ≤ yuleTreeRadius t ω / t ∧
      yuleTreeRadius t ω / t ≤ yuleTreeRadius ((k : ℝ) + 1) ω / (k : ℝ) := by
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have ht_pos : 0 < t := hk_pos.trans_le htk
  exact ⟨(div_le_div_of_nonneg_left (yuleTreeRadius_nonneg _ ω) ht_pos htk1).trans
      (div_le_div_of_nonneg_right (yuleTreeRadius_mono htk ω) ht_pos.le),
    (div_le_div_of_nonneg_right (yuleTreeRadius_mono htk1 ω) ht_pos.le).trans
      (div_le_div_of_nonneg_left (yuleTreeRadius_nonneg _ ω) hk_pos htk)⟩

private lemma cobounded_yuleTreeRadius_div_real {D : ℕ} (ω : YuleSampleSpace D) :
    IsCoboundedUnder (· ≤ ·) atTop (fun t : ℝ ↦ yuleTreeRadius t ω / t) ∧
      IsCoboundedUnder (· ≥ ·) atTop (fun t : ℝ ↦ yuleTreeRadius t ω / t) :=
  ⟨⟨0, fun b hb ↦ by
      have hb' : ∀ᶠ t : ℝ in atTop, yuleTreeRadius t ω / t ≤ b := hb
      obtain ⟨t, ht1, ht2⟩ := (hb'.and (eventually_ge_atTop (1 : ℝ))).exists
      exact (div_nonneg (yuleTreeRadius_nonneg t ω) (by linarith)).trans ht1⟩,
   ⟨1, fun b hb ↦ by
      have hb' : ∀ᶠ t : ℝ in atTop, b ≤ yuleTreeRadius t ω / t := hb
      obtain ⟨t, ht1, ht2⟩ := (hb'.and (eventually_ge_atTop (1 : ℝ))).exists
      exact ht1.trans ((div_le_one (by linarith)).mpr
        ((yuleTreeRadius_le_max t ω).trans_eq (max_eq_left (by linarith))))⟩⟩

private lemma cobounded_yuleTreeRadius_div_nat {D : ℕ} (ω : YuleSampleSpace D) :
    IsCoboundedUnder (· ≤ ·) atTop (fun k : ℕ ↦ yuleTreeRadius (k : ℝ) ω / (k : ℝ)) ∧
      IsCoboundedUnder (· ≥ ·) atTop (fun k : ℕ ↦ yuleTreeRadius (k : ℝ) ω / (k : ℝ)) :=
  ⟨⟨0, fun b hb ↦ by
      have hb' : ∀ᶠ k : ℕ in atTop, yuleTreeRadius (k : ℝ) ω / (k : ℝ) ≤ b := hb
      obtain ⟨k, hk1, _⟩ := (hb'.and (eventually_ge_atTop 1)).exists
      exact (div_nonneg (yuleTreeRadius_nonneg _ ω) (Nat.cast_nonneg k)).trans hk1⟩,
   ⟨1, fun b hb ↦ by
      have hb' : ∀ᶠ k : ℕ in atTop, b ≤ yuleTreeRadius (k : ℝ) ω / (k : ℝ) := hb
      obtain ⟨k, hk1, hk2⟩ := (hb'.and (eventually_ge_atTop 1)).exists
      exact hk1.trans ((div_le_one (Nat.cast_pos.mpr hk2)).mpr
        ((yuleTreeRadius_le_max _ ω).trans_eq (max_eq_left (Nat.cast_nonneg k))))⟩⟩

/-- If `b ≤ yuleTreeRadius k ω / k` for all sufficiently large `k : ℕ`, then
`a ≤ Filter.liminf (fun t : ℝ ↦ yuleTreeRadius t ω / t) atTop` for every `a < b`. -/
theorem le_liminf_yuleTreeRadius_div_of_eventually_nat {D : ℕ} (ω : YuleSampleSpace D)
    {a b : ℝ} (hab : a < b)
    (hevent : ∀ᶠ k : ℕ in atTop, b ≤ yuleTreeRadius (k : ℝ) ω / (k : ℝ)) :
    a ≤ Filter.liminf (fun t : ℝ ↦ yuleTreeRadius t ω / t) atTop := by
  refine le_liminf_of_le (cobounded_yuleTreeRadius_div_real ω).2 ?_
  by_cases ha0 : a ≤ 0
  · exact (eventually_ge_atTop (1 : ℝ)).mono fun t ht ↦
      ha0.trans (div_nonneg (yuleTreeRadius_nonneg t ω) (by linarith))
  push Not at ha0
  obtain ⟨K, hK⟩ := eventually_atTop.mp hevent
  have hratio : Tendsto (fun k : ℕ ↦ b * ((k : ℝ) / ((k : ℝ) + 1))) atTop (𝓝 (b * 1)) := by
    refine tendsto_const_nhds.mul ?_
    have h1 : Tendsto (fun k : ℕ ↦ (1 : ℝ) - 1 / ((k : ℝ) + 1)) atTop (𝓝 (1 - 0)) :=
      tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
    rw [sub_zero] at h1
    refine h1.congr fun k ↦ by field_simp [show (k : ℝ) + 1 ≠ 0 by positivity]; ring
  rw [mul_one] at hratio
  obtain ⟨K₂, hK₂⟩ := eventually_atTop.mp (hratio.eventually (Ioi_mem_nhds hab))
  refine (eventually_ge_atTop ((max (max K K₂) 1 : ℕ) : ℝ)).mono fun t ht ↦ ?_
  set k := ⌊t⌋₊; have ht_nn : 0 ≤ t := le_trans (Nat.cast_nonneg _) ht
  have hk_ge : max (max K K₂) 1 ≤ k := (Nat.le_floor_iff ht_nn).mpr ht
  have hk1 : 1 ≤ k := (le_max_right _ _).trans hk_ge
  have h1 := (yuleTreeRadius_div_sandwich ω hk1 (Nat.floor_le ht_nn)
    (Nat.lt_floor_add_one t).le).1
  have h2 : yuleTreeRadius (k : ℝ) ω / ((k : ℝ) + 1) =
      (yuleTreeRadius (k : ℝ) ω / (k : ℝ)) * ((k : ℝ) / ((k : ℝ) + 1)) := by
    field_simp [show (k : ℝ) ≠ 0 by positivity, show (k : ℝ) + 1 ≠ 0 by positivity]
  have h3 : a ≤ b * ((k : ℝ) / ((k : ℝ) + 1)) :=
    (hK₂ k ((le_max_right _ _).trans ((le_max_left _ _).trans hk_ge))).le
  have h4 : b * ((k : ℝ) / ((k : ℝ) + 1)) ≤
      (yuleTreeRadius (k : ℝ) ω / (k : ℝ)) * ((k : ℝ) / ((k : ℝ) + 1)) :=
    mul_le_mul_of_nonneg_right
      (hK k ((le_max_left _ _).trans ((le_max_left _ _).trans hk_ge))) (by positivity)
  linarith

private lemma isCoboundedUnder_yuleTreeRadius_div_mul {D : ℕ} (ω : YuleSampleSpace D)
    {s : ℝ} (hs : 0 < s) :
    IsCoboundedUnder (· ≤ ·) atTop (fun t : ℝ ↦ yuleTreeRadius (t * s) ω / (t * s)) ∧
      IsCoboundedUnder (· ≥ ·) atTop (fun t : ℝ ↦ yuleTreeRadius (t * s) ω / (t * s)) :=
  ⟨⟨0, fun b hb ↦ by
      have hb' : ∀ᶠ t : ℝ in atTop, yuleTreeRadius (t * s) ω / (t * s) ≤ b := hb
      obtain ⟨t, ht1, ht2⟩ := (hb'.and (eventually_gt_atTop (0 : ℝ))).exists
      exact (div_nonneg (yuleTreeRadius_nonneg _ ω) (mul_pos ht2 hs).le).trans ht1⟩,
   ⟨1, fun b hb ↦ by
      have hb' : ∀ᶠ t : ℝ in atTop, b ≤ yuleTreeRadius (t * s) ω / (t * s) := hb
      obtain ⟨t, ht1, ht2⟩ := (hb'.and (eventually_gt_atTop (0 : ℝ))).exists
      exact ht1.trans ((div_le_one (mul_pos ht2 hs)).mpr
        ((yuleTreeRadius_le_max _ ω).trans_eq (max_eq_left (mul_pos ht2 hs).le)))⟩⟩

private lemma isBoundedUnder_yuleTreeRadius_div_mul {D : ℕ} (ω : YuleSampleSpace D)
    {s : ℝ} (hs : 0 < s) :
    IsBoundedUnder (· ≥ ·) atTop (fun t : ℝ ↦ yuleTreeRadius (t * s) ω / (t * s)) ∧
      IsBoundedUnder (· ≤ ·) atTop (fun t : ℝ ↦ yuleTreeRadius (t * s) ω / (t * s)) :=
  ⟨⟨0, eventually_map.mpr ((eventually_gt_atTop (0 : ℝ)).mono fun _ ht ↦
      div_nonneg (yuleTreeRadius_nonneg _ ω) (mul_pos ht hs).le)⟩,
   ⟨1, eventually_map.mpr ((eventually_gt_atTop (0 : ℝ)).mono fun _ ht ↦
      (div_le_one (mul_pos ht hs)).mpr
        ((yuleTreeRadius_le_max _ ω).trans_eq (max_eq_left (mul_pos ht hs).le)))⟩⟩

private lemma isBoundedUnder_yuleTreeRadius_div_nat {D : ℕ} (ω : YuleSampleSpace D) :
    IsBoundedUnder (· ≥ ·) atTop (fun k : ℕ ↦ yuleTreeRadius (k : ℝ) ω / (k : ℝ)) ∧
      IsBoundedUnder (· ≤ ·) atTop (fun k : ℕ ↦ yuleTreeRadius (k : ℝ) ω / (k : ℝ)) :=
  ⟨⟨0, eventually_map.mpr ((eventually_ge_atTop 1).mono fun k _ ↦
      div_nonneg (yuleTreeRadius_nonneg _ ω) (Nat.cast_nonneg k))⟩,
   ⟨1, eventually_map.mpr ((eventually_ge_atTop 1).mono fun k hk ↦
      (div_le_one (Nat.cast_pos.mpr hk)).mpr
        ((yuleTreeRadius_le_max _ ω).trans_eq (max_eq_left (Nat.cast_nonneg k))))⟩⟩

private lemma liminf_yuleTreeRadius_div_eq_nat {D : ℕ} (ω : YuleSampleSpace D) :
    Filter.liminf (fun t : ℝ ↦ yuleTreeRadius t ω / t) atTop =
      Filter.liminf (fun k : ℕ ↦ yuleTreeRadius (k : ℝ) ω / (k : ℝ)) atTop := by
  have hcb_real := cobounded_yuleTreeRadius_div_real ω
  have hcb_nat := cobounded_yuleTreeRadius_div_nat ω
  have hbd_real : IsBoundedUnder (· ≥ ·) atTop (fun t : ℝ ↦ yuleTreeRadius t ω / t) ∧
      IsBoundedUnder (· ≤ ·) atTop (fun t : ℝ ↦ yuleTreeRadius t ω / t) := by
    simpa using isBoundedUnder_yuleTreeRadius_div_mul ω zero_lt_one
  have hbd_nat := isBoundedUnder_yuleTreeRadius_div_nat ω
  refine le_antisymm ?_ ?_
  · by_contra hlt; push Not at hlt; obtain ⟨a, ha1, ha2⟩ := exists_between hlt
    have hev : ∀ᶠ k : ℕ in atTop, a ≤ yuleTreeRadius (k : ℝ) ω / (k : ℝ) :=
      (tendsto_natCast_atTop_atTop.eventually
        (eventually_lt_of_lt_liminf (u := fun t : ℝ ↦ yuleTreeRadius t ω / t)
          ha2 hbd_real.1)).mono fun k hk ↦ hk.le
    linarith [le_liminf_of_le hcb_nat.2 hev]
  · by_contra hlt; push Not at hlt; obtain ⟨a, ha1, ha2⟩ := exists_between hlt
    let b := (a + Filter.liminf (fun k : ℕ ↦ yuleTreeRadius (k : ℝ) ω / (k : ℝ)) atTop) / 2
    have hb_lt : b < Filter.liminf (fun k : ℕ ↦ yuleTreeRadius (k : ℝ) ω / (k : ℝ)) atTop := by
      dsimp [b]; linarith
    have hev : ∀ᶠ k : ℕ in atTop, b ≤ yuleTreeRadius (k : ℝ) ω / (k : ℝ) :=
      (eventually_lt_of_lt_liminf (u := fun k : ℕ ↦ yuleTreeRadius (k : ℝ) ω / (k : ℝ))
        hb_lt hbd_nat.1).mono fun k hk ↦ hk.le
    have hab : a < b := by dsimp [b]; linarith
    linarith [le_liminf_yuleTreeRadius_div_of_eventually_nat ω hab hev]

private lemma limsup_yuleTreeRadius_div_eq_nat {D : ℕ} (ω : YuleSampleSpace D) :
    Filter.limsup (fun t : ℝ ↦ yuleTreeRadius t ω / t) atTop =
      Filter.limsup (fun k : ℕ ↦ yuleTreeRadius (k : ℝ) ω / (k : ℝ)) atTop := by
  have hcb_real := cobounded_yuleTreeRadius_div_real ω
  have hcb_nat := cobounded_yuleTreeRadius_div_nat ω
  have hbd_real : IsBoundedUnder (· ≥ ·) atTop (fun t : ℝ ↦ yuleTreeRadius t ω / t) ∧
      IsBoundedUnder (· ≤ ·) atTop (fun t : ℝ ↦ yuleTreeRadius t ω / t) := by
    simpa using isBoundedUnder_yuleTreeRadius_div_mul ω zero_lt_one
  have hbd_nat := isBoundedUnder_yuleTreeRadius_div_nat ω
  refine le_antisymm ?_ ?_
  · by_contra hlt; push Not at hlt; obtain ⟨a, ha1, ha2⟩ := exists_between hlt
    let b := (Filter.limsup (fun k : ℕ ↦ yuleTreeRadius (k : ℝ) ω / (k : ℝ)) atTop + a) / 2
    have hlt_b : Filter.limsup (fun k : ℕ ↦ yuleTreeRadius (k : ℝ) ω / (k : ℝ)) atTop < b := by
      dsimp [b]; linarith
    obtain ⟨K, hK⟩ := eventually_atTop.mp
      (eventually_lt_of_limsup_lt (u := fun k : ℕ ↦ yuleTreeRadius (k : ℝ) ω / (k : ℝ))
        hlt_b hbd_nat.2)
    have hratio : Tendsto (fun k : ℕ ↦ b * (((k : ℝ) + 1) / (k : ℝ))) atTop (𝓝 (b * 1)) := by
      refine tendsto_const_nhds.mul ?_
      have h1 : Tendsto (fun k : ℕ ↦ (1 : ℝ) + 1 / (k : ℝ)) atTop (𝓝 (1 + 0)) :=
        tendsto_const_nhds.add (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)
      rw [add_zero] at h1
      refine h1.congr' ((eventually_ge_atTop 1).mono fun k hk ↦ ?_)
      have hk0 : (k : ℝ) ≠ 0 := by positivity
      field_simp [hk0]
    rw [mul_one] at hratio
    obtain ⟨K₂, hK₂⟩ := eventually_atTop.mp
      (hratio.eventually (Iio_mem_nhds (show b < a by dsimp [b]; linarith)))
    have hev : ∀ᶠ t : ℝ in atTop, yuleTreeRadius t ω / t ≤ a := by
      refine (eventually_ge_atTop ((max (max K K₂) 1 : ℕ) : ℝ)).mono fun t ht ↦ ?_
      set k := ⌊t⌋₊; have ht_nn : 0 ≤ t := le_trans (Nat.cast_nonneg _) ht
      have hk_ge : max (max K K₂) 1 ≤ k := (Nat.le_floor_iff ht_nn).mpr ht
      have hk1 : 1 ≤ k := (le_max_right _ _).trans hk_ge
      have h1 := (yuleTreeRadius_div_sandwich ω hk1 (Nat.floor_le ht_nn)
        (Nat.lt_floor_add_one t).le).2
      have h2 : yuleTreeRadius ((k : ℝ) + 1) ω / (k : ℝ) =
          (yuleTreeRadius ((k + 1 : ℕ) : ℝ) ω / ((k + 1 : ℕ) : ℝ)) *
            (((k : ℝ) + 1) / (k : ℝ)) := by
        rw [Nat.cast_add_one]
        field_simp [show (k : ℝ) ≠ 0 by positivity, show (k : ℝ) + 1 ≠ 0 by positivity]
      have h3 : (yuleTreeRadius ((k + 1 : ℕ) : ℝ) ω / ((k + 1 : ℕ) : ℝ)) *
          (((k : ℝ) + 1) / (k : ℝ)) ≤ b * (((k : ℝ) + 1) / (k : ℝ)) := by
        have hkK : K ≤ k + 1 := by
          have := (le_max_left _ _).trans ((le_max_left _ _).trans hk_ge); omega
        exact mul_le_mul_of_nonneg_right (hK (k + 1) hkK).le (by positivity)
      have h4 : b * (((k : ℝ) + 1) / (k : ℝ)) ≤ a :=
        (hK₂ k ((le_max_right _ _).trans ((le_max_left _ _).trans hk_ge))).le
      linarith
    linarith [limsup_le_of_le hcb_real.1 hev]
  · by_contra hlt; push Not at hlt; obtain ⟨a, ha1, ha2⟩ := exists_between hlt
    have hev : ∀ᶠ k : ℕ in atTop, yuleTreeRadius (k : ℝ) ω / (k : ℝ) ≤ a :=
      (tendsto_natCast_atTop_atTop.eventually
        (eventually_lt_of_limsup_lt (u := fun t : ℝ ↦ yuleTreeRadius t ω / t)
          ha1 hbd_real.2)).mono fun k hk ↦ hk.le
    linarith [limsup_le_of_le hcb_nat.1 hev]

@[fun_prop] private lemma measurable_liminf_yuleTreeRadius_div (D : ℕ) :
    Measurable (fun ω : YuleSampleSpace D ↦
      Filter.liminf (fun t : ℝ ↦ yuleTreeRadius t ω / t) atTop) := by
  rw [funext liminf_yuleTreeRadius_div_eq_nat]
  exact Measurable.liminf fun k ↦ (measurable_yuleTreeRadius D _).div measurable_const

@[fun_prop] private lemma measurable_limsup_yuleTreeRadius_div (D : ℕ) :
    Measurable (fun ω : YuleSampleSpace D ↦
      Filter.limsup (fun t : ℝ ↦ yuleTreeRadius t ω / t) atTop) := by
  rw [funext limsup_yuleTreeRadius_div_eq_nat]
  exact Measurable.limsup fun k ↦ (measurable_yuleTreeRadius D _).div measurable_const

private lemma yuleMeasure_map_scale_invariant (D : ℕ) [NeZero D]
    {f : YuleSampleSpace D → ℝ} (hf : Measurable f)
    (hinv : ∀ {s : ℝ}, 0 < s → f ∘ scaleYuleSample s = f)
    {lam₁ lam₂ : ℝ} (hlam₁ : 0 < lam₁) (hlam₂ : 0 < lam₂) :
    (yuleMeasure D lam₁).map f = (yuleMeasure D lam₂).map f := by
  let s := lam₂ / lam₁; have hs : 0 < s := div_pos hlam₂ hlam₁
  rw [← mul_div_cancel₀ lam₂ hlam₁.ne', ← (measurePreserving_scaleYuleSample D hlam₁.le hs).map_eq,
    Measure.map_map hf (measurable_scaleYuleSample s), hinv hs]

/-- **Corollary 4.3** (`\label{cor:limits_independent_of_intensity}`, `liminf` part): for `D ≥ 1`,
`0 < lam₁`, and `0 < lam₂`, the law of $\liminf_{t \to \infty} \mathcal{R}_\lambda(t) / t$ is
independent of $\lambda$. -/
theorem yuleMeasure_map_liminf_yuleTreeRadius_div (D : ℕ) [NeZero D] {lam₁ lam₂ : ℝ}
    (hlam₁ : 0 < lam₁) (hlam₂ : 0 < lam₂) :
    (yuleMeasure D lam₁).map
        (fun ω ↦ Filter.liminf (fun t : ℝ ↦ yuleTreeRadius t ω / t) atTop) =
      (yuleMeasure D lam₂).map
        (fun ω ↦ Filter.liminf (fun t : ℝ ↦ yuleTreeRadius t ω / t) atTop) := by
  refine yuleMeasure_map_scale_invariant D (measurable_liminf_yuleTreeRadius_div D)
    (fun {s} hs ↦ funext fun ω ↦ ?_) hlam₁ hlam₂
  have hcb := cobounded_yuleTreeRadius_div_real ω
  have hcb_s := isCoboundedUnder_yuleTreeRadius_div_mul ω hs
  have hbd : IsBoundedUnder (· ≥ ·) atTop (fun t : ℝ ↦ yuleTreeRadius t ω / t) ∧
      IsBoundedUnder (· ≤ ·) atTop (fun t : ℝ ↦ yuleTreeRadius t ω / t) := by
    simpa using isBoundedUnder_yuleTreeRadius_div_mul ω zero_lt_one
  have hbd_s := isBoundedUnder_yuleTreeRadius_div_mul ω hs
  have hfun : (fun t : ℝ ↦ yuleTreeRadius t (scaleYuleSample s ω) / t) =
      fun t : ℝ ↦ yuleTreeRadius (t * s) ω / (t * s) := by
    ext t; have hsc := yuleTreeRadius_scaleYuleSample (t * s) hs ω
    rw [mul_div_cancel_right₀ t hs.ne'] at hsc
    rw [hsc]; field_simp [hs.ne']
  dsimp only [Function.comp_apply]; rw [hfun]
  refine le_antisymm ?_ ?_
  · by_contra hlt; push Not at hlt; obtain ⟨a, ha1, ha2⟩ := exists_between hlt
    have hev : ∀ᶠ u : ℝ in atTop, a ≤ yuleTreeRadius u ω / u := by
      refine ((tendsto_id.atTop_div_const hs).eventually
        (eventually_lt_of_lt_liminf (u := fun t : ℝ ↦ yuleTreeRadius (t * s) ω / (t * s))
          ha2 hbd_s.1)).mono fun u hu ↦ ?_
      simpa [div_mul_cancel₀ u hs.ne'] using hu.le
    linarith [le_liminf_of_le hcb.2 hev]
  · by_contra hlt; push Not at hlt; obtain ⟨a, ha1, ha2⟩ := exists_between hlt
    have hev : ∀ᶠ t : ℝ in atTop, a ≤ yuleTreeRadius (t * s) ω / (t * s) :=
      ((tendsto_id.atTop_mul_const hs).eventually
        (eventually_lt_of_lt_liminf (u := fun t : ℝ ↦ yuleTreeRadius t ω / t)
          ha2 hbd.1)).mono fun t ht ↦ ht.le
    linarith [le_liminf_of_le hcb_s.2 hev]

/-- **Corollary 4.3** (`\label{cor:limits_independent_of_intensity}`, `limsup` part): for `D ≥ 1`,
`0 < lam₁`, and `0 < lam₂`, the law of $\limsup_{t \to \infty} \mathcal{R}_\lambda(t) / t$ is
independent of $\lambda$. -/
theorem yuleMeasure_map_limsup_yuleTreeRadius_div (D : ℕ) [NeZero D] {lam₁ lam₂ : ℝ}
    (hlam₁ : 0 < lam₁) (hlam₂ : 0 < lam₂) :
    (yuleMeasure D lam₁).map
        (fun ω ↦ Filter.limsup (fun t : ℝ ↦ yuleTreeRadius t ω / t) atTop) =
      (yuleMeasure D lam₂).map
        (fun ω ↦ Filter.limsup (fun t : ℝ ↦ yuleTreeRadius t ω / t) atTop) := by
  refine yuleMeasure_map_scale_invariant D (measurable_limsup_yuleTreeRadius_div D)
    (fun {s} hs ↦ funext fun ω ↦ ?_) hlam₁ hlam₂
  have hcb := cobounded_yuleTreeRadius_div_real ω
  have hcb_s := isCoboundedUnder_yuleTreeRadius_div_mul ω hs
  have hbd : IsBoundedUnder (· ≥ ·) atTop (fun t : ℝ ↦ yuleTreeRadius t ω / t) ∧
      IsBoundedUnder (· ≤ ·) atTop (fun t : ℝ ↦ yuleTreeRadius t ω / t) := by
    simpa using isBoundedUnder_yuleTreeRadius_div_mul ω zero_lt_one
  have hbd_s := isBoundedUnder_yuleTreeRadius_div_mul ω hs
  have hfun : (fun t : ℝ ↦ yuleTreeRadius t (scaleYuleSample s ω) / t) =
      fun t : ℝ ↦ yuleTreeRadius (t * s) ω / (t * s) := by
    ext t; have hsc := yuleTreeRadius_scaleYuleSample (t * s) hs ω
    rw [mul_div_cancel_right₀ t hs.ne'] at hsc
    rw [hsc]; field_simp [hs.ne']
  dsimp only [Function.comp_apply]; rw [hfun]
  refine le_antisymm ?_ ?_
  · by_contra hlt; push Not at hlt; obtain ⟨a, ha1, ha2⟩ := exists_between hlt
    have hev : ∀ᶠ t : ℝ in atTop, yuleTreeRadius (t * s) ω / (t * s) ≤ a :=
      ((tendsto_id.atTop_mul_const hs).eventually
        (eventually_lt_of_limsup_lt (u := fun t : ℝ ↦ yuleTreeRadius t ω / t)
          ha1 hbd.2)).mono fun t ht ↦ ht.le
    linarith [limsup_le_of_le hcb_s.1 hev]
  · by_contra hlt; push Not at hlt; obtain ⟨a, ha1, ha2⟩ := exists_between hlt
    have hev : ∀ᶠ u : ℝ in atTop, yuleTreeRadius u ω / u ≤ a := by
      refine ((tendsto_id.atTop_div_const hs).eventually
        (eventually_lt_of_limsup_lt (u := fun t : ℝ ↦ yuleTreeRadius (t * s) ω / (t * s))
          ha1 hbd_s.2)).mono fun u hu ↦ ?_
      simpa [div_mul_cancel₀ u hs.ne'] using hu.le
    linarith [limsup_le_of_le hcb.1 hev]

end LimitInvariance

end Papers.arxiv_2312_05182
