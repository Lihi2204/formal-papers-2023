module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Baiyu Liu, Shasha Xu, "Monotonicity of
   positive solutions for an indefinite logarithmic Laplacian equation", arXiv:2310.10440,
   https://arxiv.org/abs/2310.10440. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2310_10440.Defs

import Mathlib.MeasureTheory.Integral.DominatedConvergence
import TauCeti.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Strong Maximum Principle and Minimum-Point Bounds for Antisymmetric Functions

This module proves the strong maximum principle for antisymmetric functions on sublevel epigraph
slices $H_\lambda$ (`strong_max_principle_antisymmetric`, Lemma 2.1 of `arXiv:2310.10440v1`) and
derives the minimum-point singular integral upper bounds at negative interior minima of
antisymmetric functions (`logLaplacianPV_le_of_isMinOn_antisymmetric`,
`logLaplacianPV_le_of_isMinOn_antisymmetric_ball`, and
`logLaplacianPV_le_of_isMinOn_antisymmetric_small_height`), used in both the moving-planes
boundary estimate and the small-height starting step.

## Main declarations

- `Papers.arxiv_2310_10440.strong_max_principle_antisymmetric`: strong maximum principle for
  antisymmetric $w \in L_0(\mathbb{R}^n) \cap C^{1,1}_{\mathrm{loc}}(H_\lambda)$ satisfying
  $L_\Delta w \ge a(x_n) M(\lambda, x) w$ in $H_\lambda$, $w \ge 0$ in $H_\lambda$, $w > 0$ in
  $A_\lambda$, and $w = 0$ in $D_\lambda$.
- `Papers.arxiv_2310_10440.logLaplacianPV_le_of_isMinOn_antisymmetric`: singular integral upper
  bound on $(-\Delta)^L w(x_0)$ at a negative minimum $x_0 \in H_\lambda$.
- `Papers.arxiv_2310_10440.logLaplacianPV_le_of_isMinOn_antisymmetric_ball`: refined singular
  integral upper bound excising a closed ball $\overline{B_r(z_0)} \subseteq H_\lambda$ where
  $w \ge 0$.
- `Papers.arxiv_2310_10440.logLaplacianPV_le_of_isMinOn_antisymmetric_small_height`:
  volume-comparison upper bound on $(-\Delta)^L w(x_0)$ at a negative minimum $x_0 \in H_\lambda$.

## Source correspondence

- Source preprint: `arXiv:2310.10440v1` (`ind-ellip-20230822.tex`):
  - Lemma 2.1 (Equations (11)–(16)):
    `Papers.arxiv_2310_10440.strong_max_principle_antisymmetric`.
  - Equations (17) and (22), and Theorem 1.1 Step 1:
    `Papers.arxiv_2310_10440.logLaplacianPV_le_of_isMinOn_antisymmetric`,
    `Papers.arxiv_2310_10440.logLaplacianPV_le_of_isMinOn_antisymmetric_ball`,
    `Papers.arxiv_2310_10440.logLaplacianPV_le_of_isMinOn_antisymmetric_small_height`.
-/

public section

noncomputable section

namespace Papers.arxiv_2310_10440

open Filter MeasureTheory Metric Set Topology PaperLib.PDE
open scoped ENNReal NNReal

local notation "ℝ^[" m "]" => EuclideanSpace ℝ (Fin m)

section Helpers

variable {n : ℕ}

/-- Symmetry of Euclidean distance under hyperplane reflection. -/
private lemma dist_hyperplaneReflect_comm (hn : 1 ≤ n) (lam : ℝ) (x y : ℝ^[n]) :
    dist (hyperplaneReflect hn lam y) x = dist y (hyperplaneReflect hn lam x) := by
  have h := (hyperplaneReflect hn lam).dist_map y (hyperplaneReflect hn lam x)
  rwa [hyperplaneReflect_hyperplaneReflect] at h

/-- Strict negativity of $\|x_0 - y^\lambda\|^{-n} - \|x_0 - y\|^{-n} < 0$ for distinct
$x_0, y \in \Sigma_\lambda$. -/
private lemma reflection_kernel_diff_neg (hn : 1 ≤ n) {lam : ℝ} {x₀ y : ℝ^[n]}
    (hx₀ : x₀ ∈ lowerHalfSpace hn lam) (hy : y ∈ lowerHalfSpace hn lam) (hne : x₀ ≠ y) :
    1 / ‖x₀ - hyperplaneReflect hn lam y‖ ^ n - 1 / ‖x₀ - y‖ ^ n < 0 := by
  have hdist : ‖x₀ - y‖ < ‖x₀ - hyperplaneReflect hn lam y‖ := by
    have h := dist_lt_dist_hyperplaneReflect hn hx₀ hy; rwa [dist_eq_norm, dist_eq_norm] at h
  have hpow := pow_lt_pow_left₀ hdist (norm_nonneg _) (Nat.ne_of_gt hn)
  linarith [one_div_lt_one_div_of_lt (pow_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hne)) n) hpow]

/-- For $\varepsilon \le \lambda - (x_0)_n$, $B_\varepsilon(x_0^\lambda)$ is disjoint from
$\Sigma_\lambda$. -/
private lemma lowerHalfSpace_sdiff_ball_reflect_eq (hn : 1 ≤ n) (lam : ℝ) (x₀ : ℝ^[n])
    {ε : ℝ} (hε : ε ≤ lam - lastCoord hn x₀) :
    lowerHalfSpace hn lam \ ball (hyperplaneReflect hn lam x₀) ε = lowerHalfSpace hn lam := by
  ext y; simp only [Set.mem_sdiff, mem_lowerHalfSpace_iff, mem_ball, dist_eq_norm, not_lt]
  refine ⟨fun h ↦ h.1, fun hy ↦ ⟨hy, ?_⟩⟩
  have h1 : ε ≤ lastCoord hn (hyperplaneReflect hn lam x₀ - y) := by
    rw [lastCoord_sub, hyperplaneReflect_lastCoord]; linarith
  rw [norm_sub_rev]; exact h1.trans ((le_abs_self _).trans (abs_lastCoord_le hn _))

/-- For $w \in L_0(\mathbb{R}^n)$ and $x_0 \in \Sigma_\lambda$,
$y \mapsto w(y) / \|x_0 - y^\lambda\|^n$ is integrable on $\Sigma_\lambda$. -/
private lemma integrableOn_div_norm_hyperplaneReflect_lowerHalfSpace (hn : 1 ≤ n)
    {w : ℝ^[n] → ℝ} (hwL : InLogTailSpace w) {lam : ℝ} {x₀ : ℝ^[n]}
    (hx₀ : x₀ ∈ lowerHalfSpace hn lam) :
    IntegrableOn (fun y : ℝ^[n] ↦ w y / ‖x₀ - hyperplaneReflect hn lam y‖ ^ n)
      (lowerHalfSpace hn lam) volume := by
  let T := hyperplaneReflect hn lam
  have hr : 0 < lam - lastCoord hn x₀ := sub_pos.mpr ((mem_lowerHalfSpace_iff hn lam x₀).mp hx₀)
  have hint1 := integrableOn_div_norm_pow_compl_ball (hwL.comp_affineIsometry T) x₀ hr
  have hpre : T ⁻¹' (ball x₀ (lam - lastCoord hn x₀))ᶜ =
      (ball (T x₀) (lam - lastCoord hn x₀))ᶜ := by
    ext y; simp only [mem_preimage, mem_compl_iff, mem_ball]
    dsimp only [T]; rw [dist_hyperplaneReflect_comm hn lam x₀ y]
  have hint2 : IntegrableOn (fun y : ℝ^[n] ↦ w (T (T y)) / ‖x₀ - T y‖ ^ n)
      (ball (T x₀) (lam - lastCoord hn x₀))ᶜ volume := by
    rw [← hpre]
    exact (T.measurePreserving.integrableOn_comp_preimage T.toHomeomorph.measurableEmbedding).mpr
      hint1
  have hint3 : IntegrableOn (fun y : ℝ^[n] ↦ w y / ‖x₀ - T y‖ ^ n)
      (ball (T x₀) (lam - lastCoord hn x₀))ᶜ volume :=
    hint2.congr_fun (fun y _ ↦ by dsimp only [T]; rw [hyperplaneReflect_hyperplaneReflect])
      isOpen_ball.measurableSet.compl
  exact hint3.mono_set (show lowerHalfSpace hn lam ⊆ (ball (T x₀) (lam - lastCoord hn x₀))ᶜ from
    fun y hy ↦ by
      have heq := lowerHalfSpace_sdiff_ball_reflect_eq hn lam x₀ le_rfl
      rw [← heq] at hy; exact hy.2)

/-- On any ball $B_1(z)$, $y \mapsto 1 / \|x_0 - y^\lambda\|^n$ is integrable on
$\Sigma_\lambda \cap B_1(z)$ for $x_0 \in \Sigma_\lambda$. -/
private lemma integrableOn_one_div_norm_hyperplaneReflect_inter_ball (hn : 1 ≤ n)
    {lam : ℝ} {x₀ : ℝ^[n]} (hx₀ : x₀ ∈ lowerHalfSpace hn lam) (z : ℝ^[n]) :
    IntegrableOn (fun y : ℝ^[n] ↦ 1 / ‖x₀ - hyperplaneReflect hn lam y‖ ^ n)
      (lowerHalfSpace hn lam ∩ ball z 1) volume := by
  let T := hyperplaneReflect hn lam
  have hr : 0 < lam - lastCoord hn x₀ := sub_pos.mpr ((mem_lowerHalfSpace_iff hn lam x₀).mp hx₀)
  have hmeas : MeasurableSet (lowerHalfSpace hn lam ∩ ball z 1) :=
    (isOpen_lowerHalfSpace hn lam).measurableSet.inter isOpen_ball.measurableSet
  have hfin : volume (lowerHalfSpace hn lam ∩ ball z 1) < ⊤ :=
    (measure_mono inter_subset_right).trans_lt measure_ball_lt_top
  refine (integrableOn_const (C := 1 / (lam - lastCoord hn x₀) ^ n) hfin.ne).mono'
    (measurable_const.div
      ((continuous_const.sub T.continuous).norm.pow n).measurable).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem hmeas] with y hy
  have hy_not : y ∉ ball (T x₀) (lam - lastCoord hn x₀) := by
    have heq := lowerHalfSpace_sdiff_ball_reflect_eq hn lam x₀ le_rfl
    rw [← heq] at hy; exact hy.1.2
  have hdist : lam - lastCoord hn x₀ ≤ ‖x₀ - T y‖ := by
    rw [mem_ball, dist_eq_norm, not_lt] at hy_not
    have hsymm : ‖x₀ - T y‖ = ‖y - T x₀‖ := by
      rw [← dist_eq_norm, ← dist_eq_norm, dist_comm]
      dsimp only [T]; exact dist_hyperplaneReflect_comm hn lam x₀ y
    linarith
  rw [Real.norm_eq_abs, abs_div, abs_one, abs_of_pos (pow_pos (lt_of_lt_of_le hr hdist) n)]
  exact one_div_le_one_div_of_le (pow_pos hr n) (pow_le_pow_left₀ hr.le hdist n)

/-- Integrability of $y \mapsto (\mathbf{1}_{B_1(x_0^\lambda)}(y) c + w(y)) / \|x_0 - y^\lambda\|^n$
on $\Sigma_\lambda$. -/
private lemma integrableOn_reflected_trunc_num (hn : 1 ≤ n) {w : ℝ^[n] → ℝ}
    (hwL : InLogTailSpace w) {lam : ℝ} {x₀ : ℝ^[n]} (hx₀ : x₀ ∈ lowerHalfSpace hn lam)
    (c : ℝ) :
    IntegrableOn
      (fun y : ℝ^[n] ↦ ((ball (hyperplaneReflect hn lam x₀) 1).indicator (fun _ ↦ c) y + w y) /
        ‖x₀ - hyperplaneReflect hn lam y‖ ^ n)
      (lowerHalfSpace hn lam) volume := by
  let T := hyperplaneReflect hn lam
  have h1 : Integrable (fun y : ℝ^[n] ↦ c / ‖x₀ - T y‖ ^ n)
      ((volume.restrict (lowerHalfSpace hn lam)).restrict (ball (T x₀) 1)) := by
    rw [Measure.restrict_restrict isOpen_ball.measurableSet, inter_comm]
    exact ((integrableOn_one_div_norm_hyperplaneReflect_inter_ball hn hx₀ (T x₀)).const_mul
      c).congr (Eventually.of_forall fun y ↦ by dsimp only; rw [mul_one_div])
  have hind : IntegrableOn
      (fun y : ℝ^[n] ↦ (ball (T x₀) 1).indicator (fun _ ↦ c) y / ‖x₀ - T y‖ ^ n)
      (lowerHalfSpace hn lam) volume :=
    ((integrable_indicator_iff isOpen_ball.measurableSet).mpr h1).congr
      (Eventually.of_forall fun y ↦ by by_cases hy : y ∈ ball (T x₀) 1 <;> simp [hy])
  exact (hind.add (integrableOn_div_norm_hyperplaneReflect_lowerHalfSpace hn hwL hx₀)).congr
    (Eventually.of_forall fun y ↦ by dsimp only [Pi.add_apply]; ring)

/-- If $f$ is integrable on $S$, then $\int_{S \cap B_\varepsilon(x_0)} f \to 0$ as
$\varepsilon \to 0^+$. -/
private lemma tendsto_setIntegral_inter_ball_zero (hn : 1 ≤ n) {f : ℝ^[n] → ℝ}
    {S : Set ℝ^[n]} (hf : IntegrableOn f S volume) (x₀ : ℝ^[n]) :
    Tendsto (fun ε : ℝ ↦ ∫ y in S ∩ ball x₀ ε, f y) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  have heq : ∀ ε : ℝ, ∫ y in S ∩ ball x₀ ε, f y = ∫ y in S, (ball x₀ ε).indicator f y := fun ε ↦
    (setIntegral_indicator isOpen_ball.measurableSet).symm
  simp_rw [heq]
  have hlim : Tendsto (fun ε : ℝ ↦ ∫ y in S, (ball x₀ ε).indicator f y)
      (𝓝[>] (0 : ℝ)) (𝓝 (∫ _ in S, (0 : ℝ))) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun y ↦ ‖f y‖)
      (Eventually.of_forall fun ε ↦ hf.aestronglyMeasurable.indicator isOpen_ball.measurableSet)
      (Eventually.of_forall fun ε ↦ Eventually.of_forall fun y ↦ by
        by_cases hy : y ∈ ball x₀ ε <;> simp [hy]) hf.norm ?_
    have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
    have : Nontrivial (ℝ^[n]) :=
      ⟨⟨0, EuclideanSpace.single ⟨0, by omega⟩ 1, fun h ↦ by
        have := congrArg (fun v : ℝ^[n] ↦ v ⟨0, by omega⟩) h; simp at this⟩⟩
    have hnull : volume ({y : ℝ^[n] | ¬y ≠ x₀}) = 0 := by
      simp only [ne_eq, Decidable.not_not, Set.ofPred_eq_eq_singleton, measure_singleton]
    filter_upwards [ae_restrict_of_ae (ae_iff.mpr hnull)] with y hy
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT (dist_pos.mpr hy)] with ε hε
    simp [indicator_of_notMem (by simp only [mem_ball, not_lt]; exact hε.2.le : y ∉ ball x₀ ε)]
  simpa using hlim

/-- Hyperplane reflection decomposition of $(-\Delta)^L_\varepsilon w(x_0)$ for antisymmetric
$w \in L_0(\mathbb{R}^n)$ at $x_0 \in \Sigma_\lambda$ and
$0 < \varepsilon \le \lambda - (x_0)_n$. -/
private lemma logLaplacianPVTrunc_eq_reflection_sum (hn : 1 ≤ n) {w : ℝ^[n] → ℝ}
    (hwL : InLogTailSpace w) {lam : ℝ}
    (hanti : ∀ x : ℝ^[n], w (hyperplaneReflect hn lam x) = -w x)
    {x₀ : ℝ^[n]} {ε : ℝ} (hε : 0 < ε) (hε_lam : ε ≤ lam - lastCoord hn x₀) :
    logLaplacianPVTrunc ε w x₀ =
      logLaplacianConst n *
        ((∫ y in lowerHalfSpace hn lam \ ball x₀ ε,
            ((ball x₀ 1).indicator (fun _ ↦ w x₀) y - w y) / ‖x₀ - y‖ ^ n) +
          (∫ y in lowerHalfSpace hn lam,
            ((ball (hyperplaneReflect hn lam x₀) 1).indicator (fun _ ↦ w x₀) y + w y) /
              ‖x₀ - hyperplaneReflect hn lam y‖ ^ n)) := by
  rw [logLaplacianPVTrunc_def]; congr 1
  let T := hyperplaneReflect hn lam
  let Sigma := lowerHalfSpace hn lam
  let E := (ball x₀ ε)ᶜ
  let g : ℝ^[n] → ℝ := fun y ↦ ((ball x₀ 1).indicator (fun _ ↦ w x₀) y - w y) / ‖x₀ - y‖ ^ n
  have hg : IntegrableOn g E volume := integrableOn_logLaplacianPVTrunc_integrand hwL x₀ hε
  let E₁ := E ∩ Sigma
  let E₂ := E ∩ T ⁻¹' Sigma
  have hmE₂ : MeasurableSet E₂ := isOpen_ball.measurableSet.compl.inter
    ((isOpen_lowerHalfSpace hn lam).preimage T.continuous).measurableSet
  have hdisj : Disjoint E₁ E₂ := Set.disjoint_left.mpr fun y hy₁ hy₂ ↦ by
    have h1 := (mem_lowerHalfSpace_iff hn lam y).mp hy₁.2
    have h2 := (mem_lowerHalfSpace_iff hn lam (T y)).mp hy₂.2
    dsimp only [T] at h2; rw [hyperplaneReflect_lastCoord] at h2; linarith
  have hae_set : E =ᵐ[volume] E₁ ∪ E₂ := by
    rw [ae_eq_set]
    refine ⟨measure_mono_null (fun y hy ↦ ?_) (volume_hyperplaneSlice_eq_zero hn lam),
      measure_mono_null (fun y hy ↦ by rcases hy.1 with h | h <;> exact hy.2 h.1) measure_empty⟩
    simp only [Set.mem_sdiff, mem_union, E₁, E₂, mem_inter_iff, mem_preimage, Sigma,
      mem_lowerHalfSpace_iff, not_or, not_and, not_lt] at hy
    have hge1 := hy.2.1 hy.1
    have hge2 := hy.2.2 hy.1
    dsimp only [T] at hge2; rw [hyperplaneReflect_lastCoord] at hge2
    rw [mem_hyperplaneSlice_iff]; linarith
  have hsplit : ∫ y in E, g y = (∫ y in E₁, g y) + (∫ y in E₂, g y) := by
    rw [setIntegral_congr_set hae_set]
    exact setIntegral_union hdisj hmE₂ (hg.mono_set inter_subset_left)
      (hg.mono_set inter_subset_left)
  have hE₂_pre : E₂ = T ⁻¹' (Sigma \ ball (T x₀) ε) := by
    ext y
    simp only [E₂, E, Sigma, mem_inter_iff, mem_compl_iff, mem_ball, mem_preimage, Set.mem_sdiff]
    rw [(T.dist_map y x₀).symm, and_comm]
  have hE₂_int : ∫ y in E₂, g y =
      ∫ y in Sigma,
        ((ball (T x₀) 1).indicator (fun _ ↦ w x₀) y + w y) / ‖x₀ - T y‖ ^ n := by
    have hgTT : (fun y ↦ g y) = fun y ↦ g (T (T y)) :=
      funext fun y ↦ by dsimp only [T]; rw [hyperplaneReflect_hyperplaneReflect]
    rw [hE₂_pre, hgTT, T.measurePreserving.setIntegral_preimage_emb
      T.toHomeomorph.measurableEmbedding (fun z ↦ g (T z)) (Sigma \ ball (T x₀) ε),
      lowerHalfSpace_sdiff_ball_reflect_eq hn lam x₀ hε_lam]
    refine setIntegral_congr_fun (isOpen_lowerHalfSpace hn lam).measurableSet fun y _ ↦ ?_
    dsimp only [g]
    have hdist : ‖x₀ - T y‖ = ‖T x₀ - y‖ := by
      rw [← dist_eq_norm, ← dist_eq_norm, dist_comm]
      dsimp only [T]; rw [dist_hyperplaneReflect_comm hn lam x₀ y, dist_comm]
    have hball : T y ∈ ball x₀ 1 ↔ y ∈ ball (T x₀) 1 := by
      simp only [mem_ball]; dsimp only [T]; rw [dist_hyperplaneReflect_comm hn lam x₀ y]
    have hw : w (T y) = -w y := hanti y
    by_cases hy : y ∈ ball (T x₀) 1 <;> simp [hy, hball, hw, hdist, sub_neg_eq_add]
  rw [hsplit, show E₁ = Sigma \ ball x₀ ε by ext y; simp [E₁, E, Sigma, and_comm], hE₂_int]

end Helpers

/-! ### Strong maximum principle for antisymmetric functions (Lemma 2.1) -/

section StrongMaxPrinciple

variable {n : ℕ}

/-- **Lemma 2.1 (`\label{lem:smp}`)** — Strong maximum principle for antisymmetric functions:
if $w \in L_0(\mathbb{R}^n) \cap C^{1,1}_{\mathrm{loc}}(H_\lambda)$ satisfies
$L_\Delta w(x) \ge a(x_n) M(\lambda, x) w(x)$ on $H_\lambda$, $w(x^\lambda) = -w(x)$,
$w(x) > 0$ on $A_\lambda$, $w(x) = 0$ on $D_\lambda$, and $w(x) \ge 0$ on $H_\lambda$, then
$w(x) > 0$ for all $x \in H_\lambda$. -/
theorem strong_max_principle_antisymmetric (hn : 1 ≤ n) {φ : ℝ^[n - 1] → ℝ}
    (hφ : IsLipschitzCoerciveEpigraph φ) {lam : ℝ} (hlam : epigraphInf φ < lam)
    {w : ℝ^[n] → ℝ} (hwL : InLogTailSpace w)
    (hwC : IsC11LocOn w (epigraphSlice hn φ lam))
    (a : ℝ → ℝ) (M : ℝ → ℝ^[n] → ℝ)
    (heq : ∀ x ∈ epigraphSlice hn φ lam, a (lastCoord hn x) * M lam x * w x ≤ logLaplacian w x)
    (hanti : ∀ x : ℝ^[n], w (hyperplaneReflect hn lam x) = -w x)
    (hA : ∀ x ∈ reflectedGapSet hn φ lam, 0 < w x)
    (hD : ∀ x ∈ exteriorHalfSet hn φ lam, w x = 0)
    (hH : ∀ x ∈ epigraphSlice hn φ lam, 0 ≤ w x) :
    ∀ x ∈ epigraphSlice hn φ lam, 0 < w x := by
  by_contra hnot
  push Not at hnot
  obtain ⟨x₀, hx₀, hw_le0⟩ := hnot
  have hw0 : w x₀ = 0 := le_antisymm hw_le0 (hH x₀ hx₀)
  have hx₀_sig : x₀ ∈ lowerHalfSpace hn lam := epigraphSlice_subset_lowerHalfSpace hn φ lam hx₀
  have hlog_nonneg : 0 ≤ logLaplacianPV w x₀ := by
    have h1 := heq x₀ hx₀
    rwa [hw0, mul_zero, logLaplacian_def, hw0, mul_zero, add_zero] at h1
  let T := hyperplaneReflect hn lam
  let Sigma := lowerHalfSpace hn lam
  have hmSigma : MeasurableSet Sigma := (isOpen_lowerHalfSpace hn lam).measurableSet
  let K : ℝ^[n] → ℝ := fun y ↦ (1 / ‖x₀ - T y‖ ^ n - 1 / ‖x₀ - y‖ ^ n) * w y
  obtain ⟨z₀, r₀, hr₀, hball_A⟩ :=
    exists_ball_subset_reflectedGapSet_inter_lowerHalfSpace hn hφ hlam
  obtain ⟨δ₀, hδ₀, hball_H⟩ := Metric.isOpen_iff.mp (isOpen_epigraphSlice hn hφ lam) x₀ hx₀
  have hdisj_balls : Disjoint (ball x₀ δ₀) (ball z₀ r₀) :=
    (disjoint_epigraphSlice_reflectedGapSet_inter_lowerHalfSpace hn φ lam).mono hball_H hball_A
  have hball_sub_sdiff : ball z₀ r₀ ⊆ Sigma \ ball x₀ δ₀ := fun y hy ↦
    ⟨(hball_A hy).2, fun hy0 ↦ Set.disjoint_left.mp hdisj_balls hy0 hy⟩
  have hK_int_sdiff : ∀ {δ : ℝ}, 0 < δ → IntegrableOn K (Sigma \ ball x₀ δ) volume :=
    fun {δ} hδ ↦
      (((integrableOn_div_norm_hyperplaneReflect_lowerHalfSpace hn hwL hx₀_sig).mono_set
        sdiff_subset).sub ((integrableOn_div_norm_pow_compl_ball hwL x₀ hδ).mono_set
        fun (_ : ℝ^[n]) (hy : _ ∈ Sigma \ ball x₀ δ) ↦ hy.2)).congr
        (Eventually.of_forall fun y ↦ by dsimp only [K, Pi.sub_apply]; ring)
  have hK_nonpos_ae : ∀ᵐ y ∂(volume.restrict Sigma), K y ≤ 0 := by
    have hfront : volume (frontier (epigraphSet hn φ) ∩ Sigma) = 0 :=
      measure_mono_null inter_subset_left (volume_frontier_epigraphSet_eq_zero hn hφ)
    have hae : ∀ᵐ y ∂(volume.restrict Sigma),
        y ∈ Sigma \ (frontier (epigraphSet hn φ) ∩ Sigma) := by
      rw [ae_restrict_iff' hmSigma]
      have hnull :
          volume ({y : ℝ^[n] | y ∈ Sigma ∧ (y ∈ Sigma → y ∈ frontier (epigraphSet hn φ))}) = 0 :=
        measure_mono_null (fun y hy ↦ by dsimp only [mem_ofPred_eq] at hy; exact ⟨hy.2 hy.1, hy.1⟩)
          hfront
      simpa [ae_iff, Sigma] using hnull
    filter_upwards [hae] with y hy
    rcases eq_or_ne x₀ y with rfl | hne
    · simp [K, hw0]
    · have hk_neg := reflection_kernel_diff_neg hn hx₀_sig hy.1 hne
      have hpart := epigraphSlice_union_reflectedGapSet_sdiff_frontier_union_exteriorHalfSet hn
        hφ.continuous lam
      rw [← hpart] at hy
      have hw_nonneg : 0 ≤ w y := by
        rcases hy with (hyH | hyA) | hyD
        · exact hH y hyH
        · exact (hA y hyA.1.1).le
        · rw [hD y hyD]
      exact mul_nonpos_of_nonpos_of_nonneg hk_neg.le hw_nonneg
  have hc₀_neg : ∫ y in ball z₀ r₀, K y < 0 := by
    have hK_neg_on : ∀ y ∈ ball z₀ r₀, K y < 0 := fun y hy ↦ mul_neg_of_neg_of_pos
      (reflection_kernel_diff_neg hn hx₀_sig (hball_A hy).2
        fun h ↦ Set.disjoint_left.mp hdisj_balls (mem_ball_self hδ₀) (h ▸ hy))
      (hA y (hball_A hy).1)
    have hpos_neg : 0 < ∫ y in ball z₀ r₀, -K y := by
      rw [integral_pos_iff_support_of_nonneg_ae]
      · have hsupp : Function.support (fun y ↦ -K y) ∩ ball z₀ r₀ = ball z₀ r₀ := by
          ext y; simp only [mem_inter_iff, Function.mem_support, ne_eq, neg_eq_zero]
          exact and_iff_right_of_imp fun hy ↦ (hK_neg_on y hy).ne
        rw [Measure.restrict_apply' isOpen_ball.measurableSet, hsupp]
        exact measure_ball_pos volume z₀ hr₀
      · filter_upwards [ae_restrict_mem isOpen_ball.measurableSet] with y hy
        exact neg_nonneg.mpr (hK_neg_on y hy).le
      · exact ((hK_int_sdiff hδ₀).mono_set hball_sub_sdiff).neg
    rw [integral_neg] at hpos_neg; linarith
  let rem : ℝ → ℝ := fun ε ↦ ∫ y in Sigma ∩ ball x₀ ε, w y / ‖x₀ - T y‖ ^ n
  have hrem_tendsto := tendsto_setIntegral_inter_ball_zero hn
    (integrableOn_div_norm_hyperplaneReflect_lowerHalfSpace hn hwL hx₀_sig) x₀
  have htrunc_le : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      logLaplacianPVTrunc ε w x₀ ≤ logLaplacianConst n * ((∫ y in ball z₀ r₀, K y) + rem ε) := by
    let δ₁ : ℝ := min (lam - lastCoord hn x₀) δ₀
    have hδ₁ : 0 < δ₁ := lt_min (sub_pos.mpr ((mem_lowerHalfSpace_iff hn lam x₀).mp hx₀_sig)) hδ₀
    filter_upwards [Ioo_mem_nhdsGT hδ₁] with ε hε
    have hε0 : 0 < ε := hε.1
    have hε_lam : ε ≤ lam - lastCoord hn x₀ := le_trans hε.2.le (min_le_left _ _)
    have hε_δ₀ : ε ≤ δ₀ := le_trans hε.2.le (min_le_right _ _)
    rw [logLaplacianPVTrunc_eq_reflection_sum hn hwL hanti hε0 hε_lam]
    refine mul_le_mul_of_nonneg_left ?_ (logLaplacianConst_pos hn).le
    have hI₁ : ∫ y in Sigma \ ball x₀ ε,
        ((ball x₀ 1).indicator (fun _ ↦ w x₀) y - w y) / ‖x₀ - y‖ ^ n =
        ∫ y in Sigma \ ball x₀ ε, (-w y) / ‖x₀ - y‖ ^ n :=
      setIntegral_congr_fun (hmSigma.diff isOpen_ball.measurableSet) fun y _ ↦ by simp [hw0]
    have hI₂_simp : ∫ y in Sigma,
        ((ball (T x₀) 1).indicator (fun _ ↦ w x₀) y + w y) / ‖x₀ - T y‖ ^ n =
        ∫ y in Sigma, w y / ‖x₀ - T y‖ ^ n :=
      setIntegral_congr_fun hmSigma fun y _ ↦ by simp [hw0]
    have hI₂_int := integrableOn_div_norm_hyperplaneReflect_lowerHalfSpace hn hwL hx₀_sig
    have hI₂_split : ∫ y in Sigma, w y / ‖x₀ - T y‖ ^ n =
        (∫ y in Sigma \ ball x₀ ε, w y / ‖x₀ - T y‖ ^ n) + rem ε := by
      conv_lhs => rw [← Set.sdiff_union_inter Sigma (ball x₀ ε)]
      exact setIntegral_union (Set.disjoint_left.mpr fun (y : ℝ^[n]) hy₁ hy₂ ↦ hy₁.2 hy₂.2)
        (hmSigma.inter isOpen_ball.measurableSet)
        (hI₂_int.mono_set sdiff_subset) (hI₂_int.mono_set inter_subset_left)
    have hcomb : (∫ y in Sigma \ ball x₀ ε, (-w y) / ‖x₀ - y‖ ^ n) +
        (∫ y in Sigma \ ball x₀ ε, w y / ‖x₀ - T y‖ ^ n) =
        ∫ y in Sigma \ ball x₀ ε, K y := by
      have h1 : IntegrableOn (fun y : ℝ^[n] ↦ (-w y) / ‖x₀ - y‖ ^ n) (Sigma \ ball x₀ ε) volume :=
        (((integrableOn_div_norm_pow_compl_ball hwL x₀ hε0).mono_set
          fun (_ : ℝ^[n]) (hy : _ ∈ Sigma \ ball x₀ ε) ↦ hy.2).neg).congr
          (Eventually.of_forall fun y ↦ (neg_div _ _).symm)
      rw [← integral_add h1 (hI₂_int.mono_set sdiff_subset)]
      exact setIntegral_congr_fun (hmSigma.diff isOpen_ball.measurableSet)
        fun y _ ↦ by dsimp only [K]; ring
    have hball_sub_eps : ball z₀ r₀ ⊆ Sigma \ ball x₀ ε :=
      hball_sub_sdiff.trans (Set.sdiff_subset_sdiff_right (Metric.ball_subset_ball hε_δ₀))
    have hK_le_ball : ∫ y in Sigma \ ball x₀ ε, K y ≤ ∫ y in ball z₀ r₀, K y := by
      conv_lhs => rw [← Set.union_sdiff_cancel hball_sub_eps]
      rw [setIntegral_union
        (Set.disjoint_left.mpr fun y hy₁ hy₂ ↦ by simp only [Set.mem_sdiff] at hy₂; exact hy₂.2 hy₁)
        ((hmSigma.diff isOpen_ball.measurableSet).diff isOpen_ball.measurableSet)
        ((hK_int_sdiff hε0).mono_set hball_sub_eps) ((hK_int_sdiff hε0).mono_set sdiff_subset)]
      linarith [integral_nonpos_of_ae
        (μ := volume.restrict ((Sigma \ ball x₀ ε) \ ball z₀ r₀))
        (ae_restrict_of_ae_restrict_of_subset (sdiff_subset.trans sdiff_subset) hK_nonpos_ae)]
    rw [hI₁, hI₂_simp, hI₂_split, ← add_assoc, hcomb]; linarith
  have hle := le_of_tendsto_of_tendsto
    (tendsto_logLaplacianPVTrunc hn (isOpen_epigraphSlice hn hφ lam) hwL hwC hx₀)
    ((tendsto_const_nhds.add hrem_tendsto).const_mul (logLaplacianConst n)) htrunc_le
  have hneg : logLaplacianConst n * ((∫ y in ball z₀ r₀, K y) + 0) < 0 := by
    rw [add_zero]; exact mul_neg_of_pos_of_neg (logLaplacianConst_pos hn) hc₀_neg
  linarith

end StrongMaxPrinciple

/-! ### Minimum-point singular integral upper bounds -/

section MinPointBounds

variable {n : ℕ}

/-- Pointwise kernel inequality at a negative minimum $x_0 \in \Sigma_\lambda$ for any $y \in
\Sigma_\lambda \setminus \{x_0\}$ satisfying either $w(x_0) \le w(y)$ or $0 \le w(y)$. -/
private lemma pointwise_reflection_le_of_min_or_nonneg (hn : 1 ≤ n) {lam : ℝ} {w : ℝ^[n] → ℝ}
    {x₀ y : ℝ^[n]} (hx₀ : x₀ ∈ lowerHalfSpace hn lam) (hy : y ∈ lowerHalfSpace hn lam)
    (hne : x₀ ≠ y) (hneg : w x₀ < 0) (hy_cond : w x₀ ≤ w y ∨ 0 ≤ w y) :
    (w x₀ - w y) / ‖x₀ - y‖ ^ n +
      ((ball (hyperplaneReflect hn lam x₀) 1).indicator (fun _ ↦ w x₀) y + w y) /
        ‖x₀ - hyperplaneReflect hn lam y‖ ^ n ≤
      w x₀ / ‖x₀ - hyperplaneReflect hn lam y‖ ^ n := by
  let T := hyperplaneReflect hn lam
  have hy_pos : 0 < ‖x₀ - y‖ ^ n := pow_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hne)) n
  have hdist : ‖x₀ - y‖ < ‖x₀ - T y‖ := by
    have h := dist_lt_dist_hyperplaneReflect hn hx₀ hy; rwa [dist_eq_norm, dist_eq_norm] at h
  have hpow_le := pow_le_pow_left₀ (norm_nonneg _) hdist.le n
  have hinv := inv_anti₀ hy_pos hpow_le
  have hind2_div : (ball (T x₀) 1).indicator (fun _ ↦ w x₀) y / ‖x₀ - T y‖ ^ n ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (by by_cases hyT : y ∈ ball (T x₀) 1 <;> simp [hyT, hneg.le])
      (lt_of_lt_of_le hy_pos hpow_le).le
  rcases hy_cond with hmin_y | hw_nonneg
  · have hstep1 : (w x₀ - w y) / ‖x₀ - y‖ ^ n ≤ (w x₀ - w y) / ‖x₀ - T y‖ ^ n := by
      rw [div_eq_mul_inv, div_eq_mul_inv]
      exact mul_le_mul_of_nonpos_left hinv (sub_nonpos.mpr hmin_y)
    have hadd : (w x₀ - w y) / ‖x₀ - T y‖ ^ n +
        ((ball (T x₀) 1).indicator (fun _ ↦ w x₀) y + w y) / ‖x₀ - T y‖ ^ n =
        w x₀ / ‖x₀ - T y‖ ^ n +
          (ball (T x₀) 1).indicator (fun _ ↦ w x₀) y / ‖x₀ - T y‖ ^ n := by ring
    linarith
  · have hrew : (w x₀ - w y) / ‖x₀ - y‖ ^ n +
        ((ball (T x₀) 1).indicator (fun _ ↦ w x₀) y + w y) / ‖x₀ - T y‖ ^ n =
        w x₀ / ‖x₀ - y‖ ^ n +
          (ball (T x₀) 1).indicator (fun _ ↦ w x₀) y / ‖x₀ - T y‖ ^ n +
          (1 / ‖x₀ - T y‖ ^ n - 1 / ‖x₀ - y‖ ^ n) * w y := by ring
    have hterm1 : w x₀ / ‖x₀ - y‖ ^ n ≤ w x₀ / ‖x₀ - T y‖ ^ n := by
      rw [div_eq_mul_inv, div_eq_mul_inv]
      exact mul_le_mul_of_nonpos_left hinv hneg.le
    linarith [mul_nonpos_of_nonpos_of_nonneg
      (reflection_kernel_diff_neg hn hx₀ hy hne).le hw_nonneg]

/-- Unified singular integral upper bound at a negative minimum $x_0 \in H_\lambda$, excising any
closed subset $S \subseteq H_\lambda$ on which $w \ge 0$. -/
private lemma logLaplacianPV_le_of_isMinOn_antisymmetric_sdiff (hn : 1 ≤ n)
    {φ : ℝ^[n - 1] → ℝ} (hφ : IsLipschitzCoerciveEpigraph φ)
    {lam : ℝ} {w : ℝ^[n] → ℝ} (hwL : InLogTailSpace w)
    (hwC : IsC11LocOn w (epigraphSlice hn φ lam))
    (hanti : ∀ x : ℝ^[n], w (hyperplaneReflect hn lam x) = -w x)
    (hA : ∀ x ∈ reflectedGapSet hn φ lam, 0 ≤ w x)
    (hD : ∀ x ∈ exteriorHalfSet hn φ lam, w x = 0)
    {x₀ : ℝ^[n]} (hx₀ : x₀ ∈ epigraphSlice hn φ lam)
    (hmin : IsMinOn w (epigraphSlice hn φ lam) x₀) (hneg : w x₀ < 0)
    {S : Set ℝ^[n]} (hS_closed : IsClosed S) (hS_sub : S ⊆ epigraphSlice hn φ lam)
    (hS_nonneg : ∀ y ∈ S, 0 ≤ w y) :
    logLaplacianPV w x₀ ≤
      logLaplacianConst n *
        (w x₀ * (∫ y in (lowerHalfSpace hn lam ∩ ball x₀ 1) \ S,
            1 / ‖x₀ - hyperplaneReflect hn lam y‖ ^ n) +
          (∫ y in S ∩ ball x₀ 1,
            (1 / ‖x₀ - hyperplaneReflect hn lam y‖ ^ n - 1 / ‖x₀ - y‖ ^ n) * w y) +
          (∫ y in epigraphSlice hn φ lam \ ball x₀ 1,
            (1 / ‖x₀ - hyperplaneReflect hn lam y‖ ^ n - 1 / ‖x₀ - y‖ ^ n) * w y)) := by
  let T := hyperplaneReflect hn lam
  let Sigma := lowerHalfSpace hn lam
  let H := epigraphSlice hn φ lam
  have hmSigma : MeasurableSet Sigma := (isOpen_lowerHalfSpace hn lam).measurableSet
  have hmB1 : MeasurableSet (Sigma ∩ ball x₀ 1) := hmSigma.inter isOpen_ball.measurableSet
  have hx₀_sig : x₀ ∈ Sigma := epigraphSlice_subset_lowerHalfSpace hn φ lam hx₀
  have hx₀_not_S : x₀ ∉ S := fun hxS ↦ by linarith [hS_nonneg x₀ hxS, hneg]
  obtain ⟨δ_S, hδ_S, hball_S_compl⟩ := Metric.isOpen_iff.mp hS_closed.isOpen_compl x₀ hx₀_not_S
  let rem₁ : ℝ → ℝ := fun ε ↦
    ∫ y in ((Sigma ∩ ball x₀ 1) \ S) ∩ ball x₀ ε, w x₀ / ‖x₀ - T y‖ ^ n
  let rem₂ : ℝ → ℝ := fun ε ↦
    ∫ y in (Sigma ∩ ball x₀ 1) ∩ ball x₀ ε,
      ((ball (T x₀) 1).indicator (fun _ ↦ w x₀) y + w y) / ‖x₀ - T y‖ ^ n
  have hint_w_T := integrableOn_div_norm_hyperplaneReflect_lowerHalfSpace hn hwL hx₀_sig
  have hint_f₂ := integrableOn_reflected_trunc_num hn hwL hx₀_sig (w x₀)
  have hint_wx₀_T : IntegrableOn (fun y : ℝ^[n] ↦ w x₀ / ‖x₀ - T y‖ ^ n)
      (Sigma ∩ ball x₀ 1) volume :=
    ((integrableOn_one_div_norm_hyperplaneReflect_inter_ball hn hx₀_sig x₀).const_mul
      (w x₀)).congr (Eventually.of_forall fun y ↦ by dsimp only; rw [mul_one_div])
  have hrem₁_tendsto : Tendsto rem₁ (𝓝[>] (0 : ℝ)) (𝓝 0) :=
    tendsto_setIntegral_inter_ball_zero hn (hint_wx₀_T.mono_set sdiff_subset) x₀
  have hrem₂_tendsto : Tendsto rem₂ (𝓝[>] (0 : ℝ)) (𝓝 0) :=
    tendsto_setIntegral_inter_ball_zero hn (hint_f₂.mono_set inter_subset_left) x₀
  let RHS_base : ℝ :=
    (∫ y in (Sigma ∩ ball x₀ 1) \ S, w x₀ / ‖x₀ - T y‖ ^ n) +
      (∫ y in S ∩ ball x₀ 1, (1 / ‖x₀ - T y‖ ^ n - 1 / ‖x₀ - y‖ ^ n) * w y) +
      (∫ y in H \ ball x₀ 1, (1 / ‖x₀ - T y‖ ^ n - 1 / ‖x₀ - y‖ ^ n) * w y)
  have htrunc_le : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      logLaplacianPVTrunc ε w x₀ ≤ logLaplacianConst n * (RHS_base - rem₁ ε + rem₂ ε) := by
    let δ_all : ℝ := min 1 (min (lam - lastCoord hn x₀) δ_S)
    have hδ_all : 0 < δ_all :=
      lt_min one_pos (lt_min (sub_pos.mpr ((mem_lowerHalfSpace_iff hn lam x₀).mp hx₀_sig)) hδ_S)
    filter_upwards [Ioo_mem_nhdsGT hδ_all] with ε hε
    have hε0 : 0 < ε := hε.1
    have hε1 : ε < 1 := lt_of_lt_of_le hε.2 (min_le_left _ _)
    have hε_lam : ε ≤ lam - lastCoord hn x₀ :=
      le_trans hε.2.le (le_trans (min_le_right _ _) (min_le_left _ _))
    have hε_S : ε < δ_S :=
      lt_of_lt_of_le hε.2 (le_trans (min_le_right _ _) (min_le_right _ _))
    rw [logLaplacianPVTrunc_eq_reflection_sum hn hwL hanti hε0 hε_lam]
    refine mul_le_mul_of_nonneg_left ?_ (logLaplacianConst_pos hn).le
    have hSigma_eps_b1 : Sigma \ ball x₀ ε =
        ((Sigma ∩ ball x₀ 1) \ ball x₀ ε) ∪ (Sigma \ ball x₀ 1) := by
      ext y; simp only [Set.mem_sdiff, mem_union, mem_inter_iff, mem_ball]
      refine ⟨fun ⟨hyS, hne⟩ ↦ ?_, ?_⟩
      · by_cases h1 : dist y x₀ < 1
        · exact Or.inl ⟨⟨hyS, h1⟩, hne⟩
        · exact Or.inr ⟨hyS, h1⟩
      · rintro (⟨⟨hyS, _⟩, hne⟩ | ⟨hyS, hn1⟩)
        · exact ⟨hyS, hne⟩
        · exact ⟨hyS, fun h ↦ hn1 (lt_trans h hε1)⟩
    let f₁ : ℝ^[n] → ℝ := fun y ↦ ((ball x₀ 1).indicator (fun _ ↦ w x₀) y - w y) / ‖x₀ - y‖ ^ n
    let f₂ : ℝ^[n] → ℝ :=
      fun y ↦ ((ball (T x₀) 1).indicator (fun _ ↦ w x₀) y + w y) / ‖x₀ - T y‖ ^ n
    have hf₁_int : IntegrableOn f₁ (Sigma \ ball x₀ ε) volume :=
      (integrableOn_logLaplacianPVTrunc_integrand hwL x₀ hε0).mono_set fun _ hy ↦ hy.2
    have hsplit1 : ∫ y in Sigma \ ball x₀ ε, f₁ y =
        (∫ y in (Sigma ∩ ball x₀ 1) \ ball x₀ ε, f₁ y) + (∫ y in Sigma \ ball x₀ 1, f₁ y) := by
      rw [hSigma_eps_b1]
      exact setIntegral_union (Set.disjoint_left.mpr fun (y : ℝ^[n]) hy₁ hy₂ ↦ hy₂.2 hy₁.1.2)
        (hmSigma.diff isOpen_ball.measurableSet)
        (hf₁_int.mono_set (by rw [hSigma_eps_b1]; exact subset_union_left))
        (hf₁_int.mono_set (by rw [hSigma_eps_b1]; exact subset_union_right))
    have hsplit2 : ∫ y in Sigma, f₂ y =
        (∫ y in Sigma ∩ ball x₀ 1, f₂ y) + (∫ y in Sigma \ ball x₀ 1, f₂ y) := by
      conv_lhs => rw [← Set.inter_union_sdiff Sigma (ball x₀ 1)]
      exact setIntegral_union (Set.disjoint_left.mpr fun (y : ℝ^[n]) hy₁ hy₂ ↦ hy₂.2 hy₁.2)
        (hmSigma.diff isOpen_ball.measurableSet)
        (hint_f₂.mono_set inter_subset_left) (hint_f₂.mono_set sdiff_subset)
    have hpart : H ∪ (reflectedGapSet hn φ lam ∩ Sigma) ∪ exteriorHalfSet hn φ lam = Sigma :=
      epigraphSlice_union_reflectedGapSet_inter_union_exteriorHalfSet hn φ lam
    have houter : (∫ y in Sigma \ ball x₀ 1, f₁ y) + (∫ y in Sigma \ ball x₀ 1, f₂ y) ≤
        ∫ y in H \ ball x₀ 1, (1 / ‖x₀ - T y‖ ^ n - 1 / ‖x₀ - y‖ ^ n) * w y := by
      rw [← integral_add (hf₁_int.mono_set (by rw [hSigma_eps_b1]; exact subset_union_right))
        (hint_f₂.mono_set sdiff_subset)]
      let K : ℝ^[n] → ℝ := fun y ↦ (1 / ‖x₀ - T y‖ ^ n - 1 / ‖x₀ - y‖ ^ n) * w y
      have hK_eq : ∀ y ∈ Sigma \ ball x₀ 1, f₁ y + f₂ y = K y := fun y hy ↦ by
        have hnot1 : y ∉ ball x₀ 1 := hy.2
        have hdist : dist x₀ y < dist x₀ (T y) := dist_lt_dist_hyperplaneReflect hn hx₀_sig hy.1
        have hnot2 : y ∉ ball (T x₀) 1 := by
          simp only [mem_ball, not_lt] at hnot1 ⊢; rw [dist_comm] at hnot1
          have hTmap := dist_hyperplaneReflect_comm hn lam x₀ y
          rw [dist_comm (T y) x₀] at hTmap; linarith
        simp only [f₁, f₂, K, indicator_of_notMem hnot1, indicator_of_notMem hnot2]; ring
      have hK_out_int : IntegrableOn K (Sigma \ ball x₀ 1) volume :=
        ((hf₁_int.mono_set (by rw [hSigma_eps_b1]; exact subset_union_right)).add
          (hint_f₂.mono_set sdiff_subset)).congr_fun hK_eq (hmSigma.diff isOpen_ball.measurableSet)
      rw [setIntegral_congr_fun (hmSigma.diff isOpen_ball.measurableSet) hK_eq]
      have hsub_H_out : H \ ball x₀ 1 ⊆ Sigma \ ball x₀ 1 :=
        Set.sdiff_subset_sdiff_left (epigraphSlice_subset_lowerHalfSpace hn φ lam)
      conv_lhs => rw [← Set.union_sdiff_cancel hsub_H_out]
      rw [setIntegral_union
        (Set.disjoint_left.mpr fun y hy₁ hy₂ ↦ by simp only [Set.mem_sdiff] at hy₂; exact hy₂.2 hy₁)
        ((hmSigma.diff isOpen_ball.measurableSet).diff
          ((isOpen_epigraphSlice hn hφ lam).measurableSet.diff isOpen_ball.measurableSet))
        (hK_out_int.mono_set hsub_H_out) (hK_out_int.mono_set sdiff_subset)]
      have htail_nonpos : ∫ y in (Sigma \ ball x₀ 1) \ (H \ ball x₀ 1), K y ≤ 0 := by
        refine integral_nonpos_of_ae ?_
        filter_upwards [ae_restrict_mem ((hmSigma.diff isOpen_ball.measurableSet).diff
          ((isOpen_epigraphSlice hn hφ lam).measurableSet.diff isOpen_ball.measurableSet))]
          with y hy
        have hy_sig : y ∈ Sigma := hy.1.1
        have hnH : y ∉ H := fun hyH ↦ hy.2 ⟨hyH, hy.1.2⟩
        have hw_nonneg : 0 ≤ w y := by
          rw [← hpart] at hy_sig
          rcases hy_sig with (hyH | hyA) | hyD
          · exact absurd hyH hnH
          · exact hA y hyA.1
          · rw [hD y hyD]
        exact mul_nonpos_of_nonpos_of_nonneg
          (reflection_kernel_diff_neg hn hx₀_sig hy.1.1 fun h ↦ hnH (h ▸ hx₀)).le hw_nonneg
      linarith
    have hsplit2_in : ∫ y in Sigma ∩ ball x₀ 1, f₂ y =
        (∫ y in (Sigma ∩ ball x₀ 1) \ ball x₀ ε, f₂ y) + rem₂ ε := by
      conv_lhs => rw [← Set.sdiff_union_inter (Sigma ∩ ball x₀ 1) (ball x₀ ε)]
      exact setIntegral_union (Set.disjoint_left.mpr fun (y : ℝ^[n]) hy₁ hy₂ ↦ hy₁.2 hy₂.2)
        (hmB1.inter isOpen_ball.measurableSet)
        (hint_f₂.mono_set (sdiff_subset.trans inter_subset_left))
        (hint_f₂.mono_set (inter_subset_left.trans inter_subset_left))
    have hinner_eps :
        (∫ y in (Sigma ∩ ball x₀ 1) \ ball x₀ ε, f₁ y) +
          (∫ y in (Sigma ∩ ball x₀ 1) \ ball x₀ ε, f₂ y) ≤
        (∫ y in (Sigma ∩ ball x₀ 1) \ S, w x₀ / ‖x₀ - T y‖ ^ n) - rem₁ ε +
          ∫ y in S ∩ ball x₀ 1, (1 / ‖x₀ - T y‖ ^ n - 1 / ‖x₀ - y‖ ^ n) * w y := by
      rw [← integral_add (hf₁_int.mono_set (by rw [hSigma_eps_b1]; exact subset_union_left))
        (hint_f₂.mono_set (sdiff_subset.trans inter_subset_left))]
      let U₁ := ((Sigma ∩ ball x₀ 1) \ S) \ ball x₀ ε
      let U₂ := S ∩ ball x₀ 1
      have hU_union : (Sigma ∩ ball x₀ 1) \ ball x₀ ε = U₁ ∪ U₂ := by
        ext y; simp only [U₁, U₂, Set.mem_sdiff, mem_union, mem_inter_iff]
        refine ⟨fun ⟨⟨hySig, hy1⟩, hne⟩ ↦ ?_, ?_⟩
        · by_cases hyS : y ∈ S
          · exact Or.inr ⟨hyS, hy1⟩
          · exact Or.inl ⟨⟨⟨hySig, hy1⟩, hyS⟩, hne⟩
        · rintro (⟨⟨⟨hySig, hy1⟩, _⟩, hne⟩ | ⟨hyS, hy1⟩)
          · exact ⟨⟨hySig, hy1⟩, hne⟩
          · exact ⟨⟨epigraphSlice_subset_lowerHalfSpace hn φ lam (hS_sub hyS), hy1⟩,
              fun hyb ↦ hball_S_compl (Metric.ball_subset_ball hε_S.le hyb) hyS⟩
      have hf12_int : IntegrableOn (fun y ↦ f₁ y + f₂ y) ((Sigma ∩ ball x₀ 1) \ ball x₀ ε) volume :=
        (hf₁_int.mono_set (by rw [hSigma_eps_b1]; exact subset_union_left)).add
          (hint_f₂.mono_set (sdiff_subset.trans inter_subset_left))
      rw [hU_union, setIntegral_union
        (Set.disjoint_left.mpr fun y hy₁ hy₂ ↦ by
          simp only [U₁, Set.mem_sdiff, mem_inter_iff] at hy₁ hy₂; exact hy₁.1.2 hy₂.1)
        (hS_closed.measurableSet.inter isOpen_ball.measurableSet)
        (hf12_int.mono_set (by rw [hU_union]; exact subset_union_left))
        (hf12_int.mono_set (by rw [hU_union]; exact subset_union_right))]
      have hU₁_le : ∫ y in U₁, (f₁ y + f₂ y) ≤
          (∫ y in (Sigma ∩ ball x₀ 1) \ S, w x₀ / ‖x₀ - T y‖ ^ n) - rem₁ ε := by
        have hpt : ∫ y in U₁, (f₁ y + f₂ y) ≤ ∫ y in U₁, w x₀ / ‖x₀ - T y‖ ^ n := by
          refine setIntegral_mono_on (hf12_int.mono_set (by rw [hU_union]; exact subset_union_left))
            (hint_wx₀_T.mono_set (sdiff_subset.trans sdiff_subset))
            ((hmB1.diff hS_closed.measurableSet).diff isOpen_ball.measurableSet) fun y hy ↦ ?_
          have hy_sig : y ∈ Sigma := hy.1.1.1
          have hy_cond : w x₀ ≤ w y ∨ 0 ≤ w y := by
            rw [← hpart] at hy_sig
            rcases hy_sig with (hyH | hyA) | hyD
            · exact Or.inl (hmin hyH)
            · exact Or.inr (hA y hyA.1)
            · exact Or.inr (by rw [hD y hyD])
          dsimp only [f₁, f₂]; rw [indicator_of_mem hy.1.1.2]
          exact pointwise_reflection_le_of_min_or_nonneg hn hx₀_sig hy.1.1.1
            (fun h ↦ by subst h; exact hy.2 (mem_ball_self hε0)) hneg hy_cond
        have hU₁_eq : ∫ y in (Sigma ∩ ball x₀ 1) \ S, w x₀ / ‖x₀ - T y‖ ^ n =
            (∫ y in U₁, w x₀ / ‖x₀ - T y‖ ^ n) + rem₁ ε := by
          conv_lhs => rw [← Set.sdiff_union_inter ((Sigma ∩ ball x₀ 1) \ S) (ball x₀ ε)]
          exact setIntegral_union (Set.disjoint_left.mpr fun (y : ℝ^[n]) hy₁ hy₂ ↦ hy₁.2 hy₂.2)
            ((hmB1.diff hS_closed.measurableSet).inter isOpen_ball.measurableSet)
            (hint_wx₀_T.mono_set (sdiff_subset.trans sdiff_subset))
            (hint_wx₀_T.mono_set (inter_subset_left.trans sdiff_subset))
        linarith
      have hU₂_le : ∫ y in U₂, (f₁ y + f₂ y) ≤
          ∫ y in U₂, (1 / ‖x₀ - T y‖ ^ n - 1 / ‖x₀ - y‖ ^ n) * w y := by
        have hK_U₂_int : IntegrableOn
            (fun y ↦ (1 / ‖x₀ - T y‖ ^ n - 1 / ‖x₀ - y‖ ^ n) * w y) U₂ volume :=
          ((hint_w_T.mono_set (show U₂ ⊆ lowerHalfSpace hn lam from
            inter_subset_left.trans
              (hS_sub.trans (epigraphSlice_subset_lowerHalfSpace hn φ lam)))).sub
            ((integrableOn_div_norm_pow_compl_ball hwL x₀ hδ_S).mono_set
              fun (_ : ℝ^[n]) (hy : _ ∈ U₂) hb ↦ hball_S_compl hb hy.1)).congr
            (Eventually.of_forall fun y ↦ by dsimp only [Pi.sub_apply]; ring)
        refine setIntegral_mono_on (hf12_int.mono_set (by rw [hU_union]; exact subset_union_right))
          hK_U₂_int (hS_closed.measurableSet.inter isOpen_ball.measurableSet) fun y hy ↦ ?_
        have hrew : f₁ y + f₂ y =
            w x₀ / ‖x₀ - y‖ ^ n +
              (ball (T x₀) 1).indicator (fun _ ↦ w x₀) y / ‖x₀ - T y‖ ^ n +
              (1 / ‖x₀ - T y‖ ^ n - 1 / ‖x₀ - y‖ ^ n) * w y := by
          dsimp only [f₁, f₂]; rw [indicator_of_mem hy.2]; ring
        have h1 := div_nonpos_of_nonpos_of_nonneg hneg.le (pow_nonneg (norm_nonneg (x₀ - y)) n)
        have h2 : (ball (T x₀) 1).indicator (fun _ ↦ w x₀) y / ‖x₀ - T y‖ ^ n ≤ 0 :=
          div_nonpos_of_nonpos_of_nonneg (Set.indicator_nonpos (fun (_ : ℝ^[n]) _ ↦ hneg.le) y)
            (pow_nonneg (norm_nonneg (x₀ - T y)) n)
        linarith
      linarith
    rw [hsplit1, hsplit2, hsplit2_in]; linarith
  have hle := le_of_tendsto_of_tendsto
    (tendsto_logLaplacianPVTrunc hn (isOpen_epigraphSlice hn hφ lam) hwL hwC hx₀)
    (((tendsto_const_nhds.sub hrem₁_tendsto).add hrem₂_tendsto).const_mul (logLaplacianConst n))
    htrunc_le
  have hmul_const : ∫ y in (Sigma ∩ ball x₀ 1) \ S, w x₀ / ‖x₀ - T y‖ ^ n =
      w x₀ * ∫ y in (Sigma ∩ ball x₀ 1) \ S, 1 / ‖x₀ - T y‖ ^ n := by
    rw [← integral_const_mul]
    exact setIntegral_congr_fun (hmB1.diff hS_closed.measurableSet) fun y _ ↦ by ring
  simpa [RHS_base, hmul_const, Sigma, H, T] using hle

/-- Singular integral upper bound on $(-\Delta)^L w(x_0)$ at a negative minimum $x_0 \in H_\lambda$
of an antisymmetric function $w \in L_0(\mathbb{R}^n) \cap C^{1,1}_{\mathrm{loc}}(H_\lambda)$
satisfying $w \ge 0$ on $A_\lambda$ and $w = 0$ on $D_\lambda$. -/
theorem logLaplacianPV_le_of_isMinOn_antisymmetric (hn : 1 ≤ n)
    {φ : ℝ^[n - 1] → ℝ} (hφ : IsLipschitzCoerciveEpigraph φ)
    {lam : ℝ} {w : ℝ^[n] → ℝ} (hwL : InLogTailSpace w)
    (hwC : IsC11LocOn w (epigraphSlice hn φ lam))
    (hanti : ∀ x : ℝ^[n], w (hyperplaneReflect hn lam x) = -w x)
    (hA : ∀ x ∈ reflectedGapSet hn φ lam, 0 ≤ w x)
    (hD : ∀ x ∈ exteriorHalfSet hn φ lam, w x = 0)
    {x₀ : ℝ^[n]} (hx₀ : x₀ ∈ epigraphSlice hn φ lam)
    (hmin : IsMinOn w (epigraphSlice hn φ lam) x₀) (hneg : w x₀ < 0) :
    logLaplacianPV w x₀ ≤
      logLaplacianConst n *
        (w x₀ * (∫ y in lowerHalfSpace hn lam ∩ ball x₀ 1,
            1 / ‖x₀ - hyperplaneReflect hn lam y‖ ^ n) +
          (∫ y in epigraphSlice hn φ lam \ ball x₀ 1,
            (1 / ‖x₀ - hyperplaneReflect hn lam y‖ ^ n - 1 / ‖x₀ - y‖ ^ n) * w y)) := by
  have h := logLaplacianPV_le_of_isMinOn_antisymmetric_sdiff hn hφ hwL hwC hanti hA hD hx₀ hmin hneg
    isClosed_empty (empty_subset _) (fun _ hy ↦ False.elim hy)
  simpa only [sdiff_empty, empty_inter, setIntegral_empty, add_zero] using h

/-- Refined singular integral upper bound on $(-\Delta)^L w(x_0)$ at a negative minimum
$x_0 \in H_\lambda$ excising a closed ball $\overline{B_r(z_0)} \subseteq H_\lambda$ on which
$w \ge 0$. -/
theorem logLaplacianPV_le_of_isMinOn_antisymmetric_ball (hn : 1 ≤ n)
    {φ : ℝ^[n - 1] → ℝ} (hφ : IsLipschitzCoerciveEpigraph φ)
    {lam : ℝ} {w : ℝ^[n] → ℝ} (hwL : InLogTailSpace w)
    (hwC : IsC11LocOn w (epigraphSlice hn φ lam))
    (hanti : ∀ x : ℝ^[n], w (hyperplaneReflect hn lam x) = -w x)
    (hA : ∀ x ∈ reflectedGapSet hn φ lam, 0 ≤ w x)
    (hD : ∀ x ∈ exteriorHalfSet hn φ lam, w x = 0)
    {x₀ : ℝ^[n]} (hx₀ : x₀ ∈ epigraphSlice hn φ lam)
    (hmin : IsMinOn w (epigraphSlice hn φ lam) x₀) (hneg : w x₀ < 0)
    {z₀ : ℝ^[n]} {r : ℝ} (hr : 0 < r)
    (hsub : closedBall z₀ r ⊆ epigraphSlice hn φ lam)
    (hz₀_nonneg : ∀ y ∈ closedBall z₀ r, 0 ≤ w y) :
    logLaplacianPV w x₀ ≤
      logLaplacianConst n *
        (w x₀ * (∫ y in (lowerHalfSpace hn lam ∩ ball x₀ 1) \ closedBall z₀ r,
            1 / ‖x₀ - hyperplaneReflect hn lam y‖ ^ n) +
          (∫ y in closedBall z₀ r ∩ ball x₀ 1,
            (1 / ‖x₀ - hyperplaneReflect hn lam y‖ ^ n - 1 / ‖x₀ - y‖ ^ n) * w y) +
          (∫ y in epigraphSlice hn φ lam \ ball x₀ 1,
            (1 / ‖x₀ - hyperplaneReflect hn lam y‖ ^ n - 1 / ‖x₀ - y‖ ^ n) * w y)) := by
  have : (closedBall z₀ r).Nonempty := ⟨z₀, mem_closedBall_self hr.le⟩
  exact logLaplacianPV_le_of_isMinOn_antisymmetric_sdiff hn hφ hwL hwC hanti hA hD hx₀ hmin hneg
    isClosed_closedBall hsub hz₀_nonneg

/-- Volume-comparison upper bound on $(-\Delta)^L w(x_0)$ at a negative minimum $x_0 \in H_\lambda$,
bounding the exterior slice integral over $H_\lambda \setminus B_1(x_0)$ by
$-w(x_0) |H_\lambda|$. -/
theorem logLaplacianPV_le_of_isMinOn_antisymmetric_small_height (hn : 1 ≤ n)
    {φ : ℝ^[n - 1] → ℝ} (hφ : IsLipschitzCoerciveEpigraph φ)
    {lam : ℝ} {w : ℝ^[n] → ℝ} (hwL : InLogTailSpace w)
    (hwC : IsC11LocOn w (epigraphSlice hn φ lam))
    (hanti : ∀ x : ℝ^[n], w (hyperplaneReflect hn lam x) = -w x)
    (hA : ∀ x ∈ reflectedGapSet hn φ lam, 0 ≤ w x)
    (hD : ∀ x ∈ exteriorHalfSet hn φ lam, w x = 0)
    {x₀ : ℝ^[n]} (hx₀ : x₀ ∈ epigraphSlice hn φ lam)
    (hmin : IsMinOn w (epigraphSlice hn φ lam) x₀) (hneg : w x₀ < 0) :
    logLaplacianPV w x₀ ≤
      logLaplacianConst n * w x₀ *
        ((∫ y in lowerHalfSpace hn lam ∩ ball x₀ 1,
            1 / ‖x₀ - hyperplaneReflect hn lam y‖ ^ n) -
          volume.real (epigraphSlice hn φ lam)) := by
  let T := hyperplaneReflect hn lam
  let H := epigraphSlice hn φ lam
  have hx₀_sig : x₀ ∈ lowerHalfSpace hn lam := epigraphSlice_subset_lowerHalfSpace hn φ lam hx₀
  have hbase := logLaplacianPV_le_of_isMinOn_antisymmetric hn hφ hwL hwC hanti hA hD hx₀ hmin hneg
  have hH_fin : volume H < ⊤ := (isBounded_epigraphSlice hn hφ lam).measure_lt_top
  have hm_H_out : MeasurableSet (H \ ball x₀ 1) :=
    (isOpen_epigraphSlice hn hφ lam).measurableSet.diff isOpen_ball.measurableSet
  have hK_out_int : IntegrableOn
      (fun y : ℝ^[n] ↦ (1 / ‖x₀ - T y‖ ^ n - 1 / ‖x₀ - y‖ ^ n) * w y) (H \ ball x₀ 1) volume :=
    (((integrableOn_div_norm_hyperplaneReflect_lowerHalfSpace hn hwL hx₀_sig).mono_set
      ((sdiff_subset (s := H) (t := ball x₀ 1)).trans
        (epigraphSlice_subset_lowerHalfSpace hn φ lam))).sub
      ((integrableOn_div_norm_pow_compl_ball hwL x₀ zero_lt_one).mono_set
        fun (_ : ℝ^[n]) (hy : _ ∈ H \ ball x₀ 1) ↦ hy.2)).congr
      (Eventually.of_forall fun y ↦ by dsimp only [Pi.sub_apply]; ring)
  have hpt : ∫ y in H \ ball x₀ 1, (1 / ‖x₀ - T y‖ ^ n - 1 / ‖x₀ - y‖ ^ n) * w y ≤
      ∫ _ in H \ ball x₀ 1, (-w x₀) := by
    refine setIntegral_mono_on hK_out_int
      (integrableOn_const ((measure_mono sdiff_subset).trans_lt hH_fin).ne) hm_H_out fun y hy ↦ ?_
    have hy_sig := epigraphSlice_subset_lowerHalfSpace hn φ lam hy.1
    have h1_le : 1 ≤ ‖x₀ - y‖ := by
      simpa [mem_ball, not_lt, dist_eq_norm, norm_sub_rev] using hy.2
    have hne : x₀ ≠ y := fun h ↦ by subst h; rw [sub_self, norm_zero] at h1_le; linarith
    have hk_ge_neg1 : -1 ≤ 1 / ‖x₀ - T y‖ ^ n - 1 / ‖x₀ - y‖ ^ n := by
      have := div_nonneg zero_le_one (pow_nonneg (norm_nonneg (x₀ - T y)) n)
      have := div_le_one_of_le₀ (one_le_pow₀ h1_le) (by positivity : (0 : ℝ) ≤ ‖x₀ - y‖ ^ n)
      linarith
    linarith [mul_le_mul_of_nonpos_left (hmin hy.1)
      (reflection_kernel_diff_neg hn hx₀_sig hy_sig hne).le,
      mul_le_mul_of_nonpos_right hk_ge_neg1 hneg.le]
  have hconst : ∫ _ in H \ ball x₀ 1, (-w x₀) = (-w x₀) * volume.real (H \ ball x₀ 1) := by
    rw [setIntegral_const, smul_eq_mul, mul_comm]
  have hout_le : ∫ y in H \ ball x₀ 1, (1 / ‖x₀ - T y‖ ^ n - 1 / ‖x₀ - y‖ ^ n) * w y ≤
      -w x₀ * volume.real H := by
    linarith [mul_le_mul_of_nonneg_left
      (measureReal_mono (sdiff_subset (s := H) (t := ball x₀ 1)) hH_fin.ne)
      (show 0 ≤ -w x₀ by linarith)]
  rw [mul_assoc]
  refine hbase.trans (mul_le_mul_of_nonneg_left ?_ (logLaplacianConst_pos hn).le)
  linarith

end MinPointBounds

end Papers.arxiv_2310_10440
