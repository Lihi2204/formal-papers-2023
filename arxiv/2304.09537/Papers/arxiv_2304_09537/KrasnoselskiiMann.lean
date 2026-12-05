module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Alexander J. Zaslavski, "Global Convergence of Algorithms Based on Unions of Nonexpansive Maps",
arXiv:2304.09537, https://arxiv.org/abs/2304.09537. Source paper dedicated to the public domain
under CC0 1.0 Universal (https://creativecommons.org/publicdomain/zero/1.0/), provided without
warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original author is implied. See README.md. -/

public import PaperLib.Analysis.Paracontraction

import Papers.arxiv_2304_09537.MetricIteration

/-!
# Global Convergence of Krasnoselskii--Mann Iterations for Unions of Paracontractions

This module formalizes Sections 6--8 of Alexander J. Zaslavski,
"Global Convergence of Algorithms Based on Unions of Nonexpansive Maps" (`arXiv:2304.09537`):

- Uniform step-size bound, finite $\varepsilon$-exceedance cardinality, and asymptotic vanishing of
  consecutive differences for Krasnoselskii--Mann iterations
  $x_{t+1} \in (1 - \lambda_t) x_t + \lambda_t T(x_t)$ with $\lambda_t \in (\kappa, 1 - \kappa)$
  (`theorem_6_1`, with $\varepsilon > 0$ generalization `theorem_6_1_pos`).
- Global convergence to $x_* \in C$, eventual selector inclusion $\phi(x_t) \subseteq \phi(x_*)$,
  and active-operator fixed-point stabilization $T_i(x_*) = x_*$ (`theorem_6_2`), together with
  weak fixed-point membership $x_* \in F(T)$ (`mem_unionFixedPointsOn_of_theorem_6_2`).

## Main declarations

- `Papers.arxiv_2304_09537.theorem_6_1_pos`, `Papers.arxiv_2304_09537.theorem_6_1`:
  global boundedness, finite $\varepsilon$-step bound, and
  $\lim_{t \to \infty} \|x_t - x_{t+1}\| = 0$ for Krasnoselskii--Mann union iterates
  (Theorems in Sections 6 and 7).
- `Papers.arxiv_2304_09537.theorem_6_2`,
  `Papers.arxiv_2304_09537.mem_unionFixedPointsOn_of_theorem_6_2`:
  global convergence of Krasnoselskii--Mann union iterates, eventual selector inclusion, and
  active-operator fixed-point stabilization (Theorems in Sections 6 and 8).

## Source correspondence

- `main.tex` (Sections 6--8):
  - Section 6 / Section 7 (`\begin{theorem}`, lines 293--307, 326--381):
    `Papers.arxiv_2304_09537.theorem_6_1`, generalized via
    `Papers.arxiv_2304_09537.theorem_6_1_pos`.
  - Section 6 / Section 8 (`\begin{theorem}`, lines 312--323, 384--437):
    `Papers.arxiv_2304_09537.theorem_6_2`,
    `Papers.arxiv_2304_09537.mem_unionFixedPointsOn_of_theorem_6_2`.
  - Note: in Section 6 (line 321 of `main.tex`), the displayed equality
    $x_{t+1} = \lambda_t T_i(x_t) + (1 - \lambda) x_t$ omits the subscript $t$ on the second
    $\lambda$, meaning $(1 - \lambda_t) x_t$ as in (39) and lines 342, 393, and 422.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2304_09537

open Filter Set Topology

private lemma km_step_norm_sub_le {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {C : Set X} {m : ℕ} {T : Fin m → X → X}
    (hT_para : ∀ i, IsParacontractingOn C (T i)) {φ : X → Finset (Fin m)}
    {lam : ℕ → ℝ} (hlam : ∀ t, lam t ∈ Set.Icc (0 : ℝ) 1)
    {z_star : X} (hz : z_star ∈ commonFixedPointsOn C T)
    {x : ℕ → X} (hx_mem : ∀ t, x t ∈ C)
    (hx_step : ∀ t, x (t + 1) ∈ krasnoselskiiAvgSet (lam t) T φ (x t)) (t : ℕ) :
    ‖x (t + 1) - z_star‖ ≤ ‖x t - z_star‖ := by
  obtain ⟨s, _, hs_eq⟩ := mem_krasnoselskiiAvgSet_iff.mp (hx_step t)
  have h1 : 0 ≤ 1 - lam t := sub_nonneg.mpr (hlam t).2
  have h0 : 0 ≤ lam t := (hlam t).1
  have hdiff : x (t + 1) - z_star =
      (1 - lam t) • (x t - z_star) + lam t • (T s (x t) - z_star) := by
    rw [← hs_eq, krasnoselskiiAvg_apply]
    have hcomb : (1 - lam t) • x t + lam t • T s (x t) - z_star =
        (1 - lam t) • (x t - z_star) + lam t • (T s (x t) - z_star) := by
      rw [smul_sub, smul_sub]
      calc (1 - lam t) • x t + lam t • T s (x t) - z_star
          = (1 - lam t) • x t + lam t • T s (x t) - ((1 - lam t + lam t) • z_star) := by
              rw [sub_add_cancel, one_smul]
        _ = (1 - lam t) • x t - (1 - lam t) • z_star + (lam t • T s (x t) - lam t • z_star) := by
              rw [add_smul]
              abel
    exact hcomb
  have hTs : ‖T s (x t) - z_star‖ ≤ ‖x t - z_star‖ := by
    simpa only [dist_eq_norm, norm_sub_rev] using
      (hT_para s).dist_le ⟨hz.1, hz.2 s⟩ (hx_mem t)
  calc ‖x (t + 1) - z_star‖
      ≤ ‖(1 - lam t) • (x t - z_star)‖ + ‖lam t • (T s (x t) - z_star)‖ := by
          rw [hdiff]; exact norm_add_le _ _
    _ = (1 - lam t) * ‖x t - z_star‖ + lam t * ‖T s (x t) - z_star‖ := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg h1,
            norm_smul, Real.norm_eq_abs, abs_of_nonneg h0]
    _ ≤ (1 - lam t) * ‖x t - z_star‖ + lam t * ‖x t - z_star‖ := by
          gcongr
    _ = ‖x t - z_star‖ := by ring

private lemma km_orbit_bounds {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {C : Set X} {θ : X} {m : ℕ} {T : Fin m → X → X}
    (hT_para : ∀ i, IsParacontractingOn C (T i)) {φ : X → Finset (Fin m)}
    {lam : ℕ → ℝ} (hlam : ∀ t, lam t ∈ Set.Icc (0 : ℝ) 1)
    {M : ℝ} {z_star : X} (hz : z_star ∈ commonFixedPointsOn C T ∩ Metric.closedBall θ M)
    {x : ℕ → X} (hx_mem : ∀ t, x t ∈ C) (hx0 : ‖x 0 - θ‖ ≤ M)
    (hx_step : ∀ t, x (t + 1) ∈ krasnoselskiiAvgSet (lam t) T φ (x t)) (t : ℕ) :
    ‖x t - z_star‖ ≤ 2 * M ∧ ‖x t - θ‖ ≤ 3 * M := by
  have hanti : Antitone (fun k ↦ ‖x k - z_star‖) :=
    antitone_nat_of_succ_le (km_step_norm_sub_le hT_para hlam hz.1 hx_mem hx_step)
  have hz0 : ‖x 0 - z_star‖ ≤ 2 * M := by
    have hz_ball : ‖z_star - θ‖ ≤ M := by
      simpa only [Metric.mem_closedBall, dist_eq_norm] using hz.2
    calc ‖x 0 - z_star‖ = ‖(x 0 - θ) - (z_star - θ)‖ := by congr 1; abel
      _ ≤ ‖x 0 - θ‖ + ‖z_star - θ‖ := norm_sub_le _ _
      _ ≤ M + M := add_le_add hx0 hz_ball
      _ = 2 * M := by ring
  have hzt : ‖x t - z_star‖ ≤ 2 * M := (hanti (Nat.zero_le t)).trans hz0
  have hxt : ‖x t - θ‖ ≤ 3 * M := by
    have hz_ball : ‖z_star - θ‖ ≤ M := by
      simpa only [Metric.mem_closedBall, dist_eq_norm] using hz.2
    calc ‖x t - θ‖ = ‖(x t - z_star) + (z_star - θ)‖ := by congr 1; abel
      _ ≤ ‖x t - z_star‖ + ‖z_star - θ‖ := norm_add_le _ _
      _ ≤ 2 * M + M := add_le_add hzt hz_ball
      _ = 3 * M := by ring
  exact ⟨hzt, hxt⟩

/-- **Global step-size bound for Krasnoselskii--Mann union iterates (general $\varepsilon > 0$)**:
on a real normed space $X$ with $C \subseteq X$ and $\theta \in X$ having compact intersections
$\overline{B}(\theta, R) \cap C$ for all $R > 0$, let $(T_i)$ be a finite nonempty family of
operators continuous and paracontracting on $C$, and let $\phi$ be a finite-set selector. Under
$M, \varepsilon > 0$, $\kappa \in (0, 1/2)$, and
$\overline{F}(T) \cap \overline{B}(\theta, M) \ne \emptyset$, there exists $Q \ge 1$ such that
every Krasnoselskii--Mann union trajectory $(x_t) \subset C$ with weights in
$(\kappa, 1 - \kappa)$ starting in $\overline{B}(\theta, M)$ remains in $\overline{B}(\theta, 3M)$
and exceeds step norm $\varepsilon$ at most $Q$ times. -/
theorem theorem_6_1_pos {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {C : Set X} {θ : X}
    (hA1 : ∀ R : ℝ, 0 < R → IsCompact (Metric.closedBall θ R ∩ C))
    {m : ℕ} [NeZero m] {T : Fin m → X → X}
    (hT_cont : ∀ i, ContinuousOn (T i) C)
    (hT_para : ∀ i, IsParacontractingOn C (T i))
    (φ : X → Finset (Fin m))
    {κ : ℝ} (hκ : κ ∈ Set.Ioo (0 : ℝ) (1 / 2))
    {M ε : ℝ} (hM : 0 < M) (hε : 0 < ε)
    (hF : (commonFixedPointsOn C T ∩ Metric.closedBall θ M).Nonempty) :
    ∃ Q : ℕ, 1 ≤ Q ∧
      ∀ (lam : ℕ → ℝ) (x : ℕ → X),
        (∀ t, lam t ∈ Set.Ioo κ (1 - κ)) →
        (∀ t, x t ∈ C) →
        ‖x 0 - θ‖ ≤ M →
        (∀ t, x (t + 1) ∈ krasnoselskiiAvgSet (lam t) T φ (x t)) →
        (∀ t, ‖x t - θ‖ ≤ 3 * M) ∧
          Set.encard {t : ℕ | ε < ‖x t - x (t + 1)‖} ≤ (Q : ℕ∞) := by
  obtain ⟨z_star, hz_common, hz_ball⟩ := hF
  obtain ⟨δ, hδ, hdescent⟩ := lemma_3_1 hA1 hT_cont hT_para
    (show 0 < 3 * M by positivity) hε hz_common.1 hz_common.2
  have hdk : 0 < δ * κ := mul_pos hδ hκ.1
  let Q : ℕ := Nat.ceil (2 * M / (δ * κ)) + 1
  have hQ_one : 1 ≤ Q := Nat.succ_le_succ (Nat.zero_le _)
  have hQ_ge : 2 * M / (δ * κ) ≤ (Q : ℝ) := by
    have hceil : 2 * M / (δ * κ) ≤ (Nat.ceil (2 * M / (δ * κ)) : ℝ) := Nat.le_ceil _
    have hle : (Nat.ceil (2 * M / (δ * κ)) : ℝ) ≤ (Q : ℝ) := by exact_mod_cast Nat.le_succ _
    exact hceil.trans hle
  refine ⟨Q, hQ_one, fun lam x hlam hx_mem hx0 hx_step ↦ ?_⟩
  have hlam_Icc : ∀ t, lam t ∈ Set.Icc (0 : ℝ) 1 := fun t ↦
    ⟨(hκ.1.trans (hlam t).1).le, (hlam t).2.le.trans (by linarith [hκ.1])⟩
  have hbounds : ∀ t, ‖x t - z_star‖ ≤ 2 * M ∧ ‖x t - θ‖ ≤ 3 * M :=
    km_orbit_bounds hT_para hlam_Icc ⟨hz_common, hz_ball⟩ hx_mem hx0 hx_step
  refine ⟨fun t ↦ (hbounds t).2, ?_⟩
  classical
  refine encard_setOf_le_of_forall_card_filter_range_le
    (fun t ↦ ε < ‖x t - x (t + 1)‖) fun n ↦ ?_
  let S : Finset ℕ := (Finset.range n).filter (fun t ↦ ε < ‖x t - x (t + 1)‖)
  have hdrop : ∀ t ∈ S, δ * κ ≤ ‖x t - z_star‖ - ‖x (t + 1) - z_star‖ := fun t ht ↦ by
    have hgt : ε < ‖x t - x (t + 1)‖ := (Finset.mem_filter.mp ht).2
    obtain ⟨s, _, hs_eq⟩ := mem_krasnoselskiiAvgSet_iff.mp (hx_step t)
    have hlt_one : lam t < 1 := (hlam t).2.trans (by linarith [hκ.1])
    have hpos_lam : 0 < lam t := hκ.1.trans (hlam t).1
    have hdiff_step : x (t + 1) - x t = lam t • (T s (x t) - x t) := by
      rw [← hs_eq, krasnoselskiiAvg_sub_self]
    have hnorm_step : ‖x t - x (t + 1)‖ = lam t * ‖x t - T s (x t)‖ := by
      rw [norm_sub_rev, hdiff_step, norm_smul, Real.norm_eq_abs, abs_of_nonneg hpos_lam.le,
        norm_sub_rev]
    have hgt_s : ε < dist (x t) (T s (x t)) := by
      rw [dist_eq_norm]
      have hmul_le : lam t * ‖x t - T s (x t)‖ ≤ 1 * ‖x t - T s (x t)‖ :=
        mul_le_mul_of_nonneg_right hlt_one.le (norm_nonneg _)
      linarith [hnorm_step]
    have hx_in : x t ∈ C ∩ Metric.closedBall θ (3 * M) :=
      ⟨hx_mem t, Metric.mem_closedBall.mpr (by rw [dist_eq_norm]; exact (hbounds t).2)⟩
    have hTs_drop := hdescent s (x t) hx_in hgt_s
    simp only [dist_eq_norm, norm_sub_rev z_star] at hTs_drop
    have hcomb : x (t + 1) - z_star =
        (1 - lam t) • (x t - z_star) + lam t • (T s (x t) - z_star) := by
      rw [← hs_eq, krasnoselskiiAvg_apply, smul_sub, smul_sub]
      calc (1 - lam t) • x t + lam t • T s (x t) - z_star
          = (1 - lam t) • x t + lam t • T s (x t) - ((1 - lam t + lam t) • z_star) := by
              rw [sub_add_cancel, one_smul]
        _ = (1 - lam t) • x t - (1 - lam t) • z_star + (lam t • T s (x t) - lam t • z_star) := by
              rw [add_smul]; abel
    have hnext_le : ‖x (t + 1) - z_star‖ ≤
        (1 - lam t) * ‖x t - z_star‖ + lam t * ‖T s (x t) - z_star‖ := by
      calc ‖x (t + 1) - z_star‖
          ≤ ‖(1 - lam t) • (x t - z_star)‖ + ‖lam t • (T s (x t) - z_star)‖ := by
              rw [hcomb]; exact norm_add_le _ _
        _ = (1 - lam t) * ‖x t - z_star‖ + lam t * ‖T s (x t) - z_star‖ := by
              rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hlt_one.le),
                norm_smul, Real.norm_eq_abs, abs_of_nonneg hpos_lam.le]
    have hmul_Ts : lam t * ‖T s (x t) - z_star‖ ≤ lam t * (‖x t - z_star‖ - δ) :=
      mul_le_mul_of_nonneg_left hTs_drop hpos_lam.le
    have hk_le : δ * κ ≤ lam t * δ := by
      rw [mul_comm δ κ]
      exact mul_le_mul_of_nonneg_right (hlam t).1.le hδ.le
    linarith
  have hnonneg : ∀ t ∈ Finset.range n,
      0 ≤ ‖x t - z_star‖ - ‖x (t + 1) - z_star‖ := fun t _ ↦
    sub_nonneg.mpr (km_step_norm_sub_le hT_para hlam_Icc hz_common hx_mem hx_step t)
  have hsum : (S.card : ℝ) * (δ * κ) ≤ 2 * M := by
    calc (S.card : ℝ) * (δ * κ) = ∑ _ ∈ S, (δ * κ) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ t ∈ S, (‖x t - z_star‖ - ‖x (t + 1) - z_star‖) := Finset.sum_le_sum hdrop
      _ ≤ ∑ t ∈ Finset.range n, (‖x t - z_star‖ - ‖x (t + 1) - z_star‖) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun t ht _ ↦
            hnonneg t ht
      _ = ‖x 0 - z_star‖ - ‖x n - z_star‖ := Finset.sum_range_sub' _ n
      _ ≤ 2 * M := by linarith [(hbounds 0).1, norm_nonneg (x n - z_star)]
  have hcard_real : (S.card : ℝ) ≤ (Q : ℝ) :=
    ((le_div_iff₀ hdk).mpr hsum).trans hQ_ge
  exact Nat.cast_le.mp hcard_real

/-- **Global step-size bound for Krasnoselskii--Mann union iterates**: on a real normed space
$X$ with $C \subseteq X$ and $\theta \in X$ having compact intersections
$\overline{B}(\theta, R) \cap C$ for all $R > 0$, let $(T_i)$ be a finite nonempty family of
operators continuous and paracontracting on $C$, and let $\phi$ be a finite-set selector. Under
$M > 0$, $\varepsilon \in (0, 1)$, $\kappa \in (0, 1/2)$, and
$\overline{F}(T) \cap \overline{B}(\theta, M) \ne \emptyset$, there exists $Q \ge 1$ such that
for every weight sequence $(\lambda_t) \subset (\kappa, 1 - \kappa)$ and every trajectory
$(x_t) \subset C$ with $\|x_0 - \theta\| \le M$ and
$x_{t+1} \in (1 - \lambda_t) x_t + \lambda_t T(x_t)$, we have $\|x_t - \theta\| \le 3M$ for all
$t$, $\mathrm{Card}(\{t : \|x_t - x_{t+1}\| > \varepsilon\}) \le Q$, and
$\lim_{t \to \infty} \|x_t - x_{t+1}\| = 0$. -/
theorem theorem_6_1 {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {C : Set X} {θ : X}
    (hA1 : ∀ R : ℝ, 0 < R → IsCompact (Metric.closedBall θ R ∩ C))
    {m : ℕ} [NeZero m] {T : Fin m → X → X}
    (hT_cont : ∀ i, ContinuousOn (T i) C)
    (hT_para : ∀ i, IsParacontractingOn C (T i))
    (φ : X → Finset (Fin m))
    {κ : ℝ} (hκ : κ ∈ Set.Ioo (0 : ℝ) (1 / 2))
    {M ε : ℝ} (hM : 0 < M) (hε : ε ∈ Set.Ioo (0 : ℝ) 1)
    (hF : (commonFixedPointsOn C T ∩ Metric.closedBall θ M).Nonempty) :
    ∃ Q : ℕ, 1 ≤ Q ∧
      ∀ (lam : ℕ → ℝ) (x : ℕ → X),
        (∀ t, lam t ∈ Set.Ioo κ (1 - κ)) →
        (∀ t, x t ∈ C) →
        ‖x 0 - θ‖ ≤ M →
        (∀ t, x (t + 1) ∈ krasnoselskiiAvgSet (lam t) T φ (x t)) →
        (∀ t, ‖x t - θ‖ ≤ 3 * M) ∧
          Set.encard {t : ℕ | ε < ‖x t - x (t + 1)‖} ≤ (Q : ℕ∞) ∧
          Tendsto (fun t ↦ ‖x t - x (t + 1)‖) atTop (𝓝 0) := by
  obtain ⟨Q, hQ1, hmain⟩ := theorem_6_1_pos hA1 hT_cont hT_para φ hκ hM hε.1 hF
  refine ⟨Q, hQ1, fun lam x hlam hx_mem hx0 hx_step ↦ ?_⟩
  obtain ⟨hbound, hencard⟩ := hmain lam x hlam hx_mem hx0 hx_step
  refine ⟨hbound, hencard, ?_⟩
  refine tendsto_zero_of_forall_pos_encard_le (fun _ ↦ norm_nonneg _) fun ε' hε' ↦ ?_
  obtain ⟨Q', _, hmain'⟩ := theorem_6_1_pos hA1 hT_cont hT_para φ hκ hM hε'.1 hF
  exact ⟨Q', (hmain' lam x hlam hx_mem hx0 hx_step).2⟩

/-- **Global convergence of Krasnoselskii--Mann union iterates**: on a real normed space $X$ with
$C \subseteq X$ and $\theta \in X$ having compact intersections $\overline{B}(\theta, R) \cap C$
for all $R > 0$, let $(T_i)$ be a finite nonempty family of operators continuous and paracontracting
on $C$ with $\overline{F}(T) \ne \emptyset$, and let $\phi$ be an upper semicontinuous finite-set
selector on $C$. Then for any weight sequence $(\lambda_t) \subset (\kappa, 1 - \kappa)$ with
$\kappa \in (0, 1/2)$ and any sequence $(x_t)_{t \in \mathbb{N}} \subset C$ satisfying
$x_{t+1} \in (1 - \lambda_t) x_t + \lambda_t T(x_t)$, there exist $x_* \in C$ and $t_0 \ge 1$ such
that $\lim_{t \to \infty} x_t = x_*$, $\phi(x_t) \subseteq \phi(x_*)$ for all $t \ge t_0$, and
whenever $t \ge t_0$, $i \in \phi(x_t)$, and
$x_{t+1} = \lambda_t T_i(x_t) + (1 - \lambda_t) x_t$, we have $T_i(x_*) = x_*$. -/
theorem theorem_6_2 {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {C : Set X} {θ : X}
    (hA1 : ∀ R : ℝ, 0 < R → IsCompact (Metric.closedBall θ R ∩ C))
    {m : ℕ} [NeZero m] {T : Fin m → X → X}
    (hT_cont : ∀ i, ContinuousOn (T i) C)
    (hT_para : ∀ i, IsParacontractingOn C (T i))
    {φ : X → Finset (Fin m)}
    (hA3 : IsSelectorUpperSemicontinuousOn C φ)
    (hF_bar : (commonFixedPointsOn C T).Nonempty)
    {κ : ℝ} (hκ : κ ∈ Set.Ioo (0 : ℝ) (1 / 2))
    {lam : ℕ → ℝ} (hlam : ∀ t, lam t ∈ Set.Ioo κ (1 - κ))
    {x : ℕ → X} (hx_mem : ∀ t, x t ∈ C)
    (hx_step : ∀ t, x (t + 1) ∈ krasnoselskiiAvgSet (lam t) T φ (x t)) :
    ∃ x_star ∈ C, ∃ t₀ : ℕ, 1 ≤ t₀ ∧
      Tendsto x atTop (𝓝 x_star) ∧
      ∀ t ≥ t₀, φ (x t) ⊆ φ x_star ∧
        ∀ i ∈ φ (x t), x (t + 1) = krasnoselskiiAvg (lam t) (T i) (x t) →
          T i x_star = x_star := by
  classical
  obtain ⟨z₀, hz₀⟩ := hF_bar
  let M : ℝ := max 1 (max ‖x 0 - θ‖ ‖z₀ - θ‖)
  have hM : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hx0 : ‖x 0 - θ‖ ≤ M := (le_max_left _ _).trans (le_max_right _ _)
  have hz0_ball : z₀ ∈ Metric.closedBall θ M := Metric.mem_closedBall.mpr (by
    rw [dist_eq_norm]; exact (le_max_right _ _).trans (le_max_right _ _))
  obtain ⟨Q, _, h61⟩ := theorem_6_1 hA1 hT_cont hT_para φ hκ hM
    (ε := 1 / 2) (by norm_num) ⟨z₀, hz₀, hz0_ball⟩
  obtain ⟨hx_bound, _, hx_diff⟩ := h61 lam x hlam hx_mem hx0 hx_step
  have hK : IsCompact (Metric.closedBall θ (3 * M) ∩ C) := hA1 (3 * M) (by positivity)
  have hxK : ∀ t, x t ∈ Metric.closedBall θ (3 * M) ∩ C := fun t ↦
    ⟨Metric.mem_closedBall.mpr (by rw [dist_eq_norm]; exact hx_bound t), hx_mem t⟩
  obtain ⟨x_star, hx_starK, ψ, hψ, hψ_lim⟩ := hK.tendsto_subseq hxK
  have hx_starC : x_star ∈ C := hx_starK.2
  let I₂ : Finset (Fin m) := (φ x_star).filter (fun i ↦ T i x_star ≠ x_star)
  have hI₂_pos : ∀ i ∈ I₂, 0 < ‖x_star - T i x_star‖ := fun i hi ↦
    norm_sub_pos_iff.mpr (Ne.symm (Finset.mem_filter.mp hi).2)
  obtain ⟨δ₀, hδ₀_pos, hδ₀_lt, hI₂_gt⟩ :
      ∃ δ₀ : ℝ, 0 < δ₀ ∧ δ₀ < 1 ∧ ∀ i ∈ I₂, 2 * δ₀ < ‖x_star - T i x_star‖ := by
    by_cases hne : I₂.Nonempty
    · let m₂ : ℝ := I₂.inf' hne (fun i ↦ ‖x_star - T i x_star‖)
      have hm₂_pos : 0 < m₂ := (Finset.lt_inf'_iff hne).mpr hI₂_pos
      refine ⟨min (1 / 2) (m₂ / 3), lt_min (by norm_num) (by positivity),
        (min_le_left _ _).trans_lt (by norm_num), fun i hi ↦ ?_⟩
      have hm₂_le : m₂ ≤ ‖x_star - T i x_star‖ :=
        Finset.inf'_le (fun j ↦ ‖x_star - T j x_star‖) hi
      have hmin : min (1 / 2) (m₂ / 3) ≤ m₂ / 3 := min_le_right _ _
      linarith
    · refine ⟨1 / 2, by norm_num, by norm_num, fun i hi ↦ ?_⟩
      exact (hne ⟨i, hi⟩).elim
  obtain ⟨δ_sel, hδ_sel_pos, hδ_sel⟩ := hA3 x_star hx_starC
  have hcont_I₂ : ∀ i ∈ I₂, ∃ δ > 0,
      ∀ y ∈ Metric.closedBall x_star δ ∩ C, δ₀ < ‖y - T i y‖ := fun i hi ↦ by
    have hcont_norm : ContinuousWithinAt (fun y ↦ ‖y - T i y‖) C x_star :=
      (continuousWithinAt_id.sub ((hT_cont i).continuousWithinAt hx_starC)).norm
    have hlt_ev : ∀ᶠ y in 𝓝[C] x_star, δ₀ < ‖y - T i y‖ :=
      hcont_norm.eventually (lt_mem_nhds (by linarith [hI₂_gt i hi]))
    obtain ⟨r, hr_pos, hr⟩ := Metric.mem_nhdsWithin_iff.mp hlt_ev
    refine ⟨r / 2, half_pos hr_pos, fun y hy ↦ hr ⟨?_, hy.2⟩⟩
    exact Metric.mem_ball.mpr ((Metric.mem_closedBall.mp hy.1).trans_lt (half_lt_self hr_pos))
  choose δ_map hδ_map_pos hδ_map using hcont_I₂
  obtain ⟨δ₁, hδ₁_pos, hδ₁_lt, hδ₁_sel, hδ₁_map⟩ :
      ∃ δ₁ : ℝ, 0 < δ₁ ∧ δ₁ < δ₀ ∧ δ₁ ≤ δ_sel ∧
        ∀ (i : Fin m) (hi : i ∈ I₂), δ₁ ≤ δ_map i hi := by
    by_cases hne : I₂.Nonempty
    · let d₂ : ℝ := I₂.attach.inf' (Finset.attach_nonempty_iff.mpr hne)
        (fun j ↦ δ_map j.1 j.2)
      have hd₂_pos : 0 < d₂ :=
        (Finset.lt_inf'_iff _).mpr fun j _ ↦ hδ_map_pos j.1 j.2
      refine ⟨min (min (δ₀ / 2) δ_sel) d₂, lt_min (lt_min (half_pos hδ₀_pos) hδ_sel_pos) hd₂_pos,
        ((min_le_left _ _).trans (min_le_left _ _)).trans_lt (half_lt_self hδ₀_pos),
        (min_le_left _ _).trans (min_le_right _ _), fun i hi ↦ ?_⟩
      exact (min_le_right _ _).trans
        (Finset.inf'_le (fun j ↦ δ_map j.1 j.2) (Finset.mem_attach _ ⟨i, hi⟩))
    · refine ⟨min (δ₀ / 2) δ_sel, lt_min (half_pos hδ₀_pos) hδ_sel_pos,
        (min_le_left _ _).trans_lt (half_lt_self hδ₀_pos), min_le_right _ _, fun i hi ↦ ?_⟩
      exact (hne ⟨i, hi⟩).elim
  have hhalf_k : 0 < κ * δ₀ / 2 := by positivity [hκ.1, hδ₀_pos]
  obtain ⟨q₁, hq₁⟩ := eventually_atTop.mp (hx_diff.eventually (Metric.ball_mem_nhds 0 hhalf_k))
  have hstep_lemma : ∀ {ε : ℝ}, ε ∈ Set.Ioo (0 : ℝ) δ₁ → ∀ t ≥ q₁, ‖x t - x_star‖ ≤ ε →
      φ (x t) ⊆ φ x_star ∧
      (∀ i ∈ φ (x t), x (t + 1) = krasnoselskiiAvg (lam t) (T i) (x t) → T i x_star = x_star) ∧
      ‖x (t + 1) - x_star‖ ≤ ε := by
    intro ε hε t htq hxt_le
    have hx_ball_sel : x t ∈ Metric.closedBall x_star δ_sel ∩ C :=
      ⟨Metric.mem_closedBall.mpr
        (by rw [dist_eq_norm]; exact hxt_le.trans (hε.2.le.trans hδ₁_sel)), hx_mem t⟩
    have hφ_sub : φ (x t) ⊆ φ x_star := hδ_sel (x t) hx_ball_sel
    have hdiff_t : ‖x t - x (t + 1)‖ ≤ κ * δ₀ / 2 := by
      have hb := hq₁ t htq
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)] at hb
      exact hb.le
    have hactive : ∀ i ∈ φ (x t),
        x (t + 1) = krasnoselskiiAvg (lam t) (T i) (x t) → T i x_star = x_star := by
      intro i hi heq
      by_contra hne_fix
      have hi_star : i ∈ φ x_star := hφ_sub hi
      have hi₂ : i ∈ I₂ := Finset.mem_filter.mpr ⟨hi_star, hne_fix⟩
      have hx_ball_i : x t ∈ Metric.closedBall x_star (δ_map i hi₂) ∩ C :=
        ⟨Metric.mem_closedBall.mpr
          (by rw [dist_eq_norm]; exact hxt_le.trans (hε.2.le.trans (hδ₁_map i hi₂))), hx_mem t⟩
      have hgt_δ₀ := hδ_map i hi₂ (x t) hx_ball_i
      have hpos_lam : 0 < lam t := hκ.1.trans (hlam t).1
      have hstep_norm : ‖x t - x (t + 1)‖ = lam t * ‖x t - T i (x t)‖ := by
        rw [norm_sub_rev (x t), heq, krasnoselskiiAvg_sub_self, norm_smul, Real.norm_eq_abs,
          abs_of_nonneg hpos_lam.le, norm_sub_rev]
      have hmul_le : κ * ‖x t - T i (x t)‖ ≤ κ * (δ₀ / 2) := by
        have hk_mul : κ * ‖x t - T i (x t)‖ ≤ lam t * ‖x t - T i (x t)‖ :=
          mul_le_mul_of_nonneg_right (hlam t).1.le (norm_nonneg _)
        linarith [hstep_norm]
      have hle_half : ‖x t - T i (x t)‖ ≤ δ₀ / 2 := (mul_le_mul_iff_right₀ hκ.1).mp hmul_le
      linarith
    obtain ⟨s, hs_mem, hs_eq⟩ := mem_krasnoselskiiAvgSet_iff.mp (hx_step t)
    have hs_fix : T s x_star = x_star := hactive s hs_mem hs_eq.symm
    have hlt_one : lam t < 1 := (hlam t).2.trans (by linarith [hκ.1])
    have hpos_lam : 0 < lam t := hκ.1.trans (hlam t).1
    have hTs_le : ‖T s (x t) - x_star‖ ≤ ‖x t - x_star‖ := by
      simpa only [dist_eq_norm, norm_sub_rev x_star] using
        (hT_para s).dist_le ⟨hx_starC, hs_fix⟩ (hx_mem t)
    have hcomb : x (t + 1) - x_star =
        (1 - lam t) • (x t - x_star) + lam t • (T s (x t) - x_star) := by
      rw [← hs_eq, krasnoselskiiAvg_apply, smul_sub, smul_sub]
      calc (1 - lam t) • x t + lam t • T s (x t) - x_star
          = (1 - lam t) • x t + lam t • T s (x t) - ((1 - lam t + lam t) • x_star) := by
              rw [sub_add_cancel, one_smul]
        _ = (1 - lam t) • x t - (1 - lam t) • x_star +
              (lam t • T s (x t) - lam t • x_star) := by
              rw [add_smul]; abel
    have hnext_le : ‖x (t + 1) - x_star‖ ≤ ε := by
      calc ‖x (t + 1) - x_star‖
          ≤ ‖(1 - lam t) • (x t - x_star)‖ + ‖lam t • (T s (x t) - x_star)‖ := by
              rw [hcomb]; exact norm_add_le _ _
        _ = (1 - lam t) * ‖x t - x_star‖ + lam t * ‖T s (x t) - x_star‖ := by
              rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hlt_one.le),
                norm_smul, Real.norm_eq_abs, abs_of_nonneg hpos_lam.le]
        _ ≤ (1 - lam t) * ‖x t - x_star‖ + lam t * ‖x t - x_star‖ := by gcongr
        _ = ‖x t - x_star‖ := by ring
        _ ≤ ε := hxt_le
    exact ⟨hφ_sub, hactive, hnext_le⟩
  have hind : ∀ {ε : ℝ}, ε ∈ Set.Ioo (0 : ℝ) δ₁ → ∀ t₀ ≥ q₁, ‖x t₀ - x_star‖ ≤ ε →
      ∀ t ≥ t₀, ‖x t - x_star‖ ≤ ε := by
    intro ε hε t₀ ht₀ hx_init t ht
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le ht
    induction k with
    | zero => simpa using hx_init
    | succ k ih =>
      rw [← add_assoc]
      exact (hstep_lemma hε (t₀ + k) (by omega) (ih (by omega))).2.2
  have htend : Tendsto x atTop (𝓝 x_star) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    let ε' : ℝ := min (ε / 2) (δ₁ / 2)
    have hε'_pos : 0 < ε' := lt_min (half_pos hε) (half_pos hδ₁_pos)
    have hε'_lt_δ₁ : ε' < δ₁ := (min_le_right _ _).trans_lt (half_lt_self hδ₁_pos)
    have hε'_lt : ε' < ε := (min_le_left _ _).trans_lt (half_lt_self hε)
    obtain ⟨K, hK_lim⟩ := Metric.tendsto_atTop.mp hψ_lim ε' hε'_pos
    let k := max K q₁
    have hψ_ge : ψ k ≥ q₁ := (le_max_right K q₁).trans (hψ.id_le k)
    have hinit : ‖x (ψ k) - x_star‖ ≤ ε' := by
      simpa only [dist_eq_norm, Function.comp_def] using (hK_lim k (le_max_left K q₁)).le
    refine ⟨ψ k, fun t ht ↦ ?_⟩
    rw [dist_eq_norm]
    exact (hind ⟨hε'_pos, hε'_lt_δ₁⟩ (ψ k) hψ_ge hinit t ht).trans_lt hε'_lt
  have hhalf_mem : (δ₁ / 2) ∈ Set.Ioo (0 : ℝ) δ₁ := ⟨half_pos hδ₁_pos, half_lt_self hδ₁_pos⟩
  obtain ⟨K₀, hK₀⟩ := Metric.tendsto_atTop.mp htend (δ₁ / 2) (half_pos hδ₁_pos)
  let t₀ : ℕ := max (max K₀ q₁) 1
  have ht₀_ge_one : 1 ≤ t₀ := le_max_right _ _
  refine ⟨x_star, hx_starC, t₀, ht₀_ge_one, htend, fun t ht ↦ ?_⟩
  have ht_ge_q₁ : t ≥ q₁ := ((le_max_right K₀ q₁).trans (le_max_left _ _)).trans ht
  have ht_ge_K₀ : t ≥ K₀ := ((le_max_left K₀ q₁).trans (le_max_left _ _)).trans ht
  have hinit_t : ‖x t - x_star‖ ≤ δ₁ / 2 := by
    simpa only [dist_eq_norm] using (hK₀ t ht_ge_K₀).le
  have hstep := hstep_lemma hhalf_mem t ht_ge_q₁ hinit_t
  exact ⟨hstep.1, hstep.2.1⟩

/-- **Weak fixed-point convergence for Krasnoselskii--Mann union iterates**: under the
hypotheses of `theorem_6_2`, the limit $x_*$ belongs to the weak fixed-point set
$F(T) = \{z \in C \mid z \in T(z)\}$. -/
theorem mem_unionFixedPointsOn_of_theorem_6_2 {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] {C : Set X} {θ : X}
    (hA1 : ∀ R : ℝ, 0 < R → IsCompact (Metric.closedBall θ R ∩ C))
    {m : ℕ} [NeZero m] {T : Fin m → X → X}
    (hT_cont : ∀ i, ContinuousOn (T i) C)
    (hT_para : ∀ i, IsParacontractingOn C (T i))
    {φ : X → Finset (Fin m)}
    (hA3 : IsSelectorUpperSemicontinuousOn C φ)
    (hF_bar : (commonFixedPointsOn C T).Nonempty)
    {κ : ℝ} (hκ : κ ∈ Set.Ioo (0 : ℝ) (1 / 2))
    {lam : ℕ → ℝ} (hlam : ∀ t, lam t ∈ Set.Ioo κ (1 - κ))
    {x : ℕ → X} (hx_mem : ∀ t, x t ∈ C)
    (hx_step : ∀ t, x (t + 1) ∈ krasnoselskiiAvgSet (lam t) T φ (x t)) :
    ∃ x_star ∈ unionFixedPointsOn C T φ, Tendsto x atTop (𝓝 x_star) := by
  obtain ⟨x_star, hx_starC, t₀, _, htend, hstab⟩ :=
    theorem_6_2 hA1 hT_cont hT_para hA3 hF_bar hκ hlam hx_mem hx_step
  obtain ⟨hsub, hact⟩ := hstab t₀ le_rfl
  obtain ⟨i, hi, heq⟩ := mem_krasnoselskiiAvgSet_iff.mp (hx_step t₀)
  exact ⟨x_star, ⟨hx_starC, i, hsub hi, hact i hi heq.symm⟩, htend⟩

end Papers.arxiv_2304_09537
