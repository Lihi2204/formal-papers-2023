module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vasil Zhelinski, Boyan Zlatanov, "On the UC
   and UC* properties and the existence of best proximity points in metric spaces",
   arXiv:2303.05850 (v2), https://arxiv.org/abs/2303.05850. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.FixedPoint.UniformConvex
public import Papers.arxiv_2303_05850.Defs

import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Algebra.Order.LiminfLimsup

/-!
# Geometric Characterizations of $UC$, $BUC$, Uniform Convexity, and Directional Convexity

This module formalizes Sections 4–6 of Zhelinski and Zlatanov (`arXiv:2303.05850v2`), relating
uniformly convex sets and $\phi$-uniformly convex sets to the $UC$ and $BUC$ properties, and
deducing global uniform convexity and directional midpoint-ray convexity of the ambient real
normed space from the $UC$ property of its closed unit ball.

## Main declarations

- `IsUniformlyConvexSet`, `isUniformlyConvexSet_def`, `isUniformlyConvexSet_iff`,
  `isUniformlyConvexSet_closedBall_zero_one`: uniformly convex subsets of a real seminormed space
  (Definition 36) and the closed unit ball in a `UniformConvexSpace`.
- `IsUniformlyConvexSet.hasUC`, `IsUniformlyConvexSet.hasBUC`: every uniformly convex set $A$
  forms a $UC$ (hence $BUC$) pair $(A, B)$ with any nonempty subset $B$ (Theorem 37).
- `IsUniformlyConvexSetAbout.hasBUC`: every
  set $A$ uniformly convex about a positive-property gauge $\phi$ forms a $BUC$ pair $(A, B)$
  with any nonempty subset $B$ (Theorem 42).
- `tendsto_norm_of_tendsto_norm_add`: norm-convergence lemma for bounded sequences whose sum
  converges in norm to $a + b$ (Lemma 4).
- `tendsto_norm_sub_zero_of_hasUC_closedBall`: sequential midpoint criterion when
  $(\overline{B}_1(0), \{w : \|w\| \ge 2\})$ satisfies $UC$ (Lemma 5).
- `uniformConvexSpace_of_hasUC_closedBall`, `uniformConvexSpace_of_forall_convex_hasUC`:
  $UC$ of $(\overline{B}_1(0), \{w : \|w\| \ge 2\})$ — or of all nonempty pairs $(A, B)$ with $A$
  convex — implies `UniformConvexSpace E` (Theorem 44 and Corollary 45).
- `tendsto_norm_sub_zero_of_hasUC_closedBall_dir`: directional midpoint-ray sequence lemma
  when $(\overline{B}_1(0), B)$ satisfies $UC$ and $p \in B$ attains
  $\mathrm{dist}(B, \overline{B}_1(0))$ (Lemma 46).
- `exists_midpoint_lt_of_hasUC_closedBall_dir`: uniform contraction of chords in
  $\overline{B}_1(0)$ whose midpoints lie on the ray span of $p / \|p\|$ (repaired form of
  Theorem 48).

## Source correspondence

- `Annual_FMI_Zhelinski-Zlatanov-revised.tex` (`arXiv:2303.05850v2`):
  - `\label{Definition:36}` (L669–671): `IsUniformlyConvexSet`
  - `\label{Theorem:37}` (L678–680): `IsUniformlyConvexSet.hasUC`
  - `\label{Theorem:42}` (L796–798): `IsUniformlyConvexSetAbout.hasBUC`
  - `\label{lem:4}` (L867–870): `tendsto_norm_of_tendsto_norm_add`
  - `\label{lem:5}` (L880–883): `tendsto_norm_sub_zero_of_hasUC_closedBall`
  - `\label{Theorem:44}` (L916–918): `uniformConvexSpace_of_hasUC_closedBall`
  - `\label{Corollary:45}` (L925–927): `uniformConvexSpace_of_forall_convex_hasUC`
  - `\label{Lemma:46}` (L934–937): `tendsto_norm_sub_zero_of_hasUC_closedBall_dir`
  - `\label{Theorem:48}` (L977–979): `exists_midpoint_lt_of_hasUC_closedBall_dir`

## Source discrepancies

- In `\label{Theorem:48}` (`Annual_FMI_Zhelinski-Zlatanov-revised.tex:977-985`, unchanged in v2),
  the proof negates `\label{Definition:17}` (`x - y = \lambda z`, chords parallel to $z$) using
  `x(\delta) + z(\delta) = \lambda(\delta) p` (chords whose midpoint lies on $\mathbb{R} p$). On
  $(\mathbb{R}^2, \|\cdot\|)$ with unit ball
  $\{(u, v) : |v| \le 1 \text{ and } |u| + \frac{1}{2}v^2 \le 1\}$, $B = \{(2, 0)\}$, and
  $p = (2, 0)$, all hypotheses of Theorem 48 hold, yet $x = (1/2, 1)$ and $y = (-1/2, 1)$ have
  $\|x\| = \|y\| = 1$, $x - y = p / \|p\|$, and $\|(x + y)/2\| = \|(0, 1)\| = 1$, so
  $\delta_{\|\cdot\|}(p / \|p\|, 1) = 0$. `exists_midpoint_lt_of_hasUC_closedBall_dir` captures
  the exact midpoint-collinear result proved by its argument, while `Errata.lean` gives the
  literal counterexample.
-/

@[expose] public section

namespace Papers.arxiv_2303_05850

open Filter Metric Set
open scoped Topology

section UniformlyConvexSets

/-- A subset $A$ of a real seminormed space is a *uniformly convex set* if for every
$\varepsilon > 0$ there exists $\eta > 0$ such that for all $x, y \in A$ with
$\|x - y\| \ge \varepsilon$, the open ball $B\left(\frac{x + y}{2}, \eta\right)$ is contained in
$A$. -/
def IsUniformlyConvexSet {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    (A : Set E) : Prop :=
  ∀ ε > 0, ∃ η > 0, ∀ x ∈ A, ∀ y ∈ A, ε ≤ ‖x - y‖ → ball ((2 : ℝ)⁻¹ • (x + y)) η ⊆ A

/-- Unfolding identity for `IsUniformlyConvexSet`. -/
theorem isUniformlyConvexSet_def {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    (A : Set E) :
    IsUniformlyConvexSet A =
      (∀ ε > 0, ∃ η > 0, ∀ x ∈ A, ∀ y ∈ A, ε ≤ ‖x - y‖ → ball ((2 : ℝ)⁻¹ • (x + y)) η ⊆ A) :=
  rfl

/-- Characterization of `IsUniformlyConvexSet`. -/
@[simp, grind =]
theorem isUniformlyConvexSet_iff {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    {A : Set E} :
    IsUniformlyConvexSet A ↔
      ∀ ε > 0, ∃ η > 0, ∀ x ∈ A, ∀ y ∈ A, ε ≤ ‖x - y‖ → ball ((2 : ℝ)⁻¹ • (x + y)) η ⊆ A :=
  Iff.rfl

/-- In a uniformly convex real normed space, the closed unit ball is a uniformly convex set. -/
theorem isUniformlyConvexSet_closedBall_zero_one (E : Type*) [NormedAddCommGroup E]
    [NormedSpace ℝ E] [UniformConvexSpace E] :
    IsUniformlyConvexSet (closedBall (0 : E) 1) := by
  intro ε hε
  by_cases hε2 : ε ≤ 2
  · obtain ⟨δ, hδ, hmid⟩ := uniformConvexSpace_iff_exists_midpoint_lt.mp ‹_› ε ⟨hε, hε2⟩
    refine ⟨δ, hδ, fun x hx y hy hxy z hz ↦ ?_⟩
    rw [mem_closedBall_zero_iff] at hx hy ⊢
    rw [Metric.mem_ball, dist_eq_norm] at hz
    have hm := hmid hx hy hxy
    calc ‖z‖ = ‖(z - (2 : ℝ)⁻¹ • (x + y)) + (2 : ℝ)⁻¹ • (x + y)‖ := by rw [sub_add_cancel]
      _ ≤ ‖z - (2 : ℝ)⁻¹ • (x + y)‖ + ‖(2 : ℝ)⁻¹ • (x + y)‖ := norm_add_le _ _
      _ ≤ 1 := by linarith
  · refine ⟨1, zero_lt_one, fun x hx y hy hxy ↦ ?_⟩
    rw [mem_closedBall_zero_iff] at hx hy
    exfalso
    exact hε2 (hxy.trans ((norm_sub_le x y).trans (by linarith)))

private lemma add_setDist_le_norm_sub_of_ball_subset {E : Type*} [SeminormedAddCommGroup E]
    [NormedSpace ℝ E] {A B : Set E} (hd : 0 < setDist A B) {m y : E} (hy : y ∈ B)
    {δ : ℝ} (hδ : 0 < δ) (hball : ball m δ ⊆ A) :
    δ + setDist A B ≤ ‖m - y‖ := by
  have hy_not_mem : y ∉ ball m δ := fun hym ↦
    hd.not_ge ((setDist_le_dist (hball hym) hy).trans_eq (dist_self y))
  have hδ_le : δ ≤ ‖y - m‖ := by
    simpa [Metric.mem_ball, dist_eq_norm] using hy_not_mem
  have hym_pos : 0 < ‖y - m‖ := hδ.trans_le hδ_le
  have hbound : ∀ r ∈ Ioo 0 δ, r + setDist A B ≤ ‖m - y‖ := by
    intro r hr
    set w : E := m + (r / ‖y - m‖) • (y - m)
    have hw_ball : w ∈ ball m δ := by
      rw [Metric.mem_ball, dist_eq_norm]
      have hwm : w - m = (r / ‖y - m‖) • (y - m) := add_sub_cancel_left m _
      rw [hwm, norm_smul_of_nonneg (div_nonneg hr.1.le hym_pos.le), div_mul_cancel₀ _ hym_pos.ne']
      exact hr.2
    have hwy : dist w y = ‖m - y‖ - r := by
      rw [dist_eq_norm]
      have heq : w - y = (1 - r / ‖y - m‖) • (m - y) := by
        dsimp [w]
        rw [sub_smul, one_smul, ← neg_sub y m, smul_neg]
        abel
      have h1r : 0 ≤ 1 - r / ‖y - m‖ :=
        sub_nonneg.mpr ((div_le_one hym_pos).mpr (hr.2.le.trans hδ_le))
      rw [heq, norm_smul_of_nonneg h1r, sub_mul, one_mul, norm_sub_rev,
        div_mul_cancel₀ _ hym_pos.ne']
    have hle : setDist A B ≤ ‖m - y‖ - r := (setDist_le_dist (hball hw_ball) hy).trans_eq hwy
    linarith
  by_contra! hlt
  set r : ℝ := max (δ / 2) ((‖m - y‖ - setDist A B + δ) / 2)
  have hr : r ∈ Ioo 0 δ :=
    ⟨lt_of_lt_of_le (half_pos hδ) (le_max_left _ _), max_lt (half_lt_self hδ) (by linarith)⟩
  have h1 := hbound r hr
  have h2 : (‖m - y‖ - setDist A B + δ) / 2 ≤ r := le_max_right _ _
  linarith

private lemma norm_midpoint_sub_le_avg {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    (x z y : E) :
    ‖(2 : ℝ)⁻¹ • (x + z) - y‖ ≤ (‖x - y‖ + ‖z - y‖) / 2 := by
  have heq : (2 : ℝ)⁻¹ • (x + z) - y = (2 : ℝ)⁻¹ • ((x - y) + (z - y)) := by
    calc (2 : ℝ)⁻¹ • (x + z) - y
        = (2 : ℝ)⁻¹ • (x + z) - ((2 : ℝ)⁻¹ + (2 : ℝ)⁻¹) • y := by norm_num
      _ = ((2 : ℝ)⁻¹ • x - (2 : ℝ)⁻¹ • y) + ((2 : ℝ)⁻¹ • z - (2 : ℝ)⁻¹ • y) := by
          rw [add_smul, smul_add]; abel
      _ = (2 : ℝ)⁻¹ • ((x - y) + (z - y)) := by rw [← smul_sub, ← smul_sub, ← smul_add]
  rw [heq, norm_smul_of_nonneg (by positivity), inv_mul_eq_div]
  exact div_le_div_of_nonneg_right (norm_add_le _ _) zero_le_two

/-- **Theorem 37**: if $A$ is a uniformly convex subset of a real normed space $E$ and $A, B$ are
nonempty, then the ordered pair $(A, B)$ satisfies property $UC$. -/
theorem IsUniformlyConvexSet.hasUC {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {A B : Set E} (hA : A.Nonempty) (hB : B.Nonempty) (huc : IsUniformlyConvexSet A) :
    HasUC A B := by
  rcases (setDist_nonneg A B).eq_or_lt with hd0 | hd_pos
  · exact hasUC_of_setDist_eq_zero hA hB hd0.symm
  · refine ⟨hA, hB, fun x z y hx hz hy hxy hzy ↦ ?_⟩
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨η, hη, hball⟩ := huc ε hε
    have havg : Tendsto (fun n ↦ (‖x n - y n‖ + ‖z n - y n‖) / 2) atTop (𝓝 (setDist A B)) := by
      have hxy' : Tendsto (fun n ↦ ‖x n - y n‖) atTop (𝓝 (setDist A B)) := by
        simpa only [dist_eq_norm] using hxy
      have hzy' : Tendsto (fun n ↦ ‖z n - y n‖) atTop (𝓝 (setDist A B)) := by
        simpa only [dist_eq_norm] using hzy
      simpa using (hxy'.add hzy').div_const 2
    obtain ⟨N, hN⟩ :=
      eventually_atTop.mp (havg.eventually (eventually_lt_nhds (lt_add_of_pos_left _ hη)))
    refine ⟨N, fun n hn ↦ ?_⟩
    rw [Real.dist_eq, sub_zero, abs_of_nonneg dist_nonneg, dist_eq_norm]
    by_contra! hge
    have hlow := add_setDist_le_norm_sub_of_ball_subset hd_pos (hy n) hη
      (hball (x n) (hx n) (z n) (hz n) hge)
    have hup := norm_midpoint_sub_le_avg (x n) (z n) (y n)
    have hlt := hN n hn
    linarith

/-- Corollary of Theorem 37: every uniformly convex subset $A$ forms a $BUC$ pair $(A, B)$ with
any nonempty subset $B$. -/
theorem IsUniformlyConvexSet.hasBUC {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {A B : Set E} (hA : A.Nonempty) (hB : B.Nonempty) (huc : IsUniformlyConvexSet A) :
    HasBUC A B :=
  (huc.hasUC hA hB).hasBUC

/-- **Theorem 42**: if $A$ is uniformly convex about a gauge $\phi$ with the positive property about
$A$, then for any nonempty $B$, the ordered pair $(A, B)$ satisfies property $BUC$. -/
theorem IsUniformlyConvexSetAbout.hasBUC {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {A B : Set E} {φ : E → ℝ → ℝ} (hA : A.Nonempty) (hB : B.Nonempty)
    (huc : IsUniformlyConvexSetAbout A φ) :
    HasBUC A B := by
  rcases (setDist_nonneg A B).eq_or_lt with hd0 | hd_pos
  · exact (hasUC_of_setDist_eq_zero hA hB hd0.symm).hasBUC
  · refine ⟨hA, hB, fun x z y hx hz hy hbx hbz hxy hzy ↦ ?_⟩
    rw [Metric.tendsto_atTop]
    intro ε₀ hε₀
    let m : ℕ → E := fun n ↦ (2 : ℝ)⁻¹ • (x n + z n)
    have hm_mem : ∀ n, m n ∈ A := by
      intro n
      by_cases hxz : x n = z n
      · have hmeq : m n = x n := by
          dsimp [m]
          rw [hxz, ← two_smul ℝ (z n), smul_smul]
          norm_num
        rw [hmeq]
        exact hx n
      · have hpos : 0 < ‖x n - z n‖ := norm_sub_pos_iff.mpr hxz
        have hpair := huc.2 ‖x n - z n‖ hpos (x n) (hx n) (z n) (hz n) le_rfl
        exact hpair.2 (Metric.mem_ball_self hpair.1)
    have hA'_sub : range m ⊆ A := by
      rintro _ ⟨n, rfl⟩
      exact hm_mem n
    have hA'_bdd : Bornology.IsBounded (range m) := by
      rw [isBounded_iff_forall_norm_le] at hbx hbz ⊢
      obtain ⟨Cx, hCx⟩ := hbx
      obtain ⟨Cz, hCz⟩ := hbz
      refine ⟨(2 : ℝ)⁻¹ * (Cx + Cz), ?_⟩
      rintro _ ⟨n, rfl⟩
      dsimp [m]
      rw [norm_smul_of_nonneg (by positivity)]
      have hx1 : ‖x n‖ ≤ Cx := hCx (x n) (mem_range_self n)
      have hz1 : ‖z n‖ ≤ Cz := hCz (z n) (mem_range_self n)
      calc (2 : ℝ)⁻¹ * ‖x n + z n‖ ≤ (2 : ℝ)⁻¹ * (‖x n‖ + ‖z n‖) := by gcongr; exact norm_add_le _ _
        _ ≤ (2 : ℝ)⁻¹ * (Cx + Cz) := by gcongr
    obtain ⟨δ, hδ, hδ_le⟩ := huc.1.2 (range m) hA'_sub hA'_bdd ε₀ hε₀
    have havg : Tendsto (fun n ↦ (‖x n - y n‖ + ‖z n - y n‖) / 2) atTop (𝓝 (setDist A B)) := by
      have hxy' : Tendsto (fun n ↦ ‖x n - y n‖) atTop (𝓝 (setDist A B)) := by
        simpa only [dist_eq_norm] using hxy
      have hzy' : Tendsto (fun n ↦ ‖z n - y n‖) atTop (𝓝 (setDist A B)) := by
        simpa only [dist_eq_norm] using hzy
      simpa using (hxy'.add hzy').div_const 2
    obtain ⟨N, hN⟩ :=
      eventually_atTop.mp (havg.eventually (eventually_lt_nhds (lt_add_of_pos_left _ hδ)))
    refine ⟨N, fun n hn ↦ ?_⟩
    rw [Real.dist_eq, sub_zero, abs_of_nonneg dist_nonneg, dist_eq_norm]
    by_contra! hge
    have hδ_gauge : δ ≤ φ (m n) ε₀ := hδ_le (m n) (mem_range_self n) ε₀ le_rfl
    have hball_δ : ball (m n) δ ⊆ A :=
      (Metric.ball_subset_ball hδ_gauge).trans (huc.2 ε₀ hε₀ (x n) (hx n) (z n) (hz n) hge).2
    have hlow := add_setDist_le_norm_sub_of_ball_subset hd_pos (hy n) hδ hball_δ
    change δ + setDist A B ≤ ‖(2 : ℝ)⁻¹ • (x n + z n) - y n‖ at hlow
    have hup := norm_midpoint_sub_le_avg (x n) (z n) (y n)
    have hlt := hN n hn
    linarith

end UniformlyConvexSets

section UniformConvexityFromUC

/-- **Lemma 4**: if $\|x_n\| \le a$, $\|y_n\| \le b$, and $\|x_n + y_n\| \to a + b$ with
$a, b \ge 0$, then $\|x_n\| \to a$ and $\|y_n\| \to b$. -/
theorem tendsto_norm_of_tendsto_norm_add {E : Type*} [SeminormedAddCommGroup E]
    {x y : ℕ → E} {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hx : ∀ n, ‖x n‖ ≤ a) (hy : ∀ n, ‖y n‖ ≤ b)
    (hlim : Tendsto (fun n ↦ ‖x n + y n‖) atTop (𝓝 (a + b))) :
    Tendsto (fun n ↦ ‖x n‖) atTop (𝓝 a) ∧ Tendsto (fun n ↦ ‖y n‖) atTop (𝓝 b) := by
  constructor
  · have hlow : Tendsto (fun n ↦ max 0 (‖x n + y n‖ - b)) atTop (𝓝 a) := by
      convert (tendsto_const_nhds (x := (0 : ℝ))).max (hlim.sub_const b) using 2
      rw [add_sub_cancel_right, max_eq_right ha]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le (f := fun n ↦ ‖x n‖)
      hlow tendsto_const_nhds (fun n ↦ max_le (norm_nonneg _) ?_) hx
    linarith [norm_add_le (x n) (y n), hy n]
  · have hlow : Tendsto (fun n ↦ max 0 (‖x n + y n‖ - a)) atTop (𝓝 b) := by
      convert (tendsto_const_nhds (x := (0 : ℝ))).max (hlim.sub_const a) using 2
      rw [add_sub_cancel_left, max_eq_right hb]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le (f := fun n ↦ ‖y n‖)
      hlow tendsto_const_nhds (fun n ↦ max_le (norm_nonneg _) ?_) hy
    linarith [norm_add_le (x n) (y n), hx n]

private lemma setDist_closedBall_zero_one_two_le {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (hB : {w : E | 2 ≤ ‖w‖}.Nonempty) :
    setDist (closedBall (0 : E) 1) {w : E | 2 ≤ ‖w‖} = 1 := by
  apply le_antisymm
  · obtain ⟨b₀, hb₀⟩ := hB
    change 2 ≤ ‖b₀‖ at hb₀
    have hb₀_pos : 0 < ‖b₀‖ := by linarith
    set a₀ : E := ‖b₀‖⁻¹ • b₀
    set b₁ : E := (2 / ‖b₀‖) • b₀
    have ha₀ : a₀ ∈ closedBall (0 : E) 1 := by
      rw [mem_closedBall_zero_iff, norm_smul_of_nonneg (inv_nonneg.mpr hb₀_pos.le),
        inv_mul_cancel₀ hb₀_pos.ne']
    have hb₁ : b₁ ∈ {w : E | 2 ≤ ‖w‖} := by
      change 2 ≤ ‖b₁‖
      rw [norm_smul_of_nonneg (by positivity), div_mul_cancel₀ _ hb₀_pos.ne']
    have hdist : dist a₀ b₁ = 1 := by
      rw [dist_comm, dist_eq_norm]
      have heq : b₁ - a₀ = ‖b₀‖⁻¹ • b₀ := by
        dsimp [b₁, a₀]
        rw [← sub_smul]
        congr 1
        ring
      rw [heq, norm_smul_of_nonneg (inv_nonneg.mpr hb₀_pos.le), inv_mul_cancel₀ hb₀_pos.ne']
    exact (setDist_le_dist ha₀ hb₁).trans_eq hdist
  · rw [le_setDist_iff (nonempty_closedBall.mpr zero_le_one) hB]
    intro a ha b hb
    rw [mem_closedBall_zero_iff] at ha
    change 2 ≤ ‖b‖ at hb
    rw [dist_eq_norm]
    have htri : ‖b‖ ≤ ‖b - a‖ + ‖a‖ := by simpa using norm_add_le (b - a) a
    rw [norm_sub_rev]
    linarith

/-- **Lemma 5**: if $(\overline{B}_1(0), \{w \in E : \|w\| \ge 2\})$ satisfies property $UC$ and
sequences $\{x_n\}, \{z_n\} \subset \overline{B}_1(0)$ satisfy
$\lim_{n \to \infty} \left\|\frac{x_n + z_n}{2}\right\| = 1$, then
$\lim_{n \to \infty} \|x_n - z_n\| = 0$. -/
theorem tendsto_norm_sub_zero_of_hasUC_closedBall {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {x z : ℕ → E}
    (hx : ∀ n, x n ∈ closedBall (0 : E) 1) (hz : ∀ n, z n ∈ closedBall (0 : E) 1)
    (hmid : Tendsto (fun n ↦ ‖(2 : ℝ)⁻¹ • (x n + z n)‖) atTop (𝓝 1))
    (huc : HasUC (closedBall (0 : E) 1) {w : E | 2 ≤ ‖w‖}) :
    Tendsto (fun n ↦ ‖x n - z n‖) atTop (𝓝 0) := by
  have hd : setDist (closedBall (0 : E) 1) {w : E | 2 ≤ ‖w‖} = 1 :=
    setDist_closedBall_zero_one_two_le huc.2.1
  have hx1 : ∀ n, ‖x n‖ ≤ 1 := fun n ↦ mem_closedBall_zero_iff.mp (hx n)
  have hz1 : ∀ n, ‖z n‖ ≤ 1 := fun n ↦ mem_closedBall_zero_iff.mp (hz n)
  have hsum_lim : Tendsto (fun n ↦ ‖x n + z n‖) atTop (𝓝 (1 + 1)) := by
    have h2 : Tendsto (fun n ↦ 2 * ‖(2 : ℝ)⁻¹ • (x n + z n)‖) atTop (𝓝 (2 * 1)) :=
      hmid.const_mul 2
    have heq : (fun n ↦ 2 * ‖(2 : ℝ)⁻¹ • (x n + z n)‖) = fun n ↦ ‖x n + z n‖ := by
      ext n
      rw [norm_smul_of_nonneg (by positivity), ← mul_assoc]
      norm_num
    rw [heq] at h2
    convert h2 using 2
    norm_num
  obtain ⟨hx_lim, hz_lim⟩ :=
    tendsto_norm_of_tendsto_norm_add zero_le_one zero_le_one hx1 hz1 hsum_lim
  obtain ⟨b₀, hb₀⟩ := huc.2.1
  classical
  let y : ℕ → E := fun n ↦
    if 0 < ‖x n + z n‖ then (2 / ‖x n + z n‖) • (x n + z n) else b₀
  have hy : ∀ n, y n ∈ {w : E | 2 ≤ ‖w‖} := by
    intro n
    dsimp [y]
    split_ifs with hpos
    · rw [norm_smul_of_nonneg (by positivity), div_mul_cancel₀ _ hpos.ne']
    · exact hb₀
  have hpos_ev : ∀ᶠ n in atTop, 0 < ‖x n + z n‖ :=
    hsum_lim.eventually (eventually_gt_nhds (by norm_num))
  have hdist_bound : ∀ u v : E, ‖u‖ ≤ 1 → ‖v‖ ≤ 1 → 0 < ‖u + v‖ →
      dist u ((2 / ‖u + v‖) • (u + v)) ≤ 2 - ‖u + v‖ + ‖v‖ := by
    intro u v hu hv hpos
    rw [dist_comm, dist_eq_norm]
    have heq : (2 / ‖u + v‖) • (u + v) - u = (2 / ‖u + v‖ - 1) • (u + v) + v := by
      rw [sub_smul, one_smul]
      abel
    have hsum_le : ‖u + v‖ ≤ 2 := (norm_add_le u v).trans (by linarith)
    have hcoeff : 0 ≤ 2 / ‖u + v‖ - 1 := sub_nonneg.mpr ((one_le_div hpos).mpr hsum_le)
    calc ‖(2 / ‖u + v‖) • (u + v) - u‖
        = ‖(2 / ‖u + v‖ - 1) • (u + v) + v‖ := by rw [heq]
      _ ≤ ‖(2 / ‖u + v‖ - 1) • (u + v)‖ + ‖v‖ := norm_add_le _ _
      _ = (2 / ‖u + v‖ - 1) * ‖u + v‖ + ‖v‖ := by rw [norm_smul_of_nonneg hcoeff]
      _ = 2 - ‖u + v‖ + ‖v‖ := by rw [sub_mul, div_mul_cancel₀ _ hpos.ne', one_mul]
  have hxy : Tendsto (fun n ↦ dist (x n) (y n)) atTop
      (𝓝 (setDist (closedBall (0 : E) 1) {w : E | 2 ≤ ‖w‖})) := by
    rw [hd]
    have hup_lim : Tendsto (fun n ↦ 2 - ‖x n + z n‖ + ‖z n‖) atTop (𝓝 1) := by
      convert (tendsto_const_nhds (x := (2 : ℝ)).sub hsum_lim).add hz_lim using 2
      norm_num
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup_lim
      (Eventually.of_forall fun n ↦ hd ▸ setDist_le_dist (hx n) (hy n)) ?_
    filter_upwards [hpos_ev] with n hn
    have hyn : y n = (2 / ‖x n + z n‖) • (x n + z n) :=
      ite_eq_left_iff.mpr fun hnot ↦ (hnot hn).elim
    rw [hyn]
    exact hdist_bound (x n) (z n) (hx1 n) (hz1 n) hn
  have hzy : Tendsto (fun n ↦ dist (z n) (y n)) atTop
      (𝓝 (setDist (closedBall (0 : E) 1) {w : E | 2 ≤ ‖w‖})) := by
    rw [hd]
    have hup_lim : Tendsto (fun n ↦ 2 - ‖x n + z n‖ + ‖x n‖) atTop (𝓝 1) := by
      convert (tendsto_const_nhds (x := (2 : ℝ)).sub hsum_lim).add hx_lim using 2
      norm_num
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup_lim
      (Eventually.of_forall fun n ↦ hd ▸ setDist_le_dist (hz n) (hy n)) ?_
    filter_upwards [hpos_ev] with n hn
    have hn' : 0 < ‖z n + x n‖ := by rwa [add_comm]
    have hyn : y n = (2 / ‖z n + x n‖) • (z n + x n) := by
      rw [add_comm (z n) (x n)]
      exact ite_eq_left_iff.mpr fun hnot ↦ (hnot hn).elim
    rw [hyn]
    simpa only [add_comm (z n) (x n)] using hdist_bound (z n) (x n) (hz1 n) (hx1 n) hn'
  simpa only [dist_eq_norm] using huc.2.2 x z y hx hz hy hxy hzy

/-- **Theorem 44**: if the ordered pair $(\overline{B}_1(0), \{w \in E : \|w\| \ge 2\})$ in a real
normed space $E$ satisfies property $UC$, then $E$ is a `UniformConvexSpace`. -/
theorem uniformConvexSpace_of_hasUC_closedBall {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (huc : HasUC (closedBall (0 : E) 1) {w : E | 2 ≤ ‖w‖}) :
    UniformConvexSpace E := by
  rw [uniformConvexSpace_iff_exists_midpoint_lt]
  intro ε hε
  by_contra! hnot
  choose x z hx_norm hz_norm hsep hmid_ge using fun n : ℕ ↦
    hnot (1 / ((n : ℝ) + 1)) (by positivity)
  have hx : ∀ n, x n ∈ closedBall (0 : E) 1 := fun n ↦ mem_closedBall_zero_iff.mpr (hx_norm n)
  have hz : ∀ n, z n ∈ closedBall (0 : E) 1 := fun n ↦ mem_closedBall_zero_iff.mpr (hz_norm n)
  have hlow_lim : Tendsto (fun n : ℕ ↦ 1 - 1 / ((n : ℝ) + 1)) atTop (𝓝 1) := by
    simpa using tendsto_const_nhds.sub (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  have hmid_lim : Tendsto (fun n ↦ ‖(2 : ℝ)⁻¹ • (x n + z n)‖) atTop (𝓝 1) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le hlow_lim tendsto_const_nhds hmid_ge fun n ↦ ?_
    rw [norm_smul_of_nonneg (by positivity)]
    linarith [norm_add_le (x n) (z n), hx_norm n, hz_norm n]
  have hdiff_lim := tendsto_norm_sub_zero_of_hasUC_closedBall hx hz hmid_lim huc
  exact hε.1.not_ge (ge_of_tendsto' hdiff_lim hsep)

/-- **Corollary 45**: if every ordered pair $(A, B)$ of nonempty subsets of a real normed space $E$
with $A$ convex satisfies property $UC$, then $E$ is a `UniformConvexSpace`. -/
theorem uniformConvexSpace_of_forall_convex_hasUC {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E]
    (h : ∀ A B : Set E, A.Nonempty → B.Nonempty → Convex ℝ A → HasUC A B) :
    UniformConvexSpace E := by
  rcases subsingleton_or_nontrivial E with hsub | hnt
  · refine ⟨fun ε hε ↦ ⟨1, zero_lt_one, fun x _ y _ hxy ↦ ?_⟩⟩
    exfalso
    exact hε.not_ge (by simpa [Subsingleton.elim x y] using hxy)
  · obtain ⟨v, hv⟩ := exists_ne (0 : E)
    have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
    have hB : {w : E | 2 ≤ ‖w‖}.Nonempty := by
      refine ⟨(2 / ‖v‖) • v, ?_⟩
      change 2 ≤ ‖(2 / ‖v‖) • v‖
      rw [norm_smul_of_nonneg (by positivity), div_mul_cancel₀ _ hv_pos.ne']
    exact uniformConvexSpace_of_hasUC_closedBall
      (h _ _ (nonempty_closedBall.mpr zero_le_one) hB (convex_closedBall (0 : E) 1))

end UniformConvexityFromUC

section DirectionalConvexityFromUC

private lemma infDist_closedBall_zero_one_of_one_lt_norm {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {p : E} (hp : 1 < ‖p‖) :
    infDist p (closedBall (0 : E) 1) = ‖p‖ - 1 := by
  have hp_pos : 0 < ‖p‖ := zero_lt_one.trans hp
  apply le_antisymm
  · set w₀ : E := ‖p‖⁻¹ • p
    have hw₀ : w₀ ∈ closedBall (0 : E) 1 := by
      rw [mem_closedBall_zero_iff, norm_smul_of_nonneg (inv_nonneg.mpr hp_pos.le),
        inv_mul_cancel₀ hp_pos.ne']
    have hdist : dist p w₀ = ‖p‖ - 1 := by
      rw [dist_eq_norm]
      have heq : p - w₀ = (1 - ‖p‖⁻¹) • p := by
        dsimp [w₀]
        rw [sub_smul, one_smul]
      have h1p : 0 ≤ 1 - ‖p‖⁻¹ := sub_nonneg.mpr (inv_le_one_of_one_le₀ hp.le)
      rw [heq, norm_smul_of_nonneg h1p, sub_mul, one_mul, inv_mul_cancel₀ hp_pos.ne']
    exact (infDist_le_dist_of_mem hw₀).trans_eq hdist
  · rw [le_infDist (nonempty_closedBall.mpr zero_le_one)]
    intro w hw
    rw [mem_closedBall_zero_iff] at hw
    rw [dist_eq_norm]
    have htri : ‖p‖ ≤ ‖p - w‖ + ‖w‖ := by simpa using norm_add_le (p - w) w
    linarith

/-- **Lemma 46**: let $B \subseteq (\overline{B}_1(0))^c$ satisfy
$\mathrm{dist}(B, \overline{B}_1(0)) \ge 1$, suppose $(\overline{B}_1(0), B)$ satisfies property
$UC$, and let $p \in B$ attain
$\mathrm{dist}(p, \overline{B}_1(0)) = \mathrm{dist}(B, \overline{B}_1(0))$.
If $\{x_n\}, \{z_n\} \subset \overline{B}_1(0)$ satisfy
$\lim_{n \to \infty} \left\|\frac{x_n + z_n}{2}\right\| = 1$ and $x_n + z_n = |\lambda_n| p$, then
$\lim_{n \to \infty} \|x_n - z_n\| = 0$. -/
theorem tendsto_norm_sub_zero_of_hasUC_closedBall_dir {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {B : Set E}
    (hB_sub : B ⊆ (closedBall (0 : E) 1)ᶜ) (hd_ge : 1 ≤ setDist B (closedBall (0 : E) 1))
    (huc : HasUC (closedBall (0 : E) 1) B)
    {p : E} (hpB : p ∈ B)
    (hp_dist : infDist p (closedBall (0 : E) 1) = setDist B (closedBall (0 : E) 1))
    {x z : ℕ → E}
    (hx : ∀ n, x n ∈ closedBall (0 : E) 1) (hz : ∀ n, z n ∈ closedBall (0 : E) 1)
    (hmid : Tendsto (fun n ↦ ‖(2 : ℝ)⁻¹ • (x n + z n)‖) atTop (𝓝 1))
    (hdir : ∃ lam : ℕ → ℝ, ∀ n, x n + z n = |lam n| • p) :
    Tendsto (fun n ↦ ‖x n - z n‖) atTop (𝓝 0) := by
  have hp_gt1 : 1 < ‖p‖ := by
    have hnot : p ∉ closedBall (0 : E) 1 := hB_sub hpB
    rw [mem_closedBall_zero_iff, not_le] at hnot
    exact hnot
  have hinf_eq : infDist p (closedBall (0 : E) 1) = ‖p‖ - 1 :=
    infDist_closedBall_zero_one_of_one_lt_norm hp_gt1
  have hd_eq : setDist (closedBall (0 : E) 1) B = ‖p‖ - 1 := by
    rw [setDist_comm, ← hp_dist, hinf_eq]
  have hp_ge2 : 2 ≤ ‖p‖ := by linarith
  have hp_pos : 0 < ‖p‖ := by linarith
  have hx1 : ∀ n, ‖x n‖ ≤ 1 := fun n ↦ mem_closedBall_zero_iff.mp (hx n)
  have hz1 : ∀ n, ‖z n‖ ≤ 1 := fun n ↦ mem_closedBall_zero_iff.mp (hz n)
  have hsum_lim : Tendsto (fun n ↦ ‖x n + z n‖) atTop (𝓝 (1 + 1)) := by
    have h2 : Tendsto (fun n ↦ 2 * ‖(2 : ℝ)⁻¹ • (x n + z n)‖) atTop (𝓝 (2 * 1)) :=
      hmid.const_mul 2
    have heq : (fun n ↦ 2 * ‖(2 : ℝ)⁻¹ • (x n + z n)‖) = fun n ↦ ‖x n + z n‖ := by
      ext n
      rw [norm_smul_of_nonneg (by positivity), ← mul_assoc]
      norm_num
    rw [heq] at h2
    convert h2 using 2
    norm_num
  obtain ⟨hx_lim, hz_lim⟩ :=
    tendsto_norm_of_tendsto_norm_add zero_le_one zero_le_one hx1 hz1 hsum_lim
  obtain ⟨lam, hlam⟩ := hdir
  have hray_dist : ∀ n, ‖p - (x n + z n)‖ = ‖p‖ - ‖x n + z n‖ := by
    intro n
    have hsum_le : ‖x n + z n‖ ≤ ‖p‖ :=
      (norm_add_le (x n) (z n)).trans (by linarith [hx1 n, hz1 n])
    have hnorm_sum : ‖x n + z n‖ = |lam n| * ‖p‖ := by
      rw [hlam n, norm_smul_of_nonneg (abs_nonneg _)]
    have hlam_le1 : |lam n| ≤ 1 := by
      nlinarith
    have heq : p - (x n + z n) = (1 - |lam n|) • p := by
      rw [hlam n, sub_smul, one_smul]
    rw [heq, norm_smul_of_nonneg (sub_nonneg.mpr hlam_le1), sub_mul, one_mul, ← hnorm_sum]
  have hxy : Tendsto (fun n ↦ dist (x n) p) atTop (𝓝 (setDist (closedBall (0 : E) 1) B)) := by
    rw [hd_eq]
    have hup_lim : Tendsto (fun n ↦ ‖p‖ - ‖x n + z n‖ + ‖z n‖) atTop (𝓝 (‖p‖ - 1)) := by
      convert (tendsto_const_nhds (x := ‖p‖).sub hsum_lim).add hz_lim using 2
      ring
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hup_lim
      (fun n ↦ hd_eq ▸ setDist_le_dist (hx n) hpB) (fun n ↦ ?_)
    rw [dist_comm, dist_eq_norm]
    have heq : p - x n = (p - (x n + z n)) + z n := by abel
    calc ‖p - x n‖ = ‖(p - (x n + z n)) + z n‖ := by rw [heq]
      _ ≤ ‖p - (x n + z n)‖ + ‖z n‖ := norm_add_le _ _
      _ = ‖p‖ - ‖x n + z n‖ + ‖z n‖ := by rw [hray_dist n]
  have hzy : Tendsto (fun n ↦ dist (z n) p) atTop (𝓝 (setDist (closedBall (0 : E) 1) B)) := by
    rw [hd_eq]
    have hup_lim : Tendsto (fun n ↦ ‖p‖ - ‖x n + z n‖ + ‖x n‖) atTop (𝓝 (‖p‖ - 1)) := by
      convert (tendsto_const_nhds (x := ‖p‖).sub hsum_lim).add hx_lim using 2
      ring
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hup_lim
      (fun n ↦ hd_eq ▸ setDist_le_dist (hz n) hpB) (fun n ↦ ?_)
    rw [dist_comm, dist_eq_norm]
    have heq : p - z n = (p - (x n + z n)) + x n := by abel
    calc ‖p - z n‖ = ‖(p - (x n + z n)) + x n‖ := by rw [heq]
      _ ≤ ‖p - (x n + z n)‖ + ‖x n‖ := norm_add_le _ _
      _ = ‖p‖ - ‖x n + z n‖ + ‖x n‖ := by rw [hray_dist n]
  simpa only [dist_eq_norm] using huc.2.2 x z (fun _ ↦ p) hx hz (fun _ ↦ hpB) hxy hzy

/-- **Theorem 48 (repaired midpoint-collinear form)**: under the hypotheses of Lemma 46, for
every $\varepsilon \in (0, 2]$ there exists $\delta > 0$ such that for all
$x, z \in \overline{B}_1(0)$ with $\|x - z\| \ge \varepsilon$ and
$x + z = \lambda \frac{p}{\|p\|}$ for some $\lambda \in \mathbb{R}$, we have
$\left\|\frac{x + z}{2}\right\| < 1 - \delta$. -/
theorem exists_midpoint_lt_of_hasUC_closedBall_dir {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {B : Set E}
    (hB_sub : B ⊆ (closedBall (0 : E) 1)ᶜ) (hd_ge : 1 ≤ setDist B (closedBall (0 : E) 1))
    (huc : HasUC (closedBall (0 : E) 1) B)
    {p : E} (hpB : p ∈ B)
    (hp_dist : infDist p (closedBall (0 : E) 1) = setDist B (closedBall (0 : E) 1)) :
    ∀ ε ∈ Ioc (0 : ℝ) 2, ∃ δ > 0,
      ∀ ⦃x z : E⦄, ‖x‖ ≤ 1 → ‖z‖ ≤ 1 → ε ≤ ‖x - z‖ →
        (∃ lam : ℝ, x + z = lam • (‖p‖⁻¹ • p)) → ‖(2 : ℝ)⁻¹ • (x + z)‖ < 1 - δ := by
  intro ε hε
  by_contra! hnot
  choose x z hx_norm hz_norm hsep hcol hmid_ge using fun n : ℕ ↦
    hnot (1 / ((n : ℝ) + 1)) (by positivity)
  choose mu hmu using hcol
  let lam : ℕ → ℝ := fun n ↦ mu n * ‖p‖⁻¹
  let x' : ℕ → E := fun n ↦ if 0 ≤ lam n then x n else -x n
  let z' : ℕ → E := fun n ↦ if 0 ≤ lam n then z n else -z n
  have hx' : ∀ n, x' n ∈ closedBall (0 : E) 1 := by
    intro n
    rw [mem_closedBall_zero_iff]
    dsimp [x']
    split_ifs <;> simp [hx_norm n]
  have hz' : ∀ n, z' n ∈ closedBall (0 : E) 1 := by
    intro n
    rw [mem_closedBall_zero_iff]
    dsimp [z']
    split_ifs <;> simp [hz_norm n]
  have hsep' : ∀ n, ε ≤ ‖x' n - z' n‖ := by
    intro n
    rcases le_or_gt 0 (lam n) with hnonneg | hneg
    · simp only [x', z', hnonneg, ↓reduceIte]
      exact hsep n
    · simp only [x', z', not_le.mpr hneg, ite_false]
      rw [show -x n - -z n = -(x n - z n) by abel, norm_neg]
      exact hsep n
  have hmid_ge' : ∀ n : ℕ, 1 - 1 / ((n : ℝ) + 1) ≤ ‖(2 : ℝ)⁻¹ • (x' n + z' n)‖ := by
    intro n
    rcases le_or_gt 0 (lam n) with hnonneg | hneg
    · simp only [x', z', hnonneg, ↓reduceIte]
      exact hmid_ge n
    · simp only [x', z', not_le.mpr hneg, ite_false]
      rw [← neg_add, smul_neg, norm_neg]
      exact hmid_ge n
  have hmid_le' : ∀ n : ℕ, ‖(2 : ℝ)⁻¹ • (x' n + z' n)‖ ≤ 1 := by
    intro n
    rw [norm_smul_of_nonneg (by positivity)]
    have hx'1 := mem_closedBall_zero_iff.mp (hx' n)
    have hz'1 := mem_closedBall_zero_iff.mp (hz' n)
    linarith [norm_add_le (x' n) (z' n)]
  have hlow_lim : Tendsto (fun n : ℕ ↦ 1 - 1 / ((n : ℝ) + 1)) atTop (𝓝 1) := by
    simpa using tendsto_const_nhds.sub (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  have hmid_lim : Tendsto (fun n ↦ ‖(2 : ℝ)⁻¹ • (x' n + z' n)‖) atTop (𝓝 1) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le hlow_lim tendsto_const_nhds hmid_ge' hmid_le'
  have hdir' : ∃ c : ℕ → ℝ, ∀ n, x' n + z' n = |c n| • p := by
    refine ⟨lam, fun n ↦ ?_⟩
    rcases le_or_gt 0 (lam n) with hnonneg | hneg
    · simp only [x', z', hnonneg, ↓reduceIte, abs_of_nonneg hnonneg]
      rw [hmu n, smul_smul]
    · simp only [x', z', not_le.mpr hneg, ite_false, abs_of_neg hneg]
      rw [← neg_add, hmu n, smul_smul, neg_smul]
  have hdiff_lim := tendsto_norm_sub_zero_of_hasUC_closedBall_dir hB_sub hd_ge huc hpB hp_dist
    hx' hz' hmid_lim hdir'
  exact hε.1.not_ge (ge_of_tendsto' hdiff_lim hsep')

end DirectionalConvexityFromUC

end Papers.arxiv_2303_05850
