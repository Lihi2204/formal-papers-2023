module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Alejandro Cholaquidis, Leonardo Moreno, and Beatriz Pateiro-López, "On standardness: estimation of
the standardness constant and decidability aspects" (earlier version: "On standardness and the
non-estimability of certain functionals of a set"), arXiv:2306.16295,
https://arxiv.org/abs/2306.16295. Original paper copyright (c) 2023-2024 the author(s), licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv_2306_16295/README.md. -/

public import Papers.arxiv_2306_16295.Defs

import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Shape Constraints Beyond Convexity and Geometric Rolling Bounds

Geometric implications, strictness counterexamples, and ball-inclusion bounds for Section 2.2 and
Figure 1(a) of Cholaquidis, Moreno, and Pateiro-López, *On standardness: estimation of the
standardness constant and decidability aspects* (`arXiv:2306.16295`,
`arxiv_13_09_24.tex`):

- Outside $r$-rolling implies $\rho$-cone-convexity for all $\rho \in (0, \pi)$ (and in particular
  for $\rho \in (0, \pi / 2)$), while the converse fails on compact planar domains with inward
  corners (`Papers.arxiv_2306_16295.IsOutsideRolling.isConeConvex_of_mem_Ioo`,
  `Papers.arxiv_2306_16295.IsOutsideRolling.isConeConvex`,
  `Papers.arxiv_2306_16295.exists_isConeConvex_not_isOutsideRolling`).
- Under the interior rolling-ball condition `IsInsideBallRolling`, every small ball centered in $S$
  is either contained in $S$ or close to an inscribed ball of radius $r$
  (`Papers.arxiv_2306_16295.IsInsideBallRolling.exists_closedBall_subset_and_norm_sub_sq_le`).
- Literal inside $r$-rolling via $\overline{S^c}$ (`IsInsideRolling`) fails to imply standardness
  when $S \setminus \overline{\mathrm{int}(S)}$ is nonempty: in every dimension $d \ge 1$, adding an
  isolated point to a closed unit ball produces a compact set satisfying both `IsInsideRolling` and
  `IsOutsideRolling` that is neither standard with respect to Lebesgue measure nor standard with
  respect to the uniform probability measure on $S$
  (`Papers.arxiv_2306_16295.exists_isInsideRolling_not_isStandardWith`).

## Main declarations

- `Papers.arxiv_2306_16295.IsOutsideRolling.isConeConvex_of_mem_Ioo`,
  `Papers.arxiv_2306_16295.IsOutsideRolling.isConeConvex`,
  `Papers.arxiv_2306_16295.exists_isConeConvex_not_isOutsideRolling`.
- `Papers.arxiv_2306_16295.IsInsideBallRolling.exists_closedBall_subset_and_norm_sub_sq_le`.
- `Papers.arxiv_2306_16295.exists_isInsideRolling_not_isStandardWith`.

## Source correspondence

From `arxiv_13_09_24.tex`:
- Figure 1(a) (`fig:stand`, lines 153–175) and Section 2.2, Cone-convexity (lines 232–244):
  `Papers.arxiv_2306_16295.IsOutsideRolling.isConeConvex_of_mem_Ioo`,
  `Papers.arxiv_2306_16295.IsOutsideRolling.isConeConvex`,
  `Papers.arxiv_2306_16295.exists_isConeConvex_not_isOutsideRolling`.
- Section 2.2, Inside rolling and ball bounds (lines 230, 244, 256):
  `Papers.arxiv_2306_16295.IsInsideBallRolling.exists_closedBall_subset_and_norm_sub_sq_le`,
  `Papers.arxiv_2306_16295.exists_isInsideRolling_not_isStandardWith`.

## Formalization Notes

In Section 2.2 (lines 230, 244, and 256 of `arxiv_13_09_24.tex`), defining the inside $r$-rolling
condition on a closed set $S$ by imposing the outside $r$-rolling condition on $\overline{S^c}$
(`Papers.arxiv_2306_16295.IsInsideRolling`) is insensitive to lower-dimensional or isolated
components of $S \setminus \overline{\mathrm{int}(S)}$ (for instance, when $S$ is not regular
closed). As shown in `Papers.arxiv_2306_16295.exists_isInsideRolling_not_isStandardWith`,
$S = \overline{B}(0, 1) \cup \{3 e_0\} \subseteq \mathbb{R}^d$ ($d \ge 1$) is compact with
$0 < \mu(S) < \infty$ and satisfies both `IsInsideRolling S (1 / 2)` and
`IsOutsideRolling S (1 / 2)`, yet fails `IsStandardWith S volume` and fails
`IsStandardWith S ((volume S)⁻¹ • volume.restrict S)` at the isolated boundary point $3 e_0$.
Formulating interior rolling directly via inscribed closed balls at boundary points
(`Papers.arxiv_2306_16295.IsInsideBallRolling`, which agrees with the classical interior rolling
condition on regular closed sets) restores standardness in `InsideRollingStandardness.lean`.
-/

public section

noncomputable section

namespace Papers.arxiv_2306_16295

open EuclideanGeometry Filter MeasureTheory Metric ProbabilityTheory Set
open scoped ENNReal InnerProductSpace NNReal Topology

/-! ### 1. Outside Rolling, Cone-Convexity, and Geometric Ball Bounds -/

section GeneralDimension

variable {d : ℕ}

private lemma ball_norm_sub_subset_compl_of_inter_frontier_eq_singleton
    {S : Set (EuclideanSpace ℝ (Fin d))} {x s : EuclideanSpace ℝ (Fin d)} {r : ℝ}
    (hx : x ∈ Sᶜ) (hs_cb : s ∈ Metric.closedBall x r)
    (hinter : Metric.closedBall x r ∩ frontier S = {s}) :
    Metric.ball x ‖x - s‖ ⊆ Sᶜ := by
  intro w hw hwS
  rw [Metric.mem_ball, dist_eq_norm] at hw
  rw [Metric.mem_closedBall, dist_eq_norm, norm_sub_rev] at hs_cb
  obtain ⟨t, ht, hz_fr⟩ := exists_mem_Icc_line_mem_frontier hwS hx
  set z : EuclideanSpace ℝ (Fin d) := (1 - t) • w + t • x
  have hzx : z - x = (1 - t) • (w - x) := by ext i; simp [z]; ring
  have h1t_nonneg : 0 ≤ 1 - t := sub_nonneg.mpr ht.2
  have hzx_lt : ‖z - x‖ < ‖x - s‖ := by
    rw [hzx, norm_smul, Real.norm_of_nonneg h1t_nonneg]
    exact (mul_le_of_le_one_left (norm_nonneg _) (sub_le_self 1 ht.1)).trans_lt hw
  have hz_cb : z ∈ Metric.closedBall x r := by
    rw [Metric.mem_closedBall, dist_eq_norm]
    exact hzx_lt.le.trans hs_cb
  have hzs : z = s := Set.mem_singleton_iff.mp (hinter ▸ ⟨hz_cb, hz_fr⟩)
  rw [hzs, norm_sub_rev] at hzx_lt
  exact lt_irrefl _ hzx_lt

/-- Every set $S \subseteq \mathbb{R}^d$ satisfying the outside $r$-rolling condition is
$\rho$-cone-convex for every opening angle $\rho \in (0, \pi)$. -/
theorem IsOutsideRolling.isConeConvex_of_mem_Ioo {S : Set (EuclideanSpace ℝ (Fin d))} {r ρ : ℝ}
    (hS : IsOutsideRolling S r) (hρ : ρ ∈ Set.Ioo 0 Real.pi) :
    IsConeConvex S ρ := by
  rcases isOutsideRolling_iff.mp hS with ⟨_, hclosed, hroll⟩
  refine isConeConvex_iff.mpr ⟨⟨hρ.1, hρ.2.le⟩, fun s hs ↦ ?_⟩
  have hs_mem : s ∈ S := hclosed.closure_eq ▸ frontier_subset_closure hs
  obtain ⟨x, hx_compl, hinter⟩ := hroll s hs
  have hs_cb : s ∈ Metric.closedBall x r := (hinter.symm ▸ Set.mem_singleton s).1
  have hxs_ne : x - s ≠ 0 := sub_ne_zero.mpr fun h ↦ hx_compl (h ▸ hs_mem)
  have hR_pos : 0 < ‖x - s‖ := norm_pos_iff.mpr hxs_ne
  have hball_compl : Metric.ball x ‖x - s‖ ⊆ Sᶜ :=
    ball_norm_sub_subset_compl_of_inter_frontier_eq_singleton hx_compl hs_cb hinter
  set u : EuclideanSpace ℝ (Fin d) := ‖x - s‖⁻¹ • (x - s)
  have hu : ‖u‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hR_pos.le), inv_mul_cancel₀ hR_pos.ne']
  have hcos_pos : 0 < Real.cos (ρ / 2) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos, hρ.1], by linarith [hρ.2]⟩
  refine ⟨u, hu, 2 * ‖x - s‖ * Real.cos (ρ / 2), by positivity, Set.disjoint_left.mpr ?_⟩
  intro z hz
  have hz_cone : z ∈ directionalCone s u (ρ / 2) :=
    puncturedTruncatedCone_subset_directionalCone s u (ρ / 2) _ hz
  rcases mem_puncturedTruncatedCone_iff.mp hz with ⟨hz_pos, hz_lt, -⟩
  exact hball_compl (mem_ball_of_mem_directionalCone hR_pos hz_cone hz_pos hz_lt)

/-- Outside $r$-rolling implies $\rho$-cone-convexity for all $\rho \in (0, \pi / 2)$. -/
theorem IsOutsideRolling.isConeConvex {S : Set (EuclideanSpace ℝ (Fin d))} {r ρ : ℝ}
    (hS : IsOutsideRolling S r) (hρ : ρ ∈ Set.Ioo 0 (Real.pi / 2)) :
    IsConeConvex S ρ :=
  IsOutsideRolling.isConeConvex_of_mem_Ioo hS ⟨hρ.1, hρ.2.trans (half_lt_self Real.pi_pos)⟩

private lemma norm_combo_sq {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (u v : V) (t : ℝ) :
    ‖(1 - t) • u + t • v‖ ^ 2 =
      (1 - t) * ‖u‖ ^ 2 + t * ‖v‖ ^ 2 - t * (1 - t) * ‖u - v‖ ^ 2 := by
  rw [norm_add_sq_real, norm_sub_sq_real, norm_smul, norm_smul, real_inner_smul_left,
    real_inner_smul_right, Real.norm_eq_abs, Real.norm_eq_abs, mul_pow, mul_pow, sq_abs, sq_abs]
  ring

/-- Unique-contact lemma for a ball of radius $r \in (0, 1)$ internally tangent to a unit sphere
at $u$: if $\lVert u \rVert = 1$, $\lVert w \rVert \ge 1$, and
$\lVert w - (1 - r) u \rVert \le r$, then $w = u$. -/
private lemma eq_of_one_le_norm_of_norm_sub_smul_le
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {u w : V} {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (hu : ‖u‖ = 1)
    (hw : 1 ≤ ‖w‖) (hdist : ‖w - (1 - r) • u‖ ≤ r) :
    w = u := by
  have hw_sq : 1 ^ 2 ≤ ‖w‖ ^ 2 := (sq_le_sq₀ zero_le_one (norm_nonneg _)).mpr hw
  have hd_sq : ‖w - (1 - r) • u‖ ^ 2 ≤ r ^ 2 :=
    (sq_le_sq₀ (norm_nonneg _) hr0.le).mpr hdist
  have hu_sq : ‖u‖ ^ 2 = 1 := by rw [hu, one_pow]
  have hident : (1 - r) * ‖w - u‖ ^ 2 =
      ‖w - (1 - r) • u‖ ^ 2 - r ^ 2 - r * (‖w‖ ^ 2 - 1) := by
    rw [norm_sub_sq_real, norm_sub_sq_real, real_inner_smul_right, norm_smul,
      Real.norm_of_nonneg (sub_pos.mpr hr1).le, mul_pow, hu_sq]
    ring
  have hle0 : (1 - r) * ‖w - u‖ ^ 2 ≤ 0 := by nlinarith [hident, hw_sq, hd_sq, hr0]
  have hnorm_sq : ‖w - u‖ ^ 2 ≤ 0 ^ 2 := by
    have hnn := nonpos_of_mul_nonpos_right hle0 (sub_pos.mpr hr1)
    simpa using hnn
  exact sub_eq_zero.mp (norm_le_zero_iff.mp ((sq_le_sq₀ (norm_nonneg _) le_rfl).mp hnorm_sq))

/-- Unique-contact lemma for a ball of radius $r > 0$ externally tangent to the closed unit ball at
$u$: if $\lVert u \rVert = 1$, $\lVert w \rVert \le 1$, and
$\lVert w - (1 + r) u \rVert \le r$, then $w = u$. -/
private lemma eq_of_norm_le_one_of_norm_sub_smul_le
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {u w : V} {r : ℝ} (hr0 : 0 < r) (hu : ‖u‖ = 1)
    (hw : ‖w‖ ≤ 1) (hdist : ‖w - (1 + r) • u‖ ≤ r) :
    w = u := by
  have hw_sq : ‖w‖ ^ 2 ≤ 1 ^ 2 := (sq_le_sq₀ (norm_nonneg _) zero_le_one).mpr hw
  have hd_sq : ‖w - (1 + r) • u‖ ^ 2 ≤ r ^ 2 :=
    (sq_le_sq₀ (norm_nonneg _) hr0.le).mpr hdist
  have hu_sq : ‖u‖ ^ 2 = 1 := by rw [hu, one_pow]
  have hident : (1 + r) * ‖w - u‖ ^ 2 =
      ‖w - (1 + r) • u‖ ^ 2 - r ^ 2 + r * (‖w‖ ^ 2 - 1) := by
    rw [norm_sub_sq_real, norm_sub_sq_real, real_inner_smul_right, norm_smul,
      Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ 1 + r), mul_pow, hu_sq]
    ring
  have hle0 : (1 + r) * ‖w - u‖ ^ 2 ≤ 0 := by nlinarith [hident, hw_sq, hd_sq, hr0]
  have hnorm_sq : ‖w - u‖ ^ 2 ≤ 0 ^ 2 := by
    have hnn := nonpos_of_mul_nonpos_right hle0 (by linarith : 0 < 1 + r)
    simpa using hnn
  exact sub_eq_zero.mp (norm_le_zero_iff.mp ((sq_le_sq₀ (norm_nonneg _) le_rfl).mp hnorm_sq))

/-- Under `IsInsideBallRolling S r`, for every $x \in S$ and $\varepsilon > 0$, either
$\overline{B}(x, \varepsilon) \subseteq S$, or $S$ contains a closed ball $\overline{B}(y, r)$ with
$y \in S$ and $\lVert x - y \rVert^2 \le r^2 + \varepsilon^2$. -/
theorem IsInsideBallRolling.exists_closedBall_subset_and_norm_sub_sq_le
    {S : Set (EuclideanSpace ℝ (Fin d))} {r ε : ℝ} {x : EuclideanSpace ℝ (Fin d)}
    (hS : IsInsideBallRolling S r) (hx : x ∈ S) (hε : 0 < ε) :
    Metric.closedBall x ε ⊆ S ∨
      ∃ y ∈ S, Metric.closedBall y r ⊆ S ∧ ‖x - y‖ ^ 2 ≤ r ^ 2 + ε ^ 2 := by
  by_cases hsub : Metric.closedBall x ε ⊆ S
  · exact Or.inl hsub
  · refine Or.inr ?_
    obtain ⟨z, hz_cb, hz_notS⟩ := Set.not_subset.mp hsub
    rcases isInsideBallRolling_iff.mp hS with ⟨hr, hclosed, hroll⟩
    obtain ⟨t, ht, hs_fr⟩ := exists_mem_Icc_line_mem_frontier hx hz_notS
    set s : EuclideanSpace ℝ (Fin d) := (1 - t) • x + t • z
    have hs_mem : s ∈ S := hclosed.closure_eq ▸ frontier_subset_closure hs_fr
    have ht_lt_one : t < 1 := lt_of_le_of_ne ht.2 fun ht1 ↦ hz_notS (by simpa [s, ht1] using hs_mem)
    have h1t_pos : 0 < 1 - t := sub_pos.mpr ht_lt_one
    obtain ⟨y, hyS, hs_y, hy_sub⟩ := hroll s hs_fr
    refine ⟨y, hyS, hy_sub, ?_⟩
    have hsy_sq : ‖s - y‖ ^ 2 ≤ r ^ 2 := by
      rw [Metric.mem_closedBall, dist_eq_norm] at hs_y
      exact sq_le_sq.mpr (by rwa [abs_of_nonneg (norm_nonneg _), abs_of_nonneg hr.le])
    have hzy_gt : r < ‖z - y‖ := by
      by_contra! hle
      exact hz_notS (hy_sub (by rwa [Metric.mem_closedBall, dist_eq_norm]))
    have hzy_sq : r ^ 2 ≤ ‖z - y‖ ^ 2 :=
      sq_le_sq.mpr (by rw [abs_of_nonneg hr.le, abs_of_nonneg (norm_nonneg _)]; exact hzy_gt.le)
    have hxz_sq : ‖x - z‖ ^ 2 ≤ ε ^ 2 := by
      rw [Metric.mem_closedBall, dist_eq_norm, norm_sub_rev] at hz_cb
      exact sq_le_sq.mpr (by rwa [abs_of_nonneg (norm_nonneg _), abs_of_nonneg hε.le])
    have hcombo : s - y = (1 - t) • (x - y) + t • (z - y) := by ext i; simp [s]; ring
    have hid := norm_combo_sq (x - y) (z - y) t
    rw [← hcombo, sub_sub_sub_cancel_right] at hid
    have hmul_le : (1 - t) * ‖x - y‖ ^ 2 ≤ (1 - t) * (r ^ 2 + ε ^ 2) := by
      have h1 : t * r ^ 2 ≤ t * ‖z - y‖ ^ 2 := mul_le_mul_of_nonneg_left hzy_sq ht.1
      have h2 : t * (1 - t) * ‖x - z‖ ^ 2 ≤ t * (1 - t) * ε ^ 2 :=
        mul_le_mul_of_nonneg_left hxz_sq (mul_nonneg ht.1 h1t_pos.le)
      have h3 : t * ((1 - t) * ε ^ 2) ≤ (1 - t) * ε ^ 2 :=
        mul_le_of_le_one_left (mul_nonneg h1t_pos.le (sq_nonneg ε)) ht.2
      nlinarith
    exact le_of_mul_le_mul_left hmul_le h1t_pos

end GeneralDimension

/-! ### 2. Planar Cone-Convexity Witness and Literal Inside-Rolling Counterexample -/

section Counterexamples

variable {d : ℕ}

private lemma norm_sq_fin_two (p : EuclideanSpace ℝ (Fin 2)) :
    ‖p‖ ^ 2 = p 0 ^ 2 + p 1 ^ 2 := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_two, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs,
    Real.sq_sqrt (add_nonneg (sq_nonneg _) (sq_nonneg _))]

private lemma inner_fin_two (p q : EuclideanSpace ℝ (Fin 2)) :
    ⟪p, q⟫_ℝ = p 0 * q 0 + p 1 * q 1 := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]
  simp [mul_comm]

private def notchedDisk : Set (EuclideanSpace ℝ (Fin 2)) :=
  Metric.closedBall 0 2 \ {p | |p 0| < p 1}

private lemma isCompact_notchedDisk : IsCompact notchedDisk :=
  (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 2)) 2).inter_right
    (isOpen_lt (EuclideanSpace.proj 0).continuous.abs
      (EuclideanSpace.proj 1).continuous).isClosed_compl

private lemma isConeConvex_notchedDisk : IsConeConvex notchedDisk (Real.pi / 4) := by
  let e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
  have he₁_norm : ‖e₁‖ = 1 := by simp [e₁, PiLp.norm_single]
  refine isConeConvex_iff.mpr ⟨⟨by positivity, by linarith [Real.pi_pos]⟩, fun x hx ↦ ?_⟩
  have hx_mem : x ∈ notchedDisk :=
    isCompact_notchedDisk.isClosed.closure_eq ▸ frontier_subset_closure hx
  have hx_norm : ‖x‖ ≤ 2 := by simpa [Metric.mem_closedBall] using hx_mem.1
  have hx_wedge : x 1 ≤ |x 0| := not_lt.mp hx_mem.2
  have hnot_int : ¬ (‖x‖ < 2 ∧ x 1 < |x 0|) := fun ⟨h1, h2⟩ ↦ by
    have hopen : IsOpen (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 2 ∩
        {p : EuclideanSpace ℝ (Fin 2) | p 1 < |p 0|}) :=
      Metric.isOpen_ball.inter
        (isOpen_lt (EuclideanSpace.proj 1).continuous (EuclideanSpace.proj 0).continuous.abs)
    have hsub : Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 2 ∩
        {p : EuclideanSpace ℝ (Fin 2) | p 1 < |p 0|} ⊆ notchedDisk :=
      fun p ⟨hp1, hp2⟩ ↦ ⟨Metric.ball_subset_closedBall hp1,
        show ¬ |p 0| < p 1 from not_lt.mpr hp2.le⟩
    exact hx.2 (mem_interior.mpr ⟨_, hsub, hopen, ⟨by simpa using h1, h2⟩⟩)
  have hcase : ‖x‖ = 2 ∨ x 1 = |x 0| := by
    by_cases h1 : ‖x‖ = 2
    · exact Or.inl h1
    · exact Or.inr (le_antisymm hx_wedge
        (not_lt.mp fun h2 ↦ hnot_int ⟨lt_of_le_of_ne hx_norm h1, h2⟩))
  rw [show Real.pi / 4 / 2 = Real.pi / 8 by ring]
  rcases hcase with hx_eq2 | hx_ray
  · set u : EuclideanSpace ℝ (Fin 2) := (2⁻¹ : ℝ) • x
    have hu : ‖u‖ = 1 := by
      rw [norm_smul, Real.norm_of_nonneg (by norm_num), hx_eq2]; norm_num
    refine ⟨u, hu, 1, zero_lt_one, Set.disjoint_left.mpr fun z hz hzS ↦ ?_⟩
    rcases mem_puncturedTruncatedCone_iff.mp hz with ⟨_, _, hz_ang⟩
    have hcos_pos : 0 < Real.cos (Real.pi / 8) :=
      Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
    have hinner_pos : 0 < ⟪u, z - x⟫_ℝ := (mul_nonneg (norm_nonneg _) hcos_pos.le).trans_lt hz_ang
    have hux : ⟪u, x⟫_ℝ = 2 := by
      dsimp [u]; rw [real_inner_smul_left, real_inner_self_eq_norm_sq, hx_eq2]; norm_num
    have hsplit : ⟪u, z⟫_ℝ = ⟪u, x⟫_ℝ + ⟪u, z - x⟫_ℝ := by rw [← inner_add_right, add_sub_cancel]
    have hcs : ⟪u, z⟫_ℝ ≤ ‖z‖ :=
      (le_abs_self _).trans ((abs_real_inner_le_norm u z).trans_eq (by rw [hu, one_mul]))
    have hz_le : ‖z‖ ≤ 2 := by simpa [Metric.mem_closedBall] using hzS.1
    linarith
  · refine ⟨e₁, he₁_norm, 1, zero_lt_one, Set.disjoint_left.mpr fun z hz hzS ↦ ?_⟩
    rcases mem_puncturedTruncatedCone_iff.mp hz with ⟨hz_pos, _, hz_ang⟩
    set v : EuclideanSpace ℝ (Fin 2) := z - x
    have hcos_lt : Real.cos (Real.pi / 4) < Real.cos (Real.pi / 8) :=
      Real.strictAntiOn_cos ⟨by positivity, by linarith [Real.pi_pos]⟩
        ⟨by positivity, by linarith [Real.pi_pos]⟩ (by linarith [Real.pi_pos])
    have hv_inner : ⟪e₁, v⟫_ℝ = v 1 := by rw [inner_fin_two]; simp [e₁]
    have hv_lt : ‖v‖ * (Real.sqrt 2 / 2) < v 1 := by
      rw [← Real.cos_pi_div_four]
      exact (mul_lt_mul_of_pos_left hcos_lt hz_pos).trans (hv_inner ▸ hz_ang)
    have hv1_pos : 0 < v 1 := (mul_pos hz_pos (by positivity)).trans hv_lt
    have hv_sq := (sq_lt_sq₀ (mul_nonneg (norm_nonneg _) (by positivity)) hv1_pos.le).mpr hv_lt
    have hsqrt2 : (Real.sqrt 2 / 2) ^ 2 = (1 / 2 : ℝ) := by
      rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num
    rw [mul_pow, norm_sq_fin_two v, hsqrt2] at hv_sq
    have hv_abs : |v 0| < v 1 := by
      have habs := sq_lt_sq.mp (by linarith : v 0 ^ 2 < v 1 ^ 2)
      rwa [abs_of_pos hv1_pos] at habs
    have hz_in_W : |z 0| < z 1 := by
      have htri := abs_add_le (x 0) (v 0)
      have hz0 : z 0 = x 0 + v 0 := by simp [v]
      have hz1 : z 1 = x 1 + v 1 := by simp [v]
      rw [← hz0] at htri; linarith [hx_ray]
    exact hzS.2 hz_in_W

private lemma not_isOutsideRolling_notchedDisk (r : ℝ) : ¬ IsOutsideRolling notchedDisk r := by
  intro hroll
  rcases isOutsideRolling_iff.mp hroll with ⟨_, _, hfr_roll⟩
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  let e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
  have he₁_norm : ‖e₁‖ = 1 := by simp [e₁, PiLp.norm_single]
  have h0_mem : (0 : EuclideanSpace ℝ (Fin 2)) ∈ notchedDisk := ⟨by simp, by simp⟩
  have h0_fr : (0 : EuclideanSpace ℝ (Fin 2)) ∈ frontier notchedDisk := by
    rw [frontier_eq_closure_inter_closure]
    refine ⟨subset_closure h0_mem, Metric.mem_closure_iff.mpr fun δ hδ ↦ ?_⟩
    set t : ℝ := min (δ / 2) 1
    have ht_pos : 0 < t := lt_min (half_pos hδ) zero_lt_one
    refine ⟨t • e₁, fun htS ↦ htS.2 (by change |(t • e₁) 0| < (t • e₁) 1; simp [e₁, ht_pos]), ?_⟩
    rw [dist_zero_left, norm_smul, Real.norm_of_nonneg ht_pos.le, he₁_norm, mul_one]
    exact (min_le_left _ _).trans_lt (half_lt_self hδ)
  obtain ⟨x, hx_compl, hinter⟩ := hfr_roll 0 h0_fr
  have h0_cb : (0 : EuclideanSpace ℝ (Fin 2)) ∈ Metric.closedBall x r :=
    (hinter.symm ▸ Set.mem_singleton 0).1
  have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr fun h ↦ hx_compl (h ▸ h0_mem)
  have hball_compl : Metric.ball x ‖x‖ ⊆ notchedDiskᶜ := by
    simpa using ball_norm_sub_subset_compl_of_inter_frontier_eq_singleton hx_compl h0_cb hinter
  have hx_in_W : |x 0| < x 1 := by
    set t : ℝ := min (1 / 2) (1 / ‖x‖)
    have ht_pos : 0 < t := lt_min (by norm_num) (div_pos zero_lt_one hx_pos)
    have ht_lt1 : t < 1 := (min_le_left _ _).trans_lt (by norm_num)
    have htx_ball : t • x ∈ Metric.ball x ‖x‖ := by
      rw [Metric.mem_ball, dist_eq_norm, show t • x - x = -((1 - t) • x) by ext i; simp; ring,
        norm_neg, norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr ht_lt1.le)]
      exact mul_lt_of_lt_one_left hx_pos (sub_lt_self 1 ht_pos)
    have htx_cb2 : t • x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 2 := by
      rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_of_nonneg ht_pos.le]
      have hle1 := (mul_le_mul_of_nonneg_right (min_le_right (1 / 2) (1 / ‖x‖)) hx_pos.le).trans_eq
        (one_div_mul_cancel hx_pos.ne')
      linarith
    have htx_W : |(t • x) 0| < (t • x) 1 :=
      by_contra fun hnotW ↦ hball_compl htx_ball ⟨htx_cb2, hnotW⟩
    simp only [PiLp.smul_apply, smul_eq_mul, abs_mul, abs_of_pos ht_pos] at htx_W
    exact lt_of_mul_lt_mul_left htx_W ht_pos.le
  have hx_sum_pos : 0 < x 0 + x 1 := by linarith [(abs_lt.mp hx_in_W).1]
  let v : EuclideanSpace ℝ (Fin 2) := e₀ + e₁
  have hv0 : v 0 = 1 := by simp [v, e₀, e₁]
  have hv1 : v 1 = 1 := by simp [v, e₀, e₁]
  have hv_sq : ‖v‖ ^ 2 = 2 := by rw [norm_sq_fin_two, hv0, hv1]; norm_num
  have hxv : ⟪x, v⟫_ℝ = x 0 + x 1 := by rw [inner_fin_two, hv0, hv1]; ring
  set s : ℝ := min 1 ((x 0 + x 1) / 2)
  have hs_pos : 0 < s := lt_min zero_lt_one (half_pos hx_sum_pos)
  set q : EuclideanSpace ℝ (Fin 2) := s • v
  have hq_ne : q ≠ 0 := fun hq0 ↦ by
    have h0 : q 0 = 0 := by simp [hq0]
    simp only [q, PiLp.smul_apply, hv0, smul_eq_mul, mul_one] at h0; linarith
  have hq_mem : q ∈ notchedDisk := ⟨by
    rw [Metric.mem_closedBall, dist_zero_right]
    refine (sq_le_sq₀ (norm_nonneg _) (by norm_num)).mp ?_
    rw [norm_smul, Real.norm_of_nonneg hs_pos.le, mul_pow, hv_sq]
    nlinarith [hs_pos, min_le_left 1 ((x 0 + x 1) / 2)],
    by change ¬ |q 0| < q 1; simp [q, hv0, hv1, abs_of_pos hs_pos]⟩
  have hq_fr : q ∈ frontier notchedDisk := by
    rw [frontier_eq_closure_inter_closure]
    refine ⟨subset_closure hq_mem, Metric.mem_closure_iff.mpr fun δ hδ ↦
      ⟨q + (δ / 2) • e₁, fun hmem ↦ hmem.2 ?_, ?_⟩⟩
    · change |(q + (δ / 2) • e₁) 0| < (q + (δ / 2) • e₁) 1
      simp [q, e₁, hv0, hv1, abs_of_pos hs_pos]; linarith
    · rw [dist_eq_norm, show q - (q + (δ / 2) • e₁) = -((δ / 2) • e₁) by abel, norm_neg,
        norm_smul, Real.norm_of_nonneg (half_pos hδ).le, he₁_norm, mul_one]
      exact half_lt_self hδ
  have hx_le_r : ‖x‖ ≤ r := by simpa [Metric.mem_closedBall, dist_zero_left] using h0_cb
  have hxq_cb : q ∈ Metric.closedBall x r := by
    rw [Metric.mem_closedBall, dist_eq_norm, norm_sub_rev]
    have hsq : ‖x - q‖ ^ 2 < ‖x‖ ^ 2 := by
      dsimp [q]
      rw [norm_sub_sq_real, real_inner_smul_right, hxv, norm_smul,
        Real.norm_of_nonneg hs_pos.le, mul_pow, hv_sq]
      nlinarith [hs_pos, min_le_right 1 ((x 0 + x 1) / 2)]
    exact ((sq_lt_sq₀ (norm_nonneg _) hx_pos.le).mp hsq).le.trans hx_le_r
  exact hq_ne (Set.mem_singleton_iff.mp (hinter ▸ ⟨hxq_cb, hq_fr⟩))

/-- Converse failure for `IsOutsideRolling.isConeConvex`: in $\mathbb{R}^2$, the compact notched
disk $\overline{B}(0, 2) \setminus \{p \mid \lvert p_0 \rvert < p_1\}$ is nonempty and
$(\pi / 4)$-cone-convex, yet fails the outside $r$-rolling condition for every $r \in \mathbb{R}$.
Models the inward right-angled corner of Figure 1(a). -/
theorem exists_isConeConvex_not_isOutsideRolling :
    ∃ S : Set (EuclideanSpace ℝ (Fin 2)),
      IsCompact S ∧ S.Nonempty ∧ IsConeConvex S (Real.pi / 4) ∧
        ∀ r : ℝ, ¬ IsOutsideRolling S r :=
  ⟨notchedDisk, isCompact_notchedDisk, ⟨0, ⟨by simp, by simp⟩⟩,
    isConeConvex_notchedDisk, not_isOutsideRolling_notchedDisk⟩

private def ballWithIsolatedPoint (d : ℕ) [NeZero d] : Set (EuclideanSpace ℝ (Fin d)) :=
  Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1 ∪
    {(3 : ℝ) • EuclideanSpace.single (0 : Fin d) (1 : ℝ)}

private lemma closure_compl_ballWithIsolatedPoint [NeZero d] :
    closure (ballWithIsolatedPoint d)ᶜ = (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1)ᶜ := by
  let e₀ : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single 0 1
  have he₀_norm : ‖e₀‖ = 1 := by simp [e₀, PiLp.norm_single]
  let p : EuclideanSpace ℝ (Fin d) := (3 : ℝ) • e₀
  have hp_norm : ‖p‖ = 3 := by
    dsimp [p]; rw [norm_smul, Real.norm_of_nonneg (by norm_num), he₀_norm, mul_one]
  refine Set.Subset.antisymm (IsClosed.closure_subset_iff Metric.isOpen_ball.isClosed_compl |>.mpr
    fun z hzS hzB ↦ hzS (Or.inl (Metric.ball_subset_closedBall hzB))) fun y hy ↦ ?_
  have hy_norm : 1 ≤ ‖y‖ := by simpa [Metric.mem_ball, dist_zero_right, not_lt] using hy
  refine Metric.mem_closure_iff.mpr fun δ hδ ↦ ?_
  by_cases hyp : y = p
  · subst hyp
    set t : ℝ := min (δ / 2) 1
    have ht_pos : 0 < t := lt_min (half_pos hδ) zero_lt_one
    have hw_norm : ‖p + t • e₀‖ = 3 + t := by
      rw [show p + t • e₀ = (3 + t) • e₀ by dsimp [p]; rw [add_smul], norm_smul,
        Real.norm_of_nonneg (by linarith), he₀_norm, mul_one]
    refine ⟨p + t • e₀, ?_, ?_⟩
    · rintro (hcb | hsing)
      · rw [Metric.mem_closedBall, dist_zero_right, hw_norm] at hcb; linarith
      · linarith [congrArg norm (Set.mem_singleton_iff.mp hsing), hw_norm, hp_norm]
    · rw [dist_eq_norm, show p - (p + t • e₀) = -(t • e₀) by abel, norm_neg, norm_smul,
        Real.norm_of_nonneg ht_pos.le, he₀_norm, mul_one]
      exact (min_le_left _ _).trans_lt (half_lt_self hδ)
  · have hd_pos : 0 < ‖y - p‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hyp)
    have hy_pos : 0 < ‖y‖ := zero_lt_one.trans_le hy_norm
    set t : ℝ := min (δ / (2 * ‖y‖)) (‖y - p‖ / (2 * ‖y‖))
    have ht_pos : 0 < t := lt_min (div_pos hδ (by positivity)) (div_pos hd_pos (by positivity))
    have hty_lt_δ : t * ‖y‖ < δ := by
      have ht1 : t ≤ δ / (2 * ‖y‖) := min_le_left _ _
      have hle : t * ‖y‖ ≤ δ / 2 := (mul_le_mul_of_nonneg_right ht1 hy_pos.le).trans_eq
        (by field_simp [hy_pos.ne'])
      linarith
    have hty_lt_dp : t * ‖y‖ < ‖y - p‖ := by
      have ht2 : t ≤ ‖y - p‖ / (2 * ‖y‖) := min_le_right _ _
      have hle : t * ‖y‖ ≤ ‖y - p‖ / 2 := (mul_le_mul_of_nonneg_right ht2 hy_pos.le).trans_eq
        (by field_simp [hy_pos.ne'])
      linarith
    refine ⟨(1 + t) • y, ?_, ?_⟩
    · rintro (hcb | hsing)
      · rw [Metric.mem_closedBall, dist_zero_right, norm_smul,
          Real.norm_of_nonneg (by positivity)] at hcb; nlinarith [hy_norm, ht_pos]
      · have hsub : (1 + t) • y - y = t • y := by rw [add_smul, one_smul, add_sub_cancel_left]
        have heq : ‖p - y‖ = t * ‖y‖ := by
          dsimp [p, e₀]
          rw [← Set.mem_singleton_iff.mp hsing, hsub, norm_smul, Real.norm_of_nonneg ht_pos.le]
        rw [norm_sub_rev] at heq; linarith
    · rw [dist_eq_norm, show y - (1 + t) • y = -(t • y) by ext i; simp; ring,
        norm_neg, norm_smul, Real.norm_of_nonneg ht_pos.le]; exact hty_lt_δ

private lemma isInsideRolling_ballWithIsolatedPoint [NeZero d] :
    IsInsideRolling (ballWithIsolatedPoint d) (1 / 2) := by
  let e₀ : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single (0 : Fin d) (1 : ℝ)
  have he₀_norm : ‖e₀‖ = 1 := by simp [e₀, PiLp.norm_single]
  have hnt : Nontrivial (EuclideanSpace ℝ (Fin d)) :=
    ⟨0, e₀, fun h ↦ (one_ne_zero : (1 : ℝ) ≠ 0) (by simpa [he₀_norm] using congrArg norm h.symm)⟩
  rw [isInsideRolling_iff, closure_compl_ballWithIsolatedPoint, isOutsideRolling_iff]
  refine ⟨by norm_num, Metric.isOpen_ball.isClosed_compl, fun s hs ↦ ?_⟩
  rw [frontier_compl, frontier_ball (0 : EuclideanSpace ℝ (Fin d)) one_ne_zero,
    Metric.mem_sphere, dist_zero_right] at hs
  refine ⟨(1 / 2 : ℝ) • s, ?_, ?_⟩
  · rw [compl_compl, Metric.mem_ball, dist_zero_right, norm_smul,
      Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2), hs, mul_one]; norm_num
  · ext z
    simp only [Set.mem_inter_iff, Metric.mem_closedBall, frontier_compl,
      frontier_ball (0 : EuclideanSpace ℝ (Fin d)) one_ne_zero, Metric.mem_sphere,
      dist_eq_norm, sub_zero, Set.mem_singleton_iff]
    refine ⟨fun ⟨hz_cb, hz_norm⟩ ↦ ?_, ?_⟩
    · exact eq_of_one_le_norm_of_norm_sub_smul_le (r := 1 / 2) (by norm_num) (by norm_num) hs
        hz_norm.ge (by rwa [show (1 - (1 / 2 : ℝ)) = 1 / 2 by norm_num])
    · rintro rfl; refine ⟨?_, hs⟩
      rw [show z - (1 / 2 : ℝ) • z = (1 / 2 : ℝ) • z by ext i; simp; ring,
        norm_smul, Real.norm_of_nonneg (by norm_num), hs, mul_one]

private lemma isOutsideRolling_ballWithIsolatedPoint [NeZero d] :
    IsOutsideRolling (ballWithIsolatedPoint d) (1 / 2) := by
  let e₀ : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single (0 : Fin d) (1 : ℝ)
  have he₀_norm : ‖e₀‖ = 1 := by simp [e₀, PiLp.norm_single]
  let p : EuclideanSpace ℝ (Fin d) := (3 : ℝ) • e₀
  have hp_norm : ‖p‖ = 3 := by
    dsimp [p]; rw [norm_smul, Real.norm_of_nonneg (by norm_num), he₀_norm, mul_one]
  have hS_closed : IsClosed (ballWithIsolatedPoint d) :=
    ((isCompact_closedBall 0 1).union isCompact_singleton).isClosed
  rw [isOutsideRolling_iff]
  refine ⟨by norm_num, hS_closed, fun s hs ↦ ?_⟩
  rcases (hS_closed.closure_eq ▸ frontier_subset_closure hs) with hs_cb1 | hs_eq_p
  · have hs_not_ball : s ∉ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1 := fun hball ↦
      hs.2 (interior_mono Set.subset_union_left (Metric.ball_subset_interior_closedBall hball))
    have hs_norm : ‖s‖ = 1 := le_antisymm
      (by simpa [Metric.mem_closedBall] using hs_cb1)
      (by simpa [Metric.mem_ball, not_lt] using hs_not_ball)
    refine ⟨(3 / 2 : ℝ) • s, ?_, ?_⟩
    · rintro (hcb | hsing)
      · rw [Metric.mem_closedBall, dist_zero_right, norm_smul,
          Real.norm_of_nonneg (by norm_num), hs_norm, mul_one] at hcb; norm_num at hcb
      · have hn := congrArg norm (Set.mem_singleton_iff.mp hsing)
        rw [norm_smul, Real.norm_of_nonneg (by norm_num), hs_norm, mul_one] at hn
        dsimp [p, e₀] at hp_norm; rw [hp_norm] at hn; norm_num at hn
    · ext z
      simp only [Set.mem_inter_iff, Metric.mem_closedBall, dist_eq_norm, Set.mem_singleton_iff]
      refine ⟨fun ⟨hz_cb, hz_fr⟩ ↦ ?_, ?_⟩
      · have hz_mem := hS_closed.closure_eq ▸ frontier_subset_closure hz_fr
        have hz_norm_le2 : ‖z‖ ≤ 2 := by
          have htri := norm_le_norm_sub_add z ((3 / 2 : ℝ) • s)
          rw [norm_smul, Real.norm_of_nonneg (by norm_num), hs_norm, mul_one] at htri; linarith
        have hz_le1 : ‖z‖ ≤ 1 := by
          rcases hz_mem with h1 | hzp
          · simpa [Metric.mem_closedBall] using h1
          · rw [Set.mem_singleton_iff.mp hzp] at hz_norm_le2
            dsimp [p, e₀] at hp_norm; linarith [hp_norm]
        exact eq_of_norm_le_one_of_norm_sub_smul_le (r := 1 / 2) (by norm_num) hs_norm hz_le1
          (by rwa [show (1 + (1 / 2 : ℝ)) = 3 / 2 by norm_num])
      · rintro rfl; refine ⟨?_, hs⟩
        rw [show z - (3 / 2 : ℝ) • z = -((1 / 2 : ℝ) • z) by ext i; simp; ring,
          norm_neg, norm_smul, Real.norm_of_nonneg (by norm_num), hs_norm, mul_one]
  · rw [Set.mem_singleton_iff] at hs_eq_p; subst hs_eq_p
    refine ⟨(7 / 2 : ℝ) • e₀, ?_, ?_⟩
    · rintro (hcb | hsing)
      · rw [Metric.mem_closedBall, dist_zero_right, norm_smul,
          Real.norm_of_nonneg (by norm_num), he₀_norm, mul_one] at hcb; norm_num at hcb
      · have hn := congrArg norm (Set.mem_singleton_iff.mp hsing)
        rw [norm_smul, Real.norm_of_nonneg (by norm_num), he₀_norm, mul_one, hp_norm] at hn
        norm_num at hn
    · ext z
      simp only [Set.mem_inter_iff, Metric.mem_closedBall, dist_eq_norm, Set.mem_singleton_iff]
      refine ⟨fun ⟨hz_cb, hz_fr⟩ ↦ ?_, ?_⟩
      · have hz_mem := hS_closed.closure_eq ▸ frontier_subset_closure hz_fr
        have hz_ge3 : 3 ≤ ‖z‖ := by
          have htri := norm_le_norm_sub_add ((7 / 2 : ℝ) • e₀) z
          rw [norm_smul, Real.norm_of_nonneg (by norm_num), he₀_norm, mul_one, norm_sub_rev] at htri
          linarith
        rcases hz_mem with h1 | hzp
        · linarith [show ‖z‖ ≤ 1 by simpa [Metric.mem_closedBall] using h1]
        · exact Set.mem_singleton_iff.mp hzp
      · rintro rfl; refine ⟨?_, hs⟩
        have hsub : p - (7 / 2 : ℝ) • e₀ = -((1 / 2 : ℝ) • e₀) := by dsimp [p]; ext i; simp; ring
        rw [hsub, norm_neg, norm_smul, Real.norm_of_nonneg (by norm_num), he₀_norm, mul_one]

/-- Counterexample showing that literal inside $r$-rolling via $\overline{S^c}$
(`IsInsideRolling`) — even combined with `IsOutsideRolling` — does not imply standardness: for
every $d \ge 1$, $S = \overline{B}(0, 1) \cup \{3 e_0\} \subseteq \mathbb{R}^d$ is compact with
$0 < \mu(S) < \infty$, satisfies both `IsInsideRolling S (1 / 2)` and `IsOutsideRolling S (1 / 2)`,
yet fails `IsStandardWith S volume` and fails
`IsStandardWith S ((volume S)⁻¹ • volume.restrict S)`. -/
theorem exists_isInsideRolling_not_isStandardWith [NeZero d] :
    ∃ S : Set (EuclideanSpace ℝ (Fin d)),
      IsCompact S ∧ 0 < volume S ∧ volume S < ⊤ ∧
        IsInsideRolling S (1 / 2) ∧ IsOutsideRolling S (1 / 2) ∧
        ¬ IsStandardWith S volume ∧
        ¬ IsStandardWith S ((volume S)⁻¹ • volume.restrict S) := by
  let S := ballWithIsolatedPoint d
  let e₀ : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single 0 1
  have he₀_norm : ‖e₀‖ = 1 := by simp [e₀, PiLp.norm_single]
  let p : EuclideanSpace ℝ (Fin d) := (3 : ℝ) • e₀
  have hp_norm : ‖p‖ = 3 := by
    dsimp [p]; rw [norm_smul, Real.norm_of_nonneg (by norm_num), he₀_norm, mul_one]
  have hS_compact : IsCompact S := (isCompact_closedBall 0 1).union isCompact_singleton
  have hvol_pos : 0 < volume S :=
    (Metric.measure_ball_pos volume (0 : EuclideanSpace ℝ (Fin d)) zero_lt_one).trans_le
      (measure_mono (Metric.ball_subset_closedBall.trans Set.subset_union_left))
  have hp_iso : ∀ {ε : ℝ}, 0 < ε → ε ≤ 1 → Metric.closedBall p ε ∩ S = {p} := by
    intro ε hε_pos hε1
    ext z
    simp only [Set.mem_inter_iff, Metric.mem_closedBall, dist_eq_norm, Set.mem_singleton_iff]
    refine ⟨fun ⟨hz_cb, hz_mem⟩ ↦ ?_, ?_⟩
    · rcases hz_mem with h1 | hzp
      · have hz_le1 : ‖z‖ ≤ 1 := by simpa [Metric.mem_closedBall] using h1
        have htri := norm_le_norm_sub_add p z
        rw [hp_norm, norm_sub_rev] at htri; linarith
      · exact Set.mem_singleton_iff.mp hzp
    · rintro rfl; rw [sub_self, norm_zero]; exact ⟨hε_pos.le, Or.inr rfl⟩
  have hp_vol_zero : volume ({p} : Set (EuclideanSpace ℝ (Fin d))) = 0 := by
    rw [← Metric.closedBall_zero, volume_closedBall_euclidean p le_rfl, zero_pow (NeZero.ne d),
      zero_mul, ENNReal.ofReal_zero]
  have hnot_std : ∀ {ν : Measure (EuclideanSpace ℝ (Fin d))},
      ν {p} = 0 → ¬ IsStandardWith S ν := by
    intro ν hν0 hstd
    rcases isStandardWith_iff.mp hstd with ⟨_, lam, hlam, δ, hδ, hbound⟩
    set ε : ℝ := min lam 1
    have hε_pos : 0 < ε := lt_min hlam zero_lt_one
    have hle := hbound p (Or.inr rfl) ε hε_pos (min_le_left _ _)
    rw [hp_iso hε_pos (min_le_right _ _), hν0, volume_closedBall_euclidean p hε_pos.le,
      ← ENNReal.ofReal_mul hδ.le, nonpos_iff_eq_zero, ENNReal.ofReal_eq_zero] at hle
    have hpos : 0 < δ * (ε ^ d * unitBallVol d) :=
      mul_pos hδ (mul_pos (pow_pos hε_pos d) (unitBallVol_pos d))
    linarith
  refine ⟨S, hS_compact, hvol_pos, hS_compact.measure_lt_top,
    isInsideRolling_ballWithIsolatedPoint, isOutsideRolling_ballWithIsolatedPoint,
    hnot_std hp_vol_zero, hnot_std ?_⟩
  rw [smul_apply, smul_eq_mul, Measure.restrict_apply (measurableSet_singleton p),
    Set.inter_eq_left.mpr (Set.singleton_subset_iff.mpr (Or.inr rfl)), hp_vol_zero, mul_zero]

end Counterexamples

end Papers.arxiv_2306_16295
