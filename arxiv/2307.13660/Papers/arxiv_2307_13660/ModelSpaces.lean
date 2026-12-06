module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vladyslav Oles, "Computing the
   Gromov--Hausdorff distance using gradient methods", arXiv:2307.13660 (v1),
   https://arxiv.org/abs/2307.13660. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Topology.MetricSpace.Correspondence
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Epsilon-Net Stability and Model Space Bounds for $S^1$ and $H^2$

This module formalizes the sharp $\varepsilon$-net Gromov--Hausdorff stability inequality
$|d_{\mathrm{GH}}(X, Y) - d_{\mathrm{GH}}(X_\varepsilon, Y_\varepsilon)| \le \varepsilon$, the
geodesic/ambient sphere and hemisphere models (`UnitCircle2`, `UnitSphere3`, `ClosedHemisphere3`,
`OpenHemisphere3`, `HelmetSphere3`), their zero-distance closure equivalence, and the spherical
grid covering-radius bounds for $d_{\mathrm{GH}}(S^1, H^2)$ from Section 4.2 of
Vladyslav Oles, *Computing the Gromov--Hausdorff distance using gradient methods*
(`arXiv:2307.13660v1`), using standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `Papers.arxiv_2307_13660.abs_ghDist_sub_ghDist_net_le`: sharp $\varepsilon$-net stability
  $|d_{\mathrm{GH}}(X, Y) - d_{\mathrm{GH}}(s, t)| \le \varepsilon$ for $\varepsilon$-covers
  $s \subseteq X$, $t \subseteq Y$.
- `Papers.arxiv_2307_13660.UnitCircle2`, `Papers.arxiv_2307_13660.UnitSphere3`,
  `Papers.arxiv_2307_13660.ClosedHemisphere3`, `Papers.arxiv_2307_13660.OpenHemisphere3`,
  `Papers.arxiv_2307_13660.HelmetSphere3`: the unit circle $S^1 \subset \mathbb{R}^2$ and the
  closed, open, and helmet upper hemispheres of $S^2 \subset \mathbb{R}^3$.
- `Papers.arxiv_2307_13660.correspondenceEGHDist_openHemisphere3_closedHemisphere3`,
  `Papers.arxiv_2307_13660.correspondenceEGHDist_helmetSphere3_closedHemisphere3`: zero
  extended Gromov--Hausdorff distance between the open, helmet, and closed hemispheres.
- `Papers.arxiv_2307_13660.spherePoint`,
  `Papers.arxiv_2307_13660.hemisphere_polar_dist_sq`,
  `Papers.arxiv_2307_13660.hemisphere_azimuthal_dist_sq`,
  `Papers.arxiv_2307_13660.hemisphere_inner_le`,
  `Papers.arxiv_2307_13660.hemisphere_grid_dist_sq_le`,
  `Papers.arxiv_2307_13660.ghDist_circle_hemisphere_le_of_net_bound`: spherical grid covering
  estimates and upper bounds on $d_{\mathrm{GH}}(S^1, H^2)$ across all three hemisphere variants.

## Source correspondence

In `sections/4_numerical.tex`:
- Sharp $\varepsilon$-net stability: `abs_ghDist_sub_ghDist_net_le`.
- Model spaces and density equivalence: `UnitCircle2`, `UnitSphere3`, `ClosedHemisphere3`,
  `OpenHemisphere3`, `HelmetSphere3`, `closure_openHemisphere3_eq`, `closure_helmetSphere3_eq`,
  `correspondenceEGHDist_openHemisphere3_closedHemisphere3`,
  `correspondenceEGHDist_helmetSphere3_closedHemisphere3`.
- Spherical grid covering estimates and $d_{\mathrm{GH}}(S^1, H^2)$ upper bounds: `spherePoint`,
  `hemisphere_polar_dist_sq`, `hemisphere_azimuthal_dist_sq`, `hemisphere_inner_le`,
  `hemisphere_grid_dist_sq_le`, `ghDist_circle_hemisphere_le_of_net_bound`,
  `correspondenceEGHDist_circle_openHemisphere_le_of_net_bound`,
  `correspondenceEGHDist_circle_helmetSphere_le_of_net_bound`.

## Formalization Notes

In `sections/4_numerical.tex` (lines 71–79), the derivation equates
$|\cos\angle\mathbf{x}\mathbf{y}\mathbf{z}|$ with $|\langle \mathbf{x} - \mathbf{y},
\mathbf{y} - \mathbf{z}\rangle|$, writes $\cos(\varphi - \varphi_j(\theta_i))$ instead of
$1 - \cos(\varphi - \varphi_j(\theta_i))$ in the inner product, and multiplies the resulting
bound by $\|\mathbf{x} - \mathbf{y}\|\|\mathbf{y} - \mathbf{z}\|$ in the law-of-cosines
expansion; `hemisphere_inner_le` and `hemisphere_grid_dist_sq_le` formalize the exact
trigonometric bounds. See `Papers/arxiv_2307_13660/Errata.lean` and
`README.md#formalization-notes`.
-/

public section

open Filter Metric Set
open scoped Matrix ENNReal NNReal

namespace Papers.arxiv_2307_13660

/-! ### Section 4.2: Sharp Epsilon-Net Stability and Hemisphere Covering Radius -/

section ModelSpaces

/-- Sharp $\varepsilon$-net stability of the Gromov--Hausdorff distance (Section 4.2): if
$s \subseteq X$ and $t \subseteq Y$ are $\varepsilon$-covers of `Set.univ`, then
$$|d_{\mathrm{GH}}(X, Y) - d_{\mathrm{GH}}(s, t)| \le \varepsilon.$$ -/
theorem abs_ghDist_sub_ghDist_net_le {X Y : Type*} [MetricSpace X] [MetricSpace Y]
    [CompactSpace X] [CompactSpace Y] [Nonempty X] [Nonempty Y]
    {ε : ℝ} (hε : 0 ≤ ε) {s : Set X} {t : Set Y}
    [CompactSpace s] [CompactSpace t] [Nonempty s] [Nonempty t]
    (hs : Metric.IsCover (⟨ε, hε⟩ : ℝ≥0) Set.univ s)
    (ht : Metric.IsCover (⟨ε, hε⟩ : ℝ≥0) Set.univ t) :
    |GromovHausdorff.ghDist X Y - GromovHausdorff.ghDist s t| ≤ ε := by
  classical
  have hexX : ∀ x : X, ∃ a : s, dist x a.1 ≤ ε := by
    intro x
    by_cases hx : x ∈ s
    · exact ⟨⟨x, hx⟩, by simp [hε]⟩
    · have hcov := hs.subset_iUnion_closedBall (Set.mem_univ x)
      simp only [Set.mem_iUnion, mem_closedBall, exists_prop] at hcov
      obtain ⟨a, has, hxa⟩ := hcov
      exact ⟨⟨a, has⟩, hxa⟩
  have hexY : ∀ y : Y, ∃ b : t, dist y b.1 ≤ ε := by
    intro y
    by_cases hy : y ∈ t
    · exact ⟨⟨y, hy⟩, by simp [hε]⟩
    · have hcov := ht.subset_iUnion_closedBall (Set.mem_univ y)
      simp only [Set.mem_iUnion, mem_closedBall, exists_prop] at hcov
      obtain ⟨b, hbt, hyb⟩ := hcov
      exact ⟨⟨b, hbt⟩, hyb⟩
  let πX : X → s := fun x ↦ if hx : x ∈ s then ⟨x, hx⟩ else Classical.choose (hexX x)
  let πY : Y → t := fun y ↦ if hy : y ∈ t then ⟨y, hy⟩ else Classical.choose (hexY y)
  have hπX_dist : ∀ x : X, dist x (πX x).1 ≤ ε := by
    intro x; dsimp [πX]; split_ifs with hx
    · simp [hε]
    · exact Classical.choose_spec (hexX x)
  have hπY_dist : ∀ y : Y, dist y (πY y).1 ≤ ε := by
    intro y; dsimp [πY]; split_ifs with hy
    · simp [hε]
    · exact Classical.choose_spec (hexY y)
  have hπX_mem : ∀ a : s, πX a.1 = a := by
    intro a; dsimp [πX]; split_ifs with h
    · rfl
    · exact absurd a.2 h
  have hπY_mem : ∀ b : t, πY b.1 = b := by
    intro b; dsimp [πY]; split_ifs with h
    · rfl
    · exact absurd b.2 h
  have hXY_le : GromovHausdorff.ghDist X Y ≤ GromovHausdorff.ghDist s t + ε := by
    let R₀ := GromovHausdorff.optimalCorrespondence s t
    have hR₀ : Metric.IsCorrespondence R₀ :=
      GromovHausdorff.isCorrespondence_optimalCorrespondence s t
    have hfin₀ : Metric.edistortion R₀ ≠ ⊤ := Metric.edistortion_ne_top_of_boundedSpace R₀
    have hdis₀ : Metric.distortion R₀ = 2 * GromovHausdorff.ghDist s t :=
      GromovHausdorff.distortion_optimalCorrespondence s t
    let R : Set (X × Y) := {p | (πX p.1, πY p.2) ∈ R₀ ∧ (p.1 ∈ s ∨ p.2 ∈ t)}
    have hR : Metric.IsCorrespondence R := by
      refine ⟨fun x ↦ ?_, fun y ↦ ?_⟩
      · obtain ⟨b, hb⟩ := hR₀.exists_right (πX x)
        exact ⟨b.1, by simpa [R, hπY_mem b] using hb, Or.inr b.2⟩
      · obtain ⟨a, ha⟩ := hR₀.exists_left (πY y)
        exact ⟨a.1, by simpa [R, hπX_mem a] using ha, Or.inl a.2⟩
    have hpt_sum : ∀ p ∈ R, dist p.1 (πX p.1).1 + dist p.2 (πY p.2).1 ≤ ε := by
      rintro ⟨x, y⟩ ⟨_, hx | hy⟩
      · have h0 : dist x (πX x).1 = 0 := by rw [hπX_mem ⟨x, hx⟩, dist_self]
        linarith [hπY_dist y]
      · have h0 : dist y (πY y).1 = 0 := by rw [hπY_mem ⟨y, hy⟩, dist_self]
        linarith [hπX_dist x]
    have hdis_R : Metric.distortion R ≤ 2 * GromovHausdorff.ghDist s t + 2 * ε := by
      rw [Metric.distortion_def]
      refine ENNReal.toReal_le_of_le_ofReal
        (by have := Metric.distortion_nonneg (R := R₀); linarith) ?_
      rw [Metric.edistortion_le_iff]
      rintro ⟨x₁, y₁⟩ hp₁ ⟨x₂, y₂⟩ hp₂
      rw [edist_dist, Real.dist_eq]
      apply ENNReal.ofReal_le_ofReal
      have hmid : |dist (πX x₁) (πX x₂) - dist (πY y₁) (πY y₂)| ≤ Metric.distortion R₀ :=
        Metric.abs_dist_sub_le_distortion hfin₀ hp₁.1 hp₂.1
      rw [Subtype.dist_eq, Subtype.dist_eq, abs_sub_le_iff] at hmid
      have hs₁ := hpt_sum (x₁, y₁) hp₁
      have hs₂ := hpt_sum (x₂, y₂) hp₂
      rw [abs_sub_le_iff]
      constructor
      · linarith [dist_triangle4 x₁ (πX x₁).1 (πX x₂).1 x₂, dist_comm (πX x₂).1 x₂,
          dist_triangle4 (πY y₁).1 y₁ y₂ (πY y₂).1, dist_comm (πY y₁).1 y₁]
      · linarith [dist_triangle4 y₁ (πY y₁).1 (πY y₂).1 y₂, dist_comm (πY y₂).1 y₂,
          dist_triangle4 (πX x₁).1 x₁ x₂ (πX x₂).1, dist_comm (πX x₁).1 x₁]
    linarith [GromovHausdorff.ghDist_le_half_distortion hR]
  have hst_le : GromovHausdorff.ghDist s t ≤ GromovHausdorff.ghDist X Y + ε := by
    let R₁ := GromovHausdorff.optimalCorrespondence X Y
    have hR₁ : Metric.IsCorrespondence R₁ :=
      GromovHausdorff.isCorrespondence_optimalCorrespondence X Y
    have hfin₁ : Metric.edistortion R₁ ≠ ⊤ := Metric.edistortion_ne_top_of_boundedSpace R₁
    have hdis₁ : Metric.distortion R₁ = 2 * GromovHausdorff.ghDist X Y :=
      GromovHausdorff.distortion_optimalCorrespondence X Y
    let Rst : Set (s × t) :=
      {q | (∃ y : Y, (q.1.1, y) ∈ R₁ ∧ q.2 = πY y) ∨
           (∃ x : X, (x, q.2.1) ∈ R₁ ∧ q.1 = πX x)}
    have hRst : Metric.IsCorrespondence Rst := by
      refine ⟨fun a ↦ ?_, fun b ↦ ?_⟩
      · obtain ⟨y, hy⟩ := hR₁.exists_right a.1
        exact ⟨πY y, Or.inl ⟨y, hy, rfl⟩⟩
      · obtain ⟨x, hx⟩ := hR₁.exists_left b.1
        exact ⟨πX x, Or.inr ⟨x, hx, rfl⟩⟩
    have hex_near : ∀ q ∈ Rst, ∃ p ∈ R₁, dist q.1.1 p.1 + dist q.2.1 p.2 ≤ ε := by
      rintro ⟨a, b⟩ (⟨y, hy, rfl⟩ | ⟨x, hx, rfl⟩)
      · refine ⟨(a.1, y), hy, ?_⟩
        rw [dist_self, zero_add, dist_comm]
        exact hπY_dist y
      · refine ⟨(x, b.1), hx, ?_⟩
        rw [dist_self, add_zero, dist_comm]
        exact hπX_dist x
    have hdis_Rst : Metric.distortion Rst ≤ 2 * GromovHausdorff.ghDist X Y + 2 * ε := by
      rw [Metric.distortion_def]
      refine ENNReal.toReal_le_of_le_ofReal
        (by have := Metric.distortion_nonneg (R := R₁); linarith) ?_
      rw [Metric.edistortion_le_iff]
      rintro ⟨a₁, b₁⟩ hq₁ ⟨a₂, b₂⟩ hq₂
      rw [edist_dist, Real.dist_eq, Subtype.dist_eq, Subtype.dist_eq]
      apply ENNReal.ofReal_le_ofReal
      obtain ⟨⟨x₁, y₁⟩, hp₁, hn₁⟩ := hex_near (a₁, b₁) hq₁
      obtain ⟨⟨x₂, y₂⟩, hp₂, hn₂⟩ := hex_near (a₂, b₂) hq₂
      have hmid : |dist x₁ x₂ - dist y₁ y₂| ≤ Metric.distortion R₁ :=
        Metric.abs_dist_sub_le_distortion hfin₁ hp₁ hp₂
      rw [abs_sub_le_iff] at hmid ⊢
      constructor
      · linarith [dist_triangle4 a₁.1 x₁ x₂ a₂.1, dist_comm x₂ a₂.1,
          dist_triangle4 y₁ b₁.1 b₂.1 y₂, dist_comm y₁ b₁.1]
      · linarith [dist_triangle4 b₁.1 y₁ y₂ b₂.1, dist_comm y₂ b₂.1,
          dist_triangle4 x₁ a₁.1 a₂.1 x₂, dist_comm x₁ a₁.1]
    linarith [GromovHausdorff.ghDist_le_half_distortion hRst]
  rw [abs_sub_le_iff]
  exact ⟨by linarith, by linarith⟩

/-- Unit circle $S^1 \subset \mathbb{R}^2$. -/
@[nolint defsWithUnderscore, expose]
noncomputable def UnitCircle2 : Set (EuclideanSpace ℝ (Fin 2)) :=
  Metric.sphere 0 1

/-- Definitional formula for `UnitCircle2`. -/
theorem unitCircle2_def :
    UnitCircle2 = Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 :=
  rfl

/-- Unit sphere $S^2 \subset \mathbb{R}^3$. -/
@[nolint defsWithUnderscore, expose]
noncomputable def UnitSphere3 : Set (EuclideanSpace ℝ (Fin 3)) :=
  Metric.sphere 0 1

/-- Definitional formula for `UnitSphere3`. -/
theorem unitSphere3_def :
    UnitSphere3 = Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
  rfl

/-- Closed upper unit hemisphere $\{x \in S^2 : x_2 \ge 0\} \subset \mathbb{R}^3$. -/
@[nolint defsWithUnderscore, expose]
noncomputable def ClosedHemisphere3 : Set (EuclideanSpace ℝ (Fin 3)) :=
  {x ∈ UnitSphere3 | 0 ≤ x 2}

/-- Definitional formula for `ClosedHemisphere3`. -/
theorem closedHemisphere3_def :
    ClosedHemisphere3 = {x ∈ UnitSphere3 | 0 ≤ x 2} :=
  rfl

/-- Open upper unit hemisphere $\{x \in S^2 : x_2 > 0\} \subset \mathbb{R}^3$. -/
@[nolint defsWithUnderscore, expose]
noncomputable def OpenHemisphere3 : Set (EuclideanSpace ℝ (Fin 3)) :=
  {x ∈ UnitSphere3 | 0 < x 2}

/-- Definitional formula for `OpenHemisphere3`. -/
theorem openHemisphere3_def :
    OpenHemisphere3 = {x ∈ UnitSphere3 | 0 < x 2} :=
  rfl

/-- Lim--Mémoli--Okutan "helmet" of $S^2$: the open upper hemisphere together with the half-equator
$\varphi \in [0, \pi)$ where $x_1 > 0$ or $(x_1 = 0 \land x_0 > 0)$. -/
@[nolint defsWithUnderscore, expose]
noncomputable def HelmetSphere3 : Set (EuclideanSpace ℝ (Fin 3)) :=
  {x ∈ UnitSphere3 | 0 < x 2 ∨ (x 2 = 0 ∧ (0 < x 1 ∨ (x 1 = 0 ∧ 0 < x 0)))}

/-- Definitional formula for `HelmetSphere3`. -/
theorem helmetSphere3_def :
    HelmetSphere3 =
      {x ∈ UnitSphere3 | 0 < x 2 ∨ (x 2 = 0 ∧ (0 < x 1 ∨ (x 1 = 0 ∧ 0 < x 0)))} :=
  rfl

/-- Spherical parameterization $(\sin\theta\cos\varphi, \sin\theta\sin\varphi, \cos\theta) \in
\mathbb{R}^3$ on `EuclideanSpace ℝ (Fin 3)`. -/
@[nolint defsWithUnderscore, expose]
noncomputable def spherePoint (θ φ : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![Real.sin θ * Real.cos φ, Real.sin θ * Real.sin φ, Real.cos θ]

/-- Definitional formula for `spherePoint`. -/
theorem spherePoint_def (θ φ : ℝ) :
    spherePoint θ φ =
      WithLp.toLp 2 ![Real.sin θ * Real.cos φ, Real.sin θ * Real.sin φ, Real.cos θ] :=
  rfl

@[simp]
theorem spherePoint_zero (θ φ : ℝ) : spherePoint θ φ 0 = Real.sin θ * Real.cos φ := rfl

@[simp]
theorem spherePoint_one (θ φ : ℝ) : spherePoint θ φ 1 = Real.sin θ * Real.sin φ := rfl

@[simp]
theorem spherePoint_two (θ φ : ℝ) : spherePoint θ φ 2 = Real.cos θ := rfl

/-- Every `spherePoint θ φ` lies on the unit sphere $S^2 \subset \mathbb{R}^3$. -/
theorem spherePoint_mem_unitSphere3 (θ φ : ℝ) : spherePoint θ φ ∈ UnitSphere3 := by
  rw [unitSphere3_def, mem_sphere_zero_iff_norm]
  have hsq : ‖spherePoint θ φ‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp only [Fin.sum_univ_three, spherePoint_zero, spherePoint_one, spherePoint_two,
      Real.norm_eq_abs, sq_abs]
    calc (Real.sin θ * Real.cos φ) ^ 2 + (Real.sin θ * Real.sin φ) ^ 2 + Real.cos θ ^ 2
        = Real.sin θ ^ 2 * (Real.cos φ ^ 2 + Real.sin φ ^ 2) + Real.cos θ ^ 2 := by ring
      _ = Real.sin θ ^ 2 * 1 + Real.cos θ ^ 2 := by rw [Real.cos_sq_add_sin_sq]
      _ = 1 := by rw [mul_one, Real.sin_sq_add_cos_sq]
  nlinarith [norm_nonneg (spherePoint θ φ)]

/-- For $\theta \in [0, \pi / 2]$, `spherePoint θ φ` lies in `ClosedHemisphere3`. -/
theorem spherePoint_mem_closedHemisphere3 {θ : ℝ} (hθ0 : 0 ≤ θ) (hθpi : θ ≤ Real.pi / 2) (φ : ℝ) :
    spherePoint θ φ ∈ ClosedHemisphere3 :=
  ⟨spherePoint_mem_unitSphere3 θ φ, Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], hθpi⟩⟩

/-- For $\theta \in [0, \pi / 2)$, `spherePoint θ φ` lies in `OpenHemisphere3`. -/
theorem spherePoint_mem_openHemisphere3 {θ : ℝ} (hθ0 : 0 ≤ θ) (hθpi : θ < Real.pi / 2) (φ : ℝ) :
    spherePoint θ φ ∈ OpenHemisphere3 :=
  ⟨spherePoint_mem_unitSphere3 θ φ,
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hθpi⟩⟩

/-- For $\theta \in [0, \pi / 2)$ or $(\theta = \pi / 2 \land \varphi \in [0, \pi))$,
`spherePoint θ φ` lies in `HelmetSphere3`. -/
theorem spherePoint_mem_helmetSphere3 {θ φ : ℝ} (hθ0 : 0 ≤ θ) (hθpi : θ ≤ Real.pi / 2)
    (heq : θ = Real.pi / 2 → 0 ≤ φ ∧ φ < Real.pi) :
    spherePoint θ φ ∈ HelmetSphere3 := by
  refine ⟨spherePoint_mem_unitSphere3 θ φ, ?_⟩
  rcases lt_or_eq_of_le hθpi with hlt | rfl
  · exact Or.inl (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hlt⟩)
  · right
    refine ⟨by simp, ?_⟩
    obtain ⟨hφ0, hφpi⟩ := heq rfl
    rcases eq_or_lt_of_le hφ0 with rfl | hφpos
    · right; simp
    · left; simp [Real.sin_pos_of_pos_of_lt_pi hφpos hφpi]

scoped instance : Nonempty UnitCircle2 :=
  ⟨⟨WithLp.toLp 2 ![1, 0], by
    rw [unitCircle2_def, mem_sphere_zero_iff_norm]
    have hsq : ‖(WithLp.toLp 2 ![1, 0] : EuclideanSpace ℝ (Fin 2))‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq]; simp [Fin.sum_univ_two]
    nlinarith [norm_nonneg (WithLp.toLp 2 ![1, 0] : EuclideanSpace ℝ (Fin 2))]⟩⟩

scoped instance : Nonempty ClosedHemisphere3 :=
  ⟨⟨spherePoint 0 0, spherePoint_mem_closedHemisphere3 le_rfl (by positivity) 0⟩⟩

scoped instance : Nonempty OpenHemisphere3 :=
  ⟨⟨spherePoint 0 0, spherePoint_mem_openHemisphere3 le_rfl Real.pi_div_two_pos 0⟩⟩

scoped instance : Nonempty HelmetSphere3 :=
  ⟨⟨spherePoint 0 0, spherePoint_mem_helmetSphere3 le_rfl (by positivity)
    (fun h ↦ absurd h Real.pi_div_two_pos.ne)⟩⟩

scoped instance : CompactSpace UnitCircle2 :=
  isCompact_iff_compactSpace.mp (isCompact_sphere (0 : EuclideanSpace ℝ (Fin 2)) 1)

private theorem isClosed_closedHemisphere3 : IsClosed ClosedHemisphere3 :=
  (isClosed_sphere (x := (0 : EuclideanSpace ℝ (Fin 3)))).inter
    (isClosed_le continuous_const (PiLp.continuous_apply 2 (fun _ : Fin 3 ↦ ℝ) 2))

scoped instance : CompactSpace ClosedHemisphere3 :=
  isCompact_iff_compactSpace.mp
    ((isCompact_sphere (0 : EuclideanSpace ℝ (Fin 3)) 1).of_isClosed_subset
      isClosed_closedHemisphere3 (fun _ h ↦ h.1))

/-- The topological closure of `OpenHemisphere3` in $\mathbb{R}^3$ is `ClosedHemisphere3`. -/
theorem closure_openHemisphere3_eq : closure OpenHemisphere3 = ClosedHemisphere3 := by
  refine le_antisymm (isClosed_closedHemisphere3.closure_subset_iff.mpr fun _ h ↦ ⟨h.1, h.2.le⟩) ?_
  intro x hx
  rcases eq_or_lt_of_le hx.2 with hx0 | hxpos
  · rw [Metric.mem_closure_iff]
    intro ε hε
    let t : ℝ := min (1 / 2) (ε / 3)
    have ht_pos : 0 < t := lt_min (by norm_num) (by linarith)
    let e₂ : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![0, 0, 1]
    have he₂_0 : e₂ 0 = 0 := rfl
    have he₂_1 : e₂ 1 = 0 := rfl
    have he₂_2 : e₂ 2 = 1 := rfl
    let r : ℝ := Real.sqrt (1 + t ^ 2)
    have hr_pos : 0 < r := Real.sqrt_pos.mpr (by positivity)
    let y : EuclideanSpace ℝ (Fin 3) := (1 / r) • (x + t • e₂)
    have hx_norm : ‖x‖ = 1 := mem_sphere_zero_iff_norm.mp hx.1
    have hy_norm_sq : ‖x + t • e₂‖ ^ 2 = 1 + t ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      have hx_sq : ‖x‖ ^ 2 = 1 := by rw [hx_norm]; ring
      rw [EuclideanSpace.norm_sq_eq] at hx_sq
      simp only [Fin.sum_univ_three, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
        Real.norm_eq_abs, sq_abs, he₂_0, he₂_1, he₂_2] at hx_sq ⊢
      nlinarith
    have hy_mem : y ∈ OpenHemisphere3 := by
      refine ⟨?_, ?_⟩
      · rw [unitSphere3_def, mem_sphere_zero_iff_norm]
        have hy_sq : ‖y‖ ^ 2 = 1 := by
          dsimp [y]
          rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, hy_norm_sq, one_div, inv_pow,
            Real.sq_sqrt (by positivity)]
          field_simp [(show 1 + t ^ 2 ≠ 0 by positivity)]
        nlinarith [norm_nonneg y]
      · have hy2 : y 2 = (1 / r) * t := by
          simp [y, PiLp.smul_apply, PiLp.add_apply, he₂_2, ← hx0]
        rw [hy2]
        exact mul_pos (one_div_pos.mpr hr_pos) ht_pos
    refine ⟨y, hy_mem, ?_⟩
    rw [dist_eq_norm]
    have hdiff : x - y = (1 - 1 / r) • x - (t / r) • e₂ := by
      ext i
      simp only [y, PiLp.sub_apply, PiLp.smul_apply, PiLp.add_apply, smul_eq_mul]
      ring
    have he₂_norm : ‖e₂‖ = 1 := by
      have hsq : ‖e₂‖ ^ 2 = 1 := by
        rw [EuclideanSpace.norm_sq_eq]; simp [Fin.sum_univ_three, he₂_0, he₂_1, he₂_2]
      nlinarith [norm_nonneg e₂]
    have hr_ge : 1 ≤ r := Real.one_le_sqrt.mpr (by linarith [sq_nonneg t])
    have hr_le : r ≤ 1 + t := by
      rw [← Real.sqrt_sq (by linarith : 0 ≤ 1 + t)]
      exact Real.sqrt_le_sqrt (by nlinarith)
    have h1r : |1 - 1 / r| ≤ t := by
      have h1r_nn : 0 ≤ 1 - 1 / r := sub_nonneg.mpr ((div_le_one hr_pos).mpr hr_ge)
      rw [abs_of_nonneg h1r_nn]
      have hmul : (1 - 1 / r) * r ≤ t * r := by
        have h1 : (1 - 1 / r) * r = r - 1 := by field_simp [hr_pos.ne']
        nlinarith
      exact le_of_mul_le_mul_right hmul hr_pos
    have htr : |t / r| ≤ t := by
      rw [abs_of_nonneg (by positivity), div_le_iff₀ hr_pos]
      nlinarith
    have ht_le : t ≤ ε / 3 := min_le_right _ _
    calc ‖x - y‖
        = ‖(1 - 1 / r) • x - (t / r) • e₂‖ := by rw [hdiff]
      _ ≤ ‖(1 - 1 / r) • x‖ + ‖(t / r) • e₂‖ := norm_sub_le _ _
      _ = |1 - 1 / r| * ‖x‖ + |t / r| * ‖e₂‖ := by
          rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
      _ ≤ t * 1 + t * 1 := by rw [hx_norm, he₂_norm]; linarith
      _ < ε := by linarith
  · exact subset_closure ⟨hx.1, hxpos⟩

/-- The topological closure of `HelmetSphere3` in $\mathbb{R}^3$ is `ClosedHemisphere3`. -/
theorem closure_helmetSphere3_eq : closure HelmetSphere3 = ClosedHemisphere3 := by
  refine le_antisymm (isClosed_closedHemisphere3.closure_subset_iff.mpr fun _ h ↦ ⟨h.1, ?_⟩) ?_
  · rcases h.2 with hpos | ⟨h0, _⟩
    · exact hpos.le
    · exact h0.ge
  · rw [← closure_openHemisphere3_eq]
    exact closure_mono fun _ h ↦ ⟨h.1, Or.inl h.2⟩

private theorem correspondenceEGHDist_dense_subset_eq_zero {α : Type*} [PseudoMetricSpace α]
    {A B : Set α} [Nonempty A] (hB_bdd : Bornology.IsBounded B)
    (hAB : A ⊆ B) (hdense : B ⊆ closure A) :
    Metric.correspondenceEGHDist A B = 0 := by
  have : Nonempty B := ⟨⟨(Classical.arbitrary A).1, hAB (Classical.arbitrary A).2⟩⟩
  have hA_bdd : Bornology.IsBounded A := hB_bdd.subset hAB
  have htoReal : (Metric.correspondenceEGHDist A B).toReal = 0 := by
    refine le_antisymm (le_of_forall_pos_le_add fun ε hε ↦ ?_) ENNReal.toReal_nonneg
    rw [zero_add]
    let S : Set B := {b | b.1 ∈ A}
    have hcover : Metric.IsCover (⟨ε, hε.le⟩ : ℝ≥0) Set.univ S := by
      intro b _
      obtain ⟨a, haA, hba⟩ := Metric.mem_closure_iff.mp (hdense b.2) ε hε
      refine ⟨⟨a, hAB haA⟩, haA, ?_⟩
      rw [Set.mem_ofPred_eq]
      dsimp only
      rw [edist_dist, Subtype.dist_eq]
      dsimp only [Subtype.coe_mk]
      exact (ENNReal.ofReal_le_ofReal hba.le).trans_eq
        (ENNReal.ofReal_coe_nnreal (p := ⟨ε, hε.le⟩))
    have heq_type : Metric.correspondenceEGHDist S B = Metric.correspondenceEGHDist A B := by
      let e : S ≃ᵢ A :=
        { toEquiv :=
            { toFun := fun s ↦ ⟨s.1.1, s.2⟩
              invFun := fun a ↦ ⟨⟨a.1, hAB a.2⟩, a.2⟩
              left_inv := fun _ ↦ rfl
              right_inv := fun _ ↦ rfl }
          isometry_toFun := Isometry.of_dist_eq fun _ _ ↦ rfl }
      refine le_antisymm ?_ ?_
      · rw [Metric.correspondenceEGHDist_def, Metric.correspondenceEGHDist_def,
          ENNReal.div_le_iff two_ne_zero ENNReal.ofNat_ne_top,
          ENNReal.div_mul_cancel two_ne_zero ENNReal.ofNat_ne_top]
        refine le_iInf₂ fun R hR ↦ ?_
        let R' : Set (S × B) := {p | (e p.1, p.2) ∈ R}
        have hR' : Metric.IsCorrespondence R' :=
          ⟨fun s ↦ by obtain ⟨b, hb⟩ := hR.exists_right (e s); exact ⟨b, hb⟩,
           fun b ↦ by obtain ⟨a, ha⟩ := hR.exists_left b; exact ⟨e.symm a, by simpa [R'] using ha⟩⟩
        calc ⨅ (R₀ : Set (S × B)) (_ : Metric.IsCorrespondence R₀), Metric.edistortion R₀
            ≤ Metric.edistortion R' := iInf₂_le R' hR'
          _ ≤ Metric.edistortion R := by
              rw [Metric.edistortion_le_iff]
              exact fun _ hp _ hq ↦ Metric.edist_dist_le_edistortion (R := R) hp hq
      · rw [Metric.correspondenceEGHDist_def, Metric.correspondenceEGHDist_def,
          ENNReal.div_le_iff two_ne_zero ENNReal.ofNat_ne_top,
          ENNReal.div_mul_cancel two_ne_zero ENNReal.ofNat_ne_top]
        refine le_iInf₂ fun R hR ↦ ?_
        let R' : Set (A × B) := {p | (e.symm p.1, p.2) ∈ R}
        have hR' : Metric.IsCorrespondence R' :=
          ⟨fun a ↦ by obtain ⟨b, hb⟩ := hR.exists_right (e.symm a); exact ⟨b, hb⟩,
           fun b ↦ by obtain ⟨s, hs⟩ := hR.exists_left b; exact ⟨e s, by simpa [R'] using hs⟩⟩
        calc ⨅ (R₀ : Set (A × B)) (_ : Metric.IsCorrespondence R₀), Metric.edistortion R₀
            ≤ Metric.edistortion R' := iInf₂_le R' hR'
          _ ≤ Metric.edistortion R := by
              rw [Metric.edistortion_le_iff]
              exact fun _ hp _ hq ↦ Metric.edist_dist_le_edistortion (R := R) hp hq
    rw [← heq_type]
    exact (ENNReal.toReal_mono ENNReal.coe_ne_top
      hcover.correspondenceEGHDist_subtype_le).trans_eq rfl
  have hne : Metric.correspondenceEGHDist A B ≠ ⊤ := by
    rw [Metric.correspondenceEGHDist_def]
    obtain ⟨a₀⟩ := ‹Nonempty A›
    obtain ⟨b₀⟩ := ‹Nonempty B›
    let R₀ : Set (A × B) := Set.univ
    have hR₀ : Metric.IsCorrespondence R₀ := ⟨fun _ ↦ ⟨b₀, trivial⟩, fun _ ↦ ⟨a₀, trivial⟩⟩
    have hed : Metric.edistortion R₀ ≤ ENNReal.ofReal (Metric.diam A + Metric.diam B) := by
      rw [Metric.edistortion_le_iff]
      rintro ⟨a₁, b₁⟩ _ ⟨a₂, b₂⟩ _
      rw [edist_dist, Real.dist_eq]
      apply ENNReal.ofReal_le_ofReal
      have ha : dist a₁ a₂ ≤ Metric.diam A := Metric.dist_le_diam_of_mem hA_bdd a₁.2 a₂.2
      have hb : dist b₁ b₂ ≤ Metric.diam B := Metric.dist_le_diam_of_mem hB_bdd b₁.2 b₂.2
      rw [abs_sub_le_iff]; constructor <;> linarith [dist_nonneg (x := a₁) (y := a₂),
        dist_nonneg (x := b₁) (y := b₂)]
    have htop : ENNReal.ofReal (Metric.diam A + Metric.diam B) / 2 ≠ ⊤ :=
      ne_of_lt (ENNReal.div_lt_top ENNReal.ofReal_ne_top two_ne_zero)
    exact ne_top_of_le_ne_top htop (ENNReal.div_le_div_right ((iInf₂_le R₀ hR₀).trans hed) 2)
  by_contra hne_zero
  have hpos : 0 < Metric.correspondenceEGHDist A B := pos_iff_ne_zero.mpr hne_zero
  exact absurd htoReal (ne_of_gt (ENNReal.toReal_pos hpos.ne' hne))

private theorem isBounded_closedHemisphere3 : Bornology.IsBounded ClosedHemisphere3 :=
  (Metric.isBounded_sphere (x := (0 : EuclideanSpace ℝ (Fin 3))) (r := 1)).subset
    (fun _ h ↦ h.1)

/-- `OpenHemisphere3` and `ClosedHemisphere3` have extended Gromov--Hausdorff distance $0$
(Section 4.2). -/
theorem correspondenceEGHDist_openHemisphere3_closedHemisphere3 :
    Metric.correspondenceEGHDist OpenHemisphere3 ClosedHemisphere3 = 0 :=
  correspondenceEGHDist_dense_subset_eq_zero isBounded_closedHemisphere3
    (fun _ h ↦ ⟨h.1, h.2.le⟩) (by rw [closure_openHemisphere3_eq])

/-- `HelmetSphere3` and `ClosedHemisphere3` have extended Gromov--Hausdorff distance $0$
(Section 4.2). -/
theorem correspondenceEGHDist_helmetSphere3_closedHemisphere3 :
    Metric.correspondenceEGHDist HelmetSphere3 ClosedHemisphere3 = 0 :=
  correspondenceEGHDist_dense_subset_eq_zero isBounded_closedHemisphere3
    (fun _ h ↦ ⟨h.1, by
      rcases h.2 with hpos | ⟨h0, _⟩
      · exact hpos.le
      · exact h0.ge⟩)
    (by rw [closure_helmetSphere3_eq])

private theorem cos_le_cos_of_abs_le {α β : ℝ} (hα : |α| ≤ β) (hβ : β ≤ Real.pi) :
    Real.cos β ≤ Real.cos α := by
  have h1 : Real.cos β ≤ Real.cos |α| :=
    Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg α) hβ hα
  rwa [Real.cos_abs] at h1

/-- Polar step distance bound (Section 4.2): for $\mathbf{x} = (\theta, \varphi)$ and
$\mathbf{y} = (\theta_i, \varphi)$ with $|\theta - \theta_i| \le \delta / 2 \le \pi$,
$\|\mathbf{x} - \mathbf{y}\|^2 = 2(1 - \cos(\theta - \theta_i)) \le 2(1 - \cos(\delta / 2))$. -/
theorem hemisphere_polar_dist_sq {θ θᵢ φ δ : ℝ}
    (hθ : |θ - θᵢ| ≤ δ / 2) (hδ : δ / 2 ≤ Real.pi) :
    ‖spherePoint θ φ - spherePoint θᵢ φ‖ ^ 2 = 2 * (1 - Real.cos (θ - θᵢ)) ∧
      ‖spherePoint θ φ - spherePoint θᵢ φ‖ ^ 2 ≤ 2 * (1 - Real.cos (δ / 2)) := by
  have heq : ‖spherePoint θ φ - spherePoint θᵢ φ‖ ^ 2 = 2 * (1 - Real.cos (θ - θᵢ)) := by
    rw [EuclideanSpace.norm_sq_eq]
    simp only [Fin.sum_univ_three, PiLp.sub_apply, spherePoint_zero, spherePoint_one,
      spherePoint_two, Real.norm_eq_abs, sq_abs]
    calc (Real.sin θ * Real.cos φ - Real.sin θᵢ * Real.cos φ) ^ 2 +
            (Real.sin θ * Real.sin φ - Real.sin θᵢ * Real.sin φ) ^ 2 +
            (Real.cos θ - Real.cos θᵢ) ^ 2
        = (Real.sin θ - Real.sin θᵢ) ^ 2 * (Real.cos φ ^ 2 + Real.sin φ ^ 2) +
            (Real.cos θ - Real.cos θᵢ) ^ 2 := by ring
      _ = (Real.sin θ - Real.sin θᵢ) ^ 2 * 1 + (Real.cos θ - Real.cos θᵢ) ^ 2 := by
          rw [Real.cos_sq_add_sin_sq]
      _ = (Real.sin θ ^ 2 + Real.cos θ ^ 2) + (Real.sin θᵢ ^ 2 + Real.cos θᵢ ^ 2) -
            2 * (Real.cos θ * Real.cos θᵢ + Real.sin θ * Real.sin θᵢ) := by ring
      _ = 1 + 1 - 2 * Real.cos (θ - θᵢ) := by
          rw [Real.sin_sq_add_cos_sq, Real.sin_sq_add_cos_sq, Real.cos_sub]
      _ = 2 * (1 - Real.cos (θ - θᵢ)) := by ring
  refine ⟨heq, ?_⟩
  rw [heq]
  linarith [cos_le_cos_of_abs_le hθ hδ]

/-- Azimuthal step distance bound (Section 4.2): for $\mathbf{y} = (\theta_i, \varphi)$ and
$\mathbf{z} = (\theta_i, \varphi_j)$ with $|\varphi - \varphi_j| \le \delta / (2\sin\theta_i) \le
\pi$ and $0 < \sin\theta_i$,
$\|\mathbf{y} - \mathbf{z}\|^2 = 2\sin^2\theta_i (1 - \cos(\varphi - \varphi_j)) \le
2\sin^2\theta_i (1 - \cos(\delta / (2\sin\theta_i)))$. -/
theorem hemisphere_azimuthal_dist_sq {θᵢ φ φⱼ δ : ℝ}
    (hφ : |φ - φⱼ| ≤ δ / (2 * Real.sin θᵢ)) (hδ : δ / (2 * Real.sin θᵢ) ≤ Real.pi) :
    ‖spherePoint θᵢ φ - spherePoint θᵢ φⱼ‖ ^ 2 =
        2 * Real.sin θᵢ ^ 2 * (1 - Real.cos (φ - φⱼ)) ∧
      ‖spherePoint θᵢ φ - spherePoint θᵢ φⱼ‖ ^ 2 ≤
        2 * Real.sin θᵢ ^ 2 * (1 - Real.cos (δ / (2 * Real.sin θᵢ))) := by
  have heq : ‖spherePoint θᵢ φ - spherePoint θᵢ φⱼ‖ ^ 2 =
      2 * Real.sin θᵢ ^ 2 * (1 - Real.cos (φ - φⱼ)) := by
    rw [EuclideanSpace.norm_sq_eq]
    simp only [Fin.sum_univ_three, PiLp.sub_apply, spherePoint_zero, spherePoint_one,
      spherePoint_two, Real.norm_eq_abs, sq_abs, sub_self, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, add_zero]
    calc (Real.sin θᵢ * Real.cos φ - Real.sin θᵢ * Real.cos φⱼ) ^ 2 +
            (Real.sin θᵢ * Real.sin φ - Real.sin θᵢ * Real.sin φⱼ) ^ 2
        = Real.sin θᵢ ^ 2 * ((Real.cos φ ^ 2 + Real.sin φ ^ 2) +
            (Real.cos φⱼ ^ 2 + Real.sin φⱼ ^ 2) -
            2 * (Real.cos φ * Real.cos φⱼ + Real.sin φ * Real.sin φⱼ)) := by ring
      _ = Real.sin θᵢ ^ 2 * (1 + 1 - 2 * Real.cos (φ - φⱼ)) := by
          rw [Real.cos_sq_add_sin_sq, Real.cos_sq_add_sin_sq, Real.cos_sub]
      _ = 2 * Real.sin θᵢ ^ 2 * (1 - Real.cos (φ - φⱼ)) := by ring
  refine ⟨heq, ?_⟩
  rw [heq]
  have hcos := cos_le_cos_of_abs_le hφ hδ
  have hsq_nn : 0 ≤ 2 * Real.sin θᵢ ^ 2 := by positivity
  exact mul_le_mul_of_nonneg_left (by linarith) hsq_nn

/-- Inner-product bound between the polar and azimuthal steps (Section 4.2):
$|\langle \mathbf{x} - \mathbf{y}, \mathbf{y} - \mathbf{z} \rangle| \le
\sin\theta_i \left(\sin\theta_i (1 - \cos(\delta/2)) + \cos\theta_i \sin(\delta/2)\right)
\left(1 - \cos(\delta / (2\sin\theta_i))\right)$. -/
theorem hemisphere_inner_le {θ θᵢ φ φⱼ δ : ℝ}
    (hθᵢ0 : 0 ≤ θᵢ) (hθᵢpi : θᵢ ≤ Real.pi / 2)
    (hθ : |θ - θᵢ| ≤ δ / 2) (hδ1 : δ / 2 ≤ Real.pi / 2)
    (hφ : |φ - φⱼ| ≤ δ / (2 * Real.sin θᵢ)) (hδ2 : δ / (2 * Real.sin θᵢ) ≤ Real.pi) :
    |@inner ℝ _ _ (spherePoint θ φ - spherePoint θᵢ φ)
        (spherePoint θᵢ φ - spherePoint θᵢ φⱼ)| ≤
      Real.sin θᵢ * (Real.sin θᵢ * (1 - Real.cos (δ / 2)) +
        Real.cos θᵢ * Real.sin (δ / 2)) *
        (1 - Real.cos (δ / (2 * Real.sin θᵢ))) := by
  have hinner_eq : @inner ℝ _ _ (spherePoint θ φ - spherePoint θᵢ φ)
      (spherePoint θᵢ φ - spherePoint θᵢ φⱼ) =
      Real.sin θᵢ * (Real.sin θ - Real.sin θᵢ) * (1 - Real.cos (φ - φⱼ)) := by
    rw [PiLp.inner_apply]
    simp only [Fin.sum_univ_three, PiLp.sub_apply, spherePoint_zero, spherePoint_one,
      spherePoint_two, RCLike.inner_apply, conj_trivial, sub_self]
    calc (Real.sin θᵢ * Real.cos φ - Real.sin θᵢ * Real.cos φⱼ) *
            (Real.sin θ * Real.cos φ - Real.sin θᵢ * Real.cos φ) +
          (Real.sin θᵢ * Real.sin φ - Real.sin θᵢ * Real.sin φⱼ) *
            (Real.sin θ * Real.sin φ - Real.sin θᵢ * Real.sin φ) +
          0 * (Real.cos θ - Real.cos θᵢ)
        = Real.sin θᵢ * (Real.sin θ - Real.sin θᵢ) *
            ((Real.cos φ ^ 2 + Real.sin φ ^ 2) -
              (Real.cos φ * Real.cos φⱼ + Real.sin φ * Real.sin φⱼ)) := by ring
      _ = Real.sin θᵢ * (Real.sin θ - Real.sin θᵢ) * (1 - Real.cos (φ - φⱼ)) := by
          rw [Real.cos_sq_add_sin_sq, Real.cos_sub]
  have hsin_nn : 0 ≤ Real.sin θᵢ := Real.sin_nonneg_of_mem_Icc ⟨hθᵢ0, by linarith [Real.pi_pos]⟩
  have hcos_nn : 0 ≤ Real.cos θᵢ := Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], hθᵢpi⟩
  have h1cos_nn : 0 ≤ 1 - Real.cos (φ - φⱼ) := by linarith [Real.cos_le_one (φ - φⱼ)]
  have hsin_diff : |Real.sin θ - Real.sin θᵢ| ≤
      Real.sin θᵢ * (1 - Real.cos (δ / 2)) + Real.cos θᵢ * Real.sin (δ / 2) := by
    have hdecomp : Real.sin θ - Real.sin θᵢ =
        Real.cos θᵢ * Real.sin (θ - θᵢ) - Real.sin θᵢ * (1 - Real.cos (θ - θᵢ)) := by
      have hadd := Real.sin_add θᵢ (θ - θᵢ)
      rw [add_sub_cancel] at hadd
      linarith
    have habs_sin : |Real.sin (θ - θᵢ)| ≤ Real.sin (δ / 2) := by
      rcases le_total 0 (θ - θᵢ) with h | h
      · have hle : θ - θᵢ ≤ δ / 2 := (abs_of_nonneg h) ▸ hθ
        rw [abs_of_nonneg (Real.sin_nonneg_of_mem_Icc ⟨h, by linarith [Real.pi_pos]⟩)]
        exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos]) hδ1 hle
      · have hle : -(θ - θᵢ) ≤ δ / 2 := (abs_of_nonpos h) ▸ hθ
        have hneg_nn : 0 ≤ -(θ - θᵢ) := neg_nonneg.mpr h
        have hsin_neg : |Real.sin (θ - θᵢ)| = Real.sin (-(θ - θᵢ)) := by
          rw [← abs_neg, ← Real.sin_neg,
            abs_of_nonneg (Real.sin_nonneg_of_mem_Icc ⟨hneg_nn, by linarith [Real.pi_pos]⟩)]
        rw [hsin_neg]
        exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos]) hδ1 hle
    have habs_cos : |1 - Real.cos (θ - θᵢ)| ≤ 1 - Real.cos (δ / 2) := by
      rw [abs_of_nonneg (by linarith [Real.cos_le_one (θ - θᵢ)])]
      linarith [cos_le_cos_of_abs_le hθ (by linarith [Real.pi_pos])]
    calc |Real.sin θ - Real.sin θᵢ|
        = |Real.cos θᵢ * Real.sin (θ - θᵢ) - Real.sin θᵢ * (1 - Real.cos (θ - θᵢ))| := by
          rw [hdecomp]
      _ ≤ |Real.cos θᵢ * Real.sin (θ - θᵢ)| + |Real.sin θᵢ * (1 - Real.cos (θ - θᵢ))| :=
          abs_sub _ _
      _ = Real.cos θᵢ * |Real.sin (θ - θᵢ)| + Real.sin θᵢ * |1 - Real.cos (θ - θᵢ)| := by
          rw [abs_mul, abs_mul, abs_of_nonneg hcos_nn, abs_of_nonneg hsin_nn]
      _ ≤ Real.cos θᵢ * Real.sin (δ / 2) + Real.sin θᵢ * (1 - Real.cos (δ / 2)) := by
          nlinarith
      _ = Real.sin θᵢ * (1 - Real.cos (δ / 2)) + Real.cos θᵢ * Real.sin (δ / 2) := by ring
  have h1cos_le : 1 - Real.cos (φ - φⱼ) ≤ 1 - Real.cos (δ / (2 * Real.sin θᵢ)) := by
    linarith [cos_le_cos_of_abs_le hφ hδ2]
  rw [hinner_eq, abs_mul, abs_mul, abs_of_nonneg hsin_nn, abs_of_nonneg h1cos_nn]
  have hmid_nn : 0 ≤ Real.sin θᵢ * (1 - Real.cos (δ / 2)) + Real.cos θᵢ * Real.sin (δ / 2) :=
    le_trans (abs_nonneg _) hsin_diff
  exact mul_le_mul (mul_le_mul_of_nonneg_left hsin_diff hsin_nn) h1cos_le h1cos_nn
    (mul_nonneg hsin_nn hmid_nn)

/-- Combined spherical grid covering-radius bound (Section 4.2):
$\|\mathbf{x} - \mathbf{z}\|^2 \le \|\mathbf{x} - \mathbf{y}\|^2 + \|\mathbf{y} - \mathbf{z}\|^2 +
2|\langle \mathbf{x} - \mathbf{y}, \mathbf{y} - \mathbf{z} \rangle|$. -/
theorem hemisphere_grid_dist_sq_le {θ θᵢ φ φⱼ δ : ℝ}
    (hθᵢ0 : 0 ≤ θᵢ) (hθᵢpi : θᵢ ≤ Real.pi / 2)
    (hθ : |θ - θᵢ| ≤ δ / 2) (hδ1 : δ / 2 ≤ Real.pi / 2)
    (hφ : |φ - φⱼ| ≤ δ / (2 * Real.sin θᵢ)) (hδ2 : δ / (2 * Real.sin θᵢ) ≤ Real.pi) :
    ‖spherePoint θ φ - spherePoint θᵢ φⱼ‖ ^ 2 ≤
      2 * (1 - Real.cos (δ / 2)) +
        2 * Real.sin θᵢ ^ 2 * (1 - Real.cos (δ / (2 * Real.sin θᵢ))) +
        2 * Real.sin θᵢ * (Real.sin θᵢ * (1 - Real.cos (δ / 2)) +
          Real.cos θᵢ * Real.sin (δ / 2)) *
          (1 - Real.cos (δ / (2 * Real.sin θᵢ))) := by
  have hsplit : spherePoint θ φ - spherePoint θᵢ φⱼ =
      (spherePoint θ φ - spherePoint θᵢ φ) + (spherePoint θᵢ φ - spherePoint θᵢ φⱼ) := by
    abel
  have hnorm_add : ‖spherePoint θ φ - spherePoint θᵢ φⱼ‖ ^ 2 =
      ‖spherePoint θ φ - spherePoint θᵢ φ‖ ^ 2 +
        2 * @inner ℝ _ _ (spherePoint θ φ - spherePoint θᵢ φ)
          (spherePoint θᵢ φ - spherePoint θᵢ φⱼ) +
        ‖spherePoint θᵢ φ - spherePoint θᵢ φⱼ‖ ^ 2 := by
    rw [hsplit, norm_add_sq_real]
  have hp : ‖spherePoint θ φ - spherePoint θᵢ φ‖ ^ 2 ≤ 2 * (1 - Real.cos (δ / 2)) :=
    (hemisphere_polar_dist_sq hθ (by linarith [Real.pi_pos])).2
  have ha : ‖spherePoint θᵢ φ - spherePoint θᵢ φⱼ‖ ^ 2 ≤
      2 * Real.sin θᵢ ^ 2 * (1 - Real.cos (δ / (2 * Real.sin θᵢ))) :=
    (hemisphere_azimuthal_dist_sq hφ hδ2).2
  have hi : |@inner ℝ _ _ (spherePoint θ φ - spherePoint θᵢ φ)
      (spherePoint θᵢ φ - spherePoint θᵢ φⱼ)| ≤
      Real.sin θᵢ * (Real.sin θᵢ * (1 - Real.cos (δ / 2)) +
        Real.cos θᵢ * Real.sin (δ / 2)) *
        (1 - Real.cos (δ / (2 * Real.sin θᵢ))) :=
    hemisphere_inner_le hθᵢ0 hθᵢpi hθ hδ1 hφ hδ2
  have hle_abs : @inner ℝ _ _ (spherePoint θ φ - spherePoint θᵢ φ)
      (spherePoint θᵢ φ - spherePoint θᵢ φⱼ) ≤
      |@inner ℝ _ _ (spherePoint θ φ - spherePoint θᵢ φ)
        (spherePoint θᵢ φ - spherePoint θᵢ φⱼ)| := le_abs_self _
  linarith

/-- Sharp upper bound on $d_{\mathrm{GH}}(S^1, H^2)$ from finite $\varepsilon$-nets (Section 4.2):
if $S^1_\varepsilon$ and $H^2_\varepsilon$ are $\varepsilon$-covers with
$d_{\mathrm{GH}}(S^1_\varepsilon, H^2_\varepsilon) < b$, then
$d_{\mathrm{GH}}(S^1, H^2) < b + \varepsilon$. -/
theorem ghDist_circle_hemisphere_le_of_net_bound {ε b : ℝ} (hε : 0 ≤ ε)
    {S1Net : Set UnitCircle2} {H2Net : Set ClosedHemisphere3}
    [CompactSpace S1Net] [CompactSpace H2Net] [Nonempty S1Net] [Nonempty H2Net]
    (hS1 : Metric.IsCover (⟨ε, hε⟩ : ℝ≥0) Set.univ S1Net)
    (hH2 : Metric.IsCover (⟨ε, hε⟩ : ℝ≥0) Set.univ H2Net)
    (hlt : GromovHausdorff.ghDist S1Net H2Net < b) :
    GromovHausdorff.ghDist UnitCircle2 ClosedHemisphere3 < b + ε := by
  have hstab := (abs_sub_le_iff.mp (abs_ghDist_sub_ghDist_net_le hε hS1 hH2)).1
  linarith

/-- Same sharp upper bound for the open upper hemisphere `OpenHemisphere3` (Section 4.2). -/
theorem correspondenceEGHDist_circle_openHemisphere_le_of_net_bound {ε b : ℝ} (hε : 0 ≤ ε)
    {S1Net : Set UnitCircle2} {H2Net : Set ClosedHemisphere3}
    [CompactSpace S1Net] [CompactSpace H2Net] [Nonempty S1Net] [Nonempty H2Net]
    (hS1 : Metric.IsCover (⟨ε, hε⟩ : ℝ≥0) Set.univ S1Net)
    (hH2 : Metric.IsCover (⟨ε, hε⟩ : ℝ≥0) Set.univ H2Net)
    (hlt : GromovHausdorff.ghDist S1Net H2Net < b) :
    (Metric.correspondenceEGHDist UnitCircle2 OpenHemisphere3).toReal < b + ε := by
  have h1 := ghDist_circle_hemisphere_le_of_net_bound hε hS1 hH2 hlt
  have htri : Metric.correspondenceEGHDist UnitCircle2 OpenHemisphere3 ≤
      Metric.correspondenceEGHDist UnitCircle2 ClosedHemisphere3 +
        Metric.correspondenceEGHDist ClosedHemisphere3 OpenHemisphere3 :=
    Metric.correspondenceEGHDist_triangle _ _ _
  have hne : Metric.correspondenceEGHDist UnitCircle2 ClosedHemisphere3 ≠ ⊤ := by
    rw [GromovHausdorff.correspondenceEGHDist_eq_ofReal_ghDist]; exact ENNReal.ofReal_ne_top
  have h0 : Metric.correspondenceEGHDist ClosedHemisphere3 OpenHemisphere3 = 0 := by
    rw [Metric.correspondenceEGHDist_comm,
      correspondenceEGHDist_openHemisphere3_closedHemisphere3]
  rw [h0, add_zero] at htri
  have hle : (Metric.correspondenceEGHDist UnitCircle2 OpenHemisphere3).toReal ≤
      GromovHausdorff.ghDist UnitCircle2 ClosedHemisphere3 := by
    rw [GromovHausdorff.ghDist_eq_toReal_correspondenceEGHDist]
    exact ENNReal.toReal_mono hne htri
  linarith

/-- Same sharp upper bound for the helmet hemisphere `HelmetSphere3` (Section 4.2). -/
theorem correspondenceEGHDist_circle_helmetSphere_le_of_net_bound {ε b : ℝ} (hε : 0 ≤ ε)
    {S1Net : Set UnitCircle2} {H2Net : Set ClosedHemisphere3}
    [CompactSpace S1Net] [CompactSpace H2Net] [Nonempty S1Net] [Nonempty H2Net]
    (hS1 : Metric.IsCover (⟨ε, hε⟩ : ℝ≥0) Set.univ S1Net)
    (hH2 : Metric.IsCover (⟨ε, hε⟩ : ℝ≥0) Set.univ H2Net)
    (hlt : GromovHausdorff.ghDist S1Net H2Net < b) :
    (Metric.correspondenceEGHDist UnitCircle2 HelmetSphere3).toReal < b + ε := by
  have h1 := ghDist_circle_hemisphere_le_of_net_bound hε hS1 hH2 hlt
  have htri : Metric.correspondenceEGHDist UnitCircle2 HelmetSphere3 ≤
      Metric.correspondenceEGHDist UnitCircle2 ClosedHemisphere3 +
        Metric.correspondenceEGHDist ClosedHemisphere3 HelmetSphere3 :=
    Metric.correspondenceEGHDist_triangle _ _ _
  have hne : Metric.correspondenceEGHDist UnitCircle2 ClosedHemisphere3 ≠ ⊤ := by
    rw [GromovHausdorff.correspondenceEGHDist_eq_ofReal_ghDist]; exact ENNReal.ofReal_ne_top
  have h0 : Metric.correspondenceEGHDist ClosedHemisphere3 HelmetSphere3 = 0 := by
    rw [Metric.correspondenceEGHDist_comm,
      correspondenceEGHDist_helmetSphere3_closedHemisphere3]
  rw [h0, add_zero] at htri
  have hle : (Metric.correspondenceEGHDist UnitCircle2 HelmetSphere3).toReal ≤
      GromovHausdorff.ghDist UnitCircle2 ClosedHemisphere3 := by
    rw [GromovHausdorff.ghDist_eq_toReal_correspondenceEGHDist]
    exact ENNReal.toReal_mono hne htri
  linarith

end ModelSpaces

end Papers.arxiv_2307_13660

end
