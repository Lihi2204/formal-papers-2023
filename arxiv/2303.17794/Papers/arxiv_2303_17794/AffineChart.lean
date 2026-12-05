module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Florent Balacheff, Gil Solanes, Kroum
   Tzanev, "Projective transformations of convex bodies and volume product", arXiv:2303.17794,
   https://arxiv.org/abs/2303.17794. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.Manifold.ProjectiveLinearCell
public import PaperLib.Geometry.Convex.VolumeProduct

import Mathlib.Topology.MetricSpace.Thickening

/-!
# Standard Affine Coordinate Chart and Nested-Ball Convex Bodies

This module sets up the standard $0$-th affine coordinate chart on $\mathbb{R}\mathbb{P}^n$ and
the nested-ball open neighborhoods $\mathcal{V}(r_1, r_2)$ of origin-interior convex bodies used
in Section 3 (`\label{sec:proj}`) of Balacheff–Solanes–Tzanev (`arXiv:2303.17794`):

1. **Standard affine chart on $\mathbb{R}\mathbb{P}^n$**: `affineEmbed`, `affineChartInv`,
   and `projectiveImage`, together with openness, left/right inverse identities, and continuity
   linking `EuclideanSpace ℝ (Fin n)` and `ℙ ℝ (Fin (n + 1) → ℝ)`.
2. **Nested-ball neighborhood $\mathcal{V}(r_1, r_2)$**: `ballBracketBodies`, its Hausdorff-metric
   openness on `ConvexBody (EuclideanSpace ℝ (Fin n))`, origin-interior membership, and
   nonemptiness for $0 < r_1 < r_2$.

## Main declarations

- `Papers.«arxiv-2303.17794».affineEmbed`, `Papers.«arxiv-2303.17794».affineEmbed_def`,
  `Papers.«arxiv-2303.17794».affineChartInv`, `Papers.«arxiv-2303.17794».affineChartInv_def`,
  `Papers.«arxiv-2303.17794».affineEmbed_mem_affineOpen`,
  `Papers.«arxiv-2303.17794».affineChartInv_affineEmbed`,
  `Papers.«arxiv-2303.17794».affineEmbed_affineChartInv`,
  `Papers.«arxiv-2303.17794».continuous_affineEmbed`,
  `Papers.«arxiv-2303.17794».continuousOn_affineChartInv`,
  `Papers.«arxiv-2303.17794».projectiveImage`, `Papers.«arxiv-2303.17794».projectiveImage_def`,
  `Papers.«arxiv-2303.17794».projectiveImage_one`.
- `Papers.«arxiv-2303.17794».ballBracketBodies`, `Papers.«arxiv-2303.17794».ballBracketBodies_def`,
  `Papers.«arxiv-2303.17794».isOpen_ballBracketBodies`,
  `Papers.«arxiv-2303.17794».zero_mem_interior_of_mem_ballBracketBodies`,
  `Papers.«arxiv-2303.17794».mem_ballBracketBodies_nonempty`.

## Source correspondence

Source paper: `arXiv:2303.17794`, Section 3 (`\label{sec:proj}`, `\label{prop:def}`).
- Affine coordinate chart $F$ and $F^{-1}$: `affineEmbed`, `affineChartInv`, `projectiveImage`.
- Nested-ball family $\mathcal{V}$: `ballBracketBodies`, `isOpen_ballBracketBodies`.
-/

@[expose] public section

open Set
open scoped LinearAlgebra.Projectivization MatrixGroups Pointwise Topology

namespace Papers.arxiv_2303_17794

open Convex

/-! ### 1. Standard affine coordinate chart and projective images -/

section AffineChart

/-- The standard affine embedding $F \colon \mathbb{R}^n \to \mathbb{R}\mathbb{P}^n$ sending
$y \mapsto [1 : y]$. -/
noncomputable def affineEmbed (n : ℕ) (y : EuclideanSpace ℝ (Fin n)) :
    ℙ ℝ (Fin (n + 1) → ℝ) :=
  (Projectivization.affineChart (K := ℝ) (0 : Fin (n + 1))).symm y.ofLp

/-- Definitional unfolding of `Papers.«arxiv-2303.17794».affineEmbed`. -/
theorem affineEmbed_def (n : ℕ) (y : EuclideanSpace ℝ (Fin n)) :
    affineEmbed n y = (Projectivization.affineChart (K := ℝ) (0 : Fin (n + 1))).symm y.ofLp := rfl

/-- The standard affine chart inverse $F^{-1} \colon \mathbb{R}\mathbb{P}^n \to \mathbb{R}^n$,
taking $[x_0 : x_1 : \dots : x_n]$ (with $x_0 \neq 0$) to $(x_1 / x_0, \dots, x_n / x_0)$. -/
noncomputable def affineChartInv (n : ℕ) (p : ℙ ℝ (Fin (n + 1) → ℝ)) :
    EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 (Projectivization.affineChart (K := ℝ) (0 : Fin (n + 1)) p)

/-- Definitional unfolding of `Papers.«arxiv-2303.17794».affineChartInv`. -/
theorem affineChartInv_def (n : ℕ) (p : ℙ ℝ (Fin (n + 1) → ℝ)) :
    affineChartInv n p =
      WithLp.toLp 2 (Projectivization.affineChart (K := ℝ) (0 : Fin (n + 1)) p) := rfl

/-- Every point `affineEmbed n y` lies in the standard $0$-th affine open set
`Projectivization.affineOpen 0`. -/
@[simp]
theorem affineEmbed_mem_affineOpen (n : ℕ) (y : EuclideanSpace ℝ (Fin n)) :
    affineEmbed n y ∈ Projectivization.affineOpen (K := ℝ) (0 : Fin (n + 1)) := by
  rw [affineEmbed_def, ← Projectivization.affineChart_source]
  exact (Projectivization.affineChart (K := ℝ) (0 : Fin (n + 1))).map_target (by simp)

/-- Left inverse relation $F^{-1}(F(y)) = y$ for the standard affine chart. -/
@[simp, grind =]
theorem affineChartInv_affineEmbed (n : ℕ) (y : EuclideanSpace ℝ (Fin n)) :
    affineChartInv n (affineEmbed n y) = y := by
  rw [affineChartInv_def, affineEmbed_def,
    (Projectivization.affineChart (K := ℝ) (0 : Fin (n + 1))).right_inv (by simp)]

/-- Right inverse relation $F(F^{-1}(p)) = p$ on the affine open `Projectivization.affineOpen 0`. -/
theorem affineEmbed_affineChartInv {n : ℕ} {p : ℙ ℝ (Fin (n + 1) → ℝ)}
    (hp : p ∈ Projectivization.affineOpen (K := ℝ) (0 : Fin (n + 1))) :
    affineEmbed n (affineChartInv n p) = p := by
  rw [affineEmbed_def, affineChartInv_def, WithLp.ofLp_toLp]
  exact (Projectivization.affineChart (K := ℝ) (0 : Fin (n + 1))).left_inv
    (by rwa [Projectivization.affineChart_source])

/-- The standard affine embedding `affineEmbed n` is continuous. -/
@[fun_prop, continuity]
theorem continuous_affineEmbed (n : ℕ) : Continuous (affineEmbed n) :=
  (Projectivization.continuous_affineChart_symm (K := ℝ) 0).comp (PiLp.continuous_ofLp 2 _)

/-- The standard affine chart inverse `affineChartInv n` is continuous on
`Projectivization.affineOpen 0`. -/
theorem continuousOn_affineChartInv (n : ℕ) :
    ContinuousOn (affineChartInv n) (Projectivization.affineOpen (K := ℝ) (0 : Fin (n + 1))) :=
  (PiLp.continuous_toLp 2 _).comp_continuousOn
    (Projectivization.continuousOn_affineChart (K := ℝ) 0)

/-- The projective image $F^{-1}(\pi \cdot F(S))$ of a subset $S \subseteq \mathbb{R}^n$ under
a projective transformation $\pi \in \mathrm{PGL}_{n+1}(\mathbb{R})$. -/
noncomputable def projectiveImage {n : ℕ} (π : PGL(Fin (n + 1), ℝ))
    (S : Set (EuclideanSpace ℝ (Fin n))) : Set (EuclideanSpace ℝ (Fin n)) :=
  affineChartInv n '' ((fun p ↦ π • p) '' (affineEmbed n '' S))

/-- Definitional unfolding of `Papers.«arxiv-2303.17794».projectiveImage`. -/
theorem projectiveImage_def {n : ℕ} (π : PGL(Fin (n + 1), ℝ))
    (S : Set (EuclideanSpace ℝ (Fin n))) :
    projectiveImage π S = affineChartInv n '' ((fun p ↦ π • p) '' (affineEmbed n '' S)) := rfl

/-- The identity element of $\mathrm{PGL}_{n+1}(\mathbb{R})$ acts trivially on every subset via
`projectiveImage`. -/
@[simp]
theorem projectiveImage_one {n : ℕ} (S : Set (EuclideanSpace ℝ (Fin n))) :
    projectiveImage (1 : PGL(Fin (n + 1), ℝ)) S = S := by
  ext y
  simp [projectiveImage_def]

end AffineChart

/-! ### 2. Nested-ball neighborhood $\mathcal{V}(r_1, r_2)$ of origin-interior convex bodies -/

section BallBracket

/-- The family $\mathcal{V}(r_1, r_2)$ of convex bodies $K$ in $\mathbb{R}^n$ satisfying
$\overline{B}(0, r_1) \subseteq \mathrm{int}(K)$ and $K \subseteq B(0, r_2)$. -/
def ballBracketBodies (n : ℕ) (r₁ r₂ : ℝ) : Set (ConvexBody (EuclideanSpace ℝ (Fin n))) :=
  {K : ConvexBody (EuclideanSpace ℝ (Fin n)) |
    Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) r₁ ⊆ interior (K : Set _) ∧
      (K : Set _) ⊆ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r₂}

/-- Definitional unfolding of `Papers.«arxiv-2303.17794».ballBracketBodies`. -/
theorem ballBracketBodies_def (n : ℕ) (r₁ r₂ : ℝ) :
    ballBracketBodies n r₁ r₂ =
      {K : ConvexBody (EuclideanSpace ℝ (Fin n)) |
        Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) r₁ ⊆ interior (K : Set _) ∧
          (K : Set _) ⊆ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r₂} := rfl

/-- Every convex body $K \in \mathcal{V}(r_1, r_2)$ with $r_1 > 0$ contains $0$ in its interior.
-/
theorem zero_mem_interior_of_mem_ballBracketBodies {n : ℕ} {r₁ r₂ : ℝ} (hr₁ : 0 < r₁)
    {K : ConvexBody (EuclideanSpace ℝ (Fin n))} (hK : K ∈ ballBracketBodies n r₁ r₂) :
    (0 : EuclideanSpace ℝ (Fin n)) ∈ interior (K : Set _) :=
  hK.1 (Metric.mem_closedBall_self hr₁.le)

/-- For $0 < r_1 < r_2$, the closed ball of radius $(r_1 + r_2) / 2$ belongs to
$\mathcal{V}(r_1, r_2)$, so `ballBracketBodies n r₁ r₂` is nonempty. -/
theorem mem_ballBracketBodies_nonempty (n : ℕ) {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr : r₁ < r₂) :
    (ballBracketBodies n r₁ r₂).Nonempty := by
  have hmid_pos : 0 < (r₁ + r₂) / 2 := by linarith
  refine ⟨ConvexBody.closedBall 0 ((r₁ + r₂) / 2) hmid_pos.le, ?_, ?_⟩
  · rw [ConvexBody.coe_closedBall 0 _ hmid_pos.le,
      interior_closedBall (0 : EuclideanSpace ℝ (Fin n)) hmid_pos.ne']
    exact Metric.closedBall_subset_ball (by linarith)
  · rw [ConvexBody.coe_closedBall 0 _ hmid_pos.le]
    exact Metric.closedBall_subset_ball (by linarith)

/-- The nested-ball neighborhood `ballBracketBodies n r₁ r₂` is open in the Hausdorff metric on
`ConvexBody (EuclideanSpace ℝ (Fin n))`. -/
theorem isOpen_ballBracketBodies (n : ℕ) {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) :
    IsOpen (ballBracketBodies n r₁ r₂) := by
  rw [Metric.isOpen_iff]
  intro K hK
  have hcpt_cb : IsCompact (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) r₁) :=
    isCompact_closedBall 0 r₁
  obtain ⟨δ₁, hδ₁, hthick₁⟩ :=
    hcpt_cb.exists_thickening_subset_open isOpen_interior hK.1
  obtain ⟨δ₂, hδ₂, hthick₂⟩ :=
    K.isCompact.exists_thickening_subset_open Metric.isOpen_ball hK.2
  have hδ₁_sub : Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) (r₁ + δ₁ / 2) ⊆
      interior (K : Set _) := by
    refine Subset.trans ?_ hthick₁
    intro x hx
    rw [Metric.mem_closedBall, dist_zero_right] at hx
    by_cases hx0 : x = 0
    · rw [hx0]
      exact Metric.mem_thickening_iff.mpr
        ⟨0, Metric.mem_closedBall_self hr₁.le, by simpa using hδ₁⟩
    · have hxn : 0 < ‖x‖ := norm_pos_iff.mpr hx0
      by_cases hxr : ‖x‖ ≤ r₁
      · exact Metric.mem_thickening_iff.mpr
          ⟨x, mem_closedBall_zero_iff.mpr hxr, by simpa using hδ₁⟩
      · push Not at hxr
        let y : EuclideanSpace ℝ (Fin n) := (r₁ / ‖x‖) • x
        have hy_mem : y ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) r₁ := by
          rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (by positivity),
            div_mul_cancel₀ _ hxn.ne']
        have hdist : dist x y < δ₁ := by
          rw [dist_eq_norm]
          have hsub : x - y = (1 - r₁ / ‖x‖) • x := by
            simp only [y, sub_smul, one_smul]
          rw [hsub, norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr ((div_le_one hxn).mpr hxr.le)),
            sub_mul, one_mul, div_mul_cancel₀ _ hxn.ne']
          linarith
        exact Metric.mem_thickening_iff.mpr ⟨y, hy_mem, hdist⟩
  refine ⟨min (δ₁ / 4) δ₂, lt_min (by linarith) hδ₂, fun L hLK ↦ ?_⟩
  have hdist_LK : dist L K < min (δ₁ / 4) δ₂ := hLK
  have hL_lt₁ : dist L K < δ₁ / 4 := hdist_LK.trans_le (min_le_left _ _)
  have hL_lt₂ : dist L K < δ₂ := hdist_LK.trans_le (min_le_right _ _)
  refine ⟨?_, ?_⟩
  · have hcb_L : Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) (r₁ + δ₁ / 8) ⊆ (L : Set _) := by
      rw [← ConvexBody.coe_closedBall (0 : EuclideanSpace ℝ (Fin n)) (r₁ + δ₁ / 8)
          (by positivity : 0 ≤ r₁ + δ₁ / 8),
        ConvexBody.coe_subset_iff_forall_supportFun_le]
      intro f
      by_cases hf : f = 0
      · simp [hf]
      · have hfn : 0 < ‖f‖ := norm_pos_iff.mpr hf
        let g : StrongDual ℝ (EuclideanSpace ℝ (Fin n)) := ‖f‖⁻¹ • f
        have hg_norm : ‖g‖ = 1 := by
          rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hfn.le), inv_mul_cancel₀ hfn.ne']
        have hK_sup : r₁ + δ₁ / 2 ≤ K.supportFun g := by
          have hle : ConvexBody.closedBall (0 : EuclideanSpace ℝ (Fin n)) (r₁ + δ₁ / 2)
              (by positivity : 0 ≤ r₁ + δ₁ / 2) ≤ K := by
            rw [← SetLike.coe_subset_coe,
              ConvexBody.coe_closedBall (0 : EuclideanSpace ℝ (Fin n)) (r₁ + δ₁ / 2)
                (by positivity)]
            exact hδ₁_sub.trans interior_subset
          simpa [ConvexBody.supportFun_closedBall, hg_norm] using
            ConvexBody.le_iff_forall_supportFun_le.mp hle g
        have hdiff : |L.supportFun g - K.supportFun g| ≤ dist L K := by
          rw [ConvexBody.dist_eq_sSup_closedBall_abs_supportFun_sub]
          refine le_csSup ?_ ⟨g, mem_closedBall_zero_iff.mpr hg_norm.le, rfl⟩
          refine ⟨sSup ((‖·‖) '' (L : Set (EuclideanSpace ℝ (Fin n)))) +
            sSup ((‖·‖) '' (K : Set (EuclideanSpace ℝ (Fin n)))), ?_⟩
          rintro _ ⟨ψ, hψ, rfl⟩
          have hψ1 : ‖ψ‖ ≤ 1 := mem_closedBall_zero_iff.mp hψ
          have hLψ := L.abs_supportFun_sub_le ψ 0
          have hKψ := K.abs_supportFun_sub_le ψ 0
          simp only [ConvexBody.supportFun_zero_right, sub_zero] at hLψ hKψ
          exact (abs_sub _ _).trans (add_le_add
            (hLψ.trans (mul_le_of_le_one_right L.sSup_norm_image_nonneg hψ1))
            (hKψ.trans (mul_le_of_le_one_right K.sSup_norm_image_nonneg hψ1)))
        have hL_sup : r₁ + δ₁ / 8 ≤ L.supportFun g := by
          linarith [(abs_sub_le_iff.mp hdiff).2]
        rw [show f = ‖f‖ • g by simp [g, smul_smul, mul_inv_cancel₀ hfn.ne'],
          ConvexBody.supportFun_smul_of_nonneg _ g hfn.le,
          ConvexBody.supportFun_smul_of_nonneg _ g hfn.le,
          ConvexBody.supportFun_closedBall, map_zero, zero_add, hg_norm, mul_one]
        exact mul_le_mul_of_nonneg_left hL_sup hfn.le
    refine (Metric.closedBall_subset_ball (by linarith : r₁ < r₁ + δ₁ / 8)).trans ?_
    rw [← interior_closedBall (0 : EuclideanSpace ℝ (Fin n)) (by linarith)]
    exact interior_mono hcb_L
  · intro x hxL
    have hxL' : x ∈ (L : Set (EuclideanSpace ℝ (Fin n))) := hxL
    obtain ⟨y, hyK, hxy⟩ := Metric.exists_dist_lt_of_hausdorffDist_lt hxL' hL_lt₂
      (ConvexBody.hausdorffEDist_ne_top)
    exact hthick₂ (Metric.mem_thickening_iff.mpr ⟨y, hyK, hxy⟩)

end BallBracket


end Papers.arxiv_2303_17794
