module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Giorgi Khimshiashvili, Dirk Siersma, "Hooke
   and Coulomn Energy of Tripod Spiders", arXiv:2301.09314 (v1),
   https://arxiv.org/abs/2301.09314. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2301_09314.SpiderCornerCharts
public import Mathlib.Geometry.Manifold.IsManifold.Basic
public import TauCeti.Geometry.Manifold.Orientation.OrientedAtlas
public import TauCeti.Geometry.Manifold.Orientation.Atlas
public import TauCeti.AlgebraicTopology.Singular.LocalHomology.Orientation.Smooth
import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Topology.Order.IntermediateValue

/-!
# Smooth 2-Manifold Atlas and Orientation of `SpiderConfiguration` (`arXiv:2301.09314v1`)

This module constructs the explicit smooth ($C^\infty$) boundaryless 2-manifold atlas,
`ChartedSpace` / `IsManifold 𝓘(ℝ, Plane) ∞` instances, orientation-preserving groupoid structure,
smooth/homological orientations, and `ContMDiff` projection theorem on `SpiderConfiguration` from
Section 2.5 of Giorgi Khimshiashvili and Dirk Siersma, *"Hooke and Coulomb Energy of Tripod
Spiders"* (`arXiv:2301.09314v1`).

## Main declarations

- `Papers.arxiv_2301_09314.spiderAtlas`, `Papers.arxiv_2301_09314.spiderChartAt`,
  `Papers.arxiv_2301_09314.instChartedSpaceSpiderConfiguration`,
  `Papers.arxiv_2301_09314.instIsManifoldSpiderConfiguration`: smooth boundaryless 2-manifold
  atlas and `IsManifold 𝓘(ℝ, Plane) ∞` structure under `[Fact (IsGenericSpider ...)]`.
- `Papers.arxiv_2301_09314.instHasGroupoidOrientationPreservingSpiderConfiguration`,
  `Papers.arxiv_2301_09314.isOrientedAtlas_spider`,
  `Papers.arxiv_2301_09314.spiderOrientable`,
  `Papers.arxiv_2301_09314.spiderOrientation`,
  `Papers.arxiv_2301_09314.spiderHomologicalOrientation`: smooth oriented atlas
  (`IsOrientedAtlas`), `Manifold.Orientation`, and `HomologicalOrientation` structures.
- `Papers.arxiv_2301_09314.contMDiff_spiderProj`: smoothness of `spiderProj`.

## Source correspondence

- Section 2.5 (`Spider3Leg_Jan12.tex`, lines 226–265): smooth oriented surface structure of the
  3-leg spider configuration space $\mathcal{C}$ (Mounod's theorem proved directly) and smoothness
  of the workspace projection $\pi : \mathcal{C} \to W$.

## Formalization Notes

None.
-/

public section

open Filter Function Metric Set Topology
open scoped RealInnerProductSpace ContDiff Manifold

namespace Papers.arxiv_2301_09314

/-! ### Section 1: Public Atlas, `ChartedSpace`, and Smooth Manifold Structure -/

section AtlasAndManifold

/-- Cyclic $C_3$ leg rotation preserves nonemptiness of `SpiderConfiguration`. -/
theorem nonempty_spiderConfiguration_rotate {A B C : Plane} {a₁ b₁ a₂ b₂ a₃ b₃ : ℝ}
    (h : Nonempty (SpiderConfiguration A B C a₁ b₁ a₂ b₂ a₃ b₃)) :
    Nonempty (SpiderConfiguration B C A a₂ b₂ a₃ b₃ a₁ b₁) :=
  h.map rotateConfig

/-- Explicit $C^\infty$ atlas on `SpiderConfiguration A B C a₁ b₁ a₂ b₂ a₃ b₃` consisting of all
interior charts, 1-leg fold charts, and 2-leg corner charts together with their cyclic $C_3$
leg-rotation pull-backs. -/
noncomputable def spiderAtlas (A B C : Plane) {a₁ b₁ a₂ b₂ a₃ b₃ : ℝ}
    (hgen : IsGenericSpider A B C a₁ b₁ a₂ b₂ a₃ b₃)
    [hne : Nonempty (SpiderConfiguration A B C a₁ b₁ a₂ b₂ a₃ b₃)] :
    Set (OpenPartialHomeomorph (SpiderConfiguration A B C a₁ b₁ a₂ b₂ a₃ b₃) Plane) :=
  let h1 := hgen.rotate
  let h2 := h1.rotate
  let : Nonempty (SpiderConfiguration B C A a₂ b₂ a₃ b₃ a₁ b₁) :=
    nonempty_spiderConfiguration_rotate hne
  let : Nonempty (SpiderConfiguration C A B a₃ b₃ a₁ b₁ a₂ b₂) :=
    nonempty_spiderConfiguration_rotate (nonempty_spiderConfiguration_rotate hne)
  { e | ∃ s₁ s₂ s₃, e = interiorChart A B C hgen.a₁_pos.le hgen.b₁_pos.le
      hgen.a₂_pos.le hgen.b₂_pos.le hgen.a₃_pos.le hgen.b₃_pos.le s₁ s₂ s₃ } ∪
  { e | ∃ u₁ hu₁ ε₁ s₂ s₃, e = foldLeg1Chart A B C hgen.a₁_pos hgen.b₁_pos hgen.a₂_pos.le
      hgen.b₂_pos.le hgen.a₃_pos.le hgen.b₃_pos.le u₁ hu₁ ε₁ s₂ s₃ } ∪
  { e | ∃ u₁ hu₁ ε₁ s₂ s₃, e = rotateChart (foldLeg1Chart B C A h1.a₁_pos h1.b₁_pos
      h1.a₂_pos.le h1.b₂_pos.le h1.a₃_pos.le h1.b₃_pos.le u₁ hu₁ ε₁ s₂ s₃) } ∪
  { e | ∃ u₁ hu₁ ε₁ s₂ s₃, e = rotateChart (rotateChart (foldLeg1Chart C A B h2.a₁_pos
      h2.b₁_pos h2.a₂_pos.le h2.b₂_pos.le h2.a₃_pos.le h2.b₃_pos.le u₁ hu₁ ε₁ s₂ s₃)) } ∪
  { e | ∃ u₁ u₂ hu₁ hu₂ σ₁₂ s₃, e = cornerLeg12Chart A B C hgen.a₁_pos hgen.b₁_pos
      hgen.a₂_pos hgen.b₂_pos hgen.a₃_pos.le hgen.b₃_pos.le u₁ hu₁ u₂ hu₂ σ₁₂ s₃ } ∪
  { e | ∃ u₁ u₂ hu₁ hu₂ σ₁₂ s₃, e = rotateChart (cornerLeg12Chart B C A h1.a₁_pos h1.b₁_pos
      h1.a₂_pos h1.b₂_pos h1.a₃_pos.le h1.b₃_pos.le u₁ hu₁ u₂ hu₂ σ₁₂ s₃) } ∪
  { e | ∃ u₁ u₂ hu₁ hu₂ σ₁₂ s₃, e = rotateChart (rotateChart (cornerLeg12Chart C A B
      h2.a₁_pos h2.b₁_pos h2.a₂_pos h2.b₂_pos h2.a₃_pos.le h2.b₃_pos.le
      u₁ hu₁ u₂ hu₂ σ₁₂ s₃)) }

private lemma foldLeg1_exists_chart {A B C : Plane} {a₁ b₁ a₂ b₂ a₃ b₃ : ℝ}
    (hgen : IsGenericSpider A B C a₁ b₁ a₂ b₂ a₃ b₃)
    (c : SpiderConfiguration A B C a₁ b₁ a₂ b₂ a₃ b₃)
    (h1 : EuclideanGeometry.planarCross (c.X - A) (c.P - A) = 0)
    (h2 : EuclideanGeometry.planarCross (c.X - B) (c.Q - B) ≠ 0)
    (h3 : EuclideanGeometry.planarCross (c.X - C) (c.R - C) ≠ 0)
    [Nonempty (SpiderConfiguration A B C a₁ b₁ a₂ b₂ a₃ b₃)] :
    ∃ u₁ hu₁ ε₁ s₂ s₃,
      c ∈ (foldLeg1Chart A B C hgen.a₁_pos hgen.b₁_pos hgen.a₂_pos.le hgen.b₂_pos.le
        hgen.a₃_pos.le hgen.b₃_pos.le u₁ hu₁ ε₁ s₂ s₃).source := by
  classical
  have hbnd := boundary_of_planarCross_eq_zero c.dist_P_A c.dist_X_P h1
  set u₁ : Plane := a₁⁻¹ • (c.P - A)
  have hu₁ : ‖u₁‖ = 1 :=
    (fold_unit_dir_of_boundary hgen.a₁_pos hgen.b₁_pos c.dist_P_A c.dist_X_P hbnd).1
  have hPA := (fold_unit_dir_of_boundary hgen.a₁_pos hgen.b₁_pos c.dist_P_A c.dist_X_P hbnd).2.1
  have hdirs :=
    (fold_unit_dir_of_boundary hgen.a₁_pos hgen.b₁_pos c.dist_P_A c.dist_X_P hbnd).2.2
  let ε₁ : Bool := decide (dist c.X A = |a₁ - b₁|)
  let s₂ := crossSignBool (EuclideanGeometry.planarCross (c.X - B) (c.Q - B))
  let s₃ := crossSignBool (EuclideanGeometry.planarCross (c.X - C) (c.R - C))
  have hXP : c.X - c.P = b₁ • (signBool ε₁ • u₁) := by
    rcases hdirs with ⟨hadd, heq⟩ | ⟨hsub, heq⟩
    · have hne : dist c.X A ≠ |a₁ - b₁| := fun h ↦ by
        have : (a₁ - b₁) ^ 2 = (a₁ + b₁) ^ 2 := by rw [← sq_abs, ← h, hadd]
        nlinarith [hgen.a₁_pos, hgen.b₁_pos]
      simpa only [ε₁, decide_eq_false hne, signBool_false, one_smul] using heq
    · rw [show ε₁ = true from decide_eq_true hsub, signBool_true, neg_one_smul, smul_neg,
        ← neg_smul]
      exact heq
  have hc1 : 0 < ⟪c.P - A, u₁⟫ := by
    rw [hPA, real_inner_smul_left, real_inner_self_eq_norm_sq, hu₁, one_pow, mul_one]
    exact hgen.a₁_pos
  have hc2 : 0 < ⟪c.X - c.P, signBool ε₁ • u₁⟫ := by
    rw [hXP, smul_smul, real_inner_smul_left, real_inner_smul_right,
      real_inner_self_eq_norm_sq, hu₁, one_pow, mul_one]
    nlinarith [hgen.b₁_pos, signBool_sq ε₁]
  refine ⟨u₁, hu₁, ε₁, s₂, s₃, ?_⟩
  simp only [foldLeg1Chart_source, Set.mem_ofPred_eq]
  exact ⟨hc1, hc2, mul_crossSignBool_pos h2, mul_crossSignBool_pos h3⟩

private lemma cornerLeg12_exists_chart {A B C : Plane} {a₁ b₁ a₂ b₂ a₃ b₃ : ℝ}
    (hgen : IsGenericSpider A B C a₁ b₁ a₂ b₂ a₃ b₃)
    (c : SpiderConfiguration A B C a₁ b₁ a₂ b₂ a₃ b₃)
    (h1 : EuclideanGeometry.planarCross (c.X - A) (c.P - A) = 0)
    (h2 : EuclideanGeometry.planarCross (c.X - B) (c.Q - B) = 0)
    (h3 : EuclideanGeometry.planarCross (c.X - C) (c.R - C) ≠ 0)
    [Nonempty (SpiderConfiguration A B C a₁ b₁ a₂ b₂ a₃ b₃)] :
    ∃ u₁ u₂ hu₁ hu₂ σ₁₂ s₃,
      c ∈ (cornerLeg12Chart A B C hgen.a₁_pos hgen.b₁_pos hgen.a₂_pos hgen.b₂_pos
        hgen.a₃_pos.le hgen.b₃_pos.le u₁ hu₁ u₂ hu₂ σ₁₂ s₃).source := by
  have h1b := boundary_of_planarCross_eq_zero c.dist_P_A c.dist_X_P h1
  have h2b := boundary_of_planarCross_eq_zero c.dist_Q_B c.dist_X_Q h2
  have hcW : c.X ∈ threeHoleWorkspace A B C (a₁ + b₁) (a₂ + b₂) (a₃ + b₃)
      |a₁ - b₁| |a₂ - b₂| |a₃ - b₃| := by
    rw [← range_spiderProj_eq_threeHoleWorkspace hgen.a₁_pos.le hgen.b₁_pos.le
      hgen.a₂_pos.le hgen.b₂_pos.le hgen.a₃_pos.le hgen.b₃_pos.le
      hgen.a₁_ne_b₁ hgen.a₂_ne_b₂ hgen.a₃_ne_b₃]
    exact ⟨c, spiderProj_def c⟩
  have htrans := hgen.transverse_AB c.X hcW h1b h2b
  have hQPX := corner_cross_ne_zero_of_transverse hgen.a₁_pos hgen.b₁_pos hgen.a₁_ne_b₁
    hgen.a₂_pos hgen.b₂_pos hgen.a₂_ne_b₂ c.dist_P_A c.dist_X_P c.dist_Q_B c.dist_X_Q
    h1b h2b htrans
  have hPQ := annulus_strict_of_planarCross_ne_zero (B := c.P) (X := c.Q) (Q := c.X)
    c.dist_X_P (dist_comm c.Q c.X ▸ c.dist_X_Q) hQPX
  rw [dist_comm c.Q c.P] at hPQ
  set u₁ : Plane := a₁⁻¹ • (c.P - A)
  set u₂ : Plane := a₂⁻¹ • (c.Q - B)
  have hu₁ := (fold_unit_dir_of_boundary hgen.a₁_pos hgen.b₁_pos c.dist_P_A c.dist_X_P h1b).1
  have hPA := (fold_unit_dir_of_boundary hgen.a₁_pos hgen.b₁_pos c.dist_P_A c.dist_X_P h1b).2.1
  have hu₂ := (fold_unit_dir_of_boundary hgen.a₂_pos hgen.b₂_pos c.dist_Q_B c.dist_X_Q h2b).1
  have hQB := (fold_unit_dir_of_boundary hgen.a₂_pos hgen.b₂_pos c.dist_Q_B c.dist_X_Q h2b).2.1
  let σ₁₂ := crossSignBool (EuclideanGeometry.planarCross (c.Q - c.P) (c.X - c.P))
  let s₃ := crossSignBool (EuclideanGeometry.planarCross (c.X - C) (c.R - C))
  have hc1 : 0 < ⟪c.P - A, u₁⟫ := by
    rw [hPA, real_inner_smul_left, real_inner_self_eq_norm_sq, hu₁, one_pow, mul_one]
    exact hgen.a₁_pos
  have hc2 : 0 < ⟪c.Q - B, u₂⟫ := by
    rw [hQB, real_inner_smul_left, real_inner_self_eq_norm_sq, hu₂, one_pow, mul_one]
    exact hgen.a₂_pos
  refine ⟨u₁, u₂, hu₁, hu₂, σ₁₂, s₃, ?_⟩
  simp only [cornerLeg12Chart_source, Set.mem_ofPred_eq]
  exact ⟨hc1, hc2, hPQ.1, hPQ.2, mul_crossSignBool_pos hQPX, mul_crossSignBool_pos h3⟩

/-- Every spider configuration belongs to the source of some chart in `spiderAtlas`. -/
theorem exists_chart_mem_spiderAtlas {A B C : Plane} {a₁ b₁ a₂ b₂ a₃ b₃ : ℝ}
    (hgen : IsGenericSpider A B C a₁ b₁ a₂ b₂ a₃ b₃)
    (c : SpiderConfiguration A B C a₁ b₁ a₂ b₂ a₃ b₃)
    [hne : Nonempty (SpiderConfiguration A B C a₁ b₁ a₂ b₂ a₃ b₃)] :
    ∃ e ∈ spiderAtlas A B C hgen, c ∈ e.source := by
  let : Nonempty (SpiderConfiguration B C A a₂ b₂ a₃ b₃ a₁ b₁) :=
    nonempty_spiderConfiguration_rotate hne
  let : Nonempty (SpiderConfiguration C A B a₃ b₃ a₁ b₁ a₂ b₂) :=
    nonempty_spiderConfiguration_rotate (nonempty_spiderConfiguration_rotate hne)
  by_cases h1 : EuclideanGeometry.planarCross (c.X - A) (c.P - A) = 0 <;>
  by_cases h2 : EuclideanGeometry.planarCross (c.X - B) (c.Q - B) = 0 <;>
  by_cases h3 : EuclideanGeometry.planarCross (c.X - C) (c.R - C) = 0
  · exfalso
    have hcW : c.X ∈ threeHoleWorkspace A B C (a₁ + b₁) (a₂ + b₂) (a₃ + b₃)
        |a₁ - b₁| |a₂ - b₂| |a₃ - b₃| := by
      rw [← range_spiderProj_eq_threeHoleWorkspace hgen.a₁_pos.le hgen.b₁_pos.le
        hgen.a₂_pos.le hgen.b₂_pos.le hgen.a₃_pos.le hgen.b₃_pos.le
        hgen.a₁_ne_b₁ hgen.a₂_ne_b₂ hgen.a₃_ne_b₃]
      exact ⟨c, spiderProj_def c⟩
    exact hgen.not_three_boundary c.X hcW
      ⟨boundary_of_planarCross_eq_zero c.dist_P_A c.dist_X_P h1,
       boundary_of_planarCross_eq_zero c.dist_Q_B c.dist_X_Q h2,
       boundary_of_planarCross_eq_zero c.dist_R_C c.dist_X_R h3⟩
  · obtain ⟨u₁, u₂, hu₁, hu₂, σ₁₂, s₃, hc⟩ := cornerLeg12_exists_chart hgen c h1 h2 h3
    refine ⟨_, ?_, hc⟩
    simp only [spiderAtlas, Set.mem_union, Set.mem_ofPred_eq]
    exact Or.inl (Or.inl (Or.inr ⟨u₁, u₂, hu₁, hu₂, σ₁₂, s₃, rfl⟩))
  · obtain ⟨u₁, u₂, hu₁, hu₂, σ₁₂, s₃, hc⟩ :=
      cornerLeg12_exists_chart hgen.rotate.rotate (rotateConfig (rotateConfig c))
        (by simpa [rotateConfig_X, rotateConfig_P] using h3)
        (by simpa [rotateConfig_X, rotateConfig_Q] using h1)
        (by simpa [rotateConfig_X, rotateConfig_R] using h2)
    refine ⟨rotateChart (rotateChart (cornerLeg12Chart C A B
        hgen.rotate.rotate.a₁_pos hgen.rotate.rotate.b₁_pos
        hgen.rotate.rotate.a₂_pos hgen.rotate.rotate.b₂_pos
        hgen.rotate.rotate.a₃_pos.le hgen.rotate.rotate.b₃_pos.le
        u₁ hu₁ u₂ hu₂ σ₁₂ s₃)), ?_, ?_⟩
    · simp only [spiderAtlas, Set.mem_union, Set.mem_ofPred_eq]
      exact Or.inr ⟨u₁, u₂, hu₁, hu₂, σ₁₂, s₃, rfl⟩
    · simpa only [rotateChart_source, Set.mem_preimage] using hc
  · obtain ⟨u₁, hu₁, ε₁, s₂, s₃, hc⟩ := foldLeg1_exists_chart hgen c h1 h2 h3
    refine ⟨_, ?_, hc⟩
    simp only [spiderAtlas, Set.mem_union, Set.mem_ofPred_eq]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr ⟨u₁, hu₁, ε₁, s₂, s₃, rfl⟩)))))
  · obtain ⟨u₁, u₂, hu₁, hu₂, σ₁₂, s₃, hc⟩ :=
      cornerLeg12_exists_chart hgen.rotate (rotateConfig c)
        (by simpa [rotateConfig_X, rotateConfig_P] using h2)
        (by simpa [rotateConfig_X, rotateConfig_Q] using h3)
        (by simpa [rotateConfig_X, rotateConfig_R] using h1)
    refine ⟨rotateChart (cornerLeg12Chart B C A
        hgen.rotate.a₁_pos hgen.rotate.b₁_pos hgen.rotate.a₂_pos hgen.rotate.b₂_pos
        hgen.rotate.a₃_pos.le hgen.rotate.b₃_pos.le u₁ hu₁ u₂ hu₂ σ₁₂ s₃), ?_, ?_⟩
    · simp only [spiderAtlas, Set.mem_union, Set.mem_ofPred_eq]
      exact Or.inl (Or.inr ⟨u₁, u₂, hu₁, hu₂, σ₁₂, s₃, rfl⟩)
    · simpa only [rotateChart_source, Set.mem_preimage] using hc
  · obtain ⟨u₁, hu₁, ε₁, s₂, s₃, hc⟩ :=
      foldLeg1_exists_chart hgen.rotate (rotateConfig c)
        (by simpa [rotateConfig_X, rotateConfig_P] using h2)
        (by simpa [rotateConfig_X, rotateConfig_Q] using h3)
        (by simpa [rotateConfig_X, rotateConfig_R] using h1)
    refine ⟨rotateChart (foldLeg1Chart B C A
        hgen.rotate.a₁_pos hgen.rotate.b₁_pos hgen.rotate.a₂_pos.le hgen.rotate.b₂_pos.le
        hgen.rotate.a₃_pos.le hgen.rotate.b₃_pos.le u₁ hu₁ ε₁ s₂ s₃), ?_, ?_⟩
    · simp only [spiderAtlas, Set.mem_union, Set.mem_ofPred_eq]
      exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr ⟨u₁, hu₁, ε₁, s₂, s₃, rfl⟩))))
    · simpa only [rotateChart_source, Set.mem_preimage] using hc
  · obtain ⟨u₁, hu₁, ε₁, s₂, s₃, hc⟩ :=
      foldLeg1_exists_chart hgen.rotate.rotate (rotateConfig (rotateConfig c))
        (by simpa [rotateConfig_X, rotateConfig_P] using h3)
        (by simpa [rotateConfig_X, rotateConfig_Q] using h1)
        (by simpa [rotateConfig_X, rotateConfig_R] using h2)
    refine ⟨rotateChart (rotateChart (foldLeg1Chart C A B
        hgen.rotate.rotate.a₁_pos hgen.rotate.rotate.b₁_pos
        hgen.rotate.rotate.a₂_pos.le hgen.rotate.rotate.b₂_pos.le
        hgen.rotate.rotate.a₃_pos.le hgen.rotate.rotate.b₃_pos.le
        u₁ hu₁ ε₁ s₂ s₃)), ?_, ?_⟩
    · simp only [spiderAtlas, Set.mem_union, Set.mem_ofPred_eq]
      exact Or.inl (Or.inl (Or.inl (Or.inr ⟨u₁, hu₁, ε₁, s₂, s₃, rfl⟩)))
    · simpa only [rotateChart_source, Set.mem_preimage] using hc
  · refine ⟨interiorChart A B C hgen.a₁_pos.le hgen.b₁_pos.le hgen.a₂_pos.le hgen.b₂_pos.le
        hgen.a₃_pos.le hgen.b₃_pos.le
        (crossSignBool (EuclideanGeometry.planarCross (c.X - A) (c.P - A)))
        (crossSignBool (EuclideanGeometry.planarCross (c.X - B) (c.Q - B)))
        (crossSignBool (EuclideanGeometry.planarCross (c.X - C) (c.R - C))), ?_, ?_⟩
    · simp only [spiderAtlas, Set.mem_union, Set.mem_ofPred_eq]
      exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl ⟨_, _, _, rfl⟩)))))
    · simp only [interiorChart_source, Set.mem_ofPred_eq]
      exact ⟨mul_crossSignBool_pos h1, mul_crossSignBool_pos h2, mul_crossSignBool_pos h3⟩

/-- Preferred local chart chosen in `spiderAtlas` at `c`. -/
noncomputable def spiderChartAt {A B C : Plane} {a₁ b₁ a₂ b₂ a₃ b₃ : ℝ}
    (hgen : IsGenericSpider A B C a₁ b₁ a₂ b₂ a₃ b₃)
    (c : SpiderConfiguration A B C a₁ b₁ a₂ b₂ a₃ b₃)
    [Nonempty (SpiderConfiguration A B C a₁ b₁ a₂ b₂ a₃ b₃)] :
    OpenPartialHomeomorph (SpiderConfiguration A B C a₁ b₁ a₂ b₂ a₃ b₃) Plane :=
  Classical.choose (exists_chart_mem_spiderAtlas hgen c)

theorem spiderChartAt_mem_spiderAtlas {A B C : Plane} {a₁ b₁ a₂ b₂ a₃ b₃ : ℝ}
    (hgen : IsGenericSpider A B C a₁ b₁ a₂ b₂ a₃ b₃)
    (c : SpiderConfiguration A B C a₁ b₁ a₂ b₂ a₃ b₃)
    [Nonempty (SpiderConfiguration A B C a₁ b₁ a₂ b₂ a₃ b₃)] :
    spiderChartAt hgen c ∈ spiderAtlas A B C hgen :=
  (Classical.choose_spec (exists_chart_mem_spiderAtlas hgen c)).1

theorem mem_spiderChartAt_source {A B C : Plane} {a₁ b₁ a₂ b₂ a₃ b₃ : ℝ}
    (hgen : IsGenericSpider A B C a₁ b₁ a₂ b₂ a₃ b₃)
    (c : SpiderConfiguration A B C a₁ b₁ a₂ b₂ a₃ b₃)
    [Nonempty (SpiderConfiguration A B C a₁ b₁ a₂ b₂ a₃ b₃)] :
    c ∈ (spiderChartAt hgen c).source :=
  (Classical.choose_spec (exists_chart_mem_spiderAtlas hgen c)).2

noncomputable instance instChartedSpaceSpiderConfiguration (A B C : Plane)
    (a₁ b₁ a₂ b₂ a₃ b₃ : ℝ) [Fact (IsGenericSpider A B C a₁ b₁ a₂ b₂ a₃ b₃)] :
    ChartedSpace Plane (SpiderConfiguration A B C a₁ b₁ a₂ b₂ a₃ b₃) :=
  { atlas := @dite _ (Nonempty (SpiderConfiguration A B C a₁ b₁ a₂ b₂ a₃ b₃))
      (Classical.propDecidable _)
      (fun h ↦ let : Nonempty _ := h; spiderAtlas A B C Fact.out) (fun _ ↦ ∅)
    chartAt := fun c ↦ let : Nonempty _ := ⟨c⟩; spiderChartAt Fact.out c
    mem_chart_source := fun c ↦ let : Nonempty _ := ⟨c⟩; mem_spiderChartAt_source Fact.out c
    chart_mem_atlas := fun c ↦ by
      let : Nonempty (SpiderConfiguration A B C a₁ b₁ a₂ b₂ a₃ b₃) := ⟨c⟩
      change spiderChartAt Fact.out c ∈
        @dite _ (Nonempty (SpiderConfiguration A B C a₁ b₁ a₂ b₂ a₃ b₃))
          (Classical.propDecidable _)
          (fun h ↦ let : Nonempty _ := h; spiderAtlas A B C Fact.out) (fun _ ↦ ∅)
      rw [dite_eq_left ⟨c⟩]
      exact spiderChartAt_mem_spiderAtlas Fact.out c }

theorem atlas_spiderConfiguration_eq (A B C : Plane) (a₁ b₁ a₂ b₂ a₃ b₃ : ℝ)
    [Fact (IsGenericSpider A B C a₁ b₁ a₂ b₂ a₃ b₃)]
    [hne : Nonempty (SpiderConfiguration A B C a₁ b₁ a₂ b₂ a₃ b₃)] :
    atlas Plane (SpiderConfiguration A B C a₁ b₁ a₂ b₂ a₃ b₃) = spiderAtlas A B C Fact.out := by
  change @dite _ (Nonempty (SpiderConfiguration A B C a₁ b₁ a₂ b₂ a₃ b₃))
    (Classical.propDecidable _)
    (fun h ↦ let : Nonempty _ := h; spiderAtlas A B C Fact.out) (fun _ ↦ ∅) =
    spiderAtlas A B C Fact.out
  exact dite_eq_left hne

private lemma atlas_spiderConfiguration_eq_empty {A B C : Plane} {a₁ b₁ a₂ b₂ a₃ b₃ : ℝ}
    [Fact (IsGenericSpider A B C a₁ b₁ a₂ b₂ a₃ b₃)]
    (hne : ¬Nonempty (SpiderConfiguration A B C a₁ b₁ a₂ b₂ a₃ b₃)) :
    atlas Plane (SpiderConfiguration A B C a₁ b₁ a₂ b₂ a₃ b₃) = ∅ := by
  change @dite _ (Nonempty (SpiderConfiguration A B C a₁ b₁ a₂ b₂ a₃ b₃))
    (Classical.propDecidable _)
    (fun h ↦ let : Nonempty _ := h; spiderAtlas A B C Fact.out) (fun _ ↦ ∅) = ∅
  exact dite_eq_right hne

private structure ChartBundle (A B C : Plane) (a₁ b₁ a₂ b₂ a₃ b₃ : ℝ) where
  chart : OpenPartialHomeomorph (SpiderConfiguration A B C a₁ b₁ a₂ b₂ a₃ b₃) Plane
  fwd : Plane × Plane × Plane × Plane → Plane
  contDiff_fwd : ContDiff ℝ ∞ fwd
  chart_eq_fwd : ∀ c ∈ chart.source, chart c = fwd c.toProd
  amb : Plane → Plane × Plane × Plane × Plane
  contDiffOn_amb : ContDiffOn ℝ ∞ amb chart.target
  symm_eq_amb : ∀ y ∈ chart.target, (chart.symm y).toProd = amb y
  det_pos_at_interior : ∀ y ∈ chart.target, IsInteriorConfig (chart.symm y) →
    0 < orientSign (chart.symm y) *
      LinearMap.det (fderiv ℝ (fun z ↦ (amb z).1) y : Plane →ₗ[ℝ] Plane)
  dense_interior : ∀ y ∈ chart.target, ∀ δ > 0,
    ∃ y' ∈ chart.target ∩ Metric.ball y δ, IsInteriorConfig (chart.symm y')

private lemma ChartBundle.contDiffOn_trans {A B C : Plane} {a₁ b₁ a₂ b₂ a₃ b₃ : ℝ}
    (cb₁ cb₂ : ChartBundle A B C a₁ b₁ a₂ b₂ a₃ b₃) :
    ContDiffOn ℝ ∞ (cb₂.chart ∘ cb₁.chart.symm)
      (cb₁.chart.target ∩ cb₁.chart.symm ⁻¹' cb₂.chart.source) := by
  refine (cb₂.contDiff_fwd.comp_contDiffOn (cb₁.contDiffOn_amb.mono inter_subset_left)).congr ?_
  intro y hy
  simp only [Function.comp_def]
  rw [cb₂.chart_eq_fwd _ hy.2, cb₁.symm_eq_amb y hy.1]

private noncomputable def rotateChartBundle {A B C : Plane} {a₁ b₁ a₂ b₂ a₃ b₃ : ℝ}
    (b : ChartBundle B C A a₂ b₂ a₃ b₃ a₁ b₁) :
    ChartBundle A B C a₁ b₁ a₂ b₂ a₃ b₃ where
  chart := rotateChart b.chart
  fwd := fun p ↦ b.fwd (p.1, p.2.2.1, p.2.2.2, p.2.1)
  contDiff_fwd := b.contDiff_fwd.comp
    (contDiff_fst.prodMk ((contDiff_fst.comp (contDiff_snd.comp contDiff_snd)).prodMk
      ((contDiff_snd.comp (contDiff_snd.comp contDiff_snd)).prodMk
        (contDiff_fst.comp contDiff_snd))))
  chart_eq_fwd c hc := by
    rw [rotateChart_source] at hc
    rw [rotateChart_apply, b.chart_eq_fwd (rotateConfig c) hc]
    simp [SpiderConfiguration.toProd_def]
  amb := fun y ↦ ((b.amb y).1, (b.amb y).2.2.2, (b.amb y).2.1, (b.amb y).2.2.1)
  contDiffOn_amb := by
    rw [rotateChart_target]
    exact (contDiff_fst.comp_contDiffOn b.contDiffOn_amb).prodMk
      (((contDiff_snd.comp (contDiff_snd.comp contDiff_snd)).comp_contDiffOn
          b.contDiffOn_amb).prodMk
        (((contDiff_fst.comp contDiff_snd).comp_contDiffOn b.contDiffOn_amb).prodMk
          ((contDiff_fst.comp (contDiff_snd.comp contDiff_snd)).comp_contDiffOn
            b.contDiffOn_amb)))
  symm_eq_amb y hy := by
    rw [rotateChart_target] at hy
    have hs := b.symm_eq_amb y hy
    rw [rotateChart_symm_apply]
    simp only [SpiderConfiguration.toProd_def, rotateConfig_X, rotateConfig_P, rotateConfig_Q,
      rotateConfig_R] at hs ⊢
    rcases Prod.ext_iff.mp hs with ⟨hX, h1⟩
    rcases Prod.ext_iff.mp h1 with ⟨hP, h2⟩
    rcases Prod.ext_iff.mp h2 with ⟨hQ, hR⟩
    exact Prod.ext hX (Prod.ext hR (Prod.ext hP hQ))
  det_pos_at_interior y hy hint := by
    rw [rotateChart_target] at hy
    have hint' : IsInteriorConfig (b.chart.symm y) := by
      rw [rotateChart_symm_apply, isInteriorConfig_rotateConfig, isInteriorConfig_rotateConfig]
        at hint
      exact hint
    have hdet := b.det_pos_at_interior y hy hint'
    rw [rotateChart_symm_apply, orientSign_rotateConfig, orientSign_rotateConfig]
    exact hdet
  dense_interior y hy δ hδ := by
    rw [rotateChart_target] at hy ⊢
    obtain ⟨y', hy', hint'⟩ := b.dense_interior y hy δ hδ
    refine ⟨y', hy', ?_⟩
    rw [rotateChart_symm_apply, isInteriorConfig_rotateConfig, isInteriorConfig_rotateConfig]
    exact hint'

private noncomputable def interiorChartBundle (A B C : Plane) {a₁ b₁ a₂ b₂ a₃ b₃ : ℝ}
    (ha₁ : 0 ≤ a₁) (hb₁ : 0 ≤ b₁) (ha₂ : 0 ≤ a₂) (hb₂ : 0 ≤ b₂)
    (ha₃ : 0 ≤ a₃) (hb₃ : 0 ≤ b₃) (s₁ s₂ s₃ : Bool)
    [Nonempty (SpiderConfiguration A B C a₁ b₁ a₂ b₂ a₃ b₃)] :
    ChartBundle A B C a₁ b₁ a₂ b₂ a₃ b₃ where
  chart := interiorChart A B C ha₁ hb₁ ha₂ hb₂ ha₃ hb₃ s₁ s₂ s₃
  fwd := fun p ↦ orientReflectCLM (xor s₁ (xor s₂ s₃)) p.1
  contDiff_fwd := interiorChart_contDiff_fwd s₁ s₂ s₃
  chart_eq_fwd c _ := interiorChart_eq_fwd A B C ha₁ hb₁ ha₂ hb₂ ha₃ hb₃ s₁ s₂ s₃ c
  amb := interiorAmb A B C a₁ b₁ a₂ b₂ a₃ b₃ s₁ s₂ s₃
  contDiffOn_amb := interiorChart_contDiffOn_amb A B C ha₁ hb₁ ha₂ hb₂ ha₃ hb₃ s₁ s₂ s₃
  symm_eq_amb _ hy := interiorChart_symm_toProd A B C ha₁ hb₁ ha₂ hb₂ ha₃ hb₃ s₁ s₂ s₃ hy
  det_pos_at_interior _ hy _ :=
    interiorChart_det_pos A B C ha₁ hb₁ ha₂ hb₂ ha₃ hb₃ s₁ s₂ s₃ hy
  dense_interior _ hy _ hδ :=
    interiorChart_dense_interior A B C ha₁ hb₁ ha₂ hb₂ ha₃ hb₃ s₁ s₂ s₃ hy hδ

private noncomputable def foldLeg1ChartBundle (A B C : Plane) {a₁ b₁ a₂ b₂ a₃ b₃ : ℝ}
    (ha₁ : 0 < a₁) (hb₁ : 0 < b₁) (ha₂ : 0 ≤ a₂) (hb₂ : 0 ≤ b₂)
    (ha₃ : 0 ≤ a₃) (hb₃ : 0 ≤ b₃) (u₁ : Plane) (hu₁ : ‖u₁‖ = 1) (ε₁ s₂ s₃ : Bool)
    [Nonempty (SpiderConfiguration A B C a₁ b₁ a₂ b₂ a₃ b₃)] :
    ChartBundle A B C a₁ b₁ a₂ b₂ a₃ b₃ where
  chart := foldLeg1Chart A B C ha₁ hb₁ ha₂ hb₂ ha₃ hb₃ u₁ hu₁ ε₁ s₂ s₃
  fwd := fun p ↦ orientReflectCLM (!(xor s₂ s₃))
    (⟪p.2.1 - A, EuclideanGeometry.rot90 u₁⟫ • planeBasisVec0 +
      ⟪p.1 - p.2.1, EuclideanGeometry.rot90 (signBool ε₁ • u₁)⟫ • planeBasisVec1)
  contDiff_fwd := foldLeg1Chart_contDiff_fwd A u₁ ε₁ s₂ s₃
  chart_eq_fwd c _ := foldLeg1Chart_eq_fwd A B C ha₁ hb₁ ha₂ hb₂ ha₃ hb₃ u₁ hu₁ ε₁ s₂ s₃ c
  amb := foldAmb A B C u₁ a₁ b₁ a₂ b₂ a₃ b₃ ε₁ s₂ s₃
  contDiffOn_amb := foldLeg1Chart_contDiffOn_amb A B C ha₁ hb₁ ha₂ hb₂ ha₃ hb₃ u₁ hu₁ ε₁ s₂ s₃
  symm_eq_amb _ hy := foldLeg1Chart_symm_toProd A B C ha₁ hb₁ ha₂ hb₂ ha₃ hb₃ u₁ hu₁ ε₁ s₂ s₃ hy
  det_pos_at_interior _ hy hint :=
    foldLeg1Chart_det_pos A B C ha₁ hb₁ ha₂ hb₂ ha₃ hb₃ u₁ hu₁ ε₁ s₂ s₃ hy hint
  dense_interior _ hy _ hδ :=
    foldLeg1Chart_dense_interior A B C ha₁ hb₁ ha₂ hb₂ ha₃ hb₃ u₁ hu₁ ε₁ s₂ s₃ hy hδ

private noncomputable def cornerLeg12ChartBundle (A B C : Plane) {a₁ b₁ a₂ b₂ a₃ b₃ : ℝ}
    (ha₁ : 0 < a₁) (hb₁ : 0 < b₁) (hne₁ : a₁ ≠ b₁) (ha₂ : 0 < a₂) (hb₂ : 0 < b₂)
    (ha₃ : 0 ≤ a₃) (hb₃ : 0 ≤ b₃) (u₁ : Plane) (hu₁ : ‖u₁‖ = 1) (u₂ : Plane) (hu₂ : ‖u₂‖ = 1)
    (σ₁₂ s₃ : Bool) [Nonempty (SpiderConfiguration A B C a₁ b₁ a₂ b₂ a₃ b₃)] :
    ChartBundle A B C a₁ b₁ a₂ b₂ a₃ b₃ where
  chart := cornerLeg12Chart A B C ha₁ hb₁ ha₂ hb₂ ha₃ hb₃ u₁ hu₁ u₂ hu₂ σ₁₂ s₃
  fwd := fun p ↦ orientReflectCLM (xor σ₁₂ s₃)
    (⟪p.2.1 - A, EuclideanGeometry.rot90 u₁⟫ • planeBasisVec0 +
      ⟪p.2.2.1 - B, EuclideanGeometry.rot90 u₂⟫ • planeBasisVec1)
  contDiff_fwd := cornerLeg12Chart_contDiff_fwd A B u₁ u₂ σ₁₂ s₃
  chart_eq_fwd c _ :=
    cornerLeg12Chart_eq_fwd A B C ha₁ hb₁ ha₂ hb₂ ha₃ hb₃ u₁ hu₁ u₂ hu₂ σ₁₂ s₃ c
  amb := cornerAmb A B C u₁ u₂ a₁ b₁ a₂ b₂ a₃ b₃ σ₁₂ s₃
  contDiffOn_amb :=
    cornerLeg12Chart_contDiffOn_amb A B C ha₁ hb₁ ha₂ hb₂ ha₃ hb₃ u₁ hu₁ u₂ hu₂ σ₁₂ s₃
  symm_eq_amb _ hy :=
    cornerLeg12Chart_symm_toProd A B C ha₁ hb₁ ha₂ hb₂ ha₃ hb₃ u₁ hu₁ u₂ hu₂ σ₁₂ s₃ hy
  det_pos_at_interior _ hy hint :=
    cornerLeg12Chart_det_pos A B C ha₁ hb₁ ha₂ hb₂ ha₃ hb₃ u₁ hu₁ u₂ hu₂ σ₁₂ s₃ hy hint
  dense_interior _ hy _ hδ :=
    cornerLeg12Chart_dense_interior A B C ha₁ hb₁ hne₁ ha₂ hb₂ ha₃ hb₃ u₁ hu₁ u₂ hu₂ σ₁₂ s₃ hy hδ

private lemma exists_chartBundle_of_mem_spiderAtlas {A B C : Plane} {a₁ b₁ a₂ b₂ a₃ b₃ : ℝ}
    (hgen : IsGenericSpider A B C a₁ b₁ a₂ b₂ a₃ b₃)
    [hne : Nonempty (SpiderConfiguration A B C a₁ b₁ a₂ b₂ a₃ b₃)]
    {e : OpenPartialHomeomorph (SpiderConfiguration A B C a₁ b₁ a₂ b₂ a₃ b₃) Plane}
    (he : e ∈ spiderAtlas A B C hgen) :
    ∃ b : ChartBundle A B C a₁ b₁ a₂ b₂ a₃ b₃, b.chart = e := by
  let : Nonempty (SpiderConfiguration B C A a₂ b₂ a₃ b₃ a₁ b₁) :=
    nonempty_spiderConfiguration_rotate hne
  let : Nonempty (SpiderConfiguration C A B a₃ b₃ a₁ b₁ a₂ b₂) :=
    nonempty_spiderConfiguration_rotate (nonempty_spiderConfiguration_rotate hne)
  simp only [spiderAtlas, Set.mem_union, Set.mem_ofPred_eq] at he
  rcases he with (((((⟨s₁, s₂, s₃, rfl⟩ | ⟨u₁, hu₁, ε₁, s₂, s₃, rfl⟩) |
      ⟨u₁, hu₁, ε₁, s₂, s₃, rfl⟩) | ⟨u₁, hu₁, ε₁, s₂, s₃, rfl⟩) |
      ⟨u₁, u₂, hu₁, hu₂, σ₁₂, s₃, rfl⟩) | ⟨u₁, u₂, hu₁, hu₂, σ₁₂, s₃, rfl⟩) |
      ⟨u₁, u₂, hu₁, hu₂, σ₁₂, s₃, rfl⟩
  · exact ⟨interiorChartBundle A B C hgen.a₁_pos.le hgen.b₁_pos.le hgen.a₂_pos.le
      hgen.b₂_pos.le hgen.a₃_pos.le hgen.b₃_pos.le s₁ s₂ s₃, rfl⟩
  · exact ⟨foldLeg1ChartBundle A B C hgen.a₁_pos hgen.b₁_pos hgen.a₂_pos.le hgen.b₂_pos.le
      hgen.a₃_pos.le hgen.b₃_pos.le u₁ hu₁ ε₁ s₂ s₃, rfl⟩
  · exact ⟨rotateChartBundle (foldLeg1ChartBundle B C A hgen.rotate.a₁_pos hgen.rotate.b₁_pos
      hgen.rotate.a₂_pos.le hgen.rotate.b₂_pos.le hgen.rotate.a₃_pos.le hgen.rotate.b₃_pos.le
      u₁ hu₁ ε₁ s₂ s₃), rfl⟩
  · exact ⟨rotateChartBundle (rotateChartBundle (foldLeg1ChartBundle C A B
      hgen.rotate.rotate.a₁_pos hgen.rotate.rotate.b₁_pos hgen.rotate.rotate.a₂_pos.le
      hgen.rotate.rotate.b₂_pos.le hgen.rotate.rotate.a₃_pos.le hgen.rotate.rotate.b₃_pos.le
      u₁ hu₁ ε₁ s₂ s₃)), rfl⟩
  · exact ⟨cornerLeg12ChartBundle A B C hgen.a₁_pos hgen.b₁_pos hgen.a₁_ne_b₁ hgen.a₂_pos
      hgen.b₂_pos hgen.a₃_pos.le hgen.b₃_pos.le u₁ hu₁ u₂ hu₂ σ₁₂ s₃, rfl⟩
  · exact ⟨rotateChartBundle (cornerLeg12ChartBundle B C A hgen.rotate.a₁_pos hgen.rotate.b₁_pos
      hgen.rotate.a₁_ne_b₁ hgen.rotate.a₂_pos hgen.rotate.b₂_pos hgen.rotate.a₃_pos.le
      hgen.rotate.b₃_pos.le u₁ hu₁ u₂ hu₂ σ₁₂ s₃), rfl⟩
  · exact ⟨rotateChartBundle (rotateChartBundle (cornerLeg12ChartBundle C A B
      hgen.rotate.rotate.a₁_pos hgen.rotate.rotate.b₁_pos hgen.rotate.rotate.a₁_ne_b₁
      hgen.rotate.rotate.a₂_pos hgen.rotate.rotate.b₂_pos hgen.rotate.rotate.a₃_pos.le
      hgen.rotate.rotate.b₃_pos.le u₁ hu₁ u₂ hu₂ σ₁₂ s₃)), rfl⟩

instance instIsManifoldSpiderConfiguration (A B C : Plane) (a₁ b₁ a₂ b₂ a₃ b₃ : ℝ)
    [Fact (IsGenericSpider A B C a₁ b₁ a₂ b₂ a₃ b₃)] :
    IsManifold 𝓘(ℝ, Plane) ∞ (SpiderConfiguration A B C a₁ b₁ a₂ b₂ a₃ b₃) := by
  refine isManifold_of_contDiffOn 𝓘(ℝ, Plane) ∞ (SpiderConfiguration A B C a₁ b₁ a₂ b₂ a₃ b₃)
    fun e e' he he' ↦ ?_
  by_cases hne : Nonempty (SpiderConfiguration A B C a₁ b₁ a₂ b₂ a₃ b₃)
  · rw [atlas_spiderConfiguration_eq A B C a₁ b₁ a₂ b₂ a₃ b₃] at he he'
    obtain ⟨cb₁, rfl⟩ := exists_chartBundle_of_mem_spiderAtlas Fact.out he
    obtain ⟨cb₂, rfl⟩ := exists_chartBundle_of_mem_spiderAtlas Fact.out he'
    simpa only [modelWithCornersSelf_coe, Function.comp_id, modelWithCornersSelf_coe_symm,
      Function.id_comp, Set.preimage_id, Set.range_id, Set.inter_univ,
      OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.symm_source,
      OpenPartialHomeomorph.symm_target, OpenPartialHomeomorph.coe_trans,
      OpenPartialHomeomorph.coe_toPartialEquiv_symm] using cb₁.contDiffOn_trans cb₂
  · rw [atlas_spiderConfiguration_eq_empty hne] at he
    exact absurd he (Set.notMem_empty e)

theorem interiorChart_mem_atlas (A B C : Plane) (a₁ b₁ a₂ b₂ a₃ b₃ : ℝ)
    [Fact (IsGenericSpider A B C a₁ b₁ a₂ b₂ a₃ b₃)] (s₁ s₂ s₃ : Bool)
    [Nonempty (SpiderConfiguration A B C a₁ b₁ a₂ b₂ a₃ b₃)] :
    interiorChart A B C
      (Fact.out : IsGenericSpider A B C a₁ b₁ a₂ b₂ a₃ b₃).a₁_pos.le
      (Fact.out : IsGenericSpider A B C a₁ b₁ a₂ b₂ a₃ b₃).b₁_pos.le
      (Fact.out : IsGenericSpider A B C a₁ b₁ a₂ b₂ a₃ b₃).a₂_pos.le
      (Fact.out : IsGenericSpider A B C a₁ b₁ a₂ b₂ a₃ b₃).b₂_pos.le
      (Fact.out : IsGenericSpider A B C a₁ b₁ a₂ b₂ a₃ b₃).a₃_pos.le
      (Fact.out : IsGenericSpider A B C a₁ b₁ a₂ b₂ a₃ b₃).b₃_pos.le s₁ s₂ s₃ ∈
      atlas Plane (SpiderConfiguration A B C a₁ b₁ a₂ b₂ a₃ b₃) := by
  rw [atlas_spiderConfiguration_eq A B C a₁ b₁ a₂ b₂ a₃ b₃]
  simp only [spiderAtlas, Set.mem_union, Set.mem_ofPred_eq]
  exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl ⟨s₁, s₂, s₃, rfl⟩)))))

theorem foldLeg1Chart_mem_atlas (A B C : Plane) (a₁ b₁ a₂ b₂ a₃ b₃ : ℝ)
    [Fact (IsGenericSpider A B C a₁ b₁ a₂ b₂ a₃ b₃)] (u₁ : Plane) (hu₁ : ‖u₁‖ = 1)
    (ε₁ s₂ s₃ : Bool) [Nonempty (SpiderConfiguration A B C a₁ b₁ a₂ b₂ a₃ b₃)] :
    foldLeg1Chart A B C
      (Fact.out : IsGenericSpider A B C a₁ b₁ a₂ b₂ a₃ b₃).a₁_pos
      (Fact.out : IsGenericSpider A B C a₁ b₁ a₂ b₂ a₃ b₃).b₁_pos
      (Fact.out : IsGenericSpider A B C a₁ b₁ a₂ b₂ a₃ b₃).a₂_pos.le
      (Fact.out : IsGenericSpider A B C a₁ b₁ a₂ b₂ a₃ b₃).b₂_pos.le
      (Fact.out : IsGenericSpider A B C a₁ b₁ a₂ b₂ a₃ b₃).a₃_pos.le
      (Fact.out : IsGenericSpider A B C a₁ b₁ a₂ b₂ a₃ b₃).b₃_pos.le
      u₁ hu₁ ε₁ s₂ s₃ ∈
      atlas Plane (SpiderConfiguration A B C a₁ b₁ a₂ b₂ a₃ b₃) := by
  rw [atlas_spiderConfiguration_eq A B C a₁ b₁ a₂ b₂ a₃ b₃]
  simp only [spiderAtlas, Set.mem_union, Set.mem_ofPred_eq]
  exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr ⟨u₁, hu₁, ε₁, s₂, s₃, rfl⟩)))))

theorem rotateChart_foldLeg1Chart_mem_atlas (A B C : Plane) (a₁ b₁ a₂ b₂ a₃ b₃ : ℝ)
    [Fact (IsGenericSpider A B C a₁ b₁ a₂ b₂ a₃ b₃)] (u₁ : Plane) (hu₁ : ‖u₁‖ = 1)
    (ε₁ s₂ s₃ : Bool) [Nonempty (SpiderConfiguration A B C a₁ b₁ a₂ b₂ a₃ b₃)]
    [Nonempty (SpiderConfiguration B C A a₂ b₂ a₃ b₃ a₁ b₁)] :
    rotateChart (foldLeg1Chart B C A
      (Fact.out : IsGenericSpider A B C a₁ b₁ a₂ b₂ a₃ b₃).rotate.a₁_pos
      (Fact.out : IsGenericSpider A B C a₁ b₁ a₂ b₂ a₃ b₃).rotate.b₁_pos
      (Fact.out : IsGenericSpider A B C a₁ b₁ a₂ b₂ a₃ b₃).rotate.a₂_pos.le
      (Fact.out : IsGenericSpider A B C a₁ b₁ a₂ b₂ a₃ b₃).rotate.b₂_pos.le
      (Fact.out : IsGenericSpider A B C a₁ b₁ a₂ b₂ a₃ b₃).rotate.a₃_pos.le
      (Fact.out : IsGenericSpider A B C a₁ b₁ a₂ b₂ a₃ b₃).rotate.b₃_pos.le
      u₁ hu₁ ε₁ s₂ s₃) ∈
      atlas Plane (SpiderConfiguration A B C a₁ b₁ a₂ b₂ a₃ b₃) := by
  rw [atlas_spiderConfiguration_eq A B C a₁ b₁ a₂ b₂ a₃ b₃]
  simp only [spiderAtlas, Set.mem_union, Set.mem_ofPred_eq]
  exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr ⟨u₁, hu₁, ε₁, s₂, s₃, rfl⟩))))

theorem rotateChart_rotateChart_foldLeg1Chart_mem_atlas (A B C : Plane) (a₁ b₁ a₂ b₂ a₃ b₃ : ℝ)
    [Fact (IsGenericSpider A B C a₁ b₁ a₂ b₂ a₃ b₃)] (u₁ : Plane) (hu₁ : ‖u₁‖ = 1)
    (ε₁ s₂ s₃ : Bool) [Nonempty (SpiderConfiguration A B C a₁ b₁ a₂ b₂ a₃ b₃)]
    [Nonempty (SpiderConfiguration C A B a₃ b₃ a₁ b₁ a₂ b₂)] :
    rotateChart (rotateChart (foldLeg1Chart C A B
      (Fact.out : IsGenericSpider A B C a₁ b₁ a₂ b₂ a₃ b₃).rotate.rotate.a₁_pos
      (Fact.out : IsGenericSpider A B C a₁ b₁ a₂ b₂ a₃ b₃).rotate.rotate.b₁_pos
      (Fact.out : IsGenericSpider A B C a₁ b₁ a₂ b₂ a₃ b₃).rotate.rotate.a₂_pos.le
      (Fact.out : IsGenericSpider A B C a₁ b₁ a₂ b₂ a₃ b₃).rotate.rotate.b₂_pos.le
      (Fact.out : IsGenericSpider A B C a₁ b₁ a₂ b₂ a₃ b₃).rotate.rotate.a₃_pos.le
      (Fact.out : IsGenericSpider A B C a₁ b₁ a₂ b₂ a₃ b₃).rotate.rotate.b₃_pos.le
      u₁ hu₁ ε₁ s₂ s₃)) ∈
      atlas Plane (SpiderConfiguration A B C a₁ b₁ a₂ b₂ a₃ b₃) := by
  rw [atlas_spiderConfiguration_eq A B C a₁ b₁ a₂ b₂ a₃ b₃]
  simp only [spiderAtlas, Set.mem_union, Set.mem_ofPred_eq]
  exact Or.inl (Or.inl (Or.inl (Or.inr ⟨u₁, hu₁, ε₁, s₂, s₃, rfl⟩)))

theorem cornerLeg12Chart_mem_atlas (A B C : Plane) (a₁ b₁ a₂ b₂ a₃ b₃ : ℝ)
    [Fact (IsGenericSpider A B C a₁ b₁ a₂ b₂ a₃ b₃)] (u₁ : Plane) (hu₁ : ‖u₁‖ = 1)
    (u₂ : Plane) (hu₂ : ‖u₂‖ = 1) (σ₁₂ s₃ : Bool)
    [Nonempty (SpiderConfiguration A B C a₁ b₁ a₂ b₂ a₃ b₃)] :
    cornerLeg12Chart A B C
      (Fact.out : IsGenericSpider A B C a₁ b₁ a₂ b₂ a₃ b₃).a₁_pos
      (Fact.out : IsGenericSpider A B C a₁ b₁ a₂ b₂ a₃ b₃).b₁_pos
      (Fact.out : IsGenericSpider A B C a₁ b₁ a₂ b₂ a₃ b₃).a₂_pos
      (Fact.out : IsGenericSpider A B C a₁ b₁ a₂ b₂ a₃ b₃).b₂_pos
      (Fact.out : IsGenericSpider A B C a₁ b₁ a₂ b₂ a₃ b₃).a₃_pos.le
      (Fact.out : IsGenericSpider A B C a₁ b₁ a₂ b₂ a₃ b₃).b₃_pos.le
      u₁ hu₁ u₂ hu₂ σ₁₂ s₃ ∈
      atlas Plane (SpiderConfiguration A B C a₁ b₁ a₂ b₂ a₃ b₃) := by
  rw [atlas_spiderConfiguration_eq A B C a₁ b₁ a₂ b₂ a₃ b₃]
  simp only [spiderAtlas, Set.mem_union, Set.mem_ofPred_eq]
  exact Or.inl (Or.inl (Or.inr ⟨u₁, u₂, hu₁, hu₂, σ₁₂, s₃, rfl⟩))

theorem rotateChart_cornerLeg12Chart_mem_atlas (A B C : Plane) (a₁ b₁ a₂ b₂ a₃ b₃ : ℝ)
    [Fact (IsGenericSpider A B C a₁ b₁ a₂ b₂ a₃ b₃)] (u₁ : Plane) (hu₁ : ‖u₁‖ = 1)
    (u₂ : Plane) (hu₂ : ‖u₂‖ = 1) (σ₁₂ s₃ : Bool)
    [Nonempty (SpiderConfiguration A B C a₁ b₁ a₂ b₂ a₃ b₃)]
    [Nonempty (SpiderConfiguration B C A a₂ b₂ a₃ b₃ a₁ b₁)] :
    rotateChart (cornerLeg12Chart B C A
      (Fact.out : IsGenericSpider A B C a₁ b₁ a₂ b₂ a₃ b₃).rotate.a₁_pos
      (Fact.out : IsGenericSpider A B C a₁ b₁ a₂ b₂ a₃ b₃).rotate.b₁_pos
      (Fact.out : IsGenericSpider A B C a₁ b₁ a₂ b₂ a₃ b₃).rotate.a₂_pos
      (Fact.out : IsGenericSpider A B C a₁ b₁ a₂ b₂ a₃ b₃).rotate.b₂_pos
      (Fact.out : IsGenericSpider A B C a₁ b₁ a₂ b₂ a₃ b₃).rotate.a₃_pos.le
      (Fact.out : IsGenericSpider A B C a₁ b₁ a₂ b₂ a₃ b₃).rotate.b₃_pos.le
      u₁ hu₁ u₂ hu₂ σ₁₂ s₃) ∈
      atlas Plane (SpiderConfiguration A B C a₁ b₁ a₂ b₂ a₃ b₃) := by
  rw [atlas_spiderConfiguration_eq A B C a₁ b₁ a₂ b₂ a₃ b₃]
  simp only [spiderAtlas, Set.mem_union, Set.mem_ofPred_eq]
  exact Or.inl (Or.inr ⟨u₁, u₂, hu₁, hu₂, σ₁₂, s₃, rfl⟩)

theorem rotateChart_rotateChart_cornerLeg12Chart_mem_atlas (A B C : Plane)
    (a₁ b₁ a₂ b₂ a₃ b₃ : ℝ) [Fact (IsGenericSpider A B C a₁ b₁ a₂ b₂ a₃ b₃)]
    (u₁ : Plane) (hu₁ : ‖u₁‖ = 1) (u₂ : Plane) (hu₂ : ‖u₂‖ = 1) (σ₁₂ s₃ : Bool)
    [Nonempty (SpiderConfiguration A B C a₁ b₁ a₂ b₂ a₃ b₃)]
    [Nonempty (SpiderConfiguration C A B a₃ b₃ a₁ b₁ a₂ b₂)] :
    rotateChart (rotateChart (cornerLeg12Chart C A B
      (Fact.out : IsGenericSpider A B C a₁ b₁ a₂ b₂ a₃ b₃).rotate.rotate.a₁_pos
      (Fact.out : IsGenericSpider A B C a₁ b₁ a₂ b₂ a₃ b₃).rotate.rotate.b₁_pos
      (Fact.out : IsGenericSpider A B C a₁ b₁ a₂ b₂ a₃ b₃).rotate.rotate.a₂_pos
      (Fact.out : IsGenericSpider A B C a₁ b₁ a₂ b₂ a₃ b₃).rotate.rotate.b₂_pos
      (Fact.out : IsGenericSpider A B C a₁ b₁ a₂ b₂ a₃ b₃).rotate.rotate.a₃_pos.le
      (Fact.out : IsGenericSpider A B C a₁ b₁ a₂ b₂ a₃ b₃).rotate.rotate.b₃_pos.le
      u₁ hu₁ u₂ hu₂ σ₁₂ s₃)) ∈
      atlas Plane (SpiderConfiguration A B C a₁ b₁ a₂ b₂ a₃ b₃) := by
  rw [atlas_spiderConfiguration_eq A B C a₁ b₁ a₂ b₂ a₃ b₃]
  simp only [spiderAtlas, Set.mem_union, Set.mem_ofPred_eq]
  exact Or.inr ⟨u₁, u₂, hu₁, hu₂, σ₁₂, s₃, rfl⟩

end AtlasAndManifold

/-! ### Section 2: Positive Transition Determinants and Smooth / Homological Orientation -/

section Orientation

private lemma det_fderiv_trans_ne_zero {A B C : Plane} {a₁ b₁ a₂ b₂ a₃ b₃ : ℝ}
    (cb₁ cb₂ : ChartBundle A B C a₁ b₁ a₂ b₂ a₃ b₃)
    {y : Plane} (hy : y ∈ cb₁.chart.target ∩ cb₁.chart.symm ⁻¹' cb₂.chart.source) :
    LinearMap.det (fderiv ℝ (cb₂.chart ∘ cb₁.chart.symm) y : Plane →ₗ[ℝ] Plane) ≠ 0 := by
  set U := cb₁.chart.target ∩ cb₁.chart.symm ⁻¹' cb₂.chart.source
  set V := cb₂.chart.target ∩ cb₂.chart.symm ⁻¹' cb₁.chart.source
  have hU : IsOpen U := (cb₁.chart.symm ≫ₕ cb₂.chart).open_source
  have hV : IsOpen V := (cb₂.chart.symm ≫ₕ cb₁.chart).open_source
  have hgy : cb₂.chart (cb₁.chart.symm y) ∈ V := by
    refine ⟨cb₂.chart.map_source hy.2, ?_⟩
    rw [Set.mem_preimage, cb₂.chart.left_inv hy.2]
    exact cb₁.chart.map_target hy.1
  have hdg : DifferentiableAt ℝ (cb₂.chart ∘ cb₁.chart.symm) y :=
    ((cb₁.contDiffOn_trans cb₂).contDiffAt (hU.mem_nhds hy)).differentiableAt (by norm_num)
  have hdh : DifferentiableAt ℝ (cb₁.chart ∘ cb₂.chart.symm) (cb₂.chart (cb₁.chart.symm y)) :=
    ((cb₂.contDiffOn_trans cb₁).contDiffAt (hV.mem_nhds hgy)).differentiableAt (by norm_num)
  have hid : (cb₁.chart ∘ cb₂.chart.symm) ∘ (cb₂.chart ∘ cb₁.chart.symm) =ᶠ[𝓝 y] id := by
    filter_upwards [hU.mem_nhds hy] with z hz
    simp only [Function.comp_def, id_eq]
    rw [cb₂.chart.left_inv hz.2, cb₁.chart.right_inv hz.1]
  have hcomp :
      fderiv ℝ (cb₁.chart ∘ cb₂.chart.symm) (cb₂.chart (cb₁.chart.symm y)) ∘L
        fderiv ℝ (cb₂.chart ∘ cb₁.chart.symm) y = ContinuousLinearMap.id ℝ Plane := by
    have hc := (hdh.hasFDerivAt.comp y hdg.hasFDerivAt).congr_of_eventuallyEq hid.symm
    rw [← hc.fderiv, fderiv_id]
  have hdet := congrArg (fun L : Plane →L[ℝ] Plane ↦ LinearMap.det (L : Plane →ₗ[ℝ] Plane)) hcomp
  have hidL : (ContinuousLinearMap.id ℝ Plane : Plane →ₗ[ℝ] Plane) = LinearMap.id := rfl
  rw [ContinuousLinearMap.toLinearMap_comp, LinearMap.det_comp, hidL, LinearMap.det_id] at hdet
  intro hz
  rw [hz, mul_zero] at hdet
  exact one_ne_zero hdet.symm

private lemma det_fderiv_interior_comp_pos {A B C : Plane} {a₁ b₁ a₂ b₂ a₃ b₃ : ℝ}
    (hgen : IsGenericSpider A B C a₁ b₁ a₂ b₂ a₃ b₃)
    (b : ChartBundle A B C a₁ b₁ a₂ b₂ a₃ b₃)
    {y : Plane} (hy : y ∈ b.chart.target) (hint : IsInteriorConfig (b.chart.symm y))
    [Nonempty (SpiderConfiguration A B C a₁ b₁ a₂ b₂ a₃ b₃)] :
    let c := b.chart.symm y
    let s₁ := crossSignBool (EuclideanGeometry.planarCross (c.X - A) (c.P - A))
    let s₂ := crossSignBool (EuclideanGeometry.planarCross (c.X - B) (c.Q - B))
    let s₃ := crossSignBool (EuclideanGeometry.planarCross (c.X - C) (c.R - C))
    let b₀ := interiorChartBundle A B C hgen.a₁_pos.le hgen.b₁_pos.le hgen.a₂_pos.le
      hgen.b₂_pos.le hgen.a₃_pos.le hgen.b₃_pos.le s₁ s₂ s₃
    c ∈ b₀.chart.source ∧
    0 < LinearMap.det (fderiv ℝ (b₀.chart ∘ b.chart.symm) y : Plane →ₗ[ℝ] Plane) := by
  intro c s₁ s₂ s₃ b₀
  have hint' := isInteriorConfig_iff.mp hint
  have hc_src : c ∈ b₀.chart.source := by
    dsimp only [b₀, interiorChartBundle]
    rw [interiorChart_source]
    exact ⟨mul_crossSignBool_pos hint'.1, mul_crossSignBool_pos hint'.2.1,
      mul_crossSignBool_pos hint'.2.2⟩
  refine ⟨hc_src, ?_⟩
  set U := b.chart.target ∩ b.chart.symm ⁻¹' b₀.chart.source
  have hU : IsOpen U := (b.chart.symm ≫ₕ b₀.chart).open_source
  have hyU : y ∈ U := ⟨hy, hc_src⟩
  let flip := xor s₁ (xor s₂ s₃)
  have heq : b₀.chart ∘ b.chart.symm =ᶠ[𝓝 y] fun z ↦ orientReflectCLM flip (b.amb z).1 := by
    filter_upwards [hU.mem_nhds hyU] with z hz
    have hprod := b.symm_eq_amb z hz.1
    have hX : (b.chart.symm z).X = (b.amb z).1 := by
      simpa only [SpiderConfiguration.toProd_def] using congrArg Prod.fst hprod
    dsimp only [Function.comp_def, b₀, interiorChartBundle]
    rw [interiorChart_apply, orientReflectCLM_apply, hX]
  have hd_amb : DifferentiableAt ℝ (fun z ↦ (b.amb z).1) y :=
    ((contDiff_fst.comp_contDiffOn b.contDiffOn_amb).contDiffAt
      (b.chart.open_target.mem_nhds hy)).differentiableAt (by norm_num)
  have hfderiv : fderiv ℝ (b₀.chart ∘ b.chart.symm) y =
      (orientReflectCLM flip).comp (fderiv ℝ (fun z ↦ (b.amb z).1) y) := by
    have hfd := ((orientReflectCLM flip).hasFDerivAt.comp y
      hd_amb.hasFDerivAt).congr_of_eventuallyEq heq
    exact hfd.fderiv
  have hos : orientSign c = signBool flip := by
    rw [orientSign_def]
    simp only [s₁, s₂, s₃, flip, signBool_xor, mul_assoc]
  rw [hfderiv, ContinuousLinearMap.toLinearMap_comp, LinearMap.det_comp, det_orientReflectCLM,
    ← hos]
  exact b.det_pos_at_interior y hy hint

private lemma det_fderiv_trans_pos_at_interior {A B C : Plane} {a₁ b₁ a₂ b₂ a₃ b₃ : ℝ}
    (hgen : IsGenericSpider A B C a₁ b₁ a₂ b₂ a₃ b₃)
    (cb₁ cb₂ : ChartBundle A B C a₁ b₁ a₂ b₂ a₃ b₃)
    {y : Plane} (hy : y ∈ cb₁.chart.target ∩ cb₁.chart.symm ⁻¹' cb₂.chart.source)
    (hint : IsInteriorConfig (cb₁.chart.symm y))
    [Nonempty (SpiderConfiguration A B C a₁ b₁ a₂ b₂ a₃ b₃)] :
    0 < LinearMap.det (fderiv ℝ (cb₂.chart ∘ cb₁.chart.symm) y : Plane →ₗ[ℝ] Plane) := by
  set c := cb₁.chart.symm y
  set s₁ := crossSignBool (EuclideanGeometry.planarCross (c.X - A) (c.P - A))
  set s₂ := crossSignBool (EuclideanGeometry.planarCross (c.X - B) (c.Q - B))
  set s₃ := crossSignBool (EuclideanGeometry.planarCross (c.X - C) (c.R - C))
  set b₀ := interiorChartBundle A B C hgen.a₁_pos.le hgen.b₁_pos.le hgen.a₂_pos.le
    hgen.b₂_pos.le hgen.a₃_pos.le hgen.b₃_pos.le s₁ s₂ s₃
  obtain ⟨hc0, hdet1⟩ := det_fderiv_interior_comp_pos hgen cb₁ hy.1 hint
  have hy2 : cb₂.chart c ∈ cb₂.chart.target := cb₂.chart.map_source hy.2
  have hint2 : IsInteriorConfig (cb₂.chart.symm (cb₂.chart c)) := by
    rw [cb₂.chart.left_inv hy.2]
    exact hint
  have hc2_eq : cb₂.chart.symm (cb₂.chart c) = c := cb₂.chart.left_inv hy.2
  obtain ⟨-, hdet2⟩ := det_fderiv_interior_comp_pos hgen cb₂ hy2 hint2
  have hdet2' :
      0 < LinearMap.det (fderiv ℝ (b₀.chart ∘ cb₂.chart.symm) (cb₂.chart c) : Plane →ₗ[ℝ] Plane) :=
    by simpa only [hc2_eq] using hdet2
  set y₀ := b₀.chart c
  have hU20 : IsOpen (cb₂.chart.target ∩ cb₂.chart.symm ⁻¹' b₀.chart.source) :=
    (cb₂.chart.symm ≫ₕ b₀.chart).open_source
  have hU02 : IsOpen (b₀.chart.target ∩ b₀.chart.symm ⁻¹' cb₂.chart.source) :=
    (b₀.chart.symm ≫ₕ cb₂.chart).open_source
  have hU10 : IsOpen (cb₁.chart.target ∩ cb₁.chart.symm ⁻¹' b₀.chart.source) :=
    (cb₁.chart.symm ≫ₕ b₀.chart).open_source
  have hU12 : IsOpen (cb₁.chart.target ∩ cb₁.chart.symm ⁻¹' cb₂.chart.source) :=
    (cb₁.chart.symm ≫ₕ cb₂.chart).open_source
  have hy₀_mem : y₀ ∈ b₀.chart.target ∩ b₀.chart.symm ⁻¹' cb₂.chart.source := by
    refine ⟨b₀.chart.map_source hc0, ?_⟩
    rw [Set.mem_preimage, b₀.chart.left_inv hc0]
    exact hy.2
  have hy2_mem : cb₂.chart c ∈ cb₂.chart.target ∩ cb₂.chart.symm ⁻¹' b₀.chart.source := by
    refine ⟨hy2, ?_⟩
    rw [Set.mem_preimage, cb₂.chart.left_inv hy.2]
    exact hc0
  have hd20 : DifferentiableAt ℝ (b₀.chart ∘ cb₂.chart.symm) (cb₂.chart c) :=
    ((cb₂.contDiffOn_trans b₀).contDiffAt (hU20.mem_nhds hy2_mem)).differentiableAt (by norm_num)
  have hd02 : DifferentiableAt ℝ (cb₂.chart ∘ b₀.chart.symm) y₀ :=
    ((b₀.contDiffOn_trans cb₂).contDiffAt (hU02.mem_nhds hy₀_mem)).differentiableAt (by norm_num)
  have hd01 : DifferentiableAt ℝ (b₀.chart ∘ cb₁.chart.symm) y :=
    ((cb₁.contDiffOn_trans b₀).contDiffAt
      (hU10.mem_nhds ⟨hy.1, hc0⟩)).differentiableAt (by norm_num)
  have hid20 : (b₀.chart ∘ cb₂.chart.symm) ∘ (cb₂.chart ∘ b₀.chart.symm) =ᶠ[𝓝 y₀] id := by
    filter_upwards [hU02.mem_nhds hy₀_mem] with w hw
    simp only [Function.comp_def, id_eq]
    rw [cb₂.chart.left_inv hw.2, b₀.chart.right_inv hw.1]
  have hinv_comp :
      fderiv ℝ (b₀.chart ∘ cb₂.chart.symm) (cb₂.chart c) ∘L
        fderiv ℝ (cb₂.chart ∘ b₀.chart.symm) y₀ = ContinuousLinearMap.id ℝ Plane := by
    have hpt : (cb₂.chart ∘ b₀.chart.symm) y₀ = cb₂.chart c := by
      rw [Function.comp_apply]
      dsimp only [y₀]
      rw [b₀.chart.left_inv hc0]
    have hcomp := ((hpt ▸ hd20).hasFDerivAt.comp y₀ hd02.hasFDerivAt).congr_of_eventuallyEq
      hid20.symm
    rw [← hpt, ← hcomp.fderiv, fderiv_id]
  have hdet_prod_one :
      LinearMap.det (fderiv ℝ (b₀.chart ∘ cb₂.chart.symm) (cb₂.chart c) : Plane →ₗ[ℝ] Plane) *
        LinearMap.det (fderiv ℝ (cb₂.chart ∘ b₀.chart.symm) y₀ : Plane →ₗ[ℝ] Plane) = 1 := by
    have hd := congrArg (fun L : Plane →L[ℝ] Plane ↦ LinearMap.det (L : Plane →ₗ[ℝ] Plane))
      hinv_comp
    have hidL : (ContinuousLinearMap.id ℝ Plane : Plane →ₗ[ℝ] Plane) = LinearMap.id := rfl
    simpa [ContinuousLinearMap.toLinearMap_comp, LinearMap.det_comp, hidL] using hd
  have hdet02 :
      0 < LinearMap.det (fderiv ℝ (cb₂.chart ∘ b₀.chart.symm) y₀ : Plane →ₗ[ℝ] Plane) :=
    pos_of_mul_pos_right (by linarith : (0 : ℝ) < _ * _) hdet2'.le
  have hcomp_eq : cb₂.chart ∘ cb₁.chart.symm =ᶠ[𝓝 y]
      (cb₂.chart ∘ b₀.chart.symm) ∘ (b₀.chart ∘ cb₁.chart.symm) := by
    filter_upwards [hU10.mem_nhds ⟨hy.1, hc0⟩, hU12.mem_nhds hy] with w hw10 hw12
    simp only [Function.comp_def]
    rw [b₀.chart.left_inv hw10.2]
  have hfd_chain :
      fderiv ℝ (cb₂.chart ∘ cb₁.chart.symm) y =
        (fderiv ℝ (cb₂.chart ∘ b₀.chart.symm) y₀).comp
          (fderiv ℝ (b₀.chart ∘ cb₁.chart.symm) y) := by
    have hpt : (b₀.chart ∘ cb₁.chart.symm) y = y₀ := rfl
    exact ((hpt ▸ hd02).hasFDerivAt.comp y hd01.hasFDerivAt).congr_of_eventuallyEq
      hcomp_eq |>.fderiv
  rw [hfd_chain, ContinuousLinearMap.toLinearMap_comp, LinearMap.det_comp]
  exact mul_pos hdet02 hdet1

private lemma det_fderiv_trans_pos {A B C : Plane} {a₁ b₁ a₂ b₂ a₃ b₃ : ℝ}
    (hgen : IsGenericSpider A B C a₁ b₁ a₂ b₂ a₃ b₃)
    (cb₁ cb₂ : ChartBundle A B C a₁ b₁ a₂ b₂ a₃ b₃)
    {y : Plane} (hy : y ∈ cb₁.chart.target ∩ cb₁.chart.symm ⁻¹' cb₂.chart.source)
    [Nonempty (SpiderConfiguration A B C a₁ b₁ a₂ b₂ a₃ b₃)] :
    0 < LinearMap.det (fderiv ℝ (cb₂.chart ∘ cb₁.chart.symm) y : Plane →ₗ[ℝ] Plane) := by
  set U := cb₁.chart.target ∩ cb₁.chart.symm ⁻¹' cb₂.chart.source
  have hU : IsOpen U := (cb₁.chart.symm ≫ₕ cb₂.chart).open_source
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hU y hy
  obtain ⟨y', ⟨_, hy'b⟩, hint'⟩ := cb₁.dense_interior y hy.1 δ hδ
  have hy'U : y' ∈ U := hball hy'b
  have hpos1 :
      0 < LinearMap.det (fderiv ℝ (cb₂.chart ∘ cb₁.chart.symm) y' : Plane →ₗ[ℝ] Plane) :=
    det_fderiv_trans_pos_at_interior hgen cb₁ cb₂ hy'U hint'
  have hfd_cont : ContinuousOn (fderiv ℝ (cb₂.chart ∘ cb₁.chart.symm)) U :=
    ((cb₁.contDiffOn_trans cb₂).continuousOn_fderivWithin hU.uniqueDiffOn (by norm_num)).congr
      fun z hz ↦ (fderivWithin_of_isOpen hU hz).symm
  have hdet_cont :
      Continuous (fun L : Plane →L[ℝ] Plane ↦ LinearMap.det (L : Plane →ₗ[ℝ] Plane)) := by
    have heq : (fun L : Plane →L[ℝ] Plane ↦ LinearMap.det (L : Plane →ₗ[ℝ] Plane)) =
        fun L ↦ EuclideanGeometry.planarCross (L planeBasisVec0) (L planeBasisVec1) :=
      funext fun L ↦ det_plane_eq_planarCross L
    rw [heq]
    have h0 : Continuous (fun L : Plane →L[ℝ] Plane ↦ L planeBasisVec0) :=
      (ContinuousLinearMap.apply ℝ Plane planeBasisVec0).continuous
    have h1 : Continuous (fun L : Plane →L[ℝ] Plane ↦ L planeBasisVec1) :=
      (ContinuousLinearMap.apply ℝ Plane planeBasisVec1).continuous
    have heq2 : (fun L : Plane →L[ℝ] Plane ↦
        EuclideanGeometry.planarCross (L planeBasisVec0) (L planeBasisVec1)) =
        fun L ↦ proj0CLM (L planeBasisVec0) * proj1CLM (L planeBasisVec1) -
          proj1CLM (L planeBasisVec0) * proj0CLM (L planeBasisVec1) :=
      funext fun L ↦ by simp [EuclideanGeometry.planarCross_def]
    rw [heq2]
    exact ((proj0CLM.continuous.comp h0).mul (proj1CLM.continuous.comp h1)).sub
      ((proj1CLM.continuous.comp h0).mul (proj0CLM.continuous.comp h1))
  let γ : ℝ → Plane := fun t ↦ (1 - t) • y + t • y'
  have hγ_cont : Continuous γ :=
    ((continuous_const.sub continuous_id).smul continuous_const).add
      (continuous_id.smul continuous_const)
  have hγ_ball : ∀ t ∈ Set.Icc (0 : ℝ) 1, γ t ∈ Metric.ball y δ := fun t ht ↦
    (convex_ball y δ) (Metric.mem_ball_self hδ) hy'b (sub_nonneg.mpr ht.2) ht.1 (by ring)
  let φ : ℝ → ℝ := fun t ↦
    LinearMap.det (fderiv ℝ (cb₂.chart ∘ cb₁.chart.symm) (γ t) : Plane →ₗ[ℝ] Plane)
  have hφ_cont : ContinuousOn φ (Set.Icc 0 1) :=
    hdet_cont.comp_continuousOn (hfd_cont.comp hγ_cont.continuousOn fun t ht ↦ hball (hγ_ball t ht))
  have hφ0 :
      φ 0 = LinearMap.det (fderiv ℝ (cb₂.chart ∘ cb₁.chart.symm) y : Plane →ₗ[ℝ] Plane) := by
    simp [φ, γ]
  have hφ1 :
      φ 1 = LinearMap.det (fderiv ℝ (cb₂.chart ∘ cb₁.chart.symm) y' : Plane →ₗ[ℝ] Plane) := by
    simp [φ, γ]
  by_contra hle
  push Not at hle
  have h0_mem : (0 : ℝ) ∈ Set.Icc (φ 0) (φ 1) := ⟨by rwa [hφ0], by rw [hφ1]; exact hpos1.le⟩
  obtain ⟨t, ht, hzero⟩ := intermediate_value_Icc zero_le_one hφ_cont h0_mem
  exact det_fderiv_trans_ne_zero cb₁ cb₂ (hball (hγ_ball t ht)) hzero

private lemma orientationPreservingOn_chartBundle_trans {A B C : Plane} {a₁ b₁ a₂ b₂ a₃ b₃ : ℝ}
    (hgen : IsGenericSpider A B C a₁ b₁ a₂ b₂ a₃ b₃)
    (cb₁ cb₂ : ChartBundle A B C a₁ b₁ a₂ b₂ a₃ b₃)
    [Nonempty (SpiderConfiguration A B C a₁ b₁ a₂ b₂ a₃ b₃)] :
    TauCeti.OrientationPreservingOn 𝓘(ℝ, Plane) (cb₁.chart.symm ≫ₕ cb₂.chart)
      (cb₁.chart.symm ≫ₕ cb₂.chart).source := by
  set U := cb₁.chart.target ∩ cb₁.chart.symm ⁻¹' cb₂.chart.source
  have hU : IsOpen U := (cb₁.chart.symm ≫ₕ cb₂.chart).open_source
  have hOP : TauCeti.OrientationPreservingOn 𝓘(ℝ, Plane) (cb₂.chart ∘ cb₁.chart.symm) U := by
    rw [TauCeti.orientationPreservingOn_iff]
    intro y hy
    have hd : DifferentiableAt ℝ (cb₂.chart ∘ cb₁.chart.symm) y :=
      ((cb₁.contDiffOn_trans cb₂).contDiffAt (hU.mem_nhds hy)).differentiableAt (by norm_num)
    have hcomp : 𝓘(ℝ, Plane) ∘ (cb₂.chart ∘ cb₁.chart.symm) ∘ (𝓘(ℝ, Plane)).symm =
        cb₂.chart ∘ cb₁.chart.symm := rfl
    rw [hcomp, ModelWithCorners.range_eq_univ, modelWithCornersSelf_coe, fderivWithin_univ]
    exact ⟨hd.differentiableWithinAt, det_fderiv_trans_pos hgen cb₁ cb₂ hy⟩
  refine hOP.congr hU fun y hy ↦ ?_
  rfl

instance instHasGroupoidOrientationPreservingSpiderConfiguration (A B C : Plane)
    (a₁ b₁ a₂ b₂ a₃ b₃ : ℝ) [Fact (IsGenericSpider A B C a₁ b₁ a₂ b₂ a₃ b₃)] :
    HasGroupoid (SpiderConfiguration A B C a₁ b₁ a₂ b₂ a₃ b₃)
      (TauCeti.orientationPreservingGroupoid 𝓘(ℝ, Plane)) where
  compatible {e e'} he he' := by
    by_cases hne : Nonempty (SpiderConfiguration A B C a₁ b₁ a₂ b₂ a₃ b₃)
    · rw [atlas_spiderConfiguration_eq A B C a₁ b₁ a₂ b₂ a₃ b₃] at he he'
      obtain ⟨cb₁, rfl⟩ := exists_chartBundle_of_mem_spiderAtlas Fact.out he
      obtain ⟨cb₂, rfl⟩ := exists_chartBundle_of_mem_spiderAtlas Fact.out he'
      rw [TauCeti.mem_orientationPreservingGroupoid_iff]
      refine ⟨orientationPreservingOn_chartBundle_trans Fact.out cb₁ cb₂, ?_⟩
      have hsymm := orientationPreservingOn_chartBundle_trans Fact.out cb₂ cb₁
      refine hsymm.congr (cb₁.chart.symm ≫ₕ cb₂.chart).open_target fun y hy ↦ ?_
      rfl
    · rw [atlas_spiderConfiguration_eq_empty hne] at he
      exact absurd he (Set.notMem_empty e)

section
open TauCeti (isOrientedAtlas_atlas Orientable)

/-- The explicit atlas of `SpiderConfiguration` is a smooth oriented atlas (`IsOrientedAtlas`). -/
theorem isOrientedAtlas_spider (A B C : Plane) (a₁ b₁ a₂ b₂ a₃ b₃ : ℝ)
    [Fact (IsGenericSpider A B C a₁ b₁ a₂ b₂ a₃ b₃)] :
    TauCeti.IsOrientedAtlas 𝓘(ℝ, Plane) ∞
      (atlas Plane (SpiderConfiguration A B C a₁ b₁ a₂ b₂ a₃ b₃)) :=
  isOrientedAtlas_atlas 𝓘(ℝ, Plane) ∞ (SpiderConfiguration A B C a₁ b₁ a₂ b₂ a₃ b₃)

/-- `SpiderConfiguration` is orientable under `[Fact (IsGenericSpider ...)]`. -/
theorem spiderOrientable (A B C : Plane) (a₁ b₁ a₂ b₂ a₃ b₃ : ℝ)
    [Fact (IsGenericSpider A B C a₁ b₁ a₂ b₂ a₃ b₃)] :
    TauCeti.Orientable 𝓘(ℝ, Plane) (SpiderConfiguration A B C a₁ b₁ a₂ b₂ a₃ b₃) :=
  Orientable.of_hasGroupoid

end

/-- Canonical smooth manifold orientation on `SpiderConfiguration`. -/
noncomputable def spiderOrientation (A B C : Plane) (a₁ b₁ a₂ b₂ a₃ b₃ : ℝ)
    [Fact (IsGenericSpider A B C a₁ b₁ a₂ b₂ a₃ b₃)] :
    TauCeti.Manifold.Orientation 𝓘(ℝ, Plane) (SpiderConfiguration A B C a₁ b₁ a₂ b₂ a₃ b₃)
      (Fin 2) :=
  (isOrientedAtlas_spider A B C a₁ b₁ a₂ b₂ a₃ b₃).orientation
    (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.orientation (by simp)

/-- Canonical homological orientation on `SpiderConfiguration` induced by `spiderOrientation`. -/
noncomputable def spiderHomologicalOrientation (A B C : Plane) (a₁ b₁ a₂ b₂ a₃ b₃ : ℝ)
    [Fact (IsGenericSpider A B C a₁ b₁ a₂ b₂ a₃ b₃)] :
    TauCeti.HomologicalOrientation (SpiderConfiguration A B C a₁ b₁ a₂ b₂ a₃ b₃) Plane 2 :=
  let : IsManifold 𝓘(ℝ, Plane) 1 (SpiderConfiguration A B C a₁ b₁ a₂ b₂ a₃ b₃) :=
    IsManifold.of_le (m := 1) (n := ∞) (by simp)
  (spiderOrientation A B C a₁ b₁ a₂ b₂ a₃ b₃).toHomologicalOrientation (by simp)

end Orientation

/-! ### Section 3: Interior Density Bridge and Smoothness of `spiderProj` -/

section SmoothProjection

/-- Every configuration in a generic spider configuration space is joined by a continuous path to
a strictly interior configuration. -/
theorem exists_isInteriorConfig_joined {A B C : Plane} {a₁ b₁ a₂ b₂ a₃ b₃ : ℝ}
    (hgen : IsGenericSpider A B C a₁ b₁ a₂ b₂ a₃ b₃)
    (c : SpiderConfiguration A B C a₁ b₁ a₂ b₂ a₃ b₃) :
    ∃ c' : SpiderConfiguration A B C a₁ b₁ a₂ b₂ a₃ b₃, IsInteriorConfig c' ∧ Joined c c' := by
  let : Nonempty (SpiderConfiguration A B C a₁ b₁ a₂ b₂ a₃ b₃) := ⟨c⟩
  let e := spiderChartAt hgen c
  have he_mem : e ∈ spiderAtlas A B C hgen := spiderChartAt_mem_spiderAtlas hgen c
  have hc_src : c ∈ e.source := mem_spiderChartAt_source hgen c
  obtain ⟨b, hb_eq⟩ := exists_chartBundle_of_mem_spiderAtlas hgen he_mem
  have hc_bsrc : c ∈ b.chart.source := hb_eq ▸ hc_src
  let y := b.chart c
  have hy_tgt : y ∈ b.chart.target := b.chart.map_source hc_bsrc
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp b.chart.open_target y hy_tgt
  obtain ⟨y', ⟨_, hy'b⟩, hint'⟩ := b.dense_interior y hy_tgt δ hδ
  refine ⟨b.chart.symm y', hint', ?_⟩
  let γ : Path y y' :=
    { toFun := fun t ↦ (1 - (t : ℝ)) • y + (t : ℝ) • y'
      continuous_toFun :=
        ((continuous_const.sub continuous_subtype_val).smul continuous_const).add
          (continuous_subtype_val.smul continuous_const)
      source' := by simp
      target' := by simp }
  have hγ_tgt : ∀ t : unitInterval, γ t ∈ b.chart.target := fun t ↦
    hball ((convex_ball y δ) (Metric.mem_ball_self hδ) hy'b (sub_nonneg.mpr t.2.2) t.2.1 (by ring))
  exact ⟨{ toFun := fun t ↦ b.chart.symm (γ t)
           continuous_toFun := b.chart.continuousOn_symm.comp_continuous γ.continuous hγ_tgt
           source' := by simp [y, b.chart.left_inv hc_bsrc]
           target' := by simp }⟩

/-- The workspace projection `spiderProj` is $C^\infty$ on `SpiderConfiguration`. -/
theorem contMDiff_spiderProj (A B C : Plane) (a₁ b₁ a₂ b₂ a₃ b₃ : ℝ)
    [Fact (IsGenericSpider A B C a₁ b₁ a₂ b₂ a₃ b₃)] :
    ContMDiff 𝓘(ℝ, Plane) 𝓘(ℝ, Plane) ∞
      (spiderProj (A := A) (B := B) (C := C)
        (a₁ := a₁) (b₁ := b₁) (a₂ := a₂) (b₂ := b₂) (a₃ := a₃) (b₃ := b₃)) := by
  intro c
  let : Nonempty (SpiderConfiguration A B C a₁ b₁ a₂ b₂ a₃ b₃) := ⟨c⟩
  rw [contMDiffAt_iff]
  refine ⟨continuous_spiderProj.continuousAt, ?_⟩
  have he : chartAt Plane c ∈ spiderAtlas A B C Fact.out := by
    rw [← atlas_spiderConfiguration_eq A B C a₁ b₁ a₂ b₂ a₃ b₃]
    exact chart_mem_atlas Plane c
  obtain ⟨b, hb_eq⟩ := exists_chartBundle_of_mem_spiderAtlas Fact.out he
  have hU : IsOpen b.chart.target := b.chart.open_target
  have hy : b.chart c ∈ b.chart.target := by
    rw [hb_eq]
    exact (chartAt Plane c).map_source (mem_chart_source Plane c)
  have hext_pt : extChartAt 𝓘(ℝ, Plane) c c = b.chart c := by
    simp only [extChartAt_coe, modelWithCornersSelf_coe, Function.comp_apply, id_eq]
    rw [hb_eq]
  have hcomp : spiderProj ∘ (extChartAt 𝓘(ℝ, Plane) c).symm =ᶠ[𝓝 (b.chart c)]
      fun z ↦ (b.amb z).1 := by
    filter_upwards [hU.mem_nhds hy] with z hz
    have hsymm : (extChartAt 𝓘(ℝ, Plane) c).symm z = b.chart.symm z := by
      simp only [extChartAt_coe_symm, Function.comp_apply, modelWithCornersSelf_coe_symm, id_eq]
      rw [hb_eq]
    simp only [Function.comp_def, hsymm, spiderProj_def]
    have hprod := b.symm_eq_amb z hz
    simpa only [SpiderConfiguration.toProd_def] using congrArg Prod.fst hprod
  have hc_amb : ContDiffOn ℝ ∞ (fun z ↦ (b.amb z).1) b.chart.target :=
    contDiff_fst.comp_contDiffOn b.contDiffOn_amb
  have hcont : ContDiffWithinAt ℝ ∞ (fun z ↦ (b.amb z).1) univ (b.chart c) :=
    (hc_amb.contDiffAt (hU.mem_nhds hy)).contDiffWithinAt
  change ContDiffWithinAt ℝ ∞
    (extChartAt 𝓘(ℝ, Plane) (spiderProj c) ∘ spiderProj ∘ (extChartAt 𝓘(ℝ, Plane) c).symm)
    (Set.range (𝓘(ℝ, Plane))) (extChartAt 𝓘(ℝ, Plane) c c)
  rw [extChartAt_model_space_eq_id ℝ (spiderProj c), ModelWithCorners.range_eq_univ, hext_pt]
  simp only [PartialEquiv.refl_coe, Function.id_comp]
  have hcomp' : spiderProj ∘ (extChartAt 𝓘(ℝ, Plane) c).symm =ᶠ[𝓝[univ] b.chart c]
      fun z ↦ (b.amb z).1 := by
    rw [nhdsWithin_univ]
    exact hcomp
  exact hcont.congr_of_eventuallyEq hcomp' hcomp.eq_of_nhds

end SmoothProjection

end Papers.arxiv_2301_09314
