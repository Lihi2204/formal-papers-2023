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

public import Papers.arxiv_2301_09314.SpiderOrientation
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Geometry.Manifold.IsManifold.Basic

/-!
# Connectedness and Morse Chart API of `SpiderConfiguration` (`arXiv:2301.09314v1`)

This module proves path-connectedness and connectedness of `SpiderConfiguration` under the
3-hole workspace hypothesis `IsThreeHoleSpider`, together with maximal-atlas membership and
`spiderProj` chart-inverse pullback identities needed for Morse index analysis in Section 2.5 of
Giorgi Khimshiashvili and Dirk Siersma, *"Hooke and Coulomb Energy of Tripod Spiders"*
(`arXiv:2301.09314v1`).

## Main declarations

- `Papers.arxiv_2301_09314.nonempty_of_isThreeHoleSpider`: inhabitation of
  `SpiderConfiguration` over the centroid under `IsThreeHoleSpider`.
- `Papers.arxiv_2301_09314.instPathConnectedSpaceSpiderConfiguration`,
  `Papers.arxiv_2301_09314.instConnectedSpaceSpiderConfiguration`: path-connectedness and
  connectedness of the 3-leg spider configuration space over a 3-hole workspace.
- `Papers.arxiv_2301_09314.interiorChart_mem_maximalAtlas`,
  `Papers.arxiv_2301_09314.foldLeg1Chart_mem_maximalAtlas`,
  `Papers.arxiv_2301_09314.cornerLeg12Chart_mem_maximalAtlas` (and cyclic rotations): maximal
  smooth atlas membership for all chart types.
- `Papers.arxiv_2301_09314.spiderProj_comp_extend_symm_eqOn_interiorChart`,
  `Papers.arxiv_2301_09314.spiderProj_comp_extend_symm_eqOn_foldLeg1Chart`,
  `Papers.arxiv_2301_09314.spiderProj_comp_extend_symm_eqOn_cornerLeg12Chart`,
  `Papers.arxiv_2301_09314.spiderProj_comp_extend_symm_rotateChart`: exact local coordinate
  formulas for `spiderProj ∘ (e.extend 𝓘(ℝ, Plane)).symm`.

## Source correspondence

- Section 2.5 (`Spider3Leg_Jan12.tex`, lines 226–265): connectedness of the 8-fold branched cover
  $\mathcal{C} \to W$ over the 3-hole workspace and local coordinate formulas for critical points of
  $H \circ \pi$.

## Formalization Notes

None.
-/

public section

open Filter Function Metric Set Topology unitInterval
open scoped RealInnerProductSpace ContDiff Manifold

namespace Papers.arxiv_2301_09314

/-! ### Section 1: Path-Connectedness and Connectedness under the 3-Hole Hypothesis -/

section Connectedness

/-- Under `IsThreeHoleSpider`, the centroid `centroid A B C` lifts to a configuration in
`SpiderConfiguration`. -/
theorem nonempty_of_isThreeHoleSpider {A B C : Plane} {a₁ b₁ a₂ b₂ a₃ b₃ : ℝ}
    (h3 : IsThreeHoleSpider A B C a₁ b₁ a₂ b₂ a₃ b₃) :
    Nonempty (SpiderConfiguration A B C a₁ b₁ a₂ b₂ a₃ b₃) := by
  have hZ : centroid A B C ∈ threeHoleWorkspace A B C (a₁ + b₁) (a₂ + b₂) (a₃ + b₃)
      |a₁ - b₁| |a₂ - b₂| |a₃ - b₃| :=
    mem_threeHoleWorkspace_iff.mpr
      ⟨h3.centroid_A.1.le, h3.centroid_A.2.le, h3.centroid_B.1.le, h3.centroid_B.2.le,
       h3.centroid_C.1.le, h3.centroid_C.2.le⟩
  rw [← range_spiderProj_eq_threeHoleWorkspace h3.a₁_pos.le h3.b₁_pos.le h3.a₂_pos.le
    h3.b₂_pos.le h3.a₃_pos.le h3.b₃_pos.le h3.a₁_ne_b₁ h3.a₂_ne_b₂ h3.a₃_ne_b₃] at hZ
  exact ⟨hZ.choose⟩

private noncomputable def mkConfigOnAnnulus {A B C : Plane} {a₁ b₁ a₂ b₂ a₃ b₃ : ℝ}
    (ha₁ : 0 ≤ a₁) (hb₁ : 0 ≤ b₁) (ha₂ : 0 ≤ a₂) (hb₂ : 0 ≤ b₂)
    (ha₃ : 0 ≤ a₃) (hb₃ : 0 ≤ b₃)
    (X : Plane) (h1lo : |a₁ - b₁| ≤ dist X A) (h1hi : dist X A ≤ a₁ + b₁) (hAX : A ≠ X)
    (h2lo : |a₂ - b₂| ≤ dist X B) (h2hi : dist X B ≤ a₂ + b₂) (hBX : B ≠ X)
    (h3lo : |a₃ - b₃| ≤ dist X C) (h3hi : dist X C ≤ a₃ + b₃) (hCX : C ≠ X)
    (s₁ s₂ s₃ : Bool) : SpiderConfiguration A B C a₁ b₁ a₂ b₂ a₃ b₃ where
  X := X
  P := circleInterSigned A X a₁ b₁ (signBool s₁)
  Q := circleInterSigned B X a₂ b₂ (signBool s₂)
  R := circleInterSigned C X a₃ b₃ (signBool s₃)
  dist_P_A := dist_circleInterSigned_left hAX ha₁ hb₁ (dist_comm X A ▸ h1lo) (dist_comm X A ▸ h1hi)
  dist_X_P := by
    rw [dist_comm]
    exact dist_circleInterSigned_right hAX ha₁ hb₁ (dist_comm X A ▸ h1lo) (dist_comm X A ▸ h1hi)
  dist_Q_B := dist_circleInterSigned_left hBX ha₂ hb₂ (dist_comm X B ▸ h2lo) (dist_comm X B ▸ h2hi)
  dist_X_Q := by
    rw [dist_comm]
    exact dist_circleInterSigned_right hBX ha₂ hb₂ (dist_comm X B ▸ h2lo) (dist_comm X B ▸ h2hi)
  dist_R_C := dist_circleInterSigned_left hCX ha₃ hb₃ (dist_comm X C ▸ h3lo) (dist_comm X C ▸ h3hi)
  dist_X_R := by
    rw [dist_comm]
    exact dist_circleInterSigned_right hCX ha₃ hb₃ (dist_comm X C ▸ h3lo) (dist_comm X C ▸ h3hi)

private noncomputable def mkStrictConfig {A B C : Plane} {a₁ b₁ a₂ b₂ a₃ b₃ : ℝ}
    (ha₁ : 0 ≤ a₁) (hb₁ : 0 ≤ b₁) (ha₂ : 0 ≤ a₂) (hb₂ : 0 ≤ b₂)
    (ha₃ : 0 ≤ a₃) (hb₃ : 0 ≤ b₃) {X : Plane}
    (hX : |a₁ - b₁| < dist X A ∧ dist X A < a₁ + b₁ ∧
          |a₂ - b₂| < dist X B ∧ dist X B < a₂ + b₂ ∧
          |a₃ - b₃| < dist X C ∧ dist X C < a₃ + b₃)
    (s₁ s₂ s₃ : Bool) : SpiderConfiguration A B C a₁ b₁ a₂ b₂ a₃ b₃ :=
  mkConfigOnAnnulus ha₁ hb₁ ha₂ hb₂ ha₃ hb₃ X hX.1.le hX.2.1.le
    (dist_pos.mp (lt_of_le_of_lt (abs_nonneg _) hX.1)).symm
    hX.2.2.1.le hX.2.2.2.1.le (dist_pos.mp (lt_of_le_of_lt (abs_nonneg _) hX.2.2.1)).symm
    hX.2.2.2.2.1.le hX.2.2.2.2.2.le
    (dist_pos.mp (lt_of_le_of_lt (abs_nonneg _) hX.2.2.2.2.1)).symm s₁ s₂ s₃

private noncomputable def mkBaseConfig {A B C : Plane} {a₁ b₁ a₂ b₂ a₃ b₃ : ℝ}
    (h3 : IsThreeHoleSpider A B C a₁ b₁ a₂ b₂ a₃ b₃) (s₁ s₂ s₃ : Bool) :
    SpiderConfiguration A B C a₁ b₁ a₂ b₂ a₃ b₃ :=
  mkStrictConfig h3.a₁_pos.le h3.b₁_pos.le h3.a₂_pos.le h3.b₂_pos.le h3.a₃_pos.le h3.b₃_pos.le
    ⟨h3.centroid_A.1, h3.centroid_A.2, h3.centroid_B.1, h3.centroid_B.2,
     h3.centroid_C.1, h3.centroid_C.2⟩ s₁ s₂ s₃

private lemma path_lift_of_path {A B C : Plane} {a₁ b₁ a₂ b₂ a₃ b₃ : ℝ}
    (ha₁ : 0 ≤ a₁) (hb₁ : 0 ≤ b₁) (ha₂ : 0 ≤ a₂) (hb₂ : 0 ≤ b₂)
    (ha₃ : 0 ≤ a₃) (hb₃ : 0 ≤ b₃)
    {X₁ X₂ : Plane} (γ : Path X₁ X₂)
    (h1 : ∀ t : I, |a₁ - b₁| ≤ dist (γ t) A ∧ dist (γ t) A ≤ a₁ + b₁ ∧ A ≠ γ t)
    (h2 : ∀ t : I, |a₂ - b₂| ≤ dist (γ t) B ∧ dist (γ t) B ≤ a₂ + b₂ ∧ B ≠ γ t)
    (h3 : ∀ t : I, |a₃ - b₃| ≤ dist (γ t) C ∧ dist (γ t) C ≤ a₃ + b₃ ∧ C ≠ γ t)
    (s₁ s₂ s₃ : Bool) :
    Joined
      (mkConfigOnAnnulus ha₁ hb₁ ha₂ hb₂ ha₃ hb₃ X₁ (by simpa using (h1 0).1)
        (by simpa using (h1 0).2.1) (by simpa using (h1 0).2.2) (by simpa using (h2 0).1)
        (by simpa using (h2 0).2.1) (by simpa using (h2 0).2.2) (by simpa using (h3 0).1)
        (by simpa using (h3 0).2.1) (by simpa using (h3 0).2.2) s₁ s₂ s₃)
      (mkConfigOnAnnulus ha₁ hb₁ ha₂ hb₂ ha₃ hb₃ X₂ (by simpa using (h1 1).1)
        (by simpa using (h1 1).2.1) (by simpa using (h1 1).2.2) (by simpa using (h2 1).1)
        (by simpa using (h2 1).2.1) (by simpa using (h2 1).2.2) (by simpa using (h3 1).1)
        (by simpa using (h3 1).2.1) (by simpa using (h3 1).2.2) s₁ s₂ s₃) := by
  let f : I → SpiderConfiguration A B C a₁ b₁ a₂ b₂ a₃ b₃ := fun t ↦
    mkConfigOnAnnulus ha₁ hb₁ ha₂ hb₂ ha₃ hb₃ (γ t) (h1 t).1 (h1 t).2.1 (h1 t).2.2
      (h2 t).1 (h2 t).2.1 (h2 t).2.2 (h3 t).1 (h3 t).2.1 (h3 t).2.2 s₁ s₂ s₃
  have hcont : Continuous f := by
    rw [SpiderConfiguration.isInducing_toProd.continuous_iff]
    have htoProd : SpiderConfiguration.toProd ∘ f = fun t : I ↦
        (γ t, circleInterSigned A (γ t) a₁ b₁ (signBool s₁),
          circleInterSigned B (γ t) a₂ b₂ (signBool s₂),
          circleInterSigned C (γ t) a₃ b₃ (signBool s₃)) :=
      funext fun t ↦ SpiderConfiguration.toProd_def (f t)
    rw [htoProd]
    have hP : Continuous (fun t : I ↦ circleInterSigned A (γ t) a₁ b₁ (signBool s₁)) :=
      (continuousOn_circleInterSigned a₁ b₁ (signBool s₁)).comp_continuous
        (continuous_const.prodMk γ.continuous) fun t ↦ (h1 t).2.2
    have hQ : Continuous (fun t : I ↦ circleInterSigned B (γ t) a₂ b₂ (signBool s₂)) :=
      (continuousOn_circleInterSigned a₂ b₂ (signBool s₂)).comp_continuous
        (continuous_const.prodMk γ.continuous) fun t ↦ (h2 t).2.2
    have hR : Continuous (fun t : I ↦ circleInterSigned C (γ t) a₃ b₃ (signBool s₃)) :=
      (continuousOn_circleInterSigned a₃ b₃ (signBool s₃)).comp_continuous
        (continuous_const.prodMk γ.continuous) fun t ↦ (h3 t).2.2
    exact γ.continuous.prodMk (hP.prodMk (hQ.prodMk hR))
  exact ⟨Path.mk ⟨f, hcont⟩ (by ext <;> simp [f, mkConfigOnAnnulus])
    (by ext <;> simp [f, mkConfigOnAnnulus])⟩

private lemma joinedIn_sdiff_closedBall {S : Set Plane} {X Z P : Plane} {r ρ : ℝ}
    (hr : 0 < r) (hrρ : r < ρ)
    (hXZ : JoinedIn S X Z) (hX : r < dist X P) (hZ : r < dist Z P)
    (hbuf : Metric.closedBall P ρ \ Metric.closedBall P r ⊆ S \ Metric.closedBall P r) :
    JoinedIn (S \ Metric.closedBall P r) X Z := by
  let γ : Path X Z := hXZ.somePath
  have hγ_S : ∀ t : I, γ t ∈ S := hXZ.somePath_mem
  set r₀ : ℝ := r + min (ρ - r) (min (dist X P - r) (dist Z P - r)) / 2 with hr₀_def
  have hmin_pos : 0 < min (ρ - r) (min (dist X P - r) (dist Z P - r)) :=
    lt_min (sub_pos.mpr hrρ) (lt_min (sub_pos.mpr hX) (sub_pos.mpr hZ))
  have hrr₀ : r < r₀ := by rw [hr₀_def]; linarith
  have hr₀ρ : r₀ < ρ := by
    have : min (ρ - r) (min (dist X P - r) (dist Z P - r)) ≤ ρ - r := min_le_left _ _
    rw [hr₀_def]; linarith
  have hr₀X : r₀ < dist X P := by
    have : min (ρ - r) (min (dist X P - r) (dist Z P - r)) ≤ dist X P - r :=
      (min_le_right _ _).trans (min_le_left _ _)
    rw [hr₀_def]; linarith
  have hr₀Z : r₀ < dist Z P := by
    have : min (ρ - r) (min (dist X P - r) (dist Z P - r)) ≤ dist Z P - r :=
      (min_le_right _ _).trans (min_le_right _ _)
    rw [hr₀_def]; linarith
  let T : Set I := { t : I | dist (γ t) P ≤ r₀ }
  by_cases hT : T.Nonempty
  · have hT_closed : IsClosed T :=
      isClosed_le (continuous_dist.comp (γ.continuous.prodMk continuous_const)) continuous_const
    let V : Set ℝ := Subtype.val '' T
    have hV_ne : V.Nonempty := hT.image _
    have hV_comp : IsCompact V := hT_closed.isCompact.image continuous_subtype_val
    have hV_closed : IsClosed V := hV_comp.isClosed
    have hV_bddB : BddBelow V := ⟨0, by rintro x ⟨t, _, rfl⟩; exact t.2.1⟩
    have hV_bddA : BddAbove V := ⟨1, by rintro x ⟨t, _, rfl⟩; exact t.2.2⟩
    obtain ⟨s₁, hs₁T, hs₁_eq⟩ := hV_closed.csInf_mem hV_ne hV_bddB
    obtain ⟨s₂, hs₂T, hs₂_eq⟩ := hV_closed.csSup_mem hV_ne hV_bddA
    have hs₁_pos : 0 < (s₁ : ℝ) := by
      refine lt_of_le_of_ne s₁.2.1 (fun heq ↦ ?_)
      have hs₁0 : s₁ = 0 := Subtype.ext heq.symm
      rw [hs₁0] at hs₁T
      have hd0 : dist (γ 0) P ≤ r₀ := hs₁T
      simp only [Path.source] at hd0
      linarith
    have hs₂_lt : (s₂ : ℝ) < 1 := by
      refine lt_of_le_of_ne s₂.2.2 (fun heq ↦ ?_)
      have hs₂1 : s₂ = 1 := Subtype.ext heq
      rw [hs₂1] at hs₂T
      have hd1 : dist (γ 1) P ≤ r₀ := hs₂T
      simp only [Path.target] at hd1
      linarith
    have hs₁_dist : dist (γ s₁) P = r₀ := by
      refine le_antisymm hs₁T ?_
      by_contra hlt
      push Not at hlt
      have hop : IsOpen { t : I | dist (γ t) P < r₀ } :=
        isOpen_lt (continuous_dist.comp (γ.continuous.prodMk continuous_const)) continuous_const
      obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hop s₁ hlt
      set t_val := max 0 ((s₁ : ℝ) - min (ε / 2) ((s₁ : ℝ) / 2))
      have hm_le : min (ε / 2) ((s₁ : ℝ) / 2) ≤ (s₁ : ℝ) / 2 := min_le_right _ _
      have hm_le' : min (ε / 2) ((s₁ : ℝ) / 2) ≤ ε / 2 := min_le_left _ _
      have hm_pos : 0 < min (ε / 2) ((s₁ : ℝ) / 2) := lt_min (half_pos hε) (half_pos hs₁_pos)
      have hs₁_sub_le : (s₁ : ℝ) - min (ε / 2) ((s₁ : ℝ) / 2) ≤ 1 := by linarith [s₁.2.2]
      have ht_mem : t_val ∈ Set.Icc (0 : ℝ) 1 := ⟨le_max_left _ _, max_le zero_le_one hs₁_sub_le⟩
      let t : I := ⟨t_val, ht_mem⟩
      have ht_dist : dist t s₁ < ε := by
        rw [Subtype.dist_eq, Real.dist_eq, abs_lt]
        have h1 : (s₁ : ℝ) - t_val ≤ min (ε / 2) ((s₁ : ℝ) / 2) := by
          have : (s₁ : ℝ) - min (ε / 2) ((s₁ : ℝ) / 2) ≤ t_val := le_max_right _ _
          linarith
        have ht_le_s₁ : t_val ≤ (s₁ : ℝ) := max_le s₁.2.1 (by linarith)
        constructor <;> linarith
      have htT : t ∈ T := (le_of_lt (hball ht_dist) : dist (γ t) P ≤ r₀)
      have hle : (s₁ : ℝ) ≤ t_val := hs₁_eq ▸ csInf_le hV_bddB ⟨t, htT, rfl⟩
      rcases le_max_iff.mp hle with h | h <;> linarith
    have hs₂_dist : dist (γ s₂) P = r₀ := by
      refine le_antisymm hs₂T ?_
      by_contra hlt
      push Not at hlt
      have hop : IsOpen { t : I | dist (γ t) P < r₀ } :=
        isOpen_lt (continuous_dist.comp (γ.continuous.prodMk continuous_const)) continuous_const
      obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hop s₂ hlt
      set t_val := min 1 ((s₂ : ℝ) + min (ε / 2) ((1 - (s₂ : ℝ)) / 2))
      have hm_le : min (ε / 2) ((1 - (s₂ : ℝ)) / 2) ≤ (1 - (s₂ : ℝ)) / 2 := min_le_right _ _
      have hm_le' : min (ε / 2) ((1 - (s₂ : ℝ)) / 2) ≤ ε / 2 := min_le_left _ _
      have hm_pos : 0 < min (ε / 2) ((1 - (s₂ : ℝ)) / 2) :=
        lt_min (half_pos hε) (half_pos (sub_pos.mpr hs₂_lt))
      have hs₂_add_ge : 0 ≤ (s₂ : ℝ) + min (ε / 2) ((1 - (s₂ : ℝ)) / 2) := by linarith [s₂.2.1]
      have ht_mem : t_val ∈ Set.Icc (0 : ℝ) 1 := ⟨le_min zero_le_one hs₂_add_ge, min_le_left _ _⟩
      let t : I := ⟨t_val, ht_mem⟩
      have ht_dist : dist t s₂ < ε := by
        rw [Subtype.dist_eq, Real.dist_eq, abs_lt]
        have h1 : t_val ≤ (s₂ : ℝ) + min (ε / 2) ((1 - (s₂ : ℝ)) / 2) := min_le_right _ _
        have hs₂_le_t : (s₂ : ℝ) ≤ t_val := le_min s₂.2.2 (by linarith)
        constructor <;> linarith
      have htT : t ∈ T := (le_of_lt (hball ht_dist) : dist (γ t) P ≤ r₀)
      have hle : t_val ≤ (s₂ : ℝ) := hs₂_eq ▸ le_csSup hV_bddA ⟨t, htT, rfl⟩
      rcases min_le_iff.mp hle with h | h <;> linarith
    have hs₁_sph : γ s₁ ∈ Metric.sphere P r₀ := Metric.mem_sphere.mpr hs₁_dist
    have hs₂_sph : γ s₂ ∈ Metric.sphere P r₀ := Metric.mem_sphere.mpr hs₂_dist
    have hpre_mem : ∀ t : I, (t : ℝ) ≤ (s₁ : ℝ) → γ t ∈ S \ Metric.closedBall P r := by
      intro t ht
      refine ⟨hγ_S t, ?_⟩
      rw [Metric.mem_closedBall, not_le]
      rcases lt_or_eq_of_le ht with hlt | heq
      · have hnot : t ∉ T := fun htT ↦ by
          have := hs₁_eq ▸ csInf_le hV_bddB ⟨t, htT, rfl⟩
          linarith
        exact lt_trans hrr₀ (lt_of_not_ge hnot)
      · have hts : t = s₁ := Subtype.ext heq
        rw [hts, hs₁_dist]
        exact hrr₀
    have hsuf_mem : ∀ t : I, (s₂ : ℝ) ≤ (t : ℝ) → γ t ∈ S \ Metric.closedBall P r := by
      intro t ht
      refine ⟨hγ_S t, ?_⟩
      rw [Metric.mem_closedBall, not_le]
      rcases lt_or_eq_of_le ht with hlt | heq
      · have hnot : t ∉ T := fun htT ↦ by
          have := hs₂_eq ▸ le_csSup hV_bddA ⟨t, htT, rfl⟩
          linarith
        exact lt_trans hrr₀ (lt_of_not_ge hnot)
      · have hts : t = s₂ := Subtype.ext heq.symm
        rw [hts, hs₂_dist]
        exact hrr₀
    let g₁ : I → I := fun t ↦ ⟨(t : ℝ) * (s₁ : ℝ),
      mul_nonneg t.2.1 s₁.2.1, (mul_le_of_le_one_right t.2.1 s₁.2.2).trans t.2.2⟩
    have hg₁_cont : Continuous g₁ :=
      (continuous_subtype_val.mul continuous_const).subtype_mk _
    let γ₁ : Path X (γ s₁) :=
      { toFun := fun t ↦ γ (g₁ t)
        continuous_toFun := γ.continuous.comp hg₁_cont
        source' := by
          have : g₁ 0 = 0 := Subtype.ext (by simp [g₁])
          rw [this, γ.source]
        target' := by
          have : g₁ 1 = s₁ := Subtype.ext (by simp [g₁])
          rw [this] }
    have hj₁ : JoinedIn (S \ Metric.closedBall P r) X (γ s₁) :=
      ⟨γ₁, fun t ↦ hpre_mem (g₁ t) (mul_le_of_le_one_left s₁.2.1 t.2.2)⟩
    have hrank : 1 < Module.rank ℝ Plane := by
      rw [← Module.finrank_eq_rank ℝ Plane, finrank_euclideanSpace_fin]
      norm_num
    have hsphere : IsPathConnected (Metric.sphere P r₀) :=
      isPathConnected_sphere hrank P (hr.trans hrr₀).le
    have hj₂ : JoinedIn (S \ Metric.closedBall P r) (γ s₁) (γ s₂) :=
      (hsphere.joinedIn (γ s₁) hs₁_sph (γ s₂) hs₂_sph).mono fun w hw ↦
        hbuf ⟨Metric.mem_closedBall.mpr ((Metric.mem_sphere.mp hw).le.trans hr₀ρ.le),
          by rw [Metric.mem_closedBall, not_le, Metric.mem_sphere.mp hw]; exact hrr₀⟩
    let g₃ : I → I := fun t ↦ ⟨(s₂ : ℝ) + (t : ℝ) * (1 - (s₂ : ℝ)),
      by nlinarith [s₂.2.1, s₂.2.2, t.2.1], by nlinarith [s₂.2.2, t.2.2]⟩
    have hg₃_cont : Continuous g₃ :=
      (continuous_const.add (continuous_subtype_val.mul continuous_const)).subtype_mk _
    let γ₃ : Path (γ s₂) Z :=
      { toFun := fun t ↦ γ (g₃ t)
        continuous_toFun := γ.continuous.comp hg₃_cont
        source' := by
          have : g₃ 0 = s₂ := Subtype.ext (by simp [g₃])
          rw [this]
        target' := by
          have : g₃ 1 = 1 := Subtype.ext (by simp [g₃])
          rw [this, γ.target] }
    have hj₃ : JoinedIn (S \ Metric.closedBall P r) (γ s₂) Z :=
      ⟨γ₃, fun t ↦ hsuf_mem (g₃ t) (by
        change (s₂ : ℝ) ≤ (s₂ : ℝ) + (t : ℝ) * (1 - (s₂ : ℝ))
        nlinarith [t.2.1, s₂.2.2])⟩
    exact (hj₁.trans hj₂).trans hj₃
  · refine ⟨γ, fun t ↦ ⟨hγ_S t, ?_⟩⟩
    rw [Metric.mem_closedBall, not_le]
    have hnot : t ∉ T := fun htT ↦ hT ⟨t, htT⟩
    exact lt_trans hrr₀ (lt_of_not_ge hnot)

private lemma joinedIn_intW {A B C : Plane} {a₁ b₁ a₂ b₂ a₃ b₃ : ℝ}
    (h3 : IsThreeHoleSpider A B C a₁ b₁ a₂ b₂ a₃ b₃) :
    let intW : Set Plane :=
      { X | |a₁ - b₁| < dist X A ∧ dist X A < a₁ + b₁ ∧
            |a₂ - b₂| < dist X B ∧ dist X B < a₂ + b₂ ∧
            |a₃ - b₃| < dist X C ∧ dist X C < a₃ + b₃ }
    IsPathConnected intW := by
  intro intW
  set r₁ := |a₁ - b₁|; set r₂ := |a₂ - b₂|; set r₃ := |a₃ - b₃|
  set R₁ := a₁ + b₁; set R₂ := a₂ + b₂; set R₃ := a₃ + b₃
  have hr₁_pos : 0 < r₁ := abs_pos.mpr (sub_ne_zero.mpr h3.a₁_ne_b₁)
  have hr₂_pos : 0 < r₂ := abs_pos.mpr (sub_ne_zero.mpr h3.a₂_ne_b₂)
  have hr₃_pos : 0 < r₃ := abs_pos.mpr (sub_ne_zero.mpr h3.a₃_ne_b₃)
  have hr₁_lt : r₁ < R₁ := by
    rcases abs_cases (a₁ - b₁) with ⟨h, _⟩ | ⟨h, _⟩ <;> linarith [h3.a₁_pos, h3.b₁_pos]
  have hr₂_lt : r₂ < R₂ := by
    rcases abs_cases (a₂ - b₂) with ⟨h, _⟩ | ⟨h, _⟩ <;> linarith [h3.a₂_pos, h3.b₂_pos]
  have hr₃_lt : r₃ < R₃ := by
    rcases abs_cases (a₃ - b₃) with ⟨h, _⟩ | ⟨h, _⟩ <;> linarith [h3.a₃_pos, h3.b₃_pos]
  let D : Set Plane := Metric.ball A R₁ ∩ Metric.ball B R₂ ∩ Metric.ball C R₃
  have hD_conv : Convex ℝ D :=
    ((convex_ball A R₁).inter (convex_ball B R₂)).inter (convex_ball C R₃)
  let Z := centroid A B C
  have hZD : Z ∈ D := ⟨⟨h3.centroid_A.2, h3.centroid_B.2⟩, h3.centroid_C.2⟩
  have hintW_eq : intW = ((D \ Metric.closedBall A r₁) \ Metric.closedBall B r₂) \
      Metric.closedBall C r₃ := by
    ext X
    simp only [intW, D, Set.mem_sdiff, Set.mem_inter_iff, Metric.mem_ball,
      Metric.mem_closedBall, not_le, Set.mem_ofPred_eq]
    tauto
  refine ⟨Z, ?_, ?_⟩
  · exact ⟨h3.centroid_A.1, h3.centroid_A.2, h3.centroid_B.1, h3.centroid_B.2,
      h3.centroid_C.1, h3.centroid_C.2⟩
  · intro X hX
    rw [hintW_eq] at hX ⊢
    rcases hX with ⟨⟨⟨hXD, hXA_gt⟩, hXB_gt⟩, hXC_gt⟩
    rw [Metric.mem_closedBall, not_le] at hXA_gt hXB_gt hXC_gt
    have hjD : JoinedIn D Z X := (hD_conv.isPathConnected ⟨Z, hZD⟩).joinedIn Z hZD X hXD
    set ε₁ := min (min (R₁ - r₁) (min (R₂ - (dist A B + r₁)) (R₃ - (dist A C + r₁))))
      (min (dist A B - (r₁ + r₂)) (dist C A - (r₃ + r₁))) / 2
    have hε₁ : 0 < ε₁ := by
      have := h3.hole_A_in_B; have := h3.hole_A_in_C
      have := h3.disjoint_AB; have := h3.disjoint_CA
      positivity
    set ρ₁ := r₁ + ε₁ with hρ₁_def
    have hbuf₁ : Metric.closedBall A ρ₁ \ Metric.closedBall A r₁ ⊆
        D \ Metric.closedBall A r₁ := by
      rintro w ⟨hw, hwr⟩
      have hdw : dist w A ≤ r₁ + ε₁ := by simpa [hρ₁_def] using Metric.mem_closedBall.mp hw
      have h1 : ε₁ ≤ (R₁ - r₁) / 2 :=
        div_le_div_of_nonneg_right ((min_le_left _ _).trans (min_le_left _ _)) two_pos.le
      have h2 : ε₁ ≤ (R₂ - (dist A B + r₁)) / 2 :=
        div_le_div_of_nonneg_right
          ((min_le_left _ _).trans ((min_le_right _ _).trans (min_le_left _ _))) two_pos.le
      have h3c : ε₁ ≤ (R₃ - (dist A C + r₁)) / 2 :=
        div_le_div_of_nonneg_right
          ((min_le_left _ _).trans ((min_le_right _ _).trans (min_le_right _ _))) two_pos.le
      have htAB := dist_triangle w A B; have htAC := dist_triangle w A C
      have hAB : dist A B + r₁ < R₂ := h3.hole_A_in_B
      have hAC : dist A C + r₁ < R₃ := h3.hole_A_in_C
      exact ⟨⟨⟨Metric.mem_ball.mpr (by linarith [hr₁_lt]), Metric.mem_ball.mpr (by linarith)⟩,
        Metric.mem_ball.mpr (by linarith)⟩, hwr⟩
    have hj1 : JoinedIn (D \ Metric.closedBall A r₁) Z X :=
      joinedIn_sdiff_closedBall hr₁_pos (by rw [hρ₁_def]; linarith) hjD h3.centroid_A.1 hXA_gt hbuf₁
    set ε₂ := min (min (R₂ - r₂) (min (R₁ - (dist B A + r₂)) (R₃ - (dist B C + r₂))))
      (min (dist A B - (r₁ + r₂)) (dist B C - (r₂ + r₃))) / 2
    have hε₂ : 0 < ε₂ := by
      have := h3.hole_B_in_A; have := h3.hole_B_in_C
      have := h3.disjoint_AB; have := h3.disjoint_BC
      positivity
    set ρ₂ := r₂ + ε₂ with hρ₂_def
    have hbuf₂ : Metric.closedBall B ρ₂ \ Metric.closedBall B r₂ ⊆
        (D \ Metric.closedBall A r₁) \ Metric.closedBall B r₂ := by
      rintro w ⟨hw, hwr⟩
      have hdw : dist w B ≤ r₂ + ε₂ := by simpa [hρ₂_def] using Metric.mem_closedBall.mp hw
      have h1 : ε₂ ≤ (R₂ - r₂) / 2 :=
        div_le_div_of_nonneg_right ((min_le_left _ _).trans (min_le_left _ _)) two_pos.le
      have h2 : ε₂ ≤ (R₁ - (dist B A + r₂)) / 2 :=
        div_le_div_of_nonneg_right
          ((min_le_left _ _).trans ((min_le_right _ _).trans (min_le_left _ _))) two_pos.le
      have h3c : ε₂ ≤ (R₃ - (dist B C + r₂)) / 2 :=
        div_le_div_of_nonneg_right
          ((min_le_left _ _).trans ((min_le_right _ _).trans (min_le_right _ _))) two_pos.le
      have h4 : ε₂ ≤ (dist A B - (r₁ + r₂)) / 2 :=
        div_le_div_of_nonneg_right ((min_le_right _ _).trans (min_le_left _ _)) two_pos.le
      have htBA := dist_triangle w B A; have htBC := dist_triangle w B C
      have htAB := dist_triangle A w B
      rw [dist_comm A w] at htAB
      have hBA : dist B A + r₂ < R₁ := h3.hole_B_in_A
      have hBC : dist B C + r₂ < R₃ := h3.hole_B_in_C
      have hdAB : r₁ + r₂ < dist A B := h3.disjoint_AB
      exact ⟨⟨⟨⟨Metric.mem_ball.mpr (by linarith), Metric.mem_ball.mpr (by linarith [hr₂_lt])⟩,
          Metric.mem_ball.mpr (by linarith)⟩,
        fun hbad ↦ by have := Metric.mem_closedBall.mp hbad; linarith⟩, hwr⟩
    have hj2 : JoinedIn ((D \ Metric.closedBall A r₁) \ Metric.closedBall B r₂) Z X :=
      joinedIn_sdiff_closedBall hr₂_pos (by rw [hρ₂_def]; linarith) hj1 h3.centroid_B.1 hXB_gt hbuf₂
    set ε₃ := min (min (R₃ - r₃) (min (R₁ - (dist C A + r₃)) (R₂ - (dist C B + r₃))))
      (min (dist B C - (r₂ + r₃)) (dist C A - (r₃ + r₁))) / 2
    have hε₃ : 0 < ε₃ := by
      have := h3.hole_C_in_A; have := h3.hole_C_in_B
      have := h3.disjoint_BC; have := h3.disjoint_CA
      positivity
    set ρ₃ := r₃ + ε₃ with hρ₃_def
    have hbuf₃ : Metric.closedBall C ρ₃ \ Metric.closedBall C r₃ ⊆
        ((D \ Metric.closedBall A r₁) \ Metric.closedBall B r₂) \ Metric.closedBall C r₃ := by
      rintro w ⟨hw, hwr⟩
      have hdw : dist w C ≤ r₃ + ε₃ := by simpa [hρ₃_def] using Metric.mem_closedBall.mp hw
      have h1 : ε₃ ≤ (R₃ - r₃) / 2 :=
        div_le_div_of_nonneg_right ((min_le_left _ _).trans (min_le_left _ _)) two_pos.le
      have h2 : ε₃ ≤ (R₁ - (dist C A + r₃)) / 2 :=
        div_le_div_of_nonneg_right
          ((min_le_left _ _).trans ((min_le_right _ _).trans (min_le_left _ _))) two_pos.le
      have h3c : ε₃ ≤ (R₂ - (dist C B + r₃)) / 2 :=
        div_le_div_of_nonneg_right
          ((min_le_left _ _).trans ((min_le_right _ _).trans (min_le_right _ _))) two_pos.le
      have h4 : ε₃ ≤ (dist C A - (r₃ + r₁)) / 2 :=
        div_le_div_of_nonneg_right ((min_le_right _ _).trans (min_le_right _ _)) two_pos.le
      have h5 : ε₃ ≤ (dist B C - (r₂ + r₃)) / 2 :=
        div_le_div_of_nonneg_right ((min_le_right _ _).trans (min_le_left _ _)) two_pos.le
      have htCA := dist_triangle w C A; have htCB := dist_triangle w C B
      have htAC := dist_triangle C w A; have htBC := dist_triangle B w C
      rw [dist_comm C w] at htAC
      rw [dist_comm B w] at htBC
      have hCA : dist C A + r₃ < R₁ := h3.hole_C_in_A
      have hCB : dist C B + r₃ < R₂ := h3.hole_C_in_B
      have hdCA : r₃ + r₁ < dist C A := h3.disjoint_CA
      have hdBC : r₂ + r₃ < dist B C := h3.disjoint_BC
      exact ⟨⟨⟨⟨⟨Metric.mem_ball.mpr (by linarith), Metric.mem_ball.mpr (by linarith)⟩,
            Metric.mem_ball.mpr (by linarith [hr₃_lt])⟩,
        fun hbad ↦ by have := Metric.mem_closedBall.mp hbad; linarith⟩,
        fun hbad ↦ by have := Metric.mem_closedBall.mp hbad; linarith⟩, hwr⟩
    exact joinedIn_sdiff_closedBall hr₃_pos (by rw [hρ₃_def]; linarith) hj2
      h3.centroid_C.1 hXC_gt hbuf₃

private lemma joined_interior_same_signs {A B C : Plane} {a₁ b₁ a₂ b₂ a₃ b₃ : ℝ}
    (h3 : IsThreeHoleSpider A B C a₁ b₁ a₂ b₂ a₃ b₃)
    {X₁ X₂ : Plane}
    (hX₁ : |a₁ - b₁| < dist X₁ A ∧ dist X₁ A < a₁ + b₁ ∧
           |a₂ - b₂| < dist X₁ B ∧ dist X₁ B < a₂ + b₂ ∧
           |a₃ - b₃| < dist X₁ C ∧ dist X₁ C < a₃ + b₃)
    (hX₂ : |a₁ - b₁| < dist X₂ A ∧ dist X₂ A < a₁ + b₁ ∧
           |a₂ - b₂| < dist X₂ B ∧ dist X₂ B < a₂ + b₂ ∧
           |a₃ - b₃| < dist X₂ C ∧ dist X₂ C < a₃ + b₃)
    (s₁ s₂ s₃ : Bool) :
    Joined
      (mkStrictConfig h3.a₁_pos.le h3.b₁_pos.le h3.a₂_pos.le h3.b₂_pos.le h3.a₃_pos.le
        h3.b₃_pos.le hX₁ s₁ s₂ s₃)
      (mkStrictConfig h3.a₁_pos.le h3.b₁_pos.le h3.a₂_pos.le h3.b₂_pos.le h3.a₃_pos.le
        h3.b₃_pos.le hX₂ s₁ s₂ s₃) := by
  have hpc := joinedIn_intW h3
  have hj := hpc.joinedIn X₁ hX₁ X₂ hX₂
  let γ := hj.somePath
  have hγ := hj.somePath_mem
  have h1 : ∀ t : I, |a₁ - b₁| ≤ dist (γ t) A ∧ dist (γ t) A ≤ a₁ + b₁ ∧ A ≠ γ t := fun t ↦
    ⟨(hγ t).1.le, (hγ t).2.1.le, (dist_pos.mp (lt_of_le_of_lt (abs_nonneg _) (hγ t).1)).symm⟩
  have h2 : ∀ t : I, |a₂ - b₂| ≤ dist (γ t) B ∧ dist (γ t) B ≤ a₂ + b₂ ∧ B ≠ γ t := fun t ↦
    ⟨(hγ t).2.2.1.le, (hγ t).2.2.2.1.le,
     (dist_pos.mp (lt_of_le_of_lt (abs_nonneg _) (hγ t).2.2.1)).symm⟩
  have h3p : ∀ t : I, |a₃ - b₃| ≤ dist (γ t) C ∧ dist (γ t) C ≤ a₃ + b₃ ∧ C ≠ γ t := fun t ↦
    ⟨(hγ t).2.2.2.2.1.le, (hγ t).2.2.2.2.2.le,
     (dist_pos.mp (lt_of_le_of_lt (abs_nonneg _) (hγ t).2.2.2.2.1)).symm⟩
  exact path_lift_of_path h3.a₁_pos.le h3.b₁_pos.le h3.a₂_pos.le h3.b₂_pos.le h3.a₃_pos.le
    h3.b₃_pos.le γ h1 h2 h3p s₁ s₂ s₃

private lemma joined_flip_leg1 {A B C : Plane} {a₁ b₁ a₂ b₂ a₃ b₃ : ℝ}
    (h3 : IsThreeHoleSpider A B C a₁ b₁ a₂ b₂ a₃ b₃) (s₂ s₃ : Bool) :
    Joined (mkBaseConfig h3 false s₂ s₃) (mkBaseConfig h3 true s₂ s₃) := by
  set r₁ := |a₁ - b₁|
  have hr₁_pos : 0 < r₁ := abs_pos.mpr (sub_ne_zero.mpr h3.a₁_ne_b₁)
  have hbn0 : ‖planeBasisVec0‖ = 1 := by
    have hsq : ‖planeBasisVec0‖ ^ 2 = 1 := by
      rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply, Fin.sum_univ_two]; simp
    nlinarith [norm_nonneg planeBasisVec0]
  let X₁ : Plane := A + r₁ • planeBasisVec0
  have hX₁A : dist X₁ A = r₁ := by
    rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hr₁_pos.le, hbn0, mul_one]
  have hX₁B_lo : |a₂ - b₂| < dist X₁ B := by
    have ht := dist_triangle A X₁ B
    rw [dist_comm A X₁, hX₁A] at ht
    linarith [h3.disjoint_AB]
  have hX₁B_hi : dist X₁ B < a₂ + b₂ := by
    have ht := dist_triangle X₁ A B
    rw [hX₁A] at ht
    linarith [h3.hole_A_in_B]
  have hX₁C_lo : |a₃ - b₃| < dist X₁ C := by
    have ht := dist_triangle C X₁ A
    rw [hX₁A, dist_comm C X₁] at ht
    linarith [h3.disjoint_CA]
  have hX₁C_hi : dist X₁ C < a₃ + b₃ := by
    have ht := dist_triangle X₁ A C
    rw [hX₁A] at ht
    linarith [h3.hole_A_in_C]
  have hX₁_hi : dist X₁ A < a₁ + b₁ := by
    rw [hX₁A]; rcases abs_cases (a₁ - b₁) with ⟨h, _⟩ | ⟨h, _⟩ <;> linarith [h3.a₁_pos, h3.b₁_pos]
  let U₁ : Set Plane := { X | dist X A < a₁ + b₁ ∧ |a₂ - b₂| < dist X B ∧ dist X B < a₂ + b₂ ∧
    |a₃ - b₃| < dist X C ∧ dist X C < a₃ + b₃ }
  have hp1 : IsOpen { X : Plane | dist X A < a₁ + b₁ } :=
    isOpen_lt (continuous_id.dist continuous_const) continuous_const
  have hp2 : IsOpen { X : Plane | |a₂ - b₂| < dist X B } :=
    isOpen_lt continuous_const (continuous_id.dist continuous_const)
  have hp3 : IsOpen { X : Plane | dist X B < a₂ + b₂ } :=
    isOpen_lt (continuous_id.dist continuous_const) continuous_const
  have hp4 : IsOpen { X : Plane | |a₃ - b₃| < dist X C } :=
    isOpen_lt continuous_const (continuous_id.dist continuous_const)
  have hp5 : IsOpen { X : Plane | dist X C < a₃ + b₃ } :=
    isOpen_lt (continuous_id.dist continuous_const) continuous_const
  have hU₁ : IsOpen U₁ := hp1.inter (hp2.inter (hp3.inter (hp4.inter hp5)))
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hU₁ X₁
    ⟨hX₁_hi, hX₁B_lo, hX₁B_hi, hX₁C_lo, hX₁C_hi⟩
  let δ := ε / 2
  have hδ : 0 < δ := half_pos hε
  let g : I → Plane := fun t ↦ A + (r₁ + (t : ℝ) * δ) • planeBasisVec0
  have hg_cont : Continuous g :=
    continuous_const.add ((continuous_const.add (continuous_subtype_val.mul
      continuous_const)).smul continuous_const)
  let γ : Path X₁ (A + (r₁ + δ) • planeBasisVec0) :=
    { toFun := g
      continuous_toFun := hg_cont
      source' := by simp [g, X₁]
      target' := by simp [g] }
  have hg_distA : ∀ t : I, dist (γ t) A = r₁ + (t : ℝ) * δ := fun t ↦ by
    change dist (A + (r₁ + (t : ℝ) * δ) • planeBasisVec0) A = _
    rw [dist_eq_norm, add_sub_cancel_left, norm_smul,
      Real.norm_of_nonneg (add_nonneg hr₁_pos.le (mul_nonneg t.2.1 hδ.le)), hbn0, mul_one]
  have hg_mem : ∀ t : I, γ t ∈ U₁ := fun t ↦ by
    refine hball (Metric.mem_ball.mpr ?_)
    change dist (A + (r₁ + (t : ℝ) * δ) • planeBasisVec0) (A + r₁ • planeBasisVec0) < ε
    rw [dist_eq_norm, show A + (r₁ + (t : ℝ) * δ) • planeBasisVec0 - (A + r₁ • planeBasisVec0) =
        ((t : ℝ) * δ) • planeBasisVec0 by module,
      norm_smul, Real.norm_of_nonneg (mul_nonneg t.2.1 hδ.le), hbn0, mul_one]
    dsimp only [δ]
    nlinarith [t.2.2, hε]
  have h1 : ∀ t : I, |a₁ - b₁| ≤ dist (γ t) A ∧ dist (γ t) A ≤ a₁ + b₁ ∧ A ≠ γ t := fun t ↦
    ⟨by rw [hg_distA]; linarith [mul_nonneg t.2.1 hδ.le],
     (hg_mem t).1.le,
     (dist_pos.mp (by rw [hg_distA]; linarith [mul_nonneg t.2.1 hδ.le])).symm⟩
  have h2 : ∀ t : I, |a₂ - b₂| ≤ dist (γ t) B ∧ dist (γ t) B ≤ a₂ + b₂ ∧ B ≠ γ t := fun t ↦
    ⟨(hg_mem t).2.1.le, (hg_mem t).2.2.1.le,
     (dist_pos.mp (lt_of_le_of_lt (abs_nonneg _) (hg_mem t).2.1)).symm⟩
  have h3p : ∀ t : I, |a₃ - b₃| ≤ dist (γ t) C ∧ dist (γ t) C ≤ a₃ + b₃ ∧ C ≠ γ t := fun t ↦
    ⟨(hg_mem t).2.2.2.1.le, (hg_mem t).2.2.2.2.le,
     (dist_pos.mp (lt_of_le_of_lt (abs_nonneg _) (hg_mem t).2.2.2.1)).symm⟩
  have hj_f := path_lift_of_path h3.a₁_pos.le h3.b₁_pos.le h3.a₂_pos.le h3.b₂_pos.le
    h3.a₃_pos.le h3.b₃_pos.le γ h1 h2 h3p false s₂ s₃
  have hj_t := path_lift_of_path h3.a₁_pos.le h3.b₁_pos.le h3.a₂_pos.le h3.b₂_pos.le
    h3.a₃_pos.le h3.b₃_pos.le γ h1 h2 h3p true s₂ s₃
  have heq0 :
      mkConfigOnAnnulus h3.a₁_pos.le h3.b₁_pos.le h3.a₂_pos.le h3.b₂_pos.le h3.a₃_pos.le
        h3.b₃_pos.le X₁ (by simpa using (h1 0).1) (by simpa using (h1 0).2.1)
        (by simpa using (h1 0).2.2) (by simpa using (h2 0).1) (by simpa using (h2 0).2.1)
        (by simpa using (h2 0).2.2) (by simpa using (h3p 0).1) (by simpa using (h3p 0).2.1)
        (by simpa using (h3p 0).2.2) false s₂ s₃ =
      mkConfigOnAnnulus h3.a₁_pos.le h3.b₁_pos.le h3.a₂_pos.le h3.b₂_pos.le h3.a₃_pos.le
        h3.b₃_pos.le X₁ (by simpa using (h1 0).1) (by simpa using (h1 0).2.1)
        (by simpa using (h1 0).2.2) (by simpa using (h2 0).1) (by simpa using (h2 0).2.1)
        (by simpa using (h2 0).2.2) (by simpa using (h3p 0).1) (by simpa using (h3p 0).2.1)
        (by simpa using (h3p 0).2.2) true s₂ s₃ := by
    refine SpiderConfiguration.ext rfl ?_ rfl rfl
    simp only [mkConfigOnAnnulus, signBool_false, signBool_true]
    rw [circleInterSigned_pos zero_le_one, circleInterSigned_neg (by norm_num)]
    exact circleInterPos_eq_circleInterNeg_of_boundary
      (dist_pos.mp (by rw [hX₁A]; exact hr₁_pos)).symm (Or.inl (by rw [dist_comm, hX₁A]))
  let X₂ : Plane := A + (r₁ + δ) • planeBasisVec0
  have hX₂_int : |a₁ - b₁| < dist X₂ A ∧ dist X₂ A < a₁ + b₁ ∧
      |a₂ - b₂| < dist X₂ B ∧ dist X₂ B < a₂ + b₂ ∧
      |a₃ - b₃| < dist X₂ C ∧ dist X₂ C < a₃ + b₃ := by
    have h1x : γ 1 = X₂ := γ.target
    have hm1 := hg_mem 1
    have hd1 : dist X₂ A = r₁ + δ := by rw [← h1x, hg_distA]; simp
    rw [h1x] at hm1
    exact ⟨by rw [hd1]; linarith, hm1.1, hm1.2.1, hm1.2.2.1, hm1.2.2.2.1, hm1.2.2.2.2⟩
  have hjZ_f := joined_interior_same_signs h3
    ⟨h3.centroid_A.1, h3.centroid_A.2, h3.centroid_B.1, h3.centroid_B.2,
     h3.centroid_C.1, h3.centroid_C.2⟩ hX₂_int false s₂ s₃
  have hjZ_t := joined_interior_same_signs h3
    ⟨h3.centroid_A.1, h3.centroid_A.2, h3.centroid_B.1, h3.centroid_B.2,
     h3.centroid_C.1, h3.centroid_C.2⟩ hX₂_int true s₂ s₃
  have hj_ft : Joined (mkStrictConfig h3.a₁_pos.le h3.b₁_pos.le h3.a₂_pos.le h3.b₂_pos.le
      h3.a₃_pos.le h3.b₃_pos.le hX₂_int false s₂ s₃)
      (mkStrictConfig h3.a₁_pos.le h3.b₁_pos.le h3.a₂_pos.le h3.b₂_pos.le
      h3.a₃_pos.le h3.b₃_pos.le hX₂_int true s₂ s₃) := by
    have hj_f' :
        Joined
          (mkConfigOnAnnulus h3.a₁_pos.le h3.b₁_pos.le h3.a₂_pos.le h3.b₂_pos.le h3.a₃_pos.le
            h3.b₃_pos.le X₁ (by simpa using (h1 0).1) (by simpa using (h1 0).2.1)
            (by simpa using (h1 0).2.2) (by simpa using (h2 0).1) (by simpa using (h2 0).2.1)
            (by simpa using (h2 0).2.2) (by simpa using (h3p 0).1) (by simpa using (h3p 0).2.1)
            (by simpa using (h3p 0).2.2) false s₂ s₃)
          (mkStrictConfig h3.a₁_pos.le h3.b₁_pos.le h3.a₂_pos.le h3.b₂_pos.le
            h3.a₃_pos.le h3.b₃_pos.le hX₂_int false s₂ s₃) := by
      dsimp only [mkStrictConfig, X₂]
      exact hj_f
    have hj_t' :
        Joined
          (mkConfigOnAnnulus h3.a₁_pos.le h3.b₁_pos.le h3.a₂_pos.le h3.b₂_pos.le h3.a₃_pos.le
            h3.b₃_pos.le X₁ (by simpa using (h1 0).1) (by simpa using (h1 0).2.1)
            (by simpa using (h1 0).2.2) (by simpa using (h2 0).1) (by simpa using (h2 0).2.1)
            (by simpa using (h2 0).2.2) (by simpa using (h3p 0).1) (by simpa using (h3p 0).2.1)
            (by simpa using (h3p 0).2.2) true s₂ s₃)
          (mkStrictConfig h3.a₁_pos.le h3.b₁_pos.le h3.a₂_pos.le h3.b₂_pos.le
            h3.a₃_pos.le h3.b₃_pos.le hX₂_int true s₂ s₃) := by
      dsimp only [mkStrictConfig, X₂]
      exact hj_t
    exact hj_f'.symm.trans (heq0 ▸ hj_t')
  exact (hjZ_f.trans hj_ft).trans hjZ_t.symm

private lemma joined_base_all_signs {A B C : Plane} {a₁ b₁ a₂ b₂ a₃ b₃ : ℝ}
    (h3 : IsThreeHoleSpider A B C a₁ b₁ a₂ b₂ a₃ b₃) (s₁ s₂ s₃ : Bool) :
    Joined (mkBaseConfig h3 s₁ s₂ s₃) (mkBaseConfig h3 false false false) := by
  have hflip1 : ∀ t₁ t₂ t₃,
      Joined (mkBaseConfig h3 t₁ t₂ t₃) (mkBaseConfig h3 false t₂ t₃) := fun t₁ t₂ t₃ ↦ by
    cases t₁
    · exact Joined.refl _
    · exact (joined_flip_leg1 h3 t₂ t₃).symm
  have hflip2 : ∀ t₂ t₃,
      Joined (mkBaseConfig h3 false t₂ t₃) (mkBaseConfig h3 false false t₃) := fun t₂ t₃ ↦ by
    cases t₂
    · exact Joined.refl _
    · have hfl := (joined_flip_leg1 h3.rotate t₃ false).symm
      have hmap := Joined.map hfl (f := rotateHomeomorph.symm)
        rotateHomeomorph.symm.continuous
      have hZ_rot : centroid B C A = centroid A B C := by
        simp only [centroid_def]
        congr 1
        abel
      have he1 : rotateHomeomorph.symm (mkBaseConfig h3.rotate true t₃ false) =
          mkBaseConfig h3 false true t₃ := by
        ext <;> simp [mkBaseConfig, mkStrictConfig, mkConfigOnAnnulus, hZ_rot]
      have he2 : rotateHomeomorph.symm (mkBaseConfig h3.rotate false t₃ false) =
          mkBaseConfig h3 false false t₃ := by
        ext <;> simp [mkBaseConfig, mkStrictConfig, mkConfigOnAnnulus, hZ_rot]
      simpa only [he1, he2] using hmap
  have hflip3 : ∀ t₃,
      Joined (mkBaseConfig h3 false false t₃) (mkBaseConfig h3 false false false) := fun t₃ ↦ by
    cases t₃
    · exact Joined.refl _
    · have hfl := (joined_flip_leg1 h3.rotate.rotate false false).symm
      have hmap := Joined.map hfl (f := rotateHomeomorph) rotateHomeomorph.continuous
      have hZ_rot : centroid C A B = centroid A B C := by
        simp only [centroid_def]
        congr 1
        abel
      have he1 : rotateHomeomorph (mkBaseConfig h3.rotate.rotate true false false) =
          mkBaseConfig h3 false false true := by
        ext <;> simp [mkBaseConfig, mkStrictConfig, mkConfigOnAnnulus, hZ_rot]
      have he2 : rotateHomeomorph (mkBaseConfig h3.rotate.rotate false false false) =
          mkBaseConfig h3 false false false := by
        ext <;> simp [mkBaseConfig, mkStrictConfig, mkConfigOnAnnulus, hZ_rot]
      simpa only [he1, he2] using hmap
  exact ((hflip1 s₁ s₂ s₃).trans (hflip2 s₂ s₃)).trans (hflip3 s₃)

private lemma joined_base_of_isThreeHoleSpider {A B C : Plane} {a₁ b₁ a₂ b₂ a₃ b₃ : ℝ}
    (h3 : IsThreeHoleSpider A B C a₁ b₁ a₂ b₂ a₃ b₃)
    (c : SpiderConfiguration A B C a₁ b₁ a₂ b₂ a₃ b₃) :
    Joined (mkBaseConfig h3 false false false) c := by
  obtain ⟨c', hint', hjcc'⟩ := exists_isInteriorConfig_joined h3.isGenericSpider c
  have hint'' := isInteriorConfig_iff.mp hint'
  have h1 := annulus_strict_of_planarCross_ne_zero c'.dist_P_A c'.dist_X_P hint''.1
  have h2 := annulus_strict_of_planarCross_ne_zero c'.dist_Q_B c'.dist_X_Q hint''.2.1
  have h3p := annulus_strict_of_planarCross_ne_zero c'.dist_R_C c'.dist_X_R hint''.2.2
  have hXint : |a₁ - b₁| < dist c'.X A ∧ dist c'.X A < a₁ + b₁ ∧
      |a₂ - b₂| < dist c'.X B ∧ dist c'.X B < a₂ + b₂ ∧
      |a₃ - b₃| < dist c'.X C ∧ dist c'.X C < a₃ + b₃ :=
    ⟨h1.1, h1.2, h2.1, h2.2, h3p.1, h3p.2⟩
  let s₁ := crossSignBool (EuclideanGeometry.planarCross (c'.X - A) (c'.P - A))
  let s₂ := crossSignBool (EuclideanGeometry.planarCross (c'.X - B) (c'.Q - B))
  let s₃ := crossSignBool (EuclideanGeometry.planarCross (c'.X - C) (c'.R - C))
  have hc'_eq : c' = mkStrictConfig h3.a₁_pos.le h3.b₁_pos.le h3.a₂_pos.le h3.b₂_pos.le
      h3.a₃_pos.le h3.b₃_pos.le hXint s₁ s₂ s₃ := by
    have hA : A ≠ c'.X := (dist_pos.mp (lt_of_le_of_lt (abs_nonneg _) h1.1)).symm
    have hB : B ≠ c'.X := (dist_pos.mp (lt_of_le_of_lt (abs_nonneg _) h2.1)).symm
    have hC : C ≠ c'.X := (dist_pos.mp (lt_of_le_of_lt (abs_nonneg _) h3p.1)).symm
    refine SpiderConfiguration.ext rfl ?_ ?_ ?_
    · exact eq_circleInterSigned_of_dist_eq hA c'.dist_P_A (dist_comm c'.P c'.X ▸ c'.dist_X_P)
        (mul_crossSignBool_pos hint''.1)
    · exact eq_circleInterSigned_of_dist_eq hB c'.dist_Q_B (dist_comm c'.Q c'.X ▸ c'.dist_X_Q)
        (mul_crossSignBool_pos hint''.2.1)
    · exact eq_circleInterSigned_of_dist_eq hC c'.dist_R_C (dist_comm c'.R c'.X ▸ c'.dist_X_R)
        (mul_crossSignBool_pos hint''.2.2)
  have hj_Z := joined_interior_same_signs h3
    ⟨h3.centroid_A.1, h3.centroid_A.2, h3.centroid_B.1, h3.centroid_B.2,
     h3.centroid_C.1, h3.centroid_C.2⟩ hXint s₁ s₂ s₃
  have hj_b := joined_base_all_signs h3 s₁ s₂ s₃
  rw [hc'_eq] at hjcc'
  exact (hj_b.symm.trans hj_Z).trans hjcc'.symm

instance instPathConnectedSpaceSpiderConfiguration (A B C : Plane)
    (a₁ b₁ a₂ b₂ a₃ b₃ : ℝ) [Fact (IsThreeHoleSpider A B C a₁ b₁ a₂ b₂ a₃ b₃)] :
    PathConnectedSpace (SpiderConfiguration A B C a₁ b₁ a₂ b₂ a₃ b₃) where
  nonempty := ⟨mkBaseConfig Fact.out false false false⟩
  joined c₁ c₂ :=
    (joined_base_of_isThreeHoleSpider Fact.out c₁).symm.trans
      (joined_base_of_isThreeHoleSpider Fact.out c₂)

instance instConnectedSpaceSpiderConfiguration (A B C : Plane) (a₁ b₁ a₂ b₂ a₃ b₃ : ℝ)
    [Fact (IsThreeHoleSpider A B C a₁ b₁ a₂ b₂ a₃ b₃)] :
    ConnectedSpace (SpiderConfiguration A B C a₁ b₁ a₂ b₂ a₃ b₃) :=
  PathConnectedSpace.connectedSpace

end Connectedness

/-! ### Section 2: Maximal-Atlas Membership and Morse Chart-Inverse API -/

section MorseChartAPI

theorem interiorChart_mem_maximalAtlas (A B C : Plane) (a₁ b₁ a₂ b₂ a₃ b₃ : ℝ)
    [Fact (IsGenericSpider A B C a₁ b₁ a₂ b₂ a₃ b₃)] (s₁ s₂ s₃ : Bool)
    [Nonempty (SpiderConfiguration A B C a₁ b₁ a₂ b₂ a₃ b₃)] :
    interiorChart A B C
      (Fact.out : IsGenericSpider A B C a₁ b₁ a₂ b₂ a₃ b₃).a₁_pos.le
      (Fact.out : IsGenericSpider A B C a₁ b₁ a₂ b₂ a₃ b₃).b₁_pos.le
      (Fact.out : IsGenericSpider A B C a₁ b₁ a₂ b₂ a₃ b₃).a₂_pos.le
      (Fact.out : IsGenericSpider A B C a₁ b₁ a₂ b₂ a₃ b₃).b₂_pos.le
      (Fact.out : IsGenericSpider A B C a₁ b₁ a₂ b₂ a₃ b₃).a₃_pos.le
      (Fact.out : IsGenericSpider A B C a₁ b₁ a₂ b₂ a₃ b₃).b₃_pos.le s₁ s₂ s₃ ∈
      IsManifold.maximalAtlas 𝓘(ℝ, Plane) ∞ (SpiderConfiguration A B C a₁ b₁ a₂ b₂ a₃ b₃) :=
  IsManifold.subset_maximalAtlas (interiorChart_mem_atlas A B C a₁ b₁ a₂ b₂ a₃ b₃ s₁ s₂ s₃)

theorem foldLeg1Chart_mem_maximalAtlas (A B C : Plane) (a₁ b₁ a₂ b₂ a₃ b₃ : ℝ)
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
      IsManifold.maximalAtlas 𝓘(ℝ, Plane) ∞ (SpiderConfiguration A B C a₁ b₁ a₂ b₂ a₃ b₃) :=
  IsManifold.subset_maximalAtlas
    (foldLeg1Chart_mem_atlas A B C a₁ b₁ a₂ b₂ a₃ b₃ u₁ hu₁ ε₁ s₂ s₃)

theorem rotateChart_foldLeg1Chart_mem_maximalAtlas (A B C : Plane) (a₁ b₁ a₂ b₂ a₃ b₃ : ℝ)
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
      IsManifold.maximalAtlas 𝓘(ℝ, Plane) ∞ (SpiderConfiguration A B C a₁ b₁ a₂ b₂ a₃ b₃) :=
  IsManifold.subset_maximalAtlas
    (rotateChart_foldLeg1Chart_mem_atlas A B C a₁ b₁ a₂ b₂ a₃ b₃ u₁ hu₁ ε₁ s₂ s₃)

theorem rotateChart_rotateChart_foldLeg1Chart_mem_maximalAtlas (A B C : Plane)
    (a₁ b₁ a₂ b₂ a₃ b₃ : ℝ) [Fact (IsGenericSpider A B C a₁ b₁ a₂ b₂ a₃ b₃)]
    (u₁ : Plane) (hu₁ : ‖u₁‖ = 1) (ε₁ s₂ s₃ : Bool)
    [Nonempty (SpiderConfiguration A B C a₁ b₁ a₂ b₂ a₃ b₃)]
    [Nonempty (SpiderConfiguration C A B a₃ b₃ a₁ b₁ a₂ b₂)] :
    rotateChart (rotateChart (foldLeg1Chart C A B
      (Fact.out : IsGenericSpider A B C a₁ b₁ a₂ b₂ a₃ b₃).rotate.rotate.a₁_pos
      (Fact.out : IsGenericSpider A B C a₁ b₁ a₂ b₂ a₃ b₃).rotate.rotate.b₁_pos
      (Fact.out : IsGenericSpider A B C a₁ b₁ a₂ b₂ a₃ b₃).rotate.rotate.a₂_pos.le
      (Fact.out : IsGenericSpider A B C a₁ b₁ a₂ b₂ a₃ b₃).rotate.rotate.b₂_pos.le
      (Fact.out : IsGenericSpider A B C a₁ b₁ a₂ b₂ a₃ b₃).rotate.rotate.a₃_pos.le
      (Fact.out : IsGenericSpider A B C a₁ b₁ a₂ b₂ a₃ b₃).rotate.rotate.b₃_pos.le
      u₁ hu₁ ε₁ s₂ s₃)) ∈
      IsManifold.maximalAtlas 𝓘(ℝ, Plane) ∞ (SpiderConfiguration A B C a₁ b₁ a₂ b₂ a₃ b₃) :=
  IsManifold.subset_maximalAtlas
    (rotateChart_rotateChart_foldLeg1Chart_mem_atlas A B C a₁ b₁ a₂ b₂ a₃ b₃ u₁ hu₁ ε₁ s₂ s₃)

theorem cornerLeg12Chart_mem_maximalAtlas (A B C : Plane) (a₁ b₁ a₂ b₂ a₃ b₃ : ℝ)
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
      IsManifold.maximalAtlas 𝓘(ℝ, Plane) ∞ (SpiderConfiguration A B C a₁ b₁ a₂ b₂ a₃ b₃) :=
  IsManifold.subset_maximalAtlas
    (cornerLeg12Chart_mem_atlas A B C a₁ b₁ a₂ b₂ a₃ b₃ u₁ hu₁ u₂ hu₂ σ₁₂ s₃)

theorem rotateChart_cornerLeg12Chart_mem_maximalAtlas (A B C : Plane) (a₁ b₁ a₂ b₂ a₃ b₃ : ℝ)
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
      IsManifold.maximalAtlas 𝓘(ℝ, Plane) ∞ (SpiderConfiguration A B C a₁ b₁ a₂ b₂ a₃ b₃) :=
  IsManifold.subset_maximalAtlas
    (rotateChart_cornerLeg12Chart_mem_atlas A B C a₁ b₁ a₂ b₂ a₃ b₃ u₁ hu₁ u₂ hu₂ σ₁₂ s₃)

theorem rotateChart_rotateChart_cornerLeg12Chart_mem_maximalAtlas (A B C : Plane)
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
      IsManifold.maximalAtlas 𝓘(ℝ, Plane) ∞ (SpiderConfiguration A B C a₁ b₁ a₂ b₂ a₃ b₃) :=
  IsManifold.subset_maximalAtlas
    (rotateChart_rotateChart_cornerLeg12Chart_mem_atlas A B C a₁ b₁ a₂ b₂ a₃ b₃ u₁ hu₁ u₂ hu₂
      σ₁₂ s₃)

theorem spiderProj_comp_extend_symm_eqOn_interiorChart {A B C : Plane} {a₁ b₁ a₂ b₂ a₃ b₃ : ℝ}
    (ha₁ : 0 ≤ a₁) (hb₁ : 0 ≤ b₁) (ha₂ : 0 ≤ a₂) (hb₂ : 0 ≤ b₂)
    (ha₃ : 0 ≤ a₃) (hb₃ : 0 ≤ b₃) (s₁ s₂ s₃ : Bool)
    [Nonempty (SpiderConfiguration A B C a₁ b₁ a₂ b₂ a₃ b₃)] :
    let e := interiorChart A B C ha₁ hb₁ ha₂ hb₂ ha₃ hb₃ s₁ s₂ s₃
    EqOn (spiderProj ∘ (e.extend 𝓘(ℝ, Plane)).symm)
      (orientReflect (xor s₁ (xor s₂ s₃))) e.target := by
  intro e y hy
  simp only [Function.comp_def, OpenPartialHomeomorph.extend_coe_symm,
    modelWithCornersSelf_coe_symm, id_eq, spiderProj_def]
  exact interiorChart_symm_X A B C ha₁ hb₁ ha₂ hb₂ ha₃ hb₃ s₁ s₂ s₃ hy

theorem spiderProj_comp_extend_symm_eqOn_foldLeg1Chart {A B C : Plane} {a₁ b₁ a₂ b₂ a₃ b₃ : ℝ}
    (ha₁ : 0 < a₁) (hb₁ : 0 < b₁) (ha₂ : 0 ≤ a₂) (hb₂ : 0 ≤ b₂)
    (ha₃ : 0 ≤ a₃) (hb₃ : 0 ≤ b₃) (u₁ : Plane) (hu₁ : ‖u₁‖ = 1) (ε₁ s₂ s₃ : Bool)
    [Nonempty (SpiderConfiguration A B C a₁ b₁ a₂ b₂ a₃ b₃)] :
    let e := foldLeg1Chart A B C ha₁ hb₁ ha₂ hb₂ ha₃ hb₃ u₁ hu₁ ε₁ s₂ s₃
    EqOn (spiderProj ∘ (e.extend 𝓘(ℝ, Plane)).symm)
      (foldProj A u₁ (signBool ε₁ • u₁) a₁ b₁ (!(xor s₂ s₃))) e.target := by
  intro e y hy
  simp only [Function.comp_def, OpenPartialHomeomorph.extend_coe_symm,
    modelWithCornersSelf_coe_symm, id_eq, spiderProj_def]
  exact foldLeg1Chart_symm_X A B C ha₁ hb₁ ha₂ hb₂ ha₃ hb₃ u₁ hu₁ ε₁ s₂ s₃ hy

theorem spiderProj_comp_extend_symm_eqOn_cornerLeg12Chart {A B C : Plane} {a₁ b₁ a₂ b₂ a₃ b₃ : ℝ}
    (ha₁ : 0 < a₁) (hb₁ : 0 < b₁) (ha₂ : 0 < a₂) (hb₂ : 0 < b₂)
    (ha₃ : 0 ≤ a₃) (hb₃ : 0 ≤ b₃) (u₁ : Plane) (hu₁ : ‖u₁‖ = 1) (u₂ : Plane) (hu₂ : ‖u₂‖ = 1)
    (σ₁₂ s₃ : Bool) [Nonempty (SpiderConfiguration A B C a₁ b₁ a₂ b₂ a₃ b₃)] :
    let e := cornerLeg12Chart A B C ha₁ hb₁ ha₂ hb₂ ha₃ hb₃ u₁ hu₁ u₂ hu₂ σ₁₂ s₃
    EqOn (spiderProj ∘ (e.extend 𝓘(ℝ, Plane)).symm)
      (cornerProj A B u₁ u₂ a₁ b₁ a₂ b₂ σ₁₂ (xor σ₁₂ s₃)) e.target := by
  intro e y hy
  simp only [Function.comp_def, OpenPartialHomeomorph.extend_coe_symm,
    modelWithCornersSelf_coe_symm, id_eq, spiderProj_def]
  exact cornerLeg12Chart_symm_X A B C ha₁ hb₁ ha₂ hb₂ ha₃ hb₃ u₁ hu₁ u₂ hu₂ σ₁₂ s₃ hy

theorem spiderProj_comp_extend_symm_rotateChart {A B C : Plane} {a₁ b₁ a₂ b₂ a₃ b₃ : ℝ}
    (e : OpenPartialHomeomorph (SpiderConfiguration B C A a₂ b₂ a₃ b₃ a₁ b₁) Plane) :
    spiderProj ∘ ((rotateChart e).extend 𝓘(ℝ, Plane)).symm =
      spiderProj ∘ (e.extend 𝓘(ℝ, Plane)).symm := by
  ext y
  simp only [Function.comp_def, OpenPartialHomeomorph.extend_coe_symm,
    modelWithCornersSelf_coe_symm, id_eq, rotateChart_symm_apply, spiderProj_def,
    rotateConfig_X]

end MorseChartAPI

end Papers.arxiv_2301_09314
