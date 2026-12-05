module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: S. M. Bakiev, A. A. Kon'kov, "On the
   existence of solutions of the Dirichlet problem for $p$-Laplacian on Riemannian manifolds",
   arXiv:2302.13366 (v1), https://arxiv.org/abs/2302.13366. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2302_13366.ChartDomains
public import TauCeti.Analysis.Sobolev.LipschitzDomain.Basic

import Mathlib.MeasureTheory.Integral.IntervalIntegral.ContDiff
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.Sobolev.Poincare.Slab
import TauCeti.Analysis.Sobolev.Poincare.Wirtinger.Basic
import TauCeti.Geometry.Manifold.Riemannian.Basic
import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Support
import TauCeti.MeasureTheory.Function.Lp.LIntegralRpow

/-!
# Poincaré Inequalities on Pre-Compact Lipschitz Domains on Riemannian Manifolds

This module formalizes pre-compact Lipschitz domains `IsPrecompactLipschitzDomain` on smooth
Riemannian manifolds with boundary using `TauCeti`'s canonical local Lipschitz boundary charts
(`Set.IsLipschitzDomainAtWith`), and proves **Lemma 2.2** (`\label{l2.2}`, mean-value Poincaré
inequality), **Lemma 2.1** (`\label{l2.1}`, subset-mean Poincaré inequality), and the boundary
Poincaré–Friedrichs inequality for S. M. Bakiev and A. A. Kon'kov, *"On the existence of solutions
of the Dirichlet problem for `p`-Laplacian on Riemannian manifolds"* (`arXiv:2302.13366v1`).

## Main declarations

* `Papers.«arxiv-2302.13366».IsPrecompactLipschitzDomain`: open, nonempty, connected
  (`IsPreconnected`), pre-compact (`IsCompact (closure G)`) subset `G ⊆ M` whose interior
  coordinate image is locally a Lipschitz domain (`Set.IsLipschitzDomainAtWith`) at every point
  `x ∈ frontier G`.
* `Papers.«arxiv-2302.13366».isPrecompactLipschitzDomain_univ_of_compactSpace`: non-vacuity
  witness showing that every compact connected nonempty manifold with boundary (such as
  `TauCeti.Manifold.FlatClosedBall n`) satisfies `IsPrecompactLipschitzDomain univ`.
* `Papers.«arxiv-2302.13366».exists_poincare_mean_le`: **Lemma 2.2** (`\label{l2.2}`), the
  mean-value Poincaré inequality `∫_ω |φ - α|^p dV ≤ C ∫_ω ‖∇φ‖^p dV` on any pre-compact Lipschitz
  domain `ω ⊆ M`.
* `Papers.«arxiv-2302.13366».exists_poincare_subset_mean_le`: **Lemma 2.1** (`\label{l2.1}`), the
  subset-mean Poincaré inequality `∫_G |u|^p dV ≤ C (∫_G ‖∇u‖^p dV + |∫_ω u dV|^p)` for any
  positive-measure subset `ω ⊆ G`.
* `Papers.«arxiv-2302.13366».exists_poincare_zero_boundary_le`: the boundary Poincaré–Friedrichs
  inequality `∫_G |φ|^p dV ≤ C ∫_G ‖∇φ‖^p dV` for `(φ, gφ) ∈ W̊_p^1(G, closure G ∩ ∂M)` on a
  pre-compact Lipschitz domain `G` intersecting `∂M`.

## Source correspondence

* `main.tex`, Section 2:
  * Lemma 2.1 (`\label{l2.1}`, lines 371–393): `exists_poincare_subset_mean_le`
  * Lemma 2.2 (`\label{l2.2}`, lines 395–424): `exists_poincare_mean_le`
  * Boundary Poincaré–Friedrichs inequality (lines 1010–1033):
    `exists_poincare_zero_boundary_le`.
-/

public section

noncomputable section

open Bornology Bundle Filter Function MeasureTheory Metric Module Set TauCeti TauCeti.Manifold
  TopologicalSpace Topology
open scoped ContDiff ENNReal Gradient InnerProductSpace Manifold NNReal

namespace Papers.arxiv_2302_13366

private abbrev ModelE (n : ℕ) := EuclideanSpace ℝ (Fin (n + 1))
private abbrev SplitF (n : ℕ) := WithLp 2 (ℝ × EuclideanSpace ℝ (Fin n))

/-! ### 1. Pre-Compact Lipschitz Domains on Manifolds with Boundary -/

section LipschitzDomainDef

variable {n : ℕ} {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace (n + 1)) M]

/-- `IsPrecompactLipschitzDomain G` asserts that `G ⊆ M` is an open, nonempty, connected
(`IsPreconnected`), pre-compact (`IsCompact (closure G)`) subset of `M` whose interior coordinate
image `(extChartAt (𝓡∂ (n + 1)) x) '' (G ∩ interior M ∩ (extChartAt x).source)` is locally a
Lipschitz domain (`Set.IsLipschitzDomainAtWith`) at every point `x ∈ frontier G`. -/
def IsPrecompactLipschitzDomain (G : Set M) : Prop :=
  IsOpen G ∧ G.Nonempty ∧ IsPreconnected G ∧ IsCompact (closure G) ∧
    ∀ x ∈ frontier G, ∃ L : ℝ≥0,
      ((extChartAt (𝓡∂ (n + 1)) x) ''
        (G ∩ (𝓡∂ (n + 1)).interior M ∩
          (extChartAt (𝓡∂ (n + 1)) x).source)).IsLipschitzDomainAtWith
          (E := EuclideanSpace ℝ (Fin n)) L (extChartAt (𝓡∂ (n + 1)) x x)

theorem isPrecompactLipschitzDomain_def (G : Set M) :
    IsPrecompactLipschitzDomain (n := n) G ↔
      IsOpen G ∧ G.Nonempty ∧ IsPreconnected G ∧ IsCompact (closure G) ∧
        ∀ x ∈ frontier G, ∃ L : ℝ≥0,
          ((extChartAt (𝓡∂ (n + 1)) x) ''
            (G ∩ (𝓡∂ (n + 1)).interior M ∩
              (extChartAt (𝓡∂ (n + 1)) x).source)).IsLipschitzDomainAtWith
              (E := EuclideanSpace ℝ (Fin n)) L (extChartAt (𝓡∂ (n + 1)) x x) := by
  rw [IsPrecompactLipschitzDomain]

@[simp, grind =]
theorem isPrecompactLipschitzDomain_iff {G : Set M} :
    IsPrecompactLipschitzDomain (n := n) G ↔
      IsOpen G ∧ G.Nonempty ∧ IsPreconnected G ∧ IsCompact (closure G) ∧
        ∀ x ∈ frontier G, ∃ L : ℝ≥0,
          ((extChartAt (𝓡∂ (n + 1)) x) ''
            (G ∩ (𝓡∂ (n + 1)).interior M ∩
              (extChartAt (𝓡∂ (n + 1)) x).source)).IsLipschitzDomainAtWith
              (E := EuclideanSpace ℝ (Fin n)) L (extChartAt (𝓡∂ (n + 1)) x x) := by
  rw [IsPrecompactLipschitzDomain]

theorem IsPrecompactLipschitzDomain.isOpen {G : Set M}
    (hG : IsPrecompactLipschitzDomain (n := n) G) : IsOpen G :=
  (isPrecompactLipschitzDomain_iff.mp hG).1

theorem IsPrecompactLipschitzDomain.nonempty {G : Set M}
    (hG : IsPrecompactLipschitzDomain (n := n) G) : G.Nonempty :=
  (isPrecompactLipschitzDomain_iff.mp hG).2.1

theorem IsPrecompactLipschitzDomain.isPreconnected {G : Set M}
    (hG : IsPrecompactLipschitzDomain (n := n) G) : IsPreconnected G :=
  (isPrecompactLipschitzDomain_iff.mp hG).2.2.1

theorem IsPrecompactLipschitzDomain.isCompact_closure {G : Set M}
    (hG : IsPrecompactLipschitzDomain (n := n) G) : IsCompact (closure G) :=
  (isPrecompactLipschitzDomain_iff.mp hG).2.2.2.1

/-- On any compact connected nonempty manifold with boundary (such as
`TauCeti.Manifold.FlatClosedBall n`), the whole manifold `univ` is a pre-compact Lipschitz
domain. -/
theorem isPrecompactLipschitzDomain_univ_of_compactSpace [CompactSpace M] [Nonempty M]
    [ConnectedSpace M] :
    IsPrecompactLipschitzDomain (n := n) (univ : Set M) := by
  refine isPrecompactLipschitzDomain_iff.mpr
    ⟨isOpen_univ, univ_nonempty, isPreconnected_univ, by simpa using isCompact_univ, ?_⟩
  intro x hx
  simp at hx

end LipschitzDomainDef

section MeasureProps

variable {n : ℕ} {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace (n + 1)) M]
  [IsManifold (𝓡∂ (n + 1)) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace (𝓡∂ (n + 1)) x)]
  [IsContMDiffRiemannianBundle (𝓡∂ (n + 1)) ∞ (EuclideanSpace ℝ (Fin (n + 1)))
    (fun x : M ↦ TangentSpace (𝓡∂ (n + 1)) x)]
  [MeasurableSpace M] [BorelSpace M]

local instance instIsManifoldOnePoincare : IsManifold (𝓡∂ (n + 1)) 1 M :=
  IsManifold.of_le (n := ∞) (by decide)

local instance instIsContinuousRiemannianBundlePoincare :
    IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin (n + 1)))
      (fun x : M ↦ TangentSpace (𝓡∂ (n + 1)) x) :=
  IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := 𝓡∂ (n + 1)) (n := ∞)

theorem IsPrecompactLipschitzDomain.measure_ne_zero [LindelofSpace M] {G : Set M}
    (hG : IsPrecompactLipschitzDomain (n := n) G) :
    TauCeti.riemannianVolume (𝓡∂ (n + 1)) M G ≠ 0 :=
  Measure.IsOpenPosMeasure.open_pos G hG.isOpen hG.nonempty

theorem IsPrecompactLipschitzDomain.measure_lt_top [LindelofSpace M] {G : Set M}
    (hG : IsPrecompactLipschitzDomain (n := n) G) :
    TauCeti.riemannianVolume (𝓡∂ (n + 1)) M G < ⊤ :=
  (measure_mono subset_closure).trans_lt hG.isCompact_closure.measure_lt_top

/-! ### 2. Local Poincaré–Wirtinger Inequality on a Truncated Lipschitz Epigraph Cylinder -/

private lemma ennreal_add_rpow_le {A B : ℝ≥0∞} {p : ℝ} (hp : 0 ≤ p) :
    (A + B) ^ p ≤ ENNReal.ofReal ((2 : ℝ) ^ p) * (A ^ p + B ^ p) := by
  have h2 : ENNReal.ofReal ((2 : ℝ) ^ p) = (2 : ℝ≥0∞) ^ p := by
    rw [← ENNReal.ofReal_rpow_of_pos zero_lt_two]; norm_num
  rw [h2]
  rcases le_total A B with hAB | hBA
  · calc (A + B) ^ p ≤ (B + B) ^ p := ENNReal.rpow_le_rpow (add_le_add hAB le_rfl) hp
      _ = (2 * B) ^ p := by rw [two_mul]
      _ = (2 : ℝ≥0∞) ^ p * B ^ p := ENNReal.mul_rpow_of_nonneg 2 B hp
      _ ≤ (2 : ℝ≥0∞) ^ p * (A ^ p + B ^ p) := mul_le_mul_of_nonneg_left le_add_self bot_le
  · calc (A + B) ^ p ≤ (A + A) ^ p := ENNReal.rpow_le_rpow (add_le_add le_rfl hBA) hp
      _ = (2 * A) ^ p := by rw [two_mul]
      _ = (2 : ℝ≥0∞) ^ p * A ^ p := ENNReal.mul_rpow_of_nonneg 2 A hp
      _ ≤ (2 : ℝ≥0∞) ^ p * (A ^ p + B ^ p) := mul_le_mul_of_nonneg_left le_self_add bot_le

/-- Tonelli decomposition of the lower integral over a truncated continuous epigraph cylinder
`Ω = {z : SplitF n | z.snd ∈ ball 0 b ∧ γ z.snd < z.fst ∧ z.fst < a}`. -/
private lemma setLIntegral_epigraph_eq {a b : ℝ} {γ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hγ_cont : Continuous γ) (F : SplitF n → ℝ≥0∞)
    (hF : ContinuousOn F {z : SplitF n | z.snd ∈ ball 0 b ∧ γ z.snd < z.fst ∧ z.fst < a}) :
    ∫⁻ z in {z : SplitF n | z.snd ∈ ball 0 b ∧ γ z.snd < z.fst ∧ z.fst < a}, F z ∂volume =
      ∫⁻ y in ball 0 b, ∫⁻ t in Ioo (γ y) a, F (WithLp.toLp 2 (t, y)) ∂volume ∂volume := by
  let Ω : Set (SplitF n) := {z : SplitF n | z.snd ∈ ball 0 b ∧ γ z.snd < z.fst ∧ z.fst < a}
  let P : Set (ℝ × EuclideanSpace ℝ (Fin n)) :=
    {w : ℝ × EuclideanSpace ℝ (Fin n) | w.2 ∈ ball 0 b ∧ γ w.2 < w.1 ∧ w.1 < a}
  have hP_open : IsOpen P :=
    (isOpen_ball.preimage continuous_snd).inter
      ((isOpen_lt (hγ_cont.comp continuous_snd) continuous_fst).inter
        (isOpen_lt continuous_fst continuous_const))
  let g := MeasurableEquiv.toLp 2 (ℝ × EuclideanSpace ℝ (Fin n))
  have hmp : MeasurePreserving g (volume.prod volume) (volume : Measure (SplitF n)) :=
    WithLp.volume_preserving_toLp ℝ (EuclideanSpace ℝ (Fin n))
  have hpre : g ⁻¹' Ω = P := rfl
  have hcontP : ContinuousOn (fun w : ℝ × EuclideanSpace ℝ (Fin n) ↦ F (WithLp.toLp 2 w)) P :=
    hF.comp
      (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ
        (EuclideanSpace ℝ (Fin n))).symm.continuous.continuousOn
      (fun _ hw ↦ hw)
  let G : ℝ × EuclideanSpace ℝ (Fin n) → ℝ≥0∞ :=
    P.indicator (fun w ↦ F (WithLp.toLp 2 w))
  have hG_meas : AEMeasurable G (volume.prod volume) :=
    (aemeasurable_indicator_iff hP_open.measurableSet).mpr
      (hcontP.aemeasurable hP_open.measurableSet)
  rw [← hmp.setLIntegral_comp_preimage_emb g.measurableEmbedding F Ω, hpre]
  calc ∫⁻ w in P, F (WithLp.toLp 2 w) ∂(volume.prod volume)
      = ∫⁻ w, G w ∂(volume.prod volume) := (lintegral_indicator hP_open.measurableSet _).symm
    _ = ∫⁻ y, ∫⁻ t, G (t, y) ∂volume ∂volume := lintegral_prod_symm G hG_meas
    _ = ∫⁻ y, (ball (0 : EuclideanSpace ℝ (Fin n)) b).indicator
          (fun y ↦ ∫⁻ t in Ioo (γ y) a, F (WithLp.toLp 2 (t, y)) ∂volume) y ∂volume := by
        refine lintegral_congr fun y ↦ ?_
        by_cases hy : y ∈ ball (0 : EuclideanSpace ℝ (Fin n)) b
        · rw [Set.indicator_of_mem hy, ← lintegral_indicator measurableSet_Ioo]
          refine lintegral_congr fun t ↦ ?_
          by_cases ht : t ∈ Ioo (γ y) a
          · have hw : (t, y) ∈ P := ⟨hy, ht.1, ht.2⟩
            simp [G, Set.indicator_of_mem hw, Set.indicator_of_mem ht]
          · have hw : (t, y) ∉ P := fun h ↦ ht ⟨h.2.1, h.2.2⟩
            simp [G, Set.indicator_of_notMem hw, Set.indicator_of_notMem ht]
        · rw [Set.indicator_of_notMem hy]
          have h0 : ∀ t, G (t, y) = 0 := fun t ↦ by
            have hw : (t, y) ∉ P := fun h ↦ hy h.1
            simp [G, Set.indicator_of_notMem hw]
          simp [h0]
    _ = ∫⁻ y in ball 0 b, ∫⁻ t in Ioo (γ y) a, F (WithLp.toLp 2 (t, y)) ∂volume ∂volume :=
        lintegral_indicator isOpen_ball.measurableSet _

/-- Local Poincaré–Wirtinger inequality on a truncated continuous epigraph cylinder
`Ω = {z : SplitF n | z.snd ∈ ball 0 b ∧ γ z.snd < z.fst ∧ z.fst < a}` with `|γ y| < a / 2` on
`ball 0 b`, comparing any `C¹` function `v` against its average over the top convex slab
`S_top = {z | z.fst ∈ Ioo (a / 2) a ∧ z.snd ∈ ball 0 b}`. -/
private lemma exists_poincare_epigraph_cylinder {p a b : ℝ} (hp : 1 ≤ p)
    (ha : 0 < a) (hb : 0 < b) {γ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hγ_cont : Continuous γ)
    (hγ_bound : ∀ y ∈ ball (0 : EuclideanSpace ℝ (Fin n)) b, -a / 2 < γ y ∧ γ y < a / 2) :
    let Ω : Set (SplitF n) := {z | z.snd ∈ ball 0 b ∧ γ z.snd < z.fst ∧ z.fst < a}
    let S_top : Set (SplitF n) := {z | z.fst ∈ Ioo (a / 2) a ∧ z.snd ∈ ball 0 b}
    ∃ C > 0, ∀ (v : SplitF n → ℝ), ContDiffOn ℝ 1 v Ω →
      let α : ℝ := ⨍ z in S_top, v z ∂volume
      ∫⁻ z in Ω, ‖v z - α‖ₑ ^ p ∂volume ≤
        ENNReal.ofReal C * ∫⁻ z in Ω, ‖fderiv ℝ v z‖ₑ ^ p ∂volume := by
  intro Ω S_top
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  let eLp := WithLp.prodContinuousLinearEquiv 2 ℝ ℝ (EuclideanSpace ℝ (Fin n))
  have hΩ_open : IsOpen Ω :=
    (isOpen_ball.preimage (continuous_snd.comp eLp.continuous)).inter
      ((isOpen_lt (hγ_cont.comp (continuous_snd.comp eLp.continuous))
          (continuous_fst.comp eLp.continuous)).inter
        (isOpen_lt (continuous_fst.comp eLp.continuous) continuous_const))
  have hStop_open : IsOpen S_top :=
    (isOpen_Ioo.preimage (continuous_fst.comp eLp.continuous)).inter
      (isOpen_ball.preimage (continuous_snd.comp eLp.continuous))
  have hStop_sub : S_top ⊆ Ω := fun z ⟨ht, hy⟩ ↦
    ⟨hy, (hγ_bound z.snd hy).2.trans ht.1, ht.2⟩
  have hStop_conv : Convex ℝ S_top := by
    intro z₁ hz₁ z₂ hz₂ a₁ a₂ ha₁ ha₂ hsum
    exact ⟨(convex_Ioo (a / 2) a) hz₁.1 hz₂.1 ha₁ ha₂ hsum,
      (convex_ball 0 b) hz₁.2 hz₂.2 ha₁ ha₂ hsum⟩
  have hStop_bdd : IsBounded S_top :=
    (isBounded_normalCylinder (E := EuclideanSpace ℝ (Fin n)) a b).subset fun z ⟨ht, hy⟩ ↦ by
      rw [mem_normalCylinder]
      exact ⟨by linarith [ht.1], ht.2, by simpa [mem_ball, dist_zero_right] using hy⟩
  have hStop_ne : S_top.Nonempty := by
    refine ⟨WithLp.toLp 2 (3 * a / 4, (0 : EuclideanSpace ℝ (Fin n))), ?_⟩
    change (3 * a / 4) ∈ Ioo (a / 2) a ∧ (0 : EuclideanSpace ℝ (Fin n)) ∈ ball 0 b
    exact ⟨by constructor <;> linarith, mem_ball_self hb⟩
  have hStop_pos : (volume : Measure (SplitF n)) S_top ≠ 0 :=
    Measure.IsOpenPosMeasure.open_pos S_top hStop_open hStop_ne
  let c_top : ℝ := ((volume : Measure (SplitF n)).real (ball (0 : SplitF n) 1) *
    diam S_top ^ (finrank ℝ (SplitF n) + 1) / (volume : Measure (SplitF n)).real S_top) ^ p + 1
  have hc_top_pos : 0 < c_top :=
    add_pos_of_nonneg_of_pos (Real.rpow_nonneg (by positivity) p) zero_lt_one
  let C : ℝ := (2 : ℝ) ^ p * (2 * a) ^ p + (2 : ℝ) ^ p * 4 * c_top
  have hC_pos : 0 < C := by positivity
  refine ⟨C, hC_pos, fun v hv ↦ ?_⟩
  intro α
  have hv_top : ContDiffOn ℝ 1 v S_top := hv.mono hStop_sub
  have htop_est : ∫⁻ z in S_top, ‖v z - α‖ₑ ^ p ∂volume ≤
      ENNReal.ofReal c_top * ∫⁻ z in Ω, ‖fderiv ℝ v z‖ₑ ^ p ∂volume := by
    have hPW := TauCeti.lintegral_enorm_sub_setAverage_rpow_le_of_convex hStop_conv
      hStop_bdd hv_top subset_rfl hStop_pos hp
    calc ∫⁻ z in S_top, ‖v z - α‖ₑ ^ p ∂volume
        ≤ ENNReal.ofReal c_top * ∫⁻ z in S_top, ‖fderiv ℝ v z‖ₑ ^ p ∂volume :=
          hPW.trans (mul_le_mul_of_nonneg_right
            (ENNReal.ofReal_le_ofReal (by dsimp [c_top]; linarith)) bot_le)
      _ ≤ ENNReal.ofReal c_top * ∫⁻ z in Ω, ‖fderiv ℝ v z‖ₑ ^ p ∂volume :=
          mul_le_mul_of_nonneg_left (lintegral_mono_set hStop_sub) bot_le
  have hslice_est {y : EuclideanSpace ℝ (Fin n)} (hy : y ∈ ball (0 : EuclideanSpace ℝ (Fin n)) b) :
      ∫⁻ t in Ioo (γ y) a, ‖v (WithLp.toLp 2 (t, y)) - α‖ₑ ^ p ∂volume ≤
        ENNReal.ofReal ((2 : ℝ) ^ p * (2 * a) ^ p) *
          ∫⁻ u in Ioo (γ y) a, ‖fderiv ℝ v (WithLp.toLp 2 (u, y))‖ₑ ^ p ∂volume +
        ENNReal.ofReal ((2 : ℝ) ^ p * 4) *
          ∫⁻ s in Ioo (a / 2) a, ‖v (WithLp.toLp 2 (s, y)) - α‖ₑ ^ p ∂volume := by
    let line : ℝ → SplitF n := fun s ↦ WithLp.toLp 2 (s, y)
    have hline_c1 : ContDiff ℝ 1 line :=
      (eLp.symm.contDiff).comp (contDiff_id.prodMk contDiff_const)
    have hline_deriv (s : ℝ) :
        HasDerivAt line (WithLp.toLp 2 (1, (0 : EuclideanSpace ℝ (Fin n)))) s :=
      (eLp.symm.hasFDerivAt).comp_hasDerivAt s
        ((hasDerivAt_id s).prodMk (hasDerivAt_const s y))
    have hline_mem {t : ℝ} (ht : t ∈ Ioo (γ y) a) : line t ∈ Ω := ⟨hy, ht.1, ht.2⟩
    have hg_c1 : ContDiffOn ℝ 1 (v ∘ line) (Ioo (γ y) a) :=
      hv.comp hline_c1.contDiffOn fun _ ht ↦ hline_mem ht
    have hderiv_le {u : ℝ} (hu : u ∈ Ioo (γ y) a) :
        ‖deriv (v ∘ line) u‖ₑ ≤ ‖fderiv ℝ v (line u)‖ₑ := by
      have hv_diff : DifferentiableAt ℝ v (line u) :=
        (hv.differentiableOn one_ne_zero).differentiableAt (hΩ_open.mem_nhds (hline_mem hu))
      have hhd : HasDerivAt (v ∘ line)
          (fderiv ℝ v (line u) (WithLp.toLp 2 (1, (0 : EuclideanSpace ℝ (Fin n))))) u :=
        hv_diff.hasFDerivAt.comp_hasDerivAt u (hline_deriv u)
      rw [hhd.deriv, ← ofReal_norm, ← ofReal_norm]
      refine ENNReal.ofReal_le_ofReal ?_
      have hb1 := (fderiv ℝ v (line u)).le_opNorm
        (WithLp.toLp 2 (1, (0 : EuclideanSpace ℝ (Fin n))))
      have hnorm1 : ‖WithLp.toLp 2 ((1 : ℝ), (0 : EuclideanSpace ℝ (Fin n)))‖ = 1 := by
        have hsq : ‖WithLp.toLp 2 ((1 : ℝ), (0 : EuclideanSpace ℝ (Fin n)))‖ ^ 2 = 1 := by
          rw [WithLp.prod_norm_sq_eq_of_L2]; simp
        nlinarith [norm_nonneg (WithLp.toLp 2 ((1 : ℝ), (0 : EuclideanSpace ℝ (Fin n))))]
      rwa [hnorm1, mul_one] at hb1
    have hvol_Iy : volume (Ioo (γ y) a) ≤ ENNReal.ofReal (2 * a) := by
      rw [Real.volume_Ioo]
      exact ENNReal.ofReal_le_ofReal (by linarith [(hγ_bound y hy).1])
    have hdiff_rpow {t s : ℝ} (ht : t ∈ Ioo (γ y) a) (hs : s ∈ Ioo (a / 2) a) :
        ‖v (line t) - v (line s)‖ₑ ^ p ≤
          ENNReal.ofReal ((2 * a) ^ (p - 1)) *
            ∫⁻ u in Ioo (γ y) a, ‖fderiv ℝ v (line u)‖ₑ ^ p ∂volume := by
      have hs_Iy : s ∈ Ioo (γ y) a := ⟨(hγ_bound y hy).2.trans hs.1, hs.2⟩
      have hseg : ‖v (line t) - v (line s)‖ₑ ≤
          ∫⁻ u in Ioo (γ y) a, ‖fderiv ℝ v (line u)‖ₑ ∂volume := by
        rcases le_total t s with hts | hst
        · have hsub : Icc t s ⊆ Ioo (γ y) a := fun u hu ↦
            ⟨lt_of_lt_of_le ht.1 hu.1, lt_of_le_of_lt hu.2 hs_Iy.2⟩
          calc ‖v (line t) - v (line s)‖ₑ
              = ‖(v ∘ line) s - (v ∘ line) t‖ₑ := by
                change ‖v (line t) - v (line s)‖ₑ = ‖v (line s) - v (line t)‖ₑ
                rw [← eNorm_neg, neg_sub]
            _ ≤ ∫⁻ u in Icc t s, ‖deriv (v ∘ line) u‖ₑ ∂volume :=
                eNorm_sub_le_lintegral_deriv_of_contDiffOn_Icc (hg_c1.mono hsub) hts
            _ ≤ ∫⁻ u in Ioo (γ y) a, ‖deriv (v ∘ line) u‖ₑ ∂volume := lintegral_mono_set hsub
            _ ≤ ∫⁻ u in Ioo (γ y) a, ‖fderiv ℝ v (line u)‖ₑ ∂volume :=
                setLIntegral_mono' measurableSet_Ioo fun _ hu ↦ hderiv_le hu
        · have hsub : Icc s t ⊆ Ioo (γ y) a := fun u hu ↦
            ⟨lt_of_lt_of_le hs_Iy.1 hu.1, lt_of_le_of_lt hu.2 ht.2⟩
          calc ‖v (line t) - v (line s)‖ₑ
              ≤ ∫⁻ u in Icc s t, ‖deriv (v ∘ line) u‖ₑ ∂volume :=
                eNorm_sub_le_lintegral_deriv_of_contDiffOn_Icc (hg_c1.mono hsub) hst
            _ ≤ ∫⁻ u in Ioo (γ y) a, ‖deriv (v ∘ line) u‖ₑ ∂volume := lintegral_mono_set hsub
            _ ≤ ∫⁻ u in Ioo (γ y) a, ‖fderiv ℝ v (line u)‖ₑ ∂volume :=
                setLIntegral_mono' measurableSet_Ioo fun _ hu ↦ hderiv_le hu
      calc ‖v (line t) - v (line s)‖ₑ ^ p
          ≤ (∫⁻ u in Ioo (γ y) a, ‖fderiv ℝ v (line u)‖ₑ ∂volume) ^ p :=
            ENNReal.rpow_le_rpow hseg hp0.le
        _ ≤ ((volume.restrict (Ioo (γ y) a)) univ) ^ (p - 1) *
              ∫⁻ u in Ioo (γ y) a, ‖fderiv ℝ v (line u)‖ₑ ^ p ∂volume :=
            TauCeti.rpow_lintegral_le_measure_univ_rpow_mul (μ := volume.restrict (Ioo (γ y) a)) hp
        _ ≤ ENNReal.ofReal ((2 * a) ^ (p - 1)) *
              ∫⁻ u in Ioo (γ y) a, ‖fderiv ℝ v (line u)‖ₑ ^ p ∂volume := by
            refine mul_le_mul_of_nonneg_right ?_ bot_le
            rw [Measure.restrict_apply_univ, ← ENNReal.ofReal_rpow_of_pos (by positivity)]
            exact ENNReal.rpow_le_rpow hvol_Iy (sub_nonneg.mpr hp)
    let Igrad : ℝ≥0∞ := ∫⁻ u in Ioo (γ y) a, ‖fderiv ℝ v (line u)‖ₑ ^ p ∂volume
    let Itop : ℝ≥0∞ := ∫⁻ s in Ioo (a / 2) a, ‖v (line s) - α‖ₑ ^ p ∂volume
    have hpt_t {t : ℝ} (ht : t ∈ Ioo (γ y) a) :
        ‖v (line t) - α‖ₑ ^ p ≤
          ENNReal.ofReal ((2 : ℝ) ^ p * (2 * a) ^ (p - 1)) * Igrad +
          ENNReal.ofReal ((2 : ℝ) ^ p * (2 / a)) * Itop := by
      have h_int_s : ENNReal.ofReal (a / 2) * ‖v (line t) - α‖ₑ ^ p ≤
          ENNReal.ofReal ((2 : ℝ) ^ p) *
            (ENNReal.ofReal (a / 2) * (ENNReal.ofReal ((2 * a) ^ (p - 1)) * Igrad) + Itop) := by
        have hvol_top : volume (Ioo (a / 2) a) = ENNReal.ofReal (a / 2) := by
          rw [Real.volume_Ioo]; congr 1; ring
        have hpt_s {s : ℝ} (hs : s ∈ Ioo (a / 2) a) :
            ‖v (line t) - α‖ₑ ^ p ≤
              ENNReal.ofReal ((2 : ℝ) ^ p) *
                (ENNReal.ofReal ((2 * a) ^ (p - 1)) * Igrad + ‖v (line s) - α‖ₑ ^ p) := by
          have htri : ‖v (line t) - α‖ₑ ≤ ‖v (line t) - v (line s)‖ₑ + ‖v (line s) - α‖ₑ := by
            have hid : v (line t) - α = (v (line t) - v (line s)) + (v (line s) - α) := by ring
            rw [hid]; exact eNorm_add_le _ _
          exact (ENNReal.rpow_le_rpow htri hp0.le).trans
            ((ennreal_add_rpow_le hp0.le).trans
              (mul_le_mul_of_nonneg_left (add_le_add (hdiff_rpow ht hs) le_rfl) bot_le))
        calc ENNReal.ofReal (a / 2) * ‖v (line t) - α‖ₑ ^ p
            = ∫⁻ _s in Ioo (a / 2) a, ‖v (line t) - α‖ₑ ^ p ∂volume := by
              rw [setLIntegral_const, hvol_top, mul_comm]
          _ ≤ ∫⁻ s in Ioo (a / 2) a, ENNReal.ofReal ((2 : ℝ) ^ p) *
                (ENNReal.ofReal ((2 * a) ^ (p - 1)) * Igrad + ‖v (line s) - α‖ₑ ^ p) ∂volume :=
              setLIntegral_mono' measurableSet_Ioo fun _ hs ↦ hpt_s hs
          _ = ENNReal.ofReal ((2 : ℝ) ^ p) *
                ∫⁻ s in Ioo (a / 2) a,
                  (ENNReal.ofReal ((2 * a) ^ (p - 1)) * Igrad + ‖v (line s) - α‖ₑ ^ p) ∂volume :=
              lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
          _ = ENNReal.ofReal ((2 : ℝ) ^ p) *
                (ENNReal.ofReal (a / 2) * (ENNReal.ofReal ((2 * a) ^ (p - 1)) * Igrad) + Itop) := by
              rw [lintegral_add_left measurable_const, setLIntegral_const, hvol_top,
                mul_comm _ (ENNReal.ofReal (a / 2))]
      have hmul := mul_le_mul_of_nonneg_left h_int_s (bot_le : 0 ≤ ENNReal.ofReal (2 / a))
      have hcancel : ENNReal.ofReal (2 / a) * ENNReal.ofReal (a / 2) = 1 := by
        rw [← ENNReal.ofReal_mul (by positivity)]
        have : (2 / a) * (a / 2) = 1 := by field_simp [ha.ne']
        rw [this, ENNReal.ofReal_one]
      have hlhs : ENNReal.ofReal (2 / a) * (ENNReal.ofReal (a / 2) * ‖v (line t) - α‖ₑ ^ p) =
          ‖v (line t) - α‖ₑ ^ p := by
        rw [← mul_assoc, hcancel, one_mul]
      rw [hlhs] at hmul
      refine hmul.trans_eq ?_
      rw [mul_add, mul_add]
      have hc1 : ENNReal.ofReal (2 / a) *
          (ENNReal.ofReal ((2 : ℝ) ^ p) *
            (ENNReal.ofReal (a / 2) * (ENNReal.ofReal ((2 * a) ^ (p - 1)) * Igrad))) =
          ENNReal.ofReal ((2 : ℝ) ^ p * (2 * a) ^ (p - 1)) * Igrad := by
        calc ENNReal.ofReal (2 / a) *
              (ENNReal.ofReal ((2 : ℝ) ^ p) *
                (ENNReal.ofReal (a / 2) * (ENNReal.ofReal ((2 * a) ^ (p - 1)) * Igrad)))
            = (ENNReal.ofReal (2 / a) * ENNReal.ofReal (a / 2)) *
                (ENNReal.ofReal ((2 : ℝ) ^ p) * ENNReal.ofReal ((2 * a) ^ (p - 1))) * Igrad := by
              ring
          _ = ENNReal.ofReal ((2 : ℝ) ^ p * (2 * a) ^ (p - 1)) * Igrad := by
              rw [hcancel, one_mul, ← ENNReal.ofReal_mul (by positivity)]
      have hc2 : ENNReal.ofReal (2 / a) * (ENNReal.ofReal ((2 : ℝ) ^ p) * Itop) =
          ENNReal.ofReal ((2 : ℝ) ^ p * (2 / a)) * Itop := by
        rw [← mul_assoc, mul_comm (ENNReal.ofReal (2 / a)),
          ← ENNReal.ofReal_mul (by positivity)]
      rw [hc1, hc2]
    calc ∫⁻ t in Ioo (γ y) a, ‖v (line t) - α‖ₑ ^ p ∂volume
        ≤ ∫⁻ _t in Ioo (γ y) a,
            (ENNReal.ofReal ((2 : ℝ) ^ p * (2 * a) ^ (p - 1)) * Igrad +
              ENNReal.ofReal ((2 : ℝ) ^ p * (2 / a)) * Itop) ∂volume :=
          setLIntegral_mono' measurableSet_Ioo fun _ ht ↦ hpt_t ht
      _ = (ENNReal.ofReal ((2 : ℝ) ^ p * (2 * a) ^ (p - 1)) * Igrad +
            ENNReal.ofReal ((2 : ℝ) ^ p * (2 / a)) * Itop) * volume (Ioo (γ y) a) :=
          setLIntegral_const _ _
      _ ≤ (ENNReal.ofReal ((2 : ℝ) ^ p * (2 * a) ^ (p - 1)) * Igrad +
            ENNReal.ofReal ((2 : ℝ) ^ p * (2 / a)) * Itop) * ENNReal.ofReal (2 * a) :=
          mul_le_mul_of_nonneg_left hvol_Iy bot_le
      _ = ENNReal.ofReal ((2 : ℝ) ^ p * (2 * a) ^ p) * Igrad +
            ENNReal.ofReal ((2 : ℝ) ^ p * 4) * Itop := by
          rw [add_mul]
          congr 1
          · calc ENNReal.ofReal ((2 : ℝ) ^ p * (2 * a) ^ (p - 1)) * Igrad * ENNReal.ofReal (2 * a)
                = (ENNReal.ofReal ((2 : ℝ) ^ p * (2 * a) ^ (p - 1)) * ENNReal.ofReal (2 * a)) *
                    Igrad := by ring
              _ = ENNReal.ofReal ((2 : ℝ) ^ p * (2 * a) ^ p) * Igrad := by
                  rw [← ENNReal.ofReal_mul (by positivity)]
                  congr 2
                  have h2a : 0 < 2 * a := by positivity
                  calc (2 : ℝ) ^ p * (2 * a) ^ (p - 1) * (2 * a)
                      = (2 : ℝ) ^ p * ((2 * a) ^ (p - 1) * (2 * a) ^ (1 : ℝ)) := by
                        rw [Real.rpow_one]; ring
                    _ = (2 : ℝ) ^ p * (2 * a) ^ p := by
                        rw [← Real.rpow_add h2a, sub_add_cancel]
          · calc ENNReal.ofReal ((2 : ℝ) ^ p * (2 / a)) * Itop * ENNReal.ofReal (2 * a)
                = (ENNReal.ofReal ((2 : ℝ) ^ p * (2 / a)) * ENNReal.ofReal (2 * a)) * Itop := by
                  ring
              _ = ENNReal.ofReal ((2 : ℝ) ^ p * 4) * Itop := by
                  rw [← ENNReal.ofReal_mul (by positivity)]
                  congr 2
                  field_simp [ha.ne']
                  ring
  have hfv_cont : ContinuousOn (fun z ↦ ‖v z - α‖ₑ ^ p) Ω :=
    ENNReal.continuous_rpow_const.comp_continuousOn
      ((hv.continuousOn.sub continuousOn_const).eNorm)
  have hfv_top_cont : ContinuousOn (fun z ↦ ‖v z - α‖ₑ ^ p) S_top := hfv_cont.mono hStop_sub
  have hdfv_cont : ContinuousOn (fun z ↦ ‖fderiv ℝ v z‖ₑ ^ p) Ω :=
    ENNReal.continuous_rpow_const.comp_continuousOn
      ((hv.continuousOn_fderiv_of_isOpen hΩ_open le_rfl).eNorm)
  have hmeas_grad : AEMeasurable
      (fun y : EuclideanSpace ℝ (Fin n) ↦
        ∫⁻ u in Ioo (γ y) a, ‖fderiv ℝ v (WithLp.toLp 2 (u, y))‖ₑ ^ p ∂volume)
      (volume.restrict (ball 0 b)) := by
    let P : Set (ℝ × EuclideanSpace ℝ (Fin n)) :=
      {w : ℝ × EuclideanSpace ℝ (Fin n) | w.2 ∈ ball 0 b ∧ γ w.2 < w.1 ∧ w.1 < a}
    have hP_open : IsOpen P :=
      (isOpen_ball.preimage continuous_snd).inter
        ((isOpen_lt (hγ_cont.comp continuous_snd) continuous_fst).inter
          (isOpen_lt continuous_fst continuous_const))
    let G : ℝ × EuclideanSpace ℝ (Fin n) → ℝ≥0∞ :=
      P.indicator (fun w ↦ ‖fderiv ℝ v (WithLp.toLp 2 w)‖ₑ ^ p)
    have hG_meas : AEMeasurable G (volume.prod volume) :=
      (aemeasurable_indicator_iff hP_open.measurableSet).mpr
        ((hdfv_cont.comp eLp.symm.continuous.continuousOn (fun _ hw ↦ hw)).aemeasurable
          hP_open.measurableSet)
    have hlin : AEMeasurable (fun y ↦ ∫⁻ u, G (u, y) ∂volume) (volume.restrict (ball 0 b)) :=
      (hG_meas.lintegral_prod_left').mono_measure Measure.restrict_le_self
    refine hlin.congr ((ae_restrict_iff' isOpen_ball.measurableSet).mpr
      (Eventually.of_forall fun y hy ↦ ?_))
    dsimp only
    rw [← lintegral_indicator measurableSet_Ioo]
    refine lintegral_congr fun u ↦ ?_
    by_cases hu : u ∈ Ioo (γ y) a
    · have hw : (u, y) ∈ P := ⟨hy, hu.1, hu.2⟩
      simp [G, Set.indicator_of_mem hw, Set.indicator_of_mem hu]
    · have hw : (u, y) ∉ P := fun h ↦ hu ⟨h.2.1, h.2.2⟩
      simp [G, Set.indicator_of_notMem hw, Set.indicator_of_notMem hu]
  calc ∫⁻ z in Ω, ‖v z - α‖ₑ ^ p ∂volume
      = ∫⁻ y in ball 0 b, ∫⁻ t in Ioo (γ y) a,
          ‖v (WithLp.toLp 2 (t, y)) - α‖ₑ ^ p ∂volume ∂volume :=
        setLIntegral_epigraph_eq hγ_cont _ hfv_cont
    _ ≤ ∫⁻ y in ball 0 b,
          (ENNReal.ofReal ((2 : ℝ) ^ p * (2 * a) ^ p) *
              ∫⁻ u in Ioo (γ y) a, ‖fderiv ℝ v (WithLp.toLp 2 (u, y))‖ₑ ^ p ∂volume +
            ENNReal.ofReal ((2 : ℝ) ^ p * 4) *
              ∫⁻ s in Ioo (a / 2) a, ‖v (WithLp.toLp 2 (s, y)) - α‖ₑ ^ p ∂volume) ∂volume :=
        setLIntegral_mono' isOpen_ball.measurableSet fun _ hy ↦ hslice_est hy
    _ = ENNReal.ofReal ((2 : ℝ) ^ p * (2 * a) ^ p) *
          (∫⁻ y in ball 0 b,
            ∫⁻ u in Ioo (γ y) a, ‖fderiv ℝ v (WithLp.toLp 2 (u, y))‖ₑ ^ p ∂volume ∂volume) +
        ENNReal.ofReal ((2 : ℝ) ^ p * 4) *
          (∫⁻ y in ball 0 b,
            ∫⁻ s in Ioo (a / 2) a, ‖v (WithLp.toLp 2 (s, y)) - α‖ₑ ^ p ∂volume ∂volume) := by
        rw [lintegral_add_left' (hmeas_grad.const_mul _),
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    _ = ENNReal.ofReal ((2 : ℝ) ^ p * (2 * a) ^ p) *
          (∫⁻ z in Ω, ‖fderiv ℝ v z‖ₑ ^ p ∂volume) +
        ENNReal.ofReal ((2 : ℝ) ^ p * 4) * (∫⁻ z in S_top, ‖v z - α‖ₑ ^ p ∂volume) := by
        rw [setLIntegral_epigraph_eq hγ_cont _ hdfv_cont,
          setLIntegral_splitCylinder_eq (a / 2) a b 0 _ hfv_top_cont]
    _ ≤ ENNReal.ofReal ((2 : ℝ) ^ p * (2 * a) ^ p) *
          (∫⁻ z in Ω, ‖fderiv ℝ v z‖ₑ ^ p ∂volume) +
        ENNReal.ofReal ((2 : ℝ) ^ p * 4) *
          (ENNReal.ofReal c_top * ∫⁻ z in Ω, ‖fderiv ℝ v z‖ₑ ^ p ∂volume) :=
        add_le_add le_rfl (mul_le_mul_of_nonneg_left htop_est bot_le)
    _ = ENNReal.ofReal C * ∫⁻ z in Ω, ‖fderiv ℝ v z‖ₑ ^ p ∂volume := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity), ← add_mul,
          ← ENNReal.ofReal_add (by positivity) (by positivity)]

/-! ### 3. Local Frontier Neighborhoods and Connected Finite-Cover Gluing -/

/-- Around every frontier point `x ∈ frontier G` of a pre-compact Lipschitz domain `G ⊆ M`, there
exists an open neighborhood `W` of `x` such that `W ∩ G` satisfies the mean-value Poincaré
inequality. -/
private lemma exists_poincare_mean_le_nhds_of_mem_frontier [T2Space M] [LindelofSpace M]
    {p : ℝ} (hp : 1 ≤ p) {G : Set M} (hG : IsPrecompactLipschitzDomain (n := n) G)
    {x : M} (hx : x ∈ frontier G) :
    ∃ W : Set M, IsOpen W ∧ x ∈ W ∧
      ∃ C > 0, ∀ (u : M → ℝ) (gu : (y : M) → TangentSpace (𝓡∂ (n + 1)) y),
        HasWeakMGradientOn p (W ∩ G) u gu →
          let α := (1 / (TauCeti.riemannianVolume (𝓡∂ (n + 1)) M).real (W ∩ G)) *
            ∫ y in W ∩ G, u y ∂(TauCeti.riemannianVolume (𝓡∂ (n + 1)) M)
          ∫ y in W ∩ G, |u y - α| ^ p ∂(TauCeti.riemannianVolume (𝓡∂ (n + 1)) M) ≤
            C * ∫ y in W ∩ G, ‖gu y‖ ^ p ∂(TauCeti.riemannianVolume (𝓡∂ (n + 1)) M) := by
  set dV := TauCeti.riemannianVolume (𝓡∂ (n + 1)) M
  set Φ := extChartAt (𝓡∂ (n + 1)) x
  set U_x : Set (ModelE n) := Φ '' (G ∩ (𝓡∂ (n + 1)).interior M ∩ Φ.source)
  obtain ⟨r, hr, V_x, hV_x, _, _⟩ :=
    exists_isChartHalfBall_subset (n := n) x isOpen_univ (mem_univ x)
  rcases isChartHalfBall_iff.mp hV_x with ⟨_, _, _, hball_sub, _⟩
  obtain ⟨L, hL⟩ := (isPrecompactLipschitzDomain_iff.mp hG).2.2.2.2 x hx
  obtain ⟨e, γ, a₀, b₀, hex, hchart₀⟩ := (Set.isLipschitzDomainAtWith_iff U_x L (Φ x)).mp hL
  rcases (Set.isLipschitzChartWith_iff U_x L e γ a₀ b₀).mp hchart₀ with ⟨ha₀, hb₀, _, _, _⟩
  let a : ℝ := min a₀ (r / 2)
  let b₁ : ℝ := min b₀ (r / 2)
  have ha : 0 < a := lt_min ha₀ (half_pos hr)
  have hb₁ : 0 < b₁ := lt_min hb₀ (half_pos hr)
  have hchart₁ : U_x.IsLipschitzChartWith L e γ a b₁ :=
    hchart₀.mono_radii ha hb₁ (min_le_left _ _) (min_le_left _ _)
  obtain ⟨b, hb_le₁, hchart, h2Lb⟩ := hchart₁.exists_mono_radii_two_mul_lt
  rcases (Set.isLipschitzChartWith_iff U_x L e γ a b).mp hchart with ⟨_, hb, hγ0, hγLip, hsymm_iff⟩
  have hcyl_sub_ball : e.symm '' normalCylinder a b ⊆ ball (Φ x) r := by
    rintro _ ⟨z, hz, rfl⟩
    rw [mem_ball, ← e.dist_map, e.apply_symm_apply, hex, dist_zero_right]
    rw [mem_normalCylinder] at hz
    have hfst : |z.fst| < a := abs_lt.mpr ⟨hz.1, hz.2.1⟩
    have ha_le : a ≤ r / 2 := min_le_right _ _
    have hb_le : b ≤ r / 2 := hb_le₁.trans (min_le_right _ _)
    have hsq : ‖z‖ ^ 2 < r ^ 2 := by
      rw [WithLp.prod_norm_sq_eq_of_L2]
      have h1 : ‖z.fst‖ ^ 2 < (r / 2) ^ 2 := by
        rw [Real.norm_eq_abs]
        exact sq_lt_sq.mpr (by rw [abs_abs, abs_of_pos (half_pos hr)]; exact hfst.trans_le ha_le)
      have h2 : ‖z.snd‖ ^ 2 < (r / 2) ^ 2 :=
        sq_lt_sq.mpr (by rw [abs_of_nonneg (norm_nonneg _), abs_of_pos (half_pos hr)]
                         exact hz.2.2.trans_le hb_le)
      nlinarith
    nlinarith [norm_nonneg z]
  have hγ_bound : ∀ y ∈ ball (0 : EuclideanSpace ℝ (Fin n)) b, -a / 2 < γ y ∧ γ y < a / 2 := by
    intro y hy
    have hdist : |γ y| ≤ (L : ℝ) * ‖y‖ := by
      simpa [hγ0, Real.dist_eq, dist_zero_right] using hγLip.dist_le_mul y 0
    have hlt : (L : ℝ) * ‖y‖ < a / 2 := by
      have hy_lt : ‖y‖ < b := by simpa [mem_ball, dist_zero_right] using hy
      have hle : (L : ℝ) * ‖y‖ ≤ (L : ℝ) * b :=
        mul_le_mul_of_nonneg_left hy_lt.le (NNReal.coe_nonneg L)
      linarith
    have habs := abs_lt.mp (hdist.trans_lt hlt)
    exact ⟨by linarith [habs.1], habs.2⟩
  let Ω : Set (SplitF n) := {z : SplitF n | z.snd ∈ ball 0 b ∧ γ z.snd < z.fst ∧ z.fst < a}
  have hΩ_sub_cyl : Ω ⊆ normalCylinder a b := fun z ⟨hy, hgt, hlt⟩ ↦ by
    rw [mem_normalCylinder]
    have hlb := (hγ_bound z.snd hy).1
    exact ⟨by linarith, hlt, by simpa [mem_ball, dist_zero_right] using hy⟩
  have hΩ_open : IsOpen Ω := by
    let eLp := WithLp.prodContinuousLinearEquiv 2 ℝ ℝ (EuclideanSpace ℝ (Fin n))
    exact (isOpen_ball.preimage (continuous_snd.comp eLp.continuous)).inter
      ((isOpen_lt (hγLip.continuous.comp (continuous_snd.comp eLp.continuous))
          (continuous_fst.comp eLp.continuous)).inter
        (isOpen_lt (continuous_fst.comp eLp.continuous) continuous_const))
  have hΩ_sub_Ux : e.symm '' Ω ⊆ U_x := by
    rintro _ ⟨z, hz, rfl⟩
    exact (hsymm_iff z (hΩ_sub_cyl hz)).mpr hz.2.1
  have hΩ_sub_2r : e.symm '' Ω ⊆ ball (Φ x) (2 * r) ∩ range (𝓡∂ (n + 1)) := by
    rintro y hy
    refine ⟨ball_subset_ball (by linarith) (hcyl_sub_ball (image_mono hΩ_sub_cyl hy)), ?_⟩
    rcases hΩ_sub_Ux hy with ⟨q, ⟨⟨_, _⟩, hqsrc⟩, rfl⟩
    exact extChartAt_target_subset_range x (Φ.map_source hqsrc)
  have hΩ_sub_target : e.symm '' Ω ⊆ Φ.target := hΩ_sub_2r.trans hball_sub
  let W : Set M := Φ.source ∩ (e ∘ Φ) ⁻¹' normalCylinder a b
  have hW_open : IsOpen W := by
    have hpre : (e ∘ Φ) ⁻¹' normalCylinder a b = Φ ⁻¹' (e.symm '' normalCylinder a b) := by
      ext q; simp only [mem_preimage, Function.comp_apply, mem_image]
      exact ⟨fun hq ↦ ⟨e (Φ q), hq, e.symm_apply_apply _⟩,
        fun ⟨z, hz, hzq⟩ ↦ by rw [← hzq]; simpa using hz⟩
    rw [show W = Φ.source ∩ (e ∘ Φ) ⁻¹' normalCylinder a b from rfl, hpre]
    exact isOpen_extChartAt_preimage' x
      (e.symm.toHomeomorph.isOpenMap _ (isOpen_normalCylinder a b))
  have hxW : x ∈ W := by
    refine ⟨mem_extChartAt_source x, ?_⟩
    change e (Φ x) ∈ normalCylinder a b
    rw [hex]; exact zero_mem_normalCylinder ha hb
  let A : Set M := W ∩ G
  have hA_open : IsOpen A := hW_open.inter hG.isOpen
  have hA_ne : A.Nonempty := mem_closure_iff.mp hx.1 W hW_open hxW
  have hA_comp : IsCompact (closure A) :=
    hG.isCompact_closure.of_isClosed_subset isClosed_closure (closure_mono inter_subset_right)
  have hA_pos : dV A ≠ 0 := Measure.IsOpenPosMeasure.open_pos A hA_open hA_ne
  have hA_fin : dV A < ⊤ := (measure_mono subset_closure).trans_lt hA_comp.measure_lt_top
  let A₀ : Set M := Φ.source ∩ (e ∘ Φ) ⁻¹' Ω
  have hA₀_eq : A₀ = A ∩ (𝓡∂ (n + 1)).interior M := by
    ext q
    simp only [A₀, A, W, mem_inter_iff, mem_preimage, Function.comp_apply]
    constructor
    · rintro ⟨hqsrc, hqΩ⟩
      have hqUx : Φ q ∈ U_x := hΩ_sub_Ux ⟨e (Φ q), hqΩ, e.symm_apply_apply _⟩
      rcases hqUx with ⟨q', ⟨⟨hq'G, hq'int⟩, hq'src⟩, hqq'⟩
      have heq : q' = q := Φ.injOn hq'src hqsrc hqq'
      subst heq
      exact ⟨⟨⟨hq'src, hΩ_sub_cyl hqΩ⟩, hq'G⟩, hq'int⟩
    · rintro ⟨⟨⟨hqsrc, hqcyl⟩, hqG⟩, hqint⟩
      refine ⟨hqsrc, ?_⟩
      have hqUx : Φ q ∈ U_x := ⟨q, ⟨⟨hqG, hqint⟩, hqsrc⟩, rfl⟩
      have hgt : γ (e (Φ q)).snd < (e (Φ q)).fst :=
        (hsymm_iff (e (Φ q)) hqcyl).mp (by simpa only [e.symm_apply_apply] using hqUx)
      rw [mem_normalCylinder] at hqcyl
      exact ⟨by simpa [mem_ball, dist_zero_right] using hqcyl.2.2, hgt, hqcyl.2.1⟩
  have hA₀_open : IsOpen A₀ := by
    have hpre : (e ∘ Φ) ⁻¹' Ω = Φ ⁻¹' (e.symm '' Ω) := by
      ext q; simp only [mem_preimage, Function.comp_apply, mem_image]
      exact ⟨fun hq ↦ ⟨e (Φ q), hq, e.symm_apply_apply _⟩,
        fun ⟨z, hz, hzq⟩ ↦ by rw [← hzq]; simpa using hz⟩
    rw [show A₀ = Φ.source ∩ (e ∘ Φ) ⁻¹' Ω from rfl, hpre]
    exact isOpen_extChartAt_preimage' x (e.symm.toHomeomorph.isOpenMap _ hΩ_open)
  have hA₀_sub_A : A₀ ⊆ A := hA₀_eq ▸ inter_subset_left
  have hdiff_null : dV (A \ A₀) = 0 := by
    have hS_ne : TauCeti.euclideanHalfSpaceBoundary n ≠ ⊤ := fun htop ↦ by
      have h0 := TauCeti.mem_euclideanHalfSpaceBoundary.mp
        (htop.symm ▸ Submodule.mem_top :
          EuclideanSpace.single (0 : Fin (n + 1)) (1 : ℝ) ∈ TauCeti.euclideanHalfSpaceBoundary n)
      simp at h0
    refine riemannianVolume_eq_zero_of_image_subset_submodule (I := 𝓡∂ (n + 1)) x
      (sdiff_subset.trans (inter_subset_left.trans inter_subset_left))
      (hA_open.measurableSet.diff hA₀_open.measurableSet) hS_ne ?_
    rintro _ ⟨q, ⟨hqA, hqn0⟩, rfl⟩
    have hqsrc : q ∈ Φ.source := hqA.1.1
    have hq_not_int : q ∉ (𝓡∂ (n + 1)).interior M := fun hqint ↦
      hqn0 (hA₀_eq.symm ▸ ⟨hqA, hqint⟩)
    have hq_src_chart : q ∈ (chartAt (EuclideanHalfSpace (n + 1)) x).source := by
      rwa [← extChartAt_source (I := 𝓡∂ (n + 1))]
    have hq_not_int_t : Φ q ∉ interior Φ.target := by
      intro hint
      exact hq_not_int
        ((ModelWithCorners.isInteriorPoint_iff_of_mem_atlas (I := 𝓡∂ (n + 1))
          (n := (1 : WithTop ℕ∞)) one_ne_zero (chart_mem_atlas _ x) hq_src_chart).mpr hint)
    have hq_mem_t : Φ q ∈ Φ.target := Φ.map_source hqsrc
    have hq_nonneg : 0 ≤ (Φ q) 0 := by
      have h := extChartAt_target_subset_range x hq_mem_t
      rw [range_modelWithCornersEuclideanHalfSpace] at h
      exact h
    have hq_not_pos : ¬ 0 < (Φ q) 0 := by
      intro hpos
      have hint_range : Φ q ∈ interior (range (𝓡∂ (n + 1))) := by
        rw [interior_range_modelWithCornersEuclideanHalfSpace]
        exact hpos
      have hrange_nhds : range (𝓡∂ (n + 1)) ∈ 𝓝 (Φ q) := mem_interior_iff_mem_nhds.mp hint_range
      have ht_nhdsWithin : Φ.target ∈ 𝓝[range (𝓡∂ (n + 1))] (Φ q) :=
        extChartAt_target_mem_nhdsWithin' (I := 𝓡∂ (n + 1)) hqsrc
      rw [nhdsWithin_eq_nhds.mpr hrange_nhds] at ht_nhdsWithin
      exact hq_not_int_t (mem_interior_iff_mem_nhds.mpr ht_nhdsWithin)
    rw [SetLike.mem_coe, TauCeti.mem_euclideanHalfSpaceBoundary]
    exact le_antisymm (not_lt.mp hq_not_pos) hq_nonneg
  have hdV_res_eq : dV.restrict A = dV.restrict A₀ := by
    refine le_antisymm ?_ (Measure.restrict_mono hA₀_sub_A le_rfl)
    have hcov : A ⊆ A₀ ∪ (A \ A₀) := fun q hq ↦ (em (q ∈ A₀)).imp_right (⟨hq, ·⟩)
    calc dV.restrict A ≤ dV.restrict (A₀ ∪ (A \ A₀)) := Measure.restrict_mono hcov le_rfl
      _ ≤ dV.restrict A₀ + dV.restrict (A \ A₀) := Measure.restrict_union_le _ _
      _ = dV.restrict A₀ := by rw [Measure.restrict_eq_zero.mpr hdiff_null, add_zero]
  obtain ⟨K_pull, hK_pull, hpull⟩ :=
    exists_chartHalfBall_pullback_factor_affine hp hV_x e hΩ_open hΩ_sub_2r
  obtain ⟨C_epi, hC_epi, hepi⟩ :=
    exists_poincare_epigraph_cylinder (n := n) hp ha hb hγLip.continuous hγ_bound
  let C_chart : ℝ := K_pull * C_epi
  have hC_chart_pos : 0 < C_chart := mul_pos hK_pull hC_epi
  let C : ℝ := (2 : ℝ) ^ (p + 1) * (2 : ℝ) ^ p * C_chart * (2 : ℝ) ^ p
  have hC_pos : 0 < C := by positivity
  refine ⟨W, hW_open, hxW, C, hC_pos, fun u gu hu ↦ ?_⟩
  intro α
  rcases hasWeakMGradientOn_iff.mp hu with ⟨hu_lp, _, uSeq, huSeq, hint_u, hint_g, hconv_u, hconv_g⟩
  let S_top : Set (SplitF n) := {z : SplitF n | z.fst ∈ Ioo (a / 2) a ∧ z.snd ∈ ball 0 b}
  have hbound_k (k : ℕ) : ∫ y in A, |u y - α| ^ p ∂dV ≤
      (2 : ℝ) ^ (p + 1) * ((2 : ℝ) ^ p * ((∫ y in A, |uSeq k y - u y| ^ p ∂dV) +
        C_chart * ((2 : ℝ) ^ p *
          ((∫ y in A, ‖mgradient (𝓡∂ (n + 1)) (uSeq k) y - gu y‖ ^ p ∂dV) +
            ∫ y in A, ‖gu y‖ ^ p ∂dV)))) := by
    let vSeq : SplitF n → ℝ := fun z ↦ uSeq k (Φ.symm (e.symm z))
    have he_symm_c1 : ContDiff ℝ 1 (e.symm : SplitF n → ModelE n) := by
      have heq : (e.symm : SplitF n → ModelE n) =
          fun z ↦ e.symm.linearIsometryEquiv z + e.symm 0 := by
        funext z
        have h := e.symm.map_vadd (0 : SplitF n) z
        simpa [vadd_eq_add] using h
      rw [heq]
      exact e.symm.linearIsometryEquiv.toContinuousLinearMap.contDiff.add contDiff_const
    have hvSeq_c1 : ContDiffOn ℝ 1 vSeq Ω :=
      ((((huSeq k).of_le (by decide)).comp_contMDiffOn
        (contMDiffOn_extChartAt_symm x)).contDiffOn.mono hΩ_sub_target).comp
        he_symm_c1.contDiffOn (fun z hz ↦ mem_image_of_mem _ hz)
    let a_k : ℝ := ⨍ z in S_top, vSeq z ∂volume
    have hPW_lint : ∫⁻ y in A, ‖uSeq k y - a_k‖ₑ ^ p ∂dV ≤
        ENNReal.ofReal C_chart * ∫⁻ y in A, ‖mgradient (𝓡∂ (n + 1)) (uSeq k) y‖ₑ ^ p ∂dV := by
      rw [hdV_res_eq]
      exact hpull C_epi hC_epi (uSeq k) a_k (hepi vSeq hvSeq_c1)
    exact (setIntegral_abs_sub_mean_rpow_le_mul_sub_const hp hA_pos hA_fin hu_lp a_k).trans
      (mul_le_mul_of_nonneg_left
        (setIntegral_abs_sub_rpow_le_of_smooth_approx hp hA_comp subset_rfl
          hC_chart_pos.le hu (huSeq k) a_k (hint_u k) (hint_g k) hPW_lint) (by positivity))
  have hlim : Tendsto
      (fun k ↦ (2 : ℝ) ^ (p + 1) * ((2 : ℝ) ^ p * ((∫ y in A, |uSeq k y - u y| ^ p ∂dV) +
        C_chart * ((2 : ℝ) ^ p *
          ((∫ y in A, ‖mgradient (𝓡∂ (n + 1)) (uSeq k) y - gu y‖ ^ p ∂dV) +
            ∫ y in A, ‖gu y‖ ^ p ∂dV)))))
      atTop (𝓝 (C * ∫ y in A, ‖gu y‖ ^ p ∂dV)) := by
    have h1 := ((hconv_g.add (tendsto_const_nhds (x := ∫ y in A, ‖gu y‖ ^ p ∂dV))).const_mul
      ((2 : ℝ) ^ p)).const_mul C_chart
    have h2 := ((hconv_u.add h1).const_mul ((2 : ℝ) ^ p)).const_mul ((2 : ℝ) ^ (p + 1))
    have hgoal : (2 : ℝ) ^ (p + 1) * ((2 : ℝ) ^ p *
        (0 + C_chart * ((2 : ℝ) ^ p * (0 + ∫ y in A, ‖gu y‖ ^ p ∂dV)))) =
        C * ∫ y in A, ‖gu y‖ ^ p ∂dV := by dsimp only [C]; ring
    rwa [hgoal] at h2
  exact ge_of_tendsto' hlim hbound_k

/-- Connected finite-cover gluing: if a preconnected set `G` is covered by a nonempty finite family
of open, nonempty, pre-compact subsets `A i` each satisfying a mean-value Poincaré inequality, then
`G` itself satisfies a mean-value Poincaré inequality. -/
private lemma exists_poincare_mean_le_of_isPreconnected_finset_cover [T2Space M] [LindelofSpace M]
    {p : ℝ} (hp : 1 ≤ p) {G : Set M} (hG_conn : IsPreconnected G)
    {t : Finset M} (ht_ne : t.Nonempty) (A : M → Set M)
    (hA_open : ∀ x ∈ t, IsOpen (A x))
    (hA_ne : ∀ x ∈ t, (A x).Nonempty)
    (hA_comp : ∀ x ∈ t, IsCompact (closure (A x)))
    (hA_poinc : ∀ x ∈ t, ∃ C > 0, ∀ (φ : M → ℝ) (gφ : (y : M) → TangentSpace (𝓡∂ (n + 1)) y),
      HasWeakMGradientOn p (A x) φ gφ →
        let α := (1 / (TauCeti.riemannianVolume (𝓡∂ (n + 1)) M).real (A x)) *
          ∫ y in A x, φ y ∂(TauCeti.riemannianVolume (𝓡∂ (n + 1)) M)
        ∫ y in A x, |φ y - α| ^ p ∂(TauCeti.riemannianVolume (𝓡∂ (n + 1)) M) ≤
          C * ∫ y in A x, ‖gφ y‖ ^ p ∂(TauCeti.riemannianVolume (𝓡∂ (n + 1)) M))
    (hcov : (⋃ x ∈ t, A x) = G) :
    ∃ C > 0, ∀ (φ : M → ℝ) (gφ : (y : M) → TangentSpace (𝓡∂ (n + 1)) y),
      HasWeakMGradientOn p G φ gφ →
        let α := (1 / (TauCeti.riemannianVolume (𝓡∂ (n + 1)) M).real G) *
          ∫ y in G, φ y ∂(TauCeti.riemannianVolume (𝓡∂ (n + 1)) M)
        ∫ y in G, |φ y - α| ^ p ∂(TauCeti.riemannianVolume (𝓡∂ (n + 1)) M) ≤
          C * ∫ y in G, ‖gφ y‖ ^ p ∂(TauCeti.riemannianVolume (𝓡∂ (n + 1)) M) := by
  classical
  have hstep : ∀ (k : ℕ) (s : Finset M), s ⊆ t → s.Nonempty → (t \ s).card = k →
      (∃ C > 0, ∀ (φ : M → ℝ) (gφ : (y : M) → TangentSpace (𝓡∂ (n + 1)) y),
        HasWeakMGradientOn p (⋃ x ∈ s, A x) φ gφ →
          let α := (1 / (TauCeti.riemannianVolume (𝓡∂ (n + 1)) M).real (⋃ x ∈ s, A x)) *
            ∫ y in ⋃ x ∈ s, A x, φ y ∂(TauCeti.riemannianVolume (𝓡∂ (n + 1)) M)
          ∫ y in ⋃ x ∈ s, A x, |φ y - α| ^ p ∂(TauCeti.riemannianVolume (𝓡∂ (n + 1)) M) ≤
            C * ∫ y in ⋃ x ∈ s, A x, ‖gφ y‖ ^ p ∂(TauCeti.riemannianVolume (𝓡∂ (n + 1)) M)) →
      ∃ C > 0, ∀ (φ : M → ℝ) (gφ : (y : M) → TangentSpace (𝓡∂ (n + 1)) y),
        HasWeakMGradientOn p G φ gφ →
          let α := (1 / (TauCeti.riemannianVolume (𝓡∂ (n + 1)) M).real G) *
            ∫ y in G, φ y ∂(TauCeti.riemannianVolume (𝓡∂ (n + 1)) M)
          ∫ y in G, |φ y - α| ^ p ∂(TauCeti.riemannianVolume (𝓡∂ (n + 1)) M) ≤
            C * ∫ y in G, ‖gφ y‖ ^ p ∂(TauCeti.riemannianVolume (𝓡∂ (n + 1)) M) := by
    intro k
    induction k with
    | zero =>
      intro s hs_sub _ hcard hpoinc_s
      have hs_eq : s = t := by
        have hdiff : t \ s = ∅ := Finset.card_eq_zero.mp hcard
        exact Finset.Subset.antisymm hs_sub (Finset.sdiff_eq_empty_iff_subset.mp hdiff)
      rwa [hs_eq, hcov] at hpoinc_s
    | succ k ih =>
      intro s hs_sub hs_ne hcard hpoinc_s
      have hdiff_ne : (t \ s).Nonempty := Finset.card_pos.mp (by omega)
      let U₁ : Set M := ⋃ x ∈ s, A x
      let U₂ : Set M := ⋃ x ∈ t \ s, A x
      have hU₁_open : IsOpen U₁ := isOpen_biUnion fun x hx ↦ hA_open x (hs_sub hx)
      have hU₂_open : IsOpen U₂ := isOpen_biUnion fun x hx ↦ hA_open x (Finset.sdiff_subset hx)
      have hG_sub : G ⊆ U₁ ∪ U₂ := by
        rw [← hcov]
        intro q hq
        rcases mem_iUnion₂.mp hq with ⟨x, hxt, hqx⟩
        by_cases hxs : x ∈ s
        · exact Or.inl (mem_iUnion₂.mpr ⟨x, hxs, hqx⟩)
        · exact Or.inr (mem_iUnion₂.mpr ⟨x, Finset.mem_sdiff.mpr ⟨hxt, hxs⟩, hqx⟩)
      have hGU₁_ne : (G ∩ U₁).Nonempty := by
        rcases hs_ne with ⟨x₀, hx₀⟩
        rcases hA_ne x₀ (hs_sub hx₀) with ⟨q, hq⟩
        exact ⟨q, hcov ▸ mem_iUnion₂.mpr ⟨x₀, hs_sub hx₀, hq⟩, mem_iUnion₂.mpr ⟨x₀, hx₀, hq⟩⟩
      have hGU₂_ne : (G ∩ U₂).Nonempty := by
        rcases hdiff_ne with ⟨y₀, hy₀⟩
        rcases hA_ne y₀ (Finset.sdiff_subset hy₀) with ⟨q, hq⟩
        exact ⟨q, hcov ▸ mem_iUnion₂.mpr ⟨y₀, Finset.sdiff_subset hy₀, hq⟩,
          mem_iUnion₂.mpr ⟨y₀, hy₀, hq⟩⟩
      obtain ⟨q, _, hq₁, hq₂⟩ := hG_conn U₁ U₂ hU₁_open hU₂_open hG_sub hGU₁_ne hGU₂_ne
      rcases mem_iUnion₂.mp hq₂ with ⟨y, hy_diff, hqy⟩
      have hyt : y ∈ t := (Finset.mem_sdiff.mp hy_diff).1
      have hys : y ∉ s := (Finset.mem_sdiff.mp hy_diff).2
      have hU₁_comp : IsCompact (closure U₁) := by
        have hfin_comp : ∀ u : Finset M, u ⊆ t → IsCompact (closure (⋃ x ∈ u, A x)) := by
          intro u
          induction u using Finset.induction_on with
          | empty =>
            intro _; simp
          | @insert z u _ ihu =>
            intro hu_sub
            have heq : (⋃ x ∈ insert z u, A x) = A z ∪ ⋃ x ∈ u, A x := by
              ext w; simp only [mem_union, mem_iUnion, Finset.mem_insert]
              constructor
              · rintro ⟨x, rfl | hxu, hwx⟩
                · exact Or.inl hwx
                · exact Or.inr ⟨x, hxu, hwx⟩
              · rintro (hwz | ⟨x, hxu, hwx⟩)
                · exact ⟨z, Or.inl rfl, hwz⟩
                · exact ⟨x, Or.inr hxu, hwx⟩
            rw [heq, closure_union]
            exact (hA_comp z (hu_sub (Finset.mem_insert_self z u))).union
              (ihu (fun x hx ↦ hu_sub (Finset.mem_insert_of_mem hx)))
        exact hfin_comp s hs_sub
      have hinter : (U₁ ∩ A y).Nonempty := ⟨q, hq₁, hqy⟩
      have hpoinc_ins := exists_poincare_mean_le_union_of_nonempty_inter hp
        hU₁_open (hA_open y hyt) hU₁_comp (hA_comp y hyt) hinter hpoinc_s (hA_poinc y hyt)
      have hunion_eq : (⋃ x ∈ insert y s, A x) = U₁ ∪ A y := by
        ext z; simp only [U₁, mem_union, mem_iUnion, Finset.mem_insert]
        constructor
        · rintro ⟨x, rfl | hxs, hzx⟩
          · exact Or.inr hzx
          · exact Or.inl ⟨x, hxs, hzx⟩
        · rintro (⟨x, hxs, hzx⟩ | hzy)
          · exact ⟨x, Or.inr hxs, hzx⟩
          · exact ⟨y, Or.inl rfl, hzy⟩
      have hs'_sub : insert y s ⊆ t := Finset.insert_subset hyt hs_sub
      have hs'_card : (t \ insert y s).card = k := by
        have h1 : t \ insert y s = (t \ s).erase y := by
          ext z; simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase]
          tauto
        rw [h1, Finset.card_erase_of_mem hy_diff, hcard]; rfl
      exact ih (insert y s) hs'_sub (Finset.insert_nonempty y s) hs'_card
        (hunion_eq.symm ▸ hpoinc_ins)
  rcases ht_ne with ⟨x₀, hx₀⟩
  have hsing_eq : (⋃ x ∈ ({x₀} : Finset M), A x) = A x₀ := by simp
  exact hstep (t \ {x₀}).card {x₀} (Finset.singleton_subset_iff.mpr hx₀)
    (Finset.singleton_nonempty x₀) rfl (hsing_eq.symm ▸ hA_poinc x₀ hx₀)

/-! ### 4. Lemmas 2.2, 2.1, and Boundary Poincaré–Friedrichs Inequality -/

/-- **Lemma 2.2** (`\label{l2.2}`, `main.tex:395–424`): Mean-value Poincaré inequality on a
pre-compact Lipschitz domain `G ⊆ M`. -/
theorem exists_poincare_mean_le [T2Space M] [LindelofSpace M] {p : ℝ} (hp : 1 ≤ p)
    {G : Set M} (hG : IsPrecompactLipschitzDomain (n := n) G) :
    ∃ C > 0, ∀ (φ : M → ℝ) (gφ : (x : M) → TangentSpace (𝓡∂ (n + 1)) x),
      HasWeakMGradientOn p G φ gφ →
        let α := (1 / (TauCeti.riemannianVolume (𝓡∂ (n + 1)) M).real G) *
          ∫ x in G, φ x ∂(TauCeti.riemannianVolume (𝓡∂ (n + 1)) M)
        ∫ x in G, |φ x - α| ^ p ∂(TauCeti.riemannianVolume (𝓡∂ (n + 1)) M) ≤
          C * ∫ x in G, ‖gφ x‖ ^ p ∂(TauCeti.riemannianVolume (𝓡∂ (n + 1)) M) := by
  classical
  have hloc (x : M) : ∃ W : Set M, IsOpen W ∧ (x ∈ closure G → x ∈ W) ∧
      (x ∈ closure G → ∃ C > 0, ∀ (φ : M → ℝ) (gφ : (y : M) → TangentSpace (𝓡∂ (n + 1)) y),
        HasWeakMGradientOn p (W ∩ G) φ gφ →
          let α := (1 / (TauCeti.riemannianVolume (𝓡∂ (n + 1)) M).real (W ∩ G)) *
            ∫ y in W ∩ G, φ y ∂(TauCeti.riemannianVolume (𝓡∂ (n + 1)) M)
          ∫ y in W ∩ G, |φ y - α| ^ p ∂(TauCeti.riemannianVolume (𝓡∂ (n + 1)) M) ≤
            C * ∫ y in W ∩ G, ‖gφ y‖ ^ p ∂(TauCeti.riemannianVolume (𝓡∂ (n + 1)) M)) := by
    by_cases hxcl : x ∈ closure G
    · by_cases hxG : x ∈ G
      · obtain ⟨r, _, V, hV, hxV, hVcl⟩ :=
          exists_isChartHalfBall_subset (n := n) x hG.isOpen hxG
        have hVeq : V ∩ G = V := inter_eq_left.mpr (subset_closure.trans hVcl)
        refine ⟨V, hV.isOpen, fun _ ↦ hxV, fun _ ↦ ?_⟩
        rw [hVeq]
        exact exists_poincare_mean_le_of_isChartHalfBall hp hV
      · have hxfr : x ∈ frontier G := ⟨hxcl, by rwa [hG.isOpen.interior_eq]⟩
        obtain ⟨W, hW_open, hxW, hpoinc⟩ :=
          exists_poincare_mean_le_nhds_of_mem_frontier hp hG hxfr
        exact ⟨W, hW_open, fun _ ↦ hxW, fun _ ↦ hpoinc⟩
    · exact ⟨∅, isOpen_empty, fun h ↦ (hxcl h).elim, fun h ↦ (hxcl h).elim⟩
  choose W hW_open hW_mem hW_poinc using hloc
  obtain ⟨t, ht_sub, ht_fin, ht_cov⟩ := hG.isCompact_closure.elim_finite_subcover_image
    (fun x _ ↦ hW_open x) fun x hx ↦ mem_iUnion₂.mpr ⟨x, hx, hW_mem x hx⟩
  let tFin : Finset M := ht_fin.toFinset
  have htFin_sub : ∀ x ∈ tFin, x ∈ closure G := fun x hx ↦ ht_sub (ht_fin.mem_toFinset.mp hx)
  have hcov : (⋃ x ∈ tFin, W x ∩ G) = G := by
    ext y
    simp only [mem_iUnion, mem_inter_iff]
    constructor
    · rintro ⟨_, _, _, hyG⟩; exact hyG
    · intro hyG
      rcases mem_iUnion₂.mp (ht_cov (subset_closure hyG)) with ⟨x, hxt, hyWx⟩
      exact ⟨x, ht_fin.mem_toFinset.mpr hxt, hyWx, hyG⟩
  have ht_ne : tFin.Nonempty := by
    rcases hG.nonempty with ⟨y, hyG⟩
    rcases mem_iUnion₂.mp (ht_cov (subset_closure hyG)) with ⟨x, hxt, _⟩
    exact ⟨x, ht_fin.mem_toFinset.mpr hxt⟩
  refine exists_poincare_mean_le_of_isPreconnected_finset_cover hp hG.isPreconnected ht_ne
    (fun x ↦ W x ∩ G)
    (fun x _ ↦ (hW_open x).inter hG.isOpen)
    (fun x hxt ↦ mem_closure_iff.mp (htFin_sub x hxt) (W x) (hW_open x)
      (hW_mem x (htFin_sub x hxt)))
    (fun x _ ↦ hG.isCompact_closure.of_isClosed_subset isClosed_closure
      (closure_mono inter_subset_right))
    (fun x hxt ↦ hW_poinc x (htFin_sub x hxt))
    hcov

/-- **Lemma 2.1** (`\label{l2.1}`, `main.tex:371–393`): Subset-mean Poincaré inequality on a
pre-compact Lipschitz domain `G ⊆ M` with a positive-measure subset `S ⊆ G`. -/
theorem exists_poincare_subset_mean_le [T2Space M] [LindelofSpace M] {p : ℝ} (hp : 1 ≤ p)
    {G S : Set M} (hG : IsPrecompactLipschitzDomain (n := n) G)
    (hS_sub : S ⊆ G)
    (hS_pos : TauCeti.riemannianVolume (𝓡∂ (n + 1)) M S ≠ 0) :
    ∃ C > 0, ∀ (u : M → ℝ) (gu : (x : M) → TangentSpace (𝓡∂ (n + 1)) x),
      HasWeakMGradientOn p G u gu →
        ∫ x in G, |u x| ^ p ∂(TauCeti.riemannianVolume (𝓡∂ (n + 1)) M) ≤
          C * ((∫ x in G, ‖gu x‖ ^ p ∂(TauCeti.riemannianVolume (𝓡∂ (n + 1)) M)) +
            |∫ x in S, u x ∂(TauCeti.riemannianVolume (𝓡∂ (n + 1)) M)| ^ p) := by
  obtain ⟨_, _, hmean⟩ := exists_poincare_mean_le hp hG
  exact exists_poincare_subset_mean_of_mean hp hG.measure_ne_zero
    hG.measure_lt_top hS_sub hS_pos hmean

omit [IsManifold (𝓡∂ (n + 1)) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace (𝓡∂ (n + 1)) x)]
  [IsContMDiffRiemannianBundle (𝓡∂ (n + 1)) ∞ (EuclideanSpace ℝ (Fin (n + 1)))
    (fun x : M ↦ TangentSpace (𝓡∂ (n + 1)) x)]
  [MeasurableSpace M] [BorelSpace M] in
private lemma extChartAt_zero_eq_zero_of_mem_boundary {c : M}
    (hc : c ∈ (𝓡∂ (n + 1)).boundary M) :
    (extChartAt (𝓡∂ (n + 1)) c c) 0 = 0 := by
  have h1 : extChartAt (𝓡∂ (n + 1)) c c ∈ frontier (range (𝓡∂ (n + 1))) :=
    (ModelWithCorners.isBoundaryPoint_iff (I := 𝓡∂ (n + 1))).mp hc
  rw [frontier_range_modelWithCornersEuclideanHalfSpace] at h1
  exact h1.symm

omit [RiemannianBundle (fun x : M ↦ TangentSpace (𝓡∂ (n + 1)) x)]
  [IsContMDiffRiemannianBundle (𝓡∂ (n + 1)) ∞ (EuclideanSpace ℝ (Fin (n + 1)))
    (fun x : M ↦ TangentSpace (𝓡∂ (n + 1)) x)]
  [MeasurableSpace M] [BorelSpace M] in
private lemma extChartAt_symm_mem_boundary_of_zero {c : M} {y : ModelE n}
    (hy : y ∈ (extChartAt (𝓡∂ (n + 1)) c).target) (hy0 : y 0 = 0) :
    (extChartAt (𝓡∂ (n + 1)) c).symm y ∈ (𝓡∂ (n + 1)).boundary M := by
  set φ := extChartAt (𝓡∂ (n + 1)) c
  set x := φ.symm y
  have hx_src : x ∈ (chartAt (EuclideanHalfSpace (n + 1)) c).source := by
    rw [← extChartAt_source (I := 𝓡∂ (n + 1))]; exact φ.map_target hy
  have hφx : φ x = y := φ.right_inv hy
  change (𝓡∂ (n + 1)).IsBoundaryPoint x
  rw [ModelWithCorners.isBoundaryPoint_iff_not_isInteriorPoint,
    ModelWithCorners.isInteriorPoint_iff_of_mem_atlas (I := 𝓡∂ (n + 1)) (n := (1 : WithTop ℕ∞))
      one_ne_zero (chart_mem_atlas _ c) hx_src]
  intro hint
  have hint_range : y ∈ interior (range (𝓡∂ (n + 1))) := by
    rw [← hφx]; exact interior_mono (extChartAt_target_subset_range c) hint
  rw [interior_range_modelWithCornersEuclideanHalfSpace] at hint_range
  change 0 < y 0 at hint_range
  linarith

/-- General boundary Poincaré–Friedrichs reduction: if `G ⊆ M` is open, pre-compact, intersects
`∂M`, and satisfies the mean-value Poincaré inequality, then any
`(φ, gφ) ∈ W̊_p^1(G, closure G ∩ ∂M)` satisfies `∫_G |φ|^p dV ≤ C ∫_G ‖gφ‖^p dV`. -/
theorem exists_poincare_zero_boundary_of_mean [T2Space M] [LindelofSpace M] {p : ℝ} (hp : 1 ≤ p)
    {G : Set M} (hG_open : IsOpen G) (hG_comp : IsCompact (closure G))
    (hbd : (G ∩ (𝓡∂ (n + 1)).boundary M).Nonempty)
    (hpoinc : ∃ C > 0, ∀ (φ : M → ℝ) (gφ : (x : M) → TangentSpace (𝓡∂ (n + 1)) x),
      HasWeakMGradientOn p G φ gφ →
        let α := (1 / (TauCeti.riemannianVolume (𝓡∂ (n + 1)) M).real G) *
          ∫ x in G, φ x ∂(TauCeti.riemannianVolume (𝓡∂ (n + 1)) M)
        ∫ x in G, |φ x - α| ^ p ∂(TauCeti.riemannianVolume (𝓡∂ (n + 1)) M) ≤
          C * ∫ x in G, ‖gφ x‖ ^ p ∂(TauCeti.riemannianVolume (𝓡∂ (n + 1)) M)) :
    ∃ C > 0, ∀ (φ : M → ℝ) (gφ : (x : M) → TangentSpace (𝓡∂ (n + 1)) x),
      MemW1pZeroRel p G (closure G ∩ (𝓡∂ (n + 1)).boundary M) φ gφ →
        ∫ x in G, |φ x| ^ p ∂(TauCeti.riemannianVolume (𝓡∂ (n + 1)) M) ≤
          C * ∫ x in G, ‖gφ x‖ ^ p ∂(TauCeti.riemannianVolume (𝓡∂ (n + 1)) M) := by
  set dV := TauCeti.riemannianVolume (𝓡∂ (n + 1)) M
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  rcases hbd with ⟨c, hcG, hcbd⟩
  have hG_pos : dV G ≠ 0 := Measure.IsOpenPosMeasure.open_pos G hG_open ⟨c, hcG⟩
  have hG_fin : dV G < ⊤ := (measure_mono subset_closure).trans_lt hG_comp.measure_lt_top
  obtain ⟨r, hr, V_c, hV_c, _, hV_cl_sub⟩ :=
    exists_isChartHalfBall_subset (n := n) c hG_open hcG
  have hV_sub_G : V_c ⊆ G := subset_closure.trans hV_cl_sub
  rcases isChartHalfBall_iff.mp hV_c with ⟨_, hVc_eq, _, hball_sub, _⟩
  set Φ := extChartAt (𝓡∂ (n + 1)) c
  set L := halfSpaceSplitEquiv n
  set e : ModelE n ≃ᵃⁱ[ℝ] SplitF n := L.toAffineIsometryEquiv
  set y₀ := Φ c
  have hy₀_zero : y₀ 0 = 0 := extChartAt_zero_eq_zero_of_mem_boundary hcbd
  have hLy₀_fst : (L y₀).fst = 0 := by simp [L, y₀, hy₀_zero]
  set y₀' : EuclideanSpace ℝ (Fin n) := (L y₀).snd
  let δ : ℝ := r / 2
  have hδ : 0 < δ := half_pos hr
  have hcyl_in_ball {t : ℝ} {z' : EuclideanSpace ℝ (Fin n)}
      (ht : t ∈ Icc 0 δ) (hz' : z' ∈ ball y₀' δ) :
      L.symm (WithLp.toLp 2 (t, z')) ∈ ball y₀ r ∩ range (𝓡∂ (n + 1)) := by
    refine ⟨?_, ?_⟩
    · rw [mem_ball, ← L.dist_map, L.apply_symm_apply, dist_eq_norm]
      have hsq : ‖WithLp.toLp 2 (t, z') - L y₀‖ ^ 2 < r ^ 2 := by
        rw [WithLp.prod_norm_sq_eq_of_L2]
        have hfst : ‖(WithLp.toLp 2 (t, z') - L y₀).fst‖ = t := by
          change ‖t - (L y₀).fst‖ = t
          rw [hLy₀_fst, sub_zero, Real.norm_of_nonneg ht.1]
        have hsnd : ‖(WithLp.toLp 2 (t, z') - L y₀).snd‖ < δ := by
          change ‖z' - y₀'‖ < δ
          simpa only [mem_ball, dist_eq_norm] using hz'
        have h1 : t ^ 2 ≤ δ ^ 2 :=
          sq_le_sq.mpr (by rw [abs_of_nonneg ht.1, abs_of_pos hδ]; exact ht.2)
        have h2 : ‖(WithLp.toLp 2 (t, z') - L y₀).snd‖ ^ 2 < δ ^ 2 :=
          sq_lt_sq.mpr (by rw [abs_of_nonneg (norm_nonneg _), abs_of_pos hδ]; exact hsnd)
        rw [hfst]
        have h3 : δ ^ 2 + δ ^ 2 < r ^ 2 := by dsimp only [δ]; nlinarith
        linarith
      nlinarith [norm_nonneg (WithLp.toLp 2 (t, z') - L y₀)]
    · rw [range_modelWithCornersEuclideanHalfSpace]
      change 0 ≤ (L.symm (WithLp.toLp 2 (t, z'))) 0
      rw [halfSpaceSplitEquiv_symm_zero]
      exact ht.1
  have hbd_slice {z' : EuclideanSpace ℝ (Fin n)} (hz' : z' ∈ ball y₀' δ) :
      Φ.symm (L.symm (WithLp.toLp 2 (0, z'))) ∈ closure G ∩ (𝓡∂ (n + 1)).boundary M := by
    have hmem := hcyl_in_ball ⟨le_rfl, hδ.le⟩ hz'
    have hmem2 : L.symm (WithLp.toLp 2 (0, z')) ∈ ball y₀ (2 * r) ∩ range (𝓡∂ (n + 1)) :=
      ⟨ball_subset_ball (by linarith) hmem.1, hmem.2⟩
    have htarget : L.symm (WithLp.toLp 2 (0, z')) ∈ Φ.target := hball_sub hmem2
    have hVc_mem : Φ.symm (L.symm (WithLp.toLp 2 (0, z'))) ∈ V_c := by
      rw [hVc_eq]
      refine ⟨Φ.map_target htarget, ?_⟩
      simpa only [mem_preimage, Φ.right_inv htarget] using hmem.1
    refine ⟨subset_closure (hV_sub_G hVc_mem),
      extChartAt_symm_mem_boundary_of_zero htarget ?_⟩
    rw [halfSpaceSplitEquiv_symm_zero]; rfl
  let Q : Set (SplitF n) := {z : SplitF n | z.fst ∈ Ioo 0 δ ∧ z.snd ∈ ball y₀' δ}
  let eLp := WithLp.prodContinuousLinearEquiv 2 ℝ ℝ (EuclideanSpace ℝ (Fin n))
  have hQ_open : IsOpen Q :=
    (isOpen_Ioo.preimage (continuous_fst.comp eLp.continuous)).inter
      (isOpen_ball.preimage (continuous_snd.comp eLp.continuous))
  have hQ_sub_2r : e.symm '' Q ⊆ ball y₀ (2 * r) ∩ range (𝓡∂ (n + 1)) := by
    rintro _ ⟨z, ⟨ht, hz'⟩, rfl⟩
    have hmem := hcyl_in_ball (Ioo_subset_Icc_self ht) hz'
    exact ⟨ball_subset_ball (by linarith) hmem.1, hmem.2⟩
  have hQ_sub_target : e.symm '' Q ⊆ Φ.target := hQ_sub_2r.trans hball_sub
  let S_c : Set M := Φ.source ∩ (e ∘ Φ) ⁻¹' Q
  have hS_sub_Vc : S_c ⊆ V_c := by
    rw [hVc_eq]
    rintro x ⟨hxsrc, hxQ⟩
    refine ⟨hxsrc, ?_⟩
    have hmem : L.symm (L (Φ x)) ∈ ball y₀ r :=
      (hcyl_in_ball (Ioo_subset_Icc_self hxQ.1) hxQ.2).1
    simpa only [mem_preimage, L.symm_apply_apply] using hmem
  have hS_sub_G : S_c ⊆ G := hS_sub_Vc.trans hV_sub_G
  have hS_open : IsOpen S_c := by
    have hpre : (e ∘ Φ) ⁻¹' Q = Φ ⁻¹' (e.symm '' Q) := by
      ext x
      simp only [mem_preimage, Function.comp_apply, mem_image]
      exact ⟨fun hx ↦ ⟨e (Φ x), hx, e.symm_apply_apply _⟩,
        fun ⟨z, hz, hzx⟩ ↦ by rw [← hzx]; simpa using hz⟩
    rw [show S_c = Φ.source ∩ (e ∘ Φ) ⁻¹' Q from rfl, hpre]
    exact isOpen_extChartAt_preimage' c (e.symm.toHomeomorph.isOpenMap Q hQ_open)
  have hS_ne : S_c.Nonempty := by
    let z₀ : SplitF n := WithLp.toLp 2 (δ / 2, y₀')
    have hz₀Q : z₀ ∈ Q := ⟨⟨half_pos hδ, half_lt_self hδ⟩, mem_ball_self hδ⟩
    have htarget : e.symm z₀ ∈ Φ.target := hQ_sub_target ⟨z₀, hz₀Q, rfl⟩
    refine ⟨Φ.symm (e.symm z₀), Φ.map_target htarget, ?_⟩
    change e (Φ (Φ.symm (e.symm z₀))) ∈ Q
    rw [Φ.right_inv htarget, e.apply_symm_apply]
    exact hz₀Q
  have hS_pos : dV S_c ≠ 0 := Measure.IsOpenPosMeasure.open_pos S_c hS_open hS_ne
  have hS_fin : dV S_c < ⊤ := (measure_mono hS_sub_G).trans_lt hG_fin
  obtain ⟨K_pull, hK_pull, hpull⟩ :=
    exists_chartHalfBall_pullback_factor_affine hp hV_c e hQ_open hQ_sub_2r
  let C_cyl : ℝ := K_pull * δ ^ p
  have hC_cyl_pos : 0 < C_cyl := mul_pos hK_pull (Real.rpow_pos_of_pos hδ p)
  have hsmooth_cyl {ψ : M → ℝ}
      (hψ : IsSmoothVanishingNear (n := n) (closure G ∩ (𝓡∂ (n + 1)).boundary M) ψ) :
      ∫⁻ x in S_c, ‖ψ x - 0‖ₑ ^ p ∂dV ≤
        ENNReal.ofReal C_cyl * ∫⁻ x in G, ‖mgradient (𝓡∂ (n + 1)) ψ x‖ₑ ^ p ∂dV := by
    rcases isSmoothVanishingNear_iff.mp hψ with ⟨hψ_sm, U_zero, _, hK_sub_U, hψ_zero⟩
    let v : SplitF n → ℝ := fun z ↦ ψ (Φ.symm (e.symm z))
    have hv_target : ContDiffOn ℝ 1 (ψ ∘ Φ.symm) Φ.target :=
      ((hψ_sm.of_le (by decide)).comp_contMDiffOn (contMDiffOn_extChartAt_symm c)).contDiffOn
    have hv_Q : ContDiffOn ℝ 1 v Q :=
      hv_target.comp L.symm.toContinuousLinearMap.contDiff.contDiffOn
        (fun z hz ↦ hQ_sub_target ⟨z, hz, rfl⟩)
    have hline_est {z' : EuclideanSpace ℝ (Fin n)} (hz' : z' ∈ ball y₀' δ) :
        ∫⁻ t in Ioo 0 δ, ‖v (WithLp.toLp 2 (t, z'))‖ₑ ^ p ∂volume ≤
          ENNReal.ofReal (δ ^ p) *
            ∫⁻ s in Ioo 0 δ, ‖fderiv ℝ v (WithLp.toLp 2 (s, z'))‖ₑ ^ p ∂volume := by
      let γ : ℝ → SplitF n := fun s ↦ WithLp.toLp 2 (s, z')
      have hγ_c1 : ContDiff ℝ 1 γ :=
        ((WithLp.prodContinuousLinearEquiv 2 ℝ ℝ (EuclideanSpace ℝ (Fin n))).symm.contDiff).comp
          (contDiff_id.prodMk contDiff_const)
      have hγ_deriv (s : ℝ) : HasDerivAt γ (WithLp.toLp 2 (1, (0 : EuclideanSpace ℝ (Fin n)))) s :=
        ((WithLp.prodContinuousLinearEquiv 2 ℝ ℝ
          (EuclideanSpace ℝ (Fin n))).symm.hasFDerivAt).comp_hasDerivAt s
          ((hasDerivAt_id s).prodMk (hasDerivAt_const s z'))
      have hg_c1 : ContDiffOn ℝ 1 (v ∘ γ) (Icc 0 δ) := by
        refine hv_target.comp (L.symm.toContinuousLinearMap.contDiff.comp hγ_c1).contDiffOn ?_
        intro s hs
        exact hball_sub ⟨ball_subset_ball (by linarith) (hcyl_in_ball hs hz').1,
          (hcyl_in_ball hs hz').2⟩
      have hg0 : (v ∘ γ) 0 = 0 := hψ_zero _ (hK_sub_U (hbd_slice hz'))
      have hderiv_le {s : ℝ} (hs : s ∈ Ioo 0 δ) :
          ‖deriv (v ∘ γ) s‖ₑ ≤ ‖fderiv ℝ v (γ s)‖ₑ := by
        have hγs_Q : γ s ∈ Q := ⟨hs, hz'⟩
        have hv_diff : DifferentiableAt ℝ v (γ s) :=
          (hv_Q.differentiableOn one_ne_zero).differentiableAt (hQ_open.mem_nhds hγs_Q)
        have hhd : HasDerivAt (v ∘ γ)
            (fderiv ℝ v (γ s) (WithLp.toLp 2 (1, (0 : EuclideanSpace ℝ (Fin n))))) s :=
          hv_diff.hasFDerivAt.comp_hasDerivAt s (hγ_deriv s)
        rw [hhd.deriv, ← ofReal_norm, ← ofReal_norm]
        refine ENNReal.ofReal_le_ofReal ?_
        have hb := (fderiv ℝ v (γ s)).le_opNorm (WithLp.toLp 2 (1, (0 : EuclideanSpace ℝ (Fin n))))
        have hnorm1 : ‖WithLp.toLp 2 ((1 : ℝ), (0 : EuclideanSpace ℝ (Fin n)))‖ = 1 := by
          have hsq : ‖WithLp.toLp 2 ((1 : ℝ), (0 : EuclideanSpace ℝ (Fin n)))‖ ^ 2 = 1 := by
            rw [WithLp.prod_norm_sq_eq_of_L2]; simp
          nlinarith [norm_nonneg (WithLp.toLp 2 ((1 : ℝ), (0 : EuclideanSpace ℝ (Fin n))))]
        rwa [hnorm1, mul_one] at hb
      have hpt_le {t : ℝ} (ht : t ∈ Ioo 0 δ) :
          ‖v (γ t)‖ₑ ≤ ∫⁻ s in Ioo 0 δ, ‖fderiv ℝ v (γ s)‖ₑ ∂volume := by
        calc ‖v (γ t)‖ₑ
            = ‖(v ∘ γ) t - (v ∘ γ) 0‖ₑ := by rw [hg0, sub_zero]; rfl
          _ ≤ ∫⁻ s in Icc 0 t, ‖deriv (v ∘ γ) s‖ₑ ∂volume :=
              eNorm_sub_le_lintegral_deriv_of_contDiffOn_Icc
                (hg_c1.mono (Icc_subset_Icc_right ht.2.le)) ht.1.le
          _ = ∫⁻ s in Ioo 0 t, ‖deriv (v ∘ γ) s‖ₑ ∂volume :=
              (setLIntegral_congr Ioo_ae_eq_Icc).symm
          _ ≤ ∫⁻ s in Ioo 0 δ, ‖deriv (v ∘ γ) s‖ₑ ∂volume :=
              lintegral_mono_set (Ioo_subset_Ioo_right ht.2.le)
          _ ≤ ∫⁻ s in Ioo 0 δ, ‖fderiv ℝ v (γ s)‖ₑ ∂volume :=
              setLIntegral_mono' measurableSet_Ioo fun s hs ↦ hderiv_le hs
      have hpow : ENNReal.ofReal δ ^ (p - 1) * ENNReal.ofReal δ = ENNReal.ofReal (δ ^ p) := by
        nth_rewrite 2 [← ENNReal.rpow_one (ENNReal.ofReal δ)]
        have hsum : p - 1 + 1 = p := by ring
        rw [← ENNReal.rpow_add _ _ (ENNReal.ofReal_pos.mpr hδ).ne' ENNReal.ofReal_ne_top,
          hsum, ENNReal.ofReal_rpow_of_pos hδ]
      calc ∫⁻ t in Ioo 0 δ, ‖v (γ t)‖ₑ ^ p ∂volume
          ≤ ∫⁻ _t in Ioo 0 δ, (∫⁻ s in Ioo 0 δ, ‖fderiv ℝ v (γ s)‖ₑ ∂volume) ^ p ∂volume :=
            setLIntegral_mono' measurableSet_Ioo fun t ht ↦
              ENNReal.rpow_le_rpow (hpt_le ht) hp0.le
        _ = (∫⁻ s in Ioo 0 δ, ‖fderiv ℝ v (γ s)‖ₑ ∂volume) ^ p * ENNReal.ofReal δ := by
            rw [setLIntegral_const, Real.volume_Ioo, sub_zero]
        _ ≤ (ENNReal.ofReal δ ^ (p - 1) *
              ∫⁻ s in Ioo 0 δ, ‖fderiv ℝ v (γ s)‖ₑ ^ p ∂volume) * ENNReal.ofReal δ := by
            refine mul_le_mul_of_nonneg_right ?_ bot_le
            have hmu : (volume.restrict (Ioo 0 δ)) univ = ENNReal.ofReal δ := by
              rw [Measure.restrict_apply_univ, Real.volume_Ioo, sub_zero]
            simpa only [hmu] using TauCeti.rpow_lintegral_le_measure_univ_rpow_mul
              (μ := volume.restrict (Ioo 0 δ)) hp
        _ = ENNReal.ofReal (δ ^ p) * ∫⁻ s in Ioo 0 δ, ‖fderiv ℝ v (γ s)‖ₑ ^ p ∂volume := by
            rw [mul_right_comm, hpow]
    have hfv_cont : ContinuousOn (fun z ↦ ‖v z‖ₑ ^ p) Q :=
      ENNReal.continuous_rpow_const.comp_continuousOn hv_Q.continuousOn.eNorm
    have hdfv_cont : ContinuousOn (fun z ↦ ‖fderiv ℝ v z‖ₑ ^ p) Q :=
      ENNReal.continuous_rpow_const.comp_continuousOn
        ((hv_Q.continuousOn_fderiv_of_isOpen hQ_open le_rfl).eNorm)
    have hQ_fubini :
        ∫⁻ z in Q, ‖v z - 0‖ₑ ^ p ∂volume ≤
          ENNReal.ofReal (δ ^ p) * ∫⁻ z in Q, ‖fderiv ℝ v z‖ₑ ^ p ∂volume := by
      simp only [sub_zero]
      rw [setLIntegral_splitCylinder_eq 0 δ δ y₀' (fun z ↦ ‖v z‖ₑ ^ p) hfv_cont,
        setLIntegral_splitCylinder_eq 0 δ δ y₀' (fun z ↦ ‖fderiv ℝ v z‖ₑ ^ p) hdfv_cont,
        ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      exact setLIntegral_mono' isOpen_ball.measurableSet fun z' hz' ↦ hline_est hz'
    exact (hpull (δ ^ p) (Real.rpow_pos_of_pos hδ p) ψ 0 hQ_fubini).trans
      (mul_le_mul_of_nonneg_left (lintegral_mono_set hS_sub_G) bot_le)
  rcases hpoinc with ⟨_, _, hmean⟩
  obtain ⟨C_sub, hC_sub, hpoinc_sub⟩ :=
    exists_poincare_subset_mean_of_mean hp hG_pos hG_fin hS_sub_G hS_pos hmean
  let C_S : ℝ := (2 : ℝ) ^ p * C_cyl * (2 : ℝ) ^ p
  let C : ℝ := C_sub * (1 + (dV.real S_c) ^ (p - 1) * C_S)
  have hC_pos : 0 < C := by
    refine mul_pos hC_sub (add_pos_of_pos_of_nonneg zero_lt_one ?_)
    exact mul_nonneg (Real.rpow_nonneg measureReal_nonneg (p - 1)) (by positivity)
  refine ⟨C, hC_pos, fun u gu hu_rel ↦ ?_⟩
  have hu : HasWeakMGradientOn p G u gu := hu_rel.hasWeakMGradientOn
  rcases memW1pZeroRel_iff.mp hu_rel with
    ⟨hu_lp, _, ψSeq, hψSeq, hint_u, hint_g, hconv_u, hconv_g⟩
  have hu_S_le : ∫ x in S_c, |u x| ^ p ∂dV ≤ C_S * ∫ x in G, ‖gu x‖ ^ p ∂dV := by
    have hbound_k (k : ℕ) :
        ∫ x in S_c, |u x| ^ p ∂dV ≤
          (2 : ℝ) ^ p * ((∫ x in G, |ψSeq k x - u x| ^ p ∂dV) +
            C_cyl * ((2 : ℝ) ^ p *
              ((∫ x in G, ‖mgradient (𝓡∂ (n + 1)) (ψSeq k) x - gu x‖ ^ p ∂dV) +
                ∫ x in G, ‖gu x‖ ^ p ∂dV))) := by
      have hψk_sm : ContMDiff (𝓡∂ (n + 1)) 𝓘(ℝ) ∞ (ψSeq k) :=
        (isSmoothVanishingNear_iff.mp (hψSeq k)).1
      simpa only [sub_zero] using
        setIntegral_abs_sub_rpow_le_of_smooth_approx hp hG_comp hS_sub_G
          hC_cyl_pos.le hu hψk_sm 0 (hint_u k) (hint_g k) (hsmooth_cyl (hψSeq k))
    have hlim : Tendsto
        (fun k ↦ (2 : ℝ) ^ p * ((∫ x in G, |ψSeq k x - u x| ^ p ∂dV) +
          C_cyl * ((2 : ℝ) ^ p *
            ((∫ x in G, ‖mgradient (𝓡∂ (n + 1)) (ψSeq k) x - gu x‖ ^ p ∂dV) +
              ∫ x in G, ‖gu x‖ ^ p ∂dV))))
        atTop (𝓝 (C_S * ∫ x in G, ‖gu x‖ ^ p ∂dV)) := by
      have h1 := ((hconv_g.add
        (tendsto_const_nhds (x := ∫ x in G, ‖gu x‖ ^ p ∂dV))).const_mul ((2 : ℝ) ^ p)).const_mul
        C_cyl
      have h2 := (hconv_u.add h1).const_mul ((2 : ℝ) ^ p)
      have hgoal : (2 : ℝ) ^ p * (0 + C_cyl * ((2 : ℝ) ^ p * (0 + ∫ x in G, ‖gu x‖ ^ p ∂dV))) =
          C_S * ∫ x in G, ‖gu x‖ ^ p ∂dV := by
        dsimp only [C_S]; ring
      rwa [hgoal] at h2
    exact ge_of_tendsto' hlim hbound_k
  have hu_lp_S : MemLp u (ENNReal.ofReal p) (dV.restrict S_c) :=
    hu_lp.mono_measure (Measure.restrict_mono hS_sub_G le_rfl)
  have hmean_S : |∫ x in S_c, u x ∂dV| ^ p ≤
      (dV.real S_c) ^ (p - 1) * (C_S * ∫ x in G, ‖gu x‖ ^ p ∂dV) :=
    (rpow_abs_setIntegral_le_measureReal_rpow_mul hp hS_fin hu_lp_S).trans
      (mul_le_mul_of_nonneg_left hu_S_le (Real.rpow_nonneg measureReal_nonneg (p - 1)))
  calc ∫ x in G, |u x| ^ p ∂dV
      ≤ C_sub * ((∫ x in G, ‖gu x‖ ^ p ∂dV) + |∫ x in S_c, u x ∂dV| ^ p) :=
        hpoinc_sub u gu hu
    _ ≤ C_sub * ((∫ x in G, ‖gu x‖ ^ p ∂dV) +
          (dV.real S_c) ^ (p - 1) * (C_S * ∫ x in G, ‖gu x‖ ^ p ∂dV)) :=
        mul_le_mul_of_nonneg_left (add_le_add le_rfl hmean_S) hC_sub.le
    _ = C * ∫ x in G, ‖gu x‖ ^ p ∂dV := by
        dsimp only [C]; ring

/-- Boundary Poincaré–Friedrichs inequality (`main.tex:1012–1033`): on a pre-compact Lipschitz
domain `G ⊆ M` that intersects `∂M`, any `(φ, gφ) ∈ W̊_p^1(G, closure G ∩ ∂M)` satisfies
`∫_G |φ|^p dV ≤ C ∫_G ‖gφ‖^p dV`. -/
theorem exists_poincare_zero_boundary_le [T2Space M] [LindelofSpace M] {p : ℝ} (hp : 1 ≤ p)
    {G : Set M} (hG : IsPrecompactLipschitzDomain (n := n) G)
    (hbd : (G ∩ (𝓡∂ (n + 1)).boundary M).Nonempty) :
    ∃ C > 0, ∀ (φ : M → ℝ) (gφ : (x : M) → TangentSpace (𝓡∂ (n + 1)) x),
      MemW1pZeroRel p G (closure G ∩ (𝓡∂ (n + 1)).boundary M) φ gφ →
        ∫ x in G, |φ x| ^ p ∂(TauCeti.riemannianVolume (𝓡∂ (n + 1)) M) ≤
          C * ∫ x in G, ‖gφ x‖ ^ p ∂(TauCeti.riemannianVolume (𝓡∂ (n + 1)) M) :=
  exists_poincare_zero_boundary_of_mean hp hG.isOpen hG.isCompact_closure hbd
    (exists_poincare_mean_le hp hG)

/-- Boundary Poincaré–Friedrichs inequality on any connected finite union of coordinate chart
half-balls intersecting `∂M`. -/
theorem exists_poincare_zero_boundary_le_of_isChartHalfBallUnion [T2Space M] [LindelofSpace M]
    {p : ℝ} (hp : 1 ≤ p) {G : Set M} (hG : IsChartHalfBallUnion (n := n) G)
    (hbd : (G ∩ (𝓡∂ (n + 1)).boundary M).Nonempty) :
    ∃ C > 0, ∀ (φ : M → ℝ) (gφ : (x : M) → TangentSpace (𝓡∂ (n + 1)) x),
      MemW1pZeroRel p G (closure G ∩ (𝓡∂ (n + 1)).boundary M) φ gφ →
        ∫ x in G, |φ x| ^ p ∂(TauCeti.riemannianVolume (𝓡∂ (n + 1)) M) ≤
          C * ∫ x in G, ‖gφ x‖ ^ p ∂(TauCeti.riemannianVolume (𝓡∂ (n + 1)) M) :=
  exists_poincare_zero_boundary_of_mean hp hG.isOpen hG.isCompact_closure hbd
    (exists_poincare_mean_le_of_isChartHalfBallUnion hp hG)

end MeasureProps

end Papers.arxiv_2302_13366
