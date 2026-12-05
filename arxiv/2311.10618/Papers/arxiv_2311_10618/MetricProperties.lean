module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Huajian Jiang, Xiaojun Cui, "Metric
   viscosity solutions and distance-like functions on the Wasserstein space", arXiv:2311.10618,
   https://arxiv.org/abs/2311.10618, DOI: https://doi.org/10.1016/j.difgeo.2026.102387. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Dynamics.WeakKAM.Viscosity
public import PaperLib.Geometry.Metric.HopfRinow
public import Papers.arxiv_2311_10618.MetricTools
public import TauCeti.Geometry.Manifold.Riemannian.Distance
public import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Gauss.Distance
public import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Minimizing
public import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Normal.Basic
public import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Normal.Distortion
public import TauCeti.Geometry.Manifold.Riemannian.Gradient.Basic
public import TauCeti.Geometry.Manifold.Riemannian.LengthSpace

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.SpecialFunctions.Sqrt
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace
import TauCeti.Geometry.Manifold.Riemannian.Basic
import TauCeti.Topology.MetricSpace.Ekeland

/-!
# Properties of Metric Viscosity Solutions and Classical Eikonal Equivalence

Structural properties of metric viscosity solutions for Huajian Jiang and Xiaojun Cui
(`arXiv:2311.10618`), Sections 1 and 3: pointwise infimum stability (`Prop L585`), global slope
characterization (`Prop \ref{slope1}`), stability under locally uniform and pointwise convergence
(`Prop L727`, `L667–679`), locally compact attainment, `dl_C ↔ dl_G` (`Remark L120`), strong
metric viscosity solutions and `(CS)` (`L506`, `L810`), distance functions on punctured length and
geodesic spaces (`Remark L198–200`), and classical Riemannian eikonal equivalence
(`Corollary \ref{The1.7}`).
-/

@[expose] public section
noncomputable section
namespace Papers.arxiv_2311_10618

open Bundle Filter InnerProductSpace Manifold MeasureTheory Set TauCeti TauCeti.Manifold Topology
open scoped ContDiff ENNReal Manifold NNReal

open Metric (ball closedBall sphere mem_ball mem_closedBall mem_sphere mem_ball_self
  mem_closedBall_self ball_subset_ball closedBall_subset_ball ball_subset_closedBall
  sphere_subset_closedBall closedBall_subset_closedBall isOpen_ball isClosed_closedBall
  isClosed_sphere isOpen_iff continuousWithinAt_iff ball_mem_nhds tendstoUniformlyOn_iff)

section SharedHelpers

private lemma lip1_sub_le' {Y : Type*} [PseudoMetricSpace Y] {u : Y → ℝ} {s : Set Y}
    (hu : LipschitzOnWith 1 u s) {x y : Y} (hx : x ∈ s) (hy : y ∈ s) : u x - u y ≤ dist x y :=
  (abs_le.1 (by simpa [Real.dist_eq] using hu.dist_le_mul x hx y hy)).2

private lemma lip1_of_sub_le {Y : Type*} [PseudoMetricSpace Y] {u : Y → ℝ} {s : Set Y}
    (hd : ∀ ⦃x⦄, x ∈ s → ∀ ⦃y⦄, y ∈ s → u x - u y ≤ dist x y) : LipschitzOnWith 1 u s :=
  LipschitzOnWith.mk_one fun x ha y hb ↦ by
    rw [Real.dist_eq, abs_le]; exact ⟨by linarith [hd hb ha, dist_comm x y], hd ha hb⟩

private lemma visc_ball_setup {Y : Type*} [MetricSpace Y] {Ω : Set Y} (hΩ : IsOpen Ω) {y₀ : Y}
    (hy₀ : y₀ ∈ Ω) : ∃ R > 0, ball y₀ (3 * R) ⊆ Ω ∧ ball y₀ R ⊆ Ω :=
  let ⟨r, _, hs⟩ := isOpen_iff.1 hΩ y₀ hy₀
  ⟨r / 3, by positivity, (ball_subset_ball (by linarith)).trans hs,
    (ball_subset_ball (by linarith)).trans hs⟩

private lemma lipschitzOnWith_one_ball_of_visc {Y : Type*} [MetricSpace Y] [TauCeti.IsLengthSpace Y]
    {f : Y → ℝ} {Ω : Set Y} (hf : IsMetricViscositySolutionOn f Ω) {y₀ : Y} {R : ℝ}
    (h3R : ball y₀ (3 * R) ⊆ Ω) : LipschitzOnWith 1 f (ball y₀ R) :=
  lipschitzOnWith_one_ball_of_ennrealLocalSlopeOn_le h3R (hf.continuousOn.mono h3R) fun x hx ↦
    (hf.2 x (h3R hx)).le

private lemma lipschitzOn_ball_of_tendsto {Y : Type*} [MetricSpace Y] [TauCeti.IsLengthSpace Y]
    {Ω : Set Y} {u_n : ℕ → Y → ℝ} {u : Y → ℝ} (hu_n : ∀ n, IsMetricViscositySolutionOn (u_n n) Ω)
    {y₀ : Y} {R : ℝ} (h3R : ball y₀ (3 * R) ⊆ Ω)
    (hpt : ∀ y ∈ ball y₀ R, Tendsto (fun n ↦ u_n n y) atTop (𝓝 (u y))) :
    LipschitzOnWith 1 u (ball y₀ R) :=
  LipschitzOnWith.mk_one fun a ha b hb ↦ le_of_tendsto ((hpt a ha).dist (hpt b hb)) <|
    Eventually.of_forall fun n ↦ ((lipschitzOnWith_one_ball_of_visc (hu_n n) h3R).dist_le_mul
      a ha b hb).trans_eq (by simp)

private lemma sphere_add_dist_le' {Y : Type*} [PseudoMetricSpace Y] {u : Y → ℝ} {y₀ : Y} {r : ℝ}
    (hr : 0 ≤ r) (hlip : LipschitzOnWith 1 u (closedBall y₀ r)) {x : sphere y₀ r} :
    u y₀ ≤ u x.1 + dist x.1 y₀ := by
  linarith [lip1_sub_le' hlip (mem_closedBall_self hr) (sphere_subset_closedBall x.2),
    dist_comm y₀ x.1]

private lemma bddBelow_sphere_add_dist' {Y : Type*} [PseudoMetricSpace Y] {u : Y → ℝ} {y₀ : Y}
    {r : ℝ} (hr : 0 ≤ r) (hlip : LipschitzOnWith 1 u (closedBall y₀ r)) :
    BddBelow (range fun x : sphere y₀ r ↦ u x.1 + dist x.1 y₀) :=
  ⟨u y₀, fun _ ⟨_, hx⟩ ↦ hx ▸ sphere_add_dist_le' hr hlip⟩

private lemma exists_radius_sphere_nonempty {Y : Type*} [MetricSpace Y] [TauCeti.IsLengthSpace Y]
    {u : Y → ℝ} {Ω : Set Y} {y₀ : Y} {R : ℝ} (hR : 0 < R) (h : ennrealLocalSlopeOn u Ω y₀ = 1) :
    ∃ R₁ > 0, R₁ < R ∧ ∀ r ∈ Ioo 0 R₁, (sphere y₀ r).Nonempty :=
  let ⟨z, ⟨_, hzy⟩, hzb⟩ := ((neBot_iff (f := 𝓝[Ω \ {y₀}] y₀)).2 fun h0 ↦ by simp
    [ennrealLocalSlopeOn_def, h0] at h).nonempty_of_mem (inter_mem_nhdsWithin (Ω \ {y₀})
    (ball_mem_nhds y₀ hR))
  ⟨dist y₀ z, dist_pos.2 (Ne.symm hzy), dist_comm z y₀ ▸ mem_ball.1 hzb,
    fun _ hr ↦ nonempty_sphere_of_dist_le hr.1.le hr.2.le⟩

private lemma exists_ball_slope_lt_of_ennrealLocalSlopeOn_lt_one {Y : Type*} [MetricSpace Y]
    {u : Y → ℝ} {Ω : Set Y} {y : Y} (hlt : ennrealLocalSlopeOn u Ω y < 1) :
    ∃ δ > 0, δ < 1 ∧ ∃ r > 0, ∀ x ∈ ball y r ∩ (Ω \ {y}), u y - u x ≤ (1 - δ) * dist y x := by
  obtain ⟨c, hac, hc1⟩ := exists_between hlt; have htop := (hc1.trans ENNReal.one_lt_top).ne
  have hα0 := ENNReal.toReal_pos (bot_le.trans_lt hac).ne' htop
  obtain ⟨r, hr, h_ev⟩ := ((Metric.nhds_basis_ball (x := y)).inf_principal _).eventually_iff.1 <|
    eventually_lt_of_limsup_lt (ennrealLocalSlopeOn_def u Ω y ▸ (ENNReal.ofReal_toReal htop).symm ▸
      hac)
  refine ⟨1 - c.toReal, sub_pos.2 (ENNReal.toReal_lt_of_lt_ofReal (ENNReal.ofReal_one ▸ hc1)),
    by linarith, r, hr, fun x ⟨hxb, hxm⟩ ↦ ?_⟩
  have hd : 0 < dist y x := dist_pos.2 (Ne.symm hxm.2); have hq := h_ev ⟨hxb, hxm⟩
  rw [edist_dist, ← ENNReal.ofReal_div_of_pos hd, ENNReal.ofReal_lt_ofReal_iff hα0,
    div_lt_iff₀ hd] at hq; linarith

private lemma eq_iInf_sphere_of_closedBall {Y : Type*} [MetricSpace Y] [CompleteSpace Y]
    {u : Y → ℝ} {Ω : Set Y} (hu : IsMetricViscositySolutionOn u Ω) {y₀ : Y} {r : ℝ} (hr : 0 < r)
    (hsub : closedBall y₀ r ⊆ Ω) (hlip : LipschitzOnWith 1 u (closedBall y₀ r))
    (hne : (sphere y₀ r).Nonempty) : u y₀ = ⨅ x : sphere y₀ r, u x.1 + dist x.1 y₀ := by
  have := hne.to_subtype
  have : CompleteSpace (closedBall y₀ r) := isClosed_closedBall.completeSpace_coe
  refine le_antisymm (le_ciInf fun _ ↦ sphere_add_dist_le' hr.le hlip) (by_contra fun hlt ↦ ?_)
  set σ := (⨅ x : sphere y₀ r, u x.1 + dist x.1 y₀) - u y₀; have hσ := sub_pos.2 (not_le.1 hlt)
  set α := min (σ / (2 * r)) (1 / 2); have hα0 : 0 < α := lt_min (by positivity) (by norm_num)
  have h1α : 0 < 1 - α := by linarith [min_le_right (σ / (2 * r)) (1 / 2)]
  have hα_gap : α * r < σ := ((mul_le_mul_of_nonneg_right (min_le_left _ _) hr.le).trans_eq
    (by field_simp)).trans_lt (half_lt_self hσ)
  have hlsc := ((hu.continuousOn.mono hsub).comp_continuous continuous_subtype_val
    fun z ↦ z.2).lowerSemicontinuous
  obtain ⟨xs, hxs_le, hxs_lt⟩ := hlsc.exists_add_mul_dist_le_and_lt_add_mul_dist ⟨u y₀ - r,
    fun _ ⟨z, hk⟩ ↦ hk ▸ by
      dsimp; linarith [lip1_sub_le' hlip (mem_closedBall_self hr.le) z.2,
        mem_closedBall.1 z.2, dist_comm y₀ z.1]⟩ h1α ⟨y₀, mem_closedBall_self hr.le⟩
  have hxs_ball : xs.1 ∈ ball y₀ r := mem_ball.2 <| lt_of_le_of_ne (mem_closedBall.1 xs.2)
    fun heq ↦ (by
      have hle : u xs.1 + (1 - α) * dist xs.1 y₀ ≤ u y₀ := hxs_le
      rw [heq, sub_mul, one_mul] at hle
      linarith [ciInf_le (bddBelow_sphere_add_dist' hr.le hlip) ⟨xs.1, mem_sphere.2 heq⟩])
  obtain ⟨w, hw_lt, hw_ball⟩ := ((frequently_lt_of_lt_limsup (by isBoundedDefault)
    (ennrealLocalSlopeOn_def u Ω xs.1 ▸ hu.2 xs.1 (hsub xs.2) ▸ ENNReal.ofReal_one ▸
      (ENNReal.ofReal_lt_ofReal_iff one_pos).2 (sub_lt_self 1 hα0))).and_eventually
    (nhdsWithin_le_nhds (isOpen_ball.mem_nhds hxs_ball))).exists
  have hwx : w ≠ xs.1 := fun h ↦ (by subst h; simp at hw_lt)
  have hd : 0 < dist xs.1 w := dist_pos.2 hwx.symm
  rw [edist_dist, ← ENNReal.ofReal_div_of_pos hd, ENNReal.ofReal_lt_ofReal_iff_of_nonneg h1α.le,
    lt_div_iff₀ hd, dist_comm] at hw_lt
  linarith [show u xs.1 < u w + (1 - α) * dist w xs.1 from
    hxs_lt ⟨w, ball_subset_closedBall hw_ball⟩ (fun h ↦ hwx (congrArg Subtype.val h))]

private lemma sub_le_dist_along_geodesic {Y : Type*} [PseudoMetricSpace Y] {u : Y → ℝ} {Ω : Set Y}
    (hulip : LocallyLipschitzWithOneOn u Ω) {γ : ℝ → Y} {x y : Y}
    (hγ : TauCeti.IsGeodesicSegment γ x y) (hγΩ : ∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ Ω) {a b : ℝ}
    (ha : a ∈ Icc (0 : ℝ) 1) (hb : b ∈ Icc (0 : ℝ) 1) (hab : a ≤ b) :
    u (γ a) - u (γ b) ≤ (b - a) * dist x y := by
  let S : Set ℝ := {t ∈ Icc a b | u (γ a) - u (γ t) - (t - a) * dist x y ≤ 0}
  have haS : a ∈ S := ⟨left_mem_Icc.2 hab, by simp⟩; have hSbdd : BddAbove S := ⟨b, fun _ h ↦ h.1.2⟩
  set t₀ := sSup S; have ht₀_01 := Icc_subset_Icc ha.1 hb.2
  have ht₀_ab : t₀ ∈ Icc a b := ⟨le_csSup hSbdd haS, csSup_le ⟨a, haS⟩ fun _ h ↦ h.1.2⟩
  have ht₀_S : t₀ ∈ S := (((continuousOn_const.sub (hulip.1.comp (hγ.continuousOn.mono ht₀_01)
    fun t ht ↦ hγΩ t (ht₀_01 ht))).sub ((continuousOn_id.sub continuousOn_const).mul
    continuousOn_const)).preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic).csSup_mem
    ⟨a, haS⟩ hSbdd
  refine (le_antisymm ht₀_ab.2 <| by_contra fun hlt ↦ ?_) ▸ sub_nonpos.1 ht₀_S.2
  obtain ⟨ρ, hρ, _, hρ_lip⟩ := hulip.2 (γ t₀) (hγΩ t₀ (ht₀_01 ht₀_ab))
  obtain ⟨δ, hδ, hδ_ball⟩ := continuousWithinAt_iff.1 (hγ.continuousOn t₀ (ht₀_01 ht₀_ab)) ρ hρ
  set t₁ := min b (t₀ + δ / 2); have ht₀₁ : t₀ < t₁ := lt_min (not_le.1 hlt) (by linarith)
  have ht₁_ab : t₁ ∈ Icc a b := ⟨ht₀_ab.1.trans ht₀₁.le, min_le_left _ _⟩
  have hdist := hγ.dist_eq t₀ (ht₀_01 ht₀_ab) t₁ (ht₀_01 ht₁_ab)
  rw [abs_of_nonpos (sub_nonpos.2 ht₀₁.le), neg_sub] at hdist
  have hsub := lip1_sub_le' hρ_lip (mem_ball_self hρ) (hδ_ball (ht₀_01 ht₁_ab) <| by
    rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.2 ht₀₁.le)]
    linarith [min_le_right b (t₀ + δ / 2)])
  exact (le_csSup hSbdd ⟨ht₁_ab, by linarith [sub_nonpos.1 ht₀_S.2]⟩).not_gt ht₀₁

private lemma isMetricViscositySolutionOn_of_ball_data {Y : Type*} [MetricSpace Y]
    [CompleteSpace Y] [TauCeti.IsLengthSpace Y] {u : Y → ℝ} {Ω : Set Y} (hΩ : IsOpen Ω)
    (h : ∀ y₀ ∈ Ω, ∃ R > 0, ball y₀ R ⊆ Ω ∧ LipschitzOnWith 1 u (ball y₀ R) ∧
      ∀ r ∈ Ioo 0 R, (sphere y₀ r).Nonempty ∧ ∀ ε > 0, ∃ x ∈ sphere y₀ r,
        u x + dist x y₀ < u y₀ + ε) : IsMetricViscositySolutionOn u Ω :=
  (isMetricViscositySolutionOn_iff_locally_1lip_and_sphere hΩ).2 ⟨⟨fun y hy ↦
    let ⟨_, hr, _, hl, _⟩ := h y hy
    (hl.continuousOn.continuousAt (ball_mem_nhds y hr)).continuousWithinAt,
    fun y hy ↦ let ⟨R, hR, hs, hl, _⟩ := h y hy; ⟨R, hR, hs, hl⟩⟩, fun y₀ hy₀ ↦ by
    obtain ⟨R, hR, hR_sub, hlip, hsph⟩ := h y₀ hy₀; refine ⟨R, hR, hR_sub, fun r hr ↦ ?_⟩
    obtain ⟨hne, hlt⟩ := hsph r hr; have hlip_cl := hlip.mono (closedBall_subset_ball hr.2)
    have := hne.to_subtype; exact ⟨hne, le_antisymm (le_ciInf fun _ ↦ sphere_add_dist_le' hr.1.le
      hlip_cl) (le_of_forall_pos_le_add fun ε hε ↦ let ⟨x, hx, hxt⟩ := hlt ε hε; (ciInf_le
      (bddBelow_sphere_add_dist' hr.1.le hlip_cl) ⟨x, hx⟩).trans hxt.le)⟩⟩

end SharedHelpers

/-! ### Part 1: Pointwise Infimum of Metric Viscosity Solutions (Prop. L585) -/
section InfimumStability

/-- The pointwise infimum of a nonempty family of metric viscosity solutions on an open set `Ω`
is a metric viscosity solution on `Ω`, provided it is finite on `Ω` (`Prop L585`). -/
theorem isMetricViscositySolutionOn_iInf {Y : Type*} [MetricSpace Y] [CompleteSpace Y]
    [TauCeti.IsLengthSpace Y] {Ω : Set Y} (hΩ : IsOpen Ω) {S : Set (Y → ℝ)} (hSne : S.Nonempty)
    (hS : ∀ f ∈ S, IsMetricViscositySolutionOn f Ω)
    (hbdd : ∀ y ∈ Ω, BddBelow ((fun f ↦ f y) '' S)) {u : Y → ℝ}
    (hu : ∀ y ∈ Ω, u y = ⨅ f : S, f.1 y) : IsMetricViscositySolutionOn u Ω := by
  have := hSne.to_subtype; have hbdd_r {y} (hy : y ∈ Ω) : BddBelow (range fun f : S ↦ f.1 y) :=
    image_eq_range (fun f ↦ f y) S ▸ hbdd y hy
  refine isMetricViscositySolutionOn_of_ball_data hΩ fun y₀ hy₀ ↦ ?_
  obtain ⟨R, hR, h3R, hR_sub⟩ := visc_ball_setup hΩ hy₀; obtain ⟨f₀, hf₀⟩ := hSne
  have hf_lip (f : S) := lipschitzOnWith_one_ball_of_visc (hS f.1 f.2) h3R
  obtain ⟨R₁, hR₁, hR₁_lt, hsph⟩ := exists_radius_sphere_nonempty hR ((hS f₀ hf₀).2 y₀ hy₀)
  have hR₁_sub := ball_subset_ball hR₁_lt.le (x := y₀); have hR₁Ω := hR₁_sub.trans hR_sub
  refine ⟨R₁, hR₁, hR₁Ω, lip1_of_sub_le fun p hp q hq ↦ le_of_forall_pos_le_add fun ε hε ↦ ?_,
    fun r hr ↦ ⟨hsph r hr, fun ε hε ↦ ?_⟩⟩
  · obtain ⟨f, hf⟩ := exists_lt_of_ciInf_lt (lt_add_of_pos_right (⨅ g : S, g.1 q) hε)
    linarith [hf, hu q (hR₁Ω hq), lip1_sub_le' (hf_lip f) (hR₁_sub hp) (hR₁_sub hq),
      hu p (hR₁Ω hp) ▸ ciInf_le (hbdd_r (hR₁Ω hp)) f]
  · have hcl : closedBall y₀ r ⊆ ball y₀ R := closedBall_subset_ball (hr.2.trans hR₁_lt)
    obtain ⟨f, hf⟩ := exists_lt_of_ciInf_lt (lt_add_of_pos_right (⨅ g : S, g.1 y₀) (half_pos hε))
    have := (hsph r hr).to_subtype; obtain ⟨x, hx⟩ := exists_lt_of_ciInf_lt (lt_add_of_pos_right
      (⨅ x : sphere y₀ r, f.1 x.1 + dist x.1 y₀) (half_pos hε))
    have hxΩ := hR_sub (hcl (sphere_subset_closedBall x.2)); refine ⟨x.1, x.2, ?_⟩
    linarith [hf, hu y₀ hy₀, hx, eq_iInf_sphere_of_closedBall (hS f.1 f.2) hr.1 (hcl.trans hR_sub)
      ((hf_lip f).mono hcl) (hsph r hr), hu x.1 hxΩ ▸ ciInf_le (hbdd_r hxΩ) f]

end InfimumStability

/-! ### Part 2: Global Slope Characterization on Bounded Open Sets (Prop. \ref{slope1}) -/
section GlobalSlope

/-- A function with global slope `1` at every point of `Ω` is `1`-Lipschitz on `Ω`. -/
theorem lipschitzOnWith_one_of_forall_globalSlopeOn_eq_one {Y : Type*} [PseudoMetricSpace Y]
    {u : Y → ℝ} {Ω : Set Y} (hslope : ∀ y ∈ Ω, globalSlopeOn u Ω y = 1) :
    LipschitzOnWith 1 u Ω := by
  refine lip1_of_sub_le fun p hp q hq ↦ ?_; by_cases hpq : p = q; · subst hpq; simp
  rw [← ENNReal.ofReal_le_ofReal_iff dist_nonneg, ← edist_dist]
  simpa using (ENNReal.div_le_iff_le_mul (Or.inr ENNReal.one_ne_top) (Or.inl (edist_ne_top p q))).1
    ((globalSlopeOn_eq_one_iff.1 (hslope p hp) ▸ ennrealGlobalSlopeOn_def u Ω p).symm ▸
      le_biSup (fun x ↦ ENNReal.ofReal (u p - u x) / edist p x) ⟨hq, Ne.symm hpq⟩)

/-- On a bounded open subset of a length space, `globalSlopeOn u Ω = 1` implies `u` is a metric
viscosity solution (`Prop \ref{slope1}`, backward direction). -/
theorem isMetricViscositySolutionOn_of_forall_globalSlopeOn_eq_one {Y : Type*} [MetricSpace Y]
    [TauCeti.IsLengthSpace Y] {u : Y → ℝ} {Ω : Set Y} (hΩ : IsOpen Ω)
    (hbdd : Bornology.IsBounded Ω) (hslope : ∀ y ∈ Ω, globalSlopeOn u Ω y = 1) :
    IsMetricViscositySolutionOn u Ω := by
  have hulip := lipschitzOnWith_one_of_forall_globalSlopeOn_eq_one hslope
  refine ⟨(locallyLipschitzWithOneOn_of_lipschitzOnWith hΩ hulip).locallyLipschitzOn,
    fun y hy ↦ le_antisymm ?_ ?_⟩
  · let ⟨r, hr, hsub⟩ := isOpen_iff.1 hΩ y hy; exact ennrealLocalSlopeOn_le_of_lipschitzOnWith
      (hulip.mono hsub) (nhdsWithin_le_nhds (ball_mem_nhds y hr)) (mem_ball_self hr)
  · by_contra hlt; obtain ⟨δ, hδ0, hδ1, r₀, _, hloc_le⟩ :=
      exists_ball_slope_lt_of_ennrealLocalSlopeOn_lt_one (not_le.1 hlt)
    obtain ⟨ρ, _, hball_sub⟩ := isOpen_iff.1 hΩ y hy; set r := min ρ r₀ / 3
    have hr : 0 < r := by positivity
    have h2r : ball y (2 * r) ⊆ ball y (min ρ r₀) :=
      ball_subset_ball (by dsimp [r] at hr ⊢; linarith)
    have h2r_sub : ball y (2 * r) ⊆ Ω :=
      h2r.trans ((ball_subset_ball (min_le_left _ _)).trans hball_sub)
    have h2r_r₀ : ball y (2 * r) ⊆ ball y r₀ := h2r.trans (ball_subset_ball (min_le_right _ _))
    obtain ⟨R, hR⟩ := hbdd.subset_closedBall y; set K := max R r; set ε := δ * r / (4 * K)
    have hK_pos : 0 < K := hr.trans_le (le_max_right _ _)
    have hε_lt : ε < δ := (div_lt_iff₀ (by positivity)).2 (by nlinarith [le_max_right R r])
    obtain ⟨x_star, ⟨hxΩ, hxy⟩, hq_star⟩ : ∃ x ∈ Ω \ {y},
        ENNReal.ofReal (1 - ε) < ENNReal.ofReal (u y - u x) / edist y x := by
      simpa only [ennrealGlobalSlopeOn_def, lt_iSup_iff, exists_prop] using
        (globalSlopeOn_eq_one_iff.1 (hslope y hy) ▸ ENNReal.ofReal_one ▸
          (ENNReal.ofReal_lt_ofReal_iff one_pos).2 (sub_lt_self 1 (by positivity)) :
          ENNReal.ofReal (1 - ε) < ennrealGlobalSlopeOn u Ω y)
    have hd_star : 0 < dist y x_star := dist_pos.2 (Ne.symm hxy)
    rw [edist_dist, ← ENNReal.ofReal_div_of_pos hd_star, ENNReal.ofReal_lt_ofReal_iff_of_nonneg
      (by linarith [hε_lt, hδ1]), lt_div_iff₀ hd_star] at hq_star
    have h2r_le : 2 * r ≤ dist y x_star := by_contra fun hlt2 ↦ by
      have := hloc_le x_star ⟨h2r_r₀ (mem_ball.2 (dist_comm y x_star ▸ not_le.1 hlt2)), hxΩ, hxy⟩
      nlinarith [mul_lt_mul_of_pos_right hε_lt hd_star]
    have hK_mul : ε * dist y x_star ≤ δ * r / 4 := (mul_le_mul_of_nonneg_left ((dist_comm y x_star
      ▸ mem_closedBall.1 (hR hxΩ)).trans (le_max_left R r)) (by positivity)).trans_eq
      (by dsimp [ε, K]; field_simp)
    obtain ⟨γ, hγ, hlen⟩ := IsLengthSpace.exists_eVariationOn_lt_ofReal
      (by linarith [mul_pos hδ0 hr] : dist y x_star < dist y x_star + δ * r / 2)
    obtain ⟨t, ht, ht_sph⟩ := exists_mem_sphere_of_continuousOn zero_le_one hγ.continuousOn
      hγ.source hγ.target hr.le (by linarith)
    have hlt_len := ((add_le_add (hγ.source ▸ eVariationOn.edist_le γ (left_mem_Icc.2 ht.1)
      (right_mem_Icc.2 ht.1)) (hγ.target ▸ eVariationOn.edist_le γ (left_mem_Icc.2 ht.2)
      (right_mem_Icc.2 ht.2))).trans_eq <| by
        simpa using eVariationOn.Icc_add_Icc γ ht.1 ht.2 (mem_univ t)).trans_lt hlen
    rw [edist_dist, edist_dist, ← ENNReal.ofReal_add dist_nonneg dist_nonneg,
      ENNReal.ofReal_lt_ofReal_iff (by positivity)] at hlt_len
    have hγt_2r : γ t ∈ ball y (2 * r) := mem_ball.2 (by rw [mem_sphere.1 ht_sph]; linarith)
    have hsub1 := hloc_le (γ t) ⟨h2r_r₀ hγt_2r, h2r_sub hγt_2r,
      fun heq ↦ hr.ne (by simpa [mem_singleton_iff.1 heq] using mem_sphere.1 ht_sph)⟩
    rw [dist_comm y (γ t)] at hsub1 hlt_len; rw [mem_sphere.1 ht_sph, sub_mul, one_mul] at hsub1
    rw [sub_mul, one_mul] at hq_star
    linarith [mem_sphere.1 ht_sph, mul_pos hδ0 hr, lip1_sub_le' hulip (h2r_sub hγt_2r) hxΩ]

/-- On a bounded open subset of a length space, `u` is a `1`-Lipschitz metric viscosity solution
if and only if `u` is continuous on `Ω` and `globalSlopeOn u Ω = 1` on `Ω` (`Prop \ref{slope1}`,
repaired for possibly disconnected `Ω`). -/
theorem isMetricViscositySolutionOn_and_lipschitzOnWith_iff_globalSlopeOn {Y : Type*}
    [MetricSpace Y] [TauCeti.IsLengthSpace Y] {u : Y → ℝ} {Ω : Set Y} (hΩ : IsOpen Ω)
    (hbdd : Bornology.IsBounded Ω) :
    (IsMetricViscositySolutionOn u Ω ∧ LipschitzOnWith 1 u Ω) ↔
      ContinuousOn u Ω ∧ ∀ y ∈ Ω, globalSlopeOn u Ω y = 1 :=
  ⟨fun ⟨hvis, hulip⟩ ↦ ⟨hvis.continuousOn, fun y hy ↦ globalSlopeOn_eq_one_iff.2 (le_antisymm
    (ennrealGlobalSlopeOn_le_of_lipschitzOnWith hulip hy)
    (hvis.2 y hy ▸ ennrealLocalSlopeOn_le_ennrealGlobalSlopeOn u Ω y))⟩, fun ⟨_, hs⟩ ↦
    ⟨isMetricViscositySolutionOn_of_forall_globalSlopeOn_eq_one hΩ hbdd hs,
      lipschitzOnWith_one_of_forall_globalSlopeOn_eq_one hs⟩⟩

/-- For a `1`-Lipschitz function on a bounded open subset of a length space, being a metric
viscosity solution is equivalent to `globalSlopeOn u Ω = 1` on `Ω`. -/
theorem isMetricViscositySolutionOn_iff_globalSlopeOn_of_lipschitz {Y : Type*} [MetricSpace Y]
    [TauCeti.IsLengthSpace Y] {u : Y → ℝ} {Ω : Set Y} (hΩ : IsOpen Ω)
    (hbdd : Bornology.IsBounded Ω) (hulip : LipschitzOnWith 1 u Ω) :
    IsMetricViscositySolutionOn u Ω ↔ ∀ y ∈ Ω, globalSlopeOn u Ω y = 1 := by
  simpa [hulip, hulip.continuousOn] using
    isMetricViscositySolutionOn_and_lipschitzOnWith_iff_globalSlopeOn (u := u) hΩ hbdd

end GlobalSlope

/-! ### Part 3: Stability under Locally Uniform Convergence (Prop. L727) -/
section Stability

/-- Metric viscosity solutions on an open subset of a complete length space are stable under
locally uniform convergence (`Prop L727`). -/
theorem isMetricViscositySolutionOn_of_tendstoLocallyUniformly {Y : Type*} [MetricSpace Y]
    [CompleteSpace Y] [TauCeti.IsLengthSpace Y] {Ω : Set Y} (hΩ : IsOpen Ω) {u_n : ℕ → Y → ℝ}
    {u : Y → ℝ} (hu_n : ∀ n, IsMetricViscositySolutionOn (u_n n) Ω) (hconv : ∀ y ∈ Ω, ∃ r > 0,
      Metric.ball y r ⊆ Ω ∧ TendstoUniformlyOn u_n u atTop (Metric.ball y r)) :
    IsMetricViscositySolutionOn u Ω := by
  refine isMetricViscositySolutionOn_of_ball_data hΩ fun y₀ hy₀ ↦ ?_
  obtain ⟨r₀, hr₀, hr₀_sub, hlim⟩ := hconv y₀ hy₀; set R := r₀ / 3; have hR : 0 < R := by positivity
  have h3R : ball y₀ (3 * R) ⊆ Ω := (show 3 * R = r₀ by dsimp [R]; ring) ▸ hr₀_sub
  have hR_r₀ : ball y₀ R ⊆ ball y₀ r₀ := ball_subset_ball (by dsimp [R]; linarith)
  obtain ⟨R₁, hR₁, hR₁_lt, hsph⟩ := exists_radius_sphere_nonempty hR ((hu_n 0).2 y₀ hy₀)
  have hR₁_R : ball y₀ R₁ ⊆ ball y₀ R := ball_subset_ball hR₁_lt.le
  refine ⟨R₁, hR₁, (hR₁_R.trans hR_r₀).trans hr₀_sub, (lipschitzOn_ball_of_tendsto hu_n h3R
    fun y hy ↦ hlim.tendsto_at (hR_r₀ hy)).mono hR₁_R, fun r hr ↦ ⟨hsph r hr, fun ε hε ↦ ?_⟩⟩
  have hcl : closedBall y₀ r ⊆ ball y₀ R := closedBall_subset_ball (hr.2.trans hR₁_lt)
  obtain ⟨N, hN⟩ := (tendstoUniformlyOn_iff.1 hlim (ε / 3) (by positivity)).exists
  have := (hsph r hr).to_subtype
  have hN_sph := eq_iInf_sphere_of_closedBall (hu_n N) hr.1 ((hcl.trans hR_r₀).trans hr₀_sub)
    ((lipschitzOnWith_one_ball_of_visc (hu_n N) h3R).mono hcl) (hsph r hr)
  obtain ⟨x, hx_lt⟩ := exists_lt_of_ciInf_lt
    (hN_sph ▸ lt_add_of_pos_right (u_n N y₀) (by positivity : 0 < ε / 3))
  have hux := hN x.1 (hR_r₀ (hcl (sphere_subset_closedBall x.2)))
  have huy := hN y₀ (mem_ball_self hr₀); rw [Real.dist_eq, abs_lt] at hux huy
  exact ⟨x.1, x.2, by linarith⟩

end Stability

/-! ### Part 4: Locally Compact Attainment, Strong Viscosity & `(CS)` (L506, L667, L810) -/
section LocallyCompact

/-- On a proper length space, a metric viscosity solution on an open set `Ω` attains the
sphere-infimum equality on every closed ball `closedBall y₀ r ⊆ Ω` (`L506`, `L667`). -/
theorem exists_mem_sphere_eq_of_isMetricViscositySolutionOn_of_properSpace {Y : Type*}
    [MetricSpace Y] [ProperSpace Y] [TauCeti.IsLengthSpace Y] {u : Y → ℝ} {Ω : Set Y}
    (hΩ : IsOpen Ω) (hu : IsMetricViscositySolutionOn u Ω) {y₀ : Y} {r : ℝ} (hr : 0 < r)
    (hsub : Metric.closedBall y₀ r ⊆ Ω) : ∃ y ∈ Metric.sphere y₀ r, u y₀ - u y = dist y₀ y := by
  have hex_eps (n : ℕ) : ∃ y ∈ sphere y₀ r, u y₀ - u y ≥ (1 - 1 / ((n : ℝ) + 2)) * r := by
    set ε : ℝ := 1 / ((n : ℝ) + 2); have hε0 : 0 < ε := by positivity
    have hε1 : ε < 1 := (div_lt_one (by positivity)).2 (by linarith [Nat.cast_nonneg (α := ℝ) n])
    obtain ⟨xs, hxs_mem, hxs_min⟩ := (isCompact_closedBall y₀ r).exists_isMinOn ⟨y₀,
      mem_closedBall_self hr.le⟩ ((hu.continuousOn.mono hsub).add (continuousOn_const.mul
        (continuous_const.dist continuous_id).continuousOn))
    have hxs_sph : xs ∈ sphere y₀ r := mem_sphere.2 <| le_antisymm (mem_closedBall.1 hxs_mem) <|
      by_contra fun hlt ↦ (lt_of_le_of_lt (by
        rw [ennrealLocalSlopeOn_def]; refine limsup_le_of_le (h := ?_)
        filter_upwards [nhdsWithin_le_nhds (isOpen_ball.mem_nhds
          (mem_ball.2 (not_le.1 hlt)))] with w hw
        have hmin : u xs + (1 - ε) * dist y₀ xs ≤ u w + (1 - ε) * dist y₀ w :=
          hxs_min (ball_subset_closedBall hw)
        rw [edist_dist]; exact ENNReal.div_le_of_le_mul <| by
          rw [← ENNReal.ofReal_mul (by linarith)]
          exact ENNReal.ofReal_le_ofReal (by nlinarith [dist_triangle y₀ xs w])
        : ennrealLocalSlopeOn u Ω xs ≤ ENNReal.ofReal (1 - ε))
        (ENNReal.ofReal_one ▸ (ENNReal.ofReal_lt_ofReal_iff one_pos).2 (by linarith))).ne
        (hu.2 xs (hsub hxs_mem))
    have hmin_y₀ : u xs + (1 - ε) * dist y₀ xs ≤ u y₀ + (1 - ε) * dist y₀ y₀ :=
      hxs_min (mem_closedBall_self hr.le)
    rw [dist_comm y₀ xs, mem_sphere.1 hxs_sph, dist_self, mul_zero, add_zero] at hmin_y₀
    exact ⟨xs, hxs_sph, by linarith⟩
  choose y hy_sph hy_ineq using hex_eps
  obtain ⟨y₁, hy₁_sph, φ, hφ, hlim⟩ := ((isCompact_closedBall y₀ r).of_isClosed_subset
    isClosed_sphere sphere_subset_closedBall).tendsto_subseq hy_sph
  have hge := le_of_tendsto_of_tendsto (by simpa [one_div] using ((tendsto_const_nhds
    (x := (1 : ℝ))).sub (tendsto_atTop_add_const_right atTop 2 (tendsto_natCast_atTop_atTop.comp
      hφ.tendsto_atTop)).inv_tendsto_atTop).mul_const r) (tendsto_const_nhds.sub
    ((hu.continuousOn.continuousAt (hΩ.mem_nhds (hsub (sphere_subset_closedBall
      hy₁_sph)))).tendsto.comp hlim)) (Eventually.of_forall fun k ↦ hy_ineq (φ k))
  obtain ⟨γ, hγ⟩ :=
    (IsLengthSpace.isGeodesicSpace_of_properSpace (X := Y)).exists_isGeodesicSegment y₀ y₁
  have hdy₁ : dist y₀ y₁ = r := dist_comm y₀ y₁ ▸ mem_sphere.1 hy₁_sph
  have hle := sub_le_dist_along_geodesic (locallyLipschitzWithOneOn_of_ennrealLocalSlopeOn_le hΩ
    hu.continuousOn fun x hx ↦ (hu.2 x hx).le) hγ (fun t ht ↦ hsub (mem_closedBall.2 (by
      rw [dist_comm, hγ.dist_source_apply ht, hdy₁]; exact mul_le_of_le_one_left hr.le ht.2)))
    (left_mem_Icc.2 zero_le_one) (right_mem_Icc.2 zero_le_one) zero_le_one
  rw [hγ.source, hγ.target, sub_zero, one_mul, hdy₁] at hle
  exact ⟨y₁, hy₁_sph, hdy₁ ▸ le_antisymm hle hge⟩

/-- Locally compact version of
`exists_mem_sphere_eq_of_isMetricViscositySolutionOn_of_properSpace`. -/
theorem exists_mem_sphere_eq_of_isMetricViscositySolutionOn_of_locallyCompactSpace {Y : Type*}
    [MetricSpace Y] [CompleteSpace Y] [LocallyCompactSpace Y] [TauCeti.IsLengthSpace Y]
    {u : Y → ℝ} {Ω : Set Y} (hΩ : IsOpen Ω) (hu : IsMetricViscositySolutionOn u Ω) {y₀ : Y}
    {r : ℝ} (hr : 0 < r) (hsub : Metric.closedBall y₀ r ⊆ Ω) :
    ∃ y ∈ Metric.sphere y₀ r, u y₀ - u y = dist y₀ y :=
  have := IsLengthSpace.properSpace_of_locallyCompactSpace (X := Y)
  exists_mem_sphere_eq_of_isMetricViscositySolutionOn_of_properSpace hΩ hu hr hsub

/-- Metric viscosity solutions on an open subset of a complete locally compact length space are
stable under pointwise convergence (`L667–679`). -/
theorem isMetricViscositySolutionOn_of_tendsto_locallyCompactSpace {Y : Type*} [MetricSpace Y]
    [CompleteSpace Y] [LocallyCompactSpace Y] [TauCeti.IsLengthSpace Y] {Ω : Set Y}
    (hΩ : IsOpen Ω) {u_n : ℕ → Y → ℝ} {u : Y → ℝ}
    (hu_n : ∀ n, IsMetricViscositySolutionOn (u_n n) Ω)
    (hconv : ∀ y ∈ Ω, Tendsto (fun n ↦ u_n n y) atTop (𝓝 (u y))) :
    IsMetricViscositySolutionOn u Ω := by
  have := IsLengthSpace.properSpace_of_locallyCompactSpace (X := Y)
  refine isMetricViscositySolutionOn_of_ball_data hΩ fun y₀ hy₀ ↦ ?_
  obtain ⟨R, hR, h3R, hR_sub⟩ := visc_ball_setup hΩ hy₀
  have hR2 : ball y₀ (R / 2) ⊆ ball y₀ R := ball_subset_ball (half_lt_self hR).le
  refine ⟨R / 2, half_pos hR, hR2.trans hR_sub, (lipschitzOn_ball_of_tendsto hu_n h3R
    fun y hy ↦ hconv y (hR_sub hy)).mono hR2, fun r hr ↦ ?_⟩
  have hcl := closedBall_subset_ball (hr.2.trans (half_lt_self hR)) (x := y₀)
  choose y hy_sph hy_eq using fun n ↦
    exists_mem_sphere_eq_of_isMetricViscositySolutionOn_of_properSpace hΩ (hu_n n) hr.1
      (hcl.trans hR_sub)
  obtain ⟨y₁, hy₁_sph, φ, hφ, hlim⟩ := ((isCompact_closedBall y₀ r).of_isClosed_subset
    isClosed_sphere sphere_subset_closedBall).tendsto_subseq hy_sph
  have hdiff_lim : Tendsto (fun k ↦ u_n (φ k) y₀ - u_n (φ k) y₁) atTop (𝓝 r) := by
    simpa using ((tendsto_const_nhds (x := r)).add (squeeze_zero_norm (fun k ↦ by
      rw [Real.norm_eq_abs, ← Real.dist_eq]; simpa using (lipschitzOnWith_one_ball_of_visc
        (hu_n (φ k)) h3R).dist_le_mul _ (hcl (sphere_subset_closedBall (hy_sph (φ k)))) y₁
        (hcl (sphere_subset_closedBall hy₁_sph))) (tendsto_iff_dist_tendsto_zero.1 hlim))).congr
      (fun k ↦ by rw [← mem_sphere.1 (hy_sph (φ k)), dist_comm, ← hy_eq (φ k)]; ring)
  have hu_diff : u y₀ - u y₁ = r := tendsto_nhds_unique (((hconv y₀ hy₀).comp hφ.tendsto_atTop).sub
    ((hconv y₁ (hR_sub (hcl (sphere_subset_closedBall hy₁_sph)))).comp hφ.tendsto_atTop)) hdiff_lim
  exact ⟨⟨y 0, hy_sph 0⟩, fun ε hε ↦ ⟨y₁, hy₁_sph, by rw [mem_sphere.1 hy₁_sph]; linarith⟩⟩

/-- On a complete locally compact length space, every metric viscosity solution on an open set `Ω`
is a strong metric viscosity solution (`L506`). -/
theorem isStrongMetricViscositySolutionOn_of_locallyCompactSpace {Y : Type*} [MetricSpace Y]
    [CompleteSpace Y] [LocallyCompactSpace Y] [TauCeti.IsLengthSpace Y] {u : Y → ℝ} {Ω : Set Y}
    (hΩ : IsOpen Ω) (hu : IsMetricViscositySolutionOn u Ω) :
    IsStrongMetricViscositySolutionOn u Ω := by
  have := IsLengthSpace.properSpace_of_locallyCompactSpace (X := Y); refine ⟨hu, fun y₀ hy₀ ↦ ?_⟩
  obtain ⟨R, hR, h3R, hR_sub⟩ := visc_ball_setup hΩ hy₀; set r := R / 2
  have hr : 0 < r := half_pos hR
  have hcl_ball := closedBall_subset_ball (half_lt_self hR) (x := y₀)
  obtain ⟨y₁, hy₁_sph, hy₁_eq⟩ := exists_mem_sphere_eq_of_isMetricViscositySolutionOn_of_properSpace
    hΩ hu hr (hcl_ball.trans hR_sub)
  have hdy₁ : dist y₀ y₁ = r := dist_comm y₀ y₁ ▸ mem_sphere.1 hy₁_sph
  obtain ⟨γ₀, hγ₀⟩ :=
    (IsLengthSpace.isGeodesicSpace_of_properSpace (X := Y)).exists_isGeodesicSegment y₀ y₁
  let γ : ℝ → Y := fun t ↦ γ₀ (t / dist y₀ y₁)
  have hγ_geo := isUnitSpeedGeodesic_of_isGeodesicSegment hγ₀
  have hγ_dist {s t} (hs : s ∈ Icc 0 r) (ht : t ∈ Icc 0 r) : dist (γ s) (γ t) = |s - t| :=
    hγ_geo.2.2 s (hdy₁ ▸ hs) t (hdy₁ ▸ ht)
  have hγ_lip : LipschitzOnWith 1 γ (Icc 0 r) := LipschitzOnWith.of_dist_le_mul fun s hs t ht ↦ by
    rw [hγ_dist hs ht, NNReal.coe_one, one_mul, Real.dist_eq]
  have hγ_cl {t} (ht : t ∈ Icc 0 r) : γ t ∈ closedBall y₀ r := mem_closedBall.2 <| by
    rw [dist_comm, ← hγ_geo.1, hγ_dist (left_mem_Icc.2 hr.le) ht, zero_sub, abs_neg,
      abs_of_nonneg ht.1]
    exact ht.2
  have hγ_sub {a b} (ha : a ∈ Icc 0 r) (hb : b ∈ Icc 0 r) (hab : a ≤ b) :
      u (γ a) - u (γ b) ≤ b - a := (lip1_sub_le' ((lipschitzOnWith_one_ball_of_visc hu h3R).mono
    hcl_ball) (hγ_cl ha) (hγ_cl hb)).trans_eq
    (by rw [hγ_dist ha hb, abs_of_nonpos (sub_nonpos.2 hab), neg_sub])
  refine ⟨r, hr, γ, hγ_geo.1, fun t ht ↦ hR_sub (hcl_ball (hγ_cl ht)),
    ⟨⟨ordConnected_Icc, ⟨0, left_mem_Icc.2 hr.le, r, right_mem_Icc.2 hr.le, hr.ne⟩,
      hγ_lip.continuousOn, fun a b hab ↦ ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.one_ne_top
        (by rw [show (fun t : ℝ ↦ t) = id from rfl, eVariationOn_id_Icc]; simp))
        ((hγ_lip.mono hab).comp_eVariationOn_le (mapsTo_id _)), ?_⟩, fun t₁ ht₁ t₂ ht₂ ht₁₂ ↦ ?_⟩⟩
  · rw [ae_restrict_iff' measurableSet_Icc]
    filter_upwards [volume.ae_ne (0 : ℝ), volume.ae_ne r] with t h0 hr' ht
    have ht' : t ∈ Ioo 0 r := ⟨lt_of_le_of_ne ht.1 h0.symm, lt_of_le_of_ne ht.2 hr'⟩
    rw [metricDerivative_eq_of_tendsto (Tendsto.congr' (by
      filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (isOpen_Ioo.mem_nhds ht')]
        with s hne hs
      rw [edist_dist, edist_dist, hγ_dist (Ioo_subset_Icc_self hs) (Ioo_subset_Icc_self ht'),
        Real.dist_eq, ENNReal.div_self (ENNReal.ofReal_pos.2 (abs_sub_pos.2 hne)).ne'
          ENNReal.ofReal_ne_top]) tendsto_const_nhds)]
    exact one_ne_zero
  · have h0r : u (γ 0) - u (γ r) = r := by
      rw [show γ 0 = y₀ from hγ_geo.1, show γ r = y₁ from hdy₁ ▸ hγ_geo.2.1]; exact hdy₁ ▸ hy₁_eq
    have h1 := hγ_sub (left_mem_Icc.2 hr.le) ht₁ ht₁.1; have h2 := hγ_sub ht₁ ht₂ ht₁₂
    have h3 := hγ_sub ht₂ (right_mem_Icc.2 hr.le) ht₂.2
    rw [show u (γ t₁) - u (γ t₂) = t₂ - t₁ by linarith, hγ_dist ht₂ ht₁,
      abs_of_nonneg (sub_nonneg.2 ht₁₂)]

/-- Global specialization: on a complete locally compact length space, every metric viscosity
solution is a strong metric viscosity solution. -/
theorem isStrongMetricViscositySolution_of_locallyCompactSpace {Y : Type*} [MetricSpace Y]
    [CompleteSpace Y] [LocallyCompactSpace Y] [TauCeti.IsLengthSpace Y] {u : Y → ℝ}
    (hu : IsMetricViscositySolution u) : IsStrongMetricViscositySolution u :=
  isStrongMetricViscositySolutionOn_of_locallyCompactSpace isOpen_univ hu

/-- Every diverging sequence in a complete locally compact length space satisfies the relative
compactness `(CS)` condition (`L810`). -/
theorem satisfiesRelCompactCSCondition_of_locallyCompactSpace {Y : Type*} [MetricSpace Y]
    [CompleteSpace Y] [LocallyCompactSpace Y] [TauCeti.IsLengthSpace Y] {y : ℕ → Y} {y₀ : Y}
    (hdiv : Tendsto (fun n ↦ dist y₀ (y n)) atTop atTop) : SatisfiesRelCompactCSCondition y := by
  have := IsLengthSpace.properSpace_of_locallyCompactSpace (X := Y)
  choose γ hγ using fun n ↦
    (IsLengthSpace.isGeodesicSpace_of_properSpace (X := Y)).exists_isGeodesicSegment y₀ (y n)
  have hμ (n : ℕ) := isUnitSpeedGeodesic_of_isGeodesicSegment (hγ n)
  exact ⟨1, y₀, _, one_pos, hdiv, hμ, hdiv.eventually_ge_atTop 1, (isCompact_closedBall y₀
    1).of_isClosed_subset isClosed_closure (isClosed_closedBall.closure_subset_iff.2 fun _ ⟨n, hn⟩
    ↦ hn ▸ by rw [mem_closedBall, dist_comm, (hμ n.1).dist_source_apply ⟨zero_le_one, n.2⟩])⟩

/-- Every diverging sequence in a complete locally compact length space satisfies the `(CS)`
condition (`L810`). -/
theorem satisfiesCSCondition_of_locallyCompactSpace {Y : Type*} [MetricSpace Y] [CompleteSpace Y]
    [LocallyCompactSpace Y] [TauCeti.IsLengthSpace Y] {y : ℕ → Y} {y₀ : Y}
    (hdiv : Tendsto (fun n ↦ dist y₀ (y n)) atTop atTop) : SatisfiesCSCondition y :=
  (satisfiesRelCompactCSCondition_of_locallyCompactSpace hdiv).satisfiesCSCondition

/-- On a complete locally compact unbounded length space, every `dl_C`-function is a metric
viscosity solution (`Remark L120`). -/
theorem IsDlCFunction.isMetricViscositySolution_of_locallyCompactSpace {Y : Type*} [MetricSpace Y]
    [CompleteSpace Y] [LocallyCompactSpace Y] [TauCeti.IsLengthSpace Y]
    (hunb : ¬ Bornology.IsBounded (Set.univ : Set Y)) {u : Y → ℝ} (hu : IsDlCFunction u) :
    IsMetricViscositySolution u := by
  have : ProperSpace Y := IsLengthSpace.properSpace_of_locallyCompactSpace
  have : IsGeodesicSpace Y := IsLengthSpace.isGeodesicSpace_of_properSpace
  have hulip := hu.lipschitzWith_one
  refine (isMetricViscositySolution_iff_lipschitzWith_and_sphere hunb).2
    ⟨hulip, fun y₀ ↦ ⟨1, one_pos, ?_⟩⟩
  have hne1 := nonempty_sphere_of_not_isBounded hunb y₀ zero_le_one
  have : Nonempty (sphere y₀ 1) := hne1.to_subtype
  refine le_antisymm (le_ciInf fun x ↦ ?_) ?_
  · linarith [lip1_sub_le' hulip.lipschitzOnWith (mem_univ y₀) (mem_univ x.1), dist_comm y₀ x.1]
  obtain ⟨H, c, hdivSets, hlim⟩ := hu
  choose z hzH hz_lt using fun n : ℕ ↦ (Metric.infDist_lt_iff (hdivSets.1 n)).1
    (lt_add_of_pos_right (Metric.infDist y₀ (H n)) (by positivity : 0 < 1 / ((n : ℝ) + 1)))
  choose γ hγ using fun n ↦ IsGeodesicSpace.exists_isGeodesicSegment y₀ (z n)
  let x : ℕ → Y := fun n ↦
    if 1 < Metric.infDist y₀ (H n) then γ n (1 / dist y₀ (z n)) else hne1.some
  have hx_sph (n : ℕ) : x n ∈ sphere y₀ 1 := by
    dsimp only [x]; split_ifs with hn
    · have hd : 1 < dist y₀ (z n) := hn.trans_le (Metric.infDist_le_dist_of_mem (hzH n))
      have ht : 1 / dist y₀ (z n) ∈ Icc (0 : ℝ) 1 :=
        ⟨by positivity, div_le_one_of_le₀ hd.le (by positivity)⟩
      rw [mem_sphere, dist_comm, (hγ n).dist_source_apply ht]
      exact div_mul_cancel₀ _ (by linarith)
    · exact hne1.some_mem
  obtain ⟨x₀, hx₀_sph, φ, hφ, hxlim⟩ := ((isCompact_closedBall y₀ 1).of_isClosed_subset
    isClosed_sphere sphere_subset_closedBall).tendsto_subseq hx_sph
  have hdx₀ : dist x₀ y₀ = 1 := mem_sphere.1 hx₀_sph
  have hineq : ∀ᶠ k in atTop, Metric.infDist x₀ (H (φ k)) - c (φ k) ≤
      dist x₀ (x (φ k)) + (Metric.infDist y₀ (H (φ k)) - c (φ k)) + 1 / ((φ k : ℝ) + 1) - 1 := by
    filter_upwards [((hdivSets.2.2 y₀).comp hφ.tendsto_atTop).eventually_gt_atTop 1] with k hk
    dsimp only [Function.comp_apply] at hk
    have hxk : x (φ k) = γ (φ k) (1 / dist y₀ (z (φ k))) := by
      dsimp only [x]; simp only [hk, ↓reduceIte]
    have hd : 1 < dist y₀ (z (φ k)) := hk.trans_le (Metric.infDist_le_dist_of_mem (hzH (φ k)))
    have ht : 1 / dist y₀ (z (φ k)) ∈ Icc (0 : ℝ) 1 :=
      ⟨by positivity, div_le_one_of_le₀ hd.le (by positivity)⟩
    have hdt : dist (x (φ k)) (z (φ k)) = dist y₀ (z (φ k)) - 1 := by
      rw [hxk, (hγ (φ k)).dist_apply_target ht, sub_mul, one_mul,
        div_mul_cancel₀ _ (by linarith)]
    have htri := Metric.infDist_le_infDist_add_dist (x := x₀) (y := x (φ k)) (s := H (φ k))
    have hinf_le : Metric.infDist (x (φ k)) (H (φ k)) ≤ dist (x (φ k)) (z (φ k)) :=
      Metric.infDist_le_dist_of_mem (hzH (φ k))
    linarith [hz_lt (φ k)]
  have hlim_dist : Tendsto (fun k ↦ dist x₀ (x (φ k))) atTop (𝓝 0) :=
    (by simpa only [dist_self] using (tendsto_const_nhds (x := x₀)).dist hxlim :
      Tendsto (fun k ↦ dist x₀ ((x ∘ φ) k)) atTop (𝓝 0))
  have hlim_rhs : Tendsto (fun k ↦ dist x₀ (x (φ k)) +
      (Metric.infDist y₀ (H (φ k)) - c (φ k)) + 1 / ((φ k : ℝ) + 1) - 1) atTop
      (𝓝 (0 + u y₀ + 0 - 1)) :=
    ((hlim_dist.add ((hlim y₀).comp hφ.tendsto_atTop)).add
      (tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ.tendsto_atTop)).sub tendsto_const_nhds
  have hu_le : u x₀ ≤ u y₀ - 1 := by
    have h1 := le_of_tendsto_of_tendsto ((hlim x₀).comp hφ.tendsto_atTop) hlim_rhs hineq
    linarith
  have hci := ciInf_le (bddBelow_sphere_add_dist' zero_le_one
    hulip.lipschitzOnWith) ⟨x₀, hx₀_sph⟩
  dsimp only at hci
  linarith

/-- On a complete locally compact unbounded length space, `dl_C`-functions coincide with
`dl_G`-functions (`Remark L120`). -/
theorem isDlCFunction_iff_isDlGFunction_of_locallyCompactSpace {Y : Type*} [MetricSpace Y]
    [CompleteSpace Y] [LocallyCompactSpace Y] [TauCeti.IsLengthSpace Y]
    (hunb : ¬ Bornology.IsBounded (Set.univ : Set Y)) (u : Y → ℝ) :
    IsDlCFunction u ↔ IsDlGFunction u :=
  ⟨fun h ↦ (isMetricViscositySolution_iff_isDlGFunction hunb u).1
    (h.isMetricViscositySolution_of_locallyCompactSpace hunb),
   fun h ↦ isDlCFunction_of_isDlGFunction hunb h⟩

end LocallyCompact

/-! ### Part 5: Classical Riemannian Eikonal Equivalence (`Corollary \ref{The1.7}`) -/
section RiemannianEikonal

section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I 1 M] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]

variable (I) in
/-- Classical Crandall–Lions viscosity solution of the Riemannian eikonal equation `‖∇u‖ = 1` on
an open subset `Ω ⊂ M` (`Corollary \ref{The1.7}`, Eq. `\eqref{eikonal}`). -/
def IsRiemannianEikonalViscositySolutionOn (u : M → ℝ) (Ω : Set M) : Prop :=
  ContinuousOn u Ω ∧ (∀ x₀ ∈ Ω, ∀ φ : M → ℝ, ContMDiffAt I 𝓘(ℝ) 1 φ x₀ →
    IsLocalMax (fun x ↦ u x - φ x) x₀ → ‖TauCeti.Manifold.mgradient I φ x₀‖ ≤ 1) ∧
    (∀ x₀ ∈ Ω, ∀ ψ : M → ℝ, ContMDiffAt I 𝓘(ℝ) 1 ψ x₀ →
      IsLocalMin (fun x ↦ u x - ψ x) x₀ → 1 ≤ ‖TauCeti.Manifold.mgradient I ψ x₀‖)

variable (I) in
/-- Definitional unfolding of `IsRiemannianEikonalViscositySolutionOn`. -/
theorem isRiemannianEikonalViscositySolutionOn_def (u : M → ℝ) (Ω : Set M) :
    IsRiemannianEikonalViscositySolutionOn I u Ω = (ContinuousOn u Ω ∧
      (∀ x₀ ∈ Ω, ∀ φ : M → ℝ, ContMDiffAt I 𝓘(ℝ) 1 φ x₀ →
        IsLocalMax (fun x ↦ u x - φ x) x₀ → ‖TauCeti.Manifold.mgradient I φ x₀‖ ≤ 1) ∧
      (∀ x₀ ∈ Ω, ∀ ψ : M → ℝ, ContMDiffAt I 𝓘(ℝ) 1 ψ x₀ →
        IsLocalMin (fun x ↦ u x - ψ x) x₀ → 1 ≤ ‖TauCeti.Manifold.mgradient I ψ x₀‖)) := rfl

/-- Any classical Riemannian eikonal viscosity solution is continuous on `Ω`. -/
theorem IsRiemannianEikonalViscositySolutionOn.continuousOn {u : M → ℝ} {Ω : Set M}
    (hu : IsRiemannianEikonalViscositySolutionOn I u Ω) : ContinuousOn u Ω := hu.1

omit [FiniteDimensional ℝ E] in
private lemma contRiem [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] :
    IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x) :=
  IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I) (n := ∞)

variable (I) in
/-- Global specialization linking `IsRiemannianEikonalViscositySolutionOn I u Set.univ` to
`Dynamics.IsStationaryHJSolution I (fun p : CotangentBundle I M ↦ ‖p.2‖) 1 u`. -/
theorem isRiemannianEikonalViscositySolutionOn_univ_iff (u : M → ℝ) :
    IsRiemannianEikonalViscositySolutionOn I u Set.univ ↔
      Dynamics.IsStationaryHJSolution I (fun p : CotangentBundle I M ↦ ‖p.2‖) 1 u := by
  simp only [isRiemannianEikonalViscositySolutionOn_def, Dynamics.isStationaryHJSolution_iff,
    Dynamics.isStationaryHJSubsolution_iff, Dynamics.isStationaryHJSupersolution_iff,
    continuousOn_univ, mem_univ, forall_true_left, norm_mgradient_eq_norm_mvfderiv]; tauto

end

private lemma hasFDerivAt_norm_sq_sub {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (q x : F) : HasFDerivAt (fun z ↦ ‖z - q‖ ^ 2) ((2 : ℝ) • innerSL ℝ (x - q)) x := by
  rw [two_smul ℝ, ← two_smul ℕ]; simpa [Function.comp_def] using
    (hasStrictFDerivAt_norm_sq (x - q)).hasFDerivAt.comp x ((hasFDerivAt_id x).sub_const q)

private lemma hasFDerivAt_sqrt_norm_sq_sub {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] (q x : F) {η : ℝ} (hη : η ≠ 0) : HasFDerivAt
    (fun z ↦ Real.sqrt (‖z - q‖ ^ 2 + η ^ 2))
    ((Real.sqrt (‖x - q‖ ^ 2 + η ^ 2))⁻¹ • innerSL ℝ (x - q)) x := by
  have hs : 0 < ‖x - q‖ ^ 2 + η ^ 2 := by positivity
  refine ((Real.hasStrictDerivAt_sqrt hs.ne').hasDerivAt.comp_hasFDerivAt x
    ((hasFDerivAt_norm_sq_sub q x).add_const (η ^ 2))).congr_fderiv
    (by ext w; simp [innerSL_apply_apply]; field_simp [(Real.sqrt_pos.2 hs).ne'])

private lemma slope_le_of_euclidean_subsol {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] {v : F → ℝ} {R K : ℝ} (hR : 0 < R)
    (hK : 0 < K) (hv_cont : ContinuousOn v (closedBall 0 R))
    (hv_sub : ∀ q ∈ ball 0 R, ∀ φ : F → ℝ, ContDiff ℝ 1 φ →
      IsLocalMax (fun z ↦ v z - φ z) q → ‖fderiv ℝ φ q‖ ≤ K) {K' : ℝ} (hK' : K < K') :
    ∃ M₀ > 0, ∀ q ∈ ball 0 (R / 4), v 0 - v q ≤ K' * ‖q‖ + M₀ * ‖q‖ ^ 2 := by
  obtain ⟨B, hB⟩ := (isCompact_closedBall (0 : F) R).bddAbove_image hv_cont.norm
  set B₀ := max B 0; set M₀ := 4 * (2 * B₀ + 1) / R ^ 2
  refine ⟨M₀, by dsimp [M₀]; positivity, fun q hq ↦ le_of_forall_pos_le_add fun ε hε ↦ ?_⟩
  have hK'0 := hK.trans hK'; have hd : 0 < K' ^ 2 - K ^ 2 := by nlinarith
  set C := K / Real.sqrt (K' ^ 2 - K ^ 2); have hC0 : 0 ≤ C := by positivity
  have hqR := ball_subset_closedBall (ball_subset_ball (by linarith : R / 4 ≤ R) hq)
  obtain ⟨δ, hδ, hvδ⟩ := continuousWithinAt_iff.1 (hv_cont.continuousWithinAt hqR)
    (ε / 2) (by positivity)
  set η := min (min (R / 4) (ε / (2 * K'))) (δ / (2 * (C + 1)))
  have hη : 0 < η := lt_min (lt_min (by positivity) (by positivity)) (by positivity)
  let φ : F → ℝ := fun z ↦ K' * Real.sqrt (‖z - q‖ ^ 2 + η ^ 2) + M₀ * ‖z - q‖ ^ 2
  have hs_cd : ContDiff ℝ 1 (fun z : F ↦ ‖z - q‖ ^ 2) :=
    (contDiff_norm_sq ℝ (E := F)).comp (contDiff_id.sub contDiff_const)
  have hφ_cd : ContDiff ℝ 1 φ := (contDiff_const.mul ((hs_cd.add contDiff_const).sqrt fun _ ↦
    (by positivity : 0 < _ + η ^ 2).ne')).add (contDiff_const.mul hs_cd)
  have hcb_big : closedBall q (R / 2) ⊆ ball 0 R := fun z hz ↦ mem_ball.2 (by
    rw [mem_closedBall, dist_eq_norm] at hz; rw [dist_eq_norm, sub_zero]
    linarith [mem_ball.1 hq, dist_zero_right q, sub_add_cancel z q ▸ norm_add_le (z - q) q])
  have hcb_sub := hcb_big.trans ball_subset_closedBall
  obtain ⟨xs, hxs_mem, hxs_max⟩ := (isCompact_closedBall q (R / 2)).exists_isMaxOn
    ⟨q, mem_closedBall_self (by positivity)⟩
    ((hv_cont.mono hcb_sub).sub hφ_cd.continuous.continuousOn)
  have hxs_ball : xs ∈ ball q (R / 2) := mem_ball.2 <| lt_of_le_of_ne (mem_closedBall.1 hxs_mem)
    fun heq ↦ by
      have hmax0 := hxs_max (mem_closedBall_self (by positivity)); rw [dist_eq_norm] at heq
      change v q - φ q ≤ v xs - φ xs at hmax0; simp only [φ, sub_self, norm_zero, zero_pow
        two_ne_zero, zero_add, Real.sqrt_sq hη.le, mul_zero, add_zero, heq] at hmax0
      rw [show M₀ * (R / 2) ^ 2 = 2 * B₀ + 1 by dsimp [M₀]; field_simp [hR.ne']; ring] at hmax0
      linarith [(abs_le.1 ((hB ⟨_, hqR, rfl⟩).trans (le_max_left _ 0))).1, (abs_le.1 ((hB ⟨_,
        hcb_sub hxs_mem, rfl⟩).trans (le_max_left _ 0))).2, mul_le_mul_of_nonneg_left
        (Real.le_sqrt_of_sq_le (le_add_of_nonneg_left (sq_nonneg (R / 2)) : η ^ 2 ≤ _)) hK'0.le]
  have hs : 0 < ‖xs - q‖ ^ 2 + η ^ 2 := by positivity
  have hgn := hv_sub xs (hcb_big hxs_mem) φ hφ_cd (mem_of_superset (isOpen_ball.mem_nhds hxs_ball)
    fun _ hz ↦ hxs_max (ball_subset_closedBall hz))
  rw [(((hasFDerivAt_sqrt_norm_sq_sub q xs hη.ne').const_mul K').fun_add ((hasFDerivAt_norm_sq_sub
    q xs).const_mul M₀)).fderiv, smul_smul, smul_smul, ← add_smul, norm_smul,
    Real.norm_of_nonneg (by positivity), innerSL_apply_norm] at hgn
  have hgn' : K' * ‖xs - q‖ ≤ K * Real.sqrt (‖xs - q‖ ^ 2 + η ^ 2) := (div_le_iff₀
    (Real.sqrt_pos.2 hs)).1 <| by
      rw [div_eq_mul_inv, mul_right_comm]
      exact (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity))
        (norm_nonneg _)).trans hgn
  have hxs_dist : ‖xs - q‖ ≤ C * η := le_of_pow_le_pow_left₀ two_ne_zero (mul_nonneg hC0 hη.le)
    (by have hsq := pow_le_pow_left₀ (by positivity) hgn' 2; rw [mul_pow, mul_pow, Real.sq_sqrt
      hs.le] at hsq; dsimp [C]; rw [mul_pow, div_pow, Real.sq_sqrt hd.le, div_mul_eq_mul_div,
      le_div_iff₀ hd]; linarith)
  have hdist_δ : dist xs q < δ := by
    have : C * (δ / (2 * (C + 1))) ≤ δ / 2 := by
      rw [mul_div_assoc', div_le_div_iff₀ (by positivity) two_pos]; nlinarith [hδ.le]
    rw [dist_eq_norm]; linarith [mul_le_mul_of_nonneg_left (min_le_right _ _ : η ≤ _) hC0]
  have hv0 : v 0 - φ 0 ≤ v xs - φ xs :=
    hxs_max (mem_closedBall.2 (by rw [dist_comm]; linarith [mem_ball.1 hq]))
  have hφ0 : φ 0 ≤ K' * ‖q‖ + K' * η + M₀ * ‖q‖ ^ 2 := by
    dsimp [φ]; rw [zero_sub, norm_neg]; linarith [mul_le_mul_of_nonneg_left (Real.sqrt_le_iff.2
      ⟨by positivity, by nlinarith [norm_nonneg q, hη.le]⟩ :
      Real.sqrt (‖q‖ ^ 2 + η ^ 2) ≤ ‖q‖ + η) hK'0.le]
  linarith [(abs_lt.1 (by simpa only [Real.dist_eq] using hvδ (hcb_sub hxs_mem) hdist_δ)).2,
    show K' * η ≤ ε / 2 from (mul_le_mul_of_nonneg_left ((min_le_left _ _).trans
      (min_le_right _ _)) hK'0.le).trans_eq (by field_simp [hK'0.ne']),
    show 0 ≤ φ xs by dsimp [φ]; positivity]

section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] [IsRiemannianManifold I M]

private lemma normalBall_eq_metricBall {x₀ : M} {U : Set (TangentSpace I x₀)} {r : ℝ} (hr : 0 < r)
    (hnorm : IsNormalDomain I M x₀ U) (hsub : ball 0 r ⊆ U) :
    riemannianExp I M x₀ '' ball 0 r = ball x₀ r := by
  rw [hnorm.image_riemannianExp_ball hsub]; ext y
  rw [Metric.mem_eball', mem_ball, edist_dist, dist_comm, ENNReal.ofReal_lt_ofReal_iff hr]

private lemma norm_riemannianLog_eq {x₀ y : M} {R : ℝ} (hn : IsNormalDomain I M x₀ (ball 0 R))
    (hy : y ∈ riemannianExp I M x₀ '' ball 0 R) :
    ‖riemannianLog I M x₀ (ball 0 R) y‖ = dist x₀ y :=
  (hn.dist_riemannianExp_eq_of_mem_ball Subset.rfl (riemannianLog_mem hy)).symm.trans
    (by rw [riemannianExp_riemannianLog hy])

private lemma riemannianEikonal_subsol_slope_le {u : M → ℝ} {Ω : Set M} (hΩ : IsOpen Ω)
    (hu_cont : ContinuousOn u Ω) (hu_sub : ∀ x₀ ∈ Ω, ∀ φ : M → ℝ, ContMDiffAt I 𝓘(ℝ) 1 φ x₀ →
      IsLocalMax (fun x ↦ u x - φ x) x₀ → ‖mgradient I φ x₀‖ ≤ 1)
    {x₀ : M} (hx₀ : x₀ ∈ Ω) : ennrealLocalSlopeOn u Ω x₀ ≤ 1 := by
  have : IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x) := contRiem
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
  have hε' : (0 : ℝ) < ε := hε; set c₀ := 1 + (ε : ℝ) / 3; set K' := 1 + 2 * (ε : ℝ) / 3
  have hc₀ : 1 < c₀ := lt_add_of_pos_right _ (by positivity)
  have hK' : c₀ < K' := by dsimp [c₀, K']; linarith
  obtain ⟨R₀, hR₀, hn₀, hbd_exp, _⟩ :=
    exists_isNormalDomain_ball_norm_mfderiv_bounds (I := I) x₀ hc₀
  obtain ⟨R₁, hR₁, hR₁_sub⟩ := isOpen_iff.1 hΩ x₀ hx₀; set R := min R₀ R₁
  have hR : 0 < R := lt_min hR₀ hR₁
  have hsub_R₀ : ball (0 : TangentSpace I x₀) R ⊆ ball 0 R₀ := ball_subset_ball (min_le_left _ _)
  have hn := hn₀.ball hsub_R₀ hR; have himg := normalBall_eq_metricBall hR hn Subset.rfl
  have hball_Ω : ball x₀ R ⊆ Ω := (ball_subset_ball (min_le_right _ _)).trans hR₁_sub
  have := VectorBundle.finiteDimensional ℝ E (TangentSpace I) x₀
  let v : TangentSpace I x₀ → ℝ := u ∘ riemannianExp I M x₀
  have hv_cont : ContinuousOn v (closedBall 0 (R / 2)) := (hu_cont.mono hball_Ω).comp
    ((continuousOn_riemannianExp x₀).mono ((closedBall_subset_ball (half_lt_self hR)).trans
      hn.subset_expDomain)) fun _ hq ↦
    himg ▸ mem_image_of_mem _ (closedBall_subset_ball (half_lt_self hR) hq)
  have hv_sub : ∀ q ∈ ball (0 : TangentSpace I x₀) (R / 2), ∀ φ : TangentSpace I x₀ → ℝ,
      ContDiff ℝ 1 φ → IsLocalMax (fun z ↦ v z - φ z) q → ‖fderiv ℝ φ q‖ ≤ c₀ := by
    intro q hq φ hφ hmax; have hqR := ball_subset_ball (half_lt_self hR).le hq
    set y := riemannianExp I M x₀ q; have hy_img := mem_image_of_mem (riemannianExp I M x₀) hqR
    let φ_M : M → ℝ := φ ∘ riemannianLog I M x₀ (ball 0 R)
    have hlog :=
      (hn.contMDiffOn_riemannianLog y hy_img).contMDiffAt (hn.isOpen_image.mem_nhds hy_img)
    have hφ_M := hφ.contMDiff.contMDiffAt.comp y (hlog.of_le (by simp))
    have ht : Tendsto (riemannianLog I M x₀ (ball 0 R)) (𝓝 y) (𝓝 q) := by
      simpa only [y, hn.riemannianLog_riemannianExp hqR] using hlog.continuousAt.tendsto
    have hmax_M : IsLocalMax (fun z ↦ u z - φ_M z) y := by
      filter_upwards [ht.eventually hmax, hn.isOpen_image.mem_nhds hy_img] with z hz hzi
      simpa only [v, φ_M, Function.comp_apply, riemannianExp_riemannianLog hzi, y,
        hn.riemannianLog_riemannianExp hqR] using hz
    have hgrad := hu_sub y (hball_Ω (himg ▸ hy_img)) φ_M hφ_M hmax_M
    rw [norm_mgradient_eq_norm_mvfderiv] at hgrad
    refine ContinuousLinearMap.opNorm_le_bound _ (zero_lt_one.trans hc₀).le fun w ↦ ?_
    have hgerm : φ =ᶠ[𝓝 q] φ_M ∘ riemannianExp I M x₀ := eventually_of_mem
      (isOpen_ball.mem_nhds hqR) fun _ hz ↦ by simp [φ_M, hn.riemannianLog_riemannianExp hz]
    have hfd_eq : fderiv ℝ φ q w = mvfderiv I φ_M y
        (mfderiv 𝓘(ℝ, TangentSpace I x₀) I (riemannianExp I M x₀) q w) := by
      calc fderiv ℝ φ q w = mvfderiv 𝓘(ℝ, TangentSpace I x₀) φ q
            ((NormedSpace.fromTangentSpace (𝕜 := ℝ) q).symm w) :=
              (mvfderiv_eq_fderiv_apply φ q _).symm
        _ = _ := by rw [hgerm.mvfderiv_eq, mvfderiv_apply_eq_mfderiv_apply, ((hφ_M.mdifferentiableAt
          one_ne_zero).hasMFDerivAt.comp q ((contMDiffAt_riemannianExp (I := I)
          (hn.subset_expDomain hqR)).mdifferentiableAt (by simp)).hasMFDerivAt).mfderiv]; rfl
    rw [hfd_eq]; simpa only [one_mul] using (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul
      hgrad (hbd_exp q (hsub_R₀ hqR) w).2 (norm_nonneg _) zero_le_one)
  obtain ⟨M₀, hM0, hquad⟩ :=
    slope_le_of_euclidean_subsol (half_pos hR) (zero_lt_one.trans hc₀) hv_cont hv_sub hK'
  set r := min (R / 8) ((ε : ℝ) / (3 * M₀))
  have hr : 0 < r := lt_min (by positivity) (div_pos hε' (mul_pos three_pos hM0))
  rw [ennrealLocalSlopeOn_def]; refine (limsup_le_of_le (a := ((1 + ε : ℝ≥0) : ℝ≥0∞))
    (h := ?_)).trans_eq (by rw [ENNReal.coe_add, ENNReal.coe_one])
  filter_upwards [nhdsWithin_mono x₀ sdiff_subset (nhdsWithin_le_nhds (ball_mem_nhds x₀ hr))]
    with z hz
  have hz_img := himg ▸ ball_subset_ball ((min_le_left _ _).trans (by linarith)) hz
  set q := riemannianLog I M x₀ (ball 0 R) z; have hq_norm := norm_riemannianLog_eq hn hz_img
  have hstep := hquad q (mem_ball.2 <| by
    rw [dist_zero_right, hq_norm, dist_comm]
    linarith [lt_of_lt_of_le (mem_ball.1 hz) (min_le_left _ _)])
  simp only [v, q, Function.comp_apply, riemannianExp_zero, riemannianExp_riemannianLog hz_img,
    hq_norm] at hstep
  have hM₀_sq : M₀ * dist x₀ z ^ 2 ≤ ((ε : ℝ) / 3) * dist x₀ z := by
    rw [sq, ← mul_assoc]; refine mul_le_mul_of_nonneg_right ?_ dist_nonneg
    rw [← le_div_iff₀' hM0, div_div]; exact (dist_comm x₀ z).symm ▸ (mem_ball.1 hz).le.trans
      (min_le_right _ _)
  refine ENNReal.div_le_of_le_mul (by
    rw [edist_dist, ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul (NNReal.coe_nonneg _)]
    exact ENNReal.ofReal_le_ofReal (by
      dsimp only [K'] at hstep; simp only [NNReal.coe_add, NNReal.coe_one]; linarith))

private lemma riemannianEikonal_supersol_slope_ge [CompleteSpace M] {u : M → ℝ} {Ω : Set M}
    (hΩ : IsOpen Ω) (hu_cont : ContinuousOn u Ω)
    (hu_sup : ∀ x₀ ∈ Ω, ∀ ψ : M → ℝ, ContMDiffAt I 𝓘(ℝ) 1 ψ x₀ →
      IsLocalMin (fun x ↦ u x - ψ x) x₀ → 1 ≤ ‖mgradient I ψ x₀‖)
    {x₀ : M} (hx₀ : x₀ ∈ Ω) : 1 ≤ ennrealLocalSlopeOn u Ω x₀ := by
  have : ProperSpace M := properSpace_of_completeSpace I (M := M)
  have : IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x) := contRiem
  by_contra hlt; obtain ⟨δ, hδ0, _, r₁, hr₁, hloc_le⟩ :=
    exists_ball_slope_lt_of_ennrealLocalSlopeOn_lt_one (not_le.1 hlt)
  obtain ⟨rΩ, hrΩ, hrΩ_sub⟩ := isOpen_iff.1 hΩ x₀ hx₀
  set c₀ := 1 + δ / 4; have hc₀ : 1 < c₀ := lt_add_of_pos_right _ (by positivity)
  obtain ⟨R₀, hR₀, hn₀, _, hbd_log⟩ :=
    exists_isNormalDomain_ball_norm_mfderiv_bounds (I := I) x₀ hc₀
  set R := min R₀ (min r₁ rΩ); have hR : 0 < R := lt_min hR₀ (lt_min hr₁ hrΩ)
  set r := R / 2; have hr : 0 < r := half_pos hR
  have hcl_ball := closedBall_subset_ball (half_lt_self hR) (x := x₀)
  have hcl_img₀ : closedBall x₀ r ⊆ riemannianExp I M x₀ '' ball 0 R₀ := fun _ hz ↦
    image_mono (ball_subset_ball (min_le_left _ _)) ((normalBall_eq_metricBall hR
      (hn₀.ball (ball_subset_ball (min_le_left _ _)) hR) Subset.rfl).symm.subset (hcl_ball hz))
  have hR_sub_Ω : ball x₀ R ⊆ Ω :=
    (ball_subset_ball ((min_le_right _ _).trans (min_le_right _ _))).trans hrΩ_sub
  have := VectorBundle.finiteDimensional ℝ E (TangentSpace I) x₀
  set α := 1 - δ / 2; have hα_pos : 0 < α := by dsimp [α]; linarith
  have hα_lt : α * c₀ < 1 := by dsimp [α, c₀]; nlinarith
  set ε := δ * r / 4; have hε_pos : 0 < ε := by positivity
  let L : TangentSpace I x₀ → ℝ := fun v ↦ u x₀ - α * Real.sqrt (‖v‖ ^ 2 + ε ^ 2)
  let ψ : M → ℝ := L ∘ riemannianLog I M x₀ (ball 0 R₀)
  have hL_cd : ContDiff ℝ 1 L := contDiff_const.sub <| contDiff_const.mul
    ((contDiff_norm_sq ℝ |>.add contDiff_const).sqrt fun _ ↦ (by positivity : 0 < _ + ε ^ 2).ne')
  have hL_norm (v : TangentSpace I x₀) : ‖fderiv ℝ L v‖ ≤ α := by
    have hfd : HasFDerivAt L (-(α • (Real.sqrt (‖v‖ ^ 2 + ε ^ 2))⁻¹ • innerSL ℝ v)) v := by
      convert (hasFDerivAt_const (u x₀) v).sub ((hasFDerivAt_sqrt_norm_sq_sub 0 v
        hε_pos.ne').const_mul α) using 1; exacts [funext fun _ ↦ by simp [L], by simp]
    rw [hfd.fderiv, norm_neg, norm_smul, Real.norm_of_nonneg hα_pos.le, norm_smul,
      Real.norm_of_nonneg (by positivity), innerSL_apply_norm, inv_mul_eq_div]
    exact mul_le_of_le_one_right hα_pos.le (div_le_one_of_le₀ (Real.le_sqrt_of_sq_le
      (le_add_of_nonneg_right (sq_nonneg ε))) (Real.sqrt_nonneg _))
  obtain ⟨y_min, hy_min_cl, hy_min_isMin⟩ := (isCompact_closedBall x₀ r).exists_isMinOn
    ⟨x₀, mem_closedBall_self hr.le⟩ ((hu_cont.mono (hcl_ball.trans hR_sub_Ω)).sub
      (hL_cd.continuous.comp_continuousOn (hn₀.continuousOn_riemannianLog.mono hcl_img₀)))
  have hy_min_ball : y_min ∈ ball x₀ r := mem_ball.2 <| lt_of_le_of_ne (mem_closedBall.1 hy_min_cl)
    fun heq ↦ by
      have hq_loc := hloc_le y_min ⟨ball_subset_ball ((min_le_right _ _).trans (min_le_left _ _))
        (hcl_ball hy_min_cl), hR_sub_Ω (hcl_ball hy_min_cl),
        fun h ↦ by rw [h, dist_self] at heq; exact hr.ne heq⟩
      have hdx := norm_riemannianLog_eq hn₀ (hcl_img₀ hy_min_cl); rw [dist_comm, heq] at hq_loc hdx
      have hψ₀ : ψ x₀ = u x₀ - α * ε := by
        dsimp [ψ, L]; rw [hn₀.riemannianLog_self]; simp [hε_pos.le]
      have hmin0 : u y_min - ψ y_min ≤ u x₀ - ψ x₀ := hy_min_isMin (mem_closedBall_self hr.le)
      rw [hψ₀] at hmin0
      have := mul_lt_mul_of_pos_left (hdx ▸ Real.lt_sqrt_of_sq_lt
        (by linarith [sq_pos_of_pos hε_pos])
        : r < Real.sqrt (‖riemannianLog I M x₀ (ball 0 R₀) y_min‖ ^ 2 + ε ^ 2)) hα_pos
      dsimp [ψ, L, α, ε] at this hmin0
      nlinarith [mul_pos hδ0 hr, sq_nonneg δ, mul_nonneg (sq_nonneg δ) hr.le]
  have hy_img₀ := hcl_img₀ hy_min_cl; have hlog_c1 := (hn₀.contMDiffOn_riemannianLog y_min
    hy_img₀).contMDiffAt (hn₀.isOpen_image.mem_nhds hy_img₀)
  have hle_grad : ‖mgradient I ψ y_min‖ ≤ α * c₀ := by
    rw [norm_mgradient_eq_norm_mvfderiv]
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun w ↦ by
      rw [show ψ = L ∘ riemannianLog I M x₀ (ball 0 R₀) from rfl,
        mvfderiv_comp_apply_of_differentiableAt (hL_cd.differentiable one_ne_zero _)
        (hlog_c1.mdifferentiableAt (by simp)), mvfderiv_apply_eq_mfderiv_apply]
      exact ((ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul (hL_norm _) (hbd_log y_min
        hy_img₀ w).2 (norm_nonneg _) hα_pos.le)).trans_eq (mul_assoc _ _ _).symm
  linarith [hu_sup y_min (hR_sub_Ω (hcl_ball hy_min_cl)) ψ (hL_cd.contMDiff.contMDiffAt.comp y_min
    (hlog_c1.of_le (by simp))) (mem_of_superset (isOpen_ball.mem_nhds hy_min_ball)
    fun _ hz ↦ hy_min_isMin (ball_subset_closedBall hz))]

/-- Equivalence between metric viscosity solutions on an open subset `Ω` of a complete Riemannian
manifold `(M, g)` and Crandall–Lions viscosity solutions of `‖∇u‖ = 1` (`Corollary \ref{The1.7}`).
-/
theorem isMetricViscositySolutionOn_iff_riemannianEikonal [CompleteSpace M] {u : M → ℝ} {Ω : Set M}
    (hΩ : IsOpen Ω) :
    IsMetricViscositySolutionOn u Ω ↔ IsRiemannianEikonalViscositySolutionOn I u Ω := by
  have hlen := isLengthSpace I (M := M); have hprop := properSpace_of_completeSpace I (M := M)
  have : IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x) := contRiem
  refine ⟨fun hu ↦ ⟨hu.continuousOn, fun x₀ hx₀ φ hφ hmax ↦ ?_, fun x₀ hx₀ ψ hψ hmin ↦ ?_⟩,
    fun ⟨hc, hs, hsup⟩ ↦ ⟨(locallyLipschitzWithOneOn_of_ennrealLocalSlopeOn_le hΩ hc fun x hx ↦
    riemannianEikonal_subsol_slope_le hΩ hc hs hx).locallyLipschitzOn, fun x₀ hx₀ ↦ le_antisymm
    (riemannianEikonal_subsol_slope_le hΩ hc hs hx₀)
    (riemannianEikonal_supersol_slope_ge hΩ hc hsup hx₀)⟩⟩
  · set v := mgradient I φ x₀; rcases eq_or_ne v 0 with hv0 | hv0; · simp [hv0]
    have hv_pos := norm_pos_iff.2 hv0; let w : TangentSpace I x₀ := -‖v‖⁻¹ • v
    have hw_norm : ‖w‖ = 1 := by simp [w, norm_smul, hv_pos.ne']
    let γ : ℝ → M := fun t ↦ riemannianExp I M x₀ (t • w); have hγ0 : γ 0 = x₀ := by simp [γ]
    have hexp := contMDiffAt_riemannianExp_smul_zero x₀ w
    have hcomp_deriv : HasDerivAt (φ ∘ γ) (-‖v‖) 0 := by
      rw [show -‖v‖ = mvfderiv I φ (γ 0) (curveVelocity I γ 0) by
        rw [curveVelocity_riemannianExp_smul_zero x₀ w, hγ0, ← inner_mgradient]; dsimp [w]
        rw [inner_smul_right, real_inner_self_eq_norm_sq, neg_mul, inv_mul_eq_div, sq,
          mul_div_cancel_left₀ _ hv_pos.ne']]
      exact hasDerivAt_comp_curve (hγ0 ▸ hφ.mdifferentiableAt one_ne_zero)
        (hasMFDerivAt_curveVelocity (hexp.mdifferentiableAt (by simp)))
    obtain ⟨R, hR, hn⟩ := exists_isNormalDomain_ball (I := I) (M := M) x₀
    obtain ⟨r, hr, _, hlip⟩ := (locallyLipschitzWithOneOn_of_ennrealLocalSlopeOn_le hΩ
      hu.continuousOn fun x hx ↦ (hu.2 x hx).le).2 x₀ hx₀
    have ht_lim : Tendsto γ (𝓝[>] 0) (𝓝 x₀) := by
      simpa only [γ, zero_smul, riemannianExp_zero] using
        hexp.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    have hbound : ∀ᶠ t in 𝓝[>] (0 : ℝ), (-1 : ℝ) ≤ (φ (γ t) - φ (γ 0)) / t := by
      filter_upwards [Ioo_mem_nhdsGT hR, ht_lim.eventually (ball_mem_nhds x₀ hr),
        ht_lim.eventually hmax] with t ⟨ht0, htR⟩ hball hlocmax
      have hdist : dist x₀ (γ t) = t := by
        dsimp [γ]; rw [hn.dist_riemannianExp_eq_of_mem_ball Subset.rfl (by
          simpa [mem_ball, norm_smul, hw_norm, Real.norm_of_nonneg ht0.le] using htR),
          norm_smul, hw_norm, mul_one, Real.norm_of_nonneg ht0.le]
      have h1 := lip1_sub_le' hlip (mem_ball_self hr) hball
      rw [hdist] at h1; rw [hγ0, le_div_iff₀ ht0, neg_one_mul]
      linarith [show u (γ t) - φ (γ t) ≤ u x₀ - φ x₀ from hlocmax]
    have htend : Tendsto (fun t ↦ (φ (γ t) - φ (γ 0)) / t) (𝓝[>] 0) (𝓝 (-‖v‖)) := by
      simpa only [slope_fun_def_field, Function.comp_apply, sub_zero] using
        (hasDerivAt_iff_tendsto_slope.1 hcomp_deriv).mono_left
          (nhdsWithin_mono (s := Ioi 0) 0 fun _ ht ↦ ht.ne')
    linarith [ge_of_tendsto htend hbound]
  · obtain ⟨R, hR, hn⟩ := exists_isNormalDomain_ball (I := I) (M := M) x₀
    obtain ⟨r₀, hr₀, hr₀_sub⟩ := Metric.mem_nhds_iff.1 (inter_mem (hΩ.mem_nhds hx₀) hmin)
    set r := min (R / 2) (r₀ / 2); have hr : 0 < r := lt_min (half_pos hR) (half_pos hr₀)
    have hcl_sub : closedBall x₀ r ⊆ Ω ∩ {x | u x₀ - ψ x₀ ≤ u x - ψ x} :=
      (closedBall_subset_ball ((min_le_right _ _).trans_lt (half_lt_self hr₀))).trans hr₀_sub
    have h_mem (n : ℕ) : r / ((n : ℝ) + 2) ∈ Ioo 0 r :=
      ⟨by positivity, div_lt_self hr (by linarith [Nat.cast_nonneg (α := ℝ) n])⟩
    choose y hy_sph hy_eq using fun n ↦
      exists_mem_sphere_eq_of_isMetricViscositySolutionOn_of_properSpace hΩ hu (h_mem n).1
        (((closedBall_subset_closedBall (h_mem n).2.le).trans hcl_sub).trans inter_subset_left)
    let vₙ : ℕ → TangentSpace I x₀ := fun n ↦ riemannianLog I M x₀ (ball 0 R) (y n)
    have hy_img (n : ℕ) : y n ∈ riemannianExp I M x₀ '' ball 0 R :=
      (normalBall_eq_metricBall hR hn Subset.rfl).symm ▸ mem_ball.2 (by
        rw [mem_sphere.1 (hy_sph n)]
        exact (h_mem n).2.trans_le ((min_le_left _ _).trans (half_lt_self hR).le))
    have hv_norm (n : ℕ) : ‖vₙ n‖ = r / ((n : ℝ) + 2) :=
      (norm_riemannianLog_eq hn (hy_img n)).trans (by rw [dist_comm, mem_sphere.1 (hy_sph n)])
    have hf_diff : HasFDerivAt (ψ ∘ riemannianExp I M x₀) (mvfderiv I ψ x₀) 0 := by
      have hmf := ((riemannianExp_zero (I := I) x₀ ▸ hψ).mdifferentiableAt one_ne_zero
        |>.hasMFDerivAt).comp (0 : TangentSpace I x₀) (hasMFDerivAt_riemannianExp_zero x₀)
      rw [riemannianExp_zero] at hmf; exact (hasMFDerivAt_iff_hasFDerivAt.1 hmf).congr_fderiv
        (ContinuousLinearMap.ext fun _ ↦ (mvfderiv_apply_eq_mfderiv_apply ψ x₀ _).symm)
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    have hv_tend : Tendsto vₙ atTop (𝓝 0) := tendsto_zero_iff_norm_tendsto_zero.2 (by
      simp only [hv_norm]; exact tendsto_const_nhds.div_atTop
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
    obtain ⟨n, hn_bd⟩ := (hf_diff.isLittleO.comp_tendsto hv_tend).bound hε |>.exists
    have h_bd : |ψ (y n) - ψ x₀ - mvfderiv I ψ x₀ (vₙ n)| ≤ ε * ‖vₙ n‖ := by
      simpa only [Function.comp_apply, riemannianExp_zero, sub_zero, Real.norm_eq_abs, show
        riemannianExp I M x₀ (vₙ n) = y n from riemannianExp_riemannianLog (hy_img n)] using hn_bd
    have hmin_y : u x₀ - ψ x₀ ≤ u (y n) - ψ (y n) :=
      (hcl_sub (mem_closedBall.2 (by rw [mem_sphere.1 (hy_sph n)]; exact (h_mem n).2.le))).2
    have hu_yn : u x₀ - u (y n) = ‖vₙ n‖ := by
      rw [hy_eq n, dist_comm, mem_sphere.1 (hy_sph n), hv_norm n]
    have h_op := (norm_mgradient_eq_norm_mvfderiv (I := I) ψ x₀).symm ▸
      (neg_le_abs _).trans ((mvfderiv I ψ x₀).le_opNorm (vₙ n))
    exact le_of_mul_le_mul_right (by linarith [neg_le_abs (ψ (y n) - ψ x₀ -
      mvfderiv I ψ x₀ (vₙ n))] : 1 * ‖vₙ n‖ ≤ (‖mgradient I ψ x₀‖ + ε) * ‖vₙ n‖)
      (by rw [hv_norm]; positivity)

end
end RiemannianEikonal

/-! ### Part 6: Distance Functions on Punctured Length and Geodesic Spaces (`Remark L198–200`) -/
section DistanceFunctions

/-- In any length space, `x ↦ dist x y₀` is a metric viscosity solution on `Y \ {y₀}`
(`Remark L198–200`). -/
theorem isMetricViscositySolutionOn_dist_compl {Y : Type*} [MetricSpace Y]
    [TauCeti.IsLengthSpace Y] (y₀ : Y) :
    IsMetricViscositySolutionOn (fun x ↦ dist x y₀) ({y₀}ᶜ) := by
  let u : Y → ℝ := fun x ↦ dist x y₀
  have hulip : LipschitzWith 1 u := LipschitzWith.of_dist_le_mul fun a b ↦ by
    simpa [u, Real.dist_eq] using abs_dist_sub_le a b y₀
  refine ⟨(locallyLipschitzWithOneOn_of_lipschitzOnWith
    isClosed_singleton.isOpen_compl hulip.lipschitzOnWith).locallyLipschitzOn,
    fun x hx ↦ le_antisymm ?_ ?_⟩
  · exact ennrealLocalSlopeOn_le_of_lipschitzOnWith hulip.lipschitzOnWith
      (nhdsWithin_le_nhds univ_mem) (mem_univ x)
  · have hxy : x ≠ y₀ := hx
    have hdx_pos : 0 < dist x y₀ := dist_pos.2 hxy
    by_contra hlt
    rw [not_le] at hlt
    have ha_top : ennrealLocalSlopeOn u ({y₀}ᶜ) x ≠ ⊤ := (hlt.trans ENNReal.one_lt_top).ne
    have ha_lt1 : (ennrealLocalSlopeOn u ({y₀}ᶜ) x).toReal < 1 :=
      ENNReal.toReal_lt_of_lt_ofReal (by simpa using hlt)
    set ε : ℝ := ((ennrealLocalSlopeOn u ({y₀}ᶜ) x).toReal + 1) / 2
    have hε0 : 0 < ε := by positivity
    have hε_lt : ε < 1 := by dsimp [ε]; linarith
    have h_lt_ε : ennrealLocalSlopeOn u ({y₀}ᶜ) x < ENNReal.ofReal ε := by
      rw [← ENNReal.ofReal_toReal ha_top, ENNReal.ofReal_lt_ofReal_iff hε0]
      dsimp [ε]; linarith
    have h_le : ENNReal.ofReal ε ≤ ennrealLocalSlopeOn u ({y₀}ᶜ) x := by
      rw [ennrealLocalSlopeOn_def]
      refine le_limsup_of_frequently_le ?_ (by isBoundedDefault)
      rw [Filter.frequently_iff]
      intro U hU
      obtain ⟨R, hR, hR_sub⟩ := (Metric.nhds_basis_ball.inf_principal
        (({y₀}ᶜ : Set Y) \ {x})).mem_iff.1 hU
      set r : ℝ := min (R / 2) (dist x y₀ / 2)
      have hr : 0 < r := lt_min (half_pos hR) (half_pos hdx_pos)
      set δ : ℝ := (1 - ε) * r
      have hδ : 0 < δ := mul_pos (sub_pos.2 hε_lt) hr
      obtain ⟨γ, hγ, hlen⟩ :=
        IsLengthSpace.exists_eVariationOn_lt_ofReal (lt_add_of_pos_right (dist x y₀) hδ)
      obtain ⟨t, ht, ht_sph⟩ := exists_mem_sphere_of_continuousOn zero_le_one
        hγ.continuousOn hγ.source hγ.target hr.le
        (by dsimp [r]; linarith [min_le_right (R / 2) (dist x y₀ / 2)])
      have hd_xt : dist x (γ t) = r := by rw [dist_comm]; exact mem_sphere.1 ht_sph
      have hxt_ne : γ t ≠ x := fun h ↦ hr.ne (by rw [h, dist_self] at hd_xt; exact hd_xt)
      have hty_ne : γ t ≠ y₀ := fun h ↦ by
        have := dist_triangle x (γ t) y₀
        rw [hd_xt, h, dist_self, add_zero] at this
        linarith [min_le_right (R / 2) (dist x y₀ / 2)]
      have hadd := eVariationOn.Icc_add_Icc γ ht.1 ht.2 (mem_univ t)
      simp only [univ_inter] at hadd
      have h0t := eVariationOn.edist_le γ (left_mem_Icc.2 ht.1) (right_mem_Icc.2 ht.1)
      have ht1 := eVariationOn.edist_le γ (left_mem_Icc.2 ht.2) (right_mem_Icc.2 ht.2)
      rw [hγ.source] at h0t; rw [hγ.target] at ht1
      have hlt' := ((add_le_add h0t ht1).trans_eq hadd).trans_lt hlen
      rw [edist_dist, edist_dist, ← ENNReal.ofReal_add dist_nonneg dist_nonneg,
        ENNReal.ofReal_lt_ofReal_iff (by positivity)] at hlt'
      refine ⟨γ t, hR_sub ⟨mem_ball.2 (by
        rw [mem_sphere.1 ht_sph]; exact (min_le_left _ _).trans_lt (half_lt_self hR)),
        hty_ne, hxt_ne⟩, ?_⟩
      rw [edist_dist, ← ENNReal.ofReal_div_of_pos (hd_xt.symm ▸ hr)]
      refine ENNReal.ofReal_le_ofReal ((le_div_iff₀ (hd_xt.symm ▸ hr)).2 ?_)
      dsimp [u, δ] at hlt' ⊢
      rw [sub_mul, one_mul] at hlt'
      rw [hd_xt]; linarith
    exact absurd (h_le.trans_lt h_lt_ε) (lt_irrefl _)

/-- On any complete non-geodesic length space, there exists `y₀` such that `x ↦ dist x y₀` is
not a strong metric viscosity solution on `Y \ {y₀}` (`Remark L198–200`). -/
theorem exists_not_isStrongMetricViscositySolutionOn_dist_compl_of_not_isGeodesicSpace
    {Y : Type*} [MetricSpace Y] [CompleteSpace Y] (hnot : ¬ TauCeti.IsGeodesicSpace Y) :
    ∃ y₀ : Y, ¬ IsStrongMetricViscositySolutionOn (fun x ↦ dist x y₀) ({y₀}ᶜ) := by
  contrapose! hnot
  exact ⟨fun x y ↦ exists_isGeodesicSegment_of_isStrongMetricViscositySolutionOn_dist_compl
    (hnot y) x⟩

/-- In a geodesic space, for any `y₀ : Y`, `c : ℝ`, and any open set `Ω ⊆ {y₀}ᶜ`, the
shifted distance function `x ↦ dist x y₀ - c` is a strong metric viscosity solution on `Ω`. -/
theorem isStrongMetricViscositySolutionOn_dist_sub_const_of_isGeodesicSpace {Y : Type*}
    [MetricSpace Y] [IsGeodesicSpace Y] {y₀ : Y} (c : ℝ) {Ω : Set Y}
    (hΩ : IsOpen Ω) (hsub : Ω ⊆ ({y₀}ᶜ : Set Y)) :
    IsStrongMetricViscositySolutionOn (fun x ↦ dist x y₀ - c) Ω := by
  let u : Y → ℝ := fun x ↦ dist x y₀ - c
  have hvis_compl := (isMetricViscositySolutionOn_dist_compl y₀).add_const (-c)
  have hvis : IsMetricViscositySolutionOn u Ω := by
    refine ⟨hvis_compl.1.mono hsub, fun x hx ↦ ?_⟩
    have h1 := ennrealLocalSlopeOn_eq_ennrealLowerLocalSlope (u := u) hΩ hx
    have h2 := ennrealLocalSlopeOn_eq_ennrealLowerLocalSlope (u := fun y ↦ dist y y₀ + -c)
      isClosed_singleton.isOpen_compl (hsub hx)
    have h3 := hvis_compl.2 x (hsub hx)
    change ennrealLocalSlopeOn (fun y ↦ dist y y₀ + -c) ({y₀}ᶜ) x = 1 at h3
    change ennrealLocalSlopeOn u Ω x = 1
    rw [h1, show (u : Y → ℝ) = fun y ↦ dist y y₀ + -c from rfl, ← h2]
    exact h3
  refine ⟨hvis, fun x hx ↦ ?_⟩
  have hxy₀ : x ≠ y₀ := hsub hx
  have hdx_pos : 0 < dist x y₀ := dist_pos.2 hxy₀
  obtain ⟨R, hR, hR_sub⟩ := isOpen_iff.1 hΩ x hx
  set r : ℝ := min (R / 2) (dist x y₀)
  have hr : 0 < r := lt_min (half_pos hR) hdx_pos
  obtain ⟨γ₀, hγ₀⟩ := IsGeodesicSpace.exists_isGeodesicSegment x y₀
  let γ : ℝ → Y := fun t ↦ γ₀ (t / dist x y₀)
  have hγ_geo := isUnitSpeedGeodesic_of_isGeodesicSegment hγ₀
  have hr_le : r ≤ dist x y₀ := min_le_right _ _
  have hγ_dist {s t : ℝ} (hs : s ∈ Icc 0 r) (ht : t ∈ Icc 0 r) : dist (γ s) (γ t) = |s - t| :=
    hγ_geo.2.2 s ⟨hs.1, hs.2.trans hr_le⟩ t ⟨ht.1, ht.2.trans hr_le⟩
  have hγ_lip : LipschitzOnWith 1 γ (Icc 0 r) := LipschitzOnWith.of_dist_le_mul fun s hs t ht ↦ by
    rw [hγ_dist hs ht, NNReal.coe_one, one_mul, Real.dist_eq]
  have hγ_maps : MapsTo γ (Icc 0 r) Ω := fun t ht ↦ hR_sub (mem_ball.2 (by
    rw [dist_comm, hγ_geo.dist_source_apply ⟨ht.1, ht.2.trans hr_le⟩]
    exact ht.2.trans_lt ((min_le_left _ _).trans_lt (half_lt_self hR))))
  have hγ_reg : IsRegularCurveOn γ (Icc 0 r) := by
    refine ⟨ordConnected_Icc, ⟨0, left_mem_Icc.2 hr.le, r, right_mem_Icc.2 hr.le, hr.ne⟩,
      hγ_lip.continuousOn, fun a b hab ↦ ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.one_ne_top
        (by rw [show (fun t : ℝ ↦ t) = id from rfl, eVariationOn_id_Icc]; simp))
        ((hγ_lip.mono hab).comp_eVariationOn_le (mapsTo_id _)), ?_⟩
    rw [ae_restrict_iff' measurableSet_Icc]
    filter_upwards [volume.ae_ne (0 : ℝ), volume.ae_ne r] with t h0 hr' ht
    have ht' : t ∈ Ioo 0 r := ⟨lt_of_le_of_ne ht.1 h0.symm, lt_of_le_of_ne ht.2 hr'⟩
    rw [metricDerivative_eq_of_tendsto (Tendsto.congr' (by
      filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (isOpen_Ioo.mem_nhds ht')]
        with s hne hs
      rw [edist_dist, edist_dist, hγ_dist (Ioo_subset_Icc_self hs) (Ioo_subset_Icc_self ht'),
        Real.dist_eq, ENNReal.div_self (ENNReal.ofReal_pos.2 (abs_sub_pos.2 hne)).ne'
          ENNReal.ofReal_ne_top]) tendsto_const_nhds)]
    exact one_ne_zero
  refine ⟨r, hr, γ, hγ_geo.1, hγ_maps, hγ_reg, fun t₁ ht₁ t₂ ht₂ hle ↦ ?_⟩
  have ht₁_I : t₁ / dist x y₀ ∈ Icc (0 : ℝ) 1 :=
    ⟨div_nonneg ht₁.1 hdx_pos.le, (div_le_one hdx_pos).2 (ht₁.2.trans hr_le)⟩
  have ht₂_I : t₂ / dist x y₀ ∈ Icc (0 : ℝ) 1 :=
    ⟨div_nonneg ht₂.1 hdx_pos.le, (div_le_one hdx_pos).2 (ht₂.2.trans hr_le)⟩
  have hd1 := hγ₀.dist_apply_target ht₁_I
  have hd2 := hγ₀.dist_apply_target ht₂_I
  change (dist (γ t₁) y₀ - c) - (dist (γ t₂) y₀ - c) = dist (γ t₂) (γ t₁)
  dsimp only [γ] at hd1 hd2 ⊢
  rw [hd1, hd2, hγ_geo.2.2 t₂ ⟨ht₂.1, ht₂.2.trans hr_le⟩ t₁ ⟨ht₁.1, ht₁.2.trans hr_le⟩,
    abs_of_nonneg (sub_nonneg.2 hle)]
  field_simp [hdx_pos.ne']
  ring

end DistanceFunctions

end Papers.arxiv_2311_10618
