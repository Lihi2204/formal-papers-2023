module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tamas G. Molnar, Aaron D. Ames,
   "Safety-Critical Control with Bounded Inputs via Reduced Order Models", arXiv:2303.03247
   (v1), https://arxiv.org/abs/2303.03247v1. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.CompactExit
public import PaperLib.Analysis.ODE.NagumoViability
public import Mathlib.Analysis.Calculus.TangentCone.Basic

/-!
# Bouligand Tangent Cones, Dini Comparison, and Nagumo Viability

Viability infrastructure for `Papers/arxiv-2303.03247`, recalling the Bouligand tangent-cone
API, scalar Dini comparison, and autonomous Nagumo viability from
`PaperLib.Analysis.ODE.NagumoViability`, and proving disturbed Nagumo viability:

1. **Bouligand tangent cone API**: closedness (`isClosed_tangentConeAt`), scalar closure
   (`smul_mem_tangentConeAt`), interior triviality (`tangentConeAt_eq_univ_of_mem_interior`),
   and sequential / metric-distance characterizations (`mem_tangentConeAt_nnreal_iff_seq`,
   `mem_tangentConeAt_nnreal_iff_infDist`), recalled from
   `PaperLib.Analysis.ODE.NagumoViability` (preserving topological-module generality on
   `tangentConeAt_eq_univ_of_mem_interior` via `tangentConeAt_of_mem_nhds`).
2. **Comparison and viability**: scalar lower-right Dini comparison (`le_of_lower_dini_nonpos`)
   and autonomous Nagumo viability (`nagumo_viability`) recalled from
   `PaperLib.Analysis.ODE.NagumoViability`, together with disturbed Nagumo viability
   (`disturbed_nagumo_viability`).

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

open Filter Metric Set Topology
open scoped NNReal Topology

namespace Papers.arxiv_2303_03247

/-- The Bouligand tangent cone `tangentConeAt R S x` is closed. -/
theorem isClosed_tangentConeAt {R E : Type*} [AddCommGroup E] [SMul R E] [TopologicalSpace E]
    (S : Set E) (x : E) : IsClosed (tangentConeAt R S x) :=
  ODE.isClosed_tangentConeAt S x

/-- The tangent cone `tangentConeAt R S x` is closed under scalar multiplication by `R`. -/
theorem smul_mem_tangentConeAt {R E : Type*} [Semiring R] [AddCommGroup E] [Module R E]
    [TopologicalSpace E] [ContinuousConstSMul R E] {S : Set E} {x v : E}
    (hv : v ∈ tangentConeAt R S x) (a : R) : a • v ∈ tangentConeAt R S x :=
  ODE.smul_mem_tangentConeAt hv a

/-- At an interior point `x ∈ interior S`, the Bouligand tangent cone `tangentConeAt ℝ≥0 S x`
is the entire space `Set.univ`. -/
theorem tangentConeAt_eq_univ_of_mem_interior {E : Type*} [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] [ContinuousAdd E] [ContinuousSMul ℝ≥0 E] {S : Set E} {x : E}
    (hx : x ∈ interior S) : tangentConeAt ℝ≥0 S x = Set.univ :=
  tangentConeAt_of_mem_nhds (mem_interior_iff_mem_nhds.mp hx)

/-- Sequential difference-quotient characterization of `tangentConeAt ℝ≥0 S x` in a real normed
space: `v ∈ tangentConeAt ℝ≥0 S x` iff there exist positive step sizes `h k → 0` and points
`y k ∈ S` with `(h k)⁻¹ • (y k - x) → v`. -/
theorem mem_tangentConeAt_nnreal_iff_seq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {S : Set E} {x v : E} :
    v ∈ tangentConeAt ℝ≥0 S x ↔
      ∃ (h : ℕ → ℝ) (y : ℕ → E),
        (∀ k, 0 < h k) ∧ Tendsto h atTop (𝓝 0) ∧ (∀ k, y k ∈ S) ∧
        Tendsto (fun k ↦ (h k)⁻¹ • (y k - x)) atTop (𝓝 v) :=
  ODE.mem_tangentConeAt_nnreal_iff_seq

/-- Metric-distance characterization of `tangentConeAt ℝ≥0 S x` for nonempty `S` in a real
normed space: `v ∈ tangentConeAt ℝ≥0 S x` iff there exist `h k > 0` with `h k → 0` and
`Metric.infDist (x + h k • v) S / h k → 0`. -/
theorem mem_tangentConeAt_nnreal_iff_infDist {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {S : Set E} (hS : S.Nonempty) {x v : E} :
    v ∈ tangentConeAt ℝ≥0 S x ↔
      ∃ h : ℕ → ℝ, (∀ k, 0 < h k) ∧ Tendsto h atTop (𝓝 0) ∧
        Tendsto (fun k ↦ Metric.infDist (x + h k • v) S / h k) atTop (𝓝 0) :=
  ODE.mem_tangentConeAt_nnreal_iff_infDist hS

/-- **Scalar lower-right Dini comparison principle**: if `g : ℝ → ℝ` is continuous on `[0, T]`
and satisfies at every `t ∈ [0, T)` the lower-right Dini nonpositivity condition
`∀ ε > 0, ∀ δ > 0, ∃ h ∈ Set.Ioo 0 δ, g (t + h) ≤ g t + ε * h`, then `g t ≤ g 0` for all
`t ∈ Set.Icc 0 T`. -/
theorem le_of_lower_dini_nonpos {g : ℝ → ℝ} {T : ℝ}
    (hg : ContinuousOn g (Set.Icc 0 T))
    (hdini : ∀ t ∈ Set.Ico 0 T, ∀ ε > 0, ∀ δ > 0, ∃ h ∈ Set.Ioo 0 δ, g (t + h) ≤ g t + ε * h) :
    ∀ t ∈ Set.Icc 0 T, g t ≤ g 0 :=
  ODE.le_of_lower_dini_nonpos hg hdini

private lemma viability_Icc
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
    {S : Set E} (hS : IsClosed S) {v : E → E} (hv : LocallyLipschitz v)
    {x d : ℝ → E} {T : ℝ} (hT : 0 ≤ T)
    (hx_cont : ContinuousOn x (Icc 0 T)) (hx0 : x 0 ∈ S)
    (hderiv : ∀ t ∈ Ico 0 T, HasDerivWithinAt x (v (x t) + d t) (Ici t) t)
    (htan : ∀ y ∈ S, ∀ t ∈ Ico 0 T, v y + d t ∈ tangentConeAt ℝ≥0 S y) :
    ∀ t ∈ Icc 0 T, x t ∈ S := by
  obtain ⟨R₀, hR₀⟩ := (isCompact_Icc.image_of_continuousOn hx_cont).isBounded.subset_closedBall 0
  let R : ℝ := max R₀ 0
  have hR : 0 ≤ R := le_max_right R₀ 0
  have hx_norm : ∀ t ∈ Icc 0 T, ‖x t‖ ≤ R := fun t ht ↦ by
    have hmem := hR₀ (mem_image_of_mem x ht)
    rw [mem_closedBall_zero_iff] at hmem; exact hmem.trans (le_max_left R₀ 0)
  obtain ⟨L, hL⟩ :=
    (hv.locallyLipschitzOn (s := Metric.closedBall 0 (3 * R + 1))).exists_lipschitzOnWith_of_compact
      (isCompact_closedBall 0 (3 * R + 1))
  let φ : ℝ → ℝ := fun t ↦ Metric.infDist (x t) S
  let g : ℝ → ℝ := fun t ↦ Real.exp (-(L : ℝ) * t) * φ t
  have hg_cont : ContinuousOn g (Icc 0 T) :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.mul
      ((Metric.continuous_infDist_pt S).comp_continuousOn hx_cont)
  have hdini : ∀ t ∈ Ico 0 T, ∀ ε > 0, ∀ η > 0, ∃ h ∈ Ioo 0 η, g (t + h) ≤ g t + ε * h := by
    intro t ht ε hε η hη
    have ht_Icc : t ∈ Icc 0 T := ⟨ht.1, ht.2.le⟩
    obtain ⟨y, hyS, hy_dist⟩ := hS.exists_infDist_eq_dist ⟨x 0, hx0⟩ (x t)
    have hxt_mem : x t ∈ Metric.closedBall (0 : E) (3 * R + 1) := by
      rw [mem_closedBall_zero_iff]; linarith [hx_norm t ht_Icc]
    have hy_mem : y ∈ Metric.closedBall (0 : E) (3 * R + 1) := by
      have hdist_le : ‖x t - y‖ ≤ ‖x t - x 0‖ := by
        simpa only [dist_eq_norm, hy_dist] using Metric.infDist_le_dist_of_mem (x := x t) hx0
      have h1 : ‖y‖ ≤ ‖x t‖ + ‖x t - y‖ := by
        simpa [sub_sub_cancel] using norm_sub_le (x t) (x t - y)
      have h2 := norm_sub_le (x t) (x 0)
      rw [mem_closedBall_zero_iff]; linarith [hx_norm t ht_Icc, hx_norm 0 ⟨le_rfl, hT⟩]
    have hlip_v : ‖v (x t) - v y‖ ≤ (L : ℝ) * φ t := by
      simpa only [dist_eq_norm, φ, hy_dist] using hL.dist_le_mul (x t) hxt_mem y hy_mem
    obtain ⟨s, hs_pos, hs_lim, hinf_lim⟩ :=
      (ODE.mem_tangentConeAt_nnreal_iff_infDist ⟨x 0, hx0⟩).mp (htan y hyS t ht)
    have hts_tendsto : Tendsto (fun k ↦ t + s k) atTop (𝓝[Ici t \ {t}] t) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        (by simpa using tendsto_const_nhds.add hs_lim)
        (Eventually.of_forall fun k ↦ ⟨le_add_of_nonneg_right (hs_pos k).le, fun heq ↦
          (hs_pos k).ne' (add_eq_left.mp (Set.mem_singleton_iff.mp heq))⟩)
    let r : ℕ → E := fun k ↦ x (t + s k) - x t - s k • (v (x t) + d t)
    have hr_div_lim : Tendsto (fun k ↦ ‖r k‖ / s k) atTop (𝓝 0) := by
      have hvec_lim : Tendsto (fun k ↦ (s k)⁻¹ • r k) atTop (𝓝 0) := by
        have heq : (fun k ↦ (s k)⁻¹ • r k) =
            fun k ↦ slope x t (t + s k) - (v (x t) + d t) := by
          ext k; rw [slope_def_module, add_sub_cancel_left, smul_sub, smul_sub, smul_smul,
            inv_mul_cancel₀ (hs_pos k).ne', one_smul]
        rw [heq]
        simpa only [Function.comp_def, sub_self] using
          ((hasDerivWithinAt_iff_tendsto_slope.mp (hderiv t ht)).comp hts_tendsto).sub
            (tendsto_const_nhds (x := v (x t) + d t))
      refine (norm_zero (E := E) ▸ hvec_lim.norm).congr fun k ↦ ?_
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (hs_pos k)), inv_mul_eq_div]
    let rem : ℕ → ℝ := fun k ↦ ‖r k‖ / s k + Metric.infDist (y + s k • (v y + d t)) S / s k
    have hrem_lim : Tendsto rem atTop (𝓝 0) := by
      simpa only [add_zero] using hr_div_lim.add hinf_lim
    obtain ⟨k, hsk_lt, hrem_lt⟩ :=
      ((hs_lim.eventually (gt_mem_nhds hη)).and (hrem_lim.eventually (gt_mem_nhds hε))).exists
    refine ⟨s k, ⟨hs_pos k, hsk_lt⟩, ?_⟩
    obtain ⟨z, hzS, hz_dist⟩ := hS.exists_infDist_eq_dist ⟨x 0, hx0⟩ (y + s k • (v y + d t))
    have hsplit : x (t + s k) - (y + s k • (v y + d t)) =
        (x t - y) + s k • (v (x t) - v y) + r k := by dsimp [r]; module
    have hnorm_diff : dist (x (t + s k)) (y + s k • (v y + d t)) ≤
        (1 + (L : ℝ) * s k) * φ t + ‖r k‖ := by
      rw [dist_eq_norm, hsplit]
      have htri := (norm_add_le (x t - y + s k • (v (x t) - v y)) (r k)).trans
        (add_le_add (norm_add_le (x t - y) (s k • (v (x t) - v y))) (le_refl ‖r k‖))
      have hnorm_xy : ‖x t - y‖ = φ t := by rw [← dist_eq_norm, ← hy_dist]
      have hnorm_smul : ‖s k • (v (x t) - v y)‖ ≤ (L : ℝ) * s k * φ t := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (hs_pos k)]
        nlinarith [mul_le_mul_of_nonneg_left hlip_v (hs_pos k).le]
      linarith
    have hφ_sk : φ (t + s k) ≤ (1 + (L : ℝ) * s k) * φ t + s k * rem k := by
      have h1 := Metric.infDist_le_dist_of_mem (x := x (t + s k)) hzS
      have h2 := dist_triangle (x (t + s k)) (y + s k • (v y + d t)) z
      have hrem_eq : ‖r k‖ + Metric.infDist (y + s k • (v y + d t)) S = s k * rem k := by
        dsimp [rem]; rw [mul_add, mul_div_cancel₀ _ (hs_pos k).ne',
          mul_div_cancel₀ _ (hs_pos k).ne']
      linarith [hz_dist]
    have hexp_fac : Real.exp (-(L : ℝ) * s k) * (1 + (L : ℝ) * s k) ≤ 1 := by
      have h1 := mul_le_mul_of_nonneg_left (by linarith [Real.add_one_le_exp ((L : ℝ) * s k)] :
        1 + (L : ℝ) * s k ≤ Real.exp ((L : ℝ) * s k)) (Real.exp_pos (-(L : ℝ) * s k)).le
      rwa [← Real.exp_add, show -(L : ℝ) * s k + (L : ℝ) * s k = 0 by ring, Real.exp_zero] at h1
    have hterm1 : Real.exp (-(L : ℝ) * (t + s k)) * ((1 + (L : ℝ) * s k) * φ t) ≤ g t := by
      have hmul := mul_le_mul_of_nonneg_right hexp_fac
        (mul_nonneg (Real.exp_pos (-(L : ℝ) * t)).le (Metric.infDist_nonneg : 0 ≤ φ t))
      have heq : Real.exp (-(L : ℝ) * (t + s k)) * ((1 + (L : ℝ) * s k) * φ t) =
          Real.exp (-(L : ℝ) * s k) * (1 + (L : ℝ) * s k) * g t := by
        rw [show -(L : ℝ) * (t + s k) = -(L : ℝ) * t + -(L : ℝ) * s k by ring, Real.exp_add]
        dsimp only [g]; ring
      linarith
    have hterm2 : Real.exp (-(L : ℝ) * (t + s k)) * (s k * rem k) ≤ ε * s k := by
      have hexp1 : Real.exp (-(L : ℝ) * (t + s k)) ≤ 1 :=
        Real.exp_le_one_iff.mpr (by nlinarith [L.coe_nonneg, ht.1, hs_pos k])
      have hrem_nn : 0 ≤ rem k := add_nonneg (div_nonneg (norm_nonneg _) (hs_pos k).le)
        (div_nonneg Metric.infDist_nonneg (hs_pos k).le)
      nlinarith [mul_le_mul_of_nonneg_right hexp1 (mul_nonneg (hs_pos k).le hrem_nn),
        mul_le_mul_of_nonneg_left hrem_lt.le (hs_pos k).le]
    have hmul_φ := mul_le_mul_of_nonneg_left hφ_sk (Real.exp_pos (-(L : ℝ) * (t + s k))).le
    dsimp only [g] at hterm1 ⊢
    linarith [mul_add (Real.exp (-(L : ℝ) * (t + s k))) ((1 + (L : ℝ) * s k) * φ t) (s k * rem k)]
  have hg0 : g 0 = 0 := by simp only [g, φ, mul_zero, Real.exp_zero, Metric.infDist_zero_of_mem hx0]
  intro t ht
  have hg_t : g t ≤ 0 := hg0 ▸ ODE.le_of_lower_dini_nonpos hg_cont hdini t ht
  exact (hS.mem_iff_infDist_zero ⟨x 0, hx0⟩).mpr
    (le_antisymm (nonpos_of_mul_nonpos_right hg_t (Real.exp_pos _)) Metric.infDist_nonneg)

/-- **Disturbed Nagumo viability theorem**: if `S ⊆ E` is closed in a proper real normed space `E`,
`v : E → E` is locally Lipschitz, `x : [0, ∞) → E` is continuous with `x 0 ∈ S` and
right-derivative `v (x t) + d t` for all `t ≥ 0`, and `v y + d t ∈ tangentConeAt ℝ≥0 S y` for
all `y ∈ S` and `t ≥ 0`, then `x t ∈ S` for all `t ≥ 0`. -/
theorem disturbed_nagumo_viability
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
    {S : Set E} (hS : IsClosed S) {v : E → E} (hv : LocallyLipschitz v) {x d : ℝ → E}
    (hx_cont : ContinuousOn x (Ici 0)) (hx0 : x 0 ∈ S)
    (hderiv : ∀ t ≥ (0 : ℝ), HasDerivWithinAt x (v (x t) + d t) (Ici t) t)
    (htan : ∀ y ∈ S, ∀ t ≥ (0 : ℝ), v y + d t ∈ tangentConeAt ℝ≥0 S y) :
    ∀ t ≥ (0 : ℝ), x t ∈ S := fun T₀ hT₀ ↦
  viability_Icc hS hv hT₀ (hx_cont.mono Icc_subset_Ici_self) hx0
    (fun t ht ↦ hderiv t ht.1) (fun y hy t ht ↦ htan y hy t ht.1) T₀ ⟨hT₀, le_rfl⟩

/-- **Nonlinear Nagumo viability theorem**: let `E` be a proper real normed space, `S : Set E` a
closed set, and `f : E → E` globally Lipschitz (`LipschitzWith L f`) satisfying
`f x ∈ tangentConeAt ℝ≥0 S x` for every `x ∈ S`. Then for any `T : ℝ` and any trajectory
`γ : ℝ → E` with `γ 0 ∈ S` and `HasDerivAt γ (f (γ t)) t` for all `t ∈ Set.Icc 0 T`, one has
`γ t ∈ S` for all `t ∈ Set.Icc 0 T`. -/
theorem nagumo_viability
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
    {S : Set E} (hS : IsClosed S) {L : ℝ≥0} {f : E → E} (hf : LipschitzWith L f)
    (htan : ∀ x ∈ S, f x ∈ tangentConeAt ℝ≥0 S x) {T : ℝ} {γ : ℝ → E} (hγ0 : γ 0 ∈ S)
    (hγ : ∀ t ∈ Set.Icc 0 T, HasDerivAt γ (f (γ t)) t) :
    ∀ t ∈ Set.Icc 0 T, γ t ∈ S :=
  ODE.nagumo_viability hS hf htan hγ0 hγ

end Papers.arxiv_2303_03247
