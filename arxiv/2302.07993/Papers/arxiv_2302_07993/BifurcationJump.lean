module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christoph Börgers, Bruce Boghosian, Natasa
   Dragovic, Anna Haensch, "A blue sky bifurcation in the dynamics of political candidates",
   arXiv:2302.07993 (v2), https://arxiv.org/abs/2302.07993. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Bifurcation.ScalarNormalForm
public import PaperLib.Analysis.ODE.AutonomousFlow

import Papers.arxiv_2302_07993.OneCandidateDynamics
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Topology.Order.Basic
import Mathlib.Topology.Order.IntermediateValue

/-!
# Blue-Sky / Saddle-Node Bifurcation Jump Mechanism

This module formalizes the dynamical jump mechanism underlying a blue-sky (saddle-node)
bifurcation in one-parameter scalar ODEs `x'(t) = F(γ, x(t))` from Section 5.1 of
`arXiv:2302.07993v2` (`BBDH.tex`) under standard Lean axioms:

- `saddleNode_trapping_vs_escape_supercritical`: for a `C²` vector field `F(γ, x)` with
  `F(γ₀, x₀) = 0`, `∂_x F(γ₀, x₀) = 0`, `∂_γ F(γ₀, x₀) < 0`, and `∂_{xx} F(γ₀, x₀) > 0`, on the
  two-equilibrium side `γ ∈ (γ₀, γ₀ + η₀)` a stable node `x₁` and unstable saddle `x₂` appear and
  every trajectory starting in `(x₀ - ε, x₂)` remains trapped and converges to `x₁`, whereas on the
  zero-equilibrium side `γ ∈ (γ₀ - η, γ₀)` strictly positive drift `F(γ, x) > 0` forces every
  trajectory to escape `(x₀ - ε', x₀ + ε')` in finite time.
- `saddleNode_trapping_vs_escape_subcritical`: symmetric reflection for `∂_γ F(γ₀, x₀) > 0`.

## Main declarations

- `Papers.«arxiv-2302.07993».saddleNode_trapping_vs_escape_supercritical`
- `Papers.«arxiv-2302.07993».saddleNode_trapping_vs_escape_subcritical`

## Source correspondence

- `BBDH.tex` (`arXiv:2302.07993v2`, submitted 2023-02-15,
  updated 2023-10-23):
  - Section 5.1 (blue sky / saddle-node bifurcation):
    `saddleNode_trapping_vs_escape_supercritical`, `saddleNode_trapping_vs_escape_subcritical`

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2302_07993

open Filter MeasureTheory Metric Set Topology
open scoped Pointwise Topology

/-- **Dynamical trapping vs. finite-time jump at a supercritical saddle-node bifurcation**:
given a `C²` parametrized scalar vector field `F : ℝ × ℝ → ℝ` on an open set `Ω ∋ (γ₀, x₀)`
with `F(γ₀, x₀) = 0`, `∂_x F(γ₀, x₀) = 0`, `∂_γ F(γ₀, x₀) < 0`, and `∂_{xx} F(γ₀, x₀) > 0`:
1. For `γ ∈ (γ₀, γ₀ + η₀)`, two equilibria `x₁ ∈ (x₀ - ε, x₀)` (linearly stable,
   `∂_x F(γ, x₁) < 0`) and `x₂ ∈ (x₀, x₀ + ε)` (unstable, `∂_x F(γ, x₂) > 0`) exist, and every
   trajectory starting in `(x₀ - ε, x₂)` exists globally on `[0, ∞)`, remains trapped in
   `(x₀ - ε, x₂)`, and converges to `x₁` as `t → ∞`.
2. For `γ ∈ (γ₀ - η, γ₀)`, `F(γ, x) > 0` throughout `(x₀ - ε, x₀ + ε)` and for every
   `ε' ∈ (0, ε)`, no trajectory starting in `(x₀ - ε', x₀ + ε')` can remain inside
   `(x₀ - ε', x₀ + ε')` for all `t ≥ 0` (escaping past `x₀ + ε'` in finite time). -/
theorem saddleNode_trapping_vs_escape_supercritical {F : ℝ × ℝ → ℝ} {Ω : Set (ℝ × ℝ)}
    {γ₀ x₀ : ℝ} (hΩ : IsOpen Ω) (hmem : (γ₀, x₀) ∈ Ω) (hF : ContDiffOn ℝ 2 F Ω)
    (hF0 : F (γ₀, x₀) = 0) (hx0 : deriv (fun x ↦ F (γ₀, x)) x₀ = 0)
    (hγ_neg : deriv (fun γ ↦ F (γ, x₀)) γ₀ < 0)
    (hxx_pos : 0 < deriv (deriv (fun x ↦ F (γ₀, x))) x₀) :
    ∃ ε > (0 : ℝ), ∃ η > (0 : ℝ), ∃ η₀ ∈ Ioo 0 η,
      Ioo (γ₀ - η) (γ₀ + η) ×ˢ Ioo (x₀ - ε) (x₀ + ε) ⊆ Ω ∧
      (∀ γ ∈ Ioo γ₀ (γ₀ + η₀),
        ∃ x₁ ∈ Ioo (x₀ - ε) x₀, ∃ x₂ ∈ Ioo x₀ (x₀ + ε),
          F (γ, x₁) = 0 ∧ F (γ, x₂) = 0 ∧
          deriv (fun y ↦ F (γ, y)) x₁ < 0 ∧ 0 < deriv (fun y ↦ F (γ, y)) x₂ ∧
          ∀ x_init ∈ Ioo (x₀ - ε) x₂,
            ∃ x : ℝ → ℝ,
              x 0 = x_init ∧
              (∀ t ≥ 0, x t ∈ Ioo (x₀ - ε) x₂ ∧ HasDerivAt x (F (γ, x t)) t) ∧
              Tendsto x atTop (𝓝 x₁)) ∧
      (∀ γ ∈ Ioo (γ₀ - η) γ₀,
        (∀ y ∈ Ioo (x₀ - ε) (x₀ + ε), 0 < F (γ, y)) ∧
        ∀ ε' ∈ Ioo 0 ε, ∀ x : ℝ → ℝ, x 0 ∈ Ioo (x₀ - ε') (x₀ + ε') →
          (∀ t ≥ 0, x t ∈ Ioo (x₀ - ε') (x₀ + ε') →
            HasDerivWithinAt x (F (γ, x t)) (Ici 0) t) →
          ∃ T > 0, x T ∉ Ioo (x₀ - ε') (x₀ + ε')) := by
  have hturn : 0 < -deriv (deriv (fun x ↦ F (γ₀, x))) x₀ / deriv (fun γ ↦ F (γ, x₀)) γ₀ :=
    div_pos_of_neg_of_neg (neg_lt_zero.mpr hxx_pos) hγ_neg
  obtain ⟨ε_s, hε_s, η_s, hη_s, hsub_s, γCurve_s, _, _, hiff_s, hsign_s⟩ :=
    Bifurcation.exists_saddleNode_sign_deriv hΩ hmem le_rfl hF hF0 hx0 hγ_neg.ne hxx_pos.ne'
  let Ω' : Set (ℝ × ℝ) := Ω ∩ (Ioo (γ₀ - η_s) (γ₀ + η_s) ×ˢ Ioo (x₀ - ε_s) (x₀ + ε_s))
  have hΩ' : IsOpen Ω' := hΩ.inter (isOpen_Ioo.prod isOpen_Ioo)
  have hmem' : (γ₀, x₀) ∈ Ω' :=
    ⟨hmem, ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩⟩
  obtain ⟨ε, hε, η, hη, hsub, _, _, _, _, _, _, hno, _, ⟨η₀, hη₀, htwo⟩, _⟩ :=
    Bifurcation.exists_saddleNode_supercritical hΩ' hmem' le_rfl (hF.mono inter_subset_left)
      hF0 hx0 hγ_neg.ne hturn
  have hsubΩ : Ioo (γ₀ - η) (γ₀ + η) ×ˢ Ioo (x₀ - ε) (x₀ + ε) ⊆ Ω :=
    hsub.trans inter_subset_left
  have hsubBox : Ioo (γ₀ - η) (γ₀ + η) ×ˢ Ioo (x₀ - ε) (x₀ + ε) ⊆
      Ioo (γ₀ - η_s) (γ₀ + η_s) ×ˢ Ioo (x₀ - ε_s) (x₀ + ε_s) :=
    hsub.trans inter_subset_right
  have hdγ_at : HasDerivAt (fun μ : ℝ ↦ F (μ, x₀)) (deriv (fun μ ↦ F (μ, x₀)) γ₀) γ₀ :=
    (((hF.contDiffAt (hΩ.mem_nhds hmem)).of_le (by decide)).differentiableAt one_ne_zero |>.comp
      γ₀ ((differentiableAt_id).prodMk (differentiableAt_const x₀))).hasDerivAt
  refine ⟨ε, hε, η, hη, η₀, hη₀, hsubΩ, ?_, ?_⟩
  · intro γ hγ_in
    have hγ_box : γ ∈ Ioo (γ₀ - η) (γ₀ + η) :=
      ⟨by linarith [hγ_in.1, hη], by linarith [hγ_in.2, hη₀.2]⟩
    have hx₀_box : x₀ ∈ Ioo (x₀ - ε) (x₀ + ε) := ⟨by linarith, by linarith⟩
    have hγ_box_s : γ ∈ Ioo (γ₀ - η_s) (γ₀ + η_s) := (hsubBox (mk_mem_prod hγ_box hx₀_box)).1
    obtain ⟨x₁, hx₁, x₂, hx₂, hzeros⟩ := htwo γ hγ_in
    have hx₁_box : x₁ ∈ Ioo (x₀ - ε) (x₀ + ε) := ⟨hx₁.1, hx₁.2.trans (by linarith)⟩
    have hx₂_box : x₂ ∈ Ioo (x₀ - ε) (x₀ + ε) := ⟨(by linarith : x₀ - ε < x₀).trans hx₂.1, hx₂.2⟩
    have hx₁_box_s : x₁ ∈ Ioo (x₀ - ε_s) (x₀ + ε_s) := (hsubBox (mk_mem_prod hγ_box hx₁_box)).2
    have hx₂_box_s : x₂ ∈ Ioo (x₀ - ε_s) (x₀ + ε_s) := (hsubBox (mk_mem_prod hγ_box hx₂_box)).2
    have hF_x₁ : F (γ, x₁) = 0 := by
      have : x₁ ∈ {x ∈ Ioo (x₀ - ε) (x₀ + ε) | F (γ, x) = 0} := by
        rw [hzeros]; exact mem_insert _ _
      exact this.2
    have hF_x₂ : F (γ, x₂) = 0 := by
      have : x₂ ∈ {x ∈ Ioo (x₀ - ε) (x₀ + ε) | F (γ, x) = 0} := by
        rw [hzeros]; exact mem_insert_of_mem _ (mem_singleton _)
      exact this.2
    have hγCurve_x₁ : γCurve_s x₁ = γ := ((hiff_s γ hγ_box_s x₁ hx₁_box_s).mp hF_x₁).symm
    have hγCurve_x₂ : γCurve_s x₂ = γ := ((hiff_s γ hγ_box_s x₂ hx₂_box_s).mp hF_x₂).symm
    have hd_x₁_neg : deriv (fun y ↦ F (γ, y)) x₁ < 0 := by
      have h1 := (hsign_s x₁ hx₁_box_s hx₁.2.ne).2
      rw [hγCurve_x₁, Real.sign_of_pos hxx_pos, Real.sign_of_neg (sub_neg.mpr hx₁.2),
        one_mul] at h1
      by_contra hge
      push Not at hge
      rcases eq_or_lt_of_le hge with h0 | hpos
      · rw [← h0, Real.sign_zero] at h1; norm_num at h1
      · rw [Real.sign_of_pos hpos] at h1; norm_num at h1
    have hd_x₂_pos : 0 < deriv (fun y ↦ F (γ, y)) x₂ := by
      have h2 := (hsign_s x₂ hx₂_box_s hx₂.1.ne').2
      rw [hγCurve_x₂, Real.sign_of_pos hxx_pos, Real.sign_of_pos (sub_pos.mpr hx₂.1),
        one_mul] at h2
      by_contra hle
      push Not at hle
      rcases eq_or_lt_of_le hle with h0 | hneg
      · rw [h0, Real.sign_zero] at h2; norm_num at h2
      · rw [Real.sign_of_neg hneg] at h2; norm_num at h2
    have hslice_c1 : ContDiffOn ℝ 1 (fun y : ℝ ↦ F (γ, y)) (Ioo (x₀ - ε) (x₀ + ε)) :=
      ((hF.mono hsubΩ).of_le (by decide)).comp
        (contDiff_const.prodMk contDiff_id).contDiffOn (fun y hy ↦ ⟨hγ_box, hy⟩)
    have hFx₀_neg : F (γ, x₀) < 0 := by
      have hslope : Tendsto (slope (fun μ ↦ F (μ, x₀)) γ₀) (𝓝[>] γ₀)
          (𝓝 (deriv (fun μ ↦ F (μ, x₀)) γ₀)) :=
        (hasDerivAt_iff_tendsto_slope.mp hdγ_at).mono_left
          (nhdsWithin_mono γ₀ fun _ hr ↦ ne_of_gt (mem_Ioi.mp hr))
      obtain ⟨μ₁, hμ₁_neg, hμ₁_Ioo⟩ :=
        ((hslope.eventually (Iio_mem_nhds hγ_neg)).and (Ioo_mem_nhdsGT hγ_in.1)).exists
      rw [slope_def_field, hF0, sub_zero] at hμ₁_neg
      have hFμ₁_neg : F (μ₁, x₀) < 0 := by
        have := mul_neg_of_neg_of_pos hμ₁_neg (sub_pos.mpr hμ₁_Ioo.1)
        rwa [div_mul_cancel₀ _ (sub_ne_zero.mpr hμ₁_Ioo.1.ne')] at this
      by_contra hpos
      push Not at hpos
      have hcont_μ : ContinuousOn (fun μ : ℝ ↦ F (μ, x₀)) (Icc μ₁ γ) :=
        ((hF.mono hsubΩ).continuousOn.comp
          (continuous_id.prodMk continuous_const).continuousOn fun μ hμ ↦
          ⟨⟨by linarith [hμ.1, hμ₁_Ioo.1, hη], by linarith [hμ.2, hγ_in.2, hη₀.2]⟩, hx₀_box⟩)
      obtain ⟨μ₂, hμ₂, hFμ₂⟩ := intermediate_value_Icc hμ₁_Ioo.2.le hcont_μ ⟨hFμ₁_neg.le, hpos⟩
      have hμ₂_in : μ₂ ∈ Ioo γ₀ (γ₀ + η₀) :=
        ⟨lt_of_lt_of_le hμ₁_Ioo.1 hμ₂.1, lt_of_le_of_lt hμ₂.2 hγ_in.2⟩
      obtain ⟨y₁, hy₁, y₂, hy₂, hzeros₂⟩ := htwo μ₂ hμ₂_in
      have : x₀ ∈ {x ∈ Ioo (x₀ - ε) (x₀ + ε) | F (μ₂, x) = 0} := ⟨hx₀_box, hFμ₂⟩
      rw [hzeros₂] at this
      simp only [mem_insert_iff, mem_singleton_iff] at this
      rcases this with h_eq | h_eq
      · exact hy₁.2.ne h_eq.symm
      · exact hy₂.1.ne' h_eq.symm
    have hF_neg_mid : ∀ y ∈ Ioo x₁ x₂, F (γ, y) < 0 := by
      intro y hy
      by_contra hpos
      push Not at hpos
      rcases le_total y x₀ with hyx₀ | hx₀y
      · obtain ⟨z, hz, hFz⟩ := intermediate_value_Icc' hyx₀
          (hslice_c1.continuousOn.mono fun z hz ↦ ⟨hx₁.1.trans (hy.1.trans_le hz.1),
            (hz.2.trans_lt hx₂.1).trans hx₂.2⟩) ⟨hFx₀_neg.le, hpos⟩
        have hz_in : z ∈ Ioo x₁ x₂ := ⟨hy.1.trans_le hz.1, hz.2.trans_lt hx₂.1⟩
        have : z ∈ {x ∈ Ioo (x₀ - ε) (x₀ + ε) | F (γ, x) = 0} :=
          ⟨⟨hx₁.1.trans hz_in.1, hz_in.2.trans hx₂.2⟩, hFz⟩
        rw [hzeros] at this
        simp only [mem_insert_iff, mem_singleton_iff] at this
        rcases this with h_eq | h_eq
        · exact hz_in.1.ne h_eq.symm
        · exact hz_in.2.ne h_eq
      · obtain ⟨z, hz, hFz⟩ := intermediate_value_Icc hx₀y
          (hslice_c1.continuousOn.mono fun z hz ↦ ⟨hx₁.1.trans (hx₁.2.trans_le hz.1),
            (hz.2.trans_lt hy.2).trans hx₂.2⟩) ⟨hFx₀_neg.le, hpos⟩
        have hz_in : z ∈ Ioo x₁ x₂ := ⟨lt_of_lt_of_le hx₁.2 hz.1, hz.2.trans_lt hy.2⟩
        have : z ∈ {x ∈ Ioo (x₀ - ε) (x₀ + ε) | F (γ, x) = 0} :=
          ⟨⟨hx₁.1.trans hz_in.1, hz_in.2.trans hx₂.2⟩, hFz⟩
        rw [hzeros] at this
        simp only [mem_insert_iff, mem_singleton_iff] at this
        rcases this with h_eq | h_eq
        · exact hz_in.1.ne h_eq.symm
        · exact hz_in.2.ne h_eq
    have hF_pos_left : ∀ y ∈ Ioo (x₀ - ε) x₁, 0 < F (γ, y) := by
      intro y hy
      have hd1 : HasDerivAt (fun z ↦ F (γ, z)) (deriv (fun z ↦ F (γ, z)) x₁) x₁ :=
        ((hslice_c1.contDiffAt (isOpen_Ioo.mem_nhds hx₁_box)).differentiableAt
          one_ne_zero).hasDerivAt
      have hslope : Tendsto (slope (fun z ↦ F (γ, z)) x₁) (𝓝[<] x₁)
          (𝓝 (deriv (fun z ↦ F (γ, z)) x₁)) :=
        (hasDerivAt_iff_tendsto_slope.mp hd1).mono_left
          (nhdsWithin_mono x₁ fun _ hr ↦ ne_of_lt (mem_Iio.mp hr))
      obtain ⟨z₀, hz₀_neg, hz₀_Ioo⟩ :=
        ((hslope.eventually (Iio_mem_nhds hd_x₁_neg)).and (Ioo_mem_nhdsLT hy.2)).exists
      rw [slope_def_field, hF_x₁, sub_zero] at hz₀_neg
      have hFz₀_pos : 0 < F (γ, z₀) := by
        have := mul_pos_of_neg_of_neg hz₀_neg (sub_neg.mpr hz₀_Ioo.2)
        rwa [div_mul_cancel₀ _ (sub_ne_zero.mpr hz₀_Ioo.2.ne)] at this
      by_contra hle
      push Not at hle
      have hx₁_top : x₁ < x₀ + ε := hx₁.2.trans (hx₂.1.trans hx₂.2)
      obtain ⟨w, hw, hFw⟩ := intermediate_value_Icc hz₀_Ioo.1.le
        (hslice_c1.continuousOn.mono fun w hw ↦ ⟨hy.1.trans_le hw.1,
          (hw.2.trans_lt hz₀_Ioo.2).trans hx₁_top⟩) ⟨hle, hFz₀_pos.le⟩
      have hw_in : w ∈ Ioo (x₀ - ε) (x₀ + ε) :=
        ⟨hy.1.trans_le hw.1, (hw.2.trans_lt hz₀_Ioo.2).trans hx₁_top⟩
      have : w ∈ {x ∈ Ioo (x₀ - ε) (x₀ + ε) | F (γ, x) = 0} := ⟨hw_in, hFw⟩
      rw [hzeros] at this
      simp only [mem_insert_iff, mem_singleton_iff] at this
      rcases this with h_eq | h_eq
      · linarith [hw.2, hz₀_Ioo.2, h_eq]
      · linarith [hw.2, hz₀_Ioo.2, hx₁.2, hx₂.1, h_eq]
    refine ⟨x₁, hx₁, x₂, hx₂, hF_x₁, hF_x₂, hd_x₁_neg, hd_x₂_pos, fun x_init hx_init ↦ ?_⟩
    let U_x : Set ℝ := Ioo (x₀ - ε) x₂
    have hU_x : IsOpen U_x := isOpen_Ioo
    have hv_c1 : ContDiffOn ℝ 1 (fun y : ℝ ↦ F (γ, y)) U_x :=
      hslice_c1.mono fun y hy ↦ ⟨hy.1, hy.2.trans hx₂.2⟩
    obtain ⟨J_x, x, hJ_open, hJ_ord, h0J, hx0_eq, hx_sol, _, huniq_Ico, hescape⟩ :=
      ODE.exists_maximalSolutionOn_open hU_x hv_c1 hx_init
    have htrap_K : ∀ t ∈ J_x ∩ Ici 0, x t ∈ Icc (min x_init x₁) (max x_init x₁) := by
      intro t ht
      have hIcc_J : Icc 0 t ⊆ J_x := fun s hs ↦ hJ_ord.out h0J ht.1 hs
      have hcont_x : ContinuousOn x (Icc 0 t) := fun s hs ↦
        (hx_sol s (hIcc_J hs)).2.continuousAt.continuousWithinAt
      rcases lt_trichotomy x_init x₁ with hlt | heq | hgt
      · rw [min_eq_left hlt.le, max_eq_right hlt.le]
        have hx_ne : ∀ s ∈ J_x, x s ≠ x₁ := scalarODE_ne_eq_of_field_eq_zero hU_x hv_c1
          ⟨hx₁.1, hx₁.2.trans hx₂.1⟩ hF_x₁ hJ_open hJ_ord h0J (hx0_eq ▸ hlt.ne) hx_sol
        have hlt_x₁ : ∀ s ∈ Icc 0 t, x s < x₁ := by
          intro s hs
          by_contra hge
          push Not at hge
          obtain ⟨c, hc, hcx₁⟩ := intermediate_value_Icc hs.1
            (hcont_x.mono (Icc_subset_Icc_right hs.2)) ⟨by simpa [hx0_eq] using hlt.le, hge⟩
          exact hx_ne c (hIcc_J (Icc_subset_Icc_right hs.2 hc)) hcx₁
        have hmono : MonotoneOn x (Icc 0 t) :=
          monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 t) hcont_x
            (fun s hs ↦ (hx_sol s (hIcc_J (interior_subset hs))).2.hasDerivWithinAt)
            (fun s hs ↦ (hF_pos_left (x s)
              ⟨(hx_sol s (hIcc_J (interior_subset hs))).1.1,
                hlt_x₁ s (interior_subset hs)⟩).le)
        exact ⟨by simpa [hx0_eq] using hmono ⟨le_rfl, ht.2⟩ ⟨ht.2, le_rfl⟩ ht.2,
          (hlt_x₁ t ⟨ht.2, le_rfl⟩).le⟩
      · rw [heq, min_self, max_self, Icc_self, mem_singleton_iff]
        have hconst := (huniq_Ico (t + 1) (fun _ ↦ x₁) (by linarith [show 0 ≤ t from ht.2])
          heq.symm (fun _ _ ↦ ⟨⟨hx₁.1, hx₁.2.trans hx₂.1⟩, by
            simpa [hF_x₁] using (hasDerivAt_const _ x₁).hasDerivWithinAt⟩)).2
        exact (hconst ⟨ht.2, by linarith⟩).symm
      · rw [min_eq_right hgt.le, max_eq_left hgt.le]
        have hx_ne : ∀ s ∈ J_x, x s ≠ x₁ := scalarODE_ne_eq_of_field_eq_zero hU_x hv_c1
          ⟨hx₁.1, hx₁.2.trans hx₂.1⟩ hF_x₁ hJ_open hJ_ord h0J (hx0_eq ▸ hgt.ne') hx_sol
        have hgt_x₁ : ∀ s ∈ Icc 0 t, x₁ < x s := by
          intro s hs
          by_contra hle
          push Not at hle
          obtain ⟨c, hc, hcx₁⟩ := intermediate_value_Icc' hs.1
            (hcont_x.mono (Icc_subset_Icc_right hs.2)) ⟨hle, by simpa [hx0_eq] using hgt.le⟩
          exact hx_ne c (hIcc_J (Icc_subset_Icc_right hs.2 hc)) hcx₁
        have hanti : AntitoneOn x (Icc 0 t) :=
          antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 t) hcont_x
            (fun s hs ↦ (hx_sol s (hIcc_J (interior_subset hs))).2.hasDerivWithinAt)
            (fun s hs ↦ (hF_neg_mid (x s)
              ⟨hgt_x₁ s (interior_subset hs),
                (hx_sol s (hIcc_J (interior_subset hs))).1.2⟩).le)
        exact ⟨(hgt_x₁ t ⟨ht.2, le_rfl⟩).le,
          by simpa [hx0_eq] using hanti ⟨le_rfl, ht.2⟩ ⟨ht.2, le_rfl⟩ ht.2⟩
    have hIci_x : Ici (0 : ℝ) ⊆ J_x := by
      have hunb : ¬ BddAbove J_x := by
        intro hbdd
        have hlub : IsLUB J_x (sSup J_x) := isLUB_csSup ⟨0, h0J⟩ hbdd
        obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hJ_open 0 h0J
        rw [Real.ball_eq_Ioo, zero_sub, zero_add] at hball
        have hT_pos : 0 < sSup J_x :=
          lt_of_lt_of_le (half_pos hδ) (hlub.1 (hball ⟨by linarith, by linarith⟩))
        have hIco_sub : Ico 0 (sSup J_x) ⊆ J_x := fun t ht ↦ by
          obtain ⟨s, hs, hts, -⟩ := hlub.exists_between ht.2
          exact hJ_ord.out h0J hs ⟨ht.1, hts.le⟩
        let K : Set ℝ := Icc (min x_init x₁) (max x_init x₁)
        have hKU : K ⊆ U_x := fun y hy ↦
          ⟨lt_of_lt_of_le (lt_min hx_init.1 hx₁.1) hy.1,
            lt_of_le_of_lt hy.2 (max_lt hx_init.2 (hx₁.2.trans hx₂.1))⟩
        obtain ⟨t, ht_Ioo, ht_notK⟩ :=
          (Filter.Eventually.and (Ioo_mem_nhdsLT hT_pos) (hescape hbdd K isCompact_Icc hKU)).exists
        exact ht_notK (htrap_K t ⟨hIco_sub ⟨ht_Ioo.1.le, ht_Ioo.2⟩, ht_Ioo.1.le⟩)
      intro t ht
      obtain ⟨s, hs, hts⟩ := not_bddAbove_iff.mp hunb t
      exact hJ_ord.out h0J hs ⟨ht, hts.le⟩
    have hmono_or_anti : MonotoneOn x (Ici 0) ∨ AntitoneOn x (Ici 0) := by
      rcases le_total x_init x₁ with hle | hge
      · left
        intro a ha b hb hab
        have hsub : Icc 0 b ⊆ J_x := fun s hs ↦ hIci_x hs.1
        have hcont_b : ContinuousOn x (Icc 0 b) := fun s hs ↦
          (hx_sol s (hsub hs)).2.continuousAt.continuousWithinAt
        refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 b) hcont_b
          (fun s hs ↦ (hx_sol s (hsub (interior_subset hs))).2.hasDerivWithinAt)
          (fun s hs ↦ ?_) ⟨ha, hab⟩ ⟨hb, le_rfl⟩ hab
        have hs_mem := htrap_K s ⟨hIci_x (interior_subset hs).1, (interior_subset hs).1⟩
        rw [min_eq_left hle, max_eq_right hle] at hs_mem
        rcases eq_or_lt_of_le hs_mem.2 with h_eq | h_lt
        · rw [h_eq, hF_x₁]
        · exact (hF_pos_left (x s) ⟨(hx_sol s (hIci_x (interior_subset hs).1)).1.1, h_lt⟩).le
      · right
        intro a ha b hb hab
        have hsub : Icc 0 b ⊆ J_x := fun s hs ↦ hIci_x hs.1
        have hcont_b : ContinuousOn x (Icc 0 b) := fun s hs ↦
          (hx_sol s (hsub hs)).2.continuousAt.continuousWithinAt
        refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 b) hcont_b
          (fun s hs ↦ (hx_sol s (hsub (interior_subset hs))).2.hasDerivWithinAt)
          (fun s hs ↦ ?_) ⟨ha, hab⟩ ⟨hb, le_rfl⟩ hab
        have hs_mem := htrap_K s ⟨hIci_x (interior_subset hs).1, (interior_subset hs).1⟩
        rw [min_eq_right hge, max_eq_left hge] at hs_mem
        rcases eq_or_lt_of_le hs_mem.1 with h_eq | h_gt
        · rw [← h_eq, hF_x₁]
        · exact (hF_neg_mid (x s) ⟨h_gt, (hx_sol s (hIci_x (interior_subset hs).1)).1.2⟩).le
    have hexL : ∃ L : ℝ, Tendsto x atTop (𝓝 L) := by
      rcases hmono_or_anti with hm | ha
      · exact scalarODE_tendsto_of_monotoneOn_Ici hm fun t ht ↦
          (htrap_K t ⟨hIci_x ht, ht⟩).2
      · exact scalarODE_tendsto_of_antitoneOn_Ici ha fun t ht ↦
          (htrap_K t ⟨hIci_x ht, ht⟩).1
    obtain ⟨L, hL⟩ := hexL
    have hL_mem : L ∈ Icc (min x_init x₁) (max x_init x₁) :=
      isClosed_Icc.mem_of_tendsto hL
        (eventually_atTop.mpr ⟨0, fun t ht ↦ htrap_K t ⟨hIci_x ht, ht⟩⟩)
    have hL_in_box : L ∈ Ioo (x₀ - ε) (x₀ + ε) :=
      ⟨lt_of_lt_of_le (lt_min hx_init.1 hx₁.1) hL_mem.1,
        lt_of_le_of_lt hL_mem.2 (max_lt (hx_init.2.trans hx₂.2)
          (hx₁.2.trans (hx₂.1.trans hx₂.2)))⟩
    have hFL_zero : F (γ, L) = 0 :=
      scalarODE_field_eq_zero_of_tendsto
        (hslice_c1.continuousOn.continuousAt (isOpen_Ioo.mem_nhds hL_in_box))
        (fun t ht ↦ (hx_sol t (hIci_x ht.le)).2) hL
    have hL_eq_x₁ : L = x₁ := by
      have : L ∈ {y ∈ Ioo (x₀ - ε) (x₀ + ε) | F (γ, y) = 0} := ⟨hL_in_box, hFL_zero⟩
      rw [hzeros] at this
      simp only [mem_insert_iff, mem_singleton_iff] at this
      rcases this with h_eq | h_eq
      · exact h_eq
      · exfalso
        have : x₂ ≤ max x_init x₁ := h_eq ▸ hL_mem.2
        linarith [max_lt hx_init.2 (hx₁.2.trans hx₂.1)]
    exact ⟨x, hx0_eq, fun t ht ↦ hx_sol t (hIci_x ht), hL_eq_x₁ ▸ hL⟩
  · intro γ hγ_in
    have hγ_box : γ ∈ Ioo (γ₀ - η) (γ₀ + η) := ⟨hγ_in.1, hγ_in.2.trans (by linarith)⟩
    have hx₀_box : x₀ ∈ Ioo (x₀ - ε) (x₀ + ε) := ⟨by linarith, by linarith⟩
    have hslice_c1 : ContDiffOn ℝ 1 (fun y : ℝ ↦ F (γ, y)) (Ioo (x₀ - ε) (x₀ + ε)) :=
      ((hF.mono hsubΩ).of_le (by decide)).comp
        (contDiff_const.prodMk contDiff_id).contDiffOn (fun y hy ↦ ⟨hγ_box, hy⟩)
    have hFx₀_pos : 0 < F (γ, x₀) := by
      have hslope : Tendsto (slope (fun μ ↦ F (μ, x₀)) γ₀) (𝓝[<] γ₀)
          (𝓝 (deriv (fun μ ↦ F (μ, x₀)) γ₀)) :=
        (hasDerivAt_iff_tendsto_slope.mp hdγ_at).mono_left
          (nhdsWithin_mono γ₀ fun _ hr ↦ ne_of_lt (mem_Iio.mp hr))
      obtain ⟨μ₁, hμ₁_neg, hμ₁_Ioo⟩ :=
        ((hslope.eventually (Iio_mem_nhds hγ_neg)).and (Ioo_mem_nhdsLT hγ_in.2)).exists
      rw [slope_def_field, hF0, sub_zero] at hμ₁_neg
      have hFμ₁_pos : 0 < F (μ₁, x₀) := by
        have := mul_pos_of_neg_of_neg hμ₁_neg (sub_neg.mpr hμ₁_Ioo.2)
        rwa [div_mul_cancel₀ _ (sub_ne_zero.mpr hμ₁_Ioo.2.ne)] at this
      by_contra hle
      push Not at hle
      have hcont_μ : ContinuousOn (fun μ : ℝ ↦ F (μ, x₀)) (Icc γ μ₁) :=
        ((hF.mono hsubΩ).continuousOn.comp
          (continuous_id.prodMk continuous_const).continuousOn fun μ hμ ↦
          ⟨⟨by linarith [hμ.1, hγ_in.1], by linarith [hμ.2, hμ₁_Ioo.2, hη]⟩, hx₀_box⟩)
      obtain ⟨μ₂, hμ₂, hFμ₂⟩ := intermediate_value_Icc hμ₁_Ioo.1.le hcont_μ ⟨hle, hFμ₁_pos.le⟩
      have hμ₂_in : μ₂ ∈ Ioo (γ₀ - η) γ₀ :=
        ⟨lt_of_lt_of_le hγ_in.1 hμ₂.1, lt_of_le_of_lt hμ₂.2 hμ₁_Ioo.2⟩
      exact hno μ₂ hμ₂_in x₀ hx₀_box hFμ₂
    have hF_pos : ∀ y ∈ Ioo (x₀ - ε) (x₀ + ε), 0 < F (γ, y) := by
      intro y hy
      by_contra hle
      push Not at hle
      rcases le_total y x₀ with hyx₀ | hx₀y
      · obtain ⟨z, hz, hFz⟩ := intermediate_value_Icc hyx₀
          (hslice_c1.continuousOn.mono fun z hz ↦ ⟨hy.1.trans_le hz.1, hz.2.trans_lt (by linarith)⟩)
          ⟨hle, hFx₀_pos.le⟩
        exact hno γ hγ_in z ⟨hy.1.trans_le hz.1, hz.2.trans_lt (by linarith)⟩ hFz
      · obtain ⟨z, hz, hFz⟩ := intermediate_value_Icc' hx₀y
          (hslice_c1.continuousOn.mono fun z hz ↦ ⟨(by linarith : x₀ - ε < x₀).trans_le hz.1,
            hz.2.trans_lt hy.2⟩) ⟨hle, hFx₀_pos.le⟩
        exact hno γ hγ_in z ⟨(by linarith : x₀ - ε < x₀).trans_le hz.1, hz.2.trans_lt hy.2⟩ hFz
    refine ⟨hF_pos, fun ε' hε' x hx0_in hxd ↦ ?_⟩
    by_contra hstay
    push Not at hstay
    have hall_in : ∀ t ≥ 0, x t ∈ Ioo (x₀ - ε') (x₀ + ε') := by
      intro t ht
      rcases eq_or_lt_of_le ht with rfl | ht_pos
      · exact hx0_in
      · exact hstay t ht_pos
    have hIcc_sub : Icc (x₀ - ε') (x₀ + ε') ⊆ Ioo (x₀ - ε) (x₀ + ε) := fun y hy ↦
      ⟨by linarith [hy.1, hε'.2], by linarith [hy.2, hε'.2]⟩
    have hne_Icc : (Icc (x₀ - ε') (x₀ + ε')).Nonempty :=
      ⟨x₀, ⟨by linarith [hε'.1], by linarith [hε'.1]⟩⟩
    obtain ⟨y_min, hy_min_mem, hy_min⟩ :=
      isCompact_Icc.exists_isMinOn hne_Icc (hslice_c1.continuousOn.mono hIcc_sub)
    let m : ℝ := F (γ, y_min)
    have hm_pos : 0 < m := hF_pos y_min (hIcc_sub hy_min_mem)
    let T : ℝ := (2 * ε' + 1) / m
    have hT_pos : 0 < T := div_pos (by linarith [hε'.1]) hm_pos
    have hcont_x : ContinuousOn x (Icc 0 T) := fun t ht ↦
      (hxd t ht.1 (hall_in t ht.1)).continuousWithinAt.mono Icc_subset_Ici_self
    have hanti : AntitoneOn (fun t ↦ m * t - x t) (Icc 0 T) := by
      refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 T)
        ((continuous_const.mul continuous_id).continuousOn.sub hcont_x)
        (f' := fun t ↦ m - F (γ, x t))
        (fun t ht ↦ ?_) (fun t ht ↦ ?_)
      · have hti : 0 ≤ t := (interior_subset ht).1
        have hd1' : HasDerivAt (fun s ↦ m * s) m t := by
          simpa using (hasDerivAt_id t).const_mul m
        have hd2 : HasDerivWithinAt x (F (γ, x t)) (interior (Icc 0 T)) t :=
          (hxd t hti (hall_in t hti)).mono (interior_subset.trans Icc_subset_Ici_self)
        exact hd1'.hasDerivWithinAt.sub hd2
      · have hti : 0 ≤ t := (interior_subset ht).1
        have hmem_Icc : x t ∈ Icc (x₀ - ε') (x₀ + ε') := Ioo_subset_Icc_self (hall_in t hti)
        have hle_m : m ≤ F (γ, x t) := hy_min hmem_Icc
        linarith
    have hT_ineq := hanti ⟨le_rfl, hT_pos.le⟩ ⟨hT_pos.le, le_rfl⟩ hT_pos.le
    have hmT : m * T = 2 * ε' + 1 := mul_div_cancel₀ _ hm_pos.ne'
    have hxT_lt : x T < x₀ + ε' := (hall_in T hT_pos.le).2
    linarith [hx0_in.1]

/-- **Dynamical trapping vs. finite-time jump at a subcritical saddle-node bifurcation**:
given a `C²` parametrized scalar vector field `F : ℝ × ℝ → ℝ` on an open set `Ω ∋ (γ₀, x₀)`
with `F(γ₀, x₀) = 0`, `∂_x F(γ₀, x₀) = 0`, `∂_γ F(γ₀, x₀) > 0`, and `∂_{xx} F(γ₀, x₀) > 0`:
1. For `γ ∈ (γ₀ - η₀, γ₀)`, two equilibria `x₁ ∈ (x₀ - ε, x₀)` (linearly stable,
   `∂_x F(γ, x₁) < 0`) and `x₂ ∈ (x₀, x₀ + ε)` (unstable, `∂_x F(γ, x₂) > 0`) exist, and every
   trajectory starting in `(x₀ - ε, x₂)` exists globally on `[0, ∞)`, remains trapped in
   `(x₀ - ε, x₂)`, and converges to `x₁` as `t → ∞`.
2. For `γ ∈ (γ₀, γ₀ + η)`, `F(γ, x) > 0` throughout `(x₀ - ε, x₀ + ε)` and for every
   `ε' ∈ (0, ε)`, no trajectory starting in `(x₀ - ε', x₀ + ε')` can remain inside
   `(x₀ - ε', x₀ + ε')` for all `t ≥ 0` (escaping past `x₀ + ε'` in finite time). -/
theorem saddleNode_trapping_vs_escape_subcritical {F : ℝ × ℝ → ℝ} {Ω : Set (ℝ × ℝ)}
    {γ₀ x₀ : ℝ} (hΩ : IsOpen Ω) (hmem : (γ₀, x₀) ∈ Ω) (hF : ContDiffOn ℝ 2 F Ω)
    (hF0 : F (γ₀, x₀) = 0) (hx0 : deriv (fun x ↦ F (γ₀, x)) x₀ = 0)
    (hγ_pos : 0 < deriv (fun γ ↦ F (γ, x₀)) γ₀)
    (hxx_pos : 0 < deriv (deriv (fun x ↦ F (γ₀, x))) x₀) :
    ∃ ε > (0 : ℝ), ∃ η > (0 : ℝ), ∃ η₀ ∈ Ioo 0 η,
      Ioo (γ₀ - η) (γ₀ + η) ×ˢ Ioo (x₀ - ε) (x₀ + ε) ⊆ Ω ∧
      (∀ γ ∈ Ioo (γ₀ - η₀) γ₀,
        ∃ x₁ ∈ Ioo (x₀ - ε) x₀, ∃ x₂ ∈ Ioo x₀ (x₀ + ε),
          F (γ, x₁) = 0 ∧ F (γ, x₂) = 0 ∧
          deriv (fun y ↦ F (γ, y)) x₁ < 0 ∧ 0 < deriv (fun y ↦ F (γ, y)) x₂ ∧
          ∀ x_init ∈ Ioo (x₀ - ε) x₂,
            ∃ x : ℝ → ℝ,
              x 0 = x_init ∧
              (∀ t ≥ 0, x t ∈ Ioo (x₀ - ε) x₂ ∧ HasDerivAt x (F (γ, x t)) t) ∧
              Tendsto x atTop (𝓝 x₁)) ∧
      (∀ γ ∈ Ioo γ₀ (γ₀ + η),
        (∀ y ∈ Ioo (x₀ - ε) (x₀ + ε), 0 < F (γ, y)) ∧
        ∀ ε' ∈ Ioo 0 ε, ∀ x : ℝ → ℝ, x 0 ∈ Ioo (x₀ - ε') (x₀ + ε') →
          (∀ t ≥ 0, x t ∈ Ioo (x₀ - ε') (x₀ + ε') →
            HasDerivWithinAt x (F (γ, x t)) (Ici 0) t) →
          ∃ T > 0, x T ∉ Ioo (x₀ - ε') (x₀ + ε')) := by
  let G : ℝ × ℝ → ℝ := fun p ↦ F (-p.1, p.2)
  let Ω' : Set (ℝ × ℝ) := (fun p : ℝ × ℝ ↦ (-p.1, p.2)) ⁻¹' Ω
  have hΩ' : IsOpen Ω' := hΩ.preimage (by fun_prop)
  have hmem' : (-γ₀, x₀) ∈ Ω' := by simpa [Ω'] using hmem
  have hG : ContDiffOn ℝ 2 G Ω' :=
    hF.comp (contDiff_fst.neg.prodMk contDiff_snd).contDiffOn fun _ h ↦ h
  have hGγ : deriv (fun μ ↦ G (μ, x₀)) (-γ₀) = -deriv (fun γ ↦ F (γ, x₀)) γ₀ := by
    simpa [G] using deriv_comp_neg (fun γ ↦ F (γ, x₀)) (-γ₀)
  obtain ⟨ε, hε, η, hη, η₀, hη₀, hsub', htrap, hesc⟩ :=
    saddleNode_trapping_vs_escape_supercritical hΩ' hmem' hG (by simpa [G] using hF0)
      (by simpa [G] using hx0) (by rw [hGγ]; linarith) (by simpa [G] using hxx_pos)
  refine ⟨ε, hε, η, hη, η₀, hη₀, ?_, ?_, ?_⟩
  · rintro ⟨γ, x⟩ ⟨hγ_in, hx_in⟩
    have hmem_neg : (-γ, x) ∈ Ioo (-γ₀ - η) (-γ₀ + η) ×ˢ Ioo (x₀ - ε) (x₀ + ε) :=
      ⟨⟨by linarith [hγ_in.2], by linarith [hγ_in.1]⟩, hx_in⟩
    simpa [Ω'] using hsub' hmem_neg
  · intro γ hγ_in
    have hneg_in : -γ ∈ Ioo (-γ₀) (-γ₀ + η₀) := ⟨by linarith [hγ_in.2], by linarith [hγ_in.1]⟩
    simpa [G] using htrap (-γ) hneg_in
  · intro γ hγ_in
    have hneg_in : -γ ∈ Ioo (-γ₀ - η) (-γ₀) := ⟨by linarith [hγ_in.2], by linarith [hγ_in.1]⟩
    simpa [G] using hesc (-γ) hneg_in

end Papers.arxiv_2302_07993
