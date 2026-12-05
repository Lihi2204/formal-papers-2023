module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zeynal Pashaei, Necat Gorentas, Roghayeh
   Abdi, "Topologized standard construction and locally quasinormal subgroups",
   arXiv:2302.13746, https://arxiv.org/abs/2302.13746. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.AlgebraicTopology.UniversalCover.WarsawCircle
public import Papers.arxiv_2302_13746.LocallyQuasinormal
import Mathlib.Topology.Homotopy.Lifting
import TauCeti.AlgebraicTopology.FundamentalGroup.Basic
import TauCeti.Topology.Circle.Loop
import TauCeti.Topology.Circle.Punctured

/-!
# Path-Connected Counterexamples Without Local Path Connectedness for Strong SLT Spaces

This module constructs a single pointed Hausdorff path-connected space
`(SineCylinderSpace, sineCylinderBasepoint)` under standard Lean axioms showing that the local
path-connectedness assumption `[LocallyPathConnectedSpace X]` added to Theorem 3.10 `→`,
Corollary 3.11, Proposition 3.12, and Corollary 3.13 in
`Papers.arxiv_2302_13746.LocallyQuasinormal` cannot be omitted.

`SineCylinderSpace` is formed from `TauCeti.WarsawCircle` by taking `S × Circle` over
`S = TauCeti.warsawClosedPart`, attaching `TauCeti.warsawArc × {1}`, and collapsing
`{(0, 0)} × Circle` to a point. Every point has an open neighborhood `V` with
`openLoopSubgroup V hw = ⊥` (`IsStrongSLT` and `smallLoopGroup = ⊥`), yet every open neighborhood
of the collapsed fiber contains full circle fibers at `x_k = 1 / (k + 1)`, placing the nontrivial
meridian loop class inside `spanierGroup`.

## Main declarations

* `Papers.arxiv_2302_13746.sineCylinderPreSet`, `SineCylinderPre`, `sineCylinderSetoid`,
  `SineCylinderSpace`, `sineCylinderBasepoint`: collapsed sine-curve cylinder over `WarsawCircle`.
* `Papers.arxiv_2302_13746.isStrongSLT_sineCylinderSpace`, `isStrongSLTAt_sineCylinderSpace`,
  `smallLoopGroup_sineCylinderSpace_eq_bot`, `smallLoopGroup_ne_spanierGroup_sineCylinderSpace`,
  `whiskerGroupTopology_ne_lassoGroupTopology_sineCylinderSpace`: strong `SLT` property and
  separation of subgroups and topologies on `SineCylinderSpace`.
* `Papers.arxiv_2302_13746.unrepaired_thm310_counterexample`,
  `unrepaired_cor311_counterexample`, `unrepaired_cor311_groupTopology_counterexample`,
  `unrepaired_prop312_counterexample`, `unrepaired_cor313_counterexample`: existential
  path-connected counterexamples without `[LocallyPathConnectedSpace]`.

## Source correspondence

* Section 3 (`main.tex` lines 239 and 426–466): witnesses the necessity of
  `[LocallyPathConnectedSpace X]` in Theorem 3.10 `→`, Corollary 3.11, Proposition 3.12, and
  Corollary 3.13.

## Formalization Notes

* Under `main.tex` line 239 and Definition 2.12 (`main.tex` line 337), strong `H`-SLT open sets `W`
  chosen at `y ∈ X` control loops in `W` based at `y`, whereas Spanier generators for the cover of
  all such `W` range over loops based at arbitrary `z ∈ W` in other path components of `W`;
  `(SineCylinderSpace, sineCylinderBasepoint)` with `H = ⊥` falsifies the unrepaired conclusions.
-/

public section
noncomputable section

open scoped Pointwise unitInterval
open Set Filter Topology TauCeti

namespace Papers.arxiv_2302_13746

/-! ### Ray parametrization of the Warsaw circle and path lifting -/

private abbrev wApex : WarsawCircle := ⟨(0, 0), Or.inl (Or.inr ⟨rfl, by norm_num, by norm_num⟩)⟩
private abbrev wBase : WarsawCircle :=
  ⟨(1, 0), Or.inl (Or.inl ⟨⟨by norm_num, le_rfl⟩, by simp [Real.sin_pi]⟩)⟩
private theorem wApex_mem_closedPart : wApex ∈ warsawClosedPart :=
  Or.inr ⟨rfl, by norm_num, by norm_num⟩
private theorem wBase_mem_closedPart : wBase ∈ warsawClosedPart :=
  Or.inl ⟨⟨by norm_num, le_rfl⟩, by simp [Real.sin_pi]⟩
private theorem warsaw_fst_nonneg (r : WarsawCircle) : 0 ≤ r.1.1 := by
  rcases r.2 with (⟨⟨h, _⟩, _⟩ | ⟨h, _⟩) | (⟨h, _⟩ | ⟨⟨h, _⟩, _⟩ | ⟨h, _⟩) <;> linarith
private theorem convex_mem_Ioc {a b c s : ℝ} (ha : a ∈ Ioc 0 c) (hb : b ∈ Ioc 0 c)
    (hs0 : 0 ≤ s) (hs1 : s ≤ 1) : (1 - s) * a + s * b ∈ Ioc 0 c := by
  refine ⟨?_, by nlinarith [ha.2, hb.2]⟩
  rcases eq_or_lt_of_le hs0 with rfl | hpos
  · linarith [ha.1]
  · linarith [mul_nonneg (sub_nonneg.mpr hs1) ha.1.le, mul_pos hpos hb.1]

private def warsawRayFun (t : ℝ) : ℝ × ℝ :=
  if t ≤ 1 then (t, Real.sin (Real.pi / t)) else if t ≤ 2 then (1, -2 * (t - 1))
  else if t ≤ 3 then (3 - t, -2) else (0, -2 + 3 * (t - 3))
private theorem continuous_warsawRayFun_comp {Z : Type*} [TopologicalSpace Z] {g : Z → ℝ}
    (hg : Continuous g) (hpos : ∀ z, 0 < g z) : Continuous (fun z ↦ warsawRayFun (g z)) := by
  change Continuous fun z : Z ↦
    if g z ≤ 1 then (g z, Real.sin (Real.pi / g z)) else if g z ≤ 2 then (1, -2 * (g z - 1))
    else if g z ≤ 3 then (3 - g z, -2) else (0, -2 + 3 * (g z - 3))
  exact Continuous.if_le
    (hg.prodMk (Real.continuous_sin.comp (continuous_const.div hg fun z ↦ (hpos z).ne')))
    (Continuous.if_le (by fun_prop) (Continuous.if_le (by fun_prop) (by fun_prop)
      hg continuous_const fun z hz ↦ by rw [hz]; norm_num)
      hg continuous_const fun z hz ↦ by rw [hz]; norm_num)
    hg continuous_const fun z hz ↦ by rw [hz]; norm_num [Real.sin_pi]
private theorem warsawRayFun_mem_circleSet {t : ℝ} (ht0 : 0 < t) (ht4 : t ≤ 4) :
    warsawRayFun t ∈ warsawCircleSet := by
  dsimp only [warsawRayFun]; split_ifs with h1 h2 h3
  · exact Or.inl (Or.inl ⟨⟨ht0, h1⟩, rfl⟩)
  · exact Or.inr (Or.inr (Or.inr ⟨rfl, by linarith, by linarith⟩))
  · exact Or.inr (Or.inr (Or.inl ⟨⟨by linarith, by linarith⟩, rfl⟩))
  · by_cases hlim : t ≤ 10 / 3 <;>
      [exact Or.inr (Or.inl ⟨rfl, by linarith, by linarith⟩);
       exact Or.inl (Or.inr ⟨rfl, by linarith, by linarith⟩)]
private theorem warsawRayFun_mem_closedPart_of_le_one {t : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1) :
    (⟨warsawRayFun t, warsawRayFun_mem_circleSet ht0 (by linarith)⟩ : WarsawCircle) ∈
      warsawClosedPart := by
  rw [mem_warsawClosedPart_iff]; left; dsimp only [warsawRayFun]
  rw [ite_eq_left_iff.mpr fun h ↦ absurd ht1 h]; exact ⟨⟨ht0, ht1⟩, rfl⟩
private theorem warsawRayFun_mem_closedPart_of_ge {t : ℝ} (htlo : 10 / 3 ≤ t) (ht4 : t ≤ 4) :
    (⟨warsawRayFun t, warsawRayFun_mem_circleSet (by linarith) ht4⟩ : WarsawCircle) ∈
      warsawClosedPart := by
  rw [mem_warsawClosedPart_iff]; right; dsimp only [warsawRayFun]
  split_ifs with h1 h2 h3 <;> [linarith; linarith; linarith; exact ⟨rfl, by linarith, by linarith⟩]

private def warsawParam (r : WarsawCircle) : ℝ :=
  if r.1.1 = 0 then 3 + (r.1.2 + 2) / 3
  else if r.1.2 = -2 then 3 - r.1.1 else if r.1.1 = 1 then 1 - r.1.2 / 2 else r.1.1
private theorem warsawParam_of_mem_sineCurve {r : WarsawCircle} (hr : r.1 ∈ warsawSineCurve) :
    warsawParam r = r.1.1 := by
  rcases hr with ⟨⟨hx0, _⟩, hy⟩; dsimp only [warsawParam]
  have hne2 : r.1.2 ≠ -2 := by linarith [Real.neg_one_le_sin (Real.pi / r.1.1)]
  simp only [hx0.ne', hne2, ↓reduceIte]
  split_ifs with hx_eq1 <;> [(rw [hy, hx_eq1, div_one, Real.sin_pi]; norm_num); rfl]
private theorem warsawParam_of_fst_eq_zero {r : WarsawCircle} (hr : r.1.1 = 0) :
    warsawParam r = 3 + (r.1.2 + 2) / 3 := by simp [warsawParam, hr]
private theorem warsawParam_of_snd_eq_neg_two {r : WarsawCircle} (hr : r.1.2 = -2) :
    warsawParam r = 3 - r.1.1 := by
  dsimp only [warsawParam]; split_ifs with hx0 <;> [(rw [hx0, hr]; norm_num); rfl]
private theorem warsawParam_of_fst_eq_one {r : WarsawCircle} (hr : r.1.1 = 1) :
    warsawParam r = 1 - r.1.2 / 2 := by
  dsimp only [warsawParam]; have hne0 : r.1.1 ≠ 0 := by linarith
  simp only [hne0, ↓reduceIte]; split_ifs with hy2 <;> [(rw [hr, hy2]; norm_num); simp]
private theorem warsawParam_mem_Ioc (r : WarsawCircle) : warsawParam r ∈ Ioc (0 : ℝ) 4 := by
  rcases r.2 with (hS | ⟨hx0, hy1, hy2⟩) | (⟨hx0, hy1, hy2⟩ | ⟨⟨hx1, hx2⟩, hy2⟩ | ⟨hx1, hy1, hy2⟩)
  · rw [warsawParam_of_mem_sineCurve hS]; exact ⟨hS.1.1, by linarith [hS.1.2]⟩
  · rw [warsawParam_of_fst_eq_zero hx0]; exact ⟨by linarith, by linarith⟩
  · rw [warsawParam_of_fst_eq_zero hx0]; exact ⟨by linarith, by linarith⟩
  · rw [warsawParam_of_snd_eq_neg_two hy2]; exact ⟨by linarith, by linarith⟩
  · rw [warsawParam_of_fst_eq_one hx1]; exact ⟨by linarith, by linarith⟩
private theorem warsawRayFun_warsawParam (r : WarsawCircle) :
    warsawRayFun (warsawParam r) = r.1 := by
  rcases r.2 with (hS | ⟨hx0, hy1, hy2⟩) | (⟨hx0, hy1, hy2⟩ | ⟨⟨hx1, hx2⟩, hy2⟩ | ⟨hx1, hy1, hy2⟩)
  · rw [warsawParam_of_mem_sineCurve hS]; dsimp only [warsawRayFun]
    rw [ite_eq_left_iff.mpr fun h ↦ absurd hS.1.2 h]; exact Prod.ext rfl hS.2.symm
  · rw [warsawParam_of_fst_eq_zero hx0]; dsimp only [warsawRayFun]
    split_ifs with h1 h2 h3 <;> [linarith; linarith; linarith; exact Prod.ext hx0.symm (by ring)]
  · rw [warsawParam_of_fst_eq_zero hx0]; dsimp only [warsawRayFun]
    split_ifs with h1 h2 h3 <;> [linarith; linarith; exact Prod.ext (by linarith) (by linarith);
      exact Prod.ext hx0.symm (by ring)]
  · rw [warsawParam_of_snd_eq_neg_two hy2]; dsimp only [warsawRayFun]
    split_ifs with h1 h2 h3 <;> [linarith; exact Prod.ext (by linarith) (by linarith);
      exact Prod.ext (by ring) hy2.symm; linarith]
  · rw [warsawParam_of_fst_eq_one hx1]; dsimp only [warsawRayFun]
    split_ifs with h1 h2 h3
    · rw [show 1 - r.1.2 / 2 = 1 by linarith, div_one, Real.sin_pi]
      exact Prod.ext hx1.symm (by linarith)
    · exact Prod.ext hx1.symm (by ring)
    · linarith
    · linarith
private theorem warsawParam_mem_closedPart_cases {r : WarsawCircle} (hr : r ∈ warsawClosedPart) :
    warsawParam r ≤ 1 ∨ 10 / 3 ≤ warsawParam r :=
  hr.elim (fun hS ↦ Or.inl ((warsawParam_of_mem_sineCurve hS).trans_le hS.1.2))
    fun ⟨hx0, hy1, _⟩ ↦ Or.inr (by rw [warsawParam_of_fst_eq_zero hx0]; linarith)

private theorem warsawArc_closed_and_continuousOn_param :
    IsClosed {r : WarsawCircle | r.1 ∈ warsawArc} ∧
      ContinuousOn warsawParam {r : WarsawCircle | r.1 ∈ warsawArc} := by
  let A₁ : Set WarsawCircle := {r | r.1.1 = 0 ∧ r.1.2 ∈ Icc (-2 : ℝ) (-1)}
  let A₂ : Set WarsawCircle := {r | r.1.1 ∈ Icc (0 : ℝ) 1 ∧ r.1.2 = -2}
  let A₃ : Set WarsawCircle := {r | r.1.1 = 1 ∧ r.1.2 ∈ Icc (-2 : ℝ) 0}
  have hEq : {r : WarsawCircle | r.1 ∈ warsawArc} = (A₁ ∪ A₂) ∪ A₃ := by
    ext r; simp [mem_warsawArc_iff, A₁, A₂, A₃, or_assoc]
  have hfst : Continuous fun r : WarsawCircle ↦ r.1.1 := continuous_fst.comp continuous_subtype_val
  have hsnd : Continuous fun r : WarsawCircle ↦ r.1.2 := continuous_snd.comp continuous_subtype_val
  have hC₁ : IsClosed A₁ := (isClosed_eq hfst continuous_const).inter (isClosed_Icc.preimage hsnd)
  have hC₂ : IsClosed A₂ := (isClosed_Icc.preimage hfst).inter (isClosed_eq hsnd continuous_const)
  have hC₃ : IsClosed A₃ := (isClosed_eq hfst continuous_const).inter (isClosed_Icc.preimage hsnd)
  have hOn₁ : ContinuousOn warsawParam A₁ :=
    ((by fun_prop : Continuous fun r : WarsawCircle ↦ 3 + (r.1.2 + 2) / 3)).continuousOn.congr
      fun _ hr ↦ warsawParam_of_fst_eq_zero hr.1
  have hOn₂ : ContinuousOn warsawParam A₂ :=
    ((by fun_prop : Continuous fun r : WarsawCircle ↦ 3 - r.1.1)).continuousOn.congr
      fun _ hr ↦ warsawParam_of_snd_eq_neg_two hr.2
  have hOn₃ : ContinuousOn warsawParam A₃ :=
    ((by fun_prop : Continuous fun r : WarsawCircle ↦ 1 - r.1.2 / 2)).continuousOn.congr
      fun _ hr ↦ warsawParam_of_fst_eq_one hr.1
  rw [hEq]; exact ⟨(hC₁.union hC₂).union hC₃,
    (hOn₁.union_of_isClosed hOn₂ hC₁ hC₂).union_of_isClosed hOn₃ (hC₁.union hC₂) hC₃⟩
private theorem isClosed_warsawClosedPart : IsClosed warsawClosedPart := by
  rw [show warsawClosedPart = (fun y : WarsawCircle ↦
      warsawQuotientHomeomorphCircle (Quotient.mk _ y)) ⁻¹' {(1 : Circle)} by
    ext y; simp only [mem_preimage, mem_singleton_iff]
    refine ⟨warsawQuotientHomeomorphCircle_mk_of_mem, fun h1 ↦ ?_⟩; by_contra hnot
    have hw := warsawQuotientHomeomorphCircle_mk_of_mem wApex_mem_closedPart
    rcases Quotient.exact (warsawQuotientHomeomorphCircle.injective (h1.trans hw.symm)) with
      rfl | ⟨hy, _⟩ <;> [exact hnot wApex_mem_closedPart; exact hnot hy]]
  exact isClosed_singleton.preimage
    (warsawQuotientHomeomorphCircle.continuous.comp continuous_quot_mk)
private theorem continuousOn_warsawParam_reg :
    ContinuousOn warsawParam {r : WarsawCircle | r.1.2 < -1 ∨ 0 < r.1.1} := by
  let U₁ : Set WarsawCircle := {r | r.1.2 < -1}
  let U₂ : Set WarsawCircle := {r | 0 < r.1.1}
  have hO₁ : IsOpen U₁ := isOpen_lt (continuous_snd.comp continuous_subtype_val) continuous_const
  have hO₂ : IsOpen U₂ := isOpen_lt continuous_const (continuous_fst.comp continuous_subtype_val)
  have hOn₁ : ContinuousOn warsawParam U₁ :=
    warsawArc_closed_and_continuousOn_param.2.mono fun r hr ↦ by
      rcases r.2 with (⟨_, hy⟩ | ⟨_, hy1, _⟩) | hA
      · exfalso; change r.1.2 < -1 at hr; linarith [Real.neg_one_le_sin (Real.pi / r.1.1)]
      · exfalso; change r.1.2 < -1 at hr; linarith
      · exact hA
  have hOn₂ : ContinuousOn warsawParam U₂ := by
    rw [continuousOn_iff_continuous_domRestrict]
    let B₁ : Set U₂ := {u | u.1 ∈ warsawClosedPart}
    let B₂ : Set U₂ := {u | u.1.1 ∈ warsawArc}
    have hCov : B₁ ∪ B₂ = univ := by
      ext u; simp only [mem_union, B₁, B₂, mem_ofPred_eq, mem_univ, iff_true]
      rcases u.1.2 with (h | h) | h <;>
        [exact Or.inl (Or.inl h); exact Or.inl (Or.inr h); exact Or.inr h]
    rw [← continuousOn_univ, ← hCov]
    exact ContinuousOn.union_of_isClosed
      (((by fun_prop : Continuous fun u : U₂ ↦ u.1.1.1)).continuousOn.congr fun u hu ↦
        hu.elim warsawParam_of_mem_sineCurve fun ⟨hx0, _⟩ ↦ absurd hx0 u.2.ne')
      ((warsawArc_closed_and_continuousOn_param.2.comp continuous_subtype_val.continuousOn
        fun _ hu ↦ hu).mono Subset.rfl)
      (isClosed_warsawClosedPart.preimage continuous_subtype_val)
      (warsawArc_closed_and_continuousOn_param.1.preimage continuous_subtype_val)
  exact hOn₁.union_of_isOpen hOn₂ hO₁ hO₂

private theorem mem_sineCurve_of_pos_of_gt_neg_two {r : WarsawCircle} (hx0 : 0 < r.1.1)
    (hx1 : r.1.1 < 1) (hy : -2 < r.1.2) : r.1 ∈ warsawSineCurve := by
  rcases r.2 with (hS | ⟨h0, _⟩) | (⟨h0, _⟩ | ⟨_, h2⟩ | ⟨h1, _⟩) <;>
    [exact hS; linarith; linarith; linarith; linarith]

private theorem continuous_warsawParam_comp {f : I → WarsawCircle} (hf : Continuous f) :
    Continuous (fun t : I ↦ warsawParam (f t)) := by
  rw [continuous_iff_continuousAt]; intro t₀
  let W_reg : Set WarsawCircle := {r | r.1.2 < -1 ∨ 0 < r.1.1}
  have hO_reg : IsOpen W_reg :=
    (isOpen_lt (continuous_snd.comp continuous_subtype_val) continuous_const).union
      (isOpen_lt continuous_const (continuous_fst.comp continuous_subtype_val))
  by_cases hreg : f t₀ ∈ W_reg
  · exact (continuousOn_warsawParam_reg.continuousAt (hO_reg.mem_nhds hreg)).comp hf.continuousAt
  · have hx0 : (f t₀).1.1 = 0 :=
      le_antisymm (not_lt.mp fun hpos ↦ hreg (Or.inr hpos)) (warsaw_fst_nonneg (f t₀))
    have hy0_ge : -1 ≤ (f t₀).1.2 := not_lt.mp fun hlt ↦ hreg (Or.inl hlt)
    let y₀ : ℝ := (f t₀).1.2
    have hnhds : {t : I | (f t).1.1 < 1 / 2 ∧ |(f t).1.2 - y₀| < 1 / 2} ∈ 𝓝 t₀ :=
      ((isOpen_lt (continuous_fst.comp (continuous_subtype_val.comp hf)) continuous_const).inter
        (isOpen_lt ((continuous_snd.comp (continuous_subtype_val.comp hf)).sub
          continuous_const).abs continuous_const)).mem_nhds
        ⟨by change (f t₀).1.1 < 1 / 2; rw [hx0]; norm_num,
         by change |(f t₀).1.2 - y₀| < 1 / 2; rw [sub_self, abs_zero]; norm_num⟩
    obtain ⟨δ, hδ_pos, hball⟩ := Metric.mem_nhds_iff.mp hnhds
    have hzero_ball : ∀ t ∈ Metric.ball t₀ δ, (f t).1.1 = 0 := by
      intro t ht; rcases eq_or_lt_of_le (warsaw_fst_nonneg (f t)) with h_eq | hx_pos
      · exact h_eq.symm
      · exfalso
        have huIcc_sub : uIcc t₀ t ⊆ Metric.ball t₀ δ := fun s hs ↦ by
          rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq, abs_lt] at ht ⊢
          rcases mem_uIcc.mp hs with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · have h1' : (t₀ : ℝ) ≤ s := h1; have h2' : (s : ℝ) ≤ t := h2; constructor <;> linarith
          · have h1' : (t : ℝ) ≤ s := h1; have h2' : (s : ℝ) ≤ t₀ := h2; constructor <;> linarith
        obtain ⟨k, hk⟩ := exists_nat_gt (1 / (f t).1.1)
        let x₁ : ℝ := 1 / (2 * (k : ℝ) + 1 / 2); let x₂ : ℝ := 1 / (2 * (k : ℝ) + 3 / 2)
        have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
        have hx₁_pos : 0 < x₁ := by dsimp [x₁]; positivity
        have hx₂_pos : 0 < x₂ := by dsimp [x₂]; positivity
        have hx₁_lt : x₁ < (f t).1.1 := by
          dsimp only [x₁]; rw [div_lt_iff₀ (by linarith)]
          have h1 := (div_lt_iff₀ hx_pos).mp hk; nlinarith
        have hx₂_lt : x₂ < (f t).1.1 :=
          lt_of_le_of_lt (one_div_le_one_div_of_le (by linarith) (by linarith)) hx₁_lt
        have hcont_fst : ContinuousOn (fun s : I ↦ (f s).1.1) (uIcc t₀ t) :=
          (continuous_fst.comp (continuous_subtype_val.comp hf)).continuousOn
        obtain ⟨s₁, hs₁_u, hs₁_eq⟩ := intermediate_value_uIcc hcont_fst
          (by rw [hx0, uIcc_of_le hx_pos.le]; exact ⟨hx₁_pos.le, hx₁_lt.le⟩ : x₁ ∈ _)
        obtain ⟨s₂, hs₂_u, hs₂_eq⟩ := intermediate_value_uIcc hcont_fst
          (by rw [hx0, uIcc_of_le hx_pos.le]; exact ⟨hx₂_pos.le, hx₂_lt.le⟩ : x₂ ∈ _)
        dsimp only at hs₁_eq hs₂_eq
        have hb₁ := hball (huIcc_sub hs₁_u); have hb₂ := hball (huIcc_sub hs₂_u)
        have hS₁ := mem_sineCurve_of_pos_of_gt_neg_two (hs₁_eq ▸ hx₁_pos) (by linarith [hb₁.1])
          (by linarith [(abs_lt.mp hb₁.2).1])
        have hS₂ := mem_sineCurve_of_pos_of_gt_neg_two (hs₂_eq ▸ hx₂_pos) (by linarith [hb₂.1])
          (by linarith [(abs_lt.mp hb₂.2).1])
        have hy₁_val : (f s₁).1.2 = 1 := by
          rw [hS₁.2, hs₁_eq, show Real.pi / x₁ = Real.pi / 2 + (k : ℝ) * (2 * Real.pi) by
            dsimp only [x₁]; rw [one_div, div_inv_eq_mul]; ring,
            Real.sin_add_nat_mul_two_pi, Real.sin_pi_div_two]
        have hy₂_val : (f s₂).1.2 = -1 := by
          rw [hS₂.2, hs₂_eq, show Real.pi / x₂ =
              -(Real.pi / 2) + ((k + 1 : ℕ) : ℝ) * (2 * Real.pi) by
            dsimp only [x₂]; rw [one_div, div_inv_eq_mul]; push_cast; ring,
            Real.sin_add_nat_mul_two_pi, Real.sin_neg, Real.sin_pi_div_two]
        linarith [abs_lt.mp hb₁.2, abs_lt.mp hb₂.2]
    exact ((by fun_prop : Continuous fun t : I ↦ 3 + ((f t).1.2 + 2) / 3)).continuousAt.congr
      (mem_of_superset (Metric.ball_mem_nhds t₀ hδ_pos) fun t ht ↦
        (warsawParam_of_fst_eq_zero (hzero_ball t ht)).symm)

private instance instPathConnectedSpaceWarsawCircle : PathConnectedSpace WarsawCircle := by
  refine PathConnectedSpace.mk ⟨wBase⟩ fun r₁ r₂ ↦ ?_
  let g : I → ℝ := fun s ↦ (1 - (s : ℝ)) * warsawParam r₁ + (s : ℝ) * warsawParam r₂
  have hg_mem : ∀ s : I, g s ∈ Ioc (0 : ℝ) 4 := fun s ↦
    convex_mem_Ioc (warsawParam_mem_Ioc r₁) (warsawParam_mem_Ioc r₂) s.2.1 s.2.2
  exact ⟨⟨⟨fun s ↦ ⟨warsawRayFun (g s), warsawRayFun_mem_circleSet (hg_mem s).1 (hg_mem s).2⟩,
    Continuous.subtype_mk (continuous_warsawRayFun_comp (by fun_prop) fun s ↦ (hg_mem s).1) _⟩,
    Subtype.ext (by simp [g, warsawRayFun_warsawParam]),
    Subtype.ext (by simp [g, warsawRayFun_warsawParam])⟩⟩

private theorem warsawCircle_loop_homotopic_refl {r : WarsawCircle} (γ : Path r r) :
    γ.Homotopic (Path.refl r) := by
  let τ : I → ℝ := fun t ↦ warsawParam (γ t)
  have hτ_cont : Continuous τ := continuous_warsawParam_comp γ.continuous
  let Hτ : I × I → ℝ := fun p ↦ (1 - (p.1 : ℝ)) * τ p.2 + (p.1 : ℝ) * warsawParam r
  have hHτ_mem : ∀ p : I × I, Hτ p ∈ Ioc (0 : ℝ) 4 := fun p ↦
    convex_mem_Ioc (warsawParam_mem_Ioc (γ p.2)) (warsawParam_mem_Ioc r) p.1.2.1 p.1.2.2
  exact Path.homotopic_of_continuous_square
    (fun p ↦ ⟨warsawRayFun (Hτ p), warsawRayFun_mem_circleSet (hHτ_mem p).1 (hHτ_mem p).2⟩)
    (Continuous.subtype_mk (continuous_warsawRayFun_comp (by fun_prop) fun p ↦ (hHτ_mem p).1) _)
    (fun t ↦ Subtype.ext (by simp [Hτ, τ, warsawRayFun_warsawParam]))
    (fun t ↦ Subtype.ext (by simp [Hτ, warsawRayFun_warsawParam]))
    (fun s ↦ Subtype.ext <| by dsimp only [Hτ, τ]; rw [γ.source,
      show (1 - (s : ℝ)) * warsawParam r + (s : ℝ) * warsawParam r = warsawParam r by ring,
      warsawRayFun_warsawParam])
    (fun s ↦ Subtype.ext <| by dsimp only [Hτ, τ]; rw [γ.target,
      show (1 - (s : ℝ)) * warsawParam r + (s : ℝ) * warsawParam r = warsawParam r by ring,
      warsawRayFun_warsawParam])

/-! ### Construction of `SineCylinderSpace` -/

/-- The pre-quotient subspace of `WarsawCircle × Circle` consisting of the cylinder over
`warsawClosedPart` together with the closing arc at angle `1`. -/
@[expose] def sineCylinderPreSet : Set (WarsawCircle × Circle) :=
  {p | p.1 ∈ warsawClosedPart ∨ p.2 = 1}

/-- Defining formula for `sineCylinderPreSet`. -/
theorem sineCylinderPreSet_def :
    sineCylinderPreSet = {p : WarsawCircle × Circle | p.1 ∈ warsawClosedPart ∨ p.2 = 1} := rfl

/-- Membership characterization for `sineCylinderPreSet`. -/
@[simp, grind =]
theorem mem_sineCylinderPreSet_iff {p : WarsawCircle × Circle} :
    p ∈ sineCylinderPreSet ↔ p.1 ∈ warsawClosedPart ∨ p.2 = 1 := Iff.rfl

/-- Subtype wrapper for `sineCylinderPreSet`. -/
abbrev SineCylinderPre : Type := sineCylinderPreSet

/-- Equivalence relation on `SineCylinderPre` collapsing the circle fiber over `(0, 0)`. -/
@[expose] def sineCylinderSetoid : Setoid SineCylinderPre where
  r a b := a = b ∨ (a.1.1.1 = (0, 0) ∧ b.1.1.1 = (0, 0))
  iseqv := ⟨fun _ ↦ Or.inl rfl,
    fun h ↦ h.elim (fun e ↦ Or.inl e.symm) (fun ⟨ha, hb⟩ ↦ Or.inr ⟨hb, ha⟩),
    fun hab hbc ↦ hab.elim (fun e ↦ e ▸ hbc) fun ⟨ha, hb⟩ ↦
      hbc.elim (fun e ↦ Or.inr ⟨ha, e ▸ hb⟩) fun ⟨_, hc⟩ ↦ Or.inr ⟨ha, hc⟩⟩

/-- Equivalence characterization for `sineCylinderSetoid`. -/
@[simp, grind =]
theorem sineCylinderSetoid_rel_iff {a b : SineCylinderPre} :
    sineCylinderSetoid.r a b ↔ a = b ∨ (a.1.1.1 = (0, 0) ∧ b.1.1.1 = (0, 0)) := Iff.rfl

/-- The collapsed sine-curve cylinder over the Warsaw circle. -/
abbrev SineCylinderSpace : Type := Quotient sineCylinderSetoid

/-- Defining formula for `SineCylinderSpace`. -/
theorem SineCylinderSpace_def : SineCylinderSpace = Quotient sineCylinderSetoid := rfl

private abbrev sineCylinderMk (p : SineCylinderPre) : SineCylinderSpace :=
  Quotient.mk sineCylinderSetoid p
@[fun_prop] private theorem continuous_sineCylinderMk : Continuous sineCylinderMk :=
  continuous_quot_mk
private abbrev sineCylinderApex : SineCylinderSpace :=
  sineCylinderMk ⟨(wApex, 1), Or.inl wApex_mem_closedPart⟩

/-- The distinguished basepoint `[((1, 0), 1)]` in `SineCylinderSpace`. -/
@[expose] def sineCylinderBasepoint : SineCylinderSpace :=
  Quotient.mk sineCylinderSetoid
    ⟨(⟨(1, 0), Or.inl (Or.inl ⟨⟨by norm_num, le_rfl⟩, by simp [Real.sin_pi]⟩)⟩, 1),
      Or.inl (Or.inl ⟨⟨by norm_num, le_rfl⟩, by simp [Real.sin_pi]⟩)⟩

/-- Defining formula for `sineCylinderBasepoint`. -/
theorem sineCylinderBasepoint_def :
    sineCylinderBasepoint = Quotient.mk sineCylinderSetoid
      ⟨(⟨(1, 0), Or.inl (Or.inl ⟨⟨by norm_num, le_rfl⟩, by simp [Real.sin_pi]⟩)⟩, 1),
        Or.inl (Or.inl ⟨⟨by norm_num, le_rfl⟩, by simp [Real.sin_pi]⟩)⟩ := rfl

private def projW : SineCylinderSpace → WarsawCircle :=
  Quotient.lift (fun p : SineCylinderPre ↦ p.1.1) fun _ _ hab ↦
    hab.elim (fun e ↦ e ▸ rfl) fun ⟨ha, hb⟩ ↦ Subtype.ext (ha.trans hb.symm)
@[fun_prop] private theorem continuous_projW : Continuous projW :=
  continuous_quot_lift _ (continuous_fst.comp continuous_subtype_val)

private theorem eq_apex_iff {w : SineCylinderSpace} :
    w = sineCylinderApex ↔ (projW w).1 = (0, 0) := by
  refine Quotient.inductionOn w fun p ↦ ?_
  change Quotient.mk sineCylinderSetoid p = sineCylinderApex ↔ p.1.1.1 = (0, 0)
  rw [Quotient.eq, sineCylinderSetoid_rel_iff]
  exact ⟨fun h ↦ h.elim (fun heq ↦ by rw [heq]) And.left, fun hp ↦ Or.inr ⟨hp, rfl⟩⟩
private def projCRaw (p : SineCylinderPre) : Circle :=
  let _ := Classical.propDecidable (p.1.1.1 = (0, 0)); if p.1.1.1 = (0, 0) then 1 else p.1.2
private def projC : SineCylinderSpace → Circle :=
  Quotient.lift projCRaw fun _ _ hab ↦
    hab.elim (fun e ↦ e ▸ rfl) fun ⟨ha, hb⟩ ↦ by simp [projCRaw, ha, hb]
private theorem projC_mk_of_ne {p : SineCylinderPre} (hp : p.1.1.1 ≠ (0, 0)) :
    projC (sineCylinderMk p) = p.1.2 := by change projCRaw p = p.1.2; simp [projCRaw, hp]
private theorem projC_eq_one_of_not_closedPart {w : SineCylinderSpace}
    (hw : projW w ∉ warsawClosedPart) : projC w = 1 := by
  refine Quotient.inductionOn w (fun p hp ↦ ?_) hw; change projCRaw p = 1; dsimp only [projCRaw]
  split_ifs with h0 <;> [rfl; exact p.2.elim (fun hC ↦ absurd hC hp) id]
private theorem mem_preSet_proj_of_ne_apex {w : SineCylinderSpace} (hw : w ≠ sineCylinderApex) :
    (projW w, projC w) ∈ sineCylinderPreSet := by
  refine Quotient.inductionOn w (fun p hp ↦ ?_) hw
  have hp0 : p.1.1.1 ≠ (0, 0) := fun h0 ↦ hp (eq_apex_iff.mpr h0)
  change (p.1.1, projC (sineCylinderMk p)) ∈ sineCylinderPreSet; rw [projC_mk_of_ne hp0]; exact p.2
private theorem mk_proj_of_ne_apex {w : SineCylinderSpace} (hw : w ≠ sineCylinderApex) :
    sineCylinderMk ⟨(projW w, projC w), mem_preSet_proj_of_ne_apex hw⟩ = w := by
  refine Quotient.inductionOn w (fun p hp ↦ ?_) hw
  exact congrArg sineCylinderMk
    (Subtype.ext (Prod.ext rfl (projC_mk_of_ne fun h0 ↦ hp (eq_apex_iff.mpr h0))))
private theorem isOpen_ne_apex : IsOpen {w : SineCylinderSpace | w ≠ sineCylinderApex} := by
  rw [show {w : SineCylinderSpace | w ≠ sineCylinderApex} =
    (fun w : SineCylinderSpace ↦ (projW w).1) ⁻¹' {(0, 0)}ᶜ by ext w; simp [eq_apex_iff]]
  exact isClosed_singleton.isOpen_compl.preimage (continuous_subtype_val.comp continuous_projW)
private theorem continuousOn_projC_ne_apex :
    ContinuousOn projC {w : SineCylinderSpace | w ≠ sineCylinderApex} := by
  rw [continuousOn_iff_continuous_domRestrict, continuous_def]; intro U hU
  have hOpenInter : IsOpen ({w : SineCylinderSpace | w ≠ sineCylinderApex} ∩ projC ⁻¹' U) := by
    rw [← isQuotientMap_quotient_mk'.isOpen_preimage]
    have hPre : sineCylinderMk ⁻¹' ({w : SineCylinderSpace | w ≠ sineCylinderApex} ∩ projC ⁻¹' U) =
        {p : SineCylinderPre | p.1.1.1 ≠ (0, 0) ∧ p.1.2 ∈ U} := by
      ext p; simp only [mem_preimage, mem_inter_iff, mem_ofPred_eq]
      refine ⟨fun ⟨hne, hU'⟩ ↦ ?_, fun ⟨hp0, hpU⟩ ↦ ⟨fun heq ↦ hp0 (eq_apex_iff.mp heq), ?_⟩⟩
      · have hp0 : p.1.1.1 ≠ (0, 0) := fun h0 ↦ hne (eq_apex_iff.mpr h0)
        exact ⟨hp0, projC_mk_of_ne hp0 ▸ hU'⟩
      · rwa [projC_mk_of_ne hp0]
    change IsOpen (sineCylinderMk ⁻¹' _); rw [hPre]
    exact (isClosed_singleton.isOpen_compl.preimage
      (continuous_subtype_val.comp (continuous_fst.comp continuous_subtype_val))).inter
      (hU.preimage (continuous_snd.comp continuous_subtype_val))
  exact isOpen_induced_iff.mpr ⟨_, hOpenInter,
    by ext ⟨w, hw⟩; exact ⟨fun h ↦ h.2, fun h ↦ ⟨hw, h⟩⟩⟩

/-- `SineCylinderSpace` is a Hausdorff (`T2`) topological space. -/
instance instT2SpaceSineCylinderSpace : T2Space SineCylinderSpace := by
  refine ⟨fun w₁ w₂ hne ↦ ?_⟩
  by_cases hW : projW w₁ = projW w₂
  · have hw₁ : w₁ ≠ sineCylinderApex := fun h1 ↦ hne <| h1.trans <|
      (eq_apex_iff.mpr (congrArg Subtype.val (hW.symm.trans (congrArg projW h1)))).symm
    have hw₂ : w₂ ≠ sineCylinderApex := fun h2 ↦ hne <|
      (eq_apex_iff.mpr (congrArg Subtype.val (hW.trans (congrArg projW h2)))).trans h2.symm
    have hCne : projC w₁ ≠ projC w₂ := fun hC ↦ hne <| by
      rw [← mk_proj_of_ne_apex hw₁, ← mk_proj_of_ne_apex hw₂]
      exact congrArg sineCylinderMk (Subtype.ext (Prod.ext hW hC))
    obtain ⟨V₁, V₂, hV₁, hV₂, hc₁, hc₂, hdisj⟩ := t2_separation hCne
    exact ⟨{w | w ≠ sineCylinderApex} ∩ projC ⁻¹' V₁, {w | w ≠ sineCylinderApex} ∩ projC ⁻¹' V₂,
      continuousOn_projC_ne_apex.isOpen_inter_preimage isOpen_ne_apex hV₁,
      continuousOn_projC_ne_apex.isOpen_inter_preimage isOpen_ne_apex hV₂, ⟨hw₁, hc₁⟩, ⟨hw₂, hc₂⟩,
      disjoint_left.mpr fun _ ⟨_, hm₁⟩ ⟨_, hm₂⟩ ↦ disjoint_left.mp hdisj hm₁ hm₂⟩
  · obtain ⟨U₁, U₂, hU₁, hU₂, hm₁, hm₂, hdisj⟩ := t2_separation hW
    exact ⟨projW ⁻¹' U₁, projW ⁻¹' U₂, hU₁.preimage continuous_projW,
      hU₂.preimage continuous_projW, hm₁, hm₂, hdisj.preimage projW⟩

/-- `SineCylinderSpace` is path-connected. -/
instance instPathConnectedSpaceSineCylinderSpace : PathConnectedSpace SineCylinderSpace := by
  have hPre : ∀ p : SineCylinderPre, Joined p ⟨(wBase, 1), Or.inl wBase_mem_closedPart⟩ := by
    rintro ⟨⟨r, ζ⟩, hp⟩; obtain ⟨γW⟩ := PathConnectedSpace.joined r wBase
    let pBase : Path (⟨(r, 1), Or.inr rfl⟩ : SineCylinderPre)
        ⟨(wBase, 1), Or.inl wBase_mem_closedPart⟩ :=
      ⟨⟨fun t ↦ ⟨(γW t, 1), Or.inr rfl⟩,
        Continuous.subtype_mk (γW.continuous.prodMk continuous_const) _⟩,
       Subtype.ext (Prod.ext γW.source rfl), Subtype.ext (Prod.ext γW.target rfl)⟩
    rcases hp with hrC | hζ1
    · let θ : ℝ := Complex.arg (ζ : ℂ)
      have hexpθ : Circle.exp θ = ζ := Subtype.ext (by simp [θ])
      exact ⟨(⟨⟨fun t ↦ ⟨(r, Circle.exp ((1 - (t : ℝ)) * θ)), Or.inl hrC⟩,
        Continuous.subtype_mk
          (continuous_const.prodMk (Circle.exp.continuous.comp (by fun_prop))) _⟩,
        Subtype.ext (Prod.ext rfl (by simp [hexpθ])), Subtype.ext (Prod.ext rfl (by simp))⟩ :
          Path (⟨(r, ζ), Or.inl hrC⟩ : SineCylinderPre) ⟨(r, 1), Or.inr rfl⟩).trans pBase⟩
    · change ζ = 1 at hζ1; subst hζ1; exact ⟨pBase⟩
  refine PathConnectedSpace.mk ⟨sineCylinderBasepoint⟩ fun w₁ w₂ ↦ ?_
  obtain ⟨p₁, rfl⟩ := Quotient.exists_rep w₁; obtain ⟨p₂, rfl⟩ := Quotient.exists_rep w₂
  exact ((hPre p₁).trans (hPre p₂).symm).map continuous_sineCylinderMk

/-! ### Tube neighborhood around the apex and triviality of local open-loop subgroups -/

private theorem exists_dist_lt_mem_of_nhds_apex {W : Set SineCylinderSpace}
    (hW : W ∈ 𝓝 sineCylinderApex) :
    ∃ ε > 0, ∀ p : SineCylinderPre, dist p.1.1.1 (0, 0) < ε → sineCylinderMk p ∈ W := by
  obtain ⟨U, hUW, hU_open, _⟩ := mem_nhds_iff.mp hW
  let fib : Circle → SineCylinderPre := fun ζ ↦ ⟨(wApex, ζ), Or.inl wApex_mem_closedPart⟩
  have hball_ex : ∀ ζ : Circle, ∃ r > 0, Metric.ball (fib ζ) r ⊆ sineCylinderMk ⁻¹' U := fun ζ ↦
    Metric.isOpen_iff.mp (hU_open.preimage continuous_sineCylinderMk) (fib ζ) (by
      have heq : sineCylinderMk (fib ζ) = sineCylinderApex := eq_apex_iff.mpr rfl
      change sineCylinderMk (fib ζ) ∈ U; rwa [heq])
  choose r hr_pos hr_sub using hball_ex
  obtain ⟨F, hF_cov⟩ := isCompact_univ.elim_finite_subcover (fun ζ : Circle ↦ Metric.ball ζ (r ζ))
    (fun _ ↦ Metric.isOpen_ball) (fun ζ _ ↦ mem_iUnion.mpr ⟨ζ, Metric.mem_ball_self (hr_pos ζ)⟩)
  have hF_ne : F.Nonempty :=
    let ⟨ζ, hζ⟩ := mem_iUnion₂.mp (hF_cov (mem_univ (1 : Circle))); ⟨ζ, hζ.1⟩
  refine ⟨F.inf' hF_ne r, (Finset.lt_inf'_iff hF_ne).mpr (fun ζ _ ↦ hr_pos ζ), fun p hp ↦ ?_⟩
  obtain ⟨ζ, hζF, hpζ⟩ := mem_iUnion₂.mp (hF_cov (mem_univ p.1.2))
  refine hUW (hr_sub ζ ?_); rw [Metric.mem_ball, Subtype.dist_eq, Prod.dist_eq, Subtype.dist_eq]
  exact max_lt (lt_of_lt_of_le hp (Finset.inf'_le r hζF)) hpζ
private def mkLimitPair (q : ℝ × Circle) : SineCylinderSpace :=
  have hmem : max (-1 : ℝ) (min 1 q.1) ∈ Icc (-1 : ℝ) 1 :=
    ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩
  sineCylinderMk ⟨(⟨(0, max (-1) (min 1 q.1)), Or.inl (Or.inr ⟨rfl, hmem⟩)⟩, q.2),
    Or.inl (Or.inr ⟨rfl, hmem⟩)⟩
private theorem continuous_mkLimitPair : Continuous mkLimitPair :=
  continuous_sineCylinderMk.comp (Continuous.subtype_mk
    ((Continuous.subtype_mk (by fun_prop) _).prodMk continuous_snd) _)
private theorem mkLimitPair_of_mem {y : ℝ} (hy : y ∈ Icc (-1 : ℝ) 1) (ζ : Circle) :
    mkLimitPair (y, ζ) = sineCylinderMk
      ⟨(⟨(0, y), Or.inl (Or.inr ⟨rfl, hy⟩)⟩, ζ), Or.inl (Or.inr ⟨rfl, hy⟩)⟩ := by
  dsimp only [mkLimitPair]
  have hclamp : max (-1 : ℝ) (min 1 y) = y := by rw [min_eq_right hy.2, max_eq_right hy.1]
  exact congrArg sineCylinderMk (Subtype.ext (Prod.ext (Subtype.ext (Prod.ext rfl hclamp)) rfl))
private theorem mkLimitPair_zero (ζ : Circle) : mkLimitPair (0, ζ) = sineCylinderApex :=
  (mkLimitPair_of_mem ⟨by norm_num, by norm_num⟩ ζ).trans (eq_apex_iff.mpr rfl)
private theorem openLoopSubgroup_eq_bot_of_apex :
    ∃ (V : Set SineCylinderSpace) (_ : IsOpen V) (h : sineCylinderApex ∈ V),
      openLoopSubgroup V h = ⊥ := by
  let V : Set SineCylinderSpace :=
    {w | (projW w).1.1 < 1 / 2 ∧ (projW w).1.2 ∈ Ioo (-1 / 2 : ℝ) (1 / 2)}
  have hV_open : IsOpen V :=
    (isOpen_lt (continuous_fst.comp (continuous_subtype_val.comp continuous_projW))
      continuous_const).inter
      (isOpen_Ioo.preimage (continuous_snd.comp (continuous_subtype_val.comp continuous_projW)))
  have hapexV : sineCylinderApex ∈ V := by
    change wApex.1.1 < 1 / 2 ∧ wApex.1.2 ∈ Ioo (-1 / 2 : ℝ) (1 / 2); norm_num
  refine ⟨V, hV_open, hapexV, eq_bot_iff.mpr fun g hg ↦ ?_⟩
  obtain ⟨γ, hγV, rfl⟩ := mem_openLoopSubgroup_iff.mp hg
  have hγ_fst_zero : ∀ t : I, (projW (γ t)).1.1 = 0 := by
    intro t; let τ : I → ℝ := fun s ↦ warsawParam (projW (γ s))
    have hτ_cont : Continuous τ := continuous_warsawParam_comp (continuous_projW.comp γ.continuous)
    have hτ0 : τ 0 = 11 / 3 := by
      change warsawParam (projW (γ 0)) = 11 / 3; rw [γ.source]
      change warsawParam wApex = 11 / 3; rw [warsawParam_of_fst_eq_zero rfl]; norm_num
    have hτ_ne3 : ∀ s : I, τ s ≠ 3 := fun s hs ↦ by
      have hpar := warsawRayFun_warsawParam (projW (γ s)); dsimp only [τ] at hs; rw [hs] at hpar
      have hy_eq : (projW (γ s)).1.2 = -2 := by rw [← hpar]; norm_num [warsawRayFun]
      linarith [(hγV s).2.1]
    have hτ_gt3 : 3 < τ t := by
      by_contra hle; push Not at hle
      obtain ⟨s, _, hs3⟩ := intermediate_value_Icc' (show (0 : I) ≤ t from t.2.1)
        hτ_cont.continuousOn (⟨hle, by linarith⟩ : (3 : ℝ) ∈ Icc (τ t) (τ 0))
      exact hτ_ne3 s hs3
    by_contra hx_ne
    have hS := mem_sineCurve_of_pos_of_gt_neg_two
      (lt_of_le_of_ne (warsaw_fst_nonneg _) (Ne.symm hx_ne))
      (by linarith [(hγV t).1]) (by linarith [(hγV t).2.1])
    have hτ_le1 : τ t ≤ 1 := by dsimp only [τ]; rw [warsawParam_of_mem_sineCurve hS]; exact hS.1.2
    linarith
  have hγ_y_mem : ∀ p : I × I, (1 - (p.1 : ℝ)) * (projW (γ p.2)).1.2 ∈ Icc (-1 : ℝ) 1 := fun p ↦
    ⟨by nlinarith [(hγV p.2).2.1, (hγV p.2).2.2, p.1.2.1, p.1.2.2],
     by nlinarith [(hγV p.2).2.1, (hγV p.2).2.2, p.1.2.1, p.1.2.2]⟩
  let H : I × I → SineCylinderSpace := fun p ↦
    mkLimitPair ((1 - (p.1 : ℝ)) * (projW (γ p.2)).1.2, projC (γ p.2))
  have hH_cont : Continuous H := by
    rw [continuous_iff_continuousAt]; intro p₀
    by_cases hprod : (1 - (p₀.1 : ℝ)) * (projW (γ p₀.2)).1.2 = 0
    · have hH_p₀ : H p₀ = sineCylinderApex := by dsimp only [H]; rw [hprod, mkLimitPair_zero]
      rw [ContinuousAt, hH_p₀, tendsto_def]; intro W hW
      obtain ⟨ε, hε, htube⟩ := exists_dist_lt_mem_of_nhds_apex hW
      let φ : I × I → ℝ := fun p ↦ |(1 - (p.1 : ℝ)) * (projW (γ p.2)).1.2|
      have hφ_cont : Continuous φ := by fun_prop
      have hφ_p₀ : φ p₀ < ε := by dsimp only [φ]; rw [hprod, abs_zero]; exact hε
      refine mem_of_superset ((isOpen_lt hφ_cont continuous_const).mem_nhds hφ_p₀) fun p hp ↦ ?_
      change mkLimitPair _ ∈ W; rw [mkLimitPair_of_mem (hγ_y_mem p)]; apply htube
      rw [Prod.dist_eq, dist_self, max_eq_right dist_nonneg, Real.dist_eq, sub_zero]; exact hp
    · have hγ_ne_apex : γ p₀.2 ≠ sineCylinderApex := fun heq ↦
        right_ne_zero_of_mul hprod (congrArg Prod.snd (eq_apex_iff.mp heq))
      have hcontC : ContinuousAt (fun p : I × I ↦ projC (γ p.2)) p₀ :=
        ContinuousAt.comp (continuousOn_projC_ne_apex.continuousAt
          (isOpen_ne_apex.mem_nhds hγ_ne_apex)) (γ.continuous.comp continuous_snd).continuousAt
      have hcontY : ContinuousAt (fun p : I × I ↦ (1 - (p.1 : ℝ)) * (projW (γ p.2)).1.2) p₀ :=
        ((by fun_prop : Continuous fun p : I × I ↦
          (1 - (p.1 : ℝ)) * (projW (γ p.2)).1.2)).continuousAt
      exact continuous_mkLimitPair.continuousAt.comp (hcontY.prodMk hcontC)
  have hhom : γ.Homotopic (Path.refl sineCylinderApex) := Path.homotopic_of_continuous_square H
    hH_cont
    (fun t ↦ by
      by_cases ht : γ t = sineCylinderApex
      · dsimp only [H]; rw [ht]; change mkLimitPair ((1 - 0) * 0, _) = _
        rw [mul_zero, mkLimitPair_zero]
      · dsimp only [H]
        have hy : (projW (γ t)).1.2 ∈ Icc (-1 : ℝ) 1 := by simpa using hγ_y_mem (0, t)
        rw [Icc.coe_zero, sub_zero, one_mul, mkLimitPair_of_mem hy]
        refine Eq.trans ?_ (mk_proj_of_ne_apex ht); exact congrArg sineCylinderMk
          (Subtype.ext (Prod.ext (Subtype.ext (Prod.ext (hγ_fst_zero t).symm rfl)) rfl)))
    (fun _ ↦ by dsimp only [H]; rw [Icc.coe_one, sub_self, zero_mul, mkLimitPair_zero]; rfl)
    (fun s ↦ by dsimp only [H]; rw [γ.source]
                change mkLimitPair ((1 - (s : ℝ)) * 0, _) = _; rw [mul_zero, mkLimitPair_zero])
    (fun s ↦ by dsimp only [H]; rw [γ.target]
                change mkLimitPair ((1 - (s : ℝ)) * 0, _) = _; rw [mul_zero, mkLimitPair_zero])
  rw [Path.Homotopic.Quotient.eq.mpr hhom, fromPath_mk_refl, Subgroup.mem_bot]

/-! ### Rotated chord homotopy on punctured circles and triviality at non-apex points -/

private theorem rot_inv_mul_ne_neg_one {ζ z : Circle} (hz : z ≠ -ζ) : ζ⁻¹ * z ≠ -1 := fun h ↦
  hz (by calc z = ζ * (ζ⁻¹ * z) := by group
    _ = ζ * (-1) := by rw [h]
    _ = -ζ := by simp)
private def circleRotChord (ζ : Circle) (s : I) (z : Circle) (hz : z ≠ -ζ) : Circle :=
  ζ * (TauCeti.circleChordHomotopy (s, ⟨ζ⁻¹ * z, rot_inv_mul_ne_neg_one hz⟩)).1
private theorem circleRotChord_zero {ζ z : Circle} (hz : z ≠ -ζ) :
    circleRotChord ζ 0 z hz = z := by
  dsimp only [circleRotChord]; have h0 := congrArg Subtype.val
    (TauCeti.circleChordHomotopy.apply_zero ⟨ζ⁻¹ * z, rot_inv_mul_ne_neg_one hz⟩)
  change (TauCeti.circleChordHomotopy (0, _)).1 = ζ⁻¹ * z at h0; rw [h0]; group
private theorem circleRotChord_one {ζ z : Circle} (hz : z ≠ -ζ) :
    circleRotChord ζ 1 z hz = ζ := by
  dsimp only [circleRotChord]; have h1 := congrArg Subtype.val
    (TauCeti.circleChordHomotopy.apply_one ⟨ζ⁻¹ * z, rot_inv_mul_ne_neg_one hz⟩)
  change (TauCeti.circleChordHomotopy (1, _)).1 = 1 at h1; rw [h1, mul_one]
private theorem circleRotChord_of_eq {ζ z : Circle} (s : I) (hz : z ≠ -ζ) (heq : z = ζ) :
    circleRotChord ζ s z hz = ζ := by
  subst z; dsimp only [circleRotChord]
  rw [show (⟨ζ⁻¹ * ζ, rot_inv_mul_ne_neg_one hz⟩ : {w : Circle | w ≠ -1}) =
    ⟨1, (Circle.neg_ne_self 1).symm⟩ from Subtype.ext (inv_mul_cancel ζ)]
  have hfix := congrArg Subtype.val
    (TauCeti.circleChordHomotopy.prop' s ⟨1, (Circle.neg_ne_self 1).symm⟩ rfl)
  change (TauCeti.circleChordHomotopy (s, _)).1 = 1 at hfix; rw [hfix, mul_one]
private theorem continuous_circleRotChord (ζ : Circle) {Z : Type*} [TopologicalSpace Z]
    {f : Z → Circle} (hf : Continuous f) (hne : ∀ x, f x ≠ -ζ) :
    Continuous (fun p : I × Z ↦ circleRotChord ζ p.1 (f p.2) (hne p.2)) :=
  continuous_const.mul (continuous_subtype_val.comp (TauCeti.circleChordHomotopy.continuous.comp
    (continuous_fst.prodMk (Continuous.subtype_mk (continuous_const.mul (hf.comp continuous_snd))
      _))))
private theorem exists_open_openLoopSubgroup_eq_bot (w : SineCylinderSpace) :
    ∃ (V : Set SineCylinderSpace) (_ : IsOpen V) (hw : w ∈ V), openLoopSubgroup V hw = ⊥ := by
  by_cases hw_apex : w = sineCylinderApex
  · exact hw_apex ▸ openLoopSubgroup_eq_bot_of_apex
  · by_cases hζ1 : projC w = 1
    · let V : Set SineCylinderSpace := {u | u ≠ sineCylinderApex} ∩ projC ⁻¹' {-(1 : Circle)}ᶜ
      have hV_open : IsOpen V := continuousOn_projC_ne_apex.isOpen_inter_preimage isOpen_ne_apex
        isClosed_singleton.isOpen_compl
      have hwV : w ∈ V :=
        ⟨hw_apex, show projC w ≠ -1 by rw [hζ1]; exact (Circle.neg_ne_self 1).symm⟩
      refine ⟨V, hV_open, hwV, eq_bot_iff.mpr fun g hg ↦ ?_⟩
      obtain ⟨γ, hγV, rfl⟩ := mem_openLoopSubgroup_iff.mp hg
      let r : WarsawCircle := projW w
      have hw_eq : w = sineCylinderMk ⟨(r, 1), Or.inr rfl⟩ :=
        (mk_proj_of_ne_apex hw_apex).symm.trans
          (congrArg sineCylinderMk (Subtype.ext (Prod.ext rfl hζ1)))
      let γW : Path r r := γ.map continuous_projW
      let γ₁ : Path w w :=
        (⟨⟨fun t ↦ sineCylinderMk ⟨(γW t, 1), Or.inr rfl⟩, continuous_sineCylinderMk.comp
          (Continuous.subtype_mk (γW.continuous.prodMk continuous_const) _)⟩,
          congrArg sineCylinderMk (Subtype.ext (Prod.ext γW.source rfl)),
          congrArg sineCylinderMk (Subtype.ext (Prod.ext γW.target rfl))⟩ :
            Path (sineCylinderMk ⟨(r, 1), Or.inr rfl⟩)
              (sineCylinderMk ⟨(r, 1), Or.inr rfl⟩)).cast hw_eq hw_eq
      have hpre_chord : ∀ p : I × I,
          (γW p.2, circleRotChord 1 p.1 (projC (γ p.2)) (hγV p.2).2) ∈ sineCylinderPreSet :=
        fun p ↦ (mem_preSet_proj_of_ne_apex (hγV p.2).1).elim Or.inl fun h1 ↦
          Or.inr (circleRotChord_of_eq p.1 (hγV p.2).2 h1)
      have hcont_C : Continuous (fun t : I ↦ projC (γ t)) :=
        continuousOn_projC_ne_apex.comp_continuous γ.continuous fun t ↦ (hγV t).1
      let H₁ : I × I → SineCylinderSpace := fun p ↦
        sineCylinderMk ⟨(γW p.2, circleRotChord 1 p.1 (projC (γ p.2)) (hγV p.2).2), hpre_chord p⟩
      have hH₁_cont : Continuous H₁ := continuous_sineCylinderMk.comp (Continuous.subtype_mk
        ((γW.continuous.comp continuous_snd).prodMk
          (continuous_circleRotChord 1 hcont_C fun t ↦ (hγV t).2)) _)
      have hhom₁ : γ.Homotopic γ₁ := Path.homotopic_of_continuous_square H₁ hH₁_cont
        (fun t ↦ by dsimp only [H₁]; refine Eq.trans ?_ (mk_proj_of_ne_apex (hγV t).1)
                    exact congrArg sineCylinderMk
                      (Subtype.ext (Prod.ext rfl (circleRotChord_zero (hγV t).2))))
        (fun t ↦ by simp only [H₁, γ₁, Path.cast_coe]; exact congrArg sineCylinderMk
                      (Subtype.ext (Prod.ext rfl (circleRotChord_one (hγV t).2))))
        (fun s ↦ by dsimp only [H₁]; refine Eq.trans ?_ hw_eq.symm
                    exact congrArg sineCylinderMk (Subtype.ext (Prod.ext γW.source
                      (circleRotChord_of_eq s (hγV 0).2 ((congrArg projC γ.source).trans hζ1)))))
        (fun s ↦ by dsimp only [H₁]; refine Eq.trans ?_ hw_eq.symm
                    exact congrArg sineCylinderMk (Subtype.ext (Prod.ext γW.target
                      (circleRotChord_of_eq s (hγV 1).2 ((congrArg projC γ.target).trans hζ1)))))
      obtain ⟨FW⟩ := warsawCircle_loop_homotopic_refl γW
      let H₂ : I × I → SineCylinderSpace := fun p ↦ sineCylinderMk ⟨(FW p, 1), Or.inr rfl⟩
      have hhom₂ : γ₁.Homotopic (Path.refl w) := Path.homotopic_of_continuous_square H₂
        (continuous_sineCylinderMk.comp
          (Continuous.subtype_mk (FW.continuous.prodMk continuous_const) _))
        (fun t ↦ by simp [H₂, γ₁]) (fun t ↦ Eq.trans (by simp [H₂]) hw_eq.symm)
        (fun s ↦ by have hs0 : FW (s, 0) = r := (FW.prop' s 0 (Or.inl rfl)).trans γW.source
                    dsimp only [H₂]; rw [hs0]; exact hw_eq.symm)
        (fun s ↦ by have hs1 : FW (s, 1) = r := (FW.prop' s 1 (Or.inr rfl)).trans γW.target
                    dsimp only [H₂]; rw [hs1]; exact hw_eq.symm)
      rw [Path.Homotopic.Quotient.eq.mpr (hhom₁.trans hhom₂), fromPath_mk_refl, Subgroup.mem_bot]
    · let ζ : Circle := projC w
      let V : Set SineCylinderSpace :=
        {u | u ≠ sineCylinderApex} ∩ projC ⁻¹' ({(1 : Circle)}ᶜ ∩ {-ζ}ᶜ)
      have hV_open : IsOpen V := continuousOn_projC_ne_apex.isOpen_inter_preimage isOpen_ne_apex
        (isClosed_singleton.isOpen_compl.inter isClosed_singleton.isOpen_compl)
      have hwV : w ∈ V := ⟨hw_apex, hζ1, (Circle.neg_ne_self ζ).symm⟩
      refine ⟨V, hV_open, hwV, eq_bot_iff.mpr fun g hg ↦ ?_⟩
      obtain ⟨γ, hγV, rfl⟩ := mem_openLoopSubgroup_iff.mp hg
      let r : WarsawCircle := projW w
      have hrC : r ∈ warsawClosedPart :=
        (mem_preSet_proj_of_ne_apex hw_apex).elim id fun h1 ↦ absurd h1 hζ1
      have hγ_closed : ∀ t : I, projW (γ t) ∈ warsawClosedPart := fun t ↦
        (mem_preSet_proj_of_ne_apex (hγV t).1).elim id fun h1 ↦ absurd h1 (hγV t).2.1
      have hcont_C : Continuous (fun t : I ↦ projC (γ t)) :=
        continuousOn_projC_ne_apex.comp_continuous γ.continuous fun t ↦ (hγV t).1
      let FC : I × I → Circle := fun p ↦ circleRotChord ζ p.1 (projC (γ p.2)) (hγV p.2).2.2
      have hFC_cont : Continuous FC := continuous_circleRotChord ζ hcont_C fun t ↦ (hγV t).2.2
      let τ : I → ℝ := fun t ↦ warsawParam (projW (γ t))
      have hτ_cont : Continuous τ :=
        continuous_warsawParam_comp (continuous_projW.comp γ.continuous)
      have hτ_ne2 : ∀ t : I, τ t ≠ 2 := fun t ht2 ↦ by
        rcases warsawParam_mem_closedPart_cases (hγ_closed t) with hle1 | hge <;>
          (dsimp only [τ] at ht2; linarith)
      let Hτ : I × I → ℝ := fun p ↦ (1 - (p.1 : ℝ)) * τ p.2 + (p.1 : ℝ) * warsawParam r
      have hHτ_mem : ∀ p : I × I, Hτ p ∈ Ioc (0 : ℝ) 4 := fun p ↦
        convex_mem_Ioc (warsawParam_mem_Ioc (projW (γ p.2))) (warsawParam_mem_Ioc r) p.1.2.1 p.1.2.2
      have hHτ_closed : ∀ p : I × I,
          (⟨warsawRayFun (Hτ p), warsawRayFun_mem_circleSet (hHτ_mem p).1 (hHτ_mem p).2⟩ :
            WarsawCircle) ∈ warsawClosedPart := by
        rcases warsawParam_mem_closedPart_cases hrC with hr_le1 | hr_ge
        · have hτ_le1 : ∀ t : I, τ t ≤ 1 := fun t ↦
            (warsawParam_mem_closedPart_cases (hγ_closed t)).elim id fun hge ↦ False.elim <| by
              have hτ0 : τ 0 ≤ 1 := by
                change warsawParam (projW (γ 0)) ≤ 1; rw [γ.source]; exact hr_le1
              obtain ⟨s, _, hs2⟩ := intermediate_value_Icc (show (0 : I) ≤ t from t.2.1)
                hτ_cont.continuousOn
                (⟨by linarith, by dsimp only [τ]; linarith⟩ : (2 : ℝ) ∈ Icc (τ 0) (τ t))
              exact hτ_ne2 s hs2
          exact fun p ↦ warsawRayFun_mem_closedPart_of_le_one (hHτ_mem p).1
            (by dsimp only [Hτ]; nlinarith [p.1.2.1, p.1.2.2, hτ_le1 p.2])
        · have hτ_ge : ∀ t : I, 10 / 3 ≤ τ t := fun t ↦
            (warsawParam_mem_closedPart_cases (hγ_closed t)).elim (fun hle ↦ False.elim <| by
              have hτ0 : 10 / 3 ≤ τ 0 := by
                change 10 / 3 ≤ warsawParam (projW (γ 0)); rw [γ.source]; exact hr_ge
              obtain ⟨s, _, hs2⟩ := intermediate_value_Icc' (show (0 : I) ≤ t from t.2.1)
                hτ_cont.continuousOn
                (⟨by dsimp only [τ]; linarith, by linarith⟩ : (2 : ℝ) ∈ Icc (τ t) (τ 0))
              exact hτ_ne2 s hs2) id
          exact fun p ↦ warsawRayFun_mem_closedPart_of_ge
            (by dsimp only [Hτ]; nlinarith [p.1.2.1, p.1.2.2, hτ_ge p.2]) (hHτ_mem p).2
      let H : I × I → SineCylinderSpace := fun p ↦ sineCylinderMk
        ⟨(⟨warsawRayFun (Hτ p), warsawRayFun_mem_circleSet (hHτ_mem p).1 (hHτ_mem p).2⟩, FC p),
          Or.inl (hHτ_closed p)⟩
      have hH_cont : Continuous H := continuous_sineCylinderMk.comp (Continuous.subtype_mk
        ((Continuous.subtype_mk
          (continuous_warsawRayFun_comp (by fun_prop) fun p ↦ (hHτ_mem p).1) _).prodMk hFC_cont) _)
      have hw_eq : sineCylinderMk ⟨(r, ζ), Or.inl hrC⟩ = w := mk_proj_of_ne_apex hw_apex
      have hhom : γ.Homotopic (Path.refl w) := Path.homotopic_of_continuous_square H hH_cont
        (fun t ↦ Eq.trans (congrArg sineCylinderMk (Subtype.ext (Prod.ext
          (Subtype.ext (by simp [Hτ, τ, warsawRayFun_warsawParam]))
          (circleRotChord_zero (hγV t).2.2)))) (mk_proj_of_ne_apex (hγV t).1))
        (fun t ↦ Eq.trans (congrArg sineCylinderMk (Subtype.ext (Prod.ext
          (Subtype.ext (by simp [Hτ, warsawRayFun_warsawParam]))
          (circleRotChord_one (hγV t).2.2)))) hw_eq)
        (fun s ↦ Eq.trans (congrArg sineCylinderMk (Subtype.ext (Prod.ext
          (Subtype.ext (by dsimp only [Hτ, τ]; rw [γ.source,
            show (1 - (s : ℝ)) * warsawParam r + (s : ℝ) * warsawParam r =
              warsawParam r by ring, warsawRayFun_warsawParam]))
          (circleRotChord_of_eq s (hγV 0).2.2 (congrArg projC γ.source))))) hw_eq)
        (fun s ↦ Eq.trans (congrArg sineCylinderMk (Subtype.ext (Prod.ext
          (Subtype.ext (by dsimp only [Hτ, τ]; rw [γ.target,
            show (1 - (s : ℝ)) * warsawParam r + (s : ℝ) * warsawParam r =
              warsawParam r by ring, warsawRayFun_warsawParam]))
          (circleRotChord_of_eq s (hγV 1).2.2 (congrArg projC γ.target))))) hw_eq)
      rw [Path.Homotopic.Quotient.eq.mpr hhom, fromPath_mk_refl, Subgroup.mem_bot]

/-! ### Strong SLT and triviality of `smallLoopGroup` on `SineCylinderSpace` -/

/-- `SineCylinderSpace` is a strong small loop transfer (`strong SLT`) space at
`sineCylinderBasepoint`. -/
theorem isStrongSLT_sineCylinderSpace : IsStrongSLT SineCylinderSpace sineCylinderBasepoint := by
  intro x δ y U _ hxU; obtain ⟨V, hV_open, hyV, hV_bot⟩ := exists_open_openLoopSubgroup_eq_bot y
  refine ⟨V, hV_open, hyV, fun α g hg ↦ ?_⟩
  have hpls_bot : pathLoopSubgroup α V hyV = ⊥ := by
    rw [pathLoopSubgroup_def, hV_bot]; ext k
    rw [FundamentalGroup.mem_basepointChangeSubgroup_iff, Subgroup.mem_bot, Subgroup.mem_bot]
    exact MulEquiv.map_eq_one_iff _
  have hg1 : g = 1 := by rwa [SetLike.mem_coe, hpls_bot, Subgroup.mem_bot] at hg
  exact hg1 ▸ ⟨1, (openLoopSubgroup U hxU).one_mem, 1,
    (FundamentalGroup.basepointChangeSubgroup δ ⊥).one_mem, mul_one 1⟩

/-- `SineCylinderSpace` is strong `SLT` at `sineCylinderBasepoint`. -/
theorem isStrongSLTAt_sineCylinderSpace : IsStrongSLTAt SineCylinderSpace sineCylinderBasepoint :=
  isStrongSLT_sineCylinderSpace.isStrongHSLTAt

/-- The small-loop group of `SineCylinderSpace` at `sineCylinderBasepoint` is trivial. -/
theorem smallLoopGroup_sineCylinderSpace_eq_bot :
    smallLoopGroup SineCylinderSpace sineCylinderBasepoint = ⊥ := by
  obtain ⟨V, hV_open, hx₀V, hV_bot⟩ := exists_open_openLoopSubgroup_eq_bot sineCylinderBasepoint
  exact eq_bot_iff.mpr fun g hg ↦ hV_bot ▸ mem_smallLoopGroup_iff.mp hg V hV_open hx₀V

/-! ### The meridian circle loop: membership in `spanierGroup` and nontriviality in `π₁` -/

private def unitCircleLoop : Path (1 : Circle) 1 :=
  ⟨TauCeti.unitToCircle, TauCeti.unitToCircle_zero, TauCeti.unitToCircle_one⟩
private def baseCircleInclusion : C(Circle, SineCylinderSpace) :=
  ⟨fun ζ ↦ sineCylinderMk ⟨(wBase, ζ), Or.inl wBase_mem_closedPart⟩,
   continuous_sineCylinderMk.comp (Continuous.subtype_mk (continuous_const.prodMk continuous_id) _)⟩
private def sineCylinderLoop : Path sineCylinderBasepoint sineCylinderBasepoint :=
  unitCircleLoop.map baseCircleInclusion.continuous
private def sineCylinderClass : FundamentalGroup SineCylinderSpace sineCylinderBasepoint :=
  FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk sineCylinderLoop)
private theorem sineCylinderClass_mem_spanierGroup :
    sineCylinderClass ∈ spanierGroup SineCylinderSpace sineCylinderBasepoint := by
  rw [mem_spanierGroup_iff]; intro 𝒲 ⟨h𝒲_open, h𝒲_cov⟩
  obtain ⟨W, hW𝒲, hapexW⟩ := mem_sUnion.mp (h𝒲_cov ▸ mem_univ sineCylinderApex)
  obtain ⟨ε, hε, htube⟩ := exists_dist_lt_mem_of_nhds_apex ((h𝒲_open W hW𝒲).mem_nhds hapexW)
  obtain ⟨k, hk⟩ := exists_nat_gt (1 / ε)
  let xk : ℝ := 1 / ((k : ℝ) + 1); have hk_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have hxk_mem : xk ∈ Ioc (0 : ℝ) 1 :=
    ⟨one_div_pos.mpr hk_pos, (div_le_one hk_pos).mpr (by linarith [Nat.cast_nonneg (α := ℝ) k])⟩
  have hxk_lt_ε : xk < ε := by
    dsimp only [xk]; rw [div_lt_iff₀ hk_pos, mul_comm]
    exact (div_lt_iff₀ hε).mp (lt_trans hk (by linarith))
  have hsin_xk : Real.sin (Real.pi / xk) = 0 := by
    rw [show Real.pi / xk = ((k + 1 : ℕ) : ℝ) * Real.pi by
      dsimp only [xk]; rw [one_div, div_inv_eq_mul]; push_cast; ring]
    exact Real.sin_nat_mul_pi (k + 1)
  let rk : WarsawCircle := ⟨(xk, 0), Or.inl (Or.inl ⟨hxk_mem, hsin_xk.symm⟩)⟩
  let fk : C(Circle, SineCylinderSpace) :=
    ⟨fun ζ ↦ sineCylinderMk ⟨(rk, ζ), Or.inl (Or.inl ⟨hxk_mem, hsin_xk.symm⟩)⟩,
     continuous_sineCylinderMk.comp (Continuous.subtype_mk (continuous_const.prodMk continuous_id)
       _)⟩
  have hfk_mem : ∀ ζ : Circle, fk ζ ∈ W := fun _ ↦ htube _ <| by
    change dist (xk, (0 : ℝ)) (0, 0) < ε; rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg,
      Real.dist_eq, sub_zero, abs_of_pos hxk_mem.1]; exact hxk_lt_ε
  let xs : I → ℝ := fun s ↦ (1 - (s : ℝ)) * 1 + (s : ℝ) * xk
  have hxs_mem : ∀ s : I, xs s ∈ Ioc (0 : ℝ) 1 := fun s ↦
    convex_mem_Ioc ⟨zero_lt_one, le_rfl⟩ hxk_mem s.2.1 s.2.2
  let rs : I → WarsawCircle := fun s ↦
    ⟨(xs s, Real.sin (Real.pi / xs s)), Or.inl (Or.inl ⟨hxs_mem s, rfl⟩)⟩
  have hrs_cont : Continuous rs := Continuous.subtype_mk
    ((by fun_prop : Continuous xs).prodMk (Real.continuous_sin.comp
      (continuous_const.div (by fun_prop) fun s ↦ (hxs_mem s).1.ne'))) _
  let Hcyl : baseCircleInclusion.Homotopy fk :=
    ⟨⟨fun p ↦ sineCylinderMk ⟨(rs p.1, p.2), Or.inl (Or.inl ⟨hxs_mem p.1, rfl⟩)⟩,
      continuous_sineCylinderMk.comp
        (Continuous.subtype_mk ((hrs_cont.comp continuous_fst).prodMk continuous_snd) _)⟩,
     fun _ ↦ congrArg sineCylinderMk
       (Subtype.ext (Prod.ext (Subtype.ext (by simp [rs, xs, Real.sin_pi])) rfl)),
     fun _ ↦ congrArg sineCylinderMk
       (Subtype.ext (Prod.ext (Subtype.ext (by simp [rs, xs, rk, hsin_xk])) rfl))⟩
  let αk : Path sineCylinderBasepoint (fk 1) := Hcyl.evalAt 1
  let βk : Path (fk 1) (fk 1) := unitCircleLoop.map fk.continuous
  let gS1 : FundamentalGroup Circle 1 :=
    FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk unitCircleLoop)
  have hconj : FundamentalGroup.fundamentalGroupMulEquivOfPath αk sineCylinderClass =
      FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk βk) :=
    (congrArg (FundamentalGroup.fundamentalGroupMulEquivOfPath αk)
      (TauCeti.FundamentalGroup.map_fromPath baseCircleInclusion 1 unitCircleLoop)).symm.trans
      ((Hcyl.fundamentalGroupMulEquivOfPath_evalAt_map 1 gS1).trans
        (TauCeti.FundamentalGroup.map_fromPath fk 1 unitCircleLoop))
  have hmem_pls : sineCylinderClass ∈ pathLoopSubgroup αk W (hfk_mem 1) := by
    rw [pathLoopSubgroup_def, FundamentalGroup.mem_basepointChangeSubgroup_iff,
      FundamentalGroup.fundamentalGroupMulEquivOfPath_symm, MulEquiv.symm_symm, hconj]
    exact fromPath_mem_openLoopSubgroup (hfk_mem 1) fun t ↦ hfk_mem (unitCircleLoop t)
  exact pathLoopSubgroup_le_spanierSubgroup hW𝒲 αk (hfk_mem 1) hmem_pls
private theorem unitCircleLoop_not_homotopic_refl :
    ¬ unitCircleLoop.Homotopic (Path.refl (1 : Circle)) := by
  rintro ⟨F⟩; let f₀' : C(I, ℝ) := ⟨fun t : I ↦ 2 * Real.pi * (t : ℝ), by fun_prop⟩
  let f₁' : C(I, ℝ) := ContinuousMap.const I 0
  have h₀ : Circle.exp ∘ f₀' = unitCircleLoop.toContinuousMap :=
    funext fun t ↦ (TauCeti.unitToCircle_apply t).symm
  have h₁ : Circle.exp ∘ f₁' = (Path.refl (1 : Circle)).toContinuousMap := by ext t; simp [f₁']
  let L := Circle.isCoveringMap_exp.liftHomotopyRel F ⟨0, Or.inl rfl, by simp [f₀', f₁']⟩ h₀ h₁
  have hL0 : L (0, 1) = 2 * Real.pi := (L.apply_zero 1).trans (by simp [f₀'])
  have hL1 : L (1, 1) = 0 := L.apply_one 1
  have hLrel : L (1, 1) = L (0, 1) := (L.prop 1 1 (Or.inr rfl)).trans (L.prop 0 1 (Or.inr rfl)).symm
  linarith [Real.pi_pos]
private theorem joinedIn_square_ball {U : Set (I × I)} {z₀ z : I × I} {ε : ℝ}
    (hsub : Metric.ball z₀ ε ⊆ U) (hz : z ∈ Metric.ball z₀ ε) : JoinedIn U z₀ z := by
  refine ⟨⟨⟨fun u ↦ (Icc.convexComb z₀.1 z.1 u, Icc.convexComb z₀.2 z.2 u), by fun_prop⟩,
    Prod.ext (by simp) (by simp), Prod.ext (by simp) (by simp)⟩, fun u ↦ hsub ?_⟩
  rw [Metric.mem_ball, Prod.dist_eq] at hz ⊢
  obtain ⟨hz1, hz2⟩ := max_lt_iff.mp hz; rw [Subtype.dist_eq, Real.dist_eq] at hz1 hz2
  refine max_lt ?_ ?_
  · change dist (Icc.convexComb z₀.1 z.1 u) z₀.1 < ε
    rw [Subtype.dist_eq, Icc.coe_convexComb, Real.dist_eq,
      show ((1 - (u : ℝ)) * z₀.1 + u * z.1) - z₀.1 = u * (z.1 - z₀.1) by ring, abs_mul,
      abs_of_nonneg u.2.1]; nlinarith [u.2.2, abs_nonneg ((z.1 : ℝ) - z₀.1)]
  · change dist (Icc.convexComb z₀.2 z.2 u) z₀.2 < ε
    rw [Subtype.dist_eq, Icc.coe_convexComb, Real.dist_eq,
      show ((1 - (u : ℝ)) * z₀.2 + u * z.2) - z₀.2 = u * (z.2 - z₀.2) by ring, abs_mul,
      abs_of_nonneg u.2.1]; nlinarith [u.2.2, abs_nonneg ((z.2 : ℝ) - z₀.2)]
private theorem sineCylinderClass_ne_one : sineCylinderClass ≠ 1 := by
  intro heq; obtain ⟨F⟩ := Path.Homotopic.Quotient.exact
    ((congrArg FundamentalGroup.toPath heq).trans
      (Path.Homotopic.Quotient.mk_refl sineCylinderBasepoint).symm)
  let U_open : Set (I × I) := {z | (projW (F z)).1 ≠ (0, -2)}
  have hU_open : IsOpen U_open := isClosed_singleton.isOpen_compl.preimage
    (continuous_subtype_val.comp (continuous_projW.comp F.continuous))
  have hF00 : F (0, 0) = sineCylinderBasepoint := (F.apply_zero 0).trans sineCylinderLoop.source
  have h00_mem : ((0 : I), (0 : I)) ∈ U_open := by
    change (projW (F (0, 0))).1 ≠ (0, -2); rw [hF00]; change (1, (0 : ℝ)) ≠ (0, -2)
    intro h; norm_num at h
  let P₀ : Set (I × I) := pathComponentIn U_open (0, 0)
  have hP₀_open : IsOpen P₀ := Metric.isOpen_iff.mpr fun z hz ↦
    let ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hU_open z (pathComponentIn_subset hz)
    ⟨ε, hε, fun _ hz' ↦ hz.trans (joinedIn_square_ball hball hz')⟩
  have htop_mem : ∀ t : I, ((0 : I), t) ∈ P₀ := fun t ↦
    ⟨⟨⟨fun u ↦ (0, Icc.convexComb 0 t u), by fun_prop⟩, Prod.ext rfl (by simp),
      Prod.ext rfl (by simp)⟩, fun u ↦ by
      change (projW (F (0, Icc.convexComb 0 t u))).1 ≠ (0, -2); rw [F.apply_zero]
      change (1, (0 : ℝ)) ≠ (0, -2); intro h; norm_num at h⟩
  have hP₀_ne_apex : ∀ z ∈ P₀, F z ≠ sineCylinderApex := by
    intro z hz hapex; obtain ⟨c, hcU⟩ := (isPathConnected_pathComponentIn h00_mem).joinedIn (0, 0)
      (mem_pathComponentIn_self h00_mem) z hz
    let τ : I → ℝ := fun u ↦ warsawParam (projW (F (c u)))
    have hτ_cont : Continuous τ :=
      continuous_warsawParam_comp (continuous_projW.comp (F.continuous.comp c.continuous))
    have hτ0 : τ 0 = 1 := by
      change warsawParam (projW (F (c 0))) = 1; rw [c.source, hF00]
      change warsawParam wBase = 1; rw [warsawParam_of_fst_eq_one rfl]; norm_num
    have hτ1 : τ 1 = 11 / 3 := by
      change warsawParam (projW (F (c 1))) = 11 / 3; rw [c.target, hapex]
      change warsawParam wApex = 11 / 3; rw [warsawParam_of_fst_eq_zero rfl]; norm_num
    obtain ⟨u, _, hu3⟩ := intermediate_value_Icc (zero_le_one' I) hτ_cont.continuousOn
      (⟨by linarith, by linarith⟩ : (3 : ℝ) ∈ Icc (τ 0) (τ 1))
    have hpar := warsawRayFun_warsawParam (projW (F (c u))); dsimp only [τ] at hu3; rw [hu3] at hpar
    exact pathComponentIn_subset (hcU u) (by rw [← hpar]; norm_num [warsawRayFun])
  classical
  let G : I × I → Circle := fun z ↦ if z ∈ P₀ then projC (F z) else 1
  have hG_cont : Continuous G := by
    rw [continuous_iff_continuousAt]; intro z₀; by_cases hz₀ : z₀ ∈ P₀
    · exact ((continuousOn_projC_ne_apex.continuousAt
        (isOpen_ne_apex.mem_nhds (hP₀_ne_apex z₀ hz₀))).comp F.continuous.continuousAt).congr
        (mem_of_superset (hP₀_open.mem_nhds hz₀) fun z hz ↦ by simp [G, hz])
    · have hconst1 : ContinuousAt (fun _ : I × I ↦ (1 : Circle)) z₀ := continuousAt_const
      by_cases hcl : z₀ ∈ closure P₀
      · have hz₀_notU : z₀ ∉ U_open := by
          intro hzU; obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hU_open z₀ hzU
          obtain ⟨z₁, hz₁_P₀, hz₁_ball⟩ := Metric.mem_closure_iff.mp hcl (ε / 2) (half_pos hε)
          have hsub' : Metric.ball z₁ (ε / 2) ⊆ U_open := fun z₂ hz₂ ↦ hball <| by
            rw [Metric.mem_ball] at hz₂ ⊢
            linarith [dist_triangle z₂ z₁ z₀, show dist z₁ z₀ = dist z₀ z₁ from dist_comm z₁ z₀]
          exact hz₀ (hz₁_P₀.trans (joinedIn_square_ball hsub' hz₁_ball))
        let N : Set (I × I) := {z | (projW (F z)).1.2 < -3 / 2}
        have hN_open : IsOpen N := isOpen_lt (continuous_snd.comp
          (continuous_subtype_val.comp (continuous_projW.comp F.continuous))) continuous_const
        have hz₀_N : z₀ ∈ N := by
          change (projW (F z₀)).1.2 < -3 / 2; rw [not_not.mp hz₀_notU]; norm_num
        refine hconst1.congr (mem_of_superset (hN_open.mem_nhds hz₀_N) fun z hz ↦ ?_)
        change (1 : Circle) = G z; dsimp only [G]; split_ifs with hzP
        · refine (projC_eq_one_of_not_closedPart fun hC ↦ ?_).symm
          change (projW (F z)).1.2 < -3 / 2 at hz
          exact hC.elim (fun ⟨_, _⟩ ↦ by
            linarith [Real.neg_one_le_sin (Real.pi / (projW (F z)).1.1)])
            fun ⟨_, hy1, _⟩ ↦ by linarith
        · rfl
      · exact hconst1.congr (mem_of_superset (isClosed_closure.isOpen_compl.mem_nhds hcl)
          fun z hz ↦ by have hnotP : z ∉ P₀ := fun hp ↦ hz (subset_closure hp); simp [G, hnotP])
  have hprojC_base : projC sineCylinderBasepoint = 1 := projC_mk_of_ne (by simp)
  refine unitCircleLoop_not_homotopic_refl
    (Path.homotopic_of_continuous_square G hG_cont ?_ ?_ ?_ ?_)
  · intro t; simp only [G, htop_mem t, ↓reduceIte, F.apply_zero t]; exact projC_mk_of_ne (by simp)
  · intro t; have hF1 : F (1, t) = sineCylinderBasepoint := F.apply_one t
    dsimp only [G]; split_ifs <;> simp [hF1, hprojC_base]
  · intro s; have hFs0 : F (s, 0) = sineCylinderBasepoint :=
      (F.prop' s 0 (Or.inl rfl)).trans sineCylinderLoop.source
    dsimp only [G]; split_ifs <;> simp [hFs0, hprojC_base]
  · intro s; have hFs1 : F (s, 1) = sineCylinderBasepoint :=
      (F.prop' s 1 (Or.inr rfl)).trans sineCylinderLoop.target
    dsimp only [G]; split_ifs <;> simp [hFs1, hprojC_base]

/-! ### Separation of subgroups and topologies on `SineCylinderSpace` -/

/-- On `SineCylinderSpace`, `smallLoopGroup` and `spanierGroup` do not coincide. -/
theorem smallLoopGroup_ne_spanierGroup_sineCylinderSpace :
    smallLoopGroup SineCylinderSpace sineCylinderBasepoint ≠
      spanierGroup SineCylinderSpace sineCylinderBasepoint := fun heq ↦
  sineCylinderClass_ne_one <| by
    rw [← Subgroup.mem_bot, ← smallLoopGroup_sineCylinderSpace_eq_bot, heq]
    exact sineCylinderClass_mem_spanierGroup

/-- On `SineCylinderSpace`, `whiskerGroupTopology` and `lassoGroupTopology` do not coincide. -/
theorem whiskerGroupTopology_ne_lassoGroupTopology_sineCylinderSpace :
    whiskerGroupTopology sineCylinderBasepoint ≠ lassoGroupTopology sineCylinderBasepoint := by
  intro heq; obtain ⟨V₀, hV₀_open, hx₀V₀, hV₀_bot⟩ :=
    exists_open_openLoopSubgroup_eq_bot sineCylinderBasepoint
  have h1_open_wh : IsOpen[whiskerGroupTopology sineCylinderBasepoint]
      ({(1 : FundamentalGroup SineCylinderSpace sineCylinderBasepoint)} : Set _) := by
    have hpre := preimage_whiskerBasicOpen_loopToStandard
      (1 : FundamentalGroup SineCylinderSpace sineCylinderBasepoint) hx₀V₀
    rw [hV₀_bot, show {k : FundamentalGroup SineCylinderSpace sineCylinderBasepoint |
      ∃ d ∈ (⊥ : Subgroup _), k = d * 1} = {1} by ext k; simp] at hpre
    refine ⟨whiskerBasicOpen ⊥ (loopToStandard sineCylinderBasepoint 1) V₀, ?_, hpre⟩
    refine isOpen_whiskerBasicOpen ⊥ (loopToStandard sineCylinderBasepoint 1) hV₀_open ?_
    rwa [← fromPath_mk_refl, loopToStandard_fromPath, subgroupQuotientProj_mkQuotient]
  obtain ⟨S, hS_open, hS_pre⟩ : IsOpen[lassoGroupTopology sineCylinderBasepoint]
      ({(1 : FundamentalGroup SineCylinderSpace sineCylinderBasepoint)} : Set _) := heq ▸ h1_open_wh
  have hq1_mem : loopToStandard sineCylinderBasepoint 1 ∈ S := by
    change (1 : FundamentalGroup SineCylinderSpace sineCylinderBasepoint) ∈
      loopToStandard sineCylinderBasepoint ⁻¹' S; rw [hS_pre]; exact mem_singleton 1
  obtain ⟨𝒲, U₀, h𝒲_cov, _, hx₀U₀, hlasso_sub⟩ :=
    isOpen_lassoTopology_iff.mp hS_open (loopToStandard sineCylinderBasepoint 1) hq1_mem
  have hx₀_in_U₀ : sineCylinderBasepoint ∈ U₀ := by
    rwa [← fromPath_mk_refl, loopToStandard_fromPath, subgroupQuotientProj_mkQuotient] at hx₀U₀
  have hclass_lasso : loopToStandard sineCylinderBasepoint sineCylinderClass ∈
      lassoBasicOpen ⊥ (loopToStandard sineCylinderBasepoint 1) 𝒲 U₀ := by
    rw [← fromPath_mk_refl, loopToStandard_fromPath]
    change loopToStandard sineCylinderBasepoint
      (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk sineCylinderLoop)) ∈ _
    rw [loopToStandard_fromPath, mem_lassoBasicOpen_mkQuotient_iff]
    exact ⟨sineCylinderBasepoint, sineCylinderLoop, Path.refl sineCylinderBasepoint,
      mem_spanierGroup_iff.mp sineCylinderClass_mem_spanierGroup 𝒲 h𝒲_cov, fun _ ↦ hx₀_in_U₀,
      (mkQuotient_eq_of_homotopic ⊥ (((Path.Homotopic.refl_trans sineCylinderLoop).hcomp
        (.refl (Path.refl sineCylinderBasepoint))).trans
        (Path.Homotopic.trans_refl sineCylinderLoop))).symm⟩
  have hclass_mem_S : sineCylinderClass ∈ loopToStandard sineCylinderBasepoint ⁻¹' S :=
    hlasso_sub hclass_lasso
  rw [hS_pre, mem_singleton_iff] at hclass_mem_S; exact sineCylinderClass_ne_one hclass_mem_S

/-! ### Exported path-connected counterexamples to the unrepaired statements -/

/-- Path-connected counterexample showing that without `[LocallyPathConnectedSpace X]`, strong
`H`-SLT at `x₀` for locally quasinormal `H ≤ smallLoopGroup X x₀` does not imply
`smallLoopGroup X x₀ = spanierGroup X x₀`. -/
theorem unrepaired_prop312_counterexample :
    ∃ (X : Type) (_ : TopologicalSpace X) (_ : PathConnectedSpace X) (x₀ : X)
      (H : Subgroup (FundamentalGroup X x₀)),
      IsLocallyQuasinormal H ∧ H ≤ smallLoopGroup X x₀ ∧ IsStrongHSLTAt X x₀ H ∧
        smallLoopGroup X x₀ ≠ spanierGroup X x₀ :=
  ⟨SineCylinderSpace, inferInstance, inferInstance, sineCylinderBasepoint, ⊥,
    isLocallyQuasinormal_bot sineCylinderBasepoint, bot_le, isStrongSLTAt_sineCylinderSpace,
    smallLoopGroup_ne_spanierGroup_sineCylinderSpace⟩

/-- Path-connected counterexample showing that without `[LocallyPathConnectedSpace X]`, strong `SLT`
at `x₀` does not imply `smallLoopGroup X x₀ = spanierGroup X x₀`. -/
theorem unrepaired_cor313_counterexample :
    ∃ (X : Type) (_ : TopologicalSpace X) (_ : PathConnectedSpace X) (x₀ : X),
      IsStrongSLTAt X x₀ ∧ smallLoopGroup X x₀ ≠ spanierGroup X x₀ :=
  ⟨SineCylinderSpace, inferInstance, inferInstance, sineCylinderBasepoint,
    isStrongSLTAt_sineCylinderSpace, smallLoopGroup_ne_spanierGroup_sineCylinderSpace⟩

/-- Path-connected counterexample showing that without `[LocallyPathConnectedSpace X]`, strong
`H`-SLT for locally quasinormal `H` does not imply equality of the whisker and lasso fiber
subspace topologies. -/
theorem unrepaired_cor311_counterexample :
    ∃ (X : Type) (_ : TopologicalSpace X) (_ : PathConnectedSpace X) (x₀ : X)
      (H : Subgroup (FundamentalGroup X x₀)) (α : Path x₀ x₀), IsLocallyQuasinormal H ∧
      IsStrongHSLT X x₀ H ∧
      TopologicalSpace.induced (Subtype.val : (TauCeti.UniversalCover.subgroupQuotientProj x₀
        (FundamentalGroup.basepointChangeSubgroup α H) ⁻¹' {x₀}) → _)
        (whiskerTopology x₀ (FundamentalGroup.basepointChangeSubgroup α H)) ≠
      TopologicalSpace.induced (Subtype.val : (TauCeti.UniversalCover.subgroupQuotientProj x₀
        (FundamentalGroup.basepointChangeSubgroup α H) ⁻¹' {x₀}) → _)
        (lassoTopology x₀ (FundamentalGroup.basepointChangeSubgroup α H)) := by
  refine ⟨SineCylinderSpace, inferInstance, inferInstance, sineCylinderBasepoint, ⊥,
    Path.refl sineCylinderBasepoint, isLocallyQuasinormal_bot sineCylinderBasepoint,
    isStrongSLT_sineCylinderSpace, fun heq ↦ ?_⟩
  apply whiskerGroupTopology_ne_lassoGroupTopology_sineCylinderSpace
  have hfib : ∀ K : Subgroup (FundamentalGroup SineCylinderSpace sineCylinderBasepoint), K = ⊥ →
      TopologicalSpace.induced (Subtype.val : (TauCeti.UniversalCover.subgroupQuotientProj
        sineCylinderBasepoint K ⁻¹' {sineCylinderBasepoint}) → _)
        (whiskerTopology sineCylinderBasepoint K) =
      TopologicalSpace.induced (Subtype.val : (TauCeti.UniversalCover.subgroupQuotientProj
        sineCylinderBasepoint K ⁻¹' {sineCylinderBasepoint}) → _)
        (lassoTopology sineCylinderBasepoint K) →
      whiskerGroupTopology sineCylinderBasepoint = lassoGroupTopology sineCylinderBasepoint := by
    rintro _ rfl hEqInd
    have hmem (g : FundamentalGroup SineCylinderSpace sineCylinderBasepoint) :
        loopToStandard sineCylinderBasepoint g ∈ TauCeti.UniversalCover.subgroupQuotientProj
          sineCylinderBasepoint ⊥ ⁻¹' {sineCylinderBasepoint} := by
      rw [← FundamentalGroup.fromPath_mk_out g, loopToStandard_fromPath, mem_preimage,
        subgroupQuotientProj_mkQuotient, mem_singleton_iff]
    let incl : FundamentalGroup SineCylinderSpace sineCylinderBasepoint →
        TauCeti.UniversalCover.subgroupQuotientProj sineCylinderBasepoint ⊥ ⁻¹'
          {sineCylinderBasepoint} := fun g ↦ ⟨loopToStandard sineCylinderBasepoint g, hmem g⟩
    have hcomp := congrArg (TopologicalSpace.induced incl) hEqInd
    have hcomp_fn : Subtype.val ∘ incl = loopToStandard sineCylinderBasepoint := rfl
    rwa [induced_compose, induced_compose, hcomp_fn, ← whiskerGroupTopology_def,
      ← lassoGroupTopology_def] at hcomp
  exact hfib _ (basepointChangeSubgroup_refl ⊥) heq

/-- Path-connected counterexample showing that without `[LocallyPathConnectedSpace X]`, strong `SLT`
does not imply `whiskerGroupTopology x₀ = lassoGroupTopology x₀`. -/
theorem unrepaired_cor311_groupTopology_counterexample :
    ∃ (X : Type) (_ : TopologicalSpace X) (_ : PathConnectedSpace X) (x₀ : X),
      IsStrongSLT X x₀ ∧ whiskerGroupTopology x₀ ≠ lassoGroupTopology x₀ :=
  ⟨SineCylinderSpace, inferInstance, inferInstance, sineCylinderBasepoint,
    isStrongSLT_sineCylinderSpace, whiskerGroupTopology_ne_lassoGroupTopology_sineCylinderSpace⟩

/-- Path-connected counterexample showing that without `[LocallyPathConnectedSpace X]`, strong
`H`-SLT for locally quasinormal `H` does not imply `lassoTopology = whiskerTopology`. -/
theorem unrepaired_thm310_counterexample :
    ∃ (X : Type) (_ : TopologicalSpace X) (_ : PathConnectedSpace X) (x₀ : X)
      (H : Subgroup (FundamentalGroup X x₀)), IsLocallyQuasinormal H ∧ IsStrongHSLT X x₀ H ∧
      ¬ ∀ ⦃x : X⦄ (α : Path x₀ x),
        lassoTopology x (FundamentalGroup.basepointChangeSubgroup α H) =
          whiskerTopology x (FundamentalGroup.basepointChangeSubgroup α H) := by
  refine ⟨SineCylinderSpace, inferInstance, inferInstance, sineCylinderBasepoint, ⊥,
    isLocallyQuasinormal_bot sineCylinderBasepoint, isStrongSLT_sineCylinderSpace, fun h ↦ ?_⟩
  have heq := h (Path.refl sineCylinderBasepoint); rw [basepointChangeSubgroup_refl] at heq
  exact whiskerGroupTopology_ne_lassoGroupTopology_sineCylinderSpace
    (by rw [whiskerGroupTopology_def, lassoGroupTopology_def, heq])

end Papers.arxiv_2302_13746
