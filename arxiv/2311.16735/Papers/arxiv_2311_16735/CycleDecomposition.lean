module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Niklas L. P. Lundström, Gunnar J.
   Söderbacka, "Estimates of size of cycle in a predator-prey system II", arXiv:2311.16735 (v1),
   https://arxiv.org/abs/2311.16735. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2311.16735/README.md.
-/

public import Papers.arxiv_2311_16735.PhaseCrossings
public import TauCeti.Analysis.Contour.Winding.AbsolutelyContinuous.Jordan

import Mathlib.Topology.Order.IntermediateValue

/-!
# Periodic-Orbit Cycle Decomposition and Exact Four-Phase Extrema

Packages the four phase-plane crossings (`CycleCrossings`, `cycleCrossings`) and proves via the
Jordan index theorem (`AbsolutelyContinuousOnInterval`) that every non-constant
periodic positive solution of system `(*)` closes after one full cycle `P₀ → P₁ → P₂ → P₃ → P₄ = P₀`
and attains its exact global extrema `(s_max, x_max, s_min, x_min)` at `(t₀, t₁, t₂, t₃)`.

## Main declarations

* `Papers.«arxiv-2311.16735».Params.CycleCrossings`
* `Papers.«arxiv-2311.16735».Params.cycleCrossings`
* `Papers.«arxiv-2311.16735».Params.periodicOrbit_cycle_decomposition`

## Source correspondence

* `Estimates_II_2023_11_final.tex` (`arXiv:2311.16735v1`):
  - Section 1 ("The proof of Theorem A", lines 486–529): closing of the Poincaré return map on
    periodic orbits and identification of `(x_max, s_max, x_min, s_min)`.

-/

@[expose] public section

open Filter Set Topology
open scoped NNReal

namespace Papers.arxiv_2311_16735

namespace Params

/-- The four crossing times and points `(P₁, P₂, P₃, P₄)` along a positive solution starting at
`P₀ = (s₀, h s₀)` at time `t₀` with `λ < s₀ < 1`. -/
structure CycleCrossings (p : Params) (γ : ℝ → ℝ × ℝ) (t₀ s₀ : ℝ) where
  /-- First crossing time (`s = λ`, Region 1 → Region 2). -/
  t₁ : ℝ
  /-- Second crossing time (`x = h(s)`, Region 2 → Region 3). -/
  t₂ : ℝ
  /-- Third crossing time (`s = λ`, Region 3 → Region 4). -/
  t₃ : ℝ
  /-- Fourth crossing time (`x = h(s)`, return to Region 4 → Region 1 boundary). -/
  t₄ : ℝ
  ht₀₁ : t₀ < t₁
  ht₁₂ : t₁ < t₂
  ht₂₃ : t₂ < t₃
  ht₃₄ : t₃ < t₄
  hs₁ : (γ t₁).1 = p.lam
  hx₁_gt : p.h p.lam < (γ t₁).2
  hs₂_pos : 0 < (γ t₂).1
  hs₂_lt : (γ t₂).1 < p.lam
  hx₂ : (γ t₂).2 = p.h (γ t₂).1
  hs₃ : (γ t₃).1 = p.lam
  hx₃_pos : 0 < (γ t₃).2
  hx₃_lt : (γ t₃).2 < p.h p.lam
  hs₄_gt : p.lam < (γ t₄).1
  hs₄_lt : (γ t₄).1 < 1
  hx₄ : (γ t₄).2 = p.h (γ t₄).1
  hR1 : ∀ t ∈ Ioo t₀ t₁, p.inRegion1 (γ t)
  hR2 : ∀ t ∈ Ioo t₁ t₂, p.inRegion2 (γ t)
  hR3 : ∀ t ∈ Ioo t₂ t₃, p.inRegion3 (γ t)
  hR4 : ∀ t ∈ Ioo t₃ t₄, p.inRegion4 (γ t)
  hs_anti₁ : StrictAntiOn (fun t ↦ (γ t).1) (Icc t₀ t₁)
  hx_mono₁ : StrictMonoOn (fun t ↦ (γ t).2) (Icc t₀ t₁)
  hs_anti₂ : StrictAntiOn (fun t ↦ (γ t).1) (Icc t₁ t₂)
  hx_anti₂ : StrictAntiOn (fun t ↦ (γ t).2) (Icc t₁ t₂)
  hs_mono₃ : StrictMonoOn (fun t ↦ (γ t).1) (Icc t₂ t₃)
  hx_anti₃ : StrictAntiOn (fun t ↦ (γ t).2) (Icc t₂ t₃)
  hs_mono₄ : StrictMonoOn (fun t ↦ (γ t).1) (Icc t₃ t₄)
  hx_mono₄ : StrictMonoOn (fun t ↦ (γ t).2) (Icc t₃ t₄)

/-- Construct the full four-phase cycle crossings `(P₁, P₂, P₃, P₄)` for any positive solution
`γ` on `Ici t₀` starting at `(s₀, h s₀)` with `λ < s₀ < 1`. -/
noncomputable def cycleCrossings (p : Params) {γ : ℝ → ℝ × ℝ} {t₀ s₀ : ℝ}
    (hγ : p.IsPositiveSolOn γ (Ici t₀))
    (hs₀_gt : p.lam < s₀) (hs₀_lt : s₀ < 1) (hinit : γ t₀ = (s₀, p.h s₀)) :
    p.CycleCrossings γ t₀ s₀ := by
  classical
  have h1 := p.crossRegion1 hγ hs₀_gt hs₀_lt hinit
  let t₁ : ℝ := h1.choose
  obtain ⟨ht₀₁, hs₁, hx₁_gt, hR1, hs_anti₁, hx_mono₁⟩ := h1.choose_spec
  have h2 := p.crossRegion2 (hγ.mono (Ici_subset_Ici.mpr ht₀₁.le)) hx₁_gt
    (Prod.ext hs₁ rfl)
  let t₂ : ℝ := h2.choose
  obtain ⟨ht₁₂, hs₂_pos, hs₂_lt, hx₂, hR2, hs_anti₂, hx_anti₂⟩ := h2.choose_spec
  have h3 := p.crossRegion3 (hγ.mono (Ici_subset_Ici.mpr (ht₀₁.trans ht₁₂).le))
    hs₂_pos hs₂_lt (Prod.ext rfl hx₂)
  let t₃ : ℝ := h3.choose
  obtain ⟨ht₂₃, hs₃, hx₃_pos, hx₃_lt, hR3, hs_mono₃, hx_anti₃⟩ := h3.choose_spec
  have h4 := p.crossRegion4 (hγ.mono (Ici_subset_Ici.mpr (ht₀₁.trans (ht₁₂.trans ht₂₃)).le))
    hx₃_lt (Prod.ext hs₃ rfl)
  let t₄ : ℝ := h4.choose
  obtain ⟨ht₃₄, hs₄_gt, hs₄_lt, hx₄, hR4, hs_mono₄, hx_mono₄⟩ := h4.choose_spec
  exact
    { t₁ := t₁, t₂ := t₂, t₃ := t₃, t₄ := t₄
      ht₀₁ := ht₀₁, ht₁₂ := ht₁₂, ht₂₃ := ht₂₃, ht₃₄ := ht₃₄
      hs₁ := hs₁, hx₁_gt := hx₁_gt
      hs₂_pos := hs₂_pos, hs₂_lt := hs₂_lt, hx₂ := hx₂
      hs₃ := hs₃, hx₃_pos := hx₃_pos, hx₃_lt := hx₃_lt
      hs₄_gt := hs₄_gt, hs₄_lt := hs₄_lt, hx₄ := hx₄
      hR1 := hR1, hR2 := hR2, hR3 := hR3, hR4 := hR4
      hs_anti₁ := hs_anti₁, hx_mono₁ := hx_mono₁
      hs_anti₂ := hs_anti₂, hx_anti₂ := hx_anti₂
      hs_mono₃ := hs_mono₃, hx_anti₃ := hx_anti₃
      hs_mono₄ := hs_mono₄, hx_mono₄ := hx_mono₄ }

private lemma strictAntiOn_union {f : ℝ → ℝ} {a b c : ℝ}
    (hf₁ : StrictAntiOn f (Icc a b)) (hf₂ : StrictAntiOn f (Icc b c)) :
    StrictAntiOn f (Icc a c) := by
  intro x hx y hy hxy
  rcases le_total x b with hxb | hbx <;> rcases le_total y b with hyb | hby
  · exact hf₁ ⟨hx.1, hxb⟩ ⟨hy.1, hyb⟩ hxy
  · rcases eq_or_lt_of_le hxb with rfl | hxb_lt
    · exact hf₂ ⟨le_rfl, hby.trans hy.2⟩ ⟨hby, hy.2⟩ hxy
    · rcases eq_or_lt_of_le hby with rfl | hby_lt
      · exact hf₁ ⟨hx.1, hxb⟩ ⟨hx.1.trans hxb, le_rfl⟩ hxy
      · exact (hf₂ ⟨le_rfl, hby_lt.le.trans hy.2⟩ ⟨hby_lt.le, hy.2⟩ hby_lt).trans
          (hf₁ ⟨hx.1, hxb⟩ ⟨hx.1.trans hxb_lt.le, le_rfl⟩ hxb_lt)
  · linarith
  · exact hf₂ ⟨hbx, hx.2⟩ ⟨hby, hy.2⟩ hxy

private lemma strictMonoOn_union {f : ℝ → ℝ} {a b c : ℝ}
    (hf₁ : StrictMonoOn f (Icc a b)) (hf₂ : StrictMonoOn f (Icc b c)) :
    StrictMonoOn f (Icc a c) := by
  intro x hx y hy hxy
  rcases le_total x b with hxb | hbx <;> rcases le_total y b with hyb | hby
  · exact hf₁ ⟨hx.1, hxb⟩ ⟨hy.1, hyb⟩ hxy
  · rcases eq_or_lt_of_le hxb with rfl | hxb_lt
    · exact hf₂ ⟨le_rfl, hby.trans hy.2⟩ ⟨hby, hy.2⟩ hxy
    · rcases eq_or_lt_of_le hby with rfl | hby_lt
      · exact hf₁ ⟨hx.1, hxb⟩ ⟨hx.1.trans hxb, le_rfl⟩ hxy
      · exact (hf₁ ⟨hx.1, hxb⟩ ⟨hx.1.trans hxb_lt.le, le_rfl⟩ hxb_lt).trans
          (hf₂ ⟨le_rfl, hby_lt.le.trans hy.2⟩ ⟨hby_lt.le, hy.2⟩ hby_lt)
  · linarith
  · exact hf₂ ⟨hbx, hx.2⟩ ⟨hby, hy.2⟩ hxy

private def toComplex (z : ℝ × ℝ) : ℂ := ⟨z.1, z.2⟩

private lemma toComplex_inj : Function.Injective toComplex := fun a b hab ↦ by
  ext
  · exact congrArg Complex.re hab
  · exact congrArg Complex.im hab

private lemma lipschitzWith_toComplex : LipschitzWith 2 toComplex := by
  refine LipschitzWith.of_dist_le_mul fun a b ↦ ?_
  rw [NNReal.coe_ofNat, Complex.dist_eq, Prod.dist_eq, Real.dist_eq, Real.dist_eq]
  have h1 : ‖toComplex a - toComplex b‖ ≤ |a.1 - b.1| + |a.2 - b.2| := by
    have h := Complex.norm_le_abs_re_add_abs_im (toComplex a - toComplex b)
    simpa [toComplex] using h
  linarith [le_max_left |a.1 - b.1| |a.2 - b.2|, le_max_right |a.1 - b.1| |a.2 - b.2|]

private lemma edist_real_eq_add_of_le_of_le {x b y : ℝ} (hxb : x ≤ b) (hby : b ≤ y) :
    edist x b + edist b y = edist x y := by
  rw [edist_dist, edist_dist, edist_dist, Real.dist_eq, Real.dist_eq, Real.dist_eq,
    abs_of_nonpos (sub_nonpos.mpr hxb), abs_of_nonpos (sub_nonpos.mpr hby),
    abs_of_nonpos (sub_nonpos.mpr (hxb.trans hby)),
    ← ENNReal.ofReal_add (by linarith) (by linarith)]
  congr 1; ring

private lemma piecewise_lipschitzOnWith {E : Type*} [PseudoMetricSpace E]
    {f : ℝ → E} {a b c : ℝ} {K₁ K₂ : ℝ≥0} (hab : a ≤ b) (hbc : b ≤ c)
    (hf₁ : LipschitzOnWith K₁ f (Icc a b)) (hf₂ : LipschitzOnWith K₂ f (Icc b c)) :
    LipschitzOnWith (max K₁ K₂) f (Icc a c) := by
  intro x hx y hy
  rcases le_total x b with hxb | hbx <;> rcases le_total y b with hyb | hby
  · exact (hf₁ ⟨hx.1, hxb⟩ ⟨hy.1, hyb⟩).trans (mul_le_mul_of_nonneg_right
      (ENNReal.coe_le_coe.mpr (le_max_left _ _)) zero_le)
  · calc edist (f x) (f y) ≤ edist (f x) (f b) + edist (f b) (f y) := edist_triangle _ _ _
      _ ≤ K₁ * edist x b + K₂ * edist b y :=
        add_le_add (hf₁ ⟨hx.1, hxb⟩ ⟨hab, le_rfl⟩) (hf₂ ⟨le_rfl, hbc⟩ ⟨hby, hy.2⟩)
      _ ≤ max K₁ K₂ * edist x b + max K₁ K₂ * edist b y := by
        gcongr <;> [exact le_max_left _ _; exact le_max_right _ _]
      _ = max K₁ K₂ * (edist x b + edist b y) := by ring
      _ = max K₁ K₂ * edist x y := by
        congr 1; exact edist_real_eq_add_of_le_of_le hxb hby
  · calc edist (f x) (f y) ≤ edist (f x) (f b) + edist (f b) (f y) := edist_triangle _ _ _
      _ ≤ K₂ * edist x b + K₁ * edist b y :=
        add_le_add (hf₂ ⟨hbx, hx.2⟩ ⟨le_rfl, hbc⟩) (hf₁ ⟨hab, le_rfl⟩ ⟨hy.1, hyb⟩)
      _ ≤ max K₁ K₂ * edist x b + max K₁ K₂ * edist b y := by
        gcongr <;> [exact le_max_right _ _; exact le_max_left _ _]
      _ = max K₁ K₂ * (edist x b + edist b y) := by ring
      _ = max K₁ K₂ * edist x y := by
        rw [edist_comm x b, edist_comm b y, edist_comm x y]
        congr 1; exact (add_comm _ _).trans (edist_real_eq_add_of_le_of_le hyb hbx)
  · exact (hf₂ ⟨hbx, hx.2⟩ ⟨hby, hy.2⟩).trans (mul_le_mul_of_nonneg_right
      (ENNReal.coe_le_coe.mpr (le_max_right _ _)) zero_le)

private lemma rayUp_isPreconnected (s y₀ : ℝ) :
    IsPreconnected {w : ℂ | w.re = s ∧ y₀ ≤ w.im} := by
  have hcv : Convex ℝ {w : ℂ | w.re = s ∧ y₀ ≤ w.im} := fun x hx y hy a b ha hb hab ↦ by
    refine ⟨?_, ?_⟩
    · dsimp at *
      simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
        hx.1, hy.1]
      calc a * s + b * s = (a + b) * s := by ring
        _ = s := by rw [hab, one_mul]
    · dsimp at *
      simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
      calc y₀ = a * y₀ + b * y₀ := by rw [← add_mul, hab, one_mul]
        _ ≤ a * x.im + b * y.im := add_le_add (mul_le_mul_of_nonneg_left hx.2 ha)
            (mul_le_mul_of_nonneg_left hy.2 hb)
  exact hcv.isPreconnected

private lemma verticalSegment_isPreconnected (s y₁ y₂ : ℝ) :
    IsPreconnected {w : ℂ | w.re = s ∧ y₁ ≤ w.im ∧ w.im ≤ y₂} := by
  have hcv : Convex ℝ {w : ℂ | w.re = s ∧ y₁ ≤ w.im ∧ w.im ≤ y₂} :=
    fun x hx y hy a b ha hb hab ↦ by
      refine ⟨?_, ?_, ?_⟩
      · dsimp at *
        simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
          hx.1, hy.1]
        calc a * s + b * s = (a + b) * s := by ring
          _ = s := by rw [hab, one_mul]
      · dsimp at *
        simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
        calc y₁ = a * y₁ + b * y₁ := by rw [← add_mul, hab, one_mul]
          _ ≤ a * x.im + b * y.im := add_le_add (mul_le_mul_of_nonneg_left hx.2.1 ha)
              (mul_le_mul_of_nonneg_left hy.2.1 hb)
      · dsimp at *
        simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
        calc a * x.im + b * y.im ≤ a * y₂ + b * y₂ :=
              add_le_add (mul_le_mul_of_nonneg_left hx.2.2 ha) (mul_le_mul_of_nonneg_left hy.2.2 hb)
          _ = y₂ := by rw [← add_mul, hab, one_mul]
  exact hcv.isPreconnected

private lemma vertical_order_of_disjoint_curves {γ₁ γ₂ : ℝ → ℝ × ℝ} {a₁ b₁ a₂ b₂ : ℝ}
    (ha₁b₁ : a₁ ≤ b₁) (ha₂b₂ : a₂ ≤ b₂)
    (hγ₁ : Continuous γ₁) (hγ₂ : Continuous γ₂)
    (hs₁ : StrictAntiOn (fun t ↦ (γ₁ t).1) (Icc a₁ b₁))
    (hs₂ : StrictAntiOn (fun t ↦ (γ₂ t).1) (Icc a₂ b₂))
    (hleft : (γ₁ a₁).1 = (γ₂ a₂).1) (hright : (γ₁ b₁).1 = (γ₂ b₂).1)
    (h_top : (γ₂ a₂).2 < (γ₁ a₁).2)
    (hdisj : ∀ r ∈ Icc a₂ b₂, ∀ u ∈ Icc a₁ b₁, γ₂ r ≠ γ₁ u) :
    (γ₂ b₂).2 < (γ₁ b₁).2 := by
  by_contra hle
  push Not at hle
  have hne : (γ₁ b₁).2 ≠ (γ₂ b₂).2 := fun heq ↦
    hdisj b₂ ⟨ha₂b₂, le_rfl⟩ b₁ ⟨ha₁b₁, le_rfl⟩ (Prod.ext hright.symm heq.symm)
  have hlt : (γ₁ b₁).2 < (γ₂ b₂).2 := lt_of_le_of_ne hle hne
  let S_hi : Set ℝ :=
    {r ∈ Icc a₂ b₂ | ∃ u ∈ Icc a₁ b₁, (γ₁ u).1 = (γ₂ r).1 ∧ (γ₁ u).2 ≤ (γ₂ r).2}
  let S_lo : Set ℝ :=
    {r ∈ Icc a₂ b₂ | ∃ u ∈ Icc a₁ b₁, (γ₁ u).1 = (γ₂ r).1 ∧ (γ₂ r).2 ≤ (γ₁ u).2}
  have hK_prod : IsCompact (Icc a₂ b₂ ×ˢ Icc a₁ b₁) := isCompact_Icc.prod isCompact_Icc
  have hc1 : Continuous (fun q : ℝ × ℝ ↦ (γ₁ q.2).1 - (γ₂ q.1).1) :=
    (continuous_fst.comp (hγ₁.comp continuous_snd)).sub
      (continuous_fst.comp (hγ₂.comp continuous_fst))
  have hS_hi_closed : IsClosed S_hi := by
    let hc2 := fun q : ℝ × ℝ ↦ (γ₂ q.1).2 - (γ₁ q.2).2
    have hc2_cont : Continuous hc2 :=
      (continuous_snd.comp (hγ₂.comp continuous_fst)).sub
        (continuous_snd.comp (hγ₁.comp continuous_snd))
    let T_hi : Set (ℝ × ℝ) := (Icc a₂ b₂ ×ˢ Icc a₁ b₁) ∩
      (((fun q : ℝ × ℝ ↦ (γ₁ q.2).1 - (γ₂ q.1).1) ⁻¹' {0}) ∩ (hc2 ⁻¹' Ici 0))
    have hT_closed : IsClosed T_hi :=
      (isClosed_Icc.prod isClosed_Icc).inter
        ((isClosed_singleton.preimage hc1).inter (isClosed_Ici.preimage hc2_cont))
    have hT_comp : IsCompact T_hi := hK_prod.of_isClosed_subset hT_closed (fun _ h ↦ h.1)
    have him : Prod.fst '' T_hi = S_hi := by
      ext r; simp only [mem_image, Prod.exists, T_hi, S_hi, mem_inter_iff, mem_preimage,
        mem_singleton_iff, mem_Ici, mem_prod, sub_eq_zero, mem_ofPred_eq]
      constructor
      · rintro ⟨a, u, ⟨⟨ha, hu⟩, h1, h2⟩, rfl⟩; exact ⟨ha, u, hu, h1, by linarith⟩
      · rintro ⟨hr, u, hu, h1, h2⟩; exact ⟨r, u, ⟨⟨hr, hu⟩, h1, by linarith⟩, rfl⟩
    rw [← him]; exact (hT_comp.image continuous_fst).isClosed
  have hS_lo_closed : IsClosed S_lo := by
    let hc2 := fun q : ℝ × ℝ ↦ (γ₁ q.2).2 - (γ₂ q.1).2
    have hc2_cont : Continuous hc2 :=
      (continuous_snd.comp (hγ₁.comp continuous_snd)).sub
        (continuous_snd.comp (hγ₂.comp continuous_fst))
    let T_lo : Set (ℝ × ℝ) := (Icc a₂ b₂ ×ˢ Icc a₁ b₁) ∩
      (((fun q : ℝ × ℝ ↦ (γ₁ q.2).1 - (γ₂ q.1).1) ⁻¹' {0}) ∩ (hc2 ⁻¹' Ici 0))
    have hT_closed : IsClosed T_lo :=
      (isClosed_Icc.prod isClosed_Icc).inter
        ((isClosed_singleton.preimage hc1).inter (isClosed_Ici.preimage hc2_cont))
    have hT_comp : IsCompact T_lo := hK_prod.of_isClosed_subset hT_closed (fun _ h ↦ h.1)
    have him : Prod.fst '' T_lo = S_lo := by
      ext r; simp only [mem_image, Prod.exists, T_lo, S_lo, mem_inter_iff, mem_preimage,
        mem_singleton_iff, mem_Ici, mem_prod, sub_eq_zero, mem_ofPred_eq]
      constructor
      · rintro ⟨a, u, ⟨⟨ha, hu⟩, h1, h2⟩, rfl⟩; exact ⟨ha, u, hu, h1, by linarith⟩
      · rintro ⟨hr, u, hu, h1, h2⟩; exact ⟨r, u, ⟨⟨hr, hu⟩, h1, by linarith⟩, rfl⟩
    rw [← him]; exact (hT_comp.image continuous_fst).isClosed
  have hcov : Icc a₂ b₂ ⊆ S_hi ∪ S_lo := fun r hr ↦ by
    have hmem : (γ₂ r).1 ∈ uIcc (γ₁ a₁).1 (γ₁ b₁).1 := by
      rw [hleft, hright, uIcc_of_ge (hs₂.antitoneOn (left_mem_Icc.mpr ha₂b₂)
        (right_mem_Icc.mpr ha₂b₂) ha₂b₂)]
      exact ⟨hs₂.antitoneOn hr (right_mem_Icc.mpr ha₂b₂) hr.2,
        hs₂.antitoneOn (left_mem_Icc.mpr ha₂b₂) hr hr.1⟩
    obtain ⟨u, hu, hu_eq⟩ := intermediate_value_uIcc (continuous_fst.comp hγ₁).continuousOn hmem
    rw [uIcc_of_le ha₁b₁] at hu
    rcases le_total (γ₁ u).2 (γ₂ r).2 with hle' | hge'
    · exact Or.inl ⟨hr, u, hu, hu_eq, hle'⟩
    · exact Or.inr ⟨hr, u, hu, hu_eq, hge'⟩
  have hne_hi : (Icc a₂ b₂ ∩ S_hi).Nonempty :=
    ⟨b₂, ⟨ha₂b₂, le_rfl⟩, ⟨ha₂b₂, le_rfl⟩, b₁, ⟨ha₁b₁, le_rfl⟩, hright, hlt.le⟩
  have hne_lo : (Icc a₂ b₂ ∩ S_lo).Nonempty :=
    ⟨a₂, ⟨le_rfl, ha₂b₂⟩, ⟨le_rfl, ha₂b₂⟩, a₁, ⟨le_rfl, ha₁b₁⟩, hleft, h_top.le⟩
  have h_inter : (S_hi ∩ S_lo).Nonempty := by
    by_contra hempty
    rw [Set.not_nonempty_iff_eq_empty] at hempty
    have hc_hi : (Icc a₂ b₂ ∩ S_hiᶜ).Nonempty := by
      obtain ⟨r, hr, hr_lo⟩ := hne_lo
      refine ⟨r, hr, fun hr_hi ↦ ?_⟩
      have : r ∈ S_hi ∩ S_lo := ⟨hr_hi, hr_lo⟩
      rw [hempty] at this; exact this
    have hc_lo : (Icc a₂ b₂ ∩ S_loᶜ).Nonempty := by
      obtain ⟨r, hr, hr_hi⟩ := hne_hi
      refine ⟨r, hr, fun hr_lo ↦ ?_⟩
      have : r ∈ S_hi ∩ S_lo := ⟨hr_hi, hr_lo⟩
      rw [hempty] at this; exact this
    have hsub_compl : Icc a₂ b₂ ⊆ S_hiᶜ ∪ S_loᶜ := fun r _ ↦ by
      by_contra hnot
      simp only [mem_union, mem_compl_iff, not_or, not_not] at hnot
      have : r ∈ S_hi ∩ S_lo := hnot
      rw [hempty] at this; exact this
    obtain ⟨r, hr, hnot_hi, hnot_lo⟩ :=
      isPreconnected_Icc S_hiᶜ S_loᶜ hS_hi_closed.isOpen_compl hS_lo_closed.isOpen_compl
        hsub_compl hc_hi hc_lo
    rcases hcov hr with h1 | h2
    · exact hnot_hi h1
    · exact hnot_lo h2
  obtain ⟨r, ⟨hr, u₁, hu₁, hu₁_eq, hu₁_le⟩, ⟨_, u₂, hu₂, hu₂_eq, hu₂_le⟩⟩ := h_inter
  have hu_eq : u₁ = u₂ := hs₁.injOn hu₁ hu₂ (hu₁_eq.trans hu₂_eq.symm)
  subst hu_eq
  exact hdisj r hr u₁ hu₁ (Prod.ext hu₁_eq.symm (le_antisymm hu₂_le hu₁_le))

private lemma normal_side_vs_graph {γ : ℝ → ℝ × ℝ} {a b u₀ len : ℝ}
    (hu₀ : u₀ ∈ Ioo a b) (hlen : 0 < len)
    (hγ_cont : Continuous γ)
    (hs_anti : StrictAntiOn (fun t ↦ (γ t).1) (Icc a b))
    {w₁ w₂ : ℝ} (hw₁ : w₁ < 0)
    (hds : HasDerivAt (fun t ↦ (γ t).1) w₁ u₀)
    (hdx : HasDerivAt (fun t ↦ (γ t).2) w₂ u₀) :
    ∀ᶠ h : ℝ in 𝓝[>] 0,
      (∃ t_hi ∈ Ioo a b, (γ t_hi).1 = (γ u₀).1 + h * (len * w₂) ∧
        (γ t_hi).2 < (γ u₀).2 - h * (len * w₁)) ∧
      (∃ t_lo ∈ Ioo a b, (γ t_lo).1 = (γ u₀).1 - h * (len * w₂) ∧
        (γ u₀).2 + h * (len * w₁) < (γ t_lo).2) := by
  let num : ℝ := len * (w₁ ^ 2 + w₂ ^ 2)
  have hnum_pos : 0 < num := mul_pos hlen (add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero hw₁.ne)
    (sq_nonneg w₂))
  let C_bnd : ℝ := (|w₂| / |w₁| + 1) * (len * |w₂| / (|w₁| / 2))
  let η : ℝ := min (|w₁| / 4) (num / (2 * |w₁| * (C_bnd + 1)))
  have hw1_abs_pos : 0 < |w₁| := abs_pos.mpr hw₁.ne
  have hC_nonneg : 0 ≤ C_bnd := by positivity
  have hη_pos : 0 < η := lt_min (by positivity)
    (div_pos hnum_pos (mul_pos (mul_pos (by norm_num) hw1_abs_pos) (by linarith)))
  have hds_o := hasDerivAt_iff_isLittleO_nhds_zero.mp hds
  have hdx_o := hasDerivAt_iff_isLittleO_nhds_zero.mp hdx
  obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := Metric.mem_nhds_iff.mp (hds_o.bound hη_pos)
  obtain ⟨δ₂, hδ₂_pos, hδ₂⟩ := Metric.mem_nhds_iff.mp (hdx_o.bound hη_pos)
  let δ_u : ℝ := min (min δ₁ δ₂) (min (u₀ - a) (b - u₀)) / 2
  have hδ_u_pos : 0 < δ_u := by
    have h1 : 0 < min δ₁ δ₂ := lt_min hδ₁_pos hδ₂_pos
    have h2 : 0 < min (u₀ - a) (b - u₀) := lt_min (sub_pos.mpr hu₀.1) (sub_pos.mpr hu₀.2)
    positivity
  have hu_sub : Icc (u₀ - δ_u) (u₀ + δ_u) ⊆ Ioo a b := fun t ht ↦ by
    have hda : δ_u ≤ (u₀ - a) / 2 := by
      have := min_le_right (min δ₁ δ₂) (min (u₀ - a) (b - u₀))
      have := min_le_left (u₀ - a) (b - u₀)
      dsimp [δ_u]; linarith
    have hdb : δ_u ≤ (b - u₀) / 2 := by
      have := min_le_right (min δ₁ δ₂) (min (u₀ - a) (b - u₀))
      have := min_le_right (u₀ - a) (b - u₀)
      dsimp [δ_u]; linarith
    exact ⟨by linarith [ht.1, hu₀.1], by linarith [ht.2, hu₀.2]⟩
  have h_err : ∀ t ∈ Icc (u₀ - δ_u) (u₀ + δ_u),
      |(γ t).1 - (γ u₀).1 - w₁ * (t - u₀)| ≤ η * |t - u₀| ∧
      |(γ t).2 - (γ u₀).2 - w₂ * (t - u₀)| ≤ η * |t - u₀| := fun t ht ↦ by
    have hdist : dist (t - u₀) 0 < min δ₁ δ₂ := by
      rw [Real.dist_eq, sub_zero, abs_lt]
      have hd1 : δ_u ≤ min δ₁ δ₂ / 2 := by
        have := min_le_left (min δ₁ δ₂) (min (u₀ - a) (b - u₀))
        dsimp [δ_u]; linarith
      constructor <;> linarith [ht.1, ht.2, lt_min hδ₁_pos hδ₂_pos]
    have hm1 := hδ₁ (hdist.trans_le (min_le_left _ _))
    have hm2 := hδ₂ (hdist.trans_le (min_le_right _ _))
    have hm1' : |(γ t).1 - (γ u₀).1 - w₁ * (t - u₀)| ≤ η * |t - u₀| := by
      simpa only [mem_ofPred_eq, Real.norm_eq_abs, smul_eq_mul, add_sub_cancel,
        mul_comm (t - u₀)] using hm1
    have hm2' : |(γ t).2 - (γ u₀).2 - w₂ * (t - u₀)| ≤ η * |t - u₀| := by
      simpa only [mem_ofPred_eq, Real.norm_eq_abs, smul_eq_mul, add_sub_cancel,
        mul_comm (t - u₀)] using hm2
    exact ⟨hm1', hm2'⟩
  have hs_lo_lt : (γ (u₀ + δ_u)).1 < (γ u₀).1 :=
    hs_anti (Ioo_subset_Icc_self hu₀) (Ioo_subset_Icc_self (hu_sub ⟨by linarith, le_rfl⟩))
      (by linarith)
  have hs_hi_gt : (γ u₀).1 < (γ (u₀ - δ_u)).1 :=
    hs_anti (Ioo_subset_Icc_self (hu_sub ⟨le_rfl, by linarith⟩)) (Ioo_subset_Icc_self hu₀)
      (by linarith)
  let eps_s : ℝ := min ((γ u₀).1 - (γ (u₀ + δ_u)).1) ((γ (u₀ - δ_u)).1 - (γ u₀).1)
  have heps_s_pos : 0 < eps_s := lt_min (sub_pos.mpr hs_lo_lt) (sub_pos.mpr hs_hi_gt)
  filter_upwards [Ioo_mem_nhdsGT (div_pos heps_s_pos (by positivity : 0 < len * |w₂| + 1))]
    with h hh
  have hh_pos : 0 < h := hh.1
  have h_step : |h * (len * w₂)| < eps_s := by
    rw [abs_mul, abs_of_pos hh_pos, abs_mul, abs_of_pos hlen]
    calc h * (len * |w₂|) < (eps_s / (len * |w₂| + 1)) * (len * |w₂| + 1) :=
          mul_lt_mul' hh.2.le (by linarith) (by positivity) (by positivity)
      _ = eps_s := by field_simp
  have h_core : ∀ sign : ℝ, |sign| = 1 →
      ∃ t ∈ Ioo a b, (γ t).1 = (γ u₀).1 + sign * (h * (len * w₂)) ∧
        |(γ t).2 - ((γ u₀).2 + (w₂ / w₁) * (sign * (h * (len * w₂))))| <
          h * (num / (2 * |w₁|)) := by
    intro sign hsign
    have hmem_s : (γ u₀).1 + sign * (h * (len * w₂)) ∈
        uIcc (γ (u₀ - δ_u)).1 (γ (u₀ + δ_u)).1 := by
      rw [uIcc_of_ge (hs_lo_lt.le.trans hs_hi_gt.le)]
      have habs : |sign * (h * (len * w₂))| < eps_s := by
        rw [abs_mul, hsign, one_mul]; exact h_step
      have h1 : eps_s ≤ (γ u₀).1 - (γ (u₀ + δ_u)).1 := min_le_left _ _
      have h2 : eps_s ≤ (γ (u₀ - δ_u)).1 - (γ u₀).1 := min_le_right _ _
      rw [abs_lt] at habs
      exact ⟨by linarith, by linarith⟩
    have h_ivt := intermediate_value_uIcc (f := fun r ↦ (γ r).1)
      (continuous_fst.comp hγ_cont).continuousOn hmem_s
    obtain ⟨t, ht_mem, ht_eq⟩ := h_ivt
    change (γ t).1 = (γ u₀).1 + sign * (h * (len * w₂)) at ht_eq
    rw [uIcc_of_le (by linarith : u₀ - δ_u ≤ u₀ + δ_u)] at ht_mem
    refine ⟨t, hu_sub ht_mem, ht_eq, ?_⟩
    obtain ⟨hes, hex⟩ := h_err t ht_mem
    set εs := (γ t).1 - (γ u₀).1 - w₁ * (t - u₀)
    set εx := (γ t).2 - (γ u₀).2 - w₂ * (t - u₀)
    have ht_eq_diff : w₁ * (t - u₀) = sign * (h * (len * w₂)) - εs := by
      dsimp [εs]; linarith
    have hw1_abs : |w₁| * |t - u₀| ≤ h * (len * |w₂|) + η * |t - u₀| := by
      have h_eq : |w₁| * |t - u₀| = |w₁ * (t - u₀)| := (abs_mul w₁ _).symm
      rw [h_eq, ht_eq_diff]
      have h_tr := abs_sub (sign * (h * (len * w₂))) εs
      have h_s1 : |sign * (h * (len * w₂))| = h * (len * |w₂|) := by
        rw [abs_mul, hsign, one_mul, abs_mul, abs_of_pos hh_pos, abs_mul, abs_of_pos hlen]
      linarith
    have hη_le1 : η ≤ |w₁| / 4 := min_le_left _ _
    have ht_bound : |t - u₀| ≤ h * (len * |w₂| / (|w₁| / 2)) := by
      have h1 : (|w₁| / 2) * |t - u₀| ≤ (|w₁| - η) * |t - u₀| :=
        mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
      have h2 : (|w₁| - η) * |t - u₀| ≤ h * (len * |w₂|) := by linarith
      have h3 : (|w₁| / 2) * |t - u₀| ≤ h * (len * |w₂|) := h1.trans h2
      have h_pos : 0 < |w₁| / 2 := by linarith
      calc |t - u₀| = ((|w₁| / 2) * |t - u₀|) / (|w₁| / 2) := by field_simp [h_pos.ne']
        _ ≤ (h * (len * |w₂|)) / (|w₁| / 2) := div_le_div_of_nonneg_right h3 h_pos.le
        _ = h * (len * |w₂| / (|w₁| / 2)) := by ring
    have hw1_ne : w₁ ≠ 0 := hw₁.ne
    have h_alg : (γ t).2 - ((γ u₀).2 + (w₂ / w₁) * (sign * (h * (len * w₂)))) =
        εx - (w₂ / w₁) * εs := by
      have h_tu : t - u₀ = (sign * (h * (len * w₂)) - εs) / w₁ := by
        field_simp; linarith
      calc (γ t).2 - ((γ u₀).2 + (w₂ / w₁) * (sign * (h * (len * w₂))))
          = (w₂ * (t - u₀) + εx) - (w₂ / w₁) * (sign * (h * (len * w₂))) := by
              dsimp [εx]; ring
        _ = εx - (w₂ / w₁) * εs := by rw [h_tu]; field_simp; ring
    rw [h_alg]
    have h_abs_tot : |εx - (w₂ / w₁) * εs| ≤ (|w₂| / |w₁| + 1) * (η * |t - u₀|) := by
      calc |εx - (w₂ / w₁) * εs| ≤ |εx| + |(w₂ / w₁) * εs| := abs_sub _ _
        _ = |εx| + (|w₂| / |w₁|) * |εs| := by rw [abs_mul, abs_div]
        _ ≤ η * |t - u₀| + (|w₂| / |w₁|) * (η * |t - u₀|) := by
            gcongr
        _ = (|w₂| / |w₁| + 1) * (η * |t - u₀|) := by ring
    have h_eta_le2 : η ≤ num / (2 * |w₁| * (C_bnd + 1)) := min_le_right _ _
    calc |εx - (w₂ / w₁) * εs|
        ≤ (|w₂| / |w₁| + 1) * (η * |t - u₀|) := h_abs_tot
      _ ≤ (|w₂| / |w₁| + 1) * (η * (h * (len * |w₂| / (|w₁| / 2)))) := by gcongr
      _ = h * (η * C_bnd) := by dsimp [C_bnd]; ring
      _ ≤ h * ((num / (2 * |w₁| * (C_bnd + 1))) * C_bnd) := by gcongr
      _ < h * (num / (2 * |w₁|)) := by
          refine mul_lt_mul_of_pos_left ?_ hh_pos
          calc (num / (2 * |w₁| * (C_bnd + 1))) * C_bnd
              = (num / (2 * |w₁|)) * (C_bnd / (C_bnd + 1)) := by
                field_simp [hw1_abs_pos.ne', (by linarith : C_bnd + 1 ≠ 0)]
            _ < (num / (2 * |w₁|)) * 1 := by
                apply mul_lt_mul_of_pos_left _ (by positivity)
                rw [div_lt_one (by linarith)]; linarith
            _ = num / (2 * |w₁|) := mul_one _
  obtain ⟨t_hi, ht_hi_mem, ht_hi_s, ht_hi_x⟩ := h_core 1 (by norm_num)
  obtain ⟨t_lo, ht_lo_mem, ht_lo_s, ht_lo_x⟩ := h_core (-1) (by norm_num)
  have h_id : -(h * (len * w₁)) - (w₂ / w₁) * (1 * (h * (len * w₂))) =
      h * (num / |w₁|) := by
    rw [abs_of_neg hw₁]
    have hw1_ne : w₁ ≠ 0 := hw₁.ne
    dsimp [num]; field_simp; ring
  have h_id2 : h * (len * w₁) - (w₂ / w₁) * ((-1) * (h * (len * w₂))) =
      -(h * (num / |w₁|)) := by
    rw [abs_of_neg hw₁]
    have hw1_ne : w₁ ≠ 0 := hw₁.ne
    dsimp [num]; field_simp; ring
  have hpos_step : 0 < h * (num / |w₁|) := mul_pos hh_pos (div_pos hnum_pos hw1_abs_pos)
  refine ⟨⟨t_hi, ht_hi_mem, by simpa using ht_hi_s, ?_⟩,
          ⟨t_lo, ht_lo_mem, by linarith, ?_⟩⟩
  · have h1 := (abs_lt.mp ht_hi_x).2
    linarith [h_id, hpos_step, show h * (num / (2 * |w₁|)) = h * (num / |w₁|) / 2 by ring]
  · have h1 := (abs_lt.mp ht_lo_x).1
    linarith [h_id2, hpos_step, show h * (num / (2 * |w₁|)) = h * (num / |w₁|) / 2 by ring]

/-- Auxiliary lemma: if `(γ c.t₄).1 < (γ t₀).1`, then closing `(γ|[τ₁, c.t₄])` with the vertical
segment at `s₄ = (γ c.t₄).1` encloses `(γ t_star)` for `t_star > c.t₄` inside `filledHull C₁`,
contradicting the forward escape of `γ` by `hγ_per`. -/
private lemma star_mem_filledHull_aux (p : Params) {γ : ℝ → ℝ × ℝ} {t₀ s₀ : ℝ}
    (hγ_sol : p.IsPositiveSolOn γ univ) (hcont_γ : Continuous γ)
    (c : p.CycleCrossings γ t₀ s₀) {τ₁ s₄ len : ℝ} (hlen_pos : 0 < len)
    (hτ₁_mem : τ₁ ∈ Icc t₀ c.t₁) (hτ₁_Ioo : τ₁ ∈ Ioo t₀ c.t₁)
    (hlen_eq : len = c.t₄ - τ₁)
    {Γ₁ : ℝ → ℂ} (hΓ₁_arc : ∀ u, u ≤ 1 → Γ₁ u = toComplex (γ (τ₁ + u * len)))
    (hΓ₁_closed : Γ₁ 0 = Γ₁ 2)
    (hΓ₁_ac : AbsolutelyContinuousOnInterval Γ₁ 0 2)
    (hΓ₁_inj : InjOn Γ₁ (Ico 0 2))
    {t₅ s_star t_star u_top : ℝ}
    (hs_star_gt : p.lam < s_star) (hs_star_lt : s_star < s₄)
    (ht_star_eq : (γ t_star).1 = s_star) (ht_star_Ioo : t_star ∈ Ioo c.t₄ t₅)
    (hR1_new : ∀ t ∈ Ioo c.t₄ t₅, p.inRegion1 (γ t))
    (hu_top_eq : (γ u_top).1 = s_star) (hu_top_Ioo : u_top ∈ Ioo τ₁ c.t₁)
    (hx_star_lt_top : (γ t_star).2 < (γ u_top).2)
    (hC₁_trich : ∀ s ∈ Ioo p.lam s₄, ∀ y : ℝ, (⟨s, y⟩ : ℂ) ∈ Γ₁ '' uIcc 0 2 →
      (∃ u ∈ Ioo τ₁ c.t₁, (γ u).1 = s ∧ (γ u).2 = y) ∨
      (∃ u ∈ Ioo c.t₃ c.t₄, (γ u).1 = s ∧ (γ u).2 = y)) :
    toComplex (γ t_star) ∈ TauCeti.filledHull (Γ₁ '' uIcc 0 2) := by
  let C₁ : Set ℂ := Γ₁ '' uIcc 0 2
  let u_param : ℝ := (u_top - τ₁) / len
  have hu_param_Ioo : u_param ∈ Ioo 0 1 :=
    ⟨div_pos (sub_pos.mpr hu_top_Ioo.1) hlen_pos,
     (div_lt_one hlen_pos).mpr
       (by rw [hlen_eq]; linarith [hu_top_Ioo.2, c.ht₁₂, c.ht₂₃, c.ht₃₄])⟩
  have hu_param_mem : u_param ∈ Ioo 0 2 := ⟨hu_param_Ioo.1, by linarith [hu_param_Ioo.2]⟩
  have hΓ₁_ev : Γ₁ =ᶠ[𝓝 u_param] fun u ↦ toComplex (γ (τ₁ + u * len)) := by
    filter_upwards [Iio_mem_nhds hu_param_Ioo.2] with u hu
    exact hΓ₁_arc u (le_of_lt hu)
  have hτ₁_u : τ₁ + u_param * len = u_top := by
    dsimp [u_param]; field_simp [hlen_pos.ne']; ring
  let w₁ : ℝ := (p.vectorField (γ u_top)).1
  let w₂ : ℝ := (p.vectorField (γ u_top)).2
  let v : ℂ := ⟨len * w₁, len * w₂⟩
  have hw₁_neg : w₁ < 0 := by
    have hR1_top := c.hR1 u_top ⟨hτ₁_Ioo.1.trans hu_top_Ioo.1, hu_top_Ioo.2⟩
    have hs_pos := hγ_sol.s_pos (mem_univ u_top)
    dsimp [w₁]; rw [vectorField_def]
    exact mul_neg_of_neg_of_pos (sub_neg.mpr hR1_top.1) hs_pos
  have hv_re_neg : v.re < 0 := mul_neg_of_pos_of_neg hlen_pos hw₁_neg
  have hv_ne : v ≠ 0 := fun hv0 ↦ by rw [hv0] at hv_re_neg; simp at hv_re_neg
  have hΓ₁_deriv : HasDerivAt Γ₁ v u_param := by
    have hd_lin : HasDerivAt (fun u ↦ τ₁ + u * len) len u_param := by
      simpa using ((hasDerivAt_id' u_param).mul_const len).const_add τ₁
    have hd_γ : HasDerivAt (fun u ↦ γ (τ₁ + u * len)) (len • p.vectorField (γ u_top)) u_param := by
      have hd_at : HasDerivAt γ (p.vectorField (γ u_top)) (τ₁ + u_param * len) := by
        rw [hτ₁_u]; exact (hγ_sol u_top (mem_univ u_top)).2
      simpa only [Function.comp_def, smul_eq_mul] using hd_at.scomp u_param hd_lin
    have hd_c : HasDerivAt (fun u ↦ toComplex (γ (τ₁ + u * len))) v u_param := by
      have h1 := Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt u_param hd_γ.fst
      have h2 := (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt u_param hd_γ.snd).mul_const
        Complex.I
      convert h1.add h2 using 1
      · funext u; simp [toComplex, Complex.ext_iff]
      · exact Complex.ext (by simp [v, w₁]) (by simp [v, w₂])
    exact hd_c.congr_of_eventuallyEq hΓ₁_ev
  have hj := hΓ₁_ac.eventually_mem_filledHull_sdiff_and_notMem_of_hasDerivAt
    hΓ₁_closed hΓ₁_inj hu_param_mem hΓ₁_deriv hv_ne
  have h_norm := normal_side_vs_graph hu_top_Ioo hlen_pos hcont_γ
    (c.hs_anti₁.mono (Icc_subset_Icc hτ₁_mem.1 le_rfl)) hw₁_neg
    (hγ_sol.hasDerivAt_s (mem_univ u_top)) (hγ_sol.hasDerivAt_x (mem_univ u_top))
  have hR1_top_val : p.h s_star < (γ u_top).2 := by
    have h1 := (c.hR1 u_top ⟨hτ₁_Ioo.1.trans hu_top_Ioo.1, hu_top_Ioo.2⟩).1
    rw [← hu_top_eq]; exact h1
  let eps_x : ℝ := ((γ u_top).2 - p.h s_star) / 2
  have heps_x_pos : 0 < eps_x := half_pos (sub_pos.mpr hR1_top_val)
  have h_half_lt : p.h s_star < (γ u_top).2 - eps_x :=
    show p.h s_star < (γ u_top).2 - ((γ u_top).2 - p.h s_star) / 2 by linarith [hR1_top_val]
  obtain ⟨δ_h, hδ_h_pos, hδ_h⟩ := Metric.mem_nhds_iff.mp
    ((p.contDiff_h.continuous.continuousAt (x := s_star)).eventually (Iio_mem_nhds h_half_lt))
  let M_b : ℝ := min (min (s_star - p.lam) (s₄ - s_star)) δ_h
  have hM_b_pos : 0 < M_b := lt_min (lt_min (sub_pos.mpr hs_star_gt) (sub_pos.mpr hs_star_lt))
    hδ_h_pos
  have h_small : ∀ᶠ h : ℝ in 𝓝[>] 0,
      |h * (len * w₂)| < M_b ∧ |h * (len * w₁)| < eps_x := by
    filter_upwards [Ioo_mem_nhdsGT (by positivity : (0 : ℝ) <
      min (M_b / (2 * (|len * w₂| + 1))) (eps_x / (2 * (|len * w₁| + 1))))] with h hh
    have hh_pos : 0 < h := hh.1
    constructor
    · rw [abs_mul, abs_of_pos hh_pos]
      have hle1 : h < M_b / (2 * (|len * w₂| + 1)) := hh.2.trans_le (min_le_left _ _)
      have h1 : h * |len * w₂| ≤ M_b / 2 := by
        calc h * |len * w₂| ≤ (M_b / (2 * (|len * w₂| + 1))) * (|len * w₂| + 1) := by
              nlinarith [abs_nonneg (len * w₂)]
          _ = M_b / 2 := by field_simp
      linarith
    · rw [abs_mul, abs_of_pos hh_pos]
      have hle2 : h < eps_x / (2 * (|len * w₁| + 1)) := hh.2.trans_le (min_le_right _ _)
      have h2 : h * |len * w₁| ≤ eps_x / 2 := by
        calc h * |len * w₁| ≤ (eps_x / (2 * (|len * w₁| + 1))) * (|len * w₁| + 1) := by
              nlinarith [abs_nonneg (len * w₁)]
          _ = eps_x / 2 := by field_simp
      linarith
  obtain ⟨h, ⟨h_fh, _⟩, ⟨⟨t_hi, ht_hi_mem, ht_hi_s, ht_hi_x⟩,
      ⟨t_lo, ht_lo_mem, ht_lo_s, ht_lo_x⟩⟩, ⟨h_mb, h_ex⟩⟩ :=
    (hj.and (h_norm.and h_small)).exists
  have h_not_hi : Γ₁ u_param - h • (Complex.I * v) ∉ TauCeti.filledHull C₁ := by
    let z_hi : ℂ := Γ₁ u_param - h • (Complex.I * v)
    have hz_re : z_hi.re = (γ u_top).1 + h * (len * w₂) := by
      dsimp [z_hi]; rw [hΓ₁_arc u_param hu_param_Ioo.2.le, hτ₁_u]
      simp [toComplex, v]
    have hz_im : z_hi.im = (γ u_top).2 - h * (len * w₁) := by
      dsimp [z_hi]; rw [hΓ₁_arc u_param hu_param_Ioo.2.le, hτ₁_u]
      simp [toComplex, v]
    have hz_s_mem : z_hi.re ∈ Ioo p.lam s₄ := by
      rw [hz_re, hu_top_eq]
      have h1 := abs_lt.mp (h_mb.trans_le (min_le_left _ _))
      exact ⟨by linarith [(min_le_left (s_star - p.lam) (s₄ - s_star))],
             by linarith [(min_le_right (s_star - p.lam) (s₄ - s_star))]⟩
    let ray : Set ℂ := {w : ℂ | w.re = z_hi.re ∧ z_hi.im ≤ w.im}
    have hray_disj : ray ⊆ C₁ᶜ := by
      rintro w ⟨hw_re, hw_im⟩ hwC
      have hw_eq : w = ⟨z_hi.re, w.im⟩ := Complex.ext hw_re rfl
      rw [hw_eq] at hwC
      rcases hC₁_trich z_hi.re hz_s_mem w.im hwC with
        ⟨u, hu, hu_s, hu_x⟩ | ⟨u, hu, hu_s, hu_x⟩
      · have hu_eq : u = t_hi :=
          (c.hs_anti₁.mono (Icc_subset_Icc hτ₁_mem.1 le_rfl)).injOn
            ⟨hu.1.le, hu.2.le⟩ ⟨ht_hi_mem.1.le, ht_hi_mem.2.le⟩
            (hu_s.trans (by dsimp [w₂] at hz_re; exact hz_re.trans ht_hi_s.symm))
        subst hu_eq; linarith [hz_im]
      · have h1 : w.im < p.h z_hi.re := by simpa [hu_s, hu_x] using (c.hR4 u hu).1
        have h2 : p.h z_hi.re < (γ u_top).2 - eps_x := by
          refine hδ_h ?_
          rw [Metric.mem_ball, Real.dist_eq, hz_re, hu_top_eq, add_sub_cancel_left]
          exact h_mb.trans_le (min_le_right _ _)
        have h3 : (γ u_top).2 - eps_x ≤ z_hi.im := by
          rw [hz_im]; linarith [(abs_lt.mp h_ex).2]
        linarith
    intro hmem_fh
    have hray_sub : ray ⊆ connectedComponentIn C₁ᶜ z_hi :=
      (rayUp_isPreconnected z_hi.re z_hi.im).subset_connectedComponentIn ⟨rfl, le_rfl⟩ hray_disj
    have hbd := (TauCeti.mem_filledHull_iff.mp hmem_fh).subset hray_sub
    obtain ⟨R, hR⟩ := hbd.subset_closedBall (0 : ℂ)
    let y_big : ℝ := max (z_hi.im + 1) (|R| + 1)
    have hmem_ray : (⟨z_hi.re, y_big⟩ : ℂ) ∈ ray :=
      ⟨rfl, le_trans (by linarith) (le_max_left _ _)⟩
    have hball := hR hmem_ray
    rw [Metric.mem_closedBall, dist_zero_right] at hball
    have hy_le : y_big ≤ ‖(⟨z_hi.re, y_big⟩ : ℂ)‖ := by
      have := Complex.abs_im_le_norm (⟨z_hi.re, y_big⟩ : ℂ)
      dsimp at this
      rw [abs_of_pos (by positivity [le_max_right (z_hi.im + 1) (|R| + 1)])] at this
      exact this
    linarith [le_max_right (z_hi.im + 1) (|R| + 1), le_abs_self R]
  have hσ_eq : TauCeti.Contour.jordanSign Γ₁ 0 2 = 1 := by
    rcases hΓ₁_ac.jordanSign_eq_one_or_neg_one (by norm_num) hΓ₁_closed hΓ₁_inj with h1 | hn1
    · exact h1
    · exfalso
      rw [hn1] at h_fh
      simp only [Int.cast_neg, Int.cast_one, neg_smul, one_smul, smul_neg,
        ← sub_eq_add_neg] at h_fh
      exact h_not_hi h_fh.1
  rw [hσ_eq] at h_fh
  simp only [Int.cast_one, one_smul] at h_fh
  let z_lo : ℂ := Γ₁ u_param + h • (Complex.I * v)
  have hz_lo_re : z_lo.re = (γ u_top).1 - h * (len * w₂) := by
    dsimp [z_lo]; rw [hΓ₁_arc u_param hu_param_Ioo.2.le, hτ₁_u]
    simp [toComplex, v, sub_eq_add_neg]
  have hz_lo_im : z_lo.im = (γ u_top).2 + h * (len * w₁) := by
    dsimp [z_lo]; rw [hΓ₁_arc u_param hu_param_Ioo.2.le, hτ₁_u]
    simp [toComplex, v, sub_eq_add_neg]
  have hz_lo_s : z_lo.re ∈ Ioo p.lam s₄ := by
    rw [hz_lo_re, hu_top_eq]
    have h1 := abs_lt.mp (h_mb.trans_le (min_le_left _ _))
    exact ⟨by linarith [(min_le_left (s_star - p.lam) (s₄ - s_star))],
           by linarith [(min_le_right (s_star - p.lam) (s₄ - s_star))]⟩
  have hz_lo_h : p.h z_lo.re < z_lo.im := by
    have h1 : p.h z_lo.re < (γ u_top).2 - eps_x := by
      refine hδ_h ?_
      rw [Metric.mem_ball, Real.dist_eq, hz_lo_re, hu_top_eq, sub_sub_cancel_left, abs_neg]
      exact h_mb.trans_le (min_le_right _ _)
    have h2 : (γ u_top).2 - eps_x ≤ z_lo.im := by
      rw [hz_lo_im]; linarith [(abs_lt.mp h_ex).1]
    linarith
  let P1 : Set ℂ := {w : ℂ | w.re = z_lo.re ∧ p.h z_lo.re ≤ w.im ∧ w.im ≤ z_lo.im}
  let P2 : Set ℂ := (fun s : ℝ ↦ (⟨s, p.h s⟩ : ℂ)) '' uIcc z_lo.re s_star
  let P3 : Set ℂ := {w : ℂ | w.re = s_star ∧ p.h s_star ≤ w.im ∧ w.im ≤ (γ t_star).2}
  have hP2_cont : Continuous (fun s : ℝ ↦ (⟨s, p.h s⟩ : ℂ)) :=
    continuous_iff_continuousAt.mpr fun s ↦ by
      have : (fun r : ℝ ↦ (⟨r, p.h r⟩ : ℂ)) =
          fun r : ℝ ↦ (r : ℂ) + (p.h r : ℂ) * Complex.I := by
        funext r; apply Complex.ext <;> simp
      rw [this]
      exact (Complex.continuous_ofReal.continuousAt).add
        ((Complex.continuous_ofReal.continuousAt.comp
          p.contDiff_h.continuous.continuousAt).mul continuousAt_const)
  have hP2_conn : IsPreconnected P2 := isPreconnected_uIcc.image _ hP2_cont.continuousOn
  have hP1_disj : Disjoint P1 C₁ := Set.disjoint_left.mpr fun w hw hwC ↦ by
    rcases hw with ⟨hw_re, hw_lo, hw_hi⟩
    have hw_eq : w = ⟨z_lo.re, w.im⟩ := Complex.ext hw_re rfl
    rw [hw_eq] at hwC
    rcases hC₁_trich z_lo.re hz_lo_s w.im hwC with
      ⟨u, hu, hu_s, hu_x⟩ | ⟨u, hu, hu_s, hu_x⟩
    · have hu_eq : u = t_lo :=
        (c.hs_anti₁.mono (Icc_subset_Icc hτ₁_mem.1 le_rfl)).injOn
          ⟨hu.1.le, hu.2.le⟩ ⟨ht_lo_mem.1.le, ht_lo_mem.2.le⟩
          (hu_s.trans (by dsimp [w₂] at hz_lo_re; exact hz_lo_re.trans ht_lo_s.symm))
      subst hu_eq; linarith [hz_lo_im]
    · have h1 : w.im < p.h z_lo.re := by simpa [hu_s, hu_x] using (c.hR4 u hu).1
      linarith
  have hP2_disj : Disjoint P2 C₁ := Set.disjoint_left.mpr fun w hw hwC ↦ by
    rcases hw with ⟨s, hs, rfl⟩
    have hs_mem : s ∈ Ioo p.lam s₄ := by
      rcases le_total z_lo.re s_star with hle | hge
      · rw [uIcc_of_le hle] at hs
        exact ⟨hz_lo_s.1.trans_le hs.1, hs.2.trans_lt hs_star_lt⟩
      · rw [uIcc_of_ge hge] at hs
        exact ⟨hs_star_gt.trans_le hs.1, hs.2.trans_lt hz_lo_s.2⟩
    rcases hC₁_trich s hs_mem (p.h s) hwC with ⟨u, hu, hu_s, hu_x⟩ | ⟨u, hu, hu_s, hu_x⟩
    · have h1 := (c.hR1 u ⟨hτ₁_Ioo.1.trans hu.1, hu.2⟩).1
      rw [hu_s, hu_x] at h1; exact (lt_irrefl _ h1).elim
    · have h1 := (c.hR4 u hu).1
      rw [hu_s, hu_x] at h1; exact (lt_irrefl _ h1).elim
  have hP3_disj : Disjoint P3 C₁ := Set.disjoint_left.mpr fun w hw hwC ↦ by
    rcases hw with ⟨hw_re, hw_lo, hw_hi⟩
    have hw_eq : w = ⟨s_star, w.im⟩ := Complex.ext hw_re rfl
    rw [hw_eq] at hwC
    rcases hC₁_trich s_star ⟨hs_star_gt, hs_star_lt⟩ w.im hwC with
      ⟨u, hu, hu_s, hu_x⟩ | ⟨u, hu, hu_s, hu_x⟩
    · have hu_eq : u = u_top :=
        (c.hs_anti₁.mono (Icc_subset_Icc hτ₁_mem.1 le_rfl)).injOn
          ⟨hu.1.le, hu.2.le⟩ ⟨hu_top_Ioo.1.le, hu_top_Ioo.2.le⟩ (hu_s.trans hu_top_eq.symm)
      subst hu_eq; linarith [hx_star_lt_top]
    · have := (c.hR4 u hu).1; rw [hu_s] at this; linarith
  have h_mid1 : (⟨z_lo.re, p.h z_lo.re⟩ : ℂ) ∈ P1 ∩ P2 :=
    ⟨⟨rfl, le_rfl, hz_lo_h.le⟩, z_lo.re, left_mem_uIcc, rfl⟩
  have h_mid2 : (⟨s_star, p.h s_star⟩ : ℂ) ∈ P2 ∩ P3 :=
    ⟨⟨s_star, right_mem_uIcc, rfl⟩, rfl, le_rfl,
      by simpa [ht_star_eq] using (hR1_new t_star ht_star_Ioo).1.le⟩
  have hP1_sub : P1 ⊆ TauCeti.filledHull C₁ :=
    (verticalSegment_isPreconnected z_lo.re (p.h z_lo.re) z_lo.im).subset_filledHull
      hP1_disj ⟨z_lo, ⟨rfl, hz_lo_h.le, le_rfl⟩, h_fh.1⟩
  have hP2_sub : P2 ⊆ TauCeti.filledHull C₁ :=
    hP2_conn.subset_filledHull hP2_disj
      ⟨⟨z_lo.re, p.h z_lo.re⟩, h_mid1.2, hP1_sub h_mid1.1⟩
  have hP3_sub : P3 ⊆ TauCeti.filledHull C₁ :=
    (verticalSegment_isPreconnected s_star (p.h s_star) (γ t_star).2).subset_filledHull
      hP3_disj ⟨⟨s_star, p.h s_star⟩, h_mid2.2, hP2_sub h_mid2.1⟩
  have h_r1 : p.h s_star < (γ t_star).2 := by
    have h1 := (hR1_new t_star ht_star_Ioo).1
    rw [ht_star_eq] at h1; exact h1
  exact hP3_sub ⟨ht_star_eq, h_r1.le, le_rfl⟩

private lemma s_return_eq_of_cycleCrossings (p : Params) {γ : ℝ → ℝ × ℝ} {T : ℝ}
    (hper : p.IsPeriodicPositiveSol γ T) {t₀ : ℝ}
    (hs_max_all : ∀ t : ℝ, (γ t).1 ≤ (γ t₀).1)
    (hs₀_gt : p.lam < (γ t₀).1)
    (c : p.CycleCrossings γ t₀ (γ t₀).1) :
    (γ c.t₄).1 = (γ t₀).1 := by
  have ⟨hT_pos, hγ_sol, hγ_per, _⟩ := hper
  have hcont_γ : Continuous γ :=
    continuous_iff_continuousAt.mpr fun t ↦ (hγ_sol t (mem_univ t)).2.continuousAt
  by_contra hne_s
  have hs₄_lt : (γ c.t₄).1 < (γ t₀).1 := lt_of_le_of_ne (hs_max_all c.t₄) hne_s
  let s₄ : ℝ := (γ c.t₄).1
  have hbtw_τ₁ : s₄ ∈ uIcc (γ t₀).1 (γ c.t₁).1 := by
    rw [c.hs₁, uIcc_of_ge (by linarith [c.hs₄_gt, hs₄_lt])]
    exact ⟨c.hs₄_gt.le, hs₄_lt.le⟩
  obtain ⟨τ₁, hτ₁_mem, hτ₁_eq⟩ := intermediate_value_uIcc (f := fun t ↦ (γ t).1)
    (continuous_fst.comp hcont_γ).continuousOn hbtw_τ₁
  change (γ τ₁).1 = s₄ at hτ₁_eq
  rw [uIcc_of_le c.ht₀₁.le] at hτ₁_mem
  have hτ₁_Ioo : τ₁ ∈ Ioo t₀ c.t₁ :=
    ⟨lt_of_le_of_ne hτ₁_mem.1 fun h ↦ by rw [← h] at hτ₁_eq; linarith [hs₄_lt],
     lt_of_le_of_ne hτ₁_mem.2 fun h ↦ by rw [h, c.hs₁] at hτ₁_eq; linarith [c.hs₄_gt]⟩
  have hx_τ₁_gt : p.h s₄ < (γ τ₁).2 := by
    have h1 := (c.hR1 τ₁ hτ₁_Ioo).1
    rw [← hτ₁_eq]; exact h1
  have hs_anti_12 : StrictAntiOn (fun t ↦ (γ t).1) (Icc τ₁ c.t₂) :=
    strictAntiOn_union (c.hs_anti₁.mono (Icc_subset_Icc hτ₁_mem.1 le_rfl)) c.hs_anti₂
  have hs_mono_24 : StrictMonoOn (fun t ↦ (γ t).1) (Icc c.t₂ c.t₄) :=
    strictMonoOn_union c.hs_mono₃ c.hs_mono₄
  have hs_le_s₄ : ∀ t ∈ Icc τ₁ c.t₄, (γ t).1 ≤ s₄ := fun t ht ↦ by
    rcases le_total t c.t₂ with ht₂ | ht₂
    · simpa [hτ₁_eq] using hs_anti_12.antitoneOn
        (left_mem_Icc.mpr (hτ₁_Ioo.2.trans c.ht₁₂).le) ⟨ht.1, ht₂⟩ ht.1
    · simpa [s₄] using hs_mono_24.monotoneOn ⟨ht₂, ht.2⟩
        (right_mem_Icc.mpr (c.ht₂₃.trans c.ht₃₄).le) ht.2
  have hγ_inj_seg : InjOn γ (Icc τ₁ c.t₄) := by
    have h_cross : ∀ u v, u ∈ Ico τ₁ c.t₂ → v ∈ Icc c.t₂ c.t₄ → γ u ≠ γ v := by
      intro u v hu hv huv
      have hu_mem : τ₁ ≤ u ∧ u < c.t₂ := hu
      rcases eq_or_lt_of_le hu_mem.1 with hu_eq | hu_gt
      · rw [← hu_eq] at huv
        rcases eq_or_lt_of_le hv.2 with rfl | hv₄
        · have h2 := congrArg Prod.snd huv; rw [c.hx₄] at h2; linarith
        · have hs_lt := hs_mono_24 hv (right_mem_Icc.mpr (c.ht₂₃.trans c.ht₃₄).le) hv₄
          have h1 := congrArg Prod.fst huv; change (γ τ₁).1 = (γ v).1 at h1
          rw [hτ₁_eq] at h1; linarith
      · have hu_gt_h : p.h (γ u).1 < (γ u).2 := by
          rcases lt_trichotomy u c.t₁ with hu₁ | rfl | hu₁
          · exact (c.hR1 u ⟨hτ₁_Ioo.1.trans hu_gt, hu₁⟩).1
          · rw [c.hs₁]; exact c.hx₁_gt
          · exact (c.hR2 u ⟨hu₁, hu_mem.2⟩).1
        have hv_le_h : (γ v).2 ≤ p.h (γ v).1 := by
          rcases eq_or_lt_of_le hv.1 with rfl | hv₂
          · rw [c.hx₂]
          · rcases lt_trichotomy v c.t₃ with hv₃ | rfl | hv₃
            · exact (c.hR3 v ⟨hv₂, hv₃⟩).1.le
            · rw [c.hs₃]; exact c.hx₃_lt.le
            · rcases eq_or_lt_of_le hv.2 with rfl | hv₄
              · rw [c.hx₄]
              · exact (c.hR4 v ⟨hv₃, hv₄⟩).1.le
        rw [huv] at hu_gt_h; linarith
    intro a ha b hb hab
    rcases le_total a b with hle | hge
    · rcases eq_or_lt_of_le hle with rfl | hab_lt
      · rfl
      · exfalso
        rcases lt_or_ge a c.t₂ with ha₂ | ha₂
        · rcases lt_or_ge b c.t₂ with hb₂ | hb₂
          · exact (hs_anti_12 ⟨ha.1, ha₂.le⟩ ⟨hb.1, hb₂.le⟩ hab_lt).ne
              (congrArg Prod.fst hab.symm)
          · exact h_cross a b ⟨ha.1, ha₂⟩ ⟨hb₂, hb.2⟩ hab
        · exact (hs_mono_24 ⟨ha₂, ha.2⟩ ⟨ha₂.trans hab_lt.le, hb.2⟩ hab_lt).ne
            (congrArg Prod.fst hab)
    · rcases eq_or_lt_of_le hge with rfl | hba_lt
      · rfl
      · exfalso
        rcases lt_or_ge b c.t₂ with hb₂ | hb₂
        · rcases lt_or_ge a c.t₂ with ha₂ | ha₂
          · exact (hs_anti_12 ⟨hb.1, hb₂.le⟩ ⟨ha.1, ha₂.le⟩ hba_lt).ne
              (congrArg Prod.fst hab)
          · exact h_cross b a ⟨hb.1, hb₂⟩ ⟨ha₂, ha.2⟩ hab.symm
        · exact (hs_mono_24 ⟨hb₂, hb.2⟩ ⟨hb₂.trans hba_lt.le, ha.2⟩ hba_lt).ne
            (congrArg Prod.fst hab.symm)
  let len : ℝ := c.t₄ - τ₁
  have hlen_pos : 0 < len := by linarith [hτ₁_Ioo.2, c.ht₁₂, c.ht₂₃, c.ht₃₄]
  let Γ₁ : ℝ → ℂ := fun u ↦
    if u ≤ 1 then toComplex (γ (τ₁ + u * len))
    else ⟨s₄, (2 - u) * (γ c.t₄).2 + (u - 1) * (γ τ₁).2⟩
  have hΓ₁_closed : Γ₁ 0 = Γ₁ 2 := by
    dsimp [Γ₁]
    have h0 : (0 : ℝ) ≤ 1 := by norm_num
    have h2 : ¬ (2 : ℝ) ≤ 1 := by norm_num
    simp only [h0, h2, ↓reduceIte, zero_mul, add_zero]
    exact Complex.ext (by simp [toComplex, hτ₁_eq, s₄]) (by simp [toComplex]; ring)
  have hΓ₁_lip : ∃ K : ℝ≥0, LipschitzOnWith K Γ₁ (Icc 0 2) := by
    have hcont_vf : Continuous (fun t ↦ ‖p.vectorField (γ t)‖₊) :=
      continuous_nnNorm.comp ((p.contDiff_vectorField.continuous).comp hcont_γ)
    obtain ⟨t_max, _, ht_max⟩ := isCompact_Icc.exists_isMaxOn
      (⟨τ₁, le_rfl, by linarith⟩ : (Icc τ₁ c.t₄).Nonempty) hcont_vf.continuousOn
    let Kγ : ℝ≥0 := ‖p.vectorField (γ t_max)‖₊
    have hγ_lip : LipschitzOnWith Kγ γ (Icc τ₁ c.t₄) :=
      (convex_Icc τ₁ c.t₄).lipschitzOnWith_of_nnNorm_deriv_le
        (fun t _ ↦ (hγ_sol t (mem_univ t)).2.differentiableAt) fun t ht ↦ by
          rw [(hγ_sol t (mem_univ t)).2.deriv]; exact ht_max ht
    let Klen : ℝ≥0 := ⟨len, hlen_pos.le⟩
    have h1_lip : LipschitzOnWith (2 * Kγ * Klen) Γ₁ (Icc 0 1) := by
      intro u hu v hv
      have hu1 : Γ₁ u = toComplex (γ (τ₁ + u * len)) := by dsimp [Γ₁]; simp [hu.2]
      have hv1 : Γ₁ v = toComplex (γ (τ₁ + v * len)) := by dsimp [Γ₁]; simp [hv.2]
      rw [hu1, hv1]
      have hu_mem : τ₁ + u * len ∈ Icc τ₁ c.t₄ :=
        ⟨by nlinarith [hu.1, hlen_pos], by dsimp [len]; nlinarith [hu.2, hlen_pos]⟩
      have hv_mem : τ₁ + v * len ∈ Icc τ₁ c.t₄ :=
        ⟨by nlinarith [hv.1, hlen_pos], by dsimp [len]; nlinarith [hv.2, hlen_pos]⟩
      have h_dist_u : edist (τ₁ + u * len) (τ₁ + v * len) = (Klen : ENNReal) * edist u v := by
        rw [edist_dist, edist_dist, Real.dist_eq, Real.dist_eq,
          show (τ₁ + u * len) - (τ₁ + v * len) = (u - v) * len by ring, abs_mul,
          abs_of_pos hlen_pos, mul_comm |u - v| len, ENNReal.ofReal_mul hlen_pos.le]
        have hlen_eq : ENNReal.ofReal len = (Klen : ENNReal) := by
          rw [ENNReal.ofReal_eq_coe_nnreal hlen_pos.le]; rfl
        rw [hlen_eq]
      calc edist (toComplex (γ (τ₁ + u * len))) (toComplex (γ (τ₁ + v * len)))
          ≤ 2 * edist (γ (τ₁ + u * len)) (γ (τ₁ + v * len)) := lipschitzWith_toComplex _ _
        _ ≤ 2 * (↑Kγ * edist (τ₁ + u * len) (τ₁ + v * len)) :=
          mul_le_mul_of_nonneg_left (hγ_lip hu_mem hv_mem) zero_le
        _ = ↑(2 * Kγ * Klen) * edist u v := by
          rw [h_dist_u]; push_cast; ring
    let Ky : ℝ≥0 := ⟨|(γ τ₁).2 - (γ c.t₄).2|, abs_nonneg _⟩
    have h2_lip : LipschitzOnWith Ky Γ₁ (Icc 1 2) := by
      intro u hu v hv
      have hΓ_eq : ∀ w ∈ Icc (1 : ℝ) 2,
          Γ₁ w = ⟨s₄, (2 - w) * (γ c.t₄).2 + (w - 1) * (γ τ₁).2⟩ := fun w hw ↦ by
        rcases eq_or_lt_of_le hw.1 with rfl | hw1
        · dsimp [Γ₁]; simp only [le_rfl, ↓reduceIte, one_mul, add_sub_cancel, len, s₄]
          exact Complex.ext (by simp [toComplex]) (by simp [toComplex]; ring)
        · dsimp [Γ₁]; simp [not_le.mpr hw1]
      rw [hΓ_eq u hu, hΓ_eq v hv, edist_dist, edist_dist, Complex.dist_eq]
      have hsub : (⟨s₄, (2 - u) * (γ c.t₄).2 + (u - 1) * (γ τ₁).2⟩ : ℂ) -
          ⟨s₄, (2 - v) * (γ c.t₄).2 + (v - 1) * (γ τ₁).2⟩ =
          (((u - v) * ((γ τ₁).2 - (γ c.t₄).2)) : ℝ) * Complex.I :=
        Complex.ext (by simp) (by simp; ring)
      rw [hsub, norm_mul, Complex.norm_real, Complex.norm_I, mul_one, Real.norm_eq_abs, abs_mul,
        mul_comm |u - v|, ENNReal.ofReal_mul (abs_nonneg _), Real.dist_eq]
      have hKy_eq : ENNReal.ofReal |(γ τ₁).2 - (γ c.t₄).2| = (Ky : ENNReal) := by
        rw [ENNReal.ofReal_eq_coe_nnreal (abs_nonneg _)]; rfl
      rw [hKy_eq]
    exact ⟨_, piecewise_lipschitzOnWith (by norm_num) (by norm_num) h1_lip h2_lip⟩
  obtain ⟨K_Γ₁, hK_Γ₁⟩ := hΓ₁_lip
  have hΓ₁_ac : AbsolutelyContinuousOnInterval Γ₁ 0 2 :=
    (uIcc_of_le (by norm_num : (0 : ℝ) ≤ 2) ▸ hK_Γ₁).absolutelyContinuousOnInterval
  have hΓ₁_inj : InjOn Γ₁ (Ico 0 2) := by
    have h_arc_vs_V : ∀ u ∈ Icc (0 : ℝ) 1, ∀ v ∈ Ioo (1 : ℝ) 2, Γ₁ u ≠ Γ₁ v := by
      intro u hu v hv heq
      have hu1 : Γ₁ u = toComplex (γ (τ₁ + u * len)) := by dsimp [Γ₁]; simp [hu.2]
      have hv1 : Γ₁ v = ⟨s₄, (2 - v) * (γ c.t₄).2 + (v - 1) * (γ τ₁).2⟩ := by
        dsimp [Γ₁]; simp [not_le.mpr hv.1]
      rw [hu1, hv1] at heq
      have hs_u : (γ (τ₁ + u * len)).1 = s₄ := by
        simpa [toComplex] using congrArg Complex.re heq
      have hx_u : (γ (τ₁ + u * len)).2 = (2 - v) * (γ c.t₄).2 + (v - 1) * (γ τ₁).2 := by
        simpa [toComplex] using congrArg Complex.im heq
      rcases eq_or_lt_of_le hu.1 with rfl | hu0
      · simp only [zero_mul, add_zero] at hx_u
        have hlt_x : (γ c.t₄).2 < (γ τ₁).2 := by rw [c.hx₄]; exact hx_τ₁_gt
        nlinarith [hv.1, hv.2]
      · rcases eq_or_lt_of_le hu.2 with rfl | hu1_lt
        · simp only [one_mul, add_sub_cancel, len] at hx_u
          have hlt_x : (γ c.t₄).2 < (γ τ₁).2 := by rw [c.hx₄]; exact hx_τ₁_gt
          nlinarith [hv.1, hv.2]
        · have ht_mem : τ₁ + u * len ∈ Ioo τ₁ c.t₄ :=
            ⟨by nlinarith, by dsimp [len]; nlinarith [hu1_lt, hlen_pos]⟩
          have hs_lt : (γ (τ₁ + u * len)).1 < s₄ := by
            rcases lt_or_ge (τ₁ + u * len) c.t₂ with ht₂ | ht₂
            · have := hs_anti_12 (left_mem_Icc.mpr (hτ₁_Ioo.2.trans c.ht₁₂).le)
                ⟨ht_mem.1.le, ht₂.le⟩ ht_mem.1
              change (γ (τ₁ + u * len)).1 < (γ τ₁).1 at this; rw [hτ₁_eq] at this; exact this
            · exact hs_mono_24 ⟨ht₂, ht_mem.2.le⟩
                (right_mem_Icc.mpr (c.ht₂₃.trans c.ht₃₄).le) ht_mem.2
          linarith
    intro a ha b hb hab
    rcases le_or_gt a 1 with ha1 | ha1 <;> rcases le_or_gt b 1 with hb1 | hb1
    · have ha_mem : τ₁ + a * len ∈ Icc τ₁ c.t₄ :=
        ⟨by nlinarith [ha.1, hlen_pos], by dsimp [len]; nlinarith [ha1, hlen_pos]⟩
      have hb_mem : τ₁ + b * len ∈ Icc τ₁ c.t₄ :=
        ⟨by nlinarith [hb.1, hlen_pos], by dsimp [len]; nlinarith [hb1, hlen_pos]⟩
      have ha_eq : Γ₁ a = toComplex (γ (τ₁ + a * len)) := by dsimp [Γ₁]; simp [ha1]
      have hb_eq : Γ₁ b = toComplex (γ (τ₁ + b * len)) := by dsimp [Γ₁]; simp [hb1]
      rw [ha_eq, hb_eq] at hab
      have ht_eq := hγ_inj_seg ha_mem hb_mem (toComplex_inj hab)
      nlinarith [hlen_pos]
    · exfalso; exact h_arc_vs_V a ⟨ha.1, ha1⟩ b ⟨hb1, hb.2⟩ hab
    · exfalso; exact h_arc_vs_V b ⟨hb.1, hb1⟩ a ⟨ha1, ha.2⟩ hab.symm
    · have ha_eq : Γ₁ a = ⟨s₄, (2 - a) * (γ c.t₄).2 + (a - 1) * (γ τ₁).2⟩ := by
        dsimp [Γ₁]; simp [not_le.mpr ha1]
      have hb_eq : Γ₁ b = ⟨s₄, (2 - b) * (γ c.t₄).2 + (b - 1) * (γ τ₁).2⟩ := by
        dsimp [Γ₁]; simp [not_le.mpr hb1]
      rw [ha_eq, hb_eq] at hab
      have him := congrArg Complex.im hab
      dsimp at him
      have hlt_x : (γ c.t₄).2 < (γ τ₁).2 := by rw [c.hx₄]; exact hx_τ₁_gt
      nlinarith
  let C₁ : Set ℂ := Γ₁ '' uIcc 0 2
  have hC₁_closed : IsClosed C₁ := by
    exact (isCompact_uIcc.image_of_continuousOn hΓ₁_ac.continuousOn).isClosed
  have hC₁_re_le : ∀ z ∈ C₁, z.re ≤ s₄ := by
    rintro _ ⟨u, hu, rfl⟩
    rw [uIcc_of_le (by norm_num)] at hu
    dsimp [Γ₁]
    split_ifs with hu1
    · exact hs_le_s₄ (τ₁ + u * len) ⟨by nlinarith [hu.1, hlen_pos],
        by dsimp [len]; nlinarith [hu1, hlen_pos]⟩
    · rfl
  have hfh_re_le : ∀ z ∈ TauCeti.filledHull C₁, z.re ≤ s₄ := by
    intro z hz
    by_contra hgt
    push Not at hgt
    let ray : Set ℂ := {w : ℂ | s₄ < w.re}
    have hray_conn : IsPreconnected ray :=
      (convex_halfSpace_gt (Complex.reLm.isLinear) s₄).isPreconnected
    have hray_disj : ray ⊆ C₁ᶜ := fun w hw hwC ↦ (hC₁_re_le w hwC).not_gt hw
    have hray_sub : ray ⊆ connectedComponentIn C₁ᶜ z :=
      hray_conn.subset_connectedComponentIn hgt hray_disj
    have hbd := (TauCeti.mem_filledHull_iff.mp hz).subset hray_sub
    obtain ⟨R, hR⟩ := hbd.subset_closedBall (0 : ℂ)
    let x_big : ℝ := max (s₄ + 1) (|R| + 1)
    have hw_mem : (⟨x_big, 0⟩ : ℂ) ∈ ray := lt_of_lt_of_le (lt_add_one s₄) (le_max_left _ _)
    have hball := hR hw_mem
    rw [Metric.mem_closedBall, dist_zero_right] at hball
    have hre_le : x_big ≤ ‖(⟨x_big, 0⟩ : ℂ)‖ := by
      have := Complex.abs_re_le_norm (⟨x_big, 0⟩ : ℂ)
      have hx_pos : 0 < x_big := lt_of_lt_of_le (by positivity) (le_max_right _ _)
      dsimp at this; rwa [abs_of_pos hx_pos] at this
    have h1 : |R| + 1 ≤ x_big := le_max_right _ _
    linarith [le_abs_self R]
  have hc₂ := p.crossRegion1 (hγ_sol.mono (subset_univ _)) c.hs₄_gt c.hs₄_lt
    (Prod.ext rfl c.hx₄)
  obtain ⟨t₅, ht₅_gt, ht₅_s, _, hR1_new, hs_anti_new, _⟩ := hc₂
  let s_star : ℝ := (p.lam + s₄) / 2
  have hs_star_gt : p.lam < s_star := by dsimp [s_star]; linarith [c.hs₄_gt]
  have hs_star_lt : s_star < s₄ := by dsimp [s_star]; linarith [c.hs₄_gt]
  have hbtw_star : s_star ∈ uIcc (γ c.t₄).1 (γ t₅).1 := by
    rw [ht₅_s, uIcc_of_ge c.hs₄_gt.le]
    exact ⟨hs_star_gt.le, hs_star_lt.le⟩
  obtain ⟨t_star, ht_star_mem, ht_star_eq⟩ := intermediate_value_uIcc (f := fun t ↦ (γ t).1)
    (continuous_fst.comp hcont_γ).continuousOn hbtw_star
  change (γ t_star).1 = s_star at ht_star_eq
  rw [uIcc_of_le ht₅_gt.le] at ht_star_mem
  have ht_star_Ioo : t_star ∈ Ioo c.t₄ t₅ :=
    ⟨lt_of_le_of_ne ht_star_mem.1 fun h ↦ by rw [← h] at ht_star_eq; linarith [hs_star_lt],
     lt_of_le_of_ne ht_star_mem.2 fun h ↦ by rw [h, ht₅_s] at ht_star_eq; linarith [hs_star_gt]⟩
  have h_no_meet_seg : ∀ t > c.t₄, (∀ r ∈ Ico c.t₄ t, (γ r).1 ≤ s₄) →
      ∀ τ ∈ Icc τ₁ c.t₄, γ t ≠ γ τ := by
    intro t ht hle_r τ hτ hEq
    let P_sm : ℝ := t - τ
    have hP_sm_pos : 0 < P_sm := by linarith [hτ.2]
    have hper_sm : Function.Periodic γ P_sm := by
      have hmatch : (fun u ↦ γ (u + P_sm)) τ = γ τ := by
        dsimp only; rw [show τ + P_sm = t by dsimp [P_sm]; ring, hEq]
      have heq := p.eqOn_of_solOn_ordConnected ordConnected_univ (mem_univ τ)
        (fun u _ ↦ by
          have hd := (hγ_sol (u + P_sm) (mem_univ _)).2.scomp u
            ((hasDerivAt_id' u).add_const P_sm)
          simpa only [Function.comp_def, one_smul] using hd)
        (fun u _ ↦ (hγ_sol u (mem_univ u)).2) hmatch
      exact fun u ↦ heq (mem_univ u)
    have hmax_s₄ : (γ t₀).1 ≤ s₄ := by
      obtain ⟨v, hv, hv_eq⟩ := (show Function.Periodic (fun u ↦ γ (u + τ)) P_sm from
        fun u ↦ by dsimp only; rw [show u + P_sm + τ = (u + τ) + P_sm by ring, hper_sm])
        |>.exists_mem_Ico₀ hP_sm_pos (t₀ - τ)
      have hv_mem : v + τ ∈ Ico τ t := ⟨by linarith [hv.1], by linarith [hv.2]⟩
      have hγ_eq_v : γ t₀ = γ (v + τ) := by simpa [sub_add_cancel] using hv_eq
      rw [hγ_eq_v]
      rcases le_total (v + τ) c.t₄ with hv₄ | hv₄
      · exact hs_le_s₄ (v + τ) ⟨hτ.1.trans hv_mem.1, hv₄⟩
      · exact hle_r (v + τ) ⟨hv₄, hv_mem.2⟩
    linarith [hs₄_lt]
  have hs_le_Icc_new : ∀ r ∈ Ico c.t₄ t_star, (γ r).1 ≤ s₄ := fun r hr ↦ by
    simpa [s₄] using hs_anti_new.antitoneOn (left_mem_Icc.mpr ht₅_gt.le)
      ⟨hr.1, hr.2.le.trans ht_star_mem.2⟩ hr.1
  have hbtw_top : s_star ∈ uIcc (γ τ₁).1 (γ c.t₁).1 := by
    rw [c.hs₁, hτ₁_eq, uIcc_of_ge c.hs₄_gt.le]
    exact ⟨hs_star_gt.le, hs_star_lt.le⟩
  obtain ⟨u_top, hu_top_mem, hu_top_eq⟩ := intermediate_value_uIcc (f := fun t ↦ (γ t).1)
    (continuous_fst.comp hcont_γ).continuousOn hbtw_top
  change (γ u_top).1 = s_star at hu_top_eq
  rw [uIcc_of_le hτ₁_Ioo.2.le] at hu_top_mem
  have hu_top_Ioo : u_top ∈ Ioo τ₁ c.t₁ :=
    ⟨lt_of_le_of_ne hu_top_mem.1 fun h ↦ by rw [← h, hτ₁_eq] at hu_top_eq; linarith [hs_star_lt],
     lt_of_le_of_ne hu_top_mem.2 fun h ↦ by rw [h, c.hs₁] at hu_top_eq; linarith [hs_star_gt]⟩
  have hbtw_bot : s_star ∈ uIcc (γ c.t₃).1 (γ c.t₄).1 := by
    rw [c.hs₃, uIcc_of_le c.hs₄_gt.le]
    exact ⟨hs_star_gt.le, hs_star_lt.le⟩
  obtain ⟨u_bot, hu_bot_mem, hu_bot_eq⟩ := intermediate_value_uIcc (f := fun t ↦ (γ t).1)
    (continuous_fst.comp hcont_γ).continuousOn hbtw_bot
  change (γ u_bot).1 = s_star at hu_bot_eq
  rw [uIcc_of_le c.ht₃₄.le] at hu_bot_mem
  have hu_bot_Ioo : u_bot ∈ Ioo c.t₃ c.t₄ :=
    ⟨lt_of_le_of_ne hu_bot_mem.1 fun h ↦ by rw [← h, c.hs₃] at hu_bot_eq; linarith [hs_star_gt],
     lt_of_le_of_ne hu_bot_mem.2 fun h ↦ by rw [h] at hu_bot_eq; linarith [hs_star_lt]⟩
  have hx_star_lt_top : (γ t_star).2 < (γ u_top).2 := by
    refine vertical_order_of_disjoint_curves hu_top_Ioo.1.le ht_star_Ioo.1.le
      hcont_γ hcont_γ
      (c.hs_anti₁.mono (Icc_subset_Icc hτ₁_mem.1 hu_top_Ioo.2.le))
      (hs_anti_new.mono (Icc_subset_Icc le_rfl ht_star_Ioo.2.le))
      hτ₁_eq (hu_top_eq.trans ht_star_eq.symm)
      (by rw [c.hx₄]; exact hx_τ₁_gt) ?_
    intro r hr u hu
    rcases eq_or_lt_of_le hr.1 with rfl | hr_gt
    · intro hEq
      rcases eq_or_lt_of_le hu.1 with rfl | hu_gt
      · have h2 := congrArg Prod.snd hEq; rw [c.hx₄] at h2; linarith
      · have hs_lt := (c.hs_anti₁.mono (Icc_subset_Icc hτ₁_mem.1 hu_top_Ioo.2.le))
          (left_mem_Icc.mpr hu_top_Ioo.1.le) hu hu_gt
        have h1 := congrArg Prod.fst hEq; change (γ c.t₄).1 = (γ u).1 at h1
        change (γ u).1 < (γ τ₁).1 at hs_lt; rw [hτ₁_eq] at hs_lt; linarith
    · exact h_no_meet_seg r hr_gt (fun w hw ↦ hs_le_Icc_new w ⟨hw.1, hw.2.trans_le hr.2⟩) u
        ⟨hu.1, hu.2.trans (hu_top_Ioo.2.trans (c.ht₁₂.trans (c.ht₂₃.trans c.ht₃₄))).le⟩
  have hC₁_trich : ∀ s ∈ Ioo p.lam s₄, ∀ y : ℝ, (⟨s, y⟩ : ℂ) ∈ C₁ →
      (∃ u ∈ Ioo τ₁ c.t₁, (γ u).1 = s ∧ (γ u).2 = y) ∨
      (∃ u ∈ Ioo c.t₃ c.t₄, (γ u).1 = s ∧ (γ u).2 = y) := by
    rintro s hs y ⟨w, hw, hweq⟩
    rw [uIcc_of_le (by norm_num)] at hw
    dsimp [Γ₁] at hweq
    split_ifs at hweq with hw1
    · have hs_eq : (γ (τ₁ + w * len)).1 = s := by
        simpa [toComplex] using congrArg Complex.re hweq
      have hx_eq : (γ (τ₁ + w * len)).2 = y := by
        simpa [toComplex] using congrArg Complex.im hweq
      let t := τ₁ + w * len
      have ht_mem : t ∈ Icc τ₁ c.t₄ :=
        ⟨by nlinarith [hw.1, hlen_pos], by dsimp [len, t]; nlinarith [hw1, hlen_pos]⟩
      rcases lt_or_ge t c.t₁ with ht₁ | ht₁
      · have hlt : τ₁ < t := lt_of_le_of_ne ht_mem.1 fun h ↦ by
          have h' : (γ τ₁).1 = s := by change (γ t).1 = s at hs_eq; rw [← h] at hs_eq; exact hs_eq
          rw [hτ₁_eq] at h'; linarith [hs.2]
        exact Or.inl ⟨t, ⟨hlt, ht₁⟩, hs_eq, hx_eq⟩
      · rcases le_or_gt t c.t₃ with ht₃ | ht₃
        · exfalso
          rcases le_or_gt t c.t₂ with ht₂ | ht₂
          · have := c.hs_anti₂.antitoneOn (left_mem_Icc.mpr c.ht₁₂.le) ⟨ht₁, ht₂⟩ ht₁
            rw [c.hs₁] at this; linarith [hs.1]
          · have := c.hs_mono₃.monotoneOn ⟨ht₂.le, ht₃⟩ (right_mem_Icc.mpr c.ht₂₃.le) ht₃
            rw [c.hs₃] at this; linarith [hs.1]
        · have hlt₄ : t < c.t₄ := lt_of_le_of_ne ht_mem.2 fun h ↦ by
            have h' : (γ c.t₄).1 = s := by change (γ t).1 = s at hs_eq; rw [h] at hs_eq; exact hs_eq
            change s₄ = s at h'; linarith [hs.2]
          exact Or.inr ⟨t, ⟨ht₃, hlt₄⟩, hs_eq, hx_eq⟩
    · have hs_eq : s₄ = s := congrArg Complex.re hweq
      linarith [hs.2]
  have h_star_not_mem : toComplex (γ t_star) ∉ C₁ := by
    intro hmem
    have htri := hC₁_trich s_star ⟨hs_star_gt, hs_star_lt⟩ (γ t_star).2
      (by simpa [toComplex, ht_star_eq] using hmem)
    rcases htri with ⟨u, hu, hu_s, hu_x⟩ | ⟨u, hu, hu_s, hu_x⟩
    · have : u = u_top :=
        (c.hs_anti₁.mono (Icc_subset_Icc hτ₁_mem.1 le_rfl)).injOn
          ⟨hu.1.le, hu.2.le⟩ ⟨hu_top_Ioo.1.le, hu_top_Ioo.2.le⟩ (hu_s.trans hu_top_eq.symm)
      subst this; linarith
    · have hu_eq : u = u_bot :=
        c.hs_mono₄.injOn ⟨hu.1.le, hu.2.le⟩ ⟨hu_bot_Ioo.1.le, hu_bot_Ioo.2.le⟩
          (hu_s.trans hu_bot_eq.symm)
      rw [hu_eq] at hu_x
      have h1 : (γ u_bot).2 < p.h s_star := by
        have h1' := (c.hR4 u_bot hu_bot_Ioo).1
        rw [← hu_bot_eq]; exact h1'
      have h2 : p.h s_star < (γ t_star).2 := by
        have h2' := (hR1_new t_star ht_star_Ioo).1
        rw [← ht_star_eq]; exact h2'
      linarith
  have h_star_mem_fh : toComplex (γ t_star) ∈ TauCeti.filledHull C₁ :=
    star_mem_filledHull_aux p hγ_sol hcont_γ c hlen_pos hτ₁_mem hτ₁_Ioo rfl
      (fun u hu ↦ by dsimp [Γ₁]; simp [hu])
      hΓ₁_closed hΓ₁_ac hΓ₁_inj hs_star_gt hs_star_lt ht_star_eq ht_star_Ioo
      hR1_new hu_top_eq hu_top_Ioo hx_star_lt_top hC₁_trich
  obtain ⟨n : ℕ, hn⟩ := exists_nat_gt ((t_star - t₀) / T)
  let t_end : ℝ := t₀ + (n : ℝ) * T
  have ht_end_gt : t_star < t_end := by
    have : t_star - t₀ < (n : ℝ) * T := (div_lt_iff₀ hT_pos).mp hn
    dsimp [t_end]; linarith
  have hγ_end : γ t_end = γ t₀ := by simpa [t_end] using hγ_per.nat_mul n t₀
  have h_end_not_fh : toComplex (γ t_end) ∉ TauCeti.filledHull C₁ := fun hmem ↦ by
    have hre := hfh_re_le _ hmem
    have : (toComplex (γ t_end)).re = (γ t₀).1 := by simp [toComplex, hγ_end]
    linarith [hs₄_lt]
  let S_hit : Set ℝ := {t ∈ Icc t_star t_end | toComplex (γ t) ∈ C₁}
  have hS_hit_closed : IsClosed S_hit :=
    (lipschitzWith_toComplex.continuous.comp hcont_γ).continuousOn.preimage_isClosed_of_isClosed
      isClosed_Icc hC₁_closed
  have hS_hit_ne : S_hit.Nonempty := by
    by_contra hempty
    rw [Set.not_nonempty_iff_eq_empty] at hempty
    have hdisj_seg : Disjoint ((fun t ↦ toComplex (γ t)) '' Icc t_star t_end) C₁ :=
      Set.disjoint_left.mpr fun z ⟨t, ht, hteq⟩ hzC ↦ by
        have hmem : t ∈ S_hit := ⟨ht, by dsimp only at hteq; rw [hteq]; exact hzC⟩
        rw [hempty] at hmem; exact hmem
    have hconn_im : IsPreconnected ((fun t ↦ toComplex (γ t)) '' Icc t_star t_end) :=
      isPreconnected_Icc.image _ ((lipschitzWith_toComplex.continuous.comp hcont_γ).continuousOn)
    have hsub := hconn_im.subset_filledHull hdisj_seg
      ⟨toComplex (γ t_star), ⟨t_star, ⟨le_rfl, ht_end_gt.le⟩, rfl⟩, h_star_mem_fh⟩
    exact h_end_not_fh (hsub ⟨t_end, ⟨ht_end_gt.le, le_rfl⟩, rfl⟩)
  have hS_hit_bdd : BddBelow S_hit := ⟨t_star, fun _ ht ↦ ht.1.1⟩
  let t_min : ℝ := sInf S_hit
  have ht_min_mem : t_min ∈ S_hit := hS_hit_closed.csInf_mem hS_hit_ne hS_hit_bdd
  have ht_star_lt_min : t_star < t_min := lt_of_le_of_ne ht_min_mem.1.1 fun h ↦
    h_star_not_mem (h ▸ ht_min_mem.2)
  have h_before_min_disj : ∀ r ∈ Ico t_star t_min, toComplex (γ r) ∉ C₁ := fun r hr hmem ↦
    (not_le_of_gt hr.2) (csInf_le hS_hit_bdd ⟨⟨hr.1, hr.2.le.trans ht_min_mem.1.2⟩, hmem⟩)
  have h_before_min_fh : ∀ r ∈ Ico t_star t_min, toComplex (γ r) ∈ TauCeti.filledHull C₁ := by
    have hdisj' : Disjoint ((fun r ↦ toComplex (γ r)) '' Ico t_star t_min) C₁ :=
      Set.disjoint_left.mpr fun z ⟨r, hr, hre⟩ hmem ↦
        h_before_min_disj r hr (by dsimp only at hre; rw [hre]; exact hmem)
    have hconn' : IsPreconnected ((fun r ↦ toComplex (γ r)) '' Ico t_star t_min) :=
      isPreconnected_Ico.image _ ((lipschitzWith_toComplex.continuous.comp hcont_γ).continuousOn)
    have hsub := hconn'.subset_filledHull hdisj'
      ⟨toComplex (γ t_star), ⟨t_star, ⟨le_rfl, ht_star_lt_min⟩, rfl⟩, h_star_mem_fh⟩
    intro r hr; exact hsub ⟨r, hr, rfl⟩
  have hs_le_Ico_min : ∀ r ∈ Ico c.t₄ t_min, (γ r).1 ≤ s₄ := fun r hr ↦ by
    rcases lt_or_ge r t_star with hr_star | hr_star
    · exact hs_le_Icc_new r ⟨hr.1, hr_star⟩
    · exact hfh_re_le _ (h_before_min_fh r ⟨hr_star, hr.2⟩)
  have h_t_min_not_arc : ∀ τ ∈ Icc τ₁ c.t₄, γ t_min ≠ γ τ :=
    h_no_meet_seg t_min (ht_star_Ioo.1.trans ht_star_lt_min) hs_le_Ico_min
  have ht_min_on_V : (γ t_min).1 = s₄ ∧ (γ c.t₄).2 < (γ t_min).2 ∧ (γ t_min).2 < (γ τ₁).2 := by
    obtain ⟨w, hw, hweq⟩ := ht_min_mem.2
    rw [uIcc_of_le (by norm_num)] at hw
    by_cases hw1 : w ≤ 1
    · have hweq' : toComplex (γ (τ₁ + w * len)) = toComplex (γ t_min) := by
        simpa only [Γ₁, hw1, ↓reduceIte] using hweq
      have ht_mem : τ₁ + w * len ∈ Icc τ₁ c.t₄ :=
        ⟨by nlinarith [hw.1, hlen_pos], by dsimp [len]; nlinarith [hw1, hlen_pos]⟩
      exact absurd (toComplex_inj hweq'.symm) (h_t_min_not_arc (τ₁ + w * len) ht_mem)
    · have hweq' : (⟨s₄, (2 - w) * (γ c.t₄).2 + (w - 1) * (γ τ₁).2⟩ : ℂ) =
          toComplex (γ t_min) := by
        simpa only [Γ₁, hw1, ↓reduceIte] using hweq
      have hw_gt : 1 < w := not_le.mp hw1
      have hs_eq : (γ t_min).1 = s₄ := by
        simpa [toComplex] using (congrArg Complex.re hweq').symm
      have hx_eq : (γ t_min).2 = (2 - w) * (γ c.t₄).2 + (w - 1) * (γ τ₁).2 := by
        simpa [toComplex] using (congrArg Complex.im hweq').symm
      have hlt_x : (γ c.t₄).2 < (γ τ₁).2 := by rw [c.hx₄]; exact hx_τ₁_gt
      have hw_lt : w < 2 := lt_of_le_of_ne hw.2 fun h ↦ by
        rw [h] at hx_eq
        have hEq : γ t_min = γ τ₁ := Prod.ext (hs_eq.trans hτ₁_eq.symm) (by linarith)
        exact h_t_min_not_arc τ₁ ⟨le_rfl, by linarith [hlen_pos]⟩ hEq
      exact ⟨hs_eq, by nlinarith, by nlinarith⟩
  have hs'_neg : deriv (fun r ↦ (γ r).1) t_min < 0 := by
    rw [(hγ_sol.hasDerivAt_s (mem_univ t_min)).deriv, ht_min_on_V.1]
    have hx_gt : p.h s₄ < (γ t_min).2 := by rw [← c.hx₄]; exact ht_min_on_V.2.1
    exact mul_neg_of_neg_of_pos (by linarith) (by linarith [c.hs₄_gt, p.hlam])
  have hs'_nonneg : 0 ≤ deriv (fun r ↦ (γ r).1) t_min := by
    have hds_min := hγ_sol.hasDerivAt_s (mem_univ t_min)
    have hslope : Tendsto (slope (fun r ↦ (γ r).1) t_min) (𝓝[<] t_min)
        (𝓝 (deriv (fun r ↦ (γ r).1) t_min)) := by
      rw [hds_min.deriv]
      exact (hasDerivAt_iff_tendsto_slope.mp hds_min).mono_left
        (nhdsWithin_mono t_min fun _ hr ↦ ne_of_lt hr)
    refine ge_of_tendsto hslope
      (mem_of_superset (Ioo_mem_nhdsLT (ht_star_Ioo.1.trans ht_star_lt_min))
      fun r hr ↦ ?_)
    change 0 ≤ slope (fun r ↦ (γ r).1) t_min r
    rw [slope_def_field]
    have hle : (γ r).1 ≤ s₄ := hs_le_Ico_min r ⟨hr.1.le, hr.2⟩
    exact div_nonneg_of_nonpos (by linarith [ht_min_on_V.1]) (by linarith [hr.2])
  linarith

/-- **Periodic-orbit cycle decomposition**: every non-constant periodic positive solution `γ`
of system `(*)` has a global `s`-maximizer `t₀ ∈ [0, T)` such that the cycle crossings
`c := p.cycleCrossings hγ hs₀_gt hs₀_lt hinit` satisfy `γ c.t₄ = γ t₀` (closed loop of period
`c.t₄ - t₀ > 0`), and `γ` attains its exact global extrema at `(t₀, c.t₁, c.t₂, c.t₃)`:
`s_max = (γ t₀).1`, `x_max = (γ c.t₁).2`, `s_min = (γ c.t₂).1`, `x_min = (γ c.t₃).2`. -/
theorem periodicOrbit_cycle_decomposition (p : Params) {γ : ℝ → ℝ × ℝ} {T : ℝ}
    (hper : p.IsPeriodicPositiveSol γ T) :
    ∃ t₀ ∈ Ico 0 T, ∃ c : p.CycleCrossings γ t₀ (γ t₀).1,
      γ c.t₄ = γ t₀ ∧
      (∀ t : ℝ, (γ t).1 ≤ (γ t₀).1) ∧
      (∀ t : ℝ, (γ c.t₂).1 ≤ (γ t).1) ∧
      (∀ t : ℝ, (γ t).2 ≤ (γ c.t₁).2) ∧
      (∀ t : ℝ, (γ c.t₃).2 ≤ (γ t).2) ∧
      (γ t₀).2 = p.h (γ t₀).1 ∧
      1 - p.a - p.lam < (γ t₀).1 ∧
      (γ t₀).1 < 1 := by
  have ⟨_, hγ_sol, _, _⟩ := hper
  obtain ⟨t₀, ht₀_mem, hs_max_all, hx₀_eq, hsmax_gt, hsmax_lt1⟩ :=
    p.smax_bounds_of_isPeriodicPositiveSol hper
  have hs₀_gt : p.lam < (γ t₀).1 := by linarith [p.hcond]
  let c := p.cycleCrossings (hγ_sol.mono (subset_univ _)) hs₀_gt hsmax_lt1
    (Prod.ext rfl hx₀_eq)
  have hs₄_eq : (γ c.t₄).1 = (γ t₀).1 :=
    p.s_return_eq_of_cycleCrossings hper hs_max_all hs₀_gt c
  have hγ_t₄_eq : γ c.t₄ = γ t₀ := Prod.ext hs₄_eq (by rw [c.hx₄, hs₄_eq, hx₀_eq])
  have hper' : Function.Periodic γ (c.t₄ - t₀) := by
    let P := c.t₄ - t₀
    have hP_pos : 0 < P := by linarith [c.ht₀₁, c.ht₁₂, c.ht₂₃, c.ht₃₄]
    have hmatch : (fun t ↦ γ (t + P)) t₀ = γ t₀ := by
      dsimp only; rw [show t₀ + P = c.t₄ by dsimp [P]; ring, hγ_t₄_eq]
    have heq := p.eqOn_of_solOn_ordConnected ordConnected_univ (mem_univ t₀)
      (fun t _ ↦ by
        have hd := (hγ_sol (t + P) (mem_univ _)).2.scomp t ((hasDerivAt_id' t).add_const P)
        simpa only [Function.comp_def, one_smul] using hd)
      (fun t _ ↦ (hγ_sol t (mem_univ t)).2) hmatch
    exact fun t ↦ heq (mem_univ t)
  have hP_pos : 0 < c.t₄ - t₀ := by linarith [c.ht₀₁, c.ht₁₂, c.ht₂₃, c.ht₃₄]
  have hs_min_Icc : ∀ t ∈ Icc t₀ c.t₄, (γ c.t₂).1 ≤ (γ t).1 := fun t ht ↦ by
    have hs_12 : StrictAntiOn (fun u ↦ (γ u).1) (Icc t₀ c.t₂) :=
      strictAntiOn_union c.hs_anti₁ c.hs_anti₂
    have hs_24 : StrictMonoOn (fun u ↦ (γ u).1) (Icc c.t₂ c.t₄) :=
      strictMonoOn_union c.hs_mono₃ c.hs_mono₄
    rcases le_total t c.t₂ with ht₂ | ht₂
    · exact hs_12.antitoneOn ⟨ht.1, ht₂⟩ (right_mem_Icc.mpr (c.ht₀₁.trans c.ht₁₂).le) ht₂
    · exact hs_24.monotoneOn (left_mem_Icc.mpr (c.ht₂₃.trans c.ht₃₄).le) ⟨ht₂, ht.2⟩ ht₂
  have hx_max_Icc : ∀ t ∈ Icc t₀ c.t₄, (γ t).2 ≤ (γ c.t₁).2 := fun t ht ↦ by
    have hx_24' : StrictAntiOn (fun u ↦ (γ u).2) (Icc c.t₁ c.t₃) :=
      strictAntiOn_union c.hx_anti₂ c.hx_anti₃
    rcases le_total t c.t₁ with ht₁ | ht₁
    · exact c.hx_mono₁.monotoneOn ⟨ht.1, ht₁⟩ (right_mem_Icc.mpr c.ht₀₁.le) ht₁
    · rcases le_total t c.t₃ with ht₃ | ht₃
      · exact hx_24'.antitoneOn (left_mem_Icc.mpr (c.ht₁₂.trans c.ht₂₃).le) ⟨ht₁, ht₃⟩ ht₁
      · have hle4 := c.hx_mono₄.monotoneOn ⟨ht₃, ht.2⟩ (right_mem_Icc.mpr c.ht₃₄.le) ht.2
        have h01 := c.hx_mono₁.monotoneOn (left_mem_Icc.mpr c.ht₀₁.le)
          (right_mem_Icc.mpr c.ht₀₁.le) c.ht₀₁.le
        rw [hγ_t₄_eq] at hle4
        exact hle4.trans h01
  have hx_min_Icc : ∀ t ∈ Icc t₀ c.t₄, (γ c.t₃).2 ≤ (γ t).2 := fun t ht ↦ by
    have hx_13 : StrictAntiOn (fun u ↦ (γ u).2) (Icc c.t₁ c.t₃) :=
      strictAntiOn_union c.hx_anti₂ c.hx_anti₃
    rcases le_total t c.t₁ with ht₁ | ht₁
    · have h01 := c.hx_mono₁.monotoneOn (left_mem_Icc.mpr c.ht₀₁.le) ⟨ht.1, ht₁⟩ ht.1
      have h34 := c.hx_mono₄.monotoneOn (left_mem_Icc.mpr c.ht₃₄.le)
        (right_mem_Icc.mpr c.ht₃₄.le) c.ht₃₄.le
      rw [hγ_t₄_eq] at h34
      exact h34.trans h01
    · rcases le_total t c.t₃ with ht₃ | ht₃
      · exact hx_13.antitoneOn ⟨ht₁, ht₃⟩ (right_mem_Icc.mpr (c.ht₁₂.trans c.ht₂₃).le) ht₃
      · exact c.hx_mono₄.monotoneOn (left_mem_Icc.mpr c.ht₃₄.le) ⟨ht₃, ht.2⟩ ht₃
  have hshift_Icc : ∀ t : ℝ, ∃ u ∈ Icc t₀ c.t₄, γ t = γ u := fun t ↦ by
    have hper_shift : Function.Periodic (fun r ↦ γ (r + t₀)) (c.t₄ - t₀) := fun r ↦ by
      dsimp only; rw [show r + (c.t₄ - t₀) + t₀ = (r + t₀) + (c.t₄ - t₀) by ring, hper']
    obtain ⟨v, hv, hv_eq⟩ := hper_shift.exists_mem_Ico₀ hP_pos (t - t₀)
    refine ⟨v + t₀, ⟨by linarith [hv.1], by linarith [hv.2]⟩, ?_⟩
    simpa [sub_add_cancel] using hv_eq
  refine ⟨t₀, ht₀_mem, c, hγ_t₄_eq, hs_max_all, ?_, ?_, ?_, hx₀_eq, hsmax_gt, hsmax_lt1⟩
  · intro t; obtain ⟨u, hu, hu_eq⟩ := hshift_Icc t; rw [hu_eq]; exact hs_min_Icc u hu
  · intro t; obtain ⟨u, hu, hu_eq⟩ := hshift_Icc t; rw [hu_eq]; exact hx_max_Icc u hu
  · intro t; obtain ⟨u, hu, hu_eq⟩ := hshift_Icc t; rw [hu_eq]; exact hx_min_Icc u hu

end Params

end Papers.arxiv_2311_16735
