module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mark Kelbert, Harold A. Moreno-Franco,
   Nikolai P. Pogorelov, "Optimal Risk Policies and Periodic Dividend Strategies for an Insurance
   Company" (arXiv: "An Optimal Periodic Dividend and Risk Control Problem for an Insurance
   Company"), arXiv:2312.17131v1, https://arxiv.org/abs/2312.17131. Copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2312_17131.ProblemSetup
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Piecewise Smooth-Fit Calculus and Free-Boundary Thresholds

This module provides piecewise `C^2` gluing, piecewise monotonicity, and `sInf` free-boundary
characterization lemmas used across the free-boundary HJB regimes of Kelbert, Moreno-Franco, and
Pogorelov (`arXiv:2312.17131v1`), under standard Lean axioms.

## Main declarations

* `hasDerivAt_piecewise_two_knots_Ioi`: piecewise `HasDerivAt` gluing across two interior knots
  `0 < a < b`.
* `continuousOn_Ioi_piecewise_two_knots`, `continuous_piecewise_two_knots`: continuity of
  three-piece functions across two knots.
* `contDiffOn_Ioi_of_hasDerivAt`, `deriv2_eq_on_Ioi`: `C^2` regularity on `(0, \infty)` from
  explicit first and second derivative witnesses.
* `antitoneOn_piecewise_deriv`: piecewise `AntitoneOn` criterion on `(0, \infty)`.
* `dividendBarrierThreshold_eq_of`, `maxRetentionThreshold_eq_of`: `sInf` crossing
  characterizations for free-boundary thresholds.
* `hasDerivAt_const_mul_rpow`, `continuousAt_inv_of_strictMonoOn`: real-power differentiation and
  left-inverse continuity helpers.
* `etaBar`, `etaBar_def`, `etaBar_pos`: normalized variance-to-drift ratio
  `\bar{\eta} = 2\sigma^2 / \mu^2`.

## Source correspondence

* Supports the piecewise `C^2` smooth-fit and monotonicity arguments in Subsections 3.1.2 and 3.2
  of `OPR_one_barrier_claims_12_12_23.tex`.

## Formalization notes

None.
-/

@[expose] public section

noncomputable section

open Filter Set Real
open scoped Topology ContDiff

namespace Papers.arxiv_2312_17131

private lemma hasDerivAt_piecewise_ite_Ioi {f₁ f₂ f₁' f₂' : ℝ → ℝ} {a₀ c d : ℝ} (hc : a₀ < c)
    (hf₁ : ∀ x ∈ Set.Ioo a₀ c, HasDerivAt f₁ (f₁' x) x)
    (hf₂ : ∀ x > c, HasDerivAt f₂ (f₂' x) x)
    (hc₁ : HasDerivAt f₁ d c) (hc₂ : HasDerivAt f₂ d c)
    (hval : f₁ c = f₂ c) (hf₂' : f₂' c = d)
    {x : ℝ} (hx : a₀ < x) :
    HasDerivAt (fun t ↦ if t < c then f₁ t else f₂ t)
      (if x < c then f₁' x else f₂' x) x := by
  rcases lt_trichotomy x c with hlt | rfl | hgt
  · rw [ite_eq_left hlt]
    refine (hf₁ x ⟨hx, hlt⟩).congr_of_eventuallyEq ?_
    filter_upwards [isOpen_Ioo.mem_nhds ⟨hx, hlt⟩] with t ht
    exact ite_eq_left ht.2
  · rw [ite_eq_right (lt_irrefl x), hf₂']
    have hL : HasDerivWithinAt (fun t ↦ if t < x then f₁ t else f₂ t) d (Set.Iic x) x := by
      refine hc₁.hasDerivWithinAt.congr (fun t ht ↦ ?_) (by rw [ite_eq_right (lt_irrefl x), hval])
      rcases eq_or_lt_of_le ht with rfl | htx
      · exact (ite_eq_right (lt_irrefl t)).trans hval.symm
      · exact ite_eq_left htx
    have hR : HasDerivWithinAt (fun t ↦ if t < x then f₁ t else f₂ t) d (Set.Ici x) x :=
      hc₂.hasDerivWithinAt.congr (fun t ht ↦ ite_eq_right (not_lt_of_ge ht))
        (ite_eq_right (lt_irrefl x))
    have hU := hL.union hR
    rw [Set.Iic_union_Ici] at hU
    exact hU.hasDerivAt Filter.univ_mem
  · rw [ite_eq_right (not_lt_of_gt hgt)]
    refine (hf₂ x hgt).congr_of_eventuallyEq ?_
    filter_upwards [isOpen_Ioi.mem_nhds hgt] with t ht
    exact ite_eq_right (not_lt_of_gt ht)

/-- Piecewise `HasDerivAt` glue on `(0, \infty)` across two interior knots `0 < a < b`. -/
theorem hasDerivAt_piecewise_two_knots_Ioi {f₁ f₂ f₃ f₁' f₂' f₃' : ℝ → ℝ} {a b : ℝ}
    (ha : 0 < a) (hab : a < b)
    (hf₁ : ∀ x ∈ Set.Ioc 0 a, HasDerivAt f₁ (f₁' x) x)
    (hf₂ : ∀ x ∈ Set.Icc a b, HasDerivAt f₂ (f₂' x) x)
    (hf₃ : ∀ x ≥ b, HasDerivAt f₃ (f₃' x) x)
    (hva : f₁ a = f₂ a) (hvb : f₂ b = f₃ b)
    (hda : f₁' a = f₂' a) (hdb : f₂' b = f₃' b) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun t ↦ if t < a then f₁ t else if t < b then f₂ t else f₃ t)
      (if x < a then f₁' x else if x < b then f₂' x else f₃' x) x := by
  let g : ℝ → ℝ := fun t ↦ if t < b then f₂ t else f₃ t
  let g' : ℝ → ℝ := fun t ↦ if t < b then f₂' t else f₃' t
  have hg_gt : ∀ t > a, HasDerivAt g (g' t) t := fun t ht ↦
    hasDerivAt_piecewise_ite_Ioi hab (fun y hy ↦ hf₂ y ⟨hy.1.le, hy.2.le⟩)
      (fun y hy ↦ hf₃ y hy.le) (hf₂ b ⟨hab.le, le_rfl⟩) (hdb ▸ hf₃ b le_rfl) hvb hdb.symm ht
  have hg_at_a : HasDerivAt g (g' a) a := by
    have hL : HasDerivWithinAt g (f₂' a) (Set.Iic a) a := by
      have hsub : Set.Iic a ∈ 𝓝[Set.Iic a] a := self_mem_nhdsWithin
      have hev : g =ᶠ[𝓝[Set.Iic a] a] f₂ := by
        filter_upwards [nhdsWithin_le_nhds (isOpen_Iio.mem_nhds hab)] with t ht
        exact ite_eq_left ht
      exact (hf₂ a ⟨le_rfl, hab.le⟩).hasDerivWithinAt.congr_of_eventuallyEq hev
        (ite_eq_left hab)
    have hR : HasDerivWithinAt g (f₂' a) (Set.Ici a) a := by
      have hev : g =ᶠ[𝓝[Set.Ici a] a] f₂ := by
        filter_upwards [nhdsWithin_le_nhds (isOpen_Ioi.mem_nhds ha),
          nhdsWithin_le_nhds (isOpen_Iio.mem_nhds hab)] with t _ ht
        exact ite_eq_left ht
      exact (hf₂ a ⟨le_rfl, hab.le⟩).hasDerivWithinAt.congr_of_eventuallyEq hev
        (ite_eq_left hab)
    have hU := hL.union hR
    rw [Set.Iic_union_Ici] at hU
    simpa [g', ite_eq_left hab] using hU.hasDerivAt Filter.univ_mem
  have hga_eq : g' a = f₁' a := by
    dsimp only [g']
    rw [ite_eq_left hab, hda]
  have hval_a : f₁ a = g a := by
    dsimp only [g]
    rw [ite_eq_left hab, hva]
  exact hasDerivAt_piecewise_ite_Ioi ha (fun y hy ↦ hf₁ y ⟨hy.1, hy.2.le⟩)
    hg_gt (hf₁ a ⟨ha, le_rfl⟩) (hga_eq ▸ hg_at_a) hval_a hga_eq hx

private lemma continuousWithinAt_piecewise_ite {f₁ f₂ : ℝ → ℝ} {c : ℝ}
    (hc₁ : ContinuousWithinAt f₁ (Set.Iic c) c)
    (hc₂ : ContinuousWithinAt f₂ (Set.Ici c) c)
    (hval : f₁ c = f₂ c) :
    ContinuousAt (fun t ↦ if t < c then f₁ t else f₂ t) c := by
  have hL : ContinuousWithinAt (fun t ↦ if t < c then f₁ t else f₂ t) (Set.Iic c) c := by
    refine hc₁.congr (fun t ht ↦ ?_) (by rw [ite_eq_right (lt_irrefl c), hval])
    rcases eq_or_lt_of_le ht with rfl | htc
    · exact (ite_eq_right (lt_irrefl t)).trans hval.symm
    · exact ite_eq_left htc
  have hR : ContinuousWithinAt (fun t ↦ if t < c then f₁ t else f₂ t) (Set.Ici c) c :=
    hc₂.congr (fun t ht ↦ ite_eq_right (not_lt_of_ge ht)) (ite_eq_right (lt_irrefl c))
  have hU := hL.union hR
  rw [Set.Iic_union_Ici, continuousWithinAt_univ] at hU
  exact hU

private lemma continuousOn_two_right {f₂ f₃ : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hc₂ : ContinuousOn f₂ (Set.Icc a b)) (hc₃ : ContinuousOn f₃ (Set.Ici b))
    (hvb : f₂ b = f₃ b) :
    ContinuousOn (fun t ↦ if t < b then f₂ t else f₃ t) (Set.Ici a) := by
  intro y hy
  rcases lt_trichotomy y b with hyb | rfl | hby
  · have hmem : Set.Icc a b ∈ 𝓝[Set.Ici a] y :=
      Filter.mem_of_superset
        (Filter.inter_mem self_mem_nhdsWithin (nhdsWithin_le_nhds (isOpen_Iio.mem_nhds hyb)))
        fun t ht ↦ ⟨ht.1, ht.2.le⟩
    have h2_at : ContinuousWithinAt f₂ (Set.Ici a) y :=
      (hc₂ y ⟨hy, hyb.le⟩).mono_of_mem_nhdsWithin hmem
    refine h2_at.congr_of_eventuallyEq ?_ (ite_eq_left hyb)
    filter_upwards [nhdsWithin_le_nhds (isOpen_Iio.mem_nhds hyb)] with t ht
    exact ite_eq_left ht
  · have hmem : Set.Icc a y ∈ 𝓝[Set.Iic y] y :=
      Filter.mem_of_superset
        (Filter.inter_mem self_mem_nhdsWithin (nhdsWithin_le_nhds (isOpen_Ioi.mem_nhds hab)))
        fun t ht ↦ ⟨ht.2.le, ht.1⟩
    have h2_ic : ContinuousWithinAt f₂ (Set.Iic y) y :=
      (hc₂ y ⟨hy, le_rfl⟩).mono_of_mem_nhdsWithin hmem
    have h3_ic : ContinuousWithinAt f₃ (Set.Ici y) y := hc₃ y le_rfl
    exact (continuousWithinAt_piecewise_ite h2_ic h3_ic hvb).continuousWithinAt
  · have h3_at : ContinuousAt f₃ y :=
      (hc₃ y hby.le).continuousAt (Ici_mem_nhds hby)
    have hga : ContinuousAt (fun t ↦ if t < b then f₂ t else f₃ t) y :=
      h3_at.congr (Filter.eventuallyEq_of_mem (isOpen_Ioi.mem_nhds hby) fun t ht ↦
        (ite_eq_right (not_lt_of_gt ht)).symm)
    exact hga.continuousWithinAt

/-- Continuity of a three-piece function on `(0, \infty)` matching at two knots `a < b`. -/
theorem continuousOn_Ioi_piecewise_two_knots {f₁ f₂ f₃ : ℝ → ℝ} {a b : ℝ}
    (_ha : 0 < a) (hab : a < b)
    (hc₁ : ContinuousOn f₁ (Set.Ioo 0 a)) (ha₁ : ContinuousWithinAt f₁ (Set.Iio a) a)
    (hc₂ : ContinuousOn f₂ (Set.Icc a b)) (hc₃ : ContinuousOn f₃ (Set.Ici b))
    (hva : f₁ a = f₂ a) (hvb : f₂ b = f₃ b) :
    ContinuousOn (fun t ↦ if t < a then f₁ t else if t < b then f₂ t else f₃ t) (Set.Ioi 0) := by
  let g : ℝ → ℝ := fun t ↦ if t < b then f₂ t else f₃ t
  have hg : ContinuousOn g (Set.Ici a) := continuousOn_two_right hab hc₂ hc₃ hvb
  intro x hx
  rcases lt_trichotomy x a with hxa | rfl | hax
  · have hca : ContinuousAt (fun t ↦ if t < a then f₁ t else g t) x :=
      (hc₁.continuousAt (isOpen_Ioo.mem_nhds ⟨hx, hxa⟩)).congr
        (Filter.eventuallyEq_of_mem (isOpen_Ioo.mem_nhds ⟨hx, hxa⟩) fun t ht ↦
          (ite_eq_left ht.2).symm)
    exact hca.continuousWithinAt
  · have h1_ic : ContinuousWithinAt f₁ (Set.Iic x) x := by
      rw [← insert_Iio, continuousWithinAt_insert]
      exact ha₁
    have h2_ic : ContinuousWithinAt g (Set.Ici x) x := hg x le_rfl
    have hval' : f₁ x = g x := by
      dsimp only [g]
      rw [ite_eq_left hab, hva]
    exact (continuousWithinAt_piecewise_ite h1_ic h2_ic hval').continuousWithinAt
  · have hga : ContinuousAt g x := (hg x hax.le).continuousAt (Ici_mem_nhds hax)
    have hca : ContinuousAt (fun t ↦ if t < a then f₁ t else g t) x :=
      hga.congr (Filter.eventuallyEq_of_mem (isOpen_Ioi.mem_nhds hax) fun t ht ↦
        (ite_eq_right (not_lt_of_gt ht)).symm)
    exact hca.continuousWithinAt

/-- Global continuity on `\mathbb{R}` of a three-piece function matching at two knots `a < b`. -/
theorem continuous_piecewise_two_knots {f₁ f₂ f₃ : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hc₁ : ContinuousOn f₁ (Set.Iic a)) (hc₂ : ContinuousOn f₂ (Set.Icc a b))
    (hc₃ : ContinuousOn f₃ (Set.Ici b)) (hva : f₁ a = f₂ a) (hvb : f₂ b = f₃ b) :
    Continuous (fun t ↦ if t < a then f₁ t else if t < b then f₂ t else f₃ t) := by
  let g : ℝ → ℝ := fun t ↦ if t < b then f₂ t else f₃ t
  have hg : ContinuousOn g (Set.Ici a) := continuousOn_two_right hab hc₂ hc₃ hvb
  rw [continuous_iff_continuousAt]
  intro x
  rcases lt_trichotomy x a with hxa | rfl | hax
  · have h1_at : ContinuousAt f₁ x := (hc₁ x hxa.le).continuousAt (Iic_mem_nhds hxa)
    exact h1_at.congr (Filter.eventuallyEq_of_mem (isOpen_Iio.mem_nhds hxa) fun t ht ↦
      (ite_eq_left ht).symm)
  · have h1_ic : ContinuousWithinAt f₁ (Set.Iic x) x := hc₁ x le_rfl
    have h2_ic : ContinuousWithinAt g (Set.Ici x) x := hg x le_rfl
    have hval' : f₁ x = g x := by
      dsimp only [g]
      rw [ite_eq_left hab, hva]
    exact continuousWithinAt_piecewise_ite h1_ic h2_ic hval'
  · have hga : ContinuousAt g x := (hg x hax.le).continuousAt (Ici_mem_nhds hax)
    exact hga.congr (Filter.eventuallyEq_of_mem (isOpen_Ioi.mem_nhds hax) fun t ht ↦
      (ite_eq_right (not_lt_of_gt ht)).symm)

/-- `C^2` regularity on `(0, \infty)` from explicit first and second derivative witnesses. -/
theorem contDiffOn_Ioi_of_hasDerivAt {v v' v'' : ℝ → ℝ}
    (hv' : ∀ x > 0, HasDerivAt v (v' x) x)
    (hv'' : ∀ x > 0, HasDerivAt v' (v'' x) x)
    (hv''_cont : ContinuousOn v'' (Set.Ioi 0)) :
    ContDiffOn ℝ 2 v (Set.Ioi 0) := by
  have hv_diff : DifferentiableOn ℝ v (Set.Ioi 0) :=
    fun x hx ↦ (hv' x hx).differentiableAt.differentiableWithinAt
  have hdv_eq : Set.EqOn (deriv v) v' (Set.Ioi 0) :=
    fun x hx ↦ (hv' x hx).deriv
  have hv'_diff : DifferentiableOn ℝ v' (Set.Ioi 0) :=
    fun x hx ↦ (hv'' x hx).differentiableAt.differentiableWithinAt
  have hdv_diff : DifferentiableOn ℝ (deriv v) (Set.Ioi 0) :=
    hv'_diff.congr hdv_eq
  have hdv'_cont : ContinuousOn (deriv (deriv v)) (Set.Ioi 0) := by
    refine hv''_cont.congr fun x hx ↦ ?_
    have hev : deriv v =ᶠ[𝓝 x] v' :=
      Filter.eventuallyEq_of_mem (isOpen_Ioi.mem_nhds hx) hdv_eq
    rw [hev.deriv_eq, (hv'' x hx).deriv]
  have h2 : (2 : ℕ∞ω) = (1 : ℕ∞ω) + 1 := rfl
  have h1 : (1 : ℕ∞ω) = (0 : ℕ∞ω) + 1 := rfl
  rw [h2, contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioi]
  refine ⟨hv_diff, by simp, ?_⟩
  rw [h1, contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioi]
  exact ⟨hdv_diff, by simp, contDiffOn_zero.mpr hdv'_cont⟩

/-- Evaluation of `deriv (deriv v)` on `(0, \infty)` from explicit derivative witnesses. -/
theorem deriv2_eq_on_Ioi {v v' v'' : ℝ → ℝ}
    (hv' : ∀ x > 0, HasDerivAt v (v' x) x)
    (hv'' : ∀ x > 0, HasDerivAt v' (v'' x) x)
    {x : ℝ} (hx : 0 < x) : deriv (deriv v) x = v'' x := by
  have hev : deriv v =ᶠ[𝓝 x] v' :=
    Filter.eventuallyEq_of_mem (isOpen_Ioi.mem_nhds hx) fun y hy ↦ (hv' y hy).deriv
  rw [hev.deriv_eq, (hv'' x hx).deriv]

private lemma antitoneOn_Ioi_of_three_pieces {f : ℝ → ℝ} {a b : ℝ}
    (ha : 0 < a) (hab : a < b)
    (h1 : AntitoneOn f (Set.Ioc 0 a))
    (h2 : AntitoneOn f (Set.Icc a b))
    (h3 : AntitoneOn f (Set.Ici b)) :
    AntitoneOn f (Set.Ioi 0) := by
  intro x hx y hy hxy
  have ha_mem : a ∈ Set.Icc a b := ⟨le_refl a, hab.le⟩
  have hb_mem2 : b ∈ Set.Icc a b := ⟨hab.le, le_refl b⟩
  have hb_mem3 : b ∈ Set.Ici b := le_refl b
  rcases le_or_gt x a with hxa | hax
  · rcases le_or_gt y a with hya | hay
    · exact h1 ⟨hx, hxa⟩ ⟨hy, hya⟩ hxy
    · rcases le_or_gt y b with hyb | hby
      · exact (h2 ha_mem ⟨hay.le, hyb⟩ hay.le).trans
          (h1 ⟨hx, hxa⟩ ⟨ha, le_refl a⟩ hxa)
      · exact ((h3 hb_mem3 hby.le hby.le).trans (h2 ha_mem hb_mem2 hab.le)).trans
          (h1 ⟨hx, hxa⟩ ⟨ha, le_refl a⟩ hxa)
  · rcases le_or_gt x b with hxb | hbx
    · rcases le_or_gt y b with hyb | hby
      · exact h2 ⟨hax.le, hxb⟩ ⟨(hax.trans_le hxy).le, hyb⟩ hxy
      · exact (h3 hb_mem3 hby.le hby.le).trans (h2 ⟨hax.le, hxb⟩ hb_mem2 hxb)
    · exact h3 hbx.le (hbx.le.trans hxy) hxy

/-- Piecewise `AntitoneOn` criterion on `(0, \infty)` from nonpositive derivatives on three open
subintervals. -/
theorem antitoneOn_piecewise_deriv {f : ℝ → ℝ} {a b : ℝ}
    (ha : 0 < a) (hab : a < b) (hcont : ContinuousOn f (Set.Ioi 0))
    (hd1 : ∀ x ∈ Set.Ioo 0 a, HasDerivAt f (deriv f x) x ∧ deriv f x ≤ 0)
    (hd2 : ∀ x ∈ Set.Ioo a b, HasDerivAt f (deriv f x) x ∧ deriv f x ≤ 0)
    (hd3 : ∀ x ∈ Set.Ioi b, HasDerivAt f (deriv f x) x ∧ deriv f x ≤ 0) :
    AntitoneOn f (Set.Ioi 0) := by
  have h1 : AntitoneOn f (Set.Ioc 0 a) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ioc 0 a)
      (hcont.mono Set.Ioc_subset_Ioi_self) (fun x hx ↦ ?_) fun x hx ↦ ?_
    · rw [interior_Ioc] at hx
      exact (hd1 x hx).1.differentiableAt.differentiableWithinAt
    · rw [interior_Ioc] at hx
      exact (hd1 x hx).2
  have h2 : AntitoneOn f (Set.Icc a b) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc a b)
      (hcont.mono fun x hx ↦ ha.trans_le hx.1) (fun x hx ↦ ?_) fun x hx ↦ ?_
    · rw [interior_Icc] at hx
      exact (hd2 x hx).1.differentiableAt.differentiableWithinAt
    · rw [interior_Icc] at hx
      exact (hd2 x hx).2
  have h3 : AntitoneOn f (Set.Ici b) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ici b)
      (hcont.mono fun x hx ↦ (ha.trans hab).trans_le hx) (fun x hx ↦ ?_) fun x hx ↦ ?_
    · rw [interior_Ici] at hx
      exact (hd3 x hx).1.differentiableAt.differentiableWithinAt
    · rw [interior_Ici] at hx
      exact (hd3 x hx).2
  exact antitoneOn_Ioi_of_three_pieces ha hab h1 h2 h3

/-- Characterization of `dividendBarrierThreshold` by a crossing level `b > 0`. -/
theorem dividendBarrierThreshold_eq_of {v : ℝ → ℝ} {b : ℝ} (hb : 0 < b)
    (hle : ∀ x ∈ Set.Ioo 0 b, 1 ≤ deriv v x) (heq : deriv v b = 1)
    (hlt : ∀ x > b, deriv v x < 1) :
    dividendBarrierThreshold v = b := by
  rw [dividendBarrierThreshold_def]
  have hset : {x : ℝ | 0 < x ∧ deriv v x < 1} = Set.Ioi b := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_Ioi]
    constructor
    · rintro ⟨hx0, hdx⟩
      by_contra hle_b
      push Not at hle_b
      rcases eq_or_lt_of_le hle_b with rfl | hlt_b
      · linarith
      · exact (hle x ⟨hx0, hlt_b⟩).not_gt hdx
    · intro hbx
      exact ⟨hb.trans hbx, hlt x hbx⟩
  rw [hset, csInf_Ioi]

/-- Characterization of `maxRetentionThreshold` by a crossing level `x_\gamma > 0`. -/
theorem maxRetentionThreshold_eq_of {σ μ : ℝ} {v : ℝ → ℝ} {xγ : ℝ} (hxγ : 0 < xγ)
    (hlt : ∀ x ∈ Set.Ioo 0 xγ, -μ * deriv v x / (σ ^ 2 * deriv (deriv v) x) < 1)
    (hge : ∀ x ≥ xγ, 1 ≤ -μ * deriv v x / (σ ^ 2 * deriv (deriv v) x)) :
    maxRetentionThreshold σ μ v = xγ := by
  rw [maxRetentionThreshold_def]
  have hset : {x : ℝ | 0 < x ∧ 1 ≤ -μ * deriv v x / (σ ^ 2 * deriv (deriv v) x)} =
      Set.Ici xγ := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_Ici]
    constructor
    · rintro ⟨hx0, hrx⟩
      by_contra hlt_x
      push Not at hlt_x
      exact (hlt x ⟨hx0, hlt_x⟩).not_ge hrx
    · intro hx
      exact ⟨hxγ.trans_le hx, hge x hx⟩
  rw [hset, csInf_Ici]

/-- Derivative of `t ↦ c * t ^ p` on `(0, \infty)`. -/
theorem hasDerivAt_const_mul_rpow {c p x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun t : ℝ ↦ c * t ^ p) (c * p * x ^ (p - 1)) x := by
  convert ((Real.hasDerivAt_rpow_const (Or.inl hx.ne')).const_mul c) using 1
  ring

/-- Continuity of a left-inverse of a strictly increasing function on `[0, \infty)`. -/
theorem continuousAt_inv_of_strictMonoOn {f g : ℝ → ℝ} {a : ℝ}
    (hf_mono : StrictMonoOn f (Set.Ici 0))
    (hga_pos : 0 < g a)
    (hfg : ∀ᶠ y in 𝓝 a, f (g y) = y ∧ 0 ≤ g y) :
    ContinuousAt g a := by
  refine Metric.continuousAt_iff.2 fun ε hε ↦ ?_
  set y₀ := g a
  set y₁ := max (y₀ / 2) (y₀ - ε / 2)
  set y₂ := y₀ + ε / 2
  have hy₁_pos : 0 < y₁ := lt_max_of_lt_left (half_pos hga_pos)
  have hy₁_lt : y₁ < y₀ := max_lt (half_lt_self hga_pos) (sub_lt_self y₀ (half_pos hε))
  have hy₀_lt : y₀ < y₂ := lt_add_of_pos_right y₀ (half_pos hε)
  have ha_eq : f y₀ = a := (Filter.Eventually.self_of_nhds hfg).1
  have hfy₁ : f y₁ < a := ha_eq ▸ hf_mono hy₁_pos.le hga_pos.le hy₁_lt
  have hfy₂ : a < f y₂ := ha_eq ▸ hf_mono hga_pos.le (hy₀_lt.le.trans' hga_pos.le) hy₀_lt
  obtain ⟨δ, hδ, hδ_sub⟩ := Metric.mem_nhds_iff.1 (Filter.inter_mem hfg (Ioo_mem_nhds hfy₁ hfy₂))
  refine ⟨δ, hδ, fun {y} hy ↦ ?_⟩
  obtain ⟨⟨hfgy, hgy_nonneg⟩, hy1, hy2⟩ := hδ_sub hy
  have hlt1 : y₁ < g y := by
    by_contra hle
    rcases eq_or_lt_of_le (not_lt.mp hle) with heq | hlt
    · rw [← heq] at hy1
      exact hy1.ne hfgy
    · exact (hf_mono hgy_nonneg hy₁_pos.le hlt).not_gt (hfgy.symm ▸ hy1)
  have hlt2 : g y < y₂ := by
    by_contra hle
    rcases eq_or_lt_of_le (not_lt.mp hle) with heq | hlt
    · rw [heq] at hy2
      exact hy2.ne hfgy.symm
    · exact (hf_mono (hy₀_lt.le.trans' hga_pos.le) hgy_nonneg hlt).not_gt (hfgy.symm ▸ hy2)
  rw [Real.dist_eq, abs_lt]
  have hy₁_ge : y₀ - ε / 2 ≤ y₁ := le_max_right _ _
  have hy₂_eq : y₂ = y₀ + ε / 2 := rfl
  constructor <;> linarith

/-- Normalized variance-to-drift ratio `\bar{\eta} = 2\sigma^2 / \mu^2` (`\eqref{c4}`). -/
def etaBar (σ μ : ℝ) : ℝ := 2 * σ ^ 2 / μ ^ 2

/-- Definitional unfolding lemma for `etaBar`. -/
theorem etaBar_def (σ μ : ℝ) : etaBar σ μ = 2 * σ ^ 2 / μ ^ 2 := rfl

/-- Positivity of `\bar{\eta}` for positive `\sigma, \mu`. -/
theorem etaBar_pos {σ μ : ℝ} (hσ : 0 < σ) (hμ : 0 < μ) : 0 < etaBar σ μ := by
  rw [etaBar_def]
  positivity

end Papers.arxiv_2312_17131

