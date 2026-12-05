/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: William D. Banks, "The Generalized Riemann
   Hypothesis from zeros of the zeta function", arXiv:2303.09510v3,
   https://arxiv.org/abs/2303.09510, DOI: https://doi.org/10.1007/s40993-023-00502-5. Original
   paper copyright (c) 2024 William D. Banks, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.LFunctions.FunctionalFactor
public import PaperLib.NumberTheory.ExplicitPrimeAbundancy.ZetaLogDeriv

import PaperLib.NumberTheory.LFunctions.GonekIntegral
import Mathlib.Analysis.Complex.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.NumberTheory.LSeries.Dirichlet
import TauCeti.Analysis.Contour.Curve.Rectangle
import TauCeti.Analysis.Contour.Residue.Cycle
import TauCeti.Analysis.Contour.Residue.LogDeriv
import TauCeti.Analysis.Contour.Winding.Number.Rectangle
import TauCeti.NumberTheory.LSeries.RiemannZeta.LogDerivNearOne

/-!
# Right-Line Gonek Evaluation and Rectangular Contour Identity for Twisted Sums

This module provides the contour-integration setup and right-vertical-line Gonek integral
evaluation supporting the twisted von Mangoldt duality theorem in Section 3 of William Banks,
*The Generalized Riemann Hypothesis from zeros of the zeta function* (`arXiv:2303.09510v3`).

## Main declarations

* `Papers.arxiv_2303_09510.twistIntegrand`,
  `Papers.arxiv_2303_09510.twistIntegrand_def`:
  the meromorphic integrand `(ζ'/ζ)(s) * ξ^(-s) * X(1 - s)`.
* `Papers.arxiv_2303_09510.exists_good_bottom_height`:
  existence of a zero-free bottom contour ordinate `t₀ ∈ [1 / 2, 1]`.
* `Papers.arxiv_2303_09510.analyticAt_twistIntegrand`:
  analyticity of `twistIntegrand ξ` in the upper half-plane away from zeta zeros.
* `Papers.arxiv_2303_09510.rect_contour_twist_identity`:
  rectangular contour residue identity on `[-1, c] × [t₀, T']` equating the critical-strip
  zero sum (`t₀ < Im ρ < T'`) to the four contour edge integrals.
* `Papers.arxiv_2303_09510.norm_right_edge_sub_prime_le`:
  evaluation and quantitative `O_ξ(T^(1/2) * (log T)^2)` error bound for the right vertical
  integral plus the twisted von Mangoldt prime sum.

## Source correspondence

* `RHvsGRH_II-v3.tex`, Section 3
  (`\label{sec:vonMangoldt-twist}`, proof of `\label{thm:vonMangoldt-twist}`).

## Formalization Notes

None in this supporting module (see `Papers.arxiv_2303_09510.TwistedVonMangoldt` for Erratum 3).
-/

public section

namespace Papers.arxiv_2303_09510

open Complex Real Filter Set Finset MeasureTheory Metric
open scoped Topology ArithmeticFunction LSeries.notation

/-! ### Section 1: Zero strip geometry, bottom contour avoidance, and integrand residues -/

private lemma re_mem_Ioo_of_riemannZeta_eq_zero_of_im_ne_zero {ρ : ℂ}
    (hζ : riemannZeta ρ = 0) (him : ρ.im ≠ 0) : 0 < ρ.re ∧ ρ.re < 1 := by
  have hρ1 : ρ ≠ 1 := fun h ↦ riemannZeta_ne_zero_of_one_le_re (by rw [h, one_re]) hζ
  have hζ₁ : riemannZeta₁ ρ = 0 := (RiemannZeta.riemannZeta₁_eq_zero_iff hρ1).mpr hζ
  rcases RiemannZeta.re_le_neg_two_or_mem_Ioo_of_riemannZeta₁_eq_zero hζ₁ with hle | hstrip
  · exfalso
    set w : ℂ := 1 - ρ
    have hw_re : 3 ≤ w.re := by simp only [w, sub_re, one_re]; linarith
    have hw_im : w.im ≠ 0 := by
      simp only [w, sub_im, one_im, zero_sub, neg_ne_zero]; exact him
    have hw_not_neg : ∀ n : ℕ, w ≠ -(n : ℂ) := fun n h ↦ by
      have hre := congrArg Complex.re h
      simp only [neg_re, natCast_re] at hre
      linarith [Nat.cast_nonneg (α := ℝ) n]
    have hw_ne1 : w ≠ 1 := fun h ↦ by
      have hre := congrArg Complex.re h
      simp only [one_re] at hre
      linarith
    have hfe := riemannZeta_one_sub hw_not_neg hw_ne1
    have h1w : 1 - w = ρ := by simp [w]
    rw [h1w] at hfe
    rw [hfe] at hζ
    have hζw : riemannZeta w ≠ 0 := riemannZeta_ne_zero_of_one_le_re (by linarith)
    have hΓw : Complex.Gamma w ≠ 0 := Complex.Gamma_ne_zero_of_re_pos (by linarith)
    have hpow : (2 * (Real.pi : ℂ)) ^ (-w) ≠ 0 := by
      rw [Complex.cpow_def_of_ne_zero
        (mul_ne_zero two_ne_zero (ofReal_ne_zero.mpr Real.pi_ne_zero))]
      exact Complex.exp_ne_zero _
    have hcos : Complex.cos ((Real.pi : ℂ) * w / 2) ≠ 0 := by
      intro h0
      rw [Complex.cos_eq_zero_iff] at h0
      rcases h0 with ⟨k, hk⟩
      have him0 := congrArg Complex.im hk
      exact hw_im (by simpa [Complex.div_ofNat_im] using him0)
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero hpow) hΓw) hcos) hζw hζ
  · exact hstrip

/-- Existence of a fixed bottom ordinate `t₀ ∈ [1 / 2, 1]` avoiding all ordinates `|Im ρ|` of
zeros of `riemannZeta`. -/
theorem exists_good_bottom_height :
    ∃ t₀ : ℝ, t₀ ∈ Set.Icc (1 / 2 : ℝ) 1 ∧
      ∀ ρ : ℂ, riemannZeta ρ = 0 → |ρ.im| ≠ t₀ := by
  set F : Finset ℝ := (RiemannZeta.zetaZerosInBox 0 2).image fun ρ ↦ |ρ.im|
  obtain ⟨t₀, ht₀_mem, ht₀_not⟩ :=
    (Set.Icc_infinite (by norm_num : (1 / 2 : ℝ) < 1)).exists_notMem_finset F
  refine ⟨t₀, ht₀_mem, fun ρ hζ hEq ↦ ht₀_not (Finset.mem_image.mpr ⟨ρ, ?_, hEq⟩)⟩
  have him0 : ρ.im ≠ 0 := fun h0 ↦ by
    rw [h0, abs_zero] at hEq
    linarith [ht₀_mem.1]
  obtain ⟨hgt0, hlt1⟩ := re_mem_Ioo_of_riemannZeta_eq_zero_of_im_ne_zero hζ him0
  exact RiemannZeta.mem_zetaZerosInBox.mpr ⟨hζ, hgt0.le, hlt1.le, by linarith [ht₀_mem.2]⟩

/-- The meromorphic contour integrand `(ζ'/ζ)(s) * ξ^(-s) * X(1 - s)` used in the twisted
von Mangoldt duality proof. -/
@[expose] noncomputable def twistIntegrand (ξ : ℝ) (s : ℂ) : ℂ :=
  logDeriv riemannZeta s * (ξ : ℂ) ^ (-s) * RiemannZeta.functionalFactor (1 - s)

/-- Definitional expansion of `Papers.arxiv_2303_09510.twistIntegrand`. -/
theorem twistIntegrand_def (ξ : ℝ) (s : ℂ) :
    twistIntegrand ξ s =
      logDeriv riemannZeta s * (ξ : ℂ) ^ (-s) * RiemannZeta.functionalFactor (1 - s) :=
  rfl

private lemma meromorphicAt_riemannZeta (s : ℂ) : MeromorphicAt riemannZeta s := by
  have hgerm : riemannZeta =ᶠ[𝓝[≠] s] fun z ↦ (z - 1)⁻¹ * riemannZeta₁ z := by
    by_cases hs : s = 1
    · subst hs; filter_upwards [self_mem_nhdsWithin] with z hz; exact riemannZeta_eq_inv_sub_mul hz
    · filter_upwards [nhdsWithin_le_nhds (eventually_ne_nhds hs)] with z hz
      exact riemannZeta_eq_inv_sub_mul hz
  exact (((analyticAt_id.sub analyticAt_const).meromorphicAt.inv).mul
    (RiemannZeta.analyticAt_riemannZeta₁ s).meromorphicAt).congr hgerm.symm

private lemma meromorphicAt_twistIntegrand {ξ : ℝ} (hξ : 0 < ξ) (s : ℂ) :
    MeromorphicAt (twistIntegrand ξ) s := by
  have hlog : MeromorphicAt (logDeriv riemannZeta) s := by
    have hm := meromorphicAt_riemannZeta s
    have hfn : logDeriv riemannZeta = fun z ↦ deriv riemannZeta z / riemannZeta z := by
      ext z; exact logDeriv_apply riemannZeta z
    rw [hfn]
    exact hm.deriv.div hm
  have hpow : AnalyticAt ℂ (fun z : ℂ ↦ (ξ : ℂ) ^ (-z)) s :=
    (Differentiable.const_cpow differentiable_id.neg
      (Or.inl (ofReal_ne_zero.mpr hξ.ne'))).analyticAt s
  have hff : MeromorphicAt (fun z : ℂ ↦ RiemannZeta.functionalFactor (1 - z)) s :=
    (RiemannZeta.meromorphic_functionalFactor (1 - s)).comp_analyticAt (by fun_prop)
  have hfn : twistIntegrand ξ = fun z : ℂ ↦
      logDeriv riemannZeta z * (ξ : ℂ) ^ (-z) * RiemannZeta.functionalFactor (1 - z) :=
    funext (twistIntegrand_def ξ)
  rw [hfn]
  exact (hlog.mul hpow.meromorphicAt).mul hff

private lemma analyticAt_functionalFactor_one_sub_of_im_pos {s : ℂ} (him : 0 < s.im) :
    AnalyticAt ℂ (fun z : ℂ ↦ RiemannZeta.functionalFactor (1 - z)) s := by
  have hff : AnalyticAt ℂ RiemannZeta.functionalFactor (1 - s) := by
    refine RiemannZeta.analyticAt_functionalFactor_iff.mpr fun n hn ↦ ?_
    have him_eq := congrArg Complex.im hn
    simp only [sub_im, one_im, zero_sub, add_im, mul_im, re_ofNat, natCast_im, mul_zero,
      im_ofNat, natCast_re, zero_add] at him_eq
    linarith
  exact hff.comp_of_eq (analyticAt_const.sub analyticAt_id) rfl

/-- Analyticity of `Papers.arxiv_2303_09510.twistIntegrand ξ` at any point `s` with `0 < s.im`,
`s ≠ 1`, and `riemannZeta s ≠ 0`. -/
theorem analyticAt_twistIntegrand {ξ : ℝ} (hξ : 0 < ξ) {s : ℂ}
    (hs1 : s ≠ 1) (hζs : riemannZeta s ≠ 0) (him : 0 < s.im) :
    AnalyticAt ℂ (twistIntegrand ξ) s := by
  have hlog := AnalyticAt.logDeriv (analyticOn_riemannZeta s hs1) hζs
  have hpow : AnalyticAt ℂ (fun z : ℂ ↦ (ξ : ℂ) ^ (-z)) s :=
    (Differentiable.const_cpow differentiable_id.neg
      (Or.inl (ofReal_ne_zero.mpr hξ.ne'))).analyticAt s
  have hff := analyticAt_functionalFactor_one_sub_of_im_pos him
  have hfn : twistIntegrand ξ = fun z : ℂ ↦
      logDeriv riemannZeta z * (ξ : ℂ) ^ (-z) * RiemannZeta.functionalFactor (1 - z) :=
    funext (twistIntegrand_def ξ)
  rw [hfn]
  exact (hlog.mul hpow).mul hff

private lemma residue_twistIntegrand {ξ : ℝ} (hξ : 0 < ξ) {ρ : ℂ} (him : 0 < ρ.im)
    (hρ1 : ρ ≠ 1) :
    TauCeti.Contour.residue (twistIntegrand ξ) ρ =
      (RiemannZeta.zetaZeroOrder ρ : ℂ) * (ξ : ℂ) ^ (-ρ) *
        RiemannZeta.functionalFactor (1 - ρ) := by
  refine TauCeti.Contour.residue_eq_of_tendsto_sub_mul (meromorphicAt_twistIntegrand hξ ρ) ?_
  have hord : meromorphicOrderAt riemannZeta ρ =
      ((RiemannZeta.zetaZeroOrder ρ : ℤ) : WithTop ℤ) := by
    have hgerm : riemannZeta =ᶠ[𝓝[≠] ρ] (fun z : ℂ ↦ (z - 1)⁻¹) * riemannZeta₁ := by
      filter_upwards [nhdsWithin_le_nhds (eventually_ne_nhds hρ1)] with z hz
      exact riemannZeta_eq_inv_sub_mul hz
    have hinv_an : AnalyticAt ℂ (fun z : ℂ ↦ (z - 1)⁻¹) ρ :=
      (analyticAt_id.sub analyticAt_const).inv (sub_ne_zero.mpr hρ1)
    rw [meromorphicOrderAt_congr hgerm,
      meromorphicOrderAt_mul hinv_an.meromorphicAt
        (RiemannZeta.analyticAt_riemannZeta₁ ρ).meromorphicAt]
    have hinv0 : meromorphicOrderAt (fun z : ℂ ↦ (z - 1)⁻¹) ρ = 0 := by
      rw [hinv_an.meromorphicOrderAt_eq,
        hinv_an.analyticOrderAt_eq_zero.mpr (inv_ne_zero (sub_ne_zero.mpr hρ1))]
      rfl
    rw [hinv0, zero_add, RiemannZeta.meromorphicOrderAt_riemannZeta₁_eq]
  obtain ⟨g, hg_an, hg_ne, hgerm⟩ :=
    TauCeti.Contour.logDeriv_eventuallyEq_principalPart (meromorphicAt_riemannZeta ρ) hord
  have hlogg_an : AnalyticAt ℂ (logDeriv g) ρ :=
    AnalyticAt.logDeriv hg_an hg_ne
  have hh_an : AnalyticAt ℂ
      (fun z : ℂ ↦ (ξ : ℂ) ^ (-z) * RiemannZeta.functionalFactor (1 - z)) ρ :=
    ((Differentiable.const_cpow differentiable_id.neg
      (Or.inl (ofReal_ne_zero.mpr hξ.ne'))).analyticAt ρ).mul
      (analyticAt_functionalFactor_one_sub_of_im_pos him)
  have hf_cont : ContinuousAt (fun z : ℂ ↦
      ((RiemannZeta.zetaZeroOrder ρ : ℂ) + (z - ρ) * logDeriv g z) *
        ((ξ : ℂ) ^ (-z) * RiemannZeta.functionalFactor (1 - z))) ρ :=
    (continuousAt_const.add
      ((continuousAt_id.sub continuousAt_const).mul hlogg_an.continuousAt)).mul
      hh_an.continuousAt
  have hlim : Tendsto (fun z : ℂ ↦
      ((RiemannZeta.zetaZeroOrder ρ : ℂ) + (z - ρ) * logDeriv g z) *
        ((ξ : ℂ) ^ (-z) * RiemannZeta.functionalFactor (1 - z)))
      (𝓝[≠] ρ)
      (𝓝 ((RiemannZeta.zetaZeroOrder ρ : ℂ) * (ξ : ℂ) ^ (-ρ) *
        RiemannZeta.functionalFactor (1 - ρ))) := by
    have h := hf_cont.tendsto.mono_left (nhdsWithin_le_nhds (s := ({ρ} : Set ℂ)ᶜ))
    have hval : ((RiemannZeta.zetaZeroOrder ρ : ℂ) + (ρ - ρ) * logDeriv g ρ) *
        ((ξ : ℂ) ^ (-ρ) * RiemannZeta.functionalFactor (1 - ρ)) =
        (RiemannZeta.zetaZeroOrder ρ : ℂ) * (ξ : ℂ) ^ (-ρ) *
          RiemannZeta.functionalFactor (1 - ρ) := by ring
    rwa [hval] at h
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin, hgerm] with z (hzρ : z ≠ ρ) hgz
  have hsubρ : z - ρ ≠ 0 := sub_ne_zero.mpr hzρ
  have hgz' : logDeriv riemannZeta z =
      (RiemannZeta.zetaZeroOrder ρ : ℂ) * (z - ρ)⁻¹ + logDeriv g z := by
    simpa only [Int.cast_natCast] using hgz
  rw [twistIntegrand_def, hgz']
  field_simp [hsubρ]

/-- Rectangular contour residue identity for `Papers.arxiv_2303_09510.twistIntegrand ξ` on the
box `[-1, c] × [t₀, T']` (`0 < t₀ < T'`, `1 < c`), avoiding zero ordinates on the horizontal
edges. -/
theorem rect_contour_twist_identity {ξ t₀ c T' : ℝ} (hξ : 0 < ξ)
    (ht₀_pos : 0 < t₀) (ht₀_lt : t₀ < T') (hc_gt1 : 1 < c)
    (hno_t₀ : ∀ ρ : ℂ, riemannZeta ρ = 0 → |ρ.im| ≠ t₀)
    (hno_T' : ∀ ρ : ℂ, riemannZeta ρ = 0 → |ρ.im| ≠ T') :
    ∑ ρ ∈ (RiemannZeta.zetaZerosInBox 0 T').filter (t₀ < ·.im),
        (RiemannZeta.zetaZeroOrder ρ : ℂ) * (ξ : ℂ) ^ (-ρ) *
          RiemannZeta.functionalFactor (1 - ρ) =
      ((2 * Real.pi : ℝ) : ℂ)⁻¹ *
          (∫ t in t₀..T', twistIntegrand ξ ((c : ℂ) + (t : ℂ) * I)) +
        (2 * (Real.pi : ℂ) * I)⁻¹ *
          ((∫ σ in (-1 : ℝ)..c, twistIntegrand ξ ((σ : ℂ) + (t₀ : ℂ) * I)) -
           (∫ σ in (-1 : ℝ)..c, twistIntegrand ξ ((σ : ℂ) + (T' : ℂ) * I)) -
           I * ∫ t in t₀..T', twistIntegrand ξ (-1 + (t : ℂ) * I)) := by
  classical
  set z_bl : ℂ := (-1 : ℂ) + (t₀ : ℂ) * I
  set w_tr : ℂ := (c : ℂ) + (T' : ℂ) * I
  have hz_re : z_bl.re = -1 := by simp [z_bl]
  have hz_im : z_bl.im = t₀ := by simp [z_bl]
  have hw_re : w_tr.re = c := by simp [w_tr]
  have hw_im : w_tr.im = T' := by simp [w_tr]
  set U : Set ℂ := Set.Ioo (-3 / 2 : ℝ) (c + 1) ×ℂ Set.Ioo (t₀ / 2) (T' + 1)
  have hRect_sub : Complex.Rectangle z_bl w_tr ⊆ U := fun s hs ↦ by
    rw [Complex.Rectangle, Complex.mem_reProdIm,
      Set.uIcc_of_le (by rw [hz_re, hw_re]; linarith),
      Set.uIcc_of_le (by rw [hz_im, hw_im]; linarith)] at hs
    exact ⟨⟨by linarith [hs.1.1, hz_re], by linarith [hs.1.2, hw_re]⟩,
      ⟨by linarith [hs.2.1, hz_im], by linarith [hs.2.2, hw_im]⟩⟩
  set S_all : Finset ℂ := (RiemannZeta.zetaZerosInBox 0 (T' + 1)).filter (0 < ·.im)
  have hF_diff : DifferentiableOn ℂ (twistIntegrand ξ) (U \ (S_all : Set ℂ)) := by
    intro s ⟨hsU, hsS⟩
    rw [Complex.mem_reProdIm, Set.mem_Ioo, Set.mem_Ioo] at hsU
    have hs_im_pos : 0 < s.im := by linarith [hsU.2.1]
    have hs1 : s ≠ 1 := fun h ↦ by rw [h, one_im] at hs_im_pos; linarith
    have hζs : riemannZeta s ≠ 0 := by
      intro h0; apply hsS
      rw [Finset.mem_coe, Finset.mem_filter, RiemannZeta.mem_zetaZerosInBox]
      obtain ⟨hgt0, hlt1⟩ := re_mem_Ioo_of_riemannZeta_eq_zero_of_im_ne_zero h0 hs_im_pos.ne'
      exact ⟨⟨h0, hgt0.le, hlt1.le, by rw [abs_of_pos hs_im_pos]; linarith [hsU.2.2]⟩, hs_im_pos⟩
    exact (analyticAt_twistIntegrand hξ hs1 hζs hs_im_pos).differentiableAt.differentiableWithinAt
  have hfront_off : ∀ s ∈ frontier (Complex.Rectangle z_bl w_tr), s ∉ (S_all : Set ℂ) := by
    intro s hs hmem
    rw [Complex.frontier_rectangle z_bl w_tr, hz_re, hw_re, hz_im, hw_im,
      Set.uIcc_of_le (by linarith), Set.uIcc_of_le (by linarith)] at hs
    rw [Finset.mem_coe, Finset.mem_filter, RiemannZeta.mem_zetaZerosInBox] at hmem
    obtain ⟨⟨hζ, _, _, _⟩, him_pos⟩ := hmem
    obtain ⟨hgt0, hlt1⟩ := re_mem_Ioo_of_riemannZeta_eq_zero_of_im_ne_zero hζ him_pos.ne'
    simp only [Set.mem_union, Complex.mem_reProdIm, Set.mem_insert_iff, Set.mem_singleton_iff,
      Set.mem_Icc] at hs
    rcases hs with ⟨_, him | him⟩ | ⟨hre | hre, _⟩
    · exact hno_t₀ s hζ (by rw [him, abs_of_pos ht₀_pos])
    · exact hno_T' s hζ (by rw [him, abs_of_pos (by linarith)])
    · linarith
    · linarith
  have hres := TauCeti.Contour.classicalResidueTheorem_nullHomologous
    (isOpen_Ioo.reProdIm isOpen_Ioo) hF_diff
    (fun s _ _ ↦ meromorphicAt_twistIntegrand hξ s)
    (Complex.isPiecewiseC1On_rectBoundary z_bl w_tr)
    (fun t _ ↦ hRect_sub (Complex.rectBoundary_mem_rectangle t)) (by simp)
    (fun t _ ↦ hfront_off _ (Complex.rectBoundary_mem_frontier t))
    (TauCeti.Contour.isNullHomologous_rectBoundary hRect_sub)
  set Z_cont : ℂ := ∑ ρ ∈ (RiemannZeta.zetaZerosInBox 0 T').filter (t₀ < ·.im),
      (RiemannZeta.zetaZeroOrder ρ : ℂ) * (ξ : ℂ) ^ (-ρ) *
        RiemannZeta.functionalFactor (1 - ρ)
  have hsub_box : (RiemannZeta.zetaZerosInBox 0 T').filter (t₀ < ·.im) ⊆ S_all := by
    intro ρ hρ
    rw [Finset.mem_filter, RiemannZeta.mem_zetaZerosInBox] at hρ ⊢
    exact ⟨⟨hρ.1.1, hρ.1.2.1, hρ.1.2.2.1, by linarith [hρ.1.2.2.2]⟩, by linarith [hρ.2]⟩
  have hsum_res : ∑ ρ ∈ S_all,
      TauCeti.Contour.windingNumber (Complex.rectBoundary z_bl w_tr) 0 4 ρ *
        TauCeti.Contour.residue (twistIntegrand ξ) ρ = Z_cont := by
    rw [← Finset.sum_subset hsub_box]
    · refine Finset.sum_congr rfl fun ρ hρ ↦ ?_
      rw [Finset.mem_filter, RiemannZeta.mem_zetaZerosInBox] at hρ
      obtain ⟨⟨hζ, _, _, him_le⟩, him_gt⟩ := hρ
      obtain ⟨_, hlt1⟩ := re_mem_Ioo_of_riemannZeta_eq_zero_of_im_ne_zero hζ (by linarith)
      have him_lt : ρ.im < T' := by
        have h1 : |ρ.im| = ρ.im := abs_of_pos (by linarith)
        rw [h1] at him_le
        exact lt_of_le_of_ne him_le (fun heq ↦ hno_T' ρ hζ (by rw [h1, heq]))
      have hwρ : TauCeti.Contour.windingNumber (Complex.rectBoundary z_bl w_tr) 0 4 ρ = 1 :=
        TauCeti.Contour.windingNumber_rectBoundary_eq_one (by
          rw [Complex.mem_reProdIm, hz_re, hw_re, hz_im, hw_im]
          exact ⟨⟨by linarith, by linarith⟩, ⟨him_gt, him_lt⟩⟩)
      have hρ1 : ρ ≠ 1 := fun h ↦ by rw [h, one_re] at hlt1; linarith
      rw [hwρ, one_mul, residue_twistIntegrand hξ (by linarith) hρ1]
    · intro ρ hρ hnot
      rw [Finset.mem_filter, RiemannZeta.mem_zetaZerosInBox] at hρ
      obtain ⟨⟨hζ, hlo, hhi, _⟩, him_pos⟩ := hρ
      have hnot_rect : ρ ∉ Complex.Rectangle z_bl w_tr := fun hmem ↦ by
        rw [Complex.Rectangle, Complex.mem_reProdIm, hz_re, hw_re, hz_im, hw_im,
          Set.uIcc_of_le (by linarith), Set.uIcc_of_le (by linarith)] at hmem
        have him_gt : t₀ < ρ.im := lt_of_le_of_ne hmem.2.1
          (fun h ↦ hno_t₀ ρ hζ (by rw [← h, abs_of_pos ht₀_pos]))
        exact hnot (Finset.mem_filter.mpr ⟨RiemannZeta.mem_zetaZerosInBox.mpr
          ⟨hζ, hlo, hhi, by rw [abs_of_pos him_pos]; exact hmem.2.2⟩, him_gt⟩)
      rw [TauCeti.Contour.windingNumber_rectBoundary_eq_zero hnot_rect, zero_mul]
  have hrect_int := Complex.integral_rectBoundary (hF_diff.continuousOn.mono fun s hs ↦
    ⟨hRect_sub ((Complex.isClosed_rectangle z_bl w_tr).frontier_subset hs), hfront_off s hs⟩)
  rw [hz_re, hw_re, hz_im, hw_im] at hrect_int
  rw [hrect_int, hsum_res] at hres
  have h2piI_ne : (2 * (Real.pi : ℂ) * I) ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero (ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero
  set I_bot : ℂ := ∫ σ in (-1 : ℝ)..c, twistIntegrand ξ ((σ : ℂ) + (t₀ : ℂ) * I)
  set I_top : ℂ := ∫ σ in (-1 : ℝ)..c, twistIntegrand ξ ((σ : ℂ) + (T' : ℂ) * I)
  set I_right : ℂ := ∫ t in t₀..T', twistIntegrand ξ ((c : ℂ) + (t : ℂ) * I)
  set I_left : ℂ := ∫ t in t₀..T', twistIntegrand ξ (-1 + (t : ℂ) * I)
  have hI_left_eq : ∫ y in t₀..T', twistIntegrand ξ (((-1 : ℝ) : ℂ) + (y : ℂ) * I) = I_left := by
    simp only [I_left, ofReal_neg, ofReal_one]
  have hres' : I_bot - I_top + I * I_right - I * I_left = 2 * (Real.pi : ℂ) * I * Z_cont := by
    simpa only [smul_eq_mul, hI_left_eq] using hres
  have hmul := congrArg (fun u ↦ (2 * (Real.pi : ℂ) * I)⁻¹ * u) (show
      2 * (Real.pi : ℂ) * I * Z_cont =
        I * I_right + (I_bot - I_top - I * I_left) by linear_combination -hres')
  have hleft_lhs : (2 * (Real.pi : ℂ) * I)⁻¹ * (2 * (Real.pi : ℂ) * I * Z_cont) = Z_cont := by
    rw [← mul_assoc, inv_mul_cancel₀ h2piI_ne, one_mul]
  have hright_lhs : (2 * (Real.pi : ℂ) * I)⁻¹ * (I * I_right) =
      ((2 * Real.pi : ℝ) : ℂ)⁻¹ * I_right := by
    push_cast; field_simp [Real.pi_ne_zero, Complex.I_ne_zero]
  rw [hleft_lhs, mul_add, hright_lhs] at hmul
  exact hmul

/-! ### Section 2: Right-line Gonek series evaluation and tail bounds -/

private lemma real_log_mul_le {a T : ℝ} (ha : 0 < a) (hT : 2 ≤ T) :
    Real.log (a * T) ≤ (|Real.log a| / Real.log 2 + 1) * Real.log T := by
  have hT_pos : 0 < T := by linarith
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hrat : (1 : ℝ) ≤ Real.log T / Real.log 2 :=
    (one_le_div hlog2_pos).mpr (Real.log_le_log (by norm_num) hT)
  have habs : |Real.log a| ≤ (|Real.log a| / Real.log 2) * Real.log T := by
    calc |Real.log a| = |Real.log a| * 1 := (mul_one _).symm
      _ ≤ |Real.log a| * (Real.log T / Real.log 2) := by gcongr
      _ = (|Real.log a| / Real.log 2) * Real.log T := by ring
  rw [Real.log_mul ha.ne' hT_pos.ne']
  linarith [le_abs_self (Real.log a)]

private lemma exists_sum_vonMangoldt_rpow_le :
    ∃ C : ℝ, 0 < C ∧ ∀ c : ℝ, 1 < c → c < 2 →
      Summable (fun n : ℕ ↦ (Λ n : ℝ) / (n : ℝ) ^ c) ∧
      ∑' n : ℕ, (Λ n : ℝ) / (n : ℝ) ^ c ≤ C / (c - 1) := by
  obtain ⟨C₀, hC₀⟩ := TauCeti.exists_norm_neg_logDeriv_riemannZeta_one_add_sub_inv_le
  refine ⟨1 + |C₀|, by positivity, fun c hc1 hc2 ↦ ?_⟩
  have hLsum : LSeriesSummable (fun n : ℕ ↦ (Λ n : ℂ)) (c : ℂ) := by
    have h := ArithmeticFunction.LSeriesSummable_vonMangoldt (s := (c : ℂ)) (by simpa using hc1)
    simpa only [LSeriesSummable, LSeries.term] using h
  have hsum_real : Summable fun n : ℕ ↦ (Λ n : ℝ) / (n : ℝ) ^ c := by
    refine hLsum.norm.congr fun n ↦ ?_
    rw [LSeries.norm_term_eq]
    rcases eq_or_ne n 0 with rfl | hn
    · simp [ArithmeticFunction.map_zero]
    · simp only [hn, ↓reduceIte, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg, ofReal_re]
  refine ⟨hsum_real, ?_⟩
  have hL_eq : LSeries (fun n ↦ (Λ n : ℂ)) (c : ℂ) =
      ((∑' n : ℕ, (Λ n : ℝ) / (n : ℝ) ^ c : ℝ) : ℂ) := by
    rw [LSeries, Complex.ofReal_tsum]
    congr 1 with n
    rcases eq_or_ne n 0 with rfl | hn
    · simp [LSeries.term, ArithmeticFunction.map_zero]
    · simp only [LSeries.term, hn, ↓reduceIte, Complex.ofReal_div]
      congr 1; rw [Complex.ofReal_cpow (Nat.cast_nonneg n), Complex.ofReal_natCast]
  have hL_zeta : LSeries (fun n ↦ (Λ n : ℂ)) (c : ℂ) = -logDeriv riemannZeta (c : ℂ) := by
    have h := ArithmeticFunction.LSeries_vonMangoldt_eq_deriv_riemannZeta_div (s := (c : ℂ))
      (by simpa using hc1)
    rw [logDeriv_apply, ← neg_div]
    simpa only [LSeries] using h
  have hre : ∑' n : ℕ, (Λ n : ℝ) / (n : ℝ) ^ c = (-logDeriv riemannZeta (c : ℂ)).re := by
    have h := congrArg Complex.re (hL_eq.symm.trans hL_zeta)
    simpa only [Complex.ofReal_re] using h
  rw [hre]
  set η : ℝ := c - 1
  have hη_pos : 0 < η := sub_pos.mpr hc1
  have hη_le1 : η ≤ 1 := by linarith
  have hbd := hC₀ η hη_pos hη_le1
  rw [show (c : ℂ) = 1 + (η : ℂ) by dsimp only [η]; push_cast; ring]
  have htri : ‖-logDeriv riemannZeta (1 + (η : ℂ))‖ ≤ ‖(η : ℂ)⁻¹‖ + C₀ := by
    have h := norm_add_le (-logDeriv riemannZeta (1 + (η : ℂ)) - (η : ℂ)⁻¹) (η : ℂ)⁻¹
    rw [sub_add_cancel] at h
    linarith
  have hnorm_inv : ‖(η : ℂ)⁻¹‖ = 1 / η := by
    rw [norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hη_pos, one_div]
  have h1 : (-logDeriv riemannZeta (1 + (η : ℂ))).re ≤ 1 / η + |C₀| :=
    (Complex.re_le_norm _).trans (by linarith [le_abs_self C₀])
  have h2 : |C₀| ≤ |C₀| / η := le_div_self (abs_nonneg C₀) hη_pos hη_le1
  have h3 : 1 / η + |C₀| / η = (1 + |C₀|) / (c - 1) := by dsimp only [η]; ring
  linarith

private lemma sum_S3_inv_dist_le {T₀ T' : ℝ} (hT₀ : 4 ≤ T₀) :
    let S₃ : Finset ℕ := (Finset.Icc 2 ⌊3 * T₀ / 2⌋₊).filter fun n ↦
      Real.sqrt T₀ < |(n : ℝ) - T₀| ∧ |(n : ℝ) - T₀| ≤ T₀ / 2
    ∑ n ∈ S₃, (1 : ℝ) / (|(n : ℝ) - T₀| + Real.sqrt T') ≤ 2 * (1 + Real.log T₀) := by
  intro S₃
  have hT₀_pos : 0 < T₀ := by linarith
  have h2_eq : (2 : ℝ) = Real.sqrt 4 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hsqrt_ge2 : 2 ≤ Real.sqrt T₀ := h2_eq ▸ Real.sqrt_le_sqrt hT₀
  set m : ℕ := ⌊T₀⌋₊
  have hm_le : (m : ℝ) ≤ T₀ := Nat.floor_le hT₀_pos.le
  have hT₀_lt_m1 : T₀ < (m : ℝ) + 1 := Nat.lt_floor_add_one T₀
  have hm4 : 4 ≤ m := Nat.le_floor hT₀
  let S₃L : Finset ℕ := S₃.filter fun n : ℕ ↦ (n : ℝ) ≤ T₀
  let S₃R : Finset ℕ := S₃.filter fun n : ℕ ↦ T₀ < (n : ℝ)
  have hpart : S₃ = S₃L ∪ S₃R := by
    ext n; simp only [S₃L, S₃R, Finset.mem_union, Finset.mem_filter]
    constructor
    · intro hn
      rcases le_or_gt (n : ℝ) T₀ with h | h <;> [exact Or.inl ⟨hn, h⟩; exact Or.inr ⟨hn, h⟩]
    · rintro (⟨hn, _⟩ | ⟨hn, _⟩) <;> exact hn
  have hdisj : Disjoint S₃L S₃R := Finset.disjoint_left.mpr fun n h1 h2 ↦ by
    linarith [(Finset.mem_filter.mp h1).2, (Finset.mem_filter.mp h2).2]
  have hL_lt : ∀ n ∈ S₃L, n < m := fun n hn ↦ by
    have hn' := Finset.mem_filter.mp hn
    have hgt2 : 2 < T₀ - (n : ℝ) := by
      have := (Finset.mem_filter.mp hn'.1).2.1
      rw [abs_of_nonpos (by linarith [hn'.2]), neg_sub] at this; linarith
    exact Nat.cast_lt.mp (by linarith : (n : ℝ) < (m : ℝ))
  have hR_gt : ∀ n ∈ S₃R, m + 1 < n := fun n hn ↦ by
    have hn' := Finset.mem_filter.mp hn
    have h1 : 2 < (n : ℝ) - T₀ := by
      have := (Finset.mem_filter.mp hn'.1).2.1
      rw [abs_of_pos (by linarith [hn'.2])] at this; linarith
    have hcast : ((m + 1 : ℕ) : ℝ) < (n : ℝ) := by push_cast; linarith
    exact Nat.cast_lt.mp hcast
  have hL_bd : ∑ n ∈ S₃L, (1 : ℝ) / (|(n : ℝ) - T₀| + Real.sqrt T') ≤
      ∑ k ∈ Finset.Icc 1 m, (1 : ℝ) / (k : ℝ) := by
    refine Finset.sum_le_sum_of_injOn (fun n ↦ m - n) ?_ ?_ ?_ (fun _ _ _ ↦ by positivity)
    · intro n₁ hn₁ n₂ hn₂ heq
      have h1 := hL_lt n₁ hn₁; have h2 := hL_lt n₂ hn₂; dsimp only at heq; omega
    · intro k hk
      obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hk
      have := hL_lt n hn; rw [Finset.mem_Icc]; omega
    · intro n hn
      have hnm := hL_lt n hn
      have hle := (Finset.mem_filter.mp hn).2
      have hk_pos : (0 : ℝ) < ((m - n : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < m - n)
      have hden : ((m - n : ℕ) : ℝ) ≤ |(n : ℝ) - T₀| + Real.sqrt T' := by
        rw [Nat.cast_sub hnm.le, abs_of_nonpos (by linarith), neg_sub]
        linarith [Real.sqrt_nonneg T']
      exact div_le_div_of_nonneg_left zero_le_one hk_pos hden
  have hR_bd : ∑ n ∈ S₃R, (1 : ℝ) / (|(n : ℝ) - T₀| + Real.sqrt T') ≤
      ∑ k ∈ Finset.Icc 1 m, (1 : ℝ) / (k : ℝ) := by
    refine Finset.sum_le_sum_of_injOn (fun n ↦ n - (m + 1)) ?_ ?_ ?_ (fun _ _ _ ↦ by positivity)
    · intro n₁ hn₁ n₂ hn₂ heq
      have h1 := hR_gt n₁ hn₁; have h2 := hR_gt n₂ hn₂; dsimp only at heq; omega
    · intro k hk
      obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hk
      have h1 := hR_gt n hn
      have h32 : (n : ℝ) ≤ 3 * T₀ / 2 := by
        have := (Finset.mem_filter.mp (Finset.mem_filter.mp hn).1).2.2
        rw [abs_of_pos (by linarith [(Finset.mem_filter.mp hn).2])] at this; linarith
      have hm_r : (4 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm4
      have hle_r : (n : ℝ) ≤ ((2 * m + 1 : ℕ) : ℝ) := by push_cast; linarith
      have hle2m1 : n ≤ 2 * m + 1 := Nat.cast_le.mp hle_r
      rw [Finset.mem_Icc]; omega
    · intro n hn
      have hnm := hR_gt n hn
      have hgt := (Finset.mem_filter.mp hn).2
      have hk_pos : (0 : ℝ) < ((n - (m + 1) : ℕ) : ℝ) := by
        exact_mod_cast (by omega : 0 < n - (m + 1))
      have hden : ((n - (m + 1) : ℕ) : ℝ) ≤ |(n : ℝ) - T₀| + Real.sqrt T' := by
        rw [Nat.cast_sub hnm.le, abs_of_pos (by linarith)]
        push_cast; linarith [Real.sqrt_nonneg T']
      exact div_le_div_of_nonneg_left zero_le_one hk_pos hden
  have hharm : ∑ k ∈ Finset.Icc 1 m, (1 : ℝ) / (k : ℝ) ≤ 1 + Real.log T₀ := by
    calc ∑ k ∈ Finset.Icc 1 m, (1 : ℝ) / (k : ℝ)
        = (harmonic m : ℝ) := by
          rw [harmonic_eq_sum_Icc, Rat.cast_sum]
          exact Finset.sum_congr rfl fun k _ ↦ by simp [one_div]
      _ ≤ 1 + Real.log (m : ℝ) := harmonic_le_one_add_log m
      _ ≤ 1 + Real.log T₀ := by gcongr
  calc ∑ n ∈ S₃, (1 : ℝ) / (|(n : ℝ) - T₀| + Real.sqrt T')
      = (∑ n ∈ S₃L, (1 : ℝ) / (|(n : ℝ) - T₀| + Real.sqrt T')) +
          (∑ n ∈ S₃R, (1 : ℝ) / (|(n : ℝ) - T₀| + Real.sqrt T')) := by
        rw [hpart, Finset.sum_union hdisj]
    _ ≤ (1 + Real.log T₀) + (1 + Real.log T₀) := add_le_add (hL_bd.trans hharm) (hR_bd.trans hharm)
    _ = 2 * (1 + Real.log T₀) := by ring

private lemma log_and_abscissa_bounds {T T' : ℝ} (hT : 100 ≤ T) (hTlo : T ≤ T')
    (hThi : T' ≤ T + 1) :
    1 < Real.log T ∧ 1 < Real.log T' ∧ Real.log T' ≤ 2 * Real.log T ∧
      1 < 1 + 1 / Real.log T' ∧ 1 + 1 / Real.log T' < 2 := by
  have hT_pos : 0 < T := by linarith
  have hT'_pos : 0 < T' := by linarith
  have hlog100 : 1 < Real.log 100 :=
    (Real.lt_log_iff_exp_lt (by norm_num)).mpr (by linarith [Real.exp_one_lt_d9])
  have hlogT : 1 < Real.log T := hlog100.trans_le (Real.log_le_log (by norm_num) hT)
  have hlogT' : 1 < Real.log T' := hlogT.trans_le (Real.log_le_log hT_pos hTlo)
  have hlog_le : Real.log T' ≤ 2 * Real.log T := by
    calc Real.log T' ≤ Real.log (2 * T) := Real.log_le_log hT'_pos (by linarith)
      _ = Real.log 2 + Real.log T := Real.log_mul two_ne_zero hT_pos.ne'
      _ ≤ 2 * Real.log T := by
          linarith [Real.log_le_log (by norm_num : (0 : ℝ) < 2) (by linarith : (2 : ℝ) ≤ T)]
  refine ⟨hlogT, hlogT', hlog_le, ?_, ?_⟩
  · linarith [div_pos one_pos (by linarith : 0 < Real.log T')]
  · linarith [(div_lt_one (by linarith : 0 < Real.log T')).mpr hlogT']

private lemma tail_tsum_le_three_regimes {ξ c T' C_Λ : ℝ} (hξ : 0 < ξ) (hT'_pos : 0 < T')
    (hsum_Λ : Summable fun n : ℕ ↦ (Λ n : ℝ) / (n : ℝ) ^ c)
    (hΛ_bd' : ∑' n : ℕ, (Λ n : ℝ) / (n : ℝ) ^ c ≤ C_Λ * Real.log T') :
    let T₀ : ℝ := T' / (2 * Real.pi * ξ)
    let g : ℕ → ℝ := fun n ↦ (Λ n : ℝ) / (n : ℝ) ^ c / (|(n : ℝ) - T₀| + Real.sqrt T')
    let S₂ : Finset ℕ := (Finset.Icc 2 ⌊T₀ + Real.sqrt T₀⌋₊).filter fun n ↦
      |(n : ℝ) - T₀| ≤ Real.sqrt T₀
    let S₃ : Finset ℕ := (Finset.Icc 2 ⌊3 * T₀ / 2⌋₊).filter fun n ↦
      Real.sqrt T₀ < |(n : ℝ) - T₀| ∧ |(n : ℝ) - T₀| ≤ T₀ / 2
    ∑' n : ℕ, (if 2 ≤ n then (Λ n : ℝ) / (n : ℝ) ^ c /
        (|T' - 2 * Real.pi * ((n : ℝ) * ξ)| + Real.sqrt T') else 0) ≤
      (1 / min (2 * Real.pi * ξ) 1) *
        (4 * Real.pi * ξ * C_Λ * Real.log T' / T' + (∑ n ∈ S₂, g n) + ∑ n ∈ S₃, g n) := by
  intro T₀ g S₂ S₃
  set a_ξ : ℝ := min (2 * Real.pi * ξ) 1
  have ha_ξ_pos : 0 < a_ξ := lt_min (by positivity) one_pos
  have hsqrtT_pos : 0 < Real.sqrt T' := Real.sqrt_pos.mpr hT'_pos
  let f : ℕ → ℝ := fun n ↦
    if 2 ≤ n then (Λ n : ℝ) / (n : ℝ) ^ c /
      (|T' - 2 * Real.pi * ((n : ℝ) * ξ)| + Real.sqrt T') else 0
  let g₀ : ℕ → ℝ := fun n ↦ if 2 ≤ n then g n else 0
  have hf_nn : ∀ n : ℕ, 0 ≤ f n := fun n ↦ by
    dsimp only [f]; split_ifs
    · have := ArithmeticFunction.vonMangoldt_nonneg (n := n); positivity
    · exact le_rfl
  have hg_nn : ∀ n : ℕ, 0 ≤ g n := fun n ↦ by
    have := ArithmeticFunction.vonMangoldt_nonneg (n := n); positivity
  have hf_le_g : ∀ n : ℕ, f n ≤ (1 / a_ξ) * g₀ n := fun n ↦ by
    dsimp only [f, g₀, g]; split_ifs with hn
    · have h2pi_eq : |T' - 2 * Real.pi * ((n : ℝ) * ξ)| = 2 * Real.pi * ξ * |(n : ℝ) - T₀| := by
        have h1 : T' - 2 * Real.pi * ((n : ℝ) * ξ) = -(2 * Real.pi * ξ * ((n : ℝ) - T₀)) := by
          dsimp only [T₀]; field_simp [Real.pi_ne_zero, hξ.ne']; ring
        rw [h1, abs_neg, abs_mul, abs_of_pos (by positivity : 0 < 2 * Real.pi * ξ)]
      have hden_ge : a_ξ * (|(n : ℝ) - T₀| + Real.sqrt T') ≤
          |T' - 2 * Real.pi * ((n : ℝ) * ξ)| + Real.sqrt T' := by
        rw [h2pi_eq, mul_add]
        exact add_le_add (mul_le_mul_of_nonneg_right (min_le_left _ _) (abs_nonneg _))
          (mul_le_of_le_one_left (Real.sqrt_nonneg _) (min_le_right _ _))
      calc (Λ n : ℝ) / (n : ℝ) ^ c / (|T' - 2 * Real.pi * ((n : ℝ) * ξ)| + Real.sqrt T')
          ≤ (Λ n : ℝ) / (n : ℝ) ^ c / (a_ξ * (|(n : ℝ) - T₀| + Real.sqrt T')) :=
            div_le_div_of_nonneg_left
              (div_nonneg ArithmeticFunction.vonMangoldt_nonneg
                (Real.rpow_nonneg (Nat.cast_nonneg n) _))
              (by positivity) hden_ge
        _ = (1 / a_ξ) * ((Λ n : ℝ) / (n : ℝ) ^ c / (|(n : ℝ) - T₀| + Real.sqrt T')) := by
            field_simp [ha_ξ_pos.ne']
    · exact mul_nonneg (by positivity) (by positivity)
  let g₁ : ℕ → ℝ := fun n ↦ if 2 ≤ n ∧ T₀ / 2 < |(n : ℝ) - T₀| then g n else 0
  let g₂ : ℕ → ℝ := fun n ↦ if n ∈ S₂ then g n else 0
  let g₃ : ℕ → ℝ := fun n ↦ if n ∈ S₃ then g n else 0
  have hg_le_sum : ∀ n : ℕ, g₀ n ≤ g₁ n + g₂ n + g₃ n := fun n ↦ by
    have h1_nn : 0 ≤ g₁ n := by dsimp only [g₁]; split_ifs <;> [exact hg_nn n; exact le_rfl]
    have h2_nn : 0 ≤ g₂ n := by dsimp only [g₂]; split_ifs <;> [exact hg_nn n; exact le_rfl]
    have h3_nn : 0 ≤ g₃ n := by dsimp only [g₃]; split_ifs <;> [exact hg_nn n; exact le_rfl]
    by_cases hn2 : 2 ≤ n
    · have hg0 : g₀ n = g n := by simp [g₀, hn2]
      by_cases h1 : T₀ / 2 < |(n : ℝ) - T₀|
      · have h1_eq : g₁ n = g n := by simp [g₁, hn2, h1]
        linarith
      · push Not at h1
        have hfl32 : n ≤ ⌊3 * T₀ / 2⌋₊ := Nat.le_floor (by linarith [(abs_le.mp h1).2])
        by_cases h2 : |(n : ℝ) - T₀| ≤ Real.sqrt T₀
        · have hS2 : n ∈ S₂ := Finset.mem_filter.mpr
            ⟨Finset.mem_Icc.mpr ⟨hn2, Nat.le_floor (by linarith [(abs_le.mp h2).2])⟩, h2⟩
          have h2_eq : g₂ n = g n := by simp [g₂, hS2]
          linarith
        · push Not at h2
          have hS3 : n ∈ S₃ := Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hn2, hfl32⟩, h2, h1⟩
          have h3_eq : g₃ n = g n := by simp [g₃, hS3]
          linarith
    · have h0 : g₀ n = 0 := by simp [g₀, hn2]
      linarith
  have hg₁_pt : ∀ n : ℕ, g₁ n ≤ (4 * Real.pi * ξ / T') * ((Λ n : ℝ) / (n : ℝ) ^ c) := fun n ↦ by
    by_cases h1 : 2 ≤ n ∧ T₀ / 2 < |(n : ℝ) - T₀|
    · simp only [g₁, g, h1, and_self, ↓reduceIte]
      have hden : T' / (4 * Real.pi * ξ) ≤ |(n : ℝ) - T₀| + Real.sqrt T' := by
        have hT02 : T₀ / 2 = T' / (4 * Real.pi * ξ) := by dsimp only [T₀]; ring
        linarith [Real.sqrt_nonneg T', h1.2]
      have h1' : (|(n : ℝ) - T₀| + Real.sqrt T')⁻¹ ≤ 4 * Real.pi * ξ / T' := by
        rw [← one_div, one_div_le (by positivity) (by positivity)]
        calc 1 / (4 * Real.pi * ξ / T') = T' / (4 * Real.pi * ξ) := by
              field_simp [Real.pi_ne_zero, hξ.ne', hT'_pos.ne']
          _ ≤ |(n : ℝ) - T₀| + Real.sqrt T' := hden
      calc (Λ n : ℝ) / (n : ℝ) ^ c / (|(n : ℝ) - T₀| + Real.sqrt T')
          = (|(n : ℝ) - T₀| + Real.sqrt T')⁻¹ * ((Λ n : ℝ) / (n : ℝ) ^ c) := by ring
        _ ≤ (4 * Real.pi * ξ / T') * ((Λ n : ℝ) / (n : ℝ) ^ c) :=
            mul_le_mul_of_nonneg_right h1' (div_nonneg ArithmeticFunction.vonMangoldt_nonneg
              (Real.rpow_nonneg (Nat.cast_nonneg n) _))
    · simp only [g₁, h1, ↓reduceIte]
      exact mul_nonneg (by positivity) (div_nonneg ArithmeticFunction.vonMangoldt_nonneg
        (Real.rpow_nonneg (Nat.cast_nonneg n) _))
  have hg₁_sum : Summable g₁ := Summable.of_nonneg_of_le (fun n ↦ by
    dsimp only [g₁]; split_ifs <;> [exact hg_nn n; exact le_rfl]) hg₁_pt (hsum_Λ.mul_left _)
  have hg₂_sum : Summable g₂ := summable_of_ne_finset_zero (s := S₂) fun n hn ↦ by simp [g₂, hn]
  have hg₃_sum : Summable g₃ := summable_of_ne_finset_zero (s := S₃) fun n hn ↦ by simp [g₃, hn]
  have hf_le_sum : ∀ n : ℕ, f n ≤ (1 / a_ξ) * (g₁ n + g₂ n + g₃ n) := fun n ↦
    (hf_le_g n).trans (mul_le_mul_of_nonneg_left (hg_le_sum n) (by positivity))
  have hf_sum : Summable f :=
    Summable.of_nonneg_of_le hf_nn hf_le_sum (((hg₁_sum.add hg₂_sum).add hg₃_sum).mul_left _)
  have hg₁_bd : ∑' n : ℕ, g₁ n ≤ 4 * Real.pi * ξ * C_Λ * Real.log T' / T' := by
    calc ∑' n : ℕ, g₁ n ≤ ∑' n : ℕ, (4 * Real.pi * ξ / T') * ((Λ n : ℝ) / (n : ℝ) ^ c) :=
          hg₁_sum.tsum_le_tsum hg₁_pt (hsum_Λ.mul_left _)
      _ = (4 * Real.pi * ξ / T') * ∑' n : ℕ, (Λ n : ℝ) / (n : ℝ) ^ c := tsum_mul_left
      _ ≤ (4 * Real.pi * ξ / T') * (C_Λ * Real.log T') :=
          mul_le_mul_of_nonneg_left hΛ_bd' (by positivity)
      _ = 4 * Real.pi * ξ * C_Λ * Real.log T' / T' := by ring
  have hg₂_eq : ∑' n : ℕ, g₂ n = ∑ n ∈ S₂, g n :=
    (tsum_eq_sum (s := S₂) fun n hn ↦ by simp [g₂, hn]).trans
      (Finset.sum_congr rfl fun n hn ↦ by simp [g₂, hn])
  have hg₃_eq : ∑' n : ℕ, g₃ n = ∑ n ∈ S₃, g n :=
    (tsum_eq_sum (s := S₃) fun n hn ↦ by simp [g₃, hn]).trans
      (Finset.sum_congr rfl fun n hn ↦ by simp [g₃, hn])
  calc ∑' n : ℕ, f n
      ≤ ∑' n : ℕ, (1 / a_ξ) * (g₁ n + g₂ n + g₃ n) :=
        hf_sum.tsum_le_tsum hf_le_sum (((hg₁_sum.add hg₂_sum).add hg₃_sum).mul_left _)
    _ = (1 / a_ξ) * ((∑' n, g₁ n) + (∑' n, g₂ n) + ∑' n, g₃ n) := by
        rw [tsum_mul_left, (hg₁_sum.add hg₂_sum).tsum_add hg₃_sum, hg₁_sum.tsum_add hg₂_sum]
    _ ≤ (1 / a_ξ) * (4 * Real.pi * ξ * C_Λ * Real.log T' / T' +
          (∑ n ∈ S₂, g n) + ∑ n ∈ S₃, g n) := by
        rw [hg₂_eq, hg₃_eq]; gcongr

private lemma tail_mid_term_le {ξ c T' : ℝ} (hξ : 0 < ξ) (hc1 : 1 < c) (hT'2 : 2 ≤ T') {n : ℕ}
    (hlo : (T' / (2 * Real.pi * ξ)) / 2 ≤ (n : ℝ))
    (hhi : (n : ℝ) ≤ 3 * (T' / (2 * Real.pi * ξ)) / 2) :
    (Λ n : ℝ) / (n : ℝ) ^ c ≤
      (4 * Real.pi * ξ * (|Real.log (3 / (4 * Real.pi * ξ))| / Real.log 2 + 1)) *
        Real.log T' / T' := by
  have hT'_pos : 0 < T' := by linarith
  have hlogT'_pos : 0 < Real.log T' := Real.log_pos (by linarith)
  have hT₀_pos : 0 < T' / (2 * Real.pi * ξ) := by positivity
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by
    exact_mod_cast Nat.pos_of_ne_zero (by rintro rfl; simp at hn_pos)
  have hnc : (n : ℝ) ≤ (n : ℝ) ^ c :=
    (Real.rpow_one _).symm.trans_le (Real.rpow_le_rpow_of_exponent_le hn1 hc1.le)
  set K_log : ℝ := |Real.log (3 / (4 * Real.pi * ξ))| / Real.log 2 + 1
  have hΛ_le : (Λ n : ℝ) ≤ K_log * Real.log T' := by
    have h2 : Real.log (n : ℝ) ≤ Real.log ((3 / (4 * Real.pi * ξ)) * T') := by
      refine Real.log_le_log hn_pos ?_
      have heq : 3 * (T' / (2 * Real.pi * ξ)) / 2 = (3 / (4 * Real.pi * ξ)) * T' := by ring
      linarith
    exact ArithmeticFunction.vonMangoldt_le_log.trans
      (h2.trans (real_log_mul_le (by positivity) hT'2))
  calc (Λ n : ℝ) / (n : ℝ) ^ c ≤ (K_log * Real.log T') / (n : ℝ) :=
        div_le_div₀ (by positivity) hΛ_le hn_pos hnc
    _ ≤ (K_log * Real.log T') / (T' / (4 * Real.pi * ξ)) := by
        refine div_le_div_of_nonneg_left (by positivity) (by positivity) ?_
        have heq : (T' / (2 * Real.pi * ξ)) / 2 = T' / (4 * Real.pi * ξ) := by ring
        linarith
    _ = (4 * Real.pi * ξ * K_log) * Real.log T' / T' := by
        field_simp [Real.pi_ne_zero, hξ.ne', hT'_pos.ne']

private lemma tail_sum_S2_le {ξ c T' : ℝ} (hξ : 0 < ξ) (hc1 : 1 < c) (hT'2 : 2 ≤ T')
    (hT₀_ge4 : 4 ≤ T' / (2 * Real.pi * ξ)) :
    let T₀ : ℝ := T' / (2 * Real.pi * ξ)
    let K_log : ℝ := |Real.log (3 / (4 * Real.pi * ξ))| / Real.log 2 + 1
    let S₂ : Finset ℕ := (Finset.Icc 2 ⌊T₀ + Real.sqrt T₀⌋₊).filter fun n ↦
      |(n : ℝ) - T₀| ≤ Real.sqrt T₀
    ∑ n ∈ S₂, (Λ n : ℝ) / (n : ℝ) ^ c / (|(n : ℝ) - T₀| + Real.sqrt T') ≤
      (12 * Real.pi * ξ * K_log / Real.sqrt (2 * Real.pi * ξ)) * Real.log T' / T' := by
  intro T₀ K_log S₂
  have hT'_pos : 0 < T' := by linarith
  have hlogT'_pos : 0 < Real.log T' := Real.log_pos (by linarith)
  have hT₀_pos : 0 < T₀ := by positivity
  have hsqrtT_pos : 0 < Real.sqrt T' := Real.sqrt_pos.mpr hT'_pos
  have h2_eq : (2 : ℝ) = Real.sqrt 4 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hsqrt_ge2 : 2 ≤ Real.sqrt T₀ := h2_eq ▸ Real.sqrt_le_sqrt hT₀_ge4
  have hsqrt_le : Real.sqrt T₀ ≤ T₀ / 2 := by
    have := mul_le_mul_of_nonneg_right hsqrt_ge2 (Real.sqrt_nonneg T₀)
    rw [Real.mul_self_sqrt hT₀_pos.le] at this; linarith
  have hterm : ∀ n ∈ S₂, (Λ n : ℝ) / (n : ℝ) ^ c / (|(n : ℝ) - T₀| + Real.sqrt T') ≤
      ((4 * Real.pi * ξ * K_log) * Real.log T' / T') / Real.sqrt T' := fun n hn ↦ by
    rw [Finset.mem_filter, Finset.mem_Icc] at hn
    exact div_le_div₀ (by positivity)
      (tail_mid_term_le hξ hc1 hT'2 (by linarith [(abs_le.mp hn.2).1])
        (by linarith [(abs_le.mp hn.2).2]))
      hsqrtT_pos (le_add_of_nonneg_left (abs_nonneg _))
  have hcard : (S₂.card : ℝ) ≤ 3 * Real.sqrt T₀ := by
    have hsub : S₂ ⊆ Finset.Icc ⌈T₀ - Real.sqrt T₀⌉₊ ⌊T₀ + Real.sqrt T₀⌋₊ := fun n hn ↦ by
      rw [Finset.mem_filter, Finset.mem_Icc] at hn
      exact Finset.mem_Icc.mpr ⟨Nat.ceil_le.mpr (by linarith [(abs_le.mp hn.2).1]), hn.1.2⟩
    have hcard_nat : S₂.card ≤ ⌊T₀ + Real.sqrt T₀⌋₊ + 1 - ⌈T₀ - Real.sqrt T₀⌉₊ :=
      (Finset.card_le_card hsub).trans_eq (Nat.card_Icc _ _)
    have h1 : (S₂.card : ℝ) ≤ (⌊T₀ + Real.sqrt T₀⌋₊ : ℝ) + 1 - (⌈T₀ - Real.sqrt T₀⌉₊ : ℝ) := by
      by_cases hle : ⌈T₀ - Real.sqrt T₀⌉₊ ≤ ⌊T₀ + Real.sqrt T₀⌋₊ + 1
      · have hcast : (S₂.card : ℝ) ≤
            ((⌊T₀ + Real.sqrt T₀⌋₊ + 1 - ⌈T₀ - Real.sqrt T₀⌉₊ : ℕ) : ℝ) := by
          exact_mod_cast hcard_nat
        rw [Nat.cast_sub hle] at hcast; push_cast at hcast; exact hcast
      · push Not at hle
        have hce_lt : (⌈T₀ - Real.sqrt T₀⌉₊ : ℝ) < T₀ - Real.sqrt T₀ + 1 :=
          Nat.ceil_lt_add_one (by linarith)
        have hfl_lt : T₀ + Real.sqrt T₀ < (⌊T₀ + Real.sqrt T₀⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one _
        exfalso
        have hlt : ((⌊T₀ + Real.sqrt T₀⌋₊ + 1 : ℕ) : ℝ) < (⌈T₀ - Real.sqrt T₀⌉₊ : ℝ) := by
          exact_mod_cast hle
        push_cast at hlt; linarith
    have hfl : (⌊T₀ + Real.sqrt T₀⌋₊ : ℝ) ≤ T₀ + Real.sqrt T₀ := Nat.floor_le (by positivity)
    have hce : T₀ - Real.sqrt T₀ ≤ (⌈T₀ - Real.sqrt T₀⌉₊ : ℝ) := Nat.le_ceil _
    linarith
  have hsqrt_rat : Real.sqrt T₀ / Real.sqrt T' = 1 / Real.sqrt (2 * Real.pi * ξ) := by
    dsimp only [T₀]
    rw [Real.sqrt_div hT'_pos.le, div_div, mul_comm (Real.sqrt (2 * Real.pi * ξ)) _,
      ← div_div, div_self hsqrtT_pos.ne']
  calc ∑ n ∈ S₂, (Λ n : ℝ) / (n : ℝ) ^ c / (|(n : ℝ) - T₀| + Real.sqrt T')
      ≤ (S₂.card : ℝ) * (((4 * Real.pi * ξ * K_log) * Real.log T' / T') / Real.sqrt T') :=
        (Finset.sum_le_sum hterm).trans_eq (by rw [Finset.sum_const, nsmul_eq_mul])
    _ ≤ (3 * Real.sqrt T₀) *
          (((4 * Real.pi * ξ * K_log) * Real.log T' / T') / Real.sqrt T') := by gcongr
    _ = 12 * Real.pi * ξ * K_log * (Real.sqrt T₀ / Real.sqrt T') * Real.log T' / T' := by ring
    _ = (12 * Real.pi * ξ * K_log / Real.sqrt (2 * Real.pi * ξ)) * Real.log T' / T' := by
        rw [hsqrt_rat]; ring

private lemma tail_sum_S3_le {ξ c T' : ℝ} (hξ : 0 < ξ) (hc1 : 1 < c) (hT'2 : 2 ≤ T')
    (hlogT'_gt1 : 1 < Real.log T') (hT₀_ge4 : 4 ≤ T' / (2 * Real.pi * ξ)) :
    let T₀ : ℝ := T' / (2 * Real.pi * ξ)
    let K_log : ℝ := |Real.log (3 / (4 * Real.pi * ξ))| / Real.log 2 + 1
    let K_log' : ℝ := |Real.log (1 / (2 * Real.pi * ξ))| / Real.log 2 + 1
    let S₃ : Finset ℕ := (Finset.Icc 2 ⌊3 * T₀ / 2⌋₊).filter fun n ↦
      Real.sqrt T₀ < |(n : ℝ) - T₀| ∧ |(n : ℝ) - T₀| ≤ T₀ / 2
    ∑ n ∈ S₃, (Λ n : ℝ) / (n : ℝ) ^ c / (|(n : ℝ) - T₀| + Real.sqrt T') ≤
      (8 * Real.pi * ξ * K_log * (1 + K_log')) * (Real.log T') ^ 2 / T' := by
  intro T₀ K_log K_log' S₃
  have hT'_pos : 0 < T' := by linarith
  have hterm_inv := sum_S3_inv_dist_le (T' := T') hT₀_ge4
  have hlogT0_le : 1 + Real.log T₀ ≤ (1 + K_log') * Real.log T' := by
    have h1 : Real.log T₀ ≤ K_log' * Real.log T' := by
      rw [show T₀ = (1 / (2 * Real.pi * ξ)) * T' by dsimp only [T₀]; ring]
      exact real_log_mul_le (by positivity) hT'2
    linarith [hlogT'_gt1.le]
  have hsum_term : ∑ n ∈ S₃, (Λ n : ℝ) / (n : ℝ) ^ c / (|(n : ℝ) - T₀| + Real.sqrt T') ≤
      ((4 * Real.pi * ξ * K_log) * Real.log T' / T') *
        ∑ n ∈ S₃, (1 : ℝ) / (|(n : ℝ) - T₀| + Real.sqrt T') := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun n hn ↦ ?_
    rw [Finset.mem_filter, Finset.mem_Icc] at hn
    rw [div_eq_mul_inv (Λ n / (n : ℝ) ^ c), mul_comm _ (|(n : ℝ) - T₀| + Real.sqrt T')⁻¹,
      ← one_div, mul_comm ((4 * Real.pi * ξ * K_log) * Real.log T' / T') _]
    exact mul_le_mul_of_nonneg_left
      (tail_mid_term_le hξ hc1 hT'2 (by linarith [(abs_le.mp hn.2.2).1])
        (by linarith [(abs_le.mp hn.2.2).2]))
      (by positivity)
  calc ∑ n ∈ S₃, (Λ n : ℝ) / (n : ℝ) ^ c / (|(n : ℝ) - T₀| + Real.sqrt T')
      ≤ ((4 * Real.pi * ξ * K_log) * Real.log T' / T') * (2 * (1 + Real.log T₀)) :=
        hsum_term.trans (mul_le_mul_of_nonneg_left hterm_inv (by positivity))
    _ ≤ ((4 * Real.pi * ξ * K_log) * Real.log T' / T') * (2 * ((1 + K_log') * Real.log T')) := by
        gcongr
    _ = (8 * Real.pi * ξ * K_log * (1 + K_log')) * (Real.log T') ^ 2 / T' := by ring

private lemma norm_right_edge_tail_bound {ξ : ℝ} (hξ : 0 < ξ) {C_Λ : ℝ} (hC_Λ : 0 < C_Λ)
    (hΛ : ∀ c : ℝ, 1 < c → c < 2 →
      Summable (fun n : ℕ ↦ (Λ n : ℝ) / (n : ℝ) ^ c) ∧
      ∑' n : ℕ, (Λ n : ℝ) / (n : ℝ) ^ c ≤ C_Λ / (c - 1)) :
    ∃ C : ℝ, 0 < C ∧ ∀ T T' : ℝ, 100 ≤ T → T ≤ T' → T' ≤ T + 1 →
      let c : ℝ := 1 + 1 / Real.log T'
      T' ^ (c + 1 / 2) * ∑' n : ℕ,
          (if 2 ≤ n then (Λ n : ℝ) / (n : ℝ) ^ c /
            (|T' - 2 * Real.pi * ((n : ℝ) * ξ)| + Real.sqrt T') else 0) ≤
        C * T ^ (1 / 2 : ℝ) * (Real.log T) ^ 2 := by
  set a_ξ : ℝ := min (2 * Real.pi * ξ) 1
  have ha_ξ_pos : 0 < a_ξ := lt_min (by positivity) one_pos
  set K_log : ℝ := |Real.log (3 / (4 * Real.pi * ξ))| / Real.log 2 + 1
  set K_log' : ℝ := |Real.log (1 / (2 * Real.pi * ξ))| / Real.log 2 + 1
  set A₁ : ℝ := 4 * Real.pi * ξ * C_Λ
  set A₂ : ℝ := 12 * Real.pi * ξ * K_log / Real.sqrt (2 * Real.pi * ξ)
  set A₃ : ℝ := 8 * Real.pi * ξ * K_log * (1 + K_log')
  set C₁ : ℝ := 8 * Real.pi * ξ * Real.exp 1 * 2 * C_Λ
  set C₂ : ℝ := (Real.exp 1 / a_ξ) * 2 * (2 * A₁ + 2 * A₂ + 4 * A₃)
  refine ⟨C₁ + C₂ + 1, by positivity, fun T T' hT hTlo hThi ↦ ?_⟩
  obtain ⟨hlogT_gt1, hlogT'_gt1, hlogT'_le, hc1, hc2⟩ := log_and_abscissa_bounds hT hTlo hThi
  set c : ℝ := 1 + 1 / Real.log T'
  have hT_pos : 0 < T := by linarith
  have hT'_pos : 0 < T' := by linarith
  obtain ⟨hsum_Λ, hΛ_bd⟩ := hΛ c hc1 hc2
  have hΛ_bd' : ∑' n : ℕ, (Λ n : ℝ) / (n : ℝ) ^ c ≤ C_Λ * Real.log T' := by
    have hsub : c - 1 = 1 / Real.log T' := by dsimp only [c]; ring
    rwa [hsub, one_div, div_inv_eq_mul] at hΛ_bd
  have hTc_eq : T' ^ (c + 1 / 2) = Real.exp 1 * T' ^ (3 / 2 : ℝ) := by
    dsimp only [c]
    rw [show (1 + 1 / Real.log T' + 1 / 2 : ℝ) = (1 / Real.log T') + (3 / 2 : ℝ) by ring,
      Real.rpow_add hT'_pos, Real.rpow_def_of_pos hT'_pos,
      mul_one_div_cancel (by linarith : Real.log T' ≠ 0)]
  set T₀ : ℝ := T' / (2 * Real.pi * ξ)
  let f : ℕ → ℝ := fun n ↦
    if 2 ≤ n then (Λ n : ℝ) / (n : ℝ) ^ c /
      (|T' - 2 * Real.pi * ((n : ℝ) * ξ)| + Real.sqrt T') else 0
  have hf_nn : ∀ n : ℕ, 0 ≤ f n := fun n ↦ by
    dsimp only [f]; split_ifs
    · have := ArithmeticFunction.vonMangoldt_nonneg (n := n); positivity
    · exact le_rfl
  have hsqrtT_pos : 0 < Real.sqrt T' := Real.sqrt_pos.mpr hT'_pos
  have hlogT_le_sq : Real.log T ≤ (Real.log T) ^ 2 := by
    rw [sq]; exact le_mul_of_one_le_right (by positivity) hlogT_gt1.le
  have hC₁_nn : 0 ≤ C₁ := by positivity
  have hC₂_nn : 0 ≤ C₂ := by positivity
  by_cases hT₀_lt4 : T₀ < 4
  · have hT'_lt : T' < 8 * Real.pi * ξ := by
      dsimp only [T₀] at hT₀_lt4; rw [div_lt_iff₀ (by positivity)] at hT₀_lt4; linarith
    have hf_le : ∀ n : ℕ, f n ≤ (1 / Real.sqrt T') * ((Λ n : ℝ) / (n : ℝ) ^ c) := fun n ↦ by
      dsimp only [f]; split_ifs with hn
      · rw [div_eq_mul_inv, ← one_div, mul_comm ((Λ n : ℝ) / (n : ℝ) ^ c) _]
        exact mul_le_mul_of_nonneg_right
          (one_div_le_one_div_of_le hsqrtT_pos (le_add_of_nonneg_left (abs_nonneg _)))
          (div_nonneg ArithmeticFunction.vonMangoldt_nonneg
            (Real.rpow_nonneg (Nat.cast_nonneg n) _))
      · exact mul_nonneg (by positivity)
          (div_nonneg ArithmeticFunction.vonMangoldt_nonneg
            (Real.rpow_nonneg (Nat.cast_nonneg n) _))
    have hf_sum_lt4 : Summable f :=
      Summable.of_nonneg_of_le hf_nn hf_le (hsum_Λ.mul_left _)
    have hsum_le : ∑' n : ℕ, f n ≤ (1 / Real.sqrt T') * (C_Λ * Real.log T') :=
      (hf_sum_lt4.tsum_le_tsum hf_le (hsum_Λ.mul_left _)).trans
        (by rw [tsum_mul_left]; exact mul_le_mul_of_nonneg_left hΛ_bd' (by positivity))
    have hT'_pow_div : T' ^ (3 / 2 : ℝ) * (1 / Real.sqrt T') = T' := by
      rw [Real.sqrt_eq_rpow, one_div, ← Real.rpow_neg hT'_pos.le, ← Real.rpow_add hT'_pos]; norm_num
    have h1_le_sqrt : (1 : ℝ) ≤ T ^ (1 / 2 : ℝ) := Real.one_le_rpow (by linarith) (by norm_num)
    calc T' ^ (c + 1 / 2) * ∑' n : ℕ, f n
        ≤ (Real.exp 1 * T' ^ (3 / 2 : ℝ)) * ((1 / Real.sqrt T') * (C_Λ * Real.log T')) := by
          rw [hTc_eq]; exact mul_le_mul_of_nonneg_left hsum_le (by positivity)
      _ = Real.exp 1 * (T' ^ (3 / 2 : ℝ) * (1 / Real.sqrt T')) * C_Λ * Real.log T' := by ring
      _ ≤ Real.exp 1 * (8 * Real.pi * ξ) * C_Λ * (2 * Real.log T) := by
          rw [hT'_pow_div]; gcongr
      _ ≤ C₁ * (T ^ (1 / 2 : ℝ) * (Real.log T) ^ 2) := by
          rw [show Real.exp 1 * (8 * Real.pi * ξ) * C_Λ * (2 * Real.log T) = C₁ * Real.log T by
            dsimp only [C₁]; ring]
          exact mul_le_mul_of_nonneg_left
            (hlogT_le_sq.trans (le_mul_of_one_le_left (sq_nonneg _) h1_le_sqrt)) hC₁_nn
      _ ≤ (C₁ + C₂ + 1) * T ^ (1 / 2 : ℝ) * (Real.log T) ^ 2 := by
          have h1 : C₁ ≤ C₁ + C₂ + 1 := by linarith
          calc C₁ * (T ^ (1 / 2 : ℝ) * (Real.log T) ^ 2)
              ≤ (C₁ + C₂ + 1) * (T ^ (1 / 2 : ℝ) * (Real.log T) ^ 2) := by gcongr
            _ = (C₁ + C₂ + 1) * T ^ (1 / 2 : ℝ) * (Real.log T) ^ 2 := by ring
  · push Not at hT₀_lt4
    have hreg := tail_tsum_le_three_regimes hξ hT'_pos hsum_Λ hΛ_bd'
    have hS2 := tail_sum_S2_le hξ hc1 (by linarith : 2 ≤ T') hT₀_lt4
    have hS3 := tail_sum_S3_le hξ hc1 (by linarith : 2 ≤ T') hlogT'_gt1 hT₀_lt4
    dsimp only at hreg hS2 hS3
    have hlogT'_le_sq : Real.log T' ≤ 2 * (Real.log T) ^ 2 := hlogT'_le.trans (by linarith)
    have hlogT'_sq : (Real.log T') ^ 2 ≤ 4 * (Real.log T) ^ 2 := by
      calc (Real.log T') ^ 2 ≤ (2 * Real.log T) ^ 2 := by gcongr
        _ = 4 * (Real.log T) ^ 2 := by ring
    have hf_tsum_le : ∑' n : ℕ, f n ≤
        (1 / a_ξ) * ((2 * A₁ + 2 * A₂ + 4 * A₃) * (Real.log T) ^ 2 / T') := by
      have h1 : A₁ * Real.log T' / T' ≤ 2 * A₁ * (Real.log T) ^ 2 / T' :=
        (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hlogT'_le_sq (by positivity))
          hT'_pos.le).trans_eq (by ring)
      have h2 : A₂ * Real.log T' / T' ≤ 2 * A₂ * (Real.log T) ^ 2 / T' :=
        (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hlogT'_le_sq (by positivity))
          hT'_pos.le).trans_eq (by ring)
      have h3 : A₃ * (Real.log T') ^ 2 / T' ≤ 4 * A₃ * (Real.log T) ^ 2 / T' :=
        (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hlogT'_sq (by positivity))
          hT'_pos.le).trans_eq (by ring)
      refine hreg.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
      calc 4 * Real.pi * ξ * C_Λ * Real.log T' / T' + _ + _
          ≤ 2 * A₁ * (Real.log T) ^ 2 / T' + 2 * A₂ * (Real.log T) ^ 2 / T' +
              4 * A₃ * (Real.log T) ^ 2 / T' :=
            add_le_add (add_le_add h1 (hS2.trans h2)) (hS3.trans h3)
        _ = (2 * A₁ + 2 * A₂ + 4 * A₃) * (Real.log T) ^ 2 / T' := by ring
    have hT'_half : T' ^ (3 / 2 : ℝ) / T' = T' ^ (1 / 2 : ℝ) := by
      nth_rewrite 2 [← Real.rpow_one T']
      rw [← Real.rpow_sub hT'_pos]; norm_num
    have hT'_sqrt : T' ^ (1 / 2 : ℝ) ≤ 2 * T ^ (1 / 2 : ℝ) := by
      calc T' ^ (1 / 2 : ℝ) ≤ (2 * T) ^ (1 / 2 : ℝ) :=
            Real.rpow_le_rpow hT'_pos.le (by linarith) (by norm_num)
        _ = (2 : ℝ) ^ (1 / 2 : ℝ) * T ^ (1 / 2 : ℝ) := Real.mul_rpow zero_le_two hT_pos.le
        _ ≤ 2 * T ^ (1 / 2 : ℝ) := by
            gcongr; exact (Real.rpow_le_rpow_of_exponent_le one_le_two (by norm_num)).trans_eq
              (Real.rpow_one 2)
    calc T' ^ (c + 1 / 2) * ∑' n : ℕ, f n
        ≤ (Real.exp 1 * T' ^ (3 / 2 : ℝ)) *
            ((1 / a_ξ) * ((2 * A₁ + 2 * A₂ + 4 * A₃) * (Real.log T) ^ 2 / T')) := by
          rw [hTc_eq]; exact mul_le_mul_of_nonneg_left hf_tsum_le (by positivity)
      _ = (Real.exp 1 / a_ξ) * (2 * A₁ + 2 * A₂ + 4 * A₃) *
            (T' ^ (3 / 2 : ℝ) / T') * (Real.log T) ^ 2 := by ring
      _ ≤ (Real.exp 1 / a_ξ) * (2 * A₁ + 2 * A₂ + 4 * A₃) *
            (2 * T ^ (1 / 2 : ℝ)) * (Real.log T) ^ 2 := by rw [hT'_half]; gcongr
      _ = C₂ * T ^ (1 / 2 : ℝ) * (Real.log T) ^ 2 := by dsimp only [C₂]; ring
      _ ≤ (C₁ + C₂ + 1) * T ^ (1 / 2 : ℝ) * (Real.log T) ^ 2 := by
          have h1 : C₂ ≤ C₁ + C₂ + 1 := by linarith
          gcongr

private lemma norm_right_edge_low_le {ξ : ℝ} (hξ : 0 < ξ) :
    ∃ C : ℝ, 0 < C ∧ ∀ t₀ : ℝ, t₀ ∈ Set.Icc (1 / 2 : ℝ) 1 →
      ∀ T T' : ℝ, 100 ≤ T → T ≤ T' → T' ≤ T + 1 →
        let c : ℝ := 1 + 1 / Real.log T'
        ‖((2 * Real.pi : ℝ) : ℂ)⁻¹ *
            ∫ t in t₀..1, twistIntegrand ξ ((c : ℂ) + (t : ℂ) * I)‖ ≤
          C * T ^ (1 / 2 : ℝ) * (Real.log T) ^ 2 := by
  obtain ⟨C_Λ, hC_Λ, hΛ⟩ := exists_sum_vonMangoldt_rpow_le
  have hcomp_X : IsCompact (Set.Icc (1 : ℝ) 2 ×ˢ Set.Icc (1 / 2 : ℝ) 1) :=
    isCompact_Icc.prod isCompact_Icc
  have hcont_X : ContinuousOn
      (fun p : ℝ × ℝ ↦ RiemannZeta.functionalFactor (1 - ((p.1 : ℂ) + (p.2 : ℂ) * I)))
      (Set.Icc (1 : ℝ) 2 ×ˢ Set.Icc (1 / 2 : ℝ) 1) := fun p hp ↦ by
    have han := analyticAt_functionalFactor_one_sub_of_im_pos (s := (p.1 : ℂ) + (p.2 : ℂ) * I)
      (by simp only [add_im, ofReal_im, mul_im, I_re, mul_zero, ofReal_re, I_im, mul_one,
        zero_add, add_zero]; linarith [hp.2.1])
    have hmap : Continuous fun r : ℝ × ℝ ↦ (r.1 : ℂ) + (r.2 : ℂ) * I := by fun_prop
    exact (han.continuousAt.comp_of_eq hmap.continuousAt rfl).continuousWithinAt
  obtain ⟨M_X₀, hM_X₀⟩ := hcomp_X.exists_bound_of_continuousOn hcont_X
  set M_X : ℝ := max M_X₀ 1
  set M_ξ : ℝ := max (ξ⁻¹) (ξ ^ (-2 : ℝ))
  have hM_ξ_pos : 0 < M_ξ := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  set C_lo : ℝ := (2 * Real.pi)⁻¹ * (M_ξ * M_X * (2 * C_Λ))
  refine ⟨C_lo, by positivity, fun t₀ ht₀ T T' hT hTlo hThi ↦ ?_⟩
  obtain ⟨hlogT_gt1, _, hlogT'_le, hc1, hc2⟩ := log_and_abscissa_bounds hT hTlo hThi
  set c : ℝ := 1 + 1 / Real.log T'
  obtain ⟨_, hΛ_bd⟩ := hΛ c hc1 hc2
  have hΛ_bd' : ∑' n : ℕ, (Λ n : ℝ) / (n : ℝ) ^ c ≤ C_Λ * Real.log T' := by
    have hsub : c - 1 = 1 / Real.log T' := by dsimp only [c]; ring
    rwa [hsub, one_div, div_inv_eq_mul] at hΛ_bd
  have hξ_c : ξ ^ (-c) ≤ M_ξ := by
    rcases le_total ξ 1 with hξ1 | hξ1
    · exact (Real.rpow_le_rpow_of_exponent_ge hξ hξ1 (by linarith)).trans (le_max_right _ _)
    · exact (Real.rpow_le_rpow_of_exponent_le hξ1 (by linarith)).trans
        ((Real.rpow_neg_one ξ).le.trans (le_max_left _ _))
  have hpt : ∀ t ∈ Set.uIoc t₀ 1,
      ‖twistIntegrand ξ ((c : ℂ) + (t : ℂ) * I)‖ ≤ M_ξ * M_X * (C_Λ * Real.log T') := by
    intro t ht
    rw [Set.uIoc_of_le ht₀.2] at ht
    set s : ℂ := (c : ℂ) + (t : ℂ) * I
    have hs_re : 1 < s.re := by simp [s, hc1]
    have hL_eq : -logDeriv riemannZeta s = LSeries (fun n ↦ (Λ n : ℂ)) s := by
      have h := ArithmeticFunction.LSeries_vonMangoldt_eq_deriv_riemannZeta_div hs_re
      rw [logDeriv_apply, ← neg_div]; simpa only [LSeries] using h.symm
    have hLsum_s : LSeriesSummable (fun n ↦ (Λ n : ℂ)) s := by
      have h := ArithmeticFunction.LSeriesSummable_vonMangoldt hs_re
      simpa only [LSeriesSummable, LSeries.term] using h
    have hlog_bd : ‖logDeriv riemannZeta s‖ ≤ C_Λ * Real.log T' := by
      rw [← norm_neg, hL_eq]
      calc ‖LSeries (fun n ↦ (Λ n : ℂ)) s‖
          ≤ ∑' n : ℕ, ‖LSeries.term (fun k ↦ (Λ k : ℂ)) s n‖ :=
            norm_tsum_le_tsum_norm hLsum_s.norm
        _ = ∑' n : ℕ, (Λ n : ℝ) / (n : ℝ) ^ c := by
            congr 1 with n; rw [LSeries.norm_term_eq]
            rcases eq_or_ne n 0 with rfl | hn
            · simp [ArithmeticFunction.map_zero]
            · simp only [hn, ↓reduceIte, Complex.norm_real, Real.norm_eq_abs,
                abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg, s, add_re, ofReal_re,
                mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self, add_zero]
        _ ≤ C_Λ * Real.log T' := hΛ_bd'
    have hpow_bd : ‖(ξ : ℂ) ^ (-s)‖ ≤ M_ξ := by
      rw [Complex.norm_cpow_eq_rpow_re_of_pos hξ]
      have hre : (-s).re = -c := by simp [s]
      rwa [hre]
    have hX_bd : ‖RiemannZeta.functionalFactor (1 - s)‖ ≤ M_X :=
      (hM_X₀ (c, t) ⟨⟨hc1.le, hc2.le⟩, ⟨by linarith [ht₀.1, ht.1], ht.2⟩⟩).trans (le_max_left _ _)
    rw [twistIntegrand_def, norm_mul, norm_mul]
    calc ‖logDeriv riemannZeta s‖ * ‖(ξ : ℂ) ^ (-s)‖ * ‖RiemannZeta.functionalFactor (1 - s)‖
        ≤ (C_Λ * Real.log T') * M_ξ * M_X := by gcongr
      _ = M_ξ * M_X * (C_Λ * Real.log T') := by ring
  have hint_norm := intervalIntegral.norm_integral_le_of_norm_le_const hpt
  have hlen : |1 - t₀| ≤ 1 := by rw [abs_of_nonneg (sub_nonneg.mpr ht₀.2)]; linarith [ht₀.1]
  have hnorm_2pi : ‖((2 * Real.pi : ℝ) : ℂ)⁻¹‖ = (2 * Real.pi)⁻¹ := by
    rw [norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
  have h1_le_sqrt : (1 : ℝ) ≤ T ^ (1 / 2 : ℝ) := Real.one_le_rpow (by linarith) (by norm_num)
  have hlog_sq : Real.log T' ≤ 2 * T ^ (1 / 2 : ℝ) * (Real.log T) ^ 2 := by
    have h1 : Real.log T ≤ (Real.log T) ^ 2 := by
      rw [sq]; exact le_mul_of_one_le_right (by positivity) hlogT_gt1.le
    calc Real.log T' ≤ 2 * Real.log T := hlogT'_le
      _ ≤ 2 * (Real.log T) ^ 2 := by linarith
      _ ≤ 2 * (T ^ (1 / 2 : ℝ) * (Real.log T) ^ 2) :=
          mul_le_mul_of_nonneg_left (le_mul_of_one_le_left (sq_nonneg _) h1_le_sqrt) (by norm_num)
      _ = 2 * T ^ (1 / 2 : ℝ) * (Real.log T) ^ 2 := by ring
  dsimp only
  rw [norm_mul, hnorm_2pi]
  calc (2 * Real.pi)⁻¹ * ‖∫ t in t₀..1, twistIntegrand ξ ((c : ℂ) + (t : ℂ) * I)‖
      ≤ (2 * Real.pi)⁻¹ * (M_ξ * M_X * (C_Λ * Real.log T') * |1 - t₀|) := by gcongr
    _ ≤ (2 * Real.pi)⁻¹ * (M_ξ * M_X * (C_Λ * (2 * T ^ (1 / 2 : ℝ) * (Real.log T) ^ 2)) * 1) := by
        gcongr
    _ = C_lo * T ^ (1 / 2 : ℝ) * (Real.log T) ^ 2 := by dsimp only [C_lo]; ring

private lemma right_edge_hi_eq_tsum_gonek {ξ c T' : ℝ} (hξ : 0 < ξ)
    (hc1 : 1 < c) (hc2 : c < 2) (hT'1 : 1 ≤ T')
    (hsum_Λ : Summable fun n : ℕ ↦ (Λ n : ℝ) / (n : ℝ) ^ c) :
    Summable (fun n : ℕ ↦
      (Λ n : ℂ) * (if n = 0 then 0 else RiemannZeta.gonekIntegral ((n : ℝ) * ξ) c T')) ∧
    -((2 * Real.pi : ℝ) : ℂ)⁻¹ *
        (∫ t in (1 : ℝ)..T', twistIntegrand ξ ((c : ℂ) + (t : ℂ) * I)) =
      ∑' n : ℕ, (Λ n : ℂ) *
        (if n = 0 then 0 else RiemannZeta.gonekIntegral ((n : ℝ) * ξ) c T') := by
  obtain ⟨C_X, hC_X, hX⟩ := RiemannZeta.exists_norm_functionalFactor_one_sub_le 1 2
  have hT'_pos : 0 < T' := by linarith
  let G : ℕ → ℝ → ℂ := fun n t ↦
    if n = 0 then 0 else
      (Λ n : ℂ) * (((n : ℝ) * ξ : ℝ) : ℂ) ^ (-((c : ℂ) + (t : ℂ) * I)) *
        RiemannZeta.functionalFactor (1 - ((c : ℂ) + (t : ℂ) * I))
  have hG_sum_eq : ∀ t : ℝ,
      ∑' n : ℕ, G n t = -twistIntegrand ξ ((c : ℂ) + (t : ℂ) * I) := fun t ↦ by
    set s : ℂ := (c : ℂ) + (t : ℂ) * I
    have hs_re : 1 < s.re := by simp [s, hc1]
    have hLsum_s : LSeriesSummable (fun n ↦ (Λ n : ℂ)) s := by
      have h := ArithmeticFunction.LSeriesSummable_vonMangoldt hs_re
      simpa only [LSeriesSummable, LSeries.term] using h
    have hL_eq : LSeries (fun n ↦ (Λ n : ℂ)) s = -logDeriv riemannZeta s := by
      have h := ArithmeticFunction.LSeries_vonMangoldt_eq_deriv_riemannZeta_div hs_re
      rw [logDeriv_apply, ← neg_div]; simpa only [LSeries] using h
    have hterm_eq : ∀ n : ℕ, G n t = LSeries.term (fun k ↦ (Λ k : ℂ)) s n *
        ((ξ : ℂ) ^ (-s) * RiemannZeta.functionalFactor (1 - s)) := fun n ↦ by
      rcases eq_or_ne n 0 with rfl | hn
      · simp [G, LSeries.term]
      · simp only [G, hn, ↓reduceIte, LSeries.term_of_ne_zero hn]
        have hmul : (((n : ℝ) * ξ : ℝ) : ℂ) ^ (-s) = (n : ℂ) ^ (-s) * (ξ : ℂ) ^ (-s) := by
          have h1 := Complex.mul_cpow_ofReal_nonneg (Nat.cast_nonneg n) hξ.le (-s)
          push_cast at h1 ⊢; exact h1
        change (Λ n : ℂ) * (((n : ℝ) * ξ : ℝ) : ℂ) ^ (-s) * RiemannZeta.functionalFactor (1 - s) =
          (Λ n : ℂ) * ((n : ℂ) ^ s)⁻¹ * ((ξ : ℂ) ^ (-s) * RiemannZeta.functionalFactor (1 - s))
        rw [hmul, ← Complex.cpow_neg]; ring
    simp_rw [hterm_eq]
    rw [hLsum_s.tsum_mul_right, ← LSeries, hL_eq, twistIntegrand_def]; ring
  have hG_int : ∀ n : ℕ, Integrable (G n) (volume.restrict (Set.Ioc 1 T')) := fun n ↦ by
    rcases eq_or_ne n 0 with rfl | hn
    · simp only [G, ↓reduceIte]; exact integrable_zero _ _ _
    · have hcont : ContinuousOn (G n) (Set.Icc 1 T') := fun t ht ↦ by
        have ht_pos : 0 < t := by linarith [ht.1]
        have hmap : Continuous fun y : ℝ ↦ (c : ℂ) + (y : ℂ) * I := by fun_prop
        have hpow_an : AnalyticAt ℂ (fun z : ℂ ↦ (((n : ℝ) * ξ : ℝ) : ℂ) ^ (-z))
            ((c : ℂ) + (t : ℂ) * I) :=
          (Differentiable.const_cpow differentiable_id.neg
            (Or.inl (ofReal_ne_zero.mpr (by positivity : (n : ℝ) * ξ ≠ 0)))).analyticAt _
        have hff_an := analyticAt_functionalFactor_one_sub_of_im_pos
          (s := (c : ℂ) + (t : ℂ) * I) (by simpa using ht_pos)
        have hG_fn : G n = fun y : ℝ ↦
            (Λ n : ℂ) * (((n : ℝ) * ξ : ℝ) : ℂ) ^ (-((c : ℂ) + (y : ℂ) * I)) *
              RiemannZeta.functionalFactor (1 - ((c : ℂ) + (y : ℂ) * I)) := by
          ext y; simp [G, hn]
        rw [hG_fn]
        exact ((continuousAt_const.mul hpow_an.continuousAt).mul hff_an.continuousAt).comp_of_eq
          hmap.continuousAt rfl |>.continuousWithinAt
      exact hcont.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
  set M_X_hi : ℝ := C_X * T' ^ (c - 1 / 2)
  have hG_norm_sum : Summable fun n : ℕ ↦ ∫ t in Set.Ioc 1 T', ‖G n t‖ := by
    have hbd : ∀ n : ℕ, 0 ≤ ∫ t in Set.Ioc 1 T', ‖G n t‖ ∧
        ∫ t in Set.Ioc 1 T', ‖G n t‖ ≤
          (T' * ξ ^ (-c) * M_X_hi) * ((Λ n : ℝ) / (n : ℝ) ^ c) := fun n ↦ by
      refine ⟨integral_nonneg fun _ ↦ norm_nonneg _, ?_⟩
      rcases eq_or_ne n 0 with rfl | hn
      · simp [G, ArithmeticFunction.map_zero]
      · have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
        have hpt : ∀ t ∈ Set.Ioc 1 T',
            ‖G n t‖ ≤ (ξ ^ (-c) * M_X_hi) * ((Λ n : ℝ) / (n : ℝ) ^ c) := fun t ht ↦ by
          simp only [G, hn, ↓reduceIte, norm_mul]
          have ht_ge1 : 1 ≤ |t| := by rw [abs_of_pos (by linarith [ht.1])]; exact ht.1.le
          have hX_t : ‖RiemannZeta.functionalFactor (1 - ((c : ℂ) + (t : ℂ) * I))‖ ≤ M_X_hi := by
            have h1 := hX c ⟨hc1.le, hc2.le⟩ t ht_ge1
            rw [abs_of_pos (by linarith [ht.1])] at h1
            exact h1.trans (mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow (by linarith [ht.1]) ht.2 (by linarith)) hC_X.le)
          have hpow_n : ‖(((n : ℝ) * ξ : ℝ) : ℂ) ^ (-((c : ℂ) + (t : ℂ) * I))‖ =
              (n : ℝ) ^ (-c) * ξ ^ (-c) := by
            rw [Complex.norm_cpow_eq_rpow_re_of_pos (by positivity)]
            have hre : (-((c : ℂ) + (t : ℂ) * I)).re = -c := by simp
            rw [hre, Real.mul_rpow hn_pos.le hξ.le]
          rw [hpow_n, Complex.norm_real, Real.norm_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
          calc Λ n * ((n : ℝ) ^ (-c) * ξ ^ (-c)) *
                ‖RiemannZeta.functionalFactor (1 - ((c : ℂ) + (t : ℂ) * I))‖
              ≤ Λ n * ((n : ℝ) ^ (-c) * ξ ^ (-c)) * M_X_hi := by gcongr
            _ = (ξ ^ (-c) * M_X_hi) * ((Λ n : ℝ) / (n : ℝ) ^ c) := by
                rw [Real.rpow_neg hn_pos.le, div_eq_mul_inv]; ring
        calc ∫ t in Set.Ioc 1 T', ‖G n t‖
            ≤ ∫ _ in Set.Ioc 1 T', ((ξ ^ (-c) * M_X_hi) * ((Λ n : ℝ) / (n : ℝ) ^ c)) :=
              setIntegral_mono_on (hG_int n).norm
                (continuousOn_const.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self)
                measurableSet_Ioc hpt
          _ = (T' - 1) * ((ξ ^ (-c) * M_X_hi) * ((Λ n : ℝ) / (n : ℝ) ^ c)) := by
              rw [setIntegral_const, smul_eq_mul, Real.volume_real_Ioc_of_le hT'1]
          _ ≤ (T' * ξ ^ (-c) * M_X_hi) * ((Λ n : ℝ) / (n : ℝ) ^ c) := by
              rw [show (T' * ξ ^ (-c) * M_X_hi) * ((Λ n : ℝ) / (n : ℝ) ^ c) =
                  T' * ((ξ ^ (-c) * M_X_hi) * ((Λ n : ℝ) / (n : ℝ) ^ c)) by ring]
              refine mul_le_mul_of_nonneg_right (by linarith) ?_
              have hΛn := ArithmeticFunction.vonMangoldt_nonneg (n := n)
              have hMX : 0 ≤ M_X_hi := mul_nonneg hC_X.le (Real.rpow_nonneg hT'_pos.le _)
              positivity
    exact Summable.of_nonneg_of_le (fun n ↦ (hbd n).1) (fun n ↦ (hbd n).2) (hsum_Λ.mul_left _)
  have htsum_int :
      ∑' n : ℕ, (∫ t in (1 : ℝ)..T', G n t) =
        - ∫ t in (1 : ℝ)..T', twistIntegrand ξ ((c : ℂ) + (t : ℂ) * I) := by
    have h1 := integral_tsum_of_summable_integral_norm hG_int hG_norm_sum
    have hcongr : ∀ n : ℕ, (∫ t in Set.Ioc 1 T', G n t) = ∫ t in (1 : ℝ)..T', G n t := fun n ↦
      (intervalIntegral.integral_of_le hT'1).symm
    simp_rw [hcongr] at h1
    rw [h1, ← intervalIntegral.integral_of_le hT'1, ← intervalIntegral.integral_neg]
    exact intervalIntegral.integral_congr fun t _ ↦ hG_sum_eq t
  have hG_sum_summable : Summable (fun n : ℕ ↦ ∫ t in (1 : ℝ)..T', G n t) :=
    (hasSum_integral_of_summable_integral_norm hG_int hG_norm_sum).summable.congr fun n ↦
      (intervalIntegral.integral_of_le hT'1).symm
  have hgonek_id : ∀ n : ℕ,
      ((2 * Real.pi : ℝ) : ℂ)⁻¹ * (∫ t in (1 : ℝ)..T', G n t) =
        (Λ n : ℂ) * (if n = 0 then 0 else RiemannZeta.gonekIntegral ((n : ℝ) * ξ) c T') :=
    fun n ↦ by
    rcases eq_or_ne n 0 with rfl | hn
    · simp [G]
    · have hcongr : ∫ t in (1 : ℝ)..T', G n t =
          (Λ n : ℂ) * ∫ t in (1 : ℝ)..T',
            (((n : ℝ) * ξ : ℝ) : ℂ) ^ (-((c : ℂ) + (t : ℂ) * I)) *
              RiemannZeta.functionalFactor (1 - ((c : ℂ) + (t : ℂ) * I)) := by
        rw [← intervalIntegral.integral_const_mul]
        exact intervalIntegral.integral_congr fun t _ ↦ by simp only [G, hn, ↓reduceIte, mul_assoc]
      rw [hcongr, ite_eq_right hn, RiemannZeta.gonekIntegral_def]; ring
  refine ⟨?_, ?_⟩
  · simp_rw [← hgonek_id]; exact hG_sum_summable.mul_left _
  · rw [neg_mul, ← mul_neg, ← htsum_int, ← tsum_mul_left]; exact tsum_congr hgonek_id

private lemma exists_norm_right_edge_hi_sub_prime_le {ξ : ℝ} (hξ : 0 < ξ) :
    ∃ C : ℝ, 0 < C ∧ ∀ c T' : ℝ, 1 < c → c < 2 → 2 ≤ T' →
      Summable (fun n : ℕ ↦ (Λ n : ℝ) / (n : ℝ) ^ c) →
      ‖((2 * Real.pi : ℝ) : ℂ)⁻¹ *
          (∫ t in (1 : ℝ)..T', twistIntegrand ξ ((c : ℂ) + (t : ℂ) * I)) +
        ∑ n ∈ Finset.Icc 1 ⌊T' / (2 * Real.pi * ξ)⌋₊,
          (Λ n : ℂ) * Complex.exp (-2 * Real.pi * I * ((n : ℝ) * ξ : ℂ))‖ ≤
        C * (T' ^ (c - 1 / 2) * (∑' n : ℕ, (Λ n : ℝ) / (n : ℝ) ^ c) +
          T' ^ (c + 1 / 2) * ∑' n : ℕ,
            if 2 ≤ n then (Λ n : ℝ) / (n : ℝ) ^ c /
              (|T' - 2 * Real.pi * ((n : ℝ) * ξ)| + Real.sqrt T') else 0) := by
  obtain ⟨C_G, hC_G, hG⟩ := RiemannZeta.exists_norm_gonekIntegral_sub_le
  set M_ξ : ℝ := max (ξ⁻¹) (ξ ^ (-2 : ℝ))
  have hM_ξ_pos : 0 < M_ξ := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  refine ⟨C_G * M_ξ, by positivity, fun c T' hc1 hc2 hT'2 hsum_Λ ↦ ?_⟩
  have hT'_pos : 0 < T' := by linarith
  have hξ_c : ξ ^ (-c) ≤ M_ξ := by
    rcases le_total ξ 1 with hξ1 | hξ1
    · exact (Real.rpow_le_rpow_of_exponent_ge hξ hξ1 (by linarith)).trans (le_max_right _ _)
    · exact (Real.rpow_le_rpow_of_exponent_le hξ1 (by linarith)).trans
        ((Real.rpow_neg_one ξ).le.trans (le_max_left _ _))
  obtain ⟨hgonek_sum, hright_hi_eq⟩ :=
    right_edge_hi_eq_tsum_gonek hξ hc1 hc2 (by linarith : 1 ≤ T') hsum_Λ
  let M_p : ℕ → ℂ := fun n ↦
    if n = 0 then 0 else
      if (n : ℝ) * ξ ≤ T' / (2 * Real.pi) then
        Complex.exp (-2 * Real.pi * I * ((n : ℝ) * ξ : ℂ))
      else 0
  have hMp_out : ∀ n ∉ Finset.Icc 1 ⌊T' / (2 * Real.pi * ξ)⌋₊, (Λ n : ℂ) * M_p n = 0 := by
    intro n hn
    rw [Finset.mem_Icc] at hn
    rcases eq_or_ne n 0 with rfl | hn0
    · simp [M_p]
    · have hgt : ¬ ((n : ℝ) * ξ ≤ T' / (2 * Real.pi)) := fun hle ↦ hn
        ⟨Nat.pos_of_ne_zero hn0, Nat.le_floor ((le_div_iff₀ (by positivity)).mpr
          (by linarith [(le_div_iff₀ (by positivity)).mp hle]))⟩
      simp [M_p, hn0, hgt]
  have hMp_sum : Summable (fun n : ℕ ↦ (Λ n : ℂ) * M_p n) := summable_of_ne_finset_zero hMp_out
  have hMp_sum_eq :
      ∑ n ∈ Finset.Icc 1 ⌊T' / (2 * Real.pi * ξ)⌋₊,
          (Λ n : ℂ) * Complex.exp (-2 * Real.pi * I * ((n : ℝ) * ξ : ℂ)) =
        ∑' n : ℕ, (Λ n : ℂ) * M_p n := by
    rw [tsum_eq_sum hMp_out]
    refine Finset.sum_congr rfl fun n hn ↦ ?_
    rw [Finset.mem_Icc] at hn
    have hn0 : n ≠ 0 := by omega
    have hle : (n : ℝ) * ξ ≤ T' / (2 * Real.pi) := by
      have hfl := (Nat.le_floor_iff (by positivity)).mp hn.2
      rw [le_div_iff₀ (by positivity)] at hfl ⊢; linarith
    simp [M_p, hn0, hle]
  let E₁ : ℕ → ℝ := fun n ↦ C_G * M_ξ * T' ^ (c - 1 / 2) * ((Λ n : ℝ) / (n : ℝ) ^ c)
  let E₂ : ℕ → ℝ := fun n ↦
    C_G * M_ξ * (T' ^ (c + 1 / 2) * (if 2 ≤ n then (Λ n : ℝ) / (n : ℝ) ^ c /
      (|T' - 2 * Real.pi * ((n : ℝ) * ξ)| + Real.sqrt T') else 0))
  have hE₁_sum : Summable E₁ := hsum_Λ.mul_left _
  have hE₂_sum : Summable E₂ := by
    have hsqrt_pos : 0 < Real.sqrt T' := Real.sqrt_pos.mpr hT'_pos
    refine Summable.of_nonneg_of_le (fun n ↦ by dsimp only [E₂]; split_ifs <;> positivity)
      (fun n ↦ ?_) (hsum_Λ.mul_left (C_G * M_ξ * (T' ^ (c + 1 / 2) / Real.sqrt T')))
    dsimp only [E₂]; split_ifs with hn
    · have hdiv := div_le_div_of_nonneg_left (Real.rpow_nonneg hT'_pos.le (c + 1 / 2)) hsqrt_pos
        (le_add_of_nonneg_left (abs_nonneg (T' - 2 * Real.pi * ((n : ℝ) * ξ))))
      have hΛn_nn : 0 ≤ (Λ n : ℝ) / (n : ℝ) ^ c :=
        div_nonneg ArithmeticFunction.vonMangoldt_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) _)
      calc C_G * M_ξ * (T' ^ (c + 1 / 2) * ((Λ n : ℝ) / (n : ℝ) ^ c /
              (|T' - 2 * Real.pi * ((n : ℝ) * ξ)| + Real.sqrt T')))
          = C_G * M_ξ * (T' ^ (c + 1 / 2) /
              (|T' - 2 * Real.pi * ((n : ℝ) * ξ)| + Real.sqrt T')) *
              ((Λ n : ℝ) / (n : ℝ) ^ c) := by ring
        _ ≤ C_G * M_ξ * (T' ^ (c + 1 / 2) / Real.sqrt T') * ((Λ n : ℝ) / (n : ℝ) ^ c) := by gcongr
    · rw [mul_zero, mul_zero]
      exact mul_nonneg (by positivity)
        (div_nonneg ArithmeticFunction.vonMangoldt_nonneg
          (Real.rpow_nonneg (Nat.cast_nonneg n) _))
  have hE_pt : ∀ n : ℕ,
      ‖(Λ n : ℂ) * M_p n -
        (Λ n : ℂ) * (if n = 0 then 0 else RiemannZeta.gonekIntegral ((n : ℝ) * ξ) c T')‖ ≤
        E₁ n + E₂ n := fun n ↦ by
    rcases lt_or_ge n 2 with hn2 | hn2
    · have hΛ0 : Λ n = 0 := by
        interval_cases n <;>
          [exact ArithmeticFunction.map_zero; exact ArithmeticFunction.vonMangoldt_apply_one]
      have h1 : 0 ≤ E₁ n := by dsimp only [E₁]; positivity
      have h2 : 0 ≤ E₂ n := by dsimp only [E₂]; split_ifs <;> positivity
      simp [hΛ0]; linarith
    · have hn0 : n ≠ 0 := by omega
      have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
      have hsub : (Λ n : ℂ) * M_p n -
          (Λ n : ℂ) * (if n = 0 then 0 else RiemannZeta.gonekIntegral ((n : ℝ) * ξ) c T') =
          -(Λ n : ℂ) * (RiemannZeta.gonekIntegral ((n : ℝ) * ξ) c T' -
            (if (n : ℝ) * ξ ≤ T' / (2 * Real.pi) then
              Complex.exp (-2 * Real.pi * I * ((n : ℝ) * ξ : ℂ)) else 0)) := by
        simp only [M_p, hn0, ↓reduceIte]; ring
      rw [hsub, norm_mul, norm_neg, Complex.norm_real,
        Real.norm_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
      have hG_n := hG c T' ((n : ℝ) * ξ) (by linarith) hc2.le (by linarith) (by positivity)
      push_cast at hG_n
      have hr_pow : ((n : ℝ) * ξ) ^ (-c) ≤ M_ξ / (n : ℝ) ^ c := by
        rw [Real.mul_rpow hn_pos.le hξ.le, Real.rpow_neg hn_pos.le, div_eq_mul_inv,
          mul_comm M_ξ _]
        exact mul_le_mul_of_nonneg_left hξ_c (inv_nonneg.mpr (Real.rpow_nonneg hn_pos.le _))
      set D := |T' - 2 * Real.pi * ((n : ℝ) * ξ)| + Real.sqrt T'
      have hfac_nn : 0 ≤ T' ^ (c - 1 / 2) + T' ^ (c + 1 / 2) / D := by positivity
      have hG_le : ‖RiemannZeta.gonekIntegral ((n : ℝ) * ξ) c T' -
          (if (n : ℝ) * ξ ≤ T' / (2 * Real.pi) then
            Complex.exp (-2 * Real.pi * I * ((n : ℝ) * ξ : ℂ)) else 0)‖ ≤
          C_G * M_ξ / (n : ℝ) ^ c * (T' ^ (c - 1 / 2) + T' ^ (c + 1 / 2) / D) := by
        calc _ ≤ C_G * ((n : ℝ) * ξ) ^ (-c) * (T' ^ (c - 1 / 2) + T' ^ (c + 1 / 2) / D) := hG_n
          _ ≤ C_G * (M_ξ / (n : ℝ) ^ c) * (T' ^ (c - 1 / 2) + T' ^ (c + 1 / 2) / D) := by gcongr
          _ = C_G * M_ξ / (n : ℝ) ^ c * (T' ^ (c - 1 / 2) + T' ^ (c + 1 / 2) / D) := by ring
      have hE_eq : (Λ n : ℝ) *
          (C_G * M_ξ / (n : ℝ) ^ c * (T' ^ (c - 1 / 2) + T' ^ (c + 1 / 2) / D)) =
          E₁ n + E₂ n := by dsimp only [E₁, E₂, D]; rw [ite_eq_left hn2]; ring
      exact (mul_le_mul_of_nonneg_left hG_le ArithmeticFunction.vonMangoldt_nonneg).trans_eq hE_eq
  have heq :
      ((2 * Real.pi : ℝ) : ℂ)⁻¹ *
          (∫ t in (1 : ℝ)..T', twistIntegrand ξ ((c : ℂ) + (t : ℂ) * I)) +
        ∑ n ∈ Finset.Icc 1 ⌊T' / (2 * Real.pi * ξ)⌋₊,
          (Λ n : ℂ) * Complex.exp (-2 * Real.pi * I * ((n : ℝ) * ξ : ℂ)) =
        ∑' n : ℕ, ((Λ n : ℂ) * M_p n -
          (Λ n : ℂ) * (if n = 0 then 0 else RiemannZeta.gonekIntegral ((n : ℝ) * ξ) c T')) := by
    have h1 : ((2 * Real.pi : ℝ) : ℂ)⁻¹ *
          (∫ t in (1 : ℝ)..T', twistIntegrand ξ ((c : ℂ) + (t : ℂ) * I)) =
        - (-((2 * Real.pi : ℝ) : ℂ)⁻¹ *
          (∫ t in (1 : ℝ)..T', twistIntegrand ξ ((c : ℂ) + (t : ℂ) * I))) := by ring
    rw [h1, hright_hi_eq, hMp_sum_eq, add_comm, ← sub_eq_add_neg, ← hMp_sum.tsum_sub hgonek_sum]
  have hnorm_sum : Summable (fun n : ℕ ↦
      ‖(Λ n : ℂ) * M_p n -
        (Λ n : ℂ) * (if n = 0 then 0 else RiemannZeta.gonekIntegral ((n : ℝ) * ξ) c T')‖) :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hE_pt (hE₁_sum.add hE₂_sum)
  rw [heq]
  calc ‖∑' n : ℕ, _‖ ≤ ∑' n : ℕ, ‖_‖ := norm_tsum_le_tsum_norm hnorm_sum
    _ ≤ ∑' n : ℕ, (E₁ n + E₂ n) := hnorm_sum.tsum_le_tsum hE_pt (hE₁_sum.add hE₂_sum)
    _ = (∑' n : ℕ, E₁ n) + (∑' n : ℕ, E₂ n) := hE₁_sum.tsum_add hE₂_sum
    _ = C_G * M_ξ * (T' ^ (c - 1 / 2) * (∑' n : ℕ, (Λ n : ℝ) / (n : ℝ) ^ c) +
          T' ^ (c + 1 / 2) * ∑' n : ℕ,
            if 2 ≤ n then (Λ n : ℝ) / (n : ℝ) ^ c /
              (|T' - 2 * Real.pi * ((n : ℝ) * ξ)| + Real.sqrt T') else 0) := by
        simp only [E₁, E₂, tsum_mul_left]; ring

/-- Quantitative evaluation and `O_ξ(T^(1/2) * (log T)^2)` error bound for the right vertical
edge integral `((2π)⁻¹ : ℂ) * ∫ t in t₀..T', twistIntegrand ξ (c + i t)` plus the twisted
von Mangoldt prime sum over `1 ≤ n ≤ T' / (2π ξ)`. -/
theorem norm_right_edge_sub_prime_le {ξ : ℝ} (hξ : 0 < ξ) :
    ∃ C : ℝ, 0 < C ∧ ∀ t₀ : ℝ, t₀ ∈ Set.Icc (1 / 2 : ℝ) 1 →
      ∀ T T' : ℝ, 100 ≤ T → T ≤ T' → T' ≤ T + 1 →
        let c : ℝ := 1 + 1 / Real.log T'
        ‖((2 * Real.pi : ℝ) : ℂ)⁻¹ *
            (∫ t in t₀..T', twistIntegrand ξ ((c : ℂ) + (t : ℂ) * I)) +
          ∑ n ∈ Finset.Icc 1 ⌊T' / (2 * Real.pi * ξ)⌋₊,
            (Λ n : ℂ) * Complex.exp (-2 * Real.pi * I * ((n : ℝ) * ξ : ℂ))‖ ≤
          C * T ^ (1 / 2 : ℝ) * (Real.log T) ^ 2 := by
  obtain ⟨C_Λ, hC_Λ, hΛ⟩ := exists_sum_vonMangoldt_rpow_le
  obtain ⟨C_lo, hC_lo, hlo⟩ := norm_right_edge_low_le hξ
  obtain ⟨C_hi, hC_hi, hhi⟩ := exists_norm_right_edge_hi_sub_prime_le hξ
  obtain ⟨C_tail, hC_tail, htail⟩ := norm_right_edge_tail_bound hξ hC_Λ hΛ
  set C_main : ℝ := C_hi * (4 * Real.exp 1 * C_Λ + C_tail)
  refine ⟨C_lo + C_main + 1, by positivity, fun t₀ ht₀ T T' hT hTlo hThi ↦ ?_⟩
  obtain ⟨hlogT_gt1, _, hlogT'_le, hc1, hc2⟩ := log_and_abscissa_bounds hT hTlo hThi
  set c : ℝ := 1 + 1 / Real.log T'
  have hT_pos : 0 < T := by linarith
  have hT'_pos : 0 < T' := by linarith
  obtain ⟨hsum_Λ, hΛ_bd⟩ := hΛ c hc1 hc2
  have hΛ_bd' : ∑' n : ℕ, (Λ n : ℝ) / (n : ℝ) ^ c ≤ C_Λ * Real.log T' := by
    have hsub : c - 1 = 1 / Real.log T' := by dsimp only [c]; ring
    rwa [hsub, one_div, div_inv_eq_mul] at hΛ_bd
  have hcont_on : ContinuousOn (fun t : ℝ ↦ twistIntegrand ξ ((c : ℂ) + (t : ℂ) * I))
      (Set.Icc t₀ T') := fun t ht ↦ by
    have ht_pos : 0 < t := by linarith [ht₀.1, ht.1]
    have hre1 : 1 < ((c : ℂ) + (t : ℂ) * I).re := by simp [hc1]
    have hs1 : (c : ℂ) + (t : ℂ) * I ≠ 1 := fun h ↦ by
      have := congrArg Complex.re h; simp at this; linarith
    have han := analyticAt_twistIntegrand hξ hs1 (riemannZeta_ne_zero_of_one_le_re hre1.le)
      (by simpa using ht_pos)
    have hmap : Continuous fun y : ℝ ↦ (c : ℂ) + (y : ℂ) * I := by fun_prop
    exact (han.continuousAt.comp_of_eq hmap.continuousAt rfl).continuousWithinAt
  have hint_split : ∫ t in t₀..T', twistIntegrand ξ ((c : ℂ) + (t : ℂ) * I) =
      (∫ t in t₀..1, twistIntegrand ξ ((c : ℂ) + (t : ℂ) * I)) +
      (∫ t in (1 : ℝ)..T', twistIntegrand ξ ((c : ℂ) + (t : ℂ) * I)) :=
    (intervalIntegral.integral_add_adjacent_intervals
      ((hcont_on.mono (Set.Icc_subset_Icc_right (by linarith))).intervalIntegrable_of_Icc ht₀.2)
      ((hcont_on.mono (Set.Icc_subset_Icc_left ht₀.2)).intervalIntegrable_of_Icc
        (by linarith))).symm
  have hlo_bd := hlo t₀ ht₀ T T' hT hTlo hThi
  have hT'_c_half : T' ^ (c - 1 / 2) = Real.exp 1 * T' ^ (1 / 2 : ℝ) := by
    dsimp only [c]
    rw [show (1 + 1 / Real.log T' - 1 / 2 : ℝ) = (1 / Real.log T') + (1 / 2 : ℝ) by ring,
      Real.rpow_add hT'_pos, Real.rpow_def_of_pos hT'_pos,
      mul_one_div_cancel (by linarith : Real.log T' ≠ 0)]
  have hT'_half : T' ^ (1 / 2 : ℝ) ≤ 2 * T ^ (1 / 2 : ℝ) := by
    calc T' ^ (1 / 2 : ℝ) ≤ (2 * T) ^ (1 / 2 : ℝ) :=
          Real.rpow_le_rpow hT'_pos.le (by linarith) (by norm_num)
      _ = (2 : ℝ) ^ (1 / 2 : ℝ) * T ^ (1 / 2 : ℝ) := Real.mul_rpow zero_le_two hT_pos.le
      _ ≤ 2 * T ^ (1 / 2 : ℝ) := by
          gcongr; exact (Real.rpow_le_rpow_of_exponent_le one_le_two (by norm_num)).trans_eq
            (Real.rpow_one 2)
  have hlogT'_le_sq : Real.log T' ≤ 2 * (Real.log T) ^ 2 := by
    have h1 : Real.log T ≤ (Real.log T) ^ 2 := by
      rw [sq]; exact le_mul_of_one_le_right (by positivity) hlogT_gt1.le
    linarith
  have hE₁_bd : T' ^ (c - 1 / 2) * (∑' n : ℕ, (Λ n : ℝ) / (n : ℝ) ^ c) ≤
      (4 * Real.exp 1 * C_Λ) * T ^ (1 / 2 : ℝ) * (Real.log T) ^ 2 := by
    calc T' ^ (c - 1 / 2) * ∑' n : ℕ, (Λ n : ℝ) / (n : ℝ) ^ c
        ≤ (Real.exp 1 * (2 * T ^ (1 / 2 : ℝ))) * (C_Λ * (2 * (Real.log T) ^ 2)) := by
          rw [hT'_c_half]; exact mul_le_mul (by gcongr) (hΛ_bd'.trans (by gcongr))
            (tsum_nonneg fun n ↦ div_nonneg ArithmeticFunction.vonMangoldt_nonneg
              (Real.rpow_nonneg (Nat.cast_nonneg n) _)) (by positivity)
      _ = (4 * Real.exp 1 * C_Λ) * T ^ (1 / 2 : ℝ) * (Real.log T) ^ 2 := by ring
  have htail_bd := htail T T' hT hTlo hThi
  dsimp only at hlo_bd htail_bd ⊢
  have hdiff_norm :
      ‖((2 * Real.pi : ℝ) : ℂ)⁻¹ *
          (∫ t in (1 : ℝ)..T', twistIntegrand ξ ((c : ℂ) + (t : ℂ) * I)) +
        ∑ n ∈ Finset.Icc 1 ⌊T' / (2 * Real.pi * ξ)⌋₊,
          (Λ n : ℂ) * Complex.exp (-2 * Real.pi * I * ((n : ℝ) * ξ : ℂ))‖ ≤
        C_main * T ^ (1 / 2 : ℝ) * (Real.log T) ^ 2 := by
    refine (hhi c T' hc1 hc2 (by linarith) hsum_Λ).trans ?_
    calc C_hi * _ ≤ C_hi * ((4 * Real.exp 1 * C_Λ) * T ^ (1 / 2 : ℝ) * (Real.log T) ^ 2 +
            C_tail * T ^ (1 / 2 : ℝ) * (Real.log T) ^ 2) :=
          mul_le_mul_of_nonneg_left (add_le_add hE₁_bd htail_bd) hC_hi.le
      _ = C_main * T ^ (1 / 2 : ℝ) * (Real.log T) ^ 2 := by dsimp only [C_main]; ring
  rw [hint_split, mul_add, add_assoc]
  calc ‖((2 * Real.pi : ℝ) : ℂ)⁻¹ * (∫ t in t₀..1, twistIntegrand ξ ((c : ℂ) + (t : ℂ) * I)) +
          (((2 * Real.pi : ℝ) : ℂ)⁻¹ *
            (∫ t in (1 : ℝ)..T', twistIntegrand ξ ((c : ℂ) + (t : ℂ) * I)) +
          ∑ n ∈ Finset.Icc 1 ⌊T' / (2 * Real.pi * ξ)⌋₊,
            (Λ n : ℂ) * Complex.exp (-2 * Real.pi * I * ((n : ℝ) * ξ : ℂ)))‖
      ≤ ‖((2 * Real.pi : ℝ) : ℂ)⁻¹ * (∫ t in t₀..1, twistIntegrand ξ ((c : ℂ) + (t : ℂ) * I))‖ +
          ‖((2 * Real.pi : ℝ) : ℂ)⁻¹ *
            (∫ t in (1 : ℝ)..T', twistIntegrand ξ ((c : ℂ) + (t : ℂ) * I)) +
          ∑ n ∈ Finset.Icc 1 ⌊T' / (2 * Real.pi * ξ)⌋₊,
            (Λ n : ℂ) * Complex.exp (-2 * Real.pi * I * ((n : ℝ) * ξ : ℂ))‖ := norm_add_le _ _
    _ ≤ C_lo * T ^ (1 / 2 : ℝ) * (Real.log T) ^ 2 +
          C_main * T ^ (1 / 2 : ℝ) * (Real.log T) ^ 2 := add_le_add hlo_bd hdiff_norm
    _ ≤ (C_lo + C_main + 1) * T ^ (1 / 2 : ℝ) * (Real.log T) ^ 2 := by
          nlinarith [Real.rpow_nonneg hT_pos.le (1 / 2 : ℝ), sq_nonneg (Real.log T)]

end Papers.arxiv_2303_09510
