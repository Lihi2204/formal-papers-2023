module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yoshimasa Matsuno, "Multiphase solutions
   and their reductions for a nonlocal nonlinear Schr\"odinger equation with focusing
   nonlinearity", arXiv:2302.05108 (v1), https://arxiv.org/abs/2302.05108v1. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2302_05108.ReductionHilbertBridge
public import Papers.arxiv_2302_05108.SolitonSpectral

import Mathlib.Analysis.Calculus.Deriv.Star

/-!
# Unconditional Hilbert Bridges for Rational `N`-Solitons (Propositions 4.2 and 4.4)

Evaluates both `matsunoHilbertPV` (`(1.1b)`) and the canonical `hilbertTransform`
(`-Complex.hilbertTransformPV`) on `(|u|^2)_x` for the focusing rational `N`-soliton solution
`(4.7)`, yielding unconditional verification of:

- **Proposition 4.2 (`(4.7)`–`(4.8)`)**: `nSolitonSol_solves_fNNLS` and
  `nSolitonSol_solves_fNNLS_hilbertTransform`.
- **Proposition 4.4 (`(4.25)`–`(4.28)`)**: `prop4_4_eq_4_28`, `prop4_4_eq_4_28_hilbertTransform`,
  `prop4_4_eigenvalue_system`, and `prop4_4_eigenvalue_system_hilbertTransform`.

## Source correspondence

- `preprintR.tex` (`arXiv:2302.05108v1`), Sections 4.2 and 4.5.
-/

namespace Papers.arxiv_2302_05108

open Complex Filter MeasureTheory Topology Matrix Finset

public section

noncomputable section

private lemma solitonTauFLogDeriv_complex_eq_ofReal {N : ℕ} [NeZero N] (S : SolitonParams N)
    (x t : ℝ) :
    deriv (fun w : ℂ ↦ solitonTauF S w (t : ℂ)) (x : ℂ) / solitonTauF S (x : ℂ) (t : ℂ) =
      deriv (fun y : ℝ ↦ solitonTauF S (y : ℂ) (t : ℂ)) x / solitonTauF S (x : ℂ) (t : ℂ) := by
  have hd : HasDerivAt (fun w : ℂ ↦ solitonTauF S w (t : ℂ))
      (deriv (fun w : ℂ ↦ solitonTauF S w (t : ℂ)) (x : ℂ)) (x : ℂ) := by
    have hpoly : (fun w : ℂ ↦ solitonTauF S w (t : ℂ)) = fun w ↦ (solitonTauPoly S t).eval w :=
      funext fun w ↦ (eval_solitonTauPoly S t w).symm
    rw [hpoly]; exact (solitonTauPoly S t).differentiable.differentiableAt.hasDerivAt
  rw [hd.comp_ofReal.deriv]

private lemma differentiableOn_solitonTauFLogDeriv {N : ℕ} [NeZero N] (S : SolitonParams N)
    (t : ℝ) :
    DifferentiableOn ℂ
      (fun z : ℂ ↦ deriv (fun w : ℂ ↦ solitonTauF S w (t : ℂ)) z / solitonTauF S z (t : ℂ))
      {z : ℂ | solitonTauF S z (t : ℂ) ≠ 0} := by
  have hF_diff : Differentiable ℂ (fun z : ℂ ↦ solitonTauF S z (t : ℂ)) := fun z ↦ by
    rw [show (fun w : ℂ ↦ solitonTauF S w (t : ℂ)) = fun w ↦ (solitonTauPoly S t).eval w from
      funext fun w ↦ (eval_solitonTauPoly S t w).symm]
    exact (solitonTauPoly S t).differentiable z
  have hF_on : DifferentiableOn ℂ (fun z : ℂ ↦ solitonTauF S z (t : ℂ)) Set.univ :=
    fun z _ ↦ (hF_diff z).differentiableWithinAt
  have hF'_on : DifferentiableOn ℂ (fun z : ℂ ↦ deriv (fun w : ℂ ↦ solitonTauF S w (t : ℂ)) z)
      Set.univ :=
    (hF_on.analyticOnNhd isOpen_univ).deriv.differentiableOn
  exact (hF'_on.mono (Set.subset_univ _)).div (hF_on.mono (Set.subset_univ _)) fun _ hz ↦ hz

private lemma isOpen_solitonTauF_ne_zero {N : ℕ} [NeZero N] (S : SolitonParams N) (t : ℝ) :
    IsOpen {z : ℂ | solitonTauF S z (t : ℂ) ≠ 0} := by
  have hF_cont : Continuous (fun z : ℂ ↦ solitonTauF S z (t : ℂ)) := by
    rw [show (fun w : ℂ ↦ solitonTauF S w (t : ℂ)) = fun w ↦ (solitonTauPoly S t).eval w from
      funext fun w ↦ (eval_solitonTauPoly S t w).symm]
    exact (solitonTauPoly S t).continuous
  exact isOpen_ne.preimage hF_cont

private lemma differentiable_solitonTauFLogDeriv_real {N : ℕ} [NeZero N] {S : SolitonParams N}
    (hS : IsAdmissibleSolitonParams S) (t : ℝ) :
    Differentiable ℝ (fun y : ℝ ↦
      deriv (fun z : ℝ ↦ solitonTauF S (z : ℂ) (t : ℂ)) y / solitonTauF S (y : ℂ) (t : ℂ)) := by
  have heq :
      (fun z : ℝ ↦ deriv (fun w : ℂ ↦ solitonTauF S w (t : ℂ)) (z : ℂ) /
        solitonTauF S (z : ℂ) (t : ℂ)) =
      fun y : ℝ ↦ deriv (fun z : ℝ ↦ solitonTauF S (z : ℂ) (t : ℂ)) y /
        solitonTauF S (y : ℂ) (t : ℂ) :=
    funext fun z ↦ solitonTauFLogDeriv_complex_eq_ofReal S z t
  intro y; rw [← heq]
  exact ((differentiableOn_solitonTauFLogDeriv S t).differentiableAt
    ((isOpen_solitonTauF_ne_zero S t).mem_nhds
      (solitonTauF_ne_zero_of_im_nonneg hS (by simp) t))).hasDerivAt.comp_ofReal.differentiableAt

private lemma deriv_solitonTauFLogDeriv_eq_complex {N : ℕ} [NeZero N] {S : SolitonParams N}
    (hS : IsAdmissibleSolitonParams S) (t y : ℝ) :
    deriv (fun z : ℝ ↦
      deriv (fun w : ℝ ↦ solitonTauF S (w : ℂ) (t : ℂ)) z / solitonTauF S (z : ℂ) (t : ℂ)) y =
    deriv (fun z : ℂ ↦
      deriv (fun w : ℂ ↦ solitonTauF S w (t : ℂ)) z / solitonTauF S z (t : ℂ)) (y : ℂ) := by
  have hd : HasDerivAt
      (fun z : ℂ ↦ deriv (fun w : ℂ ↦ solitonTauF S w (t : ℂ)) z / solitonTauF S z (t : ℂ))
      (deriv (fun z : ℂ ↦
        deriv (fun w : ℂ ↦ solitonTauF S w (t : ℂ)) z / solitonTauF S z (t : ℂ)) (y : ℂ))
      (y : ℂ) :=
    ((differentiableOn_solitonTauFLogDeriv S t).differentiableAt
      ((isOpen_solitonTauF_ne_zero S t).mem_nhds
        (solitonTauF_ne_zero_of_im_nonneg hS (by simp) t))).hasDerivAt
  have heq :
      (fun z : ℝ ↦ deriv (fun w : ℂ ↦ solitonTauF S w (t : ℂ)) (z : ℂ) /
        solitonTauF S (z : ℂ) (t : ℂ)) =
      fun z : ℝ ↦ deriv (fun w : ℝ ↦ solitonTauF S (w : ℂ) (t : ℂ)) z /
        solitonTauF S (z : ℂ) (t : ℂ) :=
    funext fun z ↦ solitonTauFLogDeriv_complex_eq_ofReal S z t
  rw [← heq, hd.comp_ofReal.deriv]

private lemma continuous_deriv_solitonTauFLogDeriv_real {N : ℕ} [NeZero N] {S : SolitonParams N}
    (hS : IsAdmissibleSolitonParams S) (t : ℝ) :
    Continuous (fun y : ℝ ↦ deriv (fun z : ℝ ↦
      deriv (fun w : ℝ ↦ solitonTauF S (w : ℂ) (t : ℂ)) z /
        solitonTauF S (z : ℂ) (t : ℂ)) y) := by
  have hG'_cont : ContinuousOn (deriv (fun z : ℂ ↦
      deriv (fun w : ℂ ↦ solitonTauF S w (t : ℂ)) z / solitonTauF S z (t : ℂ)))
      {z : ℂ | 0 ≤ z.im} :=
    (((differentiableOn_solitonTauFLogDeriv S t).deriv
      (isOpen_solitonTauF_ne_zero S t)).continuousOn).mono
      fun z hz ↦ solitonTauF_ne_zero_of_im_nonneg hS hz t
  rw [show (fun y : ℝ ↦ deriv (fun z : ℝ ↦ deriv (fun w : ℝ ↦ solitonTauF S (w : ℂ) (t : ℂ)) z /
        solitonTauF S (z : ℂ) (t : ℂ)) y) =
      fun y : ℝ ↦ deriv (fun z : ℂ ↦ deriv (fun w : ℂ ↦ solitonTauF S w (t : ℂ)) z /
        solitonTauF S z (t : ℂ)) (y : ℂ) from
    funext fun y ↦ deriv_solitonTauFLogDeriv_eq_complex hS t y]
  exact hG'_cont.comp_continuous Complex.continuous_ofReal fun _ ↦ by simp

private lemma solitonTauFStarLogDeriv_eq {N : ℕ} [NeZero N] {S : SolitonParams N}
    (hS : IsAdmissibleSolitonParams S) (t : ℝ) :
    (fun y : ℝ ↦ deriv (fun z : ℝ ↦ star (solitonTauF S (z : ℂ) (t : ℂ))) y /
        star (solitonTauF S (y : ℂ) (t : ℂ))) =
      fun y : ℝ ↦ star (deriv (fun z : ℝ ↦ solitonTauF S (z : ℂ) (t : ℂ)) y /
        solitonTauF S (y : ℂ) (t : ℂ)) := by
  ext y
  have hd := (hasDerivAt_solitonTauF_x hS y t).differentiableAt.hasDerivAt
  rw [hd.star.deriv, Complex.star_def, map_div₀]

private lemma deriv_normSq_nSolitonSol_eq {N : ℕ} [NeZero N] {S : SolitonParams N}
    (hS : IsAdmissibleSolitonParams S) (x t : ℝ) :
    deriv (fun z : ℝ ↦ (Complex.normSq (nSolitonSol S (z : ℂ) (t : ℂ)) : ℂ)) x =
      -Complex.I * star (deriv (fun y : ℝ ↦
          deriv (fun z : ℝ ↦ solitonTauF S (z : ℂ) (t : ℂ)) y /
            solitonTauF S (y : ℂ) (t : ℂ)) x) -
        (-Complex.I) * deriv (fun y : ℝ ↦
          deriv (fun z : ℝ ↦ solitonTauF S (z : ℂ) (t : ℂ)) y /
            solitonTauF S (y : ℂ) (t : ℂ)) x := by
  let fLog : ℝ → ℂ := fun y ↦
    deriv (fun z : ℝ ↦ solitonTauF S (z : ℂ) (t : ℂ)) y / solitonTauF S (y : ℂ) (t : ℂ)
  have hfLog_diff := differentiable_solitonTauFLogDeriv_real hS t
  have hfStar_diff : DifferentiableAt ℝ (fun z : ℝ ↦ star (fLog z)) x :=
    (hfLog_diff x).hasDerivAt.star.differentiableAt
  have hfn : (fun z : ℝ ↦ (Complex.normSq (nSolitonSol S (z : ℂ) (t : ℂ)) : ℂ)) =
      fun z : ℝ ↦ -Complex.I * (star (fLog z) - fLog z) := by
    ext z; rw [nSolitonSol_normSq_eq hS z t, congr_fun (solitonTauFStarLogDeriv_eq hS t) z]
  have hd : HasDerivAt (fun z : ℝ ↦ -Complex.I * (star (fLog z) - fLog z))
      (-Complex.I * (deriv (fun z : ℝ ↦ star (fLog z)) x - deriv fLog x)) x :=
    (hfStar_diff.hasDerivAt.sub (hfLog_diff x).hasDerivAt).const_mul (-Complex.I)
  rw [hfn, hd.deriv, (hfLog_diff x).hasDerivAt.star.deriv]; ring

/-- Analyticity principal-value evaluation of `(\tilde f_x / \tilde f)_x` under
`matsunoHilbertPV`. -/
theorem hasMatsunoHilbertPVAt_solitonTauFLogDeriv_deriv {N : ℕ} [NeZero N] {S : SolitonParams N}
    (hS : IsAdmissibleSolitonParams S) (x t : ℝ) :
    HasMatsunoHilbertPVAt (fun y : ℝ ↦ deriv (fun w : ℝ ↦
        deriv (fun z : ℝ ↦ solitonTauF S (z : ℂ) (t : ℂ)) w /
          solitonTauF S (w : ℂ) (t : ℂ)) y) x
      (Complex.I * deriv (fun y : ℝ ↦
        deriv (fun z : ℝ ↦ solitonTauF S (z : ℂ) (t : ℂ)) y /
          solitonTauF S (y : ℂ) (t : ℂ)) x) := by
  obtain ⟨C, _, hC⟩ := exists_norm_solitonTauFLogDeriv_le hS t
  have hres := hasMatsunoHilbertPVAt_of_analyticOn_bounded_upperHalfPlane
    (isOpen_solitonTauF_ne_zero S t) (fun z hz ↦ solitonTauF_ne_zero_of_im_nonneg hS hz t)
    (differentiableOn_solitonTauFLogDeriv S t) ⟨C, fun z hz ↦ (hC z hz).1⟩ x
  have hfn : (fun y : ℝ ↦ deriv (fun z : ℂ ↦
        deriv (fun w : ℂ ↦ solitonTauF S w (t : ℂ)) z / solitonTauF S z (t : ℂ)) (y : ℂ)) =
      fun y : ℝ ↦ deriv (fun w : ℝ ↦
        deriv (fun z : ℝ ↦ solitonTauF S (z : ℂ) (t : ℂ)) w /
          solitonTauF S (w : ℂ) (t : ℂ)) y :=
    funext fun y ↦ (deriv_solitonTauFLogDeriv_eq_complex hS t y).symm
  rwa [hfn, ← deriv_solitonTauFLogDeriv_eq_complex hS t x] at hres

/-- Real-line principal-value Hilbert transform `(1.1b)` (`matsunoHilbertPV`) of `(|u|^2)_x`
for the focusing rational `N`-soliton `(4.7)`. -/
theorem matsunoHilbertPV_normSq_deriv_soliton {N : ℕ} [NeZero N] {S : SolitonParams N}
    (hS : IsAdmissibleSolitonParams S) (x t : ℝ) :
    matsunoHilbertPV
        (fun y : ℝ ↦ deriv (fun z : ℝ ↦ (Complex.normSq (nSolitonSol S (z : ℂ) (t : ℂ)) : ℂ)) y)
        x =
      -deriv (fun y : ℝ ↦ deriv (fun z : ℝ ↦ star (solitonTauF S (z : ℂ) (t : ℂ))) y /
          star (solitonTauF S (y : ℂ) (t : ℂ))) x -
        deriv (fun y : ℝ ↦ deriv (fun z : ℝ ↦ solitonTauF S (z : ℂ) (t : ℂ)) y /
          solitonTauF S (y : ℂ) (t : ℂ)) x := by
  let fLog : ℝ → ℂ := fun y ↦
    deriv (fun z : ℝ ↦ solitonTauF S (z : ℂ) (t : ℂ)) y / solitonTauF S (y : ℂ) (t : ℂ)
  have hfLog_cont := continuous_deriv_solitonTauFLogDeriv_real hS t
  have hfLog_diff := differentiable_solitonTauFLogDeriv_real hS t
  have h1 := hasMatsunoHilbertPVAt_solitonTauFLogDeriv_deriv hS x t
  have h2 := hasMatsunoHilbertPVAt_star hfLog_cont h1
  have hsub := hasMatsunoHilbertPVAt_sub
    (continuous_const.mul hfLog_cont.star) (continuous_const.mul hfLog_cont)
    (hasMatsunoHilbertPVAt_const_mul (-Complex.I) h2)
    (hasMatsunoHilbertPVAt_const_mul (-Complex.I) h1)
  simp only [Pi.mul_apply, Pi.star_apply] at hsub
  have hfn :
      (fun y : ℝ ↦ deriv (fun z : ℝ ↦ (Complex.normSq (nSolitonSol S (z : ℂ) (t : ℂ)) : ℂ)) y) =
      fun y : ℝ ↦ -Complex.I * star (deriv fLog y) - -Complex.I * deriv fLog y :=
    funext fun y ↦ deriv_normSq_nSolitonSol_eq hS y t
  rw [hfn, hsub.eq, solitonTauFStarLogDeriv_eq hS t]
  have hstar_x : deriv (fun y : ℝ ↦ star (fLog y)) x = star (deriv fLog x) :=
    (hfLog_diff x).hasDerivAt.star.deriv
  have hstar_I : star (Complex.I * deriv fLog x) = -Complex.I * star (deriv fLog x) := by
    rw [star_mul, Complex.star_def, Complex.conj_I, ← Complex.star_def, mul_comm]
  rw [hstar_x, hstar_I]
  linear_combination (star (deriv fLog x) + deriv fLog x) * Complex.I_sq

private lemma hPlus_matsunoHilbertPV_soliton_eq {N : ℕ} [NeZero N] {S : SolitonParams N}
    (hS : IsAdmissibleSolitonParams S) (x t : ℝ) :
    deriv (fun y : ℝ ↦ (Complex.normSq (nSolitonSol S (y : ℂ) (t : ℂ)) : ℂ)) x -
        Complex.I * matsunoHilbertPV
          (fun y : ℝ ↦ deriv (fun z : ℝ ↦ (Complex.normSq (nSolitonSol S (z : ℂ) (t : ℂ)) : ℂ)) y)
          x =
      2 * Complex.I * deriv (fun y : ℝ ↦
        deriv (fun z : ℝ ↦ solitonTauF S (z : ℂ) (t : ℂ)) y /
          solitonTauF S (y : ℂ) (t : ℂ)) x := by
  have hstar_x :
      deriv (fun y : ℝ ↦ deriv (fun z : ℝ ↦ star (solitonTauF S (z : ℂ) (t : ℂ))) y /
          star (solitonTauF S (y : ℂ) (t : ℂ))) x =
        star (deriv (fun y : ℝ ↦ deriv (fun z : ℝ ↦ solitonTauF S (z : ℂ) (t : ℂ)) y /
          solitonTauF S (y : ℂ) (t : ℂ)) x) := by
    rw [solitonTauFStarLogDeriv_eq hS t]
    exact ((differentiable_solitonTauFLogDeriv_real hS t x).hasDerivAt.star).deriv
  rw [deriv_normSq_nSolitonSol_eq hS x t, matsunoHilbertPV_normSq_deriv_soliton hS x t, hstar_x]
  ring

/-- Canonical Cauchy principal-value Hilbert transform `hilbertTransform`
(`-Complex.hilbertTransformPV`) of `(|u|^2)_x` for the focusing rational `N`-soliton `(4.7)`. -/
theorem hilbertTransform_normSq_deriv_soliton {N : ℕ} [NeZero N] {S : SolitonParams N}
    (hS : IsAdmissibleSolitonParams S) (x t : ℝ) :
    hilbertTransform
        (fun y : ℝ ↦ deriv (fun z : ℝ ↦ (Complex.normSq (nSolitonSol S (z : ℂ) (t : ℂ)) : ℂ)) y)
        x =
      -deriv (fun y : ℝ ↦ deriv (fun z : ℝ ↦ star (solitonTauF S (z : ℂ) (t : ℂ))) y /
          star (solitonTauF S (y : ℂ) (t : ℂ))) x -
        deriv (fun y : ℝ ↦ deriv (fun z : ℝ ↦ solitonTauF S (z : ℂ) (t : ℂ)) y /
          solitonTauF S (y : ℂ) (t : ℂ)) x := by
  let fLogDeriv : ℝ → ℂ := fun y ↦ deriv (fun w : ℝ ↦
    deriv (fun z : ℝ ↦ solitonTauF S (z : ℂ) (t : ℂ)) w / solitonTauF S (w : ℂ) (t : ℂ)) y
  let g : ℝ → ℂ := fun y ↦
    deriv (fun z : ℝ ↦ (Complex.normSq (nSolitonSol S (z : ℂ) (t : ℂ)) : ℂ)) y
  have hg_eq : g = fun y ↦ -Complex.I * star (fLogDeriv y) - -Complex.I * fLogDeriv y :=
    funext fun y ↦ deriv_normSq_nSolitonSol_eq hS y t
  have hg_cont : Continuous g := by
    rw [hg_eq]
    have hc := continuous_deriv_solitonTauFLogDeriv_real hS t
    exact (continuous_const.mul hc.star).sub (continuous_const.mul hc)
  have hg_diff : DifferentiableAt ℝ g x := by
    rw [hg_eq]
    have hf_d : DifferentiableAt ℝ fLogDeriv x := by
      let H : ℂ → ℂ := deriv (fun z : ℂ ↦
        deriv (fun w : ℂ ↦ solitonTauF S w (t : ℂ)) z / solitonTauF S z (t : ℂ))
      have hH_diff : DifferentiableOn ℂ H {z : ℂ | solitonTauF S z (t : ℂ) ≠ 0} :=
        (differentiableOn_solitonTauFLogDeriv S t).deriv (isOpen_solitonTauF_ne_zero S t)
      have hH_at : DifferentiableAt ℂ H (x : ℂ) :=
        hH_diff.differentiableAt ((isOpen_solitonTauF_ne_zero S t).mem_nhds
          (solitonTauF_ne_zero_of_im_nonneg hS (by simp) t))
      have heq_f : (fun y : ℝ ↦ H (y : ℂ)) = fLogDeriv :=
        funext fun y ↦ (deriv_solitonTauFLogDeriv_eq_complex hS t y).symm
      rw [← heq_f]; exact hH_at.hasDerivAt.comp_ofReal.differentiableAt
    exact (hf_d.star.const_mul (-Complex.I)).sub (hf_d.const_mul (-Complex.I))
  have hg_int : Integrable g volume := by
    rw [hg_eq]
    have hi : Integrable fLogDeriv volume := integrable_deriv_solitonTauF_logDeriv hS t
    have hi_star : Integrable (fun y : ℝ ↦ star (fLogDeriv y)) volume :=
      ((Complex.conjCLE : ℂ →L[ℝ] ℂ).integrable_comp hi).congr
        (Filter.Eventually.of_forall fun y ↦ by simp)
    exact (hi_star.const_mul (-Complex.I)).sub (hi.const_mul (-Complex.I))
  have hint_on : IntegrableOn (fun y : ℝ ↦ g y / ((y - x : ℝ) : ℂ)) {y : ℝ | 1 ≤ |x - y|} := by
    have hm : MeasurableSet {y : ℝ | 1 ≤ |x - y|} :=
      (isClosed_le continuous_const
        (continuous_abs.comp (continuous_const.sub continuous_id))).measurableSet
    have hcont_on : ContinuousOn (fun y : ℝ ↦ g y / ((y - x : ℝ) : ℂ)) {y : ℝ | 1 ≤ |x - y|} :=
      hg_cont.continuousOn.div (by fun_prop) fun y (hy : 1 ≤ |x - y|) h0 ↦ by
        have hre : y - x = 0 := Complex.ofReal_injective (by simpa using h0)
        rw [abs_sub_comm, hre, abs_zero] at hy; linarith
    refine Integrable.mono' (hg_int.norm.integrableOn (s := {y : ℝ | 1 ≤ |x - y|}))
      (hcont_on.aestronglyMeasurable hm) ?_
    filter_upwards [ae_restrict_mem hm] with y (hy : 1 ≤ |x - y|)
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_sub_comm]
    exact div_le_self (norm_nonneg _) hy
  rw [← matsunoHilbertPV_eq_hilbertTransform_of_differentiableAt_of_integrableOn hg_cont hg_diff
    hint_on, matsunoHilbertPV_normSq_deriv_soliton hS x t]

private lemma hPlus_hilbertTransform_soliton_eq {N : ℕ} [NeZero N] {S : SolitonParams N}
    (hS : IsAdmissibleSolitonParams S) (x t : ℝ) :
    deriv (fun y : ℝ ↦ (Complex.normSq (nSolitonSol S (y : ℂ) (t : ℂ)) : ℂ)) x -
        Complex.I * hilbertTransform
          (fun y : ℝ ↦ deriv (fun z : ℝ ↦ (Complex.normSq (nSolitonSol S (z : ℂ) (t : ℂ)) : ℂ)) y)
          x =
      2 * Complex.I * deriv (fun y : ℝ ↦
        deriv (fun z : ℝ ↦ solitonTauF S (z : ℂ) (t : ℂ)) y /
          solitonTauF S (y : ℂ) (t : ℂ)) x := by
  have hstar_x :
      deriv (fun y : ℝ ↦ deriv (fun z : ℝ ↦ star (solitonTauF S (z : ℂ) (t : ℂ))) y /
          star (solitonTauF S (y : ℂ) (t : ℂ))) x =
        star (deriv (fun y : ℝ ↦ deriv (fun z : ℝ ↦ solitonTauF S (z : ℂ) (t : ℂ)) y /
          solitonTauF S (y : ℂ) (t : ℂ)) x) := by
    rw [solitonTauFStarLogDeriv_eq hS t]
    exact ((differentiable_solitonTauFLogDeriv_real hS t x).hasDerivAt.star).deriv
  rw [deriv_normSq_nSolitonSol_eq hS x t, hilbertTransform_normSq_deriv_soliton hS x t, hstar_x]
  ring

/-- Unconditional Proposition 4.2 (`(4.7)`): the focusing rational `N`-soliton solution solves the
focusing nonlocal NLS equation `(1.1a)` everywhere on `\mathbb{R}^2` for `matsunoHilbertPV`. -/
theorem nSolitonSol_solves_fNNLS {N : ℕ} [NeZero N] {S : SolitonParams N}
    (hS : IsAdmissibleSolitonParams S) (x t : ℝ) :
    fnnlsResidual matsunoHilbertPV (fun y s : ℝ ↦ nSolitonSol S (y : ℂ) (s : ℂ)) x t = 0 :=
  nSolitonSol_solves_fNNLS_of_hilbert hS (hPlus_matsunoHilbertPV_soliton_eq hS x t)

/-- Unconditional Proposition 4.2 (`(4.7)`): the focusing rational `N`-soliton solution solves the
focusing nonlocal NLS equation `(1.1a)` for the canonical `hilbertTransform`. -/
theorem nSolitonSol_solves_fNNLS_hilbertTransform {N : ℕ} [NeZero N] {S : SolitonParams N}
    (hS : IsAdmissibleSolitonParams S) :
    IsFnnlsSolution hilbertTransform (fun y s : ℝ ↦ nSolitonSol S (y : ℂ) (s : ℂ)) := by
  rw [IsFnnlsSolution_def]
  exact fun x t ↦ nSolitonSol_solves_fNNLS_of_hilbert hS (hPlus_hilbertTransform_soliton_eq hS x t)

/-- Unconditional third eigenvalue PDE `(4.28)` of Proposition 4.4 with `H = matsunoHilbertPV`. -/
theorem prop4_4_eq_4_28 {N : ℕ} [NeZero N] {S : SolitonParams N}
    (hS : IsAdmissibleSolitonParams S) (x t : ℝ) (j : Fin N) :
    linearEq16Plus (-(S.v j : ℂ) / 2) 0
      (deriv (fun y : ℝ ↦ (Complex.normSq (nSolitonSol S (y : ℂ) (t : ℂ)) : ℂ)) x -
        Complex.I * matsunoHilbertPV
          (fun y : ℝ ↦ deriv (fun z : ℝ ↦ (Complex.normSq (nSolitonSol S (z : ℂ) (t : ℂ)) : ℂ)) y)
          x)
      (nSolitonEigenPsiPlus S x t j)
      (deriv (fun y : ℝ ↦ nSolitonEigenPsiPlus S y t j) x)
      (deriv (fun y : ℝ ↦ deriv (fun z : ℝ ↦ nSolitonEigenPsiPlus S z t j) y) x)
      (deriv (fun s : ℝ ↦ nSolitonEigenPsiPlus S x s j) t) = 0 :=
  prop4_4_eq_4_28_of_hilbert_operator hS (hPlus_matsunoHilbertPV_soliton_eq hS x t) j

/-- Unconditional third eigenvalue PDE `(4.28)` of Proposition 4.4 with `H = hilbertTransform`. -/
theorem prop4_4_eq_4_28_hilbertTransform {N : ℕ} [NeZero N] {S : SolitonParams N}
    (hS : IsAdmissibleSolitonParams S) (x t : ℝ) (j : Fin N) :
    linearEq16Plus (-(S.v j : ℂ) / 2) 0
      (deriv (fun y : ℝ ↦ (Complex.normSq (nSolitonSol S (y : ℂ) (t : ℂ)) : ℂ)) x -
        Complex.I * hilbertTransform
          (fun y : ℝ ↦ deriv (fun z : ℝ ↦ (Complex.normSq (nSolitonSol S (z : ℂ) (t : ℂ)) : ℂ)) y)
          x)
      (nSolitonEigenPsiPlus S x t j)
      (deriv (fun y : ℝ ↦ nSolitonEigenPsiPlus S y t j) x)
      (deriv (fun y : ℝ ↦ deriv (fun z : ℝ ↦ nSolitonEigenPsiPlus S z t j) y) x)
      (deriv (fun s : ℝ ↦ nSolitonEigenPsiPlus S x s j) t) = 0 :=
  prop4_4_eq_4_28_of_hilbert_operator hS (hPlus_hilbertTransform_soliton_eq hS x t) j

/-- Complete unconditional Proposition 4.4 (`(4.25)`–`(4.28)`) with `H = matsunoHilbertPV`. -/
theorem prop4_4_eigenvalue_system {N : ℕ} [NeZero N] {S : SolitonParams N}
    (hS : IsAdmissibleSolitonParams S) (x t : ℝ) (j : Fin N) :
    (∑ k : Fin N, solitonMatrixF S (x : ℂ) (t : ℂ) j k * nSolitonEigenPhi S x t k =
        if j = 0 then solitonG0 S else 0) ∧
      (∑ k : Fin N, solitonMatrixF S (x : ℂ) (t : ℂ) j k * nSolitonEigenPsiPlus S x t k =
        Complex.I) ∧
      linearEq13 (-(S.v j : ℂ) / 2) (nSolitonSol S (x : ℂ) (t : ℂ))
        (nSolitonEigenPsiPlus S x t j) (nSolitonEigenPhi S x t j)
        (deriv (fun y : ℝ ↦ nSolitonEigenPhi S y t j) x) = 0 ∧
      linearEq15 (-(S.v j : ℂ) / 2) 0 (deriv (fun y : ℝ ↦ nSolitonSol S (y : ℂ) (t : ℂ)) x)
        (nSolitonEigenPsiPlus S x t j) (nSolitonEigenPhi S x t j)
        (deriv (fun y : ℝ ↦ nSolitonEigenPhi S y t j) x)
        (deriv (fun y : ℝ ↦ deriv (fun z : ℝ ↦ nSolitonEigenPhi S z t j) y) x)
        (deriv (fun s : ℝ ↦ nSolitonEigenPhi S x s j) t) = 0 ∧
      linearEq16Plus (-(S.v j : ℂ) / 2) 0
        (deriv (fun y : ℝ ↦ (Complex.normSq (nSolitonSol S (y : ℂ) (t : ℂ)) : ℂ)) x -
          Complex.I * matsunoHilbertPV
            (fun y : ℝ ↦ deriv (fun z : ℝ ↦
              (Complex.normSq (nSolitonSol S (z : ℂ) (t : ℂ)) : ℂ)) y) x)
        (nSolitonEigenPsiPlus S x t j)
        (deriv (fun y : ℝ ↦ nSolitonEigenPsiPlus S y t j) x)
        (deriv (fun y : ℝ ↦ deriv (fun z : ℝ ↦ nSolitonEigenPsiPlus S z t j) y) x)
        (deriv (fun s : ℝ ↦ nSolitonEigenPsiPlus S x s j) t) = 0 :=
  ⟨nSolitonEigenPhi_linear_system hS x t j, nSolitonEigenPsiPlus_linear_system hS x t j,
    prop4_4_eq_4_26 hS x t j, prop4_4_eq_4_27 hS x t j, prop4_4_eq_4_28 hS x t j⟩

/-- Complete unconditional Proposition 4.4 (`(4.25)`–`(4.28)`) with `H = hilbertTransform`. -/
theorem prop4_4_eigenvalue_system_hilbertTransform {N : ℕ} [NeZero N] {S : SolitonParams N}
    (hS : IsAdmissibleSolitonParams S) (x t : ℝ) (j : Fin N) :
    (∑ k : Fin N, solitonMatrixF S (x : ℂ) (t : ℂ) j k * nSolitonEigenPhi S x t k =
        if j = 0 then solitonG0 S else 0) ∧
      (∑ k : Fin N, solitonMatrixF S (x : ℂ) (t : ℂ) j k * nSolitonEigenPsiPlus S x t k =
        Complex.I) ∧
      linearEq13 (-(S.v j : ℂ) / 2) (nSolitonSol S (x : ℂ) (t : ℂ))
        (nSolitonEigenPsiPlus S x t j) (nSolitonEigenPhi S x t j)
        (deriv (fun y : ℝ ↦ nSolitonEigenPhi S y t j) x) = 0 ∧
      linearEq15 (-(S.v j : ℂ) / 2) 0 (deriv (fun y : ℝ ↦ nSolitonSol S (y : ℂ) (t : ℂ)) x)
        (nSolitonEigenPsiPlus S x t j) (nSolitonEigenPhi S x t j)
        (deriv (fun y : ℝ ↦ nSolitonEigenPhi S y t j) x)
        (deriv (fun y : ℝ ↦ deriv (fun z : ℝ ↦ nSolitonEigenPhi S z t j) y) x)
        (deriv (fun s : ℝ ↦ nSolitonEigenPhi S x s j) t) = 0 ∧
      linearEq16Plus (-(S.v j : ℂ) / 2) 0
        (deriv (fun y : ℝ ↦ (Complex.normSq (nSolitonSol S (y : ℂ) (t : ℂ)) : ℂ)) x -
          Complex.I * hilbertTransform
            (fun y : ℝ ↦ deriv (fun z : ℝ ↦
              (Complex.normSq (nSolitonSol S (z : ℂ) (t : ℂ)) : ℂ)) y) x)
        (nSolitonEigenPsiPlus S x t j)
        (deriv (fun y : ℝ ↦ nSolitonEigenPsiPlus S y t j) x)
        (deriv (fun y : ℝ ↦ deriv (fun z : ℝ ↦ nSolitonEigenPsiPlus S z t j) y) x)
        (deriv (fun s : ℝ ↦ nSolitonEigenPsiPlus S x s j) t) = 0 :=
  ⟨nSolitonEigenPhi_linear_system hS x t j, nSolitonEigenPsiPlus_linear_system hS x t j,
    prop4_4_eq_4_26 hS x t j, prop4_4_eq_4_27 hS x t j,
    prop4_4_eq_4_28_hilbertTransform hS x t j⟩

end

end

end Papers.arxiv_2302_05108
