module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Heiko Gimperlein, Michael Oberguggenberger,
   "Solutions to semilinear wave equations of very low regularity", arXiv:2302.13772,
   https://arxiv.org/abs/2302.13772, DOI: https://doi.org/10.1016/j.jde.2024.06.019. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import Papers.arxiv_2302_13772.SobolevCone

import Mathlib.Analysis.Calculus.LineDeriv.Basic
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import TauCeti.Analysis.Calculus.FDeriv.Norm
import TauCeti.MeasureTheory.Integral.NormRpow
import TauCeti.Analysis.Distribution.LinearEquiv
import TauCeti.Analysis.Distribution.SchwartzSpace.Convolution
import TauCeti.Analysis.Distribution.SchwartzSpace.Gaussian
import TauCeti.Analysis.Distribution.TemperateGrowth
import TauCeti.Analysis.Distribution.TemperedDistribution.Lp
import TauCeti.Analysis.Distribution.TemperedDistribution.SmulLeft
import TauCeti.Analysis.Distribution.TestFunction.LineDeriv
import TauCeti.Analysis.InnerProductSpace.LinearIsometry
import TauCeti.Analysis.SpecialFunctions.JapaneseBracket.Basic
import TauCeti.Analysis.SpecialFunctions.JapaneseBracket.Lp
import TauCeti.Analysis.SpecialFunctions.Pow.Bounds
import TauCeti.Analysis.SpecialFunctions.Pow.Real
import TauCeti.Analysis.SpecialFunctions.Pow.Regularization
import TauCeti.MeasureTheory.Integral.DominatedConvergence
import TauCeti.MeasureTheory.Integral.RpowLaplace

/-!
# Higher-Dimensional Radial Pseudofunctions `r^λ`

This module formalizes the foundational definitions, distributional Laplacian, Fourier transform,
and global Sobolev regularity of higher-dimensional radial pseudofunctions from Section 7
(*Extensions to semilinear wave equations in higher dimensions*, lines
598–633) of Heiko Gimperlein and Michael Oberguggenberger, *"Solutions to semilinear wave
equations of very low regularity"* (`arXiv:2302.13772`).

## Main declarations

* `radPowFun`, `radPowTempered`: the radial pseudofunctions `r^λ = ‖x‖^λ ∈ 𝓢'(ℝ^n, ℂ)` for
  `1 ≤ n`, defined by local integration for `λ > -n` and extended meromorphically to all
  `λ ∈ ℝ \ {-n - 2k : k ∈ ℕ}` via `\Delta r^{λ + 2} = (λ + 2)(λ + n) r^λ` (with non-recursive
  base case `r^{-2} = -\Delta(\log |x|)` at `n = 1, λ = -2`).
* `radPowTempered_one_neg_two_ne_zero`: nontriviality of `r^{-2} = -\Delta(\log |x|)` in 1D.
* `laplacian_radPowTempered`: the distributional Laplacian
  `\Delta r^λ = λ(λ + n - 2) r^{λ - 2}` (`Section 7`, line 617).
* `fourier_radPowTempered`: the distributional Fourier transform
  `\mathcal{F}(r^\lambda)(\rho) = \pi^{-\lambda - n/2} \Gamma((\lambda + n)/2) / \Gamma(-\lambda/2)`
  `r^{-\lambda - n}` for `-n < \lambda < 0` (`Section 7`, line 605).
* `rem_HsPropertiesOfPseudofunctions2_a2`: global Sobolev regularity
  (Remark `\ref{rem:HsPrpoertiesOfPseudofunctions2}` `(a)(2)`, line 632): for `-n < λ < 0`,
  `r^λ ∈ H^s(ℝ^n) ↔ λ < -n/2 ∧ s < λ + n/2`.

## Source correspondence

`main.tex` (Section 7, lines 598–633):
* Lines 598–602: `radPowFun`, `radPowTempered`, `radPowTempered_eq_of_neg_dim_lt`,
  `radPowTempered_eq_inv_smul_laplacian`.
* Lines 603–607: `fourier_radPowTempered`.
* Lines 615–618: `laplacian_radPowTempered`.
* Remark `\ref{rem:HsPrpoertiesOfPseudofunctions2}` `(a)(2)` (line 632):
  `rem_HsPropertiesOfPseudofunctions2_a2`.

## Formalization notes

None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2302_13772

open Complex Filter FourierTransform LineDeriv MeasureTheory Metric Set TopologicalSpace Topology
open scoped BesselPotentialSpace ContDiff Distributions ENNReal FourierTransform NNReal
  RealInnerProductSpace SchwartzMap

section HigherDimWave

/-- Euclidean `n`-dimensional spatial carrier `ℝ^n`. -/
abbrev SpaceND (n : ℕ) := EuclideanSpace ℝ (Fin n)

/-- Euclidean `(n + 1)`-dimensional spacetime carrier `WithLp 2 (ℝ^n × ℝ)`. -/
abbrev SpaceTimeND (n : ℕ) := WithLp 2 (SpaceND n × ℝ)

lemma nontrivial_spaceND {n : ℕ} (hn : 1 ≤ n) : Nontrivial (SpaceND n) :=
  Module.nontrivial_of_finrank_pos (R := ℝ) (by rw [finrank_euclideanSpace_fin]; omega)

lemma ae_ne_zero_spaceND {n : ℕ} (hn : 1 ≤ n) :
    ∀ᵐ x : SpaceND n ∂volume, x ≠ 0 := by
  have := nontrivial_spaceND hn
  rw [ae_iff]
  simp

/-- Radial power function `r^λ = ‖x‖^λ` on `ℝ^n \ {0}` (`0` at `x = 0`). -/
def radPowFun (n : ℕ) (lam : ℂ) (x : SpaceND n) : ℂ :=
  if x = 0 then 0 else ((‖x‖ : ℝ) : ℂ) ^ lam

theorem radPowFun_def (n : ℕ) (lam : ℂ) (x : SpaceND n) :
    radPowFun n lam x = if x = 0 then 0 else ((‖x‖ : ℝ) : ℂ) ^ lam :=
  rfl

@[simp]
theorem radPowFun_zero (n : ℕ) (lam : ℂ) : radPowFun n lam 0 = 0 := by
  simp [radPowFun]

theorem radPowFun_of_ne_zero {n : ℕ} (lam : ℂ) {x : SpaceND n} (hx : x ≠ 0) :
    radPowFun n lam x = ((‖x‖ : ℝ) : ℂ) ^ lam := by
  simp [radPowFun, hx]

theorem norm_radPowFun_of_ne_zero {n : ℕ} (lam : ℂ) {x : SpaceND n} (hx : x ≠ 0) :
    ‖radPowFun n lam x‖ = ‖x‖ ^ lam.re := by
  rw [radPowFun_of_ne_zero lam hx, Complex.norm_cpow_eq_rpow_re_of_pos (norm_pos_iff.mpr hx)]

lemma integrableOn_norm_rpow_ball {n : ℕ} {α : ℝ} (hα : -(n : ℝ) < α) :
    IntegrableOn (fun x : SpaceND n ↦ ‖x‖ ^ α) (Metric.ball (0 : SpaceND n) 1) :=
  TauCeti.integrableOn_norm_rpow_ball (by rw [finrank_euclideanSpace_fin]; exact hα)

lemma integrableOn_norm_rpow_compl_ball {n : ℕ} (hn : 1 ≤ n) {β : ℝ}
    (hβ : β < -(n : ℝ)) :
    IntegrableOn (fun x : SpaceND n ↦ ‖x‖ ^ β) (Metric.ball (0 : SpaceND n) 1)ᶜ := by
  have := nontrivial_spaceND hn
  have h1 : IntegrableOn (fun x : SpaceND n ↦ ‖x‖ ^ β) (Metric.closedBall (0 : SpaceND n) 1)ᶜ :=
    (TauCeti.integrableOn_norm_rpow_compl_closedBall_iff (E := SpaceND n) (s := β) (R := 1)
      zero_lt_one).mpr (by rw [finrank_euclideanSpace_fin]; exact hβ)
  refine h1.congr_set_ae ?_
  have hsph : volume (Metric.sphere (0 : SpaceND n) 1) = 0 :=
    Measure.addHaar_sphere volume (0 : SpaceND n) 1
  rw [ae_eq_set]
  refine ⟨measure_mono_null (fun x hx ↦ ?_) hsph,
    measure_mono_null (fun x hx ↦ ?_) hsph⟩
  · simp only [Set.mem_sdiff, Set.mem_compl_iff, Metric.mem_closedBall, Metric.mem_ball,
      dist_zero_right, not_le, not_lt, Metric.mem_sphere] at hx ⊢
    linarith
  · simp only [Set.mem_sdiff, Set.mem_compl_iff, Metric.mem_ball, Metric.mem_closedBall,
      dist_zero_right, not_lt, not_le, Metric.mem_sphere] at hx ⊢
    linarith

/-- For `1 ≤ n` and `-(n : ℝ) < lam.re`, `radPowFun n lam` has polynomial `L¹`-growth on `ℝ^n`. -/
theorem isPolyLocInt_radPowFun {n : ℕ} (hn : 1 ≤ n) {lam : ℂ} (hlam : -(n : ℝ) < lam.re) :
    IsPolyLocInt (radPowFun n lam) := by
  have hmeas : AEStronglyMeasurable (radPowFun n lam) volume :=
    (Measurable.ite (measurableSet_singleton 0) measurable_const
      ((Complex.measurable_ofReal.comp measurable_norm).pow_const lam)).aestronglyMeasurable
  let N : ℕ := Nat.ceil (max 0 lam.re + n) + 1
  have hN_ge : lam.re + n + 1 ≤ (N : ℝ) := by
    have h1 : max 0 lam.re + n ≤ Nat.ceil (max 0 lam.re + n) := Nat.le_ceil _
    dsimp [N]; push_cast; linarith [le_max_right 0 lam.re]
  have hbr_cont : Continuous (japaneseBracket : SpaceND n → ℝ) :=
    Real.continuous_sqrt.comp (continuous_const.add (continuous_norm.pow 2))
  have hprod_meas : AEStronglyMeasurable
      (fun x : SpaceND n ↦ ‖radPowFun n lam x‖ * japaneseBracket x ^ (-(N : ℝ))) volume :=
    hmeas.norm.mul ((hbr_cont.rpow_const
      fun x ↦ Or.inl (japaneseBracket_pos x).ne').aestronglyMeasurable)
  refine ⟨hmeas, N, ?_⟩
  rw [← integrableOn_univ, ← Set.union_compl_self (Metric.ball (0 : SpaceND n) 1)]
  refine IntegrableOn.union ?_ ?_
  · refine (integrableOn_norm_rpow_ball hlam).mono' hprod_meas.restrict
      (.of_forall fun x ↦ ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _)
      (Real.rpow_nonneg (japaneseBracket_pos x).le _))]
    by_cases hx : x = 0
    · rw [hx, radPowFun_zero, norm_zero, zero_mul]
      exact Real.rpow_nonneg (norm_nonneg 0) lam.re
    · rw [norm_radPowFun_of_ne_zero lam hx]
      exact mul_le_of_le_one_right (Real.rpow_nonneg (norm_nonneg x) _)
        (Real.rpow_le_one_of_one_le_of_nonpos (one_le_japaneseBracket x) (by simp))
  · refine (integrableOn_norm_rpow_compl_ball hn (β := lam.re - N) (by linarith)).mono'
      hprod_meas.restrict ?_
    rw [ae_restrict_iff' measurableSet_ball.compl]; refine .of_forall fun x hx ↦ ?_
    rw [mem_compl_iff, Metric.mem_ball, dist_zero_right, not_lt] at hx
    have hx0 : x ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hx; linarith
    rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _)
      (Real.rpow_nonneg (japaneseBracket_pos x).le _)), norm_radPowFun_of_ne_zero lam hx0]
    calc ‖x‖ ^ lam.re * japaneseBracket x ^ (-(N : ℝ))
        ≤ ‖x‖ ^ lam.re * ‖x‖ ^ (-(N : ℝ)) :=
          mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos (by linarith)
            (norm_le_japaneseBracket x) (by simp)) (Real.rpow_nonneg (norm_nonneg x) _)
      _ = ‖x‖ ^ (lam.re - N) := by rw [← Real.rpow_add (by linarith), sub_eq_add_neg]

lemma integrable_schwartz_mul_of_isPolyLocInt_nd {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [MeasureSpace E] [BorelSpace E] {f : E → ℂ} (hf : IsPolyLocInt f)
    (φ : 𝓢(E, ℂ)) : Integrable (fun x : E ↦ φ x * f x) volume := by
  obtain ⟨hmeas, N, hint⟩ := hf
  let s : Finset (ℕ × ℕ) := {(0, 0), (N, 0)}
  let C : ℝ := 2 ^ (N + 1) * ((s.sup (schwartzSeminormFamily ℂ E ℂ)) φ)
  refine (hint.mul_const C).mono' (φ.continuous.aestronglyMeasurable.mul hmeas)
    (.of_forall fun x ↦ ?_)
  have hbr : japaneseBracket x ^ (N : ℝ) ≤ 2 ^ N * (1 + ‖x‖ ^ N) := by
    have h1 : japaneseBracket x ≤ 1 + ‖x‖ :=
      Real.sqrt_le_iff.mpr ⟨by positivity, by nlinarith [norm_nonneg x]⟩
    have h2 : (1 + ‖x‖) ^ N ≤ 2 ^ N * (1 + ‖x‖ ^ N) := by
      have h2N : (0 : ℝ) ≤ 2 ^ N := pow_nonneg zero_le_two N
      by_cases hx1 : ‖x‖ ≤ 1
      · calc (1 + ‖x‖) ^ N ≤ (2 : ℝ) ^ N := by gcongr; linarith
          _ ≤ 2 ^ N * (1 + ‖x‖ ^ N) := by nlinarith [pow_nonneg (norm_nonneg x) N]
      · push Not at hx1
        calc (1 + ‖x‖) ^ N ≤ (2 * ‖x‖) ^ N := by gcongr; linarith
          _ = 2 ^ N * ‖x‖ ^ N := mul_pow 2 ‖x‖ N
          _ ≤ 2 ^ N * (1 + ‖x‖ ^ N) := by nlinarith
    exact (Real.rpow_le_rpow (japaneseBracket_pos x).le h1 (Nat.cast_nonneg N)).trans
      ((Real.rpow_natCast _ _).le.trans h2)
  have hsemi : ‖φ x‖ * japaneseBracket x ^ (N : ℝ) ≤ C := by
    have h0 : ‖φ x‖ ≤ (s.sup (schwartzSeminormFamily ℂ E ℂ)) φ :=
      (by simpa using SchwartzMap.le_seminorm ℂ 0 0 φ x :
        ‖φ x‖ ≤ schwartzSeminormFamily ℂ E ℂ (0, 0) φ).trans
        (Seminorm.le_def.mp (Finset.le_sup (by simp [s] : (0, 0) ∈ s)) φ)
    have hN : ‖x‖ ^ N * ‖φ x‖ ≤ (s.sup (schwartzSeminormFamily ℂ E ℂ)) φ :=
      (by simpa using SchwartzMap.le_seminorm ℂ N 0 φ x :
        ‖x‖ ^ N * ‖φ x‖ ≤ schwartzSeminormFamily ℂ E ℂ (N, 0) φ).trans
        (Seminorm.le_def.mp (Finset.le_sup (by simp [s] : (N, 0) ∈ s)) φ)
    calc ‖φ x‖ * japaneseBracket x ^ (N : ℝ) ≤ ‖φ x‖ * (2 ^ N * (1 + ‖x‖ ^ N)) :=
          mul_le_mul_of_nonneg_left hbr (norm_nonneg _)
      _ = 2 ^ N * (‖φ x‖ + ‖x‖ ^ N * ‖φ x‖) := by ring
      _ ≤ 2 ^ N * ((s.sup (schwartzSeminormFamily ℂ E ℂ)) φ +
            (s.sup (schwartzSeminormFamily ℂ E ℂ)) φ) := by gcongr
      _ = C := by dsimp [C]; rw [pow_succ]; ring
  rw [norm_mul]
  calc ‖φ x‖ * ‖f x‖ = (‖φ x‖ * japaneseBracket x ^ (N : ℝ)) *
        (‖f x‖ * japaneseBracket x ^ (-(N : ℝ))) := by
        rw [mul_comm ‖f x‖ _, ← mul_assoc, mul_assoc ‖φ x‖,
          ← Real.rpow_add (japaneseBracket_pos x), add_neg_cancel, Real.rpow_zero, mul_one]
    _ ≤ C * (‖f x‖ * japaneseBracket x ^ (-(N : ℝ))) :=
        mul_le_mul_of_nonneg_right hsemi
          (mul_nonneg (norm_nonneg _) (Real.rpow_nonneg (japaneseBracket_pos x).le _))
    _ = ‖f x‖ * japaneseBracket x ^ (-(N : ℝ)) * C := by ring

/-- Distributional Laplacian `\Delta u = \sum_{i=1}^n \partial_i^2 u` on `𝓢'(ℝ^n, ℂ)`. -/
def laplacianTempered (n : ℕ) (u : 𝓢'(SpaceND n, ℂ)) : 𝓢'(SpaceND n, ℂ) :=
  ∑ i : Fin n, ∂_{EuclideanSpace.single i (1 : ℝ)} (∂_{EuclideanSpace.single i (1 : ℝ)} u)

theorem laplacianTempered_def (n : ℕ) (u : 𝓢'(SpaceND n, ℂ)) :
    laplacianTempered n u =
      ∑ i : Fin n, ∂_{EuclideanSpace.single i (1 : ℝ)} (∂_{EuclideanSpace.single i (1 : ℝ)} u) :=
  rfl

lemma isPolyLocInt_log_norm_oneD :
    IsPolyLocInt (fun x : SpaceND 1 ↦ ((Real.log ‖x‖ : ℝ) : ℂ)) := by
  have hmeas : AEStronglyMeasurable (fun x : SpaceND 1 ↦ ((Real.log ‖x‖ : ℝ) : ℂ)) volume :=
    (Complex.measurable_ofReal.comp (Real.measurable_log.comp measurable_norm)).aestronglyMeasurable
  have hbr_cont : Continuous (japaneseBracket : SpaceND 1 → ℝ) :=
    Real.continuous_sqrt.comp (continuous_const.add (continuous_norm.pow 2))
  have hpm : AEStronglyMeasurable
      (fun x : SpaceND 1 ↦ ‖((Real.log ‖x‖ : ℝ) : ℂ)‖ * japaneseBracket x ^ (-(3 : ℝ))) volume :=
    hmeas.norm.mul
      ((hbr_cont.rpow_const fun x ↦ Or.inl (japaneseBracket_pos x).ne').aestronglyMeasurable)
  refine ⟨hmeas, 3, ?_⟩
  rw [← integrableOn_univ, ← Set.union_compl_self (Metric.ball (0 : SpaceND 1) 1)]
  refine IntegrableOn.union ?_ ?_
  · refine ((integrableOn_norm_rpow_ball (n := 1) (α := -(1 / 2 : ℝ)) (by norm_num)).const_mul
      2).mono' hpm.restrict ?_
    rw [ae_restrict_iff' measurableSet_ball]; refine .of_forall fun x hx ↦ ?_
    rw [Metric.mem_ball, dist_zero_right] at hx
    rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _)
      (Real.rpow_nonneg (japaneseBracket_pos x).le _)), Complex.norm_real, Real.norm_eq_abs]
    by_cases hx0 : x = 0
    · simp [hx0]
    · have hpos : 0 < ‖x‖ := norm_pos_iff.mpr hx0
      have h1 := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hpos (-(1 / 2 : ℝ)))
      rw [Real.log_rpow hpos] at h1
      have hlog : |Real.log ‖x‖| ≤ 2 * ‖x‖ ^ (-(1 / 2 : ℝ)) := by
        rw [abs_of_nonpos (Real.log_nonpos hpos.le hx.le)]; linarith
      exact (mul_le_of_le_one_right (abs_nonneg _)
        (Real.rpow_le_one_of_one_le_of_nonpos (one_le_japaneseBracket x) (by norm_num))).trans hlog
  · refine (integrableOn_norm_rpow_compl_ball (n := 1) le_rfl (β := -2) (by norm_num)).mono'
      hpm.restrict ?_
    rw [ae_restrict_iff' measurableSet_ball.compl]; refine .of_forall fun x hx ↦ ?_
    rw [mem_compl_iff, Metric.mem_ball, dist_zero_right, not_lt] at hx
    have hpos : 0 < ‖x‖ := by linarith
    rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _)
      (Real.rpow_nonneg (japaneseBracket_pos x).le _)), Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (Real.log_nonneg hx)]
    calc Real.log ‖x‖ * japaneseBracket x ^ (-(3 : ℝ))
        ≤ ‖x‖ ^ (1 : ℝ) * ‖x‖ ^ (-(3 : ℝ)) := by
          rw [Real.rpow_one]
          exact mul_le_mul (by linarith [Real.log_le_sub_one_of_pos hpos])
            (Real.rpow_le_rpow_of_nonpos hpos (norm_le_japaneseBracket x) (by norm_num))
            (Real.rpow_nonneg (japaneseBracket_pos x).le _) hpos.le
      _ = ‖x‖ ^ (-2 : ℝ) := by rw [← Real.rpow_add hpos]; norm_num

/-- Recursive analytic continuation of `r^λ ∈ 𝓢'(ℝ^n, ℂ)` for `1 ≤ n` via local integration for
`λ > -n`, the non-recursive base case `r^{-2} = -\Delta(\log |x|)` at `n = 1, λ = -2`, and
`r^λ = ((λ + 2)(λ + n))⁻¹ \Delta r^{λ + 2}` for `λ ≤ -n` outside `{-n - 2k : k ∈ ℕ}`. -/
def radPowTemperedAux (n : ℕ) : ℕ → ℝ → 𝓢'(SpaceND n, ℂ)
  | 0, lam =>
    if h : 1 ≤ n ∧ -(n : ℝ) < lam then
      temperedOfPolyLocInt (radPowFun n (lam : ℂ)) (isPolyLocInt_radPowFun h.1 (by simpa using h.2))
    else if h12 : n = 1 ∧ lam = -2 then
      h12.1.symm ▸ (-laplacianTempered 1 (temperedOfPolyLocInt
        (fun x : SpaceND 1 ↦ ((Real.log ‖x‖ : ℝ) : ℂ)) isPolyLocInt_log_norm_oneD))
    else 0
  | k + 1, lam =>
    if h : 1 ≤ n ∧ -(n : ℝ) < lam then
      temperedOfPolyLocInt (radPowFun n (lam : ℂ)) (isPolyLocInt_radPowFun h.1 (by simpa using h.2))
    else if h12 : n = 1 ∧ lam = -2 then
      h12.1.symm ▸ (-laplacianTempered 1 (temperedOfPolyLocInt
        (fun x : SpaceND 1 ↦ ((Real.log ‖x‖ : ℝ) : ℂ)) isPolyLocInt_log_norm_oneD))
    else if (lam + 2) * (lam + (n : ℝ)) = 0 then 0
    else ((((lam + 2) * (lam + (n : ℝ)) : ℝ) : ℂ)⁻¹) •
      laplacianTempered n (radPowTemperedAux n k (lam + 2))

/-- The radial pseudofunction `r^λ = ‖x‖^λ ∈ 𝓢'(ℝ^n, ℂ)` for `1 ≤ n` (`Section 7`, line 598),
defined by local integration for `λ > -n` and extended meromorphically outside
`{-n - 2k : k ∈ ℕ}` (with `-Δ(log |x|)` as the `n = 1, λ = -2` base case). -/
def radPowTempered (n : ℕ) (lam : ℝ) : 𝓢'(SpaceND n, ℂ) :=
  radPowTemperedAux n (Nat.floor ((-lam - (n : ℝ)) / 2) + 1) lam

theorem radPowTempered_eq_of_neg_dim_lt {n : ℕ} (hn : 1 ≤ n) {lam : ℝ}
    (hlam : -(n : ℝ) < lam) :
    radPowTempered n lam =
      temperedOfPolyLocInt (radPowFun n (lam : ℂ))
        (isPolyLocInt_radPowFun hn (by simpa using hlam)) := by
  unfold radPowTempered radPowTemperedAux; rw [dite_eq_left ⟨hn, hlam⟩]

/-- Nontriviality of the 1D base distribution `r^{-2} = -\Delta(\log |x|)` at `n = 1, λ = -2`. -/
theorem radPowTempered_one_neg_two_ne_zero : radPowTempered 1 (-2) ≠ 0 := by
  let e0 : SpaceND 1 := EuclideanSpace.single (0 : Fin 1) (1 : ℝ)
  let b : ContDiffBump e0 := ⟨1 / 4, 1 / 2, by norm_num, by norm_num⟩
  have hcomp : HasCompactSupport (fun x : SpaceND 1 ↦ (b x : ℂ)) :=
    b.hasCompactSupport.comp_left Complex.ofReal_zero
  have hsmooth : ContDiff ℝ ∞ (fun x : SpaceND 1 ↦ (b x : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp b.contDiff
  let φ : 𝓢(SpaceND 1, ℂ) := hcomp.toSchwartzMap hsmooth
  have hφ_apply : ∀ x : SpaceND 1, φ x = (b x : ℂ) :=
    HasCompactSupport.toSchwartzMap_toFun hcomp hsmooth
  have htsupp_φ : tsupport (φ : SpaceND 1 → ℂ) ⊆ Metric.closedBall e0 (1 / 2) := by
    rw [show (φ : SpaceND 1 → ℂ) = fun x ↦ (b x : ℂ) from funext hφ_apply, ← b.tsupport_eq]
    exact closure_mono fun x hx ↦ by simpa using hx
  have htsupp_dφ : tsupport ((∂_{e0} φ : 𝓢(SpaceND 1, ℂ)) : SpaceND 1 → ℂ) ⊆
      Metric.closedBall e0 (1 / 2) := by
    refine closure_minimal (fun x hx ↦ by_contra fun hnot ↦ hx ?_) isClosed_closedBall
    have hzero : (φ : SpaceND 1 → ℂ) =ᶠ[𝓝 x] fun _ ↦ (0 : ℂ) := by
      filter_upwards [isClosed_closedBall.isOpen_compl.mem_nhds hnot] with y hy
      exact image_eq_zero_of_notMem_tsupport fun hmem ↦ hy (htsupp_φ hmem)
    rw [SchwartzMap.lineDerivOp_apply_eq_fderiv, hzero.fderiv_eq]; simp
  have hx0_pos : ∀ x ∈ Metric.ball e0 (3 / 4), (1 / 4 : ℝ) < x 0 := fun x hx ↦ by
    rw [Metric.mem_ball, dist_eq_norm] at hx
    have h1 : |x 0 - 1| ≤ ‖x - e0‖ := by
      simpa [e0] using PiLp.norm_apply_le (x - e0) (0 : Fin 1)
    linarith [(abs_lt.mp (h1.trans_lt hx)).1]
  have hnorm_eq : ∀ x : SpaceND 1, 0 < x 0 → ‖x‖ = x 0 := fun x hx ↦ by
    have hsq : ‖x‖ ^ 2 = (x 0) ^ 2 := by rw [EuclideanSpace.norm_sq_eq]; simp [sq_abs]
    nlinarith [norm_nonneg x]
  let f : SpaceND 1 → ℂ := fun x ↦ ((Real.log ‖x‖ : ℝ) : ℂ)
  let f' : SpaceND 1 → ℂ := fun x ↦ (((x 0)⁻¹ : ℝ) : ℂ)
  let f'' : SpaceND 1 → ℂ := fun x ↦ ((-((x 0) ^ 2)⁻¹ : ℝ) : ℂ)
  let p0 : SpaceND 1 →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 1 ↦ ℝ) (0 : Fin 1)
  have hf_deriv : ∀ x ∈ Metric.closedBall e0 (1 / 2), HasLineDerivAt ℝ f (f' x) x e0 :=
    fun x hx ↦ by
    have hxb : x ∈ Metric.ball e0 (3 / 4) := Metric.closedBall_subset_ball (by norm_num) hx
    have hpos : 0 < p0 x := by simp only [p0, PiLp.proj_apply]; linarith [hx0_pos x hxb]
    have h1 := (Real.hasDerivAt_log hpos.ne').comp_hasFDerivAt x p0.hasFDerivAt
    have h2 : HasLineDerivAt ℝ (fun y : SpaceND 1 ↦ ((Real.log (y 0) : ℝ) : ℂ)) (f' x) x e0 := by
      convert (Complex.ofRealCLM.hasFDerivAt.comp x h1).hasLineDerivAt e0 using 1
      · ext y; rfl
      · simp [f', p0, e0]
    refine h2.congr_of_eventuallyEq ?_
    filter_upwards [isOpen_ball.mem_nhds hxb] with y hy
    simp only [f, hnorm_eq y (by linarith [hx0_pos y hy])]
  have hf'_deriv : ∀ x ∈ Metric.closedBall e0 (1 / 2), HasLineDerivAt ℝ f' (f'' x) x e0 :=
      fun x hx ↦ by
    have hpos : 0 < p0 x := by
      simp only [p0, PiLp.proj_apply]
      linarith [hx0_pos x (Metric.closedBall_subset_ball (by norm_num) hx)]
    have h1 := (hasDerivAt_inv hpos.ne').comp_hasFDerivAt x p0.hasFDerivAt
    convert (Complex.ofRealCLM.hasFDerivAt.comp x h1).hasLineDerivAt e0 using 1
    · ext y; rfl
    · simp [f'', p0, e0]
  have hint_ball_mul : ∀ (h ψ : SpaceND 1 → ℂ), ContinuousOn h (Metric.ball e0 (3 / 4)) →
      Continuous ψ → tsupport ψ ⊆ Metric.closedBall e0 (1 / 2) →
      Integrable (fun x : SpaceND 1 ↦ h x * ψ x) volume := fun h ψ hh hψ hsupp ↦ by
    refine Continuous.integrable_of_hasCompactSupport ?_
      ((HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall e0 (1 / 2))
        ((subset_tsupport ψ).trans hsupp)).mul_left)
    rw [continuous_iff_continuousAt]; intro x
    by_cases hx : x ∈ Metric.ball e0 (3 / 4)
    · exact (hh.continuousAt (isOpen_ball.mem_nhds hx)).mul hψ.continuousAt
    · have hnot : x ∉ Metric.closedBall e0 (1 / 2) := fun hm ↦
        hx (Metric.closedBall_subset_ball (by norm_num) hm)
      refine (continuousAt_const (y := (0 : ℂ))).congr ?_
      filter_upwards [isClosed_closedBall.isOpen_compl.mem_nhds hnot] with y hy
      simp [image_eq_zero_of_notMem_tsupport fun hm ↦ hy (hsupp hm)]
  have hf'_cont : ContinuousOn f' (Metric.ball e0 (3 / 4)) :=
    Complex.continuous_ofReal.comp_continuousOn (p0.continuous.continuousOn.inv₀ fun x hx ↦ by
      simp only [p0, PiLp.proj_apply]; linarith [hx0_pos x hx])
  have hf''_cont : ContinuousOn f'' (Metric.ball e0 (3 / 4)) :=
    Complex.continuous_ofReal.comp_continuousOn
      ((p0.continuous.continuousOn.pow 2).inv₀ fun x hx ↦
        pow_ne_zero 2 (by simp only [p0, PiLp.proj_apply]; linarith [hx0_pos x hx])).neg
  let dφ : 𝓢(SpaceND 1, ℂ) := ∂_{e0} φ
  have hibp1 := integral_bilinear_hasLineDerivAt_right_eq_neg_left_of_integrable
    (B := ContinuousLinearMap.mul ℝ ℂ) (μ := volume) (v := e0)
    (f := f) (f' := f') (g := fun x ↦ dφ x) (g' := fun x ↦ (∂_{e0} dφ) x)
    (by simpa using hint_ball_mul f' dφ hf'_cont dφ.continuous htsupp_dφ)
    (by
      simpa [f, mul_comm] using
        integrable_schwartz_mul_of_isPolyLocInt_nd isPolyLocInt_log_norm_oneD (∂_{e0} dφ))
    (by
      simpa [f, mul_comm] using
        integrable_schwartz_mul_of_isPolyLocInt_nd isPolyLocInt_log_norm_oneD dφ)
    (fun x hx ↦ hf_deriv x (htsupp_dφ hx))
    (fun x _ ↦ by simpa [SchwartzMap.lineDerivOp_apply_eq_fderiv] using
      (dφ.smooth 2).differentiable (by simp) x |>.hasFDerivAt.hasLineDerivAt e0)
  have hibp2 := integral_bilinear_hasLineDerivAt_right_eq_neg_left_of_integrable
    (B := ContinuousLinearMap.mul ℝ ℂ) (μ := volume) (v := e0)
    (f := f') (f' := f'') (g := fun x ↦ φ x) (g' := fun x ↦ dφ x)
    (by simpa using hint_ball_mul f'' φ hf''_cont φ.continuous htsupp_φ)
    (by simpa using hint_ball_mul f' dφ hf'_cont dφ.continuous htsupp_dφ)
    (by simpa using hint_ball_mul f' φ hf'_cont φ.continuous htsupp_φ)
    (fun x hx ↦ hf'_deriv x (htsupp_φ hx))
    (fun x _ ↦ by simpa [dφ, SchwartzMap.lineDerivOp_apply_eq_fderiv] using
      (φ.smooth 2).differentiable (by simp) x |>.hasFDerivAt.hasLineDerivAt e0)
  have hbase : radPowTempered 1 (-2) =
      -laplacianTempered 1 (temperedOfPolyLocInt f isPolyLocInt_log_norm_oneD) := by
    unfold radPowTempered radPowTemperedAux
    rw [dite_eq_right (by norm_num), dite_eq_left ⟨rfl, rfl⟩]
  have heval : radPowTempered 1 (-2) φ = ((∫ x : SpaceND 1, ((x 0) ^ 2)⁻¹ * b x : ℝ) : ℂ) := by
    rw [hbase, neg_apply, laplacianTempered, Fin.sum_univ_one]
    simp only [TemperedDistribution.lineDerivOp_apply_apply,
      temperedOfPolyLocInt_apply, LineDeriv.lineDerivOp_neg, neg_neg]
    have hcomm : (∫ x : SpaceND 1, (∂_{e0} dφ) x * f x) = ∫ x : SpaceND 1, f x * (∂_{e0} dφ) x :=
      integral_congr_ae (.of_forall fun x ↦ mul_comm _ _)
    rw [show EuclideanSpace.single (0 : Fin 1) (1 : ℝ) = e0 from rfl,
      show ∂_{e0} φ = dφ from rfl, hcomm]
    simp only [ContinuousLinearMap.mul_apply'] at hibp1 hibp2
    rw [hibp1, hibp2, neg_neg, ← integral_neg]
    trans (∫ x : SpaceND 1, ((((x 0) ^ 2)⁻¹ * b x : ℝ) : ℂ))
    · exact integral_congr_ae (.of_forall fun x ↦ by
        simp only [f'', hφ_apply, ← Complex.ofReal_mul, ← Complex.ofReal_neg, neg_mul, neg_neg])
    · exact integral_ofReal
  have hint_real : Integrable (fun x : SpaceND 1 ↦ ((x 0) ^ 2)⁻¹ * b x) volume :=
    (Complex.reCLM.integrable_comp (hint_ball_mul f'' _ hf''_cont φ.continuous htsupp_φ)).neg.congr
      (.of_forall fun x ↦ by
        simp only [Pi.neg_apply, Complex.reCLM_apply, f'', hφ_apply,
          ← Complex.ofReal_mul, Complex.ofReal_re, neg_mul, neg_neg])
  have hpos : 0 < ∫ x : SpaceND 1, ((x 0) ^ 2)⁻¹ * b x := by
    refine (integral_pos_iff_support_of_nonneg
      (fun x ↦ mul_nonneg (inv_nonneg.mpr (sq_nonneg _)) b.nonneg) hint_real).mpr ?_
    refine lt_of_lt_of_le (isOpen_ball.measure_pos volume
      ⟨e0, Metric.mem_ball_self (by norm_num : (0 : ℝ) < 1 / 4)⟩) (measure_mono fun x hx ↦ ?_)
    have hb1 : b x = 1 := b.one_of_mem_closedBall (Metric.ball_subset_closedBall hx)
    simp only [Function.mem_support, hb1, mul_one, ne_eq, inv_eq_zero, sq_eq_zero_iff]
    linarith [hx0_pos x (Metric.ball_subset_ball (by norm_num) hx)]
  intro hzero
  have h0 : radPowTempered 1 (-2) φ = 0 := by simp [hzero]
  rw [heval, Complex.ofReal_eq_zero] at h0; linarith

private lemma laplacianTempered_radPowTempered_one_zero :
    laplacianTempered 1 (radPowTempered 1 0) = 0 := by
  rw [radPowTempered_eq_of_neg_dim_lt le_rfl (by norm_num)]
  ext φ
  let e0 : SpaceND 1 := EuclideanSpace.single (0 : Fin 1) (1 : ℝ)
  simp only [laplacianTempered, Fin.sum_univ_one, TemperedDistribution.lineDerivOp_apply_apply,
    temperedOfPolyLocInt_apply, LineDeriv.lineDerivOp_neg, neg_neg, zero_apply, Complex.ofReal_zero]
  have h1 : (∫ x : SpaceND 1, (∂_{e0} (∂_{e0} φ)) x * radPowFun 1 0 x) =
      ∫ x : SpaceND 1, (1 : ℂ) * (∂_{e0} (∂_{e0} φ)) x := by
    refine integral_congr_ae ?_
    filter_upwards [ae_ne_zero_spaceND le_rfl] with x hx
    simp [radPowFun_of_ne_zero _ hx]
  have hibp := integral_bilinear_hasLineDerivAt_right_eq_neg_left_of_integrable
    (B := ContinuousLinearMap.mul ℝ ℂ) (μ := volume) (v := e0)
    (f := fun _ : SpaceND 1 ↦ (1 : ℂ)) (f' := fun _ ↦ (0 : ℂ))
    (g := fun x ↦ (∂_{e0} φ) x) (g' := fun x ↦ (∂_{e0} (∂_{e0} φ)) x)
    (by simp) (by simpa using (∂_{e0} (∂_{e0} φ)).integrable (μ := volume))
    (by simpa using (∂_{e0} φ).integrable (μ := volume))
    (fun x _ ↦ (hasFDerivAt_const (1 : ℂ) x).hasLineDerivAt e0)
    (fun x _ ↦ by simpa [SchwartzMap.lineDerivOp_apply_eq_fderiv] using
      ((∂_{e0} φ).smooth 2).differentiable (by simp) x |>.hasFDerivAt.hasLineDerivAt e0)
  rw [show EuclideanSpace.single (0 : Fin 1) (1 : ℝ) = e0 from rfl, h1]
  simpa [ContinuousLinearMap.mul_apply'] using hibp

/-! ### Distributional Laplacian and Fourier transform of `r^λ` -/

private def regRadPowFun (n : ℕ) (lam ε : ℝ) (x : SpaceND n) : ℂ :=
  (((‖x‖ ^ 2 + ε ^ 2 : ℝ) ^ (lam / 2) : ℝ) : ℂ)

private lemma hasTemperateGrowth_regRadPowFun (n : ℕ) (lam : ℝ) {ε : ℝ} (hε : 0 < ε) :
    (regRadPowFun n lam ε).HasTemperateGrowth := by
  have heq : (fun x : SpaceND n ↦ (‖x‖ ^ 2 + ε ^ 2) ^ (lam / 2)) =
      fun x : SpaceND n ↦ (ε ^ 2) ^ (lam / 2) * (1 + ‖ε⁻¹ • x‖ ^ 2) ^ (lam / 2) := by
    ext x
    have h1 : ‖x‖ ^ 2 + ε ^ 2 = ε ^ 2 * (1 + ‖ε⁻¹ • x‖ ^ 2) := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hε.le), mul_pow, inv_pow]
      field_simp [hε.ne']
      ring
    rw [h1, Real.mul_rpow (sq_nonneg ε) (by positivity)]
  have hreal : (fun x : SpaceND n ↦ (‖x‖ ^ 2 + ε ^ 2) ^ (lam / 2)).HasTemperateGrowth := by
    rw [heq]; fun_prop
  exact Complex.ofRealCLM.hasTemperateGrowth.comp hreal

private lemma laplacian_regRadPowFun_eq (n : ℕ) (lam : ℝ) {ε : ℝ} (hε : 0 < ε) (x : SpaceND n) :
    (∑ i : Fin n,
        fderiv ℝ (fun y : SpaceND n ↦
          fderiv ℝ (regRadPowFun n lam ε) y (EuclideanSpace.single i (1 : ℝ))) x
          (EuclideanSpace.single i (1 : ℝ))) =
      (((lam * (lam + (n : ℝ) - 2) * (‖x‖ ^ 2 + ε ^ 2) ^ ((lam - 2) / 2) -
          lam * (lam - 2) * ε ^ 2 * (‖x‖ ^ 2 + ε ^ 2) ^ ((lam - 4) / 2) : ℝ)) : ℂ) := by
  have hA_pos : ∀ y : SpaceND n, 0 < ‖y‖ ^ 2 + ε ^ 2 := fun y ↦ by positivity
  have hA_fderiv : ∀ y : SpaceND n,
      HasFDerivAt (fun z : SpaceND n ↦ ‖z‖ ^ 2 + ε ^ 2) (2 • innerSL ℝ y) y := fun y ↦ by
    simpa using (TauCeti.hasFDerivAt_norm_sq_sub (0 : SpaceND n) y).add_const (ε ^ 2)
  have h1_fderiv : ∀ y : SpaceND n,
      HasFDerivAt (fun z : SpaceND n ↦ (‖z‖ ^ 2 + ε ^ 2) ^ (lam / 2))
        ((lam * (‖y‖ ^ 2 + ε ^ 2) ^ (lam / 2 - 1)) • innerSL ℝ y) y := fun y ↦ by
    have h := (hA_fderiv y).rpow_const (p := lam / 2) (Or.inl (hA_pos y).ne')
    convert h using 1; ext v; simp [smul_eq_mul]; ring
  have h1_val : ∀ (i : Fin n) (y : SpaceND n),
      fderiv ℝ (regRadPowFun n lam ε) y (EuclideanSpace.single i (1 : ℝ)) =
        (((lam * (‖y‖ ^ 2 + ε ^ 2) ^ (lam / 2 - 1) * y i : ℝ)) : ℂ) := fun i y ↦ by
    have hc : HasFDerivAt (regRadPowFun n lam ε)
        (Complex.ofRealCLM.comp ((lam * (‖y‖ ^ 2 + ε ^ 2) ^ (lam / 2 - 1)) • innerSL ℝ y)) y :=
      Complex.ofRealCLM.hasFDerivAt.comp y (h1_fderiv y)
    rw [hc.fderiv]
    simp [EuclideanSpace.inner_single_right, mul_assoc]
  have h2_val : ∀ i : Fin n,
      fderiv ℝ (fun y : SpaceND n ↦
        fderiv ℝ (regRadPowFun n lam ε) y (EuclideanSpace.single i (1 : ℝ))) x
        (EuclideanSpace.single i (1 : ℝ)) =
      (((lam * ((‖x‖ ^ 2 + ε ^ 2) ^ (lam / 2 - 1) +
          (lam - 2) * (‖x‖ ^ 2 + ε ^ 2) ^ (lam / 2 - 2) * (x i) ^ 2) : ℝ)) : ℂ) := fun i ↦ by
    have heq : (fun y : SpaceND n ↦
        fderiv ℝ (regRadPowFun n lam ε) y (EuclideanSpace.single i (1 : ℝ))) =
        fun y : SpaceND n ↦ (((lam * (‖y‖ ^ 2 + ε ^ 2) ^ (lam / 2 - 1) * y i : ℝ)) : ℂ) :=
      funext (h1_val i)
    rw [heq]
    have hpow : HasFDerivAt (fun z : SpaceND n ↦ (‖z‖ ^ 2 + ε ^ 2) ^ (lam / 2 - 1))
        (((lam - 2) * (‖x‖ ^ 2 + ε ^ 2) ^ (lam / 2 - 2)) • innerSL ℝ x) x := by
      have h := (hA_fderiv x).rpow_const (p := lam / 2 - 1) (Or.inl (hA_pos x).ne')
      convert h using 1; ext v
      simp only [smul_apply, smul_eq_mul,
        show lam / 2 - 1 - 1 = lam / 2 - 2 by ring]
      ring
    have hxi : HasFDerivAt (fun z : SpaceND n ↦ z i)
        (PiLp.proj 2 (fun _ : Fin n ↦ ℝ) i : SpaceND n →L[ℝ] ℝ) x :=
      (PiLp.proj 2 (fun _ : Fin n ↦ ℝ) i).hasFDerivAt
    have hprod : HasFDerivAt
        (fun y : SpaceND n ↦ lam * (‖y‖ ^ 2 + ε ^ 2) ^ (lam / 2 - 1) * y i) _ x :=
      ((hpow.smul hxi).const_mul lam).congr_of_eventuallyEq (.of_forall fun y ↦ by
        change lam * (‖y‖ ^ 2 + ε ^ 2) ^ (lam / 2 - 1) * y i =
          lam * ((‖y‖ ^ 2 + ε ^ 2) ^ (lam / 2 - 1) * y i)
        exact mul_assoc _ _ _)
    have hc : HasFDerivAt
        (fun y : SpaceND n ↦ (((lam * (‖y‖ ^ 2 + ε ^ 2) ^ (lam / 2 - 1) * y i : ℝ)) : ℂ)) _ x :=
      (Complex.ofRealCLM.hasFDerivAt.comp x hprod).congr_of_eventuallyEq (.of_forall fun _ ↦ rfl)
    rw [hc.fderiv]
    have hsingle : (EuclideanSpace.single i (1 : ℝ)) i = 1 := by simp
    have hstar : starRingEnd ℝ (x i) = x i := starRingEnd_self_apply (x i)
    simp only [ContinuousLinearMap.comp_apply, Complex.ofRealCLM_apply,
      smul_apply, add_apply, ContinuousLinearMap.smulRight_apply,
      innerSL_apply_apply, EuclideanSpace.inner_single_right, PiLp.proj_apply,
      hsingle, hstar, one_mul, smul_eq_mul]
    congr 1; ring
  have hsum : (∑ i : Fin n,
      fderiv ℝ (fun y : SpaceND n ↦
        fderiv ℝ (regRadPowFun n lam ε) y (EuclideanSpace.single i (1 : ℝ))) x
        (EuclideanSpace.single i (1 : ℝ))) =
      ∑ i : Fin n, (((lam * ((‖x‖ ^ 2 + ε ^ 2) ^ (lam / 2 - 1) +
        (lam - 2) * (‖x‖ ^ 2 + ε ^ 2) ^ (lam / 2 - 2) * (x i) ^ 2) : ℝ)) : ℂ) :=
    Finset.sum_congr rfl fun i _ ↦ h2_val i
  rw [hsum, ← Complex.ofReal_sum]
  congr 1
  have hnorm_sq : ∑ i : Fin n, (x i) ^ 2 = ‖x‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]; simp [Real.norm_eq_abs, sq_abs]
  rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul,
    ← Finset.mul_sum Finset.univ _ ((lam - 2) * (‖x‖ ^ 2 + ε ^ 2) ^ (lam / 2 - 2)), hnorm_sq]
  have hsplit : (‖x‖ ^ 2 + ε ^ 2) ^ (lam / 2 - 2) * ‖x‖ ^ 2 =
      (‖x‖ ^ 2 + ε ^ 2) ^ (lam / 2 - 1) - ε ^ 2 * (‖x‖ ^ 2 + ε ^ 2) ^ (lam / 2 - 2) := by
    have h1 : (‖x‖ ^ 2 + ε ^ 2) ^ (lam / 2 - 1) =
        (‖x‖ ^ 2 + ε ^ 2) * (‖x‖ ^ 2 + ε ^ 2) ^ (lam / 2 - 2) := by
      conv_lhs => rw [show lam / 2 - 1 = 1 + (lam / 2 - 2) by ring,
        Real.rpow_add (hA_pos x), Real.rpow_one]
    linarith
  have he1 : lam / 2 - 1 = (lam - 2) / 2 := by ring
  have he2 : lam / 2 - 2 = (lam - 4) / 2 := by ring
  rw [mul_assoc (lam - 2), hsplit, he1, he2]; ring

/-- For `1 ≤ n` and `-(n : ℝ) + 2 < lam`, `\Delta r^λ = λ(λ + n - 2) r^{λ - 2}` in `𝓢'(ℝ^n, ℂ)`. -/
theorem laplacian_radPowTempered_of_neg_dim_add_two_lt {n : ℕ} (hn : 1 ≤ n) {lam : ℝ}
    (hlam : -(n : ℝ) + 2 < lam) :
    laplacianTempered n (radPowTempered n lam) =
      ((lam * (lam + (n : ℝ) - 2) : ℝ) : ℂ) • radPowTempered n (lam - 2) := by
  have := nontrivial_spaceND hn
  rw [radPowTempered_eq_of_neg_dim_lt hn (by linarith),
    radPowTempered_eq_of_neg_dim_lt hn (by linarith)]
  ext φ
  let h1 : IsPolyLocInt (radPowFun n (lam : ℂ)) :=
    isPolyLocInt_radPowFun hn (by simpa using (by linarith : -(n : ℝ) < lam))
  let h2 : IsPolyLocInt (radPowFun n ((lam - 2 : ℝ) : ℂ)) :=
    isPolyLocInt_radPowFun hn (by simpa using (by linarith : -(n : ℝ) < lam - 2))
  have h1_eq : temperedOfPolyLocInt (radPowFun n (lam : ℂ)) h1 =
      temperedOfPolyLocInt (radPowFun n (lam : ℂ))
        (isPolyLocInt_radPowFun hn (by simpa using (by linarith : -(n : ℝ) < lam))) := by
    ext ψ; rfl
  have h2_eq : temperedOfPolyLocInt (radPowFun n ((lam - 2 : ℝ) : ℂ)) h2 =
      temperedOfPolyLocInt (radPowFun n ((lam - 2 : ℝ) : ℂ))
        (isPolyLocInt_radPowFun hn (by simpa using (by linarith : -(n : ℝ) < lam - 2))) := by
    ext ψ; rfl
  rw [← h1_eq, ← h2_eq]
  simp only [laplacianTempered, temperedOfPolyLocInt_apply, smul_apply, smul_eq_mul]
  let c : ℝ := lam * (lam + (n : ℝ) - 2)
  let c₂ : ℝ := lam * (lam - 2)
  have hdom_fn : ∀ α : ℝ, -(n : ℝ) < α →
      ∃ M : ℝ, 0 < M ∧ ∀ x ≠ (0 : SpaceND n), ∀ ε ∈ Set.Ioo (0 : ℝ) 1,
        (‖x‖ ^ 2 + ε ^ 2) ^ (α / 2) ≤ M * (‖x‖ ^ α + 1) := by
    intro α hα
    by_cases hα0 : α ≤ 0
    · refine ⟨1, zero_lt_one, fun x hx ε hε ↦ ?_⟩
      have hle := TauCeti.sq_add_rpow_le (norm_ne_zero_iff.mpr hx) (sq_nonneg ε)
        (div_nonpos_of_nonpos_of_nonneg hα0 zero_le_two)
      have hr0 : (‖x‖ ^ 2 + 0) ^ (α / 2) = ‖x‖ ^ α := by
        rw [add_zero, Real.sq_rpow_div_two (norm_nonneg x)]
      linarith [Real.rpow_nonneg (norm_nonneg x) α]
    · push Not at hα0
      let M : ℝ := max (2 ^ (α / 2)) 1
      refine ⟨M, by positivity, fun x _ ε hε ↦ ?_⟩
      have hle1 : (‖x‖ ^ 2 + ε ^ 2) ^ (α / 2) ≤ (‖x‖ ^ 2 + 1) ^ (α / 2) :=
        Real.rpow_le_rpow (by positivity) (by nlinarith [hε.1, hε.2]) (by positivity)
      have hle2 : (‖x‖ ^ 2 + 1) ^ (α / 2) ≤ 2 ^ (α / 2) * (1 + (‖x‖ ^ 2) ^ (α / 2)) := by
        by_cases hx1 : ‖x‖ ≤ 1
        · calc (‖x‖ ^ 2 + 1) ^ (α / 2) ≤ (2 : ℝ) ^ (α / 2) :=
              Real.rpow_le_rpow (by positivity) (by nlinarith [norm_nonneg x]) (by positivity)
            _ ≤ 2 ^ (α / 2) * (1 + (‖x‖ ^ 2) ^ (α / 2)) := by
              nlinarith [Real.rpow_pos_of_pos zero_lt_two (α / 2),
                Real.rpow_nonneg (sq_nonneg ‖x‖) (α / 2)]
        · push Not at hx1
          calc (‖x‖ ^ 2 + 1) ^ (α / 2) ≤ (2 * ‖x‖ ^ 2) ^ (α / 2) :=
              Real.rpow_le_rpow (by positivity) (by nlinarith) (by positivity)
            _ = 2 ^ (α / 2) * (‖x‖ ^ 2) ^ (α / 2) :=
              Real.mul_rpow zero_le_two (sq_nonneg ‖x‖)
            _ ≤ 2 ^ (α / 2) * (1 + (‖x‖ ^ 2) ^ (α / 2)) := by
              nlinarith [Real.rpow_pos_of_pos zero_lt_two (α / 2)]
      rw [Real.sq_rpow_div_two (norm_nonneg x)] at hle2
      calc (‖x‖ ^ 2 + ε ^ 2) ^ (α / 2) ≤ 2 ^ (α / 2) * (1 + ‖x‖ ^ α) := hle1.trans hle2
        _ ≤ M * (‖x‖ ^ α + 1) := by
            have := le_max_left (2 ^ (α / 2)) (1 : ℝ)
            nlinarith [Real.rpow_nonneg (norm_nonneg x) α]
  have hint_bound : ∀ (ψ : 𝓢(SpaceND n, ℂ)) {α : ℝ}, -(n : ℝ) < α →
      Integrable (fun x : SpaceND n ↦ ‖ψ x‖ * (‖x‖ ^ α + 1)) volume := by
    intro ψ α hα
    have hi1 : Integrable (fun x : SpaceND n ↦ ψ x * radPowFun n (α : ℂ) x) volume :=
      integrable_schwartz_mul_of_isPolyLocInt_nd
        (isPolyLocInt_radPowFun hn (by simpa using hα)) ψ
    have hi2 : Integrable (fun x : SpaceND n ↦ ψ x * (1 : ℂ)) volume := by
      simpa using ψ.integrable
    refine (hi1.norm.add hi2.norm).congr ?_
    filter_upwards [ae_ne_zero_spaceND hn] with x hx
    simp [norm_radPowFun_of_ne_zero (α : ℂ) hx, left_distrib]
  have hsum_int : ∀ (s : Finset (Fin n)) (F : Fin n → SpaceND n → ℂ),
      (∀ i ∈ s, Integrable (F i) volume) →
      Integrable (fun x : SpaceND n ↦ ∑ i ∈ s, F i x) volume ∧
        (∫ x : SpaceND n, ∑ i ∈ s, F i x) = ∑ i ∈ s, ∫ x : SpaceND n, F i x := by
    intro s F hF
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      obtain ⟨hint_s, hval_s⟩ := ih fun i hi ↦ hF i (Finset.mem_insert_of_mem hi)
      have ha_int := hF a (Finset.mem_insert_self a s)
      simp only [Finset.sum_insert ha]
      exact ⟨ha_int.add hint_s, by rw [integral_add ha_int hint_s, hval_s]⟩
  have hbr_cont : Continuous (japaneseBracket : SpaceND n → ℝ) :=
    Real.continuous_sqrt.comp (continuous_const.add (continuous_norm.pow 2))
  have htg_mul : ∀ (g : SpaceND n → ℂ) (hg : g.HasTemperateGrowth) (ψ : 𝓢(SpaceND n, ℂ)),
      Integrable (fun x : SpaceND n ↦ g x * ψ x) volume := by
    intro g hg ψ
    obtain ⟨k, C, hC⟩ := hg.2 0
    have hpoly_meas : AEStronglyMeasurable (fun x : SpaceND n ↦ (((1 + ‖x‖) ^ k : ℝ) : ℂ)) volume :=
      (Complex.continuous_ofReal.comp
        ((continuous_const.add continuous_norm).pow k)).aestronglyMeasurable
    have hprod_m : AEStronglyMeasurable
        (fun x : SpaceND n ↦ ‖(((1 + ‖x‖) ^ k : ℝ) : ℂ)‖ *
          japaneseBracket x ^ (-((k + n + 1 : ℕ) : ℝ))) volume :=
      hpoly_meas.norm.mul ((hbr_cont.rpow_const
        fun x ↦ Or.inl (japaneseBracket_pos x).ne').aestronglyMeasurable)
    have hpoly : IsPolyLocInt (fun x : SpaceND n ↦ (((1 + ‖x‖) ^ k : ℝ) : ℂ)) := by
      refine ⟨hpoly_meas, k + n + 1, ?_⟩
      rw [← integrableOn_univ, ← Set.union_compl_self (Metric.ball (0 : SpaceND n) 1)]
      refine IntegrableOn.union ?_ ?_
      · refine ((integrableOn_const (hs := measure_ball_lt_top.ne)
            (C := (2 : ℝ) ^ k)).mono' hprod_m.restrict ?_)
        rw [ae_restrict_iff' measurableSet_ball]; refine .of_forall fun x hx ↦ ?_
        rw [Metric.mem_ball, dist_zero_right] at hx
        rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _)
          (Real.rpow_nonneg (japaneseBracket_pos x).le _)), Complex.norm_real,
          Real.norm_of_nonneg (pow_nonneg (by positivity) _)]
        calc (1 + ‖x‖) ^ k * japaneseBracket x ^ (-((k + n + 1 : ℕ) : ℝ))
            ≤ (1 + ‖x‖) ^ k * 1 :=
              mul_le_mul_of_nonneg_left
                (Real.rpow_le_one_of_one_le_of_nonpos (x := japaneseBracket x)
                  (one_le_japaneseBracket x)
                  (neg_nonpos.mpr (Nat.cast_nonneg (α := ℝ) (k + n + 1))))
                (by positivity)
          _ ≤ 2 ^ k := by
              rw [mul_one]; exact pow_le_pow_left₀ (by positivity) (by linarith) k
      · refine ((integrableOn_norm_rpow_compl_ball hn (β := -(n : ℝ) - 1) (by linarith)).const_mul
            ((2 : ℝ) ^ k)).mono' hprod_m.restrict ?_
        rw [ae_restrict_iff' measurableSet_ball.compl]; refine .of_forall fun x hx ↦ ?_
        rw [mem_compl_iff, Metric.mem_ball, dist_zero_right, not_lt] at hx
        rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _)
          (Real.rpow_nonneg (japaneseBracket_pos x).le _)), Complex.norm_real,
          Real.norm_of_nonneg (pow_nonneg (by positivity) _)]
        have h1 : (1 + ‖x‖) ^ k ≤ 2 ^ k * ‖x‖ ^ k := by
          calc (1 + ‖x‖) ^ k ≤ (2 * ‖x‖) ^ k := pow_le_pow_left₀ (by positivity) (by linarith) k
            _ = 2 ^ k * ‖x‖ ^ k := mul_pow 2 ‖x‖ k
        have hxpos : 0 < ‖x‖ := by linarith
        have h2 : japaneseBracket x ^ (-((k + n + 1 : ℕ) : ℝ)) ≤ ‖x‖ ^ (-((k + n + 1 : ℕ) : ℝ)) :=
          Real.rpow_le_rpow_of_nonpos (x := ‖x‖) (y := japaneseBracket x)
            hxpos (norm_le_japaneseBracket x)
            (neg_nonpos.mpr (Nat.cast_nonneg (α := ℝ) (k + n + 1)))
        calc (1 + ‖x‖) ^ k * japaneseBracket x ^ (-((k + n + 1 : ℕ) : ℝ))
            ≤ (2 ^ k * ‖x‖ ^ k) * ‖x‖ ^ (-((k + n + 1 : ℕ) : ℝ)) :=
              mul_le_mul h1 h2 (Real.rpow_nonneg (japaneseBracket_pos x).le _) (by positivity)
          _ = 2 ^ k * (‖x‖ ^ (k : ℝ) * ‖x‖ ^ (-((k + n + 1 : ℕ) : ℝ))) := by
              rw [Real.rpow_natCast]; ring
          _ = 2 ^ k * ‖x‖ ^ (-(n : ℝ) - 1) := by
              rw [← Real.rpow_add hxpos,
                show (k : ℝ) + -((k + n + 1 : ℕ) : ℝ) = -(n : ℝ) - 1 by push_cast; ring]
    refine ((integrable_schwartz_mul_of_isPolyLocInt_nd hpoly ψ).norm.const_mul (max C 0)).mono'
      (hg.1.continuous.aestronglyMeasurable.mul ψ.continuous.aestronglyMeasurable)
      (.of_forall fun x ↦ ?_)
    have hk := hC x
    rw [norm_iteratedFDeriv_zero] at hk
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (pow_nonneg (by positivity) _),
      mul_comm ‖ψ x‖ _, ← mul_assoc]
    have hCk : C * (1 + ‖x‖) ^ k ≤ max C 0 * (1 + ‖x‖) ^ k :=
      mul_le_mul_of_nonneg_right (le_max_left C 0) (pow_nonneg (by positivity) k)
    exact mul_le_mul_of_nonneg_right (hk.trans hCk) (norm_nonneg _)
  -- Pass to the limit `ε → 0⁺` via the smooth temperate regularization `regRadPowFun n lam ε`.
  let ψLap : 𝓢(SpaceND n, ℂ) :=
    ∑ i : Fin n, LineDeriv.lineDerivOp (EuclideanSpace.single i (1 : ℝ))
      (LineDeriv.lineDerivOp (EuclideanSpace.single i (1 : ℝ)) φ)
  have hibp1 : ∀ (g : SpaceND n → ℂ) (hg : g.HasTemperateGrowth) (ψ : 𝓢(SpaceND n, ℂ)) (i : Fin n),
      (∫ x : SpaceND n, (∂_{EuclideanSpace.single i (1 : ℝ)} ψ) x * g x) =
        -∫ x : SpaceND n, ψ x * fderiv ℝ g x (EuclideanSpace.single i (1 : ℝ)) := fun g hg ψ i ↦ by
    have hg1 := hg.fderiv_apply (EuclideanSpace.single i (1 : ℝ))
    have h1 := htg_mul g hg (∂_{EuclideanSpace.single i (1 : ℝ)} ψ)
    have h := integral_bilinear_hasLineDerivAt_right_eq_neg_left_of_integrable
      (B := ContinuousLinearMap.mul ℝ ℂ)
      (by simpa [SchwartzMap.lineDerivOp_apply_eq_fderiv, mul_comm] using h1)
      (by simpa [mul_comm] using htg_mul _ hg1 ψ)
      (by simpa [mul_comm] using htg_mul g hg ψ)
      (fun x _ ↦ (ψ.smooth 2).differentiable (by simp) x |>.hasFDerivAt.hasLineDerivAt
        (EuclideanSpace.single i (1 : ℝ)))
      (fun x _ ↦ (hg.1.differentiable (by simp) x).hasFDerivAt.hasLineDerivAt
        (EuclideanSpace.single i (1 : ℝ)))
    have h' : (∫ x : SpaceND n, (fderiv ℝ g x) (EuclideanSpace.single i (1 : ℝ)) * ψ x) =
        -∫ x : SpaceND n, (∂_{EuclideanSpace.single i (1 : ℝ)} ψ) x * g x := by
      simpa [SchwartzMap.lineDerivOp_apply_eq_fderiv, mul_comm] using h
    calc (∫ x : SpaceND n, (∂_{EuclideanSpace.single i (1 : ℝ)} ψ) x * g x)
        = -(-∫ x : SpaceND n, (∂_{EuclideanSpace.single i (1 : ℝ)} ψ) x * g x) := (neg_neg _).symm
      _ = -∫ x : SpaceND n, (fderiv ℝ g x) (EuclideanSpace.single i (1 : ℝ)) * ψ x := by rw [← h']
      _ = -∫ x : SpaceND n, ψ x * fderiv ℝ g x (EuclideanSpace.single i (1 : ℝ)) := by
          congr 2; ext x; ring
  have hid_eps : ∀ ε ∈ Set.Ioo (0 : ℝ) 1,
      (∫ x : SpaceND n, ψLap x * regRadPowFun n lam ε x) =
        ∫ x : SpaceND n, φ x *
          (((c * (‖x‖ ^ 2 + ε ^ 2) ^ ((lam - 2) / 2) -
            c₂ * ε ^ 2 * (‖x‖ ^ 2 + ε ^ 2) ^ ((lam - 4) / 2) : ℝ)) : ℂ) := by
    intro ε hε
    have htg := hasTemperateGrowth_regRadPowFun n lam hε.1
    simp only [ψLap, sum_apply, Finset.sum_mul]
    rw [(hsum_int _ _ fun i _ ↦ by simpa [mul_comm] using htg_mul _ htg _).2]
    have hstep : ∀ i : Fin n,
        (∫ x : SpaceND n,
          (LineDeriv.lineDerivOp (EuclideanSpace.single i (1 : ℝ))
            (LineDeriv.lineDerivOp (EuclideanSpace.single i (1 : ℝ)) φ) x) *
            regRadPowFun n lam ε x) =
          ∫ x : SpaceND n, φ x *
            fderiv ℝ (fun y : SpaceND n ↦
              fderiv ℝ (regRadPowFun n lam ε) y (EuclideanSpace.single i (1 : ℝ))) x
              (EuclideanSpace.single i (1 : ℝ)) := fun i ↦ by
      rw [hibp1 (regRadPowFun n lam ε) htg (LineDeriv.lineDerivOp _ φ) i,
        hibp1 _ (htg.fderiv_apply (EuclideanSpace.single i (1 : ℝ))) φ i, neg_neg]
    simp_rw [hstep]
    rw [← (hsum_int _ _ fun i _ ↦ by
      simpa [mul_comm] using htg_mul _
        ((htg.fderiv_apply (EuclideanSpace.single i (1 : ℝ))).fderiv_apply
          (EuclideanSpace.single i (1 : ℝ))) φ).2]
    refine integral_congr_ae (.of_forall fun x ↦ ?_)
    dsimp only [c, c₂]
    simp_rw [← Finset.mul_sum, laplacian_regRadPowFun_eq n lam hε.1 x]
  obtain ⟨M₁, hM₁, hdom₁⟩ := hdom_fn lam (by linarith)
  obtain ⟨M₂, hM₂, hdom₂⟩ := hdom_fn (lam - 2) (by linarith)
  have hlim_lhs : Tendsto (fun ε : ℝ ↦ ∫ x : SpaceND n, ψLap x * regRadPowFun n lam ε x)
      (𝓝[>] 0) (𝓝 (∫ x : SpaceND n, ψLap x * radPowFun n (lam : ℂ) x)) := by
    refine tendsto_integral_filter_of_dominated_convergence
      (fun x ↦ ‖ψLap x‖ * (M₁ * (‖x‖ ^ lam + 1)))
      (Filter.Eventually.of_forall fun ε ↦
        (ψLap.continuous.aestronglyMeasurable.mul
          (Complex.measurable_ofReal.comp
            ((by fun_prop : Measurable fun x : SpaceND n ↦ ‖x‖ ^ 2 + ε ^ 2).pow_const
              (lam / 2))).aestronglyMeasurable))
      ?_ (((hint_bound ψLap (α := lam) (by linarith)).const_mul M₁).congr
        (.of_forall fun x ↦ by ring)) ?_
    · filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with ε hε
      filter_upwards [ae_ne_zero_spaceND hn] with x hx
      rw [norm_mul, regRadPowFun, Complex.norm_real,
        Real.norm_of_nonneg (Real.rpow_nonneg (by positivity) _)]
      exact mul_le_mul_of_nonneg_left (hdom₁ x hx ε hε) (norm_nonneg _)
    · filter_upwards [ae_ne_zero_spaceND hn] with x hx
      refine Tendsto.const_mul (ψLap x) ?_
      rw [radPowFun_of_ne_zero (lam : ℂ) hx, ← Complex.ofReal_cpow (norm_nonneg x)]
      refine Complex.continuous_ofReal.continuousAt.tendsto.comp ?_
      have ht := TauCeti.tendsto_sq_add_rpow (norm_ne_zero_iff.mpr hx) (lam / 2)
      rw [add_zero, Real.sq_rpow_div_two (norm_nonneg x)] at ht
      have heps2 : Tendsto (fun ε : ℝ ↦ ε ^ 2) (𝓝[>] 0) (𝓝[>] 0) := by
        simpa using ((continuous_pow 2).continuousWithinAt (s := Set.Ioi (0 : ℝ))
          (x := (0 : ℝ))).tendsto_nhdsWithin fun _ hε ↦ sq_pos_of_pos hε
      exact ht.comp heps2
  have hlim_rhs : Tendsto (fun ε : ℝ ↦ ∫ x : SpaceND n, φ x *
        (((c * (‖x‖ ^ 2 + ε ^ 2) ^ ((lam - 2) / 2) -
          c₂ * ε ^ 2 * (‖x‖ ^ 2 + ε ^ 2) ^ ((lam - 4) / 2) : ℝ)) : ℂ))
      (𝓝[>] 0) (𝓝 (∫ x : SpaceND n, φ x * (((c : ℂ)) * radPowFun n ((lam - 2 : ℝ) : ℂ) x))) := by
    refine tendsto_integral_filter_of_dominated_convergence
      (fun x ↦ ‖φ x‖ * ((|c| + |c₂|) * (M₂ * (‖x‖ ^ (lam - 2) + 1))))
      (Filter.Eventually.of_forall fun ε ↦
        (φ.continuous.aestronglyMeasurable.mul (by fun_prop)))
      ?_ (((hint_bound φ (α := lam - 2) (by linarith)).const_mul ((|c| + |c₂|) * M₂)).congr
        (.of_forall fun x ↦ by ring)) ?_
    · filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with ε hε
      filter_upwards [ae_ne_zero_spaceND hn] with x hx
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      have hterm2 : ε ^ 2 * (‖x‖ ^ 2 + ε ^ 2) ^ ((lam - 4) / 2) ≤
          (‖x‖ ^ 2 + ε ^ 2) ^ ((lam - 2) / 2) := by
        have hA : 0 < ‖x‖ ^ 2 + ε ^ 2 := by positivity
        calc ε ^ 2 * (‖x‖ ^ 2 + ε ^ 2) ^ ((lam - 4) / 2)
            ≤ (‖x‖ ^ 2 + ε ^ 2) * (‖x‖ ^ 2 + ε ^ 2) ^ ((lam - 4) / 2) :=
              mul_le_mul_of_nonneg_right (by linarith [sq_nonneg ‖x‖]) (Real.rpow_nonneg hA.le _)
          _ = (‖x‖ ^ 2 + ε ^ 2) ^ ((lam - 2) / 2) := by
              conv_rhs => rw [show (lam - 2) / 2 = 1 + (lam - 4) / 2 by ring,
                Real.rpow_add hA, Real.rpow_one]
      have ha1 : |c * (‖x‖ ^ 2 + ε ^ 2) ^ ((lam - 2) / 2)| =
          |c| * (‖x‖ ^ 2 + ε ^ 2) ^ ((lam - 2) / 2) := by
        rw [abs_mul, abs_of_nonneg (Real.rpow_nonneg (by positivity) _)]
      have ha2 : |c₂ * ε ^ 2 * (‖x‖ ^ 2 + ε ^ 2) ^ ((lam - 4) / 2)| =
          |c₂| * (ε ^ 2 * (‖x‖ ^ 2 + ε ^ 2) ^ ((lam - 4) / 2)) := by
        rw [abs_mul, abs_mul, abs_of_nonneg (sq_nonneg ε),
          abs_of_nonneg (Real.rpow_nonneg (by positivity) _), mul_assoc]
      have habs : |c * (‖x‖ ^ 2 + ε ^ 2) ^ ((lam - 2) / 2) -
          c₂ * ε ^ 2 * (‖x‖ ^ 2 + ε ^ 2) ^ ((lam - 4) / 2)| ≤
          (|c| + |c₂|) * (M₂ * (‖x‖ ^ (lam - 2) + 1)) := by
        calc |c * (‖x‖ ^ 2 + ε ^ 2) ^ ((lam - 2) / 2) -
              c₂ * ε ^ 2 * (‖x‖ ^ 2 + ε ^ 2) ^ ((lam - 4) / 2)|
            ≤ |c * (‖x‖ ^ 2 + ε ^ 2) ^ ((lam - 2) / 2)| +
              |c₂ * ε ^ 2 * (‖x‖ ^ 2 + ε ^ 2) ^ ((lam - 4) / 2)| := abs_sub _ _
          _ = |c| * (‖x‖ ^ 2 + ε ^ 2) ^ ((lam - 2) / 2) +
              |c₂| * (ε ^ 2 * (‖x‖ ^ 2 + ε ^ 2) ^ ((lam - 4) / 2)) := by rw [ha1, ha2]
          _ ≤ (|c| + |c₂|) * (‖x‖ ^ 2 + ε ^ 2) ^ ((lam - 2) / 2) := by
              nlinarith [abs_nonneg c, abs_nonneg c₂]
          _ ≤ (|c| + |c₂|) * (M₂ * (‖x‖ ^ (lam - 2) + 1)) :=
              mul_le_mul_of_nonneg_left (hdom₂ x hx ε hε) (by positivity)
      exact mul_le_mul_of_nonneg_left habs (norm_nonneg _)
    · filter_upwards [ae_ne_zero_spaceND hn] with x hx
      refine Tendsto.const_mul (φ x) ?_
      rw [radPowFun_of_ne_zero ((lam - 2 : ℝ) : ℂ) hx, ← Complex.ofReal_cpow (norm_nonneg x),
        ← Complex.ofReal_mul]
      refine Complex.continuous_ofReal.continuousAt.tendsto.comp ?_
      have heps2 : Tendsto (fun ε : ℝ ↦ ε ^ 2) (𝓝[>] 0) (𝓝[>] 0) := by
        simpa using ((continuous_pow 2).continuousWithinAt (s := Set.Ioi (0 : ℝ))
          (x := (0 : ℝ))).tendsto_nhdsWithin fun _ hε ↦ sq_pos_of_pos hε
      have ht1 := (TauCeti.tendsto_sq_add_rpow (norm_ne_zero_iff.mpr hx) ((lam - 2) / 2)).comp heps2
      rw [add_zero, Real.sq_rpow_div_two (norm_nonneg x)] at ht1
      have ht2 := (TauCeti.tendsto_sq_add_rpow (norm_ne_zero_iff.mpr hx) ((lam - 4) / 2)).comp heps2
      have hmul2 : Tendsto (fun ε : ℝ ↦ c₂ * ε ^ 2 * (‖x‖ ^ 2 + ε ^ 2) ^ ((lam - 4) / 2))
          (𝓝[>] 0) (𝓝 (c₂ * (0 : ℝ) ^ 2 * (‖x‖ ^ 2 + 0) ^ ((lam - 4) / 2))) :=
        (((tendsto_nhdsWithin_of_tendsto_nhds ((continuous_pow 2).tendsto 0)).const_mul c₂).mul ht2)
      have hsub := (ht1.const_mul c).sub hmul2
      simpa [zero_pow (by norm_num : 2 ≠ 0)] using hsub
  have heq_lim := tendsto_nhds_unique
    (hlim_lhs.congr' (by filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with ε hε using hid_eps ε hε))
    hlim_rhs
  have hsum_lhs : (∑ i : Fin n,
      ∫ x : SpaceND n, (LineDeriv.lineDerivOp (EuclideanSpace.single i (1 : ℝ))
        (LineDeriv.lineDerivOp (EuclideanSpace.single i (1 : ℝ)) φ) x) *
          radPowFun n (lam : ℂ) x) =
      ∫ x : SpaceND n, ψLap x * radPowFun n (lam : ℂ) x := by
    simp only [ψLap, sum_apply, Finset.sum_mul]
    exact (hsum_int _ _ fun i _ ↦ integrable_schwartz_mul_of_isPolyLocInt_nd h1 _).2.symm
  have hmul_rhs : (∫ x : SpaceND n, φ x * (((c : ℂ)) * radPowFun n ((lam - 2 : ℝ) : ℂ) x)) =
      (c : ℂ) * ∫ x : SpaceND n, φ x * radPowFun n ((lam - 2 : ℝ) : ℂ) x := by
    rw [← integral_const_mul]; congr 1; ext x; ring
  rw [← hsum_lhs, hmul_rhs] at heq_lim
  simp only [sum_apply, TemperedDistribution.lineDerivOp_apply_apply,
    temperedOfPolyLocInt_apply, LineDeriv.lineDerivOp_neg, neg_neg]
  exact heq_lim

private lemma radPowTemperedAux_eq_of_neg_dim_lt {n : ℕ} (hn : 1 ≤ n) (k : ℕ) {lam : ℝ}
    (hlam : -(n : ℝ) < lam) :
    radPowTemperedAux n k lam =
      temperedOfPolyLocInt (radPowFun n (lam : ℂ))
        (isPolyLocInt_radPowFun hn (by simpa using hlam)) := by
  cases k <;> simp [radPowTemperedAux, hn, hlam]

private lemma radPow_factor_ne_zero {n : ℕ} (hn : 1 ≤ n) {lam : ℝ} (hlam_le : lam ≤ -(n : ℝ))
    (hnot12 : ¬ (n = 1 ∧ lam = -2)) (h0 : lam ≠ -(n : ℝ)) : (lam + 2) * (lam + (n : ℝ)) ≠ 0 := by
  refine mul_ne_zero (fun h2 ↦ ?_) (fun h ↦ h0 (by linarith))
  have hn_le : n ≤ 2 := by exact_mod_cast (by linarith : (n : ℝ) ≤ 2)
  rcases (by omega : n = 1 ∨ n = 2) with rfl | rfl
  · exact hnot12 ⟨rfl, by linarith⟩
  · exact h0 (by norm_num; linarith)

/-- Recursive relation `r^λ = ((λ + 2)(λ + n))⁻¹ \Delta r^{λ + 2}` for `1 ≤ n`, `λ ≤ -n`,
`(n, λ) ≠ (1, -2)`, and `λ ∉ {-n - 2k : k ∈ ℕ}` (since `n = 1, λ = -2` uses the non-recursive
base case `r^{-2} = -\Delta(\log |x|)`). -/
theorem radPowTempered_eq_inv_smul_laplacian {n : ℕ} (hn : 1 ≤ n) {lam : ℝ}
    (hlam_le : lam ≤ -(n : ℝ)) (hnot12 : ¬ (n = 1 ∧ lam = -2))
    (hpole : ∀ k : ℕ, lam ≠ -(n : ℝ) - 2 * (k : ℝ)) :
    radPowTempered n lam =
      ((((lam + 2) * (lam + (n : ℝ)) : ℝ) : ℂ)⁻¹) •
        laplacianTempered n (radPowTempered n (lam + 2)) := by
  have hnot : ¬ (1 ≤ n ∧ -(n : ℝ) < lam) := fun h ↦ by linarith [h.2]
  have hprod := radPow_factor_ne_zero hn hlam_le hnot12 (by simpa using hpole 0)
  unfold radPowTempered
  rw [radPowTemperedAux, dite_eq_right hnot, dite_eq_right hnot12, ite_eq_right hprod]
  congr 2
  by_cases hnext : -(n : ℝ) < lam + 2
  · rw [radPowTemperedAux_eq_of_neg_dim_lt hn _ hnext,
      radPowTemperedAux_eq_of_neg_dim_lt hn _ hnext]
  · push Not at hnext
    have hfl : Nat.floor ((-lam - (n : ℝ)) / 2) = Nat.floor ((-(lam + 2) - (n : ℝ)) / 2) + 1 := by
      rw [show (-lam - (n : ℝ)) / 2 = (-(lam + 2) - (n : ℝ)) / 2 + 1 by ring,
        Nat.floor_add_one (by linarith)]
    rw [hfl]

/-- **Distributional Laplacian of `r^λ`** (`Section 7`, line 617): for `1 ≤ n` and any `λ ∈ ℝ`
with `λ, λ - 2 ∉ {-n - 2k : k ∈ ℕ}`, `\Delta r^λ = λ(λ + n - 2) r^{λ - 2}` in `𝓢'(ℝ^n, ℂ)`
(covering the `1 ≤ n` meromorphic continuation, including `n = 1, λ = 0` via `\Delta 1 = 0`). -/
theorem laplacian_radPowTempered {n : ℕ} (hn : 1 ≤ n) {lam : ℝ}
    (hpole : ∀ k : ℕ, lam ≠ -(n : ℝ) - 2 * (k : ℝ))
    (hpole2 : ∀ k : ℕ, lam - 2 ≠ -(n : ℝ) - 2 * (k : ℝ)) :
    laplacianTempered n (radPowTempered n lam) =
      ((lam * (lam + (n : ℝ) - 2) : ℝ) : ℂ) • radPowTempered n (lam - 2) := by
  by_cases hgt : -(n : ℝ) + 2 < lam
  · exact laplacian_radPowTempered_of_neg_dim_add_two_lt hn hgt
  · push Not at hgt
    by_cases h10 : n = 1 ∧ lam = 0
    · rcases h10 with ⟨rfl, rfl⟩; simp [laplacianTempered_radPowTempered_one_zero]
    · have hnot12 : ¬ (n = 1 ∧ lam - 2 = -2) := fun ⟨hn1, hl⟩ ↦ h10 ⟨hn1, by linarith⟩
      have hpole_sub : ∀ k : ℕ, lam - 2 ≠ -(n : ℝ) - 2 * (k : ℝ) := fun k ↦ by
        cases k with
        | zero => exact hpole2 0
        | succ m => have hm := hpole m; push_cast at hm ⊢; intro heq; exact hm (by linarith)
      have hprod : lam * (lam + (n : ℝ) - 2) ≠ 0 := by
        have h := radPow_factor_ne_zero hn (lam := lam - 2) (by linarith) hnot12
          (by simpa using hpole2 0)
        convert h using 2 <;> ring
      have hrec := radPowTempered_eq_inv_smul_laplacian hn (lam := lam - 2) (by linarith)
        hnot12 hpole_sub
      rw [show (lam - 2) + 2 = lam by ring,
        show lam - 2 + (n : ℝ) = lam + (n : ℝ) - 2 by ring] at hrec
      rw [hrec, smul_smul, mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr hprod), one_smul]

/-- **Distributional Fourier transform of `r^λ`** (`Section 7`, line 605):
for `1 ≤ n` and `-n < λ < 0`,
`\mathcal{F}(r^λ) = \pi^{-\lambda - n/2} (\Gamma((\lambda + n)/2) / \Gamma(-\lambda/2))`
`r^{-\lambda - n}`. -/
theorem fourier_radPowTempered {n : ℕ} (hn : 1 ≤ n) {lam : ℝ}
    (hlam_gt : -(n : ℝ) < lam) (hlam_lt : lam < 0) :
    𝓕 (radPowTempered n lam) =
      (((Real.pi : ℝ) : ℂ) ^ (-(lam : ℂ) - (n : ℝ) / 2) *
        (Complex.Gamma (((lam + (n : ℝ)) / 2 : ℝ)) /
          Complex.Gamma ((-lam / 2 : ℝ)))) •
        radPowTempered n (-lam - (n : ℝ)) := by
  have := nontrivial_spaceND hn
  have ha : 0 < -lam / 2 := by linarith
  have hb : 0 < (lam + (n : ℝ)) / 2 := by linarith
  have hGamma_a_pos : 0 < Real.Gamma (-lam / 2) := Real.Gamma_pos_of_pos ha
  have hGamma_b_pos : 0 < Real.Gamma ((lam + (n : ℝ)) / 2) := Real.Gamma_pos_of_pos hb
  have hpi_pos : (0 : ℝ) < Real.pi := Real.pi_pos
  have hdual_gt : -(n : ℝ) < -lam - (n : ℝ) := by linarith
  rw [radPowTempered_eq_of_neg_dim_lt hn hlam_gt, radPowTempered_eq_of_neg_dim_lt hn hdual_gt]
  ext φ
  rw [TemperedDistribution.fourier_apply, temperedOfPolyLocInt_apply, smul_apply,
    temperedOfPolyLocInt_apply, smul_eq_mul]
  let C₁ : ℝ := Real.pi ^ (lam / 2) * Real.Gamma (-lam / 2)
  let C₂ : ℝ := Real.pi ^ (-(lam + (n : ℝ)) / 2) * Real.Gamma ((lam + (n : ℝ)) / 2)
  have hC₁_pos : 0 < C₁ := mul_pos (Real.rpow_pos_of_pos hpi_pos _) hGamma_a_pos
  have hlap_x : ∀ x : SpaceND n, x ≠ 0 →
      (∫ t in Set.Ioi (0 : ℝ), t ^ (lam / 2 - 1) * Real.exp (-(Real.pi * ‖x‖ ^ 2 / t))) =
        C₁ * ‖x‖ ^ lam := fun x hx ↦ by
    have hr : 0 < Real.pi * ‖x‖ ^ 2 := mul_pos hpi_pos (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hx))
    have h := TauCeti.integral_rpow_mul_exp_neg_div_Ioi ha hr
    have hexp : -(-lam / 2 + 1) = lam / 2 - 1 := by ring
    rw [hexp] at h
    rw [h, one_div, Real.inv_rpow hr.le, Real.mul_rpow hpi_pos.le (sq_nonneg ‖x‖),
      mul_inv_rev, Real.sq_rpow_div_two (norm_nonneg x), ← Real.rpow_neg hpi_pos.le,
      neg_div, neg_neg, ← Real.rpow_neg (norm_nonneg x)]
    rw [neg_neg, ← neg_div]; dsimp [C₁]; ring
  have hlap_ξ : ∀ ξ : SpaceND n, ξ ≠ 0 →
      (∫ t in Set.Ioi (0 : ℝ),
          t ^ ((lam + (n : ℝ)) / 2 - 1) * Real.exp (-(Real.pi * ‖ξ‖ ^ 2 * t))) =
        C₂ * ‖ξ‖ ^ (-lam - (n : ℝ)) := fun ξ hξ ↦ by
    have hr : 0 < Real.pi * ‖ξ‖ ^ 2 := mul_pos hpi_pos (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hξ))
    have h := Real.integral_rpow_mul_exp_neg_mul_Ioi hb hr
    rw [h, one_div, Real.inv_rpow hr.le, Real.mul_rpow hpi_pos.le (sq_nonneg ‖ξ‖),
      mul_inv_rev, Real.sq_rpow_div_two (norm_nonneg ξ), ← Real.rpow_neg hpi_pos.le,
      ← Real.rpow_neg (norm_nonneg ξ)]
    have hneg2 : -(lam + (n : ℝ)) = -lam - (n : ℝ) := by ring
    have hpi_eq : Real.pi ^ (-((lam + (n : ℝ)) / 2)) = Real.pi ^ (-(lam + (n : ℝ)) / 2) := by
      congr 1; ring
    rw [hneg2, hpi_eq]; dsimp [C₂]; ring
  have hfubini : ∀ (ψ : 𝓢(SpaceND n, ℂ)) (K : ℝ → SpaceND n → ℝ) (C α : ℝ),
      0 ≤ C → -(n : ℝ) < α →
      AEStronglyMeasurable (fun p : ℝ × SpaceND n ↦ K p.1 p.2)
        ((volume.restrict (Set.Ioi (0 : ℝ))).prod volume) →
      (∀ x : SpaceND n, x ≠ 0 → ∀ t ∈ Set.Ioi (0 : ℝ), 0 ≤ K t x) →
      (∀ x : SpaceND n, x ≠ 0 → IntegrableOn (fun t ↦ K t x) (Set.Ioi (0 : ℝ))) →
      (∀ x : SpaceND n, x ≠ 0 → (∫ t in Set.Ioi (0 : ℝ), K t x) = C * ‖x‖ ^ α) →
      (∫ t in Set.Ioi (0 : ℝ), ∫ x : SpaceND n, ψ x * ((K t x : ℝ) : ℂ)) =
        (C : ℂ) * ∫ x : SpaceND n, ψ x * radPowFun n (α : ℂ) x := by
    intro ψ K C α hC hα hK_meas hK_nonneg hK_int hK_val
    let F : ℝ × SpaceND n → ℂ := fun p ↦ ψ p.2 * ((K p.1 p.2 : ℝ) : ℂ)
    have hF_meas : AEStronglyMeasurable F ((volume.restrict (Set.Ioi (0 : ℝ))).prod volume) := by
      dsimp only [F]
      exact (ψ.continuous.aestronglyMeasurable.comp_measurable measurable_snd).mul
        (Complex.measurable_ofReal.comp_aemeasurable hK_meas.aemeasurable).aestronglyMeasurable
    have hint_ψ : Integrable (fun x : SpaceND n ↦ ψ x * radPowFun n (α : ℂ) x) volume :=
      integrable_schwartz_mul_of_isPolyLocInt_nd (isPolyLocInt_radPowFun hn (by simpa using hα)) ψ
    have hF_int : Integrable F ((volume.restrict (Set.Ioi (0 : ℝ))).prod volume) := by
      rw [integrable_prod_iff' hF_meas]
      refine ⟨?_, ?_⟩
      · filter_upwards [ae_ne_zero_spaceND hn] with x hx
        exact (hK_int x hx).ofReal.const_mul (ψ x)
      · refine (hint_ψ.norm.const_mul C).congr ?_
        filter_upwards [ae_ne_zero_spaceND hn] with x hx
        rw [setIntegral_congr_fun (g := fun t : ℝ ↦ ‖ψ x‖ * K t x) measurableSet_Ioi
          (fun t ht ↦ by simp [F, Real.norm_of_nonneg (hK_nonneg x hx t ht)])]
        rw [integral_const_mul, hK_val x hx, norm_mul, norm_radPowFun_of_ne_zero (α : ℂ) hx,
          Complex.ofReal_re]
        ring
    rw [integral_integral_swap hF_int]
    have hinner : (fun x : SpaceND n ↦ ∫ t in Set.Ioi (0 : ℝ), F (t, x)) =ᵐ[volume]
        fun x : SpaceND n ↦ (C : ℂ) * (ψ x * radPowFun n (α : ℂ) x) := by
      filter_upwards [ae_ne_zero_spaceND hn] with x hx
      dsimp [F]
      have hcomm : (∫ t in Set.Ioi (0 : ℝ), ((K t x : ℝ) : ℂ)) =
          ((∫ t in Set.Ioi (0 : ℝ), K t x : ℝ) : ℂ) :=
        Complex.ofRealCLM.integral_comp_comm (hK_int x hx)
      rw [integral_const_mul, hcomm, hK_val x hx,
        radPowFun_of_ne_zero (α : ℂ) hx, ← Complex.ofReal_cpow (norm_nonneg x),
        Complex.ofReal_mul]
      ring
    rw [integral_congr_ae hinner, integral_const_mul]
  let K₁ : ℝ → SpaceND n → ℝ := fun t x ↦
    t ^ (lam / 2 - 1) * Real.exp (-(Real.pi * ‖x‖ ^ 2 / t))
  let K₂ : ℝ → SpaceND n → ℝ := fun t ξ ↦
    t ^ ((lam + (n : ℝ)) / 2 - 1) * Real.exp (-(Real.pi * ‖ξ‖ ^ 2 * t))
  have hK₁_int : ∀ x : SpaceND n, x ≠ 0 → IntegrableOn (fun t ↦ K₁ t x) (Set.Ioi (0 : ℝ)) := by
    intro x hx
    have hr : 0 < Real.pi * ‖x‖ ^ 2 := mul_pos hpi_pos (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hx))
    simpa [K₁, show -(-lam / 2 + 1) = lam / 2 - 1 by ring] using
      TauCeti.integrableOn_rpow_mul_exp_neg_div_Ioi ha hr
  have hK₂_int : ∀ ξ : SpaceND n, ξ ≠ 0 → IntegrableOn (fun t ↦ K₂ t ξ) (Set.Ioi (0 : ℝ)) := by
    intro ξ hξ
    have hr : 0 < Real.pi * ‖ξ‖ ^ 2 := mul_pos hpi_pos (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hξ))
    exact TauCeti.integrableOn_rpow_mul_exp_neg_mul_Ioi hb hr
  have hfub₁ := hfubini (𝓕 φ) K₁ C₁ lam hC₁_pos.le hlam_gt (by dsimp [K₁]; fun_prop)
    (fun x _ t ht ↦ mul_nonneg (Real.rpow_nonneg ht.le _) (Real.exp_nonneg _)) hK₁_int hlap_x
  have hfub₂ := hfubini φ K₂ C₂ (-lam - (n : ℝ)) (by positivity) hdual_gt (by dsimp [K₂]; fun_prop)
    (fun ξ _ t ht ↦ mul_nonneg (Real.rpow_nonneg ht.le _) (Real.exp_nonneg _)) hK₂_int hlap_ξ
  have ht_slice : ∀ t ∈ Set.Ioi (0 : ℝ),
      (∫ x : SpaceND n, (𝓕 φ) x * ((K₁ t x : ℝ) : ℂ)) =
        ∫ ξ : SpaceND n, φ ξ * ((K₂ t ξ : ℝ) : ℂ) := by
    intro t (ht : 0 < t)
    let b : ℂ := ((Real.pi / t : ℝ) : ℂ)
    have hb_re : 0 < b.re := by dsimp [b]; positivity
    let g : SpaceND n → ℂ := fun x ↦ Complex.exp (-b * ‖x‖ ^ 2)
    have hg_eq : ∀ x : SpaceND n,
        ((Real.exp (-(Real.pi * ‖x‖ ^ 2 / t)) : ℝ) : ℂ) = g x := fun x ↦ by
      dsimp [g, b]
      rw [Complex.ofReal_exp]
      congr 1; push_cast; ring
    have hparseval : (∫ x : SpaceND n, (𝓕 φ) x * g x) = ∫ ξ : SpaceND n, φ ξ * (𝓕 g ξ) := by
      have hg_int : Integrable g volume := by
        simpa [g] using
          GaussianFourier.integrable_cexp_neg_mul_sq_norm_add hb_re (0 : ℂ) (0 : SpaceND n)
      have h := VectorFourier.integral_fourierIntegral_smul_eq_flip (L := innerₗ (SpaceND n))
        (μ := volume) (ν := volume)
        Real.continuous_fourierChar
        (continuous_inner : Continuous fun p : SpaceND n × SpaceND n ↦ inner ℝ p.1 p.2)
        φ.integrable hg_int
      have hflip : (innerₗ (SpaceND n)).flip = innerₗ (SpaceND n) := by
        ext x y; exact real_inner_comm x y
      have hvf : ∀ (f : SpaceND n → ℂ) (w : SpaceND n),
          VectorFourier.fourierIntegral 𝐞 volume (innerₗ (SpaceND n)) f w = 𝓕 f w := fun f w ↦ by
        rw [Real.fourier_eq]
        rfl
      rw [hflip] at h
      simp_rw [hvf] at h
      simpa [smul_eq_mul, mul_comm, SchwartzMap.fourier_coe] using h
    have hfg : ∀ ξ : SpaceND n,
        ((t ^ (lam / 2 - 1) : ℝ) : ℂ) * (𝓕 g ξ) = ((K₂ t ξ : ℝ) : ℂ) := fun ξ ↦ by
      rw [fourier_gaussian_innerProductSpace hb_re ξ]
      have hdiv : ((Real.pi : ℂ) / b) = (t : ℂ) := by
        dsimp [b]; push_cast; field_simp [Real.pi_ne_zero, ht.ne']
      have hfin : (Module.finrank ℝ (SpaceND n) / 2 : ℂ) = (((n : ℝ) / 2 : ℝ) : ℂ) := by
        rw [finrank_euclideanSpace_fin]; push_cast; rfl
      have hexp : (-((Real.pi : ℂ) ^ 2) * ‖ξ‖ ^ 2 / b) =
          ((-(Real.pi * ‖ξ‖ ^ 2 * t) : ℝ) : ℂ) := by
        dsimp [b]; push_cast; field_simp [Real.pi_ne_zero, ht.ne']
      rw [hdiv, hfin, ← Complex.ofReal_cpow ht.le, hexp, ← Complex.ofReal_exp]
      dsimp [K₂]
      rw [Complex.ofReal_mul]
      have hrpow : ((t ^ (lam / 2 - 1) : ℝ) : ℂ) * ((t ^ ((n : ℝ) / 2) : ℝ) : ℂ) =
          ((t ^ ((lam + (n : ℝ)) / 2 - 1) : ℝ) : ℂ) := by
        rw [← Complex.ofReal_mul, ← Real.rpow_add ht]
        congr 2; ring
      calc ((t ^ (lam / 2 - 1) : ℝ) : ℂ) *
            (((t ^ ((n : ℝ) / 2) : ℝ) : ℂ) * ((Real.exp (-(Real.pi * ‖ξ‖ ^ 2 * t)) : ℝ) : ℂ))
          = (((t ^ (lam / 2 - 1) : ℝ) : ℂ) * ((t ^ ((n : ℝ) / 2) : ℝ) : ℂ)) *
              ((Real.exp (-(Real.pi * ‖ξ‖ ^ 2 * t)) : ℝ) : ℂ) := by ring
        _ = ((t ^ ((lam + (n : ℝ)) / 2 - 1) : ℝ) : ℂ) *
              ((Real.exp (-(Real.pi * ‖ξ‖ ^ 2 * t)) : ℝ) : ℂ) := by rw [hrpow]
    calc (∫ x : SpaceND n, (𝓕 φ) x * ((K₁ t x : ℝ) : ℂ))
        = ((t ^ (lam / 2 - 1) : ℝ) : ℂ) * ∫ x : SpaceND n, (𝓕 φ) x * g x := by
            rw [← integral_const_mul]; congr 1; ext x
            dsimp [K₁]; rw [Complex.ofReal_mul, hg_eq x]; ring
      _ = ((t ^ (lam / 2 - 1) : ℝ) : ℂ) * ∫ ξ : SpaceND n, φ ξ * (𝓕 g ξ) := by rw [hparseval]
      _ = ∫ ξ : SpaceND n, φ ξ * ((K₂ t ξ : ℝ) : ℂ) := by
            rw [← integral_const_mul]; congr 1; ext ξ
            rw [← hfg ξ]; ring
  have heq_tot : (C₁ : ℂ) * (∫ x : SpaceND n, (𝓕 φ) x * radPowFun n (lam : ℂ) x) =
      (C₂ : ℂ) * ∫ ξ : SpaceND n, φ ξ * radPowFun n ((-lam - (n : ℝ) : ℝ) : ℂ) ξ := by
    rw [← hfub₁, ← hfub₂]
    exact setIntegral_congr_fun measurableSet_Ioi ht_slice
  have hC₁_ne : (C₁ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hC₁_pos.ne'
  have hconst : (C₂ : ℂ) / (C₁ : ℂ) =
      ((Real.pi : ℝ) : ℂ) ^ (-(lam : ℂ) - (n : ℝ) / 2) *
        (Complex.Gamma (((lam + (n : ℝ)) / 2 : ℝ)) / Complex.Gamma ((-lam / 2 : ℝ))) := by
    dsimp [C₁, C₂]
    rw [Complex.ofReal_mul, Complex.ofReal_mul, Complex.ofReal_cpow hpi_pos.le,
      Complex.ofReal_cpow hpi_pos.le, Complex.Gamma_ofReal, Complex.Gamma_ofReal]
    have hpi_ne : ((Real.pi : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hpi_pos.ne'
    have hGa_ne : Complex.Gamma ((-lam / 2 : ℝ)) ≠ 0 :=
      Complex.Gamma_ne_zero_of_re_pos (by simp; linarith)
    have hpow_div : ((Real.pi : ℝ) : ℂ) ^ (((-(lam + (n : ℝ)) / 2 : ℝ)) : ℂ) /
        ((Real.pi : ℝ) : ℂ) ^ (((lam / 2 : ℝ)) : ℂ) =
        ((Real.pi : ℝ) : ℂ) ^ (-(lam : ℂ) - (n : ℝ) / 2) := by
      rw [← Complex.cpow_sub _ _ hpi_ne]
      congr 1; push_cast; ring
    rw [mul_div_mul_comm, hpow_div]; push_cast; norm_cast
  calc (∫ x : SpaceND n, (𝓕 φ) x * radPowFun n (lam : ℂ) x)
      = ((C₁ : ℂ) * ∫ x : SpaceND n, (𝓕 φ) x * radPowFun n (lam : ℂ) x) / (C₁ : ℂ) := by
          rw [mul_div_cancel_left₀ _ hC₁_ne]
    _ = ((C₂ : ℂ) * ∫ ξ : SpaceND n, φ ξ * radPowFun n ((-lam - (n : ℝ) : ℝ) : ℂ) ξ) /
          (C₁ : ℂ) := by rw [heq_tot]
    _ = ((C₂ : ℂ) / (C₁ : ℂ)) *
          ∫ ξ : SpaceND n, φ ξ * radPowFun n ((-lam - (n : ℝ) : ℝ) : ℂ) ξ := by ring
    _ = (((Real.pi : ℝ) : ℂ) ^ (-(lam : ℂ) - (n : ℝ) / 2) *
          (Complex.Gamma (((lam + (n : ℝ)) / 2 : ℝ)) / Complex.Gamma ((-lam / 2 : ℝ)))) *
          ∫ ξ : SpaceND n, φ ξ * radPowFun n ((-lam - (n : ℝ) : ℝ) : ℂ) ξ := by rw [hconst]

/-! ### Sobolev regularity of `r^λ` (`Remark \ref{rem:HsPrpoertiesOfPseudofunctions2}`) -/

private lemma not_integrableOn_norm_rpow_neg_dim_compl_ball {n : ℕ} (hn : 1 ≤ n) :
    ¬ IntegrableOn (fun x : SpaceND n ↦ ‖x‖ ^ (-(n : ℝ))) (Metric.ball (0 : SpaceND n) 1)ᶜ := by
  have := nontrivial_spaceND hn
  intro hint
  have hball : IntegrableOn (fun x : SpaceND n ↦ (1 + ‖x‖ ^ 2) ^ (-(n : ℝ) / 2))
      (Metric.ball (0 : SpaceND n) 1) := by
    refine (integrableOn_const (hs := measure_ball_lt_top.ne) (C := (1 : ℝ))).mono'
      (Measurable.aestronglyMeasurable (by fun_prop)) (.of_forall fun x ↦ ?_)
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (by positivity) _)]
    exact Real.rpow_le_one_of_one_le_of_nonpos (by linarith [sq_nonneg ‖x‖])
      (by linarith [Nat.cast_nonneg (α := ℝ) n])
  have hcompl : IntegrableOn (fun x : SpaceND n ↦ (1 + ‖x‖ ^ 2) ^ (-(n : ℝ) / 2))
      (Metric.ball (0 : SpaceND n) 1)ᶜ := by
    refine hint.mono' (Measurable.aestronglyMeasurable (by fun_prop)) ?_
    rw [ae_restrict_iff' measurableSet_ball.compl]
    refine .of_forall fun x hx ↦ ?_
    rw [mem_compl_iff, Metric.mem_ball, dist_zero_right, not_lt] at hx
    have hx0 : 0 < ‖x‖ := by linarith
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (by positivity) _)]
    calc (1 + ‖x‖ ^ 2) ^ (-(n : ℝ) / 2) ≤ (‖x‖ ^ 2) ^ (-(n : ℝ) / 2) :=
          Real.rpow_le_rpow_of_nonpos (sq_pos_of_pos hx0) (by linarith)
            (by linarith [Nat.cast_nonneg (α := ℝ) n])
      _ = ‖x‖ ^ (-(n : ℝ)) := Real.sq_rpow_div_two hx0.le (-(n : ℝ))
  have huniv : IntegrableOn (fun x : SpaceND n ↦ (1 + ‖x‖ ^ 2) ^ (-(n : ℝ) / 2)) Set.univ := by
    rw [← Set.union_compl_self (Metric.ball (0 : SpaceND n) 1)]
    exact hball.union hcompl
  obtain ⟨x₀, hx₀⟩ := exists_ne (0 : SpaceND n)
  exact TauCeti.not_integrableOn_rpow_neg_one_add_norm_sq (V := SpaceND n) volume
    (r := (n : ℝ)) (by rw [finrank_euclideanSpace_fin]) isOpen_univ
    (fun _ _ _ _ ↦ Set.mem_univ _) (Set.mem_univ x₀) hx₀ huniv

private lemma not_integrableOn_norm_rpow_neg_dim_ball {n : ℕ} (hn : 1 ≤ n) :
    ¬ IntegrableOn (fun x : SpaceND n ↦ ‖x‖ ^ (-(n : ℝ))) (Metric.ball (0 : SpaceND n) 1) := by
  have := nontrivial_spaceND hn
  rw [TauCeti.integrableOn_norm_rpow_ball_iff zero_lt_one, finrank_euclideanSpace_fin]
  exact lt_irrefl _

/-- Fourier-space `L^2`-weight characterization of `u ∈ H^s(E)` on `𝓢'(E, ℂ)`. -/
theorem memSobolev_two_iff_exists_fourier_fun {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {s : ℝ} {u : 𝓢'(E, ℂ)} :
    u.MemSobolev s 2 ↔
      ∃ g : E → ℂ,
        (∀ K : Set E, IsCompact K → MemLp g 2 (volume.restrict K)) ∧
        (∀ φ : 𝓢(E, ℂ), (𝓕 u) φ = ∫ ξ : E, φ ξ • g ξ) ∧
        MemLp (fun ξ : E ↦ (1 + ‖ξ‖ ^ 2) ^ (s / 2) • g ξ) 2 volume := by
  have hw₁ : (fun ξ : E ↦ (((1 + ‖ξ‖ ^ 2) ^ (s / 2) : ℝ) : ℂ)).HasTemperateGrowth := by fun_prop
  have hw₂ : (fun ξ : E ↦ (((1 + ‖ξ‖ ^ 2) ^ (-s / 2) : ℝ) : ℂ)).HasTemperateGrowth := by fun_prop
  rw [TemperedDistribution.memSobolev_iff_exists_smulLeftCLM_fourier]
  constructor
  · rintro ⟨G, hG⟩
    let g : E → ℂ := fun ξ ↦ (1 + ‖ξ‖ ^ 2) ^ (-s / 2) • (G : E → ℂ) ξ
    have hmul_wt : ∀ ξ : E,
        (1 + ‖ξ‖ ^ 2) ^ (s / 2) • g ξ = (G : E → ℂ) ξ := fun ξ ↦ by
      dsimp only [g, Complex.real_smul]
      rw [← mul_assoc, ← Complex.ofReal_mul, ← Real.rpow_add (by positivity),
        show s / 2 + -s / 2 = 0 by ring, Real.rpow_zero, Complex.ofReal_one, one_mul]
    refine ⟨g, fun K hK ↦ ?_, fun φ ↦ ?_, ?_⟩
    · have hcont : Continuous (fun ξ : E ↦ (1 + ‖ξ‖ ^ 2) ^ (-s / 2)) :=
        (continuous_const.add (continuous_norm.pow 2)).rpow_const fun x ↦
          Or.inl (by dsimp; positivity)
      obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn hcont.continuousOn
      have hG_K : MemLp (G : E → ℂ) 2 (volume.restrict K) := (Lp.memLp G).restrict K
      refine (hG_K.norm.const_mul (max M 0)).mono'
        (hcont.aestronglyMeasurable.smul hG_K.aestronglyMeasurable) ?_
      rw [ae_restrict_iff' hK.measurableSet]
      refine Filter.Eventually.of_forall fun ξ hξ ↦ ?_
      dsimp only [g]
      rw [norm_smul]
      exact mul_le_mul_of_nonneg_right ((hM ξ hξ).trans (le_max_left _ _)) (norm_nonneg _)
    · have hinv : 𝓕 u = TemperedDistribution.smulLeftCLM ℂ
          (fun ξ : E ↦ (((1 + ‖ξ‖ ^ 2) ^ (-s / 2) : ℝ) : ℂ)) (G : 𝓢'(E, ℂ)) := by
        rw [← hG, TemperedDistribution.smulLeftCLM_smulLeftCLM_apply hw₁ hw₂]
        have h1 : (fun ξ : E ↦ (((1 + ‖ξ‖ ^ 2) ^ (s / 2) : ℝ) : ℂ)) *
            (fun ξ : E ↦ (((1 + ‖ξ‖ ^ 2) ^ (-s / 2) : ℝ) : ℂ)) = fun _ ↦ (1 : ℂ) := by
          ext ξ
          simp only [Pi.mul_apply]
          norm_cast
          rw [← Real.rpow_add (by positivity), show s / 2 + -s / 2 = 0 by ring, Real.rpow_zero]
        rw [h1]
        simp
      rw [hinv, TemperedDistribution.smulLeftCLM_apply_apply,
        MeasureTheory.Lp.toTemperedDistribution_apply]
      refine integral_congr_ae (.of_forall fun ξ ↦ ?_)
      dsimp only
      rw [SchwartzMap.smulLeftCLM_apply_apply hw₂ φ ξ]
      simp only [g, smul_eq_mul, Complex.real_smul]
      ring
    · simpa [hmul_wt] using Lp.memLp G
  · rintro ⟨g, _, hg_rep, hg_L2⟩
    refine ⟨hg_L2.toLp (fun ξ : E ↦ (1 + ‖ξ‖ ^ 2) ^ (s / 2) • g ξ), ?_⟩
    ext φ
    rw [TemperedDistribution.smulLeftCLM_apply_apply, hg_rep,
      MeasureTheory.Lp.toTemperedDistribution_apply]
    refine integral_congr_ae ?_
    filter_upwards [hg_L2.coeFn_toLp] with ξ hξ
    rw [hξ, SchwartzMap.smulLeftCLM_apply_apply hw₁ φ ξ]
    simp only [smul_eq_mul, Complex.real_smul]
    ring

/-- **Remark `\ref{rem:HsPrpoertiesOfPseudofunctions2}` `(a)(2)`** (`Section 7`, line 628),
base range `-n < λ < 0`: for `1 ≤ n` and `-n < λ < 0`,
`r^λ ∈ H^s(ℝ^n) ↔ λ < -n/2 ∧ s < λ + n/2` (see `RadialPseudofunctionsExtensionND.lean` for the
extension to all non-pole `λ < 0`). -/
theorem rem_HsPropertiesOfPseudofunctions2_a2 {n : ℕ} (hn : 1 ≤ n) {lam : ℝ}
    (hlam_gt : -(n : ℝ) < lam) (hlam_lt : lam < 0) (s : ℝ) :
    (radPowTempered n lam).MemSobolev s 2 ↔ lam < -(n : ℝ) / 2 ∧ s < lam + (n : ℝ) / 2 := by
  have := nontrivial_spaceND hn
  let c : ℂ := ((Real.pi : ℝ) : ℂ) ^ (-(lam : ℂ) - (n : ℝ) / 2) *
    (Complex.Gamma (((lam + (n : ℝ)) / 2 : ℝ)) / Complex.Gamma ((-lam / 2 : ℝ)))
  have hc_ne : c ≠ 0 := by
    have hpi : ((Real.pi : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'
    have hGa : Complex.Gamma ((-lam / 2 : ℝ)) ≠ 0 :=
      Complex.Gamma_ne_zero_of_re_pos (by simp; linarith)
    have hGb : Complex.Gamma (((lam + (n : ℝ)) / 2 : ℝ)) ≠ 0 :=
      Complex.Gamma_ne_zero_of_re_pos (by simp; linarith)
    exact mul_ne_zero (Complex.cpow_ne_zero_iff.mpr (Or.inl hpi)) (div_ne_zero hGb hGa)
  let α : ℝ := -lam - (n : ℝ)
  have hα_gt : -(n : ℝ) < α := by dsimp [α]; linarith
  have hFour : ∀ φ : 𝓢(SpaceND n, ℂ),
      (𝓕 (radPowTempered n lam)) φ = ∫ ξ : SpaceND n, φ ξ • (c * radPowFun n (α : ℂ) ξ) := by
    intro φ
    rw [fourier_radPowTempered hn hlam_gt hlam_lt, radPowTempered_eq_of_neg_dim_lt hn hα_gt,
      smul_apply, temperedOfPolyLocInt_apply, smul_eq_mul, ← integral_const_mul]
    congr 1; ext ξ; dsimp [c, α]; ring
  rw [memSobolev_two_iff_exists_fourier_fun]
  constructor
  · rintro ⟨g, hg_loc, hg_rep, hg_L2⟩
    have hae : g =ᵐ[volume] fun ξ : SpaceND n ↦ c * radPowFun n (α : ℂ) ξ := by
      have hg_loc_int : LocallyIntegrable g volume := fun x ↦ by
        have : IsFiniteMeasure (volume.restrict (Metric.closedBall x 1)) :=
          ⟨by simp [(isCompact_closedBall x 1).measure_lt_top]⟩
        exact ⟨Metric.closedBall x 1, Metric.closedBall_mem_nhds x zero_lt_one,
          (hg_loc _ (isCompact_closedBall x 1)).integrable one_le_two⟩
      have hrad_loc : LocallyIntegrable (fun ξ : SpaceND n ↦ c * radPowFun n (α : ℂ) ξ) volume :=
        fun x ↦ let ⟨U, hUx, hU⟩ :=
          (isPolyLocInt_radPowFun hn (lam := (α : ℂ)) (by simpa using hα_gt)).locallyIntegrable x
          ⟨U, hUx, hU.const_mul c⟩
      refine ae_eq_of_integral_contDiff_smul_eq hg_loc_int hrad_loc fun ψ hψ hψc ↦ ?_
      let ψs : 𝓢(SpaceND n, ℂ) :=
        (hψc.comp_left rfl).toSchwartzMap (by fun_prop : ContDiff ℝ ∞ (Complex.ofRealCLM ∘ ψ))
      have h1 := (hg_rep ψs).symm.trans (hFour ψs)
      simpa [ψs, HasCompactSupport.toSchwartzMap_toFun] using h1
    have hL2' : MemLp (fun ξ : SpaceND n ↦
        (1 + ‖ξ‖ ^ 2) ^ (s / 2) • (c * radPowFun n (α : ℂ) ξ)) 2 volume :=
      hg_L2.ae_eq (hae.mono fun ξ hξ ↦ by simp [hξ])
    have hint_sq : Integrable (fun ξ : SpaceND n ↦
        (1 + ‖ξ‖ ^ 2) ^ s * (‖c‖ ^ 2 * ‖ξ‖ ^ (2 * α))) volume := by
      refine ((memLp_two_iff_integrable_sq_norm hL2'.aestronglyMeasurable).mp hL2').congr ?_
      filter_upwards [ae_ne_zero_spaceND hn] with ξ hξ
      rw [norm_smul, norm_mul, Real.norm_of_nonneg (Real.rpow_nonneg (by positivity) _),
        norm_radPowFun_of_ne_zero (α : ℂ) hξ, Complex.ofReal_re, mul_pow, mul_pow,
        Real.rpow_div_two_sq (by positivity), ← Real.rpow_natCast (‖ξ‖ ^ α) 2,
        ← Real.rpow_mul (norm_nonneg ξ), Nat.cast_ofNat, mul_comm α 2]
    let m0 : ℝ := min 1 (2 ^ s)
    have hm0 : 0 < m0 := lt_min zero_lt_one (Real.rpow_pos_of_pos zero_lt_two s)
    refine ⟨?_, ?_⟩
    · by_contra hnot
      push Not at hnot
      have hle_exp : 2 * α ≤ -(n : ℝ) := by dsimp [α]; linarith
      refine not_integrableOn_norm_rpow_neg_dim_ball hn ?_
      refine ((hint_sq.integrableOn (s := Metric.ball (0 : SpaceND n) 1)).div_const
        (m0 * ‖c‖ ^ 2)).mono' (Measurable.aestronglyMeasurable (by fun_prop)) ?_
      rw [ae_restrict_iff' measurableSet_ball]
      filter_upwards [ae_ne_zero_spaceND hn] with ξ hξ hball
      rw [Metric.mem_ball, dist_zero_right] at hball
      rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg ξ) _),
        le_div_iff₀ (mul_pos hm0 (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hc_ne)))]
      have hwt : m0 ≤ (1 + ‖ξ‖ ^ 2) ^ s := by
        by_cases hs0 : 0 ≤ s
        · exact (min_le_left 1 (2 ^ s)).trans
            (Real.one_le_rpow (by linarith [sq_nonneg ‖ξ‖]) hs0)
        · push Not at hs0
          exact (min_le_right 1 (2 ^ s)).trans
            (Real.rpow_le_rpow_of_nonpos (by positivity) (by nlinarith [norm_nonneg ξ]) hs0.le)
      have hrpow : ‖ξ‖ ^ (-(n : ℝ)) ≤ ‖ξ‖ ^ (2 * α) :=
        Real.rpow_le_rpow_of_exponent_ge (norm_pos_iff.mpr hξ) hball.le hle_exp
      calc ‖ξ‖ ^ (-(n : ℝ)) * (m0 * ‖c‖ ^ 2)
          ≤ ‖ξ‖ ^ (2 * α) * ((1 + ‖ξ‖ ^ 2) ^ s * ‖c‖ ^ 2) := by gcongr
        _ = (1 + ‖ξ‖ ^ 2) ^ s * (‖c‖ ^ 2 * ‖ξ‖ ^ (2 * α)) := by ring
    · by_contra hnot
      push Not at hnot
      have hle_exp : -(n : ℝ) ≤ 2 * s + 2 * α := by dsimp [α]; linarith
      refine not_integrableOn_norm_rpow_neg_dim_compl_ball hn ?_
      refine ((hint_sq.integrableOn (s := (Metric.ball (0 : SpaceND n) 1)ᶜ)).div_const
        (m0 * ‖c‖ ^ 2)).mono' (Measurable.aestronglyMeasurable (by fun_prop)) ?_
      rw [ae_restrict_iff' measurableSet_ball.compl]
      refine .of_forall fun ξ hcompl ↦ ?_
      rw [mem_compl_iff, Metric.mem_ball, dist_zero_right, not_lt] at hcompl
      rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg ξ) _),
        le_div_iff₀ (mul_pos hm0 (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hc_ne)))]
      have hwt : m0 * ‖ξ‖ ^ (2 * s) ≤ (1 + ‖ξ‖ ^ 2) ^ s := by
        by_cases hs0 : 0 ≤ s
        · have h1 : ‖ξ‖ ^ (2 * s) ≤ (1 + ‖ξ‖ ^ 2) ^ s := by
            have h2eq : ‖ξ‖ ^ (2 : ℝ) = ‖ξ‖ ^ (2 : ℕ) := by norm_cast
            rw [Real.rpow_mul (norm_nonneg ξ) (2 : ℝ) s, h2eq]
            exact Real.rpow_le_rpow (sq_nonneg ‖ξ‖) (by linarith) hs0
          exact (mul_le_of_le_one_left (Real.rpow_nonneg (norm_nonneg ξ) _)
            (min_le_left 1 (2 ^ s))).trans h1
        · push Not at hs0
          have h1 : (2 * ‖ξ‖ ^ 2) ^ s ≤ (1 + ‖ξ‖ ^ 2) ^ s :=
            Real.rpow_le_rpow_of_nonpos (by positivity) (by nlinarith [sq_nonneg ‖ξ‖]) hs0.le
          have hrp2 : (‖ξ‖ ^ 2) ^ s = ‖ξ‖ ^ (2 * s) := by
            rw [← Real.rpow_natCast ‖ξ‖ 2, ← Real.rpow_mul (norm_nonneg ξ), Nat.cast_ofNat]
          rw [Real.mul_rpow zero_le_two (sq_nonneg ‖ξ‖), hrp2] at h1
          exact (mul_le_mul_of_nonneg_right (min_le_right 1 (2 ^ s))
            (Real.rpow_nonneg (norm_nonneg ξ) _)).trans h1
      have hrpow : ‖ξ‖ ^ (-(n : ℝ)) ≤ ‖ξ‖ ^ (2 * s + 2 * α) :=
        Real.rpow_le_rpow_of_exponent_le hcompl hle_exp
      rw [Real.rpow_add (by linarith)] at hrpow
      calc ‖ξ‖ ^ (-(n : ℝ)) * (m0 * ‖c‖ ^ 2)
          ≤ (‖ξ‖ ^ (2 * s) * ‖ξ‖ ^ (2 * α)) * (m0 * ‖c‖ ^ 2) := by gcongr
        _ = (m0 * ‖ξ‖ ^ (2 * s)) * (‖c‖ ^ 2 * ‖ξ‖ ^ (2 * α)) := by ring
        _ ≤ (1 + ‖ξ‖ ^ 2) ^ s * (‖c‖ ^ 2 * ‖ξ‖ ^ (2 * α)) := by gcongr
  · rintro ⟨hlam_half, hs_lt⟩
    refine ⟨fun ξ : SpaceND n ↦ c * radPowFun n (α : ℂ) ξ, fun K hK ↦ ?_, hFour, ?_⟩
    · obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall (0 : SpaceND n)
      let B : ℝ := max R 1
      have hB : 0 < B := by positivity
      have hint_B : IntegrableOn (fun ξ : SpaceND n ↦ ‖ξ‖ ^ (2 * α))
          (Metric.ball (0 : SpaceND n) (B + 1)) :=
        TauCeti.integrableOn_norm_rpow_ball
          (by rw [finrank_euclideanSpace_fin]; dsimp [α]; linarith)
      have hrad_meas : AEStronglyMeasurable (radPowFun n (α : ℂ)) volume :=
        (isPolyLocInt_radPowFun hn (by simpa using hα_gt)).1
      rw [memLp_two_iff_integrable_sq_norm (hrad_meas.const_mul c).restrict]
      refine (IntegrableOn.mono_set (hint_B.const_mul (‖c‖ ^ 2))
        (hR.trans ?_)).congr_fun_ae ?_
      · intro ξ hξ; simp only [Metric.mem_closedBall, Metric.mem_ball, dist_zero_right] at hξ ⊢
        linarith [le_max_left R 1]
      · filter_upwards [ae_restrict_mem hK.measurableSet,
          ae_restrict_of_ae (ae_ne_zero_spaceND hn)] with ξ _ hξ
        rw [norm_mul c, norm_radPowFun_of_ne_zero (α : ℂ) hξ, Complex.ofReal_re, mul_pow,
          ← Real.rpow_natCast (‖ξ‖ ^ α) 2, ← Real.rpow_mul (norm_nonneg ξ), Nat.cast_ofNat,
          mul_comm α 2]
    · have hrad_meas : AEStronglyMeasurable (radPowFun n (α : ℂ)) volume :=
        (isPolyLocInt_radPowFun hn (by simpa using hα_gt)).1
      have hwt_meas : AEStronglyMeasurable (fun ξ : SpaceND n ↦ (1 + ‖ξ‖ ^ 2) ^ (s / 2)) volume :=
        Measurable.aestronglyMeasurable (by fun_prop)
      have hfull_meas : AEStronglyMeasurable
          (fun ξ : SpaceND n ↦ (1 + ‖ξ‖ ^ 2) ^ (s / 2) • (c * radPowFun n (α : ℂ) ξ)) volume :=
        hwt_meas.smul (hrad_meas.const_mul c)
      rw [memLp_two_iff_integrable_sq_norm hfull_meas]
      let M : ℝ := max 1 (2 ^ s)
      have hM : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_left 1 (2 ^ s))
      have hint_ball : IntegrableOn (fun ξ : SpaceND n ↦
          ‖(1 + ‖ξ‖ ^ 2) ^ (s / 2) • (c * radPowFun n (α : ℂ) ξ)‖ ^ 2)
          (Metric.ball (0 : SpaceND n) 1) := by
        refine ((integrableOn_norm_rpow_ball (α := 2 * α) (by dsimp [α]; linarith)).const_mul
          (M * ‖c‖ ^ 2)).mono' (hfull_meas.norm.pow 2).restrict ?_
        rw [ae_restrict_iff' measurableSet_ball]
        filter_upwards [ae_ne_zero_spaceND hn] with ξ hξ hball
        rw [Metric.mem_ball, dist_zero_right] at hball
        rw [Real.norm_of_nonneg (sq_nonneg _), norm_smul, norm_mul,
          Real.norm_of_nonneg (Real.rpow_nonneg (by positivity) _),
          norm_radPowFun_of_ne_zero (α : ℂ) hξ, Complex.ofReal_re, mul_pow, mul_pow,
          Real.rpow_div_two_sq (by positivity), ← Real.rpow_natCast (‖ξ‖ ^ α) 2,
          ← Real.rpow_mul (norm_nonneg ξ), Nat.cast_ofNat, mul_comm α 2]
        have hwt : (1 + ‖ξ‖ ^ 2) ^ s ≤ M := by
          by_cases hs0 : 0 ≤ s
          · exact (Real.rpow_le_rpow (by positivity) (by nlinarith) hs0).trans (le_max_right _ _)
          · push Not at hs0
            exact (Real.rpow_le_one_of_one_le_of_nonpos (by linarith [sq_nonneg ‖ξ‖])
              hs0.le).trans (le_max_left _ _)
        calc (1 + ‖ξ‖ ^ 2) ^ s * (‖c‖ ^ 2 * ‖ξ‖ ^ (2 * α))
            ≤ M * (‖c‖ ^ 2 * ‖ξ‖ ^ (2 * α)) := by gcongr
          _ = M * ‖c‖ ^ 2 * ‖ξ‖ ^ (2 * α) := by ring
      have hint_compl : IntegrableOn (fun ξ : SpaceND n ↦
          ‖(1 + ‖ξ‖ ^ 2) ^ (s / 2) • (c * radPowFun n (α : ℂ) ξ)‖ ^ 2)
          (Metric.ball (0 : SpaceND n) 1)ᶜ := by
        refine ((integrableOn_norm_rpow_compl_ball hn (β := 2 * s + 2 * α)
          (by dsimp [α]; linarith)).const_mul (M * ‖c‖ ^ 2)).mono'
          (hfull_meas.norm.pow 2).restrict ?_
        rw [ae_restrict_iff' measurableSet_ball.compl]
        refine .of_forall fun ξ hcompl ↦ ?_
        rw [mem_compl_iff, Metric.mem_ball, dist_zero_right, not_lt] at hcompl
        have hx0 : ξ ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hcompl; linarith
        rw [Real.norm_of_nonneg (sq_nonneg _), norm_smul, norm_mul,
          Real.norm_of_nonneg (Real.rpow_nonneg (by positivity) _),
          norm_radPowFun_of_ne_zero (α : ℂ) hx0, Complex.ofReal_re, mul_pow, mul_pow,
          Real.rpow_div_two_sq (by positivity), ← Real.rpow_natCast (‖ξ‖ ^ α) 2,
          ← Real.rpow_mul (norm_nonneg ξ), Nat.cast_ofNat, mul_comm α 2]
        have hwt : (1 + ‖ξ‖ ^ 2) ^ s ≤ M * ‖ξ‖ ^ (2 * s) := by
          by_cases hs0 : 0 ≤ s
          · have h1 : (1 + ‖ξ‖ ^ 2) ^ s ≤ (2 * ‖ξ‖ ^ 2) ^ s :=
              Real.rpow_le_rpow (by positivity) (by nlinarith [sq_nonneg ‖ξ‖]) hs0
            have hrp2 : (‖ξ‖ ^ 2) ^ s = ‖ξ‖ ^ (2 * s) := by
              rw [← Real.rpow_natCast ‖ξ‖ 2, ← Real.rpow_mul (norm_nonneg ξ), Nat.cast_ofNat]
            rw [Real.mul_rpow zero_le_two (sq_nonneg ‖ξ‖), hrp2] at h1
            exact h1.trans (mul_le_mul_of_nonneg_right (le_max_right _ _)
              (Real.rpow_nonneg (norm_nonneg ξ) _))
          · push Not at hs0
            have h1 : (1 + ‖ξ‖ ^ 2) ^ s ≤ (‖ξ‖ ^ 2) ^ s :=
              Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) hs0.le
            have hrp2 : (‖ξ‖ ^ 2) ^ s = ‖ξ‖ ^ (2 * s) := by
              rw [← Real.rpow_natCast ‖ξ‖ 2, ← Real.rpow_mul (norm_nonneg ξ), Nat.cast_ofNat]
            rw [hrp2] at h1
            exact h1.trans (le_mul_of_one_le_left (Real.rpow_nonneg (norm_nonneg ξ) _)
              (le_max_left _ _))
        calc (1 + ‖ξ‖ ^ 2) ^ s * (‖c‖ ^ 2 * ‖ξ‖ ^ (2 * α))
            ≤ (M * ‖ξ‖ ^ (2 * s)) * (‖c‖ ^ 2 * ‖ξ‖ ^ (2 * α)) := by gcongr
          _ = M * ‖c‖ ^ 2 * (‖ξ‖ ^ (2 * s) * ‖ξ‖ ^ (2 * α)) := by ring
          _ = M * ‖c‖ ^ 2 * ‖ξ‖ ^ (2 * s + 2 * α) := by
              rw [← Real.rpow_add (by linarith)]
      rw [← integrableOn_univ, ← Set.union_compl_self (Metric.ball (0 : SpaceND n) 1)]
      exact hint_ball.union hint_compl


end HigherDimWave

end Papers.arxiv_2302_13772
