module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Piotr Michał Bies, Tomasz Cieślak,
   "Global-in-time regular unique solutions with positive temperature to the 1d
   thermoelasticity", arXiv:2303.12522, https://arxiv.org/abs/2303.12522. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.PDE.IntervalHeat.Linear
public import PaperLib.Analysis.PDE.IntervalHeat.Modes

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.MetricSpace.Contracting
import PaperLib.Analysis.PDE.NeumannEvolution.Compactness
import TauCeti.MeasureTheory.Function.L2Space
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.MeasureTheory.Integral.Bochner.CauchySchwarz

/-!
# Local-in-Time Existence of Half-Galerkin Approximate Solutions (`arXiv:2303.12522`)

This module establishes short-time existence of half-Galerkin approximate solutions on
$[0, \tau]$ via the Banach fixed-point theorem (`ContractingWith`), supporting Section 4.1,
Proposition 4.2 of Bies and Cieślak (*Global-in-time regular unique
solutions with positive temperature to the 1d thermoelasticity*, `arXiv:2303.12522`).

## Main declarations

* `Papers.«arxiv-2303.12522».exists_local_approx_solution`: Banach contraction local
  existence on $[0, \tau]$.

## Source correspondence

* `main.tex`:
  * Section 4.1, Proposition 4.2 (local-in-time contraction step):
    `exists_local_approx_solution`.

-/

public section

noncomputable section

namespace Papers.arxiv_2303_12522

open Filter MeasureTheory Metric Set TopologicalSpace intervalIntegral TauCeti TauCeti.PDE
open scoped ContDiff ENNReal InnerProductSpace Interval NNReal Real Topology

private abbrev H1Ioo (a b : ℝ) := W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2
private abbrev L2Ioo (a b : ℝ) := Lp ℝ 2 (volume.restrict (Ioo a b))

private lemma continuousOn_w1p_value {a b τ : ℝ} {θ : ℝ → H1Ioo a b}
    (hθ : ContinuousOn θ (Icc 0 τ)) : ContinuousOn (fun t ↦ W1p.value (θ t)) (Icc 0 τ) :=
  ((W1p.valueL (mu := volume) (Omega := ⟨Ioo a b, isOpen_Ioo⟩)
    (p := 2)).continuous.comp_continuousOn hθ).congr fun _ _ ↦ (W1p.valueL_apply _).symm

private lemma intervalIntegrable_of_memLp_Ioo {E : Type*} [NormedAddCommGroup E]
    {τ t : ℝ} {g : ℝ → E}
    (hg : MemLp g 2 (volume.restrict (Ioo 0 τ))) (ht0 : 0 ≤ t) (htτ : t ≤ τ) :
    IntervalIntegrable g volume 0 t :=
  (intervalIntegrable_iff_integrableOn_Ioo_of_le ht0).mpr
    ((hg.integrable one_le_two).mono_measure
      (Measure.restrict_mono (Ioo_subset_Ioo_right htτ) le_rfl))

private lemma l2_inner_eq_intervalIntegral {a b : ℝ} (hab : a < b) (φ ψ : L2Ioo a b) :
    ⟪φ, ψ⟫_ℝ = ∫ x in a..b, (φ : ℝ → ℝ) x * (ψ : ℝ → ℝ) x := by
  rw [L2.inner_def, intervalIntegral.integral_of_le hab.le, integral_Ioc_eq_integral_Ioo]
  refine integral_congr_ae (.of_forall fun x ↦ ?_)
  change ⟪(φ : ℝ → ℝ) x, (ψ : ℝ → ℝ) x⟫_ℝ = _
  rw [RCLike.inner_apply, conj_trivial, mul_comm]

/-! ### Section 1: Closed-Form Harmonic Oscillator Solver & Galerkin Energy Identity -/

section OscillatorODE

private lemma intervalIntegral_finset_sum {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ}
    {a b : ℝ} (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume a b) :
    (∫ x in a..b, ∑ i ∈ s, f i x) = ∑ i ∈ s, ∫ x in a..b, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    have hint_s : IntervalIntegrable (fun x ↦ ∑ j ∈ s, f j x) volume a b := by
      convert IntervalIntegrable.sum s fun j hj ↦ hf j (Finset.mem_insert_of_mem hj) using 1
      ext x; simp
    rw [intervalIntegral.integral_add (hf i (Finset.mem_insert_self i s)) hint_s,
      ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)]

private def clampInterval {τ : ℝ} (hτ : 0 ≤ τ) (g : ℝ → ℝ) (t : ℝ) : ℝ :=
  g (projIcc 0 τ hτ t)

private lemma clampInterval_eq_of_mem {τ : ℝ} (hτ : 0 ≤ τ) (g : ℝ → ℝ) {t : ℝ}
    (ht : t ∈ Icc 0 τ) : clampInterval hτ g t = g t := by
  simp [clampInterval, projIcc_of_mem hτ ht]

private lemma continuous_clampInterval {τ : ℝ} (hτ : 0 ≤ τ) {g : ℝ → ℝ}
    (hg : ContinuousOn g (Icc 0 τ)) : Continuous (clampInterval hτ g) :=
  hg.comp_continuous (continuous_subtype_val.comp continuous_projIcc)
    fun t ↦ (projIcc 0 τ hτ t).2

private def galerkinModeSol (freq c₀ v₀ : ℝ) (g : ℝ → ℝ) (t : ℝ) : ℝ :=
  c₀ * Real.cos (freq * t) + (v₀ / freq) * Real.sin (freq * t) +
    freq⁻¹ * ∫ s in (0 : ℝ)..t, Real.sin (freq * (t - s)) * g s

private def galerkinModeVel (freq c₀ v₀ : ℝ) (g : ℝ → ℝ) (t : ℝ) : ℝ :=
  -c₀ * freq * Real.sin (freq * t) + v₀ * Real.cos (freq * t) +
    ∫ s in (0 : ℝ)..t, Real.cos (freq * (t - s)) * g s

private lemma galerkinModeSol_zero (freq c₀ v₀ : ℝ) (g : ℝ → ℝ) :
    galerkinModeSol freq c₀ v₀ g 0 = c₀ := by simp [galerkinModeSol]

private lemma galerkinModeVel_zero (freq c₀ v₀ : ℝ) (g : ℝ → ℝ) :
    galerkinModeVel freq c₀ v₀ g 0 = v₀ := by simp [galerkinModeVel]

private lemma galerkinModeSol_eq_split (freq c₀ v₀ : ℝ) {g : ℝ → ℝ} (hg : Continuous g) (t : ℝ) :
    galerkinModeSol freq c₀ v₀ g t =
      c₀ * Real.cos (freq * t) + (v₀ / freq) * Real.sin (freq * t) +
        freq⁻¹ * (Real.sin (freq * t) * (∫ s in (0 : ℝ)..t, Real.cos (freq * s) * g s) -
          Real.cos (freq * t) * (∫ s in (0 : ℝ)..t, Real.sin (freq * s) * g s)) := by
  dsimp only [galerkinModeSol]; congr 2
  rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_sub
      ((by fun_prop : Continuous fun s ↦ Real.sin (freq * t) * (Real.cos (freq * s) * g s))
        |>.intervalIntegrable 0 t)
      ((by fun_prop : Continuous fun s ↦ Real.cos (freq * t) * (Real.sin (freq * s) * g s))
        |>.intervalIntegrable 0 t)]
  refine intervalIntegral.integral_congr fun s _ ↦ ?_
  rw [show freq * (t - s) = freq * t - freq * s by ring, Real.sin_sub]; ring

private lemma galerkinModeVel_eq_split (freq c₀ v₀ : ℝ) {g : ℝ → ℝ} (hg : Continuous g) (t : ℝ) :
    galerkinModeVel freq c₀ v₀ g t =
      -c₀ * freq * Real.sin (freq * t) + v₀ * Real.cos (freq * t) +
        (Real.cos (freq * t) * (∫ s in (0 : ℝ)..t, Real.cos (freq * s) * g s) +
          Real.sin (freq * t) * (∫ s in (0 : ℝ)..t, Real.sin (freq * s) * g s)) := by
  dsimp only [galerkinModeVel]; congr 1
  rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_add
      ((by fun_prop : Continuous fun s ↦ Real.cos (freq * t) * (Real.cos (freq * s) * g s))
        |>.intervalIntegrable 0 t)
      ((by fun_prop : Continuous fun s ↦ Real.sin (freq * t) * (Real.sin (freq * s) * g s))
        |>.intervalIntegrable 0 t)]
  refine intervalIntegral.integral_congr fun s _ ↦ ?_
  rw [show freq * (t - s) = freq * t - freq * s by ring, Real.cos_sub]; ring

private lemma hasDerivAt_mul_cos (freq t : ℝ) :
    HasDerivAt (fun r : ℝ ↦ Real.cos (freq * r)) (-Real.sin (freq * t) * freq) t :=
  (Real.hasDerivAt_cos (freq * t)).comp t
    (((hasDerivAt_id' t).const_mul freq).congr_deriv (mul_one freq))

private lemma hasDerivAt_mul_sin (freq t : ℝ) :
    HasDerivAt (fun r : ℝ ↦ Real.sin (freq * r)) (Real.cos (freq * t) * freq) t :=
  (Real.hasDerivAt_sin (freq * t)).comp t
    (((hasDerivAt_id' t).const_mul freq).congr_deriv (mul_one freq))

private lemma hasDerivAt_trig_mul_int (freq : ℝ) {g : ℝ → ℝ} (hg : Continuous g) (t : ℝ) :
    HasDerivAt (fun r ↦ ∫ s in (0 : ℝ)..r, Real.cos (freq * s) * g s)
      (Real.cos (freq * t) * g t) t ∧
    HasDerivAt (fun r ↦ ∫ s in (0 : ℝ)..r, Real.sin (freq * s) * g s)
      (Real.sin (freq * t) * g t) t :=
  ⟨intervalIntegral.integral_hasDerivAt_right
      ((by fun_prop : Continuous fun s ↦ Real.cos (freq * s) * g s).intervalIntegrable 0 t)
      ((by fun_prop : Continuous fun s ↦ Real.cos (freq * s) * g s).stronglyMeasurableAtFilter _ _)
      (by fun_prop),
    intervalIntegral.integral_hasDerivAt_right
      ((by fun_prop : Continuous fun s ↦ Real.sin (freq * s) * g s).intervalIntegrable 0 t)
      ((by fun_prop : Continuous fun s ↦ Real.sin (freq * s) * g s).stronglyMeasurableAtFilter _ _)
      (by fun_prop)⟩

private lemma hasDerivAt_galerkinModeSol {freq : ℝ} (hfreq : freq ≠ 0) (c₀ v₀ : ℝ) {g : ℝ → ℝ}
    (hg : Continuous g) (t : ℝ) :
    HasDerivAt (galerkinModeSol freq c₀ v₀ g) (galerkinModeVel freq c₀ v₀ g t) t := by
  obtain ⟨h1, h2⟩ := hasDerivAt_trig_mul_int freq hg t
  have hd := (((hasDerivAt_mul_cos freq t).const_mul c₀).add
    ((hasDerivAt_mul_sin freq t).const_mul (v₀ / freq))).add
    ((((hasDerivAt_mul_sin freq t).mul h1).sub
      ((hasDerivAt_mul_cos freq t).mul h2)).const_mul freq⁻¹)
  refine (hd.congr_of_eventuallyEq
    (.of_forall fun r ↦ galerkinModeSol_eq_split freq c₀ v₀ hg r)).congr_deriv ?_
  rw [galerkinModeVel_eq_split freq c₀ v₀ hg t]; field_simp [hfreq]; ring

private lemma hasDerivAt_galerkinModeVel (freq c₀ v₀ : ℝ) {g : ℝ → ℝ} (hg : Continuous g) (t : ℝ) :
    HasDerivAt (galerkinModeVel freq c₀ v₀ g)
      (-freq ^ 2 * galerkinModeSol freq c₀ v₀ g t + g t) t := by
  obtain ⟨h1, h2⟩ := hasDerivAt_trig_mul_int freq hg t
  have hd := (((hasDerivAt_mul_sin freq t).const_mul (-c₀ * freq)).add
    ((hasDerivAt_mul_cos freq t).const_mul v₀)).add
    (((hasDerivAt_mul_cos freq t).mul h1).add ((hasDerivAt_mul_sin freq t).mul h2))
  refine (hd.congr_of_eventuallyEq
    (.of_forall fun r ↦ galerkinModeVel_eq_split freq c₀ v₀ hg r)).congr_deriv ?_
  rw [galerkinModeSol_eq_split freq c₀ v₀ hg t]
  have htrig : Real.cos (freq * t) ^ 2 + Real.sin (freq * t) ^ 2 = 1 :=
    Real.cos_sq_add_sin_sq (freq * t)
  by_cases hfreq : freq = 0
  · subst hfreq; simp
  · calc (-c₀ * freq * (Real.cos (freq * t) * freq) + v₀ * (-Real.sin (freq * t) * freq)) +
          (-Real.sin (freq * t) * freq * (∫ s in (0 : ℝ)..t, Real.cos (freq * s) * g s) +
            Real.cos (freq * t) * (Real.cos (freq * t) * g t) +
            (Real.cos (freq * t) * freq * (∫ s in (0 : ℝ)..t, Real.sin (freq * s) * g s) +
              Real.sin (freq * t) * (Real.sin (freq * t) * g t)))
        = -freq ^ 2 * (c₀ * Real.cos (freq * t) + (v₀ / freq) * Real.sin (freq * t) +
            freq⁻¹ * (Real.sin (freq * t) * (∫ s in (0 : ℝ)..t, Real.cos (freq * s) * g s) -
              Real.cos (freq * t) * (∫ s in (0 : ℝ)..t, Real.sin (freq * s) * g s))) +
            (Real.cos (freq * t) ^ 2 + Real.sin (freq * t) ^ 2) * g t := by
          field_simp [hfreq]; ring
      _ = _ := by rw [htrig, one_mul]

private lemma contDiff_galerkinModeSol {freq : ℝ} (hfreq : freq ≠ 0) (c₀ v₀ : ℝ) {g : ℝ → ℝ}
    (hg : Continuous g) :
    ContDiff ℝ 2 (galerkinModeSol freq c₀ v₀ g) ∧
      deriv (galerkinModeSol freq c₀ v₀ g) = galerkinModeVel freq c₀ v₀ g ∧
      ∀ t, iteratedDeriv 2 (galerkinModeSol freq c₀ v₀ g) t +
        freq ^ 2 * galerkinModeSol freq c₀ v₀ g t = g t := by
  have hderiv1 : deriv (galerkinModeSol freq c₀ v₀ g) = galerkinModeVel freq c₀ v₀ g :=
    funext fun t ↦ (hasDerivAt_galerkinModeSol hfreq c₀ v₀ hg t).deriv
  have hderiv2 : deriv (galerkinModeVel freq c₀ v₀ g) =
      fun t ↦ -freq ^ 2 * galerkinModeSol freq c₀ v₀ g t + g t :=
    funext fun t ↦ (hasDerivAt_galerkinModeVel freq c₀ v₀ hg t).deriv
  have hcont_sol : Continuous (galerkinModeSol freq c₀ v₀ g) :=
    Differentiable.continuous fun t ↦ (hasDerivAt_galerkinModeSol hfreq c₀ v₀ hg t).differentiableAt
  have hcd_vel : ContDiff ℝ 1 (galerkinModeVel freq c₀ v₀ g) :=
    contDiff_one_iff_deriv.2 ⟨fun t ↦ (hasDerivAt_galerkinModeVel freq c₀ v₀ hg t).differentiableAt,
      by rw [hderiv2]; exact (continuous_const.mul hcont_sol).add hg⟩
  have hcd_sol : ContDiff ℝ 2 (galerkinModeSol freq c₀ v₀ g) := by
    rw [show (2 : ℕ∞ω) = (1 : ℕ) + 1 by norm_num, contDiff_succ_iff_deriv]
    refine ⟨fun t ↦ (hasDerivAt_galerkinModeSol hfreq c₀ v₀ hg t).differentiableAt, by simp, ?_⟩
    rw [hderiv1]; exact hcd_vel
  refine ⟨hcd_sol, hderiv1, fun t ↦ ?_⟩
  rw [iteratedDeriv_succ, iteratedDeriv_one, hderiv1, hderiv2]; ring

private lemma abs_int_cos_mul_le (freq : ℝ) {τ M : ℝ} (hM : 0 ≤ M) {h : ℝ → ℝ}
    (hh : Continuous h) (hh_bd : ∀ s ∈ Icc 0 τ, |h s| ≤ M) {t : ℝ} (ht : t ∈ Icc 0 τ) :
    |∫ s in (0 : ℝ)..t, Real.cos (freq * (t - s)) * h s| ≤ τ * M := by
  have hint : ∫ s in (0 : ℝ)..t, |Real.cos (freq * (t - s)) * h s| ≤ ∫ _ in (0 : ℝ)..t, M := by
    refine intervalIntegral.integral_mono_on ht.1
      ((by fun_prop : Continuous fun s ↦ |Real.cos (freq * (t - s)) * h s|).intervalIntegrable 0 t)
      intervalIntegrable_const fun s hs ↦ ?_
    rw [abs_mul]
    exact (mul_le_mul (Real.abs_cos_le_one _) (hh_bd s ⟨hs.1, hs.2.trans ht.2⟩)
      (abs_nonneg _) zero_le_one).trans_eq (one_mul M)
  rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hint
  exact (intervalIntegral.abs_integral_le_integral_abs ht.1).trans
    (hint.trans (mul_le_mul_of_nonneg_right ht.2 hM))

private lemma abs_galerkinModeVel_le (freq c₀ v₀ : ℝ) {τ M : ℝ} (hM : 0 ≤ M) {g : ℝ → ℝ}
    (hg : Continuous g) (hg_bd : ∀ s ∈ Icc 0 τ, |g s| ≤ M) {t : ℝ} (ht : t ∈ Icc 0 τ) :
    |galerkinModeVel freq c₀ v₀ g t| ≤ |c₀| * |freq| + |v₀| + τ * M := by
  have hint_abs := abs_int_cos_mul_le freq hM hg hg_bd ht
  dsimp only [galerkinModeVel]
  have h1 : |-c₀ * freq * Real.sin (freq * t) + v₀ * Real.cos (freq * t)| ≤
      |c₀| * |freq| + |v₀| := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_mul, abs_neg]
    exact add_le_add (mul_le_mul_of_nonneg_left (Real.abs_sin_le_one _) (by positivity))
      (mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) (abs_nonneg _)) |>.trans_eq (by ring)
  linarith [abs_add_le (-c₀ * freq * Real.sin (freq * t) + v₀ * Real.cos (freq * t))
    (∫ s in (0 : ℝ)..t, Real.cos (freq * (t - s)) * g s)]

private lemma abs_galerkinModeVel_sub_le (freq c₀ v₀ : ℝ) {τ L : ℝ} (hL : 0 ≤ L) {g₁ g₂ : ℝ → ℝ}
    (hg₁ : Continuous g₁) (hg₂ : Continuous g₂)
    (hdiff : ∀ s ∈ Icc 0 τ, |g₁ s - g₂ s| ≤ L) {t : ℝ} (ht : t ∈ Icc 0 τ) :
    |galerkinModeVel freq c₀ v₀ g₁ t - galerkinModeVel freq c₀ v₀ g₂ t| ≤ τ * L := by
  have hsub : galerkinModeVel freq c₀ v₀ g₁ t - galerkinModeVel freq c₀ v₀ g₂ t =
      ∫ s in (0 : ℝ)..t, Real.cos (freq * (t - s)) * (g₁ s - g₂ s) := by
    dsimp only [galerkinModeVel]
    have hlin : (∫ s in (0 : ℝ)..t, Real.cos (freq * (t - s)) * g₁ s) -
        (∫ s in (0 : ℝ)..t, Real.cos (freq * (t - s)) * g₂ s) =
        ∫ s in (0 : ℝ)..t, Real.cos (freq * (t - s)) * (g₁ s - g₂ s) := by
      rw [← intervalIntegral.integral_sub
        ((by fun_prop : Continuous fun s ↦ Real.cos (freq * (t - s)) * g₁ s).intervalIntegrable 0 t)
        ((by fun_prop : Continuous fun s ↦
          Real.cos (freq * (t - s)) * g₂ s).intervalIntegrable 0 t)]
      exact intervalIntegral.integral_congr fun s _ ↦ by ring
    linarith
  rw [hsub]; exact abs_int_cos_mul_le freq hL (hg₁.sub hg₂) hdiff ht

private lemma galerkin_energy_identity {τ : ℝ} {n : ℕ} {lam : Fin n → ℝ}
    {c : ℝ → Fin n → ℝ} {g : ℝ → Fin n → ℝ}
    (hc : ContDiff ℝ 2 c) (hg : ∀ k : Fin n, ContinuousOn (fun s ↦ g s k) (Icc 0 τ))
    (hode : ∀ t ∈ Icc 0 τ, ∀ k : Fin n,
      iteratedDeriv 2 (fun s ↦ c s k) t + lam k * c t k = g t k)
    {t : ℝ} (ht : t ∈ Icc 0 τ) :
    (1 / 2 : ℝ) * ∑ k : Fin n, (deriv (fun s ↦ c s k) t ^ 2 + lam k * c t k ^ 2) -
        (1 / 2 : ℝ) * ∑ k : Fin n, (deriv (fun s ↦ c s k) 0 ^ 2 + lam k * c 0 k ^ 2) =
      ∫ s in (0 : ℝ)..t, ∑ k : Fin n, deriv (fun r ↦ c r k) s * g s k := by
  have hck : ∀ k : Fin n, ContDiff ℝ ((1 : ℕ∞ω) + 1) (fun s ↦ c s k) :=
    fun k ↦ (contDiff_pi.1 hc) k
  have hcd1 : ∀ k : Fin n, ContDiff ℝ 1 (deriv (fun s ↦ c s k)) := fun k ↦ (hck k).deriv'
  have hint_k : ∀ k : Fin n, IntervalIntegrable (fun s ↦ deriv (fun r ↦ c r k) s * g s k)
      volume 0 t := fun k ↦
    (((hcd1 k).continuous.continuousOn.mono (Icc_subset_Icc_right ht.2)).mul
      ((hg k).mono (Icc_subset_Icc_right ht.2))).intervalIntegrable_of_Icc ht.1
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib,
    intervalIntegral_finset_sum _ fun k _ ↦ hint_k k]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hderiv_e : ∀ s ∈ uIcc 0 t,
      HasDerivAt (fun r ↦ (1 / 2 : ℝ) * (deriv (fun q ↦ c q k) r ^ 2 + lam k * c r k ^ 2))
        (deriv (fun r ↦ c r k) s * g s k) s := by
    intro s hs; rw [uIcc_of_le ht.1] at hs
    have hd_c : HasDerivAt (fun r ↦ c r k) (deriv (fun r ↦ c r k) s) s :=
      ((hck k).differentiable (by norm_num) s).hasDerivAt
    have hd_c' : HasDerivAt (deriv (fun r ↦ c r k)) (iteratedDeriv 2 (fun r ↦ c r k) s) s := by
      rw [iteratedDeriv_succ, iteratedDeriv_one]
      exact ((hcd1 k).differentiable one_ne_zero s).hasDerivAt
    refine (((hd_c'.pow 2).add ((hd_c.pow 2).const_mul (lam k))).const_mul
      (1 / 2 : ℝ)).congr_deriv ?_
    have hode_s := hode s ⟨hs.1, hs.2.trans ht.2⟩ k
    calc (1 / 2 : ℝ) * (2 * deriv (fun r ↦ c r k) s ^ 1 * iteratedDeriv 2 (fun r ↦ c r k) s +
          lam k * (2 * c s k ^ 1 * deriv (fun r ↦ c r k) s))
        = deriv (fun r ↦ c r k) s * (iteratedDeriv 2 (fun r ↦ c r k) s + lam k * c s k) := by ring
      _ = deriv (fun r ↦ c r k) s * g s k := by rw [hode_s]
  exact (intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv_e (hint_k k)).symm

end OscillatorODE

/-! ### Section 2: Short-Time Contraction Mapping on `[0, τ]` -/

section LocalExistence

private lemma isFiniteMeasure_Ioo_approx (a b : ℝ) :
    IsFiniteMeasure (volume.restrict (Ioo a b)) :=
  isFiniteMeasure_restrict.2 (by simp)

private def modeFreq (a b : ℝ) (k : ℕ) : ℝ := ((k + 1 : ℕ) : ℝ) * π / (b - a)

private lemma modeFreq_pos {a b : ℝ} (hab : a < b) (k : ℕ) : 0 < modeFreq a b k :=
  div_pos (mul_pos (Nat.cast_pos.2 (Nat.succ_pos k)) Real.pi_pos) (sub_pos.2 hab)

private lemma modeFreq_sq {a b : ℝ} (k : ℕ) : modeFreq a b k ^ 2 = intervalSineEigenvalue a b k :=
  rfl

private def modeDerivMax (a b : ℝ) (n : ℕ) : ℝ :=
  Real.sqrt (2 / (b - a)) * ((n : ℝ) * π / (b - a))

private lemma modeDerivMax_nonneg {a b : ℝ} (hab : a < b) (n : ℕ) : 0 ≤ modeDerivMax a b n := by
  have : 0 < b - a := sub_pos.2 hab; unfold modeDerivMax; positivity

private lemma continuous_deriv_intervalSineMode (a b : ℝ) (k : ℕ) :
    Continuous (deriv (intervalSineMode a b k)) :=
  (((contDiff_intervalSineMode a b k).of_le le_top :
    ContDiff ℝ ((1 : ℕ∞ω) + 1) _).deriv').continuous

private lemma abs_deriv_intervalSineMode_le {a b : ℝ} (hab : a < b) {n : ℕ} (k : Fin n) (x : ℝ) :
    |deriv (intervalSineMode a b k.1) x| ≤ modeDerivMax a b n := by
  have hba : 0 < b - a := sub_pos.2 hab
  rw [deriv_intervalSineMode, abs_mul, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _),
    ← modeFreq, abs_of_nonneg (modeFreq_pos hab k.1).le]
  have hk_le : modeFreq a b k.1 ≤ (n : ℝ) * π / (b - a) := by
    unfold modeFreq; gcongr; exact Nat.cast_le.2 k.2
  exact (mul_le_mul (mul_le_mul_of_nonneg_left hk_le (Real.sqrt_nonneg _))
    (Real.abs_cos_le_one _) (abs_nonneg _) (by positivity)).trans_eq (mul_one _)

private def modeProjBound (a b : ℝ) (n : ℕ) : ℝ := modeDerivMax a b n * Real.sqrt (b - a)

private lemma modeProjBound_nonneg {a b : ℝ} (hab : a < b) (n : ℕ) :
    0 ≤ modeProjBound a b n := mul_nonneg (modeDerivMax_nonneg hab n) (Real.sqrt_nonneg _)

private lemma memLp_deriv_intervalSineMode {a b : ℝ} (hab : a < b) {n : ℕ} (k : Fin n) :
    MemLp (deriv (intervalSineMode a b k.1)) 2 (volume.restrict (Ioo a b)) :=
  MemLp.of_bound (((continuous_deriv_intervalSineMode a b k.1).continuousOn.aestronglyMeasurable
    measurableSet_Icc).mono_set Ioo_subset_Icc_self) (modeDerivMax a b n)
    (.of_forall fun x ↦ abs_deriv_intervalSineMode_le hab k x)

private def sineModeDerivLp {a b : ℝ} (hab : a < b) {n : ℕ} (k : Fin n) : L2Ioo a b :=
  (memLp_deriv_intervalSineMode hab k).toLp (deriv (intervalSineMode a b k.1))

private lemma intervalIntegral_mul_deriv_sineMode_eq {a b : ℝ} (hab : a < b) {n : ℕ}
    (k : Fin n) (φ : L2Ioo a b) :
    (∫ x in a..b, (φ : ℝ → ℝ) x * deriv (intervalSineMode a b k.1) x) =
      ⟪φ, sineModeDerivLp hab k⟫_ℝ := by
  rw [l2_inner_eq_intervalIntegral hab, intervalIntegral.integral_of_le hab.le,
    intervalIntegral.integral_of_le hab.le, integral_Ioc_eq_integral_Ioo,
    integral_Ioc_eq_integral_Ioo]
  refine integral_congr_ae ((memLp_deriv_intervalSineMode hab k).coeFn_toLp.mono fun x hx ↦ ?_)
  dsimp only [sineModeDerivLp]; rw [hx]

private lemma abs_intervalIntegral_mul_deriv_sineMode_le {a b : ℝ} (hab : a < b) {n : ℕ}
    (k : Fin n) (φ : L2Ioo a b) :
    |∫ x in a..b, (φ : ℝ → ℝ) x * deriv (intervalSineMode a b k.1) x| ≤
      modeProjBound a b n * ‖φ‖ := by
  have := isFiniteMeasure_Ioo_approx a b
  have hba : 0 < b - a := sub_pos.2 hab
  have hd_norm : ‖sineModeDerivLp hab k‖ ≤ modeProjBound a b n := by
    rw [sineModeDerivLp, Lp.norm_toLp]
    have heb := eLpNorm_le_of_ae_bound (μ := volume.restrict (Ioo a b)) (p := 2)
      (memLp_deriv_intervalSineMode hab k).aestronglyMeasurable
      (.of_forall fun x ↦ by
        rw [Real.norm_eq_abs]; exact abs_deriv_intervalSineMode_le hab k x)
    have hvol : (volume.restrict (Ioo a b) univ) ^ (1 / (2 : ENNReal).toReal) =
        ENNReal.ofReal (Real.sqrt (b - a)) := by
      simp [Real.volume_Ioo, Real.sqrt_eq_rpow, ENNReal.ofReal_rpow_of_pos hba]
    rw [one_div] at hvol
    rw [hvol, mul_comm, ← ENNReal.ofReal_mul (modeDerivMax_nonneg hab n)] at heb
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top heb).trans_eq
      (ENNReal.toReal_ofReal (modeProjBound_nonneg hab n))
  rw [intervalIntegral_mul_deriv_sineMode_eq hab k φ, mul_comm]
  exact (abs_real_inner_le_norm φ _).trans (mul_le_mul_of_nonneg_left hd_norm (norm_nonneg φ))

private def galForcing (a b μ : ℝ) {n : ℕ} (k : Fin n) (θ : ℝ → L2Ioo a b) (t : ℝ) : ℝ :=
  -μ * ∫ x in a..b, (θ t : ℝ → ℝ) x * deriv (intervalSineMode a b k.1) x

private lemma continuousOn_galForcing {a b μ τ : ℝ} (hab : a < b) {n : ℕ} (k : Fin n)
    {θ : ℝ → L2Ioo a b} (hθ : ContinuousOn θ (Icc 0 τ)) :
    ContinuousOn (galForcing a b μ k θ) (Icc 0 τ) := by
  have heq : galForcing a b μ k θ = fun t ↦ -μ * ⟪sineModeDerivLp hab k, θ t⟫_ℝ :=
    funext fun t ↦ by
      dsimp only [galForcing]
      rw [intervalIntegral_mul_deriv_sineMode_eq hab k (θ t), real_inner_comm]
  rw [heq]
  exact continuousOn_const.mul ((innerSL ℝ (sineModeDerivLp hab k)).continuous.comp_continuousOn hθ)

/-- Local-in-time uniform bound on `|u_{n,tx}|` on `[0, τ]`. -/
def localVelBound (a b μ : ℝ) (n : ℕ) (R V₀ : ℝ) : ℝ :=
  modeDerivMax a b n * (V₀ + (n : ℝ) * (|μ| * modeProjBound a b n * R))

private def localVelLip (a b μ : ℝ) (n : ℕ) : ℝ :=
  (n : ℝ) * modeDerivMax a b n * (|μ| * modeProjBound a b n)

/-- Contraction time-step threshold `τ₀` for the local half-Galerkin map. -/
def localStepThreshold (a b μ : ℝ) (n : ℕ) (R V₀ : ℝ) : ℝ :=
  min 1 (1 / (4 * (|μ| * localVelBound a b μ n R V₀ * R +
    |μ| * (localVelLip a b μ n * R + localVelBound a b μ n R V₀) + 1)))

/-- Positivity of `localStepThreshold` for non-negative `R` and `V₀`. -/
lemma localStepThreshold_pos {a b μ : ℝ} (hab : a < b) (n : ℕ) {R V₀ : ℝ}
    (hR : 0 ≤ R) (hV₀ : 0 ≤ V₀) : 0 < localStepThreshold a b μ n R V₀ := by
  have := modeDerivMax_nonneg hab n; have := modeProjBound_nonneg hab n
  have : 0 ≤ localVelBound a b μ n R V₀ := by unfold localVelBound; positivity
  have : 0 ≤ localVelLip a b μ n := by unfold localVelLip; positivity
  unfold localStepThreshold; positivity

private lemma memLp_heatCoupling {a b μ M : ℝ} {u_tx : ℝ → ℝ}
    (hu_cont : Continuous u_tx) (hu_bd : ∀ x ∈ Ioo a b, |u_tx x| ≤ M) (φ : L2Ioo a b) :
    MemLp (fun x ↦ μ * u_tx x * (φ : ℝ → ℝ) x) 2 (volume.restrict (Ioo a b)) := by
  refine ((Lp.memLp φ).norm.const_mul (|μ| * M)).mono'
    (((continuous_const.mul hu_cont).aestronglyMeasurable).mul (Lp.aestronglyMeasurable φ)) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_mul, mul_assoc, mul_assoc]
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (hu_bd x hx) (abs_nonneg _)) (abs_nonneg _)

private lemma norm_le_linear_comb_of_ae_abs_le {a b L₁ L₂ : ℝ} (hL1 : 0 ≤ L₁) (hL2 : 0 ≤ L₂)
    (f g₁ g₂ : L2Ioo a b)
    (hpt : ∀ᵐ x ∂volume.restrict (Ioo a b),
      |(f : ℝ → ℝ) x| ≤ L₁ * |(g₁ : ℝ → ℝ) x| + L₂ * |(g₂ : ℝ → ℝ) x|) :
    ‖f‖ ≤ L₁ * ‖g₁‖ + L₂ * ‖g₂‖ := by
  have hi1 : Integrable (fun x ↦ L₁ ^ 2 * (g₁ : ℝ → ℝ) x ^ 2) (volume.restrict (Ioo a b)) :=
    (Lp.memLp g₁).integrable_sq.const_mul _
  have hi2 : Integrable (fun x ↦ 2 * L₁ * L₂ * (|(g₁ : ℝ → ℝ) x| * |(g₂ : ℝ → ℝ) x|))
      (volume.restrict (Ioo a b)) :=
    ((Lp.memLp g₁).norm.integrable_mul (Lp.memLp g₂).norm).const_mul _
  have hi3 : Integrable (fun x ↦ L₂ ^ 2 * (g₂ : ℝ → ℝ) x ^ 2) (volume.restrict (Ioo a b)) :=
    (Lp.memLp g₂).integrable_sq.const_mul _
  have hsq : ‖f‖ ^ 2 ≤ (L₁ * ‖g₁‖ + L₂ * ‖g₂‖) ^ 2 := by
    rw [← Lp.integral_norm_sq_eq_norm_sq]
    have hi12 : Integrable (fun x ↦ L₁ ^ 2 * (g₁ : ℝ → ℝ) x ^ 2 +
        2 * L₁ * L₂ * (|(g₁ : ℝ → ℝ) x| * |(g₂ : ℝ → ℝ) x|)) (volume.restrict (Ioo a b)) :=
      hi1.add hi2
    have hint_le : (∫ x in Ioo a b, ‖(f : ℝ → ℝ) x‖ ^ 2) ≤
        L₁ ^ 2 * (∫ x in Ioo a b, (g₁ : ℝ → ℝ) x ^ 2) +
          2 * L₁ * L₂ * (∫ x in Ioo a b, |(g₁ : ℝ → ℝ) x| * |(g₂ : ℝ → ℝ) x|) +
          L₂ ^ 2 * (∫ x in Ioo a b, (g₂ : ℝ → ℝ) x ^ 2) := by
      rw [← MeasureTheory.integral_const_mul, ← MeasureTheory.integral_const_mul,
        ← MeasureTheory.integral_const_mul, ← integral_add hi1 hi2, ← integral_add hi12 hi3]
      refine MeasureTheory.integral_mono_ae (Lp.memLp f).norm.integrable_sq
        (hi12.add hi3) ?_
      filter_upwards [hpt] with x hx
      rw [Real.norm_eq_abs]
      have hsq1 : |(f : ℝ → ℝ) x| ^ 2 ≤ (L₁ * |(g₁ : ℝ → ℝ) x| + L₂ * |(g₂ : ℝ → ℝ) x|) ^ 2 :=
        (sq_le_sq₀ (abs_nonneg _) (by positivity)).mpr hx
      have hid : (L₁ * |(g₁ : ℝ → ℝ) x| + L₂ * |(g₂ : ℝ → ℝ) x|) ^ 2 =
          L₁ ^ 2 * (g₁ : ℝ → ℝ) x ^ 2 +
            2 * L₁ * L₂ * (|(g₁ : ℝ → ℝ) x| * |(g₂ : ℝ → ℝ) x|) +
            L₂ ^ 2 * (g₂ : ℝ → ℝ) x ^ 2 := by
        have hg1 : |(g₁ : ℝ → ℝ) x| ^ 2 = (g₁ : ℝ → ℝ) x ^ 2 := sq_abs _
        have hg2 : |(g₂ : ℝ → ℝ) x| ^ 2 = (g₂ : ℝ → ℝ) x ^ 2 := sq_abs _
        nlinarith
      linarith
    have hcs := TauCeti.sq_integral_mul_le_integral_sq_mul_integral_sq
      (Lp.memLp g₁).norm (Lp.memLp g₂).norm
    have hn1 : (∫ x in Ioo a b, ‖(g₁ : ℝ → ℝ) x‖ ^ 2) = ‖g₁‖ ^ 2 :=
      Lp.integral_norm_sq_eq_norm_sq g₁
    have hn2 : (∫ x in Ioo a b, ‖(g₂ : ℝ → ℝ) x‖ ^ 2) = ‖g₂‖ ^ 2 :=
      Lp.integral_norm_sq_eq_norm_sq g₂
    have hn1' : (∫ x in Ioo a b, (g₁ : ℝ → ℝ) x ^ 2) = ‖g₁‖ ^ 2 := by
      simpa [Real.norm_eq_abs, sq_abs] using hn1
    have hn2' : (∫ x in Ioo a b, (g₂ : ℝ → ℝ) x ^ 2) = ‖g₂‖ ^ 2 := by
      simpa [Real.norm_eq_abs, sq_abs] using hn2
    rw [hn1, hn2] at hcs
    rw [hn1', hn2'] at hint_le
    simp only [Real.norm_eq_abs] at hcs
    have hcross_nn : 0 ≤ ∫ x in Ioo a b, |(g₁ : ℝ → ℝ) x| * |(g₂ : ℝ → ℝ) x| :=
      integral_nonneg fun _ ↦ by positivity
    have hcross : (∫ x in Ioo a b, |(g₁ : ℝ → ℝ) x| * |(g₂ : ℝ → ℝ) x|) ≤ ‖g₁‖ * ‖g₂‖ :=
      (sq_le_sq₀ hcross_nn (by positivity)).mp (hcs.trans_eq (by ring))
    have hL12 : 0 ≤ 2 * L₁ * L₂ := by positivity
    nlinarith [norm_nonneg g₁, norm_nonneg g₂]
  exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp hsq

/-- Local-in-time existence of a half-Galerkin approximate solution on `[0, τ]`. -/
theorem exists_local_approx_solution {a b μ τ R V₀ : ℝ} {n : ℕ} (hab : a < b) (hτ : 0 < τ)
    (hR : 0 ≤ R) (hV₀ : 0 ≤ V₀) (hτ_le : τ ≤ localStepThreshold a b μ n R V₀)
    (c_init v_init : Fin n → ℝ) (θ_init : W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2)
    (hθ_init : ‖W1p.value θ_init‖ + 1 ≤ R)
    (hinit_vel :
      ∑ k : Fin n, (|c_init k| * (((k.1 + 1 : ℕ) : ℝ) * π / (b - a)) + |v_init k|) ≤ V₀) :
    ∃ (c : ℝ → Fin n → ℝ) (θ_sol : ℝ → W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2)
      (θ_der f : ℝ → Lp ℝ 2 (volume.restrict (Ioo a b))),
      ContDiff ℝ 2 c ∧
      (∀ k : Fin n, c 0 k = c_init k ∧ deriv (fun t ↦ c t k) 0 = v_init k) ∧
      (∀ t ∈ Icc 0 τ, ∀ k : Fin n,
        iteratedDeriv 2 (fun s ↦ c s k) t + intervalSineEigenvalue a b k.1 * c t k =
          -μ * ∫ x in a..b, (W1p.value (θ_sol t) : ℝ → ℝ) x * deriv (intervalSineMode a b k.1) x) ∧
      IsIntervalNeumannHeatSol a b τ 1 θ_init f θ_sol θ_der ∧
      MemLp f 2 (volume.restrict (Ioo 0 τ)) ∧
      (∀ t ∈ Icc 0 τ, ‖W1p.value (θ_sol t)‖ ≤ R) ∧
      (∀ t ∈ Icc 0 τ, (f t : ℝ → ℝ) =ᵐ[volume.restrict (Ioo a b)] fun x ↦
        μ * deriv (intervalSineGalerkinFun a b (fun k ↦ deriv (fun s ↦ c s k) t)) x *
          (W1p.value (θ_sol t) : ℝ → ℝ) x) ∧
      (∀ t ∈ Icc 0 τ, ∀ x : ℝ,
        |μ * deriv (intervalSineGalerkinFun a b (fun k ↦ deriv (fun s ↦ c s k) t)) x| ≤
          |μ| * localVelBound a b μ n R V₀) := by
  have := isFiniteMeasure_Ioo_approx a b
  have := isFiniteMeasure_Ioo_approx 0 τ
  let H := L2Ioo a b
  let I := Icc (0 : ℝ) τ
  have hτ1 : τ ≤ 1 := hτ_le.trans (min_le_left _ _)
  let extθ (w : C(I, H)) (t : ℝ) : H :=
    w ⟨max 0 (min t τ), ⟨le_max_left _ _, max_le hτ.le (min_le_right _ _)⟩⟩
  have hext_eq : ∀ (w : C(I, H)) (s : I), extθ w s.1 = w s := fun w s ↦
    congrArg w (Subtype.ext (by
      change max 0 (min s.1 τ) = s.1; rw [min_eq_left s.2.2, max_eq_right s.2.1]))
  have hext_cont : ∀ w : C(I, H), ContinuousOn (extθ w) (Icc 0 τ) := fun w ↦
    (w.continuous.comp ((continuous_const.max (continuous_id.min continuous_const)).subtype_mk _))
      |>.continuousOn
  let cMap (w : C(I, H)) (t : ℝ) (k : Fin n) : ℝ :=
    galerkinModeSol (modeFreq a b k.1) (c_init k) (v_init k)
      (clampInterval hτ.le (galForcing a b μ k (extθ w))) t
  let vMap (w : C(I, H)) (t : ℝ) (k : Fin n) : ℝ :=
    galerkinModeVel (modeFreq a b k.1) (c_init k) (v_init k)
      (clampInterval hτ.le (galForcing a b μ k (extθ w))) t
  have hcMap_prop : ∀ w : C(I, H), ContDiff ℝ 2 (cMap w) ∧
      (∀ k : Fin n, cMap w 0 k = c_init k ∧ deriv (fun t ↦ cMap w t k) 0 = v_init k) ∧
      (∀ t ∈ Icc 0 τ, ∀ k : Fin n,
        iteratedDeriv 2 (fun s ↦ cMap w s k) t + intervalSineEigenvalue a b k.1 * cMap w t k =
          galForcing a b μ k (extθ w) t) ∧
      (∀ t k, deriv (fun s ↦ cMap w s k) t = vMap w t k) := by
    intro w
    have hcd : ∀ k : Fin n, ContDiff ℝ 2 (fun t ↦ cMap w t k) ∧
        (deriv (fun t ↦ cMap w t k) = fun t ↦ vMap w t k) ∧
        ∀ t, iteratedDeriv 2 (fun s ↦ cMap w s k) t +
          modeFreq a b k.1 ^ 2 * cMap w t k =
            clampInterval hτ.le (galForcing a b μ k (extθ w)) t :=
      fun k ↦ contDiff_galerkinModeSol (modeFreq_pos hab k.1).ne' (c_init k) (v_init k)
        (continuous_clampInterval hτ.le (continuousOn_galForcing hab k (hext_cont w)))
    refine ⟨contDiff_pi.2 fun k ↦ (hcd k).1, fun k ↦ ?_, fun t ht k ↦ ?_, fun t k ↦ ?_⟩
    · refine ⟨galerkinModeSol_zero _ _ _ _, ?_⟩
      rw [(hcd k).2.1]
      exact galerkinModeVel_zero _ _ _ _
    · have hode := (hcd k).2.2 t; rwa [modeFreq_sq, clampInterval_eq_of_mem hτ.le _ ht] at hode
    · rw [(hcd k).2.1]
  let uTxMap (w : C(I, H)) (t x : ℝ) : ℝ :=
    deriv (intervalSineGalerkinFun a b (fun k ↦ vMap w t k)) x
  have huTx_bd : ∀ w : C(I, H), ‖w‖ ≤ R → ∀ t ∈ Icc 0 τ, ∀ x : ℝ,
      |uTxMap w t x| ≤ localVelBound a b μ n R V₀ := by
    intro w hw t ht x
    have hv_k : ∀ k : Fin n, |vMap w t k| ≤
        |c_init k| * modeFreq a b k.1 + |v_init k| + |μ| * modeProjBound a b n * R := by
      intro k
      have hg_bd : ∀ s ∈ Icc 0 τ, |clampInterval hτ.le (galForcing a b μ k (extθ w)) s| ≤
          |μ| * modeProjBound a b n * R := by
        intro s hs
        rw [clampInterval_eq_of_mem hτ.le _ hs, galForcing, abs_mul, abs_neg]
        have hws : ‖extθ w s‖ ≤ R := by
          rw [hext_eq w ⟨s, hs⟩]; exact (w.norm_coe_le_norm ⟨s, hs⟩).trans hw
        exact (mul_le_mul_of_nonneg_left (abs_intervalIntegral_mul_deriv_sineMode_le hab k _)
          (abs_nonneg _)).trans
          ((mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hws (modeProjBound_nonneg hab n))
            (abs_nonneg _)).trans_eq (by ring))
      have hb := abs_galerkinModeVel_le (modeFreq a b k.1) (c_init k) (v_init k)
        (by have := modeProjBound_nonneg hab n; positivity)
        (continuous_clampInterval hτ.le (continuousOn_galForcing hab k (hext_cont w))) hg_bd ht
      rw [abs_of_pos (modeFreq_pos hab k.1)] at hb
      have hτM : τ * (|μ| * modeProjBound a b n * R) ≤ 1 * (|μ| * modeProjBound a b n * R) :=
        mul_le_mul_of_nonneg_right hτ1 (by have := modeProjBound_nonneg hab n; positivity)
      linarith
    dsimp only [uTxMap]; rw [deriv_intervalSineGalerkinFun]
    calc |∑ k : Fin n, vMap w t k * deriv (intervalSineMode a b k.1) x|
        ≤ ∑ k : Fin n, |vMap w t k * deriv (intervalSineMode a b k.1) x| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ k : Fin n,
            (|c_init k| * modeFreq a b k.1 + |v_init k| + |μ| * modeProjBound a b n * R) *
              modeDerivMax a b n := by
          refine Finset.sum_le_sum fun k _ ↦ ?_; rw [abs_mul]
          exact mul_le_mul (hv_k k) (abs_deriv_intervalSineMode_le hab k x) (abs_nonneg _)
            (by have := modeFreq_pos hab k.1; have := modeProjBound_nonneg hab n; positivity)
      _ = (∑ k : Fin n, (|c_init k| * modeFreq a b k.1 + |v_init k|) +
            (n : ℝ) * (|μ| * modeProjBound a b n * R)) * modeDerivMax a b n := by
          rw [← Finset.sum_mul, Finset.sum_add_distrib, Finset.sum_const, Finset.card_fin,
            nsmul_eq_mul]
      _ ≤ localVelBound a b μ n R V₀ := by
          rw [mul_comm, localVelBound]
          exact mul_le_mul_of_nonneg_left (by unfold modeFreq; linarith) (modeDerivMax_nonneg hab n)
  have huTx_lip : ∀ (w₁ w₂ : C(I, H)), ∀ t ∈ Icc 0 τ, ∀ x : ℝ,
      |uTxMap w₁ t x - uTxMap w₂ t x| ≤ localVelLip a b μ n * ‖w₁ - w₂‖ := by
    intro w₁ w₂ t ht x
    have hv_diff : ∀ k : Fin n, |vMap w₁ t k - vMap w₂ t k| ≤
        |μ| * modeProjBound a b n * ‖w₁ - w₂‖ := by
      intro k
      have hg_diff : ∀ s ∈ Icc 0 τ,
          |clampInterval hτ.le (galForcing a b μ k (extθ w₁)) s -
            clampInterval hτ.le (galForcing a b μ k (extθ w₂)) s| ≤
            |μ| * modeProjBound a b n * ‖w₁ - w₂‖ := by
        intro s hs
        rw [clampInterval_eq_of_mem hτ.le _ hs, clampInterval_eq_of_mem hτ.le _ hs,
          galForcing, galForcing, ← mul_sub,
          intervalIntegral_mul_deriv_sineMode_eq hab k (extθ w₁ s),
          intervalIntegral_mul_deriv_sineMode_eq hab k (extθ w₂ s),
          ← inner_sub_left, ← intervalIntegral_mul_deriv_sineMode_eq hab k (extθ w₁ s - extθ w₂ s),
          abs_mul, abs_neg]
        have hnorm_s : ‖extθ w₁ s - extθ w₂ s‖ ≤ ‖w₁ - w₂‖ := by
          rw [hext_eq w₁ ⟨s, hs⟩, hext_eq w₂ ⟨s, hs⟩]; exact (w₁ - w₂).norm_coe_le_norm ⟨s, hs⟩
        exact (mul_le_mul_of_nonneg_left (abs_intervalIntegral_mul_deriv_sineMode_le hab k _)
          (abs_nonneg _)).trans
          ((mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hnorm_s (modeProjBound_nonneg hab n))
            (abs_nonneg _)).trans_eq (by ring))
      have hb := abs_galerkinModeVel_sub_le (modeFreq a b k.1) (c_init k) (v_init k)
        (by have := modeProjBound_nonneg hab n; positivity)
        (continuous_clampInterval hτ.le (continuousOn_galForcing hab k (hext_cont w₁)))
        (continuous_clampInterval hτ.le (continuousOn_galForcing hab k (hext_cont w₂)))
        hg_diff ht
      have hτL : τ * (|μ| * modeProjBound a b n * ‖w₁ - w₂‖) ≤
          1 * (|μ| * modeProjBound a b n * ‖w₁ - w₂‖) :=
        mul_le_mul_of_nonneg_right hτ1 (by have := modeProjBound_nonneg hab n; positivity)
      linarith
    dsimp only [uTxMap]; simp_rw [deriv_intervalSineGalerkinFun]; rw [← Finset.sum_sub_distrib]
    calc |∑ k : Fin n, (vMap w₁ t k * deriv (intervalSineMode a b k.1) x -
          vMap w₂ t k * deriv (intervalSineMode a b k.1) x)|
        ≤ ∑ k : Fin n, |vMap w₁ t k * deriv (intervalSineMode a b k.1) x -
            vMap w₂ t k * deriv (intervalSineMode a b k.1) x| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ k : Fin n, (|μ| * modeProjBound a b n * ‖w₁ - w₂‖) * modeDerivMax a b n := by
          refine Finset.sum_le_sum fun k _ ↦ ?_; rw [← sub_mul, abs_mul]
          exact mul_le_mul (hv_diff k) (abs_deriv_intervalSineMode_le hab k x) (abs_nonneg _)
            (by have := modeProjBound_nonneg hab n; positivity)
      _ = localVelLip a b μ n * ‖w₁ - w₂‖ := by
          rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, localVelLip]; ring
  let mulModeMem (k : Fin n) (φ : H) :
      MemLp (fun x ↦ μ * deriv (intervalSineMode a b k.1) x * (φ : ℝ → ℝ) x) 2
        (volume.restrict (Ioo a b)) :=
    memLp_heatCoupling (continuous_deriv_intervalSineMode a b k.1)
      (fun x _ ↦ abs_deriv_intervalSineMode_le hab k x) φ
  let mulModeOp (k : Fin n) : H →L[ℝ] H :=
    LinearMap.mkContinuous
      { toFun := fun φ ↦ (mulModeMem k φ).toLp _
        map_add' := fun φ₁ φ₂ ↦ by
          apply Lp.ext
          filter_upwards [(mulModeMem k (φ₁ + φ₂)).coeFn_toLp,
            Lp.coeFn_add ((mulModeMem k φ₁).toLp _) ((mulModeMem k φ₂).toLp _),
            (mulModeMem k φ₁).coeFn_toLp, (mulModeMem k φ₂).coeFn_toLp,
            Lp.coeFn_add φ₁ φ₂] with x h1 h2 h3 h4 h5
          rw [h1, h2, Pi.add_apply, h3, h4, h5, Pi.add_apply]; ring
        map_smul' := fun r φ ↦ by
          apply Lp.ext
          filter_upwards [(mulModeMem k (r • φ)).coeFn_toLp,
            Lp.coeFn_smul r ((mulModeMem k φ).toLp _),
            (mulModeMem k φ).coeFn_toLp, Lp.coeFn_smul r φ] with x h1 h2 h3 h4
          rw [h1, RingHom.id_apply, h2, Pi.smul_apply, h3, h4, Pi.smul_apply, smul_eq_mul,
            smul_eq_mul]; ring }
      (|μ| * modeDerivMax a b n)
      (fun φ ↦ by
        have hM_nn : 0 ≤ |μ| * modeDerivMax a b n :=
          mul_nonneg (abs_nonneg μ) (modeDerivMax_nonneg hab n)
        have h1 : ‖(mulModeMem k φ).toLp _‖ ≤ ‖(|μ| * modeDerivMax a b n) • φ‖ := by
          refine Lp.norm_le_norm_of_ae_le ?_
          filter_upwards [(mulModeMem k φ).coeFn_toLp,
            Lp.coeFn_smul (|μ| * modeDerivMax a b n) φ] with x hx1 hx2
          rw [hx1, hx2, Pi.smul_apply, smul_eq_mul, Real.norm_eq_abs, Real.norm_eq_abs,
            abs_mul, abs_mul, abs_mul, abs_of_nonneg hM_nn, mul_assoc, mul_assoc]
          exact mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right (abs_deriv_intervalSineMode_le hab k x) (abs_nonneg _))
            (abs_nonneg _)
        rwa [norm_smul, Real.norm_eq_abs, abs_of_nonneg hM_nn] at h1)
  let rhsLp (w : C(I, H)) (t : ℝ) : H := ∑ k : Fin n, vMap w t k • mulModeOp k (extθ w t)
  have hrhs_ae : ∀ (w : C(I, H)) (t : ℝ),
      (rhsLp w t : ℝ → ℝ) =ᵐ[volume.restrict (Ioo a b)]
        fun x ↦ μ * uTxMap w t x * (extθ w t : ℝ → ℝ) x := by
    intro w t
    filter_upwards [Lp.coeFn_fun_finsetSum Finset.univ
        (fun k : Fin n ↦ vMap w t k • mulModeOp k (extθ w t)),
      (Filter.eventually_all_finset (Finset.univ : Finset (Fin n))).2 fun k _ ↦
        (Lp.coeFn_smul (vMap w t k) (mulModeOp k (extθ w t))).trans
          ((mulModeMem k (extθ w t)).coeFn_toLp.const_smul (vMap w t k))] with x hsum hk
    rw [hsum]; dsimp only [uTxMap]
    rw [deriv_intervalSineGalerkinFun, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [hk k (Finset.mem_univ k), Pi.smul_apply, smul_eq_mul]; ring
  have hrhs_mem : ∀ w : C(I, H), MemLp (rhsLp w) 2 (volume.restrict (Ioo 0 τ)) := by
    intro w
    have hv_cont : ∀ k : Fin n, Continuous (fun t ↦ vMap w t k) := fun k ↦ by
      rw [← funext fun t ↦ (hcMap_prop w).2.2.2 t k]
      have hk2 : ContDiff ℝ ((1 : ℕ∞ω) + 1) (fun s ↦ cMap w s k) := by
        convert (contDiff_pi.1 (hcMap_prop w).1) k using 1
        norm_num
      exact hk2.deriv'.continuous
    have hcont : ContinuousOn (rhsLp w) (Icc 0 τ) :=
      continuousOn_finsetSum Finset.univ fun k _ ↦
        (hv_cont k).continuousOn.smul ((mulModeOp k).continuous.comp_continuousOn (hext_cont w))
    exact hcont.memLp_restrict_of_subset_isCompact isCompact_Icc measurableSet_Ioo
      Ioo_subset_Icc_self 2
  have hvB_nn : 0 ≤ localVelBound a b μ n R V₀ := by
    have := modeDerivMax_nonneg hab n; have := modeProjBound_nonneg hab n
    unfold localVelBound; positivity
  have hvL_nn : 0 ≤ localVelLip a b μ n := by
    have := modeDerivMax_nonneg hab n; have := modeProjBound_nonneg hab n
    unfold localVelLip; positivity
  have hrhs_norm_bd : ∀ w : C(I, H), ‖w‖ ≤ R → ∀ t ∈ Icc 0 τ,
      ‖rhsLp w t‖ ≤ |μ| * localVelBound a b μ n R V₀ * R := by
    intro w hw t ht
    have hwt : ‖extθ w t‖ ≤ R := by
      rw [hext_eq w ⟨t, ht⟩]; exact (w.norm_coe_le_norm ⟨t, ht⟩).trans hw
    have h1 : ‖rhsLp w t‖ ≤ ‖(|μ| * localVelBound a b μ n R V₀) • extθ w t‖ := by
      refine Lp.norm_le_norm_of_ae_le ?_
      filter_upwards [hrhs_ae w t,
        Lp.coeFn_smul (|μ| * localVelBound a b μ n R V₀) (extθ w t)] with x hx1 hx2
      rw [hx1, hx2, Pi.smul_apply, smul_eq_mul, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_mul, abs_mul, abs_mul, abs_of_nonneg (mul_nonneg (abs_nonneg μ) hvB_nn),
        mul_assoc, mul_assoc]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right (huTx_bd w hw t ht x) (abs_nonneg _)) (abs_nonneg _)
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (abs_nonneg μ) hvB_nn)] at h1
    exact h1.trans (mul_le_mul_of_nonneg_left hwt (mul_nonneg (abs_nonneg μ) hvB_nn))
  have hrhs_lip : ∀ (w₁ w₂ : C(I, H)), ‖w₁‖ ≤ R → ‖w₂‖ ≤ R → ∀ t ∈ Icc 0 τ,
      ‖rhsLp w₁ t - rhsLp w₂ t‖ ≤
        |μ| * (localVelLip a b μ n * R + localVelBound a b μ n R V₀) * ‖w₁ - w₂‖ := by
    intro w₁ w₂ hw₁ hw₂ t ht
    have hw₁t : ‖extθ w₁ t‖ ≤ R := by
      rw [hext_eq w₁ ⟨t, ht⟩]; exact (w₁.norm_coe_le_norm ⟨t, ht⟩).trans hw₁
    have hw_diff : ‖extθ w₁ t - extθ w₂ t‖ ≤ ‖w₁ - w₂‖ := by
      rw [hext_eq w₁ ⟨t, ht⟩, hext_eq w₂ ⟨t, ht⟩]; exact (w₁ - w₂).norm_coe_le_norm ⟨t, ht⟩
    let L₁ : ℝ := |μ| * (localVelLip a b μ n * ‖w₁ - w₂‖)
    let L₂ : ℝ := |μ| * localVelBound a b μ n R V₀
    have hL1 : 0 ≤ L₁ := by dsimp only [L₁]; positivity
    have hL2 : 0 ≤ L₂ := by dsimp only [L₂]; positivity
    have hnorm_sum : ‖rhsLp w₁ t - rhsLp w₂ t‖ ≤
        L₁ * ‖extθ w₁ t‖ + L₂ * ‖extθ w₁ t - extθ w₂ t‖ := by
      refine norm_le_linear_comb_of_ae_abs_le hL1 hL2 _ _ _ ?_
      filter_upwards [Lp.coeFn_sub (rhsLp w₁ t) (rhsLp w₂ t), hrhs_ae w₁ t, hrhs_ae w₂ t,
        Lp.coeFn_sub (extθ w₁ t) (extθ w₂ t)] with x hsub h1 h2 hws
      rw [hsub, Pi.sub_apply, h1, h2,
        show μ * uTxMap w₁ t x * (extθ w₁ t : ℝ → ℝ) x -
            μ * uTxMap w₂ t x * (extθ w₂ t : ℝ → ℝ) x =
          μ * (uTxMap w₁ t x - uTxMap w₂ t x) * (extθ w₁ t : ℝ → ℝ) x +
            μ * uTxMap w₂ t x * ((extθ w₁ t : ℝ → ℝ) x - (extθ w₂ t : ℝ → ℝ) x) by ring]
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_mul, abs_mul, abs_mul, hws, Pi.sub_apply]
      refine add_le_add ?_ ?_
      · dsimp only [L₁]; rw [mul_assoc, mul_assoc]
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right (huTx_lip w₁ w₂ t ht x) (abs_nonneg _)) (abs_nonneg _)
      · dsimp only [L₂]; rw [mul_assoc, mul_assoc]
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right (huTx_bd w₂ hw₂ t ht x) (abs_nonneg _)) (abs_nonneg _)
    calc ‖rhsLp w₁ t - rhsLp w₂ t‖
        ≤ L₁ * ‖extθ w₁ t‖ + L₂ * ‖extθ w₁ t - extθ w₂ t‖ := hnorm_sum
      _ ≤ L₁ * R + L₂ * ‖w₁ - w₂‖ :=
          add_le_add (mul_le_mul_of_nonneg_left hw₁t hL1) (mul_le_mul_of_nonneg_left hw_diff hL2)
      _ = |μ| * (localVelLip a b μ n * R + localVelBound a b μ n R V₀) * ‖w₁ - w₂‖ := by
          dsimp only [L₁, L₂]; ring
  let solCurve (w : C(I, H)) : C(I, H) :=
    ⟨fun s ↦ W1p.value (intervalNeumannHeatSol hab hτ one_pos θ_init (hrhs_mem w) s.1),
      continuousOn_iff_continuous_domRestrict.mp (continuousOn_w1p_value
        (intervalNeumannHeatSol_spec hab hτ one_pos θ_init (hrhs_mem w)).1)⟩
  let B : Set (C(I, H)) := Metric.closedBall 0 R
  have hB_closed : IsClosed B := Metric.isClosed_closedBall
  have : CompleteSpace B := hB_closed.completeSpace_coe
  have h0_mem : (0 : C(I, H)) ∈ B := by simp [B, Metric.mem_closedBall, dist_self, hR]
  have hv0 : W1p.value (0 : W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2) = 0 := by
    rw [← W1p.valueL_apply, map_zero]
  have hB_maps : ∀ w ∈ B, solCurve w ∈ B := by
    intro w hw; rw [Metric.mem_closedBall, dist_zero_right] at hw ⊢
    rw [ContinuousMap.norm_le _ hR]; intro s
    have hsub := intervalNeumannHeat_l2_sub_bound (a := a) (b := b) (T := τ) (κ := 1) one_pos
      ((hrhs_mem w).integrable one_le_two) (MemLp.zero.integrable one_le_two)
      (intervalNeumannHeatSol_spec hab hτ one_pos θ_init (hrhs_mem w))
      (intervalNeumannHeatSol_spec hab hτ one_pos θ_init MemLp.zero) s.2
    simp only [sub_self, hv0, norm_zero, zero_add, div_one, Pi.zero_apply] at hsub
    rw [← W1p.valueL_apply, map_sub, W1p.valueL_apply, W1p.valueL_apply] at hsub
    have h0_en := intervalNeumannHeatSol_l2_energy hab hτ one_pos θ_init MemLp.zero s.2
    simp only [Pi.zero_apply, inner_zero_left, intervalIntegral.integral_zero, add_zero] at h0_en
    have hgrad_nn : 0 ≤ ∫ r in (0 : ℝ)..s.1,
        ‖W1p.gradient (intervalNeumannHeatSol hab hτ one_pos θ_init MemLp.zero r)‖ ^ 2 :=
      intervalIntegral.integral_nonneg s.2.1 fun _ _ ↦ sq_nonneg _
    have h0_norm : ‖W1p.value (intervalNeumannHeatSol hab hτ one_pos θ_init MemLp.zero s.1)‖ ≤
        ‖W1p.value θ_init‖ := le_of_sq_le_sq (by linarith) (norm_nonneg _)
    have hint_le : ∫ r in (0 : ℝ)..s.1, ‖rhsLp w r - 0‖ ≤
        τ * (|μ| * localVelBound a b μ n R V₀ * R) := by
      have hi1 := intervalIntegrable_of_memLp_Ioo ((hrhs_mem w).sub MemLp.zero).norm s.2.1 s.2.2
      have hmono := intervalIntegral.integral_mono_on s.2.1 hi1 intervalIntegrable_const
        fun r hr ↦ by rw [sub_zero]; exact hrhs_norm_bd w hw r ⟨hr.1, hr.2.trans s.2.2⟩
      rw [intervalIntegral.integral_const, smul_eq_mul] at hmono
      have hs_le : (s.1 - 0) * (|μ| * localVelBound a b μ n R V₀ * R) ≤
          τ * (|μ| * localVelBound a b μ n R V₀ * R) :=
        mul_le_mul_of_nonneg_right (by linarith [s.2.2]) (by positivity)
      exact hmono.trans hs_le
    have hval_sub := norm_sub_norm_le
      (W1p.value (intervalNeumannHeatSol hab hτ one_pos θ_init (hrhs_mem w) s.1))
      (W1p.value (intervalNeumannHeatSol hab hτ one_pos θ_init MemLp.zero s.1))
    have hstep_le : 2 * (τ * (|μ| * localVelBound a b μ n R V₀ * R)) ≤ 1 := by
      have hden : 0 < 4 * (|μ| * localVelBound a b μ n R V₀ * R +
          |μ| * (localVelLip a b μ n * R + localVelBound a b μ n R V₀) + 1) := by positivity
      have hmul := (le_div_iff₀ hden).mp (hτ_le.trans (min_le_right _ _))
      have hp1 : 0 ≤ τ * (|μ| * localVelBound a b μ n R V₀ * R) :=
        mul_nonneg hτ.le (mul_nonneg (mul_nonneg (abs_nonneg μ) hvB_nn) hR)
      have hp2 : 0 ≤ τ * (|μ| * (localVelLip a b μ n * R + localVelBound a b μ n R V₀)) :=
        mul_nonneg hτ.le (mul_nonneg (abs_nonneg μ) (add_nonneg (mul_nonneg hvL_nn hR) hvB_nn))
      nlinarith
    change ‖W1p.value (intervalNeumannHeatSol hab hτ one_pos θ_init (hrhs_mem w) s.1)‖ ≤ R
    linarith
  let Φ : B → B := fun w ↦ ⟨solCurve w.1, hB_maps w.1 w.2⟩
  have hΦ_contr : ContractingWith (1 / 2 : ℝ≥0) Φ := by
    refine ⟨by norm_num, LipschitzWith.of_dist_le_mul fun w₁ w₂ ↦ ?_⟩
    have hw₁ : ‖w₁.1‖ ≤ R := by simpa only [B, Metric.mem_closedBall, dist_zero_right] using w₁.2
    have hw₂ : ‖w₂.1‖ ≤ R := by simpa only [B, Metric.mem_closedBall, dist_zero_right] using w₂.2
    change dist (solCurve w₁.1) (solCurve w₂.1) ≤ ((1 / 2 : ℝ≥0) : ℝ) * dist w₁.1 w₂.1
    rw [dist_eq_norm, dist_eq_norm,
      ContinuousMap.norm_le _ (mul_nonneg (by positivity) (norm_nonneg _))]
    intro s
    have hsub := intervalNeumannHeat_l2_sub_bound (a := a) (b := b) (T := τ) (κ := 1) one_pos
      ((hrhs_mem w₁.1).integrable one_le_two) ((hrhs_mem w₂.1).integrable one_le_two)
      (intervalNeumannHeatSol_spec hab hτ one_pos θ_init (hrhs_mem w₁.1))
      (intervalNeumannHeatSol_spec hab hτ one_pos θ_init (hrhs_mem w₂.1)) s.2
    simp only [sub_self, hv0, norm_zero, zero_add, div_one] at hsub
    rw [← W1p.valueL_apply, map_sub, W1p.valueL_apply, W1p.valueL_apply] at hsub
    let K_lip : ℝ := |μ| * (localVelLip a b μ n * R + localVelBound a b μ n R V₀)
    have hK_nn : 0 ≤ K_lip := by dsimp only [K_lip]; positivity
    have hint_le : ∫ r in (0 : ℝ)..s.1, ‖rhsLp w₁.1 r - rhsLp w₂.1 r‖ ≤
        τ * (K_lip * ‖w₁.1 - w₂.1‖) := by
      have hi1 := intervalIntegrable_of_memLp_Ioo ((hrhs_mem w₁.1).sub (hrhs_mem w₂.1)).norm
        s.2.1 s.2.2
      have hmono := intervalIntegral.integral_mono_on s.2.1 hi1 intervalIntegrable_const
        fun r hr ↦ hrhs_lip w₁.1 w₂.1 hw₁ hw₂ r ⟨hr.1, hr.2.trans s.2.2⟩
      rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hmono
      exact hmono.trans (mul_le_mul_of_nonneg_right s.2.2 (mul_nonneg hK_nn (norm_nonneg _)))
    have hstep_le : 2 * (τ * K_lip) ≤ (1 / 2 : ℝ) := by
      have hden : 0 < 4 * (|μ| * localVelBound a b μ n R V₀ * R + K_lip + 1) := by positivity
      have hmul := (le_div_iff₀ hden).mp (hτ_le.trans (min_le_right _ _))
      have hp1 : 0 ≤ τ * (|μ| * localVelBound a b μ n R V₀ * R) :=
        mul_nonneg hτ.le (mul_nonneg (mul_nonneg (abs_nonneg μ) hvB_nn) hR)
      have hp2 : 0 ≤ τ * K_lip := mul_nonneg hτ.le hK_nn
      nlinarith
    calc ‖(solCurve w₁.1 - solCurve w₂.1) s‖
        ≤ 2 * ∫ r in (0 : ℝ)..s.1, ‖rhsLp w₁.1 r - rhsLp w₂.1 r‖ := hsub
      _ ≤ 2 * (τ * (K_lip * ‖w₁.1 - w₂.1‖)) := by linarith
      _ = (2 * (τ * K_lip)) * ‖w₁.1 - w₂.1‖ := by ring
      _ ≤ ((1 / 2 : ℝ≥0) : ℝ) * ‖w₁.1 - w₂.1‖ :=
          mul_le_mul_of_nonneg_right hstep_le (norm_nonneg _)
  obtain ⟨w_fp, hw_fp, -⟩ := hΦ_contr.exists_fixedPoint ⟨0, h0_mem⟩ (edist_ne_top _ _)
  let θ_sol := intervalNeumannHeatSol hab hτ one_pos θ_init (hrhs_mem w_fp.1)
  let θ_der := intervalNeumannHeatDeriv hab hτ one_pos θ_init (hrhs_mem w_fp.1)
  have hval_fp : ∀ t ∈ Icc 0 τ, W1p.value (θ_sol t) = extθ w_fp.1 t := fun t ht ↦
    (congrArg (fun z : B ↦ z.1 ⟨t, ht⟩) hw_fp).trans (hext_eq w_fp.1 ⟨t, ht⟩).symm
  have hw_fp_norm : ‖w_fp.1‖ ≤ R := by
    simpa only [B, Metric.mem_closedBall, dist_zero_right] using w_fp.2
  refine ⟨cMap w_fp.1, θ_sol, θ_der, rhsLp w_fp.1,
    (hcMap_prop w_fp.1).1, (hcMap_prop w_fp.1).2.1, ?_,
    intervalNeumannHeatSol_spec hab hτ one_pos θ_init (hrhs_mem w_fp.1),
    hrhs_mem w_fp.1, ?_, ?_, ?_⟩
  · intro t ht k; rw [(hcMap_prop w_fp.1).2.2.1 t ht k, galForcing, hval_fp t ht]
  · intro t ht
    rw [hval_fp t ht, hext_eq w_fp.1 ⟨t, ht⟩]
    exact (w_fp.1.norm_coe_le_norm ⟨t, ht⟩).trans hw_fp_norm
  · intro t ht
    filter_upwards [hrhs_ae w_fp.1 t] with x hx
    rw [hx, hval_fp t ht]; congr 2; dsimp only [uTxMap]; congr 2; ext k
    exact ((hcMap_prop w_fp.1).2.2.2 t k).symm
  · intro t ht x; rw [abs_mul]
    have hrew : deriv (intervalSineGalerkinFun a b (fun k ↦ deriv (fun s ↦ cMap w_fp.1 s k) t)) x =
        uTxMap w_fp.1 t x := by
      dsimp only [uTxMap]; congr 2; ext k; exact (hcMap_prop w_fp.1).2.2.2 t k
    rw [hrew]; exact mul_le_mul_of_nonneg_left (huTx_bd w_fp.1 hw_fp_norm t ht x) (abs_nonneg _)

end LocalExistence

end Papers.arxiv_2303_12522
end
