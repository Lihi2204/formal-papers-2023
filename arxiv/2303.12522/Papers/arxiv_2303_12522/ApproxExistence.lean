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

public import PaperLib.Analysis.PDE.NeumannEvolution.Compactness
public import Papers.arxiv_2303_12522.Defs
public import Papers.arxiv_2303_12522.ApproxLocalExistence

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.MetricSpace.Contracting
import TauCeti.MeasureTheory.Function.L2Space
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Existence and Strict Positivity of Half-Galerkin Approximate Solutions (`arXiv:2303.12522`)

This module formalizes Section 4.1, Proposition 4.2 (`\label{aproxex}`) of Bies and Cieślak,
*Global-in-time regular unique solutions with positive temperature to the 1d thermoelasticity*
(`arXiv:2303.12522`): for every Galerkin truncation order $n \in \mathbb{N}$ and regular
initial data $(u_0, v_0, \theta_0)$ with $\theta_0 \ge \tilde{\theta} > 0$, there exists a
global-in-time half-Galerkin approximate solution $(u_n, \theta_n)$ on $[0, T]$ with
$\theta_n \in L^2(0, T; H^2(a, b))$ and a uniform strict lower temperature bound
$\theta_n(t, x) \ge \hat{\theta}_n > 0$ a.e.

## Main declarations

* `Papers.«arxiv-2303.12522».exists_approx_solution_1d`: Proposition 4.2 (`\label{aproxex}`).

## Source correspondence

* `main.tex`:
  * Proposition `\label{aproxex}`: `exists_approx_solution_1d`.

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


/-! ### Section 3: Stampacchia Lower Positivity Bound & Total Energy Conservation -/

section EnergyAndPositivity

private lemma w1p_value_smul_eq {a b : ℝ} (c : ℝ) (u : H1Ioo a b) :
    W1p.value (c • u) = c • W1p.value u := by
  rw [← W1p.valueL_apply, map_smul, W1p.valueL_apply]

private lemma w1p_gradient_smul_eq {a b : ℝ} (c : ℝ) (u : H1Ioo a b) :
    W1p.gradient (c • u) = c • W1p.gradient u := by
  rw [← W1p.gradientL_apply, map_smul, W1p.gradientL_apply]

private lemma isIntervalNeumannHeatSol_exp_mul {a b τ : ℝ} (hab : a < b) (hτ : 0 < τ) (α : ℝ)
    {θ_init : H1Ioo a b} {f : ℝ → L2Ioo a b} {θ_sol : ℝ → H1Ioo a b} {θ_der : ℝ → L2Ioo a b}
    (hsol : IsIntervalNeumannHeatSol a b τ 1 θ_init f θ_sol θ_der) :
    IsIntervalNeumannHeatSol a b τ 1 θ_init
      (fun t ↦ Real.exp (α * t) • (f t + α • W1p.value (θ_sol t)))
      (fun t ↦ Real.exp (α * t) • θ_sol t)
      (fun t ↦ Real.exp (α * t) • (θ_der t + α • W1p.value (θ_sol t))) := by
  have := isFiniteMeasure_Ioo_approx a b
  have := isFiniteMeasure_Ioo_approx 0 τ
  have hexp_cont : Continuous (fun t : ℝ ↦ Real.exp (α * t)) := by fun_prop
  have hval_mem : MemLp (fun t ↦ W1p.value (θ_sol t)) 2 (volume.restrict (Ioo 0 τ)) :=
    (continuousOn_w1p_value hsol.1).memLp_restrict_of_subset_isCompact isCompact_Icc
      measurableSet_Ioo Ioo_subset_Icc_self 2
  have hsum_mem : MemLp (fun t ↦ θ_der t + α • W1p.value (θ_sol t)) 2
      (volume.restrict (Ioo 0 τ)) := hsol.2.2.1.add (hval_mem.const_smul α)
  obtain ⟨M_e, hM_e⟩ := isCompact_Icc.exists_bound_of_continuousOn hexp_cont.continuousOn
  have hder_mem : MemLp (fun t ↦ Real.exp (α * t) • (θ_der t + α • W1p.value (θ_sol t))) 2
      (volume.restrict (Ioo 0 τ)) := by
    refine (hsum_mem.norm.const_mul M_e).mono'
      (hexp_cont.aestronglyMeasurable.smul hsum_mem.aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    have hexp_le : |Real.exp (α * t)| ≤ M_e :=
      (Real.norm_eq_abs (Real.exp (α * t))).symm.trans_le (hM_e t (Ioo_subset_Icc_self ht))
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right hexp_le
      (norm_nonneg (θ_der t + α • W1p.value (θ_sol t)))
  refine ⟨hexp_cont.continuousOn.smul hsol.1, by simp [hsol.2.1], hder_mem, fun t ht ↦ ?_, ?_⟩
  · let B := intervalCosineHilbertBasis hab
    apply B.repr.injective; refine lp.ext (funext fun k ↦ ?_)
    have hint_k : IntervalIntegrable (fun r ↦ ⟪θ_der r, B k⟫_ℝ) volume 0 τ :=
      (intervalIntegrable_iff_integrableOn_Ioo_of_le hτ.le).mpr
        (((innerSL ℝ (B k)).comp_memLp' hsol.2.2.1).integrable one_le_two |>.congr
          (.of_forall fun r ↦ real_inner_comm (θ_der r) (B k)))
    let q : ℝ → ℝ := fun s ↦ ⟪W1p.value θ_init, B k⟫_ℝ + ∫ r in (0 : ℝ)..s, ⟪θ_der r, B k⟫_ℝ
    have hq_eq : ∀ s ∈ Icc 0 τ, q s = ⟪W1p.value (θ_sol s), B k⟫_ℝ := fun s hs ↦ by
      have hi_s := intervalIntegrable_of_memLp_Ioo hsol.2.2.1 hs.1 hs.2
      have hcomm := (innerSL ℝ (B k)).intervalIntegral_comp_comm hi_s
      simp_rw [innerSL_apply_apply] at hcomm
      have h1 : ⟪B k, W1p.value θ_init⟫_ℝ + ⟪B k, ∫ r in (0 : ℝ)..s, θ_der r⟫_ℝ =
          ⟪B k, W1p.value (θ_sol s)⟫_ℝ := by rw [← inner_add_right, ← hsol.2.2.2.1 s hs]
      rw [← hcomm] at h1
      simpa only [q, real_inner_comm (B k)] using h1
    have hac_T : AbsolutelyContinuousOnInterval (fun s ↦ Real.exp (α * s) * q s) 0 τ :=
      ((by fun_prop : ContDiff ℝ 1 fun s ↦ Real.exp (α * s)).contDiffOn
        |>.absolutelyContinuousOnInterval).fun_mul
        ((contDiff_const (c := ⟪W1p.value θ_init, B k⟫_ℝ)).contDiffOn
          |>.absolutelyContinuousOnInterval.add
          (hint_k.absolutelyContinuousOnInterval_intervalIntegral (c := 0) left_mem_uIcc))
    have hftc := (hac_T.mono (by
      rw [uIcc_of_le ht.1, uIcc_of_le hτ.le]
      exact Icc_subset_Icc_right ht.2)).integral_deriv_eq_sub
    have hd_eq : ∫ s in (0 : ℝ)..t, deriv (fun r ↦ Real.exp (α * r) * q r) s =
        ∫ s in (0 : ℝ)..t, ⟪Real.exp (α * s) • (θ_der s + α • W1p.value (θ_sol s)), B k⟫_ℝ := by
      refine intervalIntegral.integral_congr_ae ?_
      rw [uIoc_of_le ht.1]
      filter_upwards [hint_k.ae_hasDerivAt_integral] with s hs_int hs_mem
      have hsτ : s ∈ Icc 0 τ := ⟨hs_mem.1.le, hs_mem.2.trans ht.2⟩
      have hs_der := hs_int (uIcc_of_le hτ.le ▸ hsτ) 0 left_mem_uIcc
      have hd_e : HasDerivAt (fun r : ℝ ↦ Real.exp (α * r)) (Real.exp (α * s) * α) s :=
        (((hasDerivAt_id' s).const_mul α).congr_deriv (mul_one α)).exp
      have hd_q : HasDerivAt q ⟪θ_der s, B k⟫_ℝ s :=
        ((hasDerivAt_const s _).add hs_der).congr_deriv (zero_add _)
      have hprod : ((fun r ↦ Real.exp (α * r)) * q) = fun r ↦ Real.exp (α * r) * q r := rfl
      rw [← hprod, (hd_e.mul hd_q).deriv, hq_eq s hsτ, real_inner_smul_left, inner_add_left,
        real_inner_smul_left]; ring
    have hi_der := intervalIntegrable_of_memLp_Ioo hder_mem ht.1 ht.2
    have hcomm2 := (innerSL ℝ (B k)).intervalIntegral_comp_comm hi_der
    simp_rw [innerSL_apply_apply] at hcomm2
    rw [map_add, lp.coeFn_add, Pi.add_apply, B.repr_apply_apply, B.repr_apply_apply,
      B.repr_apply_apply, real_inner_comm (W1p.value (Real.exp (α * t) • θ_sol t)) (B k),
      w1p_value_smul_eq, real_inner_smul_left, real_inner_comm (W1p.value θ_init) (B k),
      ← hcomm2]
    have hq0 : q 0 = ⟪W1p.value θ_init, B k⟫_ℝ := by simp [q]
    have hsymm : ∫ s in (0 : ℝ)..t,
        ⟪Real.exp (α * s) • (θ_der s + α • W1p.value (θ_sol s)), B k⟫_ℝ =
        ∫ s in (0 : ℝ)..t,
          ⟪B k, Real.exp (α * s) • (θ_der s + α • W1p.value (θ_sol s))⟫_ℝ :=
      intervalIntegral.integral_congr fun s _ ↦
        (real_inner_comm (Real.exp (α * s) • (θ_der s + α • W1p.value (θ_sol s))) (B k)).symm
    rw [← hq_eq t ht, ← hsymm, ← hd_eq, hftc, hq0, mul_zero, Real.exp_zero]; ring
  · filter_upwards [hsol.2.2.2.2] with t ht v
    have htv := ht v
    rw [one_mul, real_inner_smul_left, inner_add_left, real_inner_smul_left,
      w1p_gradient_smul_eq, real_inner_smul_left, real_inner_smul_left, inner_add_left,
      real_inner_smul_left]
    linear_combination Real.exp (α * t) * htv

private lemma ae_pos_and_lower_bound_local {a b μ τ M_u θ_min : ℝ} (hab : a < b) (hτ : 0 < τ)
    (hMu : 0 ≤ M_u) (hθ_min : 0 < θ_min)
    {θ_init : H1Ioo a b} {f : ℝ → L2Ioo a b} {θ_sol : ℝ → H1Ioo a b} {θ_der : ℝ → L2Ioo a b}
    {u_tx : ℝ → ℝ → ℝ}
    (hsol : IsIntervalNeumannHeatSol a b τ 1 θ_init f θ_sol θ_der)
    (hf_ae : ∀ t ∈ Icc 0 τ, (f t : ℝ → ℝ) =ᵐ[volume.restrict (Ioo a b)]
      fun x ↦ μ * u_tx t x * (W1p.value (θ_sol t) : ℝ → ℝ) x)
    (hu_bd : ∀ t ∈ Icc 0 τ, ∀ x : ℝ, |μ * u_tx t x| ≤ M_u)
    (hθ_init_pos : (fun _ ↦ θ_min) ≤ᵐ[volume.restrict (Ioo a b)] (W1p.value θ_init : ℝ → ℝ)) :
    (∀ t ∈ Icc 0 τ, (fun _ ↦ (0 : ℝ)) ≤ᵐ[volume.restrict (Ioo a b)]
      (W1p.value (θ_sol t) : ℝ → ℝ)) ∧
    (∀ t ∈ Icc 0 τ, (fun _ ↦ θ_min * Real.exp (-(M_u + 1) * τ)) ≤ᵐ[volume.restrict (Ioo a b)]
      (W1p.value (θ_sol t) : ℝ → ℝ)) := by
  have := isFiniteMeasure_Ioo_approx a b
  have hnonneg : ∀ t ∈ Icc 0 τ, (fun _ ↦ (0 : ℝ)) ≤ᵐ[volume.restrict (Ioo a b)]
      (W1p.value (θ_sol t) : ℝ → ℝ) := by
    let α₁ : ℝ := -(M_u + 1)
    have hpar₁ := isIntervalNeumannHeatSol_iff_isLinearNeumannParabolicSolution.mp
      (isIntervalNeumannHeatSol_exp_mul hab hτ α₁ hsol)
    have hh₁ : ∀ᵐ s ∂volume.restrict (Ioo 0 τ), ∀ᵐ x ∂volume.restrict (Ioo a b),
        (W1p.value (Real.exp (α₁ * s) • θ_sol s) : ℝ → ℝ) x < 0 →
        0 ≤ ((Real.exp (α₁ * s) • (f s + α₁ • W1p.value (θ_sol s)) : L2Ioo a b) : ℝ → ℝ) x := by
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
      have hsτ : s ∈ Icc 0 τ := Ioo_subset_Icc_self hs
      filter_upwards [hf_ae s hsτ,
        Lp.coeFn_smul (Real.exp (α₁ * s)) (f s + α₁ • W1p.value (θ_sol s)),
        Lp.coeFn_add (f s) (α₁ • W1p.value (θ_sol s)),
        Lp.coeFn_smul α₁ (W1p.value (θ_sol s)),
        Lp.coeFn_smul (Real.exp (α₁ * s)) (W1p.value (θ_sol s))] with x hfx h1 h2 h3 h4 hneg
      rw [w1p_value_smul_eq, h4, Pi.smul_apply, smul_eq_mul] at hneg
      have hθx_neg : (W1p.value (θ_sol s) : ℝ → ℝ) x < 0 :=
        (mul_neg_iff.mp hneg).resolve_right (fun h ↦ not_lt.mpr (Real.exp_pos _).le h.1) |>.2
      rw [h1, Pi.smul_apply, smul_eq_mul, h2, Pi.add_apply, hfx, h3, Pi.smul_apply, smul_eq_mul,
        show μ * u_tx s x * (W1p.value (θ_sol s) : ℝ → ℝ) x +
          α₁ * (W1p.value (θ_sol s) : ℝ → ℝ) x =
          (μ * u_tx s x + α₁) * (W1p.value (θ_sol s) : ℝ → ℝ) x by ring]
      have hcoeff : μ * u_tx s x + α₁ ≤ 0 := by
        dsimp only [α₁]; linarith [(abs_le.mp (hu_bd s hsτ x)).2]
      exact mul_nonneg (Real.exp_pos _).le (mul_nonneg_of_nonpos_of_nonpos hcoeff hθx_neg.le)
    intro t ht
    have hge := (ae_ge_const_of_isLinearNeumannParabolicSolution (Ω := ⟨Ioo a b, isOpen_Ioo⟩)
      hτ.le one_pos 0 hpar₁ (hθ_init_pos.mono fun _ hx ↦ hθ_min.le.trans hx) hh₁ ht).2
    filter_upwards [hge, Lp.coeFn_smul (Real.exp (α₁ * t)) (W1p.value (θ_sol t))] with x hgx hx
    rw [w1p_value_smul_eq, hx, Pi.smul_apply, smul_eq_mul] at hgx
    exact nonneg_of_mul_nonneg_right hgx (Real.exp_pos _)
  refine ⟨hnonneg, ?_⟩
  let α₂ : ℝ := M_u + 1
  have hpar₂ := isIntervalNeumannHeatSol_iff_isLinearNeumannParabolicSolution.mp
    (isIntervalNeumannHeatSol_exp_mul hab hτ α₂ hsol)
  have hh₂ : ∀ᵐ s ∂volume.restrict (Ioo 0 τ), ∀ᵐ x ∂volume.restrict (Ioo a b),
      (W1p.value (Real.exp (α₂ * s) • θ_sol s) : ℝ → ℝ) x < θ_min →
      0 ≤ ((Real.exp (α₂ * s) • (f s + α₂ • W1p.value (θ_sol s)) : L2Ioo a b) : ℝ → ℝ) x := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    have hsτ : s ∈ Icc 0 τ := Ioo_subset_Icc_self hs
    filter_upwards [hf_ae s hsτ, hnonneg s hsτ,
      Lp.coeFn_smul (Real.exp (α₂ * s)) (f s + α₂ • W1p.value (θ_sol s)),
      Lp.coeFn_add (f s) (α₂ • W1p.value (θ_sol s)),
      Lp.coeFn_smul α₂ (W1p.value (θ_sol s))] with x hfx hθ_nn h1 h2 h3 _
    rw [h1, Pi.smul_apply, smul_eq_mul, h2, Pi.add_apply, hfx, h3, Pi.smul_apply, smul_eq_mul,
      show μ * u_tx s x * (W1p.value (θ_sol s) : ℝ → ℝ) x +
        α₂ * (W1p.value (θ_sol s) : ℝ → ℝ) x =
        (μ * u_tx s x + α₂) * (W1p.value (θ_sol s) : ℝ → ℝ) x by ring]
    have hcoeff : 0 ≤ μ * u_tx s x + α₂ := by
      dsimp only [α₂]; linarith [(abs_le.mp (hu_bd s hsτ x)).1]
    exact mul_nonneg (Real.exp_pos _).le (mul_nonneg hcoeff hθ_nn)
  intro t ht
  have hge := (ae_ge_const_of_isLinearNeumannParabolicSolution (Ω := ⟨Ioo a b, isOpen_Ioo⟩)
    hτ.le one_pos θ_min hpar₂ hθ_init_pos hh₂ ht).2
  filter_upwards [hge, hnonneg t ht,
    Lp.coeFn_smul (Real.exp (α₂ * t)) (W1p.value (θ_sol t))] with x hgx hθ_nn hx
  rw [w1p_value_smul_eq, hx, Pi.smul_apply, smul_eq_mul] at hgx
  have hexp_le : Real.exp (α₂ * t) ≤ Real.exp ((M_u + 1) * τ) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht.2 (by positivity))
  have h1 : θ_min ≤ Real.exp ((M_u + 1) * τ) * (W1p.value (θ_sol t) : ℝ → ℝ) x :=
    hgx.trans (mul_le_mul_of_nonneg_right hexp_le hθ_nn)
  have h2 := mul_le_mul_of_nonneg_left h1 (Real.exp_pos (-(M_u + 1) * τ)).le
  rw [← mul_assoc, ← Real.exp_add, show -(M_u + 1) * τ + (M_u + 1) * τ = 0 by ring,
    Real.exp_zero, one_mul, mul_comm] at h2
  exact h2

private def approxTotalEnergy (a b : ℝ) (n : ℕ) (c v : Fin n → ℝ) (θ : L2Ioo a b) : ℝ :=
  (1 / 2 : ℝ) * ∑ k : Fin n, (v k ^ 2 + intervalSineEigenvalue a b k.1 * c k ^ 2) +
    ∫ x in a..b, (θ : ℝ → ℝ) x

private lemma approxTotalEnergy_bounds {a b : ℝ} (hab : a < b) {n : ℕ} (c v : Fin n → ℝ)
    {θ : L2Ioo a b} (hθ_nn : (fun _ ↦ (0 : ℝ)) ≤ᵐ[volume.restrict (Ioo a b)] (θ : ℝ → ℝ)) :
    0 ≤ approxTotalEnergy a b n c v θ ∧
      ∑ k : Fin n, (|c k| * modeFreq a b k.1 + |v k|) ≤
        2 * (n : ℝ) * Real.sqrt (2 * approxTotalEnergy a b n c v θ) := by
  have hint_nn : 0 ≤ ∫ x in a..b, (θ : ℝ → ℝ) x := by
    rw [intervalIntegral.integral_of_le hab.le, integral_Ioc_eq_integral_Ioo]
    exact integral_nonneg_of_ae hθ_nn
  have hsum_nn : 0 ≤ ∑ k : Fin n, (v k ^ 2 + intervalSineEigenvalue a b k.1 * c k ^ 2) :=
    Finset.sum_nonneg fun k _ ↦ by have := intervalSineEigenvalue_nonneg a b k.1; positivity
  have hE_nn : 0 ≤ approxTotalEnergy a b n c v θ := by unfold approxTotalEnergy; linarith
  have hsum_le : ∑ k : Fin n, (v k ^ 2 + intervalSineEigenvalue a b k.1 * c k ^ 2) ≤
      2 * approxTotalEnergy a b n c v θ := by unfold approxTotalEnergy; linarith
  refine ⟨hE_nn, ?_⟩
  have hterm : ∀ k : Fin n, |c k| * modeFreq a b k.1 + |v k| ≤
      2 * Real.sqrt (2 * approxTotalEnergy a b n c v θ) := fun k ↦ by
    have hk_le : v k ^ 2 + intervalSineEigenvalue a b k.1 * c k ^ 2 ≤
        2 * approxTotalEnergy a b n c v θ :=
      (Finset.single_le_sum (fun j _ ↦ by
        have := intervalSineEigenvalue_nonneg a b j.1; positivity)
        (Finset.mem_univ k)).trans hsum_le
    have hv_sq : |v k| ^ 2 ≤ 2 * approxTotalEnergy a b n c v θ := by
      rw [sq_abs]; have := intervalSineEigenvalue_nonneg a b k.1; nlinarith [sq_nonneg (c k)]
    have hc_sq : (|c k| * modeFreq a b k.1) ^ 2 ≤ 2 * approxTotalEnergy a b n c v θ := by
      rw [mul_pow, sq_abs, modeFreq_sq, mul_comm]; nlinarith [sq_nonneg (v k)]
    have hv_le := (Real.sqrt_sq (abs_nonneg (v k))).symm.trans_le (Real.sqrt_le_sqrt hv_sq)
    have hc_le := (Real.sqrt_sq (by have := modeFreq_pos hab k.1; positivity)).symm.trans_le
      (Real.sqrt_le_sqrt hc_sq)
    linarith
  exact (Finset.sum_le_sum fun k _ ↦ hterm k).trans_eq (by
    rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]; ring)

private lemma approxTotalEnergy_conserved {a b μ τ : ℝ} (hab : a < b) {n : ℕ}
    {c : ℝ → Fin n → ℝ} {θ_init : H1Ioo a b} {f : ℝ → L2Ioo a b}
    {θ_sol : ℝ → H1Ioo a b} {θ_der : ℝ → L2Ioo a b}
    (hc : ContDiff ℝ 2 c)
    (hode : ∀ t ∈ Icc 0 τ, ∀ k : Fin n,
      iteratedDeriv 2 (fun s ↦ c s k) t + intervalSineEigenvalue a b k.1 * c t k =
        -μ * ∫ x in a..b, (W1p.value (θ_sol t) : ℝ → ℝ) x * deriv (intervalSineMode a b k.1) x)
    (hsol : IsIntervalNeumannHeatSol a b τ 1 θ_init f θ_sol θ_der)
    (hf_ae : ∀ t ∈ Icc 0 τ, (f t : ℝ → ℝ) =ᵐ[volume.restrict (Ioo a b)]
      fun x ↦ μ * deriv (intervalSineGalerkinFun a b (fun k ↦ deriv (fun s ↦ c s k) t)) x *
        (W1p.value (θ_sol t) : ℝ → ℝ) x)
    {t : ℝ} (ht : t ∈ Icc 0 τ) :
    approxTotalEnergy a b n (c t) (fun k ↦ deriv (fun s ↦ c s k) t) (W1p.value (θ_sol t)) =
      approxTotalEnergy a b n (c 0) (fun k ↦ deriv (fun s ↦ c s k) 0) (W1p.value θ_init) := by
  have := isFiniteMeasure_Ioo_approx a b
  have := isFiniteMeasure_Ioo_approx 0 τ
  have hg_cont : ∀ k : Fin n, ContinuousOn
      (fun s ↦ -μ * ∫ x in a..b, (W1p.value (θ_sol s) : ℝ → ℝ) x *
        deriv (intervalSineMode a b k.1) x) (Icc 0 τ) := fun k ↦ by
    have hdk_mem : MemLp (deriv (intervalSineMode a b k.1)) 2 (volume.restrict (Ioo a b)) :=
      (continuous_deriv_intervalSineMode a b k.1).continuousOn.memLp_restrict_of_subset_isCompact
        isCompact_Icc measurableSet_Ioo Ioo_subset_Icc_self 2
    let dk : L2Ioo a b := hdk_mem.toLp (deriv (intervalSineMode a b k.1))
    have heq : (fun s ↦ -μ * ∫ x in a..b, (W1p.value (θ_sol s) : ℝ → ℝ) x *
        deriv (intervalSineMode a b k.1) x) =
        fun s ↦ -μ * ⟪dk, W1p.value (θ_sol s)⟫_ℝ := funext fun s ↦ by
      rw [real_inner_comm, l2_inner_eq_intervalIntegral hab]
      congr 1
      rw [intervalIntegral.integral_of_le hab.le, intervalIntegral.integral_of_le hab.le,
        integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
      refine integral_congr_ae ?_
      filter_upwards [hdk_mem.coeFn_toLp] with x hx
      dsimp only [dk]; rw [hx]
    rw [heq]
    exact continuousOn_const.mul
      ((innerSL ℝ dk).continuous.comp_continuousOn (continuousOn_w1p_value hsol.1))
  have hgal_en := galerkin_energy_identity (τ := τ) hc hg_cont hode ht
  let oneLp : L2Ioo a b := Lp.const 2 (volume.restrict (Ioo a b)) (1 : ℝ)
  have htherm_int : ∀ φ : L2Ioo a b, ⟪φ, oneLp⟫_ℝ = ∫ x in a..b, (φ : ℝ → ℝ) x := fun φ ↦ by
    rw [l2_inner_eq_intervalIntegral hab, intervalIntegral.integral_of_le hab.le,
      intervalIntegral.integral_of_le hab.le, integral_Ioc_eq_integral_Ioo,
      integral_Ioc_eq_integral_Ioo]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_const 2 (volume.restrict (Ioo a b)) (1 : ℝ)] with x hx
    dsimp only [oneLp]
    rw [hx, Function.const_apply, mul_one]
  have hi_der := intervalIntegrable_of_memLp_Ioo hsol.2.2.1 ht.1 ht.2
  have hcomm := (innerSL ℝ oneLp).intervalIntegral_comp_comm hi_der
  simp_rw [innerSL_apply_apply] at hcomm
  have hcomm' : ⟪∫ s in (0 : ℝ)..t, θ_der s, oneLp⟫_ℝ = ∫ s in (0 : ℝ)..t, ⟪θ_der s, oneLp⟫_ℝ := by
    rw [real_inner_comm, ← hcomm]
    exact intervalIntegral.integral_congr fun s _ ↦ (real_inner_comm oneLp (θ_der s)).symm
  have hftc_1 : (∫ x in a..b, (W1p.value (θ_sol t) : ℝ → ℝ) x) -
      (∫ x in a..b, (W1p.value θ_init : ℝ → ℝ) x) =
      ∫ s in (0 : ℝ)..t, ⟪θ_der s, oneLp⟫_ℝ := by
    rw [← htherm_int (W1p.value (θ_sol t)), ← htherm_int (W1p.value θ_init), hsol.2.2.2.1 t ht,
      inner_add_left, add_sub_cancel_left, hcomm']
  have hpde_1 : ∫ s in (0 : ℝ)..t, ⟪θ_der s, oneLp⟫_ℝ =
      -∫ s in (0 : ℝ)..t, ∑ k : Fin n, deriv (fun r ↦ c r k) s *
        (-μ * ∫ x in a..b, (W1p.value (θ_sol s) : ℝ → ℝ) x *
          deriv (intervalSineMode a b k.1) x) := by
    rw [← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_congr_ae ?_
    rw [uIoc_of_le ht.1]
    have hpde_t : ∀ᵐ s ∂volume.restrict (Ioc 0 t), ∀ v : H1Ioo a b,
        1 * ⟪θ_der s, W1p.value v⟫_ℝ + ⟪W1p.gradient (θ_sol s), W1p.gradient v⟫_ℝ =
          ⟪f s, W1p.value v⟫_ℝ := by
      rw [← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
      exact ae_restrict_of_ae_restrict_of_subset (Ioo_subset_Ioo_right ht.2) hsol.2.2.2.2
    rw [ae_restrict_iff' measurableSet_Ioc] at hpde_t
    filter_upwards [hpde_t] with s hs hs_mem
    have hs' := hs hs_mem
    have hsτ : s ∈ Icc 0 τ := ⟨hs_mem.1.le, hs_mem.2.trans ht.2⟩
    have htest := hs' (W1p.const (p := 2) (1 : ℝ))
    simp only [one_mul, W1p.gradient_const, inner_zero_right, add_zero, W1p.value_const] at htest
    change ⟪θ_der s, oneLp⟫_ℝ = ⟪f s, oneLp⟫_ℝ at htest
    rw [htest, htherm_int (f s), intervalIntegral.integral_of_le hab.le,
      integral_Ioc_eq_integral_Ioo]
    have hrewrite : ∫ x in Ioo a b, (f s : ℝ → ℝ) x =
        ∫ x in Ioo a b, ∑ k : Fin n, deriv (fun r ↦ c r k) s *
          (μ * ((W1p.value (θ_sol s) : ℝ → ℝ) x * deriv (intervalSineMode a b k.1) x)) := by
      refine integral_congr_ae ((hf_ae s hsτ).mono fun x hx ↦ ?_)
      rw [hx]; dsimp only
      rw [deriv_intervalSineGalerkinFun, Finset.mul_sum, Finset.sum_mul]
      exact Finset.sum_congr rfl fun k _ ↦ by ring
    have hmem_hc : ∀ k : Fin n,
        MemLp (fun x ↦ μ * deriv (intervalSineMode a b k.1) x * (W1p.value (θ_sol s) : ℝ → ℝ) x)
          2 (volume.restrict (Ioo a b)) := fun k ↦ by
      refine ((Lp.memLp (W1p.value (θ_sol s))).norm.const_mul (|μ| * modeDerivMax a b n)).mono'
        (((continuous_const.mul
            (continuous_deriv_intervalSineMode a b k.1)).aestronglyMeasurable).mul
          (Lp.aestronglyMeasurable (W1p.value (θ_sol s)))) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with x _
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_mul, mul_assoc, mul_assoc]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right (abs_deriv_intervalSineMode_le hab k x) (abs_nonneg _))
        (abs_nonneg _)
    have hsum_int : ∀ S : Finset (Fin n),
        (∫ x in Ioo a b, ∑ k ∈ S, deriv (fun r ↦ c r k) s *
          (μ * ((W1p.value (θ_sol s) : ℝ → ℝ) x * deriv (intervalSineMode a b k.1) x))) =
        ∑ k ∈ S, ∫ x in Ioo a b, deriv (fun r ↦ c r k) s *
          (μ * ((W1p.value (θ_sol s) : ℝ → ℝ) x * deriv (intervalSineMode a b k.1) x)) := by
      intro S; induction S using Finset.induction_on with
      | empty => simp
      | @insert k S hk ih =>
        have hint_k : Integrable (fun x ↦ deriv (fun r ↦ c r k) s *
            (μ * ((W1p.value (θ_sol s) : ℝ → ℝ) x * deriv (intervalSineMode a b k.1) x)))
            (volume.restrict (Ioo a b)) :=
          (((hmem_hc k).integrable one_le_two).const_mul (deriv (fun r ↦ c r k) s)).congr
            (.of_forall fun x ↦ by ring)
        have hint_S : Integrable (fun x ↦ ∑ j ∈ S, deriv (fun r ↦ c r j) s *
            (μ * ((W1p.value (θ_sol s) : ℝ → ℝ) x * deriv (intervalSineMode a b j.1) x)))
            (volume.restrict (Ioo a b)) := by
          clear ih hk
          induction S using Finset.induction_on with
          | empty => simp
          | @insert j S' hj ihS =>
            have hij : Integrable (fun x ↦ deriv (fun r ↦ c r j) s *
                (μ * ((W1p.value (θ_sol s) : ℝ → ℝ) x * deriv (intervalSineMode a b j.1) x)))
                (volume.restrict (Ioo a b)) :=
              (((hmem_hc j).integrable one_le_two).const_mul (deriv (fun r ↦ c r j) s)).congr
                (.of_forall fun x ↦ by ring)
            simp_rw [Finset.sum_insert hj]
            exact hij.add ihS
        simpa [Finset.sum_insert hk] using (MeasureTheory.integral_add hint_k hint_S).trans
          (congrArg _ ih)
    rw [hrewrite, hsum_int Finset.univ, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul,
      intervalIntegral.integral_of_le hab.le, integral_Ioc_eq_integral_Ioo]; ring
  unfold approxTotalEnergy; linarith [hgal_en, hftc_1, hpde_1]

private lemma scalar_gronwall_const {t C k : ℝ} (ht : 0 ≤ t) (hk : 0 ≤ k)
    {y : ℝ → ℝ} (hy_cont : ContinuousOn y (Icc 0 t))
    (hy_step : ∀ r ∈ Icc 0 t, y r ≤ C + ∫ s in (0 : ℝ)..r, k * y s) :
    y t ≤ C * Real.exp (k * t) := by
  have hky_int : IntervalIntegrable (fun s ↦ k * y s) volume 0 t :=
    (hy_cont.const_mul k).intervalIntegrable_of_Icc ht
  let I : ℝ → ℝ := fun r ↦ ∫ s in (0 : ℝ)..r, k * y s
  let Ψ : ℝ → ℝ := fun r ↦ (C + I r) * Real.exp (-k * r)
  have hΨ_ac : AbsolutelyContinuousOnInterval Ψ 0 t :=
    ((contDiff_const (c := C)).contDiffOn.absolutelyContinuousOnInterval.add
      (hky_int.absolutelyContinuousOnInterval_intervalIntegral (c := 0) left_mem_uIcc)).fun_mul
      ((by fun_prop : ContDiff ℝ 1 fun r : ℝ ↦ Real.exp (-k * r)).contDiffOn
        |>.absolutelyContinuousOnInterval)
  have hdΨ_nonpos : ∀ᵐ s ∂volume.restrict (Icc 0 t), deriv Ψ s ≤ 0 := by
    rw [Measure.restrict_congr_set Ioo_ae_eq_Icc.symm, Measure.restrict_congr_set Ioo_ae_eq_Ioc,
      ae_restrict_iff' measurableSet_Ioc]
    filter_upwards [hky_int.ae_hasDerivAt_integral] with s hsI hst
    have hsI' := hsI (uIcc_of_le ht ▸ Ioc_subset_Icc_self hst) 0 left_mem_uIcc
    have hd_e : HasDerivAt (fun r : ℝ ↦ Real.exp (-k * r)) (Real.exp (-k * s) * -k) s :=
      (((hasDerivAt_id' s).const_mul (-k)).congr_deriv (mul_one _)).exp
    have hdΨ : HasDerivAt Ψ (k * (y s - (C + I s)) * Real.exp (-k * s)) s :=
      (((hsI'.const_add C).mul hd_e).congr_deriv (by dsimp only [I]; ring))
    rw [hdΨ.deriv]
    exact mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonneg_of_nonpos hk (sub_nonpos.mpr (hy_step s (Ioc_subset_Icc_self hst))))
      (Real.exp_nonneg _)
  have hΨ_le : Ψ t - Ψ 0 ≤ 0 := calc
    Ψ t - Ψ 0 = ∫ s in (0 : ℝ)..t, deriv Ψ s := hΨ_ac.integral_deriv_eq_sub.symm
    _ ≤ ∫ _ in (0 : ℝ)..t, (0 : ℝ) := intervalIntegral.integral_mono_ae_restrict ht
        hΨ_ac.intervalIntegrable_deriv intervalIntegrable_const hdΨ_nonpos
    _ = 0 := intervalIntegral.integral_zero
  have hΨ0 : Ψ 0 = C := by simp [Ψ, I]
  have hΨt_le : Ψ t ≤ C := by linarith
  have hcancel : Ψ t * Real.exp (k * t) = C + I t := by
    dsimp only [Ψ]
    rw [mul_assoc, ← Real.exp_add, show -k * t + k * t = 0 by ring, Real.exp_zero, mul_one]
  exact (hy_step t ⟨ht, le_rfl⟩).trans
    (by linarith [mul_le_mul_of_nonneg_right hΨt_le (Real.exp_nonneg (k * t))])

private lemma l2_norm_exp_bound {a b μ τ M_u : ℝ} (hτ : 0 < τ) (hMu : 0 ≤ M_u)
    {θ_init : H1Ioo a b} {f : ℝ → L2Ioo a b} {θ_sol : ℝ → H1Ioo a b} {θ_der : ℝ → L2Ioo a b}
    {u_tx : ℝ → ℝ → ℝ}
    (hf_mem : MemLp f 2 (volume.restrict (Ioo 0 τ)))
    (hsol : IsIntervalNeumannHeatSol a b τ 1 θ_init f θ_sol θ_der)
    (hf_ae : ∀ t ∈ Icc 0 τ, (f t : ℝ → ℝ) =ᵐ[volume.restrict (Ioo a b)]
      fun x ↦ μ * u_tx t x * (W1p.value (θ_sol t) : ℝ → ℝ) x)
    (hu_bd : ∀ t ∈ Icc 0 τ, ∀ x : ℝ, |μ * u_tx t x| ≤ M_u)
    {t : ℝ} (ht : t ∈ Icc 0 τ) :
    ‖W1p.value (θ_sol t)‖ ≤ ‖W1p.value θ_init‖ * Real.exp (M_u * t) := by
  have := isFiniteMeasure_Ioo_approx a b
  have := isFiniteMeasure_Ioo_approx 0 τ
  have hval_cont := continuousOn_w1p_value hsol.1
  let y : ℝ → ℝ := fun s ↦ ‖W1p.value (θ_sol s)‖ ^ 2
  have hy_cont : ContinuousOn y (Icc 0 t) :=
    ((hval_cont.norm).pow 2).mono (Icc_subset_Icc_right ht.2)
  have hy_step : ∀ r ∈ Icc 0 t, y r ≤ ‖W1p.value θ_init‖ ^ 2 +
      ∫ s in (0 : ℝ)..r, (2 * M_u) * y s := by
    intro r hr
    have hrτ : r ∈ Icc 0 τ := ⟨hr.1, hr.2.trans ht.2⟩
    have hen := intervalNeumannHeat_l2_energy_identity hτ.le hsol hrτ
    have hgrad_nn : 0 ≤ ∫ s in (0 : ℝ)..r, ‖W1p.gradient (θ_sol s)‖ ^ 2 :=
      intervalIntegral.integral_nonneg hr.1 fun _ _ ↦ sq_nonneg _
    have hval_mem : MemLp (fun s ↦ W1p.value (θ_sol s)) 2 (volume.restrict (Ioo 0 τ)) :=
      hval_cont.memLp_restrict_of_subset_isCompact isCompact_Icc measurableSet_Ioo
        Ioo_subset_Icc_self 2
    have hi_lhs : IntervalIntegrable (fun s ↦ ⟪f s, W1p.value (θ_sol s)⟫_ℝ) volume 0 r :=
      (intervalIntegrable_iff_integrableOn_Ioo_of_le hr.1).mpr
        ((hf_mem.integrable_inner hval_mem).mono_measure
          (Measure.restrict_mono (Ioo_subset_Ioo_right hrτ.2) le_rfl))
    have hi_rhs : IntervalIntegrable (fun s ↦ M_u * y s) volume 0 r :=
      (((hy_cont.mono (Icc_subset_Icc_right hr.2)).const_mul M_u).intervalIntegrable_of_Icc hr.1)
    have hinner_le : ∫ s in (0 : ℝ)..r, ⟪f s, W1p.value (θ_sol s)⟫_ℝ ≤
        ∫ s in (0 : ℝ)..r, M_u * y s := by
      refine intervalIntegral.integral_mono_on hr.1 hi_lhs hi_rhs fun s hs ↦ ?_
      have hsτ : s ∈ Icc 0 τ := ⟨hs.1, hs.2.trans hrτ.2⟩
      have hf_norm : ‖f s‖ ≤ M_u * ‖W1p.value (θ_sol s)‖ := by
        have h1 : ‖f s‖ ≤ ‖M_u • W1p.value (θ_sol s)‖ := by
          refine Lp.norm_le_norm_of_ae_le ?_
          filter_upwards [hf_ae s hsτ,
            Lp.coeFn_smul M_u (W1p.value (θ_sol s))] with x hfx hsx
          rw [hfx, hsx, Pi.smul_apply, smul_eq_mul, Real.norm_eq_abs, Real.norm_eq_abs]
          have ha1 : |μ * u_tx s x * (W1p.value (θ_sol s) : ℝ → ℝ) x| =
              |μ * u_tx s x| * |(W1p.value (θ_sol s) : ℝ → ℝ) x| := abs_mul _ _
          have ha2 : |M_u * (W1p.value (θ_sol s) : ℝ → ℝ) x| =
              M_u * |(W1p.value (θ_sol s) : ℝ → ℝ) x| := by
            rw [abs_mul, abs_of_nonneg hMu]
          rw [ha1, ha2]
          exact mul_le_mul_of_nonneg_right (hu_bd s hsτ x) (abs_nonneg _)
        rwa [norm_smul, Real.norm_eq_abs, abs_of_nonneg hMu] at h1
      calc ⟪f s, W1p.value (θ_sol s)⟫_ℝ
          ≤ ‖f s‖ * ‖W1p.value (θ_sol s)‖ := real_inner_le_norm _ _
        _ ≤ (M_u * ‖W1p.value (θ_sol s)‖) * ‖W1p.value (θ_sol s)‖ :=
            mul_le_mul_of_nonneg_right hf_norm (norm_nonneg _)
        _ = M_u * y s := by dsimp only [y]; ring
    rw [intervalIntegral.integral_const_mul] at hinner_le ⊢; dsimp only [y] at hen ⊢; linarith
  have hgron := scalar_gronwall_const ht.1 (by positivity) hy_cont hy_step
  have hsq : ‖W1p.value (θ_sol t)‖ ^ 2 ≤ (‖W1p.value θ_init‖ * Real.exp (M_u * t)) ^ 2 :=
    hgron.trans_eq (by rw [mul_pow, ← Real.exp_nat_mul]; congr 2; ring)
  exact le_of_sq_le_sq hsq (by positivity)

end EnergyAndPositivity

/-! ### Section 4: Concatenation & Global Existence (Proposition 4.2) -/

section GlobalExistence

private lemma hasDerivAt_ite_le {T₁ : ℝ} {g₁ g₂ g₁' g₂' : ℝ → ℝ}
    (hg₁ : ∀ t, HasDerivAt g₁ (g₁' t) t) (hg₂ : ∀ t, HasDerivAt g₂ (g₂' t) t)
    (heq : g₁ T₁ = g₂ T₁) (heq' : g₁' T₁ = g₂' T₁) (t : ℝ) :
    HasDerivAt (fun s ↦ if s ≤ T₁ then g₁ s else g₂ s)
      (if t ≤ T₁ then g₁' t else g₂' t) t := by
  let g : ℝ → ℝ := fun s ↦ if s ≤ T₁ then g₁ s else g₂ s
  rcases lt_trichotomy t T₁ with hlt | heq_t | hgt
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hlt.le h]
    exact (hg₁ t).congr_of_eventuallyEq
      (Filter.eventually_of_mem (Iio_mem_nhds hlt) fun s hs ↦
        ite_eq_left_iff.mpr fun h ↦ absurd (mem_Iio.mp hs).le h)
  · subst heq_t
    rw [ite_eq_left_iff.mpr fun h ↦ absurd le_rfl h]
    have h_left : HasDerivWithinAt g (g₁' t) (Iic t) t :=
      (hg₁ t).hasDerivWithinAt.congr
        (fun s hs ↦ ite_eq_left_iff.mpr fun h ↦ absurd hs h)
        (ite_eq_left_iff.mpr fun h ↦ absurd le_rfl h)
    have h_right : HasDerivWithinAt g (g₁' t) (Ici t) t := by
      refine ((hg₂ t).hasDerivWithinAt.congr_deriv heq'.symm).congr (fun s hs ↦ ?_)
        ((ite_eq_left_iff.mpr fun h ↦ absurd le_rfl h).trans heq)
      rcases eq_or_lt_of_le hs with rfl | hlt
      · exact (ite_eq_left_iff.mpr fun h ↦ absurd le_rfl h).trans heq
      · exact ite_eq_right_iff.mpr fun h ↦ absurd hlt (not_lt.mpr h)
    have hunion := h_left.union h_right
    rwa [Iic_union_Ici, hasDerivWithinAt_univ] at hunion
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd hgt (not_lt.mpr h)]
    exact (hg₂ t).congr_of_eventuallyEq
      (Filter.eventually_of_mem (Ioi_mem_nhds hgt) fun s hs ↦
        ite_eq_right_iff.mpr fun h ↦ absurd hs (not_lt.mpr h))

private lemma contDiff_two_ite_le {T₁ : ℝ} {f₁ f₂ : ℝ → ℝ}
    (hf₁ : ContDiff ℝ ((1 : ℕ∞ω) + 1) f₁) (hf₂ : ContDiff ℝ ((1 : ℕ∞ω) + 1) f₂)
    (heq0 : f₁ T₁ = f₂ T₁) (heq1 : deriv f₁ T₁ = deriv f₂ T₁)
    (heq2 : iteratedDeriv 2 f₁ T₁ = iteratedDeriv 2 f₂ T₁) :
    ContDiff ℝ 2 (fun t ↦ if t ≤ T₁ then f₁ t else f₂ t) := by
  have hd1₁ : ContDiff ℝ 1 (deriv f₁) := hf₁.deriv'
  have hd1₂ : ContDiff ℝ 1 (deriv f₂) := hf₂.deriv'
  have hd2_eq : deriv (deriv f₁) T₁ = deriv (deriv f₂) T₁ := by
    rw [iteratedDeriv_succ, iteratedDeriv_one, iteratedDeriv_succ, iteratedDeriv_one] at heq2
    exact heq2
  have hfirst : ∀ t, HasDerivAt (fun s ↦ if s ≤ T₁ then f₁ s else f₂ s)
      (if t ≤ T₁ then deriv f₁ t else deriv f₂ t) t :=
    hasDerivAt_ite_le
      (fun t ↦ (hf₁.differentiable (by norm_num) t).hasDerivAt)
      (fun t ↦ (hf₂.differentiable (by norm_num) t).hasDerivAt) heq0 heq1
  have hsecond : ∀ t, HasDerivAt (fun s ↦ if s ≤ T₁ then deriv f₁ s else deriv f₂ s)
      (if t ≤ T₁ then deriv (deriv f₁) t else deriv (deriv f₂) t) t :=
    hasDerivAt_ite_le
      (fun t ↦ (hd1₁.differentiable one_ne_zero t).hasDerivAt)
      (fun t ↦ (hd1₂.differentiable one_ne_zero t).hasDerivAt) heq1 hd2_eq
  have hderiv1 : deriv (fun s ↦ if s ≤ T₁ then f₁ s else f₂ s) =
      fun t ↦ if t ≤ T₁ then deriv f₁ t else deriv f₂ t := funext fun t ↦ (hfirst t).deriv
  have hderiv2 : deriv (fun s ↦ if s ≤ T₁ then deriv f₁ s else deriv f₂ s) =
      fun t ↦ if t ≤ T₁ then deriv (deriv f₁) t else deriv (deriv f₂) t :=
    funext fun t ↦ (hsecond t).deriv
  have hcont2 : Continuous (fun t ↦ if t ≤ T₁ then deriv (deriv f₁) t else deriv (deriv f₂) t) :=
    Continuous.if_le (hd1₁.continuous_deriv le_rfl) (hd1₂.continuous_deriv le_rfl)
      continuous_id continuous_const fun _ hh ↦ by subst hh; exact hd2_eq
  have hcd_vel : ContDiff ℝ 1 (fun t ↦ if t ≤ T₁ then deriv f₁ t else deriv f₂ t) :=
    contDiff_one_iff_deriv.2 ⟨fun t ↦ (hsecond t).differentiableAt, by rw [hderiv2]; exact hcont2⟩
  rw [show (2 : ℕ∞ω) = (1 : ℕ) + 1 by norm_num, contDiff_succ_iff_deriv]
  refine ⟨fun t ↦ (hfirst t).differentiableAt, by simp, ?_⟩
  rw [hderiv1]; exact hcd_vel

private lemma deriv_ite_le_of_contDiff {T₁ : ℝ} {f₁ f₂ : ℝ → ℝ}
    (hf₁ : ContDiff ℝ ((1 : ℕ∞ω) + 1) f₁) (hf₂ : ContDiff ℝ ((1 : ℕ∞ω) + 1) f₂)
    (heq0 : f₁ T₁ = f₂ T₁) (heq1 : deriv f₁ T₁ = deriv f₂ T₁) (t : ℝ) :
    deriv (fun s ↦ if s ≤ T₁ then f₁ s else f₂ s) t =
      if t ≤ T₁ then deriv f₁ t else deriv f₂ t :=
  (hasDerivAt_ite_le
    (fun s ↦ (hf₁.differentiable (by norm_num) s).hasDerivAt)
    (fun s ↦ (hf₂.differentiable (by norm_num) s).hasDerivAt) heq0 heq1 t).deriv

private lemma iteratedDeriv_two_ite_le_of_contDiff {T₁ : ℝ} {f₁ f₂ : ℝ → ℝ}
    (hf₁ : ContDiff ℝ ((1 : ℕ∞ω) + 1) f₁) (hf₂ : ContDiff ℝ ((1 : ℕ∞ω) + 1) f₂)
    (heq0 : f₁ T₁ = f₂ T₁) (heq1 : deriv f₁ T₁ = deriv f₂ T₁)
    (heq2 : iteratedDeriv 2 f₁ T₁ = iteratedDeriv 2 f₂ T₁) (t : ℝ) :
    iteratedDeriv 2 (fun s ↦ if s ≤ T₁ then f₁ s else f₂ s) t =
      if t ≤ T₁ then iteratedDeriv 2 f₁ t else iteratedDeriv 2 f₂ t := by
  have hd1₁ : ContDiff ℝ 1 (deriv f₁) := hf₁.deriv'
  have hd1₂ : ContDiff ℝ 1 (deriv f₂) := hf₂.deriv'
  have hd2_eq : deriv (deriv f₁) T₁ = deriv (deriv f₂) T₁ := by
    rw [iteratedDeriv_succ, iteratedDeriv_one, iteratedDeriv_succ, iteratedDeriv_one] at heq2
    exact heq2
  rw [iteratedDeriv_succ, iteratedDeriv_one,
    funext (deriv_ite_le_of_contDiff hf₁ hf₂ heq0 heq1),
    (hasDerivAt_ite_le
      (fun s ↦ (hd1₁.differentiable one_ne_zero s).hasDerivAt)
      (fun s ↦ (hd1₂.differentiable one_ne_zero s).hasDerivAt) heq1 hd2_eq t).deriv,
    iteratedDeriv_succ, iteratedDeriv_one, iteratedDeriv_succ, iteratedDeriv_one]

private lemma memLp_glue_Ioo {a b T₁ τ : ℝ} (hT₁ : 0 < T₁) (hτ : 0 < τ)
    {g₁ g₂ : ℝ → L2Ioo a b}
    (hg₁ : MemLp g₁ 2 (volume.restrict (Ioo 0 T₁)))
    (hg₂ : MemLp g₂ 2 (volume.restrict (Ioo 0 τ))) :
    MemLp (fun t ↦ if t ≤ T₁ then g₁ t else g₂ (t - T₁)) 2
      (volume.restrict (Ioo 0 (T₁ + τ))) := by
  have hunion : Ioo 0 (T₁ + τ) = Ioo 0 T₁ ∪ Ico T₁ (T₁ + τ) :=
    (Ioo_union_Ico_eq_Ioo hT₁ (by linarith)).symm
  have hdisj : Disjoint (Ioo 0 T₁) (Ico T₁ (T₁ + τ)) :=
    disjoint_left.mpr fun _ h1 h2 ↦ not_lt.mpr h2.1 h1.2
  have hpre : (fun t : ℝ ↦ t - T₁) ⁻¹' Ioo 0 τ = Ioo T₁ (T₁ + τ) := by
    ext t; simp only [mem_preimage, mem_Ioo]; constructor <;> intro h <;> constructor <;> linarith
  have hmp : MeasurePreserving (fun t : ℝ ↦ t - T₁) (volume.restrict (Ioo T₁ (T₁ + τ)))
      (volume.restrict (Ioo 0 τ)) :=
    hpre ▸ (measurePreserving_sub_right volume T₁).restrict_preimage measurableSet_Ioo
  rw [hunion, Measure.restrict_union hdisj measurableSet_Ico,
    Measure.restrict_congr_set Ioo_ae_eq_Ico.symm]
  refine (hg₁.ae_eq ?_).add_measure ((hg₂.comp_measurePreserving hmp).ae_eq ?_)
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    exact (ite_eq_left_iff.mpr fun h ↦ absurd ht.2.le h).symm
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    exact (ite_eq_right_iff.mpr fun h ↦ absurd ht.1 (not_lt.mpr h)).symm

private lemma isIntervalNeumannHeatSol_glue {a b T₁ τ : ℝ} (hT₁ : 0 < T₁) (hτ : 0 < τ)
    {θ₀ : H1Ioo a b} {f₁ f₂ : ℝ → L2Ioo a b}
    {θ₁ θ₂ : ℝ → H1Ioo a b} {θ₁' θ₂' : ℝ → L2Ioo a b}
    (hsol₁ : IsIntervalNeumannHeatSol a b T₁ 1 θ₀ f₁ θ₁ θ₁')
    (hsol₂ : IsIntervalNeumannHeatSol a b τ 1 (θ₁ T₁) f₂ θ₂ θ₂') :
    IsIntervalNeumannHeatSol a b (T₁ + τ) 1 θ₀
      (fun t ↦ if t ≤ T₁ then f₁ t else f₂ (t - T₁))
      (fun t ↦ if t ≤ T₁ then θ₁ t else θ₂ (t - T₁))
      (fun t ↦ if t ≤ T₁ then θ₁' t else θ₂' (t - T₁)) := by
  have := isFiniteMeasure_Ioo_approx 0 (T₁ + τ)
  let θ : ℝ → H1Ioo a b := fun t ↦ if t ≤ T₁ then θ₁ t else θ₂ (t - T₁)
  let θ' : ℝ → L2Ioo a b := fun t ↦ if t ≤ T₁ then θ₁' t else θ₂' (t - T₁)
  let f : ℝ → L2Ioo a b := fun t ↦ if t ≤ T₁ then f₁ t else f₂ (t - T₁)
  have hθ_cont : ContinuousOn θ (Icc 0 (T₁ + τ)) := by
    rw [(Icc_union_Icc_eq_Icc hT₁.le (by linarith)).symm]
    refine ContinuousOn.union_of_isClosed
      (hsol₁.1.congr fun t (ht : t ∈ Icc 0 T₁) ↦
        ite_eq_left_iff.mpr fun h ↦ absurd ht.2 h)
      ((hsol₂.1.comp (continuous_id.sub continuous_const).continuousOn
        fun t (ht : t ∈ Icc T₁ (T₁ + τ)) ↦
          ⟨sub_nonneg.mpr ht.1, sub_le_iff_le_add'.mpr ht.2⟩).congr
        fun t (ht : t ∈ Icc T₁ (T₁ + τ)) ↦ ?_)
      isClosed_Icc isClosed_Icc
    rcases eq_or_lt_of_le ht.1 with rfl | hlt
    · simp [θ, hsol₂.2.1]
    · exact ite_eq_right_iff.mpr fun h ↦ absurd hlt (not_lt.mpr h)
  have hθ'_mem := memLp_glue_Ioo hT₁ hτ hsol₁.2.2.1 hsol₂.2.2.1
  have hftc : ∀ t ∈ Icc 0 (T₁ + τ), W1p.value (θ t) = W1p.value θ₀ + ∫ s in (0 : ℝ)..t, θ' s := by
    intro t ht
    rcases le_or_gt t T₁ with hle | hgt
    · rw [show θ t = θ₁ t from ite_eq_left_iff.mpr fun h ↦ absurd hle h,
        show ∫ s in (0 : ℝ)..t, θ' s = ∫ s in (0 : ℝ)..t, θ₁' s from
          intervalIntegral.integral_congr fun s hs ↦
            ite_eq_left_iff.mpr fun h ↦ absurd ((uIcc_of_le ht.1 ▸ hs).2.trans hle) h]
      exact hsol₁.2.2.2.1 t ⟨ht.1, hle⟩
    · have hi1 := intervalIntegrable_of_memLp_Ioo hθ'_mem hT₁.le (by linarith)
      have hi2 : IntervalIntegrable θ' volume T₁ t := by
        refine (intervalIntegrable_iff_integrableOn_Ioo_of_le hgt.le).mpr
          ((hθ'_mem.integrable one_le_two).mono_measure (Measure.restrict_mono ?_ le_rfl))
        intro s hs; exact ⟨hT₁.trans hs.1, hs.2.trans_le ht.2⟩
      have hint1 : ∫ s in (0 : ℝ)..T₁, θ' s = ∫ s in (0 : ℝ)..T₁, θ₁' s :=
        intervalIntegral.integral_congr fun s hs ↦
          ite_eq_left_iff.mpr fun h ↦ absurd (uIcc_of_le hT₁.le ▸ hs).2 h
      have hint2 : ∫ s in T₁..t, θ' s = ∫ s in (0 : ℝ)..(t - T₁), θ₂' s := by
        have hcongr : ∫ s in T₁..t, θ' s = ∫ s in T₁..t, θ₂' (s - T₁) := by
          refine intervalIntegral.integral_congr_ae ?_
          filter_upwards [volume.ae_ne T₁] with s _ hs_mem
          exact ite_eq_right_iff.mpr fun h ↦ absurd (uIoc_of_le hgt.le ▸ hs_mem).1 (not_lt.mpr h)
        rw [hcongr, intervalIntegral.integral_comp_sub_right (fun s ↦ θ₂' s) T₁, sub_self]
      have hθ_val : θ t = θ₂ (t - T₁) := ite_eq_right_iff.mpr fun h ↦ absurd h hgt.not_ge
      rw [← intervalIntegral.integral_add_adjacent_intervals hi1 hi2, hint1, hint2,
        congrArg W1p.value hθ_val,
        hsol₂.2.2.2.1 (t - T₁) ⟨sub_nonneg.mpr hgt.le, by linarith [ht.2]⟩,
        ← add_assoc, ← hsol₁.2.2.2.1 T₁ ⟨hT₁.le, le_rfl⟩]
  refine ⟨hθ_cont, by simp [hT₁.le, hsol₁.2.1], hθ'_mem, hftc, ?_⟩
  have hpre : (fun t : ℝ ↦ t - T₁) ⁻¹' Ioo 0 τ = Ioo T₁ (T₁ + τ) := by
    ext t; simp only [mem_preimage, mem_Ioo]; constructor <;> intro h <;> constructor <;> linarith
  have hmp : MeasurePreserving (fun t : ℝ ↦ t - T₁) (volume.restrict (Ioo T₁ (T₁ + τ)))
      (volume.restrict (Ioo 0 τ)) :=
    hpre ▸ (measurePreserving_sub_right volume T₁).restrict_preimage measurableSet_Ioo
  change ∀ᵐ t ∂volume.restrict (Ioo 0 (T₁ + τ)),
    ∀ v, 1 * ⟪θ' t, W1p.value v⟫_ℝ + ⟪W1p.gradient (θ t), W1p.gradient v⟫_ℝ =
      ⟪f t, W1p.value v⟫_ℝ
  rw [ae_restrict_iff' measurableSet_Ioo]
  have h1 := (ae_restrict_iff' measurableSet_Ioo).mp hsol₁.2.2.2.2
  have h2_pre := hmp.quasiMeasurePreserving.ae hsol₂.2.2.2.2
  rw [ae_restrict_iff' measurableSet_Ioo] at h2_pre
  filter_upwards [h1, h2_pre, volume.ae_ne T₁] with t ht1 ht2 hne htI v
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · dsimp only [θ, θ', f]
    rw [ite_eq_left_iff.mpr fun h ↦ absurd hlt.le h,
      ite_eq_left_iff.mpr fun h ↦ absurd hlt.le h,
      ite_eq_left_iff.mpr fun h ↦ absurd hlt.le h]
    exact ht1 ⟨htI.1, hlt⟩ v
  · dsimp only [θ, θ', f]
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hgt.not_ge,
      ite_eq_right_iff.mpr fun h ↦ absurd h hgt.not_ge,
      ite_eq_right_iff.mpr fun h ↦ absurd h hgt.not_ge]
    exact ht2 ⟨hgt, htI.2⟩ v

private lemma isApproxSolution1D_of_heatSol {a b T μ : ℝ} (hab : a < b) {n : ℕ}
    {u₀ : Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ 2 2} {v₀ : W1p0 volume ⟨Ioo a b, isOpen_Ioo⟩ 2}
    {θ₀ : H1Ioo a b} {c : ℝ → Fin n → ℝ}
    {θ_n : ℝ → H1Ioo a b} {θ_nt f : ℝ → L2Ioo a b}
    (hc : ContDiff ℝ 2 c)
    (hinit : ∀ k : Fin n,
      c 0 k = intervalSineProjCoeff hab (Wkp.value 2 u₀) k.1 ∧
      deriv (fun t ↦ c t k) 0 = intervalSineProjCoeff hab (W1p.value v₀.1) k.1)
    (hode : ∀ t ∈ Icc 0 T, ∀ k : Fin n,
      iteratedDeriv 2 (fun s ↦ c s k) t + intervalSineEigenvalue a b k.1 * c t k =
        -μ * ∫ x in a..b, (W1p.value (θ_n t) : ℝ → ℝ) x * deriv (intervalSineMode a b k.1) x)
    (hsol : IsIntervalNeumannHeatSol a b T 1 θ₀ f θ_n θ_nt)
    (hf_ae : ∀ t ∈ Icc 0 T, (f t : ℝ → ℝ) =ᵐ[volume.restrict (Ioo a b)]
      fun x ↦ μ * deriv (intervalSineGalerkinFun a b (fun k ↦ deriv (fun s ↦ c s k) t)) x *
        (W1p.value (θ_n t) : ℝ → ℝ) x) :
    IsApproxSolution1D a b T μ hab n u₀ v₀ θ₀ c θ_n θ_nt := by
  refine ⟨hc, hinit, hode, hsol.1, hsol.2.1, hsol.2.2.1, hsol.2.2.2.1, ?_⟩
  filter_upwards [hsol.2.2.2.2, ae_restrict_mem measurableSet_Ioo] with t ht htI ψ
  have ht_eq := ht ψ
  rw [one_mul, l2_inner_eq_intervalIntegral hab, l2_inner_eq_intervalIntegral hab,
    l2_inner_eq_intervalIntegral hab] at ht_eq
  rw [ht_eq, intervalIntegral.integral_of_le hab.le, integral_Ioc_eq_integral_Ioo,
    intervalIntegral.integral_of_le hab.le, integral_Ioc_eq_integral_Ioo,
    ← MeasureTheory.integral_const_mul]
  refine integral_congr_ae ((hf_ae t (Ioo_subset_Icc_self htI)).mono fun x hx ↦ ?_)
  dsimp only at hx ⊢; rw [hx]; ring

/-- **Proposition 4.2 (`\label{aproxex}`):** Global-in-time existence, $L^2(0, T; H^2(a, b))$
spatial regularity, and uniform strict positivity of half-Galerkin approximate solutions. -/
theorem exists_approx_solution_1d {a b T μ : ℝ} (hab : a < b) (hT : 0 < T)
    {u₀ : Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ 2 2}
    {v₀ : W1p0 volume ⟨Ioo a b, isOpen_Ioo⟩ 2}
    {θ₀ : W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2}
    (hdata : IsInitialDataRegular1D a b hab u₀ θ₀) (n : ℕ) :
    ∃ (c : ℝ → Fin n → ℝ)
      (θ_n : ℝ → W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2)
      (θ_nt : ℝ → Lp ℝ 2 (volume.restrict (Ioo a b)))
      (θ_n_w2 : ℝ → Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ 2 2)
      (θ_hat : ℝ),
      IsApproxSolution1D a b T μ hab n u₀ v₀ θ₀ c θ_n θ_nt ∧
      (∀ᵐ t ∂volume.restrict (Ioo 0 T), Wkp.lowerOrder 1 (θ_n_w2 t) = θ_n t) ∧
      IntegrableOn (fun t ↦ ‖Wkp.iteratedGradient 1 (θ_n_w2 t)‖ ^ 2) (Ioo 0 T) volume ∧
      0 < θ_hat ∧
      ∀ t ∈ Icc 0 T, ∀ᵐ x ∂volume.restrict (Ioo a b),
        θ_hat ≤ (W1p.value (θ_n t) : ℝ → ℝ) x := by
  have := isFiniteMeasure_Ioo_approx a b
  have := isFiniteMeasure_Ioo_approx 0 T
  rcases hdata with ⟨_, θ_tilde, hθ_tilde_pos, hθ_tilde_le⟩
  have hθ₀_pos : (fun _ ↦ θ_tilde) ≤ᵐ[volume.restrict (Ioo a b)] (W1p.value θ₀ : ℝ → ℝ) := by
    filter_upwards [W1p.value_ae_eq_intervalRepresentativeL hab θ₀,
      ae_restrict_mem measurableSet_Ioo] with x hx _
    rw [hx]; exact hθ_tilde_le ⟨projIcc a b hab.le x, (projIcc a b hab.le x).2⟩
  let c₀ : Fin n → ℝ := fun k ↦ intervalSineProjCoeff hab (Wkp.value 2 u₀) k.1
  let v₀_coeff : Fin n → ℝ := fun k ↦ intervalSineProjCoeff hab (W1p.value v₀.1) k.1
  let E₀ : ℝ := approxTotalEnergy a b n c₀ v₀_coeff (W1p.value θ₀)
  have hE₀_prop := approxTotalEnergy_bounds hab c₀ v₀_coeff
    (hθ₀_pos.mono fun _ hx ↦ hθ_tilde_pos.le.trans hx)
  let V_glob : ℝ := 2 * (n : ℝ) * Real.sqrt (2 * E₀)
  let M_glob : ℝ := |μ| * modeDerivMax a b n * V_glob
  have hV_nn : 0 ≤ V_glob := by positivity
  have hM_nn : 0 ≤ M_glob := by have := modeDerivMax_nonneg hab n; positivity
  let R_glob : ℝ := ‖W1p.value θ₀‖ * Real.exp (M_glob * T) + 1
  have hR_nn : 0 ≤ R_glob := by positivity
  let τ₀ : ℝ := localStepThreshold a b μ n R_glob V_glob
  have hτ₀_pos : 0 < τ₀ := localStepThreshold_pos hab n hR_nn hV_nn
  obtain ⟨N, hN⟩ := exists_nat_gt (T / τ₀)
  let τ : ℝ := T / ((N : ℝ) + 1)
  have hτ_pos : 0 < τ := by positivity
  have hτ_le_τ₀ : τ ≤ τ₀ := by
    have h1 : T / τ₀ < (N : ℝ) + 1 := hN.trans (by linarith)
    exact (div_le_iff₀ (by positivity)).mpr (by linarith [(div_lt_iff₀ hτ₀_pos).mp h1])
  have hvel_from_energy : ∀ (c_vec v_vec : Fin n → ℝ) (θ_lp : L2Ioo a b),
      (fun _ ↦ (0 : ℝ)) ≤ᵐ[volume.restrict (Ioo a b)] (θ_lp : ℝ → ℝ) →
      approxTotalEnergy a b n c_vec v_vec θ_lp = E₀ →
      ∑ k : Fin n, (|c_vec k| * modeFreq a b k.1 + |v_vec k|) ≤ V_glob ∧
        ∀ x : ℝ, |μ * deriv (intervalSineGalerkinFun a b v_vec) x| ≤ M_glob := by
    intro c_vec v_vec θ_lp hθ_nn hE_eq
    have hb := (approxTotalEnergy_bounds hab c_vec v_vec hθ_nn).2; rw [hE_eq] at hb
    refine ⟨hb, fun x ↦ ?_⟩
    rw [abs_mul, deriv_intervalSineGalerkinFun]
    have hv_sum : ∑ k : Fin n, |v_vec k| ≤ V_glob :=
      (Finset.sum_le_sum fun k _ ↦ by
        have := modeFreq_pos hab k.1; nlinarith [abs_nonneg (c_vec k)]).trans hb
    calc |μ| * |∑ k : Fin n, v_vec k * deriv (intervalSineMode a b k.1) x|
        ≤ |μ| * ∑ k : Fin n, |v_vec k * deriv (intervalSineMode a b k.1) x| :=
          mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (abs_nonneg _)
      _ ≤ |μ| * ∑ k : Fin n, |v_vec k| * modeDerivMax a b n :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ ↦ by
            rw [abs_mul]
            exact mul_le_mul_of_nonneg_left (abs_deriv_intervalSineMode_le hab k x) (abs_nonneg _))
            (abs_nonneg _)
      _ = |μ| * ((∑ k : Fin n, |v_vec k|) * modeDerivMax a b n) := by rw [← Finset.sum_mul]
      _ ≤ |μ| * (V_glob * modeDerivMax a b n) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right hv_sum (modeDerivMax_nonneg hab n)) (abs_nonneg _)
      _ = M_glob := by dsimp only [M_glob]; ring
  let StepInv (m : ℕ) : Prop :=
    ∃ (c : ℝ → Fin n → ℝ) (θ_n : ℝ → H1Ioo a b) (θ_nt f : ℝ → L2Ioo a b),
      IsApproxSolution1D a b ((m : ℝ) * τ) μ hab n u₀ v₀ θ₀ c θ_n θ_nt ∧
      IsIntervalNeumannHeatSol a b ((m : ℝ) * τ) 1 θ₀ f θ_n θ_nt ∧
      MemLp f 2 (volume.restrict (Ioo 0 ((m : ℝ) * τ))) ∧
      (∀ t ∈ Icc 0 ((m : ℝ) * τ), (f t : ℝ → ℝ) =ᵐ[volume.restrict (Ioo a b)] fun x ↦
        μ * deriv (intervalSineGalerkinFun a b (fun k ↦ deriv (fun s ↦ c s k) t)) x *
          (W1p.value (θ_n t) : ℝ → ℝ) x) ∧
      approxTotalEnergy a b n (c ((m : ℝ) * τ))
        (fun k ↦ deriv (fun s ↦ c s k) ((m : ℝ) * τ)) (W1p.value (θ_n ((m : ℝ) * τ))) = E₀ ∧
      ‖W1p.value (θ_n ((m : ℝ) * τ))‖ ≤ ‖W1p.value θ₀‖ * Real.exp (M_glob * ((m : ℝ) * τ)) ∧
      ∀ t ∈ Icc 0 ((m : ℝ) * τ),
        (fun _ ↦ θ_tilde * Real.exp (-(M_glob + 1) * ((m : ℝ) * τ))) ≤ᵐ[volume.restrict (Ioo a b)]
          (W1p.value (θ_n t) : ℝ → ℝ)
  have hstep_ind : ∀ m : ℕ, 1 ≤ m → (m : ℝ) * τ ≤ T → StepInv m := by
    intro m hm1 hmT
    induction m with
    | zero => omega
    | succ k ih =>
      rcases eq_or_lt_of_le (Nat.le_of_lt_succ hm1) with rfl | hk1
      · dsimp only [StepInv]
        simp only [zero_add, Nat.cast_one, one_mul] at hmT ⊢
        have hθ₀_norm : ‖W1p.value θ₀‖ + 1 ≤ R_glob := by
          have hexp : 1 ≤ Real.exp (M_glob * T) := Real.one_le_exp (by positivity)
          dsimp only [R_glob]; nlinarith [norm_nonneg (W1p.value θ₀)]
        obtain ⟨c, θ_sol, θ_der, f, hc, hinit, hode, hsol, hf_mem, _, hf_ae, hu_loc⟩ :=
          exists_local_approx_solution hab hτ_pos hR_nn hV_nn hτ_le_τ₀ c₀ v₀_coeff θ₀
            hθ₀_norm hE₀_prop.2
        have hMu_loc : 0 ≤ |μ| * localVelBound a b μ n R_glob V_glob :=
          (abs_nonneg _).trans (hu_loc 0 ⟨le_rfl, hτ_pos.le⟩ a)
        have hpos_loc := (ae_pos_and_lower_bound_local hab hτ_pos hMu_loc hθ_tilde_pos hsol hf_ae
          hu_loc hθ₀_pos).1
        have hE_cons : ∀ t ∈ Icc 0 τ,
            approxTotalEnergy a b n (c t) (fun j ↦ deriv (fun s ↦ c s j) t)
              (W1p.value (θ_sol t)) = E₀ := fun t ht ↦ by
          rw [approxTotalEnergy_conserved hab hc hode hsol hf_ae ht,
            show c 0 = c₀ from funext fun j ↦ (hinit j).1,
            show (fun j ↦ deriv (fun s ↦ c s j) 0) = v₀_coeff from funext fun j ↦ (hinit j).2]
        have hu_glob : ∀ t ∈ Icc 0 τ, ∀ x : ℝ,
            |μ * deriv (intervalSineGalerkinFun a b (fun j ↦ deriv (fun s ↦ c s j) t)) x| ≤
              M_glob := fun t ht x ↦
          (hvel_from_energy (c t) (fun j ↦ deriv (fun s ↦ c s j) t) (W1p.value (θ_sol t))
            (hpos_loc t ht) (hE_cons t ht)).2 x
        exact ⟨c, θ_sol, θ_der, f, isApproxSolution1D_of_heatSol hab hc hinit hode hsol hf_ae,
          hsol, hf_mem, hf_ae, hE_cons τ ⟨hτ_pos.le, le_rfl⟩,
          l2_norm_exp_bound hτ_pos hM_nn hf_mem hsol hf_ae hu_glob ⟨hτ_pos.le, le_rfl⟩,
          (ae_pos_and_lower_bound_local hab hτ_pos hM_nn hθ_tilde_pos hsol hf_ae
            hu_glob hθ₀_pos).2⟩
      · have hk_pos : 0 < (k : ℝ) := Nat.cast_pos.2 (by omega)
        let T₁ : ℝ := (k : ℝ) * τ
        have hT₁_pos : 0 < T₁ := mul_pos hk_pos hτ_pos
        have hT₂_eq : ((k + 1 : ℕ) : ℝ) * τ = T₁ + τ := by push_cast; dsimp only [T₁]; ring
        have hT₁_le : T₁ ≤ T := by linarith [hT₂_eq ▸ hmT]
        obtain ⟨c₁, θ₁, θ₁', f₁, hapx₁, hsol₁, hf₁_mem, hf₁_ae, hE₁, hl2₁, hpos₁⟩ :=
          ih (by omega) hT₁_le
        have hθ₁_norm : ‖W1p.value (θ₁ T₁)‖ + 1 ≤ R_glob := by
          have hexp := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hT₁_le hM_nn)
          dsimp only [R_glob]; nlinarith [hl2₁, norm_nonneg (W1p.value θ₀)]
        let θ₁_min : ℝ := θ_tilde * Real.exp (-(M_glob + 1) * T₁)
        have hθ₁_min_pos : 0 < θ₁_min := mul_pos hθ_tilde_pos (Real.exp_pos _)
        have hθ₁_pos : (fun _ ↦ θ₁_min) ≤ᵐ[volume.restrict (Ioo a b)] (W1p.value (θ₁ T₁) : ℝ → ℝ) :=
          hpos₁ T₁ ⟨hT₁_pos.le, le_rfl⟩
        have hv₁_bd := (hvel_from_energy (c₁ T₁) (fun j ↦ deriv (fun s ↦ c₁ s j) T₁)
          (W1p.value (θ₁ T₁)) (hθ₁_pos.mono fun _ hx ↦ hθ₁_min_pos.le.trans hx) hE₁).1
        obtain ⟨c₂, θ₂, θ₂', f₂, hc₂, hinit₂, hode₂, hsol₂, hf₂_mem, _, hf₂_ae, hu₂_loc⟩ :=
          exists_local_approx_solution hab hτ_pos hR_nn hV_nn hτ_le_τ₀
            (c₁ T₁) (fun j ↦ deriv (fun s ↦ c₁ s j) T₁) (θ₁ T₁) hθ₁_norm hv₁_bd
        have hMu₂_loc : 0 ≤ |μ| * localVelBound a b μ n R_glob V_glob :=
          (abs_nonneg _).trans (hu₂_loc 0 ⟨le_rfl, hτ_pos.le⟩ a)
        have hpos₂_loc := (ae_pos_and_lower_bound_local hab hτ_pos hMu₂_loc hθ₁_min_pos
          hsol₂ hf₂_ae hu₂_loc hθ₁_pos).1
        have hE₂_cons : ∀ t ∈ Icc 0 τ,
            approxTotalEnergy a b n (c₂ t) (fun j ↦ deriv (fun s ↦ c₂ s j) t)
              (W1p.value (θ₂ t)) = E₀ := fun t ht ↦ by
          rw [approxTotalEnergy_conserved hab hc₂ hode₂ hsol₂ hf₂_ae ht,
            show c₂ 0 = c₁ T₁ from funext fun j ↦ (hinit₂ j).1,
            show (fun j ↦ deriv (fun s ↦ c₂ s j) 0) = fun j ↦ deriv (fun s ↦ c₁ s j) T₁ from
              funext fun j ↦ (hinit₂ j).2, hE₁]
        have hu₂_glob : ∀ t ∈ Icc 0 τ, ∀ x : ℝ,
            |μ * deriv (intervalSineGalerkinFun a b (fun j ↦ deriv (fun s ↦ c₂ s j) t)) x| ≤
              M_glob := fun t ht x ↦
          (hvel_from_energy (c₂ t) (fun j ↦ deriv (fun s ↦ c₂ s j) t) (W1p.value (θ₂ t))
            (hpos₂_loc t ht) (hE₂_cons t ht)).2 x
        have hpos₂_sharp := (ae_pos_and_lower_bound_local hab hτ_pos hM_nn hθ₁_min_pos
          hsol₂ hf₂_ae hu₂_glob hθ₁_pos).2
        have hl2₂_bd := l2_norm_exp_bound hτ_pos hM_nn hf₂_mem hsol₂ hf₂_ae hu₂_glob
          ⟨hτ_pos.le, le_rfl⟩
        let c_g : ℝ → Fin n → ℝ := fun t j ↦ if t ≤ T₁ then c₁ t j else c₂ (t - T₁) j
        let θ_g : ℝ → H1Ioo a b := fun t ↦ if t ≤ T₁ then θ₁ t else θ₂ (t - T₁)
        let θ'_g : ℝ → L2Ioo a b := fun t ↦ if t ≤ T₁ then θ₁' t else θ₂' (t - T₁)
        let f_g : ℝ → L2Ioo a b := fun t ↦ if t ≤ T₁ then f₁ t else f₂ (t - T₁)
        have hshift_cd : ∀ j : Fin n, ContDiff ℝ ((1 : ℕ∞ω) + 1) (fun t ↦ c₂ (t - T₁) j) :=
          fun j ↦ ((contDiff_pi.1 hc₂) j).comp (contDiff_id.sub contDiff_const)
        have hshift_deriv1 : ∀ j : Fin n, ∀ t : ℝ,
            deriv (fun s ↦ c₂ (s - T₁) j) t = deriv (fun s ↦ c₂ s j) (t - T₁) := fun j t ↦ by
          have hd := (((contDiff_pi.1 hc₂) j).differentiable (by norm_num) (t - T₁)).hasDerivAt.comp
            t ((hasDerivAt_id' t).sub_const T₁)
          exact hd.deriv.trans (mul_one _)
        have hshift_deriv2 : ∀ j : Fin n, ∀ t : ℝ,
            iteratedDeriv 2 (fun s ↦ c₂ (s - T₁) j) t =
              iteratedDeriv 2 (fun s ↦ c₂ s j) (t - T₁) := fun j t ↦ by
          have hd1 : ContDiff ℝ 1 (deriv (fun s ↦ c₂ s j)) :=
            (((contDiff_pi.1 hc₂) j : ContDiff ℝ ((1 : ℕ∞ω) + 1) _)).deriv'
          rw [iteratedDeriv_succ, iteratedDeriv_one, iteratedDeriv_succ, iteratedDeriv_one,
            funext (hshift_deriv1 j)]
          have hd := (hd1.differentiable one_ne_zero (t - T₁)).hasDerivAt.comp t
            ((hasDerivAt_id' t).sub_const T₁)
          exact hd.deriv.trans (mul_one _)
        have hmatch0 : ∀ j : Fin n, c₁ T₁ j = c₂ (T₁ - T₁) j := fun j ↦ by
          rw [sub_self]; exact (hinit₂ j).1.symm
        have hmatch1 : ∀ j : Fin n, deriv (fun s ↦ c₁ s j) T₁ =
            deriv (fun s ↦ c₂ (s - T₁) j) T₁ := fun j ↦ by
          rw [hshift_deriv1, sub_self]; exact (hinit₂ j).2.symm
        have hmatch2 : ∀ j : Fin n, iteratedDeriv 2 (fun s ↦ c₁ s j) T₁ =
            iteratedDeriv 2 (fun s ↦ c₂ (s - T₁) j) T₁ := fun j ↦ by
          rw [hshift_deriv2, sub_self]
          have h1 := hapx₁.2.2.1 T₁ ⟨hT₁_pos.le, le_rfl⟩ j
          have h2 := hode₂ 0 ⟨le_rfl, hτ_pos.le⟩ j
          rw [(hinit₂ j).1, hsol₂.2.1] at h2; linarith
        have hc_g_cd : ContDiff ℝ 2 c_g := contDiff_pi.2 fun j ↦
          contDiff_two_ite_le ((contDiff_pi.1 hapx₁.1) j) (hshift_cd j)
            (hmatch0 j) (hmatch1 j) (hmatch2 j)
        have hc_g_deriv1 : ∀ t j, deriv (fun s ↦ c_g s j) t =
            if t ≤ T₁ then deriv (fun s ↦ c₁ s j) t else deriv (fun s ↦ c₂ s j) (t - T₁) :=
          fun t j ↦ by
            rw [deriv_ite_le_of_contDiff ((contDiff_pi.1 hapx₁.1) j) (hshift_cd j)
              (hmatch0 j) (hmatch1 j) t, hshift_deriv1]
        have hc_g_deriv2 : ∀ t j, iteratedDeriv 2 (fun s ↦ c_g s j) t =
            if t ≤ T₁ then iteratedDeriv 2 (fun s ↦ c₁ s j) t else
              iteratedDeriv 2 (fun s ↦ c₂ s j) (t - T₁) := fun t j ↦ by
          rw [iteratedDeriv_two_ite_le_of_contDiff ((contDiff_pi.1 hapx₁.1) j) (hshift_cd j)
            (hmatch0 j) (hmatch1 j) (hmatch2 j) t, hshift_deriv2]
        have hsol_g := isIntervalNeumannHeatSol_glue hT₁_pos hτ_pos hsol₁ hsol₂
        have hf_g_mem := memLp_glue_Ioo hT₁_pos hτ_pos hf₁_mem hf₂_mem
        have hode_g : ∀ t ∈ Icc 0 (T₁ + τ), ∀ j : Fin n,
            iteratedDeriv 2 (fun s ↦ c_g s j) t + intervalSineEigenvalue a b j.1 * c_g t j =
              -μ * ∫ x in a..b, (W1p.value (θ_g t) : ℝ → ℝ) x *
                deriv (intervalSineMode a b j.1) x := fun t ht j ↦ by
          rw [hc_g_deriv2]; dsimp only [c_g, θ_g]; split_ifs with hle
          · exact hapx₁.2.2.1 t ⟨ht.1, hle⟩ j
          · exact hode₂ (t - T₁) ⟨sub_nonneg.mpr (not_le.mp hle).le, by linarith [ht.2]⟩ j
        have hf_g_ae : ∀ t ∈ Icc 0 (T₁ + τ), (f_g t : ℝ → ℝ) =ᵐ[volume.restrict (Ioo a b)]
            fun x ↦ μ * deriv (intervalSineGalerkinFun a b (fun j ↦ deriv (fun s ↦ c_g s j) t)) x *
              (W1p.value (θ_g t) : ℝ → ℝ) x := fun t ht ↦ by
          dsimp only [f_g, θ_g]; split_ifs with hle
          · filter_upwards [hf₁_ae t ⟨ht.1, hle⟩] with x hx
            rw [hx]; congr 2; congr 1; congr 1; ext j
            rw [hc_g_deriv1 t j, ite_eq_left_iff.mpr fun h ↦ absurd hle h]
          · filter_upwards [hf₂_ae (t - T₁)
              ⟨sub_nonneg.mpr (not_le.mp hle).le, by linarith [ht.2]⟩] with x hx
            rw [hx]; congr 2; congr 1; congr 1; ext j
            rw [hc_g_deriv1 t j, ite_eq_right_iff.mpr fun h ↦ absurd h hle]
        have hinit_g : ∀ j : Fin n,
            c_g 0 j = intervalSineProjCoeff hab (Wkp.value 2 u₀) j.1 ∧
            deriv (fun s ↦ c_g s j) 0 = intervalSineProjCoeff hab (W1p.value v₀.1) j.1 :=
          fun j ↦ ⟨by
            dsimp only [c_g]; rw [ite_eq_left_iff.mpr fun h ↦ absurd hT₁_pos.le h]
            exact (hapx₁.2.1 j).1, by
            rw [hc_g_deriv1 0 j, ite_eq_left_iff.mpr fun h ↦ absurd hT₁_pos.le h]
            exact (hapx₁.2.1 j).2⟩
        have hnotle : ¬ (T₁ + τ ≤ T₁) := by linarith
        dsimp only [StepInv]; rw [hT₂_eq]
        refine ⟨c_g, θ_g, θ'_g, f_g,
          isApproxSolution1D_of_heatSol hab hc_g_cd hinit_g hode_g hsol_g hf_g_ae,
          hsol_g, hf_g_mem, hf_g_ae, ?_, ?_, ?_⟩
        · have hc_end : c_g (T₁ + τ) = c₂ τ := funext fun j ↦ by
            dsimp only [c_g]; rw [ite_eq_right_iff.mpr fun h ↦ absurd h hnotle, add_sub_cancel_left]
          have hv_end : (fun j ↦ deriv (fun s ↦ c_g s j) (T₁ + τ)) =
              fun j ↦ deriv (fun s ↦ c₂ s j) τ := funext fun j ↦ by
            rw [hc_g_deriv1, ite_eq_right_iff.mpr fun h ↦ absurd h hnotle, add_sub_cancel_left]
          have hθ_end : θ_g (T₁ + τ) = θ₂ τ := by
            dsimp only [θ_g]; rw [ite_eq_right_iff.mpr fun h ↦ absurd h hnotle, add_sub_cancel_left]
          rw [hc_end, hv_end, hθ_end]; exact hE₂_cons τ ⟨hτ_pos.le, le_rfl⟩
        · have hθ_end : θ_g (T₁ + τ) = θ₂ τ := by
            dsimp only [θ_g]; rw [ite_eq_right_iff.mpr fun h ↦ absurd h hnotle, add_sub_cancel_left]
          rw [hθ_end]
          calc ‖W1p.value (θ₂ τ)‖
              ≤ ‖W1p.value (θ₁ T₁)‖ * Real.exp (M_glob * τ) := hl2₂_bd
            _ ≤ (‖W1p.value θ₀‖ * Real.exp (M_glob * T₁)) * Real.exp (M_glob * τ) :=
                mul_le_mul_of_nonneg_right hl2₁ (Real.exp_pos _).le
            _ = ‖W1p.value θ₀‖ * Real.exp (M_glob * (T₁ + τ)) := by
                rw [mul_assoc, ← Real.exp_add]; congr 2; ring
        · intro t ht; dsimp only [θ_g]; split_ifs with hle
          · filter_upwards [hpos₁ t ⟨ht.1, hle⟩] with x hx
            exact (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith))
              hθ_tilde_pos.le).trans hx
          · filter_upwards [hpos₂_sharp (t - T₁)
              ⟨sub_nonneg.mpr (not_le.mp hle).le, by linarith [ht.2]⟩] with x hx
            have hexp : θ_tilde * Real.exp (-(M_glob + 1) * (T₁ + τ)) =
                θ₁_min * Real.exp (-(M_glob + 1) * τ) := by
              dsimp only [θ₁_min]; rw [mul_assoc, ← Real.exp_add]; congr 2; ring
            rwa [hexp]
  have hfinal_T : ((N + 1 : ℕ) : ℝ) * τ = T := by
    push_cast; dsimp only [τ]; field_simp [(by positivity : (N : ℝ) + 1 ≠ 0)]
  obtain ⟨c, θ_n, θ_nt, f, hapx, hsol, hf_mem, _, _, _, hpos_all⟩ :=
    hstep_ind (N + 1) (by omega) hfinal_T.le
  rw [hfinal_T] at hapx hsol hf_mem hpos_all
  obtain ⟨θ_n_w2, hU_ae⟩ := intervalNeumannHeat_ae_wkpTwo hab hsol
  have hU_lo : ∀ᵐ t ∂volume.restrict (Ioo 0 T), Wkp.lowerOrder 1 (θ_n_w2 t) = θ_n t :=
    hU_ae.mono fun _ h ↦ h.1
  have hU_int := (intervalNeumannHeat_setIntegral_iteratedGradient_sq_eq hab hf_mem hsol hU_lo).1
  refine ⟨c, θ_n, θ_nt, θ_n_w2, θ_tilde * Real.exp (-(M_glob + 1) * T),
    hapx, hU_lo, hU_int, mul_pos hθ_tilde_pos (Real.exp_pos _), hpos_all⟩

end GlobalExistence

end Papers.arxiv_2303_12522
