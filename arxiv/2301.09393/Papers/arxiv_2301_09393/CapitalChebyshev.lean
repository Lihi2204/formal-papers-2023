module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lev B. Klebanov, Yulia V. Kuvaeva,
   "Heavy-tailed probability distributions in social sciences", arXiv:2301.09393 (v1),
   https://arxiv.org/abs/2301.09393v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2301_09393.Basic
public import Papers.arxiv_2301_09393.HyperbolicSecant
public import Mathlib.Analysis.SpecialFunctions.Arcosh
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.TaylorExpansion
import Mathlib.MeasureTheory.Measure.LevyConvergence
import Mathlib.Probability.Independence.Integration

/-!
# Chebyshev Stopping Horizons and Theorem 2.3 (`arXiv:2301.09393v1`)

This module formalizes Section 2, Theorem 2.3 (`\label{th3}`, `main.tex:144-166`) of Klebanov and
Kuvaeva, *Heavy-tailed probability distributions in social sciences* (`arXiv:2301.09393v1`), under
standard Lean axioms.

## Main declarations

- `Papers.arxiv_2301_09393.HasChebyshevPGF`: Chebyshev stopping horizon condition
  `G_N(e^{-s}) = 1 / T_n(e^s)` (`main.tex:144-146`), with Laplace transform identity
  `HasChebyshevPGF.laplace_eq_sech` and scaling limit `tendsto_mul_arcosh_exp_div_sq`.
- `Papers.arxiv_2301_09393.theorem_2_3`: Theorem 2.3, proving that for centered
  i.i.d. positive log-returns with variance `σ ^ 2 > 0` and Chebyshev stopping horizons `N_n`
  with `p_n = 1 / n ^ 2`, `P {Z'_{p_n} < x} → (2 / π) * arctan (x ^ (π / (2 * σ)))` for `x > 0`.

## Source correspondence

- `main.tex` (`\label{sec2}`, item 5 at lines 144–146;
  Theorem 2.3 `\label{th3}` at lines 159–166).
-/

public section

namespace Papers.arxiv_2301_09393

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal Real Complex

section ChebyshevHorizon

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Chebyshev stopping-horizon probability generating function condition (`main.tex:144-146`,
item 5): `G_N(e^{-s}) = 1 / T_n(e^s)` for all `s ≥ 0`, where `T_n` is the `n`-th Chebyshev
polynomial of the first kind (`n = 1 / √p`, `𝔼[N] = n ^ 2 = 1 / p`). -/
def HasChebyshevPGF (n : ℕ) (N : Ω → ℕ) (P : Measure Ω) : Prop :=
  ∀ s : ℝ, 0 ≤ s →
    TauCeti.Probability.pgf N P (Real.exp (-s)) =
      1 / (Polynomial.Chebyshev.T ℝ (n : ℤ)).eval (Real.exp s)

/-- Unfolding characterization of `HasChebyshevPGF`. -/
theorem hasChebyshevPGF_iff {n : ℕ} {N : Ω → ℕ} {P : Measure Ω} :
    HasChebyshevPGF n N P ↔
      ∀ s : ℝ, 0 ≤ s →
        TauCeti.Probability.pgf N P (Real.exp (-s)) =
          1 / (Polynomial.Chebyshev.T ℝ (n : ℤ)).eval (Real.exp s) :=
  Iff.rfl

/-- Probability generating function identity `G_N(z) = 1 / T_n(1/z)` for `z ∈ (0, 1]`
(`main.tex:145`). -/
theorem HasChebyshevPGF.pgf_eq {n : ℕ} {N : Ω → ℕ} {P : Measure Ω}
    (hN : HasChebyshevPGF n N P) {z : ℝ} (hz₀ : 0 < z) (hz₁ : z ≤ 1) :
    TauCeti.Probability.pgf N P z = 1 / (Polynomial.Chebyshev.T ℝ (n : ℤ)).eval (1 / z) := by
  have hs : 0 ≤ -Real.log z := neg_nonneg.mpr (Real.log_nonpos hz₀.le hz₁)
  have h := hN (-Real.log z) hs
  rw [neg_neg, Real.exp_log hz₀, Real.exp_neg, Real.exp_log hz₀, ← one_div] at h
  exact h

/-- Laplace transform of a Chebyshev stopping horizon in hyperbolic secant form: for `t ≥ 0`
and `p = 1 / n ^ 2`, `𝔼[exp(-t * p * N)] = 1 / cosh (n * arcosh (exp (t / n ^ 2)))`. -/
theorem HasChebyshevPGF.laplace_eq_sech {n : ℕ} {N : Ω → ℕ} {P : Measure Ω}
    (hN : HasChebyshevPGF n N P) {t : ℝ} (ht : 0 ≤ t) :
    ∫ ω, Real.exp (-t * (1 / (n : ℝ) ^ 2) * (N ω : ℝ)) ∂P =
      1 / Real.cosh ((n : ℝ) * Real.arcosh (Real.exp (t / (n : ℝ) ^ 2))) := by
  have hs : 0 ≤ t / (n : ℝ) ^ 2 := by positivity
  have h := hN (t / (n : ℝ) ^ 2) hs
  rw [TauCeti.Probability.pgf_def] at h
  have hexp_lhs : (fun ω ↦ (Real.exp (-(t / (n : ℝ) ^ 2))) ^ (N ω)) =
      (fun ω ↦ Real.exp (-t * (1 / (n : ℝ) ^ 2) * (N ω : ℝ))) := by
    ext ω; rw [← Real.exp_nat_mul]; congr 1; ring
  have hcosh_eq : Real.exp (t / (n : ℝ) ^ 2) =
      Real.cosh (Real.arcosh (Real.exp (t / (n : ℝ) ^ 2))) :=
    (Real.cosh_arcosh (Real.one_le_exp hs)).symm
  rw [hexp_lhs] at h
  conv_lhs => rw [h, hcosh_eq, Polynomial.Chebyshev.T_real_cosh]
  norm_cast

private lemma nonneg_on_Ici_zero_of_deriv {f f' : ℝ → ℝ} (hf0 : f 0 = 0)
    (hd : ∀ z, HasDerivAt f (f' z) z) (hf' : ∀ z ∈ Set.Ici (0 : ℝ), 0 ≤ f' z)
    {x : ℝ} (hx : 0 ≤ x) : 0 ≤ f x := by
  have hmono : MonotoneOn f (Set.Ici 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ici 0) (fun z _ ↦ (hd z).continuousAt.continuousWithinAt)
      (fun z _ ↦ (hd z).differentiableAt.differentiableWithinAt)
      (fun z hz ↦ by rw [(hd z).deriv]; exact hf' z (interior_subset hz))
  have hge := hmono Set.self_mem_Ici (Set.mem_Ici.mpr hx) hx
  rwa [hf0] at hge

private lemma one_add_half_sq_le_cosh (u : ℝ) : 1 + u ^ 2 / 2 ≤ Real.cosh u := by
  suffices h0 : ∀ x : ℝ, 0 ≤ x → 1 + x ^ 2 / 2 ≤ Real.cosh x by
    rcases le_total 0 u with hu | hu
    · exact h0 u hu
    · simpa [Real.cosh_neg] using h0 (-u) (neg_nonneg.mpr hu)
  intro x hx
  have h_sinh : ∀ y ∈ Set.Ici (0 : ℝ), y ≤ Real.sinh y := fun y hy ↦ by
    have h := nonneg_on_Ici_zero_of_deriv (by simp)
      (fun z ↦ (Real.hasDerivAt_sinh z).sub (hasDerivAt_id z))
      (fun z _ ↦ by
        have hcosh1 : 1 ≤ Real.cosh z := by
          rw [Real.cosh_eq]
          linarith [Real.add_one_le_exp z, Real.add_one_le_exp (-z)]
        linarith) hy
    simp only [Pi.sub_apply, id_eq] at h
    linarith
  have hd2 : ∀ z : ℝ, HasDerivAt (fun t : ℝ ↦ Real.cosh t - (1 + t ^ 2 / 2)) (Real.sinh z - z) z :=
    fun z ↦ by
      convert (Real.hasDerivAt_cosh z).sub
        ((hasDerivAt_const z (1 : ℝ)).add ((hasDerivAt_pow 2 z).div_const 2)) using 1
      ring
  have h := nonneg_on_Ici_zero_of_deriv (by simp) hd2 (fun z hz ↦ by linarith [h_sinh z hz]) hx
  linarith

/-- Scaling limit `n * arcosh (exp (t / n ^ 2)) → √(2 * t)` as `n → ∞` for `t ≥ 0`. -/
theorem tendsto_mul_arcosh_exp_div_sq {t : ℝ} (ht : 0 ≤ t) :
    Tendsto (fun n : ℕ ↦ (n : ℝ) * Real.arcosh (Real.exp (t / (n : ℝ) ^ 2)))
      atTop (𝓝 (Real.sqrt (2 * t))) := by
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · simp
  have hsq : Tendsto (fun n : ℕ ↦ ((n : ℝ) * Real.arcosh (Real.exp (t / (n : ℝ) ^ 2))) ^ 2)
      atTop (𝓝 (2 * t)) := by
    have hlow : ∀ᶠ n : ℕ in atTop,
        2 * t ≤ ((n : ℝ) * Real.arcosh (Real.exp (t / (n : ℝ) ^ 2))) ^ 2 := by
      filter_upwards [eventually_ge_atTop 1] with n hn
      set u : ℝ := Real.arcosh (Real.exp (t / (n : ℝ) ^ 2))
      have hcosh : Real.exp (t / (n : ℝ) ^ 2) = Real.cosh u :=
        (Real.cosh_arcosh (Real.one_le_exp (by positivity))).symm
      have hdiv_le : t / (n : ℝ) ^ 2 ≤ u ^ 2 / 2 :=
        Real.exp_le_exp.mp (hcosh ▸ Real.cosh_le_exp_half_sq u)
      have hn_pos : (0 : ℝ) < (n : ℝ) ^ 2 := by
        have : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega); positivity
      rw [div_le_div_iff₀ hn_pos zero_lt_two] at hdiv_le
      nlinarith
    have hhigh : ∀ᶠ n : ℕ in atTop,
        ((n : ℝ) * Real.arcosh (Real.exp (t / (n : ℝ) ^ 2))) ^ 2 ≤
          2 * (n : ℝ) ^ 2 * (Real.exp (t / (n : ℝ) ^ 2) - 1) := by
      refine Eventually.of_forall fun n ↦ ?_
      set u : ℝ := Real.arcosh (Real.exp (t / (n : ℝ) ^ 2))
      have hcosh : Real.exp (t / (n : ℝ) ^ 2) = Real.cosh u :=
        (Real.cosh_arcosh (Real.one_le_exp (by positivity))).symm
      have hu2 : u ^ 2 / 2 ≤ Real.exp (t / (n : ℝ) ^ 2) - 1 := by
        linarith [one_add_half_sq_le_cosh u, hcosh]
      calc
        ((n : ℝ) * u) ^ 2 = 2 * (n : ℝ) ^ 2 * (u ^ 2 / 2) := by ring
        _ ≤ 2 * (n : ℝ) ^ 2 * (Real.exp (t / (n : ℝ) ^ 2) - 1) := by gcongr
    have h_upper_lim : Tendsto (fun n : ℕ ↦ 2 * (n : ℝ) ^ 2 * (Real.exp (t / (n : ℝ) ^ 2) - 1))
        atTop (𝓝 (2 * t)) := by
      have hexp_slope : Tendsto (fun h : ℝ ↦ (Real.exp h - 1) / h) (𝓝[≠] 0) (𝓝 1) := by
        simpa [slope_def_field, div_eq_inv_mul] using (Real.hasDerivAt_exp 0).tendsto_slope_zero
      have hseq : Tendsto (fun n : ℕ ↦ t / (n : ℝ) ^ 2) atTop (𝓝[≠] 0) := by
        rw [tendsto_nhdsWithin_iff]
        refine ⟨?_, ?_⟩
        · have hden : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ 2) atTop atTop :=
            (tendsto_pow_atTop (by norm_num)).comp tendsto_natCast_atTop_atTop
          simpa [div_eq_mul_inv] using (tendsto_inv_atTop_zero.comp hden).const_mul t
        · filter_upwards [eventually_ge_atTop 1] with n hn
          have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
          exact ne_of_gt (by positivity)
      have hcomp := (hexp_slope.comp hseq).const_mul (2 * t)
      rw [mul_one] at hcomp
      refine hcomp.congr' ?_
      filter_upwards [eventually_ge_atTop 1] with n hn
      have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have ht_ne : t ≠ 0 := ht_pos.ne'
      dsimp [Function.comp_def]
      field_simp [hn_ne, ht_ne]
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h_upper_lim hlow hhigh
  have hsqrt := (Real.continuous_sqrt.tendsto (2 * t)).comp hsq
  refine hsqrt.congr fun n ↦ Real.sqrt_sq (mul_nonneg (Nat.cast_nonneg n)
    (Real.arcosh_nonneg (Real.one_le_exp (by positivity))))

/-- Asymptotic Laplace transform of a sequence of Chebyshev stopping horizons (`N_n`) with
`p_n = 1 / n ^ 2`: `𝔼[exp(-t * p_n * N_n)] → 1 / cosh (√(2 * t))` for `t ≥ 0`. -/
theorem HasChebyshevPGF.tendsto_laplace_sech {N : ℕ → Ω → ℕ} {P : Measure Ω}
    (hN : ∀ n ≥ 1, HasChebyshevPGF n (N n) P) {t : ℝ} (ht : 0 ≤ t) :
    Tendsto (fun n : ℕ ↦ ∫ ω, Real.exp (-t * (1 / (n : ℝ) ^ 2) * (N n ω : ℝ)) ∂P)
      atTop (𝓝 (1 / Real.cosh (Real.sqrt (2 * t)))) := by
  have hcosh_cont : Continuous fun x : ℝ ↦ 1 / Real.cosh x :=
    continuous_const.div Real.continuous_cosh fun x ↦
      (lt_of_lt_of_le zero_lt_one (Real.one_le_cosh x)).ne'
  have hlim := (hcosh_cont.tendsto _).comp (tendsto_mul_arcosh_exp_div_sq ht)
  refine hlim.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  exact ((hN n hn).laplace_eq_sech ht).symm

end ChebyshevHorizon

section Theorem2_3

private lemma isProbabilityMeasure_map_of_measurable {Ω α : Type*} [MeasurableSpace Ω]
    [MeasurableSpace α] {P : Measure Ω} [IsProbabilityMeasure P] {f : Ω → α}
    (hf : Measurable f) : IsProbabilityMeasure (P.map f) :=
  ⟨by rw [Measure.map_apply_of_aemeasurable hf.aemeasurable MeasurableSet.univ, Set.preimage_univ]
      exact measure_univ⟩

private lemma charFun_map_randomSum {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Y : ℕ → Ω → ℝ} {ν : Measure ℝ} (hY : IsIIDSample Y ν P)
    {N : Ω → ℕ} (hN : Measurable N) (hindep : IndepFun N (fun ω j ↦ Y j ω) P) (t : ℝ) :
    charFun (P.map (fun ω ↦ ∑ j ∈ Finset.range (N ω), Y j ω)) t =
      ∫ ω, (charFun (P.map (Y 0)) t) ^ (N ω) ∂P := by
  let S : Ω → ℝ := fun ω ↦ ∑ j ∈ Finset.range (N ω), Y j ω
  have hS_meas : Measurable S :=
    measurable_eval_nat (fun k ↦ Finset.measurable_sum _ fun j _ ↦ hY.measurable j) hN
  rw [charFun_apply_real, integral_map hS_meas.aemeasurable (by fun_prop)]
  let φ : ℂ := charFun (P.map (Y 0)) t
  let e : ℕ → Ω → ℂ := fun j ω ↦ Complex.exp ((t : ℂ) * (Y j ω : ℂ) * Complex.I)
  have h_emeas : ∀ j : ℕ, Measurable (e j) := fun j ↦ by
    have hm := hY.measurable j; dsimp [e]; fun_prop
  have h_enorm : ∀ (j : ℕ) (ω : Ω), ‖e j ω‖ = 1 := fun j ω ↦ by
    dsimp [e]; rw [← Complex.ofReal_mul, Complex.norm_exp_ofReal_mul_I]
  have h_prod_le_one : ∀ (k : ℕ) (ω : Ω), ‖∏ j ∈ Finset.range k, e j ω‖ ≤ 1 := by
    intro k ω
    induction k with
    | zero => simp
    | succ k ih => rw [Finset.prod_range_succ, norm_mul, h_enorm k ω, mul_one]; exact ih
  have h_eint : ∀ j : ℕ, ∫ ω, e j ω ∂P = φ := by
    intro j
    have hmap0 : φ = ∫ ω, e 0 ω ∂P := by
      dsimp [φ]; rw [charFun_apply_real, integral_map (hY.measurable 0).aemeasurable (by fun_prop)]
    rw [hmap0]
    have hid : IdentDistrib (e j) (e 0) P P :=
      { aemeasurable_fst := (h_emeas j).aemeasurable
        aemeasurable_snd := (h_emeas 0).aemeasurable
        map_eq := by
          have hf : Measurable (fun x : ℝ ↦ Complex.exp ((t : ℂ) * (x : ℂ) * Complex.I)) := by
            fun_prop
          change P.map ((fun x : ℝ ↦ Complex.exp ((t : ℂ) * (x : ℂ) * Complex.I)) ∘ Y j) =
            P.map ((fun x : ℝ ↦ Complex.exp ((t : ℂ) * (x : ℂ) * Complex.I)) ∘ Y 0)
          rw [← Measure.map_map hf (hY.measurable j), ← Measure.map_map hf (hY.measurable 0),
            hY.map_eq_map j 0] }
    exact hid.integral_eq
  have h_prod_int : ∀ k : ℕ, ∫ ω, (∏ j ∈ Finset.range k, e j ω) ∂P = φ ^ k := by
    have hiIndep : iIndepFun e P :=
      hY.iIndepFun.comp (fun _ x ↦ Complex.exp ((t : ℂ) * (x : ℂ) * Complex.I))
        (fun _ ↦ by fun_prop)
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      simp_rw [Finset.prod_range_succ]
      have hind : IndepFun (∏ j ∈ Finset.range k, e j) (e k) P :=
        hiIndep.indepFun_finsetProd_of_notMem h_emeas Finset.notMem_range_self
      have hint1 : Integrable (∏ j ∈ Finset.range k, e j) P := by
        refine Integrable.of_bound ?_ 1 (ae_of_all _ fun ω ↦ by
          rw [Finset.prod_apply]
          exact h_prod_le_one k ω)
        have hm : Measurable fun ω ↦ ∏ j ∈ Finset.range k, e j ω :=
          Finset.measurable_prod _ fun j _ ↦ h_emeas j
        convert hm.aestronglyMeasurable using 1
        ext ω
        exact Finset.prod_apply ω (Finset.range k) e
      have hint2 : Integrable (e k) P :=
        Integrable.of_bound (h_emeas k).aestronglyMeasurable 1
          (ae_of_all _ fun ω ↦ (h_enorm k ω).le)
      have hmul_int := hind.integral_fun_mul_eq_mul_integral hint1.aestronglyMeasurable
        hint2.aestronglyMeasurable
      simp only [Finset.prod_apply] at hmul_int
      rw [hmul_int, ih, h_eint k, pow_succ]
  have h_block_indep : ∀ k : ℕ, IndepFun N (fun ω ↦ ∏ j ∈ Finset.range k, e j ω) P := by
    intro k
    have h_fn_meas : Measurable (fun f : ℕ → ℝ ↦
        ∏ j ∈ Finset.range k, Complex.exp ((t : ℂ) * (f j : ℂ) * Complex.I)) :=
      Finset.measurable_prod _ fun j _ ↦ by
        have hp : Measurable (fun f : ℕ → ℝ ↦ f j) := measurable_pi_apply j
        fun_prop
    exact hindep.comp measurable_id h_fn_meas
  have h_cond_k : ∀ k : ℕ,
      ∫ ω in N ⁻¹' {k}, Complex.exp ((t : ℂ) * (S ω : ℂ) * Complex.I) ∂P =
        (P.real (N ⁻¹' {k}) : ℂ) * φ ^ k := by
    intro k
    have h_set_eq : Set.EqOn (fun ω ↦ Complex.exp ((t : ℂ) * (S ω : ℂ) * Complex.I))
        (fun ω ↦ ∏ j ∈ Finset.range k, e j ω) (N ⁻¹' {k}) := by
      intro ω (hω : N ω = k)
      dsimp [S, e]; rw [hω]; push_cast; rw [Finset.mul_sum, Finset.sum_mul, Complex.exp_sum]
    have h_meas_k : MeasurableSet (N ⁻¹' {k}) := hN (measurableSet_singleton k)
    rw [setIntegral_congr_fun h_meas_k h_set_eq]
    have h_ind_eq : ∫ ω in N ⁻¹' {k}, (∏ j ∈ Finset.range k, e j ω) ∂P =
        ∫ ω, ((N ⁻¹' {k}).indicator (fun _ ↦ (1 : ℂ)) ω) *
          (∏ j ∈ Finset.range k, e j ω) ∂P := by
      rw [← integral_indicator h_meas_k]
      congr 1 with ω; by_cases hω : ω ∈ N ⁻¹' {k} <;> simp [hω]
    rw [h_ind_eq]
    have h_ind_fn : ((N ⁻¹' {k}).indicator (fun _ ↦ (1 : ℂ))) =
        (({k} : Set ℕ).indicator (fun _ ↦ (1 : ℂ))) ∘ N := by
      ext ω; by_cases hω : N ω = k <;> simp [hω]
    have h_ind_indep : IndepFun ((N ⁻¹' {k}).indicator (fun _ ↦ (1 : ℂ)))
        (fun ω ↦ ∏ j ∈ Finset.range k, e j ω) P := by
      rw [h_ind_fn]
      exact (h_block_indep k).comp
        (measurable_const.indicator (measurableSet_singleton k)) measurable_id
    have h_int2 : Integrable (fun ω ↦ ∏ j ∈ Finset.range k, e j ω) P :=
      Integrable.of_bound (Finset.measurable_prod _ fun j _ ↦ h_emeas j).aestronglyMeasurable 1
        (ae_of_all _ fun ω ↦ h_prod_le_one k ω)
    rw [h_ind_indep.integral_fun_mul_eq_mul_integral
      ((integrable_const (1 : ℂ)).indicator h_meas_k).aestronglyMeasurable
      h_int2.aestronglyMeasurable, integral_indicator_const _ h_meas_k,
      h_prod_int k, Complex.real_smul, mul_one, Measure.real]
  have h_lhs_int : Integrable (fun ω ↦ Complex.exp ((t : ℂ) * (S ω : ℂ) * Complex.I)) P :=
    Integrable.of_bound (by fun_prop) 1 (ae_of_all _ fun ω ↦ by
      rw [← Complex.ofReal_mul, Complex.norm_exp_ofReal_mul_I])
  have h_cover : (⋃ k : ℕ, N ⁻¹' {k}) = Set.univ := by ext ω; simp
  have h_disj : Pairwise fun k₁ k₂ : ℕ ↦ Disjoint (N ⁻¹' {k₁}) (N ⁻¹' {k₂}) :=
    fun _ _ hne ↦ Set.disjoint_left.mpr fun _ h₁ h₂ ↦ hne (h₁.symm.trans h₂)
  have h_split_lhs : ∫ ω, Complex.exp ((t : ℂ) * (S ω : ℂ) * Complex.I) ∂P =
      ∑' k : ℕ, (P.real (N ⁻¹' {k}) : ℂ) * φ ^ k := by
    have h_tsum := integral_iUnion (fun k ↦ hN (measurableSet_singleton k)) h_disj
      h_lhs_int.integrableOn
    rw [h_cover, setIntegral_univ] at h_tsum
    rw [h_tsum]; congr 1 with k; exact h_cond_k k
  have hp0 : IsProbabilityMeasure (P.map (Y 0)) :=
    isProbabilityMeasure_map_of_measurable (hY.measurable 0)
  have h_rhs_int : Integrable (fun ω ↦ φ ^ N ω) P :=
    Integrable.of_bound (hN.const_pow _).aestronglyMeasurable 1 (ae_of_all _ fun ω ↦ by
      rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) (norm_charFun_le_one t))
  have h_split_rhs : ∫ ω, φ ^ N ω ∂P = ∑' k : ℕ, (P.real (N ⁻¹' {k}) : ℂ) * φ ^ k := by
    have h_tsum := integral_iUnion (fun k ↦ hN (measurableSet_singleton k)) h_disj
      h_rhs_int.integrableOn
    rw [h_cover, setIntegral_univ] at h_tsum
    rw [h_tsum]; congr 1 with k
    have h_set_eq : Set.EqOn (fun ω ↦ φ ^ N ω) (fun _ ↦ φ ^ k) (N ⁻¹' {k}) :=
      fun _ (hω : N _ = k) ↦ by simp [hω]
    rw [setIntegral_congr_fun (hN (measurableSet_singleton k)) h_set_eq,
      setIntegral_const, Measure.real, Complex.real_smul]
  rw [h_split_lhs, h_split_rhs]

private lemma tendsto_sq_mul_norm_charFun_sub_exp {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Y : Ω → ℝ} (hY : Measurable Y)
    (hmean : ∫ ω, Y ω ∂P = 0) {σ : ℝ} (hσ : 0 < σ) (hvar : ∫ ω, (Y ω) ^ 2 ∂P = σ ^ 2)
    (ξ : ℝ) :
    Tendsto (fun n : ℕ ↦
      (n : ℝ) ^ 2 * ‖charFun (P.map Y) (ξ / (n : ℝ)) -
        (Real.exp (-((σ ^ 2 * ξ ^ 2 / 2) / (n : ℝ) ^ 2)) : ℂ)‖)
      atTop (𝓝 0) := by
  rcases eq_or_ne ξ 0 with rfl | hξ
  · have hpY : IsProbabilityMeasure (P.map Y) := isProbabilityMeasure_map_of_measurable hY
    simp
  let Z : Ω → ℝ := fun ω ↦ Y ω / σ
  have hZ_meas : Measurable Z := hY.div_const σ
  have hZ0 : P[Z] = 0 := by simp [Z, integral_div, hmean]
  have hZ2 : P[Z ^ 2] = 1 := by
    have hZsq : ∫ ω, (Z ω) ^ 2 ∂P = 1 := by
      simp only [Z, div_pow, integral_div, hvar]; exact div_self (by positivity)
    simpa [Pi.pow_apply] using hZsq
  let t : ℕ → ℝ := fun n ↦ (σ * ξ) / (n : ℝ)
  have ht_tend : Tendsto t atTop (𝓝 0) := by
    simpa [t, div_eq_mul_inv] using
      (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).const_mul (σ * ξ)
  have hcf_eq : ∀ n : ℕ, charFun (P.map Y) (ξ / (n : ℝ)) = charFun (P.map Z) (t n) := by
    intro n
    rw [charFun_apply_real, charFun_apply_real,
      integral_map hY.aemeasurable (by fun_prop), integral_map hZ_meas.aemeasurable (by fun_prop)]
    congr 1 with ω; dsimp [Z, t]; push_cast; field_simp [hσ.ne']
  have htaylor : (fun n : ℕ ↦ charFun (P.map Z) (t n) - (1 - (t n : ℂ) ^ 2 / 2)) =o[atTop]
      (fun n : ℕ ↦ (t n) ^ 2) :=
    (taylor_charFun_two hZ_meas.aemeasurable hZ0 hZ2).comp_tendsto ht_tend
  have h_part1 : Tendsto (fun n : ℕ ↦
      (n : ℝ) ^ 2 * ‖charFun (P.map Y) (ξ / (n : ℝ)) - (1 - (t n : ℂ) ^ 2 / 2)‖)
      atTop (𝓝 0) := by
    have hdiv := htaylor.norm_left.tendsto_div_nhds_zero.const_mul ((σ * ξ) ^ 2)
    rw [mul_zero] at hdiv
    refine hdiv.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have htn_ne : t n ≠ 0 := div_ne_zero (mul_ne_zero hσ.ne' hξ) hn_ne
    rw [hcf_eq n]
    have hsq : (σ * ξ) ^ 2 / (t n) ^ 2 = (n : ℝ) ^ 2 := by
      dsimp [t]; field_simp [hn_ne, hσ.ne', hξ]
    calc
      (σ * ξ) ^ 2 * (‖charFun (P.map Z) (t n) - (1 - (t n : ℂ) ^ 2 / 2)‖ / (t n) ^ 2)
        = ((σ * ξ) ^ 2 / (t n) ^ 2) *
            ‖charFun (P.map Z) (t n) - (1 - (t n : ℂ) ^ 2 / 2)‖ := by ring
      _ = (n : ℝ) ^ 2 * ‖charFun (P.map Z) (t n) - (1 - (t n : ℂ) ^ 2 / 2)‖ := by rw [hsq]
  let u : ℕ → ℝ := fun n ↦ -((σ ^ 2 * ξ ^ 2 / 2) / (n : ℝ) ^ 2)
  have hu_tend : Tendsto u atTop (𝓝 0) := by
    have hden : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ 2) atTop atTop :=
      (tendsto_pow_atTop (by norm_num)).comp tendsto_natCast_atTop_atTop
    convert ((tendsto_inv_atTop_zero.comp hden).const_mul (σ ^ 2 * ξ ^ 2 / 2)).neg using 2
    · dsimp [u]; ring
    · simp
  have hexp_o : (fun h : ℝ ↦ Real.exp h - (1 + h)) =o[𝓝 0] fun h ↦ h := by
    rw [Asymptotics.isLittleO_iff_tendsto (fun h (hh : h = 0) ↦ by simp [hh])]
    have hslope := ((Real.hasDerivAt_exp 0).tendsto_slope_zero).sub
      (tendsto_const_nhds (x := (1 : ℝ)))
    rw [Real.exp_zero, sub_self] at hslope
    have hlim_ne : Tendsto (fun h : ℝ ↦ (Real.exp h - (1 + h)) / h) (𝓝[≠] 0) (𝓝 0) := by
      refine hslope.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with h hh
      have hh' : h ≠ 0 := by simpa using hh
      simp only [smul_eq_mul, zero_add]
      field_simp [hh']; ring
    rw [Metric.tendsto_nhds] at hlim_ne ⊢
    intro ε hε
    filter_upwards [eventually_nhdsWithin_iff.mp (hlim_ne ε hε)] with h hh
    rcases eq_or_ne h 0 with rfl | hne
    · simpa [Real.dist_eq] using hε
    · exact hh hne
  have h_part2 : Tendsto (fun n : ℕ ↦
      (n : ℝ) ^ 2 * ‖(Real.exp (u n) : ℂ) - (1 - (t n : ℂ) ^ 2 / 2)‖)
      atTop (𝓝 0) := by
    have hdiv := (tendsto_zero_iff_norm_tendsto_zero.mp
      (hexp_o.comp_tendsto hu_tend).tendsto_div_nhds_zero).const_mul (σ ^ 2 * ξ ^ 2 / 2)
    rw [mul_zero] at hdiv
    refine hdiv.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have h1u : (1 - (t n : ℂ) ^ 2 / 2) = ((1 + u n : ℝ) : ℂ) := by
      dsimp [t, u]; push_cast; ring
    rw [h1u, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, abs_div]
    have hnorm_u : |u n| = (σ ^ 2 * ξ ^ 2 / 2) / (n : ℝ) ^ 2 := by
      dsimp [u]; rw [abs_neg, abs_of_pos (by positivity)]
    dsimp [Function.comp_def]
    rw [hnorm_u]
    have hc_ne : σ ^ 2 * ξ ^ 2 / 2 ≠ 0 := by positivity
    have hdiv_eq : (σ ^ 2 * ξ ^ 2 / 2) / ((σ ^ 2 * ξ ^ 2 / 2) / (n : ℝ) ^ 2) = (n : ℝ) ^ 2 := by
      field_simp [hn_ne, hc_ne]
    calc
      (σ ^ 2 * ξ ^ 2 / 2) * (|Real.exp (u n) - (1 + u n)| / ((σ ^ 2 * ξ ^ 2 / 2) / (n : ℝ) ^ 2))
        = ((σ ^ 2 * ξ ^ 2 / 2) / ((σ ^ 2 * ξ ^ 2 / 2) / (n : ℝ) ^ 2)) *
            |Real.exp (u n) - (1 + u n)| := by ring
      _ = (n : ℝ) ^ 2 * |Real.exp (u n) - (1 + u n)| := by rw [hdiv_eq]
  have hsum_lim := h_part1.add h_part2
  rw [add_zero] at hsum_lim
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum_lim
    (fun _ ↦ by positivity) fun n ↦ ?_
  dsimp only; rw [← mul_add]; gcongr
  calc
    ‖charFun (P.map Y) (ξ / (n : ℝ)) - (Real.exp (u n) : ℂ)‖
      = ‖(charFun (P.map Y) (ξ / (n : ℝ)) - (1 - (t n : ℂ) ^ 2 / 2)) -
          ((Real.exp (u n) : ℂ) - (1 - (t n : ℂ) ^ 2 / 2))‖ := by ring_nf
    _ ≤ ‖charFun (P.map Y) (ξ / (n : ℝ)) - (1 - (t n : ℂ) ^ 2 / 2)‖ +
          ‖(Real.exp (u n) : ℂ) - (1 - (t n : ℂ) ^ 2 / 2)‖ := norm_sub_le _ _

/-- **Theorem 2.3** (`\label{th3}`, `main.tex:159-166`):
Suppose `(X_j)_{j ∈ ℕ}` is an i.i.d. sequence of strictly positive random variables with zero
logarithmic mean `𝔼[log X_0] = 0` and positive finite second logarithmic moment
`σ ^ 2 = 𝔼[(log X_0) ^ 2] > 0`, and `(N_n)_{n ≥ 1}` is a sequence of `ℕ`-valued random stopping
horizons independent of `X` with `𝔼[N_n] = n ^ 2` (`p_n = 1 / n ^ 2`, `n = 1 / √p_n`) and
Chebyshev probability generating function `G_{N_n}(e^{-s}) = 1 / T_n(e^s)`. Then for every `x > 0`,
`P {Z'_{p_n} < x} → (2 / π) * arctan (x ^ (π / (2 * σ)))` as `n → ∞`. -/
theorem theorem_2_3 {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℕ → Ω → ℝ} {ν : Measure ℝ} (hX : IsPositiveIIDSeq X ν P)
    (hmean : ∫ ω, Real.log (X 0 ω) ∂P = 0)
    {σ : ℝ} (hσ : 0 < σ) (hvar : ∫ ω, (Real.log (X 0 ω)) ^ 2 ∂P = σ ^ 2)
    {N : ℕ → Ω → ℕ}
    (hN_meas : ∀ n ≥ 1, Measurable (N n))
    (hN_indep : ∀ n ≥ 1, IndepFun (N n) (fun ω j ↦ X j ω) P)
    (hN_int : ∀ n ≥ 1, Integrable (fun ω ↦ (N n ω : ℝ)) P)
    (hN_mean : ∀ n ≥ 1, ∫ ω, (N n ω : ℝ) ∂P = (n : ℝ) ^ 2)
    (hN_cheb : ∀ n ≥ 1, HasChebyshevPGF n (N n) P)
    {x : ℝ} (hx : 0 < x) :
    Tendsto (fun n : ℕ ↦ P.real {ω | sqrtRandomProduct X (N n) (1 / (n : ℝ) ^ 2) ω < x})
      atTop (𝓝 ((2 / Real.pi) * Real.arctan (x ^ (Real.pi / (2 * σ))))) := by
  let Y : ℕ → Ω → ℝ := fun j ω ↦ Real.log (X j ω)
  have hY : IsIIDSample Y (ν.map Real.log) P := hX.log_isIIDSample
  have hp_sech : IsProbabilityMeasure (scaledHyperbolicSecantMeasure σ) :=
    isProbabilityMeasure_scaledHyperbolicSecantMeasure σ
  have h_charFun : ∀ ξ : ℝ,
      Tendsto (fun n : ℕ ↦
        charFun (P.map (fun ω ↦ Real.log (sqrtRandomProduct X (N n) (1 / (n : ℝ) ^ 2) ω))) ξ)
        atTop (𝓝 (charFun (scaledHyperbolicSecantMeasure σ) ξ)) := by
    intro ξ
    let t : ℝ := σ ^ 2 * ξ ^ 2 / 2
    have ht : 0 ≤ t := by positivity
    let φ : ℕ → ℂ := fun n ↦ charFun (P.map (Y 0)) (ξ / (n : ℝ))
    let ψ : ℕ → ℂ := fun n ↦ ((Real.exp (-(t / (n : ℝ) ^ 2)) : ℝ) : ℂ)
    have h_cond : ∀ n ≥ 1,
        charFun (P.map (fun ω ↦ Real.log (sqrtRandomProduct X (N n) (1 / (n : ℝ) ^ 2) ω))) ξ =
          ∫ ω, (φ n) ^ (N n ω) ∂P := by
      intro n hn
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
      have hsqrt : Real.sqrt (1 / (n : ℝ) ^ 2) = 1 / (n : ℝ) := by
        rw [one_div, Real.sqrt_inv, Real.sqrt_sq hn_pos.le, one_div]
      have hlog_eq : (fun ω ↦ Real.log (sqrtRandomProduct X (N n) (1 / (n : ℝ) ^ 2) ω)) =
          (fun ω ↦ ∑ j ∈ Finset.range (N n ω), (Y j ω / (n : ℝ))) := by
        ext ω
        rw [log_sqrtRandomProduct hX.2.1, hsqrt]
        simp_rw [Y, div_eq_inv_mul, ← Finset.mul_sum]; ring
      have hYn : IsIIDSample (fun j ω ↦ Y j ω / (n : ℝ))
          ((ν.map Real.log).map (fun u ↦ u / (n : ℝ))) P := by
        rw [isIIDSample_iff]
        have hdiv_meas : Measurable (fun u : ℝ ↦ u / (n : ℝ)) := measurable_id.div_const _
        refine ⟨hY.iIndepFun.comp (fun _ u ↦ u / (n : ℝ)) (fun _ ↦ hdiv_meas),
          fun j ↦ (hY.measurable j).div_const _, fun j ↦ ?_⟩
        change Measure.map ((fun u : ℝ ↦ u / (n : ℝ)) ∘ Y j) P =
          Measure.map (fun u : ℝ ↦ u / (n : ℝ)) (ν.map Real.log)
        rw [← Measure.map_map hdiv_meas (hY.measurable j), hY.map_eq j]
      have hind_n : IndepFun (N n) (fun ω j ↦ Y j ω / (n : ℝ)) P := by
        have hcomp_fn : (fun ω j ↦ Y j ω / (n : ℝ)) =
            (fun f : ℕ → ℝ ↦ fun j ↦ Real.log (f j) / (n : ℝ)) ∘ (fun ω j ↦ X j ω) := rfl
        rw [hcomp_fn]
        exact (hN_indep n hn).comp measurable_id (Measurable.of_eval fun j ↦
          (Real.measurable_log.comp (measurable_pi_apply j)).div_const _)
      have hcf_div : charFun (P.map (fun ω ↦ Y 0 ω / (n : ℝ))) ξ = φ n := by
        dsimp [φ]
        rw [charFun_apply_real, charFun_apply_real,
          integral_map ((hY.measurable 0).div_const _).aemeasurable (by fun_prop),
          integral_map (hY.measurable 0).aemeasurable (by fun_prop)]
        congr 1 with ω; push_cast; field_simp [hn_pos.ne']
      rw [hlog_eq, charFun_map_randomSum hYn (hN_meas n hn) hind_n ξ, hcf_div]
    have h_diff_tend : Tendsto (fun n : ℕ ↦
        ‖(∫ ω, (φ n) ^ (N n ω) ∂P) - (∫ ω, (ψ n) ^ (N n ω) ∂P)‖) atTop (𝓝 0) := by
      have h_taylor := tendsto_sq_mul_norm_charFun_sub_exp (hY.measurable 0) hmean hσ hvar ξ
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h_taylor
        (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
      filter_upwards [eventually_ge_atTop 1] with n hn
      have hp0 : IsProbabilityMeasure (P.map (Y 0)) :=
        isProbabilityMeasure_map_of_measurable (hY.measurable 0)
      have hφ_le : ‖φ n‖ ≤ 1 := norm_charFun_le_one (ξ / (n : ℝ))
      have hψ_le : ‖ψ n‖ ≤ 1 := by
        dsimp [ψ]
        rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
        exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))
      have hint_pow : ∀ c : ℂ, ‖c‖ ≤ 1 → Integrable (fun ω ↦ c ^ (N n ω)) P := fun c hc ↦
        Integrable.of_bound ((hN_meas n hn).const_pow _).aestronglyMeasurable 1
          (ae_of_all _ fun ω ↦ by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) hc)
      rw [← integral_sub (hint_pow _ hφ_le) (hint_pow _ hψ_le)]
      calc
        ‖∫ ω, ((φ n) ^ (N n ω) - (ψ n) ^ (N n ω)) ∂P‖
          ≤ ∫ ω, ‖(φ n) ^ (N n ω) - (ψ n) ^ (N n ω)‖ ∂P := norm_integral_le_integral_norm _
        _ ≤ ∫ ω, (N n ω : ℝ) * ‖φ n - ψ n‖ ∂P :=
          integral_mono_of_nonneg (ae_of_all _ fun _ ↦ norm_nonneg _)
            ((hN_int n hn).mul_const _) (ae_of_all _ fun ω ↦
              norm_pow_sub_pow_le hφ_le hψ_le (N n ω))
        _ = (∫ ω, (N n ω : ℝ) ∂P) * ‖φ n - ψ n‖ := integral_mul_const _ _
        _ = (n : ℝ) ^ 2 * ‖φ n - ψ n‖ := by rw [hN_mean n hn]
    have h_psi_tend : Tendsto (fun n : ℕ ↦ ∫ ω, (ψ n) ^ (N n ω) ∂P)
        atTop (𝓝 (charFun (scaledHyperbolicSecantMeasure σ) ξ)) := by
      have h_lap_c := (Complex.continuous_ofReal.tendsto _).comp
        (HasChebyshevPGF.tendsto_laplace_sech hN_cheb ht)
      have h_lim_eq : ((1 / Real.cosh (Real.sqrt (2 * t)) : ℝ) : ℂ) =
          charFun (scaledHyperbolicSecantMeasure σ) ξ := by
        rw [charFun_scaledHyperbolicSecantMeasure hσ ξ]
        have hsq : 2 * t = (σ * ξ) ^ 2 := by dsimp [t]; ring
        rw [hsq, Real.sqrt_sq_eq_abs, Real.cosh_abs]
        push_cast; rfl
      rw [h_lim_eq] at h_lap_c
      refine h_lap_c.congr fun n ↦ ?_
      dsimp [Function.comp_def, ψ]
      have h_pow : ∀ ω : Ω, (((Real.exp (-(t / (n : ℝ) ^ 2)) : ℝ) : ℂ)) ^ (N n ω) =
          ((Real.exp (-t * (1 / (n : ℝ) ^ 2) * (N n ω : ℝ)) : ℝ) : ℂ) := fun ω ↦ by
        rw [← Complex.ofReal_pow, ← Real.exp_nat_mul]; congr 2; ring
      simp_rw [h_pow, integral_complex_ofReal]
    have h_int_tend : Tendsto (fun n : ℕ ↦ ∫ ω, (φ n) ^ (N n ω) ∂P)
        atTop (𝓝 (charFun (scaledHyperbolicSecantMeasure σ) ξ)) := by
      have h0 : Tendsto (fun n : ℕ ↦ (∫ ω, (φ n) ^ (N n ω) ∂P) - (∫ ω, (ψ n) ^ (N n ω) ∂P))
          atTop (𝓝 0) := tendsto_zero_iff_norm_tendsto_zero.mpr h_diff_tend
      have h_sum := h0.add h_psi_tend
      rw [zero_add] at h_sum
      exact h_sum.congr fun n ↦ sub_add_cancel _ _
    refine h_int_tend.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    exact (h_cond n hn).symm
  have hlog_meas : ∀ n : ℕ,
      AEMeasurable (fun ω ↦ Real.log (sqrtRandomProduct X (N n) (1 / (n : ℝ) ^ 2) ω)) P := by
    intro n
    have hlog_eq : (fun ω ↦ Real.log (sqrtRandomProduct X (N n) (1 / (n : ℝ) ^ 2) ω)) =
        (fun ω ↦ Real.sqrt (1 / (n : ℝ) ^ 2) * ∑ j ∈ Finset.range (N n ω), Y j ω) := by
      ext ω; exact log_sqrtRandomProduct hX.2.1 (N n) (1 / (n : ℝ) ^ 2) ω
    rw [hlog_eq]
    by_cases hn : 1 ≤ n
    · exact ((measurable_eval_nat (fun k ↦ Finset.measurable_sum _ fun j _ ↦ hY.measurable j)
        (hN_meas n hn)).const_mul _).aemeasurable
    · push Not at hn; interval_cases n; simp
  have htend_dist : TendstoInDistribution
      (fun n ω ↦ Real.log (sqrtRandomProduct X (N n) (1 / (n : ℝ) ^ 2) ω))
      atTop id (fun _ ↦ P) (scaledHyperbolicSecantMeasure σ) := by
    refine TendstoInDistribution.of_tendsto_charFun hlog_meas aemeasurable_id ?_
    simpa [Measure.map_id] using h_charFun
  have h_id_null : NullSingletonClass ((scaledHyperbolicSecantMeasure σ).map id) := by
    simpa [Measure.map_id] using nullSingletonClass_scaledHyperbolicSecantMeasure hσ
  have htend_cdf := tendsto_measureReal_randomProduct_lt_of_log_tendsto hX.2.1
    hlog_meas aemeasurable_id htend_dist hx
  have h_lim_val : (scaledHyperbolicSecantMeasure σ).real {u : ℝ | id u < Real.log x} =
      (2 / Real.pi) * Real.arctan (x ^ (Real.pi / (2 * σ))) := by
    change (scaledHyperbolicSecantMeasure σ).real (Set.Iio (Real.log x)) = _
    rw [scaledHyperbolicSecantMeasure_apply_Iio hσ (Real.log x), Real.rpow_def_of_pos hx]
    congr 2
    field_simp [hσ.ne']
  rwa [h_lim_val] at htend_cdf

end Theorem2_3

end Papers.arxiv_2301_09393

end
