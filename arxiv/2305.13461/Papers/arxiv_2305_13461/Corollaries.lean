module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jean Lelis, Diego Marques, Carlos Gustavo
   Moreira, Pavel Trojovský, "A Note On Transcendental Analytic Functions With Rational
   Coefficients Mapping $\mathbb{Q}$ Into Itself", arXiv:2305.13461,
   https://arxiv.org/abs/2305.13461. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_13461.MainTheorem

import PaperLib.Analysis.Analytic.TaylorHadamard
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Analysis.Analytic.Uniqueness

/-!
# Domain, Power-Series, Real-Exponent, and Witness Corollaries for `arXiv:2305.13461`

Additional corollaries and non-vacuity witnesses complementing the main transcendence obstruction
in `Papers.arxiv_2305_13461.MainTheorem` for `arXiv:2305.13461`, proved under standard Lean
axioms.

## Main declarations

* `not_transcendentalOn_of_nhds_of_isBigO_ratDen`: Generalizes
  `not_transcendentalOn_of_isBigO_ratDen` to arbitrary connected neighborhoods `Ω ∈ 𝓝 0` without
  requiring `IsOpen Ω`.
* `not_transcendentalOn_connectedComponent_of_isBigO_ratDen`: Applies the connected-domain
  obstruction to `connectedComponentIn (interior Ω) 0` for arbitrary neighborhoods `Ω ∈ 𝓝 0`.
* `not_transcendental_powerSeries_of_isBigO_ratDen`: Formal power series formulation for an
  arbitrary transcendental series `F : PowerSeries ℂ` matching `TauCeti.taylorSeries f 0`.
* `not_transcendentalEntire_of_rat_coeffs_of_isBigO_ratDen_real`: Real-exponent (`t > 0`)
  entire-function corollary via `Nat.ceil t`.
* `pow_witness_cor1`: Polynomial sharpness witness `f(z) = z ^ t` for `t : ℕ`, satisfying
  entireness, rational Taylor coefficients, `f(ℚ) ⊆ ℚ`, and `den(f(r)) = O(r.den ^ t)`.
-/

public section

namespace Papers.arxiv_2305_13461

open Filter Asymptotics
open scoped Topology

private lemma analyticAt_polyEval {c : Polynomial ℂ} {a : ℂ} :
    AnalyticAt ℂ c.eval a := by
  induction c using Polynomial.induction_on' with
  | add p q hp hq =>
      have heq : (p + q).eval = p.eval + q.eval := funext fun z ↦ Polynomial.eval_add
      rw [heq]
      exact hp.add hq
  | monomial n b =>
      have heq : (Polynomial.monomial n b).eval = fun z ↦ b * z ^ n := by
        ext z; simp [Polynomial.eval_monomial]
      rw [heq]
      exact analyticAt_const.mul (analyticAt_id.pow n)

private lemma analyticAt_polyRel_aux {f : ℂ → ℂ} {a : ℂ} (hf : AnalyticAt ℂ f a)
    (H : Polynomial (Polynomial ℂ)) :
    AnalyticAt ℂ (fun z ↦ (H.map (Polynomial.evalRingHom z)).eval (f z)) a := by
  induction H using Polynomial.induction_on' with
  | add p q hp hq =>
      have heq : (fun z ↦ ((p + q).map (Polynomial.evalRingHom z)).eval (f z)) =
          (fun z ↦ (p.map (Polynomial.evalRingHom z)).eval (f z)) +
          (fun z ↦ (q.map (Polynomial.evalRingHom z)).eval (f z)) := by
        ext z; simp [Polynomial.map_add, Polynomial.eval_add]
      rw [heq]
      exact hp.add hq
  | monomial n c =>
      have heq : (fun z ↦ ((Polynomial.monomial n c).map (Polynomial.evalRingHom z)).eval (f z)) =
          fun z ↦ c.eval z * f z ^ n := by
        ext z; simp [Polynomial.map_monomial, Polynomial.eval_monomial]
      rw [heq]
      exact analyticAt_polyEval.mul (hf.pow n)

/-- Connected-neighborhood transcendence obstruction without requiring `IsOpen Ω`. -/
theorem not_transcendentalOn_of_nhds_of_isBigO_ratDen {t : ℕ} (ht : 0 < t)
    {Ω : Set ℂ} (hΩ : Ω ∈ 𝓝 (0 : ℂ)) (hΩ_conn : IsPreconnected Ω)
    {f : ℂ → ℂ} (hf_an : AnalyticOnNhd ℂ f Ω) (hf_tr : IsTranscendentalOn f Ω)
    (hf_coeff : ∀ k ≤ t,
      PowerSeries.coeff k (TauCeti.taylorSeries f 0) ∈ Set.range ((↑) : ℚ → ℂ))
    (hf_rat : ∀ r : ℚ, (r : ℂ) ∈ Ω → f (r : ℂ) ∈ Set.range ((↑) : ℚ → ℂ))
    (hf_den : (fun r : {r : ℚ // (r : ℂ) ∈ Ω} ↦ (ratDenℂ (f (r.1 : ℂ)) : ℝ)) =O[
      Filter.atTop.comap (fun r : {r : ℚ // (r : ℂ) ∈ Ω} ↦ r.1.den)]
      (fun r : {r : ℚ // (r : ℂ) ∈ Ω} ↦ (r.1.den : ℝ) ^ ((t : ℝ) / 2))) :
    False := by
  have h0 : (0 : ℂ) ∈ Ω := mem_of_mem_nhds hΩ
  have hf_ts : Transcendental (Polynomial ℂ) (TauCeti.taylorSeries f 0) := by
    rw [transcendental_iff]
    intro H hH
    refine (isTranscendentalOn_iff f Ω).mp hf_tr H fun z hz ↦ ?_
    have hg_an : AnalyticOnNhd ℂ (fun w ↦ (H.map (Polynomial.evalRingHom w)).eval (f w)) Ω :=
      fun w hw ↦ analyticAt_polyRel_aux (hf_an w hw) H
    have hts : TauCeti.taylorSeries
        (fun w ↦ (H.map (Polynomial.evalRingHom w)).eval (f w)) 0 = 0 := by
      rw [← aeval_taylorSeries_eq_taylorSeries_polyRel H (hf_an 0 h0), hH]
    have h_ev0 : (fun w ↦ (H.map (Polynomial.evalRingHom w)).eval (f w)) =ᶠ[𝓝 0] 0 :=
      (analyticAt_polyRel_aux (hf_an 0 h0) H).taylorSeries_eq_zero_iff.mp hts
    have h_freq : ∃ᶠ w in 𝓝[≠] (0 : ℂ), (H.map (Polynomial.evalRingHom w)).eval (f w) = 0 :=
      (h_ev0.filter_mono nhdsWithin_le_nhds).frequently
    exact hg_an.eqOn_zero_of_preconnected_of_frequently_eq_zero hΩ_conn h0 h_freq hz
  exact not_transcendental_taylorSeries_of_isBigO_ratDen ht hΩ hf_an hf_ts hf_coeff hf_rat hf_den

/-- Connected-component transcendence obstruction for arbitrary neighborhoods `Ω ∈ 𝓝 0`. -/
theorem not_transcendentalOn_connectedComponent_of_isBigO_ratDen {t : ℕ} (ht : 0 < t)
    {Ω : Set ℂ} (hΩ : Ω ∈ 𝓝 (0 : ℂ))
    {f : ℂ → ℂ} (hf_an : AnalyticOnNhd ℂ f Ω)
    (hf_tr : IsTranscendentalOn f (connectedComponentIn (interior Ω) 0))
    (hf_coeff : ∀ k ≤ t,
      PowerSeries.coeff k (TauCeti.taylorSeries f 0) ∈ Set.range ((↑) : ℚ → ℂ))
    (hf_rat : ∀ r : ℚ, (r : ℂ) ∈ Ω → f (r : ℂ) ∈ Set.range ((↑) : ℚ → ℂ))
    (hf_den : (fun r : {r : ℚ // (r : ℂ) ∈ Ω} ↦ (ratDenℂ (f (r.1 : ℂ)) : ℝ)) =O[
      Filter.atTop.comap (fun r : {r : ℚ // (r : ℂ) ∈ Ω} ↦ r.1.den)]
      (fun r : {r : ℚ // (r : ℂ) ∈ Ω} ↦ (r.1.den : ℝ) ^ ((t : ℝ) / 2))) :
    False := by
  let U : Set ℂ := connectedComponentIn (interior Ω) 0
  have h0_int : (0 : ℂ) ∈ interior Ω := mem_interior_iff_mem_nhds.mpr hΩ
  have hU_sub : U ⊆ Ω := (connectedComponentIn_subset (interior Ω) 0).trans interior_subset
  have hU_open : IsOpen U := isOpen_interior.connectedComponentIn
  have hU_conn : IsPreconnected U := isPreconnected_connectedComponentIn
  have h0_U : (0 : ℂ) ∈ U := mem_connectedComponentIn h0_int
  have hf_an_U : AnalyticOnNhd ℂ f U := hf_an.mono hU_sub
  have hf_rat_U : ∀ r : ℚ, (r : ℂ) ∈ U → f (r : ℂ) ∈ Set.range ((↑) : ℚ → ℂ) :=
    fun r hr ↦ hf_rat r (hU_sub hr)
  let ι : {r : ℚ // (r : ℂ) ∈ U} → {r : ℚ // (r : ℂ) ∈ Ω} := fun r ↦ ⟨r.1, hU_sub r.2⟩
  have hι : Tendsto ι
      (Filter.atTop.comap (fun r : {r : ℚ // (r : ℂ) ∈ U} ↦ r.1.den))
      (Filter.atTop.comap (fun r : {r : ℚ // (r : ℂ) ∈ Ω} ↦ r.1.den)) :=
    tendsto_comap_iff.mpr tendsto_comap
  exact not_transcendentalOn_of_isBigO_ratDen ht hU_open hU_conn h0_U hf_an_U hf_tr hf_coeff
    hf_rat_U (hf_den.comp_tendsto hι)

/-- Formal power series formulation of the main transcendence obstruction. -/
theorem not_transcendental_powerSeries_of_isBigO_ratDen {t : ℕ} (ht : 0 < t)
    {Ω : Set ℂ} (hΩ : Ω ∈ 𝓝 (0 : ℂ)) {f : ℂ → ℂ} (hf_an : AnalyticOnNhd ℂ f Ω)
    (F : PowerSeries ℂ) (hF_tr : Transcendental (Polynomial ℂ) F)
    (hF_coeff : ∀ k ≤ t, PowerSeries.coeff k F ∈ Set.range ((↑) : ℚ → ℂ))
    (hf_ts : TauCeti.taylorSeries f 0 = F)
    (hf_rat : ∀ r : ℚ, (r : ℂ) ∈ Ω → f (r : ℂ) ∈ Set.range ((↑) : ℚ → ℂ))
    (hf_den : (fun r : {r : ℚ // (r : ℂ) ∈ Ω} ↦ (ratDenℂ (f (r.1 : ℂ)) : ℝ)) =O[
      Filter.atTop.comap (fun r : {r : ℚ // (r : ℂ) ∈ Ω} ↦ r.1.den)]
      (fun r : {r : ℚ // (r : ℂ) ∈ Ω} ↦ (r.1.den : ℝ) ^ ((t : ℝ) / 2))) :
    False := by
  rw [← hf_ts] at hF_tr hF_coeff
  exact not_transcendental_taylorSeries_of_isBigO_ratDen ht hΩ hf_an hF_tr hF_coeff hf_rat hf_den

/-- Real-exponent (`t > 0`) entire-function transcendence obstruction via `Nat.ceil t`. -/
theorem not_transcendentalEntire_of_rat_coeffs_of_isBigO_ratDen_real {t : ℝ} (ht : 0 < t)
    {f : ℂ → ℂ} (hf_tr : Complex.IsTranscendentalEntire f)
    (hf_coeff : ∀ k : ℕ,
      PowerSeries.coeff k (TauCeti.taylorSeries f 0) ∈ Set.range ((↑) : ℚ → ℂ))
    (hf_rat : ∀ r : ℚ, f (r : ℂ) ∈ Set.range ((↑) : ℚ → ℂ))
    (hf_den : (fun r : ℚ ↦ (ratDenℂ (f (r : ℂ)) : ℝ)) =O[Filter.atTop.comap Rat.den]
      (fun r : ℚ ↦ (r.den : ℝ) ^ t)) :
    False := by
  let n : ℕ := Nat.ceil t
  have hn_pos : 0 < n := Nat.ceil_pos.mpr ht
  have ht_le : t ≤ (n : ℝ) := Nat.le_ceil t
  have hpow_O : (fun r : ℚ ↦ (r.den : ℝ) ^ t) =O[Filter.atTop.comap Rat.den]
      (fun r : ℚ ↦ (r.den : ℝ) ^ (n : ℝ)) := by
    refine Asymptotics.IsBigO.of_bound 1 (Filter.Eventually.of_forall fun r ↦ ?_)
    have hr1 : (1 : ℝ) ≤ (r.den : ℝ) := by exact_mod_cast r.pos
    have hle : (r.den : ℝ) ^ t ≤ (r.den : ℝ) ^ (n : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hr1 ht_le
    rw [one_mul, Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
    exact hle
  exact not_transcendentalEntire_of_rat_coeffs_of_isBigO_ratDen hn_pos hf_tr hf_coeff hf_rat
    (hf_den.trans hpow_O)

/-- Polynomial witness `f(z) = z ^ t` for `t : ℕ`, showing sharpness of the transcendence
hypothesis in the entire-function denominator-growth obstruction. -/
theorem pow_witness_cor1 (t : ℕ) :
    let f : ℂ → ℂ := fun z ↦ z ^ t
    Differentiable ℂ f ∧
    (∀ k : ℕ, PowerSeries.coeff k (TauCeti.taylorSeries f 0) ∈ Set.range ((↑) : ℚ → ℂ)) ∧
    (∀ r : ℚ, f (r : ℂ) ∈ Set.range ((↑) : ℚ → ℂ)) ∧
    ((fun r : ℚ ↦ (ratDenℂ (f (r : ℂ)) : ℝ)) =O[Filter.atTop.comap Rat.den]
      (fun r : ℚ ↦ (r.den : ℝ) ^ (t : ℝ))) := by
  intro f
  refine ⟨fun z ↦ (analyticAt_id.pow t).differentiableAt, ?_, ?_, ?_⟩
  · intro k
    have hid : f = (fun z : ℂ ↦ z - 0) ^ t := by ext z; simp [f]
    rw [hid, TauCeti.taylorSeries_pow (analyticAt_id.sub analyticAt_const) t,
      TauCeti.taylorSeries_sub_const, PowerSeries.coeff_X_pow]
    split_ifs
    · exact ⟨1, by simp⟩
    · exact ⟨0, by simp⟩
  · intro r
    exact ⟨r ^ t, by simp [f]⟩
  · refine Asymptotics.IsBigO.of_bound 1 (Filter.Eventually.of_forall fun r ↦ ?_)
    have hfr : f (r : ℂ) = ((r ^ t : ℚ) : ℂ) := by simp [f]
    rw [hfr, ratDenℂ_ratCast, one_mul, Real.norm_of_nonneg (Nat.cast_nonneg _),
      Real.norm_of_nonneg (by positivity), Real.rpow_natCast]
    have hdvd : ((r ^ t).den : ℤ) ∣ ((r.den ^ t : ℕ) : ℤ) := by
      have hdiv : r ^ t = (((r.num ^ t : ℤ) : ℚ) / (((r.den ^ t : ℕ) : ℤ) : ℚ)) := by
        conv_lhs => rw [← Rat.num_div_den r]
        rw [div_pow]
        push_cast
        rfl
      simpa [hdiv, Rat.divInt_eq_div] using Rat.den_dvd (r.num ^ t) (r.den ^ t : ℕ)
    have hle_nat : (r ^ t).den ≤ r.den ^ t := by
      exact_mod_cast Int.le_of_dvd (by positivity) hdvd
    exact_mod_cast hle_nat

end Papers.arxiv_2305_13461
