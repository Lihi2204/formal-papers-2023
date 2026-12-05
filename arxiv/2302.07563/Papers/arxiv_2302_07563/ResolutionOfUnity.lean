module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nick Laskin, "Stretched Coherent States",
   arXiv:2302.07563 (v1), https://arxiv.org/abs/2302.07563v1. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2302_07563.Defs
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Klauder Covering-Space Resolution of Unity (`arXiv:2302.07563v1`, §3.1)

Formalizes Klauder's covering-space resolution of unity for stretched coherent states from
Section 3.1 (`eq8.4`–`eq8.11`) of Nick Laskin, *Stretched Coherent States* (`arXiv:2302.07563v1`)
under standard Lean axioms:
* `tendsto_cesaro_exp_mul_sub` (`eq8.5`): Cesàro angular orthogonality on `[-Φ, Φ]`.
* `integral_coveringWeight_moment` (`eq8.7a`, `eq8.9a`): radial moment identity for
  `coveringWeight σ (r ^ 2)`.
* `hasSum_inner_numberState_smul`, `tsum_inner_numberState_mul` (`eq8.8`): number-basis
  completeness on `SymFock ℂ`.
* `coveringResolutionForm`, `coveringResolutionForm_integrableOn`,
  `coveringResolutionForm_eq_iterated`, `coveringResolutionForm_numberState`,
  `tendsto_coveringResolutionForm` (`eq8.4`, `eq8.6`, `eq8.11`): full-space covering-space
  resolution of unity for all `φ, ψ : SymFock ℂ` and `0 < σ`.

## Main declarations

* `Papers.arxiv_2302_07563.tendsto_cesaro_exp_mul_sub`
* `Papers.arxiv_2302_07563.integral_coveringWeight_moment`
* `Papers.arxiv_2302_07563.hasSum_inner_numberState_smul`,
  `Papers.arxiv_2302_07563.tsum_inner_numberState_mul`
* `Papers.arxiv_2302_07563.coveringResolutionForm`,
  `Papers.arxiv_2302_07563.coveringResolutionForm_integrableOn`,
  `Papers.arxiv_2302_07563.coveringResolutionForm_numberState`,
  `Papers.arxiv_2302_07563.tendsto_coveringResolutionForm`

## Source correspondence

* Section 3.1 (`eq8.4`, `eq8.5`, `eq8.6`, `eq8.7a`, `eq8.8`, `eq8.9a`, `eq8.11`) of
  `N_Laskin_Stretched_Coherent_States_20230215.tex` (`arXiv:2302.07563v1`).

## Formalization Notes

None for the covering-space formulation formalized here.
-/

public section

noncomputable section

open Complex Filter MeasureTheory PaperLib.SymmetricFock Set Submodule SymmetricFock
open scoped ComplexConjugate ENNReal InnerProductSpace Topology

namespace Papers.arxiv_2302_07563

/-! ### 1. Cesàro Angular Orthogonality (`eq8.5`) and Weight Moments (`eq8.7a`, `eq8.9a`) -/

private theorem intervalIntegral_exp_mul_I_ne_zero {c : ℝ} (hc : c ≠ 0) (a b : ℝ) :
    ∫ θ in a..b, Complex.exp (Complex.I * (c : ℂ) * (θ : ℂ)) =
      (Complex.exp (Complex.I * (c : ℂ) * (b : ℂ)) -
        Complex.exp (Complex.I * (c : ℂ) * (a : ℂ))) / (Complex.I * (c : ℂ)) := by
  have hne : Complex.I * (c : ℂ) ≠ 0 :=
    mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr hc)
  let F : ℝ → ℂ := fun θ ↦ Complex.exp (Complex.I * (c : ℂ) * (θ : ℂ)) / (Complex.I * (c : ℂ))
  have hderiv : ∀ θ ∈ Set.uIcc a b,
      HasDerivAt F (Complex.exp (Complex.I * (c : ℂ) * (θ : ℂ))) θ := by
    intro θ _
    have h1 : HasDerivAt (fun x : ℝ ↦ (x : ℂ)) (1 : ℂ) θ := Complex.ofRealCLM.hasDerivAt
    have h2 : HasDerivAt (fun x : ℝ ↦ Complex.I * (c : ℂ) * (x : ℂ)) (Complex.I * (c : ℂ)) θ := by
      simpa using h1.const_mul (Complex.I * (c : ℂ))
    have h3 : HasDerivAt (fun x : ℝ ↦ Complex.exp (Complex.I * (c : ℂ) * (x : ℂ)))
        (Complex.exp (Complex.I * (c : ℂ) * (θ : ℂ)) * (Complex.I * (c : ℂ))) θ :=
      (Complex.hasDerivAt_exp _).comp θ h2
    simpa [F, mul_div_cancel_right₀ _ hne] using h3.div_const (Complex.I * (c : ℂ))
  have hint : IntervalIntegrable (fun θ : ℝ ↦ Complex.exp (Complex.I * (c : ℂ) * (θ : ℂ)))
      volume a b :=
    (Continuous.cexp (continuous_const.mul Complex.continuous_ofReal)).intervalIntegrable a b
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint, sub_div]

private theorem intervalIntegral_exp_mul_I_period {σ : ℝ} (hσ : σ ≠ 0) (n m : ℕ) (a : ℝ) :
    ∫ θ in a..(a + 2 * Real.pi / σ),
      Complex.exp (Complex.I * (σ : ℂ) * ((n : ℂ) - m) * (θ : ℂ)) =
      if m = n then ((2 * Real.pi / σ : ℝ) : ℂ) else 0 := by
  by_cases hmn : m = n
  · subst hmn
    simp only [↓reduceIte, sub_self, mul_zero, zero_mul, Complex.exp_zero]
    rw [intervalIntegral.integral_const, add_sub_cancel_left, Complex.real_smul, mul_one]
  · rw [ite_eq_right_iff.mpr (fun h ↦ (hmn h).elim)]
    let c : ℝ := σ * ((n : ℝ) - m)
    have hc : c ≠ 0 := mul_ne_zero hσ (sub_ne_zero.mpr (by exact_mod_cast Ne.symm hmn))
    have hfun : (fun θ : ℝ ↦ Complex.exp (Complex.I * (σ : ℂ) * ((n : ℂ) - m) * (θ : ℂ))) =
        fun θ : ℝ ↦ Complex.exp (Complex.I * (c : ℂ) * (θ : ℂ)) := by
      ext θ; congr 1; simp only [c]; push_cast; ring
    rw [hfun, intervalIntegral_exp_mul_I_ne_zero hc]
    have hper : Complex.exp (Complex.I * (c : ℂ) * ((a + 2 * Real.pi / σ : ℝ) : ℂ)) =
        Complex.exp (Complex.I * (c : ℂ) * (a : ℂ)) := by
      have hexp : Complex.I * (c : ℂ) * ((a + 2 * Real.pi / σ : ℝ) : ℂ) =
          Complex.I * (c : ℂ) * (a : ℂ) +
            (((n : ℤ) - m : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
        simp only [c]; push_cast; field_simp [hσ]
      rw [hexp, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
    rw [hper, sub_self, zero_div]

/-- Cesàro angular orthogonality limit (`eq8.5`). -/
theorem tendsto_cesaro_exp_mul_sub {σ : ℝ} (hσ : 0 < σ) (m n : ℕ) :
    Tendsto
      (fun Φ : ℝ ↦
        ((1 / (2 * Φ) : ℝ) : ℂ) *
          ∫ φ in (-Φ)..Φ, Complex.exp (Complex.I * (σ : ℂ) * ((n : ℂ) - m) * (φ : ℂ)))
      atTop (𝓝 (if m = n then 1 else 0)) := by
  by_cases hmn : m = n
  · subst hmn
    simp only [↓reduceIte, sub_self, mul_zero, zero_mul, Complex.exp_zero]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with Φ hΦ
    have hΦne : (Φ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hΦ.ne'
    rw [intervalIntegral.integral_const, sub_neg_eq_add, Complex.real_smul, mul_one]
    push_cast; field_simp [hΦne]; ring
  · rw [ite_eq_right_iff.mpr (fun h ↦ (hmn h).elim)]
    rw [tendsto_zero_iff_norm_tendsto_zero]
    let c : ℝ := σ * ((n : ℝ) - m)
    have hc : c ≠ 0 := mul_ne_zero hσ.ne' (sub_ne_zero.mpr (by exact_mod_cast Ne.symm hmn))
    have hcpos : 0 < |c| := abs_pos.mpr hc
    have hfun : (fun φ : ℝ ↦ Complex.exp (Complex.I * (σ : ℂ) * ((n : ℂ) - m) * (φ : ℂ))) =
        fun φ : ℝ ↦ Complex.exp (Complex.I * (c : ℂ) * (φ : ℂ)) := by
      ext φ; congr 1; simp only [c]; push_cast; ring
    have ht : Tendsto (fun Φ : ℝ ↦ (|c| * Φ)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_id.const_mul_atTop hcpos)
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ ht
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with Φ hΦ
    rw [hfun, intervalIntegral_exp_mul_I_ne_zero hc, norm_mul, norm_div, Complex.norm_real,
      Real.norm_of_nonneg (by positivity)]
    have hnorm1 : ∀ x : ℝ, ‖Complex.exp (Complex.I * (c : ℂ) * (x : ℂ))‖ = 1 := fun x ↦ by
      rw [show Complex.I * (c : ℂ) * (x : ℂ) = ((c * x : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.norm_exp_ofReal_mul_I]
    have hsub : ‖Complex.exp (Complex.I * (c : ℂ) * (Φ : ℂ)) -
        Complex.exp (Complex.I * (c : ℂ) * ((-Φ : ℝ) : ℂ))‖ ≤ 2 := by
      calc
        ‖Complex.exp (Complex.I * (c : ℂ) * (Φ : ℂ)) -
            Complex.exp (Complex.I * (c : ℂ) * ((-Φ : ℝ) : ℂ))‖
          ≤ ‖Complex.exp (Complex.I * (c : ℂ) * (Φ : ℂ))‖ +
              ‖Complex.exp (Complex.I * (c : ℂ) * ((-Φ : ℝ) : ℂ))‖ := norm_sub_le _ _
        _ = 2 := by rw [hnorm1 Φ, hnorm1 (-Φ)]; norm_num
    have hden : ‖Complex.I * (c : ℂ)‖ = |c| := by
      rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
    calc
      1 / (2 * Φ) * (‖Complex.exp (Complex.I * (c : ℂ) * (Φ : ℂ)) -
          Complex.exp (Complex.I * (c : ℂ) * ((-Φ : ℝ) : ℂ))‖ / ‖Complex.I * (c : ℂ)‖)
        ≤ 1 / (2 * Φ) * (2 / |c|) := by rw [hden]; gcongr
      _ = (|c| * Φ)⁻¹ := by field_simp [hΦ.ne', hcpos.ne']

private theorem integrableOn_Ioi_rpow_mul_exp_neg_rpow {p q : ℝ} (hp : 0 < p) (hq : -1 < q) :
    IntegrableOn (fun r : ℝ ↦ r ^ q * Real.exp (-r ^ p)) (Set.Ioi 0) := by
  let s : ℝ := (q + 1) / p
  have hs : 0 < s := div_pos (by linarith) hp
  have hGamma : IntegrableOn (fun u : ℝ ↦ Real.exp (-u) * u ^ (s - 1)) (Set.Ioi 0) :=
    Real.GammaIntegral_convergent hs
  have him : (fun r : ℝ ↦ r ^ p) '' Set.Ioi 0 = Set.Ioi 0 := by
    ext u; simp only [Set.mem_image, Set.mem_Ioi]; constructor
    · rintro ⟨r, hr, rfl⟩; exact Real.rpow_pos_of_pos hr p
    · intro hu
      exact ⟨u ^ (1 / p), Real.rpow_pos_of_pos hu _,
        by rw [← Real.rpow_mul hu.le, one_div_mul_cancel hp.ne', Real.rpow_one]⟩
  rw [← him] at hGamma
  have hderiv : ∀ r ∈ Set.Ioi (0 : ℝ),
      HasDerivWithinAt (fun x : ℝ ↦ x ^ p) (p * r ^ (p - 1)) (Set.Ioi 0) r :=
    fun r hr ↦ (Real.hasDerivAt_rpow_const (Or.inl (mem_Ioi.mp hr).ne')).hasDerivWithinAt
  have hinj : Set.InjOn (fun x : ℝ ↦ x ^ p) (Set.Ioi 0) :=
    (Real.rpow_left_injOn hp.ne').mono fun _ hx ↦ (mem_Ioi.mp hx).le
  have hpull :=
    (integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioi hderiv hinj
      (fun u : ℝ ↦ Real.exp (-u) * u ^ (s - 1))).mp hGamma
  have hcongr :
      IntegrableOn (fun r : ℝ ↦ p * (r ^ q * Real.exp (-r ^ p))) (Set.Ioi 0) := by
    refine IntegrableOn.congr_fun hpull (fun r hr ↦ ?_) measurableSet_Ioi
    have hr0 : 0 < r := mem_Ioi.mp hr
    rw [smul_eq_mul, abs_of_pos (mul_pos hp (Real.rpow_pos_of_pos hr0 _)),
      ← Real.rpow_mul hr0.le]
    have hexp : p - 1 + p * (s - 1) = q := by
      dsimp only [s]; field_simp [hp.ne']; ring
    calc
      p * r ^ (p - 1) * (Real.exp (-r ^ p) * r ^ (p * (s - 1)))
        = p * ((r ^ (p - 1) * r ^ (p * (s - 1))) * Real.exp (-r ^ p)) := by ring
      _ = p * (r ^ q * Real.exp (-r ^ p)) := by rw [← Real.rpow_add hr0, hexp]
  exact IntegrableOn.congr_fun (hcongr.const_mul p⁻¹)
    (fun r _ ↦ by rw [← mul_assoc, inv_mul_cancel₀ hp.ne', one_mul])
    measurableSet_Ioi

/-- Integrability of radial moments against `coveringWeight σ (r ^ 2)` on `Ioi 0`. -/
theorem integrableOn_coveringWeight_moment {σ : ℝ} (hσ : 0 < σ) (n m : ℕ) :
    IntegrableOn
      (fun r : ℝ ↦
        r ^ (((n + m : ℕ) : ℝ) * σ + 1) * coveringWeight σ (r ^ 2) * Real.exp (-r ^ (2 * σ)))
      (Set.Ioi 0) := by
  have h2σ : 0 < 2 * σ := by positivity
  have hq : -1 < ((n + m : ℕ) : ℝ) * σ + 2 * σ - 1 := by
    have hnn : (0 : ℝ) ≤ ((n + m : ℕ) : ℝ) * σ := by positivity
    linarith
  have hi := (integrableOn_Ioi_rpow_mul_exp_neg_rpow h2σ hq).const_mul (2 * σ)
  refine IntegrableOn.congr_fun hi (fun r hr ↦ ?_) measurableSet_Ioi
  have hr0 : 0 < r := mem_Ioi.mp hr
  rw [coveringWeight_def, ← Real.rpow_two, ← Real.rpow_mul hr0.le]
  calc
    2 * σ * (r ^ (((n + m : ℕ) : ℝ) * σ + 2 * σ - 1) * Real.exp (-r ^ (2 * σ)))
      = 2 * σ * ((r ^ (((n + m : ℕ) : ℝ) * σ + 1) * r ^ (2 * (σ - 1))) *
          Real.exp (-r ^ (2 * σ))) := by
        rw [← Real.rpow_add hr0]
        congr 3; ring
    _ = r ^ (((n + m : ℕ) : ℝ) * σ + 1) * (2 * σ * r ^ (2 * (σ - 1))) *
          Real.exp (-r ^ (2 * σ)) := by ring

/-- Radial weight-moment identity `(n!)⁻¹ * ∫_0^∞ r^{2nσ+1} W_σ(r²) e^{-r^{2σ}} dr = 1`
(`eq8.7a`, `eq8.9a`). -/
theorem integral_coveringWeight_moment {σ : ℝ} (hσ : 0 < σ) (n : ℕ) :
    (n.factorial : ℝ)⁻¹ *
      ∫ r in Set.Ioi (0 : ℝ),
        r ^ (2 * (n : ℝ) * σ + 1) * coveringWeight σ (r ^ 2) * Real.exp (-r ^ (2 * σ)) = 1 := by
  have h2σ : 0 < 2 * σ := by positivity
  have hq : -1 < 2 * ((n : ℝ) + 1) * σ - 1 := by
    have hpos : 0 < ((n : ℝ) + 1) * σ := by positivity
    linarith
  have heq :
      ∫ r in Set.Ioi (0 : ℝ),
        r ^ (2 * (n : ℝ) * σ + 1) * coveringWeight σ (r ^ 2) * Real.exp (-r ^ (2 * σ)) =
      (2 * σ) * ∫ r in Set.Ioi (0 : ℝ),
        r ^ (2 * ((n : ℝ) + 1) * σ - 1) * Real.exp (-r ^ (2 * σ)) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun r hr ↦ ?_
    have hr0 : 0 < r := mem_Ioi.mp hr
    rw [coveringWeight_def, ← Real.rpow_two, ← Real.rpow_mul hr0.le]
    calc
      r ^ (2 * (n : ℝ) * σ + 1) * (2 * σ * r ^ (2 * (σ - 1))) * Real.exp (-r ^ (2 * σ))
        = 2 * σ * ((r ^ (2 * (n : ℝ) * σ + 1) * r ^ (2 * (σ - 1))) *
            Real.exp (-r ^ (2 * σ))) := by ring
      _ = 2 * σ * (r ^ (2 * ((n : ℝ) + 1) * σ - 1) * Real.exp (-r ^ (2 * σ))) := by
        rw [← Real.rpow_add hr0]
        congr 3; ring
  rw [heq, integral_rpow_mul_exp_neg_rpow h2σ hq]
  have harg : (2 * ((n : ℝ) + 1) * σ - 1 + 1) / (2 * σ) = (n : ℝ) + 1 := by
    field_simp [hσ.ne']; ring
  rw [harg, Real.Gamma_nat_eq_factorial]
  have hnfac : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
  field_simp [hσ.ne', hnfac]

/-- Completeness of the Fock number basis (`eq8.8`, vector form). -/
theorem hasSum_inner_numberState_smul (ψ : SymFock ℂ) :
    HasSum (fun n : ℕ ↦ ⟪numberState n, ψ⟫_ℂ • numberState n) ψ := by
  simpa only [numberState_def] using hasSum_fockNumberVec ψ

/-- Completeness of the Fock number basis (`eq8.8`, sesquilinear form). -/
theorem hasSum_inner_numberState_mul (φ ψ : SymFock ℂ) :
    HasSum (fun n : ℕ ↦ ⟪φ, numberState n⟫_ℂ * ⟪numberState n, ψ⟫_ℂ) ⟪φ, ψ⟫_ℂ := by
  have hs := (innerSL ℂ φ).hasSum (hasSum_inner_numberState_smul ψ)
  refine hs.congr_fun fun n ↦ ?_
  change _ = ⟪φ, ⟪numberState n, ψ⟫_ℂ • numberState n⟫_ℂ
  rw [inner_smul_right, mul_comm]

/-- Completeness identity `∑' n, ⟨φ | n⟩ ⟨n | ψ⟩ = ⟨φ | ψ⟩` (`eq8.8`). -/
theorem tsum_inner_numberState_mul (φ ψ : SymFock ℂ) :
    ∑' n : ℕ, ⟪φ, numberState n⟫_ℂ * ⟪numberState n, ψ⟫_ℂ = ⟪φ, ψ⟫_ℂ :=
  (hasSum_inner_numberState_mul φ ψ).tsum_eq

/-! ### 2. Klauder Covering-Space Resolution of Unity (`eq8.4`, `eq8.6`, `eq8.11`) -/

/-- Covering-space sesquilinear resolution-of-unity integral over `(0, ∞) × (-Φ, Φ)`. -/
def coveringResolutionForm (σ Φ : ℝ) (φ ψ : SymFock ℂ) : ℂ :=
  ((1 / (2 * Φ) : ℝ) : ℂ) *
    ∫ p in Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (-Φ) Φ,
      ((p.1 * coveringWeight σ (p.1 ^ 2) : ℝ) : ℂ) *
        (⟪φ, coveringCoherentState σ p.1 p.2⟫_ℂ *
          ⟪coveringCoherentState σ p.1 p.2, ψ⟫_ℂ)

/-- Unfolding lemma for `coveringResolutionForm`. -/
theorem coveringResolutionForm_def (σ Φ : ℝ) (φ ψ : SymFock ℂ) :
    coveringResolutionForm σ Φ φ ψ =
      ((1 / (2 * Φ) : ℝ) : ℂ) *
        ∫ p in Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (-Φ) Φ,
          ((p.1 * coveringWeight σ (p.1 ^ 2) : ℝ) : ℂ) *
            (⟪φ, coveringCoherentState σ p.1 p.2⟫_ℂ *
              ⟪coveringCoherentState σ p.1 p.2, ψ⟫_ℂ) := by
  rfl

@[simp]
theorem coveringResolutionForm_zero_left (σ Φ : ℝ) (ψ : SymFock ℂ) :
    coveringResolutionForm σ Φ 0 ψ = 0 := by
  simp [coveringResolutionForm_def]

@[simp]
theorem coveringResolutionForm_zero_right (σ Φ : ℝ) (φ : SymFock ℂ) :
    coveringResolutionForm σ Φ φ 0 = 0 := by
  simp [coveringResolutionForm_def]

private theorem inner_fockNumberVec_expVec_cov (n : ℕ) (z : ℂ) :
    ⟪fockNumberVec n, expVec z⟫_ℂ = z ^ n / ((Real.sqrt (n.factorial : ℝ) : ℝ) : ℂ) := by
  rw [fockNumberVec_def, inner_sectorIncl_left, expVec_apply, inner_smul_right, inner_symPow]
  simp only [RCLike.inner_apply, map_one, mul_one, Complex.ofReal_inv]
  ring

private theorem inner_numberState_coveringCoherentState {σ r : ℝ} (hr : 0 ≤ r) (θ : ℝ) (n : ℕ) :
    ⟪numberState n, coveringCoherentState σ r θ⟫_ℂ =
      Complex.exp (-((r ^ (2 * σ) : ℝ) : ℂ) / 2) *
        ((((r ^ ((n : ℝ) * σ) : ℝ) : ℂ) *
            Complex.exp (Complex.I * (((n : ℝ) * σ * θ : ℝ) : ℂ))) /
          ((Real.sqrt (n.factorial : ℝ) : ℝ) : ℂ)) := by
  have hrpow : (r ^ σ) ^ n = r ^ ((n : ℝ) * σ) := by
    rw [← Real.rpow_natCast (r ^ σ) n, ← Real.rpow_mul hr, mul_comm σ (n : ℝ)]
  have hr2 : (r ^ σ) ^ 2 = r ^ (2 * σ) := by
    rw [← Real.rpow_two, ← Real.rpow_mul hr]; congr 1; ring
  rw [numberState_def, coveringCoherentState_def, coherentState_def, inner_smul_right,
    inner_fockNumberVec_expVec_cov, norm_coveringParam hr θ, hr2, coveringParam_def, mul_pow,
    ← Complex.ofReal_pow, hrpow, ← Complex.exp_nat_mul]
  congr 4; push_cast; ring

private theorem summable_rpow_div_sqrt_factorial (x : ℝ) (hx : 0 ≤ x) :
    Summable (fun n : ℕ ↦ x ^ n / Real.sqrt (n.factorial : ℝ)) := by
  have ht : Tendsto (fun n : ℕ ↦ ((2 * x) ^ 2) ^ n / (n.factorial : ℝ)) cofinite (𝓝 0) :=
    (Real.summable_pow_div_factorial ((2 * x) ^ 2)).tendsto_cofinite_zero
  rw [Nat.cofinite_eq_atTop] at ht
  obtain ⟨N, hN⟩ := eventually_atTop.mp (ht.eventually_le_const zero_lt_one)
  rw [← summable_nat_add_iff N]
  have hgeom : Summable (fun n : ℕ ↦ ((2 : ℝ)⁻¹) ^ (n + N)) :=
    (summable_geometric_of_lt_one (by positivity) (by norm_num)).comp_injective
      (fun _ _ h ↦ by omega)
  refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun n ↦ ?_) hgeom
  have hn := hN (n + N) (Nat.le_add_left N n)
  have hsqrt : (2 * x) ^ (n + N) / Real.sqrt ((n + N).factorial : ℝ) ≤ 1 := by
    have hsq : ((2 * x) ^ (n + N) / Real.sqrt ((n + N).factorial : ℝ)) ^ 2 =
        ((2 * x) ^ 2) ^ (n + N) / ((n + N).factorial : ℝ) := by
      rw [div_pow, ← pow_mul, mul_comm (n + N) 2, pow_mul, Real.sq_sqrt (Nat.cast_nonneg _)]
    have hle1 : ((2 * x) ^ (n + N) / Real.sqrt ((n + N).factorial : ℝ)) ^ 2 ≤ 1 ^ 2 := by
      simpa [hsq] using hn
    exact le_of_pow_le_pow_left₀ two_ne_zero zero_le_one hle1
  calc
    x ^ (n + N) / Real.sqrt ((n + N).factorial : ℝ)
      = ((2 : ℝ)⁻¹) ^ (n + N) * ((2 * x) ^ (n + N) / Real.sqrt ((n + N).factorial : ℝ)) := by
        rw [mul_pow, mul_div_assoc', ← mul_assoc, ← mul_pow, inv_mul_cancel₀ two_ne_zero, one_pow,
          one_mul]
    _ ≤ ((2 : ℝ)⁻¹) ^ (n + N) * 1 := by gcongr
    _ = ((2 : ℝ)⁻¹) ^ (n + N) := mul_one _

private theorem hasSum_inner_coveringCoherentState_right {σ r : ℝ} (hr : 0 ≤ r) (θ : ℝ)
    (ψ : SymFock ℂ) :
    HasSum
      (fun n : ℕ ↦
        ((Real.exp (-r ^ (2 * σ) / 2) * r ^ ((n : ℝ) * σ) /
            Real.sqrt (n.factorial : ℝ) : ℝ) : ℂ) *
          ⟪numberState n, ψ⟫_ℂ *
          Complex.exp (-Complex.I * (((n : ℝ) * σ * θ : ℝ) : ℂ)))
      ⟪coveringCoherentState σ r θ, ψ⟫_ℂ := by
  have hs := (innerSL ℂ (coveringCoherentState σ r θ)).hasSum (hasSum_inner_numberState_smul ψ)
  refine hs.congr_fun fun n ↦ ?_
  change _ = ⟪coveringCoherentState σ r θ, ⟪numberState n, ψ⟫_ℂ • numberState n⟫_ℂ
  rw [inner_smul_right, ← inner_conj_symm (coveringCoherentState σ r θ) (numberState n),
    inner_numberState_coveringCoherentState hr θ n,
    map_mul, map_div₀, Complex.conj_ofReal, ← Complex.exp_conj, map_mul, Complex.conj_ofReal,
    ← Complex.exp_conj]
  simp only [map_div₀, map_neg, Complex.conj_ofReal, map_ofNat, map_mul, Complex.conj_I]
  rw [show -((r ^ (2 * σ) : ℝ) : ℂ) / 2 = (((-r ^ (2 * σ) / 2 : ℝ)) : ℂ) by push_cast; ring,
    ← Complex.ofReal_exp]
  push_cast; ring

private theorem integral_Ico_norm_sq_inner_coveringCoherentState {σ r : ℝ} (hσ : 0 < σ)
    (hr : 0 < r) (a : ℝ) (ψ : SymFock ℂ) :
    ∫ θ in Set.Ico a (a + 2 * Real.pi / σ), ‖⟪coveringCoherentState σ r θ, ψ⟫_ℂ‖ ^ 2 =
      (2 * Real.pi / σ) *
        ∑' n : ℕ,
          (Real.exp (-r ^ (2 * σ)) * r ^ (2 * (n : ℝ) * σ) / (n.factorial : ℝ)) *
            ‖⟪numberState n, ψ⟫_ℂ‖ ^ 2 := by
  let L : ℝ := 2 * Real.pi / σ
  let c : ℕ → ℂ := fun n ↦
    ((Real.exp (-r ^ (2 * σ) / 2) * r ^ ((n : ℝ) * σ) /
        Real.sqrt (n.factorial : ℝ) : ℝ) : ℂ) * ⟪numberState n, ψ⟫_ℂ
  let S : ℕ → ℝ → ℂ := fun N θ ↦
    ∑ n ∈ Finset.range N, c n * Complex.exp (-Complex.I * (((n : ℝ) * σ * θ : ℝ) : ℂ))
  have hL : 0 < L := by positivity
  have hc_sum : Summable fun n : ℕ ↦ ‖c n‖ := by
    have hs := (summable_rpow_div_sqrt_factorial (r ^ σ) (Real.rpow_nonneg hr.le _)).mul_left
      (Real.exp (-r ^ (2 * σ) / 2) * ‖ψ‖)
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) hs
    have hnorm : ‖⟪numberState n, ψ⟫_ℂ‖ ≤ ‖ψ‖ := by
      simpa only [norm_numberState, one_mul] using norm_inner_le_norm (numberState n) ψ
    have hrn : r ^ ((n : ℝ) * σ) = (r ^ σ) ^ n := by
      rw [← Real.rpow_natCast (r ^ σ) n, ← Real.rpow_mul hr.le, mul_comm σ (n : ℝ)]
    have hcn : ‖c n‖ =
        (Real.exp (-r ^ (2 * σ) / 2) * r ^ ((n : ℝ) * σ) / Real.sqrt (n.factorial : ℝ)) *
          ‖⟪numberState n, ψ⟫_ℂ‖ := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    rw [hcn, hrn]
    calc
      Real.exp (-r ^ (2 * σ) / 2) * (r ^ σ) ^ n / Real.sqrt (n.factorial : ℝ) *
          ‖⟪numberState n, ψ⟫_ℂ‖
        ≤ Real.exp (-r ^ (2 * σ) / 2) * (r ^ σ) ^ n / Real.sqrt (n.factorial : ℝ) * ‖ψ‖ := by
          gcongr
      _ = Real.exp (-r ^ (2 * σ) / 2) * ‖ψ‖ * ((r ^ σ) ^ n / Real.sqrt (n.factorial : ℝ)) := by
          ring
  let M : ℝ := (∑' n : ℕ, ‖c n‖) ^ 2
  have hbound : ∀ N : ℕ, ∀ θ : ℝ, ‖‖S N θ‖ ^ 2‖ ≤ M := fun N θ ↦ by
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
    calc
      ‖S N θ‖ ≤ ∑ n ∈ Finset.range N, ‖c n *
          Complex.exp (-Complex.I * (((n : ℝ) * σ * θ : ℝ) : ℂ))‖ := norm_sum_le _ _
      _ = ∑ n ∈ Finset.range N, ‖c n‖ := by
        refine Finset.sum_congr rfl fun n _ ↦ ?_
        rw [norm_mul, show -Complex.I * (((n : ℝ) * σ * θ : ℝ) : ℂ) =
            (((-(n : ℝ) * σ * θ : ℝ)) : ℂ) * Complex.I by push_cast; ring,
          Complex.norm_exp_ofReal_mul_I, mul_one]
      _ ≤ ∑' n : ℕ, ‖c n‖ := hc_sum.sum_le_tsum (Finset.range N) (fun _ _ ↦ norm_nonneg _)
  have hlim : Tendsto (fun N : ℕ ↦ ∫ θ in Set.Ico a (a + L), ‖S N θ‖ ^ 2) atTop
      (𝓝 (∫ θ in Set.Ico a (a + L), ‖⟪coveringCoherentState σ r θ, ψ⟫_ℂ‖ ^ 2)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ ↦ M)
      (fun N ↦ (by fun_prop : Continuous fun θ : ℝ ↦ ‖S N θ‖ ^ 2).aestronglyMeasurable)
      (integrableOn_const (hs := measure_Ico_lt_top.ne) (hC := by norm_num))
      (fun N ↦ Eventually.of_forall fun θ ↦ hbound N θ) ?_
    refine Eventually.of_forall fun θ ↦ ?_
    have hs := (hasSum_inner_coveringCoherentState_right (σ := σ) hr.le θ ψ).tendsto_sum_nat
    exact (hs.norm.pow 2).congr fun N ↦ rfl
  have heval : ∀ N : ℕ, ∫ θ in Set.Ico a (a + L), ‖S N θ‖ ^ 2 =
      L * ∑ n ∈ Finset.range N, ‖c n‖ ^ 2 := fun N ↦ by
    rw [← Complex.ofReal_inj, ← integral_complex_ofReal]
    have hfun : (fun θ : ℝ ↦ ((‖S N θ‖ ^ 2 : ℝ) : ℂ)) =
        fun θ : ℝ ↦ ∑ n ∈ Finset.range N, ∑ m ∈ Finset.range N,
          conj (c n) * c m * Complex.exp (Complex.I * (σ : ℂ) * ((n : ℂ) - m) * (θ : ℂ)) := by
      ext θ
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_eq_conj_mul_self]
      simp only [S, map_sum]
      rw [Finset.sum_mul]
      simp_rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun n _ ↦ Finset.sum_congr rfl fun m _ ↦ ?_
      calc
        conj (c n * Complex.exp (-Complex.I * (((n : ℝ) * σ * θ : ℝ) : ℂ))) *
            (c m * Complex.exp (-Complex.I * (((m : ℝ) * σ * θ : ℝ) : ℂ)))
          = (conj (c n) * Complex.exp (Complex.I * (((n : ℝ) * σ * θ : ℝ) : ℂ))) *
              (c m * Complex.exp (-Complex.I * (((m : ℝ) * σ * θ : ℝ) : ℂ))) := by
            rw [map_mul, ← Complex.exp_conj]
            simp only [map_mul, map_neg, Complex.conj_I, Complex.conj_ofReal, neg_neg]
        _ = conj (c n) * c m *
              (Complex.exp (Complex.I * (((n : ℝ) * σ * θ : ℝ) : ℂ)) *
                Complex.exp (-Complex.I * (((m : ℝ) * σ * θ : ℝ) : ℂ))) := by ring
        _ = conj (c n) * c m *
              Complex.exp (Complex.I * (σ : ℂ) * ((n : ℂ) - m) * (θ : ℂ)) := by
            rw [← Complex.exp_add]; congr 2; push_cast; ring
    have hint : ∀ n m : ℕ, IntegrableOn
        (fun θ : ℝ ↦ conj (c n) * c m *
          Complex.exp (Complex.I * (σ : ℂ) * ((n : ℂ) - m) * (θ : ℂ)))
        (Set.Ico a (a + L)) := fun n m ↦
      (Continuous.continuousOn (continuous_const.mul (Continuous.cexp
        (continuous_const.mul Complex.continuous_ofReal)))).integrableOn_Icc.mono_set
        Ico_subset_Icc_self
    rw [hfun, integral_finsetSum _ (fun n _ ↦ integrable_finsetSum _ fun m _ ↦ hint n m)]
    have hdiag : ∀ n ∈ Finset.range N,
        (∫ θ in Set.Ico a (a + L), ∑ m ∈ Finset.range N,
          conj (c n) * c m * Complex.exp (Complex.I * (σ : ℂ) * ((n : ℂ) - m) * (θ : ℂ))) =
        (L : ℂ) * ((‖c n‖ ^ 2 : ℝ) : ℂ) := fun n hn ↦ by
      rw [integral_finsetSum _ (fun m _ ↦ hint n m)]
      have hterm : ∀ m ∈ Finset.range N,
          (∫ θ in Set.Ico a (a + L), conj (c n) * c m *
            Complex.exp (Complex.I * (σ : ℂ) * ((n : ℂ) - m) * (θ : ℂ))) =
          if m = n then (L : ℂ) * ((‖c n‖ ^ 2 : ℝ) : ℂ) else 0 := fun m _ ↦ by
        rw [integral_const_mul, integral_Ico_eq_integral_Ioc,
          ← intervalIntegral.integral_of_le (by linarith),
          intervalIntegral_exp_mul_I_period hσ.ne' n m a]
        split_ifs with hmn
        · subst hmn
          rw [← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq]
          ring
        · rw [mul_zero]
      rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq', ite_eq_left_iff.mpr fun h ↦ (h hn).elim]
    rw [Finset.sum_congr rfl hdiag]
    push_cast; rw [← Finset.mul_sum]
  have hc2_sum : Summable fun n : ℕ ↦ ‖c n‖ ^ 2 := by
    have hbdd : ∃ C : ℝ, ∀ n : ℕ, ‖c n‖ ≤ C :=
      ⟨∑' k : ℕ, ‖c k‖, fun n ↦ Summable.le_tsum hc_sum n (fun _ _ ↦ norm_nonneg _)⟩
    obtain ⟨C, hC⟩ := hbdd
    refine Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) (fun n ↦ ?_) (hc_sum.mul_left C)
    rw [sq]; exact mul_le_mul_of_nonneg_right (hC n) (norm_nonneg _)
  have hrhs : Tendsto (fun N : ℕ ↦ L * ∑ n ∈ Finset.range N, ‖c n‖ ^ 2) atTop
      (𝓝 (L * ∑' n : ℕ, ‖c n‖ ^ 2)) :=
    (hc2_sum.hasSum.tendsto_sum_nat).const_mul L
  have heq := tendsto_nhds_unique (hlim.congr fun N ↦ heval N) hrhs
  refine heq.trans ?_
  congr 1
  refine tsum_congr fun n ↦ ?_
  have hcn2 : ‖c n‖ ^ 2 =
      (Real.exp (-r ^ (2 * σ)) * r ^ (2 * (n : ℝ) * σ) / (n.factorial : ℝ)) *
        ‖⟪numberState n, ψ⟫_ℂ‖ ^ 2 := by
    rw [norm_mul, mul_pow, Complex.norm_real, Real.norm_of_nonneg (by positivity), div_pow,
      mul_pow, Real.sq_sqrt (Nat.cast_nonneg _), ← Real.exp_nat_mul, ← Real.rpow_two,
      ← Real.rpow_mul hr.le]
    simp only [Nat.cast_ofNat]
    rw [show (2 : ℝ) * (-r ^ (2 * σ) / 2) = -r ^ (2 * σ) by ring,
      show (n : ℝ) * σ * 2 = 2 * (n : ℝ) * σ by ring]
  exact hcn2

private theorem continuousOn_coveringParam (σ : ℝ) :
    ContinuousOn (fun p : ℝ × ℝ ↦ coveringParam σ p.1 p.2) (Set.Ioi 0 ×ˢ Set.univ) := by
  have hcp : (fun p : ℝ × ℝ ↦ coveringParam σ p.1 p.2) =
      fun p : ℝ × ℝ ↦ ((p.1 ^ σ : ℝ) : ℂ) * Complex.exp (Complex.I * (σ * p.2)) :=
    funext fun p ↦ coveringParam_def σ p.1 p.2
  rw [hcp]
  refine ContinuousOn.mul ?_ ?_
  · refine Complex.continuous_ofReal.comp_continuousOn ?_
    exact continuous_fst.continuousOn.rpow_const fun p hp ↦ Or.inl (mem_Ioi.mp hp.1).ne'
  · exact ContinuousOn.cexp (continuousOn_const.mul (continuousOn_const.mul
      (Complex.continuous_ofReal.comp_continuousOn continuousOn_snd)))

private theorem continuousOn_coveringCoherentState (σ : ℝ) :
    ContinuousOn (fun p : ℝ × ℝ ↦ coveringCoherentState σ p.1 p.2) (Set.Ioi 0 ×ˢ Set.univ) := by
  have hcoh : (fun z : ℂ ↦ coherentState z) =
      fun z : ℂ ↦ Complex.exp (-((‖z‖ ^ 2 : ℝ) : ℂ) / 2) • expVec z :=
    funext coherentState_def
  have hcont_coh : Continuous (fun z : ℂ ↦ coherentState z) := by
    rw [hcoh]
    have hscalar : Continuous (fun z : ℂ ↦ Complex.exp (-((‖z‖ ^ 2 : ℝ) : ℂ) / 2)) :=
      Continuous.cexp ((Continuous.neg (Complex.continuous_ofReal.comp
        ((continuous_norm : Continuous fun z : ℂ ↦ ‖z‖).pow 2))).div_const 2)
    exact hscalar.smul (continuous_expVec (H := ℂ))
  have hcov : (fun p : ℝ × ℝ ↦ coveringCoherentState σ p.1 p.2) =
      fun p : ℝ × ℝ ↦ coherentState (coveringParam σ p.1 p.2) :=
    funext fun p ↦ coveringCoherentState_def σ p.1 p.2
  rw [hcov]
  exact hcont_coh.comp_continuousOn (continuousOn_coveringParam σ)

private theorem continuousOn_coveringWeight_sq (σ : ℝ) :
    ContinuousOn (fun p : ℝ × ℝ ↦ p.1 * coveringWeight σ (p.1 ^ 2))
      (Set.Ioi 0 ×ˢ Set.univ) := by
  refine ContinuousOn.mul continuous_fst.continuousOn ?_
  have hcw : (fun p : ℝ × ℝ ↦ coveringWeight σ (p.1 ^ 2)) =
      fun p : ℝ × ℝ ↦ 2 * σ * (p.1 ^ 2) ^ (σ - 1) :=
    funext fun p ↦ coveringWeight_def σ (p.1 ^ 2)
  rw [hcw]
  exact ContinuousOn.mul continuousOn_const <|
    (continuous_fst.pow 2).continuousOn.rpow_const fun p hp ↦
      Or.inl (pow_ne_zero 2 (mem_Ioi.mp hp.1).ne')

private theorem continuousOn_ofReal_coveringWeight_norm_sq (σ : ℝ) (φ : SymFock ℂ) :
    ContinuousOn
      (fun p : ℝ × ℝ ↦
        ENNReal.ofReal
          (p.1 * coveringWeight σ (p.1 ^ 2) * ‖⟪coveringCoherentState σ p.1 p.2, φ⟫_ℂ‖ ^ 2))
      (Set.Ioi 0 ×ˢ Set.univ) :=
  ENNReal.continuous_ofReal.comp_continuousOn
    ((continuousOn_coveringWeight_sq σ).mul
      (ContinuousOn.pow
        (ContinuousOn.norm ((continuousOn_coveringCoherentState σ).inner continuousOn_const))
        2))

private theorem lintegral_strip_norm_sq_coveringCoherentState {σ : ℝ} (hσ : 0 < σ) (a : ℝ)
    (ψ : SymFock ℂ) :
    ∫⁻ p in Set.Ioi (0 : ℝ) ×ˢ Set.Ico a (a + 2 * Real.pi / σ),
      ENNReal.ofReal
        (p.1 * coveringWeight σ (p.1 ^ 2) * ‖⟪coveringCoherentState σ p.1 p.2, ψ⟫_ℂ‖ ^ 2) =
      ENNReal.ofReal ((2 * Real.pi / σ) * ‖ψ‖ ^ 2) := by
  let L : ℝ := 2 * Real.pi / σ
  let f : ℝ × ℝ → ℝ≥0∞ := fun p ↦ ENNReal.ofReal
    (p.1 * coveringWeight σ (p.1 ^ 2) * ‖⟪coveringCoherentState σ p.1 p.2, ψ⟫_ℂ‖ ^ 2)
  have hf_cont : ContinuousOn f (Set.Ioi 0 ×ˢ Set.univ) :=
    continuousOn_ofReal_coveringWeight_norm_sq σ ψ
  have hf_meas_prod :
      AEMeasurable f
        ((volume.restrict (Set.Ioi 0)).prod (volume.restrict (Set.Ico a (a + L)))) := by
    rw [Measure.prod_restrict]
    have hae : AEMeasurable f (volume.restrict (Set.Ioi 0 ×ˢ Set.Ico a (a + L))) :=
      (hf_cont.mono (Set.prod_mono_right (Set.subset_univ _))).aemeasurable
        (measurableSet_Ioi.prod measurableSet_Ico)
    simpa only [← Measure.volume_eq_prod] using hae
  have hψsum : Summable fun n : ℕ ↦ ‖⟪numberState n, ψ⟫_ℂ‖ ^ 2 := by
    have hre := Complex.reCLM.summable (hasSum_inner_numberState_mul ψ ψ).summable
    refine hre.congr fun n ↦ ?_
    change (⟪ψ, numberState n⟫_ℂ * ⟪numberState n, ψ⟫_ℂ).re = ‖⟪numberState n, ψ⟫_ℂ‖ ^ 2
    rw [← inner_conj_symm ψ (numberState n), ← Complex.normSq_eq_conj_mul_self,
      Complex.ofReal_re, Complex.normSq_eq_norm_sq]
  have hψtsum : ∑' n : ℕ, ‖⟪numberState n, ψ⟫_ℂ‖ ^ 2 = ‖ψ‖ ^ 2 := by
    simpa only [numberState_def] using tsum_norm_sq_inner_fockNumberVec ψ
  rw [Measure.volume_eq_prod (α := ℝ) (β := ℝ), ← Measure.prod_restrict,
    lintegral_prod f hf_meas_prod]
  have hinner_eval : ∀ r ∈ Set.Ioi (0 : ℝ),
      (∫⁻ θ in Set.Ico a (a + L), f (r, θ)) =
      ENNReal.ofReal L * ∑' n : ℕ, ENNReal.ofReal (‖⟪numberState n, ψ⟫_ℂ‖ ^ 2) *
        ENNReal.ofReal ((n.factorial : ℝ)⁻¹ *
          (r ^ (2 * (n : ℝ) * σ + 1) * coveringWeight σ (r ^ 2) * Real.exp (-r ^ (2 * σ)))) := by
    intro r hr
    have hr0 : 0 < r := mem_Ioi.mp hr
    have hcw_nn : 0 ≤ coveringWeight σ (r ^ 2) := (coveringWeight_pos hσ (sq_pos_of_pos hr0)).le
    have hw_nn : 0 ≤ r * coveringWeight σ (r ^ 2) := mul_nonneg hr0.le hcw_nn
    have hconst : (fun θ : ℝ ↦ f (r, θ)) = fun θ : ℝ ↦
        ENNReal.ofReal (r * coveringWeight σ (r ^ 2)) *
          ENNReal.ofReal (‖⟪coveringCoherentState σ r θ, ψ⟫_ℂ‖ ^ 2) := by
      ext θ; exact ENNReal.ofReal_mul hw_nn
    have hcont_θ : Continuous (fun θ : ℝ ↦ ‖⟪coveringCoherentState σ r θ, ψ⟫_ℂ‖ ^ 2) := by
      have h1 : Continuous (fun θ : ℝ ↦ coveringCoherentState σ r θ) :=
        (continuousOn_coveringCoherentState σ).comp_continuous
          (Continuous.prodMk continuous_const continuous_id) (fun θ ↦ ⟨hr, trivial⟩)
      exact (h1.inner continuous_const).norm.pow 2
    have hint_θ : IntegrableOn (fun θ : ℝ ↦ ‖⟪coveringCoherentState σ r θ, ψ⟫_ℂ‖ ^ 2)
        (Set.Ico a (a + L)) :=
      hcont_θ.continuousOn.integrableOn_Icc.mono_set Ico_subset_Icc_self
    rw [hconst, lintegral_const_mul _ hcont_θ.measurable.ennreal_ofReal,
      ← ofReal_integral_eq_lintegral_ofReal hint_θ (Eventually.of_forall fun _ ↦ sq_nonneg _),
      integral_Ico_norm_sq_inner_coveringCoherentState hσ hr a ψ, ← ENNReal.ofReal_mul hw_nn]
    have hterm_eq :
        (r * coveringWeight σ (r ^ 2)) * (L * ∑' n : ℕ,
          (Real.exp (-r ^ (2 * σ)) * r ^ (2 * (n : ℝ) * σ) / (n.factorial : ℝ)) *
            ‖⟪numberState n, ψ⟫_ℂ‖ ^ 2) =
        L * ∑' n : ℕ, ‖⟪numberState n, ψ⟫_ℂ‖ ^ 2 *
          ((n.factorial : ℝ)⁻¹ *
            (r ^ (2 * (n : ℝ) * σ + 1) * coveringWeight σ (r ^ 2) *
              Real.exp (-r ^ (2 * σ)))) := by
      rw [← mul_assoc, mul_comm (r * coveringWeight σ (r ^ 2)) L, mul_assoc, ← tsum_mul_left]
      congr 1
      refine tsum_congr fun n ↦ ?_
      have hpow : r * r ^ (2 * (n : ℝ) * σ) = r ^ (2 * (n : ℝ) * σ + 1) := by
        nth_rw 1 [← Real.rpow_one r]
        rw [← Real.rpow_add hr0]
        congr 1; ring
      calc
        r * coveringWeight σ (r ^ 2) *
            ((Real.exp (-r ^ (2 * σ)) * r ^ (2 * (n : ℝ) * σ) / (n.factorial : ℝ)) *
              ‖⟪numberState n, ψ⟫_ℂ‖ ^ 2)
          = ‖⟪numberState n, ψ⟫_ℂ‖ ^ 2 * ((n.factorial : ℝ)⁻¹ *
              ((r * r ^ (2 * (n : ℝ) * σ)) * coveringWeight σ (r ^ 2) *
                Real.exp (-r ^ (2 * σ)))) := by ring
        _ = ‖⟪numberState n, ψ⟫_ℂ‖ ^ 2 * ((n.factorial : ℝ)⁻¹ *
              (r ^ (2 * (n : ℝ) * σ + 1) * coveringWeight σ (r ^ 2) *
                Real.exp (-r ^ (2 * σ)))) := by rw [hpow]
    have hterm_nn : ∀ n : ℕ, 0 ≤ ‖⟪numberState n, ψ⟫_ℂ‖ ^ 2 *
        ((n.factorial : ℝ)⁻¹ * (r ^ (2 * (n : ℝ) * σ + 1) * coveringWeight σ (r ^ 2) *
          Real.exp (-r ^ (2 * σ)))) := fun n ↦
      mul_nonneg (sq_nonneg _) (mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))
        (mul_nonneg (mul_nonneg (Real.rpow_nonneg hr0.le _) hcw_nn) (Real.exp_pos _).le))
    have hsum_terms : Summable fun n : ℕ ↦
        ‖⟪numberState n, ψ⟫_ℂ‖ ^ 2 * ((n.factorial : ℝ)⁻¹ *
          (r ^ (2 * (n : ℝ) * σ + 1) * coveringWeight σ (r ^ 2) * Real.exp (-r ^ (2 * σ)))) := by
      refine Summable.of_nonneg_of_le hterm_nn (fun n ↦ ?_)
        ((Real.summable_pow_div_factorial (r ^ (2 * σ))).mul_left
          (‖ψ‖ ^ 2 * (r * coveringWeight σ (r ^ 2) * Real.exp (-r ^ (2 * σ)))))
      have hnorm : ‖⟪numberState n, ψ⟫_ℂ‖ ^ 2 ≤ ‖ψ‖ ^ 2 := by
        refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
        simpa only [norm_numberState, one_mul] using norm_inner_le_norm (numberState n) ψ
      have hpow : r ^ (2 * (n : ℝ) * σ + 1) = r * (r ^ (2 * σ)) ^ n := by
        rw [Real.rpow_add hr0, Real.rpow_one, ← Real.rpow_natCast (r ^ (2 * σ)) n,
          ← Real.rpow_mul hr0.le, show 2 * (n : ℝ) * σ = 2 * σ * (n : ℝ) by ring, mul_comm _ r]
      rw [hpow]
      have hrem_nn : 0 ≤ (n.factorial : ℝ)⁻¹ *
          (r * (r ^ (2 * σ)) ^ n * coveringWeight σ (r ^ 2) * Real.exp (-r ^ (2 * σ))) :=
        mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))
          (mul_nonneg (mul_nonneg (mul_nonneg hr0.le
            (pow_nonneg (Real.rpow_nonneg hr0.le _) _)) hcw_nn) (Real.exp_pos _).le)
      calc
        ‖⟪numberState n, ψ⟫_ℂ‖ ^ 2 * ((n.factorial : ℝ)⁻¹ *
            (r * (r ^ (2 * σ)) ^ n * coveringWeight σ (r ^ 2) * Real.exp (-r ^ (2 * σ))))
          ≤ ‖ψ‖ ^ 2 * ((n.factorial : ℝ)⁻¹ *
              (r * (r ^ (2 * σ)) ^ n * coveringWeight σ (r ^ 2) * Real.exp (-r ^ (2 * σ)))) :=
            mul_le_mul_of_nonneg_right hnorm hrem_nn
        _ = ‖ψ‖ ^ 2 * (r * coveringWeight σ (r ^ 2) * Real.exp (-r ^ (2 * σ))) *
              ((r ^ (2 * σ)) ^ n / (n.factorial : ℝ)) := by ring
    rw [hterm_eq, ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_tsum_of_nonneg hterm_nn hsum_terms]
    congr 1
    refine tsum_congr fun n ↦ ENNReal.ofReal_mul (sq_nonneg _)
  have hae_n : ∀ n : ℕ, AEMeasurable
      (fun r : ℝ ↦ ENNReal.ofReal (‖⟪numberState n, ψ⟫_ℂ‖ ^ 2) *
        ENNReal.ofReal ((n.factorial : ℝ)⁻¹ *
          (r ^ (2 * (n : ℝ) * σ + 1) * coveringWeight σ (r ^ 2) * Real.exp (-r ^ (2 * σ)))))
      (volume.restrict (Set.Ioi 0)) := fun n ↦ by
    refine AEMeasurable.const_mul ?_ _
    refine (ContinuousOn.aemeasurable ?_ measurableSet_Ioi)
    refine ENNReal.continuous_ofReal.comp_continuousOn (ContinuousOn.mul continuousOn_const <|
      ContinuousOn.mul (ContinuousOn.mul (continuousOn_id.rpow_const fun r hr ↦
        Or.inl (mem_Ioi.mp hr).ne') (by
          have hcw : (fun r : ℝ ↦ coveringWeight σ (r ^ 2)) =
              fun r : ℝ ↦ 2 * σ * (r ^ 2) ^ (σ - 1) :=
            funext fun r ↦ coveringWeight_def σ (r ^ 2)
          rw [hcw]
          exact ContinuousOn.mul continuousOn_const <|
            (continuous_pow 2).continuousOn.rpow_const fun r hr ↦
              Or.inl (pow_ne_zero 2 (mem_Ioi.mp hr).ne')))
        (ContinuousOn.rexp (ContinuousOn.neg (continuousOn_id.rpow_const fun r hr ↦
          Or.inl (mem_Ioi.mp hr).ne'))))
  calc
    ∫⁻ r in Set.Ioi (0 : ℝ), ∫⁻ θ in Set.Ico a (a + L), f (r, θ)
      = ∫⁻ r in Set.Ioi (0 : ℝ), ENNReal.ofReal L * ∑' n : ℕ,
          ENNReal.ofReal (‖⟪numberState n, ψ⟫_ℂ‖ ^ 2) *
            ENNReal.ofReal ((n.factorial : ℝ)⁻¹ *
              (r ^ (2 * (n : ℝ) * σ + 1) * coveringWeight σ (r ^ 2) *
                Real.exp (-r ^ (2 * σ)))) :=
        setLIntegral_congr_fun measurableSet_Ioi hinner_eval
    _ = ENNReal.ofReal L * ∫⁻ r in Set.Ioi (0 : ℝ), ∑' n : ℕ,
          ENNReal.ofReal (‖⟪numberState n, ψ⟫_ℂ‖ ^ 2) *
            ENNReal.ofReal ((n.factorial : ℝ)⁻¹ *
              (r ^ (2 * (n : ℝ) * σ + 1) * coveringWeight σ (r ^ 2) *
                Real.exp (-r ^ (2 * σ)))) :=
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ = ENNReal.ofReal L * ∑' n : ℕ, ENNReal.ofReal (‖⟪numberState n, ψ⟫_ℂ‖ ^ 2) *
          ∫⁻ r in Set.Ioi (0 : ℝ), ENNReal.ofReal ((n.factorial : ℝ)⁻¹ *
            (r ^ (2 * (n : ℝ) * σ + 1) * coveringWeight σ (r ^ 2) *
              Real.exp (-r ^ (2 * σ)))) := by
        congr 1
        rw [lintegral_tsum hae_n]
        refine tsum_congr fun n ↦ lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ = ENNReal.ofReal L * ∑' n : ℕ, ENNReal.ofReal (‖⟪numberState n, ψ⟫_ℂ‖ ^ 2) := by
        congr 1
        refine tsum_congr fun n ↦ ?_
        have hint_n : IntegrableOn (fun r : ℝ ↦ (n.factorial : ℝ)⁻¹ *
            (r ^ (2 * (n : ℝ) * σ + 1) * coveringWeight σ (r ^ 2) * Real.exp (-r ^ (2 * σ))))
            (Set.Ioi 0) :=
          (IntegrableOn.congr_fun (integrableOn_coveringWeight_moment hσ n n)
            (fun r _ ↦ by congr 3; push_cast; ring)
            measurableSet_Ioi).const_mul (n.factorial : ℝ)⁻¹
        have hnn : ∀ᵐ r ∂(volume.restrict (Set.Ioi 0)), 0 ≤ (n.factorial : ℝ)⁻¹ *
            (r ^ (2 * (n : ℝ) * σ + 1) * coveringWeight σ (r ^ 2) * Real.exp (-r ^ (2 * σ))) := by
          refine ae_restrict_of_forall_mem measurableSet_Ioi fun r hr ↦ ?_
          have hr0 : 0 < r := mem_Ioi.mp hr
          exact mul_nonneg (by positivity) (mul_nonneg (mul_nonneg (Real.rpow_nonneg hr0.le _)
            (coveringWeight_pos hσ (sq_pos_of_pos hr0)).le) (Real.exp_pos _).le)
        rw [← ofReal_integral_eq_lintegral_ofReal hint_n hnn, integral_const_mul,
          integral_coveringWeight_moment hσ n, ENNReal.ofReal_one, mul_one]
    _ = ENNReal.ofReal (L * ‖ψ‖ ^ 2) := by
        rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ sq_nonneg _) hψsum, hψtsum,
          ENNReal.ofReal_mul (by positivity)]

private theorem lintegral_Ioi_Ioo_norm_sq_coveringCoherentState {σ Φ : ℝ} (hσ : 0 < σ)
    (hΦ : 0 < Φ) (ψ : SymFock ℂ) :
    ∫⁻ p in Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (-Φ) Φ,
      ENNReal.ofReal
        (p.1 * coveringWeight σ (p.1 ^ 2) * ‖⟪coveringCoherentState σ p.1 p.2, ψ⟫_ℂ‖ ^ 2) ≤
      ENNReal.ofReal ((2 * Φ + 2 * Real.pi / σ) * ‖ψ‖ ^ 2) := by
  let L : ℝ := 2 * Real.pi / σ
  have hL : 0 < L := by positivity
  let N : ℕ := Nat.ceil (2 * Φ / L)
  have hN_ge : 2 * Φ ≤ (N : ℝ) * L := by
    calc
      2 * Φ = (2 * Φ / L) * L := by field_simp [hL.ne']
      _ ≤ (N : ℝ) * L := by gcongr; exact Nat.le_ceil _
  have hN_lt : (N : ℝ) * L < 2 * Φ + L := by
    have hceil : (N : ℝ) < 2 * Φ / L + 1 := Nat.ceil_lt_add_one (by positivity)
    calc
      (N : ℝ) * L < (2 * Φ / L + 1) * L := by gcongr
      _ = 2 * Φ + L := by field_simp [hL.ne']
  have hsub : Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (-Φ) Φ ⊆
      ⋃ j : Fin N, Set.Ioi (0 : ℝ) ×ˢ Set.Ico (-Φ + (j : ℝ) * L) (-Φ + ((j : ℝ) + 1) * L) := by
    rintro ⟨r, θ⟩ ⟨hr, hθ1, hθ2⟩
    have hj_lt : (θ + Φ) / L < N := by
      rw [div_lt_iff₀ hL]
      linarith
    have hj_nn : 0 ≤ (θ + Φ) / L := div_nonneg (by linarith) hL.le
    let j : ℕ := Nat.floor ((θ + Φ) / L)
    have hjN : j < N := by
      by_contra hge
      have hle : (N : ℝ) ≤ (θ + Φ) / L := (Nat.cast_le.mpr (not_lt.mp hge)).trans
        (Nat.floor_le hj_nn)
      linarith
    refine Set.mem_iUnion.mpr ⟨⟨j, hjN⟩, hr, ?_, ?_⟩
    · have h1 : (j : ℝ) * L ≤ θ + Φ := (le_div_iff₀ hL).mp (Nat.floor_le hj_nn)
      linarith
    · have h2 : θ + Φ < ((j : ℝ) + 1) * L := (div_lt_iff₀ hL).mp (Nat.lt_floor_add_one _)
      linarith
  have hmono := lintegral_mono_set (μ := volume)
    (f := fun p : ℝ × ℝ ↦ ENNReal.ofReal
      (p.1 * coveringWeight σ (p.1 ^ 2) * ‖⟪coveringCoherentState σ p.1 p.2, ψ⟫_ℂ‖ ^ 2)) hsub
  have hunion := lintegral_iUnion_le (μ := volume)
    (fun j : Fin N ↦ Set.Ioi (0 : ℝ) ×ˢ Set.Ico (-Φ + (j : ℝ) * L) (-Φ + ((j : ℝ) + 1) * L))
    (fun p : ℝ × ℝ ↦ ENNReal.ofReal
      (p.1 * coveringWeight σ (p.1 ^ 2) * ‖⟪coveringCoherentState σ p.1 p.2, ψ⟫_ℂ‖ ^ 2))
  have hstrip : ∀ j : Fin N,
      (∫⁻ p in Set.Ioi (0 : ℝ) ×ˢ Set.Ico (-Φ + (j : ℝ) * L) (-Φ + ((j : ℝ) + 1) * L),
        ENNReal.ofReal
          (p.1 * coveringWeight σ (p.1 ^ 2) * ‖⟪coveringCoherentState σ p.1 p.2, ψ⟫_ℂ‖ ^ 2)) =
      ENNReal.ofReal (L * ‖ψ‖ ^ 2) := fun j ↦ by
    have ha : -Φ + ((j : ℝ) + 1) * L = (-Φ + (j : ℝ) * L) + L := by ring
    rw [ha]
    exact lintegral_strip_norm_sq_coveringCoherentState hσ (-Φ + (j : ℝ) * L) ψ
  calc
    ∫⁻ p in Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (-Φ) Φ, ENNReal.ofReal
        (p.1 * coveringWeight σ (p.1 ^ 2) * ‖⟪coveringCoherentState σ p.1 p.2, ψ⟫_ℂ‖ ^ 2)
      ≤ ∫⁻ p in ⋃ j : Fin N,
          Set.Ioi (0 : ℝ) ×ˢ Set.Ico (-Φ + (j : ℝ) * L) (-Φ + ((j : ℝ) + 1) * L),
          ENNReal.ofReal
            (p.1 * coveringWeight σ (p.1 ^ 2) * ‖⟪coveringCoherentState σ p.1 p.2, ψ⟫_ℂ‖ ^ 2) :=
        hmono
    _ ≤ ∑' j : Fin N, ∫⁻ p in
          Set.Ioi (0 : ℝ) ×ˢ Set.Ico (-Φ + (j : ℝ) * L) (-Φ + ((j : ℝ) + 1) * L),
          ENNReal.ofReal
            (p.1 * coveringWeight σ (p.1 ^ 2) * ‖⟪coveringCoherentState σ p.1 p.2, ψ⟫_ℂ‖ ^ 2) :=
        hunion
    _ = ∑' _ : Fin N, ENNReal.ofReal (L * ‖ψ‖ ^ 2) := tsum_congr hstrip
    _ = (N : ℝ≥0∞) * ENNReal.ofReal (L * ‖ψ‖ ^ 2) := by simp [tsum_fintype]
    _ = ENNReal.ofReal ((N : ℝ) * L * ‖ψ‖ ^ 2) := by
        rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg N), mul_assoc]
    _ ≤ ENNReal.ofReal ((2 * Φ + L) * ‖ψ‖ ^ 2) := by
        exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hN_lt.le (sq_nonneg _))

/-- Integrability of the covering-space resolution-of-unity integrand on `(0, ∞) × (-Φ, Φ)`
for all `φ, ψ : SymFock ℂ`, `0 < σ`, `Φ : ℝ`. -/
theorem coveringResolutionForm_integrableOn {σ : ℝ} (hσ : 0 < σ) (Φ : ℝ) (φ ψ : SymFock ℂ) :
    IntegrableOn
      (fun p : ℝ × ℝ ↦
        ((p.1 * coveringWeight σ (p.1 ^ 2) : ℝ) : ℂ) *
          (⟪φ, coveringCoherentState σ p.1 p.2⟫_ℂ *
            ⟪coveringCoherentState σ p.1 p.2, ψ⟫_ℂ))
      (Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (-Φ) Φ) := by
  by_cases hΦ : Φ ≤ 0
  · rw [Set.Ioo_eq_empty (by linarith), Set.prod_empty]
    exact integrableOn_empty
  · push Not at hΦ
    let F : ℝ × ℝ → ℂ := fun p ↦
      ((p.1 * coveringWeight σ (p.1 ^ 2) : ℝ) : ℂ) *
        (⟪φ, coveringCoherentState σ p.1 p.2⟫_ℂ *
          ⟪coveringCoherentState σ p.1 p.2, ψ⟫_ℂ)
    have hF_cont : ContinuousOn F (Set.Ioi 0 ×ˢ Set.univ) :=
      (Complex.continuous_ofReal.comp_continuousOn (continuousOn_coveringWeight_sq σ)).mul
        ((continuousOn_const.inner (continuousOn_coveringCoherentState σ)).mul
          ((continuousOn_coveringCoherentState σ).inner continuousOn_const))
    have hF_aesm : AEStronglyMeasurable F (volume.restrict (Set.Ioi 0 ×ˢ Set.Ioo (-Φ) Φ)) :=
      (hF_cont.mono (Set.prod_mono_right (Set.subset_univ _))).aestronglyMeasurable
        (measurableSet_Ioi.prod measurableSet_Ioo)
    have hbound : ∫⁻ p in Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (-Φ) Φ, ‖F p‖ₑ ≤
        ENNReal.ofReal ((2 * Φ + 2 * Real.pi / σ) * (‖φ‖ ^ 2 + ‖ψ‖ ^ 2) / 2) := by
      have hpt : ∀ᵐ p ∂(volume.restrict (Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (-Φ) Φ)),
          ‖F p‖ₑ ≤
            (ENNReal.ofReal (p.1 * coveringWeight σ (p.1 ^ 2) *
                ‖⟪coveringCoherentState σ p.1 p.2, φ⟫_ℂ‖ ^ 2) +
              ENNReal.ofReal (p.1 * coveringWeight σ (p.1 ^ 2) *
                ‖⟪coveringCoherentState σ p.1 p.2, ψ⟫_ℂ‖ ^ 2)) / 2 := by
        refine ae_restrict_of_forall_mem (measurableSet_Ioi.prod measurableSet_Ioo) fun p hp ↦ ?_
        have hr0 : 0 < p.1 := mem_Ioi.mp hp.1
        have hw0 : 0 ≤ p.1 * coveringWeight σ (p.1 ^ 2) :=
          mul_nonneg hr0.le (coveringWeight_pos hσ (sq_pos_of_pos hr0)).le
        have hFnorm : ‖F p‖ =
            (p.1 * coveringWeight σ (p.1 ^ 2)) *
              (‖⟪coveringCoherentState σ p.1 p.2, φ⟫_ℂ‖ *
                ‖⟪coveringCoherentState σ p.1 p.2, ψ⟫_ℂ‖) := by
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hw0, norm_mul,
            ← inner_conj_symm (coveringCoherentState σ p.1 p.2) φ, Complex.norm_conj]
        have hle : ‖F p‖ ≤
            (p.1 * coveringWeight σ (p.1 ^ 2) * ‖⟪coveringCoherentState σ p.1 p.2, φ⟫_ℂ‖ ^ 2 +
              p.1 * coveringWeight σ (p.1 ^ 2) *
                ‖⟪coveringCoherentState σ p.1 p.2, ψ⟫_ℂ‖ ^ 2) / 2 := by
          rw [hFnorm]
          nlinarith [sq_nonneg (‖⟪coveringCoherentState σ p.1 p.2, φ⟫_ℂ‖ -
            ‖⟪coveringCoherentState σ p.1 p.2, ψ⟫_ℂ‖)]
        rw [← ofReal_norm]
        refine (ENNReal.ofReal_le_ofReal hle).trans ?_
        rw [ENNReal.ofReal_div_of_pos two_pos, ENNReal.ofReal_add (by positivity) (by positivity)]
        norm_num
      calc
        ∫⁻ p in Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (-Φ) Φ, ‖F p‖ₑ
          ≤ ∫⁻ p in Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (-Φ) Φ,
              (ENNReal.ofReal (p.1 * coveringWeight σ (p.1 ^ 2) *
                  ‖⟪coveringCoherentState σ p.1 p.2, φ⟫_ℂ‖ ^ 2) +
                ENNReal.ofReal (p.1 * coveringWeight σ (p.1 ^ 2) *
                  ‖⟪coveringCoherentState σ p.1 p.2, ψ⟫_ℂ‖ ^ 2)) / 2 :=
            lintegral_mono_ae hpt
        _ = ((∫⁻ p in Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (-Φ) Φ,
                ENNReal.ofReal (p.1 * coveringWeight σ (p.1 ^ 2) *
                  ‖⟪coveringCoherentState σ p.1 p.2, φ⟫_ℂ‖ ^ 2)) +
              (∫⁻ p in Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (-Φ) Φ,
                ENNReal.ofReal (p.1 * coveringWeight σ (p.1 ^ 2) *
                  ‖⟪coveringCoherentState σ p.1 p.2, ψ⟫_ℂ‖ ^ 2))) / 2 := by
            simp only [div_eq_mul_inv]
            rw [lintegral_mul_const' _ _ (by simp), lintegral_add_left']
            exact ((continuousOn_ofReal_coveringWeight_norm_sq σ φ).mono
              (Set.prod_mono_right (Set.subset_univ _))).aemeasurable
              (measurableSet_Ioi.prod measurableSet_Ioo)
        _ ≤ (ENNReal.ofReal ((2 * Φ + 2 * Real.pi / σ) * ‖φ‖ ^ 2) +
              ENNReal.ofReal ((2 * Φ + 2 * Real.pi / σ) * ‖ψ‖ ^ 2)) / 2 := by
            gcongr
            · exact lintegral_Ioi_Ioo_norm_sq_coveringCoherentState hσ hΦ φ
            · exact lintegral_Ioi_Ioo_norm_sq_coveringCoherentState hσ hΦ ψ
        _ = ENNReal.ofReal ((2 * Φ + 2 * Real.pi / σ) * (‖φ‖ ^ 2 + ‖ψ‖ ^ 2) / 2) := by
            have hnum :
                (2 * Φ + 2 * Real.pi / σ) * ‖φ‖ ^ 2 + (2 * Φ + 2 * Real.pi / σ) * ‖ψ‖ ^ 2 =
                2 * ((2 * Φ + 2 * Real.pi / σ) * (‖φ‖ ^ 2 + ‖ψ‖ ^ 2) / 2) := by ring
            rw [← ENNReal.ofReal_add (by positivity) (by positivity), hnum,
              ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat, mul_comm (2 : ℝ≥0∞),
              ENNReal.mul_div_cancel_right two_ne_zero ENNReal.ofNat_ne_top]
    exact ⟨hF_aesm, hbound.trans_lt ENNReal.ofReal_lt_top⟩

/-- Uniform sesquilinear norm bound `‖coveringResolutionForm σ Φ φ ψ‖ ≤ (1 + π/(σ Φ)) ‖φ‖ ‖ψ‖`
for `0 < σ`, `0 < Φ`. -/
theorem coveringResolutionForm_norm_le {σ Φ : ℝ} (hσ : 0 < σ) (hΦ : 0 < Φ)
    (φ ψ : SymFock ℂ) :
    ‖coveringResolutionForm σ Φ φ ψ‖ ≤ (1 + Real.pi / (σ * Φ)) * ‖φ‖ * ‖ψ‖ := by
  by_cases hφ0 : φ = 0
  · subst hφ0; simp
  by_cases hψ0 : ψ = 0
  · subst hψ0; simp
  have hφpos : 0 < ‖φ‖ := norm_pos_iff.mpr hφ0
  have hψpos : 0 < ‖ψ‖ := norm_pos_iff.mpr hψ0
  let t : ℝ := ‖ψ‖ / ‖φ‖
  have ht : 0 < t := div_pos hψpos hφpos
  let F : ℝ × ℝ → ℂ := fun p ↦
    ((p.1 * coveringWeight σ (p.1 ^ 2) : ℝ) : ℂ) *
      (⟪φ, coveringCoherentState σ p.1 p.2⟫_ℂ *
        ⟪coveringCoherentState σ p.1 p.2, ψ⟫_ℂ)
  have hpt : ∀ᵐ p ∂(volume.restrict (Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (-Φ) Φ)),
      ‖F p‖ₑ ≤
        (ENNReal.ofReal t * ENNReal.ofReal (p.1 * coveringWeight σ (p.1 ^ 2) *
            ‖⟪coveringCoherentState σ p.1 p.2, φ⟫_ℂ‖ ^ 2) +
          ENNReal.ofReal t⁻¹ * ENNReal.ofReal (p.1 * coveringWeight σ (p.1 ^ 2) *
            ‖⟪coveringCoherentState σ p.1 p.2, ψ⟫_ℂ‖ ^ 2)) / 2 := by
    refine ae_restrict_of_forall_mem (measurableSet_Ioi.prod measurableSet_Ioo) fun p hp ↦ ?_
    have hr0 : 0 < p.1 := mem_Ioi.mp hp.1
    have hw0 : 0 ≤ p.1 * coveringWeight σ (p.1 ^ 2) :=
      mul_nonneg hr0.le (coveringWeight_pos hσ (sq_pos_of_pos hr0)).le
    have hFnorm : ‖F p‖ =
        (p.1 * coveringWeight σ (p.1 ^ 2)) *
          (‖⟪coveringCoherentState σ p.1 p.2, φ⟫_ℂ‖ *
            ‖⟪coveringCoherentState σ p.1 p.2, ψ⟫_ℂ‖) := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hw0, norm_mul,
        ← inner_conj_symm (coveringCoherentState σ p.1 p.2) φ, Complex.norm_conj]
    have hle : ‖F p‖ ≤
        (t * (p.1 * coveringWeight σ (p.1 ^ 2) * ‖⟪coveringCoherentState σ p.1 p.2, φ⟫_ℂ‖ ^ 2) +
          t⁻¹ * (p.1 * coveringWeight σ (p.1 ^ 2) *
            ‖⟪coveringCoherentState σ p.1 p.2, ψ⟫_ℂ‖ ^ 2)) / 2 := by
      rw [hFnorm]
      have hsq : 0 ≤ (Real.sqrt t * ‖⟪coveringCoherentState σ p.1 p.2, φ⟫_ℂ‖ -
          (Real.sqrt t)⁻¹ * ‖⟪coveringCoherentState σ p.1 p.2, ψ⟫_ℂ‖) ^ 2 := sq_nonneg _
      have hrt : Real.sqrt t * Real.sqrt t = t := Real.mul_self_sqrt ht.le
      have hrt' : (Real.sqrt t)⁻¹ * (Real.sqrt t)⁻¹ = t⁻¹ := by rw [← mul_inv, hrt]
      have hrt1 : Real.sqrt t * (Real.sqrt t)⁻¹ = 1 :=
        mul_inv_cancel₀ (Real.sqrt_pos.mpr ht).ne'
      have hprod : 2 * (‖⟪coveringCoherentState σ p.1 p.2, φ⟫_ℂ‖ *
            ‖⟪coveringCoherentState σ p.1 p.2, ψ⟫_ℂ‖) ≤
          t * ‖⟪coveringCoherentState σ p.1 p.2, φ⟫_ℂ‖ ^ 2 +
            t⁻¹ * ‖⟪coveringCoherentState σ p.1 p.2, ψ⟫_ℂ‖ ^ 2 := by
        have hexp :
            t * ‖⟪coveringCoherentState σ p.1 p.2, φ⟫_ℂ‖ ^ 2 +
              t⁻¹ * ‖⟪coveringCoherentState σ p.1 p.2, ψ⟫_ℂ‖ ^ 2 -
              2 * (‖⟪coveringCoherentState σ p.1 p.2, φ⟫_ℂ‖ *
                ‖⟪coveringCoherentState σ p.1 p.2, ψ⟫_ℂ‖) =
            (Real.sqrt t * ‖⟪coveringCoherentState σ p.1 p.2, φ⟫_ℂ‖ -
              (Real.sqrt t)⁻¹ * ‖⟪coveringCoherentState σ p.1 p.2, ψ⟫_ℂ‖) ^ 2 := by
          calc
            t * ‖⟪coveringCoherentState σ p.1 p.2, φ⟫_ℂ‖ ^ 2 +
                t⁻¹ * ‖⟪coveringCoherentState σ p.1 p.2, ψ⟫_ℂ‖ ^ 2 -
                2 * (‖⟪coveringCoherentState σ p.1 p.2, φ⟫_ℂ‖ *
                  ‖⟪coveringCoherentState σ p.1 p.2, ψ⟫_ℂ‖)
              = (Real.sqrt t * Real.sqrt t) * ‖⟪coveringCoherentState σ p.1 p.2, φ⟫_ℂ‖ ^ 2 +
                  ((Real.sqrt t)⁻¹ * (Real.sqrt t)⁻¹) *
                    ‖⟪coveringCoherentState σ p.1 p.2, ψ⟫_ℂ‖ ^ 2 -
                  2 * (Real.sqrt t * (Real.sqrt t)⁻¹) *
                    (‖⟪coveringCoherentState σ p.1 p.2, φ⟫_ℂ‖ *
                      ‖⟪coveringCoherentState σ p.1 p.2, ψ⟫_ℂ‖) := by
                  rw [hrt, hrt', hrt1, mul_one]
            _ = _ := by ring
        linarith [hsq, hexp]
      calc
        p.1 * coveringWeight σ (p.1 ^ 2) *
            (‖⟪coveringCoherentState σ p.1 p.2, φ⟫_ℂ‖ *
              ‖⟪coveringCoherentState σ p.1 p.2, ψ⟫_ℂ‖)
          ≤ p.1 * coveringWeight σ (p.1 ^ 2) *
              ((t * ‖⟪coveringCoherentState σ p.1 p.2, φ⟫_ℂ‖ ^ 2 +
                t⁻¹ * ‖⟪coveringCoherentState σ p.1 p.2, ψ⟫_ℂ‖ ^ 2) / 2) := by
            gcongr; linarith [hprod]
        _ = _ := by ring
    rw [← ofReal_norm]
    refine (ENNReal.ofReal_le_ofReal hle).trans ?_
    rw [ENNReal.ofReal_div_of_pos two_pos, ENNReal.ofReal_add (by positivity) (by positivity),
      ENNReal.ofReal_mul ht.le, ENNReal.ofReal_mul (inv_nonneg.mpr ht.le), ENNReal.ofReal_ofNat]
  have hint_enorm :
      ‖∫ p in Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (-Φ) Φ, F p‖ₑ ≤
        ENNReal.ofReal ((2 * Φ + 2 * Real.pi / σ) * ‖φ‖ * ‖ψ‖) := by
    have hae_gφ : AEMeasurable
        (fun p : ℝ × ℝ ↦ ENNReal.ofReal (p.1 * coveringWeight σ (p.1 ^ 2) *
          ‖⟪coveringCoherentState σ p.1 p.2, φ⟫_ℂ‖ ^ 2))
        (volume.restrict (Set.Ioi 0 ×ˢ Set.Ioo (-Φ) Φ)) :=
      ((continuousOn_ofReal_coveringWeight_norm_sq σ φ).mono
        (Set.prod_mono_right (Set.subset_univ _))).aemeasurable
        (measurableSet_Ioi.prod measurableSet_Ioo)
    calc
      ‖∫ p in Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (-Φ) Φ, F p‖ₑ
        ≤ ∫⁻ p in Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (-Φ) Φ, ‖F p‖ₑ :=
          eNorm_integral_le_lintegral_eNorm F
      _ ≤ ∫⁻ p in Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (-Φ) Φ,
            (ENNReal.ofReal t * ENNReal.ofReal (p.1 * coveringWeight σ (p.1 ^ 2) *
                ‖⟪coveringCoherentState σ p.1 p.2, φ⟫_ℂ‖ ^ 2) +
              ENNReal.ofReal t⁻¹ * ENNReal.ofReal (p.1 * coveringWeight σ (p.1 ^ 2) *
                ‖⟪coveringCoherentState σ p.1 p.2, ψ⟫_ℂ‖ ^ 2)) / 2 :=
          lintegral_mono_ae hpt
      _ = (ENNReal.ofReal t * (∫⁻ p in Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (-Φ) Φ,
              ENNReal.ofReal (p.1 * coveringWeight σ (p.1 ^ 2) *
                ‖⟪coveringCoherentState σ p.1 p.2, φ⟫_ℂ‖ ^ 2)) +
            ENNReal.ofReal t⁻¹ * (∫⁻ p in Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (-Φ) Φ,
              ENNReal.ofReal (p.1 * coveringWeight σ (p.1 ^ 2) *
                ‖⟪coveringCoherentState σ p.1 p.2, ψ⟫_ℂ‖ ^ 2))) / 2 := by
          simp only [div_eq_mul_inv]
          rw [lintegral_mul_const' _ _ (by simp), lintegral_add_left' (hae_gφ.const_mul _),
            lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
            lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      _ ≤ (ENNReal.ofReal t * ENNReal.ofReal ((2 * Φ + 2 * Real.pi / σ) * ‖φ‖ ^ 2) +
            ENNReal.ofReal t⁻¹ * ENNReal.ofReal ((2 * Φ + 2 * Real.pi / σ) * ‖ψ‖ ^ 2)) / 2 := by
          refine ENNReal.div_le_div_right (add_le_add ?_ ?_) 2
          · exact mul_le_mul_of_nonneg_left
              (lintegral_Ioi_Ioo_norm_sq_coveringCoherentState hσ hΦ φ) zero_le
          · exact mul_le_mul_of_nonneg_left
              (lintegral_Ioi_Ioo_norm_sq_coveringCoherentState hσ hΦ ψ) zero_le
      _ = ENNReal.ofReal ((2 * Φ + 2 * Real.pi / σ) * ‖φ‖ * ‖ψ‖) := by
          have hnum :
              t * ((2 * Φ + 2 * Real.pi / σ) * ‖φ‖ ^ 2) +
                t⁻¹ * ((2 * Φ + 2 * Real.pi / σ) * ‖ψ‖ ^ 2) =
              2 * ((2 * Φ + 2 * Real.pi / σ) * ‖φ‖ * ‖ψ‖) := by
            dsimp only [t]; field_simp [hφpos.ne', hψpos.ne']; ring
          rw [← ENNReal.ofReal_mul ht.le, ← ENNReal.ofReal_mul (inv_nonneg.mpr ht.le),
            ← ENNReal.ofReal_add (by positivity) (by positivity), hnum,
            ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat, mul_comm (2 : ℝ≥0∞),
            ENNReal.mul_div_cancel_right two_ne_zero ENNReal.ofNat_ne_top]
  have hint_norm : ‖∫ p in Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (-Φ) Φ, F p‖ ≤
      (2 * Φ + 2 * Real.pi / σ) * ‖φ‖ * ‖ψ‖ := by
    rw [← ofReal_norm] at hint_enorm
    exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hint_enorm
  rw [coveringResolutionForm_def, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (by positivity)]
  calc
    1 / (2 * Φ) * ‖∫ p in Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (-Φ) Φ, F p‖
      ≤ 1 / (2 * Φ) * ((2 * Φ + 2 * Real.pi / σ) * ‖φ‖ * ‖ψ‖) := by gcongr
    _ = (1 + Real.pi / (σ * Φ)) * ‖φ‖ * ‖ψ‖ := by
        field_simp [hΦ.ne', hσ.ne']

theorem coveringResolutionForm_add_left {σ : ℝ} (hσ : 0 < σ) (Φ : ℝ)
    (φ₁ φ₂ ψ : SymFock ℂ) :
    coveringResolutionForm σ Φ (φ₁ + φ₂) ψ =
      coveringResolutionForm σ Φ φ₁ ψ + coveringResolutionForm σ Φ φ₂ ψ := by
  have hi1 := coveringResolutionForm_integrableOn hσ Φ φ₁ ψ
  have hi2 := coveringResolutionForm_integrableOn hσ Φ φ₂ ψ
  simp only [coveringResolutionForm_def, inner_add_left, add_mul, mul_add]
  rw [integral_add hi1 hi2, mul_add]

theorem coveringResolutionForm_add_right {σ : ℝ} (hσ : 0 < σ) (Φ : ℝ)
    (φ ψ₁ ψ₂ : SymFock ℂ) :
    coveringResolutionForm σ Φ φ (ψ₁ + ψ₂) =
      coveringResolutionForm σ Φ φ ψ₁ + coveringResolutionForm σ Φ φ ψ₂ := by
  have hi1 := coveringResolutionForm_integrableOn hσ Φ φ ψ₁
  have hi2 := coveringResolutionForm_integrableOn hσ Φ φ ψ₂
  simp only [coveringResolutionForm_def, inner_add_right, mul_add]
  rw [integral_add hi1 hi2, mul_add]

theorem coveringResolutionForm_smul_left (σ Φ : ℝ) (c : ℂ) (φ ψ : SymFock ℂ) :
    coveringResolutionForm σ Φ (c • φ) ψ = conj c * coveringResolutionForm σ Φ φ ψ := by
  simp only [coveringResolutionForm_def, inner_smul_left]
  have hfun :
      (fun p : ℝ × ℝ ↦ ((p.1 * coveringWeight σ (p.1 ^ 2) : ℝ) : ℂ) *
        ((conj c * ⟪φ, coveringCoherentState σ p.1 p.2⟫_ℂ) *
          ⟪coveringCoherentState σ p.1 p.2, ψ⟫_ℂ)) =
      fun p : ℝ × ℝ ↦ conj c * (((p.1 * coveringWeight σ (p.1 ^ 2) : ℝ) : ℂ) *
        (⟪φ, coveringCoherentState σ p.1 p.2⟫_ℂ *
          ⟪coveringCoherentState σ p.1 p.2, ψ⟫_ℂ)) := by
    ext p; ring
  rw [hfun, integral_const_mul]
  ring

theorem coveringResolutionForm_smul_right (σ Φ : ℝ) (c : ℂ) (φ ψ : SymFock ℂ) :
    coveringResolutionForm σ Φ φ (c • ψ) = c * coveringResolutionForm σ Φ φ ψ := by
  simp only [coveringResolutionForm_def, inner_smul_right]
  have hfun :
      (fun p : ℝ × ℝ ↦ ((p.1 * coveringWeight σ (p.1 ^ 2) : ℝ) : ℂ) *
        (⟪φ, coveringCoherentState σ p.1 p.2⟫_ℂ *
          (c * ⟪coveringCoherentState σ p.1 p.2, ψ⟫_ℂ))) =
      fun p : ℝ × ℝ ↦ c * (((p.1 * coveringWeight σ (p.1 ^ 2) : ℝ) : ℂ) *
        (⟪φ, coveringCoherentState σ p.1 p.2⟫_ℂ *
          ⟪coveringCoherentState σ p.1 p.2, ψ⟫_ℂ)) := by
    ext p; ring
  rw [hfun, integral_const_mul]
  ring

/-- Iterated integral form of `coveringResolutionForm` (`∫ θ in (-Φ)..Φ, ∫ r in Ioi 0, ...`). -/
theorem coveringResolutionForm_eq_iterated {σ Φ : ℝ} (hσ : 0 < σ) (hΦ : 0 ≤ Φ)
    (φ ψ : SymFock ℂ) :
    coveringResolutionForm σ Φ φ ψ =
      ((1 / (2 * Φ) : ℝ) : ℂ) *
        ∫ θ in (-Φ)..Φ, ∫ r in Set.Ioi (0 : ℝ),
          ((r * coveringWeight σ (r ^ 2) : ℝ) : ℂ) *
            (⟪φ, coveringCoherentState σ r θ⟫_ℂ *
              ⟪coveringCoherentState σ r θ, ψ⟫_ℂ) := by
  rw [coveringResolutionForm_def, Measure.volume_eq_prod (α := ℝ) (β := ℝ)]
  have hi : IntegrableOn
      (fun p : ℝ × ℝ ↦ ((p.1 * coveringWeight σ (p.1 ^ 2) : ℝ) : ℂ) *
        (⟪φ, coveringCoherentState σ p.1 p.2⟫_ℂ *
          ⟪coveringCoherentState σ p.1 p.2, ψ⟫_ℂ))
      (Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (-Φ) Φ) (volume.prod volume) := by
    simpa only [← Measure.volume_eq_prod] using coveringResolutionForm_integrableOn hσ Φ φ ψ
  have hi_swap : IntegrableOn
      (fun z : ℝ × ℝ ↦ ((z.swap.1 * coveringWeight σ (z.swap.1 ^ 2) : ℝ) : ℂ) *
        (⟪φ, coveringCoherentState σ z.swap.1 z.swap.2⟫_ℂ *
          ⟪coveringCoherentState σ z.swap.1 z.swap.2, ψ⟫_ℂ))
      (Set.Ioo (-Φ) Φ ×ˢ Set.Ioi (0 : ℝ)) (volume.prod volume) := hi.swap
  rw [← MeasureTheory.setIntegral_prod_swap (Set.Ioi (0 : ℝ)) (Set.Ioo (-Φ) Φ),
    setIntegral_prod _ hi_swap, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le (by linarith)]
  simp only [Prod.swap_prod_mk]

/-- Exact single-sector factorization of `coveringResolutionForm` on
`(numberState n, numberState m)` (`eq8.4`). -/
theorem coveringResolutionForm_numberState (σ : ℝ) {Φ : ℝ} (hΦ : 0 ≤ Φ) (n m : ℕ) :
    coveringResolutionForm σ Φ (numberState n) (numberState m) =
      (((1 / (2 * Φ) : ℝ) : ℂ) *
          ∫ θ in (-Φ)..Φ, Complex.exp (Complex.I * (σ : ℂ) * ((n : ℂ) - m) * (θ : ℂ))) *
        ((((Real.sqrt (n.factorial : ℝ) * Real.sqrt (m.factorial : ℝ))⁻¹ *
            ∫ r in Set.Ioi (0 : ℝ),
              r ^ (((n + m : ℕ) : ℝ) * σ + 1) * coveringWeight σ (r ^ 2) *
                Real.exp (-r ^ (2 * σ)) : ℝ) : ℂ)) := by
  let f : ℝ → ℂ := fun r ↦
    (((Real.sqrt (n.factorial : ℝ) * Real.sqrt (m.factorial : ℝ))⁻¹ *
      (r ^ (((n + m : ℕ) : ℝ) * σ + 1) * coveringWeight σ (r ^ 2) *
        Real.exp (-r ^ (2 * σ))) : ℝ) : ℂ)
  let g : ℝ → ℂ := fun θ ↦ Complex.exp (Complex.I * (σ : ℂ) * ((n : ℂ) - m) * (θ : ℂ))
  have hcongr :
      Set.EqOn
        (fun p : ℝ × ℝ ↦
          ((p.1 * coveringWeight σ (p.1 ^ 2) : ℝ) : ℂ) *
            (⟪numberState n, coveringCoherentState σ p.1 p.2⟫_ℂ *
              ⟪coveringCoherentState σ p.1 p.2, numberState m⟫_ℂ))
        (fun p : ℝ × ℝ ↦ f p.1 * g p.2)
        (Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (-Φ) Φ) := by
    rintro ⟨r, θ⟩ ⟨hr, _⟩
    have hr0 : 0 < r := mem_Ioi.mp hr
    dsimp only
    rw [← inner_conj_symm (coveringCoherentState σ r θ) (numberState m),
      inner_numberState_coveringCoherentState hr0.le θ n,
      inner_numberState_coveringCoherentState hr0.le θ m]
    simp only [map_mul, map_div₀, Complex.conj_ofReal, ← Complex.exp_conj, map_neg, map_ofNat,
      Complex.conj_I]
    have hexp_r :
        Complex.exp (-((r ^ (2 * σ) : ℝ) : ℂ) / 2) *
          Complex.exp (-((r ^ (2 * σ) : ℝ) : ℂ) / 2) =
          ((Real.exp (-r ^ (2 * σ)) : ℝ) : ℂ) := by
      rw [← Complex.exp_add, show -((r ^ (2 * σ) : ℝ) : ℂ) / 2 +
          -((r ^ (2 * σ) : ℝ) : ℂ) / 2 = ((-r ^ (2 * σ) : ℝ) : ℂ) by push_cast; ring,
        ← Complex.ofReal_exp]
    have hrpow : r * r ^ ((n : ℝ) * σ) * r ^ ((m : ℝ) * σ) =
        r ^ (((n + m : ℕ) : ℝ) * σ + 1) := by
      nth_rw 1 [← Real.rpow_one r]
      rw [← Real.rpow_add hr0, ← Real.rpow_add hr0]
      congr 1; push_cast; ring
    have hexp_θ :
        Complex.exp (Complex.I * (((n : ℝ) * σ * θ : ℝ) : ℂ)) *
          Complex.exp (-Complex.I * (((m : ℝ) * σ * θ : ℝ) : ℂ)) = g θ := by
      rw [← Complex.exp_add]
      congr 1; push_cast; ring
    dsimp only [f]
    calc
      ((r * coveringWeight σ (r ^ 2) : ℝ) : ℂ) *
          (Complex.exp (-((r ^ (2 * σ) : ℝ) : ℂ) / 2) *
              (((r ^ ((n : ℝ) * σ) : ℝ) : ℂ) *
                  Complex.exp (Complex.I * (((n : ℝ) * σ * θ : ℝ) : ℂ)) /
                ((Real.sqrt (n.factorial : ℝ) : ℝ) : ℂ)) *
            (Complex.exp (-((r ^ (2 * σ) : ℝ) : ℂ) / 2) *
              (((r ^ ((m : ℝ) * σ) : ℝ) : ℂ) *
                  Complex.exp (-Complex.I * (((m : ℝ) * σ * θ : ℝ) : ℂ)) /
                ((Real.sqrt (m.factorial : ℝ) : ℝ) : ℂ))))
        = (((Real.sqrt (n.factorial : ℝ) * Real.sqrt (m.factorial : ℝ))⁻¹ *
              ((r * r ^ ((n : ℝ) * σ) * r ^ ((m : ℝ) * σ)) * coveringWeight σ (r ^ 2)) : ℝ) : ℂ) *
            (Complex.exp (-((r ^ (2 * σ) : ℝ) : ℂ) / 2) *
              Complex.exp (-((r ^ (2 * σ) : ℝ) : ℂ) / 2)) *
            (Complex.exp (Complex.I * (((n : ℝ) * σ * θ : ℝ) : ℂ)) *
              Complex.exp (-Complex.I * (((m : ℝ) * σ * θ : ℝ) : ℂ))) := by
            push_cast; ring
      _ = _ := by rw [hexp_r, hrpow, hexp_θ]; push_cast; ring
  rw [coveringResolutionForm_def,
    setIntegral_congr_fun (measurableSet_Ioi.prod measurableSet_Ioo) hcongr,
    Measure.volume_eq_prod (α := ℝ) (β := ℝ),
    setIntegral_prod_mul f g (Set.Ioi 0) (Set.Ioo (-Φ) Φ)]
  have hint_f : ∫ r in Set.Ioi (0 : ℝ), f r =
      (((Real.sqrt (n.factorial : ℝ) * Real.sqrt (m.factorial : ℝ))⁻¹ *
        ∫ r in Set.Ioi (0 : ℝ),
          r ^ (((n + m : ℕ) : ℝ) * σ + 1) * coveringWeight σ (r ^ 2) *
            Real.exp (-r ^ (2 * σ)) : ℝ) : ℂ) := by
    dsimp only [f]
    rw [integral_complex_ofReal, integral_const_mul]
  have hint_g : ∫ θ in Set.Ioo (-Φ) Φ, g θ = ∫ θ in (-Φ)..Φ, g θ := by
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (by linarith)]
  rw [hint_f, hint_g]
  ring

/-- Single-sector resolution-of-unity limit (`eq8.6`, `eq8.11` on number states). -/
theorem tendsto_coveringResolutionForm_numberState {σ : ℝ} (hσ : 0 < σ) (n m : ℕ) :
    Tendsto (fun Φ : ℝ ↦ coveringResolutionForm σ Φ (numberState n) (numberState m))
      atTop (𝓝 ⟪numberState n, numberState m⟫_ℂ) := by
  let R : ℂ :=
    (((Real.sqrt (n.factorial : ℝ) * Real.sqrt (m.factorial : ℝ))⁻¹ *
      ∫ r in Set.Ioi (0 : ℝ),
        r ^ (((n + m : ℕ) : ℝ) * σ + 1) * coveringWeight σ (r ^ 2) *
          Real.exp (-r ^ (2 * σ)) : ℝ) : ℂ)
  have hlim : Tendsto
      (fun Φ : ℝ ↦
        (((1 / (2 * Φ) : ℝ) : ℂ) *
          ∫ θ in (-Φ)..Φ, Complex.exp (Complex.I * (σ : ℂ) * ((n : ℂ) - m) * (θ : ℂ))) * R)
      atTop (𝓝 ((if m = n then (1 : ℂ) else 0) * R)) :=
    (tendsto_cesaro_exp_mul_sub hσ m n).mul_const R
  have heq : (if m = n then (1 : ℂ) else 0) * R = ⟪numberState n, numberState m⟫_ℂ := by
    rw [inner_numberState]
    by_cases hmn : m = n
    · subst hmn
      simp only [↓reduceIte, one_mul, R]
      have hfac : Real.sqrt (m.factorial : ℝ) * Real.sqrt (m.factorial : ℝ) = m.factorial :=
        Real.mul_self_sqrt (Nat.cast_nonneg _)
      have hmom := integral_coveringWeight_moment hσ m
      rw [hfac, show ((m + m : ℕ) : ℝ) * σ + 1 = 2 * (m : ℝ) * σ + 1 by push_cast; ring,
        hmom, Complex.ofReal_one]
    · rw [ite_eq_right_iff.mpr (fun h ↦ (hmn h).elim),
        ite_eq_right_iff.mpr (fun h ↦ (hmn h.symm).elim), zero_mul]
  rw [heq] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with Φ hΦ
  exact (coveringResolutionForm_numberState σ hΦ n m).symm

/-- Exact double-sum formula (`eq8.4`) on `FiniteParticleSubmodule ℂ`. -/
theorem coveringResolutionForm_eq_sum_of_mem_finiteParticleSubmodule {σ : ℝ} (hσ : 0 < σ)
    (Φ : ℝ) {φ ψ : SymFock ℂ}
    (hφ : φ ∈ FiniteParticleSubmodule ℂ) (hψ : ψ ∈ FiniteParticleSubmodule ℂ) :
    coveringResolutionForm σ Φ φ ψ =
      ∑ n ∈ (mem_finiteParticleSubmodule_iff.mp hφ).toFinset,
        ∑ m ∈ (mem_finiteParticleSubmodule_iff.mp hψ).toFinset,
          (⟪φ, numberState n⟫_ℂ * ⟪numberState m, ψ⟫_ℂ) *
            coveringResolutionForm σ Φ (numberState n) (numberState m) := by
  let sφ := (mem_finiteParticleSubmodule_iff.mp hφ).toFinset
  let sψ := (mem_finiteParticleSubmodule_iff.mp hψ).toFinset
  have hφ_eq : φ = ∑ n ∈ sφ, ⟪numberState n, φ⟫_ℂ • numberState n := by
    have hs := hasSum_inner_numberState_smul φ
    refine (hasSum_sum_of_ne_finset_zero (f := fun n ↦ ⟪numberState n, φ⟫_ℂ • numberState n)
      (s := sφ) fun n hn ↦ ?_).unique hs |>.symm
    have h0 : φ n = 0 := by
      by_contra hne
      exact hn ((mem_finiteParticleSubmodule_iff.mp hφ).mem_toFinset.mpr hne)
    rw [numberState_def, fockNumberVec_def, inner_sectorIncl_left, h0, inner_zero_right,
      zero_smul]
  have hψ_eq : ψ = ∑ m ∈ sψ, ⟪numberState m, ψ⟫_ℂ • numberState m := by
    have hs := hasSum_inner_numberState_smul ψ
    refine (hasSum_sum_of_ne_finset_zero (f := fun m ↦ ⟪numberState m, ψ⟫_ℂ • numberState m)
      (s := sψ) fun m hm ↦ ?_).unique hs |>.symm
    have h0 : ψ m = 0 := by
      by_contra hne
      exact hm ((mem_finiteParticleSubmodule_iff.mp hψ).mem_toFinset.mpr hne)
    rw [numberState_def, fockNumberVec_def, inner_sectorIncl_left, h0, inner_zero_right,
      zero_smul]
  have hsum_left : ∀ (u : SymFock ℂ) (s : Finset ℕ) (g : ℕ → SymFock ℂ),
      coveringResolutionForm σ Φ (∑ n ∈ s, g n) u =
        ∑ n ∈ s, coveringResolutionForm σ Φ (g n) u := by
    intro u s g
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      rw [Finset.sum_insert ha, coveringResolutionForm_add_left hσ, ih, Finset.sum_insert ha]
  have hsum_right : ∀ (u : SymFock ℂ) (s : Finset ℕ) (g : ℕ → SymFock ℂ),
      coveringResolutionForm σ Φ u (∑ m ∈ s, g m) =
        ∑ m ∈ s, coveringResolutionForm σ Φ u (g m) := by
    intro u s g
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      rw [Finset.sum_insert ha, coveringResolutionForm_add_right hσ, ih, Finset.sum_insert ha]
  nth_rw 1 [hφ_eq, hψ_eq]
  rw [hsum_left]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [coveringResolutionForm_smul_left, hsum_right, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [coveringResolutionForm_smul_right, inner_conj_symm]
  ring

/-- Diagonalized resolution-of-unity weight identity (`eq8.6`). -/
theorem tsum_coveringWeight_moment_inner {σ : ℝ} (hσ : 0 < σ) (φ ψ : SymFock ℂ) :
    ∑' n : ℕ,
      (((n.factorial : ℝ)⁻¹ *
        ∫ r in Set.Ioi (0 : ℝ),
          r ^ (2 * (n : ℝ) * σ + 1) * coveringWeight σ (r ^ 2) *
            Real.exp (-r ^ (2 * σ)) : ℝ) : ℂ) *
        (⟪φ, numberState n⟫_ℂ * ⟪numberState n, ψ⟫_ℂ) = ⟪φ, ψ⟫_ℂ := by
  simp_rw [integral_coveringWeight_moment hσ, Complex.ofReal_one, one_mul]
  exact tsum_inner_numberState_mul φ ψ

/-- **Klauder Covering-Space Resolution of Unity (`eq8.11`)**:
for every `0 < σ` and all `φ, ψ : SymFock ℂ`,
`coveringResolutionForm σ Φ φ ψ → ⟪φ, ψ⟫_ℂ` as `Φ → ∞`. -/
theorem tendsto_coveringResolutionForm {σ : ℝ} (hσ : 0 < σ) (φ ψ : SymFock ℂ) :
    Tendsto (fun Φ : ℝ ↦ coveringResolutionForm σ Φ φ ψ) atTop (𝓝 ⟪φ, ψ⟫_ℂ) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  let δ : ℝ := ε / (8 * (‖φ‖ + ‖ψ‖ + 1))
  have hδ : 0 < δ := by positivity
  have hφ_lim : Tendsto
      (fun K : ℕ ↦ ∑ n ∈ Finset.range K, ⟪numberState n, φ⟫_ℂ • numberState n)
      atTop (𝓝 φ) :=
    (hasSum_inner_numberState_smul φ).tendsto_sum_nat
  have hψ_lim : Tendsto
      (fun K : ℕ ↦ ∑ n ∈ Finset.range K, ⟪numberState n, ψ⟫_ℂ • numberState n)
      atTop (𝓝 ψ) :=
    (hasSum_inner_numberState_smul ψ).tendsto_sum_nat
  obtain ⟨K₁, hK₁⟩ := Metric.tendsto_atTop.mp hφ_lim (min δ 1) (lt_min hδ zero_lt_one)
  obtain ⟨K₂, hK₂⟩ := Metric.tendsto_atTop.mp hψ_lim (min δ 1) (lt_min hδ zero_lt_one)
  let φ₀ : SymFock ℂ := ∑ n ∈ Finset.range K₁, ⟪numberState n, φ⟫_ℂ • numberState n
  let ψ₀ : SymFock ℂ := ∑ m ∈ Finset.range K₂, ⟪numberState m, ψ⟫_ℂ • numberState m
  have hφ₀_dist : ‖φ - φ₀‖ < min δ 1 := by
    rw [← dist_eq_norm, dist_comm]
    exact hK₁ K₁ le_rfl
  have hψ₀_dist : ‖ψ - ψ₀‖ < min δ 1 := by
    rw [← dist_eq_norm, dist_comm]
    exact hK₂ K₂ le_rfl
  have hφ₀_norm : ‖φ₀‖ ≤ ‖φ‖ + 1 := by
    calc
      ‖φ₀‖ = ‖φ - (φ - φ₀)‖ := by simp
      _ ≤ ‖φ‖ + ‖φ - φ₀‖ := norm_sub_le _ _
      _ ≤ ‖φ‖ + 1 := by linarith [hφ₀_dist.le.trans (min_le_right δ 1)]
  have hφ₀ψ₀_lim :
      Tendsto (fun Φ : ℝ ↦ coveringResolutionForm σ Φ φ₀ ψ₀) atTop (𝓝 ⟪φ₀, ψ₀⟫_ℂ) := by
    have hsum :
        Tendsto
          (fun Φ : ℝ ↦
            ∑ n ∈ Finset.range K₁, ∑ m ∈ Finset.range K₂,
              (conj ⟪numberState n, φ⟫_ℂ * ⟪numberState m, ψ⟫_ℂ) *
                coveringResolutionForm σ Φ (numberState n) (numberState m))
          atTop
          (𝓝 (∑ n ∈ Finset.range K₁, ∑ m ∈ Finset.range K₂,
            (conj ⟪numberState n, φ⟫_ℂ * ⟪numberState m, ψ⟫_ℂ) *
              ⟪numberState n, numberState m⟫_ℂ)) := by
      refine tendsto_finsetSum _ fun n _ ↦ tendsto_finsetSum _ fun m _ ↦ ?_
      exact (tendsto_coveringResolutionForm_numberState hσ n m).const_mul _
    have hsum_eq : ∀ Φ : ℝ,
        coveringResolutionForm σ Φ φ₀ ψ₀ =
        ∑ n ∈ Finset.range K₁, ∑ m ∈ Finset.range K₂,
          (conj ⟪numberState n, φ⟫_ℂ * ⟪numberState m, ψ⟫_ℂ) *
            coveringResolutionForm σ Φ (numberState n) (numberState m) := by
      intro Φ
      have hleft : ∀ s : Finset ℕ, ∀ u : SymFock ℂ,
          coveringResolutionForm σ Φ (∑ n ∈ s, ⟪numberState n, φ⟫_ℂ • numberState n) u =
            ∑ n ∈ s, conj ⟪numberState n, φ⟫_ℂ *
              coveringResolutionForm σ Φ (numberState n) u := fun s u ↦ by
        induction s using Finset.induction_on with
        | empty => simp
        | @insert a s ha ih =>
          rw [Finset.sum_insert ha, coveringResolutionForm_add_left hσ,
            coveringResolutionForm_smul_left, ih, Finset.sum_insert ha]
      have hright : ∀ s : Finset ℕ, ∀ u : SymFock ℂ,
          coveringResolutionForm σ Φ u (∑ m ∈ s, ⟪numberState m, ψ⟫_ℂ • numberState m) =
            ∑ m ∈ s, ⟪numberState m, ψ⟫_ℂ *
              coveringResolutionForm σ Φ u (numberState m) := fun s u ↦ by
        induction s using Finset.induction_on with
        | empty => simp
        | @insert a s ha ih =>
          rw [Finset.sum_insert ha, coveringResolutionForm_add_right hσ,
            coveringResolutionForm_smul_right, ih, Finset.sum_insert ha]
      rw [show φ₀ = ∑ n ∈ Finset.range K₁, ⟪numberState n, φ⟫_ℂ • numberState n from rfl, hleft]
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      rw [show ψ₀ = ∑ m ∈ Finset.range K₂, ⟪numberState m, ψ⟫_ℂ • numberState m from rfl,
        hright, Finset.mul_sum]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      ring
    have hinner_eq :
        (∑ n ∈ Finset.range K₁, ∑ m ∈ Finset.range K₂,
          (conj ⟪numberState n, φ⟫_ℂ * ⟪numberState m, ψ⟫_ℂ) *
            ⟪numberState n, numberState m⟫_ℂ) = ⟪φ₀, ψ₀⟫_ℂ := by
      symm
      dsimp only [φ₀, ψ₀]
      rw [sum_inner]
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      rw [inner_sum]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [inner_smul_left, inner_smul_right]
      ring
    rw [hinner_eq] at hsum
    exact hsum.congr fun Φ ↦ (hsum_eq Φ).symm
  obtain ⟨M₀, hM₀⟩ := Metric.tendsto_atTop.mp hφ₀ψ₀_lim (ε / 4) (by linarith)
  refine ⟨max M₀ (Real.pi / σ), fun Φ hΦ ↦ ?_⟩
  have hΦ_ge_M₀ : M₀ ≤ Φ := (le_max_left _ _).trans hΦ
  have hΦ_ge_pi : Real.pi / σ ≤ Φ := (le_max_right _ _).trans hΦ
  have hΦ_pos : 0 < Φ := lt_of_lt_of_le (div_pos Real.pi_pos hσ) hΦ_ge_pi
  have hC_le : 1 + Real.pi / (σ * Φ) ≤ 2 := by
    have hpi : Real.pi / (σ * Φ) ≤ 1 := by
      rw [div_le_one (mul_pos hσ hΦ_pos), ← div_le_iff₀' hσ]
      exact hΦ_ge_pi
    linarith
  have h1 : ‖coveringResolutionForm σ Φ (φ - φ₀) ψ‖ ≤ 2 * (δ * ‖ψ‖) := by
    have hle := coveringResolutionForm_norm_le hσ hΦ_pos (φ - φ₀) ψ
    have hφ_le : ‖φ - φ₀‖ ≤ δ := hφ₀_dist.le.trans (min_le_left δ 1)
    calc
      ‖coveringResolutionForm σ Φ (φ - φ₀) ψ‖
        ≤ (1 + Real.pi / (σ * Φ)) * ‖φ - φ₀‖ * ‖ψ‖ := hle
      _ ≤ 2 * δ * ‖ψ‖ := by gcongr
      _ = 2 * (δ * ‖ψ‖) := by ring
  have h2 : ‖coveringResolutionForm σ Φ φ₀ (ψ - ψ₀)‖ ≤ 2 * (‖φ₀‖ * δ) := by
    have hle := coveringResolutionForm_norm_le hσ hΦ_pos φ₀ (ψ - ψ₀)
    have hψ_le : ‖ψ - ψ₀‖ ≤ δ := hψ₀_dist.le.trans (min_le_left δ 1)
    calc
      ‖coveringResolutionForm σ Φ φ₀ (ψ - ψ₀)‖
        ≤ (1 + Real.pi / (σ * Φ)) * ‖φ₀‖ * ‖ψ - ψ₀‖ := hle
      _ ≤ 2 * ‖φ₀‖ * δ := by gcongr
      _ = 2 * (‖φ₀‖ * δ) := by ring
  have h3 : ‖coveringResolutionForm σ Φ φ₀ ψ₀ - ⟪φ₀, ψ₀⟫_ℂ‖ < ε / 4 := by
    rw [← dist_eq_norm]
    exact hM₀ Φ hΦ_ge_M₀
  have h4 : ‖⟪φ₀, ψ₀⟫_ℂ - ⟪φ, ψ⟫_ℂ‖ ≤ δ * ‖ψ‖ + ‖φ₀‖ * δ := by
    have hsub : ⟪φ₀, ψ₀⟫_ℂ - ⟪φ, ψ⟫_ℂ = -⟪φ - φ₀, ψ⟫_ℂ - ⟪φ₀, ψ - ψ₀⟫_ℂ := by
      rw [inner_sub_left, inner_sub_right]; ring
    rw [hsub]
    have hφ_le : ‖φ - φ₀‖ ≤ δ := hφ₀_dist.le.trans (min_le_left δ 1)
    have hψ_le : ‖ψ - ψ₀‖ ≤ δ := hψ₀_dist.le.trans (min_le_left δ 1)
    calc
      ‖-⟪φ - φ₀, ψ⟫_ℂ - ⟪φ₀, ψ - ψ₀⟫_ℂ‖
        ≤ ‖-⟪φ - φ₀, ψ⟫_ℂ‖ + ‖⟪φ₀, ψ - ψ₀⟫_ℂ‖ := norm_sub_le _ _
      _ = ‖⟪φ - φ₀, ψ⟫_ℂ‖ + ‖⟪φ₀, ψ - ψ₀⟫_ℂ‖ := by rw [norm_neg]
      _ ≤ ‖φ - φ₀‖ * ‖ψ‖ + ‖φ₀‖ * ‖ψ - ψ₀‖ :=
          add_le_add (norm_inner_le_norm _ _) (norm_inner_le_norm _ _)
      _ ≤ δ * ‖ψ‖ + ‖φ₀‖ * δ := by gcongr
  have hsplit :
      coveringResolutionForm σ Φ φ ψ - ⟪φ, ψ⟫_ℂ =
        coveringResolutionForm σ Φ (φ - φ₀) ψ + coveringResolutionForm σ Φ φ₀ (ψ - ψ₀) +
          (coveringResolutionForm σ Φ φ₀ ψ₀ - ⟪φ₀, ψ₀⟫_ℂ) + (⟪φ₀, ψ₀⟫_ℂ - ⟪φ, ψ⟫_ℂ) := by
    have hφ_eq : φ = (φ - φ₀) + φ₀ := (sub_add_cancel φ φ₀).symm
    have hψ_eq : ψ = (ψ - ψ₀) + ψ₀ := (sub_add_cancel ψ ψ₀).symm
    conv_lhs =>
      lhs
      rw [hφ_eq, coveringResolutionForm_add_left hσ Φ (φ - φ₀) φ₀ ψ]
      rhs
      rw [hψ_eq, coveringResolutionForm_add_right hσ Φ φ₀ (ψ - ψ₀) ψ₀]
    ring
  have hsum_δ : 3 * (δ * (‖φ₀‖ + ‖ψ‖)) ≤ 3 * (ε / 8) := by
    have hle1 : ‖φ₀‖ + ‖ψ‖ ≤ ‖φ‖ + ‖ψ‖ + 1 := by linarith
    have hmul : δ * (‖φ₀‖ + ‖ψ‖) ≤ ε / 8 := by
      dsimp only [δ]
      calc
        ε / (8 * (‖φ‖ + ‖ψ‖ + 1)) * (‖φ₀‖ + ‖ψ‖)
          ≤ ε / (8 * (‖φ‖ + ‖ψ‖ + 1)) * (‖φ‖ + ‖ψ‖ + 1) := by gcongr
        _ = ε / 8 := by
          have hden : ‖φ‖ + ‖ψ‖ + 1 ≠ 0 := by positivity
          field_simp [hden]
    linarith
  rw [dist_eq_norm, hsplit]
  calc
    ‖coveringResolutionForm σ Φ (φ - φ₀) ψ + coveringResolutionForm σ Φ φ₀ (ψ - ψ₀) +
        (coveringResolutionForm σ Φ φ₀ ψ₀ - ⟪φ₀, ψ₀⟫_ℂ) + (⟪φ₀, ψ₀⟫_ℂ - ⟪φ, ψ⟫_ℂ)‖
      ≤ ‖coveringResolutionForm σ Φ (φ - φ₀) ψ‖ + ‖coveringResolutionForm σ Φ φ₀ (ψ - ψ₀)‖ +
          ‖coveringResolutionForm σ Φ φ₀ ψ₀ - ⟪φ₀, ψ₀⟫_ℂ‖ + ‖⟪φ₀, ψ₀⟫_ℂ - ⟪φ, ψ⟫_ℂ‖ := by
        grw [norm_add_le, norm_add_le, norm_add_le]
    _ < 2 * (δ * ‖ψ‖) + 2 * (‖φ₀‖ * δ) + ε / 4 + (δ * ‖ψ‖ + ‖φ₀‖ * δ) := by
        linarith [h1, h2, h3, h4]
    _ = 3 * (δ * (‖φ₀‖ + ‖ψ‖)) + ε / 4 := by ring
    _ ≤ 3 * (ε / 8) + ε / 4 := by linarith
    _ < ε := by linarith

end Papers.arxiv_2302_07563
