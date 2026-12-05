module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Evgeniya Burtseva, Lech Maligranda, "A new
   result on boundedness of the Riesz potential in central Morrey-Orlicz spaces",
   arXiv:2302.09538, https://arxiv.org/abs/2302.09538. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2302_09538.Maximal
public import Papers.arxiv_2302_09538.Properties

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.SpecialFunctions.Pow.Integral
import TauCeti.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Integral Conditions and Dyadic Kernel Estimates for the Riesz Potential

This module formalizes the integral compatibility conditions `(1)`, `(2')`, and `(2)`, the
parameter-regime predicate `Theorem1ParamHyp`, the implication `(2) → (2')`, dyadic shell/ball
estimates, local integrability, and almost-everywhere Bochner integrability of the Riesz kernel
for functions in central Morrey–Orlicz spaces (formalized in Lean with standard Lean axioms).

## Main declarations

* **Integral conditions and parameter predicate**: `CondPhi14`, `CondOrlicz15_2`, `CondOrlicz15`,
  `CondOrlicz15.pos`, `Theorem1ParamHyp`, `condOrlicz15_imp_condOrlicz15_2`, and
  `condOrlicz15_imp_condOrlicz15_2_max`.
* **Ball volumes and dyadic shell estimates**: `ball_volume_eq_ofReal`,
  `ball_volume_toReal_eq`, `ball_volume_toReal_pos`, `dyadic_shell_kernel_step`,
  `far_rieszPotential_le`, `ae_integrable_rieszPotentialReal`,
  `locallyIntegrable_rieszPotentialReal`, and explicit constants `constC5`–`constC9`.

## Source correspondence

Corresponds to `main.tex`, Section 2: conditions `\eqref{Phi14}`,
`\eqref{Orlicz15-2}`, `\eqref{Orlicz15}`, the implication `(2) → (2')`, and the dyadic
preliminaries of the proof of Theorem 1.

## Formalization Notes

None in this module.
-/

@[expose] public noncomputable section

namespace Papers.arxiv_2302_09538

open Filter MeasureTheory Metric PaperLib Set Topology
open scoped ENNReal NNReal

section Conditions

/-- Integral condition `(1)` (`\eqref{Phi14}`): `1 ≤ C₁` and
`∫_{u}^{∞} t ^ (α / n - 1) Φ⁻¹(t ^ (λ - 1)) dt ≤ C₁ Ψ⁻¹(u ^ (μ - 1))` for all `u > 0`. -/
def CondPhi14 (n : ℕ) (α lam mu C₁ : ℝ) (Φ Ψ : MusielakOrliczSeq.OrliczFun) : Prop :=
  1 ≤ C₁ ∧ ∀ u : ℝ, 0 < u →
    ∫⁻ t in Set.Ioi u, ENNReal.ofReal (t ^ (α / n - 1) * Φ.inv (t ^ (lam - 1))) ≤
      ENNReal.ofReal (C₁ * Ψ.inv (u ^ (mu - 1)))

/-- Definitional unfolding of `CondPhi14`. -/
theorem condPhi14_def (n : ℕ) (α lam mu C₁ : ℝ) (Φ Ψ : MusielakOrliczSeq.OrliczFun) :
    CondPhi14 n α lam mu C₁ Φ Ψ =
      (1 ≤ C₁ ∧ ∀ u : ℝ, 0 < u →
        ∫⁻ t in Set.Ioi u, ENNReal.ofReal (t ^ (α / n - 1) * Φ.inv (t ^ (lam - 1))) ≤
          ENNReal.ofReal (C₁ * Ψ.inv (u ^ (mu - 1)))) := rfl

/-- Simp/grind equivalence characterization of `CondPhi14`. -/
@[simp, grind =]
theorem condPhi14_iff (n : ℕ) (α lam mu C₁ : ℝ) (Φ Ψ : MusielakOrliczSeq.OrliczFun) :
    CondPhi14 n α lam mu C₁ Φ Ψ ↔
      1 ≤ C₁ ∧ ∀ u : ℝ, 0 < u →
        ∫⁻ t in Set.Ioi u, ENNReal.ofReal (t ^ (α / n - 1) * Φ.inv (t ^ (lam - 1))) ≤
          ENNReal.ofReal (C₁ * Ψ.inv (u ^ (mu - 1))) := Iff.rfl

/-- Weakened integral condition `(2')` (`\eqref{Orlicz15-2}`): `1 ≤ C₂` and
`u ^ (α / n) Φ⁻¹(r ^ λ / u) + ∫_{u}^{r} t ^ (α / n - 1) Φ⁻¹(r ^ λ / t) dt ≤ C₂ Ψ⁻¹(r ^ μ / u)`
for all `0 < u < r`. -/
def CondOrlicz15_2 (n : ℕ) (α lam mu C₂ : ℝ) (Φ Ψ : MusielakOrliczSeq.OrliczFun) : Prop :=
  1 ≤ C₂ ∧ ∀ u r : ℝ, 0 < u → u < r →
    ENNReal.ofReal (u ^ (α / n) * Φ.inv (r ^ lam / u)) +
        ∫⁻ t in Set.Ioc u r, ENNReal.ofReal (t ^ (α / n - 1) * Φ.inv (r ^ lam / t)) ≤
      ENNReal.ofReal (C₂ * Ψ.inv (r ^ mu / u))

/-- Definitional unfolding of `CondOrlicz15_2`. -/
theorem condOrlicz15_2_def (n : ℕ) (α lam mu C₂ : ℝ) (Φ Ψ : MusielakOrliczSeq.OrliczFun) :
    CondOrlicz15_2 n α lam mu C₂ Φ Ψ =
      (1 ≤ C₂ ∧ ∀ u r : ℝ, 0 < u → u < r →
        ENNReal.ofReal (u ^ (α / n) * Φ.inv (r ^ lam / u)) +
            ∫⁻ t in Set.Ioc u r, ENNReal.ofReal (t ^ (α / n - 1) * Φ.inv (r ^ lam / t)) ≤
          ENNReal.ofReal (C₂ * Ψ.inv (r ^ mu / u))) := rfl

/-- Simp/grind equivalence characterization of `CondOrlicz15_2`. -/
@[simp, grind =]
theorem condOrlicz15_2_iff (n : ℕ) (α lam mu C₂ : ℝ) (Φ Ψ : MusielakOrliczSeq.OrliczFun) :
    CondOrlicz15_2 n α lam mu C₂ Φ Ψ ↔
      1 ≤ C₂ ∧ ∀ u r : ℝ, 0 < u → u < r →
        ENNReal.ofReal (u ^ (α / n) * Φ.inv (r ^ lam / u)) +
            ∫⁻ t in Set.Ioc u r, ENNReal.ofReal (t ^ (α / n - 1) * Φ.inv (r ^ lam / t)) ≤
          ENNReal.ofReal (C₂ * Ψ.inv (r ^ mu / u)) := Iff.rfl

/-- Stronger integral condition `(2)` (`\eqref{Orlicz15}`):
`∫_{u}^{∞} t ^ (α / n - 1) Φ⁻¹(r ^ λ / t) dt ≤ C₄ Ψ⁻¹(r ^ μ / u)` for all `u, r > 0`. -/
def CondOrlicz15 (n : ℕ) (α lam mu C₄ : ℝ) (Φ Ψ : MusielakOrliczSeq.OrliczFun) : Prop :=
  ∀ u r : ℝ, 0 < u → 0 < r →
    ∫⁻ t in Set.Ioi u, ENNReal.ofReal (t ^ (α / n - 1) * Φ.inv (r ^ lam / t)) ≤
      ENNReal.ofReal (C₄ * Ψ.inv (r ^ mu / u))

/-- Definitional unfolding of `CondOrlicz15`. -/
theorem condOrlicz15_def (n : ℕ) (α lam mu C₄ : ℝ) (Φ Ψ : MusielakOrliczSeq.OrliczFun) :
    CondOrlicz15 n α lam mu C₄ Φ Ψ =
      (∀ u r : ℝ, 0 < u → 0 < r →
        ∫⁻ t in Set.Ioi u, ENNReal.ofReal (t ^ (α / n - 1) * Φ.inv (r ^ lam / t)) ≤
          ENNReal.ofReal (C₄ * Ψ.inv (r ^ mu / u))) := rfl

/-- Simp/grind equivalence characterization of `CondOrlicz15`. -/
@[simp, grind =]
theorem condOrlicz15_iff (n : ℕ) (α lam mu C₄ : ℝ) (Φ Ψ : MusielakOrliczSeq.OrliczFun) :
    CondOrlicz15 n α lam mu C₄ Φ Ψ ↔
      ∀ u r : ℝ, 0 < u → 0 < r →
        ∫⁻ t in Set.Ioi u, ENNReal.ofReal (t ^ (α / n - 1) * Φ.inv (r ^ lam / t)) ≤
          ENNReal.ofReal (C₄ * Ψ.inv (r ^ mu / u)) := Iff.rfl

/-- Parameter regime for Theorem 1: `0 < λ, μ < 1` with `λ ≠ μ`, or `λ = 0` and `0 ≤ μ < 1`. -/
def Theorem1ParamHyp (lam mu : ℝ) : Prop :=
  (0 < lam ∧ lam < 1 ∧ 0 < mu ∧ mu < 1 ∧ lam ≠ mu) ∨ (lam = 0 ∧ 0 ≤ mu ∧ mu < 1)

/-- Definitional unfolding of `Theorem1ParamHyp`. -/
theorem theorem1ParamHyp_def (lam mu : ℝ) :
    Theorem1ParamHyp lam mu =
      ((0 < lam ∧ lam < 1 ∧ 0 < mu ∧ mu < 1 ∧ lam ≠ mu) ∨ (lam = 0 ∧ 0 ≤ mu ∧ mu < 1)) := rfl

/-- Simp/grind equivalence characterization of `Theorem1ParamHyp`. -/
@[simp, grind =]
theorem theorem1ParamHyp_iff (lam mu : ℝ) :
    Theorem1ParamHyp lam mu ↔
      (0 < lam ∧ lam < 1 ∧ 0 < mu ∧ mu < 1 ∧ lam ≠ mu) ∨ (lam = 0 ∧ 0 ≤ mu ∧ mu < 1) := Iff.rfl

/-- Parameter bounds `[0, 1)` extracted from `Theorem1ParamHyp`. -/
theorem theorem1ParamHyp_bounds {lam mu : ℝ} (h : Theorem1ParamHyp lam mu) :
    0 ≤ lam ∧ lam < 1 ∧ 0 ≤ mu ∧ mu < 1 := by
  rcases h with ⟨h1, h2, h3, h4, _⟩ | ⟨rfl, h3, h4⟩
  · exact ⟨h1.le, h2, h3.le, h4⟩
  · exact ⟨le_rfl, zero_lt_one, h3, h4⟩

/-- Global monotonicity of `Φ.inv` on `ℝ` (equal to `0` on `(-∞, 0]`). -/
theorem orliczFun_inv_mono (Φ : MusielakOrliczSeq.OrliczFun) : Monotone Φ.inv := by
  intro a b hab
  rcases le_or_gt b 0 with hb | hb
  · rw [Φ.inv_of_nonpos (hab.trans hb), Φ.inv_of_nonpos hb]
  · rcases le_or_gt a 0 with ha | ha
    · rw [Φ.inv_of_nonpos ha]; exact Φ.inv_nonneg b
    · exact Φ.monotoneOn_inv ha.le hb.le hab

/-- Any constant `C₄` witnessing `CondOrlicz15` must be strictly positive. -/
theorem CondOrlicz15.pos {n : ℕ} {α lam mu C₄ : ℝ} {Φ Ψ : MusielakOrliczSeq.OrliczFun}
    (h : CondOrlicz15 n α lam mu C₄ Φ Ψ) : 0 < C₄ := by
  have h11 : ∫⁻ t in Set.Ioi (1 : ℝ),
      ENNReal.ofReal (t ^ (α / n - 1) * Φ.inv ((1 : ℝ) ^ lam / t)) ≤
        ENNReal.ofReal (C₄ * Ψ.inv ((1 : ℝ) ^ mu / 1)) := h 1 1 zero_lt_one zero_lt_one
  have hle_Ioc : ∫⁻ t in Set.Ioc (1 : ℝ) 2,
      ENNReal.ofReal (t ^ (α / n - 1) * Φ.inv ((1 : ℝ) ^ lam / t)) ≤
        ENNReal.ofReal (C₄ * Ψ.inv ((1 : ℝ) ^ mu / 1)) :=
    (lintegral_mono_set Set.Ioc_subset_Ioi_self).trans h11
  have hmeas : Measurable fun t : ℝ ↦
      ENNReal.ofReal (t ^ (α / n - 1) * Φ.inv ((1 : ℝ) ^ lam / t)) :=
    ENNReal.measurable_ofReal.comp ((measurable_id.pow_const _).mul
      ((orliczFun_inv_mono Φ).measurable.comp (measurable_const.div measurable_id)))
  have hsupp : Set.Ioc (1 : ℝ) 2 ⊆
      Function.support fun t : ℝ ↦
        ENNReal.ofReal (t ^ (α / n - 1) * Φ.inv ((1 : ℝ) ^ lam / t)) := fun t ht ↦ by
    have ht0 : 0 < t := zero_lt_one.trans ht.1
    refine (ENNReal.ofReal_pos.2 (mul_pos (Real.rpow_pos_of_pos ht0 _)
      (Φ.inv_pos_of_pos (div_pos (Real.rpow_pos_of_pos zero_lt_one _) ht0)))).ne'
  have hIoc_pos : 0 < ∫⁻ t in Set.Ioc (1 : ℝ) 2,
      ENNReal.ofReal (t ^ (α / n - 1) * Φ.inv ((1 : ℝ) ^ lam / t)) :=
    (lintegral_pos_iff_support hmeas).2
      (lt_of_lt_of_le (by simp) (measure_mono hsupp))
  have hmul_pos : 0 < C₄ * Ψ.inv ((1 : ℝ) ^ mu / 1) :=
    ENNReal.ofReal_pos.1 (lt_of_lt_of_le hIoc_pos hle_Ioc)
  exact pos_of_mul_pos_left hmul_pos
    (Ψ.inv_pos_of_pos (div_pos (Real.rpow_pos_of_pos zero_lt_one _) zero_lt_one)).le

/-- Sublinearity of `Φ.inv` for scalars `c ≥ 1`: `Φ.inv (c * y) ≤ c * Φ.inv y`. -/
theorem orliczFun_inv_mul_le (Φ : MusielakOrliczSeq.OrliczFun) {c y : ℝ} (hc : 1 ≤ c)
    (hy : 0 ≤ y) : Φ.inv (c * y) ≤ c * Φ.inv y := by
  have hc0 : 0 < c := zero_lt_one.trans_le hc
  rw [Φ.inv_le_iff (mul_nonneg hc0.le hy) (mul_nonneg hc0.le (Φ.inv_nonneg y))]
  have hsc := Φ.map_div_le hc (mul_nonneg hc0.le (Φ.inv_nonneg y))
  rw [mul_div_cancel_left₀ _ hc0.ne', Φ.apply_inv hy] at hsc; exact (le_div_iff₀' hc0).1 hsc

private lemma lintegral_Ioc_inv_eq {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    ∫⁻ t in Set.Ioc a b, ENNReal.ofReal t⁻¹ = ENNReal.ofReal (Real.log (b / a)) := by
  have hcont : ContinuousOn (fun t : ℝ ↦ t⁻¹) (Set.Icc a b) :=
    continuousOn_inv₀.mono fun _ ht ↦ (ha.trans_le ht.1).ne'
  have hint : IntegrableOn (fun t : ℝ ↦ t⁻¹) (Set.Ioc a b) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le (μ := volume) hab).1
      (hcont.intervalIntegrable_of_Icc hab)
  have hnn : 0 ≤ᵐ[volume.restrict (Set.Ioc a b)] fun t : ℝ ↦ t⁻¹ := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    exact inv_nonneg.2 (ha.trans ht.1).le
  rw [← ofReal_integral_eq_lintegral_ofReal hint hnn, ← intervalIntegral.integral_of_le hab,
    integral_inv_of_pos ha (ha.trans_le hab)]

/-- Lower bound for `∫⁻ t in Set.Ioc a₁ a₂, ENNReal.ofReal (t ^ (α / n - 1) * g t)` when `g` is
bounded below by `m ≥ 0` on `Ioc a₁ a₂`. -/
theorem lower_Ioc_rpow_mul_le {a₁ a₂ α : ℝ} {n : ℕ} (ha₁ : 0 < a₁) (ha₂ : a₁ ≤ a₂)
    (hα : 0 ≤ α) {m : ℝ} (hm : 0 ≤ m) {g : ℝ → ℝ} (hg : ∀ t ∈ Set.Ioc a₁ a₂, m ≤ g t) :
    ENNReal.ofReal (a₁ ^ (α / n) * Real.log (a₂ / a₁) * m) ≤
      ∫⁻ t in Set.Ioc a₁ a₂, ENNReal.ofReal (t ^ (α / n - 1) * g t) := by
  have ha₁_pow : 0 ≤ a₁ ^ (α / n) := Real.rpow_nonneg ha₁.le _
  calc ENNReal.ofReal (a₁ ^ (α / n) * Real.log (a₂ / a₁) * m)
      = ENNReal.ofReal (a₁ ^ (α / n) * m) * ENNReal.ofReal (Real.log (a₂ / a₁)) := by
        rw [← ENNReal.ofReal_mul (mul_nonneg ha₁_pow hm)]; congr 1; ring
    _ = ENNReal.ofReal (a₁ ^ (α / n) * m) * ∫⁻ t in Set.Ioc a₁ a₂, ENNReal.ofReal t⁻¹ := by
        rw [lintegral_Ioc_inv_eq ha₁ ha₂]
    _ = ∫⁻ t in Set.Ioc a₁ a₂, ENNReal.ofReal (a₁ ^ (α / n) * m * t⁻¹) := by
        rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        exact setLIntegral_congr_fun measurableSet_Ioc fun t _ ↦ by
          rw [← ENNReal.ofReal_mul (mul_nonneg ha₁_pow hm)]
    _ ≤ _ := setLIntegral_mono' measurableSet_Ioc fun t ht ↦ by
        have ht0 : 0 < t := ha₁.trans ht.1
        refine ENNReal.ofReal_le_ofReal ?_
        calc a₁ ^ (α / n) * m * t⁻¹
            ≤ t ^ (α / n) * g t * t⁻¹ := mul_le_mul_of_nonneg_right (mul_le_mul
              (Real.rpow_le_rpow ha₁.le ht.1.le (div_nonneg hα (Nat.cast_nonneg n))) (hg t ht) hm
              (Real.rpow_nonneg ht0.le _)) (inv_nonneg.2 ht0.le)
          _ = t ^ (α / n - 1) * g t := by
              rw [mul_right_comm, sub_eq_add_neg, Real.rpow_add ht0, Real.rpow_neg_one]

/-- The stronger condition `(2)` (`CondOrlicz15`) implies `(2')` (`CondOrlicz15_2`) with constant
`(2 / Real.log 2 + 1) * C₄` whenever `1 ≤ C₄`. -/
theorem condOrlicz15_imp_condOrlicz15_2 {n : ℕ} {α lam mu C₄ : ℝ}
    {Φ Ψ : MusielakOrliczSeq.OrliczFun} (hC₄ : 1 ≤ C₄) (hα : 0 < α)
    (h : CondOrlicz15 n α lam mu C₄ Φ Ψ) :
    CondOrlicz15_2 n α lam mu ((2 / Real.log 2 + 1) * C₄) Φ Ψ := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hC₄0 : 0 < C₄ := zero_lt_one.trans_le hC₄
  refine ⟨one_le_mul_of_one_le_of_one_le (by linarith [div_pos zero_lt_two hlog2]) hC₄,
    fun u r hu hur ↦ ?_⟩
  have hcond := h u r hu (hu.trans hur)
  have hIoc : ∫⁻ t in Set.Ioc u r, ENNReal.ofReal (t ^ (α / n - 1) * Φ.inv (r ^ lam / t)) ≤
      ENNReal.ofReal (C₄ * Ψ.inv (r ^ mu / u)) :=
    (lintegral_mono_set Set.Ioc_subset_Ioi_self).trans hcond
  have hlow := lower_Ioc_rpow_mul_le (n := n) hu (by linarith : u ≤ 2 * u) hα.le
    (div_nonneg (Φ.inv_nonneg _) zero_le_two) (g := fun t ↦ Φ.inv (r ^ lam / t)) fun t ht ↦ by
      have h1 : Φ.inv (r ^ lam / u) / 2 ≤ Φ.inv (r ^ lam / (2 * u)) := (div_le_iff₀' zero_lt_two).2
        (by
          rw [show r ^ lam / u = 2 * (r ^ lam / (2 * u)) by ring]
          exact orliczFun_inv_mul_le Φ one_le_two
            (div_nonneg (Real.rpow_nonneg (hu.trans hur).le _) (by positivity)))
      exact h1.trans (orliczFun_inv_mono Φ (div_le_div_of_nonneg_left
        (Real.rpow_nonneg (hu.trans hur).le _) (hu.trans ht.1) ht.2))
  have hlower : ENNReal.ofReal ((Real.log 2 / 2) * (u ^ (α / n) * Φ.inv (r ^ lam / u))) ≤
      ∫⁻ t in Set.Ioi u, ENNReal.ofReal (t ^ (α / n - 1) * Φ.inv (r ^ lam / t)) := by
    refine le_trans ?_ (hlow.trans (lintegral_mono_set Set.Ioc_subset_Ioi_self))
    rw [mul_div_cancel_right₀ 2 hu.ne']; exact le_of_eq (congrArg ENNReal.ofReal (by ring))
  have hpt_le : ENNReal.ofReal (u ^ (α / n) * Φ.inv (r ^ lam / u)) ≤
      ENNReal.ofReal ((2 / Real.log 2) * C₄ * Ψ.inv (r ^ mu / u)) := by
    have hmul := mul_le_mul_of_nonneg_left (hlower.trans hcond)
      (zero_le : 0 ≤ ENNReal.ofReal (2 / Real.log 2))
    rw [← ENNReal.ofReal_mul (div_nonneg zero_le_two hlog2.le),
      ← ENNReal.ofReal_mul (div_nonneg zero_le_two hlog2.le)] at hmul
    refine le_trans ?_ (hmul.trans_eq (congrArg ENNReal.ofReal (by ring)))
    exact le_of_eq (congrArg ENNReal.ofReal (by field_simp [hlog2.ne']))
  have hPsi_nn := Ψ.inv_nonneg (r ^ mu / u)
  refine (add_le_add hpt_le hIoc).trans_eq ?_
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)]; congr 1; ring

/-- The stronger condition `(2)` (`CondOrlicz15`) implies `(2')` (`CondOrlicz15_2`) without
requiring `1 ≤ C₄`, replacing `C₄` by `max 1 C₄`. -/
theorem condOrlicz15_imp_condOrlicz15_2_max {n : ℕ} {α lam mu C₄ : ℝ}
    {Φ Ψ : MusielakOrliczSeq.OrliczFun} (hα : 0 < α) (h : CondOrlicz15 n α lam mu C₄ Φ Ψ) :
    CondOrlicz15_2 n α lam mu ((2 / Real.log 2 + 1) * max 1 C₄) Φ Ψ := by
  have hmax : CondOrlicz15 n α lam mu (max 1 C₄) Φ Ψ := fun u r hu hr ↦
    (h u r hu hr).trans (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right (le_max_right 1 C₄) (Ψ.inv_nonneg _)))
  exact condOrlicz15_imp_condOrlicz15_2 (le_max_left 1 C₄) hα hmax

end Conditions

section DyadicKernelHelpers

/-- Any bundled `OrliczFun` induces an extended Young function `ofRealYoung Φ`. -/
theorem isYoungFunction_ofRealYoung (Φ : MusielakOrliczSeq.OrliczFun) :
    IsYoungFunction (ofRealYoung Φ) := by
  simpa [ofRealYoung_def] using Φ.isYoungFunction

/-- Measure of a centered Euclidean ball of radius `r > 0` as `ENNReal.ofReal (r ^ n * v_n)`. -/
theorem ball_volume_eq_ofReal {n : ℕ} {r : ℝ} (hr : 0 < r) :
    volume (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r) =
      ENNReal.ofReal (r ^ n * unitBallVolume n) := by
  have hhaar := Measure.addHaar_ball_of_pos (volume : Measure (EuclideanSpace ℝ (Fin n))) 0 hr
  rw [finrank_euclideanSpace_fin, ← ENNReal.ofReal_toReal (measure_ball_lt_top
    (x := (0 : EuclideanSpace ℝ (Fin n))) (r := 1)).ne,
    ← ENNReal.ofReal_mul (pow_nonneg hr.le n)] at hhaar
  simpa [unitBallVolume_def] using hhaar

/-- Real Lebesgue volume of a centered Euclidean ball of radius `r > 0`. -/
theorem ball_volume_toReal_eq {n : ℕ} {r : ℝ} (hr : 0 < r) :
    (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r)).toReal = r ^ n * unitBallVolume n := by
  rw [ball_volume_eq_ofReal hr,
    ENNReal.toReal_ofReal (mul_nonneg (pow_nonneg hr.le n) (unitBallVolume_pos n).le)]

/-- Positivity of the real Lebesgue volume of a centered Euclidean ball of radius `r > 0`. -/
theorem ball_volume_toReal_pos {n : ℕ} {r : ℝ} (hr : 0 < r) :
    0 < (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r)).toReal :=
  ENNReal.toReal_pos (Metric.measure_ball_pos volume 0 hr).ne' measure_ball_lt_top.ne

private lemma exists_dyadic_pow_Ico {δ d : ℝ} (hδ : 0 < δ) (hd : δ ≤ d) :
    ∃ k : ℕ, 2 ^ k * δ ≤ d ∧ d < 2 ^ (k + 1) * δ := by
  obtain ⟨m, hm⟩ := (tendsto_pow_atTop_atTop_of_one_lt one_lt_two |>.eventually_gt_atTop
    (d / δ)).exists
  classical
  have hex : ∃ k : ℕ, d / δ < (2 : ℝ) ^ k := ⟨m, hm⟩
  let k₀ := Nat.find hex
  have hk₀_pos : 0 < k₀ := Nat.pos_of_ne_zero fun hk0 ↦ by
    have hspec := Nat.find_spec hex; change d / δ < (2 : ℝ) ^ k₀ at hspec
    rw [hk0, pow_zero] at hspec; linarith [(one_le_div hδ).2 hd]
  have hk₀_eq : k₀ - 1 + 1 = k₀ := by omega
  refine ⟨k₀ - 1, (le_div_iff₀ hδ).1 (not_lt.1 (Nat.find_min hex (Nat.sub_lt hk₀_pos
    zero_lt_one))), ?_⟩
  have hspec := Nat.find_spec hex; change d / δ < (2 : ℝ) ^ k₀ at hspec
  rw [hk₀_eq]; exact (div_lt_iff₀ hδ).1 hspec

/-- Dyadic decomposition of `(δ, ∞)` into half-open-right intervals `(2 ^ k * δ, 2 ^ (k + 1) * δ]`.
-/
theorem exists_dyadic_pow_Ioc {δ d : ℝ} (hδ : 0 < δ) (hd : δ < d) :
    ∃ k : ℕ, 2 ^ k * δ < d ∧ d ≤ 2 ^ (k + 1) * δ := by
  obtain ⟨m, hm⟩ := (tendsto_pow_atTop_atTop_of_one_lt one_lt_two |>.eventually_ge_atTop
    (d / δ)).exists
  classical
  have hex : ∃ k : ℕ, d / δ ≤ (2 : ℝ) ^ k := ⟨m, hm⟩
  let k₀ := Nat.find hex
  have hk₀_pos : 0 < k₀ := Nat.pos_of_ne_zero fun hk0 ↦ by
    have hspec := Nat.find_spec hex; change d / δ ≤ (2 : ℝ) ^ k₀ at hspec
    rw [hk0, pow_zero] at hspec; linarith [(one_lt_div hδ).2 hd]
  have hk₀_eq : k₀ - 1 + 1 = k₀ := by omega
  refine ⟨k₀ - 1, (lt_div_iff₀ hδ).1 (not_le.1 (Nat.find_min hex (Nat.sub_lt hk₀_pos
    zero_lt_one))), ?_⟩
  have hspec := Nat.find_spec hex; change d / δ ≤ (2 : ℝ) ^ k₀ at hspec
  rw [hk₀_eq]; exact (div_le_iff₀ hδ).1 hspec

/-- Dyadic splitting of a Lebesgue integral over `(a, ∞)` into intervals `(a * 2^(n*k), ...]`. -/
theorem setLIntegral_Ioc_dyadic_split {a : ℝ} (ha : 0 < a) {n : ℕ} (hn : 0 < n)
    (g : ℝ → ℝ≥0∞) :
    (∑' k : ℕ, ∫⁻ t in Set.Ioc (a * (2 ^ n : ℝ) ^ k) (a * (2 ^ n : ℝ) ^ (k + 1)), g t) =
      ∫⁻ t in Set.Ioi a, g t := by
  let S : ℕ → Set ℝ := fun k ↦ Set.Ioc (a * (2 ^ n : ℝ) ^ k) (a * (2 ^ n : ℝ) ^ (k + 1))
  have h2n : (1 : ℝ) < (2 ^ n : ℝ) := by exact_mod_cast one_lt_pow₀ one_lt_two hn.ne'
  have hdisj_aux : ∀ j k : ℕ, j < k → Disjoint (S j) (S k) := fun j k hjk ↦ by
    rw [Set.disjoint_iff]; rintro t ⟨⟨_, ht1⟩, ⟨ht2, _⟩⟩
    have hpow : a * (2 ^ n : ℝ) ^ (j + 1) ≤ a * (2 ^ n : ℝ) ^ k :=
      mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h2n.le (Nat.succ_le_of_lt hjk)) ha.le
    linarith
  have hdisj : Pairwise fun i j ↦ Disjoint (S i) (S j) := fun j k hjk ↦
    hjk.lt_or_gt.elim (hdisj_aux j k) fun h ↦ (hdisj_aux k j h).symm
  have hunion : (⋃ k : ℕ, S k) = Set.Ioi a := by
    ext t; simp only [Set.mem_iUnion, Set.mem_Ioc, Set.mem_Ioi, S]
    refine ⟨fun ⟨_, h1, _⟩ ↦ lt_of_le_of_lt (le_mul_of_one_le_right ha.le (one_le_pow₀ h2n.le)) h1,
      fun ht ↦ ?_⟩
    obtain ⟨m, hm⟩ := (tendsto_pow_atTop_atTop_of_one_lt h2n |>.eventually_ge_atTop (t / a)).exists
    classical
    have hex : ∃ k : ℕ, t / a ≤ (2 ^ n : ℝ) ^ k := ⟨m, hm⟩
    let k₀ := Nat.find hex
    have hk₀_pos : 0 < k₀ := Nat.pos_of_ne_zero fun hk0 ↦ by
      have hspec := Nat.find_spec hex; change t / a ≤ (2 ^ n : ℝ) ^ k₀ at hspec
      rw [hk0, pow_zero] at hspec; exact ((one_lt_div ha).2 ht).not_ge hspec
    have hk₀_eq : k₀ - 1 + 1 = k₀ := by omega
    refine ⟨k₀ - 1, ?_, ?_⟩
    · have hlt := not_le.1 (Nat.find_min hex (Nat.sub_lt hk₀_pos zero_lt_one))
      rwa [mul_comm, ← lt_div_iff₀ ha]
    · have hspec := Nat.find_spec hex; change t / a ≤ (2 ^ n : ℝ) ^ k₀ at hspec
      rw [hk₀_eq]; rwa [mul_comm, ← div_le_iff₀ ha]
  rw [← lintegral_iUnion (fun _ ↦ measurableSet_Ioc) hdisj, hunion]

private lemma lintegral_ball_norm_le {n : ℕ} {Φ : MusielakOrliczSeq.OrliczFun} {lam : ℝ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf_meas : AEStronglyMeasurable f volume)
    {K : ℝ≥0} (hf_norm : centralMorreyOrliczENorm (ofRealYoung Φ) lam f ≤ (K : ℝ≥0∞))
    {R r₀ : ℝ} (hR : 0 < R) (hr₀ : 0 < r₀) {x₀ : EuclideanSpace ℝ (Fin n)}
    (hsub : Metric.ball x₀ r₀ ⊆ Metric.ball 0 R) :
    ∫⁻ y in Metric.ball x₀ r₀, ‖f y‖ₑ ≤ 2 * (K : ℝ≥0∞) * volume (Metric.ball x₀ r₀) *
      youngInv (ofRealYoung Φ)
        (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) R) ^ lam /
          volume (Metric.ball x₀ r₀)) := by
  have hΦ₀ := isYoungFunction_ofRealYoung Φ
  have h1 := lemma1_i hΦ₀ lam hR hf_meas.restrict
    ((aestronglyMeasurable_const (b := (1 : ℝ))).indicator
      (measurableSet_ball (x := x₀) (ε := r₀))).restrict
  have h2 := lemma1_ii hΦ₀ lam hR x₀ ⟨x₀, hsub (mem_ball_self hr₀), mem_ball_self hr₀⟩
  have hlhs : ∫⁻ y in Metric.ball x₀ r₀, ‖f y‖ₑ = ∫⁻ y in Metric.ball 0 R,
      ‖f y‖ₑ * ‖(Metric.ball x₀ r₀).indicator (fun _ ↦ (1 : ℝ)) y‖ₑ := by
    rw [← lintegral_indicator measurableSet_ball, ← lintegral_indicator measurableSet_ball]
    refine lintegral_congr fun y ↦ ?_
    by_cases hy : y ∈ Metric.ball x₀ r₀
    · simp [hy, hsub hy]
    · rcases em (y ∈ Metric.ball 0 R) with h | h <;> simp [h, hy]
  rw [hlhs]; rw [inter_eq_right.2 hsub] at h2
  set VR := volume (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) R)
  set Vx := volume (Metric.ball x₀ r₀)
  have hVR_pos : 0 < VR := Metric.measure_ball_pos volume 0 hR
  have hVR_pow : VR ^ lam * (Vx / VR ^ lam) = Vx := ENNReal.mul_div_cancel
    (ENNReal.rpow_pos hVR_pos measure_ball_lt_top.ne).ne'
    (ENNReal.rpow_ne_top_of_ne_zero hVR_pos.ne' measure_ball_lt_top.ne)
  have hnorm := (centralMorreyBallENorm_le_centralMorreyOrliczENorm (ofRealYoung Φ) lam hR f).trans
    hf_norm
  calc ∫⁻ y in Metric.ball 0 R, ‖f y‖ₑ * ‖(Metric.ball x₀ r₀).indicator (fun _ ↦ (1 : ℝ)) y‖ₑ
      ≤ 2 * VR ^ lam * centralMorreyBallENorm (ofRealYoung Φ) lam R f *
          centralMorreyBallENorm (youngComplement (ofRealYoung Φ)) lam R
            ((Metric.ball x₀ r₀).indicator (fun _ ↦ (1 : ℝ))) := h1
    _ ≤ 2 * VR ^ lam * (K : ℝ≥0∞) *
          ((Vx / VR ^ lam) * youngInv (ofRealYoung Φ) (VR ^ lam / Vx)) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hnorm zero_le) h2 zero_le zero_le
    _ = 2 * (K : ℝ≥0∞) * (VR ^ lam * (Vx / VR ^ lam)) *
          youngInv (ofRealYoung Φ) (VR ^ lam / Vx) := by
        ring
    _ = _ := by rw [hVR_pow]

/-- Dyadic shell estimate connecting `ρ_k ^ (α - n) * ∫_{B(x₀, 2 ρ_k)} |f|` to the continuous
variable integral over `Ioc a₁ a₂`. -/
theorem dyadic_shell_kernel_step {n : ℕ} {α lam : ℝ} {Φ : MusielakOrliczSeq.OrliczFun}
    (hn : 0 < n) (hα : 0 < α) {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf_meas : AEStronglyMeasurable f volume) {K : ℝ≥0}
    (hf_norm : centralMorreyOrliczENorm (ofRealYoung Φ) lam f ≤ (K : ℝ≥0∞))
    {R ρk a₁ a₂ : ℝ} (hR : 0 < R) (hρk : 0 < ρk) (ha₁_pos : 0 < a₁)
    (ha₁_eq : ρk ^ n * unitBallVolume n = a₁) (ha₂_eq : a₂ = 2 ^ n * a₁)
    {x₀ : EuclideanSpace ℝ (Fin n)} (hsub : Metric.ball x₀ (2 * ρk) ⊆ Metric.ball 0 R)
    {C_lam : ℝ} (hC_lam : 1 ≤ C_lam) {G : ℝ → ℝ} (hG_nn : ∀ t ∈ Set.Ioc a₁ a₂, 0 ≤ G t)
    (hVR_bound : ∀ t ∈ Set.Ioc a₁ a₂,
      (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) R)).toReal ^ lam / a₂ ≤
        C_lam * (G t / t)) :
    ENNReal.ofReal (ρk ^ (α - n)) * ∫⁻ y in Metric.ball x₀ (2 * ρk), ‖f y‖ₑ ≤
      ENNReal.ofReal ((2 : ℝ) ^ (n + 2) * unitBallVolume n ^ (1 - α / n) * C_lam * (K : ℝ)) *
        ∫⁻ t in Set.Ioc a₁ a₂, ENNReal.ofReal (t ^ (α / n - 1) * Φ.inv (G t / t)) := by
  have hv_pos := unitBallVolume_pos n
  have h2ρk : 0 < 2 * ρk := mul_pos zero_lt_two hρk
  have ha₂_le : a₁ ≤ a₂ := by
    rw [ha₂_eq]; nlinarith [show (1 : ℝ) ≤ 2 ^ n from one_le_pow₀ one_le_two]
  have hint_ball := lintegral_ball_norm_le hf_meas hf_norm hR h2ρk hsub
  have hVx_eq_real : (volume (Metric.ball x₀ (2 * ρk))).toReal = a₂ := by
    rw [volume.addHaar_ball_center x₀ (2 * ρk), ball_volume_toReal_eq h2ρk, mul_pow,
      show (2 : ℝ) ^ n * ρk ^ n * unitBallVolume n = 2 ^ n * (ρk ^ n * unitBallVolume n) by ring,
      ha₁_eq, ha₂_eq]
  have hVx_eq : volume (Metric.ball x₀ (2 * ρk)) = ENNReal.ofReal a₂ := by
    rw [← hVx_eq_real, ENNReal.ofReal_toReal measure_ball_lt_top.ne]
  set VR_real : ℝ := (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) R)).toReal
  have hyoung_eq :
      youngInv (ofRealYoung Φ) (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) R) ^ lam /
        volume (Metric.ball x₀ (2 * ρk))) = ENNReal.ofReal (Φ.inv (VR_real ^ lam / a₂)) := by
    rw [show volume (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) R) = ENNReal.ofReal VR_real from
        (ENNReal.ofReal_toReal measure_ball_lt_top.ne).symm,
      hVx_eq, ENNReal.ofReal_rpow_of_pos (ball_volume_toReal_pos hR),
      ← ENNReal.ofReal_div_of_pos (ha₁_pos.trans_le ha₂_le), youngInv_ofRealYoung]
  have hlog_eq : Real.log (a₂ / a₁) = (n : ℝ) * Real.log 2 := by
    rw [ha₂_eq, mul_div_cancel_right₀ _ ha₁_pos.ne', Real.log_pow]
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hconst_real : ρk ^ (α - n) * (2 * (K : ℝ) * a₂) =
      ((2 : ℝ) ^ (n + 1) * unitBallVolume n ^ (1 - α / n) * (K : ℝ) / ((n : ℝ) * Real.log 2)) *
        (a₁ ^ (α / n) * Real.log (a₂ / a₁)) := by
    have ha₁_pow : a₁ ^ (α / n) = ρk ^ α * unitBallVolume n ^ (α / n) := by
      rw [← ha₁_eq, Real.mul_rpow (pow_nonneg hρk.le n) hv_pos.le, ← Real.rpow_natCast ρk n,
        ← Real.rpow_mul hρk.le, mul_div_cancel₀ α (Nat.cast_ne_zero.2 hn.ne')]
    have hv_pow :
        unitBallVolume n = unitBallVolume n ^ (1 - α / n) * unitBallVolume n ^ (α / n) := by
      rw [← Real.rpow_add hv_pos, sub_add_cancel, Real.rpow_one]
    have hρ_pow : ρk ^ (α - n) * ρk ^ n = ρk ^ α := by
      rw [← Real.rpow_natCast ρk n, ← Real.rpow_add hρk, sub_add_cancel]
    have ha₂_val : a₂ = 2 ^ n * ρk ^ n * unitBallVolume n := by
      rw [ha₂_eq, ← ha₁_eq]; ring
    rw [hlog_eq, ha₁_pow, ha₂_val]
    calc ρk ^ (α - n) * (2 * (K : ℝ) * (2 ^ n * ρk ^ n * unitBallVolume n))
        = (2 : ℝ) ^ (n + 1) * (ρk ^ (α - n) * ρk ^ n) * unitBallVolume n * (K : ℝ) := by
          rw [pow_succ]; ring
      _ = (2 : ℝ) ^ (n + 1) * ρk ^ α *
            (unitBallVolume n ^ (1 - α / n) * unitBallVolume n ^ (α / n)) * (K : ℝ) := by
          rw [hρ_pow, ← hv_pow]
      _ = _ := by field_simp [(Nat.cast_pos.2 hn).ne', hlog2.ne']
  have hcoeff_nn : 0 ≤ (2 : ℝ) ^ (n + 1) * unitBallVolume n ^ (1 - α / n) * (K : ℝ) /
      ((n : ℝ) * Real.log 2) :=
    div_nonneg (mul_nonneg (mul_nonneg (pow_nonneg zero_le_two _) (Real.rpow_nonneg hv_pos.le _))
      K.coe_nonneg) (mul_nonneg (Nat.cast_nonneg n) hlog2.le)
  have hcoeff_le : (2 : ℝ) ^ (n + 1) * unitBallVolume n ^ (1 - α / n) * (K : ℝ) /
      ((n : ℝ) * Real.log 2) ≤ (2 : ℝ) ^ (n + 2) * unitBallVolume n ^ (1 - α / n) * (K : ℝ) := by
    have hinv : 1 / ((n : ℝ) * Real.log 2) ≤ 2 := by
      have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
      have hlog : (1 / 2 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
      rw [div_le_iff₀ (mul_pos (by linarith) (by linarith))]; nlinarith
    calc (2 : ℝ) ^ (n + 1) * unitBallVolume n ^ (1 - α / n) * (K : ℝ) / ((n : ℝ) * Real.log 2)
        = (2 : ℝ) ^ (n + 1) * unitBallVolume n ^ (1 - α / n) * (K : ℝ) *
            (1 / ((n : ℝ) * Real.log 2)) := by ring
      _ ≤ (2 : ℝ) ^ (n + 1) * unitBallVolume n ^ (1 - α / n) * (K : ℝ) * 2 :=
          mul_le_mul_of_nonneg_left hinv (mul_nonneg (mul_nonneg (pow_nonneg zero_le_two _)
            (Real.rpow_nonneg hv_pos.le _)) K.coe_nonneg)
      _ = _ := by rw [pow_succ]; ring
  have hlow := lower_Ioc_rpow_mul_le (n := n) ha₁_pos ha₂_le hα.le
    (Φ.inv_nonneg (VR_real ^ lam / a₂)) (g := fun t ↦ C_lam * Φ.inv (G t / t)) fun t ht ↦
      (orliczFun_inv_mono Φ (hVR_bound t ht)).trans
        (orliczFun_inv_mul_le Φ hC_lam (div_nonneg (hG_nn t ht) (ha₁_pos.trans ht.1).le))
  have hlow' : ENNReal.ofReal (a₁ ^ (α / n) * Real.log (a₂ / a₁) * Φ.inv (VR_real ^ lam / a₂)) ≤
      ENNReal.ofReal C_lam *
        ∫⁻ t in Set.Ioc a₁ a₂, ENNReal.ofReal (t ^ (α / n - 1) * Φ.inv (G t / t)) := by
    refine hlow.trans_eq ?_; rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    exact setLIntegral_congr_fun measurableSet_Ioc fun t _ ↦ by
      rw [← ENNReal.ofReal_mul (zero_le_one.trans hC_lam)]; congr 1; ring
  have hPhi_nn := Φ.inv_nonneg (VR_real ^ lam / a₂)
  have ha_log_nn : 0 ≤ a₁ ^ (α / n) * Real.log (a₂ / a₁) := mul_nonneg
    (Real.rpow_nonneg ha₁_pos.le _) (Real.log_nonneg ((one_le_div ha₁_pos).2 ha₂_le))
  calc ENNReal.ofReal (ρk ^ (α - n)) * ∫⁻ y in Metric.ball x₀ (2 * ρk), ‖f y‖ₑ
      ≤ ENNReal.ofReal (ρk ^ (α - n)) * (2 * (K : ℝ≥0∞) * volume (Metric.ball x₀ (2 * ρk)) *
          youngInv (ofRealYoung Φ) (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) R) ^ lam /
            volume (Metric.ball x₀ (2 * ρk)))) := mul_le_mul_of_nonneg_left hint_ball zero_le
    _ = ENNReal.ofReal (ρk ^ (α - n) * (2 * (K : ℝ) * a₂)) *
          ENNReal.ofReal (Φ.inv (VR_real ^ lam / a₂)) := by
        rw [hyoung_eq, hVx_eq, ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_ofNat (n := 2),
          ← ENNReal.ofReal_mul zero_le_two,
          ← ENNReal.ofReal_mul (mul_nonneg zero_le_two K.coe_nonneg),
          ← mul_assoc, ← ENNReal.ofReal_mul (Real.rpow_nonneg hρk.le _)]
    _ = ENNReal.ofReal ((2 : ℝ) ^ (n + 1) * unitBallVolume n ^ (1 - α / n) * (K : ℝ) /
            ((n : ℝ) * Real.log 2)) *
          ENNReal.ofReal (a₁ ^ (α / n) * Real.log (a₂ / a₁) * Φ.inv (VR_real ^ lam / a₂)) := by
        rw [hconst_real, ENNReal.ofReal_mul hcoeff_nn, ENNReal.ofReal_mul ha_log_nn]
        ring
    _ ≤ ENNReal.ofReal ((2 : ℝ) ^ (n + 2) * unitBallVolume n ^ (1 - α / n) * (K : ℝ)) *
          (ENNReal.ofReal C_lam * ∫⁻ t in Set.Ioc a₁ a₂,
            ENNReal.ofReal (t ^ (α / n - 1) * Φ.inv (G t / t))) :=
        mul_le_mul' (ENNReal.ofReal_le_ofReal hcoeff_le) hlow'
    _ = _ := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul (mul_nonneg (mul_nonneg (pow_nonneg zero_le_two _)
          (Real.rpow_nonneg hv_pos.le _)) K.coe_nonneg)]; congr 2; ring

/-- Constant `C₅ = C_H * 3 ^ α * v_n ^ (-α / n)` in the near-ball estimate on `B_r^1`. -/
def constC5 (n : ℕ) (α : ℝ) : ℝ :=
  hedbergConstReal n α * 3 ^ α * unitBallVolume n ^ (-(α / n))

/-- Definitional unfolding of `constC5`. -/
theorem constC5_def (n : ℕ) (α : ℝ) :
    constC5 n α = hedbergConstReal n α * 3 ^ α * unitBallVolume n ^ (-(α / n)) := rfl

/-- Constant `C₆ = 2 ^ (2n - α + 2) * v_n ^ (1 - α / n)` in the far-ball estimate on `B_r^1`. -/
def constC6 (n : ℕ) (α : ℝ) : ℝ :=
  (2 : ℝ) ^ (2 * (n : ℝ) - α + 2) * unitBallVolume n ^ (1 - α / n)

/-- Definitional unfolding of `constC6`. -/
theorem constC6_def (n : ℕ) (α : ℝ) :
    constC6 n α = (2 : ℝ) ^ (2 * (n : ℝ) - α + 2) * unitBallVolume n ^ (1 - α / n) := rfl

/-- Strict positivity of `constC6 n α`. -/
theorem constC6_pos (n : ℕ) (α : ℝ) : 0 < constC6 n α :=
  mul_pos (Real.rpow_pos_of_pos zero_lt_two _) (Real.rpow_pos_of_pos (unitBallVolume_pos n) _)

/-- Constant `C₇` combining near and far bounds on `B_r^1`. -/
def constC7 (n : ℕ) (α C₁ : ℝ) (K₀ : ℝ≥0) : ℝ≥0 :=
  (C₁ * max (4 * 2 ^ n * (K₀ : ℝ) * constC5 n α) (constC6 n α)).toNNReal

/-- Strict positivity of `constC7 n α C₁ K₀` when `0 < C₁`. -/
theorem constC7_pos {n : ℕ} {α C₁ : ℝ} (hC₁ : 0 < C₁) (K₀ : ℝ≥0) :
    0 < constC7 n α C₁ K₀ :=
  Real.toNNReal_pos.2 (mul_pos hC₁ (lt_of_lt_of_le (constC6_pos n α) (le_max_right _ _)))

/-- Real coercion identity for `constC7 n α C₁ K₀`. -/
theorem coe_constC7 {n : ℕ} {α C₁ : ℝ} (hC₁ : 0 < C₁) (K₀ : ℝ≥0) :
    (constC7 n α C₁ K₀ : ℝ) = C₁ * max (4 * 2 ^ n * (K₀ : ℝ) * constC5 n α) (constC6 n α) :=
  Real.coe_toNNReal _ (mul_pos hC₁ (lt_of_lt_of_le (constC6_pos n α) (le_max_right _ _))).le

/-- Constant `C₈ = 4 ^ n * 2 ^ (n + 2) * v_n ^ (1 - α / n)` in the far-ball estimate on `B_r^2`.
-/
def constC8 (n : ℕ) (α : ℝ) : ℝ :=
  (4 : ℝ) ^ n * (2 : ℝ) ^ (n + 2) * unitBallVolume n ^ (1 - α / n)

/-- Definitional unfolding of `constC8`. -/
theorem constC8_def (n : ℕ) (α : ℝ) :
    constC8 n α = (4 : ℝ) ^ n * (2 : ℝ) ^ (n + 2) * unitBallVolume n ^ (1 - α / n) := rfl

/-- Strict positivity of `constC8 n α`. -/
theorem constC8_pos (n : ℕ) (α : ℝ) : 0 < constC8 n α :=
  mul_pos (mul_pos (pow_pos (by norm_num) n) (pow_pos zero_lt_two (n + 2)))
    (Real.rpow_pos_of_pos (unitBallVolume_pos n) _)

/-- Constant `C₉` combining near and far bounds on `B_r^2`. -/
def constC9 (n : ℕ) (α C₁ C₂ : ℝ) (K₀ : ℝ≥0) : ℝ≥0 :=
  (unitBallVolume n ^ (-(α / n)) * (K₀ : ℝ) * C₂ * hedbergConstReal n α +
    constC8 n α * (C₁ + C₂)).toNNReal

/-- Strict positivity of the real expression underlying `constC9`. -/
theorem constC9_nn {n : ℕ} {α C₁ C₂ : ℝ} (hα : 0 < α) (hC₁ : 0 < C₁) (hC₂ : 0 < C₂)
    (K₀ : ℝ≥0) :
    0 < unitBallVolume n ^ (-(α / n)) * (K₀ : ℝ) * C₂ * hedbergConstReal n α +
      constC8 n α * (C₁ + C₂) := by
  have h1 := mul_nonneg (mul_nonneg (mul_nonneg
    (Real.rpow_nonneg (unitBallVolume_pos n).le (-(α / n))) K₀.coe_nonneg) hC₂.le)
    (hedbergConstReal_pos n hα).le
  linarith [mul_pos (constC8_pos n α) (add_pos hC₁ hC₂)]

/-- Strict positivity of `constC9 n α C₁ C₂ K₀`. -/
theorem constC9_pos {n : ℕ} {α C₁ C₂ : ℝ} (hα : 0 < α) (hC₁ : 0 < C₁) (hC₂ : 0 < C₂)
    (K₀ : ℝ≥0) : 0 < constC9 n α C₁ C₂ K₀ :=
  Real.toNNReal_pos.2 (constC9_nn hα hC₁ hC₂ K₀)

/-- Real coercion identity for `constC9 n α C₁ C₂ K₀`. -/
theorem coe_constC9 {n : ℕ} {α C₁ C₂ : ℝ} (hα : 0 < α) (hC₁ : 0 < C₁) (hC₂ : 0 < C₂)
    (K₀ : ℝ≥0) :
    (constC9 n α C₁ C₂ K₀ : ℝ) =
      unitBallVolume n ^ (-(α / n)) * (K₀ : ℝ) * C₂ * hedbergConstReal n α +
        constC8 n α * (C₁ + C₂) :=
  Real.coe_toNNReal _ (constC9_nn hα hC₁ hC₂ K₀).le

/-- Halving bound `Ψ(a / (c₂ * K)) ≤ 2⁻¹ * Ψ(a / (c₁ * K))` when `2 * c₁ ≤ c₂`. -/
theorem ofRealYoung_div_le_half {Ψ : MusielakOrliczSeq.OrliczFun} {a c₁ c₂ K : ℝ≥0}
    (hc₁ : 0 < c₁) (hK : 0 < K) (hle : 2 * c₁ ≤ c₂) :
    ofRealYoung Ψ (a / (c₂ * K)) ≤ (2⁻¹ : ℝ≥0∞) * ofRealYoung Ψ (a / (c₁ * K)) := by
  have hc₂ : 0 < c₂ := (mul_pos zero_lt_two hc₁).trans_le hle
  have hΨ₀ := isYoungFunction_ofRealYoung Ψ
  have hθ : c₁ / c₂ ≤ (2⁻¹ : ℝ≥0) := by
    rw [← NNReal.coe_le_coe, NNReal.coe_div, NNReal.coe_inv, NNReal.coe_ofNat,
      div_le_iff₀ (NNReal.coe_pos.2 hc₂), inv_mul_eq_div, le_div_iff₀ zero_lt_two]
    exact_mod_cast hle.trans_eq' (mul_comm _ _)
  have harg : a / (c₂ * K) ≤ 2⁻¹ * (a / (c₁ * K)) := by
    rw [show a / (c₂ * K) = (c₁ / c₂) * (a / (c₁ * K)) by field_simp [hc₁.ne', hc₂.ne', hK.ne']]
    exact mul_le_mul_of_nonneg_right hθ zero_le
  simpa only [ENNReal.coe_inv two_ne_zero, ENNReal.coe_ofNat] using
    (hΨ₀.monotone harg).trans (hΨ₀.map_mul_le (by norm_num) _)

/-- Far-ball Riesz kernel estimate on `(B_{2r})ᶜ` for `x ∈ B_r` under `CondPhi14`. -/
theorem far_rieszPotential_le {n : ℕ} {α lam mu C₁ : ℝ}
    {Φ Ψ : MusielakOrliczSeq.OrliczFun} (hα : 0 < α) (hαn : α < (n : ℝ))
    (hlam1 : lam < 1) (hC₁ : CondPhi14 n α lam mu C₁ Φ Ψ)
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf_meas : AEStronglyMeasurable f volume)
    {K : ℝ≥0} (hf_norm : centralMorreyOrliczENorm (ofRealYoung Φ) lam f ≤ (K : ℝ≥0∞))
    {r : ℝ} (hr : 0 < r) {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ Metric.ball 0 r) :
    ∫⁻ y in (Metric.ball 0 (2 * r))ᶜ, ‖x - y‖ₑ ^ (α - n) * ‖f y‖ₑ ≤
      ENNReal.ofReal (C₁ * constC6 n α * (K : ℝ) *
        Ψ.inv ((volume (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (2 * r))).toReal ^
          (mu - 1))) := by
  have hn : 0 < n := Nat.cast_pos.1 (hα.trans hαn)
  have h2r : 0 < 2 * r := mul_pos zero_lt_two hr
  set V2r := (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (2 * r))).toReal
  have hV2r_pos := ball_volume_toReal_pos (n := n) h2r
  have hkern : ∀ y ∈ (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (2 * r))ᶜ,
      ‖x - y‖ₑ ^ (α - n) ≤ ENNReal.ofReal ((2 : ℝ) ^ ((n : ℝ) - α)) * ‖y‖ₑ ^ (α - n) := by
    intro y hy
    have hx_lt : ‖x‖ < r := by simpa using hx
    have hy_ge : 2 * r ≤ ‖y‖ := by simpa [Metric.mem_ball, dist_zero_right] using hy
    have hy_pos : 0 < ‖y‖ := h2r.trans_le hy_ge
    have hxy_ge : ‖y‖ / 2 ≤ ‖x - y‖ := by
      have htri := norm_sub_norm_le y x; rw [norm_sub_rev] at htri; linarith
    rw [← ofReal_norm, ← ofReal_norm,
      ENNReal.ofReal_rpow_of_pos ((half_pos hy_pos).trans_le hxy_ge),
      ENNReal.ofReal_rpow_of_pos hy_pos, ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal
      ((Real.rpow_le_rpow_of_nonpos (half_pos hy_pos) hxy_ge (sub_nonpos.2 hαn.le)).trans_eq ?_)
    rw [div_eq_mul_inv, Real.mul_rpow hy_pos.le (by positivity), ← Real.rpow_neg_one (2 : ℝ),
      ← Real.rpow_mul zero_le_two, show (-1 : ℝ) * (α - n) = (n : ℝ) - α by ring, mul_comm]
  let S : ℕ → Set (EuclideanSpace ℝ (Fin n)) := fun k ↦
    Metric.ball 0 (2 ^ (k + 2) * r) \ Metric.ball 0 (2 ^ (k + 1) * r)
  have hcover : (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (2 * r))ᶜ ⊆ ⋃ k : ℕ, S k := by
    intro y hy; obtain ⟨k, hk1, hk2⟩ := exists_dyadic_pow_Ico h2r
      (by simpa [Metric.mem_ball, dist_zero_right] using hy)
    refine mem_iUnion.2 ⟨k, mem_ball_zero_iff.2 (hk2.trans_eq ?_), ?_⟩
    · rw [show k + 2 = k + 1 + 1 by omega, pow_succ]; ring
    · rw [mem_ball_zero_iff, not_lt]; refine hk1.trans_eq' ?_; rw [pow_succ]; ring
  have hterm : ∀ k : ℕ,
      ENNReal.ofReal ((2 : ℝ) ^ ((n : ℝ) - α)) * ∫⁻ y in S k, ‖y‖ₑ ^ (α - n) * ‖f y‖ₑ ≤
        ENNReal.ofReal (constC6 n α * (K : ℝ)) *
          ∫⁻ t in Set.Ioc (V2r * (2 ^ n : ℝ) ^ k) (V2r * (2 ^ n : ℝ) ^ (k + 1)),
            ENNReal.ofReal (t ^ (α / n - 1) * Φ.inv (t ^ (lam - 1))) := fun k ↦ by
    set ρ₁ : ℝ := 2 ^ (k + 1) * r; have hρ₁ : 0 < ρ₁ := by positivity
    set a₁ : ℝ := V2r * (2 ^ n : ℝ) ^ k; set a₂ : ℝ := V2r * (2 ^ n : ℝ) ^ (k + 1)
    have ha₁_pos : 0 < a₁ := by positivity
    have ha₁_eq : ρ₁ ^ n * unitBallVolume n = a₁ := by
      rw [show ρ₁ = 2 ^ k * (2 * r) by dsimp [ρ₁]; rw [pow_succ]; ring, mul_pow, ← pow_mul,
        mul_comm k n, pow_mul]; dsimp [a₁, V2r]; rw [ball_volume_toReal_eq h2r]; ring
    have ha₂_eq : a₂ = 2 ^ n * a₁ := by dsimp [a₁, a₂]; rw [pow_succ]; ring
    have hShell_le : ∫⁻ y in S k, ‖y‖ₑ ^ (α - n) * ‖f y‖ₑ ≤
        ENNReal.ofReal (ρ₁ ^ (α - n)) * ∫⁻ y in Metric.ball 0 (2 * ρ₁), ‖f y‖ₑ := by
      have h1 : ∫⁻ y in S k, ‖y‖ₑ ^ (α - n) * ‖f y‖ₑ ≤
          ∫⁻ y in S k, ENNReal.ofReal (ρ₁ ^ (α - n)) * ‖f y‖ₑ :=
        setLIntegral_mono' (measurableSet_ball.diff measurableSet_ball) fun y hy ↦ by
          have hy_ge : ρ₁ ≤ ‖y‖ := by simpa [S, ρ₁, mem_ball_zero_iff] using hy.2
          refine mul_le_mul_of_nonneg_right ?_ zero_le
          rw [← ofReal_norm, ENNReal.ofReal_rpow_of_pos (hρ₁.trans_le hy_ge)]
          exact ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow_of_nonpos hρ₁ hy_ge
            (sub_nonpos.2 hαn.le))
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top] at h1
      have hsub : S k ⊆ Metric.ball 0 (2 * ρ₁) := by
        dsimp [S, ρ₁]
        rw [show (2 : ℝ) ^ (k + 2) * r = 2 * (2 ^ (k + 1) * r) by rw [pow_succ]; ring]
        exact sdiff_subset
      exact h1.trans (mul_le_mul_of_nonneg_left (lintegral_mono_set hsub) zero_le)
    have hdy := dyadic_shell_kernel_step hn hα hf_meas hf_norm (R := 2 * ρ₁)
      (mul_pos zero_lt_two hρ₁) hρ₁ ha₁_pos ha₁_eq ha₂_eq Subset.rfl (C_lam := 1) le_rfl
      (G := fun t ↦ t ^ lam) (fun t ht ↦ Real.rpow_nonneg (ha₁_pos.trans ht.1).le lam)
      fun t ht ↦ by
        have ht0 : 0 < t := ha₁_pos.trans ht.1
        have hV2_eq :
            (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (2 * ρ₁))).toReal = a₂ := by
          rw [ball_volume_toReal_eq (mul_pos zero_lt_two hρ₁), mul_pow,
            show (2 : ℝ) ^ n * ρ₁ ^ n * unitBallVolume n =
              2 ^ n * (ρ₁ ^ n * unitBallVolume n) by ring, ha₁_eq, ha₂_eq]
        rw [hV2_eq, one_mul, ← Real.rpow_sub_one (ha₁_pos.trans_le (ht.1.le.trans ht.2)).ne',
          ← Real.rpow_sub_one ht0.ne']
        exact Real.rpow_le_rpow_of_nonpos ht0 ht.2 (sub_nonpos.2 hlam1.le)
    have hc6_eq : (2 : ℝ) ^ ((n : ℝ) - α) * ((2 : ℝ) ^ (n + 2) * unitBallVolume n ^ (1 - α / n) *
        1 * (K : ℝ)) = constC6 n α * (K : ℝ) := by
      have h2p : (2 : ℝ) ^ ((n : ℝ) - α) * (2 : ℝ) ^ (n + 2) =
          (2 : ℝ) ^ (2 * (n : ℝ) - α + 2) := by
        rw [← Real.rpow_natCast (2 : ℝ) (n + 2), ← Real.rpow_add zero_lt_two]; congr 1
        push_cast; ring
      dsimp [constC6]; rw [← h2p]; ring
    refine (mul_le_mul_of_nonneg_left (hShell_le.trans hdy) zero_le).trans_eq ?_
    rw [← mul_assoc, ← ENNReal.ofReal_mul (Real.rpow_nonneg zero_le_two _), hc6_eq]
    congr 1; exact setLIntegral_congr_fun measurableSet_Ioc fun t ht ↦ by
      rw [← Real.rpow_sub_one (ha₁_pos.trans ht.1).ne']
  have hPsi_nn := Ψ.inv_nonneg (V2r ^ (mu - 1))
  calc ∫⁻ y in (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (2 * r))ᶜ, ‖x - y‖ₑ ^ (α - n) * ‖f y‖ₑ
      ≤ ∫⁻ y in (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (2 * r))ᶜ,
          ENNReal.ofReal ((2 : ℝ) ^ ((n : ℝ) - α)) * (‖y‖ₑ ^ (α - n) * ‖f y‖ₑ) :=
        setLIntegral_mono' measurableSet_ball.compl fun y hy ↦ by
          rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right (hkern y hy) zero_le
    _ = ENNReal.ofReal ((2 : ℝ) ^ ((n : ℝ) - α)) * ∫⁻ y in
          (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (2 * r))ᶜ, ‖y‖ₑ ^ (α - n) * ‖f y‖ₑ :=
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ ≤ ENNReal.ofReal ((2 : ℝ) ^ ((n : ℝ) - α)) *
          ∑' k : ℕ, ∫⁻ y in S k, ‖y‖ₑ ^ (α - n) * ‖f y‖ₑ :=
        mul_le_mul_of_nonneg_left ((lintegral_mono_set hcover).trans (lintegral_iUnion_le _ _))
          zero_le
    _ = ∑' k : ℕ, ENNReal.ofReal ((2 : ℝ) ^ ((n : ℝ) - α)) *
          ∫⁻ y in S k, ‖y‖ₑ ^ (α - n) * ‖f y‖ₑ := ENNReal.tsum_mul_left.symm
    _ ≤ ∑' k : ℕ, ENNReal.ofReal (constC6 n α * (K : ℝ)) *
          ∫⁻ t in Set.Ioc (V2r * (2 ^ n : ℝ) ^ k) (V2r * (2 ^ n : ℝ) ^ (k + 1)),
            ENNReal.ofReal (t ^ (α / n - 1) * Φ.inv (t ^ (lam - 1))) := tsum_le_tsum hterm
    _ = ENNReal.ofReal (constC6 n α * (K : ℝ)) *
          ∫⁻ t in Set.Ioi V2r, ENNReal.ofReal (t ^ (α / n - 1) * Φ.inv (t ^ (lam - 1))) := by
        rw [ENNReal.tsum_mul_left, setLIntegral_Ioc_dyadic_split hV2r_pos hn]
    _ ≤ ENNReal.ofReal (constC6 n α * (K : ℝ)) * ENNReal.ofReal (C₁ * Ψ.inv (V2r ^ (mu - 1))) :=
        mul_le_mul_of_nonneg_left (hC₁.2 V2r hV2r_pos) zero_le
    _ = ENNReal.ofReal (C₁ * constC6 n α * (K : ℝ) * Ψ.inv (V2r ^ (mu - 1))) := by
        rw [← ENNReal.ofReal_mul (mul_nonneg (constC6_pos n α).le K.coe_nonneg)]; congr 1; ring

/-- If `‖f‖_{M^{Φ, λ}(0)} = 0`, then `rieszPotentialReal α f = 0`. -/
theorem rieszPotentialReal_eq_zero_of_norm_eq_zero {n : ℕ} {α : ℝ}
    {Φ : MusielakOrliczSeq.OrliczFun} {lam : ℝ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : AEStronglyMeasurable f volume)
    (h0 : centralMorreyOrliczENorm (ofRealYoung Φ) lam f = 0) :
    rieszPotentialReal α f = 0 := by
  have hae0 : f =ᵐ[volume] 0 :=
    ((centralMorreyOrliczENorm_eq_zero_iff (isYoungFunction_ofRealYoung Φ) hf).1 h0).mono
      fun _ hx ↦ norm_eq_zero.1 hx
  ext x; rw [rieszPotentialReal_congr_ae α hae0 x, rieszPotentialReal_zero, Pi.zero_apply]

private lemma lintegral_ball_rieszPotential_lt_top {n : ℕ} {α lam mu C₁ : ℝ}
    {Φ Ψ : MusielakOrliczSeq.OrliczFun} (hα : 0 < α) (hαn : α < (n : ℝ))
    (hlam1 : lam < 1) (hC₁ : CondPhi14 n α lam mu C₁ Φ Ψ)
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : MemCentralMorreyOrlicz (ofRealYoung Φ) lam f)
    {r : ℝ} (hr : 0 < r) :
    ∫⁻ x in Metric.ball 0 r, TauCeti.rieszPotential volume α f x < ∞ := by
  rcases eq_or_ne (centralMorreyOrliczENorm (ofRealYoung Φ) lam f) 0 with h0 | _
  · have hae0 : f =ᵐ[volume] 0 :=
      ((centralMorreyOrliczENorm_eq_zero_iff (isYoungFunction_ofRealYoung Φ)
        hf.aestronglyMeasurable).1 h0).mono fun _ hx ↦ norm_eq_zero.1 hx
    have hcongr : ∀ x : EuclideanSpace ℝ (Fin n),
        TauCeti.rieszPotential volume α f x = 0 := fun x ↦ by
      rw [TauCeti.rieszPotential_def, finrank_euclideanSpace_fin]
      refine lintegral_eq_zero_iff' ?_ |>.2 ?_
      · exact ((by fun_prop : Measurable fun y : EuclideanSpace ℝ (Fin n) ↦
          ‖x - y‖ₑ ^ (α - n)).aemeasurable.mul hf.aestronglyMeasurable.eNorm)
      · exact hae0.mono fun y hy ↦ by simp [hy]
    simp [hcongr]
  · set K : ℝ≥0 := (centralMorreyOrliczENorm (ofRealYoung Φ) lam f).toNNReal
    have hK_eq : (K : ℝ≥0∞) = centralMorreyOrliczENorm (ofRealYoung Φ) lam f :=
      ENNReal.coe_toNNReal hf.2.ne
    set g := hf.aestronglyMeasurable.mk f
    have hfg : f =ᵐ[volume] g := hf.aestronglyMeasurable.ae_eq_mk
    have hm : Measurable (Function.uncurry fun x y : EuclideanSpace ℝ (Fin n) ↦
        ‖x - y‖ₑ ^ (α - n) * ‖g y‖ₑ) :=
      ((by fun_prop : Measurable fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
        ‖p.1 - p.2‖ₑ ^ (α - n)).mul
          (hf.aestronglyMeasurable.stronglyMeasurable_mk.measurable.comp measurable_snd).eNorm)
    have hnear_eq : ∫⁻ x in Metric.ball 0 r, ∫⁻ y in Metric.ball 0 (2 * r),
          ‖x - y‖ₑ ^ (α - n) * ‖f y‖ₑ =
        ∫⁻ y in Metric.ball 0 (2 * r),
          (∫⁻ x in Metric.ball 0 r, ‖x - y‖ₑ ^ (α - n)) * ‖g y‖ₑ := by
      have h1 : ∫⁻ x in Metric.ball 0 r, ∫⁻ y in Metric.ball 0 (2 * r),
            ‖x - y‖ₑ ^ (α - n) * ‖f y‖ₑ =
          ∫⁻ x in Metric.ball 0 r, ∫⁻ y in Metric.ball 0 (2 * r),
            ‖x - y‖ₑ ^ (α - n) * ‖g y‖ₑ :=
        setLIntegral_congr_fun measurableSet_ball fun _ _ ↦
          lintegral_congr_ae (ae_restrict_of_ae (hfg.mono fun _ hy ↦ by dsimp only; rw [hy]))
      rw [h1, lintegral_lintegral_swap hm.aemeasurable]
      refine setLIntegral_congr_fun measurableSet_ball fun y _ ↦ ?_
      have hcomm : ∀ x, ‖x - y‖ₑ ^ (α - n) * ‖g y‖ₑ = ‖g y‖ₑ * ‖x - y‖ₑ ^ (α - n) :=
        fun _ ↦ mul_comm _ _
      simp_rw [hcomm, lintegral_const_mul' _ _ eNorm_ne_top, mul_comm ‖g y‖ₑ]
    set Ck : ℝ≥0∞ := ENNReal.ofReal ((α / n)⁻¹ * unitBallVolume n ^ (1 - α / n)) *
      volume (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r) ^ (α / n)
    have hCk_lt : Ck < ∞ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top (lt_top_iff_ne_top.2
      (ENNReal.rpow_ne_top_of_ne_zero (Metric.measure_ball_pos volume 0 hr).ne'
        measure_ball_lt_top.ne))
    have hnear_lt : ∫⁻ x in Metric.ball 0 r, ∫⁻ y in Metric.ball 0 (2 * r),
        ‖x - y‖ₑ ^ (α - n) * ‖f y‖ₑ < ∞ := by
      have hker : ∀ y : EuclideanSpace ℝ (Fin n),
          ∫⁻ x in Metric.ball 0 r, ‖x - y‖ₑ ^ (α - n) ≤ Ck := fun y ↦ by
        have hsub := TauCeti.setLIntegral_enorm_sub_rpow_le (μ := volume)
          (Ω := Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r)
          (div_pos hα (Nat.cast_pos.2 (Nat.cast_pos.1 (hα.trans hαn))))
          ((div_le_one (hα.trans hαn)).2 hαn.le) measurableSet_ball y
        rw [finrank_euclideanSpace_fin] at hsub
        have hexp : (n : ℝ) * (α / n - 1) = α - n := by
          have hn0 : (n : ℝ) ≠ 0 := (hα.trans hαn).ne'; field_simp [hn0]
        have hcomm : ∀ x : EuclideanSpace ℝ (Fin n), ‖x - y‖ₑ ^ (α - n) =
            ‖y - x‖ₑ ^ ((n : ℝ) * (α / n - 1)) := fun x ↦ by rw [eNorm_sub_rev, hexp]
        simp_rw [hcomm]
        exact hsub.trans_eq (by
          rw [Measure.real, ball_volume_toReal_eq zero_lt_one, one_pow, one_mul])
      have hf_ball : ∫⁻ y in Metric.ball 0 (2 * r), ‖g y‖ₑ < ∞ := by
        have heq_f :
            ∫⁻ y in Metric.ball 0 (2 * r), ‖g y‖ₑ = ∫⁻ y in Metric.ball 0 (2 * r), ‖f y‖ₑ :=
          lintegral_congr_ae (ae_restrict_of_ae (hfg.symm.mono fun _ hy ↦ congrArg (‖·‖ₑ) hy))
        rw [heq_f]
        have hf_on := (hf.locallyIntegrable.integrableOn_isCompact
          (isCompact_closedBall 0 (2 * r))).mono_set ball_subset_closedBall
        exact hf_on.2
      rw [hnear_eq]
      refine (setLIntegral_mono' measurableSet_ball fun y _ ↦
        mul_le_mul_of_nonneg_right (hker y) zero_le).trans_lt ?_
      rw [lintegral_const_mul' _ _ hCk_lt.ne]; exact ENNReal.mul_lt_top hCk_lt hf_ball
    have hfar_lt : ∫⁻ x in Metric.ball 0 r, ∫⁻ y in (Metric.ball 0 (2 * r))ᶜ,
        ‖x - y‖ₑ ^ (α - n) * ‖f y‖ₑ < ∞ := by
      refine (setLIntegral_mono' measurableSet_ball fun x hx ↦
        far_rieszPotential_le hα hαn hlam1 hC₁ hf.aestronglyMeasurable
          hK_eq.symm.le hr hx).trans_lt ?_
      rw [setLIntegral_const]; exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top measure_ball_lt_top
    have hm1 : AEMeasurable (fun x ↦ ∫⁻ y in Metric.ball 0 (2 * r),
        ‖x - y‖ₑ ^ (α - n) * ‖f y‖ₑ) (volume.restrict (Metric.ball 0 r)) := by
      have hcongr : (fun x ↦ ∫⁻ y in Metric.ball 0 (2 * r), ‖x - y‖ₑ ^ (α - n) * ‖f y‖ₑ) =
          fun x ↦ ∫⁻ y in Metric.ball 0 (2 * r), ‖x - y‖ₑ ^ (α - n) * ‖g y‖ₑ := by
        ext x; exact lintegral_congr_ae (ae_restrict_of_ae (hfg.mono fun _ hy ↦ by dsimp; rw [hy]))
      rw [hcongr]; exact hm.aemeasurable.lintegral_prod_right'.restrict
    have hsplit : ∀ x, TauCeti.rieszPotential volume α f x =
        (∫⁻ y in Metric.ball 0 (2 * r), ‖x - y‖ₑ ^ (α - n) * ‖f y‖ₑ) +
        (∫⁻ y in (Metric.ball 0 (2 * r))ᶜ, ‖x - y‖ₑ ^ (α - n) * ‖f y‖ₑ) := fun x ↦ by
      rw [TauCeti.rieszPotential_def, finrank_euclideanSpace_fin,
        ← lintegral_add_compl _ (measurableSet_ball
          (x := (0 : EuclideanSpace ℝ (Fin n))) (ε := 2 * r))]
    simp_rw [hsplit]
    rw [lintegral_add_left' hm1]; exact ENNReal.add_lt_top.2 ⟨hnear_lt, hfar_lt⟩

/-- Almost-everywhere convergence (Bochner integrability) of the Riesz potential integral
`y ↦ ‖x - y‖ ^ (α - n) * f y` for every `f ∈ M^{Φ, λ}(0)` under `CondPhi14`. -/
theorem ae_integrable_rieszPotentialReal {n : ℕ} {α lam mu C₁ : ℝ}
    {Φ Ψ : MusielakOrliczSeq.OrliczFun} (hα : 0 < α) (hαn : α < (n : ℝ))
    (hlam1 : lam < 1) (hC₁ : CondPhi14 n α lam mu C₁ Φ Ψ)
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : MemCentralMorreyOrlicz (ofRealYoung Φ) lam f) :
    ∀ᵐ x ∂volume, Integrable (fun y : EuclideanSpace ℝ (Fin n) ↦ ‖x - y‖ ^ (α - n) * f y)
      volume := by
  have hn : 0 < n := Nat.cast_pos.1 (hα.trans hαn)
  have : Nontrivial (EuclideanSpace ℝ (Fin n)) :=
    Module.finrank_pos_iff (R := ℝ).1 (by simpa [finrank_euclideanSpace_fin] using hn)
  have hfin_ball : ∀ k : ℕ,
      ∀ᵐ x ∂(volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) ((k : ℝ) + 1))),
        TauCeti.rieszPotential volume α f x < ∞ := fun k ↦ by
    refine ae_lt_top' ?_ (lintegral_ball_rieszPotential_lt_top hα hαn hlam1 hC₁ hf
      (by positivity : (0 : ℝ) < (k : ℝ) + 1)).ne
    set g := hf.aestronglyMeasurable.mk f
    have hfg : f =ᵐ[volume] g := hf.aestronglyMeasurable.ae_eq_mk
    have hm : Measurable (Function.uncurry fun x y : EuclideanSpace ℝ (Fin n) ↦
        ‖x - y‖ₑ ^ (α - n) * ‖g y‖ₑ) :=
      ((by fun_prop : Measurable fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
        ‖p.1 - p.2‖ₑ ^ (α - n)).mul
          (hf.aestronglyMeasurable.stronglyMeasurable_mk.measurable.comp measurable_snd).eNorm)
    have hcongr :
        TauCeti.rieszPotential volume α f = fun x ↦ ∫⁻ y, ‖x - y‖ₑ ^ (α - n) * ‖g y‖ₑ := by
      ext x; rw [TauCeti.rieszPotential_def, finrank_euclideanSpace_fin]
      exact lintegral_congr_ae (hfg.mono fun _ hy ↦ by dsimp only; rw [hy])
    rw [hcongr]; exact hm.aemeasurable.lintegral_prod_right'.restrict
  have hUnion : (⋃ k : ℕ, Metric.ball (0 : EuclideanSpace ℝ (Fin n)) ((k : ℝ) + 1)) = univ := by
    refine eq_univ_of_forall fun x ↦ ?_
    obtain ⟨k, hk⟩ := exists_nat_gt ‖x‖
    exact mem_iUnion.2 ⟨k, mem_ball_zero_iff.2 (hk.trans (by linarith))⟩
  have hfin : ∀ᵐ x ∂volume, TauCeti.rieszPotential volume α f x < ∞ := by
    rw [ae_iff]
    have hsub : {x | ¬ TauCeti.rieszPotential volume α f x < ∞} ⊆
        ⋃ k : ℕ, Metric.ball (0 : EuclideanSpace ℝ (Fin n)) ((k : ℝ) + 1) ∩
          {x | ¬ TauCeti.rieszPotential volume α f x < ∞} := fun x hx ↦ by
      obtain ⟨k, hk⟩ := mem_iUnion.1 (hUnion ▸ mem_univ x)
      exact mem_iUnion.2 ⟨k, hk, hx⟩
    refine nonpos_iff_eq_zero.1 ((measure_mono hsub).trans ((measure_iUnion_le _).trans ?_))
    refine (tsum_eq_zero_iff.2 fun k ↦ ?_).le
    rw [inter_comm, ← Measure.restrict_apply₀' measurableSet_ball.nullMeasurableSet]
    exact ae_iff.1 (hfin_ball k)
  filter_upwards [hfin] with x hx_fin
  have hk_meas : Measurable fun y : EuclideanSpace ℝ (Fin n) ↦ ‖x - y‖ ^ (α - n) := by fun_prop
  refine ⟨hk_meas.aestronglyMeasurable.mul hf.aestronglyMeasurable, ?_⟩
  have hae_ne : ∀ᵐ y ∂(volume : Measure (EuclideanSpace ℝ (Fin n))), y ≠ x := by
    rw [ae_iff]; simp [measure_singleton x]
  have hae_enorm : (fun y : EuclideanSpace ℝ (Fin n) ↦ ‖‖x - y‖ ^ (α - n) * f y‖ₑ) =ᵐ[volume]
      fun y ↦ ‖x - y‖ₑ ^ (α - n) * ‖f y‖ₑ := by
    filter_upwards [hae_ne] with y hyx
    have hpos : 0 < ‖x - y‖ := norm_sub_pos_iff.2 hyx.symm
    rw [eNorm_mul, Real.eNorm_of_nonneg (Real.rpow_nonneg hpos.le _),
      ← ENNReal.ofReal_rpow_of_pos hpos, ofReal_norm]
  change ∫⁻ y, ‖‖x - y‖ ^ (α - n) * f y‖ₑ < ∞
  rw [lintegral_congr_ae hae_enorm]
  simpa [TauCeti.rieszPotential_def, finrank_euclideanSpace_fin] using hx_fin

/-- Local integrability of `rieszPotentialReal α f` for every `f ∈ M^{Φ, λ}(0)` under
`CondPhi14`. -/
theorem locallyIntegrable_rieszPotentialReal {n : ℕ} {α lam mu C₁ : ℝ}
    {Φ Ψ : MusielakOrliczSeq.OrliczFun} (hα : 0 < α) (hαn : α < (n : ℝ))
    (hlam1 : lam < 1) (hC₁ : CondPhi14 n α lam mu C₁ Φ Ψ)
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : MemCentralMorreyOrlicz (ofRealYoung Φ) lam f) :
    LocallyIntegrable (rieszPotentialReal α f) volume := by
  rw [locallyIntegrable_iff]; intro S hS
  obtain ⟨R₀, hSR₀⟩ := hS.isBounded.subset_ball 0
  set r : ℝ := max 1 R₀; have hr : 0 < r := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hint_ball : IntegrableOn (rieszPotentialReal α f) (Metric.ball 0 r) := by
    refine ⟨(aestronglyMeasurable_rieszPotentialReal α hf.aestronglyMeasurable).restrict, ?_⟩
    change ∫⁻ x in Metric.ball 0 r, ‖rieszPotentialReal α f x‖ₑ < ∞
    exact (setLIntegral_mono' measurableSet_ball fun x _ ↦
      enorm_rieszPotentialReal_le α f x).trans_lt
      (lintegral_ball_rieszPotential_lt_top hα hαn hlam1 hC₁ hf hr)
  exact hint_ball.mono_set (hSR₀.trans (Metric.ball_subset_ball (le_max_right _ _)))

end DyadicKernelHelpers

end Papers.arxiv_2302_09538
