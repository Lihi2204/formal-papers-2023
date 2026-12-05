module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yayun Wu, "The generalized Bernoulli
   numbers and its relation with the Riemann zeta function at odd-integer arguments",
   arXiv:2308.12521, https://arxiv.org/abs/2308.12521. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.Arcosh
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import TauCeti.Analysis.SpecialFunctions.Beta.Basic

/-!
# Analytic Estimates and Asymptotics for the Hyperbolic Sequence $I_n$

This module formalizes the analytic properties of the sequence of integrals
$$I_n = \int_0^1 \frac{u^{2n - 1}}{\mathrm{asech}(u)} \, du$$
studied in Section 5, proving strict positivity, antitonicity, the Beta--Gamma upper bound and
convergence $\lim_{n \to \infty} I_n = 0$, as well as the polynomial lower bound
$I_n \ge c / \sqrt{n}$ for $n \ge 1$ showing that $I_n$ decays only polynomially rather than
exponentially.

## Main definitions

- `paperI`: the integral sequence $I_n = \int_0^1 u^{2n - 1} / \mathrm{arcosh}(u^{-1}) \, du$.

## Main results

- `sinh_le_mul_cosh`, `sq_div_two_le_cosh_sub_one`, `sqrt_one_sub_sq_le_arcosh_inv`,
  `sqrt_one_sub_le_arcosh_inv`, `inv_arcosh_inv_le_one_sub_rpow`,
  `arcosh_inv_le_two_mul_sqrt_one_sub`, `inv_arcosh_inv_le_div_sqrt_mul`,
  `inv_arcosh_inv_le_inv_arcosh_two`: elementary hyperbolic calculus bounds for
  $\mathrm{arcosh}(u^{-1})$ on $(0, 1)$.
- `intervalIntegrable_inv_arcosh_inv`, `intervalIntegrable_paperI`, `paperI_pos`,
  `paperI_antitone`: integrability, strict positivity, and antitonicity of `paperI`.
- `integral_pow_mul_inv_sub_one_rpow`, `paperI_le_eta_bound`,
  `gamma_add_half_div_gamma_add_one`, `gamma_add_half_div_gamma_add_one_le`,
  `tendsto_paperI_atTop`: Beta--Gamma evaluation, splitting estimate on $[0, \eta]$ and
  $[\eta, 1]$, and $\lim_{n \to \infty} I_n = 0$.
- `exists_pos_sqrt_le_paperI`: uniform lower bound $c / \sqrt{n} \le I_n$ for all $n \ge 1$.

## Source correspondence

Formalizes the analytic estimates of Section 5 in
`Generalized_Bernoulli_numbers_and__Riemann_zeta_function.tex`
(`arXiv:2308.12521`):

- Theorem 5.1 integral definition, positivity, monotonicity, Equations (30)--(31) comparison
  bounds, Beta--Gamma splitting bound, and $\lim_{n \to \infty} I_n = 0$ (`paperI`,
  `intervalIntegrable_inv_arcosh_inv`, `intervalIntegrable_paperI`, `paperI_pos`,
  `paperI_antitone`, `inv_arcosh_inv_le_div_sqrt_mul`, `integral_pow_mul_inv_sub_one_rpow`,
  `paperI_le_eta_bound`, `gamma_add_half_div_gamma_add_one_le`, `tendsto_paperI_atTop`);
- Polynomial lower bound `exists_pos_sqrt_le_paperI` substantiating the non-exponential decay
  of $I_n$ relevant to Theorem 5.2.

## Formalization Notes

None (the failure of Theorem 5.2(1) to follow from Theorem 5.1 is formalized separately in
`Papers/arxiv_2308_12521/ErrataCounterexamples.lean`).
-/

public section

noncomputable section

namespace Papers.arxiv_2308_12521

open Filter Finset MeasureTheory Set
open scoped Topology

/-! ### 1. Definition and elementary hyperbolic calculus bounds -/

/-- The hyperbolic integral sequence
$I_n = \int_0^1 u^{2n - 1} / \mathrm{arcosh}(u^{-1}) \, du$. -/
def paperI (n : ℕ) : ℝ :=
  ∫ u in (0 : ℝ)..1, u ^ (2 * n - 1) / Real.arcosh u⁻¹

/-- Definitional unfolding of `paperI`. -/
theorem paperI_def (n : ℕ) :
    paperI n = ∫ u in (0 : ℝ)..1, u ^ (2 * n - 1) / Real.arcosh u⁻¹ := by rfl

/-- At `n = 0`, `paperI 0` equals the integral of `(Real.arcosh u⁻¹)⁻¹` on `[0, 1]`. -/
theorem paperI_zero :
    paperI 0 = ∫ u in (0 : ℝ)..1, (Real.arcosh u⁻¹)⁻¹ := by
  rw [paperI_def]
  refine intervalIntegral.integral_congr fun u _ ↦ ?_
  simp [one_div]

/-- Hyperbolic bound $\sinh t \le t \cosh t$ for all $t \ge 0$. -/
theorem sinh_le_mul_cosh {t : ℝ} (ht : 0 ≤ t) : Real.sinh t ≤ t * Real.cosh t := by
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · simp
  · have hderiv : ∀ x ∈ Set.Ioo 0 t,
        HasDerivAt (fun y : ℝ ↦ y * Real.cosh y - Real.sinh y) (x * Real.sinh x) x :=
      fun x _ ↦ (((hasDerivAt_id x).mul (Real.hasDerivAt_cosh x)).sub
        (Real.hasDerivAt_sinh x)).congr_deriv (by simp only [id_eq, one_mul]; ring)
    obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope
      (fun x : ℝ ↦ x * Real.cosh x - Real.sinh x) (fun x : ℝ ↦ x * Real.sinh x)
      ht_pos (by fun_prop) hderiv
    simp only [zero_mul, Real.sinh_zero, sub_zero] at hslope
    have hmul : 0 ≤ (c * Real.sinh c) * t :=
      mul_nonneg (mul_nonneg hc.1.le (Real.sinh_nonneg_iff.mpr hc.1.le)) ht_pos.le
    rw [hslope, div_mul_cancel₀ _ ht_pos.ne'] at hmul
    linarith

private lemma id_le_sinh {t : ℝ} (ht : 0 ≤ t) : t ≤ Real.sinh t := by
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · simp
  · obtain ⟨c, _, hslope⟩ := exists_hasDerivAt_eq_slope
      (fun x : ℝ ↦ Real.sinh x - x) (fun x : ℝ ↦ Real.cosh x - 1)
      ht_pos (by fun_prop) (fun x _ ↦ (Real.hasDerivAt_sinh x).sub (hasDerivAt_id x))
    simp only [Real.sinh_zero, sub_zero] at hslope
    have hmul : 0 ≤ (Real.cosh c - 1) * t :=
      mul_nonneg (sub_nonneg.mpr (Real.one_le_cosh c)) ht_pos.le
    rw [hslope, div_mul_cancel₀ _ ht_pos.ne'] at hmul
    linarith

/-- Quadratic lower bound $t^2 / 2 \le \cosh t - 1$ for all $t \ge 0$. -/
theorem sq_div_two_le_cosh_sub_one {t : ℝ} (ht : 0 ≤ t) : t ^ 2 / 2 ≤ Real.cosh t - 1 := by
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · simp
  · have hderiv : ∀ x ∈ Set.Ioo 0 t,
        HasDerivAt (fun y : ℝ ↦ Real.cosh y - 1 - y ^ 2 / 2) (Real.sinh x - x) x := by
      intro x _
      have hd := ((Real.hasDerivAt_cosh x).sub (hasDerivAt_const x 1)).sub
        ((hasDerivAt_pow 2 x).div_const 2)
      refine hd.congr_deriv ?_
      simp only [sub_zero, Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]
      ring
    obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope
      (fun x : ℝ ↦ Real.cosh x - 1 - x ^ 2 / 2) (fun x : ℝ ↦ Real.sinh x - x)
      ht_pos (by fun_prop) hderiv
    simp only [Real.cosh_zero, sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      zero_div, sub_zero] at hslope
    have hmul : 0 ≤ (Real.sinh c - c) * t :=
      mul_nonneg (sub_nonneg.mpr (id_le_sinh hc.1.le)) ht_pos.le
    rw [hslope, div_mul_cancel₀ _ ht_pos.ne'] at hmul
    linarith

/-- Lower bound $\sqrt{1 - u^2} \le \mathrm{arcosh}(u^{-1})$ for $u \in (0, 1)$. -/
theorem sqrt_one_sub_sq_le_arcosh_inv {u : ℝ} (hu : u ∈ Set.Ioo (0 : ℝ) 1) :
    Real.sqrt (1 - u ^ 2) ≤ Real.arcosh u⁻¹ := by
  have ht : 0 ≤ Real.arcosh u⁻¹ := (Real.arcosh_pos (Real.one_lt_inv_of_mem_Ioo hu)).le
  have hle := sinh_le_mul_cosh ht
  rw [Real.sinh_arcosh_inv hu, Real.cosh_arcosh_inv hu, ← div_eq_mul_inv] at hle
  exact (div_le_div_iff_of_pos_right hu.1).mp hle

/-- Lower bound $\sqrt{1 - u} \le \mathrm{arcosh}(u^{-1})$ for $u \in (0, 1)$. -/
theorem sqrt_one_sub_le_arcosh_inv {u : ℝ} (hu : u ∈ Set.Ioo (0 : ℝ) 1) :
    Real.sqrt (1 - u) ≤ Real.arcosh u⁻¹ :=
  (Real.sqrt_le_sqrt (by nlinarith [hu.1, hu.2])).trans (sqrt_one_sub_sq_le_arcosh_inv hu)

/-- Strict positivity of $(\mathrm{arcosh}(u^{-1}))^{-1}$ on $(0, 1)$. -/
theorem inv_arcosh_inv_pos {u : ℝ} (hu : u ∈ Set.Ioo (0 : ℝ) 1) :
    0 < (Real.arcosh u⁻¹)⁻¹ :=
  inv_pos.mpr (Real.arcosh_pos (Real.one_lt_inv_of_mem_Ioo hu))

/-- Upper bound $(\mathrm{arcosh}(u^{-1}))^{-1} \le (1 - u)^{-1/2}$ on $(0, 1)$. -/
theorem inv_arcosh_inv_le_one_sub_rpow {u : ℝ} (hu : u ∈ Set.Ioo (0 : ℝ) 1) :
    (Real.arcosh u⁻¹)⁻¹ ≤ (1 - u) ^ (-(1 / 2 : ℝ)) := by
  have hpos : 0 < Real.sqrt (1 - u) := Real.sqrt_pos.mpr (sub_pos.mpr hu.2)
  have hinv := inv_anti₀ hpos (sqrt_one_sub_le_arcosh_inv hu)
  refine hinv.trans_eq ?_
  rw [Real.sqrt_eq_rpow, ← Real.rpow_neg (sub_pos.mpr hu.2).le (1 / 2 : ℝ)]

/-- Upper bound $\mathrm{arcosh}(u^{-1}) \le 2\sqrt{1 - u}$ on $[1/2, 1)$. -/
theorem arcosh_inv_le_two_mul_sqrt_one_sub {u : ℝ} (hu : u ∈ Set.Ico (1 / 2 : ℝ) 1) :
    Real.arcosh u⁻¹ ≤ 2 * Real.sqrt (1 - u) := by
  have hu0 : 0 < u := by linarith [hu.1]
  have hu_mem : u ∈ Set.Ioo (0 : ℝ) 1 := ⟨hu0, hu.2⟩
  have ht0 : 0 ≤ Real.arcosh u⁻¹ := (Real.arcosh_pos (Real.one_lt_inv_of_mem_Ioo hu_mem)).le
  have hsq := sq_div_two_le_cosh_sub_one ht0
  rw [Real.cosh_arcosh_inv hu_mem] at hsq
  have hdiv : u⁻¹ - 1 ≤ 2 * (1 - u) := by
    rw [show u⁻¹ - 1 = (1 - u) / u by field_simp [hu0.ne'], div_le_iff₀ hu0]
    nlinarith [hu.1, hu.2]
  have hpow : Real.arcosh u⁻¹ ^ 2 ≤ (2 * Real.sqrt (1 - u)) ^ 2 := by
    calc
      Real.arcosh u⁻¹ ^ 2 ≤ 2 * (u⁻¹ - 1) := by linarith
      _ ≤ 4 * (1 - u) := by linarith
      _ = 4 * Real.sqrt (1 - u) ^ 2 := by rw [Real.sq_sqrt (sub_nonneg.mpr hu.2.le)]
      _ = (2 * Real.sqrt (1 - u)) ^ 2 := by ring
  exact le_of_pow_le_pow_left₀ two_ne_zero (by positivity) hpow

/-- Asymptotic-style upper bound
$(\mathrm{arcosh}(u^{-1}))^{-1} \le \eta^{-1/2} (u^{-1} - 1)^{-1/2}$
for $\eta \in (0, 1)$ and $u \in (\eta, 1)$. -/
theorem inv_arcosh_inv_le_div_sqrt_mul {η u : ℝ} (hη : η ∈ Set.Ioo (0 : ℝ) 1)
    (hu : u ∈ Set.Ioo η 1) :
    (Real.arcosh u⁻¹)⁻¹ ≤ (1 / Real.sqrt η) * (1 / u - 1) ^ (-(1 / 2 : ℝ)) := by
  have hu_mem : u ∈ Set.Ioo (0 : ℝ) 1 := ⟨hη.1.trans hu.1, hu.2⟩
  have h1u : 0 < 1 / u - 1 := by
    rw [one_div, sub_pos]
    exact Real.one_lt_inv_of_mem_Ioo hu_mem
  have hprod : η * (1 / u - 1) ≤ 1 - u := by
    calc
      η * (1 / u - 1) ≤ u * (1 / u - 1) := mul_le_mul_of_nonneg_right hu.1.le h1u.le
      _ = 1 - u := by field_simp [hu_mem.1.ne']
  have hsqrt_le : Real.sqrt η * Real.sqrt (1 / u - 1) ≤ Real.arcosh u⁻¹ := by
    rw [← Real.sqrt_mul hη.1.le]
    exact (Real.sqrt_le_sqrt hprod).trans (sqrt_one_sub_le_arcosh_inv hu_mem)
  have hinv := inv_anti₀ (mul_pos (Real.sqrt_pos.mpr hη.1) (Real.sqrt_pos.mpr h1u)) hsqrt_le
  refine hinv.trans_eq ?_
  rw [mul_inv, Real.sqrt_eq_rpow η, Real.sqrt_eq_rpow (1 / u - 1),
    ← Real.rpow_neg h1u.le (1 / 2 : ℝ), one_div (η ^ (1 / 2 : ℝ))]

/-- Uniform upper bound $(\mathrm{arcosh}(u^{-1}))^{-1} \le (\mathrm{arcosh}\,2)^{-1}$ on
$(0, 1/2]$. -/
theorem inv_arcosh_inv_le_inv_arcosh_two {u : ℝ} (hu : u ∈ Set.Ioc (0 : ℝ) (1 / 2)) :
    (Real.arcosh u⁻¹)⁻¹ ≤ (Real.arcosh 2)⁻¹ := by
  have h2_le : (2 : ℝ) ≤ u⁻¹ :=
    (by norm_num : (2 : ℝ) ≤ (1 / 2 : ℝ)⁻¹).trans (inv_anti₀ hu.1 hu.2)
  exact inv_anti₀ Real.arcosh_two_pos
    ((Real.arcosh_le_arcosh_iff (by norm_num) (by linarith)).mpr h2_le)

/-! ### 2. Integrability, positivity, and antitonicity of `paperI` -/

private lemma measurable_inv_arcosh_inv :
    Measurable (fun u : ℝ ↦ (Real.arcosh u⁻¹)⁻¹) := by
  rw [show (fun u : ℝ ↦ (Real.arcosh u⁻¹)⁻¹) =
      fun u : ℝ ↦ (Real.log (u⁻¹ + Real.sqrt ((u⁻¹) ^ 2 - 1)))⁻¹ from
    funext fun u ↦ by rw [Real.arcosh_def]]
  fun_prop

private lemma intervalIntegrable_one_sub_inv_sqrt {a b : ℝ}
    (ha : a ∈ Set.Icc (0 : ℝ) 1) (hb : b ∈ Set.Icc (0 : ℝ) 1) :
    IntervalIntegrable (fun t : ℝ ↦ (1 - t) ^ (-(1 / 2 : ℝ))) volume a b := by
  have hbeta := TauCeti.intervalIntegrable_rpow_mul_one_sub_rpow zero_lt_one
    (by norm_num : (0 : ℝ) < 1 / 2) ha hb
  simpa only [sub_self, Real.rpow_zero, one_mul,
    show (1 / 2 : ℝ) - 1 = -(1 / 2 : ℝ) by norm_num] using hbeta

/-- Interval integrability of $u \mapsto (\mathrm{arcosh}(u^{-1}))^{-1}$ on $[0, 1]$. -/
theorem intervalIntegrable_inv_arcosh_inv :
    IntervalIntegrable (fun u : ℝ ↦ (Real.arcosh u⁻¹)⁻¹) volume 0 1 := by
  have hbound := intervalIntegrable_one_sub_inv_sqrt ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩
  have hbound_Ioo : IntegrableOn (fun u : ℝ ↦ (1 - u) ^ (-(1 / 2 : ℝ))) (Set.Ioo 0 1) :=
    (integrableOn_congr_set_ae Ioo_ae_eq_Ioc).mpr
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp hbound)
  have hIoo : IntegrableOn (fun u : ℝ ↦ (Real.arcosh u⁻¹)⁻¹) (Set.Ioo 0 1) := by
    refine hbound_Ioo.mono' measurable_inv_arcosh_inv.aestronglyMeasurable.restrict ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
    rw [Real.norm_eq_abs, abs_of_pos (inv_arcosh_inv_pos hu)]
    exact inv_arcosh_inv_le_one_sub_rpow hu
  exact (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mpr
    ((integrableOn_congr_set_ae Ioo_ae_eq_Ioc).mp hIoo)

/-- Interval integrability of the integrand of `paperI n` on $[0, 1]$ for every
$n \in \mathbb{N}$. -/
theorem intervalIntegrable_paperI (n : ℕ) :
    IntervalIntegrable (fun u : ℝ ↦ u ^ (2 * n - 1) / Real.arcosh u⁻¹) volume 0 1 := by
  simpa only [div_eq_mul_inv] using
    intervalIntegrable_inv_arcosh_inv.continuousOn_mul (by fun_prop : ContinuousOn
      (fun u : ℝ ↦ u ^ (2 * n - 1)) (Set.uIcc 0 1))

/-- Strict positivity $0 < I_n$ for every $n \in \mathbb{N}$. -/
theorem paperI_pos (n : ℕ) : 0 < paperI n := by
  rw [paperI_def]
  let f : ℝ → ℝ := fun u ↦ u ^ (2 * n - 1) / Real.arcosh u⁻¹
  have hf_ae_nn : 0 ≤ᵐ[volume.restrict (Set.uIoc 0 1)] f := by
    rw [Set.uIoc_of_le zero_le_one]
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
    exact div_nonneg (pow_nonneg hu.1.le _) (Real.arcosh_nonneg ((one_le_inv₀ hu.1).mpr hu.2))
  have hsupp : Set.Ioo (0 : ℝ) 1 ⊆ Function.support f ∩ Set.Ioc 0 1 := fun u hu ↦
    ⟨Function.mem_support.mpr (div_pos (pow_pos hu.1 _)
      (Real.arcosh_pos (Real.one_lt_inv_of_mem_Ioo hu))).ne', ⟨hu.1, hu.2.le⟩⟩
  have hvol : 0 < volume (Function.support f ∩ Set.Ioc (0 : ℝ) 1) := by
    have hIoo_pos : 0 < volume (Set.Ioo (0 : ℝ) 1) := by rw [Real.volume_Ioo]; norm_num
    exact hIoo_pos.trans_le (measure_mono hsupp)
  exact (intervalIntegral.integral_pos_iff_support_of_nonneg_ae' hf_ae_nn
    (intervalIntegrable_paperI n)).mpr ⟨zero_lt_one, hvol⟩

/-- Antitonicity $I_n \le I_m$ for $m \le n$. -/
theorem paperI_antitone : Antitone paperI := by
  intro m n hmn
  rw [paperI_def, paperI_def]
  refine intervalIntegral.integral_mono_on_of_le_Ioo zero_le_one
    (intervalIntegrable_paperI n) (intervalIntegrable_paperI m) fun u hu ↦ ?_
  have harc : 0 < Real.arcosh u⁻¹ := Real.arcosh_pos (Real.one_lt_inv_of_mem_Ioo hu)
  exact div_le_div_of_nonneg_right (pow_le_pow_of_le_one hu.1.le hu.2.le (by omega)) harc.le

/-! ### 3. Beta--Gamma upper bound and limit $I_n \to 0$ -/

private lemma beta_eval_gamma (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
    ProbabilityTheory.beta a b = Real.Gamma a * Real.Gamma b / Real.Gamma (a + b) := by
  rw [ProbabilityTheory.beta_eq_betaIntegralReal a b ha hb]
  have ha_re : 0 < (a : ℂ).re := by simpa using ha
  have hb_re : 0 < (b : ℂ).re := by simpa using hb
  rw [Complex.betaIntegral_eq_Gamma_mul_div (a : ℂ) (b : ℂ) ha_re hb_re,
    ← Complex.ofReal_add, Complex.Gamma_ofReal, Complex.Gamma_ofReal, Complex.Gamma_ofReal,
    ← Complex.ofReal_mul, ← Complex.ofReal_div, Complex.ofReal_re]

private lemma pow_mul_inv_sub_one_eq {n : ℕ} (hn : 1 ≤ n) {u : ℝ}
    (hu : u ∈ Set.Ioo (0 : ℝ) 1) :
    u ^ (2 * n - 1) * (1 / u - 1) ^ (-(1 / 2 : ℝ)) =
      u ^ ((2 * (n : ℝ) + 1 / 2) - 1) * (1 - u) ^ ((1 / 2 : ℝ) - 1) := by
  have hu0 : 0 < u := hu.1
  have h1u : 0 ≤ 1 - u := (sub_pos.mpr hu.2).le
  have hexp : ((2 * n - 1 : ℕ) : ℝ) = 2 * (n : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega)]
    push_cast
    ring
  have hsub : 1 / u - 1 = (1 - u) * u⁻¹ := by field_simp [hu0.ne']
  rw [← Real.rpow_natCast u (2 * n - 1), hexp, hsub, Real.mul_rpow h1u (inv_pos.mpr hu0).le,
    ← Real.rpow_neg_one u, ← Real.rpow_mul hu0.le]
  have h12 : (-1 : ℝ) * -(1 / 2 : ℝ) = 1 / 2 := by norm_num
  rw [h12, show u ^ (2 * (n : ℝ) - 1) * ((1 - u) ^ (-(1 / 2 : ℝ)) * u ^ (1 / 2 : ℝ)) =
      (u ^ (2 * (n : ℝ) - 1) * u ^ (1 / 2 : ℝ)) * (1 - u) ^ (-(1 / 2 : ℝ)) by ring,
    ← Real.rpow_add hu0,
    show 2 * (n : ℝ) - 1 + 1 / 2 = (2 * (n : ℝ) + 1 / 2) - 1 by ring,
    show -(1 / 2 : ℝ) = (1 / 2 : ℝ) - 1 by norm_num]

private lemma integrable_pow_mul_inv_sub_one_rpow {n : ℕ} (hn : 1 ≤ n) :
    IntervalIntegrable (fun u : ℝ ↦ u ^ (2 * n - 1) * (1 / u - 1) ^ (-(1 / 2 : ℝ)))
      volume 0 1 := by
  have ha : 0 < 2 * (n : ℝ) + 1 / 2 := by positivity
  have hbeta := TauCeti.intervalIntegrable_rpow_mul_one_sub_rpow ha
    (by norm_num : (0 : ℝ) < 1 / 2) ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩
  have hIoo : IntegrableOn
      (fun u : ℝ ↦ u ^ ((2 * (n : ℝ) + 1 / 2) - 1) * (1 - u) ^ ((1 / 2 : ℝ) - 1))
      (Set.Ioo 0 1) :=
    (integrableOn_congr_set_ae Ioo_ae_eq_Ioc).mpr
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp hbeta)
  have hIoo' : IntegrableOn
      (fun u : ℝ ↦ u ^ (2 * n - 1) * (1 / u - 1) ^ (-(1 / 2 : ℝ))) (Set.Ioo 0 1) :=
    hIoo.congr_fun (fun _ hu ↦ (pow_mul_inv_sub_one_eq hn hu).symm) measurableSet_Ioo
  exact (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mpr
    ((integrableOn_congr_set_ae Ioo_ae_eq_Ioc).mp hIoo')

/-- Exact Beta--Gamma evaluation
$\int_0^1 u^{2n - 1} (u^{-1} - 1)^{-1/2} \, du =
\sqrt{\pi}\,\Gamma(2n + 1/2) / \Gamma(2n + 1)$ for $n \ge 1$. -/
theorem integral_pow_mul_inv_sub_one_rpow {n : ℕ} (hn : 1 ≤ n) :
    (∫ u in (0 : ℝ)..1, u ^ (2 * n - 1) * (1 / u - 1) ^ (-(1 / 2 : ℝ))) =
      Real.sqrt Real.pi * Real.Gamma (2 * (n : ℝ) + 1 / 2) / Real.Gamma (2 * (n : ℝ) + 1) := by
  have ha : 0 < 2 * (n : ℝ) + 1 / 2 := by positivity
  have hb : (0 : ℝ) < 1 / 2 := by norm_num
  have hcongr :
      (∫ u in (0 : ℝ)..1, u ^ (2 * n - 1) * (1 / u - 1) ^ (-(1 / 2 : ℝ))) =
        ∫ u in (0 : ℝ)..1, u ^ ((2 * (n : ℝ) + 1 / 2) - 1) * (1 - u) ^ ((1 / 2 : ℝ) - 1) := by
    rw [intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_of_le zero_le_one,
      MeasureTheory.integral_Ioc_eq_integral_Ioo, MeasureTheory.integral_Ioc_eq_integral_Ioo]
    exact setIntegral_congr_fun measurableSet_Ioo fun _ hu ↦ pow_mul_inv_sub_one_eq hn hu
  rw [hcongr, TauCeti.integral_rpow_mul_one_sub_rpow ha hb, beta_eval_gamma _ _ ha hb,
    Real.Gamma_one_half_eq, show (2 * (n : ℝ) + 1 / 2) + 1 / 2 = 2 * (n : ℝ) + 1 by ring]
  ring

private lemma uIcc_zero_subset {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) :
    Set.uIcc (0 : ℝ) a ⊆ Set.uIcc (0 : ℝ) 1 := by
  rw [Set.uIcc_of_le ha0, Set.uIcc_of_le zero_le_one]; exact Set.Icc_subset_Icc_right ha1

private lemma uIcc_one_subset {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) :
    Set.uIcc a (1 : ℝ) ⊆ Set.uIcc (0 : ℝ) 1 := by
  rw [Set.uIcc_of_le ha1, Set.uIcc_of_le zero_le_one]; exact Set.Icc_subset_Icc_left ha0

/-- Splitting bound on `paperI n` for any $\eta \in (0, 1)$ and $n \ge 1$. -/
theorem paperI_le_eta_bound {η : ℝ} (hη : η ∈ Set.Ioo (0 : ℝ) 1) {n : ℕ} (hn : 1 ≤ n) :
    paperI n ≤
      η ^ (2 * n - 1) * paperI 0 +
        (1 / Real.sqrt η) *
          (Real.sqrt Real.pi * Real.Gamma (2 * (n : ℝ) + 1 / 2) /
            Real.Gamma (2 * (n : ℝ) + 1)) := by
  have hsub0η := uIcc_zero_subset hη.1.le hη.2.le
  have hsubη1 := uIcc_one_subset hη.1.le hη.2.le
  have hint_n0 := (intervalIntegrable_paperI n).mono_set hsub0η
  have hint_n1 := (intervalIntegrable_paperI n).mono_set hsubη1
  have hsplit :
      paperI n =
        (∫ u in (0 : ℝ)..η, u ^ (2 * n - 1) / Real.arcosh u⁻¹) +
          ∫ u in η..1, u ^ (2 * n - 1) / Real.arcosh u⁻¹ := by
    rw [paperI_def, ← intervalIntegral.integral_add_adjacent_intervals hint_n0 hint_n1]
  have h0η_inv := intervalIntegrable_inv_arcosh_inv.mono_set hsub0η
  have hη1_inv := intervalIntegrable_inv_arcosh_inv.mono_set hsubη1
  have hfirst :
      (∫ u in (0 : ℝ)..η, u ^ (2 * n - 1) / Real.arcosh u⁻¹) ≤ η ^ (2 * n - 1) * paperI 0 := by
    have hle1 :
        (∫ u in (0 : ℝ)..η, u ^ (2 * n - 1) / Real.arcosh u⁻¹) ≤
          ∫ u in (0 : ℝ)..η, η ^ (2 * n - 1) * (Real.arcosh u⁻¹)⁻¹ := by
      refine intervalIntegral.integral_mono_on_of_le_Ioo hη.1.le hint_n0
        (h0η_inv.const_mul _) fun u hu ↦ ?_
      rw [div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hu.1.le hu.2.le _)
        (inv_arcosh_inv_pos ⟨hu.1, hu.2.trans hη.2⟩).le
    have hle2 : (∫ u in (0 : ℝ)..η, (Real.arcosh u⁻¹)⁻¹) ≤ paperI 0 := by
      rw [paperI_zero, ← intervalIntegral.integral_add_adjacent_intervals h0η_inv hη1_inv]
      have hnn : 0 ≤ ∫ u in η..1, (Real.arcosh u⁻¹)⁻¹ :=
        intervalIntegral.integral_nonneg hη.2.le fun _ hu ↦
          inv_nonneg.mpr (Real.arcosh_nonneg ((one_le_inv₀ (hη.1.trans_le hu.1)).mpr hu.2))
      linarith
    rw [intervalIntegral.integral_const_mul] at hle1
    exact hle1.trans (mul_le_mul_of_nonneg_left hle2 (pow_nonneg hη.1.le _))
  have hbeta01 := integrable_pow_mul_inv_sub_one_rpow hn
  have hbeta0η := hbeta01.mono_set hsub0η
  have hbetaη1 := hbeta01.mono_set hsubη1
  have hsecond :
      (∫ u in η..1, u ^ (2 * n - 1) / Real.arcosh u⁻¹) ≤
        (1 / Real.sqrt η) *
          (Real.sqrt Real.pi * Real.Gamma (2 * (n : ℝ) + 1 / 2) /
            Real.Gamma (2 * (n : ℝ) + 1)) := by
    have hle1 :
        (∫ u in η..1, u ^ (2 * n - 1) / Real.arcosh u⁻¹) ≤
          ∫ u in η..1,
            (1 / Real.sqrt η) * (u ^ (2 * n - 1) * (1 / u - 1) ^ (-(1 / 2 : ℝ))) := by
      refine intervalIntegral.integral_mono_on_of_le_Ioo hη.2.le hint_n1
        (hbetaη1.const_mul _) fun u hu ↦ ?_
      rw [div_eq_mul_inv, show (1 / Real.sqrt η) *
          (u ^ (2 * n - 1) * (1 / u - 1) ^ (-(1 / 2 : ℝ))) =
          u ^ (2 * n - 1) * ((1 / Real.sqrt η) * (1 / u - 1) ^ (-(1 / 2 : ℝ))) by ring]
      exact mul_le_mul_of_nonneg_left (inv_arcosh_inv_le_div_sqrt_mul hη hu)
        (pow_nonneg (hη.1.trans hu.1).le _)
    have hle2 :
        (∫ u in η..1, u ^ (2 * n - 1) * (1 / u - 1) ^ (-(1 / 2 : ℝ))) ≤
          ∫ u in (0 : ℝ)..1, u ^ (2 * n - 1) * (1 / u - 1) ^ (-(1 / 2 : ℝ)) := by
      rw [← intervalIntegral.integral_add_adjacent_intervals hbeta0η hbetaη1]
      have hnn : 0 ≤ ∫ u in (0 : ℝ)..η, u ^ (2 * n - 1) * (1 / u - 1) ^ (-(1 / 2 : ℝ)) := by
        refine intervalIntegral.integral_nonneg hη.1.le fun u hu ↦ ?_
        rcases eq_or_lt_of_le hu.1 with rfl | hu0
        · rw [zero_pow (by omega), zero_mul]
        · have hsub : 0 ≤ 1 / u - 1 := by
            rw [one_div, sub_nonneg]
            exact (Real.one_lt_inv_of_mem_Ioo ⟨hu0, hu.2.trans_lt hη.2⟩).le
          exact mul_nonneg (pow_nonneg hu.1 _) (Real.rpow_nonneg hsub _)
      linarith
    rw [intervalIntegral.integral_const_mul] at hle1
    rw [← integral_pow_mul_inv_sub_one_rpow hn]
    exact hle1.trans (mul_le_mul_of_nonneg_left hle2 (by positivity))
  linarith

/-- Product formula for the Gamma ratio $\Gamma(m + 1/2) / \Gamma(m + 1)$ for all
$m \in \mathbb{N}$. -/
theorem gamma_add_half_div_gamma_add_one (m : ℕ) :
    Real.Gamma ((m : ℝ) + 1 / 2) / Real.Gamma ((m : ℝ) + 1) =
      Real.sqrt Real.pi * ∏ k ∈ Finset.range m, (2 * (k : ℝ) + 1) / (2 * (k : ℝ) + 2) := by
  induction m with
  | zero => norm_num; exact Real.Gamma_one_half_eq
  | succ m ih =>
    have hm1 : (m : ℝ) + 1 / 2 ≠ 0 := by positivity
    have hm2 : (m : ℝ) + 1 ≠ 0 := by positivity
    have hm2' : 2 * (m : ℝ) + 2 ≠ 0 := by positivity
    rw [Nat.cast_add, Nat.cast_one, add_assoc (m : ℝ) 1 (1 / 2), add_comm 1 (1 / 2 : ℝ),
      ← add_assoc (m : ℝ) (1 / 2) 1, Real.Gamma_add_one hm1, Real.Gamma_add_one hm2,
      Finset.prod_range_succ]
    have hrat : ((m : ℝ) + 1 / 2) / ((m : ℝ) + 1) = (2 * (m : ℝ) + 1) / (2 * (m : ℝ) + 2) := by
      field_simp [hm2, hm2']
    rw [← div_mul_div_comm, hrat, ih]
    ring

/-- Wallis-type inequality
$\bigl(\prod_{k=0}^{m-1} \frac{2k+1}{2k+2}\bigr)^2 (2m + 1) \le 1$ for all $m \in \mathbb{N}$. -/
theorem prod_odd_div_even_sq_mul_le_one (m : ℕ) :
    (∏ k ∈ Finset.range m, (2 * (k : ℝ) + 1) / (2 * (k : ℝ) + 2)) ^ 2 *
      (2 * (m : ℝ) + 1) ≤ 1 := by
  induction m with
  | zero => norm_num
  | succ m ih =>
    rw [Finset.prod_range_succ, Nat.cast_add, Nat.cast_one]
    have hm2 : 2 * (m : ℝ) + 2 ≠ 0 := by positivity
    have hstep :
        (2 * (m : ℝ) + 1) * (2 * ((m : ℝ) + 1) + 1) / (2 * (m : ℝ) + 2) ^ 2 ≤ 1 := by
      rw [div_le_one (by positivity)]; nlinarith
    have heq :
        ((∏ k ∈ Finset.range m, (2 * (k : ℝ) + 1) / (2 * (k : ℝ) + 2)) *
            ((2 * (m : ℝ) + 1) / (2 * (m : ℝ) + 2))) ^ 2 * (2 * ((m : ℝ) + 1) + 1) =
          ((∏ k ∈ Finset.range m, (2 * (k : ℝ) + 1) / (2 * (k : ℝ) + 2)) ^ 2 *
              (2 * (m : ℝ) + 1)) *
            ((2 * (m : ℝ) + 1) * (2 * ((m : ℝ) + 1) + 1) / (2 * (m : ℝ) + 2) ^ 2) := by
      field_simp [hm2]
    rw [heq]
    exact (mul_le_mul ih hstep (by positivity) zero_le_one).trans_eq (one_mul 1)

/-- Explicit Gamma ratio bound
$\Gamma(m + 1/2) / \Gamma(m + 1) \le \sqrt{\pi} / \sqrt{2m + 1}$ for all $m \in \mathbb{N}$. -/
theorem gamma_add_half_div_gamma_add_one_le (m : ℕ) :
    Real.Gamma ((m : ℝ) + 1 / 2) / Real.Gamma ((m : ℝ) + 1) ≤
      Real.sqrt Real.pi / Real.sqrt (2 * (m : ℝ) + 1) := by
  rw [gamma_add_half_div_gamma_add_one m]
  have hm : 0 < 2 * (m : ℝ) + 1 := by positivity
  have hsq : (∏ k ∈ Finset.range m, (2 * (k : ℝ) + 1) / (2 * (k : ℝ) + 2)) ^ 2 ≤
      (1 / Real.sqrt (2 * (m : ℝ) + 1)) ^ 2 := by
    rw [div_pow, one_pow, Real.sq_sqrt hm.le]
    exact (le_div_iff₀ hm).mpr (prod_odd_div_even_sq_mul_le_one m)
  have hle := le_of_pow_le_pow_left₀ two_ne_zero (by positivity) hsq
  calc
    Real.sqrt Real.pi * ∏ k ∈ Finset.range m, (2 * (k : ℝ) + 1) / (2 * (k : ℝ) + 2)
      ≤ Real.sqrt Real.pi * (1 / Real.sqrt (2 * (m : ℝ) + 1)) :=
        mul_le_mul_of_nonneg_left hle (Real.sqrt_nonneg _)
    _ = Real.sqrt Real.pi / Real.sqrt (2 * (m : ℝ) + 1) := by ring

/-- The hyperbolic integral sequence converges to zero: $\lim_{n \to \infty} I_n = 0$. -/
theorem tendsto_paperI_atTop : Filter.Tendsto paperI Filter.atTop (𝓝 0) := by
  let g : ℕ → ℝ := fun n ↦
    (1 / 2 : ℝ) ^ (2 * n - 1) * paperI 0 +
      Real.sqrt 2 * Real.pi / Real.sqrt (4 * (n : ℝ) + 1)
  have hg1 : Filter.Tendsto (fun n : ℕ ↦ (1 / 2 : ℝ) ^ (2 * n - 1) * paperI 0)
      Filter.atTop (𝓝 0) := by
    have hpow : Filter.Tendsto (fun n : ℕ ↦ (1 / 2 : ℝ) ^ (2 * n - 1)) Filter.atTop (𝓝 0) :=
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).comp
        (Filter.tendsto_atTop_atTop.mpr fun b ↦ ⟨b + 1, fun n hn ↦ by omega⟩)
    simpa only [zero_mul] using hpow.mul_const (paperI 0)
  have hg2 : Filter.Tendsto (fun n : ℕ ↦ Real.sqrt 2 * Real.pi / Real.sqrt (4 * (n : ℝ) + 1))
      Filter.atTop (𝓝 0) := by
    have hsqrt : Filter.Tendsto (fun n : ℕ ↦ Real.sqrt (4 * (n : ℝ) + 1))
        Filter.atTop Filter.atTop := by
      refine Filter.tendsto_atTop_atTop.mpr fun b ↦ ?_
      obtain ⟨N, hN⟩ := exists_nat_gt (b ^ 2)
      exact ⟨N, fun n hn ↦ Real.le_sqrt_of_sq_le (by
        have hn' : (N : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
        linarith)⟩
    have hinv : Filter.Tendsto (fun n : ℕ ↦ (Real.sqrt (4 * (n : ℝ) + 1))⁻¹)
        Filter.atTop (𝓝 0) := tendsto_inv_atTop_zero.comp hsqrt
    simpa only [div_eq_mul_inv, mul_zero] using hinv.const_mul (Real.sqrt 2 * Real.pi)
  have hg : Filter.Tendsto g Filter.atTop (𝓝 0) := by simpa only [add_zero] using hg1.add hg2
  have hle : ∀ᶠ n : ℕ in Filter.atTop, paperI n ≤ g n := by
    refine Filter.eventually_atTop.mpr ⟨1, fun n hn ↦ ?_⟩
    have hbound := paperI_le_eta_bound (⟨by norm_num, by norm_num⟩ : (1 / 2 : ℝ) ∈ Set.Ioo 0 1) hn
    have hgam := gamma_add_half_div_gamma_add_one_le (2 * n)
    rw [show ((2 * n : ℕ) : ℝ) = 2 * (n : ℝ) by push_cast; ring,
      show 2 * (2 * (n : ℝ)) + 1 = 4 * (n : ℝ) + 1 by ring] at hgam
    have hgam' :
        Real.sqrt Real.pi * Real.Gamma (2 * (n : ℝ) + 1 / 2) / Real.Gamma (2 * (n : ℝ) + 1) ≤
          Real.pi / Real.sqrt (4 * (n : ℝ) + 1) := by
      calc
        Real.sqrt Real.pi * Real.Gamma (2 * (n : ℝ) + 1 / 2) / Real.Gamma (2 * (n : ℝ) + 1)
          = Real.sqrt Real.pi *
              (Real.Gamma (2 * (n : ℝ) + 1 / 2) / Real.Gamma (2 * (n : ℝ) + 1)) := by ring
        _ ≤ Real.sqrt Real.pi * (Real.sqrt Real.pi / Real.sqrt (4 * (n : ℝ) + 1)) :=
            mul_le_mul_of_nonneg_left hgam (Real.sqrt_nonneg _)
        _ = Real.pi / Real.sqrt (4 * (n : ℝ) + 1) := by
            rw [mul_div_assoc', ← sq, Real.sq_sqrt Real.pi_pos.le]
    have hinv_half : 1 / Real.sqrt (1 / 2 : ℝ) = Real.sqrt 2 := by
      rw [Real.sqrt_div zero_le_one, Real.sqrt_one, one_div_one_div]
    calc
      paperI n
        ≤ (1 / 2 : ℝ) ^ (2 * n - 1) * paperI 0 +
            (1 / Real.sqrt (1 / 2 : ℝ)) *
              (Real.sqrt Real.pi * Real.Gamma (2 * (n : ℝ) + 1 / 2) /
                Real.Gamma (2 * (n : ℝ) + 1)) := hbound
      _ ≤ (1 / 2 : ℝ) ^ (2 * n - 1) * paperI 0 +
            (1 / Real.sqrt (1 / 2 : ℝ)) * (Real.pi / Real.sqrt (4 * (n : ℝ) + 1)) := by gcongr
      _ = g n := by rw [hinv_half]; dsimp [g]; ring
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hg
    (Eventually.of_forall fun n ↦ (paperI_pos n).le) hle

/-! ### 4. Polynomial lower bound $I_n \ge c / \sqrt{n}$ -/

private lemma exp_neg_one_le_one_sub_inv_two_mul_pow {n : ℕ} (hn : 1 ≤ n) :
    Real.exp (-1) ≤ (1 - 1 / (2 * (n : ℝ))) ^ (2 * n - 1) := by
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn0 : (n : ℝ) ≠ 0 := by linarith
  have h2n1 : (0 : ℝ) < 2 * (n : ℝ) - 1 := by linarith
  have ha_pos : 0 < 1 - 1 / (2 * (n : ℝ)) := by
    rw [sub_pos, one_div, inv_lt_one_iff₀]; right; linarith
  have hinv_eq : (1 - 1 / (2 * (n : ℝ)))⁻¹ = 1 / (2 * (n : ℝ) - 1) + 1 := by
    field_simp [hn0, h2n1.ne']; ring
  have hexp_step : (1 - 1 / (2 * (n : ℝ)))⁻¹ ≤ Real.exp (1 / (2 * (n : ℝ) - 1)) := by
    rw [hinv_eq]; exact Real.add_one_le_exp _
  have hpow : ((1 - 1 / (2 * (n : ℝ)))⁻¹) ^ (2 * n - 1) ≤ Real.exp 1 := by
    calc
      ((1 - 1 / (2 * (n : ℝ)))⁻¹) ^ (2 * n - 1)
        ≤ (Real.exp (1 / (2 * (n : ℝ) - 1))) ^ (2 * n - 1) :=
          pow_le_pow_left₀ (inv_pos.mpr ha_pos).le hexp_step _
      _ = Real.exp (((2 * n - 1 : ℕ) : ℝ) * (1 / (2 * (n : ℝ) - 1))) := by
          rw [← Real.exp_nat_mul]
      _ = Real.exp 1 := by
          rw [Nat.cast_sub (by omega), show ((2 * n : ℕ) : ℝ) = 2 * (n : ℝ) by push_cast; ring,
            Nat.cast_one, mul_one_div_cancel h2n1.ne']
  rw [inv_pow] at hpow
  rw [Real.exp_neg]
  exact inv_le_of_inv_le₀ (pow_pos ha_pos _) hpow

/-- Uniform polynomial lower bound: there exists $c > 0$ such that
$c / \sqrt{n} \le I_n$ for all $n \ge 1$. -/
theorem exists_pos_sqrt_le_paperI :
    ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ, 1 ≤ n → c / Real.sqrt (n : ℝ) ≤ paperI n := by
  refine ⟨Real.exp (-1) * Real.sqrt 2 / 2, by positivity, fun n hn ↦ ?_⟩
  let a : ℝ := 1 - 1 / (2 * (n : ℝ))
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have ha_half : 1 / 2 ≤ a := by
    have hinv : 1 / (2 * (n : ℝ)) ≤ 1 / 2 := by
      rw [one_div_le_one_div (by positivity) (by positivity)]; linarith
    dsimp [a]; linarith
  have ha_lt1 : a < 1 := by
    have hpos : 0 < 1 / (2 * (n : ℝ)) := by positivity
    dsimp [a]; linarith
  have ha_icc : a ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith, ha_lt1.le⟩
  have hint_0a := (intervalIntegrable_paperI n).mono_set (uIcc_zero_subset ha_icc.1 ha_icc.2)
  have hint_a1 := (intervalIntegrable_paperI n).mono_set (uIcc_one_subset ha_icc.1 ha_icc.2)
  have htail_le : (∫ u in a..1, u ^ (2 * n - 1) / Real.arcosh u⁻¹) ≤ paperI n := by
    rw [paperI_def, ← intervalIntegral.integral_add_adjacent_intervals hint_0a hint_a1]
    have hnn : 0 ≤ ∫ u in (0 : ℝ)..a, u ^ (2 * n - 1) / Real.arcosh u⁻¹ := by
      refine intervalIntegral.integral_nonneg ha_icc.1 fun u hu ↦ ?_
      rcases eq_or_lt_of_le hu.1 with rfl | hu0
      · simp [Real.arcosh_eval_zero]
      · exact div_nonneg (pow_nonneg hu.1 _)
          (Real.arcosh_nonneg ((one_le_inv₀ hu0).mpr (hu.2.trans ha_lt1.le)))
    linarith
  have hint_rpow := intervalIntegrable_one_sub_inv_sqrt ha_icc ⟨zero_le_one, le_rfl⟩
  have hcomp_le :
      (Real.exp (-1) / 2) * (∫ u in a..1, (1 - u) ^ (-(1 / 2 : ℝ))) ≤
        ∫ u in a..1, u ^ (2 * n - 1) / Real.arcosh u⁻¹ := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_on_of_le_Ioo ha_icc.2
      (hint_rpow.const_mul _) hint_a1 fun u hu ↦ ?_
    have hu_ico : u ∈ Set.Ico (1 / 2 : ℝ) 1 := ⟨ha_half.trans hu.1.le, hu.2⟩
    have hu_ioo : u ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith [hu_ico.1], hu.2⟩
    have hinv_ge : (1 / 2 : ℝ) * (1 - u) ^ (-(1 / 2 : ℝ)) ≤ (Real.arcosh u⁻¹)⁻¹ := by
      have hinv := inv_anti₀ (Real.arcosh_pos (Real.one_lt_inv_of_mem_Ioo hu_ioo))
        (arcosh_inv_le_two_mul_sqrt_one_sub hu_ico)
      refine le_trans ?_ hinv
      rw [mul_inv, Real.sqrt_eq_rpow, ← Real.rpow_neg (sub_pos.mpr hu.2).le (1 / 2 : ℝ), one_div]
    have hpow_ge : Real.exp (-1) ≤ u ^ (2 * n - 1) :=
      (exp_neg_one_le_one_sub_inv_two_mul_pow hn).trans (pow_le_pow_left₀ ha_icc.1 hu.1.le _)
    have hrpow_nn : 0 ≤ (1 / 2 : ℝ) * (1 - u) ^ (-(1 / 2 : ℝ)) :=
      mul_nonneg (by norm_num) (Real.rpow_nonneg (sub_pos.mpr hu.2).le _)
    calc
      (Real.exp (-1) / 2) * (1 - u) ^ (-(1 / 2 : ℝ))
        = Real.exp (-1) * ((1 / 2 : ℝ) * (1 - u) ^ (-(1 / 2 : ℝ))) := by ring
      _ ≤ u ^ (2 * n - 1) * (Real.arcosh u⁻¹)⁻¹ :=
          mul_le_mul hpow_ge hinv_ge hrpow_nn (pow_nonneg hu_ioo.1.le _)
      _ = u ^ (2 * n - 1) / Real.arcosh u⁻¹ := (div_eq_mul_inv _ _).symm
  have hint_eval :
      (∫ u in a..1, (1 - u) ^ (-(1 / 2 : ℝ))) = Real.sqrt 2 / Real.sqrt (n : ℝ) := by
    rw [intervalIntegral.integral_comp_sub_left (fun t : ℝ ↦ t ^ (-(1 / 2 : ℝ))) 1,
      sub_self, show 1 - a = 1 / (2 * (n : ℝ)) by dsimp [a]; ring,
      integral_rpow (Or.inl (by norm_num : (-1 : ℝ) < -(1 / 2 : ℝ)))]
    have hhalf : -(1 / 2 : ℝ) + 1 = 1 / 2 := by norm_num
    rw [hhalf, Real.zero_rpow (by norm_num), sub_zero, ← Real.sqrt_eq_rpow,
      Real.sqrt_div zero_le_one, Real.sqrt_one, Real.sqrt_mul zero_le_two]
    have h2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr zero_lt_two).ne'
    have hn_sqrt : Real.sqrt (n : ℝ) ≠ 0 := (Real.sqrt_pos.mpr (by linarith)).ne'
    field_simp [h2, hn_sqrt]
    rw [Real.sq_sqrt zero_le_two]
  calc
    (Real.exp (-1) * Real.sqrt 2 / 2) / Real.sqrt (n : ℝ)
      = (Real.exp (-1) / 2) * (Real.sqrt 2 / Real.sqrt (n : ℝ)) := by ring
    _ = (Real.exp (-1) / 2) * ∫ u in a..1, (1 - u) ^ (-(1 / 2 : ℝ)) := by rw [hint_eval]
    _ ≤ ∫ u in a..1, u ^ (2 * n - 1) / Real.arcosh u⁻¹ := hcomp_le
    _ ≤ paperI n := htail_le

end Papers.arxiv_2308_12521
