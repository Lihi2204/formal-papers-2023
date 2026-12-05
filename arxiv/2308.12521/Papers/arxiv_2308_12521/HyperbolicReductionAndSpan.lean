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

public import PaperLib.NumberTheory.Transcendental.NesterenkoCriterion
public import Papers.arxiv_2308_12521.HyperbolicNullSequence
public import Papers.arxiv_2308_12521.HyperbolicSymmetry
public import Papers.arxiv_2308_12521.OddZetaLimit
public import Papers.arxiv_2308_12521.ZetaThreeIntegrals

import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Hyperbolic Reductions, Rational Linear Forms, and Span Criteria for Odd Zeta Values

This module completes the formalization of `arXiv:2308.12521` by proving:

- **Corollary 2.1**: the full chain of integral representations for $\zeta(3)$
  (`zeta_three_eq_deriv_sech_sq`, `zeta_three_eq_asech`, `zeta_three_eq_log`,
  `zeta_three_eq_double_integral`, `zeta_three_eq_sin_integral`, `corollary_2_1`);
- **Section 5 hyperbolic reductions (Eqs. (25)--(29))**: substitution $u \mapsto 2u$ on
  $(0, \infty)$ (`odd_zeta_eq_integral_Ioi_hyperbolic`), hyperbolic symmetry reduction with
  cancellation of the $j = 1$ singularity via $\sum_{l=1}^m w^{\mathrm{std}}_l = 0$
  (`integrableOn_Ioi_sinh_div_cosh_pow_mul`, `integral_paperI_eq_Ioi_sinh_cosh`, `eq_27_deriv_sech`,
  `eq_27_paperI`), and the triangular rational expansion Eq. (29) (`eq_29`, `eq_29_odd`);
- **Theorem 5.1**: rational linear forms $\sum_{k=1}^n \theta_k \zeta(2k+1)/\pi^{2k} = I_n$
  (`exists_rat_linearForm_of_triangular`, `theorem_5_1_sharp`, `theorem_5_1`);
- **Span equivalence, Theorem 5.2(2), and Nesterenko transfer**: equality of $\mathbb{Q}$-spans
  for finite prefixes and the full sequences (`span_zeta_div_pi_pow_prefix_eq_span_paperI`,
  `span_zeta_div_pi_pow_eq_span_paperI`), the non-vacuous triangular-collapse lemma
  (`finrank_span_le_sub_one_of_top_eq_zero`), Theorem 5.2(2) (`theorem_5_2_part2`, along with
  `not_exists_tauCoeff_top_odd_eq_zero`), and the valid conditional prefix lower bound via
  Nesterenko's criterion (`finrank_zeta_span_prefix_ge_of_nesterenko`,
  `not_finite_zeta_span_of_nesterenko`).

## Source correspondence

Formalizes
`Generalized_Bernoulli_numbers_and__Riemann_zeta_function.tex`
(`arXiv:2308.12521`):

- Section 2, Corollary 2.1 (L117--126): `corollary_2_1` and component identities;
- Section 5, Eqs. (25)--(29) (L342--365): `odd_zeta_eq_integral_Ioi_hyperbolic`,
  `eq_27_deriv_sech`, `eq_27_paperI`, `eq_29`, `eq_29_odd`;
- Section 5, Theorem 5.1 (L368--402): `theorem_5_1_sharp`, `theorem_5_1`;
- Section 5, Theorem 5.2(2) (L412--415): `theorem_5_2_part2`, plus span equality and conditional
  Nesterenko transfer.

## Formalization Notes

See `README.md#formalization-notes`:
- Eq. (25) (L343) places the sum outside non-integrable individual integrals on $(0, \infty)$; here
  the finite sum is grouped inside the Bochner integral (`odd_zeta_eq_integral_Ioi_hyperbolic`).
- Theorem 5.2(1) (L408--411) claims $\dim_{\mathbb{Q}}\mathrm{span}_{\mathbb{Q}}
  \{\zeta(2n+1)/\pi^{2n}\} = \infty$ from Theorem 5.1 and Nesterenko's criterion; that deduction is
  disproved in `ErrataCounterexamples.theorem_5_2_one_counterexample` (and `paperI` decays only
  polynomially by `HyperbolicNullSequence.exists_pos_sqrt_le_paperI`), so Theorem 5.2(1) is omitted.
- Theorem 5.2(2) rests on the conditional vanishing $\tau_{n+1}^{(2n+1)} = 0$, which never holds
  (`not_exists_tauCoeff_top_odd_eq_zero`); `theorem_5_2_part2` is proved via the non-vacuous
  linear-algebraic lemma `finrank_span_le_sub_one_of_top_eq_zero`.
-/

public section

noncomputable section

namespace Papers.arxiv_2308_12521

open Filter Finset MeasureTheory Set
open scoped Topology

/-! ### 1. Corollary 2.1: integral identities for $\zeta(3)$ -/

section CorollaryTwoOne

/-- Stieltjes-derivative $\mathrm{sech}^2$ integral representation of $\mathrm{Re}\,\zeta(3)$
(Corollary 2.1, part 1). -/
theorem zeta_three_eq_deriv_sech_sq :
    (riemannZeta 3).re =
      -(Real.pi ^ 2 / 14) *
        ∫ u in Set.Ioi (0 : ℝ), u⁻¹ * deriv (fun t : ℝ ↦ (Real.cosh t)⁻¹ ^ 2) u := by
  rw [lemma_2_1, two_pi_sq_div_seven_integral_base_eq_deriv_sech_sq]

/-- Inverse hyperbolic secant integral representation of $\mathrm{Re}\,\zeta(3)$
(Corollary 2.1, part 2). -/
theorem zeta_three_eq_asech :
    (riemannZeta 3).re = (Real.pi ^ 2 / 7) * ∫ u in (0 : ℝ)..1, u / asech u := by
  rw [lemma_2_1, two_pi_sq_div_seven_integral_base_eq_asech]

/-- Normalized first hyperbolic relation $\mathrm{Re}\,\zeta(3) / \pi^2 = \frac{1}{7} I_1$. -/
theorem zeta_three_div_pi_sq_eq_paperI_one :
    (riemannZeta 3).re / Real.pi ^ 2 = (1 / 7 : ℝ) * paperI 1 := by
  rw [zeta_three_eq_asech, paperI_def]
  simp only [Nat.mul_one, Nat.add_one_sub_one, pow_one, asech_def]
  field_simp [Real.pi_ne_zero]

/-- Logarithmic integral representation of $\mathrm{Re}\,\zeta(3)$ on $(0, \infty)$
(Corollary 2.1, part 3). -/
theorem zeta_three_eq_log :
    (riemannZeta 3).re =
      (2 * Real.pi ^ 2 / 7) *
        ∫ x in Set.Ioi (0 : ℝ), (x - 1) / ((1 + x) ^ 3 * Real.log x) := by
  rw [lemma_2_1, two_pi_sq_div_seven_integral_base_eq_log]

/-- Double-integral representation of $\mathrm{Re}\,\zeta(3)$ over $[0, 1] \times (0, \infty)$
(Corollary 2.1, part 4). -/
theorem zeta_three_eq_double_integral :
    (riemannZeta 3).re =
      (2 * Real.pi ^ 2 / 7) *
        ∫ t in (0 : ℝ)..1, ∫ x in Set.Ioi (0 : ℝ), x ^ t / (1 + x) ^ 3 := by
  rw [lemma_2_1, two_pi_sq_div_seven_integral_base_eq_double_integral]

/-- Trigonometric sine integral representation of $\mathrm{Re}\,\zeta(3)$ on $[0, \pi]$
(Corollary 2.1, part 5). -/
theorem zeta_three_eq_sin_integral :
    (riemannZeta 3).re =
      (1 / 7 : ℝ) * ∫ x in (0 : ℝ)..Real.pi, x * (Real.pi - x) / Real.sin x := by
  rw [lemma_2_1, two_pi_sq_div_seven_integral_base_eq_sin_integral]

/-- **Corollary 2.1**: complete chain of integral representations for $\mathrm{Re}\,\zeta(3)$
combining `sech²`, `asech`, logarithmic, double-integral, and trigonometric sine forms. -/
theorem corollary_2_1 :
    (riemannZeta 3).re =
        -(Real.pi ^ 2 / 14) *
          ∫ u in Set.Ioi (0 : ℝ), u⁻¹ * deriv (fun t : ℝ ↦ (Real.cosh t)⁻¹ ^ 2) u ∧
      (riemannZeta 3).re = (Real.pi ^ 2 / 7) * ∫ u in (0 : ℝ)..1, u / asech u ∧
      (riemannZeta 3).re =
        (2 * Real.pi ^ 2 / 7) *
          ∫ x in Set.Ioi (0 : ℝ), (x - 1) / ((1 + x) ^ 3 * Real.log x) ∧
      (riemannZeta 3).re =
        (2 * Real.pi ^ 2 / 7) *
          ∫ t in (0 : ℝ)..1, ∫ x in Set.Ioi (0 : ℝ), x ^ t / (1 + x) ^ 3 ∧
      (riemannZeta 3).re =
        (1 / 7 : ℝ) * ∫ x in (0 : ℝ)..Real.pi, x * (Real.pi - x) / Real.sin x :=
  ⟨zeta_three_eq_deriv_sech_sq, zeta_three_eq_asech, zeta_three_eq_log,
    zeta_three_eq_double_integral, zeta_three_eq_sin_integral⟩

end CorollaryTwoOne

/-! ### 2. Hyperbolic transformation and Equations (25)–(29) -/

section HyperbolicReductions

private lemma hasDerivAt_sech_local (u : ℝ) :
    HasDerivAt (fun t : ℝ ↦ (Real.cosh t)⁻¹) (-Real.sinh u / Real.cosh u ^ 2) u := by
  simpa [neg_div, Pi.inv_def] using (Real.hasDerivAt_cosh u).inv (Real.cosh_pos u).ne'

private lemma image_sech_Ioi_local :
    (fun v : ℝ ↦ (Real.cosh v)⁻¹) '' Set.Ioi (0 : ℝ) = Set.Ioo (0 : ℝ) 1 := by
  ext w
  simp only [mem_image, Set.mem_Ioi, Set.mem_Ioo]
  constructor
  · rintro ⟨v, hv, rfl⟩
    have h1 : 1 < Real.cosh v := by
      simpa [Real.cosh_zero] using Real.strictMonoOn_cosh_Ici self_mem_Ici hv.le hv
    exact ⟨inv_pos.mpr (Real.cosh_pos v), inv_lt_one_of_one_lt₀ h1⟩
  · intro hw
    have h1 : 1 < w⁻¹ := Real.one_lt_inv_of_mem_Ioo hw
    refine ⟨Real.arcosh w⁻¹, Real.arcosh_pos h1, ?_⟩
    rw [Real.cosh_arcosh h1.le, inv_inv]

private lemma injOn_sech_Ioi_local :
    InjOn (fun v : ℝ ↦ (Real.cosh v)⁻¹) (Set.Ioi (0 : ℝ)) := by
  intro v₁ hv₁ v₂ hv₂ h
  exact Real.cosh_injOn (mem_Ici.mpr (mem_Ioi.mp hv₁).le)
    (mem_Ici.mpr (mem_Ioi.mp hv₂).le) (inv_injective h)

/-- Derivative identity $\frac{d}{du} (\mathrm{sech}\, u)^{2k} =
-2 k \frac{\sinh u}{(\cosh u)^{2k + 1}}$ on $\mathbb{R}$. -/
theorem deriv_sech_even_pow (k : ℕ) (u : ℝ) :
    deriv (fun t : ℝ ↦ (Real.cosh t)⁻¹ ^ (2 * k)) u =
      -(2 * (k : ℝ)) * Real.sinh u / Real.cosh u ^ (2 * k + 1) := by
  cases k with
  | zero => simp
  | succ k =>
    have hd : HasDerivAt (fun t : ℝ ↦ (Real.cosh t)⁻¹ ^ (2 * (k + 1)))
        ((2 * (k + 1) : ℕ) * (Real.cosh u)⁻¹ ^ (2 * (k + 1) - 1) *
          (-Real.sinh u / Real.cosh u ^ 2)) u :=
      (hasDerivAt_sech_local u).pow (2 * (k + 1))
    rw [hd.deriv]
    have hcosh : Real.cosh u ≠ 0 := (Real.cosh_pos u).ne'
    have hsub : 2 * (k + 1) - 1 + 2 = 2 * (k + 1) + 1 := by omega
    rw [inv_pow, ← hsub, pow_add]
    field_simp [hcosh]
    push_cast; ring

/-- Integrability of $\frac{\sinh v}{v \cosh^{2k+1} v}$ on $(0, \infty)$ for all $k \ge 1$. -/
theorem integrableOn_Ioi_sinh_div_cosh_pow_mul {k : ℕ} (hk : 1 ≤ k) :
    IntegrableOn (fun v : ℝ ↦ Real.sinh v / (Real.cosh v ^ (2 * k + 1) * v)) (Set.Ioi 0) := by
  refine integrableOn_Ioi_sinh_div_cosh_cube_mul.mono' ?_ ?_
  · refine (ContinuousOn.div (by fun_prop) (by fun_prop) fun v hv ↦ ?_).aestronglyMeasurable
      measurableSet_Ioi
    have hv0 : 0 < v := Set.mem_Ioi.mp hv
    have hcosh : 0 < Real.cosh v := Real.cosh_pos v
    positivity
  · refine (ae_restrict_iff' measurableSet_Ioi).mpr (Filter.Eventually.of_forall fun v hv ↦ ?_)
    have hv0 : 0 < v := hv
    have hsinh_nn : 0 ≤ Real.sinh v := Real.sinh_nonneg_iff.mpr hv0.le
    have hcosh1 : 1 ≤ Real.cosh v := Real.one_le_cosh v
    have hcosh3 : Real.cosh v ^ 3 ≤ Real.cosh v ^ (2 * k + 1) :=
      pow_le_pow_right₀ hcosh1 (by omega)
    have hnn1 : 0 ≤ Real.sinh v / (Real.cosh v ^ (2 * k + 1) * v) := by positivity
    rw [Real.norm_eq_abs, abs_of_nonneg hnn1]
    exact div_le_div_of_nonneg_left hsinh_nn (by positivity)
      (mul_le_mul_of_nonneg_right hcosh3 hv0.le)

/-- General hyperbolic change of variables $u = \mathrm{sech}(v)$ equating `paperI k` with
$\int_0^\infty \frac{\sinh v}{v \cosh^{2k+1} v}\,dv$ for all $k \ge 1$. -/
theorem integral_paperI_eq_Ioi_sinh_cosh (k : ℕ) (hk : 1 ≤ k) :
    paperI k = ∫ v in Set.Ioi (0 : ℝ), Real.sinh v / (Real.cosh v ^ (2 * k + 1) * v) := by
  have hderiv : ∀ v ∈ Set.Ioi (0 : ℝ),
      HasDerivWithinAt (fun t : ℝ ↦ (Real.cosh t)⁻¹) (-Real.sinh v / Real.cosh v ^ 2)
        (Set.Ioi 0) v :=
    fun v _ ↦ (hasDerivAt_sech_local v).hasDerivWithinAt
  have hchg := MeasureTheory.integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi
    hderiv injOn_sech_Ioi_local (fun u : ℝ ↦ u ^ (2 * k - 1) / Real.arcosh u⁻¹)
  rw [image_sech_Ioi_local] at hchg
  rw [paperI_def, intervalIntegral.integral_of_le zero_le_one,
    MeasureTheory.integral_Ioc_eq_integral_Ioo, hchg]
  refine setIntegral_congr_fun measurableSet_Ioi fun v hv ↦ ?_
  have hv0 : 0 < v := mem_Ioi.mp hv
  have hsinh_pos : 0 < Real.sinh v := Real.sinh_pos_iff.mpr hv0
  have hcosh_pos : 0 < Real.cosh v := Real.cosh_pos v
  have hneg : -Real.sinh v / Real.cosh v ^ 2 ≤ 0 := by
    have : 0 ≤ Real.sinh v / Real.cosh v ^ 2 := by positivity
    linarith [show -Real.sinh v / Real.cosh v ^ 2 = -(Real.sinh v / Real.cosh v ^ 2) by ring]
  have hadd : 2 + (2 * k - 1) = 2 * k + 1 := by omega
  rw [smul_eq_mul, abs_of_nonpos hneg, inv_inv, Real.arcosh_cosh hv0.le, inv_pow,
    show -(-Real.sinh v / Real.cosh v ^ 2) * (((Real.cosh v ^ (2 * k - 1))⁻¹) / v) =
      Real.sinh v / (Real.cosh v ^ (2 + (2 * k - 1)) * v) by
      rw [pow_add]; field_simp [hcosh_pos.ne', hv0.ne'], hadd]

private lemma exp_two_mul_term_rewrite {m : ℕ} (l p : ℕ) {v : ℝ} (hv : 0 < v) :
    2 * ((wStd m l : ℝ) * (1 - Real.exp (2 * v)) * Real.exp (2 * v * (p : ℝ)) /
        ((2 * v) * (Real.exp (2 * v) + 1) ^ l)) =
      -((wStd m l : ℝ) * Real.exp ((2 * (p : ℝ) + 1 - (l : ℝ)) * v) *
          (Real.exp v - Real.exp (-v)) / (v * (Real.exp v + Real.exp (-v)) ^ l)) := by
  have hexp_pos : 0 < Real.exp v := Real.exp_pos v
  have hexp_sum : Real.exp v + Real.exp (-v) ≠ 0 := by positivity
  have h2 : Real.exp (2 * v) = Real.exp v ^ 2 := by rw [two_mul, Real.exp_add, sq]
  have h1m : 1 - Real.exp (2 * v) = -Real.exp v * (Real.exp v - Real.exp (-v)) := by
    rw [h2, Real.exp_neg]; field_simp [hexp_pos.ne']; ring
  have hden : Real.exp (2 * v) + 1 = Real.exp v * (Real.exp v + Real.exp (-v)) := by
    rw [h2, Real.exp_neg, mul_add, ← sq, mul_inv_cancel₀ hexp_pos.ne']
  have hep : Real.exp (2 * v * (p : ℝ)) = Real.exp v ^ (2 * p) := by
    rw [show 2 * v * (p : ℝ) = ((2 * p : ℕ) : ℝ) * v by push_cast; ring, Real.exp_nat_mul]
  have hpow_diff :
      Real.exp ((2 * (p : ℝ) + 1 - (l : ℝ)) * v) * Real.exp v ^ l = Real.exp v ^ (2 * p + 1) := by
    rw [← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_nat_mul]
    congr 1
    push_cast
    ring
  rw [h1m, hden, hep, mul_pow]
  have hexpl : Real.exp v ^ l ≠ 0 := pow_ne_zero l hexp_pos.ne'
  have hdenl : (Real.exp v + Real.exp (-v)) ^ l ≠ 0 := pow_ne_zero l hexp_sum
  have hexp_mul : Real.exp v * Real.exp v ^ (2 * p) =
      Real.exp v ^ l * Real.exp (v * (2 * (p : ℝ) + 1 - (l : ℝ))) := by
    rw [← pow_succ', ← hpow_diff, mul_comm v, mul_comm (Real.exp _)]
  field_simp [hv.ne', hexp_pos.ne', hexpl, hdenl]
  calc -(↑(wStd m l) * Real.exp v * (Real.exp v - Real.exp (-v)) * Real.exp v ^ (2 * p))
      = -(↑(wStd m l) * (Real.exp v - Real.exp (-v)) * (Real.exp v * Real.exp v ^ (2 * p))) := by
        ring
    _ = -(↑(wStd m l) * (Real.exp v - Real.exp (-v)) *
          (Real.exp v ^ l * Real.exp (v * (2 * (p : ℝ) + 1 - (l : ℝ))))) := by rw [hexp_mul]
    _ = -(↑(wStd m l) * (Real.exp v - Real.exp (-v)) * Real.exp v ^ l *
          Real.exp (v * (2 * (p : ℝ) + 1 - (l : ℝ)))) := by ring

/-- **Repaired Eq. (25)** (Section 5 display, L343): half-line hyperbolic partial-fraction integral
representation for $\mathrm{Re}\,\zeta(m)/\pi^{m-1}$ at every odd integer $m \ge 3$, with the
double sum grouped inside the Bochner integral. -/
theorem odd_zeta_eq_integral_Ioi_hyperbolic {m : ℕ} (hm : 3 ≤ m) (hodd : m % 2 = 1) :
    2 * ((m - 1).factorial : ℝ) * (1 - 1 / (2 : ℝ) ^ m) *
        ((riemannZeta (m : ℂ)).re / Real.pi ^ (m - 1)) =
      -∫ v in Set.Ioi (0 : ℝ),
        ∑ l ∈ Finset.Icc 1 m, ∑ p ∈ Finset.range l,
          (wStd m l : ℝ) * Real.exp ((2 * (p : ℝ) + 1 - (l : ℝ)) * v) *
            (Real.exp v - Real.exp (-v)) / (v * (Real.exp v + Real.exp (-v)) ^ l) := by
  let F : ℝ → ℝ := fun u ↦
    ∑ l ∈ Finset.Icc 1 m, ∑ p ∈ Finset.range l,
      (wStd m l : ℝ) * (1 - Real.exp u) * Real.exp (u * (p : ℝ)) /
        (u * (Real.exp u + 1) ^ l)
  have hzeta := odd_zeta_eq_integral_Ioi hm hodd
  have h2m1 : (2 : ℝ) ^ m - 1 ≠ 0 :=
    (sub_pos.mpr (by exact_mod_cast (Nat.one_lt_two_pow (by omega) : 1 < 2 ^ m))).ne'
  have hfac : ((m - 1).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hpi : Real.pi ^ (m - 1) ≠ 0 := pow_ne_zero _ Real.pi_ne_zero
  have h2m : (2 : ℝ) ^ m ≠ 0 := by positivity
  have hpow2 : (2 : ℝ) ^ m = (2 : ℝ) ^ (m - 1) * 2 := by
    conv_lhs => rw [← Nat.sub_add_cancel (by omega : 1 ≤ m), pow_succ]
  have h2m1' : (2 : ℝ) ^ (m - 1) * 2 - 1 ≠ 0 := by rwa [← hpow2]
  have h2m1'' : 2 * (2 : ℝ) ^ (m - 1) - 1 ≠ 0 := by rwa [mul_comm]
  have hlhs :
      2 * ((m - 1).factorial : ℝ) * (1 - 1 / (2 : ℝ) ^ m) *
          ((riemannZeta (m : ℂ)).re / Real.pi ^ (m - 1)) =
        ∫ u in Set.Ioi (0 : ℝ), F u := by
    rw [hzeta, mul_pow, hpow2]
    change 2 * ((m - 1).factorial : ℝ) * (1 - 1 / ((2 : ℝ) ^ (m - 1) * 2)) *
        ((2 ^ (m - 1) * Real.pi ^ (m - 1) /
          (((2 : ℝ) ^ (m - 1) * 2 - 1) * ((m - 1).factorial : ℝ)) *
          ∫ u in Set.Ioi (0 : ℝ), F u) / Real.pi ^ (m - 1)) =
      ∫ u in Set.Ioi (0 : ℝ), F u
    field_simp [h2m1'', hfac, hpi]
  have hscale : (2 : ℝ) * ∫ v in Set.Ioi (0 : ℝ), F (2 * v) = ∫ u in Set.Ioi (0 : ℝ), F u := by
    simpa [mul_zero, smul_eq_mul] using MeasureTheory.integral_comp_mul_left_Ioi' F 0 zero_lt_two
  rw [hlhs, ← hscale, ← MeasureTheory.integral_const_mul, ← MeasureTheory.integral_neg]
  refine setIntegral_congr_fun measurableSet_Ioi fun v hv ↦ ?_
  have hv0 : 0 < v := mem_Ioi.mp hv
  dsimp only [F]
  rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [← neg_eq_iff_eq_neg.mpr (exp_two_mul_term_rewrite l p hv0)]
  ring

private lemma hyperbolic_inner_symm (l : ℕ) (v : ℝ) :
    (∑ p ∈ Finset.range l,
        Real.exp ((2 * (p : ℝ) + 1 - (l : ℝ)) * v) / (Real.exp v + Real.exp (-v)) ^ l) =
      ∑ j ∈ Finset.Icc 1 ((l + 1) / 2),
        (qCoeff l j : ℝ) / (Real.exp v + Real.exp (-v)) ^ (2 * j - 1) := by
  have hexp0 : Real.exp v ≠ 0 := Real.exp_ne_zero v
  have hsum_pos : Real.exp v + Real.exp (-v) ≠ 0 := by positivity
  have hfield := sum_zpow_eq_sum_qCoeff_mul_add_pow_field l hexp0
  have hrew_l :
      (∑ p ∈ Finset.range l, Real.exp ((2 * (p : ℝ) + 1 - (l : ℝ)) * v)) =
        ∑ p ∈ Finset.range l, (Real.exp v) ^ (2 * (p : ℤ) + 1 - (l : ℤ)) := by
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    conv_lhs =>
      rw [show (2 * (p : ℝ) + 1 - (l : ℝ)) * v =
          v * ((2 * (p : ℤ) + 1 - (l : ℤ) : ℤ) : ℝ) by push_cast; ring,
        ← Real.log_exp v, ← Real.rpow_def_of_pos (Real.exp_pos v), Real.rpow_intCast]
  have hrew_r :
      (∑ j ∈ Finset.Icc 1 ((l + 1) / 2),
          (qCoeff l j : ℝ) * (Real.exp v + (Real.exp v)⁻¹) ^ (l + 1 - 2 * j)) =
        ∑ j ∈ Finset.Icc 1 ((l + 1) / 2),
          (qCoeff l j : ℝ) * (Real.exp v + Real.exp (-v)) ^ (l + 1 - 2 * j) := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Real.exp_neg]
  rw [← Finset.sum_div, hrew_l, hfield, hrew_r, Finset.sum_div]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
  have hj2 : j ≤ (l + 1) / 2 := (Finset.mem_Icc.mp hj).2
  have hpow : (Real.exp v + Real.exp (-v)) ^ l =
      (Real.exp v + Real.exp (-v)) ^ (2 * j - 1) *
        (Real.exp v + Real.exp (-v)) ^ (l + 1 - 2 * j) := by
    rw [← pow_add, show 2 * j - 1 + (l + 1 - 2 * j) = l by omega]
  rw [hpow, mul_div_mul_right _ _ (pow_ne_zero _ hsum_pos)]

private lemma sum_Icc_hyperbolic_swap {m : ℕ} (g : ℕ → ℕ → ℝ) :
    ∑ l ∈ Finset.Icc 1 m, ∑ j ∈ Finset.Icc 1 ((l + 1) / 2), g l j =
      ∑ j ∈ Finset.Icc 1 ((m + 1) / 2), ∑ l ∈ Finset.Icc (2 * j - 1) m, g l j := by
  rw [Finset.sum_sigma', Finset.sum_sigma']
  refine Finset.sum_bij (fun x _ ↦ ⟨x.2, x.1⟩) ?_ ?_ ?_ ?_
  · rintro ⟨l, j⟩ hx
    simp only [Finset.mem_sigma, Finset.mem_Icc] at hx ⊢
    omega
  · rintro ⟨l₁, j₁⟩ _ ⟨l₂, j₂⟩ _ h
    cases h; rfl
  · rintro ⟨j, l⟩ hy
    simp only [Finset.mem_sigma, Finset.mem_Icc] at hy ⊢
    refine ⟨⟨l, j⟩, ?_, rfl⟩
    dsimp only
    exact ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩
  · intro _ _; rfl

private lemma hyperbolic_integrand_eq_sum {m : ℕ} (hm : 3 ≤ m) (v : ℝ) :
    (∑ l ∈ Finset.Icc 1 m, ∑ p ∈ Finset.range l,
        (wStd m l : ℝ) * Real.exp ((2 * (p : ℝ) + 1 - (l : ℝ)) * v) *
          (Real.exp v - Real.exp (-v)) / (v * (Real.exp v + Real.exp (-v)) ^ l)) =
      ∑ j ∈ Finset.Icc 2 ((m + 1) / 2),
        ((∑ l ∈ Finset.Icc (2 * j - 1) m, (wStd m l : ℝ) * (qCoeff l j : ℝ)) /
          (4 : ℝ) ^ (j - 1)) *
          (Real.sinh v / (Real.cosh v ^ (2 * j - 1) * v)) := by
  have hstep1 :
      (∑ l ∈ Finset.Icc 1 m, ∑ p ∈ Finset.range l,
          (wStd m l : ℝ) * Real.exp ((2 * (p : ℝ) + 1 - (l : ℝ)) * v) *
            (Real.exp v - Real.exp (-v)) / (v * (Real.exp v + Real.exp (-v)) ^ l)) =
        ∑ l ∈ Finset.Icc 1 m, ∑ j ∈ Finset.Icc 1 ((l + 1) / 2),
          (wStd m l : ℝ) * (qCoeff l j : ℝ) *
            ((Real.exp v - Real.exp (-v)) / (v * (Real.exp v + Real.exp (-v)) ^ (2 * j - 1))) := by
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    have hlhs :
        (∑ p ∈ Finset.range l,
            (wStd m l : ℝ) * Real.exp ((2 * (p : ℝ) + 1 - (l : ℝ)) * v) *
              (Real.exp v - Real.exp (-v)) / (v * (Real.exp v + Real.exp (-v)) ^ l)) =
          ((wStd m l : ℝ) * ((Real.exp v - Real.exp (-v)) / v)) *
            ∑ p ∈ Finset.range l,
              Real.exp ((2 * (p : ℝ) + 1 - (l : ℝ)) * v) / (Real.exp v + Real.exp (-v)) ^ l := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun p _ ↦ by ring
    have hrhs :
        (∑ j ∈ Finset.Icc 1 ((l + 1) / 2),
            (wStd m l : ℝ) * (qCoeff l j : ℝ) *
              ((Real.exp v - Real.exp (-v)) /
                (v * (Real.exp v + Real.exp (-v)) ^ (2 * j - 1)))) =
          ((wStd m l : ℝ) * ((Real.exp v - Real.exp (-v)) / v)) *
            ∑ j ∈ Finset.Icc 1 ((l + 1) / 2),
              (qCoeff l j : ℝ) / (Real.exp v + Real.exp (-v)) ^ (2 * j - 1) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hlhs, hrhs, hyperbolic_inner_symm l v]
  rw [hstep1, sum_Icc_hyperbolic_swap]
  have hsplit_j :
      Finset.Icc 1 ((m + 1) / 2) = insert 1 (Finset.Icc 2 ((m + 1) / 2)) := by
    ext j; simp only [Finset.mem_insert, Finset.mem_Icc]; omega
  rw [hsplit_j, Finset.sum_insert (by simp)]
  have htop0 :
      (∑ l ∈ Finset.Icc (2 * 1 - 1) m,
          (wStd m l : ℝ) * (qCoeff l 1 : ℝ) *
            ((Real.exp v - Real.exp (-v)) /
              (v * (Real.exp v + Real.exp (-v)) ^ (2 * 1 - 1)))) = 0 := by
    have hw0 : (∑ l ∈ Finset.Icc 1 m, (wStd m l : ℝ)) = 0 := by
      exact_mod_cast sum_wStd_eq_zero m (by omega)
    rw [show 2 * 1 - 1 = 1 by rfl, ← Finset.sum_mul]
    simp_rw [qCoeff_one, Int.cast_one, mul_one]
    rw [hw0, zero_mul]
  rw [htop0, zero_add]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hj2 : 2 ≤ j := (Finset.mem_Icc.mp hj).1
  have hsinh : Real.exp v - Real.exp (-v) = 2 * Real.sinh v := by
    rw [Real.sinh_eq]; ring
  have hcosh : Real.exp v + Real.exp (-v) = 2 * Real.cosh v := by
    rw [Real.cosh_eq]; ring
  have h4 : (4 : ℝ) ^ (j - 1) = (2 : ℝ) ^ (2 * (j - 1)) := by
    rw [show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, ← pow_mul]
  have hexp_j : 2 * j - 1 = 2 * (j - 1) + 1 := by omega
  rw [← Finset.sum_mul, hsinh, hcosh, mul_pow, hexp_j, h4, pow_succ]
  ring

/-- **Eq. (27)** (intermediate `sech` derivative form, L355) for every odd $m \ge 3$. -/
theorem eq_27_deriv_sech {m : ℕ} (hm : 3 ≤ m) (hodd : m % 2 = 1) :
    2 * ((m - 1).factorial : ℝ) * (1 - 1 / (2 : ℝ) ^ m) *
        ((riemannZeta (m : ℂ)).re / Real.pi ^ (m - 1)) =
      ∫ v in Set.Ioi (0 : ℝ),
        ∑ j ∈ Finset.Icc 2 ((m + 1) / 2),
          (∑ l ∈ Finset.Icc (2 * j - 1) m, (wStd m l : ℝ) * (qCoeff l j : ℝ)) *
            ((2 : ℝ) ^ (-((2 * (j : ℤ) - 1 : ℤ))) / (((j - 1 : ℕ) : ℝ) * v) *
              deriv (fun t : ℝ ↦ (Real.cosh t)⁻¹ ^ (2 * (j - 1))) v) := by
  rw [odd_zeta_eq_integral_Ioi_hyperbolic hm hodd, ← MeasureTheory.integral_neg]
  refine setIntegral_congr_fun measurableSet_Ioi fun v hv ↦ ?_
  have hv0 : 0 < v := Set.mem_Ioi.mp hv
  rw [hyperbolic_integrand_eq_sum hm v, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hj2 : 2 ≤ j := (Finset.mem_Icc.mp hj).1
  have hj1_ne : ((j - 1 : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (by omega : j - 1 ≠ 0)
  have hexp_j : 2 * (j - 1) + 1 = 2 * j - 1 := by omega
  have h2pow : (2 : ℝ) ^ (-(2 * (j : ℤ) - 1 : ℤ)) =
      (2 : ℝ)⁻¹ * ((4 : ℝ) ^ (j - 1))⁻¹ := by
    rw [show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, ← pow_mul, ← zpow_natCast,
      ← zpow_neg, ← zpow_neg_one, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
    congr 1; omega
  rw [deriv_sech_even_pow (j - 1) v, hexp_j, h2pow]
  field_simp [hj1_ne]

/-- **Eq. (27)** (final `paperI` form, L356) for every odd $m \ge 3$. -/
theorem eq_27_paperI {m : ℕ} (hm : 3 ≤ m) (hodd : m % 2 = 1) :
    2 * ((m - 1).factorial : ℝ) * (1 - 1 / (2 : ℝ) ^ m) *
        ((riemannZeta (m : ℂ)).re / Real.pi ^ (m - 1)) =
      -∑ j ∈ Finset.Icc 2 ((m + 1) / 2),
        ((∑ l ∈ Finset.Icc (2 * j - 1) m, (wStd m l : ℝ) * (qCoeff l j : ℝ)) /
          (4 : ℝ) ^ (j - 1)) * paperI (j - 1) := by
  rw [odd_zeta_eq_integral_Ioi_hyperbolic hm hodd]
  congr 1
  have hint_term : ∀ j ∈ Finset.Icc 2 ((m + 1) / 2),
      IntegrableOn (fun v : ℝ ↦
          ((∑ l ∈ Finset.Icc (2 * j - 1) m, (wStd m l : ℝ) * (qCoeff l j : ℝ)) /
            (4 : ℝ) ^ (j - 1)) *
            (Real.sinh v / (Real.cosh v ^ (2 * j - 1) * v))) (Set.Ioi 0) := fun j hj ↦ by
    have hj2 : 2 ≤ j := (Finset.mem_Icc.mp hj).1
    have hk : 1 ≤ j - 1 := by omega
    have hpow : 2 * (j - 1) + 1 = 2 * j - 1 := by omega
    have hi := (integrableOn_Ioi_sinh_div_cosh_pow_mul hk).const_mul
      ((∑ l ∈ Finset.Icc (2 * j - 1) m, (wStd m l : ℝ) * (qCoeff l j : ℝ)) /
        (4 : ℝ) ^ (j - 1))
    change Integrable _ (volume.restrict (Set.Ioi 0))
    convert hi using 1
    ext v
    rw [hpow]
  calc
    ∫ v in Set.Ioi (0 : ℝ),
        ∑ l ∈ Finset.Icc 1 m, ∑ p ∈ Finset.range l,
          (wStd m l : ℝ) * Real.exp ((2 * (p : ℝ) + 1 - (l : ℝ)) * v) *
            (Real.exp v - Real.exp (-v)) / (v * (Real.exp v + Real.exp (-v)) ^ l)
      = ∫ v in Set.Ioi (0 : ℝ),
          ∑ j ∈ Finset.Icc 2 ((m + 1) / 2),
            ((∑ l ∈ Finset.Icc (2 * j - 1) m, (wStd m l : ℝ) * (qCoeff l j : ℝ)) /
              (4 : ℝ) ^ (j - 1)) *
              (Real.sinh v / (Real.cosh v ^ (2 * j - 1) * v)) :=
        setIntegral_congr_fun measurableSet_Ioi fun v _ ↦ hyperbolic_integrand_eq_sum hm v
    _ = ∑ j ∈ Finset.Icc 2 ((m + 1) / 2), ∫ v in Set.Ioi (0 : ℝ),
          ((∑ l ∈ Finset.Icc (2 * j - 1) m, (wStd m l : ℝ) * (qCoeff l j : ℝ)) /
            (4 : ℝ) ^ (j - 1)) *
            (Real.sinh v / (Real.cosh v ^ (2 * j - 1) * v)) :=
        MeasureTheory.integral_finsetSum _ hint_term
    _ = ∑ j ∈ Finset.Icc 2 ((m + 1) / 2),
          ((∑ l ∈ Finset.Icc (2 * j - 1) m, (wStd m l : ℝ) * (qCoeff l j : ℝ)) /
            (4 : ℝ) ^ (j - 1)) * paperI (j - 1) := by
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        have hj2 : 2 ≤ j := (Finset.mem_Icc.mp hj).1
        have hpow : 2 * (j - 1) + 1 = 2 * j - 1 := by omega
        rw [MeasureTheory.integral_const_mul, integral_paperI_eq_Ioi_sinh_cosh (j - 1) (by omega),
          hpow]

/-- **Eq. (29)** (L364): exact triangular rational expansion of $\mathrm{Re}\,\zeta(m)/\pi^{m-1}$
in the hyperbolic integrals `paperI 1, ..., paperI ((m - 1) / 2)` for every odd $m \ge 3$. -/
theorem eq_29 {m : ℕ} (hm : 3 ≤ m) (hodd : m % 2 = 1) :
    (riemannZeta (m : ℂ)).re / Real.pi ^ (m - 1) =
      ∑ j ∈ Finset.Icc 2 ((m + 1) / 2), (tauCoeff m j : ℝ) * paperI (j - 1) := by
  have heq := eq_27_paperI hm hodd
  have hfac : ((m - 1).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have h2m : (2 : ℝ) ^ m ≠ 0 := by positivity
  have hpow2 : (2 : ℝ) ^ m = (2 : ℝ) ^ (m - 1) * 2 := by
    conv_lhs => rw [← Nat.sub_add_cancel (by omega : 1 ≤ m), pow_succ]
  have h2m1 : (2 : ℝ) ^ m - 1 ≠ 0 :=
    (sub_pos.mpr (by exact_mod_cast (Nat.one_lt_two_pow (by omega) : 1 < 2 ^ m))).ne'
  have h2m1_sub : 1 - 1 / (2 : ℝ) ^ m ≠ 0 := by
    have : 1 / (2 : ℝ) ^ m < 1 := (div_lt_one (by positivity)).mpr
      (by exact_mod_cast (Nat.one_lt_two_pow (by omega) : 1 < 2 ^ m))
    linarith
  have hden_ne : 2 * ((m - 1).factorial : ℝ) * (1 - 1 / (2 : ℝ) ^ m) ≠ 0 := by
    positivity
  have hdiv := congrArg (· / (2 * ((m - 1).factorial : ℝ) * (1 - 1 / (2 : ℝ) ^ m))) heq
  rw [mul_div_cancel_left₀ _ hden_ne, neg_div, Finset.sum_div, ← Finset.sum_neg_distrib] at hdiv
  refine hdiv.trans (Finset.sum_congr rfl fun j _ ↦ ?_)
  rw [tauCoeff_def]
  push_cast
  have h4 : (4 : ℝ) ^ (j - 1) ≠ 0 := by positivity
  rw [hpow2] at h2m1 ⊢
  field_simp [hfac, h2m1, h2m1_sub, h4]

/-- Odd-indexed specialization $m = 2n + 1$ of **Eq. (29)** for every $n \ge 1$. -/
theorem eq_29_odd {n : ℕ} (hn : 1 ≤ n) :
    (riemannZeta ((2 * n + 1 : ℕ) : ℂ)).re / Real.pi ^ (2 * n) =
      ∑ j ∈ Finset.Icc 2 (n + 1), (tauCoeff (2 * n + 1) j : ℝ) * paperI (j - 1) := by
  have heq := eq_29 (m := 2 * n + 1) (by omega) (by omega)
  simpa only [Nat.add_sub_cancel, show (2 * n + 1 + 1) / 2 = n + 1 by omega] using heq

end HyperbolicReductions

/-! ### 3. Theorem 5.1: rational linear forms in $\zeta(2k+1)/\pi^{2k}$ -/

section TheoremFiveOne

private theorem exists_rat_linearForm_of_triangular_aux (z Iseq : ℕ → ℝ) (c : ℕ → ℕ → ℚ)
    (hc : ∀ k : ℕ, 1 ≤ k → c (2 * k + 1) (k + 1) ≠ 0)
    (hz : ∀ k : ℕ, 1 ≤ k →
      z k = ∑ j ∈ Finset.Icc 2 (k + 1), (c (2 * k + 1) j : ℝ) * Iseq (j - 1)) :
    ∀ n : ℕ, 1 ≤ n →
      ∃ θ : ℕ → ℚ, (∑ k ∈ Finset.Icc 1 n, (θ k : ℝ) * z k) = Iseq n := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro hn
    have hcoeff_ne : c (2 * n + 1) (n + 1) ≠ 0 := hc n hn
    have hsub : ∀ j ∈ Finset.Icc 2 n,
        ∃ φ : ℕ → ℚ,
          (∑ k ∈ Finset.Icc 1 (j - 1), (φ k : ℝ) * z k) = Iseq (j - 1) := fun j hj ↦
      ih (j - 1) (by have := (Finset.mem_Icc.mp hj).2; omega)
        (by have := (Finset.mem_Icc.mp hj).1; omega)
    classical
    let φ : ℕ → ℕ → ℚ := fun j ↦
      if hj : j ∈ Finset.Icc 2 n then Classical.choose (hsub j hj) else fun _ ↦ 0
    have hφ : ∀ j ∈ Finset.Icc 2 n,
        (∑ k ∈ Finset.Icc 1 (j - 1), (φ j k : ℝ) * z k) = Iseq (j - 1) := fun j hj ↦ by
      simp only [φ, hj, dite_true]; exact Classical.choose_spec (hsub j hj)
    let τinv : ℚ := (c (2 * n + 1) (n + 1))⁻¹
    let θ : ℕ → ℚ := fun k ↦
      (if k = n then τinv else 0) -
        ∑ j ∈ Finset.Icc 2 n, if k ≤ j - 1 then τinv * c (2 * n + 1) j * φ j k else 0
    refine ⟨θ, ?_⟩
    have htop : z n =
        (∑ j ∈ Finset.Icc 2 n, (c (2 * n + 1) j : ℝ) * Iseq (j - 1)) +
          (c (2 * n + 1) (n + 1) : ℝ) * Iseq n := by
      rw [hz n hn, Finset.sum_Icc_succ_top (by omega : 2 ≤ n + 1), Nat.add_sub_cancel]
    have hI_solve : Iseq n = (τinv : ℝ) * z n -
        ∑ j ∈ Finset.Icc 2 n, (τinv * c (2 * n + 1) j : ℝ) * Iseq (j - 1) := by
      have hτR : (c (2 * n + 1) (n + 1) : ℝ) ≠ 0 := by exact_mod_cast hcoeff_ne
      rw [htop, Rat.cast_inv, mul_add, inv_mul_cancel_left₀ hτR, Finset.mul_sum,
        Finset.sum_congr rfl fun _ _ ↦ (mul_assoc _ _ _).symm, add_sub_cancel_left]
    have hdiag :
        ∑ k ∈ Finset.Icc 1 n, (if k = n then (τinv : ℝ) else 0) * z k = (τinv : ℝ) * z n := by
      rw [Finset.sum_eq_single n]
      · simp
      · intro k _ hkn; simp [hkn]
      · intro hmem; exact False.elim (hmem (Finset.mem_Icc.mpr ⟨hn, le_rfl⟩))
    have hswap :
        ∑ k ∈ Finset.Icc 1 n, ∑ j ∈ Finset.Icc 2 n,
            (if k ≤ j - 1 then ((τinv * c (2 * n + 1) j * φ j k : ℚ) : ℝ) else 0) * z k =
          ∑ j ∈ Finset.Icc 2 n, (τinv * c (2 * n + 1) j : ℝ) * Iseq (j - 1) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hjn : j ≤ n := (Finset.mem_Icc.mp hj).2
      have hsub_icc : Finset.Icc 1 (j - 1) ⊆ Finset.Icc 1 n :=
        Finset.Icc_subset_Icc_right (by omega)
      have hfilt :
          ∑ k ∈ Finset.Icc 1 n,
              (if k ≤ j - 1 then ((τinv * c (2 * n + 1) j * φ j k : ℚ) : ℝ) else 0) * z k =
            ∑ k ∈ Finset.Icc 1 (j - 1),
              ((τinv * c (2 * n + 1) j : ℚ) : ℝ) * ((φ j k : ℝ) * z k) := by
        rw [← Finset.sum_subset hsub_icc]
        · refine Finset.sum_congr rfl fun k hk ↦ ?_
          have hle : k ≤ j - 1 := (Finset.mem_Icc.mp hk).2
          simp only [hle, ite_true]; push_cast; ring
        · intro k hk hknmem
          have hnot : ¬ k ≤ j - 1 := fun hle ↦
            hknmem (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hk).1, hle⟩)
          simp only [hnot, ite_false, zero_mul]
      rw [hfilt, ← Finset.mul_sum, hφ j hj]; push_cast; rfl
    have hsplit :
        ∑ k ∈ Finset.Icc 1 n, (θ k : ℝ) * z k =
          (∑ k ∈ Finset.Icc 1 n, (if k = n then (τinv : ℝ) else 0) * z k) -
            ∑ k ∈ Finset.Icc 1 n, ∑ j ∈ Finset.Icc 2 n,
              (if k ≤ j - 1 then ((τinv * c (2 * n + 1) j * φ j k : ℚ) : ℝ) else 0) * z k := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      dsimp [θ]; push_cast; rw [sub_mul, Finset.sum_mul]
      congr 1
      · split_ifs <;> simp
      · refine Finset.sum_congr rfl fun j _ ↦ by split_ifs <;> simp
    rw [hsplit, hdiag, hswap, ← hI_solve]

/-- General triangular inversion producing rational linear forms `∑ θ_k z_{k+1} = I_n` whenever
the diagonal entries `c (2k+1) (k+1)` are nonzero. -/
theorem exists_rat_linearForm_of_triangular (z Iseq : ℕ → ℝ) (c : ℕ → ℕ → ℚ)
    (hc : ∀ k : ℕ, 1 ≤ k → c (2 * k + 1) (k + 1) ≠ 0)
    (hz : ∀ k : ℕ, 1 ≤ k →
      z k = ∑ j ∈ Finset.Icc 2 (k + 1), (c (2 * k + 1) j : ℝ) * Iseq (j - 1))
    {n : ℕ} (hn : 1 ≤ n) :
    ∃ θ : Fin n → ℚ, (∑ k : Fin n, (θ k : ℝ) * z (k.1 + 1)) = Iseq n := by
  obtain ⟨θ, hθ⟩ := exists_rat_linearForm_of_triangular_aux z Iseq c hc hz n hn
  refine ⟨fun k ↦ θ (k.1 + 1), ?_⟩
  rw [Fin.sum_univ_eq_sum_range (n := n) (fun k ↦ (θ (k + 1) : ℝ) * z (k + 1))]
  refine (Finset.sum_bij (fun k _ ↦ k + 1) (fun k hk ↦ ?_) (fun _ _ _ _ h ↦ by omega)
    (fun k hk ↦ ?_) (fun _ _ ↦ rfl)).trans hθ
  · rw [Finset.mem_range] at hk; exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  · rw [Finset.mem_Icc] at hk; exact ⟨k - 1, Finset.mem_range.mpr (by omega), by omega⟩

/-- Sharp form of **Theorem 5.1**: because $\tau_{n+1}^{(2n+1)} = (2^{2n+1} - 1)^{-1} \ne 0$
for all $n \ge 1$, the case $\theta_{n+1} = 1$ always holds unconditionally. -/
theorem theorem_5_1_sharp {n : ℕ} (hn : 1 ≤ n) :
    ∃ θ : Fin n → ℚ,
      (∑ k : Fin n, (θ k : ℝ) *
        ((riemannZeta ((2 * (k.1 + 1) + 1 : ℕ) : ℂ)).re / Real.pi ^ (2 * (k.1 + 1)))) =
        paperI n :=
  exists_rat_linearForm_of_triangular
    (fun k ↦ (riemannZeta ((2 * k + 1 : ℕ) : ℂ)).re / Real.pi ^ (2 * k))
    paperI tauCoeff tauCoeff_top_odd_ne_zero (fun _ hk ↦ eq_29_odd hk) hn

/-- **Theorem 5.1** (Section 5, L368–377): for every $n \ge 1$, there exist $\theta_k \in
$\mathbb{Q}$ and $\theta_{n+1} \in \{0, 1\}$ with
$\sum_{k=1}^n \theta_k \zeta(2k+1)/\pi^{2k} = \theta_{n+1} I_n$, where $I_n > 0$ and
$\lim_{n \to \infty} I_n = 0$. -/
theorem theorem_5_1 {n : ℕ} (hn : 1 ≤ n) :
    (∃ θ : Fin n → ℚ, ∃ θTop : ℕ, (θTop = 0 ∨ θTop = 1) ∧
      (∑ k : Fin n, (θ k : ℝ) *
        ((riemannZeta ((2 * (k.1 + 1) + 1 : ℕ) : ℂ)).re / Real.pi ^ (2 * (k.1 + 1)))) =
        (θTop : ℝ) * paperI n) ∧
      0 < paperI n ∧ Filter.Tendsto paperI Filter.atTop (𝓝 0) := by
  obtain ⟨θ, hθ⟩ := theorem_5_1_sharp hn
  exact ⟨⟨θ, 1, Or.inr rfl, by simpa only [Nat.cast_one, one_mul] using hθ⟩,
    paperI_pos n, tendsto_paperI_atTop⟩

end TheoremFiveOne

/-! ### 4. Span equivalence, Theorem 5.2(2), and Nesterenko transfer -/

section SpanAndTheoremFiveTwo

private lemma span_mem_Icc_of_prefix {n : ℕ} {f : ℕ → ℝ} (c : ℕ → ℚ) :
    (∑ j ∈ Finset.Icc 2 (n + 1), (c j : ℝ) * f (j - 1)) ∈
      Submodule.span ℚ (Set.range fun k : Fin n ↦ f (k.1 + 1)) := by
  refine Submodule.sum_mem _ fun j hj ↦ ?_
  have hj2 : 2 ≤ j := (Finset.mem_Icc.mp hj).1
  have hjn : j ≤ n + 1 := (Finset.mem_Icc.mp hj).2
  have hk_lt : j - 2 < n := by omega
  have hrew : (c j : ℝ) * f (j - 1) = c j • f ((⟨j - 2, hk_lt⟩ : Fin n).1 + 1) := by
    simp only [Rat.smul_def, show j - 2 + 1 = j - 1 by omega]
  rw [hrew]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨j - 2, hk_lt⟩, rfl⟩)

/-- Equality of finite-prefix $\mathbb{Q}$-spans between
$\{\zeta(2k+1)/\pi^{2k} : 1 \le k \le N\}$ and $\{I_k : 1 \le k \le N\}$ for every
$N \in \mathbb{N}$. -/
theorem span_zeta_div_pi_pow_prefix_eq_span_paperI (N : ℕ) :
    Submodule.span ℚ (Set.range fun k : Fin N ↦
        (riemannZeta ((2 * (k.1 + 1) + 1 : ℕ) : ℂ)).re / Real.pi ^ (2 * (k.1 + 1))) =
      Submodule.span ℚ (Set.range fun k : Fin N ↦ paperI (k.1 + 1)) := by
  refine le_antisymm ?_ ?_
  · rw [Submodule.span_le]
    rintro _ ⟨k, rfl⟩
    dsimp only
    rw [SetLike.mem_coe, eq_29_odd (by omega : 1 ≤ k.1 + 1)]
    have hsub :
        Submodule.span ℚ (Set.range fun j : Fin (k.1 + 1) ↦ paperI (j.1 + 1)) ≤
          Submodule.span ℚ (Set.range fun j : Fin N ↦ paperI (j.1 + 1)) := by
      rw [Submodule.span_le]
      rintro _ ⟨j, rfl⟩
      exact Submodule.subset_span ⟨⟨j.1, lt_of_lt_of_le j.2 k.2⟩, rfl⟩
    exact hsub (span_mem_Icc_of_prefix (tauCoeff (2 * (k.1 + 1) + 1)))
  · rw [Submodule.span_le]
    rintro _ ⟨k, rfl⟩
    dsimp only
    rw [SetLike.mem_coe]
    obtain ⟨θ, hθ⟩ := theorem_5_1_sharp (by omega : 1 ≤ k.1 + 1)
    rw [← hθ]
    refine Submodule.sum_mem _ fun j _ ↦ ?_
    have hj_lt : j.1 < N := lt_of_lt_of_le j.2 k.2
    have hrew : (θ j : ℝ) *
          ((riemannZeta ((2 * (j.1 + 1) + 1 : ℕ) : ℂ)).re / Real.pi ^ (2 * (j.1 + 1))) =
        θ j • ((riemannZeta ((2 * ((⟨j.1, hj_lt⟩ : Fin N).1 + 1) + 1 : ℕ) : ℂ)).re /
          Real.pi ^ (2 * ((⟨j.1, hj_lt⟩ : Fin N).1 + 1))) := by
      simp [Rat.smul_def]
    rw [hrew]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨j.1, hj_lt⟩, rfl⟩)

/-- Equality of the full $\mathbb{Q}$-spans generated by $\{\zeta(2n+1)/\pi^{2n} : n \ge 1\}$ and
$\{I_n : n \ge 1\}$. -/
theorem span_zeta_div_pi_pow_eq_span_paperI :
    Submodule.span ℚ (Set.range fun n : ℕ ↦
        (riemannZeta ((2 * (n + 1) + 1 : ℕ) : ℂ)).re / Real.pi ^ (2 * (n + 1))) =
      Submodule.span ℚ (Set.range fun n : ℕ ↦ paperI (n + 1)) := by
  refine le_antisymm ?_ ?_
  · rw [Submodule.span_le]
    rintro _ ⟨n, rfl⟩
    dsimp only
    rw [SetLike.mem_coe, eq_29_odd (by omega : 1 ≤ n + 1)]
    refine Submodule.sum_mem _ fun j hj ↦ ?_
    have hj2 : 2 ≤ j := (Finset.mem_Icc.mp hj).1
    have hrew : (tauCoeff (2 * (n + 1) + 1) j : ℝ) * paperI (j - 1) =
        tauCoeff (2 * (n + 1) + 1) j • paperI ((j - 2) + 1) := by
      simp [Rat.smul_def, show j - 2 + 1 = j - 1 by omega]
    rw [hrew]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨j - 2, rfl⟩)
  · rw [Submodule.span_le]
    rintro _ ⟨n, rfl⟩
    dsimp only
    rw [SetLike.mem_coe]
    obtain ⟨θ, hθ⟩ := theorem_5_1_sharp (by omega : 1 ≤ n + 1)
    rw [← hθ]
    refine Submodule.sum_mem _ fun j _ ↦ ?_
    have hrew : (θ j : ℝ) *
          ((riemannZeta ((2 * (j.1 + 1) + 1 : ℕ) : ℂ)).re / Real.pi ^ (2 * (j.1 + 1))) =
        θ j • ((riemannZeta ((2 * (j.1 + 1) + 1 : ℕ) : ℂ)).re / Real.pi ^ (2 * (j.1 + 1))) := by
      simp [Rat.smul_def]
    rw [hrew]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨j.1, rfl⟩)

/-- Non-vacuous linear-algebraic collapse lemma for Theorem 5.2(2): in any lower-triangular
system $z_k = \sum_{j=2}^{k+1} c_j^{(2k+1)} I_{j-1}$ ($1 \le k \le n$) with $n \ge 2$, if the top
diagonal coefficient vanishes ($c_{n+1}^{(2n+1)} = 0$), then
$\dim_{\mathbb{Q}} \mathrm{span}_{\mathbb{Q}}\{z_1, \dots, z_n\} \le n - 1$. -/
theorem finrank_span_le_sub_one_of_top_eq_zero (z Iseq : ℕ → ℝ) (c : ℕ → ℕ → ℚ)
    (n : ℕ) (hn : 2 ≤ n)
    (hz : ∀ k : ℕ, 1 ≤ k → k ≤ n →
      z k = ∑ j ∈ Finset.Icc 2 (k + 1), (c (2 * k + 1) j : ℝ) * Iseq (j - 1))
    (hzero : c (2 * n + 1) (n + 1) = 0) :
    Module.finrank ℚ (Submodule.span ℚ (Set.range fun k : Fin n ↦ z (k.1 + 1))) ≤ n - 1 := by
  let S : Submodule ℚ ℝ :=
    Submodule.span ℚ (Set.range fun k : Fin (n - 1) ↦ Iseq (k.1 + 1))
  have hsub : Submodule.span ℚ (Set.range fun k : Fin n ↦ z (k.1 + 1)) ≤ S := by
    rw [Submodule.span_le]
    rintro _ ⟨k, rfl⟩
    dsimp only
    rw [SetLike.mem_coe, hz (k.1 + 1) (by omega) k.2]
    by_cases hk_eq : k.1 + 1 = n
    · rw [hk_eq, Finset.sum_Icc_succ_top (by omega : 2 ≤ n + 1), hzero, Rat.cast_zero,
        zero_mul, add_zero]
      refine Submodule.sum_mem _ fun j hj ↦ ?_
      have hj2 : 2 ≤ j := (Finset.mem_Icc.mp hj).1
      have hjn : j ≤ n := (Finset.mem_Icc.mp hj).2
      have hidx : j - 2 < n - 1 := by omega
      have hrew : (c (2 * n + 1) j : ℝ) * Iseq (j - 1) =
          c (2 * n + 1) j • Iseq ((⟨j - 2, hidx⟩ : Fin (n - 1)).1 + 1) := by
        simp [Rat.smul_def, show j - 2 + 1 = j - 1 by omega]
      rw [hrew]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨j - 2, hidx⟩, rfl⟩)
    · have hk_lt : k.1 + 1 ≤ n - 1 := by omega
      have hsub_pre :
          Submodule.span ℚ (Set.range fun j : Fin (k.1 + 1) ↦ Iseq (j.1 + 1)) ≤ S := by
        rw [Submodule.span_le]
        rintro _ ⟨j, rfl⟩
        exact Submodule.subset_span ⟨⟨j.1, lt_of_lt_of_le j.2 hk_lt⟩, rfl⟩
      exact hsub_pre (span_mem_Icc_of_prefix (c (2 * (k.1 + 1) + 1)))
  have _ : Module.Finite ℚ S := Module.Finite.span_of_finite ℚ (Set.finite_range _)
  calc Module.finrank ℚ (Submodule.span ℚ (Set.range fun k : Fin n ↦ z (k.1 + 1)))
      ≤ Module.finrank ℚ S := Submodule.finrank_mono hsub
    _ ≤ Fintype.card (Fin (n - 1)) := finrank_range_le_card _
    _ = n - 1 := Fintype.card_fin (n - 1)

/-- Concrete non-vacuity witness confirming the hypotheses of
`finrank_span_le_sub_one_of_top_eq_zero` are jointly satisfiable on a non-degenerate system. -/
theorem exists_finrank_span_le_sub_one_witness :
    ∃ (z Iseq : ℕ → ℝ) (c : ℕ → ℕ → ℚ),
      (∀ k : ℕ, 1 ≤ k → k ≤ 2 →
        z k = ∑ j ∈ Finset.Icc 2 (k + 1), (c (2 * k + 1) j : ℝ) * Iseq (j - 1)) ∧
      c (2 * 2 + 1) (2 + 1) = 0 ∧ z 1 ≠ 0 ∧
      Module.finrank ℚ (Submodule.span ℚ (Set.range fun k : Fin 2 ↦ z (k.1 + 1))) ≤ 2 - 1 := by
  let Iseq : ℕ → ℝ := fun k ↦ (k : ℝ)
  let c : ℕ → ℕ → ℚ := fun m j ↦ if m = 3 ∧ j = 2 then 1 else 0
  let z : ℕ → ℝ := fun k ↦
    ∑ j ∈ Finset.Icc 2 (k + 1), (c (2 * k + 1) j : ℝ) * Iseq (j - 1)
  refine ⟨z, Iseq, c, fun _ _ _ ↦ rfl, by simp [c], ?_,
    finrank_span_le_sub_one_of_top_eq_zero z Iseq c 2 le_rfl (fun _ _ _ ↦ rfl) (by simp [c])⟩
  simp [z, c, Iseq]

/-- **Theorem 5.2(2)** (Eq. (33), L412–415): for any $n \ge 2$ satisfying
$\tau_{n+1}^{(2n+1)} = 0$,
$\dim_{\mathbb{Q}} \mathrm{span}_{\mathbb{Q}}\{\zeta(3)/\pi^2, \dots, \zeta(2n+1)/\pi^{2n}\}
\le n - 1$. Proved via the non-vacuous collapse lemma `finrank_span_le_sub_one_of_top_eq_zero` and
`eq_29_odd`. -/
theorem theorem_5_2_part2 {n : ℕ} (hn : 2 ≤ n)
    (hzero : tauCoeff (2 * n + 1) (n + 1) = 0) :
    Module.finrank ℚ (Submodule.span ℚ (Set.range fun k : Fin n ↦
      (riemannZeta ((2 * (k.1 + 1) + 1 : ℕ) : ℂ)).re /
        Real.pi ^ (2 * (k.1 + 1)))) ≤ n - 1 :=
  finrank_span_le_sub_one_of_top_eq_zero
    (fun k ↦ (riemannZeta ((2 * k + 1 : ℕ) : ℂ)).re / Real.pi ^ (2 * k))
    paperI tauCoeff n hn (fun _ hk _ ↦ eq_29_odd hk) hzero

/-- Clarification of the conditional dichotomy in Theorem 5.2: no $n \ge 2$ satisfies
$\tau_{n+1}^{(2n+1)} = 0$, because $\tau_{n+1}^{(2n+1)} = (2^{2n+1} - 1)^{-1} \ne 0$ for all
$n \ge 1$. -/
theorem not_exists_tauCoeff_top_odd_eq_zero :
    ¬ ∃ n : ℕ, 2 ≤ n ∧ tauCoeff (2 * n + 1) (n + 1) = 0 := by
  rintro ⟨n, hn, hzero⟩
  exact tauCoeff_top_odd_ne_zero n (by omega) hzero

/-- General span-transfer version of Nesterenko's linear-independence criterion: if two finite
real families generate the same $\mathbb{Q}$-span, Nesterenko bounds on the second yield the
dimension lower bound on the first. -/
theorem nesterenko_finrank_span_ge_of_span_eq {M N : ℕ} (θ₁ : Fin M → ℝ) (θ₂ : Fin N → ℝ)
    (hspan : Submodule.span ℚ (Set.range θ₁) = Submodule.span ℚ (Set.range θ₂))
    {α β : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1) (hβ : 1 < β) (p : ℕ → Fin N → ℤ)
    (hL : Filter.Tendsto
      (fun m : ℕ ↦ Real.log |∑ i : Fin N, (p m i : ℝ) * θ₂ i| / (m : ℝ))
      Filter.atTop (𝓝 (Real.log α)))
    (hp : ∀ i : Fin N, ∀ ε : ℝ, 0 < ε → ∀ᶠ m : ℕ in Filter.atTop,
      |(p m i : ℝ)| ≤ Real.exp ((Real.log β + ε) * (m : ℝ))) :
    1 - Real.log α / Real.log β ≤
      (Module.finrank ℚ (Submodule.span ℚ (Set.range θ₁)) : ℝ) := by
  rw [hspan]
  exact PaperLib.Real.nesterenko_finrank_span_ge_of_tendsto θ₂ hα₀ hα₁ hβ p hL hp

/-- Conditional Nesterenko lower bound on the $\mathbb{Q}$-dimension of the finite prefix
$\{\zeta(2k+1)/\pi^{2k} : 1 \le k \le N\}$ from exponentially decaying integer linear forms in the
hyperbolic integrals $\{I_1, \dots, I_N\}$. -/
theorem finrank_zeta_span_prefix_ge_of_nesterenko {N : ℕ} {α β : ℝ}
    (hα₀ : 0 < α) (hα₁ : α < 1) (hβ : 1 < β) (p : ℕ → Fin N → ℤ)
    (hL : Filter.Tendsto
      (fun m : ℕ ↦ Real.log |∑ i : Fin N, (p m i : ℝ) * paperI (i.1 + 1)| / (m : ℝ))
      Filter.atTop (𝓝 (Real.log α)))
    (hp : ∀ i : Fin N, ∀ ε : ℝ, 0 < ε → ∀ᶠ m : ℕ in Filter.atTop,
      |(p m i : ℝ)| ≤ Real.exp ((Real.log β + ε) * (m : ℝ))) :
    1 - Real.log α / Real.log β ≤
      (Module.finrank ℚ (Submodule.span ℚ (Set.range fun k : Fin N ↦
        (riemannZeta ((2 * (k.1 + 1) + 1 : ℕ) : ℂ)).re / Real.pi ^ (2 * (k.1 + 1)))) : ℝ) :=
  nesterenko_finrank_span_ge_of_span_eq
    (fun k : Fin N ↦
      (riemannZeta ((2 * (k.1 + 1) + 1 : ℕ) : ℂ)).re / Real.pi ^ (2 * (k.1 + 1)))
    (fun k : Fin N ↦ paperI (k.1 + 1))
    (span_zeta_div_pi_pow_prefix_eq_span_paperI N)
    hα₀ hα₁ hβ p hL hp

/-- Conditional infinite-dimensionality criterion via Nesterenko's theorem: if finite prefixes of
$\{I_k : k \ge 1\}$ admit integer linear forms realizing arbitrarily large Nesterenko ratios
$1 - \frac{\log \alpha}{\log \beta}$, then $\mathrm{span}_{\mathbb{Q}}\{\zeta(2n+1)/\pi^{2n} :
n \ge 1\}$ is not finite-dimensional over $\mathbb{Q}$. -/
theorem not_finite_zeta_span_of_nesterenko
    (hseq : ∀ K : ℝ, ∃ (N : ℕ) (α β : ℝ) (p : ℕ → Fin N → ℤ),
      0 < α ∧ α < 1 ∧ 1 < β ∧
      K ≤ 1 - Real.log α / Real.log β ∧
      Filter.Tendsto
        (fun m : ℕ ↦ Real.log |∑ i : Fin N, (p m i : ℝ) * paperI (i.1 + 1)| / (m : ℝ))
        Filter.atTop (𝓝 (Real.log α)) ∧
      (∀ i : Fin N, ∀ ε : ℝ, 0 < ε → ∀ᶠ m : ℕ in Filter.atTop,
        |(p m i : ℝ)| ≤ Real.exp ((Real.log β + ε) * (m : ℝ)))) :
    ¬ Module.Finite ℚ (↥(Submodule.span ℚ (Set.range fun n : ℕ ↦
      (riemannZeta ((2 * (n + 1) + 1 : ℕ) : ℂ)).re / Real.pi ^ (2 * (n + 1))))) := by
  intro hfin
  set V : Submodule ℚ ℝ := Submodule.span ℚ (Set.range fun n : ℕ ↦
    (riemannZeta ((2 * (n + 1) + 1 : ℕ) : ℂ)).re / Real.pi ^ (2 * (n + 1)))
  set d : ℕ := Module.finrank ℚ V
  obtain ⟨N, α, β, p, hα₀, hα₁, hβ, hK, hL, hp⟩ := hseq ((d : ℝ) + 1)
  have hge := finrank_zeta_span_prefix_ge_of_nesterenko hα₀ hα₁ hβ p hL hp
  have hsub : Submodule.span ℚ (Set.range fun k : Fin N ↦
        (riemannZeta ((2 * (k.1 + 1) + 1 : ℕ) : ℂ)).re / Real.pi ^ (2 * (k.1 + 1))) ≤ V := by
    rw [Submodule.span_le]
    rintro _ ⟨k, rfl⟩
    exact Submodule.subset_span ⟨k.1, rfl⟩
  have hmono : (Module.finrank ℚ (Submodule.span ℚ (Set.range fun k : Fin N ↦
        (riemannZeta ((2 * (k.1 + 1) + 1 : ℕ) : ℂ)).re /
          Real.pi ^ (2 * (k.1 + 1)))) : ℝ) ≤ (d : ℝ) := by
    exact_mod_cast Submodule.finrank_mono hsub
  linarith

end SpanAndTheoremFiveTwo

end Papers.arxiv_2308_12521

end
