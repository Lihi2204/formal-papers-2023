module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Robert C. Elliott, Witold A. Krzymień,
   "Corrections, Improvements, and Comments on Some Gradshteyn and Ryzhik Integrals",
   arXiv:2307.14546 (v1), https://arxiv.org/abs/2307.14546. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2307_14546.Defs

import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.MeasureTheory.Integral.CircleIntegral

/-!
# Contour Derivation and Improved `₀F₁` Formulas (`arXiv:2307.14546v1`, Sections 2 & 5)

Formalization of the contour-integration derivation in Section 2 and the
improved branch-cut-free `₀F₁` and uncombined `I_m` representations in Section 5 of Elliott and
Krzymień (`arXiv:2307.14546v1`).

## Main declarations

* `Papers.arxiv_2307_14546.complexIntegral_eq_cos_add_I_mul_sin`, `realCosIntegral_eq_re`,
  `realSinIntegral_eq_im`, `cosIntegral_ofReal_eq_half_add_conj`,
  `sinIntegral_ofReal_eq_sub_conj_div`: real/imaginary decomposition.
* `Papers.arxiv_2307_14546.complexIntegral_eq_circleIntegral`: unit-circle substitution
  `z = e^{ix}`.
* `Papers.arxiv_2307_14546.circleIntegral_laurentTerm`, `complexIntegral_eq_tsum`:
  term-by-term Laurent series integration.
* `Papers.arxiv_2307_14546.complexIntegral_eq_hypergeometric0F1`,
  `complexIntegral_eq_compact`: exact closed forms via `Complex.hypergeometric0F1` for arbitrary
  complex parameters `p, q, a, b` and `m : ℕ`.
* `Papers.arxiv_2307_14546.sinIntegral_ofReal_eq_hypergeometric0F1`,
  `cosIntegral_ofReal_eq_hypergeometric0F1`, `realSinIntegral_eq_hypergeometric0F1`,
  `realCosIntegral_eq_hypergeometric0F1`: improved real-parameter sine and cosine formulas.
* `Papers.arxiv_2307_14546.complexIntegral_eq_besselI_uncombined`,
  `sinIntegral_ofReal_eq_besselI_uncombined`, `cosIntegral_ofReal_eq_besselI_uncombined`:
  uncombined modified Bessel representations from Section 5 (requiring only `Y ≠ 0`).

## Source correspondence

* `main_RCE090123_formatted.tex`:
  - Section 2: `\label{eq:orig_int}`, `\label{eq:cont_int_result}`.
  - Section 5 (`Improved Expressions for Integrals`): `\label{eq:new_result_pt1}`, and the
    uncombined `I_m` formulas.

## Formalization Notes

None for the `₀F₁` and uncombined `I_m` expressions proved here; see `README.md#formalization-notes`
for the
branch-cut conjugation note affecting `\label{eq:sin_int_old}` and `\label{eq:cos_int_old}`.
-/

public section

noncomputable section

namespace Papers.arxiv_2307_14546

open Complex Filter Finset MeasureTheory Polynomial Real Set
open scoped Nat Topology

/-! ### Real/imaginary decomposition of `complexIntegral` (Section 2, Eq. `eq:orig_int`) -/

/-- Casting `realCosIntegral` to `ℂ` yields `cosIntegral` on real parameters. -/
theorem realCosIntegral_ofReal_eq (p q a b : ℝ) (m : ℕ) :
    (realCosIntegral p q a b m : ℂ) = cosIntegral p q a b m := by
  rw [realCosIntegral_def, cosIntegral_def, ← intervalIntegral.integral_ofReal]
  refine intervalIntegral.integral_congr fun x _ ↦ ?_
  push_cast
  simp

/-- Casting `realSinIntegral` to `ℂ` yields `sinIntegral` on real parameters. -/
theorem realSinIntegral_ofReal_eq (p q a b : ℝ) (m : ℕ) :
    (realSinIntegral p q a b m : ℂ) = sinIntegral p q a b m := by
  rw [realSinIntegral_def, sinIntegral_def, ← intervalIntegral.integral_ofReal]
  refine intervalIntegral.integral_congr fun x _ ↦ ?_
  push_cast
  simp

/-- Decomposition `f = cosIntegral + i * sinIntegral` for all complex parameters `p, q, a, b`. -/
theorem complexIntegral_eq_cos_add_I_mul_sin (p q a b : ℂ) (m : ℕ) :
    complexIntegral p q a b m = cosIntegral p q a b m + I * sinIntegral p q a b m := by
  rw [complexIntegral_def, cosIntegral_def, sinIntegral_def,
    ← intervalIntegral.integral_const_mul I,
    ← intervalIntegral.integral_add
      ((by fun_prop : Continuous fun x : ℝ ↦
          Complex.exp (p * Complex.cos x + q * Complex.sin x) *
            Complex.cos (a * Complex.cos x + b * Complex.sin x - m * x)).intervalIntegrable
        0 (2 * Real.pi))
      ((by fun_prop : Continuous fun x : ℝ ↦
          I * (Complex.exp (p * Complex.cos x + q * Complex.sin x) *
            Complex.sin (a * Complex.cos x + b * Complex.sin x - m * x))).intervalIntegrable
        0 (2 * Real.pi))]
  refine intervalIntegral.integral_congr fun x _ ↦ ?_
  rw [show I * (a * Complex.cos x + b * Complex.sin x - m * x) =
      (a * Complex.cos x + b * Complex.sin x - m * x) * I by ring, Complex.exp_mul_I]
  ring

/-- For real parameters, `realCosIntegral` equals `Re(complexIntegral)`. -/
theorem realCosIntegral_eq_re (p q a b : ℝ) (m : ℕ) :
    realCosIntegral p q a b m = (complexIntegral p q a b m).re := by
  have h := congrArg Complex.re (complexIntegral_eq_cos_add_I_mul_sin p q a b m)
  rw [← realCosIntegral_ofReal_eq, ← realSinIntegral_ofReal_eq] at h
  simpa using h.symm

/-- For real parameters, `realSinIntegral` equals `Im(complexIntegral)`. -/
theorem realSinIntegral_eq_im (p q a b : ℝ) (m : ℕ) :
    realSinIntegral p q a b m = (complexIntegral p q a b m).im := by
  have h := congrArg Complex.im (complexIntegral_eq_cos_add_I_mul_sin p q a b m)
  rw [← realCosIntegral_ofReal_eq, ← realSinIntegral_ofReal_eq] at h
  simpa using h.symm

/-- Real-parameter identity `cosIntegral = (f + conj f) / 2`. -/
theorem cosIntegral_ofReal_eq_half_add_conj (p q a b : ℝ) (m : ℕ) :
    cosIntegral p q a b m =
      (complexIntegral p q a b m + starRingEnd ℂ (complexIntegral p q a b m)) / 2 := by
  rw [← realCosIntegral_ofReal_eq, realCosIntegral_eq_re, Complex.add_conj]
  push_cast; ring

/-- Real-parameter identity `sinIntegral = (f - conj f) / (2 * i)`. -/
theorem sinIntegral_ofReal_eq_sub_conj_div (p q a b : ℝ) (m : ℕ) :
    sinIntegral p q a b m =
      (complexIntegral p q a b m - starRingEnd ℂ (complexIntegral p q a b m)) / (2 * I) := by
  rw [← realSinIntegral_ofReal_eq, realSinIntegral_eq_im, Complex.sub_conj]
  have hI : (2 : ℂ) * I ≠ 0 := by simp
  field_simp [hI]
  push_cast
  ring

/-! ### Unit-circle substitution and Laurent series integration (`\label{eq:cont_int_pt1}`–`pt2`) -/

/-- Substitution `z = e^{ix}` transforming `complexIntegral` into the unit-circle contour integral
`(1 / i) ∮_{|z|=1} exp(X z + Y z⁻¹) z^{-m - 1} dz`. -/
theorem complexIntegral_eq_circleIntegral (p q a b : ℂ) (m : ℕ) :
    complexIntegral p q a b m =
      (1 / I) * ∮ z in C(0, 1),
        Complex.exp (paramX p q a b * z + paramY p q a b * z⁻¹) * z ^ (-(m : ℤ) - 1) := by
  rw [complexIntegral_def, circleIntegral, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun θ _ ↦ ?_
  rw [deriv_circleMap, circleMap_zero, ofReal_one, one_mul, smul_eq_mul]
  set z : ℂ := Complex.exp ((θ : ℂ) * I)
  have hz0 : z ≠ 0 := Complex.exp_ne_zero _
  have hz_inv : z⁻¹ = Complex.exp (-(θ : ℂ) * I) := by
    rw [neg_mul, ← Complex.exp_neg]
  have hcos : Complex.cos (θ : ℂ) = (z + z⁻¹) / 2 := by
    rw [Complex.cos, ← hz_inv]
  have hsin : Complex.sin (θ : ℂ) = (z - z⁻¹) / (2 * I) := by
    rw [Complex.sin, ← hz_inv]
    change (z⁻¹ - z) * I / 2 = (z - z⁻¹) / (2 * I)
    have hI : I ≠ 0 := I_ne_zero
    field_simp [hI]
    ring_nf
    simp only [I_sq]
    ring
  have hexp_arg :
      p * Complex.cos (θ : ℂ) + q * Complex.sin (θ : ℂ) +
          I * (a * Complex.cos (θ : ℂ) + b * Complex.sin (θ : ℂ)) =
        paramX p q a b * z + paramY p q a b * z⁻¹ := by
    rw [hcos, hsin, paramX_def, paramY_def]
    have hI : I ≠ 0 := I_ne_zero
    field_simp [hI]
    ring_nf
    simp only [I_sq]
    ring
  have hexp_m : Complex.exp (I * (-((m : ℂ) * θ))) = z ^ (-(m : ℤ)) := by
    rw [show I * (-((m : ℂ) * θ)) = (-(m : ℤ) : ℤ) * ((θ : ℂ) * I) by push_cast; ring,
      Complex.exp_int_mul]
  have hzpow : z * z ^ (-(m : ℤ) - 1) = z ^ (-(m : ℤ)) := by
    calc z * z ^ (-(m : ℤ) - 1) = z ^ (1 : ℤ) * z ^ (-(m : ℤ) - 1) := by rw [zpow_one]
      _ = z ^ ((1 : ℤ) + (-(m : ℤ) - 1)) := (zpow_add₀ hz0 _ _).symm
      _ = z ^ (-(m : ℤ)) := by congr 1; omega
  have hsplit : Complex.exp (I * (a * Complex.cos (θ : ℂ) + b * Complex.sin (θ : ℂ) - m * θ)) =
      Complex.exp (I * (a * Complex.cos (θ : ℂ) + b * Complex.sin (θ : ℂ))) *
        Complex.exp (I * (-((m : ℂ) * θ))) := by
    rw [← Complex.exp_add]; congr 1; ring
  rw [hsplit, ← mul_assoc, ← Complex.exp_add, hexp_arg, hexp_m, ← hzpow]
  have hI : I ≠ 0 := I_ne_zero
  field_simp [hI]

private lemma sphere_zero_one_ne_zero {z : ℂ} (hz : z ∈ Metric.sphere (0 : ℂ) 1) : z ≠ 0 := by
  rw [Metric.mem_sphere, dist_zero_right] at hz
  intro h0
  rw [h0, norm_zero] at hz
  norm_num at hz

private lemma continuousOn_laurentTerm (X Y : ℂ) (m n : ℕ) :
    ContinuousOn (fun z : ℂ ↦ ((X * z + Y * z⁻¹) ^ n / (n ! : ℂ)) * z ^ (-(m : ℤ) - 1))
      (Metric.sphere 0 1) := by
  refine ContinuousOn.mul ?_ ?_
  · refine ContinuousOn.div_const ?_ _
    refine (ContinuousOn.add (continuousOn_const.mul continuousOn_id)
      (continuousOn_const.mul ?_)).pow n
    exact continuousOn_inv₀.mono fun z hz ↦ sphere_zero_one_ne_zero hz
  · exact ContinuousOn.zpow₀ continuousOn_id _ fun z hz ↦ Or.inl (sphere_zero_one_ne_zero hz)

private lemma circleIntegral_pow_mul_inv_pow (X Y : ℂ) (m n l : ℕ) (hl : l ≤ n) :
    (∮ z in C(0, 1), (n.choose l : ℂ) * (X * z) ^ l * (Y * z⁻¹) ^ (n - l) /
        (n ! : ℂ) * z ^ (-(m : ℤ) - 1)) =
      if 2 * l = n + m then
        2 * Real.pi * I * (((n.choose l : ℂ) / (n ! : ℂ)) * X ^ l * Y ^ (n - l))
      else 0 := by
  set c : ℂ := ((n.choose l : ℂ) / (n ! : ℂ)) * X ^ l * Y ^ (n - l)
  have hcongr : EqOn
      (fun z ↦ (n.choose l : ℂ) * (X * z) ^ l * (Y * z⁻¹) ^ (n - l) /
        (n ! : ℂ) * z ^ (-(m : ℤ) - 1))
      (fun z ↦ c * (z - 0) ^ ((2 * l : ℤ) - n - m - 1))
      (Metric.sphere 0 1) := by
    intro z hz
    have hz0 : z ≠ 0 := sphere_zero_one_ne_zero hz
    dsimp only
    rw [sub_zero, mul_pow, mul_pow, inv_pow, ← zpow_natCast z l,
      ← zpow_natCast z (n - l), ← zpow_neg]
    have hsub : -((n - l : ℕ) : ℤ) = (l : ℤ) - (n : ℤ) := by omega
    rw [hsub]
    have hpow : z ^ (l : ℤ) * z ^ ((l : ℤ) - (n : ℤ)) * z ^ (-(m : ℤ) - 1) =
        z ^ ((2 * l : ℤ) - n - m - 1) := by
      rw [← zpow_add₀ hz0, ← zpow_add₀ hz0]
      congr 1; omega
    calc (n.choose l : ℂ) * (X ^ l * z ^ (l : ℤ)) *
          (Y ^ (n - l) * z ^ ((l : ℤ) - (n : ℤ))) / (n ! : ℂ) * z ^ (-(m : ℤ) - 1)
        = c * (z ^ (l : ℤ) * z ^ ((l : ℤ) - (n : ℤ)) * z ^ (-(m : ℤ) - 1)) := by
          dsimp only [c]; ring
      _ = c * z ^ ((2 * l : ℤ) - n - m - 1) := by rw [hpow]
  rw [circleIntegral.integral_congr zero_le_one hcongr, circleIntegral.integral_const_mul]
  split_ifs with hmatch
  · have hexp : ((2 * l : ℤ) - n - m - 1 : ℤ) = -1 := by omega
    rw [hexp]
    have hinv : (∮ z in C(0, 1), (z - 0) ^ (-1 : ℤ)) = 2 * Real.pi * I := by
      simp_rw [zpow_neg_one]
      exact circleIntegral.integral_sub_center_inv 0 one_ne_zero
    rw [hinv]; ring
  · have hne : ((2 * l : ℤ) - n - m - 1 : ℤ) ≠ -1 := by omega
    rw [circleIntegral.integral_sub_zpow_of_ne hne 0 0 1, mul_zero]

/-- Term-by-term circle integral of the `n`-th Taylor-expanded Laurent term: vanishes unless `n
= 2 * j + m`, in which case it equals
`2 * π * i * (X^{j + m} * Y^j / ((j + m)! * j!))`. -/
theorem circleIntegral_laurentTerm (X Y : ℂ) (m n : ℕ) :
    (∮ z in C(0, 1), ((X * z + Y * z⁻¹) ^ n / (n ! : ℂ)) * z ^ (-(m : ℤ) - 1)) =
      if m ≤ n ∧ (n - m) % 2 = 0 then
        2 * Real.pi * I * (X ^ ((n - m) / 2 + m) * Y ^ ((n - m) / 2) /
          ((((n - m) / 2 + m).factorial : ℂ) * (((n - m) / 2).factorial : ℂ)))
      else 0 := by
  have hexpand : EqOn
      (fun z : ℂ ↦ ((X * z + Y * z⁻¹) ^ n / (n ! : ℂ)) * z ^ (-(m : ℤ) - 1))
      (fun z ↦ ∑ l ∈ range (n + 1),
        (n.choose l : ℂ) * (X * z) ^ l * (Y * z⁻¹) ^ (n - l) /
          (n ! : ℂ) * z ^ (-(m : ℤ) - 1))
      (Metric.sphere 0 1) := by
    intro z _
    dsimp only
    rw [add_pow, sum_div, sum_mul]
    refine sum_congr rfl fun l _ ↦ ?_
    ring
  have hint : ∀ l ∈ range (n + 1),
      CircleIntegrable (fun z ↦ (n.choose l : ℂ) * (X * z) ^ l * (Y * z⁻¹) ^ (n - l) /
        (n ! : ℂ) * z ^ (-(m : ℤ) - 1)) 0 1 := by
    intro l _
    refine ContinuousOn.circleIntegrable zero_le_one ?_
    refine ContinuousOn.mul (ContinuousOn.div_const ?_ _) ?_
    · refine ContinuousOn.mul
        (continuousOn_const.mul ((continuousOn_const.mul continuousOn_id).pow l))
        ((continuousOn_const.mul ?_).pow (n - l))
      exact continuousOn_inv₀.mono fun z hz ↦ sphere_zero_one_ne_zero hz
    · exact ContinuousOn.zpow₀ continuousOn_id _ fun z hz ↦ Or.inl (sphere_zero_one_ne_zero hz)
  rw [circleIntegral.integral_congr zero_le_one hexpand,
    circleIntegral.integral_fun_sum hint]
  refine (sum_congr rfl fun l hl ↦
    circleIntegral_pow_mul_inv_pow X Y m n l (Nat.lt_succ_iff.mp (mem_range.mp hl))).trans ?_
  split_ifs with h
  · obtain ⟨hmn, hmod⟩ := h
    set j : ℕ := (n - m) / 2
    have hj_eq : n = 2 * j + m := by omega
    have huniq : ∀ l ∈ range (n + 1),
        (if 2 * l = n + m then
            2 * Real.pi * I * (((n.choose l : ℂ) / (n ! : ℂ)) * X ^ l * Y ^ (n - l))
          else 0) =
          if l = j + m then
            2 * Real.pi * I * (((n.choose (j + m) : ℂ) / (n ! : ℂ)) *
              X ^ (j + m) * Y ^ j)
          else 0 := by
      intro l _
      split_ifs with h1 h2 h2
      · subst h2; congr 3; omega
      · exfalso; apply h2; omega
      · exfalso; apply h1; omega
      · rfl
    have hmem : j + m ∈ range (n + 1) := mem_range.mpr (by omega)
    rw [sum_congr rfl huniq, sum_ite_eq']
    split_ifs
    have hle : j + m ≤ n := by omega
    have hsub : n - (j + m) = j := by omega
    have hmul : (n.choose (j + m) : ℂ) * (((j + m).factorial : ℂ) * (j.factorial : ℂ)) =
        (n ! : ℂ) := by
      have hchoose := Nat.choose_mul_factorial_mul_factorial hle
      rw [hsub, mul_assoc] at hchoose
      exact_mod_cast hchoose
    have hfac1 : ((j + m).factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (j + m).factorial_ne_zero
    have hfac2 : (j.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr j.factorial_ne_zero
    have hfacn : (n ! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
    have hdiv : (n.choose (j + m) : ℂ) / (n ! : ℂ) =
        1 / (((j + m).factorial : ℂ) * (j.factorial : ℂ)) := by
      rw [div_eq_div_iff hfacn (mul_ne_zero hfac1 hfac2), one_mul, hmul]
    rw [hdiv]
    ring
  · refine sum_eq_zero fun l hl ↦ ?_
    rw [ite_eq_right]
    intro heq
    exfalso
    apply h
    have hl_le : l ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hl)
    exact ⟨by omega, by omega⟩

/-- Series evaluation of `complexIntegral`:
`f = 2 π X^m ∑_{j=0}^∞ (X^j Y^j) / (j! (j + m)!)`. -/
theorem complexIntegral_eq_tsum (p q a b : ℂ) (m : ℕ) :
    complexIntegral p q a b m =
      2 * Real.pi * paramX p q a b ^ m *
        ∑' j : ℕ, paramX p q a b ^ j * paramY p q a b ^ j /
          ((j.factorial : ℂ) * ((j + m).factorial : ℂ)) := by
  rw [complexIntegral_eq_circleIntegral]
  set X : ℂ := paramX p q a b
  set Y : ℂ := paramY p q a b
  let term : ℕ → ℂ → ℂ := fun n z ↦ ((X * z + Y * z⁻¹) ^ n / (n ! : ℂ)) * z ^ (-(m : ℤ) - 1)
  have hu : Summable fun n : ℕ ↦ (‖X‖ + ‖Y‖) ^ n / (n ! : ℝ) :=
    Real.summable_pow_div_factorial (‖X‖ + ‖Y‖)
  have hbound : ∀ n : ℕ, ∀ z ∈ Metric.sphere (0 : ℂ) 1,
      ‖term n z‖ ≤ (‖X‖ + ‖Y‖) ^ n / (n ! : ℝ) := by
    intro n z hz
    rw [Metric.mem_sphere, dist_zero_right] at hz
    have hzn : ‖z ^ (-(m : ℤ) - 1)‖ = 1 := by simp [hz]
    have hadd : ‖X * z + Y * z⁻¹‖ ≤ ‖X‖ + ‖Y‖ := by
      calc ‖X * z + Y * z⁻¹‖ ≤ ‖X * z‖ + ‖Y * z⁻¹‖ := norm_add_le _ _
        _ = ‖X‖ * ‖z‖ + ‖Y‖ * ‖z‖⁻¹ := by rw [norm_mul, norm_mul, norm_inv]
        _ = ‖X‖ + ‖Y‖ := by simp [hz]
    dsimp only [term]
    rw [norm_mul, hzn, mul_one, norm_div, norm_pow, Complex.norm_natCast]
    exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hadd n) (by positivity)
  have hunif : TendstoUniformlyOn
      (fun N z ↦ ∑ n ∈ range N, term n z)
      (fun z ↦ ∑' n : ℕ, term n z) atTop (Metric.sphere 0 1) :=
    tendstoUniformlyOn_tsum_nat hu hbound
  have htsum_eq : EqOn
      (fun z ↦ ∑' n : ℕ, term n z)
      (fun z ↦ Complex.exp (X * z + Y * z⁻¹) * z ^ (-(m : ℤ) - 1))
      (Metric.sphere 0 1) := by
    intro z _
    have hcexp : HasSum (fun n : ℕ ↦ (X * z + Y * z⁻¹) ^ n / (n ! : ℂ))
        (Complex.exp (X * z + Y * z⁻¹)) := by
      rw [Complex.exp_eq_exp_ℂ]
      exact NormedSpace.expSeries_div_hasSum_exp (X * z + Y * z⁻¹)
    exact (hcexp.mul_right (z ^ (-(m : ℤ) - 1))).tsum_eq
  have hcont_sum : ∀ N : ℕ, ContinuousOn (fun z ↦ ∑ n ∈ range N, term n z) (Metric.sphere 0 1) := by
    intro N
    induction N with
    | zero => simpa using continuousOn_const
    | succ k ih =>
      simp_rw [sum_range_succ]
      exact ih.add (continuousOn_laurentTerm X Y m k)
  have htend : Tendsto
      (fun N : ℕ ↦ ∑ n ∈ range N, ∮ z in C(0, 1), term n z)
      atTop
      (𝓝 (∮ z in C(0, 1), Complex.exp (X * z + Y * z⁻¹) * z ^ (-(m : ℤ) - 1))) := by
    have htc := hunif.tendsto_circleIntegral_of_continuousOn zero_le_one
      (Eventually.of_forall hcont_sum)
    rw [circleIntegral.integral_congr zero_le_one htsum_eq] at htc
    refine htc.congr fun N ↦ ?_
    exact circleIntegral.integral_fun_sum fun n _ ↦
      (continuousOn_laurentTerm X Y m n).circleIntegrable zero_le_one
  have hnorm_sum : Summable fun n : ℕ ↦ ‖∮ z in C(0, 1), term n z‖ := by
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
      (hu.mul_left (2 * Real.pi * 1))
    exact circleIntegral.norm_integral_le_of_norm_le_const zero_le_one (hbound n)
  have hhasSum_n : HasSum (fun n : ℕ ↦ ∮ z in C(0, 1), term n z)
      (∮ z in C(0, 1), Complex.exp (X * z + Y * z⁻¹) * z ^ (-(m : ℤ) - 1)) :=
    (hasSum_iff_tendsto_nat_of_summable_norm hnorm_sum).mpr htend
  have hinj : Function.Injective (fun j : ℕ ↦ 2 * j + m) := by
    intro j₁ j₂ h
    dsimp only at h
    omega
  have hcomp : HasSum
      (fun j : ℕ ↦ ∮ z in C(0, 1), term (2 * j + m) z)
      (∮ z in C(0, 1), Complex.exp (X * z + Y * z⁻¹) * z ^ (-(m : ℤ) - 1)) := by
    refine (Function.Injective.hasSum_iff hinj ?_).mpr hhasSum_n
    intro n hn
    dsimp only [term]
    rw [circleIntegral_laurentTerm, ite_eq_right]
    rintro ⟨hmn, hmod⟩
    exfalso
    apply hn
    refine ⟨(n - m) / 2, ?_⟩
    dsimp only
    omega
  have hsum_j : HasSum
      (fun j : ℕ ↦ 2 * Real.pi * I *
        (X ^ (j + m) * Y ^ j / (((j + m).factorial : ℂ) * (j.factorial : ℂ))))
      (∮ z in C(0, 1), Complex.exp (X * z + Y * z⁻¹) * z ^ (-(m : ℤ) - 1)) := by
    refine hcomp.congr_fun fun j ↦ ?_
    dsimp only [term]
    rw [circleIntegral_laurentTerm]
    have hcond : m ≤ 2 * j + m ∧ (2 * j + m - m) % 2 = 0 := by omega
    split_ifs
    have hdiv2 : (2 * j + m - m) / 2 = j := by omega
    rw [hdiv2]
  rw [← hsum_j.tsum_eq, tsum_mul_left]
  have hI : I ≠ 0 := I_ne_zero
  have hfactor :
      (∑' j : ℕ, X ^ (j + m) * Y ^ j / (((j + m).factorial : ℂ) * (j.factorial : ℂ))) =
        X ^ m * ∑' j : ℕ, X ^ j * Y ^ j / ((j.factorial : ℂ) * ((j + m).factorial : ℂ)) := by
    rw [← tsum_mul_left]
    refine tsum_congr fun j ↦ ?_
    rw [pow_add]
    ring
  rw [hfactor]
  field_simp [hI]

/-! ### Improved `₀F₁` and uncombined `I_m` formulas (Section 5) -/

private lemma factorial_add_eq_ascPochhammer_mul (m j : ℕ) :
    (((j + m).factorial : ℂ)) = (ascPochhammer ℂ j).eval ((m : ℂ) + 1) * (m.factorial : ℂ) := by
  induction j with
  | zero => simp
  | succ k ih =>
    rw [show k + 1 + m = (k + m) + 1 by omega, Nat.factorial_succ]
    push_cast
    rw [ascPochhammer_succ_eval, ih]
    ring

/-- Main closed-form formula:
`complexIntegral p q a b m = (2 π / m!) * X^m * ₀F₁(; m + 1; X Y)` for all complex
`p, q, a, b` and `m : ℕ`. -/
theorem complexIntegral_eq_hypergeometric0F1 (p q a b : ℂ) (m : ℕ) :
    complexIntegral p q a b m =
      (2 * Real.pi / (m.factorial : ℂ)) * paramX p q a b ^ m *
        Complex.hypergeometric0F1 ((m : ℂ) + 1) (paramX p q a b * paramY p q a b) := by
  rw [complexIntegral_eq_tsum]
  have hm : ∀ n : ℕ, (m : ℂ) + 1 + n ≠ 0 := fun n ↦ by
    rw [show (m : ℂ) + 1 + n = ((m + 1 + n : ℕ) : ℂ) by push_cast; ring]
    exact Nat.cast_ne_zero.mpr (by omega)
  have hs := Complex.hasSum_hypergeometric0F1 hm (paramX p q a b * paramY p q a b)
  have hterm : ∀ j : ℕ,
      paramX p q a b ^ j * paramY p q a b ^ j /
        ((j.factorial : ℂ) * ((j + m).factorial : ℂ)) =
        (m.factorial : ℂ)⁻¹ *
          ((paramX p q a b * paramY p q a b) ^ j /
            ((ascPochhammer ℂ j).eval ((m : ℂ) + 1) * (j.factorial : ℂ))) := by
    intro j
    rw [factorial_add_eq_ascPochhammer_mul m j, mul_pow]
    have hfac : (m.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr m.factorial_ne_zero
    field_simp [hfac]
  simp_rw [hterm, tsum_mul_left, hs.tsum_eq]
  ring

/-- Compact form using `A', B', C', D'`:
`complexIntegral p q a b m = (2 π / m!) * (A' + i B')^m * ₀F₁(; m + 1; C' + i D')`. -/
theorem complexIntegral_eq_compact (p q a b : ℂ) (m : ℕ) :
    complexIntegral p q a b m =
      (2 * Real.pi / (m.factorial : ℂ)) * (paramA' p q a b + I * paramB' p q a b) ^ m *
        Complex.hypergeometric0F1 ((m : ℂ) + 1) (paramC' p q a b + I * paramD' p q a b) := by
  rw [complexIntegral_eq_hypergeometric0F1, paramA'_add_I_mul_paramB',
    paramC'_add_I_mul_paramD']

private lemma hypergeometric0F1_conj_paramCD (p q a b : ℝ) (m : ℕ) :
    Complex.hypergeometric0F1 ((m : ℂ) + 1) (paramC' p q a b - I * paramD' p q a b) =
      starRingEnd ℂ
        (Complex.hypergeometric0F1 ((m : ℂ) + 1) (paramC' p q a b + I * paramD' p q a b)) := by
  have hm : ∀ n : ℕ, ((m : ℝ) + 1) + n ≠ 0 := fun n ↦ by positivity
  have hconj_hg := hypergeometric0F1_ofReal_conj hm (paramC' p q a b + I * paramD' p q a b)
  rw [Complex.ofReal_add, Complex.ofReal_natCast, Complex.ofReal_one] at hconj_hg
  rw [← hconj_hg]
  congr 1
  rw [paramC'_def, paramD'_def]
  simp only [map_add, map_sub, map_mul, map_div₀, map_pow, Complex.conj_ofReal,
    Complex.conj_I, map_ofNat]
  ring

/-- Improved real-parameter sine integral: holds for all
`p, q, a, b : ℝ` and `m : ℕ` without the `(b - p)² + (a + q)² > 0` hypothesis. -/
theorem sinIntegral_ofReal_eq_hypergeometric0F1 (p q a b : ℝ) (m : ℕ) :
    sinIntegral p q a b m =
      (I * Real.pi / (m.factorial : ℂ)) *
        ((paramA' p q a b - I * paramB' p q a b) ^ m *
            Complex.hypergeometric0F1 ((m : ℂ) + 1) (paramC' p q a b - I * paramD' p q a b) -
          (paramA' p q a b + I * paramB' p q a b) ^ m *
            Complex.hypergeometric0F1 ((m : ℂ) + 1) (paramC' p q a b + I * paramD' p q a b)) := by
  rw [sinIntegral_ofReal_eq_sub_conj_div, complexIntegral_eq_compact p q a b m]
  have hconj_X :
      starRingEnd ℂ ((paramA' p q a b + I * paramB' p q a b) ^ m) =
        (paramA' p q a b - I * paramB' p q a b) ^ m := by
    rw [map_pow, paramA'_add_I_mul_paramB', paramA'_sub_I_mul_paramB'_ofReal]
  have hconj_fac : starRingEnd ℂ (2 * (Real.pi : ℂ) / (m.factorial : ℂ)) =
      2 * Real.pi / (m.factorial : ℂ) := by
    simp [map_div₀, map_mul, map_ofNat]
  rw [map_mul, map_mul, hconj_fac, hconj_X, ← hypergeometric0F1_conj_paramCD p q a b m]
  have hI : I ≠ 0 := I_ne_zero
  field_simp [hI]
  ring_nf
  simp only [I_sq]
  ring

/-- Improved real-parameter cosine integral: holds for all
`p, q, a, b : ℝ` and `m : ℕ` without the `(b - p)² + (a + q)² > 0` hypothesis. -/
theorem cosIntegral_ofReal_eq_hypergeometric0F1 (p q a b : ℝ) (m : ℕ) :
    cosIntegral p q a b m =
      (Real.pi / (m.factorial : ℂ)) *
        ((paramA' p q a b - I * paramB' p q a b) ^ m *
            Complex.hypergeometric0F1 ((m : ℂ) + 1) (paramC' p q a b - I * paramD' p q a b) +
          (paramA' p q a b + I * paramB' p q a b) ^ m *
            Complex.hypergeometric0F1 ((m : ℂ) + 1) (paramC' p q a b + I * paramD' p q a b)) := by
  rw [cosIntegral_ofReal_eq_half_add_conj, complexIntegral_eq_compact p q a b m]
  have hconj_X :
      starRingEnd ℂ ((paramA' p q a b + I * paramB' p q a b) ^ m) =
        (paramA' p q a b - I * paramB' p q a b) ^ m := by
    rw [map_pow, paramA'_add_I_mul_paramB', paramA'_sub_I_mul_paramB'_ofReal]
  have hconj_fac : starRingEnd ℂ (2 * (Real.pi : ℂ) / (m.factorial : ℂ)) =
      2 * Real.pi / (m.factorial : ℂ) := by
    simp [map_div₀, map_mul, map_ofNat]
  rw [map_mul, map_mul, hconj_fac, hconj_X, ← hypergeometric0F1_conj_paramCD p q a b m]
  ring

/-- Real-valued improved sine integral. -/
theorem realSinIntegral_eq_hypergeometric0F1 (p q a b : ℝ) (m : ℕ) :
    realSinIntegral p q a b m =
      ((I * Real.pi / (m.factorial : ℂ)) *
        ((paramA' p q a b - I * paramB' p q a b) ^ m *
            Complex.hypergeometric0F1 ((m : ℂ) + 1) (paramC' p q a b - I * paramD' p q a b) -
          (paramA' p q a b + I * paramB' p q a b) ^ m *
            Complex.hypergeometric0F1 ((m : ℂ) + 1)
              (paramC' p q a b + I * paramD' p q a b))).re := by
  rw [← sinIntegral_ofReal_eq_hypergeometric0F1, ← realSinIntegral_ofReal_eq, Complex.ofReal_re]

/-- Real-valued improved cosine integral. -/
theorem realCosIntegral_eq_hypergeometric0F1 (p q a b : ℝ) (m : ℕ) :
    realCosIntegral p q a b m =
      ((Real.pi / (m.factorial : ℂ)) *
        ((paramA' p q a b - I * paramB' p q a b) ^ m *
            Complex.hypergeometric0F1 ((m : ℂ) + 1) (paramC' p q a b - I * paramD' p q a b) +
          (paramA' p q a b + I * paramB' p q a b) ^ m *
            Complex.hypergeometric0F1 ((m : ℂ) + 1)
              (paramC' p q a b + I * paramD' p q a b))).re := by
  rw [← cosIntegral_ofReal_eq_hypergeometric0F1, ← realCosIntegral_ofReal_eq, Complex.ofReal_re]

private lemma cpow_half_pow_nat (z : ℂ) (m : ℕ) :
    (z ^ ((1 : ℂ) / 2)) ^ m = z ^ ((m : ℂ) / 2) := by
  rw [show (1 : ℂ) / 2 = ((2 : ℕ) : ℂ)⁻¹ by norm_num, ← Complex.cpow_mul_nat]
  congr 1
  push_cast
  ring

private lemma cpow_half_sq (z : ℂ) : (z ^ ((1 : ℂ) / 2)) ^ 2 = z := by
  simp [one_div]

private lemma cpow_half_mul_self_pow (z : ℂ) (m : ℕ) :
    z ^ ((m : ℂ) / 2) * z ^ ((m : ℂ) / 2) = z ^ m := by
  calc z ^ ((m : ℂ) / 2) * z ^ ((m : ℂ) / 2)
      = (z ^ ((1 : ℂ) / 2)) ^ m * (z ^ ((1 : ℂ) / 2)) ^ m := by rw [cpow_half_pow_nat]
    _ = ((z ^ ((1 : ℂ) / 2)) ^ 2) ^ m := by ring
    _ = z ^ m := by rw [cpow_half_sq]

/-- Uncombined `I_m` identity for `complexIntegral` (Section 5, first paragraph):
`f = 2 π X^{m/2} Y^{-m/2} I_m(2 √X √Y)` whenever `Y ≠ 0`. -/
theorem complexIntegral_eq_besselI_uncombined (p q a b : ℂ) (m : ℕ)
    (hY : paramY p q a b ≠ 0) :
    complexIntegral p q a b m =
      2 * Real.pi * paramX p q a b ^ ((m : ℂ) / 2) * paramY p q a b ^ (-(m : ℂ) / 2) *
        Complex.besselI (m : ℂ)
          (2 * (paramX p q a b ^ ((1 : ℂ) / 2) * paramY p q a b ^ ((1 : ℂ) / 2))) := by
  set X := paramX p q a b
  set Y := paramY p q a b
  set w := X ^ ((1 : ℂ) / 2) * Y ^ ((1 : ℂ) / 2)
  rw [complexIntegral_eq_hypergeometric0F1, besselI_natCast_eq_cpow_mul_hypergeometric0F1]
  have hw2 : w ^ 2 = X * Y := by
    rw [mul_pow, cpow_half_sq, cpow_half_sq]
  have h2w : 2 * w / 2 = w := by ring
  have hwm : w ^ m = X ^ ((m : ℂ) / 2) * Y ^ ((m : ℂ) / 2) := by
    rw [mul_pow, cpow_half_pow_nat, cpow_half_pow_nat]
  have hXX : X ^ ((m : ℂ) / 2) * X ^ ((m : ℂ) / 2) = X ^ m := cpow_half_mul_self_pow X m
  have hYY : Y ^ (-(m : ℂ) / 2) * Y ^ ((m : ℂ) / 2) = 1 := by
    rw [show -(m : ℂ) / 2 = -((m : ℂ) / 2) by ring, ← Complex.cpow_add _ _ hY,
      neg_add_cancel, Complex.cpow_zero]
  rw [h2w, hw2, hwm]
  calc (2 * Real.pi / (m.factorial : ℂ)) * X ^ m *
        Complex.hypergeometric0F1 ((m : ℂ) + 1) (X * Y)
      = 2 * Real.pi * (X ^ ((m : ℂ) / 2) * X ^ ((m : ℂ) / 2)) *
          (Y ^ (-(m : ℂ) / 2) * Y ^ ((m : ℂ) / 2)) / (m.factorial : ℂ) *
          Complex.hypergeometric0F1 ((m : ℂ) + 1) (X * Y) := by
        rw [hXX, hYY, mul_one]; ring
    _ = 2 * Real.pi * X ^ ((m : ℂ) / 2) * Y ^ (-(m : ℂ) / 2) *
          (X ^ ((m : ℂ) / 2) * Y ^ ((m : ℂ) / 2) / (m.factorial : ℂ) *
            Complex.hypergeometric0F1 ((m : ℂ) + 1) (X * Y)) := by ring

private lemma complexIntegral_ofReal_conj_uncombined (p q a b : ℝ) (m : ℕ)
    (hY0 : paramY p q a b ≠ 0) :
    starRingEnd ℂ (complexIntegral p q a b m) =
      2 * Real.pi * (starRingEnd ℂ (paramX p q a b)) ^ ((m : ℂ) / 2) *
        (starRingEnd ℂ (paramY p q a b)) ^ (-(m : ℂ) / 2) *
        Complex.besselI (m : ℂ)
          (2 * ((starRingEnd ℂ (paramX p q a b)) ^ ((1 : ℂ) / 2) *
            (starRingEnd ℂ (paramY p q a b)) ^ ((1 : ℂ) / 2))) := by
  have hYbar0 : starRingEnd ℂ (paramY p q a b) ≠ 0 := by simpa using hY0
  set Xbar := starRingEnd ℂ (paramX p q a b)
  set Ybar := starRingEnd ℂ (paramY p q a b)
  set wbar := Xbar ^ ((1 : ℂ) / 2) * Ybar ^ ((1 : ℂ) / 2)
  rw [complexIntegral_eq_hypergeometric0F1, besselI_natCast_eq_cpow_mul_hypergeometric0F1]
  have hm : ∀ n : ℕ, ((m : ℝ) + 1) + n ≠ 0 := fun n ↦ by positivity
  have hconj_hg := hypergeometric0F1_ofReal_conj hm (paramX p q a b * paramY p q a b)
  rw [Complex.ofReal_add, Complex.ofReal_natCast, Complex.ofReal_one, map_mul] at hconj_hg
  have hconj_fac : starRingEnd ℂ (2 * (Real.pi : ℂ) / (m.factorial : ℂ)) =
      2 * Real.pi / (m.factorial : ℂ) := by
    simp [map_div₀, map_mul, map_ofNat]
  rw [map_mul, map_mul, hconj_fac, map_pow, ← hconj_hg]
  have hw2 : wbar ^ 2 = Xbar * Ybar := by
    rw [mul_pow, cpow_half_sq, cpow_half_sq]
  have h2w : 2 * wbar / 2 = wbar := by ring
  have hwm : wbar ^ m = Xbar ^ ((m : ℂ) / 2) * Ybar ^ ((m : ℂ) / 2) := by
    rw [mul_pow, cpow_half_pow_nat, cpow_half_pow_nat]
  have hXX : Xbar ^ ((m : ℂ) / 2) * Xbar ^ ((m : ℂ) / 2) = Xbar ^ m :=
    cpow_half_mul_self_pow Xbar m
  have hYY : Ybar ^ (-(m : ℂ) / 2) * Ybar ^ ((m : ℂ) / 2) = 1 := by
    rw [show -(m : ℂ) / 2 = -((m : ℂ) / 2) by ring, ← Complex.cpow_add _ _ hYbar0,
      neg_add_cancel, Complex.cpow_zero]
  rw [h2w, hw2, hwm]
  calc (2 * Real.pi / (m.factorial : ℂ)) * Xbar ^ m *
        Complex.hypergeometric0F1 ((m : ℂ) + 1) (Xbar * Ybar)
      = 2 * Real.pi * (Xbar ^ ((m : ℂ) / 2) * Xbar ^ ((m : ℂ) / 2)) *
          (Ybar ^ (-(m : ℂ) / 2) * Ybar ^ ((m : ℂ) / 2)) / (m.factorial : ℂ) *
          Complex.hypergeometric0F1 ((m : ℂ) + 1) (Xbar * Ybar) := by
        rw [hXX, hYY, mul_one]; ring
    _ = 2 * Real.pi * Xbar ^ ((m : ℂ) / 2) * Ybar ^ (-(m : ℂ) / 2) *
          (Xbar ^ ((m : ℂ) / 2) * Ybar ^ ((m : ℂ) / 2) / (m.factorial : ℂ) *
            Complex.hypergeometric0F1 ((m : ℂ) + 1) (Xbar * Ybar)) := by ring

private lemma paramY_ofReal_ne_zero_of_pos {p q a b : ℝ}
    (hY : (b - p) ^ 2 + (a + q) ^ 2 > 0) : paramY p q a b ≠ 0 := by
  intro h
  have hmul := paramY_mul_conj p q a b
  rw [h, zero_mul] at hmul
  have hr := congrArg Complex.re hmul.symm
  rw [Complex.div_ofNat_re, Complex.ofReal_re, Complex.zero_re] at hr
  linarith

/-- Uncombined `I_m` sine formula of Section 5 for real parameters with `Y ≠ 0`. -/
theorem sinIntegral_ofReal_eq_besselI_uncombined (p q a b : ℝ) (m : ℕ)
    (hY : (b - p) ^ 2 + (a + q) ^ 2 > 0) :
    sinIntegral p q a b m =
      I * Real.pi *
        ((starRingEnd ℂ (paramX p q a b)) ^ ((m : ℂ) / 2) *
            (starRingEnd ℂ (paramY p q a b)) ^ (-(m : ℂ) / 2) *
            Complex.besselI (m : ℂ)
              (2 * ((starRingEnd ℂ (paramX p q a b)) ^ ((1 : ℂ) / 2) *
                (starRingEnd ℂ (paramY p q a b)) ^ ((1 : ℂ) / 2))) -
          paramX p q a b ^ ((m : ℂ) / 2) * paramY p q a b ^ (-(m : ℂ) / 2) *
            Complex.besselI (m : ℂ)
              (2 * (paramX p q a b ^ ((1 : ℂ) / 2) * paramY p q a b ^ ((1 : ℂ) / 2)))) := by
  have hY0 := paramY_ofReal_ne_zero_of_pos hY
  rw [sinIntegral_ofReal_eq_sub_conj_div,
    complexIntegral_ofReal_conj_uncombined p q a b m hY0,
    complexIntegral_eq_besselI_uncombined (p : ℂ) q a b m hY0]
  have hI : I ≠ 0 := I_ne_zero
  field_simp [hI]
  ring_nf
  simp only [I_sq]
  ring

/-- Uncombined `I_m` cosine formula of Section 5 for real parameters with `Y ≠ 0`. -/
theorem cosIntegral_ofReal_eq_besselI_uncombined (p q a b : ℝ) (m : ℕ)
    (hY : (b - p) ^ 2 + (a + q) ^ 2 > 0) :
    cosIntegral p q a b m =
      Real.pi *
        ((starRingEnd ℂ (paramX p q a b)) ^ ((m : ℂ) / 2) *
            (starRingEnd ℂ (paramY p q a b)) ^ (-(m : ℂ) / 2) *
            Complex.besselI (m : ℂ)
              (2 * ((starRingEnd ℂ (paramX p q a b)) ^ ((1 : ℂ) / 2) *
                (starRingEnd ℂ (paramY p q a b)) ^ ((1 : ℂ) / 2))) +
          paramX p q a b ^ ((m : ℂ) / 2) * paramY p q a b ^ (-(m : ℂ) / 2) *
            Complex.besselI (m : ℂ)
              (2 * (paramX p q a b ^ ((1 : ℂ) / 2) * paramY p q a b ^ ((1 : ℂ) / 2)))) := by
  have hY0 := paramY_ofReal_ne_zero_of_pos hY
  rw [cosIntegral_ofReal_eq_half_add_conj,
    complexIntegral_ofReal_conj_uncombined p q a b m hY0,
    complexIntegral_eq_besselI_uncombined (p : ℂ) q a b m hY0]
  ring

end Papers.arxiv_2307_14546

end
